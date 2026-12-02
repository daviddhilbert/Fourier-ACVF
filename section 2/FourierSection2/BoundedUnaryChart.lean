import FourierSection2.BoundedLinear
import «section 6».VFCoordinateArithmeticJacobians

/-!
# Change of variables beyond affine maps: relatively unary charts

A **unary chart** (`UnaryChart A B`) is a definable bijection `(x, t) ↦ (F x, t)` from an object
`A` of `μ_Γ VF^⋄[n]` onto a bounded definable set `B` with clopen fibres, where `F` moves one
coordinate `i` only (`F x j = x j` for `j ≠ i`), is continuous on the fibres of `A`, and comes with a
definable `Γ`-valued map `jac` on `A`, locally constant on the fibres, such that at every point
of `A` that is generic over the base, the partial derivative `∂Fᵢ/∂xᵢ` exists and has valuation
`jac`. No linearity is assumed: `F x i` may be any definable function of `x` with these properties,
for example `a(x̂) xᵢ + b(x̂)` with `a`, `b` continuous in the other coordinates and `a ≠ 0`.

* `UnaryChart.target`: the object on `B` whose form at `F x` is `ω_A(x) / jac(x)` (the transported
  form shifted by the valuation of the Jacobian of the inverse);
* **`UnaryChart.iso : A ≅ target`** in `μ_Γ VF^⋄`;
* `UnaryChart.cls_target : [target] = [A]`.

The derivative of `F` is needed only at generic points (`morphism_of_step`), so `F` need not be
differentiable on a set of smaller dimension. The proof of the Jacobian identity reads the rows
of the derivative: the rows of the fixed coordinates are identity rows, so the determinant is the
active partial derivative (`determinant_eq_active_of_fixed_rows`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n : ℕ}

/-- **A relatively unary chart** from an object `A` onto a definable set `B`. -/
structure UnaryChart (A : VFObject (M := M) S n) (B : DefSet (rawMixedSpace (M := M) n A.labels) S) where
  /-- The definable map. -/
  map : Map A.carrier B
  /-- Its action on the `VF`-coordinates. -/
  F : (Fin n → VF M) → (Fin n → VF M)
  map_val : ∀ p : A.carrier, (map p).val = (F p.val.1, p.val.2)
  bijective : Function.Bijective map
  /-- The coordinate that moves. -/
  coord : Fin n
  unary : ∀ (x : Fin n → VF M) (j : Fin n), j ≠ coord → F x j = x j
  continuous : ∀ t : Fin A.labels → RVInfinity M, ContinuousOn F (vfFibre A.carrier.carrier t)
  target_clopen : ∀ t : Fin A.labels → RVInfinity M, IsClopen (vfFibre B.carrier t)
  bounded : VFBounded B.carrier
  /-- The valuation of the Jacobian. -/
  jac : Map A.carrier (DefSet.univ (rawGammaPresentation (M := M)) S)
  jac_loc : DiamondIntegral.Section6.TransportedForms.LocallyConstantOnFibres jac
  /-- At generic points, `∂Fᵢ/∂xᵢ` exists and has valuation `jac`. -/
  partial_deriv : ∀ p : A.carrier, AlgebraicIndependent (vfParameterField S) p.val.1 →
    ∃ d : VF M, HasVFPartialAt F p.val.1 coord coord d ∧ vfValue d = (gammaMapValue jac p).val

variable {A : VFObject (M := M) S n} {B : DefSet (rawMixedSpace (M := M) n A.labels) S}
variable (C : UnaryChart A B)

/-- The graph fibres of a unary chart: its range over a label is the fibre of `B`. -/
theorem UnaryChart.range_eq (u v : Fin A.labels → RVInfinity M) :
    graphFibreRange C.map u v = if u = v then vfFibre B.carrier u else ∅ := by
  ext b
  split_ifs with h
  · subst h
    constructor
    · rintro ⟨a, hab⟩
      obtain ⟨ha, hFa, -⟩ := (chartMap_graphFibre C.map C.F C.map_val u u a b).mp hab
      have hq := (C.map ⟨(a, u), ha⟩).property
      rw [C.map_val] at hq
      show (b, u) ∈ B.carrier
      rw [← hFa]
      exact hq
    · intro hb
      obtain ⟨p, hp⟩ := C.bijective.2 ⟨(b, u), hb⟩
      have hv := congrArg Subtype.val hp
      rw [C.map_val] at hv
      have h1 : C.F p.val.1 = b := (Prod.mk.inj hv).1
      have h2 : p.val.2 = u := (Prod.mk.inj hv).2
      refine ⟨p.val.1, (chartMap_graphFibre C.map C.F C.map_val u u p.val.1 b).mpr ⟨?_, h1, rfl⟩⟩
      have hp' := p.property
      rw [show p.val = (p.val.1, u) from Prod.ext rfl h2] at hp'
      exact hp'
  · constructor
    · rintro ⟨a, hab⟩
      exact (h ((chartMap_graphFibre C.map C.F C.map_val u v a b).mp hab).2.2).elim
    · intro hb
      exact hb.elim

/-- A unary chart is continuous on its graph fibres. -/
theorem UnaryChart.continuousOnGraphFibres : ContinuousOnGraphFibres (G := G) C.map := by
  intro u v
  by_cases h : u = v
  · subst h
    have hsrc : graphFibreSource C.map u u = vfFibre A.carrier.carrier u := by
      simp only [chartMap_source C.map C.F C.map_val, ite_true]
    rw [hsrc]
    refine (C.continuous u).congr (fun a ha => ?_)
    have hs : a ∈ graphFibreSource C.map u u := hsrc ▸ ha
    exact ((chartMap_graphFibre C.map C.F C.map_val u u a _).mp (graphFibreMap_graph C.map u u hs)).2.1.symm
  · have hsrc : graphFibreSource C.map u v = ∅ := by
      simp only [chartMap_source C.map C.F C.map_val, h, ite_false]
    rw [hsrc]
    exact continuousOn_empty _

theorem UnaryChart.unaryAt : n = 0 ∨ ∃ i : Fin n, VFUnaryRelativeAt C.map i :=
  Or.inr ⟨C.coord, fun p j hj => by
    have h := congrArg (fun q : Mixed M n A.labels => q.1 j) (C.map_val p)
    exact h.trans (C.unary p.val.1 j hj)⟩

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include C h00 hc hκ hs hv in
/-- The target of a unary chart is proper invariant. -/
theorem UnaryChart.target_proper : ProperInvariant S B.carrier := by
  obtain ⟨δ, hδ⟩ := A.proper.rvBounded
  refine (lemma_6_5 h00 hc hκ hs hv B.carrier B.definable C.bounded ⟨δ, fun q hq i => ?_⟩).mpr
    (fun t => C.target_clopen t)
  obtain ⟨p, hp⟩ := C.bijective.2 ⟨q, hq⟩
  have hv' := congrArg Subtype.val hp
  rw [C.map_val] at hv'
  have h2 : p.val.2 = q.2 := (Prod.mk.inj hv').2
  have := hδ p.val p.property i
  rwa [h2] at this

include h00 hc hκ hs hv hsmall hΓ in
/-- **A unary chart is a proper covariant homeomorphism.** -/
theorem UnaryChart.home : ProperCovariantHomeomorphism (G := G) C.map := by
  have hB := C.target_proper h00 hc hκ hs hv
  have hcont := C.continuousOnGraphFibres (G := G)
  have hcov := properCovariant_of_clopen_ranges h00 hc hκ hs hv C.map A.proper hB hcont
    (fun u v => by
      rw [chartMap_source C.map C.F C.map_val]
      split_ifs
      · exact (A.proper.clopen_fibres hv u).isOpen
      · exact isOpen_empty)
    (fun u v => by
      rw [C.range_eq]
      split_ifs with h
      · exact C.target_clopen u
      · exact isClopen_empty)
  exact properHomeomorphism_of_properCovariant h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ C.map hcov
    C.bijective hcont

include h00 hc hκ hs hv in
/-- The form `ω_A / jac` is covariant on `A`. -/
theorem UnaryChart.srcCovariant : ∀ t : Fin A.labels → RVInfinity M, ∃ α : Fin n → Gamma M,
    NamedRadii S t α ∧ ∀ x y (hx : (x, t) ∈ A.carrier.carrier) (hy : (y, t) ∈ A.carrier.carrier),
      Congruent α x y → gammaMapValue (gammaMapDiv hc A.form C.jac) ⟨(x, t), hx⟩ =
        gammaMapValue (gammaMapDiv hc A.form C.jac) ⟨(y, t), hy⟩ := by
  refine DiamondIntegral.Section6.TransportedForms.covariant_of_locallyConstant (G := G) h00 hc hκ hs hv
    A.carrier A.proper _ (fun t x hx => ?_)
  obtain ⟨ρ₁, h₁⟩ := DiamondIntegral.Section6.DiamondTransport.locallyConstant
    (DiamondIntegral.Section6.DiamondTransport.ofObject A) ⟨(x, t), hx⟩
  obtain ⟨ρ₂, h₂⟩ := C.jac_loc ⟨(x, t), hx⟩
  refine ⟨max ρ₁ ρ₂, fun y hy hxy => ?_⟩
  have c₁ : Congruent (fun _ => ρ₁) x y := fun i => lt_of_le_of_lt (le_max_left _ _) (hxy i)
  have c₂ : Congruent (fun _ => ρ₂) x y := fun i => lt_of_le_of_lt (le_max_right _ _) (hxy i)
  have e₁ := h₁ ⟨(y, t), hy⟩ rfl c₁
  have e₂ := h₂ ⟨(y, t), hy⟩ rfl c₂
  show gammaMapValue A.form ⟨(x, t), hx⟩ / gammaMapValue C.jac ⟨(x, t), hx⟩ =
    gammaMapValue A.form ⟨(y, t), hy⟩ / gammaMapValue C.jac ⟨(y, t), hy⟩
  exact (congrArg₂ (· / ·) e₁ e₂).symm

/-- The object structure on the carrier of `A` with the form `ω_A / jac`. -/
def UnaryChart.srcOn : DiamondIntegral.Section6.DiamondTransport.ObjOn A.carrier where
  form := gammaMapDiv hc A.form C.jac
  proper := A.proper
  formCovariant := C.srcCovariant (G := G) h00 hc hκ hs hv
  finiteRV := A.finiteRV

/-- The object structure on `B`: the form `ω_A / jac` transported along the chart. -/
def UnaryChart.targetOn : DiamondIntegral.Section6.DiamondTransport.ObjOn B :=
  DiamondIntegral.Section6.DiamondTransport.transport h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ
    (C.srcOn (G := G) h00 hc hκ hs hv) C.map (C.home (G := G) h00 hc hκ hs hv hsmall hΓ) C.unaryAt

/-- **The image object** of a unary chart. -/
def UnaryChart.target : VFObject (M := M) S n := (C.targetOn (G := G) h00 hc hκ hs hv hsmall hΓ).obj

/-- The form of the image at `F x` is `ω_A(x) / jac(x)`. -/
theorem UnaryChart.target_form (p : A.carrier) :
    gammaMapValue (C.target (G := G) h00 hc hκ hs hv hsmall hΓ).form (C.map p) =
      gammaMapValue A.form p / gammaMapValue C.jac p := by
  show gammaMapValue (DiamondIntegral.Section6.DiamondTransport.transport h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ
    (C.srcOn (G := G) h00 hc hκ hs hv) C.map (C.home (G := G) h00 hc hκ hs hv hsmall hΓ) C.unaryAt).form
      (C.map p) = _
  rw [DiamondIntegral.Section6.DiamondTransport.transport_form]
  rfl

/-- The carrier of the image is `B`. -/
theorem UnaryChart.target_carrier :
    (C.target (G := G) h00 hc hκ hs hv hsmall hΓ).carrier = B := rfl

/-- The fixed coordinates have identity rows. -/
theorem UnaryChart.partial_fixed (a : Fin n → VF M) (k l : Fin n) (hk : k ≠ C.coord) :
    HasVFPartialAt C.F a l k ((1 : Matrix (Fin n) (Fin n) (VF M)) k l) := by
  intro ε
  refine ⟨1, fun t ht _ => ?_⟩
  have he : C.F (a + Pi.single l t) k - C.F a k - (1 : Matrix (Fin n) (Fin n) (VF M)) k l * t = 0 := by
    rw [C.unary _ k hk, C.unary _ k hk, Pi.add_apply]
    by_cases hkl : k = l
    · subst hkl
      simp
    · simp [hkl, Matrix.one_apply_ne hkl]
  rw [he, map_zero]
  exact value_lt_infinity (mul_ne_zero (finiteValue_ne_zero ε)
    (fun he => ht ((vfValue_eq_zero_iff t).mp he)))

/-- The derivative of a unary chart at a point where the active partial derivative is `d`
has determinant `d`. -/
theorem UnaryChart.det_eq (p : A.carrier) {L : (Fin n → VF M) →ₗ[VF M] (Fin n → VF M)}
    (hL : HasMixedVFDerivativeAt C.map p L) {d : VF M} (hd : HasVFPartialAt C.F p.val.1 C.coord C.coord d) :
    (LinearMap.toMatrix' L).det = d := by
  obtain ⟨F', ⟨ρ, hρ⟩, hF'⟩ := hL
  have hagree : ∀ x ∈ vfBall p.val.1 ρ, F' x = C.F x := by
    intro x hx
    obtain ⟨hxA, he⟩ := hρ x hx
    rw [C.map_val] at he
    exact ((Prod.mk.inj he).1).symm
  have hRows : ∀ k ≠ C.coord, ∀ l, LinearMap.toMatrix' L k l = (1 : Matrix (Fin n) (Fin n) (VF M)) k l := by
    intro k hk l
    apply (hF'.hasPartialAt l k).unique
    have hid := C.partial_fixed p.val.1 k l hk
    exact hid.congr_on_vfBall (fun x hx => (hagree x hx).symm)
  rw [DiamondIntegral.Section6.determinant_eq_active_of_fixed_rows _ C.coord hRows]
  exact (hF'.hasPartialAt C.coord C.coord).unique (hd.congr_on_vfBall (fun x hx => (hagree x hx).symm))

/-- **Unary charts are morphisms**: `A` is isomorphic to the image, whose form at `F x` is
`ω_A(x) / jac(x)`. -/
theorem UnaryChart.iso : Isomorphic G A (C.target (G := G) h00 hc hκ hs hv hsmall hΓ) := by
  have : CharZero (VF M) := vf_charZero_of_model00 h00
  obtain ⟨K, -⟩ := DiamondIntegral.Section6.DiamondGroupoid.morphism_of_step (G := G) h00 hc hs hsmall
    (A := A) (B := C.target (G := G) h00 hc hκ hs hv hsmall hΓ) C.map
    (C.home (G := G) h00 hc hκ hs hv hsmall hΓ) C.unaryAt (fun p hp => by
      obtain ⟨L, hL⟩ := mixedDifferentiableAt_of_independent hc hκ.le hs hsmall hv C.map p hp
      obtain ⟨d, hd, hdv⟩ := C.partial_deriv p hp
      refine ⟨L, hL, ?_⟩
      rw [C.det_eq p hL hd, hdv, C.target_form (G := G) h00 hc hκ hs hv hsmall hΓ p, div_div_cancel])
  exact ⟨K⟩

/-- **The class of the image is the class of `A`.** -/
theorem UnaryChart.cls_target :
    cls hc (C.target (G := G) h00 hc hκ hs hv hsmall hΓ) = (cls hc A : KD hc G S) :=
  (DiamondIntegral.Section7.DiamondRing.ringClass_iso G hc _
    (C.iso (G := G) h00 hc hκ hs hv hsmall hΓ)).symm

end FourierSection2.Bounded
