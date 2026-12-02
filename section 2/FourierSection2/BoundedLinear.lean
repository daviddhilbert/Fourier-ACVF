import FourierSection2.BoundedTranslations
import «section 6».DiamondTransport
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Chart maps are proper covariant homeomorphisms (towards linear changes of variables)

A **chart map** between proper invariant sets with the same labels is a definable map of the form
`(x, t) ↦ (F x, t)`, where `F : VFⁿ → VFⁿ` is a homeomorphism (continuous, with a continuous
two-sided inverse). `chartMap_home`: a surjective chart map is a proper covariant homeomorphism.

This is the common part of diamond's `labelMap_home` and `rvLabelTranslation_properHomeomorphism`.
It applies to every invertible affine map of `VFⁿ`: finite-dimensional linear maps over the valued
field are continuous. It is the first step towards scalings and shears as morphisms of
`μ_Γ VF^⋄`, and through them towards the commutativity of products of objects up to isomorphism.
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
variable {S : Set M} {n r : ℕ}
variable {A B : DefSet (rawMixedSpace (M := M) n r) S}

section ChartMap

variable (f : Map A B) (F Finv : (Fin n → VF M) → (Fin n → VF M))
variable (hf : ∀ p : A, (f p).val = (F p.val.1, p.val.2))

include hf in
omit [M ⊨ Axioms.ACVF] in
theorem chartMap_graphFibre (u v : Fin r → RVInfinity M) (a b : Fin n → VF M) :
    graphFibre f u v a b ↔ (a, u) ∈ A.carrier ∧ F a = b ∧ u = v := by
  constructor
  · rintro ⟨p, hp, hfp⟩
    have h := hf p
    rw [hp] at h
    rw [h] at hfp
    exact ⟨hp ▸ p.property, congrArg Prod.fst hfp, congrArg Prod.snd hfp⟩
  · rintro ⟨ha, rfl, rfl⟩
    exact ⟨⟨(a, u), ha⟩, rfl, hf _⟩

include hf in
omit [M ⊨ Axioms.ACVF] in
theorem chartMap_source (u v : Fin r → RVInfinity M) :
    graphFibreSource f u v = if u = v then vfFibre A.carrier u else ∅ := by
  ext a
  split_ifs with h
  · constructor
    · rintro ⟨b, hb⟩
      exact ((chartMap_graphFibre f F hf u v a b).mp hb).1
    · intro ha
      exact ⟨F a, (chartMap_graphFibre f F hf u v a (F a)).mpr ⟨ha, rfl, h⟩⟩
  · constructor
    · rintro ⟨b, hb⟩
      exact (h ((chartMap_graphFibre f F hf u v a b).mp hb).2.2).elim
    · intro ha
      exact ha.elim

include hf in
omit [M ⊨ Axioms.ACVF] in
theorem chartMap_range (hl : ∀ x, Finv (F x) = x) (hr : ∀ y, F (Finv y) = y)
    (u v : Fin r → RVInfinity M) :
    graphFibreRange f u v = if u = v then Finv ⁻¹' vfFibre A.carrier u else ∅ := by
  ext b
  split_ifs with h
  · constructor
    · rintro ⟨a, hab⟩
      obtain ⟨ha, rfl, -⟩ := (chartMap_graphFibre f F hf u v a b).mp hab
      show (Finv (F a), u) ∈ A.carrier
      rw [hl]
      exact ha
    · intro hb
      exact ⟨Finv b, (chartMap_graphFibre f F hf u v (Finv b) b).mpr ⟨hb, hr b, h⟩⟩
  · constructor
    · rintro ⟨a, hab⟩
      exact (h ((chartMap_graphFibre f F hf u v a b).mp hab).2.2).elim
    · intro hb
      exact hb.elim

include hf in
theorem chartMap_continuous (hF : Continuous F) : ContinuousOnGraphFibres (G := G) f := by
  intro u v
  apply hF.continuousOn.congr
  intro a ha
  have h := graphFibreMap_graph f u v ha
  exact ((chartMap_graphFibre f F hf u v a _).mp h).2.1.symm

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include hf h00 hc hκ hs hv hsmall hΓ in
/-- **Chart maps are proper covariant homeomorphisms.** -/
theorem chartMap_home (hA : ProperInvariant S A.carrier) (hB : ProperInvariant S B.carrier)
    (hF : Continuous F) (hFinv : Continuous Finv) (hl : ∀ x, Finv (F x) = x)
    (hr : ∀ y, F (Finv y) = y) (hsurj : Function.Surjective f) :
    ProperCovariantHomeomorphism (G := G) f := by
  have hbij : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, hsurj⟩
    have h := congrArg Subtype.val hpq
    rw [hf p, hf q] at h
    have h1 : p.val.1 = q.val.1 := by
      have := congrArg Finv (Prod.mk.inj h).1
      rwa [hl, hl] at this
    have h2 : p.val.2 = q.val.2 := (Prod.mk.inj h).2
    exact Subtype.ext (Prod.ext h1 h2)
  have hcont := chartMap_continuous (G := G) f F hf hF
  have hcov := properCovariant_of_clopen_ranges h00 hc hκ hs hv f hA hB hcont
    (fun u v => by
      rw [chartMap_source f F hf]
      split_ifs
      · exact (hA.clopen_fibres hv u).isOpen
      · exact isOpen_empty)
    (fun u v => by
      rw [chartMap_range f F Finv hf hl hr]
      split_ifs
      · exact (hA.clopen_fibres hv u).preimage hFinv
      · exact isClopen_empty)
  exact properHomeomorphism_of_properCovariant h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ f hcov hbij hcont

end ChartMap

/-! ### Affine chart maps are morphisms -/

section Affine

/-- The data of a definable affine map `(x, t) ↦ (L x + b, t)` from an object `A` onto a
definable set `B`, moving one coordinate only. -/
structure AffineChart (A : VFObject (M := M) S n) (B : DefSet (rawMixedSpace (M := M) n A.labels) S) where
  /-- The definable map. -/
  map : Map A.carrier B
  /-- The linear part. -/
  lin : (Fin n → VF M) ≃ₗ[VF M] (Fin n → VF M)
  /-- The translation part. -/
  shift : Fin n → VF M
  map_val : ∀ p : A.carrier, (map p).val = (lin p.val.1 + shift, p.val.2)
  surjective : Function.Surjective map
  bounded : VFBounded B.carrier
  /-- The coordinate that moves. -/
  coord : Fin n
  unary : ∀ (x : Fin n → VF M) (j : Fin n), j ≠ coord → (lin x + shift) j = x j
  /-- The value of the determinant. -/
  jac : Gamma M
  jac_named : GammaNamed S jac
  det : vfValue (LinearMap.toMatrix' lin.toLinearMap).det = jac.val

variable {A : VFObject (M := M) S n} {B : DefSet (rawMixedSpace (M := M) n A.labels) S}
variable (C : AffineChart A B)

/-- The inverse of the affine map on `VFⁿ`. -/
def AffineChart.inv (y : Fin n → VF M) : Fin n → VF M := C.lin.symm (y - C.shift)

theorem AffineChart.inv_apply (x : Fin n → VF M) : C.inv (C.lin x + C.shift) = x := by
  rw [AffineChart.inv, add_sub_cancel_right, LinearEquiv.symm_apply_apply]

theorem AffineChart.apply_inv (y : Fin n → VF M) : C.lin (C.inv y) + C.shift = y := by
  rw [AffineChart.inv, LinearEquiv.apply_symm_apply, sub_add_cancel]

theorem AffineChart.continuous : Continuous fun x : Fin n → VF M => C.lin x + C.shift :=
  (LinearMap.continuous_on_pi C.lin.toLinearMap).add continuous_const

theorem AffineChart.continuous_inv : Continuous C.inv :=
  (LinearMap.continuous_on_pi C.lin.symm.toLinearMap).comp (continuous_id.sub continuous_const)

theorem AffineChart.mem_target (y : Fin n → VF M) (t : Fin A.labels → RVInfinity M) :
    (y, t) ∈ B.carrier ↔ (C.inv y, t) ∈ A.carrier.carrier := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := C.surjective ⟨(y, t), h⟩
    have hv := congrArg Subtype.val hp
    rw [C.map_val] at hv
    have h1 : C.lin p.val.1 + C.shift = y := (Prod.mk.inj hv).1
    have h2 : p.val.2 = t := (Prod.mk.inj hv).2
    rw [← h1, ← h2, C.inv_apply]
    exact p.property
  · intro h
    have hq := (C.map ⟨(C.inv y, t), h⟩).property
    rw [C.map_val] at hq
    have he : (C.lin (C.inv y) + C.shift, t) = (y, t) := by rw [C.apply_inv]
    exact he ▸ hq

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include C h00 hc hκ hs hv in
theorem AffineChart.target_proper : ProperInvariant S B.carrier := by
  obtain ⟨δ, hδ⟩ := A.proper.rvBounded
  refine (lemma_6_5 h00 hc hκ hs hv B.carrier B.definable C.bounded ⟨δ, fun q hq i => ?_⟩).mpr
    (fun t => ?_)
  · exact hδ _ ((C.mem_target q.1 q.2).mp hq) i
  · have he : vfFibre B.carrier t = C.inv ⁻¹' vfFibre A.carrier.carrier t := by
      ext y
      exact C.mem_target y t
    rw [he]
    exact (A.proper.clopen_fibres hv t).preimage C.continuous_inv

include h00 hc hκ hs hv hsmall hΓ in
theorem AffineChart.home : ProperCovariantHomeomorphism (G := G) C.map :=
  chartMap_home C.map (fun x => C.lin x + C.shift) C.inv C.map_val h00 hc hκ hs hv hsmall hΓ A.proper
    (C.target_proper h00 hc hκ hs hv) C.continuous C.continuous_inv C.inv_apply C.apply_inv C.surjective

theorem AffineChart.unaryAt : n = 0 ∨ ∃ i : Fin n, VFUnaryRelativeAt C.map i :=
  Or.inr ⟨C.coord, fun p j hj => by
    have h := congrArg (fun q : Mixed M n A.labels => q.1 j) (C.map_val p)
    exact h.trans (C.unary p.val.1 j hj)⟩

/-- The object structure on the target: the form of `A`, transported and divided by the value of
the determinant. -/
def AffineChart.targetOn : DiamondIntegral.Section6.DiamondTransport.ObjOn B :=
  let Y := DiamondIntegral.Section6.DiamondTransport.transport h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ
    (DiamondIntegral.Section6.DiamondTransport.ofObject A) C.map
    (C.home h00 hc hκ hs hv hsmall hΓ) C.unaryAt
  { form := gammaMapDiv hc Y.form (constantPresentedMap B C.jac (gamma_named_singleton C.jac C.jac_named))
    proper := Y.proper
    formCovariant := fun t => by
      obtain ⟨α, hα, h⟩ := Y.formCovariant t
      exact ⟨α, hα, fun x y hx hy hxy => congrArg (fun g : Gamma M => g / C.jac) (h x y hx hy hxy)⟩
    finiteRV := Y.finiteRV }

/-- **The image object** of an affine chart. -/
def AffineChart.target : VFObject (M := M) S n := (C.targetOn h00 hc hκ hs hv hsmall hΓ).obj

theorem AffineChart.target_form (p : A.carrier) :
    gammaMapValue (C.target h00 hc hκ hs hv hsmall hΓ).form (C.map p) = gammaMapValue A.form p / C.jac := by
  show gammaMapValue (DiamondIntegral.Section6.DiamondTransport.transport h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ
    (DiamondIntegral.Section6.DiamondTransport.ofObject A) C.map
    (C.home h00 hc hκ hs hv hsmall hΓ) C.unaryAt).form (C.map p) / C.jac = _
  rw [DiamondIntegral.Section6.DiamondTransport.transport_form]
  rfl

/-- **Affine chart maps are morphisms**: `A` is isomorphic to its image, whose form is the form
of `A` divided by the value of the determinant. -/
theorem AffineChart.iso : Isomorphic G A (C.target h00 hc hκ hs hv hsmall hΓ) := by
  obtain ⟨K, -⟩ := DiamondIntegral.Section6.DiamondGroupoid.morphism_of_step (G := G) h00 hc hs hsmall
    (A := A) (B := C.target h00 hc hκ hs hv hsmall hΓ) C.map (C.home h00 hc hκ hs hv hsmall hΓ)
    C.unaryAt (fun p _ => by
      obtain ⟨ρ, hρ⟩ := exists_vfBall_subset_nhds hv p.val.1
        ((A.proper.clopen_fibres hv p.val.2).isOpen.mem_nhds p.property)
      refine ⟨C.lin.toLinearMap, ⟨fun x => C.lin x + C.shift, ⟨ρ, fun x hx => ⟨hρ hx, ?_⟩⟩,
        hasVFDerivativeAt_affine C.lin.toLinearMap C.shift p.val.1⟩, ?_⟩
      · rw [C.map_val]
        exact Prod.ext rfl (Prod.mk.inj (C.map_val p)).2.symm
      · rw [C.det, C.target_form h00 hc hκ hs hv hsmall hΓ p, div_div_cancel])
  exact ⟨K⟩

/-- The form of the image at an arbitrary point. -/
theorem AffineChart.target_form' (y : Fin n → VF M) (t : Fin A.labels → RVInfinity M)
    (h : (y, t) ∈ B.carrier) :
    gammaMapValue (C.target h00 hc hκ hs hv hsmall hΓ).form ⟨(y, t), h⟩ =
      gammaMapValue A.form ⟨(C.inv y, t), (C.mem_target y t).mp h⟩ / C.jac := by
  have he : C.map ⟨(C.inv y, t), (C.mem_target y t).mp h⟩ = ⟨(y, t), h⟩ := by
    apply Subtype.ext
    rw [C.map_val, C.apply_inv]
  rw [← he, C.target_form]

end Affine

end FourierSection2.Bounded
