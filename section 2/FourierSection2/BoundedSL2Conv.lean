import FourierSection2.BoundedPullback
import FourierSection2.BoundedUnaryFun

/-!
# The integrand of the convolution on `SL₂`

Functions on `G = SL₂` are functions on `VF³` in the coordinates `Ψ` (`BoundedSL2Psi`), with the Haar form `0`.
For terms `X` of degree `k` and `Y` of degree `l` of representatives of `f`, `g`, lying over the bounded
regions `G_{N₁}`, `G_{N₂}`, **the integrand** `convObj X Y` is the object of the points `(a, x, z, z', t, t')`
with `(x, z, t) ∈ X` and `(μ(a, x), z', t') ∈ Y` (`μ(a, x) = a x⁻¹`), with the product form: a representative of
degree `k + l` on `VF⁶ = G × G`, whose fibre at `(a, x)` is `X_x × Y_{a x⁻¹}` (`fibre_convObj`), so whose value is
**`f(x) g(a x⁻¹)`** (`valueAt_convObj`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct DiamondIntegral.Section6.DiamondGrothendieck
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-! ### The regions `G_N` -/

theorem gDom_invariant (N : Gamma M) : AlphaInvariant (fun _ : Fin 3 => N) (GDom N) := by
  have key : ∀ p q : Fin 3 → VF M, Congruent (fun _ => N) p q → p ∈ GDom N → q ∈ GDom N := by
    rintro p q hpq (h | h)
    · exact Or.inl ((vfValue_eq_of_close h (hpq 0)).symm ▸ h)
    · exact Or.inr ((vfValue_eq_of_close h (hpq 1)).symm ▸ h)
  exact fun p q hpq => ⟨key p q hpq, key q p hpq.symm⟩

theorem gDom_clopen (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) (N : Gamma M) :
    IsClopen (GDom N) := (gDom_invariant N).isClopen hv

theorem gDom_definable {S : Set M} {N : Gamma M} (hN : GammaNamed S N) : S.Definable LRV (vfValues '' GDom N) := by
  have hD := openDiscSet_definable hN
  have h0 := hD.compl.preimage_comp (fun _ : Fin 1 => (0 : Fin 3))
  have h1 := hD.compl.preimage_comp (fun _ : Fin 1 => (1 : Fin 3))
  have hU := SpecialTransformations.Section8.vfRawUniverse_definable S 3
  convert hU.inter (h0.union h1) using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => (x i).property, ?_⟩
    rcases hx with hx | hx
    · refine Or.inl ?_
      rintro ⟨a, ha, hae⟩
      have : a 0 = x 0 := Subtype.ext (congrFun hae 0)
      exact absurd hx (not_le.mpr (this ▸ ha))
    · refine Or.inr ?_
      rintro ⟨a, ha, hae⟩
      have : a 0 = x 1 := Subtype.ext (congrFun hae 0)
      exact absurd hx (not_le.mpr (this ▸ ha))
  · rintro ⟨hVF, h0' | h1'⟩
    · let x : Fin 3 → VF M := fun i => ⟨z i, hVF i⟩
      refine ⟨x, Or.inl ?_, rfl⟩
      by_contra hlt
      exact h0' ⟨fun _ => x 0, lt_of_not_ge hlt, rfl⟩
    · let x : Fin 3 → VF M := fun i => ⟨z i, hVF i⟩
      refine ⟨x, Or.inr ?_, rfl⟩
      by_contra hlt
      exact h1' ⟨fun _ => x 1, lt_of_not_ge hlt, rfl⟩

/-! ### Restriction of a term to the points over a clopen definable set -/

section Restrict

variable {S : Set M} {n k : ℕ}

omit [M ⊨ Axioms.ACVF] in
/-- The first `n` coordinates. -/
def headPt (w : Fin (n + k) → VF M) : Fin n → VF M := fun j => w (Fin.castAdd k j)

theorem mixed_head_definable {A : Set (Fin n → VF M)} (hA : S.Definable LRV (vfValues '' A)) (r : ℕ) :
    (rawMixedSpace (M := M) (n + k) r).Definable S {q : Mixed M (n + k) r | headPt q.1 ∈ A} := by
  have h := hA.preimage_comp (fun j : Fin n => (Sum.inl (Fin.castAdd k j) : Fin (n + k) ⊕ Fin r))
  have hd := (rawMixedSpace (M := M) (n + k) r).definable_domain S
  show S.Definable LRV ((rawMixedSpace (M := M) (n + k) r).preimage _)
  convert hd.inter h using 1
  ext z
  constructor
  · rintro ⟨hz, hp⟩
    refine ⟨hz, headPt ((rawMixedSpace (M := M) (n + k) r).decode ⟨z, hz⟩).1, hp, ?_⟩
    have he := mixedValues_decode (M := M) ⟨z, hz⟩
    funext j
    exact congrFun he (Sum.inl (Fin.castAdd k j))
  · rintro ⟨hz, x, hx, hxz⟩
    refine ⟨hz, ?_⟩
    have he := mixedValues_decode (M := M) ⟨z, hz⟩
    have hp : headPt ((rawMixedSpace (M := M) (n + k) r).decode ⟨z, hz⟩).1 = x := by
      apply vfValues_injective
      rw [hxz]
      funext j
      exact congrFun he (Sum.inl (Fin.castAdd k j))
    show headPt ((rawMixedSpace (M := M) (n + k) r).decode ⟨z, hz⟩).1 ∈ A
    rw [hp]
    exact hx

/-- The points of a term over `A`. -/
def restrictSet (A : Set (Fin n → VF M)) (hA : S.Definable LRV (vfValues '' A)) (X : VFObject (M := M) S (n + k)) :
    DefSet (rawMixedSpace (M := M) (n + k) X.labels) S :=
  ⟨X.carrier.carrier ∩ {q | headPt q.1 ∈ A},
    Space.Definable.inter _ X.carrier.definable (mixed_head_definable hA X.labels)⟩

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hc hκ hs hv in
theorem restrictSet_proper (A : Set (Fin n → VF M)) (hA : S.Definable LRV (vfValues '' A))
    (hAc : IsClopen A) (X : VFObject (M := M) S (n + k)) : ProperInvariant S (restrictSet A hA X).carrier := by
  obtain ⟨γ, hγ⟩ := X.proper.vfBounded
  obtain ⟨δ, hδ⟩ := X.proper.rvBounded
  refine (lemma_6_5 h00 hc hκ hs hv _ (restrictSet A hA X).definable ⟨γ, fun q hq => hγ q hq.1⟩
    ⟨δ, fun q hq => hδ q hq.1⟩).mpr (fun t => ?_)
  have he : vfFibre (restrictSet A hA X).carrier t = vfFibre X.carrier.carrier t ∩ headPt ⁻¹' A := rfl
  rw [he]
  exact (X.proper.clopen_fibres hv t).inter (hAc.preimage (continuous_pi (fun _ => continuous_apply _)))

/-- **The restriction of a term** to the points over a clopen definable set. -/
def restrictTo (A : Set (Fin n → VF M)) (hA : S.Definable LRV (vfValues '' A)) (hAc : IsClopen A)
    (X : VFObject (M := M) S (n + k)) : VFObject (M := M) S (n + k) :=
  restrictObject X (restrictSet A hA X) Set.inter_subset_left (restrictSet_proper h00 hc hκ hs hv A hA hAc X)

theorem restrictTo_inside (A : Set (Fin n → VF M)) (hA : S.Definable LRV (vfValues '' A)) (hAc : IsClopen A)
    (X : VFObject (M := M) S (n + k)) :
    ∀ q ∈ (restrictTo h00 hc hκ hs hv A hA hAc X).carrier.carrier, headPt q.1 ∈ A := fun _ hq => hq.2

theorem mem_restrictTo (A : Set (Fin n → VF M)) (hA : S.Definable LRV (vfValues '' A)) (hAc : IsClopen A)
    (X : VFObject (M := M) S (n + k)) (q : Mixed M (n + k) X.labels) :
    q ∈ (restrictTo h00 hc hκ hs hv A hA hAc X).carrier.carrier ↔ q ∈ X.carrier.carrier ∧ headPt q.1 ∈ A :=
  Iff.rfl

end Restrict

/-! ### The pull map of the convolution -/

section Integrand

variable {S : Set M} {k l : ℕ}

omit [M ⊨ Axioms.ACVF] in
/-- `a`, `x`, `z`, `z'` in a point `(a, x, z, z')` of `VF^{6 + k + l}`. -/
def aOf (w : Fin ((3 + 3) + (k + l)) → VF M) : Fin 3 → VF M := fun i => w (Fin.castAdd (k + l) (Fin.castAdd 3 i))
omit [M ⊨ Axioms.ACVF] in
def xOf (w : Fin ((3 + 3) + (k + l)) → VF M) : Fin 3 → VF M := fun i => w (Fin.castAdd (k + l) (Fin.natAdd 3 i))
omit [M ⊨ Axioms.ACVF] in
def zOf (w : Fin ((3 + 3) + (k + l)) → VF M) : Fin k → VF M := fun i => w (Fin.natAdd (3 + 3) (Fin.castAdd l i))
omit [M ⊨ Axioms.ACVF] in
def zOf' (w : Fin ((3 + 3) + (k + l)) → VF M) : Fin l → VF M := fun i => w (Fin.natAdd (3 + 3) (Fin.natAdd k i))

omit [M ⊨ Axioms.ACVF] in
theorem append_aOf_xOf (w : Fin ((3 + 3) + (k + l)) → VF M) :
    Fin.append (aOf w) (xOf w) = fun j => w (Fin.castAdd (k + l) j) :=
  Fin.append_castAdd_natAdd (f := fun j => w (Fin.castAdd (k + l) j))

/-- **The map `(a, x, z, z') ↦ ((x, z), (μ(a, x), z'))`.** -/
def thetaC (w : Fin ((3 + 3) + (k + l)) → VF M) : Fin ((3 + k) + (3 + l)) → VF M :=
  Fin.append (Fin.append (xOf w) (zOf w)) (Fin.append (mu (aOf w) (xOf w)) (zOf' w))

/-- Its codes. -/
def thetaCodes (z : Fin ((3 + 3) + (k + l)) → M) : Fin ((3 + k) + (3 + l)) → M :=
  Fin.append (Fin.append (fun i => z (Fin.castAdd (k + l) (Fin.natAdd 3 i)))
      (fun i => z (Fin.natAdd (3 + 3) (Fin.castAdd l i))))
    (Fin.append (fun i => (muE i).code (fun j => z (Fin.castAdd (k + l) j)))
      (fun i => z (Fin.natAdd (3 + 3) (Fin.natAdd k i))))

theorem thetaCodes_def : S.DefinableMap LRV (thetaCodes (M := M) (k := k) (l := l)) := by
  intro j
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j1
    · simp only [thetaCodes, Fin.append_left]
      exact Set.DefinableFun.proj LRV
    · simp only [thetaCodes, Fin.append_left, Fin.append_right]
      exact Set.DefinableFun.proj LRV
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j2
    · simp only [thetaCodes, Fin.append_right, Fin.append_left]
      exact VExpr.code_comp_definable S (muE i) _
    · simp only [thetaCodes, Fin.append_right]
      exact Set.DefinableFun.proj LRV

theorem mu_aOf_xOf (w : Fin ((3 + 3) + (k + l)) → VF M) (i : Fin 3) :
    mu (aOf w) (xOf w) i = (muE i).eval (fun j => w (Fin.castAdd (k + l) j)) := by
  rw [mu, append_aOf_xOf]

theorem thetaCodes_eq (w : Fin ((3 + 3) + (k + l)) → VF M) : thetaCodes (vfValues w) = vfValues (thetaC w) := by
  funext j
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j1
    · simp only [thetaCodes, thetaC, Fin.append_left, vfValues, xOf]
    · simp only [thetaCodes, thetaC, Fin.append_left, Fin.append_right, vfValues, zOf]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j2
    · simp only [thetaCodes, thetaC, Fin.append_right, Fin.append_left, vfValues]
      rw [mu_aOf_xOf]
      exact VExpr.code_vfValues (muE i) (fun j => w (Fin.castAdd (k + l) j))
    · simp only [thetaCodes, thetaC, Fin.append_right, vfValues, zOf']

/-- **The pull map of the convolution.** -/
def convPull (S : Set M) (k l : ℕ) : PullMap (M := M) S ((3 + 3) + (k + l)) ((3 + k) + (3 + l)) where
  θ := thetaC
  codes := thetaCodes
  codes_def := thetaCodes_def
  codes_eq := thetaCodes_eq

theorem thetaC_left (w : Fin ((3 + 3) + (k + l)) → VF M) :
    (fun j => thetaC w (Fin.castAdd (3 + l) j)) = Fin.append (xOf w) (zOf w) := by
  funext j
  simp only [thetaC, Fin.append_left]

theorem thetaC_right (w : Fin ((3 + 3) + (k + l)) → VF M) :
    (fun j => thetaC w (Fin.natAdd (3 + k) j)) = Fin.append (mu (aOf w) (xOf w)) (zOf' w) := by
  funext j
  simp only [thetaC, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem headPt_append {n m : ℕ} (x : Fin n → VF M) (z : Fin m → VF M) : headPt (Fin.append x z) = x := by
  funext j
  simp [headPt, Fin.append_left]

omit [M ⊨ Axioms.ACVF] in
theorem aOf_append (a x : Fin 3 → VF M) (zz : Fin (k + l) → VF M) : aOf (Fin.append (Fin.append a x) zz) = a := by
  funext i
  simp [aOf, Fin.append_left]

omit [M ⊨ Axioms.ACVF] in
theorem xOf_append (a x : Fin 3 → VF M) (zz : Fin (k + l) → VF M) : xOf (Fin.append (Fin.append a x) zz) = x := by
  funext i
  simp only [xOf, Fin.append_left, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem zOf_append (a x : Fin 3 → VF M) (zz : Fin (k + l) → VF M) :
    zOf (Fin.append (Fin.append a x) zz) = fun i => zz (Fin.castAdd l i) := by
  funext i
  simp only [zOf, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem zOf'_append (a x : Fin 3 → VF M) (zz : Fin (k + l) → VF M) :
    zOf' (Fin.append (Fin.append a x) zz) = fun i => zz (Fin.natAdd k i) := by
  funext i
  simp only [zOf', Fin.append_right]

variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hv in
theorem continuousAt_thetaC (w : Fin ((3 + 3) + (k + l)) → VF M) (ha : OffLine (aOf w)) (hx : OffLine (xOf w)) :
    ContinuousAt (thetaC (k := k) (l := l)) w := by
  refine continuousAt_pi.mpr (fun j => ?_)
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j1
    · simp only [thetaC, Fin.append_left]
      exact (continuous_apply _).continuousAt
    · simp only [thetaC, Fin.append_left, Fin.append_right]
      exact (continuous_apply _).continuousAt
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j2
    · simp only [thetaC, Fin.append_right, Fin.append_left]
      have hc : ContinuousAt (fun w : Fin ((3 + 3) + (k + l)) → VF M => fun j => w (Fin.castAdd (k + l) j)) w :=
        (continuous_pi (fun _ => continuous_apply _)).continuousAt
      have h := (continuousAt_muE hv ha hx i).comp_of_eq hc (append_aOf_xOf w).symm
      refine h.congr (Filter.Eventually.of_forall (fun w' => ?_))
      show (muE i).eval (fun j => w' (Fin.castAdd (k + l) j)) = mu (aOf w') (xOf w') i
      rw [mu_aOf_xOf]
    · simp only [thetaC, Fin.append_right]
      exact (continuous_apply _).continuousAt

end Integrand

/-! ### The integrand object -/

section Object

variable {S : Set M} {k l : ℕ}

/-- A lower bound of the `VF`-coordinates of an object. -/
def lowB {n : ℕ} (X : VFObject (M := M) S n) : Gamma M := Classical.choose X.proper.vfBounded

theorem lowB_spec {n : ℕ} (X : VFObject (M := M) S n) :
    ∀ p ∈ X.carrier.carrier, ∀ i, (lowB X).val ≤ vfValue (p.1 i) :=
  Classical.choose_spec X.proper.vfBounded

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (N₁ N₂ : Gamma M) (X : VFObject (M := M) S (3 + k)) (Y : VFObject (M := M) S (3 + l))

theorem mem_prod_conv (w : Fin ((3 + 3) + (k + l)) → VF M) (t : Fin (X.labels + Y.labels) → RVInfinity M) :
    ((thetaC w, t) : Mixed M ((3 + k) + (3 + l)) (X.labels + Y.labels)) ∈
        (VFObject.product hc X Y).carrier.carrier ↔
      ((Fin.append (xOf w) (zOf w), t ∘ Fin.castAdd Y.labels) : Mixed M (3 + k) X.labels) ∈ X.carrier.carrier ∧
      ((Fin.append (mu (aOf w) (xOf w)) (zOf' w), t ∘ Fin.natAdd X.labels) : Mixed M (3 + l) Y.labels) ∈
        Y.carrier.carrier := by
  show ((thetaC w, t) : Mixed M ((3 + k) + (3 + l)) (X.labels + Y.labels)) ∈
    (mixedProductDomain X.carrier Y.carrier).carrier ↔ _
  rw [mem_mixedProductDomain]
  have e1 : thetaC w ∘ Fin.castAdd (3 + l) = Fin.append (xOf w) (zOf w) := thetaC_left w
  have e2 : thetaC w ∘ Fin.natAdd (3 + k) = Fin.append (mu (aOf w) (xOf w)) (zOf' w) := thetaC_right w
  simp only [e1, e2]

variable (hX : ∀ q ∈ X.carrier.carrier, headPt q.1 ∈ GDom N₁)
variable (hY : ∀ q ∈ Y.carrier.carrier, headPt q.1 ∈ GDom N₂)

/-- The bound for the region of `a`. -/
def convA : Gamma M := aBound N₁ (lowB X) N₂ (lowB Y)

include hX hY in
theorem conv_point (w : Fin ((3 + 3) + (k + l)) → VF M) (t : Fin (X.labels + Y.labels) → RVInfinity M)
    (h : ((thetaC w, t) : Mixed M ((3 + k) + (3 + l)) (X.labels + Y.labels)) ∈
      (VFObject.product hc X Y).carrier.carrier) :
    xOf w ∈ GDom N₁ ∧ Bdd (lowB X) (xOf w) ∧ mu (aOf w) (xOf w) ∈ GDom N₂ ∧
      Bdd (lowB Y) (mu (aOf w) (xOf w)) ∧ aOf w ∈ GDom (convA N₁ N₂ X Y)⁻¹ ∧
      Bdd (min (convA N₁ N₂ X Y) (convA N₁ N₂ X Y * convA N₁ N₂ X Y)) (aOf w) := by
  obtain ⟨hxX, hyY⟩ := (mem_prod_conv hc X Y w t).mp h
  have h1 : xOf w ∈ GDom N₁ := by
    have := hX _ hxX
    rwa [headPt_append] at this
  have h2 : Bdd (lowB X) (xOf w) := fun i => by
    have := lowB_spec X _ hxX (Fin.castAdd k i)
    simpa only [Fin.append_left] using this
  have h3 : mu (aOf w) (xOf w) ∈ GDom N₂ := by
    have := hY _ hyY
    rwa [headPt_append] at this
  have h4 : Bdd (lowB Y) (mu (aOf w) (xOf w)) := fun i => by
    have := lowB_spec Y _ hyY (Fin.castAdd l i)
    simpa only [Fin.append_left] using this
  have h5 := a_gDom_bdd h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4, h5.1, h5.2⟩

variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hX hY hv in
/-- **The integrand is a bounded clopen set on which the convolution map is continuous.** -/
theorem conv_good : (convPull S k l).Good (G := G) (VFObject.product hc X Y) := by
  refine ⟨⟨{w | aOf w ∈ GDom (convA N₁ N₂ X Y)⁻¹ ∧ xOf w ∈ GDom N₁}, ?_, ?_, ?_⟩, ?_⟩
  · exact ((gDom_clopen hv _).preimage (continuous_pi (fun _ => continuous_apply _))).inter
      ((gDom_clopen hv N₁).preimage (continuous_pi (fun _ => continuous_apply _)))
  · intro w hw
    exact (continuousAt_thetaC hv w (offLine_of_gDom hw.1) (offLine_of_gDom hw.2)).continuousWithinAt
  · intro w t h
    have := conv_point hc N₁ N₂ X Y hX hY w t h
    exact ⟨this.2.2.2.2.1, this.1⟩
  · refine ⟨min (min (lowB X) (lowB Y)) (min (convA N₁ N₂ X Y) (convA N₁ N₂ X Y * convA N₁ N₂ X Y)),
      fun p hp j => ?_⟩
    have hp' : ((thetaC p.1, p.2) : Mixed M ((3 + k) + (3 + l)) (X.labels + Y.labels)) ∈
        (VFObject.product hc X Y).carrier.carrier := hp
    obtain ⟨hxX, hyY⟩ := (mem_prod_conv hc X Y p.1 p.2).mp hp'
    obtain ⟨-, hxb, -, -, -, hab⟩ := conv_point hc N₁ N₂ X Y hX hY p.1 p.2 hp'
    have m1 : min (min (lowB X) (lowB Y)) (min (convA N₁ N₂ X Y) (convA N₁ N₂ X Y * convA N₁ N₂ X Y)) ≤
        lowB X := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : min (min (lowB X) (lowB Y)) (min (convA N₁ N₂ X Y) (convA N₁ N₂ X Y * convA N₁ N₂ X Y)) ≤
        lowB Y := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : min (min (lowB X) (lowB Y)) (min (convA N₁ N₂ X Y) (convA N₁ N₂ X Y * convA N₁ N₂ X Y)) ≤
        min (convA N₁ N₂ X Y) (convA N₁ N₂ X Y * convA N₁ N₂ X Y) := min_le_right _ _
    refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j1
      · exact lb_mono m3 (hab i)
      · exact lb_mono m1 (hxb i)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j2
      · have := lowB_spec X _ hxX (Fin.natAdd 3 i)
        simp only [Fin.append_right] at this
        exact lb_mono m1 this
      · have := lowB_spec Y _ hyY (Fin.natAdd 3 i)
        simp only [Fin.append_right] at this
        exact lb_mono m2 this

variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)

/-- **The integrand** `(a, x) ↦ f(x) g(a x⁻¹)` for terms `X`, `Y` over `G_{N₁}`, `G_{N₂}`. -/
def convObj : VFObject (M := M) S ((3 + 3) + (k + l)) :=
  (convPull S k l).pullObj h00 hc hκ hs hv (VFObject.product hc X Y) (conv_good hc N₁ N₂ X Y hX hY hv)

/-- The base `S ∪ {(a, x)} ∪ {a x⁻¹}`. -/
def convBase (S : Set M) (a x : Fin 3 → VF M) : Set M := adjoinPt S (Fin.append a x) ∪ Set.range (vfValues (mu a x))

theorem convBase_left (S : Set M) (a x : Fin 3 → VF M) : adjoinPt S (Fin.append a x) ⊆ convBase S a x :=
  Set.subset_union_left

theorem convBase_x (S : Set M) (a x : Fin 3 → VF M) : adjoinPt S x ⊆ convBase S a x := by
  rintro b (hb | ⟨j, rfl⟩)
  · exact Or.inl (Or.inl hb)
  · refine Or.inl (Or.inr ⟨Fin.natAdd 3 j, ?_⟩)
    show (Fin.append a x (Fin.natAdd 3 j)).val = (x j).val
    rw [Fin.append_right]

theorem convBase_mu (S : Set M) (a x : Fin 3 → VF M) : adjoinPt S (mu a x) ⊆ convBase S a x := by
  rintro b (hb | hb)
  · exact Or.inl (Or.inl hb)
  · exact Or.inr hb

theorem gammaMapValue_congr {n r : ℕ} {A : DefSet (rawMixedSpace (M := M) n r) S}
    (f : Map A (DefSet.univ (rawGammaPresentation (M := M)) S)) {q q' : Mixed M n r} (hq : q ∈ A.carrier)
    (hq' : q' ∈ A.carrier) (h : q = q') : gammaMapValue f ⟨q, hq⟩ = gammaMapValue f ⟨q', hq'⟩ := by
  subst h
  rfl

/-- **The fibre of the integrand at `(a, x)` is `X_x × Y_{a x⁻¹}`.** -/
theorem fibre_convObj (a x : Fin 3 → VF M) :
    extObj (convBase_left S a x) (fibreObject (convObj hc N₁ N₂ X Y hX hY hv h00 hκ hs) (Fin.append a x)) =
      VFObject.product hc (extObj (convBase_x S a x) (fibreObject X x))
        (extObj (convBase_mu S a x) (fibreObject Y (mu a x))) := by
  have key : ∀ (zz : Fin (k + l) → VF M) (t : Fin (X.labels + Y.labels) → RVInfinity M),
      thetaC (Fin.append (Fin.append a x) zz) =
        Fin.append (Fin.append x (fun i => zz (Fin.castAdd l i))) (Fin.append (mu a x) (fun i => zz (Fin.natAdd k i))) := by
    intro zz t
    rw [thetaC, aOf_append, xOf_append, zOf_append, zOf'_append]
  refine obj_ext rfl (fun p => ?_) ?_
  · show ((thetaC (Fin.append (Fin.append a x) p.1), p.2) : Mixed M ((3 + k) + (3 + l)) (X.labels + Y.labels)) ∈
        (VFObject.product hc X Y).carrier.carrier ↔
      (p.1, p.2) ∈ (mixedProductDomain (extObj (convBase_x S a x) (fibreObject X x)).carrier
        (extObj (convBase_mu S a x) (fibreObject Y (mu a x))).carrier).carrier
    rw [mem_prod_conv, mem_mixedProductDomain, aOf_append, xOf_append, zOf_append, zOf'_append]
    rfl
  · rintro ⟨zz, t⟩ hA hB
    have hA' : ((thetaC (Fin.append (Fin.append a x) zz), t) : Mixed M ((3 + k) + (3 + l)) (X.labels + Y.labels)) ∈
        (VFObject.product hc X Y).carrier.carrier := hA
    obtain ⟨h1, h2⟩ := (mem_prod_conv hc X Y _ t).mp hA'
    have hB' : (zz, t) ∈ (mixedProductDomain (extObj (convBase_x S a x) (fibreObject X x)).carrier
        (extObj (convBase_mu S a x) (fibreObject Y (mu a x))).carrier).carrier := hB
    show gammaMapValue (productForm hc X Y) ⟨(thetaC (Fin.append (Fin.append a x) zz), t), hA'⟩ =
      gammaMapValue (productForm hc (extObj (convBase_x S a x) (fibreObject X x))
        (extObj (convBase_mu S a x) (fibreObject Y (mu a x)))) ⟨(zz, t), hB'⟩
    rw [productForm_value, productForm_value]
    congr 1
    · refine gammaMapValue_congr X.form _ _ ?_
      show ((thetaC (Fin.append (Fin.append a x) zz) ∘ Fin.castAdd (3 + l), t ∘ Fin.castAdd Y.labels) :
          Mixed M (3 + k) X.labels) = (Fin.append x (zz ∘ Fin.castAdd l), t ∘ Fin.castAdd Y.labels)
      rw [key zz t]
      refine Prod.ext ?_ rfl
      funext j
      simp only [Function.comp_apply, Fin.append_left]
      rfl
    · refine gammaMapValue_congr Y.form _ _ ?_
      show ((thetaC (Fin.append (Fin.append a x) zz) ∘ Fin.natAdd (3 + k), t ∘ Fin.natAdd X.labels) :
          Mixed M (3 + l) Y.labels) = (Fin.append (mu a x) (zz ∘ Fin.natAdd k), t ∘ Fin.natAdd X.labels)
      rw [key zz t]
      refine Prod.ext ?_ rfl
      funext j
      simp only [Function.comp_apply, Fin.append_right]
      rfl

variable (G) in
/-- **The value of the integrand at `(a, x)` is the value of `X` at `x` times the value of `Y` at `a x⁻¹`.** -/
theorem valueAt_convObj (a x : Fin 3 → VF M) :
    baseChangeKRC hc G (convBase_left S a x)
        (valueAt hc G (n := 3 + 3) (k := k + l) (convObj hc N₁ N₂ X Y hX hY hv h00 hκ hs) (Fin.append a x)) =
      baseChangeKRC hc G (convBase_x S a x) (valueAt hc G (n := 3) (k := k) X x) *
        baseChangeKRC hc G (convBase_mu S a x) (valueAt hc G (n := 3) (k := l) Y (mu a x)) := by
  show toKRC hc G _ (baseChange hc G (convBase_left S a x)
      (cls hc (fibreObject (convObj hc N₁ N₂ X Y hX hY hv h00 hκ hs) (Fin.append a x)))) =
    toKRC hc G _ (baseChange hc G (convBase_x S a x) (cls hc (fibreObject X x))) *
      toKRC hc G _ (baseChange hc G (convBase_mu S a x) (cls hc (fibreObject Y (mu a x))))
  rw [baseChange_cls, baseChange_cls, baseChange_cls, fibre_convObj, ← map_mul]
  exact congrArg _ (ringClass_product G hc _ _ _)

end Object

end FourierSection2.Bounded.SL2Psi
