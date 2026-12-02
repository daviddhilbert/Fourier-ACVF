import FourierSection2.BoundedLinearMaps
import «section 7».LiftProducts

/-!
# Coordinate permutations of objects of `μ_Γ VF^⋄`

For an object `A` of `μ_Γ VF^⋄[n]` and a permutation `σ` of the `VF`-coordinates, `permObj σ A` is
the object with points `(y, t)` such that `(y ∘ σ, t) ∈ A`, and form `ω_A (y ∘ σ, t)`.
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
variable {S : Set M} {n k r : ℕ}

/-! ### Reindexing the `VF`-coordinates -/

/-- The real codes of `(y, t) ↦ (y ∘ σ, t)`. -/
def permCodes (σ : Fin k ≃ Fin n) (z : Fin n ⊕ Fin r → M) : Fin k ⊕ Fin r → M :=
  Sum.elim (fun l => z (.inl (σ l))) (z ∘ Sum.inr)

omit [M ⊨ Axioms.ACVF] in
theorem permCodes_mixedValues (σ : Fin k ≃ Fin n) (p : Mixed M n r) :
    permCodes σ (mixedValues p) = mixedValues ((p.1 ∘ σ, p.2) : Mixed M k r) := by
  funext l
  rcases l with l | l <;> rfl

/-- The definable map `(y, t) ↦ (y ∘ σ, t)`. -/
def permMap (σ : Fin k ≃ Fin n) :
    Map (DefSet.univ (rawMixedSpace (M := M) n r) S) (DefSet.univ (rawMixedSpace (M := M) k r) S) :=
  Map.ofCodes _ (fun p : Mixed M n r => ((p.1 ∘ σ, p.2) : Mixed M k r)) (permCodes σ)
    (by rintro (l | l) <;> exact Set.DefinableFun.proj LRV)
    (fun z => by
      have h := permCodes_mixedValues σ ((rawMixedSpace (M := M) n r).decode z)
      rw [mixedValues_decode] at h
      rw [h]
      exact mixedValues_mem_domain _)
    (fun z => by
      apply mixedValues_injective
      rw [mixedValues_decode]
      have h := permCodes_mixedValues σ ((rawMixedSpace (M := M) n r).decode z)
      rw [mixedValues_decode] at h
      exact h)

/-- The reindexed set `{(y, t) | (y ∘ σ, t) ∈ X}`. -/
def permSet (σ : Fin k ≃ Fin n) (X : DefSet (rawMixedSpace (M := M) k r) S) :
    DefSet (rawMixedSpace (M := M) n r) S where
  carrier := {p | ((p.1 ∘ σ, p.2) : Mixed M k r) ∈ X.carrier}
  definable := by
    have h := (permMap (S := S) (r := r) σ).definable_preimage X.definable
    convert h using 1
    ext p
    constructor
    · intro hp
      exact ⟨⟨p, Set.mem_univ _⟩, rfl, hp⟩
    · rintro ⟨q, rfl, hq⟩
      exact hq

/-- The map `permSet σ X → X`, `(y, t) ↦ (y ∘ σ, t)`. -/
def permLift (σ : Fin k ≃ Fin n) (X : DefSet (rawMixedSpace (M := M) k r) S) :
    Map (permSet σ X) X :=
  ((permMap (S := S) (r := r) σ).comp (Map.inclusion (fun _ _ => Set.mem_univ _))).corestrict
    (fun q => q.property)

theorem permSet_proper (σ : Fin k ≃ Fin n) {X : DefSet (rawMixedSpace (M := M) k r) S}
    (hX : ProperInvariant S X.carrier) : ProperInvariant S (permSet σ X).carrier := by
  obtain ⟨γ, hγ⟩ := hX.vfBounded
  obtain ⟨δ, hδ⟩ := hX.rvBounded
  refine ⟨(permSet σ X).definable, ⟨γ, fun p hp l => ?_⟩, ⟨δ, fun p hp l => hδ _ hp l⟩, fun t => ?_⟩
  · have h := hγ _ hp (σ.symm l)
    simpa using h
  · obtain ⟨α, hα, hinv⟩ := hX.radii t
    refine ⟨α ∘ σ.symm, fun l => hα (σ.symm l), fun x y hxy => ?_⟩
    refine hinv (x ∘ σ) (y ∘ σ) (fun l => ?_)
    have h := hxy (σ l)
    simpa using h

/-- **The reindexed object** `permObj σ A`, for a bijection `σ` of the coordinates: its points are
the `(y, t)` with `(y ∘ σ, t) ∈ A`. For a permutation this is the object with the coordinates
permuted; for `finCongr h` it is the degree cast. -/
def permObj (σ : Fin k ≃ Fin n) (A : VFObject (M := M) S k) : VFObject (M := M) S n where
  labels := A.labels
  carrier := permSet σ A.carrier
  form := A.form.comp (permLift σ A.carrier)
  proper := permSet_proper σ A.proper
  formCovariant t := by
    obtain ⟨α, hα, hcov⟩ := A.formCovariant t
    refine ⟨α ∘ σ.symm, fun l => hα (σ.symm l), fun x y hx hy hxy => ?_⟩
    refine hcov (x ∘ σ) (y ∘ σ) hx hy (fun l => ?_)
    have h := hxy (σ l)
    simpa using h
  finiteRV y := A.finiteRV (y ∘ σ)

theorem mem_permObj (σ : Fin k ≃ Fin n) (A : VFObject (M := M) S k) (p : Mixed M n A.labels) :
    p ∈ (permObj σ A).carrier.carrier ↔ (p.1 ∘ σ, p.2) ∈ A.carrier.carrier := Iff.rfl

theorem permObj_form (σ : Fin k ≃ Fin n) (A : VFObject (M := M) S k) (p : Mixed M n A.labels)
    (hp : p ∈ (permObj σ A).carrier.carrier) :
    gammaMapValue (permObj σ A).form ⟨p, hp⟩ = gammaMapValue A.form ⟨(p.1 ∘ σ, p.2), hp⟩ := rfl

/-- Reindexing along the identity of a degree equation is the degree cast. -/
theorem permObj_finCongr (h : k = n) (A : VFObject (M := M) S k) : permObj (finCongr h) A = h ▸ A := by
  subst h
  exact obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

/-- Reindexing twice. -/
theorem permObj_trans {l : ℕ} (σ : Fin k ≃ Fin n) (τ : Fin n ≃ Fin l) (A : VFObject (M := M) S k) :
    permObj τ (permObj σ A) = permObj (σ.trans τ) A :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

/-! ### The form of a scaled or sheared object at an arbitrary point -/

section UnaryForm

variable (i j : Fin n) (hij : j ≠ i) (c d : VF M) (hc0 : c ≠ 0)
variable (A : VFObject (M := M) S n) (hcS : c.val ∈ S) (hdS : d.val ∈ S)
variable (γ : Gamma M) (hγ : GammaNamed S γ) (hγc : vfValue c = γ.val)
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

theorem unaryChart_inv (y : Fin n → VF M) :
    (unaryChart i j hij c d hc0 A hcS hdS γ hγ hγc).inv y =
      Function.update y i (c⁻¹ * (y i - d * y j)) := by
  show (unaryLin i j hij c d hc0).symm (y - 0) = _
  rw [sub_zero]
  rfl

theorem unaryTarget_form' (y : Fin n → VF M) (t : Fin A.labels → RVInfinity M)
    (h : (y, t) ∈ (unaryImage i j c d A hcS hdS).carrier) :
    gammaMapValue (unaryTarget i j hij c d hc0 A hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ).form ⟨(y, t), h⟩ =
      gammaMapValue A.form ⟨(Function.update y i (c⁻¹ * (y i - d * y j)), t),
        (mem_unaryTarget i j hij c d hc0 A hcS hdS γ hγ hγc y t).mp h⟩ / γ := by
  have h1 := (unaryChart i j hij c d hc0 A hcS hdS γ hγ hγc).target_form' (G := G) h00 hc hκ hs hv hsmall hΓ y t h
  refine h1.trans ?_
  congr 2
  exact Subtype.ext (Prod.ext (unaryChart_inv i j hij c d hc0 A hcS hdS γ hγ hγc y) rfl)

end UnaryForm

/-! ### Transpositions -/

section Swap

variable (i j : Fin n) (hij : j ≠ i) (A : VFObject (M := M) S n)
variable (h1 : (1 : VF M).val ∈ S) (hm1 : (-1 : VF M).val ∈ S) (h0S : (0 : VF M).val ∈ S)
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

theorem vfValue_neg_one : vfValue (-1 : VF M) = (1 : Gamma M).val := by
  have h := vfValue_sub_comm (0 : VF M) 1
  rw [zero_sub, sub_zero] at h
  exact h.trans vfValue_one

/-- The inverse of `x ↦ x[i := c xᵢ + d xⱼ]`. -/
def invStep (i j : Fin n) (c d : VF M) (y : Fin n → VF M) : Fin n → VF M :=
  Function.update y i (c⁻¹ * (y i - d * y j))

include hij in
/-- The four inverse steps compose to the transposition. -/
theorem swap_steps (y : Fin n → VF M) :
    invStep i j 1 1 (invStep j i 1 (-1) (invStep i j 1 1 (invStep j i (-1) 0 y))) =
      y ∘ Equiv.swap i j := by
  have hji : j ≠ i := hij
  have hij' : i ≠ j := hij.symm
  funext l
  by_cases hli : l = i
  · rw [hli]
    simp [invStep, Function.update_apply, hji, hij']
  · by_cases hlj : l = j
    · rw [hlj]
      simp [invStep, Function.update_apply, hji, hij']
    · simp [invStep, Function.update_apply, hli, hlj, Equiv.swap_apply_of_ne_of_ne hli hlj]

/-- First step: `xᵢ ↦ xᵢ + xⱼ`. -/
abbrev swapT1 : VFObject (M := M) S n :=
  unaryTarget i j hij 1 1 one_ne_zero A h1 h1 1 (gammaNamed_one hc S) vfValue_one G h00 hc hκ hs hv hsmall hΓ

/-- Second step: `xⱼ ↦ xⱼ - xᵢ`. -/
abbrev swapT2 : VFObject (M := M) S n :=
  unaryTarget j i hij.symm 1 (-1) one_ne_zero (swapT1 i j hij A h1 G h00 hc hκ hs hv hsmall hΓ) h1 hm1 1
    (gammaNamed_one hc S) vfValue_one G h00 hc hκ hs hv hsmall hΓ

/-- Third step: `xᵢ ↦ xᵢ + xⱼ`. -/
abbrev swapT3 : VFObject (M := M) S n :=
  unaryTarget i j hij 1 1 one_ne_zero (swapT2 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ) h1 h1 1
    (gammaNamed_one hc S) vfValue_one G h00 hc hκ hs hv hsmall hΓ

/-- Fourth step: `xⱼ ↦ -xⱼ`. -/
abbrev swapT4 : VFObject (M := M) S n :=
  unaryTarget j i hij.symm (-1) 0 (neg_ne_zero.mpr one_ne_zero)
    (swapT3 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ) hm1 h0S 1
    (gammaNamed_one hc S) vfValue_neg_one G h00 hc hκ hs hv hsmall hΓ

/-- The result of the four steps is the object with the two coordinates exchanged. -/
theorem swapT4_eq :
    swapT4 i j hij A h1 hm1 h0S G h00 hc hκ hs hv hsmall hΓ = permObj (Equiv.swap i j) A := by
  refine obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
  · have e4 := mem_unaryTarget j i hij.symm (-1) 0 (neg_ne_zero.mpr one_ne_zero)
      (swapT3 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ) hm1 h0S 1 (gammaNamed_one hc S)
      vfValue_neg_one p.1 p.2
    have e3 := mem_unaryTarget i j hij 1 1 one_ne_zero
      (swapT2 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ) h1 h1 1 (gammaNamed_one hc S) vfValue_one
      (invStep j i (-1) 0 p.1) p.2
    have e2 := mem_unaryTarget j i hij.symm 1 (-1) one_ne_zero
      (swapT1 i j hij A h1 G h00 hc hκ hs hv hsmall hΓ) h1 hm1 1 (gammaNamed_one hc S) vfValue_one
      (invStep i j 1 1 (invStep j i (-1) 0 p.1)) p.2
    have e1 := mem_unaryTarget i j hij 1 1 one_ne_zero A h1 h1 1 (gammaNamed_one hc S) vfValue_one
      (invStep j i 1 (-1) (invStep i j 1 1 (invStep j i (-1) 0 p.1))) p.2
    have e := e4.trans (e3.trans (e2.trans e1))
    have hsw := swap_steps i j hij p.1
    show p ∈ (unaryImage j i (-1) 0 (swapT3 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ) hm1 h0S).carrier ↔
      (p.1 ∘ Equiv.swap i j, p.2) ∈ A.carrier.carrier
    rw [← hsw]
    exact e
  · have m4 := (mem_unaryTarget j i hij.symm (-1) 0 (neg_ne_zero.mpr one_ne_zero)
      (swapT3 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ) hm1 h0S 1 (gammaNamed_one hc S)
      vfValue_neg_one p.1 p.2).mp hA
    have m3 := (mem_unaryTarget i j hij 1 1 one_ne_zero
      (swapT2 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ) h1 h1 1 (gammaNamed_one hc S) vfValue_one
      (invStep j i (-1) 0 p.1) p.2).mp m4
    have m2 := (mem_unaryTarget j i hij.symm 1 (-1) one_ne_zero
      (swapT1 i j hij A h1 G h00 hc hκ hs hv hsmall hΓ) h1 hm1 1 (gammaNamed_one hc S) vfValue_one
      (invStep i j 1 1 (invStep j i (-1) 0 p.1)) p.2).mp m3
    have f4 := unaryTarget_form' j i hij.symm (-1) 0 (neg_ne_zero.mpr one_ne_zero)
      (swapT3 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ) hm1 h0S 1 (gammaNamed_one hc S)
      vfValue_neg_one G h00 hc hκ hs hv hsmall hΓ p.1 p.2 hA
    have f3 := unaryTarget_form' i j hij 1 1 one_ne_zero
      (swapT2 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ) h1 h1 1 (gammaNamed_one hc S) vfValue_one
      G h00 hc hκ hs hv hsmall hΓ (invStep j i (-1) 0 p.1) p.2 m4
    have f2 := unaryTarget_form' j i hij.symm 1 (-1) one_ne_zero
      (swapT1 i j hij A h1 G h00 hc hκ hs hv hsmall hΓ) h1 hm1 1 (gammaNamed_one hc S) vfValue_one
      G h00 hc hκ hs hv hsmall hΓ (invStep i j 1 1 (invStep j i (-1) 0 p.1)) p.2 m3
    have f1 := unaryTarget_form' i j hij 1 1 one_ne_zero A h1 h1 1 (gammaNamed_one hc S) vfValue_one
      G h00 hc hκ hs hv hsmall hΓ (invStep j i 1 (-1) (invStep i j 1 1 (invStep j i (-1) 0 p.1))) p.2 m2
    rw [div_one] at f1 f2 f3 f4
    refine (f4.trans (f3.trans (f2.trans f1))).trans ?_
    rw [permObj_form]
    congr 1
    exact Subtype.ext (Prod.ext (swap_steps i j hij p.1) rfl)

include hij h1 hm1 h0S h00 hc hκ hs hv hsmall hΓ in
/-- **Transpositions of coordinates are isomorphisms**: `A ≅ permObj (swap i j) A`. -/
theorem swap_iso : Isomorphic G A (permObj (Equiv.swap i j) A) := by
  have hE := DiamondIntegral.Section6.DiamondGroupoid.isomorphic_equivalence (G := G) (S := S) (n := n)
    h00 hc hκ.le hs hsmall hv
  have s1 := unary_iso i j hij 1 1 one_ne_zero A h1 h1 1 (gammaNamed_one hc S) vfValue_one
    G h00 hc hκ hs hv hsmall hΓ
  have s2 := unary_iso j i hij.symm 1 (-1) one_ne_zero (swapT1 i j hij A h1 G h00 hc hκ hs hv hsmall hΓ)
    h1 hm1 1 (gammaNamed_one hc S) vfValue_one G h00 hc hκ hs hv hsmall hΓ
  have s3 := unary_iso i j hij 1 1 one_ne_zero (swapT2 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ)
    h1 h1 1 (gammaNamed_one hc S) vfValue_one G h00 hc hκ hs hv hsmall hΓ
  have s4 := unary_iso j i hij.symm (-1) 0 (neg_ne_zero.mpr one_ne_zero)
    (swapT3 i j hij A h1 hm1 G h00 hc hκ hs hv hsmall hΓ) hm1 h0S 1 (gammaNamed_one hc S)
    vfValue_neg_one G h00 hc hκ hs hv hsmall hΓ
  have h : Isomorphic G A (swapT4 i j hij A h1 hm1 h0S G h00 hc hκ hs hv hsmall hΓ) :=
    hE.trans s1 (hE.trans s2 (hE.trans s3 s4))
  rwa [swapT4_eq i j hij A h1 hm1 h0S G h00 hc hκ hs hv hsmall hΓ] at h

end Swap

/-! ### All permutations -/

section Perm

variable (A : VFObject (M := M) S n)

theorem permObj_one : permObj (1 : Equiv.Perm (Fin n)) A = A :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem permObj_permObj (σ τ : Equiv.Perm (Fin n)) : permObj τ (permObj σ A) = permObj (τ * σ) A :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

variable (h1 : (1 : VF M).val ∈ S) (hm1 : (-1 : VF M).val ∈ S) (h0S : (0 : VF M).val ∈ S)
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include h1 hm1 h0S h00 hc hκ hs hv hsmall hΓ in
/-- **Coordinate permutations are isomorphisms of `μ_Γ VF^⋄`**: `A ≅ permObj σ A` for every
permutation `σ` of the `VF`-coordinates (`0`, `1`, `-1` are assumed to be named in `S`). -/
theorem perm_iso (σ : Equiv.Perm (Fin n)) : Isomorphic G A (permObj σ A) := by
  have hE := DiamondIntegral.Section6.DiamondGroupoid.isomorphic_equivalence (G := G) (S := S) (n := n)
    h00 hc hκ.le hs hsmall hv
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [permObj_one]
    exact hE.refl A
  | swap_mul f x y hxy ih =>
    rw [← permObj_permObj]
    exact hE.trans ih (swap_iso x y hxy.symm (permObj f A) h1 hm1 h0S G h00 hc hκ hs hv hsmall hΓ)

include h1 hm1 h0S h00 hκ hs hv hsmall hΓ in
/-- **Invariance of the class under coordinate permutations.** -/
theorem cls_permObj (σ : Equiv.Perm (Fin n)) : cls hc (permObj σ A) = (cls hc A : KD hc G S) :=
  (DiamondIntegral.Section7.DiamondRing.ringClass_iso G hc _
    (perm_iso A h1 hm1 h0S G h00 hc hκ hs hv hsmall hΓ σ)).symm

end Perm

/-! ### Reindexing is an isomorphism; products commute -/

section Products

open DiamondIntegral.Section6.DiamondProduct

variable (h1 : (1 : VF M).val ∈ S) (hm1 : (-1 : VF M).val ∈ S) (h0S : (0 : VF M).val ∈ S)
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include h1 hm1 h0S h00 hc hκ hs hv hsmall hΓ in
/-- **Reindexing is an isomorphism**, up to the degree cast. -/
theorem permObj_iso_cast (σ : Fin k ≃ Fin n) (h : k = n) (A : VFObject (M := M) S k) :
    Isomorphic G (h ▸ A) (permObj σ A) := by
  subst h
  exact perm_iso A h1 hm1 h0S G h00 hc hκ hs hv hsmall hΓ σ

variable {m : ℕ}

include h1 hm1 h0S h00 hκ hs hv hsmall hΓ in
/-- **Products of objects commute up to isomorphism**: `A × B ≅ B × A`, after the degree cast. -/
theorem product_comm_iso (A : VFObject (M := M) S n) (B : VFObject (M := M) S m) :
    Isomorphic G ((Nat.add_comm n m) ▸ VFObject.product hc A B) (VFObject.product hc B A) := by
  have hE := DiamondIntegral.Section6.DiamondGroupoid.isomorphic_equivalence (G := G) (S := S) (n := m + n)
    h00 hc hκ.le hs hsmall hv
  refine hE.trans (permObj_iso_cast h1 hm1 h0S G h00 hc hκ hs hv hsmall hΓ
    (finAddFlip : Fin (n + m) ≃ Fin (m + n)) (Nat.add_comm n m) (VFObject.product hc A B)) ?_
  have e1 : ∀ x : Fin (m + n) → VF M,
      (x ∘ (finAddFlip : Fin (n + m) ≃ Fin (m + n))) ∘ Fin.castAdd m = x ∘ Fin.natAdd m := fun x => by
    funext l
    simp [finAddFlip_apply_castAdd]
  have e2 : ∀ x : Fin (m + n) → VF M,
      (x ∘ (finAddFlip : Fin (n + m) ≃ Fin (m + n))) ∘ Fin.natAdd n = x ∘ Fin.castAdd n := fun x => by
    funext l
    simp [finAddFlip_apply_natAdd]
  have e3 : ∀ t : Fin (A.labels + B.labels) → RVInfinity M,
      (t ∘ (finAddFlip : Fin (B.labels + A.labels) ≃ Fin (A.labels + B.labels))) ∘ Fin.castAdd A.labels =
        t ∘ Fin.natAdd A.labels := fun t => by
    funext l
    simp [finAddFlip_apply_castAdd]
  have e4 : ∀ t : Fin (A.labels + B.labels) → RVInfinity M,
      (t ∘ (finAddFlip : Fin (B.labels + A.labels) ≃ Fin (A.labels + B.labels))) ∘ Fin.natAdd B.labels =
        t ∘ Fin.castAdd B.labels := fun t => by
    funext l
    simp [finAddFlip_apply_natAdd]
  have hmem : ∀ (x : Fin (m + n) → VF M) (t : Fin (A.labels + B.labels) → RVInfinity M),
      (x, t) ∈ (permObj (finAddFlip : Fin (n + m) ≃ Fin (m + n)) (VFObject.product hc A B)).carrier.carrier ↔
        (x, t ∘ (finAddFlip : Fin (B.labels + A.labels) ≃ Fin (A.labels + B.labels))) ∈
          (VFObject.product hc B A).carrier.carrier := by
    intro x t
    show (x ∘ (finAddFlip : Fin (n + m) ≃ Fin (m + n)), t) ∈ (mixedProductDomain A.carrier B.carrier).carrier ↔
      (x, t ∘ (finAddFlip : Fin (B.labels + A.labels) ≃ Fin (A.labels + B.labels))) ∈
        (mixedProductDomain B.carrier A.carrier).carrier
    rw [mem_mixedProductDomain, mem_mixedProductDomain]
    show ((x ∘ _) ∘ Fin.castAdd m, t ∘ Fin.castAdd B.labels) ∈ A.carrier.carrier ∧
        ((x ∘ _) ∘ Fin.natAdd n, t ∘ Fin.natAdd A.labels) ∈ B.carrier.carrier ↔
      (x ∘ Fin.castAdd n, (t ∘ _) ∘ Fin.castAdd A.labels) ∈ B.carrier.carrier ∧
        (x ∘ Fin.natAdd m, (t ∘ _) ∘ Fin.natAdd B.labels) ∈ A.carrier.carrier
    rw [e1, e2, e3, e4]
    exact And.comm
  refine DiamondIntegral.Section7.LiftProducts.relabel_isomorphic (G := G) h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ _ _
    (finAddFlip : Fin (B.labels + A.labels) ≃ Fin (A.labels + B.labels)) hmem (fun x t hA hB => ?_)
  rw [permObj_form]
  have hA' : (x ∘ (finAddFlip : Fin (n + m) ≃ Fin (m + n)), t) ∈
      (mixedProductDomain A.carrier B.carrier).carrier := hA
  have hB' : (x, t ∘ (finAddFlip : Fin (B.labels + A.labels) ≃ Fin (A.labels + B.labels))) ∈
      (mixedProductDomain B.carrier A.carrier).carrier := hB
  refine (productForm_value hc A B _ t hA').trans (Eq.trans ?_ (productForm_value hc B A x _ hB').symm)
  rw [mul_comm]
  congr 1
  · congr 1
    exact Subtype.ext (Prod.ext (e2 x) (e3 t).symm)
  · congr 1
    exact Subtype.ext (Prod.ext (e1 x) (e4 t).symm)

end Products

end FourierSection2.Bounded
