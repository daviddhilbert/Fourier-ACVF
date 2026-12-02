import FourierSection2.BoundedGradedRing
import FourierSection2.BoundedFunctions

/-!
# From equal values to stable equality of fibres (first half)

Let `X`, `Y` be objects of `μ_Γ VF^⋄[n + k]` over `S`, read as representatives of degree `k` on
`VFⁿ`. If they have the same value at a point `a`, then for some `N` the objects
`X_a × (𝒪 × 𝔐)ᴺ` and `Y_a × (𝒪 × 𝔐)ᴺ` have the same class in the Grothendieck group of
`μ_Γ VF^⋄` over `S⟨a⟩` (`gcl_uPow_of_valueAt_eq`), that is, they become equal in the positive
Grothendieck semigroup after adding one element (`exists_cancel_of_valueAt_eq`).

* `uObj = 𝒪 × 𝔐` with form `0`, of class `u = 𝐜₀ 𝐨₀`; `uPowObj N A = A × (𝒪 × 𝔐)ᴺ`,
  `cls_uPowObj : [uPowObj N A] = [A] uᴺ`.
* The hypotheses on the base (`0`, `1`, `-1` named, small, a nontrivial definable value) pass from
  `S` to `S⟨a⟩`.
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
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-! ### Multiplying an object by `(𝒪 × 𝔐)ᴺ` -/

section UPow

variable (S : Set M)

/-- `𝒪 × 𝔐` with form `0`: an object of degree `2` of class `u = 𝐜₀ 𝐨₀`. -/
def uObj : VFObject (M := M) S (1 + 1) :=
  VFObject.product hc (closedDiscObject hc (gammaNamed_one hc S)) (openDiscObject hc (gammaNamed_one hc S))

theorem cls_uObj : (cls hc (uObj hc S) : KD hc G S) = uD hc G S :=
  ringClass_product G hc _ _ _

variable {S}

/-- The degree of `A × (𝒪 × 𝔐)ᴺ`. -/
def uDeg (m : ℕ) : ℕ → ℕ
  | 0 => m
  | N + 1 => uDeg m N + (1 + 1)

/-- `A × (𝒪 × 𝔐)ᴺ`. -/
def uPowObj {m : ℕ} (A : VFObject (M := M) S m) : (N : ℕ) → VFObject (M := M) S (uDeg m N)
  | 0 => A
  | N + 1 => VFObject.product hc (uPowObj A N) (uObj hc S)

theorem cls_uPowObj {m : ℕ} (A : VFObject (M := M) S m) (N : ℕ) :
    (cls hc (uPowObj hc A N) : KD hc G S) = cls hc A * uD hc G S ^ N := by
  induction N with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ N ih =>
    show ringClass G hc _ (VFObject.product hc (uPowObj hc A N) (uObj hc S)) = _
    rw [ringClass_product, pow_succ, ← mul_assoc]
    exact congrArg₂ (· * ·) ih (cls_uObj hc G S)

end UPow

/-! ### The hypotheses pass to `S⟨a⟩` -/

section Adjoin

variable {S : Set M} {n : ℕ} (a : Fin n → VF M)

theorem adjoinPt_small {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hsmall : Cardinal.mk S < κ) :
    Cardinal.mk (adjoinPt S a) < κ := by
  refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.le hsmall ?_)
  exact (Cardinal.mk_range_le).trans_lt ((Cardinal.lt_aleph0_of_finite _).trans hκ)

theorem adjoinPt_gamma (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M)) :
    NontrivialDefinableGamma (⟨adjoinPt S a, ∅⟩ : ParameterBase M) :=
  hΓ.mono (subset_adjoinPt S a) (Set.Subset.refl _)

end Adjoin

/-! ### Equal values give stably equal fibres -/

section Stable

variable {S : Set M}
variable (h1 : (1 : VF M).val ∈ S) (hm1 : (-1 : VF M).val ∈ S) (h0S : (0 : VF M).val ∈ S)
variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include h1 hm1 h0S h00 hκ hs hv hsmall hΓ in
/-- Two objects of one degree with the same class in `KRC^⋄` have, after multiplication by
`(𝒪 × 𝔐)ᴺ` for some `N`, the same class in the Grothendieck group. -/
theorem gcl_uPow_of_toKRC_eq {m : ℕ} (A B : VFObject (M := M) S m)
    (h : toKRC hc G S (cls hc A) = toKRC hc G S (cls hc B)) :
    ∃ N : ℕ, gcl hc G (uPowObj hc A N) = gcl hc G (uPowObj hc B N) := by
  obtain ⟨N, hN⟩ := (toKRC_cls_eq_iff hc G A B).mp h
  refine ⟨N, gcl_eq_of_cls_eq hc G h1 hm1 h0S h00 hκ hs hv hsmall hΓ _ _ ?_⟩
  rw [cls_uPowObj, cls_uPowObj, mul_comm, hN, mul_comm]

/-- Equality in the Grothendieck group is equality in the positive semigroup after adding one
element. -/
theorem exists_cancel_of_gcl_eq {m : ℕ} (A B : VFObject (M := M) S m) (h : gcl hc G A = gcl hc G B) :
    ∃ c : KPlus S G hc m, vfClass G hc A + c = vfClass G hc B + c := by
  have h' : AddLocalization.addMonoidOf (⊤ : AddSubmonoid (KPlus S G hc m)) (vfClass G hc A) =
      AddLocalization.addMonoidOf (⊤ : AddSubmonoid (KPlus S G hc m)) (vfClass G hc B) := h
  rw [(AddLocalization.addMonoidOf (⊤ : AddSubmonoid (KPlus S G hc m))).eq_iff_exists] at h'
  obtain ⟨c, hc'⟩ := h'
  exact ⟨c.val, by simpa only [add_comm] using hc'⟩

variable {n k : ℕ}

include h1 hm1 h0S h00 hκ hs hv hsmall hΓ in
/-- **Equal values at `a` give stably equal fibres over `S⟨a⟩`**, in the Grothendieck group. -/
theorem gcl_uPow_of_valueAt_eq (X Y : VFObject (M := M) S (n + k)) (a : Fin n → VF M)
    (h : valueAt hc G X a = valueAt hc G Y a) :
    ∃ N : ℕ, gcl hc G (uPowObj hc (fibreObject X a) N) = gcl hc G (uPowObj hc (fibreObject Y a) N) :=
  gcl_uPow_of_toKRC_eq hc G (subset_adjoinPt S a h1) (subset_adjoinPt S a hm1) (subset_adjoinPt S a h0S)
    h00 hκ hs hv (adjoinPt_small a hκ hsmall) (adjoinPt_gamma a hΓ) _ _ h

include h1 hm1 h0S h00 hκ hs hv hsmall hΓ in
/-- **Equal values at `a` give a cancelling element**: after multiplication by `(𝒪 × 𝔐)ᴺ`, the
fibres have the same class in the positive Grothendieck semigroup over `S⟨a⟩` after adding one
element. -/
theorem exists_cancel_of_valueAt_eq (X Y : VFObject (M := M) S (n + k)) (a : Fin n → VF M)
    (h : valueAt hc G X a = valueAt hc G Y a) :
    ∃ (N : ℕ) (c : KPlus (adjoinPt S a) G hc (uDeg k N)),
      vfClass G hc (uPowObj hc (fibreObject X a) N) + c =
        vfClass G hc (uPowObj hc (fibreObject Y a) N) + c := by
  obtain ⟨N, hN⟩ := gcl_uPow_of_valueAt_eq hc G h1 hm1 h0S h00 hκ hs hv hsmall hΓ X Y a h
  exact ⟨N, exists_cancel_of_gcl_eq hc G _ _ hN⟩

end Stable

end FourierSection2.Bounded
