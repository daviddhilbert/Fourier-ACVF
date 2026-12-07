import FourierSection2.BoundedRing
import FourierSection2.IwahoriGroups

/-!
# Example 2.18 over `KRC^⋄`: the volumes of `I` and of `K`, on clopen Iwahori pieces

In the bounded setting an integral is the class of a bounded set that is open and closed, so the
volume of `K = SL₂(𝒪)` cannot be computed in the single chart `(x, y, z)` of `Ĝ`: the part of `K`
with `x ∈ 𝔪` is not closed there. It is computed on two pieces, each in a chart where it is a
product of discs and where the Haar form is `1`:

* `K₁ = {g ∈ K : x ∈ 𝒰}`, in the chart `(x, y, z)` (with `w = (1 + yz)/x`): the set
  `𝒰 × 𝒪 × 𝒪`, on which the Haar form `v(x)⁻¹` is `1` (`SL2.mem_intSL_iff_of_unit`).
* `K₂ = {g ∈ K : x ∈ 𝔪}`, in the chart `(x, y, w)` (with `z = (xw - 1)/y`): the set
  `𝔪 × 𝒰 × 𝒪`, on which the Haar form `v(y)⁻¹` is `1` (`SL2.mem_intSL_small_iff`). This piece
  is the coset `wI` (`SL2.mem_wSL_coset_iff`).
* The Iwahori subgroup `I`, in the chart `(x, y, z)`: the set `𝒰 × 𝒪 × 𝔪`
  (`SL2.mem_iwahoriSL_iff`).

Volumes, in `KRC^⋄` over any set of parameters:

* `vol_iwahori : vol(I) = 𝐥`;
* `vol_k1 : vol(K₁) = 𝐥 𝐪²`; `vol_k2 : vol(K₂) = 𝐥`;
* `vol_K : vol(K₁) + vol(K₂) = (𝐪² + 1) 𝐥 = (𝐪² + 1) vol(I)`.

The convolution on `G` and the laws of the Iwahori–Hecke algebra are in the modules `BoundedSL2*` (in the coordinates
`(x, y, s)`, for the unnormalized convolution of `KRC^⋄`-valued functions). The change of variables in the bounded
setting is proved for affine maps, for maps that change one coordinate at a time (`BoundedUnaryFun`) and for maps with
the Jacobian property at a definable radius (`BoundedJacobianCoV`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace FourierSection2.SL2

open Matrix
open scoped MatrixGroups

variable {K : Type*} [Field K]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- **`K₂ = 𝔪 × 𝒰 × 𝒪` in the chart `(x, y, w)`**: for `x ∈ 𝔪`, `g ∈ K` iff `y ∈ 𝒰` and `w ∈ 𝒪`. -/
theorem mem_intSL_small_iff (g : SL(2, K)) (hx : v (g 0 0) < 1) :
    g ∈ intSL v ↔ v (g 0 1) = 1 ∧ v (g 1 1) ≤ 1 := by
  have hdet := det_eq g
  have hyz : ∀ hw : v (g 1 1) ≤ 1, v (g 0 1 * g 1 0) = 1 := by
    intro hw
    have e : g 0 1 * g 1 0 = -(1 + -(g 0 0 * g 1 1)) := by linear_combination -hdet
    rw [e, v.map_neg]
    refine v_one_add_eq_one v ?_
    rw [v.map_neg]
    exact v_mul_lt_one_left v hx hw
  constructor
  · intro hg
    exact ⟨v_eq_one_of_mul v (hg 0 1) (hg 1 0) (hyz (hg 1 1)), hg 1 1⟩
  · rintro ⟨hy, hw⟩
    have hz : v (g 1 0) = 1 := by
      have h := hyz hw
      rw [map_mul, hy, one_mul] at h
      exact h
    intro i j
    fin_cases i <;> fin_cases j
    · exact hx.le
    · exact hy.le
    · exact hz.le
    · exact hw

/-- **`K₂ = wI`**: the elements of `K` with `x ∈ 𝔪` form the coset `wI`. -/
theorem mem_wSL_coset_iff (g : SL(2, K)) :
    (wSL : SL(2, K))⁻¹ * g ∈ iwahoriSL v ↔ g ∈ intSL v ∧ v (g 0 0) < 1 := by
  have h10 : ((wSL : SL(2, K))⁻¹ * g) 1 0 = g 0 0 := by
    rw [mul_apply', inv_apply_10, inv_apply_11]
    simp [wSL]
  have hw : (wSL : SL(2, K))⁻¹ ∈ intSL v := (intSL v).inv_mem (wSL_mem_intSL v)
  constructor
  · rintro ⟨hint, hlt⟩
    have hg : g ∈ intSL v := by
      have h := (intSL v).mul_mem (wSL_mem_intSL v) (show (wSL : SL(2, K))⁻¹ * g ∈ intSL v from hint)
      rwa [mul_inv_cancel_left] at h
    exact ⟨hg, h10 ▸ hlt⟩
  · rintro ⟨hg, hlt⟩
    exact ⟨(intSL v).mul_mem hw hg, h10.symm ▸ hlt⟩

end FourierSection2.SL2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] (S : Set M)

/-- `𝒰`, with the form `1`. -/
def unitsObj : VFObject (M := M) S 1 := sphereObject hc (gammaNamed_one hc S)

/-- `𝒪`, with the form `1`. -/
def intObj : VFObject (M := M) S 1 := closedDiscObject hc (gammaNamed_one hc S)

/-- `𝔪`, with the form `1`. -/
def maxObj : VFObject (M := M) S 1 := openDiscObject hc (gammaNamed_one hc S)

/-- **`Î = 𝒰 × 𝒪 × 𝔪`**, the Iwahori subgroup in the chart `(x, y, z)`, with the Haar form. -/
def iwahoriObj : VFObject (M := M) S (1 + 1 + 1) :=
  VFObject.product hc (VFObject.product hc (unitsObj hc S) (intObj hc S)) (maxObj hc S)

/-- **`K₁ = 𝒰 × 𝒪 × 𝒪`**, the part of `K` with `x ∈ 𝒰` in the chart `(x, y, z)`. -/
def k1Obj : VFObject (M := M) S (1 + 1 + 1) :=
  VFObject.product hc (VFObject.product hc (unitsObj hc S) (intObj hc S)) (intObj hc S)

/-- **`K₂ = 𝔪 × 𝒰 × 𝒪`**, the part of `K` with `x ∈ 𝔪` in the chart `(x, y, w)`. -/
def k2Obj : VFObject (M := M) S (1 + 1 + 1) :=
  VFObject.product hc (VFObject.product hc (maxObj hc S) (unitsObj hc S)) (intObj hc S)

theorem toKRC_unitsObj : toKRC hc G S (cls hc (unitsObj hc S)) = ellD hc G S := rfl

theorem toKRC_intObj : toKRC hc G S (cls hc (intObj hc S)) = qD hc G S := rfl

theorem toKRC_maxObj : toKRC hc G S (cls hc (maxObj hc S)) = qInvD hc G S := rfl

theorem toKRC_product3 (A B C : VFObject (M := M) S 1) :
    toKRC hc G S (cls hc (VFObject.product hc (VFObject.product hc A B) C)) =
      toKRC hc G S (cls hc A) * toKRC hc G S (cls hc B) * toKRC hc G S (cls hc C) := by
  rw [← map_mul, ← map_mul]
  refine congrArg _ ((ringClass_product G hc _ _ _).trans ?_)
  exact congrArg (· * ringClass G hc (pointObject hc S) C) (ringClass_product G hc _ A B)

/-- **`vol(I) = 𝐥`.** -/
theorem vol_iwahori : toKRC hc G S (cls hc (iwahoriObj hc S)) = ellD hc G S := by
  rw [iwahoriObj, toKRC_product3, toKRC_unitsObj, toKRC_intObj, toKRC_maxObj, mul_assoc,
    qD_mul_qInvD, mul_one]

/-- **`vol(K₁) = 𝐥 𝐪²`.** -/
theorem vol_k1 : toKRC hc G S (cls hc (k1Obj hc S)) = ellD hc G S * qD hc G S ^ 2 := by
  rw [k1Obj, toKRC_product3, toKRC_unitsObj, toKRC_intObj]
  ring

/-- **`vol(K₂) = 𝐥`.** -/
theorem vol_k2 : toKRC hc G S (cls hc (k2Obj hc S)) = ellD hc G S := by
  rw [k2Obj, toKRC_product3, toKRC_unitsObj, toKRC_intObj, toKRC_maxObj]
  calc qInvD hc G S * ellD hc G S * qD hc G S = ellD hc G S * (qD hc G S * qInvD hc G S) := by ring
    _ = ellD hc G S := by rw [qD_mul_qInvD, mul_one]

/-- **`vol(K) = (𝐪² + 1) 𝐥 = (𝐪² + 1) vol(I)`**, the sum of the volumes of the two pieces. -/
theorem vol_K :
    toKRC hc G S (cls hc (k1Obj hc S)) + toKRC hc G S (cls hc (k2Obj hc S)) =
      (qD hc G S ^ 2 + 1) * toKRC hc G S (cls hc (iwahoriObj hc S)) := by
  rw [vol_k1, vol_k2, vol_iwahori]
  ring

/-- `vol(K) = 𝐥 𝐪² + 𝐪 - 𝐪⁻¹`, the form of the paper. -/
theorem vol_K' :
    toKRC hc G S (cls hc (k1Obj hc S)) + toKRC hc G S (cls hc (k2Obj hc S)) =
      ellD hc G S * qD hc G S ^ 2 + qD hc G S - qInvD hc G S := by
  rw [vol_k1, vol_k2, ellD_eq]
  ring

/-! ### The points of the pieces -/

theorem mem_product3 (A B C : VFObject (M := M) S 1) (x : Fin (1 + 1 + 1) → VF M)
    (t : Fin (A.labels + B.labels + C.labels) → RVInfinity M) :
    (x, t) ∈ (VFObject.product hc (VFObject.product hc A B) C).carrier.carrier ↔
      ((fun _ : Fin 1 => x 0, (t ∘ Fin.castAdd C.labels) ∘ Fin.castAdd B.labels) ∈ A.carrier.carrier ∧
        (fun _ : Fin 1 => x 1, (t ∘ Fin.castAdd C.labels) ∘ Fin.natAdd A.labels) ∈ B.carrier.carrier) ∧
        (fun _ : Fin 1 => x 2, t ∘ Fin.natAdd (A.labels + B.labels)) ∈ C.carrier.carrier := by
  have e0 : (x ∘ Fin.castAdd 1) ∘ Fin.castAdd 1 = fun _ : Fin 1 => x 0 := by
    funext l
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    rfl
  have e1 : (x ∘ Fin.castAdd 1) ∘ Fin.natAdd 1 = fun _ : Fin 1 => x 1 := by
    funext l
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    rfl
  have e2 : x ∘ Fin.natAdd (1 + 1) = fun _ : Fin 1 => x 2 := by
    funext l
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    rfl
  show (x, t) ∈ (mixedProductDomain (mixedProductDomain A.carrier B.carrier) C.carrier).carrier ↔ _
  rw [mem_mixedProductDomain, mem_mixedProductDomain]
  show (((x ∘ Fin.castAdd 1) ∘ Fin.castAdd 1, _) ∈ A.carrier.carrier ∧
      ((x ∘ Fin.castAdd 1) ∘ Fin.natAdd 1, _) ∈ B.carrier.carrier) ∧
    (x ∘ Fin.natAdd (1 + 1), _) ∈ C.carrier.carrier ↔ _
  rw [e0, e1, e2]

/-- **The points of `Î`**: `x ∈ 𝒰`, `y ∈ 𝒪`, `z ∈ 𝔪`. -/
theorem mem_iwahoriObj (x : Fin (1 + 1 + 1) → VF M) (t : Fin (0 + 0 + 0) → RVInfinity M) :
    (x, t) ∈ (iwahoriObj hc S).carrier.carrier ↔
      (vfValue (x 0) = (1 : Gamma M).val ∧ (1 : Gamma M).val ≤ vfValue (x 1)) ∧
        (1 : Gamma M).val < vfValue (x 2) :=
  mem_product3 hc S (unitsObj hc S) (intObj hc S) (maxObj hc S) x t

/-- **The points of `K₁`**: `x ∈ 𝒰`, `y ∈ 𝒪`, `z ∈ 𝒪`. -/
theorem mem_k1Obj (x : Fin (1 + 1 + 1) → VF M) (t : Fin (0 + 0 + 0) → RVInfinity M) :
    (x, t) ∈ (k1Obj hc S).carrier.carrier ↔
      (vfValue (x 0) = (1 : Gamma M).val ∧ (1 : Gamma M).val ≤ vfValue (x 1)) ∧
        (1 : Gamma M).val ≤ vfValue (x 2) :=
  mem_product3 hc S (unitsObj hc S) (intObj hc S) (intObj hc S) x t

/-- **The points of `K₂`**: `x ∈ 𝔪`, `y ∈ 𝒰`, `w ∈ 𝒪`. -/
theorem mem_k2Obj (x : Fin (1 + 1 + 1) → VF M) (t : Fin (0 + 0 + 0) → RVInfinity M) :
    (x, t) ∈ (k2Obj hc S).carrier.carrier ↔
      ((1 : Gamma M).val < vfValue (x 0) ∧ vfValue (x 1) = (1 : Gamma M).val) ∧
        (1 : Gamma M).val ≤ vfValue (x 2) :=
  mem_product3 hc S (maxObj hc S) (unitsObj hc S) (intObj hc S) x t

end FourierSection2.Bounded
