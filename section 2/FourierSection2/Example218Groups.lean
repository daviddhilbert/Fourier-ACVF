import FourierSection2.IwahoriGroups
import FourierSection2.GammaSubgroup

/-!
# Example 2.18 over `VF`: `χ_*(A)`, `W`, `W̃`

`IwahoriGroups.lean` treats `SL₂` over any valued field. Here the field is `VF`, with the
valuation `val` (upstream `presentationValuation`, Mathlib's convention) whose order is the
reverse of that of the paper's `v : VF → Γ ∪ {∞}` (`val_le_iff`).

* **`χ_*(A) = A / A_𝒪 ≅ Γ`**: the valuation of the upper left entry,
  `chi : A →* Γ`, is surjective with kernel `A_𝒪 = A ∩ K` (`chi_surjective`, `ker_chi`), so
  `chiStar : A ⧸ A_𝒪 ≃* Γ`.
* **The normalizer** `N_G(A) = A ∪ wA` (`mem_normalizer_iff`), `w² = -1 ∈ A_𝒪`, and
  `w a w⁻¹ = a⁻¹` on `A` (`wSL_conj`).
* **`W̃ = N_G(A) / A_𝒪 ≅ Γ ⋊ {±1}`**, `{±1}` acting on `Γ` by inversion (`extWeylEquiv`,
  through `psi`, with `ker_psi`); **`W = N_K(A) / A_𝒪 ≅ {±1}`** (`weylEquiv`, `ker_weylHom`);
  so `W̃ = W ⋉ χ_*(A)` with `w` acting by the sign. **The image of `w` in `W̃` has order `2`**
  (`orderOf_wbar`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open Matrix
open scoped MatrixGroups
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open FourierSection2.SL2

namespace FourierSection2.Example218

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The valuation of `VF`, in Mathlib's multiplicative convention. -/
abbrev val : Valuation (VFType (M := M)) (Values.presentationType (M := M)) :=
  Values.presentationValuation

theorem val_le_iff (x y : VFType (M := M)) :
    val x ≤ val y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
  (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)

theorem val_le_one_iff (x : VFType (M := M)) : val x ≤ 1 ↔ 1 ≤ Values.vfValueHom x := by
  have h := val_le_iff (M := M) x 1
  rwa [map_one, map_one] at h

theorem val_eq_one_iff (x : VFType (M := M)) : val x = 1 ↔ Values.vfValueHom x = 1 := by
  constructor
  · intro h
    apply le_antisymm
    · have h1 := (val_le_iff (M := M) 1 x).mp (by rw [map_one, h])
      rwa [map_one] at h1
    · have h1 := (val_le_iff (M := M) x 1).mp (by rw [map_one, h])
      rwa [map_one] at h1
  · intro h
    apply le_antisymm
    · have h1 := (val_le_iff (M := M) x 1).mpr (by rw [map_one, h])
      rwa [map_one] at h1
    · have h1 := (val_le_iff (M := M) 1 x).mpr (by rw [map_one, h])
      rwa [map_one] at h1

theorem vfValue_ne_infinity {x : VFType (M := M)} (hx : x ≠ 0) :
    Values.vfValueHom x ≠ Values.infinity := by
  intro h
  exact hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp h))

/-- The value `v(x) ∈ Γ` of `x ≠ 0` (and `1` at `0`). -/
def gammaOf (x : VFType (M := M)) : Values.Gamma (M := M) :=
  if h : x = 0 then 1 else ⟨Values.vfValueHom x, vfValue_ne_infinity h⟩

theorem gammaOf_val {x : VFType (M := M)} (hx : x ≠ 0) : (gammaOf x).val = Values.vfValueHom x := by
  rw [gammaOf, dif_neg hx]

theorem gammaOf_mul {x y : VFType (M := M)} (hx : x ≠ 0) (hy : y ≠ 0) :
    gammaOf (x * y) = gammaOf x * gammaOf y := by
  apply Subtype.ext
  rw [gammaOf_val (mul_ne_zero hx hy), Values.gamma_val_mul, gammaOf_val hx, gammaOf_val hy, map_mul]

theorem gammaOf_one : gammaOf (1 : VFType (M := M)) = 1 := by
  apply Subtype.ext
  rw [gammaOf_val one_ne_zero, map_one, Values.gamma_val_one]

theorem gammaOf_inv {x : VFType (M := M)} (hx : x ≠ 0) : gammaOf x⁻¹ = (gammaOf x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← gammaOf_mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, gammaOf_one]

theorem vfValue_neg (x : VFType (M := M)) : Values.vfValueHom (-x) = Values.vfValueHom x := by
  apply le_antisymm
  · exact (val_le_iff x (-x)).mp (by rw [Valuation.map_neg])
  · exact (val_le_iff (-x) x).mp (by rw [Valuation.map_neg])

theorem gammaOf_neg {x : VFType (M := M)} (hx : x ≠ 0) : gammaOf (-x) = gammaOf x := by
  apply Subtype.ext
  rw [gammaOf_val (neg_ne_zero.mpr hx), gammaOf_val hx, vfValue_neg]

theorem gammaOf_eq_one_iff {x : VFType (M := M)} (hx : x ≠ 0) : gammaOf x = 1 ↔ val x = 1 := by
  rw [val_eq_one_iff, ← gammaOf_val hx]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Subtype.ext h

theorem gammaOf_surjective (γ : Values.Gamma (M := M)) :
    ∃ x : VFType (M := M), x ≠ 0 ∧ gammaOf x = γ := by
  obtain ⟨t, ht0, htγ⟩ := Values.gamma_has_nonzero_representative γ
  obtain ⟨b, hb⟩ := CanonicalRV.encodedRv_surjective t
  have hb0 : b ≠ 0 := by
    intro hz
    exact ht0 ((congrArg Subtype.val hb).symm.trans ((CanonicalRV.encodedRv_zero_iff _).mpr hz))
  refine ⟨b, hb0, Subtype.ext ?_⟩
  rw [gammaOf_val hb0]
  exact (congrArg Values.vrv hb).trans htγ

/-- Some `t ≠ 0` with `t² ≠ 1`: a preimage of a nontrivial value. -/
theorem exists_sq_ne_one : ∃ t : VFType (M := M), t ≠ 0 ∧ t ^ 2 ≠ 1 := by
  obtain ⟨γ, hγ⟩ := exists_ne (1 : Values.Gamma (M := M))
  obtain ⟨t, ht0, htγ⟩ := gammaOf_surjective γ
  refine ⟨t, ht0, fun h => hγ ?_⟩
  have h2 : γ * γ = 1 := by rw [← htγ, ← gammaOf_mul ht0 ht0, ← sq, h, gammaOf_one]
  rcases lt_trichotomy γ 1 with hl | he | hg
  · exact absurd h2 (ne_of_lt (mul_lt_one' hl hl))
  · exact he
  · exact absurd h2 (ne_of_gt (one_lt_mul' hg hg))

/-! ### `χ_*(A) = A / A_𝒪 ≅ Γ` -/

/-- `A_𝒪 = A ∩ K` inside `A`. -/
abbrev AO : Subgroup (diagSL : Subgroup SL(2, VFType (M := M))) :=
  (diagSL ⊓ intSL val).subgroupOf diagSL

theorem diag_entry_ne_zero (a : SL(2, VFType (M := M))) (ha : a ∈ diagSL) : a 0 0 ≠ 0 :=
  diag_corner_ne_zero ha.2

theorem diag_det (a : SL(2, VFType (M := M))) (ha : a ∈ diagSL) : a 0 0 * a 1 1 = 1 := by
  have := det_eq a
  rw [ha.1, zero_mul, sub_zero] at this
  exact this

/-- **`χ`: the valuation of the upper left entry**, `A →* Γ`. -/
def chi : (diagSL : Subgroup SL(2, VFType (M := M))) →* Values.Gamma (M := M) where
  toFun a := gammaOf ((a : SL(2, VFType (M := M))) 0 0)
  map_one' := gammaOf_one
  map_mul' a b := by
    show gammaOf (((a : SL(2, VFType (M := M))) * b) 0 0) = _
    rw [SL2.mul_apply', a.2.1, zero_mul, add_zero]
    exact gammaOf_mul (diag_entry_ne_zero _ a.2) (diag_entry_ne_zero _ b.2)

theorem chi_surjective : Function.Surjective (chi (M := M)) := by
  intro γ
  obtain ⟨x, hx, hxγ⟩ := gammaOf_surjective γ
  exact ⟨⟨diagElt x hx, ⟨rfl, rfl⟩⟩, hxγ⟩

theorem ker_chi : (chi (M := M)).ker = AO := by
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  have ha0 := diag_entry_ne_zero _ a.2
  have hdet := diag_det _ a.2
  change gammaOf ((a : SL(2, VFType (M := M))) 0 0) = 1 ↔ _
  rw [gammaOf_eq_one_iff ha0]
  constructor
  · intro h
    refine ⟨a.2, ?_⟩
    have h11 : (a : SL(2, VFType (M := M))) 1 1 = ((a : SL(2, VFType (M := M))) 0 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right hdet
    intro i j
    fin_cases i <;> fin_cases j
    · exact h.le
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [a.2.1, map_zero]; exact zero_le
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [a.2.2, map_zero]; exact zero_le
    · simp only [Fin.isValue, Fin.mk_one]; rw [h11, map_inv₀, h, inv_one]
  · rintro ⟨_, hK⟩
    exact v_eq_one_of_mul val (hK 0 0) (hK 1 1) (by rw [hdet, map_one])

instance : (AO (M := M)).Normal := by rw [← ker_chi]; infer_instance

/-- **`χ_*(A) = A / A_𝒪 ≅ Γ`**. -/
def chiStar : (diagSL : Subgroup SL(2, VFType (M := M))) ⧸ (AO (M := M)) ≃* Values.Gamma (M := M) :=
  (QuotientGroup.quotientMulEquivOfEq ker_chi.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective chi chi_surjective)

/-! ### The normalizer and the Weyl groups -/

/-- `N_G(A)`. -/
abbrev normA : Subgroup SL(2, VFType (M := M)) :=
  Subgroup.normalizer ((diagSL : Subgroup SL(2, VFType (M := M))) : Set SL(2, VFType (M := M)))

/-- **`N_G(A) = A ∪ wA`**. -/
theorem mem_normalizer_iff (n : SL(2, VFType (M := M))) :
    n ∈ normA ↔ n ∈ diagSL ∨ ∃ a ∈ diagSL, n = wSL * a :=
  mem_normalizer_diagSL_iff exists_sq_ne_one n

/-- **`w` acts on `A` by inversion.** -/
theorem wSL_conj (a : SL(2, VFType (M := M))) (ha : a ∈ diagSL) : wSL * a * wSL⁻¹ = a⁻¹ := by
  rw [SL2.ext_iff']
  simp only [SL2.mul_apply', inv_apply_00, inv_apply_01, inv_apply_10, inv_apply_11, wSL, mk_00,
    mk_01, mk_10, mk_11, ha.1, ha.2]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- `w² = -1 ∈ A_𝒪`. -/
theorem wSL_sq_mem : (wSL : SL(2, VFType (M := M))) * wSL ∈ diagSL ⊓ intSL val := by
  rw [wSL_mul_wSL]; exact negOneSL_mem val

/-- The action of `{±1}` on `Γ`: `-1` acts by inversion. -/
def invAction : ℤˣ →* MulAut (Values.Gamma (M := M)) where
  toFun u := if u = 1 then 1 else MulEquiv.inv _
  map_one' := if_pos rfl
  map_mul' u u' := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or u' with rfl | rfl
    · simp
    · simp
    · simp
    · show (if (-1 : ℤˣ) * -1 = 1 then 1 else MulEquiv.inv _) =
        (if (-1 : ℤˣ) = 1 then 1 else MulEquiv.inv _) * (if (-1 : ℤˣ) = 1 then 1 else MulEquiv.inv _)
      rw [if_pos (by decide : (-1 : ℤˣ) * -1 = 1), if_neg (by decide : (-1 : ℤˣ) ≠ 1)]
      ext γ
      simp

theorem invAction_neg_one (γ : Values.Gamma (M := M)) : invAction (-1) γ = γ⁻¹ := by
  simp only [invAction, MonoidHom.coe_mk, OneHom.coe_mk, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
  rfl

theorem invAction_one' (γ : Values.Gamma (M := M)) : invAction 1 γ = γ := by
  simp only [map_one, MulAut.one_apply]

/-- An element of `N_G(A)` is diagonal or antidiagonal. -/
theorem normA_cases {n : SL(2, VFType (M := M))} (hn : n ∈ normA) :
    (n 0 1 = 0 ∧ n 1 0 = 0) ∨ (n 0 0 = 0 ∧ n 1 1 = 0) := by
  rcases (mem_normalizer_iff n).mp hn with h | ⟨a, ha, rfl⟩
  · exact Or.inl h
  · right
    refine ⟨?_, ?_⟩ <;> simp [SL2.mul_apply', wSL, ha.1, ha.2]

theorem antidiag_ne_zero {n : SL(2, VFType (M := M))} (h : n 0 0 = 0) :
    n 0 1 ≠ 0 ∧ n 1 0 ≠ 0 := by
  have hdet := det_eq n
  rw [h, zero_mul, zero_sub] at hdet
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩ <;> rw [h0] at hdet <;> simp at hdet

/-- **`Ψ : N_G(A) → Γ ⋊ {±1}`**: `diag(a, a⁻¹) ↦ (v(a), 1)`, `(0 b; c 0) ↦ (v(b), -1)`. -/
def psiFun (n : SL(2, VFType (M := M))) : Values.Gamma (M := M) ⋊[invAction] ℤˣ :=
  if n 1 0 = 0 then ⟨gammaOf (n 0 0), 1⟩ else ⟨gammaOf (n 0 1), -1⟩

theorem psiFun_diag {n : SL(2, VFType (M := M))} (h : n 1 0 = 0) :
    psiFun n = ⟨gammaOf (n 0 0), 1⟩ := by rw [psiFun, if_pos h]

theorem psiFun_anti {n : SL(2, VFType (M := M))} (h : n 1 0 ≠ 0) :
    psiFun n = ⟨gammaOf (n 0 1), -1⟩ := by rw [psiFun, if_neg h]

theorem psiFun_mul {n n' : SL(2, VFType (M := M))} (hn : n ∈ normA) (hn' : n' ∈ normA) :
    psiFun (n * n') = psiFun n * psiFun n' := by
  have dn := det_eq n
  have dn' := det_eq n'
  rcases normA_cases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases normA_cases hn' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · -- diagonal, diagonal
    have hx := diag_corner_ne_zero h2
    have hx' := diag_corner_ne_zero h2'
    rw [psiFun_diag h2, psiFun_diag h2', psiFun_diag (by rw [SL2.mul_apply', h2, h2']; ring)]
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left]
      simp only [invAction_one']
      rw [SL2.mul_apply', h1, zero_mul, add_zero, gammaOf_mul hx hx']
    · rw [SemidirectProduct.mul_right, mul_one]
  · -- diagonal, antidiagonal
    have hx := diag_corner_ne_zero h2
    obtain ⟨hb', hc'⟩ := antidiag_ne_zero h1'
    rw [h2, h1, mul_zero, sub_zero] at dn
    have h11 : n 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one dn
    have hne : (n * n') 1 0 ≠ 0 := by
      rw [SL2.mul_apply', h2, zero_mul, zero_add]; exact mul_ne_zero h11 hc'
    rw [psiFun_diag h2, psiFun_anti hc', psiFun_anti hne]
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left]
      simp only [invAction_one']
      rw [SL2.mul_apply', h1, zero_mul, add_zero, gammaOf_mul hx hb']
    · rw [SemidirectProduct.mul_right, one_mul]
  · -- antidiagonal, diagonal
    obtain ⟨hb, hc⟩ := antidiag_ne_zero h1
    have hx' := diag_corner_ne_zero h2'
    rw [h2', h1', mul_zero, sub_zero] at dn'
    have hs : n' 1 1 = (n' 0 0)⁻¹ := eq_inv_of_mul_eq_one_right dn'
    have hne : (n * n') 1 0 ≠ 0 := by
      rw [SL2.mul_apply', h2, zero_mul, add_zero]; exact mul_ne_zero hc hx'
    rw [psiFun_anti hc, psiFun_diag h2', psiFun_anti hne]
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left]
      show _ = gammaOf (n 0 1) * invAction (-1) (gammaOf (n' 0 0))
      rw [invAction_neg_one, SL2.mul_apply', h1, zero_mul, zero_add, hs,
        gammaOf_mul hb (inv_ne_zero hx'), gammaOf_inv hx']
    · rw [SemidirectProduct.mul_right, mul_one]
  · -- antidiagonal, antidiagonal
    obtain ⟨hb, hc⟩ := antidiag_ne_zero h1
    obtain ⟨hb', hc'⟩ := antidiag_ne_zero h1'
    rw [h1', h2', mul_zero, zero_sub] at dn'
    have hc'e : n' 1 0 = -(n' 0 1)⁻¹ := by
      field_simp
      linear_combination -dn'
    have heq : (n * n') 1 0 = 0 := by rw [SL2.mul_apply', h2, h1']; ring
    rw [psiFun_anti hc, psiFun_anti hc', psiFun_diag heq]
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left]
      show _ = gammaOf (n 0 1) * invAction (-1) (gammaOf (n' 0 1))
      rw [invAction_neg_one, SL2.mul_apply', h1, zero_mul, zero_add, hc'e,
        gammaOf_mul hb (neg_ne_zero.mpr (inv_ne_zero hb')), gammaOf_neg (inv_ne_zero hb'),
        gammaOf_inv hb']
    · show (1 : ℤˣ) = (-1) * (-1); decide

/-- **`Ψ`** as a homomorphism on `N_G(A)`. -/
def psi : (normA (M := M)) →* Values.Gamma (M := M) ⋊[invAction] ℤˣ where
  toFun n := psiFun (n : SL(2, VFType (M := M)))
  map_one' := by
    rw [Subgroup.coe_one, psiFun_diag one_apply_10, one_apply_00, gammaOf_one]
    rfl
  map_mul' n n' := psiFun_mul n.2 n'.2

theorem psi_surjective : Function.Surjective (psi (M := M)) := by
  rintro ⟨γ, u⟩
  obtain ⟨x, hx, hxγ⟩ := gammaOf_surjective γ
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine ⟨⟨diagElt x hx, Subgroup.le_normalizer ⟨rfl, rfl⟩⟩, ?_⟩
    show psiFun (diagElt x hx) = _
    rw [psiFun_diag rfl]
    simp only [diagElt, mk_00, hxγ]
  · let n : SL(2, VFType (M := M)) := mk 0 x (-x⁻¹) 0 (by field_simp; ring)
    have hn : n ∈ normA := by
      rw [mem_normalizer_iff]
      right
      refine ⟨diagElt x⁻¹ (inv_ne_zero hx), ⟨rfl, rfl⟩, ?_⟩
      rw [SL2.ext_iff']
      simp only [n, SL2.mul_apply', wSL, diagElt, mk_00, mk_01, mk_10, mk_11, inv_inv]
      refine ⟨by ring, by ring, by ring, by ring⟩
    refine ⟨⟨n, hn⟩, ?_⟩
    show psiFun n = _
    rw [psiFun_anti (by simp [n, hx])]
    simp only [n, mk_01, hxγ]

/-- `A_𝒪` inside `N_G(A)`. -/
abbrev AOn : Subgroup (normA (M := M)) := (diagSL ⊓ intSL val).subgroupOf normA

theorem ker_psi : (psi (M := M)).ker = AOn := by
  ext n
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change psiFun (n : SL(2, VFType (M := M))) = 1 ↔ _
  constructor
  · intro h
    by_cases h10 : (n : SL(2, VFType (M := M))) 1 0 = 0
    · rw [psiFun_diag h10] at h
      have hg : gammaOf ((n : SL(2, VFType (M := M))) 0 0) = 1 := congrArg SemidirectProduct.left h
      rcases normA_cases n.2 with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hd : (n : SL(2, VFType (M := M))) ∈ diagSL := ⟨h1, h2⟩
        have hAO : (⟨n, hd⟩ : (diagSL : Subgroup SL(2, VFType (M := M)))) ∈ AO := by
          rw [← ker_chi]; exact hg
        exact hAO
      · exact absurd h10 (antidiag_ne_zero h1).2
    · rw [psiFun_anti h10] at h
      exact absurd (congrArg SemidirectProduct.right h) (show (-1 : ℤˣ) ≠ 1 by decide)
  · rintro ⟨hd, hK⟩
    rw [psiFun_diag hd.2]
    have hAO : (⟨n, hd⟩ : (diagSL : Subgroup SL(2, VFType (M := M)))) ∈ AO := ⟨hd, hK⟩
    rw [← ker_chi] at hAO
    apply SemidirectProduct.ext
    · exact hAO
    · rfl

instance : (AOn (M := M)).Normal := by rw [← ker_psi]; infer_instance

/-- **The extended Weyl group** `W̃ = N_G(A) / A_𝒪`. -/
abbrev ExtWeyl := (normA (M := M)) ⧸ (AOn (M := M))

/-- **`W̃ ≅ Γ ⋊ {±1}`**, `-1` acting on `Γ = χ_*(A)` by inversion. -/
def extWeylEquiv : ExtWeyl (M := M) ≃* Values.Gamma (M := M) ⋊[invAction] ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq ker_psi.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective psi psi_surjective)

theorem extWeylEquiv_mk (n : normA (M := M)) :
    extWeylEquiv (QuotientGroup.mk n : ExtWeyl (M := M)) = psi n := rfl

/-- The image `w̄` of `w` in `W̃`. -/
def wbar : ExtWeyl (M := M) := QuotientGroup.mk (⟨wSL, wSL_mem_normalizer⟩ : normA (M := M))

/-- **The image of `w` in `W̃` has order `2`**. -/
theorem orderOf_wbar : orderOf (wbar (M := M)) = 2 := by
  rw [← MulEquiv.orderOf_eq extWeylEquiv, wbar, extWeylEquiv_mk]
  have hw : psi (⟨wSL, wSL_mem_normalizer⟩ : normA (M := M)) =
      (⟨1, -1⟩ : Values.Gamma (M := M) ⋊[invAction] ℤˣ) := by
    show psiFun wSL = _
    rw [psiFun_anti (by simp [wSL])]
    simp only [wSL, mk_01, gammaOf_one]
  rw [hw]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · apply SemidirectProduct.ext
    · rw [sq, SemidirectProduct.mul_left, map_one, mul_one]; rfl
    · rw [sq, SemidirectProduct.mul_right]; show (-1 : ℤˣ) * -1 = 1; decide
  · intro h
    exact (show (-1 : ℤˣ) ≠ 1 by decide) (congrArg SemidirectProduct.right h)

/-- `N_K(A) = N_G(A) ∩ K`. -/
abbrev normAK : Subgroup SL(2, VFType (M := M)) := normA ⊓ intSL val

/-- The sign of an element of `N_K(A)`: `1` on `A`, `-1` on `wA`. -/
def weylHom : (normAK (M := M)) →* ℤˣ :=
  SemidirectProduct.rightHom.comp (psi.comp (Subgroup.inclusion inf_le_left))

theorem weylHom_surjective : Function.Surjective (weylHom (M := M)) := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨⟨wSL, wSL_mem_normalizer, wSL_mem_intSL val⟩, ?_⟩
    show (psiFun wSL).right = -1
    rw [psiFun_anti (by simp [wSL])]

/-- `A_𝒪` inside `N_K(A)`. -/
abbrev AOk : Subgroup (normAK (M := M)) := (diagSL ⊓ intSL val).subgroupOf normAK

theorem ker_weylHom : (weylHom (M := M)).ker = AOk := by
  ext n
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change (psiFun (n : SL(2, VFType (M := M)))).right = 1 ↔ _
  constructor
  · intro h
    by_cases h10 : (n : SL(2, VFType (M := M))) 1 0 = 0
    · rcases normA_cases n.2.1 with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨⟨h1, h2⟩, n.2.2⟩
      · exact absurd h10 (antidiag_ne_zero h1).2
    · rw [psiFun_anti h10] at h
      exact absurd h (show (-1 : ℤˣ) ≠ 1 by decide)
  · rintro ⟨hd, _⟩
    rw [psiFun_diag hd.2]

instance : (AOk (M := M)).Normal := by rw [← ker_weylHom]; infer_instance

/-- **The Weyl group** `W = N_K(A) / A_𝒪 ≅ {±1}`, with representatives `1` and `w`. -/
def weylEquiv : (normAK (M := M)) ⧸ (AOk (M := M)) ≃* ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq ker_weylHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective weylHom weylHom_surjective)

end FourierSection2.Example218
