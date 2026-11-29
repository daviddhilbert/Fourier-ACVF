import Mathlib

/-!
# Example 2.18: the subgroups of `SL₂`

The group-theoretic part of Example 2.18, over any field `K` with a valuation
`v : Valuation K Γ₀` (Mathlib's multiplicative convention: `𝒪 = {v ≤ 1}`, `𝔪 = {v < 1}`,
`𝒰 = {v = 1}`). `FourierSection2.Example218` instantiates it with the valued field `VF`.

* `intSL v = G(𝒪) = K`, `diagSL = A`, `unipSL = N`, `unipOppSL = N̄`, `borelSL = B`,
  `borelOppSL = B̄`, and the Iwahori subgroup `iwahoriSL v = I`: the elements of `G(𝒪)` whose
  lower left entry lies in `𝔪`, i.e. the preimage of `B(𝒦)` under the residue map.
* `B = AN` and `B̄ = AN̄` (`mem_borelSL_iff`, `mem_borelOppSL_iff`).
* **The Iwasawa decomposition** `G = KAN` (`iwasawa`).
* **The normalizer of `A`** is `A ∪ wA` (`mem_normalizer_diagSL_iff`), with
  `w = (0 1; -1 0)` and `w² = -1 ∈ A ∩ K` (`wSL_mul_wSL`, `negOneSL_mem`).
* **The coordinates `Ĝ`** (`coordsSL g = (x, y, z)`, the first three entries): injective on
  `{x ≠ 0}` with image `{x ≠ 0}` (`coordsSL_injOn`, `secSL`), and on the complement `{x = 0}` the
  element is determined by `(y, w)` (`eq_of_corner_zero`), which is the statement that the
  complement has dimension `2`.
* **The sets `Î`, `K̂'`, `K̂''`**: `I` corresponds to `𝒰 × 𝒪 × 𝔪`
  (`mem_iwahoriSL_iff`); `K` with `x ∈ 𝒰` to `𝒰 × 𝒪 × 𝒪` (`mem_intSL_iff_of_unit`); `K` with
  `x ∈ 𝔪 ∖ {0}` to `y ∈ 𝒰`, `z ∈ -y⁻¹ + x 𝒪` (`mem_intSL_iff_of_max`), the display for `K̂''`
  in Example 2.18 with the sign corrected (the paper has `a⁻¹ + 𝔬(0, γ)`). The map `φ(x, y, z) = (x, y, (z + y⁻¹)/x)` and its inverse
  `(x, y, t) ↦ (x, y, x t - y⁻¹)` (`phiK''`, `psiK''`) are mutually inverse.
* **The Haar form** (`haar_left_jacobian`, `haar_right_jacobian`): for the left and right
  translations of `Ĝ` by `g`, the determinant of the matrix of partial derivatives (computed
  formally) is `X / x`, where `X` is the new upper left entry; so the form `τ = rv(x)⁻¹` is
  carried to itself (`τ(p) = τ(F p) · rv(J(p))`).
-/

open Matrix
open scoped MatrixGroups

namespace FourierSection2.SL2

variable {K : Type*} [Field K]

/-! ### Entries -/

theorem det_eq (g : SL(2, K)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

theorem mul_apply' (g h : SL(2, K)) (i j : Fin 2) :
    (g * h : SL(2, K)) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem inv_apply_00 (g : SL(2, K)) : (g⁻¹ : SL(2, K)) 0 0 = g 1 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
theorem inv_apply_01 (g : SL(2, K)) : (g⁻¹ : SL(2, K)) 0 1 = - g 0 1 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
theorem inv_apply_10 (g : SL(2, K)) : (g⁻¹ : SL(2, K)) 1 0 = - g 1 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
theorem inv_apply_11 (g : SL(2, K)) : (g⁻¹ : SL(2, K)) 1 1 = g 0 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl

theorem one_apply_00 : (1 : SL(2, K)) 0 0 = 1 := rfl
theorem one_apply_01 : (1 : SL(2, K)) 0 1 = 0 := rfl
theorem one_apply_10 : (1 : SL(2, K)) 1 0 = 0 := rfl
theorem one_apply_11 : (1 : SL(2, K)) 1 1 = 1 := rfl

/-- The element `(a b; c d)` of `SL₂`. -/
def mk (a b c d : K) (h : a * d - b * c = 1) : SL(2, K) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

@[simp] theorem mk_00 (a b c d : K) (h) : mk a b c d h 0 0 = a := rfl
@[simp] theorem mk_01 (a b c d : K) (h) : mk a b c d h 0 1 = b := rfl
@[simp] theorem mk_10 (a b c d : K) (h) : mk a b c d h 1 0 = c := rfl
@[simp] theorem mk_11 (a b c d : K) (h) : mk a b c d h 1 1 = d := rfl

theorem ext_iff' {g h : SL(2, K)} :
    g = h ↔ g 0 0 = h 0 0 ∧ g 0 1 = h 0 1 ∧ g 1 0 = h 1 0 ∧ g 1 1 = h 1 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h00, h01, h10, h11⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11

/-- `w = (0 1; -1 0)`. -/
def wSL : SL(2, K) := mk 0 1 (-1) 0 (by ring)

/-- `-1 = (-1 0; 0 -1)`. -/
def negOneSL : SL(2, K) := mk (-1) 0 0 (-1) (by ring)

theorem wSL_mul_wSL : (wSL : SL(2, K)) * wSL = negOneSL := by
  rw [ext_iff']
  simp only [mul_apply', wSL, negOneSL, mk_00, mk_01, mk_10, mk_11]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### The subgroups -/

/-- `A`: the diagonal matrices. -/
def diagSL : Subgroup SL(2, K) where
  carrier := {g | g 0 1 = 0 ∧ g 1 0 = 0}
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨?_, ?_⟩ <;> simp only [mul_apply', hg1, hg2, hh1, hh2] <;> ring
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    exact ⟨by rw [inv_apply_01, hg1, neg_zero], by rw [inv_apply_10, hg2, neg_zero]⟩

/-- `N`: the unipotent upper triangular matrices. -/
def unipSL : Subgroup SL(2, K) where
  carrier := {g | g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 1 0 = 0}
  mul_mem' := by
    rintro g h ⟨hg1, hg2, hg3⟩ ⟨hh1, hh2, hh3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_apply', hg1, hg2, hg3, hh1, hh2, hh3] <;> ring
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' := by
    rintro g ⟨hg1, hg2, hg3⟩
    exact ⟨by rw [inv_apply_00, hg2], by rw [inv_apply_11, hg1], by rw [inv_apply_10, hg3, neg_zero]⟩

/-- `N̄`: the unipotent lower triangular matrices. -/
def unipOppSL : Subgroup SL(2, K) where
  carrier := {g | g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 0 1 = 0}
  mul_mem' := by
    rintro g h ⟨hg1, hg2, hg3⟩ ⟨hh1, hh2, hh3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_apply', hg1, hg2, hg3, hh1, hh2, hh3] <;> ring
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' := by
    rintro g ⟨hg1, hg2, hg3⟩
    exact ⟨by rw [inv_apply_00, hg2], by rw [inv_apply_11, hg1], by rw [inv_apply_01, hg3, neg_zero]⟩

/-- `B`: the upper triangular matrices. -/
def borelSL : Subgroup SL(2, K) where
  carrier := {g | g 1 0 = 0}
  mul_mem' := by
    intro g h hg hh
    change (g * h : SL(2, K)) 1 0 = 0
    rw [mul_apply']
    change g 1 0 = 0 at hg
    change h 1 0 = 0 at hh
    rw [hg, hh]; ring
  one_mem' := rfl
  inv_mem' := by
    intro g hg
    change (g⁻¹ : SL(2, K)) 1 0 = 0
    change g 1 0 = 0 at hg
    rw [inv_apply_10, hg, neg_zero]

/-- `B̄`: the lower triangular matrices. -/
def borelOppSL : Subgroup SL(2, K) where
  carrier := {g | g 0 1 = 0}
  mul_mem' := by
    intro g h hg hh
    change (g * h : SL(2, K)) 0 1 = 0
    rw [mul_apply']
    change g 0 1 = 0 at hg
    change h 0 1 = 0 at hh
    rw [hg, hh]; ring
  one_mem' := rfl
  inv_mem' := by
    intro g hg
    change (g⁻¹ : SL(2, K)) 0 1 = 0
    change g 0 1 = 0 at hg
    rw [inv_apply_01, hg, neg_zero]

theorem diagSL_le_borelSL : (diagSL : Subgroup SL(2, K)) ≤ borelSL := fun _ h => h.2
theorem unipSL_le_borelSL : (unipSL : Subgroup SL(2, K)) ≤ borelSL := fun _ h => h.2.2
theorem diagSL_le_borelOppSL : (diagSL : Subgroup SL(2, K)) ≤ borelOppSL := fun _ h => h.1
theorem unipOppSL_le_borelOppSL : (unipOppSL : Subgroup SL(2, K)) ≤ borelOppSL := fun _ h => h.2.2

theorem diag_corner_ne_zero {g : SL(2, K)} (hg : g 1 0 = 0) : g 0 0 ≠ 0 := by
  intro h0
  have := det_eq g
  rw [h0, hg] at this
  simp at this

theorem diag_corner_ne_zero' {g : SL(2, K)} (hg : g 0 1 = 0) : g 1 1 ≠ 0 := by
  intro h0
  have := det_eq g
  rw [h0, hg] at this
  simp at this

/-- **`B = AN`**: an upper triangular matrix is `diag(a, a⁻¹)` times a unipotent one. -/
theorem mem_borelSL_iff (g : SL(2, K)) :
    g ∈ borelSL ↔ ∃ a ∈ diagSL, ∃ n ∈ unipSL, g = a * n := by
  constructor
  · intro hg
    change g 1 0 = 0 at hg
    have h0 := diag_corner_ne_zero hg
    have hdet := det_eq g
    rw [hg, mul_zero, sub_zero] at hdet
    refine ⟨mk (g 0 0) 0 0 (g 1 1) (by rw [hdet]; ring), ⟨rfl, rfl⟩,
      mk 1 (g 0 1 / g 0 0) 0 1 (by ring), ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [ext_iff']
    simp only [mul_apply', mk_00, mk_01, mk_10, mk_11]
    refine ⟨by ring, by field_simp; ring, by rw [hg]; ring, by ring⟩
  · rintro ⟨a, ha, n, hn, rfl⟩
    exact borelSL.mul_mem (diagSL_le_borelSL ha) (unipSL_le_borelSL hn)

/-- **`B̄ = AN̄`**. -/
theorem mem_borelOppSL_iff (g : SL(2, K)) :
    g ∈ borelOppSL ↔ ∃ a ∈ diagSL, ∃ n ∈ unipOppSL, g = a * n := by
  constructor
  · intro hg
    change g 0 1 = 0 at hg
    have h1 := diag_corner_ne_zero' hg
    have hdet := det_eq g
    rw [hg, zero_mul, sub_zero] at hdet
    refine ⟨mk (g 0 0) 0 0 (g 1 1) (by rw [hdet]; ring), ⟨rfl, rfl⟩,
      mk 1 0 (g 1 0 / g 1 1) 1 (by ring), ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [ext_iff']
    simp only [mul_apply', mk_00, mk_01, mk_10, mk_11]
    refine ⟨by ring, by rw [hg]; ring, by field_simp; ring, by ring⟩
  · rintro ⟨a, ha, n, hn, rfl⟩
    exact borelOppSL.mul_mem (diagSL_le_borelOppSL ha) (unipOppSL_le_borelOppSL hn)

/-! ### Subgroups defined by the valuation -/

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

theorem v_add_le_one {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a + b) ≤ 1 :=
  (v.map_add a b).trans (max_le ha hb)

theorem v_mul_le_one {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem v_mul_lt_one_left {a b : K} (ha : v a < 1) (hb : v b ≤ 1) : v (a * b) < 1 := by
  rw [map_mul]
  calc v a * v b ≤ v a * 1 := mul_le_mul' (le_refl _) hb
    _ = v a := mul_one _
    _ < 1 := ha

theorem v_mul_lt_one_right {a b : K} (ha : v a ≤ 1) (hb : v b < 1) : v (a * b) < 1 := by
  rw [mul_comm]; exact v_mul_lt_one_left v hb ha

/-- `K = G(𝒪)`: the matrices with entries in `𝒪`. -/
def intSL : Subgroup SL(2, K) where
  carrier := {g | ∀ i j, v (g i j) ≤ 1}
  mul_mem' := by
    intro g h hg hh i j
    rw [mul_apply']
    exact v_add_le_one v (v_mul_le_one v (hg _ _) (hh _ _)) (v_mul_le_one v (hg _ _) (hh _ _))
  one_mem' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [one_apply_00, one_apply_01, one_apply_10, one_apply_11]
  inv_mem' := by
    intro g hg i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]; rw [inv_apply_00]; exact hg 1 1
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [inv_apply_01, v.map_neg]; exact hg 0 1
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [inv_apply_10, v.map_neg]; exact hg 1 0
    · simp only [Fin.isValue, Fin.mk_one]; rw [inv_apply_11]; exact hg 0 0

/-- **The Iwahori subgroup `I`**: the elements of `G(𝒪)` whose lower left entry lies in `𝔪`,
that is, whose image in `G(𝒦)` is upper triangular. -/
def iwahoriSL : Subgroup SL(2, K) where
  carrier := {g | (∀ i j, v (g i j) ≤ 1) ∧ v (g 1 0) < 1}
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨(intSL v).mul_mem (show g ∈ intSL v from hg) (show h ∈ intSL v from hh), ?_⟩
    rw [mul_apply']
    exact (v.map_add _ _).trans_lt (max_lt (v_mul_lt_one_left v hg' (hh 0 0))
      (v_mul_lt_one_right v (hg 1 1) hh'))
  one_mem' := ⟨(intSL v).one_mem, by rw [one_apply_10, map_zero]; exact zero_lt_one⟩
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    exact ⟨(intSL v).inv_mem (show g ∈ intSL v from hg), by rw [inv_apply_10, v.map_neg]; exact hg'⟩

theorem iwahoriSL_le_intSL : iwahoriSL v ≤ intSL v := fun _ h => h.1

theorem negOneSL_mem : (negOneSL : SL(2, K)) ∈ diagSL ⊓ intSL v := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [negOneSL, mk]

theorem wSL_mem_intSL : (wSL : SL(2, K)) ∈ intSL v := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [wSL, mk]

/-! ### The Iwasawa decomposition -/

/-- **The Iwasawa decomposition `G = KAN`.** -/
theorem iwasawa (g : SL(2, K)) :
    ∃ k ∈ intSL v, ∃ a ∈ diagSL, ∃ n ∈ unipSL, g = k * a * n := by
  have hdet := det_eq g
  by_cases hle : v (g 1 0) ≤ v (g 0 0)
  · have ha : g 0 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero, le_zero_iff, map_eq_zero] at hle
      rw [h0, hle] at hdet
      simp at hdet
    let k : SL(2, K) := mk 1 0 (g 1 0 / g 0 0) 1 (by ring)
    have hk : k ∈ intSL v := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [k, mk, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, map_one,
        map_zero, le_refl, zero_le]
      rw [map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    have hb : k⁻¹ * g ∈ borelSL := by
      change (k⁻¹ * g : SL(2, K)) 1 0 = 0
      rw [mul_apply', inv_apply_10, inv_apply_11]
      simp only [k, mk_00, mk_10]
      field_simp
      ring
    obtain ⟨a, haA, n, hn, he⟩ := (mem_borelSL_iff _).mp hb
    refine ⟨k, hk, a, haA, n, hn, ?_⟩
    rw [mul_assoc, ← he, mul_inv_cancel_left]
  · replace hle := not_le.mp hle
    have hc : g 1 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hle
      exact not_lt_zero hle
    let k : SL(2, K) := mk (-(g 0 0 / g 1 0)) 1 (-1) 0 (by ring)
    have hk : k ∈ intSL v := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [k, mk, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, map_one,
        map_zero, le_refl, zero_le, v.map_neg]
      rw [map_div₀]
      exact div_le_one_of_le₀ hle.le zero_le
    have hb : k⁻¹ * g ∈ borelSL := by
      change (k⁻¹ * g : SL(2, K)) 1 0 = 0
      rw [mul_apply', inv_apply_10, inv_apply_11]
      simp only [k, mk_00, mk_10]
      field_simp
      ring
    obtain ⟨a, haA, n, hn, he⟩ := (mem_borelSL_iff _).mp hb
    refine ⟨k, hk, a, haA, n, hn, ?_⟩
    rw [mul_assoc, ← he, mul_inv_cancel_left]

/-! ### The normalizer of `A` -/

theorem conj_apply_01 (n h : SL(2, K)) :
    (n * h * n⁻¹ : SL(2, K)) 0 1 =
      (n 0 0 * h 0 0 + n 0 1 * h 1 0) * (- n 0 1) + (n 0 0 * h 0 1 + n 0 1 * h 1 1) * n 0 0 := by
  rw [mul_apply', inv_apply_01, inv_apply_11, mul_apply', mul_apply']

theorem conj_apply_10 (n h : SL(2, K)) :
    (n * h * n⁻¹ : SL(2, K)) 1 0 =
      (n 1 0 * h 0 0 + n 1 1 * h 1 0) * n 1 1 + (n 1 0 * h 0 1 + n 1 1 * h 1 1) * (- n 1 0) := by
  rw [mul_apply', inv_apply_00, inv_apply_10, mul_apply', mul_apply']

theorem wSL_mem_normalizer : (wSL : SL(2, K)) ∈ Subgroup.normalizer ((diagSL : Subgroup SL(2, K)) : Set SL(2, K)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  change (h 0 1 = 0 ∧ h 1 0 = 0) ↔ ((wSL * h * wSL⁻¹ : SL(2, K)) 0 1 = 0 ∧
    (wSL * h * wSL⁻¹ : SL(2, K)) 1 0 = 0)
  rw [conj_apply_01, conj_apply_10]
  simp only [wSL, mk_00, mk_01, mk_10, mk_11]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩ <;> simp [h1, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := h2; simp at this; exact this
    · have := h1; simp at this; exact this

/-- `diag(t, t⁻¹)`. -/
def diagElt (t : K) (ht : t ≠ 0) : SL(2, K) := mk t 0 0 t⁻¹ (by field_simp; ring)

/-- **The normalizer of `A` is `A ∪ wA`**, assuming some `t ≠ 0` with `t² ≠ 1`. -/
theorem mem_normalizer_diagSL_iff (ht : ∃ t : K, t ≠ 0 ∧ t ^ 2 ≠ 1) (n : SL(2, K)) :
    n ∈ Subgroup.normalizer ((diagSL : Subgroup SL(2, K)) : Set SL(2, K)) ↔ n ∈ diagSL ∨ ∃ a ∈ diagSL, n = wSL * a := by
  constructor
  · intro hn
    obtain ⟨t, ht0, ht1⟩ := ht
    have hm := (Subgroup.mem_normalizer_iff.mp hn (diagElt t ht0)).mp ⟨rfl, rfl⟩
    obtain ⟨h01, h10⟩ := hm
    rw [conj_apply_01] at h01
    rw [conj_apply_10] at h10
    simp only [diagElt, mk_00, mk_01, mk_10, mk_11] at h01 h10
    have htt : t - t⁻¹ ≠ 0 := by
      intro h
      apply ht1
      field_simp at h
      linear_combination h
    have hpq : n 0 0 * n 0 1 = 0 := by
      have : n 0 0 * n 0 1 * (t - t⁻¹) = 0 := by linear_combination -h01
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h htt
    have hrs : n 1 0 * n 1 1 = 0 := by
      have : n 1 0 * n 1 1 * (t - t⁻¹) = 0 := by linear_combination h10
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h htt
    have hdet := det_eq n
    rcases mul_eq_zero.mp hpq with hp | hq
    · -- `n = (0 q; r 0)`
      have hr : n 1 0 ≠ 0 := by
        intro hr; rw [hp, hr] at hdet; simp at hdet
      have hs : n 1 1 = 0 := (mul_eq_zero.mp hrs).resolve_left hr
      right
      refine ⟨wSL⁻¹ * n, ?_, by rw [mul_inv_cancel_left]⟩
      refine ⟨?_, ?_⟩
      · rw [mul_apply', inv_apply_00, inv_apply_01]; simp [wSL, hs]
      · rw [mul_apply', inv_apply_10, inv_apply_11]; simp [wSL, hp]
    · have hs : n 1 1 ≠ 0 := by
        intro hs; rw [hq, hs] at hdet; simp at hdet
      have hr : n 1 0 = 0 := (mul_eq_zero.mp hrs).resolve_right hs
      exact Or.inl ⟨hq, hr⟩
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Subgroup.le_normalizer h
    · exact Subgroup.mul_mem _ wSL_mem_normalizer (Subgroup.le_normalizer ha)

/-! ### The coordinates `Ĝ` -/

/-- `Ĝ`: the first three entries `(x, y, z)` of `(x y; z w)`. -/
def coordsSL (g : SL(2, K)) : K × K × K := (g 0 0, g 0 1, g 1 0)

/-- The section over `{x ≠ 0}`: `(x, y, z) ↦ (x y; z (1 + y z)/x)`. -/
def secSL (x y z : K) (hx : x ≠ 0) : SL(2, K) := mk x y z ((1 + y * z) / x) (by field_simp; ring)

theorem coordsSL_secSL (x y z : K) (hx : x ≠ 0) : coordsSL (secSL x y z hx) = (x, y, z) := rfl

theorem corner_eq (g : SL(2, K)) (hx : g 0 0 ≠ 0) : g 1 1 = (1 + g 0 1 * g 1 0) / g 0 0 := by
  have := det_eq g
  field_simp
  linear_combination this

/-- On `{x ≠ 0}` an element of `SL₂` is determined by `(x, y, z)`. -/
theorem coordsSL_injOn : Set.InjOn (coordsSL (K := K)) {g | g 0 0 ≠ 0} := by
  intro g hg h hh he
  simp only [coordsSL, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  rw [ext_iff']
  refine ⟨h1, h2, h3, ?_⟩
  rw [corner_eq g hg, corner_eq h hh, h1, h2, h3]

theorem secSL_coordsSL (g : SL(2, K)) (hx : g 0 0 ≠ 0) : secSL (g 0 0) (g 0 1) (g 1 0) hx = g := by
  rw [ext_iff']
  exact ⟨rfl, rfl, rfl, (corner_eq g hx).symm⟩

/-- **The complement of `{x ≠ 0}` has dimension `2`**: there, an element is determined by
`(y, w)`, with `y ≠ 0` and `z = -y⁻¹`. -/
theorem eq_of_corner_zero {g h : SL(2, K)} (hg : g 0 0 = 0) (hh : h 0 0 = 0)
    (hy : g 0 1 = h 0 1) (hw : g 1 1 = h 1 1) : g = h := by
  have dg := det_eq g
  have dh := det_eq h
  rw [hg] at dg
  rw [hh] at dh
  have hy0 : g 0 1 ≠ 0 := by intro h0; rw [h0] at dg; simp at dg
  rw [ext_iff']
  refine ⟨hg.trans hh.symm, hy, ?_, hw⟩
  have : g 0 1 * (g 1 0 - h 1 0) = 0 := by rw [hy] at dg ⊢; linear_combination dh - dg
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hy0
  · exact sub_eq_zero.mp h0

/-! ### The sets `Î`, `K̂'`, `K̂''` -/

theorem v_one_add_eq_one {a : K} (ha : v a < 1) : v (1 + a) = 1 := by
  rw [add_comm]
  have := v.map_add_eq_of_lt_right (x := a) (y := 1) (by rw [map_one]; exact ha)
  rw [this, map_one]

theorem v_eq_one_of_mul {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 := by
  rw [map_mul] at h
  apply le_antisymm ha
  by_contra hlt
  replace hlt := not_le.mp hlt
  have : v a * v b < 1 := (map_mul v a b) ▸ v_mul_lt_one_left v hlt hb
  rw [h] at this
  exact lt_irrefl _ this

/-- **`Î = 𝒰 × 𝒪 × 𝔪`**: `g ∈ I` iff `x ∈ 𝒰`, `y ∈ 𝒪`, `z ∈ 𝔪`. -/
theorem mem_iwahoriSL_iff (g : SL(2, K)) :
    g ∈ iwahoriSL v ↔ v (g 0 0) = 1 ∧ v (g 0 1) ≤ 1 ∧ v (g 1 0) < 1 := by
  have hdet := det_eq g
  constructor
  · rintro ⟨hg, hz⟩
    refine ⟨?_, hg 0 1, hz⟩
    have h1 : g 0 0 * g 1 1 = 1 + g 0 1 * g 1 0 := by linear_combination hdet
    have h2 : v (g 0 0 * g 1 1) = 1 := by rw [h1]; exact v_one_add_eq_one v (v_mul_lt_one_right v (hg 0 1) hz)
    exact v_eq_one_of_mul v (hg 0 0) (hg 1 1) h2
  · rintro ⟨hx, hy, hz⟩
    have hx0 : g 0 0 ≠ 0 := by intro h; rw [h, map_zero] at hx; exact zero_ne_one hx
    refine ⟨?_, hz⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact hx.le
    · exact hy
    · exact hz.le
    · simp only [Fin.isValue, Fin.mk_one]
      rw [corner_eq g hx0, map_div₀, hx, div_one]
      exact v_add_le_one v (by rw [map_one]) (v_mul_le_one v hy hz.le)

/-- **`K̂' = 𝒰 × 𝒪 × 𝒪`**: for `x ∈ 𝒰`, `g ∈ K` iff `y, z ∈ 𝒪`. -/
theorem mem_intSL_iff_of_unit (g : SL(2, K)) (hx : v (g 0 0) = 1) :
    g ∈ intSL v ↔ v (g 0 1) ≤ 1 ∧ v (g 1 0) ≤ 1 := by
  have hx0 : g 0 0 ≠ 0 := by intro h; rw [h, map_zero] at hx; exact zero_ne_one hx
  constructor
  · intro hg; exact ⟨hg 0 1, hg 1 0⟩
  · rintro ⟨hy, hz⟩ i j
    fin_cases i <;> fin_cases j
    · exact hx.le
    · exact hy
    · exact hz
    · simp only [Fin.isValue, Fin.mk_one]
      rw [corner_eq g hx0, map_div₀, hx, div_one]
      exact v_add_le_one v (by rw [map_one]) (v_mul_le_one v hy hz)

/-- **`K̂''`** (corrected sign): for `x ∈ 𝔪 ∖ {0}`, `g ∈ K` iff `y ∈ 𝒰` and
`z ∈ -y⁻¹ + x 𝒪`, i.e. `v((z + y⁻¹)/x) ≤ 1`. -/
theorem mem_intSL_iff_of_max (g : SL(2, K)) (hx : v (g 0 0) < 1) (hx0 : g 0 0 ≠ 0) :
    g ∈ intSL v ↔ v (g 0 1) = 1 ∧ v ((g 1 0 + (g 0 1)⁻¹) / g 0 0) ≤ 1 := by
  have hdet := det_eq g
  constructor
  · intro hg
    have h1 : g 0 1 * g 1 0 = -(1 - g 0 0 * g 1 1) := by linear_combination -hdet
    have h2 : v (g 0 1 * g 1 0) = 1 := by
      rw [h1, v.map_neg, sub_eq_add_neg]
      apply v_one_add_eq_one v
      rw [v.map_neg]; exact v_mul_lt_one_left v hx (hg 1 1)
    have hy := v_eq_one_of_mul v (hg 0 1) (hg 1 0) h2
    have hy0 : g 0 1 ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
    refine ⟨hy, ?_⟩
    have he : (g 1 0 + (g 0 1)⁻¹) / g 0 0 = g 1 1 / g 0 1 := by
      rw [div_eq_div_iff hx0 hy0, add_mul, inv_mul_cancel₀ hy0]
      linear_combination -hdet
    rw [he, map_div₀, hy, div_one]
    exact hg 1 1
  · rintro ⟨hy, ht⟩
    have hy0 : g 0 1 ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
    set t := (g 1 0 + (g 0 1)⁻¹) / g 0 0 with ht_def
    have hz : g 1 0 = -(g 0 1)⁻¹ + g 0 0 * t := by rw [ht_def]; field_simp; ring
    have hw : g 1 1 = g 0 1 * t := by
      rw [corner_eq g hx0, ht_def]
      field_simp
      ring
    intro i j
    fin_cases i <;> fin_cases j
    · exact hx.le
    · exact hy.le
    · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta]
      rw [hz]
      refine v_add_le_one v ?_ (v_mul_le_one v hx.le ht)
      rw [v.map_neg, map_inv₀, hy, inv_one]
    · simp only [Fin.isValue, Fin.mk_one]
      rw [hw, map_mul, hy, one_mul]
      exact ht

/-- `φ(x, y, z) = (x, y, (z + y⁻¹)/x)` on `K̂''`. -/
def phiK'' (p : K × K × K) : K × K × K := (p.1, p.2.1, (p.2.2 + p.2.1⁻¹) / p.1)

/-- `φ⁻¹(x, y, t) = (x, y, x t - y⁻¹)`. -/
def psiK'' (p : K × K × K) : K × K × K := (p.1, p.2.1, p.1 * p.2.2 - p.2.1⁻¹)

theorem psiK''_phiK'' (p : K × K × K) (hx : p.1 ≠ 0) : psiK'' (phiK'' p) = p := by
  obtain ⟨x, y, z⟩ := p
  simp only [phiK'', psiK'', Prod.mk.injEq, true_and]
  field_simp
  ring

theorem phiK''_psiK'' (p : K × K × K) (hx : p.1 ≠ 0) : phiK'' (psiK'' p) = p := by
  obtain ⟨x, y, t⟩ := p
  simp only [phiK'', psiK'', Prod.mk.injEq, true_and]
  field_simp
  ring

/-- The matrix of partial derivatives of `φ⁻¹` at `(x, y, t)`: lower triangular with diagonal
`1, 1, x`, so its determinant is `x`. -/
def psiK''Jac (x y t : K) : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, 0; t, y⁻¹ ^ 2, x]

theorem det_psiK''Jac (x y t : K) : (psiK''Jac x y t).det = x := by
  rw [psiK''Jac, Matrix.det_fin_three]
  simp

/-! ### The Haar form -/

/-- The matrix of partial derivatives of the left translation `h ↦ g h` in the coordinates
`(x, y, z)` of `Ĝ` (with `w = (1 + y z)/x`), at `(x, y, z)`, for `g = (a b; c d)`. -/
def leftJac (a b c d x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![a, 0, b; -(b * (1 + y * z)) / x ^ 2, a + b * z / x, b * y / x; c, 0, d]

/-- The matrix of partial derivatives of the right translation `h ↦ h g`. -/
def rightJac (a b c d x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![a, c, 0; b, d, 0; -(c * (1 + y * z)) / x ^ 2, z * c / x, a + y * c / x]

/-- **The Haar form is left invariant**: the Jacobian of `h ↦ g h` is `X / x`, `X = a x + b z`
the new upper left entry. -/
theorem haar_left_jacobian (a b c d x y z : K) (hg : a * d - b * c = 1) (hx : x ≠ 0) :
    (leftJac a b c d x y z).det = (a * x + b * z) / x := by
  rw [leftJac, Matrix.det_fin_three]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
    cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  field_simp
  linear_combination (a * x + b * z) * x * hg

/-- **The Haar form is right invariant**: the Jacobian of `h ↦ h g` is `X / x`, `X = x a + y c`. -/
theorem haar_right_jacobian (a b c d x y z : K) (hg : a * d - b * c = 1) (hx : x ≠ 0) :
    (rightJac a b c d x y z).det = (x * a + y * c) / x := by
  rw [rightJac, Matrix.det_fin_three]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
    cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  field_simp
  linear_combination (x * a + y * c) * x * hg

end FourierSection2.SL2
