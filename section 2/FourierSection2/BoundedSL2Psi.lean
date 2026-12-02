import FourierSection2.BoundedVFExpr
import FourierSection2.BoundedExample218Maps

/-!
# `SL₂` in global coordinates for Example 2.18

A matrix `g = [[x, y], [z, w]] ∈ SL₂` has a nonzero first row. Its second row lies on the line
`{(z, w) : xw - yz = 1} = P(x, y) + VF·(x, y)`, with the base point `P(x, y) = (0, x⁻¹)` if `v(x) ≤ v(y)` and
`P(x, y) = (-y⁻¹, 0)` otherwise. The coordinates **`Ψ(g) = (x, y, s)`** with `(z, w) = P(x, y) + s (x, y)`, that
is `s = z/x` if `v(x) ≤ v(y)` and `s = w/y` otherwise, identify `SL₂` with `VF³ ∖ {x = y = 0}`; the two pieces
are clopen, so `Ψ` is a homeomorphism. In these coordinates the Haar form is `0`: on the first piece
`dx dy dz = |x| dx dy ds` and the Haar form of the chart `(x, y, z)` is `-v(x)`.

* `SL2Psi.ent p`: the entries of `Ψ⁻¹(p)` (`entE`, as expressions); `det_ent : det Ψ⁻¹(p) = 1`;
* `SL2Psi.psi m`: the coordinates of a matrix; `psi_ent : Ψ(Ψ⁻¹ p) = p`, `ent_psi : Ψ⁻¹(Ψ m) = m` for `det m = 1`;
* `SL2Psi.mu a x = Ψ(Ψ⁻¹(a) Ψ⁻¹(x)⁻¹)` (`muE`), the map of the convolution `(f * g)(a) = ∫ f(x) g(a x⁻¹)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section6

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

open VExpr

/-! ### Expressions -/

/-- The entries of `Ψ⁻¹(x, y, s)`: `[[x, y], [s x, x⁻¹ + s y]]` if `v(x) ≤ v(y)`,
`[[x, y], [s x - y⁻¹, s y]]` otherwise. -/
def entE : Fin 2 → Fin 2 → VExpr 3 :=
  ![![var 0, var 1],
    ![ite (var 0) (var 1) (mul (var 2) (var 0)) (sub (mul (var 2) (var 0)) (inv (var 1))),
      ite (var 0) (var 1) (add (inv (var 0)) (mul (var 2) (var 1))) (mul (var 2) (var 1))] ]

/-- The coordinates `Ψ` of a matrix of expressions. -/
def psiE {N : ℕ} (A : Fin 2 → Fin 2 → VExpr N) : Fin 3 → VExpr N :=
  ![A 0 0, A 0 1, ite (A 0 0) (A 0 1) (mul (A 1 0) (inv (A 0 0))) (mul (A 1 1) (inv (A 0 1)))]

/-- The product of two matrices of expressions. -/
def mulE {N : ℕ} (A B : Fin 2 → Fin 2 → VExpr N) : Fin 2 → Fin 2 → VExpr N :=
  fun i j => add (mul (A i 0) (B 0 j)) (mul (A i 1) (B 1 j))

/-- The adjugate (the inverse, in `SL₂`). -/
def adjE {N : ℕ} (A : Fin 2 → Fin 2 → VExpr N) : Fin 2 → Fin 2 → VExpr N :=
  ![![A 1 1, neg (A 0 1)], ![neg (A 1 0), A 0 0] ]

/-- `Ψ⁻¹` of the first three of six variables. -/
def entL : Fin 2 → Fin 2 → VExpr 6 := fun i j => subst (entE i j) (fun k => var (Fin.castAdd 3 k))

/-- `Ψ⁻¹` of the last three of six variables. -/
def entR : Fin 2 → Fin 2 → VExpr 6 := fun i j => subst (entE i j) (fun k => var (Fin.natAdd 3 k))

/-- **`μ(a, x) = Ψ(Ψ⁻¹(a) Ψ⁻¹(x)⁻¹)`** as expressions in `(a, x) ∈ VF⁶`. -/
def muE : Fin 3 → VExpr 6 := psiE (mulE entL (adjE entR))

/-! ### Values -/

/-- The chart test `v(x) ≤ v(y)`. -/
abbrev Chart1 (p : Fin 3 → VF M) : Prop := vfValue (p 0) ≤ vfValue (p 1)

/-- The entries of `Ψ⁻¹(p)`. -/
def ent (p : Fin 3 → VF M) (i j : Fin 2) : VF M := (entE i j).eval p

/-- The coordinates of a matrix. -/
def psi (m : Fin 2 → Fin 2 → VF M) : Fin 3 → VF M :=
  ![m 0 0, m 0 1, if vfValue (m 0 0) ≤ vfValue (m 0 1) then m 1 0 * (m 0 0)⁻¹ else m 1 1 * (m 0 1)⁻¹]

/-- The product of matrices. -/
def mmul (A B : Fin 2 → Fin 2 → VF M) : Fin 2 → Fin 2 → VF M := fun i j => A i 0 * B 0 j + A i 1 * B 1 j

/-- The adjugate. -/
def adj (A : Fin 2 → Fin 2 → VF M) : Fin 2 → Fin 2 → VF M := ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0] ]

/-- The determinant. -/
def det (A : Fin 2 → Fin 2 → VF M) : VF M := A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- **`μ(a, x) = Ψ(Ψ⁻¹(a) Ψ⁻¹(x)⁻¹)`.** -/
def mu (a x : Fin 3 → VF M) : Fin 3 → VF M := fun k => (muE k).eval (Fin.append a x)

theorem ent00 (p : Fin 3 → VF M) : ent p 0 0 = p 0 := rfl
theorem ent01 (p : Fin 3 → VF M) : ent p 0 1 = p 1 := rfl

theorem ent10 (p : Fin 3 → VF M) :
    ent p 1 0 = if Chart1 p then p 2 * p 0 else p 2 * p 0 - (p 1)⁻¹ := by
  show (VExpr.ite (var 0) (var 1) (mul (var 2) (var 0)) (sub (mul (var 2) (var 0)) (inv (var 1)))).eval p = _
  simp only [eval, eval_sub]

theorem ent11 (p : Fin 3 → VF M) :
    ent p 1 1 = if Chart1 p then (p 0)⁻¹ + p 2 * p 1 else p 2 * p 1 := by
  show (VExpr.ite (var 0) (var 1) (add (inv (var 0)) (mul (var 2) (var 1))) (mul (var 2) (var 1))).eval p = _
  simp only [eval]

theorem eval_psiE {N : ℕ} (A : Fin 2 → Fin 2 → VExpr N) (x : Fin N → VF M) (k : Fin 3) :
    (psiE A k).eval x = psi (fun i j => (A i j).eval x) k := by
  fin_cases k <;> rfl

theorem eval_mulE {N : ℕ} (A B : Fin 2 → Fin 2 → VExpr N) (x : Fin N → VF M) (i j : Fin 2) :
    (mulE A B i j).eval x = mmul (fun i j => (A i j).eval x) (fun i j => (B i j).eval x) i j := rfl

theorem eval_adjE {N : ℕ} (A : Fin 2 → Fin 2 → VExpr N) (x : Fin N → VF M) (i j : Fin 2) :
    (adjE A i j).eval x = adj (fun i j => (A i j).eval x) i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem eval_entL (a x : Fin 3 → VF M) (i j : Fin 2) : (entL i j).eval (Fin.append a x) = ent a i j := by
  rw [entL, eval_subst]
  congr 1
  funext k
  show Fin.append a x (Fin.castAdd 3 k) = a k
  exact Fin.append_left a x k

theorem eval_entR (a x : Fin 3 → VF M) (i j : Fin 2) : (entR i j).eval (Fin.append a x) = ent x i j := by
  rw [entR, eval_subst]
  congr 1
  funext k
  show Fin.append a x (Fin.natAdd 3 k) = x k
  exact Fin.append_right a x k

/-- **`μ(a, x) = Ψ(Ψ⁻¹(a) adj Ψ⁻¹(x))`.** -/
theorem mu_eq (a x : Fin 3 → VF M) : mu a x = psi (mmul (ent a) (adj (ent x))) := by
  funext k
  rw [mu, muE, eval_psiE]
  congr 2
  funext i j
  rw [eval_mulE]
  congr 1
  · funext i' j'
    exact eval_entL a x i' j'
  · funext i' j'
    rw [eval_adjE]
    congr 1
    funext i'' j''
    exact eval_entR a x i'' j''

/-! ### The algebra of the coordinates -/

/-- `p` is off the line `x = y = 0`. -/
def OffLine (p : Fin 3 → VF M) : Prop := p 0 ≠ 0 ∨ p 1 ≠ 0

theorem vfValue_zero_eq : vfValue (0 : VF M) = Values.infinity := (vfValue_eq_infinity_iff 0).mpr rfl

theorem ne0_of_chart1 {p : Fin 3 → VF M} (hp : OffLine p) (h : Chart1 p) : p 0 ≠ 0 := by
  rintro h0
  rcases hp with h0' | h1
  · exact h0' h0
  · apply h1
    have h' : vfValue (p 0) ≤ vfValue (p 1) := h
    rw [h0, vfValue_zero_eq] at h'
    exact (vfValue_eq_infinity_iff (p 1)).mp (le_antisymm (Values.le_infinity _) h')

theorem ne1_of_not_chart1 {p : Fin 3 → VF M} (h : ¬ Chart1 p) : p 1 ≠ 0 := by
  rintro h1
  apply h
  show vfValue (p 0) ≤ vfValue (p 1)
  rw [h1, vfValue_zero_eq]
  exact Values.le_infinity _

/-- **`det Ψ⁻¹(p) = 1`.** -/
theorem det_ent {p : Fin 3 → VF M} (hp : OffLine p) : det (ent p) = 1 := by
  simp only [det, ent00, ent01, ent10, ent11]
  by_cases h : Chart1 p
  · have h0 := ne0_of_chart1 hp h
    rw [if_pos h, if_pos h]
    field_simp
    ring
  · have h1 := ne1_of_not_chart1 h
    rw [if_neg h, if_neg h]
    field_simp
    ring

/-- **`Ψ(Ψ⁻¹ p) = p`.** -/
theorem psi_ent {p : Fin 3 → VF M} (hp : OffLine p) : psi (ent p) = p := by
  funext k
  fin_cases k
  · rfl
  · rfl
  · show (if vfValue (ent p 0 0) ≤ vfValue (ent p 0 1) then ent p 1 0 * (ent p 0 0)⁻¹
      else ent p 1 1 * (ent p 0 1)⁻¹) = p 2
    rw [ent00, ent01, ent10, ent11]
    by_cases h : Chart1 p
    · have h0 := ne0_of_chart1 hp h
      rw [if_pos h, if_pos h]
      field_simp
    · have h1 := ne1_of_not_chart1 h
      rw [if_neg h, if_neg h]
      field_simp

/-- The first row of a matrix of determinant `1` is nonzero. -/
theorem psi_offLine {m : Fin 2 → Fin 2 → VF M} (hm : det m = 1) : OffLine (psi m) := by
  by_contra h
  simp only [OffLine, not_or, not_not] at h
  have h0 : m 0 0 = 0 := h.1
  have h1 : m 0 1 = 0 := h.2
  simp only [det, h0, h1, zero_mul, sub_zero] at hm
  exact zero_ne_one hm

theorem psi_chart1_iff (m : Fin 2 → Fin 2 → VF M) : Chart1 (psi m) ↔ vfValue (m 0 0) ≤ vfValue (m 0 1) :=
  Iff.rfl

/-- **`Ψ⁻¹(Ψ m) = m`** for `det m = 1`. -/
theorem ent_psi {m : Fin 2 → Fin 2 → VF M} (hm : det m = 1) : ent (psi m) = m := by
  have hoff := psi_offLine hm
  funext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · show ent (psi m) 1 0 = m 1 0
    rw [ent10]
    by_cases h : Chart1 (psi m)
    · have h0 : m 0 0 ≠ 0 := ne0_of_chart1 hoff h
      rw [if_pos h]
      show (if vfValue (m 0 0) ≤ vfValue (m 0 1) then m 1 0 * (m 0 0)⁻¹ else m 1 1 * (m 0 1)⁻¹) * m 0 0 = m 1 0
      rw [if_pos ((psi_chart1_iff m).mp h)]
      field_simp
    · have h1 : m 0 1 ≠ 0 := ne1_of_not_chart1 h
      rw [if_neg h]
      show (if vfValue (m 0 0) ≤ vfValue (m 0 1) then m 1 0 * (m 0 0)⁻¹ else m 1 1 * (m 0 1)⁻¹) * m 0 0 -
        (m 0 1)⁻¹ = m 1 0
      rw [if_neg (fun h' => h ((psi_chart1_iff m).mpr h'))]
      have hd : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := hm
      field_simp
      linear_combination hd
  · show ent (psi m) 1 1 = m 1 1
    rw [ent11]
    by_cases h : Chart1 (psi m)
    · have h0 : m 0 0 ≠ 0 := ne0_of_chart1 hoff h
      rw [if_pos h]
      show (m 0 0)⁻¹ + (if vfValue (m 0 0) ≤ vfValue (m 0 1) then m 1 0 * (m 0 0)⁻¹
        else m 1 1 * (m 0 1)⁻¹) * m 0 1 = m 1 1
      rw [if_pos ((psi_chart1_iff m).mp h)]
      have hd : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := hm
      field_simp
      linear_combination -hd
    · have h1 : m 0 1 ≠ 0 := ne1_of_not_chart1 h
      rw [if_neg h]
      show (if vfValue (m 0 0) ≤ vfValue (m 0 1) then m 1 0 * (m 0 0)⁻¹ else m 1 1 * (m 0 1)⁻¹) * m 0 1 = m 1 1
      rw [if_neg (fun h' => h ((psi_chart1_iff m).mpr h'))]
      field_simp

theorem det_mmul (A B : Fin 2 → Fin 2 → VF M) : det (mmul A B) = det A * det B := by
  simp only [det, mmul]
  ring

theorem det_adj (A : Fin 2 → Fin 2 → VF M) : det (adj A) = det A := by
  simp only [det, adj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem mmul_adj_mmul (A B : Fin 2 → Fin 2 → VF M) (hB : det B = 1) : mmul (mmul A (adj B)) B = A := by
  have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := hB
  funext i j
  fin_cases j
  · show (A i 0 * B 1 1 + A i 1 * -B 1 0) * B 0 0 + (A i 0 * -B 0 1 + A i 1 * B 0 0) * B 1 0 = A i 0
    linear_combination (A i 0) * hd
  · show (A i 0 * B 1 1 + A i 1 * -B 1 0) * B 0 1 + (A i 0 * -B 0 1 + A i 1 * B 0 0) * B 1 1 = A i 1
    linear_combination (A i 1) * hd

/-- **`Ψ⁻¹(μ(a, x)) = Ψ⁻¹(a) Ψ⁻¹(x)⁻¹`.** -/
theorem ent_mu {a x : Fin 3 → VF M} (ha : OffLine a) (hx : OffLine x) :
    ent (mu a x) = mmul (ent a) (adj (ent x)) := by
  rw [mu_eq]
  exact ent_psi (by rw [det_mmul, det_adj, det_ent ha, det_ent hx, one_mul])

/-- **`a = Ψ(Ψ⁻¹(μ(a, x)) Ψ⁻¹(x))`**: `a` is recovered from `μ(a, x)` and `x`. -/
theorem eq_psi_mu {a x : Fin 3 → VF M} (ha : OffLine a) (hx : OffLine x) :
    a = psi (mmul (ent (mu a x)) (ent x)) := by
  rw [ent_mu ha hx, mmul_adj_mmul _ _ (det_ent hx), psi_ent ha]

/-! ### Bounded regions -/

/-- **`G_N`**: the points with `v(x) ≤ N` or `v(y) ≤ N`. A subset of `SL₂` is bounded (all four entries) iff
its coordinates are bounded and lie in some `G_N`. -/
def GDom (N : Gamma M) : Set (Fin 3 → VF M) := {p | vfValue (p 0) ≤ N.val ∨ vfValue (p 1) ≤ N.val}

/-- All coordinates have value at least `β`. -/
def Bdd (β : Gamma M) {n : ℕ} (p : Fin n → VF M) : Prop := ∀ j, β.val ≤ vfValue (p j)

theorem offLine_of_gDom {N : Gamma M} {p : Fin 3 → VF M} (h : p ∈ GDom N) : OffLine p := by
  rcases h with h | h
  · exact Or.inl (ne_zero_of_vfValue_le h)
  · exact Or.inr (ne_zero_of_vfValue_le h)

theorem lb_add {β : Gamma M} {a b : VF M} (ha : β.val ≤ vfValue a) (hb : β.val ≤ vfValue b) :
    β.val ≤ vfValue (a + b) := (le_min ha hb).trans (min_le_value_add a b)

theorem vfValue_neg' (a : VF M) : vfValue (-a) = vfValue a := SpecialTransformations.Section9.vfValue_neg a

theorem lb_sub {β : Gamma M} {a b : VF M} (ha : β.val ≤ vfValue a) (hb : β.val ≤ vfValue b) :
    β.val ≤ vfValue (a - b) := by
  rw [sub_eq_add_neg]
  exact lb_add ha (by rw [vfValue_neg']; exact hb)

theorem lb_mul {β γ : Gamma M} {a b : VF M} (ha : β.val ≤ vfValue a) (hb : γ.val ≤ vfValue b) :
    (β * γ).val ≤ vfValue (a * b) := by
  rw [vfValue_mul_eq]
  exact mul_le_mul' ha hb

theorem lb_mono {β γ : Gamma M} {a : VF M} (h : β ≤ γ) (ha : γ.val ≤ vfValue a) : β.val ≤ vfValue a :=
  (show β.val ≤ γ.val from h).trans ha

/-- The bound for the entries of `Ψ⁻¹(p)`, `p ∈ G_N` with coordinates bounded by `β`. -/
def entBound (N β : Gamma M) : Gamma M := min β (min (β * β) N⁻¹)

theorem chart1_le {N : Gamma M} {p : Fin 3 → VF M} (hp : p ∈ GDom N) (h : Chart1 p) : vfValue (p 0) ≤ N.val := by
  rcases hp with h0 | h1
  · exact h0
  · exact (show vfValue (p 0) ≤ vfValue (p 1) from h).trans h1

theorem not_chart1_le {N : Gamma M} {p : Fin 3 → VF M} (hp : p ∈ GDom N) (h : ¬ Chart1 p) :
    vfValue (p 1) ≤ N.val := by
  rcases hp with h0 | h1
  · exact (le_of_lt (lt_of_not_ge h)).trans h0
  · exact h1

/-- **The entries of `Ψ⁻¹(p)` are bounded.** -/
theorem ent_bdd {N β : Gamma M} {p : Fin 3 → VF M} (hp : p ∈ GDom N) (hb : Bdd β p) (i j : Fin 2) :
    (entBound N β).val ≤ vfValue (ent p i j) := by
  have h1 : entBound N β ≤ β := min_le_left _ _
  have h2 : entBound N β ≤ β * β := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : entBound N β ≤ N⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  fin_cases i <;> fin_cases j
  · exact lb_mono h1 (hb 0)
  · exact lb_mono h1 (hb 1)
  · show (entBound N β).val ≤ vfValue (ent p 1 0)
    rw [ent10]
    split_ifs with h
    · exact lb_mono h2 (lb_mul (hb 2) (hb 0))
    · exact lb_sub (lb_mono h2 (lb_mul (hb 2) (hb 0))) (lb_mono h3 (inv_le_vfValue_inv (not_chart1_le hp h)))
  · show (entBound N β).val ≤ vfValue (ent p 1 1)
    rw [ent11]
    split_ifs with h
    · exact lb_add (lb_mono h3 (inv_le_vfValue_inv (chart1_le hp h))) (lb_mono h2 (lb_mul (hb 2) (hb 1)))
    · exact lb_mono h2 (lb_mul (hb 2) (hb 1))

theorem mmul_bdd {E F : Gamma M} {A B : Fin 2 → Fin 2 → VF M} (hA : ∀ i j, E.val ≤ vfValue (A i j))
    (hB : ∀ i j, F.val ≤ vfValue (B i j)) (i j : Fin 2) : (E * F).val ≤ vfValue (mmul A B i j) :=
  lb_add (lb_mul (hA i 0) (hB 0 j)) (lb_mul (hA i 1) (hB 1 j))

/-- From `v(a) v(b) ≤ 1` and `v(b) ≥ E`: `v(a) ≤ E⁻¹`. -/
theorem le_inv_of_mul_le_one {E : Gamma M} {a b : VF M} (hab : vfValue a * vfValue b ≤ 1)
    (hb : E.val ≤ vfValue b) : vfValue a ≤ (E⁻¹).val := by
  have hE : E.val ≠ 0 := fun h => E.property (h.trans Values.infinity_eq_zero.symm)
  have h1 : vfValue a * E.val ≤ 1 := (mul_le_mul_right hb _).trans hab
  have h2 := mul_le_mul_left h1 (E.val)⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hE, mul_one, one_mul] at h2
  exact h2

/-- **A matrix of determinant `1` with bounded entries has coordinates in a bounded region.** -/
theorem psi_gDom_bdd {E : Gamma M} {m : Fin 2 → Fin 2 → VF M} (hm : det m = 1)
    (hE : ∀ i j, E.val ≤ vfValue (m i j)) :
    psi m ∈ GDom (E⁻¹) ∧ Bdd (min E (E * E)) (psi m) := by
  have hdet : m 0 0 * m 1 1 + -(m 0 1 * m 1 0) = 1 := by rw [← sub_eq_add_neg]; exact hm
  have hmin := min_le_value_add (m 0 0 * m 1 1) (-(m 0 1 * m 1 0))
  have hone : vfValue (1 : VF M) = 1 := Values.vf_value_one
  rw [hdet, hone, vfValue_neg', vfValue_mul_eq, vfValue_mul_eq] at hmin
  have hG : psi m ∈ GDom (E⁻¹) := by
    rcases min_le_iff.mp hmin with h | h
    · exact Or.inl (le_inv_of_mul_le_one h (hE 1 1))
    · exact Or.inr (le_inv_of_mul_le_one h (hE 1 0))
  refine ⟨hG, fun j => ?_⟩
  have h1 : min E (E * E) ≤ E := min_le_left _ _
  have h2 : min E (E * E) ≤ E * E := min_le_right _ _
  fin_cases j
  · exact lb_mono h1 (hE 0 0)
  · exact lb_mono h1 (hE 0 1)
  · show (min E (E * E)).val ≤ vfValue (if vfValue (m 0 0) ≤ vfValue (m 0 1) then m 1 0 * (m 0 0)⁻¹
      else m 1 1 * (m 0 1)⁻¹)
    have hEE : E * E = E * (E⁻¹)⁻¹ := by rw [inv_inv]
    split_ifs with h
    · exact lb_mono h2 (hEE ▸ lb_mul (hE 1 0) (inv_le_vfValue_inv (chart1_le hG h)))
    · exact lb_mono h2 (hEE ▸ lb_mul (hE 1 1) (inv_le_vfValue_inv (not_chart1_le hG h)))

/-- `μ(a, x)` is on the line `x = y = 0` when `a` is. -/
theorem mu_of_not_offLine {a : Fin 3 → VF M} (ha : ¬ OffLine a) (x : Fin 3 → VF M) : ¬ OffLine (mu a x) := by
  simp only [OffLine, not_or, not_not] at ha
  have he : ∀ i j, ent a i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ha.1
    · exact ha.2
    · show ent a 1 0 = 0
      rw [ent10]
      simp [ha.1, ha.2]
    · show ent a 1 1 = 0
      rw [ent11]
      simp [ha.1, ha.2]
  rw [mu_eq]
  simp only [OffLine, not_or, not_not, psi, mmul, he]
  simp

/-- The region of `a` when `x ∈ G_{N₁}` and `μ(a, x) ∈ G_{N₂}`, with coordinates bounded by `β₁`, `β₂`. -/
def aBound (N₁ β₁ N₂ β₂ : Gamma M) : Gamma M := entBound N₂ β₂ * entBound N₁ β₁

/-- **`a` lies in a bounded region when `x` and `μ(a, x)` do.** -/
theorem a_gDom_bdd {N₁ β₁ N₂ β₂ : Gamma M} {a x : Fin 3 → VF M} (hx : x ∈ GDom N₁) (hxb : Bdd β₁ x)
    (hm : mu a x ∈ GDom N₂) (hmb : Bdd β₂ (mu a x)) :
    a ∈ GDom (aBound N₁ β₁ N₂ β₂)⁻¹ ∧
      Bdd (min (aBound N₁ β₁ N₂ β₂) (aBound N₁ β₁ N₂ β₂ * aBound N₁ β₁ N₂ β₂)) a := by
  have hoffa : OffLine a := by
    by_contra h
    exact mu_of_not_offLine h x (offLine_of_gDom hm)
  have hoffx := offLine_of_gDom hx
  rw [eq_psi_mu hoffa hoffx]
  refine psi_gDom_bdd (by rw [det_mmul, det_ent (offLine_of_gDom hm), det_ent hoffx, one_mul]) ?_
  exact mmul_bdd (ent_bdd hm hmb) (ent_bdd hx hxb)

/-! ### Continuity of expressions -/

section Continuity

variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hv in
theorem eventually_close {α : Type} [TopologicalSpace α] {c : α → VF M} {x : α} (hc : ContinuousAt c x)
    (γ : Gamma M) : ∀ᶠ y in nhds x, γ.val < vfValue (c y - c x) := by
  have hF : ContinuousAt (fun y => (fun _ : Fin 1 => c y)) x := continuousAt_pi.mpr (fun _ => hc)
  have hB := hF.preimage_mem_nhds (vfBall_mem_nhds hv (fun _ : Fin 1 => c x) γ)
  filter_upwards [hB] with y hy
  exact hy 0

include hv in
theorem eventually_value_eq {α : Type} [TopologicalSpace α] {c : α → VF M} {x : α} (hc : ContinuousAt c x)
    (h0 : c x ≠ 0) : ∀ᶠ y in nhds x, vfValue (c y) = vfValue (c x) := by
  filter_upwards [eventually_close hv hc (finiteValue (c x) h0)] with y hy
  refine vfValue_eq_of_close (α := finiteValue (c x) h0) le_rfl ?_
  have e : vfValue (c x - c y) = vfValue (c y - c x) := SpecialTransformations.Section9.vfValue_sub_comm (c x) (c y)
  rw [e]
  exact hy

include hv in
theorem eventually_value_gt {α : Type} [TopologicalSpace α] {c : α → VF M} {x : α} (hc : ContinuousAt c x)
    (h0 : c x = 0) (γ : Gamma M) : ∀ᶠ y in nhds x, γ.val < vfValue (c y) := by
  filter_upwards [eventually_close hv hc γ] with y hy
  rwa [h0, sub_zero] at hy

theorem vfValue_lt_top {a : VF M} (ha : a ≠ 0) : vfValue a < Values.infinity := by
  refine lt_of_le_of_ne (Values.le_infinity _) (fun h => ha ((vfValue_eq_infinity_iff a).mp h))

include hv in
/-- **A comparison of valuations is locally constant** where the two sides are not both `0`. -/
theorem eventually_le_iff {α : Type} [TopologicalSpace α] {c d : α → VF M} {x : α} (hc : ContinuousAt c x)
    (hd : ContinuousAt d x) (h : c x ≠ 0 ∨ d x ≠ 0) :
    ∀ᶠ y in nhds x, (vfValue (c y) ≤ vfValue (d y) ↔ vfValue (c x) ≤ vfValue (d x)) := by
  by_cases hc0 : c x = 0
  · have hd0 : d x ≠ 0 := h.resolve_left (fun h' => h' hc0)
    filter_upwards [eventually_value_eq hv hd hd0, eventually_value_gt hv hc hc0 (finiteValue (d x) hd0)]
      with y h1 h2
    have hx : ¬ vfValue (c x) ≤ vfValue (d x) := by
      rw [hc0, vfValue_zero_eq]
      exact not_le.mpr (vfValue_lt_top hd0)
    have hy : ¬ vfValue (c y) ≤ vfValue (d y) := by
      rw [h1]
      exact not_le.mpr h2
    exact iff_of_false hy hx
  · by_cases hd0 : d x = 0
    · filter_upwards [eventually_value_eq hv hc hc0, eventually_value_gt hv hd hd0 (finiteValue (c x) hc0)]
        with y h1 h2
      have hx : vfValue (c x) ≤ vfValue (d x) := by
        rw [hd0, vfValue_zero_eq]
        exact Values.le_infinity _
      exact iff_of_true (by rw [h1]; exact h2.le) hx
    · filter_upwards [eventually_value_eq hv hc hc0, eventually_value_eq hv hd hd0] with y h1 h2
      rw [h1, h2]

/-- The conditions under which an expression is continuous at a point. -/
def Good {n : ℕ} : VExpr n → (Fin n → VF M) → Prop
  | .var _, _ => True
  | .zero, _ => True
  | .one, _ => True
  | .add e f, x => Good e x ∧ Good f x
  | .mul e f, x => Good e x ∧ Good f x
  | .neg e, x => Good e x
  | .inv e, x => Good e x ∧ e.eval x ≠ 0
  | .ite c d e f, x => Good c x ∧ Good d x ∧ (c.eval x ≠ 0 ∨ d.eval x ≠ 0) ∧
      (if vfValue (c.eval x) ≤ vfValue (d.eval x) then Good e x else Good f x)

include hv in
/-- **An expression is continuous at every good point.** -/
theorem continuousAt_eval {n : ℕ} : ∀ (e : VExpr n) (x : Fin n → VF M), Good e x → ContinuousAt e.eval x
  | .var i, x, _ => (continuous_apply i).continuousAt
  | .zero, x, _ => continuousAt_const
  | .one, x, _ => continuousAt_const
  | .add e f, x, h => (continuousAt_eval e x h.1).add (continuousAt_eval f x h.2)
  | .mul e f, x, h => (continuousAt_eval e x h.1).mul (continuousAt_eval f x h.2)
  | .neg e, x, h => (continuousAt_eval e x h).neg
  | .inv e, x, h => (continuousAt_eval e x h.1).inv₀ h.2
  | .ite c d e f, x, h => by
    obtain ⟨hc, hd, hne, hb⟩ := h
    have hev := eventually_le_iff hv (continuousAt_eval c x hc) (continuousAt_eval d x hd) hne
    by_cases hcd : vfValue (c.eval x) ≤ vfValue (d.eval x)
    · rw [if_pos hcd] at hb
      refine (continuousAt_eval e x hb).congr ?_
      filter_upwards [hev] with y hy
      show e.eval y = (if vfValue (c.eval y) ≤ vfValue (d.eval y) then e.eval y else f.eval y)
      rw [if_pos (hy.mpr hcd)]
    · rw [if_neg hcd] at hb
      refine (continuousAt_eval f x hb).congr ?_
      filter_upwards [hev] with y hy
      show f.eval y = (if vfValue (c.eval y) ≤ vfValue (d.eval y) then e.eval y else f.eval y)
      rw [if_neg (fun h' => hcd (hy.mp h'))]

/-- Goodness is preserved by substitution of good expressions. -/
theorem good_subst {n m : ℕ} (σ : Fin n → VExpr m) (x : Fin m → VF M) (hσ : ∀ i, Good (σ i) x) :
    ∀ e : VExpr n, Good e (fun i => (σ i).eval x) → Good (e.subst σ) x
  | .var i, _ => hσ i
  | .zero, _ => trivial
  | .one, _ => trivial
  | .add e f, h => ⟨good_subst σ x hσ e h.1, good_subst σ x hσ f h.2⟩
  | .mul e f, h => ⟨good_subst σ x hσ e h.1, good_subst σ x hσ f h.2⟩
  | .neg e, h => good_subst σ x hσ e h
  | .inv e, h => ⟨good_subst σ x hσ e h.1, by rw [eval_subst]; exact h.2⟩
  | .ite c d e f, h => by
    obtain ⟨hc, hd, hne, hb⟩ := h
    refine ⟨good_subst σ x hσ c hc, good_subst σ x hσ d hd, by rw [eval_subst, eval_subst]; exact hne, ?_⟩
    rw [eval_subst, eval_subst]
    split_ifs at hb ⊢ with hcd
    · exact good_subst σ x hσ e hb
    · exact good_subst σ x hσ f hb

theorem good_entE {p : Fin 3 → VF M} (hp : OffLine p) (i j : Fin 2) : Good (entE i j) p := by
  fin_cases i <;> fin_cases j
  · trivial
  · trivial
  · refine ⟨trivial, trivial, hp, ?_⟩
    split_ifs with h
    · exact ⟨trivial, trivial⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, ne1_of_not_chart1 h⟩
  · refine ⟨trivial, trivial, hp, ?_⟩
    split_ifs with h
    · exact ⟨⟨trivial, ne0_of_chart1 hp h⟩, trivial, trivial⟩
    · exact ⟨trivial, trivial⟩

theorem good_entL {a x : Fin 3 → VF M} (ha : OffLine a) (i j : Fin 2) : Good (entL i j) (Fin.append a x) := by
  refine good_subst (fun k => VExpr.var (Fin.castAdd 3 k)) (Fin.append a x) (fun _ => trivial) (entE i j) ?_
  have he : (fun k : Fin 3 => (VExpr.var (Fin.castAdd 3 k) : VExpr 6).eval (Fin.append a x)) = a := by
    funext k
    exact Fin.append_left a x k
  rw [he]
  exact good_entE ha i j

theorem good_entR {a x : Fin 3 → VF M} (hx : OffLine x) (i j : Fin 2) : Good (entR i j) (Fin.append a x) := by
  refine good_subst (fun k => VExpr.var (Fin.natAdd 3 k)) (Fin.append a x) (fun _ => trivial) (entE i j) ?_
  have he : (fun k : Fin 3 => (VExpr.var (Fin.natAdd 3 k) : VExpr 6).eval (Fin.append a x)) = x := by
    funext k
    exact Fin.append_right a x k
  rw [he]
  exact good_entE hx i j

theorem good_muE {a x : Fin 3 → VF M} (ha : OffLine a) (hx : OffLine x) (k : Fin 3) :
    Good (muE k) (Fin.append a x) := by
  have hB : ∀ i j, Good (mulE entL (adjE entR) i j) (Fin.append a x) := by
    intro i j
    have hR : ∀ i' j', Good (adjE entR i' j') (Fin.append a x) := by
      intro i' j'
      fin_cases i' <;> fin_cases j'
      · exact good_entR (a := a) hx 1 1
      · exact good_entR (a := a) hx 0 1
      · exact good_entR (a := a) hx 1 0
      · exact good_entR (a := a) hx 0 0
    exact ⟨⟨good_entL ha i 0, hR 0 j⟩, ⟨good_entL ha i 1, hR 1 j⟩⟩
  have hval : ∀ i j, (mulE entL (adjE entR) i j).eval (Fin.append a x) = mmul (ent a) (adj (ent x)) i j := by
    intro i j
    rw [eval_mulE]
    congr 1
    · funext i' j'
      exact eval_entL a x i' j'
    · funext i' j'
      rw [eval_adjE]
      congr 1
      funext i'' j''
      exact eval_entR a x i'' j''
  have hdet : det (mmul (ent a) (adj (ent x))) = 1 := by
    rw [det_mmul, det_adj, det_ent ha, det_ent hx, one_mul]
  have hoff := psi_offLine hdet
  fin_cases k
  · exact hB 0 0
  · exact hB 0 1
  · refine ⟨hB 0 0, hB 0 1, by rw [hval, hval]; exact hoff, ?_⟩
    rw [hval, hval]
    split_ifs with h
    · exact ⟨hB 1 0, hB 0 0, by rw [hval]; exact ne0_of_chart1 (p := psi (mmul (ent a) (adj (ent x)))) hoff h⟩
    · exact ⟨hB 1 1, hB 0 1, by rw [hval]; exact ne1_of_not_chart1 (p := psi (mmul (ent a) (adj (ent x)))) h⟩

include hv in
/-- **`μ` is continuous off the line.** -/
theorem continuousAt_muE {a x : Fin 3 → VF M} (ha : OffLine a) (hx : OffLine x) (k : Fin 3) :
    ContinuousAt (muE k).eval (Fin.append a x) :=
  continuousAt_eval hv _ _ (good_muE ha hx k)

end Continuity

end FourierSection2.Bounded.SL2Psi
