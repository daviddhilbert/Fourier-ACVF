import FourierSection2.BoundedSL2Hecke

/-!
# Right translations on `SL₂` in the coordinates `Ψ`

For `β ∈ G` (coordinates in the base) with matrix `B = Ψ⁻¹(β)`, the right translation `g ↦ g B` is, in the
coordinates `Ψ(g) = (x, y, s)`,

  `R_β = λ_β ∘ τ_β`, `τ_β(x, y, s) = (x, y, s + c_β(x, y))`, `λ_β(x, y, s) = ((x, y) B, s)`,

where `c_β(r) = (P(r) B)ₖ / (r B)ₖ` (`k = 0` if `v((rB)₀) ≤ v((rB)₁)`, else `k = 1`) is the correction of the
base point `P`. `τ_β` is a fibrewise translation (`FibreAffine` with `a = 1`), `λ_β` is linear with
determinant `det B = 1`; both preserve the Haar form `0`. Hence the Haar integral is right invariant.

* `SL2Psi.ent_lam_tau : Ψ⁻¹(λ_β(τ_β p)) = Ψ⁻¹(p) B`;
* `Setting.Fun.rtrans β f`: the function `y ↦ f(y β⁻¹)` (`Fun.rtrans_value`), with
  **`Fun.integral_rtrans : ∫ f(y β⁻¹) dy = ∫ f`** for bounded `f`.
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
open scoped Matrix

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

open VExpr

/-! ### The correction `c_β` -/

/-- `c_β` as an expression in `(x, y, s, B₀₀, B₀₁, B₁₀, B₁₁)`. -/
def cE : VExpr (3 + 4) :=
  let r0 : VExpr (3 + 4) := add (mul (var 0) (var 3)) (mul (var 1) (var 5))
  let r1 : VExpr (3 + 4) := add (mul (var 0) (var 4)) (mul (var 1) (var 6))
  let P0 : VExpr (3 + 4) := ite (var 0) (var 1) zero (neg (inv (var 1)))
  let P1 : VExpr (3 + 4) := ite (var 0) (var 1) (inv (var 0)) zero
  let PB0 : VExpr (3 + 4) := add (mul P0 (var 3)) (mul P1 (var 5))
  let PB1 : VExpr (3 + 4) := add (mul P0 (var 4)) (mul P1 (var 6))
  ite r0 r1 (mul PB0 (inv r0)) (mul PB1 (inv r1))

/-- The entries of `B`, as a vector. -/
def bVec (B : Fin 2 → Fin 2 → VF M) : Fin 4 → VF M := ![B 0 0, B 0 1, B 1 0, B 1 1]

/-- The base point `P(r)`. -/
def P0 (p : Fin 3 → VF M) : VF M := if Chart1 p then 0 else -(p 1)⁻¹
def P1 (p : Fin 3 → VF M) : VF M := if Chart1 p then (p 0)⁻¹ else 0

/-- `r B`. -/
def rB0 (B : Fin 2 → Fin 2 → VF M) (p : Fin 3 → VF M) : VF M := p 0 * B 0 0 + p 1 * B 1 0
def rB1 (B : Fin 2 → Fin 2 → VF M) (p : Fin 3 → VF M) : VF M := p 0 * B 0 1 + p 1 * B 1 1

/-- `P(r) B`. -/
def PB0 (B : Fin 2 → Fin 2 → VF M) (p : Fin 3 → VF M) : VF M := P0 p * B 0 0 + P1 p * B 1 0
def PB1 (B : Fin 2 → Fin 2 → VF M) (p : Fin 3 → VF M) : VF M := P0 p * B 0 1 + P1 p * B 1 1

/-- **The correction `c_β(r)`.** -/
def cB (B : Fin 2 → Fin 2 → VF M) (p : Fin 3 → VF M) : VF M :=
  if vfValue (rB0 B p) ≤ vfValue (rB1 B p) then PB0 B p * (rB0 B p)⁻¹ else PB1 B p * (rB1 B p)⁻¹

theorem eval_cE (B : Fin 2 → Fin 2 → VF M) (p : Fin 3 → VF M) : cE.eval (Fin.append p (bVec B)) = cB B p := by
  have h0 : Fin.append p (bVec B) 0 = p 0 := Fin.append_left p (bVec B) 0
  have h1 : Fin.append p (bVec B) 1 = p 1 := Fin.append_left p (bVec B) 1
  have h3 : Fin.append p (bVec B) 3 = B 0 0 := Fin.append_right p (bVec B) 0
  have h4 : Fin.append p (bVec B) 4 = B 0 1 := Fin.append_right p (bVec B) 1
  have h5 : Fin.append p (bVec B) 5 = B 1 0 := Fin.append_right p (bVec B) 2
  have h6 : Fin.append p (bVec B) 6 = B 1 1 := Fin.append_right p (bVec B) 3
  simp only [cE, eval, h0, h1, h3, h4, h5, h6]
  rfl

theorem cB_update (B : Fin 2 → Fin 2 → VF M) (p : Fin 3 → VF M) (c : VF M) :
    cB B (Function.update p 2 c) = cB B p := by
  simp only [cB, rB0, rB1, PB0, PB1, P0, P1, Chart1, upd2_0, upd2_1]

theorem det_P {p : Fin 3 → VF M} (hp : OffLine p) : p 0 * P1 p - p 1 * P0 p = 1 := by
  unfold P0 P1
  split_ifs with h
  · have := ne0_of_chart1 hp h
    field_simp
    ring
  · have := ne1_of_not_chart1 h
    field_simp
    ring

theorem ent1_eq (p : Fin 3 → VF M) : ent p 1 0 = P0 p + p 2 * p 0 ∧ ent p 1 1 = P1 p + p 2 * p 1 := by
  rw [ent10, ent11]
  unfold P0 P1
  split_ifs <;> constructor <;> ring

/-! ### `λ_β ∘ τ_β` -/

/-- `λ_β(τ_β(p))`. -/
def lamTau (B : Fin 2 → Fin 2 → VF M) (p : Fin 3 → VF M) : Fin 3 → VF M := ![rB0 B p, rB1 B p, p 2 + cB B p]

/-- The first row of `p B` is nonzero. -/
theorem rB_ne {B : Fin 2 → Fin 2 → VF M} (hB : det B = 1) {p : Fin 3 → VF M} (hp : OffLine p) :
    OffLine (lamTau B p) := by
  by_contra h
  simp only [OffLine, not_or, not_not] at h
  have h0 : rB0 B p = 0 := h.1
  have h1 : rB1 B p = 0 := h.2
  have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := hB
  have e0 : p 0 = p 0 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by rw [hd, mul_one]
  have e1 : p 1 = p 1 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by rw [hd, mul_one]
  rcases hp with hp | hp
  · apply hp
    rw [e0]
    have : p 0 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) = rB0 B p * B 1 1 - rB1 B p * B 1 0 := by
      simp only [rB0, rB1]; ring
    rw [this, h0, h1]; ring
  · apply hp
    rw [e1]
    have : p 1 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) = rB1 B p * B 0 0 - rB0 B p * B 0 1 := by
      simp only [rB0, rB1]; ring
    rw [this, h0, h1]; ring

/-- **`Ψ⁻¹(λ_β(τ_β p)) = Ψ⁻¹(p) B`.** -/
theorem ent_lamTau {B : Fin 2 → Fin 2 → VF M} (hB : det B = 1) {p : Fin 3 → VF M} (hp : OffLine p) :
    ent (lamTau B p) = mmul (ent p) B := by
  have hoff := rB_ne hB hp
  have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := hB
  have hP := det_P hp
  have hkey : rB0 B p * PB1 B p - rB1 B p * PB0 B p = 1 := by
    have : rB0 B p * PB1 B p - rB1 B p * PB0 B p =
        (p 0 * P1 p - p 1 * P0 p) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
      simp only [rB0, rB1, PB0, PB1]; ring
    rw [this, hP, hd, one_mul]
  obtain ⟨e10, e11⟩ := ent1_eq p
  have q0 : lamTau B p 0 = rB0 B p := rfl
  have q1 : lamTau B p 1 = rB1 B p := rfl
  have q2 : lamTau B p 2 = p 2 + cB B p := rfl
  funext i j
  fin_cases i <;> fin_cases j
  · show rB0 B p = ent p 0 0 * B 0 0 + ent p 0 1 * B 1 0
    rfl
  · show rB1 B p = ent p 0 0 * B 0 1 + ent p 0 1 * B 1 1
    rfl
  · show ent (lamTau B p) 1 0 = ent p 1 0 * B 0 0 + ent p 1 1 * B 1 0
    rw [ent10 (lamTau B p), e10, e11]
    by_cases h : Chart1 (lamTau B p)
    · have h0 : rB0 B p ≠ 0 := ne0_of_chart1 hoff h
      have hc : vfValue (rB0 B p) ≤ vfValue (rB1 B p) := h
      rw [if_pos h, q0, q2, cB, if_pos hc]
      field_simp
      simp only [PB0, rB0]
      ring
    · have h1 : rB1 B p ≠ 0 := ne1_of_not_chart1 h
      have hc : ¬ vfValue (rB0 B p) ≤ vfValue (rB1 B p) := h
      rw [if_neg h, q0, q1, q2, cB, if_neg hc]
      field_simp
      simp only [PB0, PB1, rB0, rB1] at hkey ⊢
      linear_combination hkey
  · show ent (lamTau B p) 1 1 = ent p 1 0 * B 0 1 + ent p 1 1 * B 1 1
    rw [ent11 (lamTau B p), e10, e11]
    by_cases h : Chart1 (lamTau B p)
    · have h0 : rB0 B p ≠ 0 := ne0_of_chart1 hoff h
      have hc : vfValue (rB0 B p) ≤ vfValue (rB1 B p) := h
      rw [if_pos h, q0, q1, q2, cB, if_pos hc]
      field_simp
      simp only [PB0, PB1, rB0, rB1] at hkey ⊢
      linear_combination (-1 : VF M) * hkey
    · have h1 : rB1 B p ≠ 0 := ne1_of_not_chart1 h
      have hc : ¬ vfValue (rB0 B p) ≤ vfValue (rB1 B p) := h
      rw [if_neg h, q1, q2, cB, if_neg hc]
      field_simp
      simp only [PB1, rB1]
      ring

/-- **`R_β⁻¹ = μ(·, β)`**: `λ_β(τ_β(μ(y, β))) = y`. -/
theorem lamTau_mu {β y : Fin 3 → VF M} (hβ : OffLine β) (hy : OffLine y) :
    lamTau (ent β) (mu y β) = y := by
  have hB := det_ent hβ
  have hm : OffLine (mu y β) := by
    rw [mu_eq]
    exact psi_offLine (by rw [det_mmul, det_adj, det_ent hy, hB, one_mul])
  have h := ent_lamTau hB hm
  rw [ent_mu hy hβ] at h
  have h2 : mmul (mmul (ent y) (adj (ent β))) (ent β) = ent y := mmul_adj_mmul _ _ hB
  rw [h2] at h
  rw [← psi_ent (rB_ne hB hm), h, psi_ent hy]

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

open VExpr

theorem good_cE {B : Fin 2 → Fin 2 → VF M} (hB : det B = 1) {p : Fin 3 → VF M} (hp : OffLine p) :
    Good cE (Fin.append p (bVec B)) := by
  have h0 : Fin.append p (bVec B) 0 = p 0 := Fin.append_left p (bVec B) 0
  have h1 : Fin.append p (bVec B) 1 = p 1 := Fin.append_left p (bVec B) 1
  have h3 : Fin.append p (bVec B) 3 = B 0 0 := Fin.append_right p (bVec B) 0
  have h4 : Fin.append p (bVec B) 4 = B 0 1 := Fin.append_right p (bVec B) 1
  have h5 : Fin.append p (bVec B) 5 = B 1 0 := Fin.append_right p (bVec B) 2
  have h6 : Fin.append p (bVec B) 6 = B 1 1 := Fin.append_right p (bVec B) 3
  have hr := rB_ne hB hp
  have hP0 : Good (ite (var 0) (var 1) zero (neg (inv (var 1))) : VExpr (3 + 4)) (Fin.append p (bVec B)) := by
    refine ⟨trivial, trivial, by simp only [eval, h0, h1]; exact hp, ?_⟩
    simp only [eval, h0, h1]
    split_ifs with h
    · trivial
    · exact ⟨trivial, by simp only [eval, h1]; exact ne1_of_not_chart1 h⟩
  have hP1 : Good (ite (var 0) (var 1) (inv (var 0)) zero : VExpr (3 + 4)) (Fin.append p (bVec B)) := by
    refine ⟨trivial, trivial, by simp only [eval, h0, h1]; exact hp, ?_⟩
    simp only [eval, h0, h1]
    split_ifs with h
    · exact ⟨trivial, by simp only [eval, h0]; exact ne0_of_chart1 hp h⟩
    · trivial
  have er0 : (add (mul (var 0) (var 3)) (mul (var 1) (var 5)) : VExpr (3 + 4)).eval (Fin.append p (bVec B)) =
      rB0 B p := by simp only [eval, h0, h1, h3, h5]; rfl
  have er1 : (add (mul (var 0) (var 4)) (mul (var 1) (var 6)) : VExpr (3 + 4)).eval (Fin.append p (bVec B)) =
      rB1 B p := by simp only [eval, h0, h1, h4, h6]; rfl
  refine ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ?_, ?_⟩
  · rw [er0, er1]
    exact hr
  · rw [er0, er1]
    split_ifs with h
    · exact ⟨⟨⟨hP0, trivial⟩, ⟨hP1, trivial⟩⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
        by rw [er0]; exact ne0_of_chart1 (p := lamTau B p) hr h⟩
    · exact ⟨⟨⟨hP0, trivial⟩, ⟨hP1, trivial⟩⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
        by rw [er1]; exact ne1_of_not_chart1 (p := lamTau B p) h⟩

section Cont

variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hv in
theorem continuousOn_cB {B : Fin 2 → Fin 2 → VF M} (hB : det B = 1) (N : Gamma M) :
    ContinuousOn (cB B) (GDom N) := by
  intro p hp
  have hc : ContinuousAt (fun q : Fin 3 → VF M => Fin.append q (bVec B)) p := by
    refine continuousAt_pi.mpr (fun j => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]
      exact (continuous_apply i).continuousAt
    · simp only [Fin.append_right]
      exact continuousAt_const
  have h := (continuousAt_eval hv cE (Fin.append p (bVec B)) (good_cE hB (offLine_of_gDom hp))).comp_of_eq hc rfl
  refine (h.congr (Filter.Eventually.of_forall (fun q => ?_))).continuousWithinAt
  show cE.eval (Fin.append q (bVec B)) = cB B q
  exact eval_cE B q

end Cont

/-- `λ_β(τ_β p)` as a point of the image of `psi`. -/
theorem lamTau_eq_psi {B : Fin 2 → Fin 2 → VF M} (hB : det B = 1) {p : Fin 3 → VF M} (hp : OffLine p) :
    lamTau B p = psi (mmul (ent p) B) := by
  rw [← ent_lamTau hB hp, psi_ent (rB_ne hB hp)]

/-- **The correction `c_β` is bounded on bounded subsets of `G_N`.** -/
theorem cB_bdd {B : Fin 2 → Fin 2 → VF M} (hB : det B = 1) {E : Gamma M} (hE : ∀ i j, E.val ≤ vfValue (B i j))
    {N γ : Gamma M} {p : Fin 3 → VF M} (hp : p ∈ GDom N) (hb : Bdd γ p) :
    (min (min (entBound N γ * E) (entBound N γ * E * (entBound N γ * E))) γ).val ≤ vfValue (cB B p) := by
  have hm := psi_gDom_bdd (m := mmul (ent p) B) (by rw [det_mmul, det_ent (offLine_of_gDom hp), hB, one_mul])
    (mmul_bdd (ent_bdd hp hb) hE)
  rw [← lamTau_eq_psi hB (offLine_of_gDom hp)] at hm
  have h2 : (min (entBound N γ * E) (entBound N γ * E * (entBound N γ * E))).val ≤ vfValue (p 2 + cB B p) :=
    hm.2 2
  have e : cB B p = (p 2 + cB B p) - p 2 := by ring
  rw [e]
  exact lb_sub (lb_mono (min_le_left _ _) h2) (lb_mono (min_le_right _ _) (hb 2))

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M}

/-- Expressions evaluated at points of the base stay in the base. -/
theorem vexpr_eval_mem {n : ℕ} (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (S.C.base : Set M)) :
    ∀ e : VExpr n, (e.eval x).val ∈ (S.C.base : Set M)
  | .var i => hx i
  | .zero => S.zero_mem_base
  | .one => S.one_mem_base
  | .add e f => (S.fieldBase.mem_iff _).mp (add_mem ((S.fieldBase.mem_iff _).mpr (vexpr_eval_mem x hx e))
      ((S.fieldBase.mem_iff _).mpr (vexpr_eval_mem x hx f)))
  | .mul e f => (S.fieldBase.mem_iff _).mp (mul_mem ((S.fieldBase.mem_iff _).mpr (vexpr_eval_mem x hx e))
      ((S.fieldBase.mem_iff _).mpr (vexpr_eval_mem x hx f)))
  | .neg e => (S.fieldBase.mem_iff _).mp (neg_mem ((S.fieldBase.mem_iff _).mpr (vexpr_eval_mem x hx e)))
  | .inv e => S.inv_mem_base (vexpr_eval_mem x hx e)
  | .ite c d e f => by
    show (if vfValue (c.eval x) ≤ vfValue (d.eval x) then e.eval x else f.eval x).val ∈ _
    split_ifs
    · exact vexpr_eval_mem x hx e
    · exact vexpr_eval_mem x hx f

theorem ent_mem {β : Fin 3 → VF M} (hβ : ∀ i, (β i).val ∈ (S.C.base : Set M)) (i j : Fin 2) :
    (ent β i j).val ∈ (S.C.base : Set M) := vexpr_eval_mem β hβ (entE i j)

theorem bVec_mem {β : Fin 3 → VF M} (hβ : ∀ i, (β i).val ∈ (S.C.base : Set M)) (j : Fin 4) :
    (bVec (ent β) j).val ∈ (S.C.base : Set M) := by
  fin_cases j
  · exact ent_mem hβ 0 0
  · exact ent_mem hβ 0 1
  · exact ent_mem hβ 1 0
  · exact ent_mem hβ 1 1

omit hM in
theorem vfValues_append {n m : ℕ} (x : Fin n → VF M) (v : Fin m → VF M) :
    Fin.append (vfValues x) (vfValues v) = vfValues (Fin.append x v) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [vfValues, Fin.append_left]
  · simp [vfValues, Fin.append_right]

variable [S.FieldGenerated]

/-- **The fibrewise translation `τ_β : s ↦ s + c_β(x, y)`** on `G_N`. -/
def tauAffine (N : S.Gam) (β : Fin 3 → VF M) (hβ : ∀ i, (β i).val ∈ (S.C.base : Set M)) (hoff : OffLine β) :
    FibreAffine (M := M) (G := ModelValueGroup M) (S.C.base : Set M) 3 where
  U := GDom (N : Gamma M)
  U_clopen := gDom_clopen modelValued_compatible _
  U_def := gDom_definable (S.named N)
  coord := 2
  sat x c := by
    show (vfValue (Function.update x 2 c 0) ≤ _ ∨ vfValue (Function.update x 2 c 1) ≤ _) ↔ _
    rw [upd2_0, upd2_1]
    rfl
  a _ := 1
  b := cB (ent β)
  a_indep _ _ := rfl
  b_indep := cB_update (ent β)
  acode _ := iVFOne
  bcode z := cE.code (Fin.append z (vfValues (bVec (ent β))))
  acode_def := VExpr.code_definable _ (VExpr.one : VExpr 3)
  bcode_def := (VExpr.code_definable _ cE).comp (fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]
      exact Set.DefinableFun.proj LRV
    · simp only [Fin.append_right]
      exact LRV.definableFun_const _ (bVec_mem hβ i))
  acode_eq _ := rfl
  bcode_eq x := by
    show cE.code (Fin.append (vfValues x) (vfValues (bVec (ent β)))) = (cB (ent β) x).val
    rw [vfValues_append, VExpr.code_vfValues, eval_cE]
  a_ne _ _ := one_ne_zero
  a_cont := continuousOn_const
  b_cont := continuousOn_cB modelValued_compatible (det_ent hoff) _
  bdd γ := by
    obtain ⟨E, -, hE⟩ := Bounded.exists_value_bound (1 : Gamma M) (bVec (ent β))
    have hE' : ∀ i j, E.val ≤ vfValue (ent β i j) := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact hE 0
      · exact hE 1
      · exact hE 2
      · exact hE 3
    refine ⟨min (min (min (entBound (N : Gamma M) γ * E) (entBound (N : Gamma M) γ * E * (entBound (N : Gamma M) γ * E))) γ) 1,
      fun x hx hxγ => ⟨?_, ?_⟩⟩
    · have h1 : vfValue (1 : VF M) = (1 : Gamma M).val := Values.vf_value_one
      show _ ≤ vfValue (1 : VF M)
      rw [h1]
      exact min_le_right _ _
    · exact lb_mono (min_le_left _ _) (cB_bdd (det_ent hoff) hE' hx hxγ)
  a_loc _ _ := ⟨1, fun _ _ _ => rfl⟩

/-- The matrix of `λ_β : (x, y, s) ↦ ((x, y) B, s)`. -/
def lamMat (β : Fin 3 → VF M) : Matrix (Fin 3) (Fin 3) (VF M) :=
  !![ent β 0 0, ent β 1 0, 0; ent β 0 1, ent β 1 1, 0; 0, 0, 1]

theorem lamMat_mem {β : Fin 3 → VF M} (hβ : ∀ i, (β i).val ∈ (S.C.base : Set M)) (i j : Fin 3) :
    (lamMat β i j).val ∈ (S.C.base : Set M) := by
  fin_cases i <;> fin_cases j
  · exact ent_mem hβ 0 0
  · exact ent_mem hβ 1 0
  · exact S.zero_mem_base
  · exact ent_mem hβ 0 1
  · exact ent_mem hβ 1 1
  · exact S.zero_mem_base
  · exact S.zero_mem_base
  · exact S.zero_mem_base
  · exact S.one_mem_base

omit [S.FieldGenerated] in
theorem lamMat_det {β : Fin 3 → VF M} (hoff : OffLine β) : (lamMat β).det = 1 := by
  rw [lamMat, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  have h := det_ent hoff
  simp only [det] at h
  linear_combination h

omit [S.FieldGenerated] in
theorem lamMat_ne {β : Fin 3 → VF M} (hoff : OffLine β) : (lamMat β).det ≠ 0 := by
  rw [lamMat_det hoff]
  exact one_ne_zero

omit [S.FieldGenerated] in
theorem lamMat_mulVec (β p : Fin 3 → VF M) :
    lamMat β *ᵥ Function.update p 2 (p 2 + cB (ent β) p) + 0 = lamTau (ent β) p := by
  rw [add_zero]
  funext i
  fin_cases i <;>
  · simp [lamMat, lamTau, Matrix.mulVec, dotProduct, Fin.sum_univ_three, rB0, rB1, upd2_0, upd2_1]
    try ring

/-- **The right translate** `y ↦ f(y β⁻¹)` of a function on `G_N`, for `β ∈ G(S)`. -/
def Fun.rtrans (N : S.Gam) (β : Fin 3 → VF M) (hβ : ∀ i, (β i).val ∈ (S.C.base : Set M)) (hoff : OffLine β)
    (f : S.Fun 3) : S.Fun 3 :=
  Fun.affine S (lamMat β) (lamMat_mem hβ) (lamMat_ne hoff) 0 (fun _ => S.zero_mem_base)
    (Fun.pushT S (tauAffine N β hβ hoff).toUnaryMap f)

/-- **Right invariance of the Haar integral**: `∫ f(y β⁻¹) dy = ∫ f`. -/
theorem Fun.integral_rtrans (N : S.Gam) (β : Fin 3 → VF M) (hβ : ∀ i, (β i).val ∈ (S.C.base : Set M))
    (hoff : OffLine β) (f : S.Fun 3) (hf : Fun.InsideOn S (GDom (N : Gamma M)) f) :
    Fun.integral S (Fun.rtrans N β hβ hoff f) = Fun.integral S f := by
  rw [Fun.rtrans, Fun.integral_affine, S.jac_eq_one _ _ _ (by rw [lamMat_det hoff]; exact Values.vf_value_one),
    one_mul]
  exact Fun.integral_pushT _ f hf

end FourierSection2.Setting

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M}

/-- An expression in `(y, β)` with `β` in the base is definable over `S ∪ {y}`. -/
theorem vexpr_def_append (e : VExpr (3 + 3)) (y β : Fin 3 → VF M) (hβ : ∀ i, (β i).val ∈ (S.C.base : Set M)) :
    (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(e.eval (Fin.append y β)).val} := by
  have hF : (Bounded.adjoinPt (S.C.base : Set M) y).DefinableFun LRV
      (fun _ : Fin 1 → M => e.code (vfValues (Fin.append y β))) := by
    refine (VExpr.code_definable _ e).comp (fun j => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · show (Bounded.adjoinPt (S.C.base : Set M) y).DefinableFun LRV (fun _ : Fin 1 → M => (Fin.append y β (Fin.castAdd 3 i)).val)
      rw [Fin.append_left]
      exact LRV.definableFun_const _ (Or.inr ⟨i, rfl⟩)
    · show (Bounded.adjoinPt (S.C.base : Set M) y).DefinableFun LRV (fun _ : Fin 1 → M => (Fin.append y β (Fin.natAdd 3 i)).val)
      rw [Fin.append_right]
      exact LRV.definableFun_const _ (Or.inl (hβ i))
  have h := (Set.DefinableFun.proj LRV (A := Bounded.adjoinPt (S.C.base : Set M) y) (i := (0 : Fin 1))).ofPred_eq hF
  rw [VExpr.code_vfValues] at h
  exact h

/-- The expression of `c_β(μ(y, β))` in `(y, β)`. -/
def cMuE : VExpr (3 + 3) :=
  VExpr.subst cE ![muE 0, muE 1, muE 2, entR 0 0, entR 0 1, entR 1 0, entR 1 1]

omit hM in
theorem bVec_eq_fun (B : Fin 2 → Fin 2 → VF M) :
    bVec B = ![B 0 0, B 0 1, B 1 0, B 1 1] := rfl

theorem eval_cMuE (y β : Fin 3 → VF M) : cMuE.eval (Fin.append y β) = cB (ent β) (mu y β) := by
  rw [cMuE, VExpr.eval_subst, ← eval_cE]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    fin_cases i <;> rfl
  · rw [Fin.append_right]
    fin_cases i
    · exact eval_entR y β 0 0
    · exact eval_entR y β 0 1
    · exact eval_entR y β 1 0
    · exact eval_entR y β 1 1

theorem jD_one_eq {T : Set M} (h : GammaNamed T (1 : Gamma M)) :
    Bounded.toKRC S.hc (ModelValueGroup M) T (Bounded.jD S.hc h (ModelValueGroup M)) = 1 := by
  have e : Bounded.ptObj S.hc h = Bounded.pointObject S.hc T :=
    Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun p hA hB => by
      show (1 : Gamma M) * (1 : Gamma M) = 1
      exact mul_one _)
  show Bounded.toKRC S.hc (ModelValueGroup M) T (Bounded.cls S.hc (Bounded.ptObj S.hc h)) = 1
  rw [e, show (Bounded.cls S.hc (Bounded.pointObject S.hc T) : Bounded.KD S.hc (ModelValueGroup M) T) = 1 from
    DiamondIntegral.Section7.DiamondRing.ringClass_one _ _ _, map_one]

variable [S.FieldGenerated]

/-- The base `S ∪ {y} ∪ {y β⁻¹}`. -/
def rBase (S : Setting M) (y β : Fin 3 → VF M) : Set M :=
  Bounded.adjoinPt (S.C.base : Set M) y ∪ Set.range (vfValues (mu y β))

theorem rBase_left (y β : Fin 3 → VF M) : Bounded.adjoinPt (S.C.base : Set M) y ⊆ rBase S y β :=
  Set.subset_union_left

theorem rBase_mu (y β : Fin 3 → VF M) : Bounded.adjoinPt (S.C.base : Set M) (mu y β) ⊆ rBase S y β := by
  rintro b (hb | hb)
  · exact Or.inl (Or.inl hb)
  · exact Or.inr hb

/-- **The value of the right translate**: `(f ∘ R_β⁻¹)(y) = f(y β⁻¹) = f(μ(y, β))`. -/
theorem Fun.rtrans_value (N : S.Gam) (β : Fin 3 → VF M) (hβ : ∀ i, (β i).val ∈ (S.C.base : Set M))
    (hoff : OffLine β) (f : S.Fun 3) (hf : Fun.InsideOn S (GDom (N : Gamma M)) f) (y : Fin 3 → VF M) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (rBase_left y β) (Fun.value S (Fun.rtrans N β hβ hoff f) y) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (rBase_mu y β) (Fun.value S f (mu y β)) := by
  set m := mu y β with hm
  set φ := (tauAffine N β hβ hoff).toUnaryMap with hφ
  -- the points that occur, all definable over `S ∪ {y}`
  have hmdef : ∀ k, (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(m k).val} := fun k =>
    vexpr_def_append (muE k) y β hβ
  have hcdef : (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(m 2 + cB (ent β) m).val} := by
    have h := vexpr_def_append (VExpr.add (muE 2) cMuE) y β hβ
    rwa [show (VExpr.add (muE 2) cMuE).eval (Fin.append y β) = m 2 + cB (ent β) m from by
      show (muE 2).eval (Fin.append y β) + cMuE.eval (Fin.append y β) = _
      rw [eval_cMuE]; rfl] at h
  -- the value of the translate vanishes when the transported function vanishes at the preimage
  have hzero : ∀ x : Fin 3 → VF M, lamMat β *ᵥ x + 0 = y →
      (∀ k, (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(x k).val}) →
      Fun.value S (Fun.pushT S φ f) x = 0 → Fun.value S (Fun.rtrans N β hβ hoff f) y = 0 := by
    intro x hxy hxdef h0
    have hA := Fun.affine_value (S := S) (lamMat β) (lamMat_mem hβ) (lamMat_ne hoff) 0 (fun _ => S.zero_mem_base)
      (Fun.pushT S φ f) x y hxy
    rw [h0, map_zero] at hA
    have hP : ∀ b ∈ Bounded.pairBase (S.C.base : Set M) y x,
        (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {b} := by
      rintro b (hb | hb | ⟨k, rfl⟩)
      · exact Bounded.definable₁_of_mem hb
      · exact Bounded.definable₁_of_mem (Or.inl hb)
      · exact hxdef k
    exact Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc
      (Bounded.subset_pairBase_left (S.C.base : Set M) y x) (hA.trans (map_zero _).symm)
  by_cases hy : OffLine y
  · set x : Fin 3 → VF M := Function.update m 2 (m 2 + cB (ent β) m) with hx
    have hxF : φ.F m = x := by
      rw [hφ, FibreAffine.toUnaryMap_F]
      show Function.update m 2 (1 * m 2 + cB (ent β) m) = x
      rw [one_mul]
    have hxy : lamMat β *ᵥ x + 0 = y := by
      rw [hx, lamMat_mulVec, hm, lamTau_mu hoff hy]
    have hxdef : ∀ k, (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(x k).val} := by
      intro k
      fin_cases k
      · show (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(x 0).val}
        rw [hx, upd2_0]
        exact hmdef 0
      · show (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(x 1).val}
        rw [hx, upd2_1]
        exact hmdef 1
      · show (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(x 2).val}
        rw [hx, Function.update_self]
        exact hcdef
    by_cases hmU : m ∈ GDom (N : Gamma M)
    · have hxU : x ∈ φ.U := by
        show x ∈ GDom (N : Gamma M)
        rw [hx]
        exact ((tauAffine N β hβ hoff).sat m _).mpr hmU
      have hFinv : φ.Finv x = m := by
        rw [← hxF]
        exact φ.Finv_F hmU
      have hA := Fun.affine_value (S := S) (lamMat β) (lamMat_mem hβ) (lamMat_ne hoff) 0 (fun _ => S.zero_mem_base)
        (Fun.pushT S φ f) x y hxy
      have hPv := Fun.value_pushT (S := S) φ f x hxU
      have hj : φ.jinv x hxU = 1 := by
        apply Subtype.ext
        show vfValue (φ.d (φ.Finv x))⁻¹ = (1 : Gamma M).val
        rw [show φ.d (φ.Finv x) = 1 from rfl, inv_one]
        exact Values.vf_value_one
      have hjD : Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.jD S.hc (φ.jinv_named x hxU) (ModelValueGroup M)) = 1 := by
        have key : ∀ (γ : Gamma M) (hγ : GammaNamed (Bounded.pairBase (S.C.base : Set M) x (φ.Finv x)) γ), γ = 1 →
            Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.jD S.hc hγ (ModelValueGroup M)) = 1 := by
          rintro γ hγ rfl
          exact jD_one_eq (S := S) hγ
        exact key _ _ hj
      rw [hjD, mul_one] at hPv
      -- the common base
      let Bg : Set M := rBase S y β ∪ Set.range (vfValues x)
      have hRB : rBase S y β ⊆ Bg := Set.subset_union_left
      have hYX : Bounded.pairBase (S.C.base : Set M) y x ⊆ Bg := by
        rintro b (hb | hb | hb)
        · exact Or.inl (Or.inl hb)
        · exact Or.inl (Or.inl (Or.inl hb))
        · exact Or.inr hb
      have hXM : Bounded.pairBase (S.C.base : Set M) x (φ.Finv x) ⊆ Bg := by
        rintro b (hb | hb | hb)
        · rcases hb with hb | hb
          · exact Or.inl (Or.inl (Or.inl hb))
          · exact Or.inr hb
        · exact Or.inl (Or.inl (Or.inl hb))
        · rw [hFinv] at hb
          exact Or.inl (rBase_mu y β (Or.inr hb))
      have hP : ∀ b ∈ Bg, (rBase S y β).Definable₁ LRV {b} := by
        rintro b (hb | ⟨k, rfl⟩)
        · exact Bounded.definable₁_of_mem hb
        · exact (hxdef k).mono (rBase_left y β)
      apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc hRB
      rw [show Fun.rtrans N β hβ hoff f = Fun.affine S (lamMat β) (lamMat_mem hβ) (lamMat_ne hoff) 0
        (fun _ => S.zero_mem_base) (Fun.pushT S φ f) from rfl]
      have e1 := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hYX) hA
      have e2 := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hXM) hPv
      rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp] at e1 e2
      rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp, e1, e2]
      have e3 : ∀ (h₁ : Bounded.adjoinPt (S.C.base : Set M) (φ.Finv x) ⊆ Bg)
          (h₂ : Bounded.adjoinPt (S.C.base : Set M) m ⊆ Bg),
          Bounded.baseChangeKRC S.hc (ModelValueGroup M) h₁ (Fun.value S f (φ.Finv x)) =
            Bounded.baseChangeKRC S.hc (ModelValueGroup M) h₂ (Fun.value S f m) := by
        rw [hFinv]
        intro h₁ h₂
        rfl
      exact e3 _ _
    · have hxU : x ∉ φ.U := by
        show x ∉ GDom (N : Gamma M)
        rw [hx]
        exact fun h => hmU (((tauAffine N β hβ hoff).sat m _).mp h)
      rw [hzero x hxy hxdef (Fun.value_pushT_of_not_mem φ f x hxU), map_zero, hf.value_eq_zero m hmU, map_zero]
  · have hy0 : y 0 = 0 := by
      simp only [OffLine, not_or, not_not] at hy
      exact hy.1
    have hy1 : y 1 = 0 := by
      simp only [OffLine, not_or, not_not] at hy
      exact hy.2
    set x : Fin 3 → VF M := ![0, 0, y 2] with hx
    have hxy : lamMat β *ᵥ x + 0 = y := by
      rw [add_zero]
      funext i
      fin_cases i
      · simp [hx, lamMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hy0]
      · simp [hx, lamMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hy1]
      · simp [hx, lamMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hxdef : ∀ k, (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(x k).val} := by
      intro k
      fin_cases k
      · exact Bounded.definable₁_of_mem (Or.inl S.zero_mem_base)
      · exact Bounded.definable₁_of_mem (Or.inl S.zero_mem_base)
      · exact Bounded.definable₁_of_mem (Or.inr ⟨2, rfl⟩)
    have hxU : x ∉ φ.U := by
      show ¬ (vfValue (x 0) ≤ (N : Gamma M).val ∨ vfValue (x 1) ≤ (N : Gamma M).val)
      have h0 : x 0 = 0 := rfl
      have h1 : x 1 = 0 := rfl
      rw [h0, h1]
      rintro (h | h) <;> exact ne_zero_of_vfValue_le h rfl
    rw [hzero x hxy hxdef (Fun.value_pushT_of_not_mem φ f x hxU), map_zero,
      Fun.value_eq_zero_of_not_offLine hf (mu_of_not_offLine hy β), map_zero]

end FourierSection2.Setting
