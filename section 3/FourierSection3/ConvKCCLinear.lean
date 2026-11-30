import FourierSection3.TermMaps

/-!
# `KCC`-bilinearity of the convolution of integrable functions (Proposition 3.16)

`c ⋆ (F * G) = (c ⋆ F) * G` on representatives (`actRep_convRep`). Over `T = S⟨a, d⟩` both sides
are `𝐪²` times the integral of a function on `VF^{m+2} × VF`:
`Φ₂(v, y₀) = c(y₀) F(b, y) G(a - b, d - y₀ - y)` and `Ψ₂(y₀, v) = c(y₀) F(b, y - y₀) G(a - b, d - y)`
(`v = (y, b)`); moving `y₀` last and translating `y` by `y₀` over `T⟨y₀⟩` identifies them.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- `(a, d - y₀)`. -/
def pt3 {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) (y₀ : VFType (M := M)) : Fin (m+1+1) → VFType (M := M) :=
  Fin.lastCases (t (Fin.last (m+1)) - y₀) (fun i => t i.castSucc)

/-- `(b, y - y₀)` for `v = (y, b)`. -/
def pt4 {m : ℕ} (v : Fin (m+1+1) → VFType (M := M)) (y₀ : VFType (M := M)) : Fin (m+1+1) → VFType (M := M) :=
  Fin.lastCases (v 0 - y₀) (fun i => v i.succ)

/-! ### Terms -/

theorem thetaIdx_lt {m : ℕ} (j : Fin (convN m + 1)) (hl : ¬ j = Fin.last (convN m)) : j.val - (m+2) < m+1+1 := by
  have := j.isLt
  have : j.val ≠ convN m := fun e => hl (Fin.ext e)
  simp only [convN] at *
  omega

/-- `(v, y₀) ↦ (v, a, d - y₀)`. -/
def thetaTm {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) : Fin (convN m + 1) → VTm M ((m+1)+1+1) := fun j =>
  if h : j.val < m+2 then VTm.proj ⟨j.val, by omega⟩
  else if hl : j = Fin.last (convN m) then VTm.sub (VTm.const (t (Fin.last (m+1)))) (VTm.proj (Fin.last _))
  else VTm.const (t ⟨j.val - (m+2), thetaIdx_lt j hl⟩)

theorem thetaTm_base {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) {U : Setting M} (ht : ∀ i, (t i).val ∈ U.base.real) :
    ∀ j, (thetaTm t j).Base U.base.real := fun j => by
  unfold thetaTm
  split_ifs
  · trivial
  · exact ⟨ht _, trivial⟩
  · exact ht _

/-- `(y₀, v) ↦ y₀`. -/
def y0Tm {m : ℕ} : Fin (0+1) → VTm M ((m+1)+1+1) := fun _ => VTm.proj 0

/-- `(y₀, v) ↦ (b, y - y₀)`. -/
def fTm {m : ℕ} : Fin (m+1+1) → VTm M ((m+1)+1+1) :=
  Fin.lastCases (VTm.sub (VTm.proj 1) (VTm.proj 0)) (fun i => VTm.proj ⟨i.val + 2, by omega⟩)

/-- `(y₀, v) ↦ (a - b, d - y)`. -/
def gTm {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) : Fin (m+1+1) → VTm M ((m+1)+1+1) :=
  Fin.lastCases (VTm.sub (VTm.const (t (Fin.last (m+1)))) (VTm.proj 1))
    (fun i => VTm.sub (VTm.const (t i.castSucc)) (VTm.proj ⟨i.val + 2, by omega⟩))

theorem gTm_base {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) {U : Setting M} (ht : ∀ i, (t i).val ∈ U.base.real) :
    ∀ j, (gTm t j).Base U.base.real := fun j => by
  cases j using Fin.lastCases with
  | last => simp only [gTm, Fin.lastCases_last]; exact ⟨ht _, trivial⟩
  | cast i => simp only [gTm, Fin.lastCases_castSucc]; exact ⟨ht _, trivial⟩

variable (S : Setting M)

/-- **`Φ₂(v, y₀) = c(y₀) · K(v, a, d - y₀)`**, `K = convK F G`, over `S⟨t⟩`. -/
def Phi2Fn {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    (S.extendVF t).Fn ((m+1)+1) :=
  (baseChangeFn (S.le_extendVF t) c0).pull (projLast (S.extendVF t) (m+1)) *
    (baseChangeFn (S.le_extendVF t) (convK S F G)).pull
      (tmPointMap (S.extendVF t) (thetaTm t) (thetaTm_base t (S.extendVF_contains t)))

/-- **`Ψ₂(y₀, v) = c(y₀) F(b, y - y₀) G(a - b, d - y)`** over `S⟨t⟩`. -/
def Psi2Fn {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    (S.extendVF t).Fn ((m+1)+1) :=
  (baseChangeFn (S.le_extendVF t) c0).pull (tmPointMap (S.extendVF t) (y0Tm (m := m)) (fun _ => trivial)) *
    (baseChangeFn (S.le_extendVF t) F).pull (tmPointMap (S.extendVF t) (fTm (m := m))
      (fun j => by cases j using Fin.lastCases <;> simp [fTm, VTm.Base])) *
    (baseChangeFn (S.le_extendVF t) G).pull (tmPointMap (S.extendVF t) (gTm t) (gTm_base t (S.extendVF_contains t)))

variable {S}

theorem theta_eval {m : ℕ} (t v : Fin (m+1+1) → VFType (M := M)) (y₀ : VFType (M := M)) :
    (fun j => (thetaTm t j).eval (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) v y₀)) =
      appendPt (appendArity (m+1) (m+1)) v (pt3 t y₀) := by
  funext j
  unfold thetaTm
  by_cases h : j.val < m+2
  · rw [dif_pos h, appendPt_lt _ _ _ _ h]
    show (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) v y₀) ⟨j.val, _⟩ = _
    rw [show (⟨j.val, by omega⟩ : Fin (m+1+1+1)) = Fin.castSucc ⟨j.val, h⟩ from rfl, Fin.snoc_castSucc]
  · rw [dif_neg h, appendPt_ge _ _ _ _ h]
    by_cases hl : j = Fin.last (convN m)
    · rw [dif_pos hl]
      show t (Fin.last (m+1)) - (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) v y₀) (Fin.last _) = _
      rw [Fin.snoc_last]
      subst hl
      have e : (⟨(Fin.last (convN m)).val - (m+1+1), by simp [convN]⟩ : Fin (m+1+1)) = Fin.last (m+1) := by
        ext; simp [convN]
      rw [e]
      simp only [pt3, Fin.lastCases_last]
    · rw [dif_neg hl]
      show t _ = _
      have hlt : j.val - (m+1+1) < m+1 := by
        have := j.isLt; have : j.val ≠ convN m := fun e => hl (Fin.ext e); simp only [convN] at *; omega
      have e : (⟨j.val - (m+1+1), by have := hlt; omega⟩ : Fin (m+1+1)) = Fin.castSucc ⟨j.val - (m+1+1), hlt⟩ :=
        Fin.ext rfl
      rw [e]
      simp only [pt3, Fin.lastCases_castSucc]

theorem fTm_eval {m : ℕ} (y₀ : VFType (M := M)) (v : Fin (m+1+1) → VFType (M := M)) :
    (fun i => ((fTm (M := M) (m := m)) i).eval (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ v)) = pt4 v y₀ := by
  funext i
  cases i using Fin.lastCases with
  | last => simp only [fTm, pt4, Fin.lastCases_last, VTm.eval]; rfl
  | cast k =>
    simp only [fTm, pt4, Fin.lastCases_castSucc, VTm.eval]
    rw [show (⟨k.val + 2, by omega⟩ : Fin (m+1+1+1)) = Fin.succ k.succ from Fin.ext rfl, Fin.cons_succ]

theorem gTm_eval {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) (y₀ : VFType (M := M)) (v : Fin (m+1+1) → VFType (M := M)) :
    (fun i => (gTm t i).eval (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ v)) = pt2 t v := by
  funext i
  cases i using Fin.lastCases with
  | last => simp only [gTm, pt2, Fin.lastCases_last, VTm.eval]; rfl
  | cast k =>
    simp only [gTm, pt2, Fin.lastCases_castSucc, VTm.eval]
    rw [show (⟨k.val + 2, by omega⟩ : Fin (m+1+1+1)) = Fin.succ k.succ from Fin.ext rfl, Fin.cons_succ]

theorem y0Tm_eval {m : ℕ} (y₀ : VFType (M := M)) (v : Fin (m+1+1) → VFType (M := M)) :
    (fun i => ((y0Tm (M := M) (m := m)) i).eval (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ v)) =
      fun _ : Fin (0+1) => y₀ := by
  funext i; rfl

theorem snoc_projLast {m : ℕ} {T : Setting M} (v : Fin (m+1+1) → VFType (M := M)) (y₀ : VFType (M := M)) :
    (projLast T (m+1)).toFun (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) v y₀) = fun _ : Fin (0+1) => y₀ := by
  funext i
  show (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) v y₀) (Fin.last (m+1+1)) = y₀
  rw [Fin.snoc_last]

/-- **The value of `Φ₂` at `(v, y₀)`**, base-changed anywhere. -/
theorem Phi2_value {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) (t v : Fin (m+1+1) → VFType (M := M))
    (y₀ : VFType (M := M)) {U : Setting M}
    (h : ((S.extendVF t).extendVF (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) v y₀)).Le U)
    (a0 : (S.extendVF (fun _ : Fin (0+1) => y₀)).Le U) (a1 : (S.extendVF (pt1 v)).Le U)
    (a2 : (S.extendVF (pt2 (pt3 t y₀) v)).Le U)
    (hb : (S.extendVF (appendPt (appendArity (m+1) (m+1)) v (pt3 t y₀))).Le U) :
    krcExt h ((Phi2Fn S c0 F G t).value (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) v y₀)) =
      krcExt a0 (c0.value (fun _ => y₀)) * (krcExt a1 (F.value (pt1 v)) * krcExt a2 (G.value (pt2 (pt3 t y₀) v))) := by
  have hv := Fn.value_mul ((baseChangeFn (S.le_extendVF t) c0).pull (projLast (S.extendVF t) (m+1)))
    ((baseChangeFn (S.le_extendVF t) (convK S F G)).pull
      (tmPointMap (S.extendVF t) (thetaTm t) (thetaTm_base t (S.extendVF_contains t))))
    (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) v y₀)
  refine (congrArg (krcExt h) (hv.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  refine (map_mul (krcExt h) _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · refine (congrArg (krcExt h) (congrArg _ (value_baseChangeFn _ _ _))).trans ?_
    refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
    exact krcExt_value_congr S c0 (snoc_projLast v y₀) _ a0
  · refine (congrArg (krcExt h) (congrArg _ (value_baseChangeFn _ _ _))).trans ?_
    refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
    exact (krcExt_value_congr S (convK S F G) (theta_eval t v y₀) _ hb).trans
      (convK_value_append F G v (pt3 t y₀) hb a1 a2)

/-- **The value of `Ψ₂` at `(y₀, v)`**, base-changed anywhere. -/
theorem Psi2_value {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) (t v : Fin (m+1+1) → VFType (M := M))
    (y₀ : VFType (M := M)) {U : Setting M}
    (h : ((S.extendVF t).extendVF (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ v)).Le U)
    (a0 : (S.extendVF (fun _ : Fin (0+1) => y₀)).Le U) (a1 : (S.extendVF (pt4 v y₀)).Le U)
    (a2 : (S.extendVF (pt2 t v)).Le U) :
    krcExt h ((Psi2Fn S c0 F G t).value (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ v)) =
      krcExt a0 (c0.value (fun _ => y₀)) * krcExt a1 (F.value (pt4 v y₀)) * krcExt a2 (G.value (pt2 t v)) := by
  have hv1 := Fn.value_mul
    ((baseChangeFn (S.le_extendVF t) c0).pull (tmPointMap (S.extendVF t) (y0Tm (m := m)) (fun _ => trivial)) *
      (baseChangeFn (S.le_extendVF t) F).pull (tmPointMap (S.extendVF t) (fTm (m := m))
        (fun j => by cases j using Fin.lastCases <;> simp [fTm, VTm.Base])))
    ((baseChangeFn (S.le_extendVF t) G).pull (tmPointMap (S.extendVF t) (gTm t) (gTm_base t (S.extendVF_contains t))))
    (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ v)
  have hv2 := Fn.value_mul
    ((baseChangeFn (S.le_extendVF t) c0).pull (tmPointMap (S.extendVF t) (y0Tm (m := m)) (fun _ => trivial)))
    ((baseChangeFn (S.le_extendVF t) F).pull (tmPointMap (S.extendVF t) (fTm (m := m))
        (fun j => by cases j using Fin.lastCases <;> simp [fTm, VTm.Base])))
    (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ v)
  refine (congrArg (krcExt h) (hv1.trans (congrArg₂ (· * ·) (hv2.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _)
    (Fn.value_pull _ _ _))) (Fn.value_pull _ _ _)))).trans ?_
  refine (map_mul (krcExt h) _ _).trans (congrArg₂ (· * ·) ((map_mul (krcExt h) _ _).trans (congrArg₂ (· * ·) ?_ ?_)) ?_)
  · refine (congrArg (krcExt h) (congrArg _ (value_baseChangeFn _ _ _))).trans ?_
    refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
    exact krcExt_value_congr S c0 (y0Tm_eval y₀ v) _ a0
  · refine (congrArg (krcExt h) (congrArg _ (value_baseChangeFn _ _ _))).trans ?_
    refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
    exact krcExt_value_congr S F (fTm_eval y₀ v) _ a1
  · refine (congrArg (krcExt h) (congrArg _ (value_baseChangeFn _ _ _))).trans ?_
    refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
    exact krcExt_value_congr S G (gTm_eval t y₀ v) _ a2

theorem shiftPt_cons_t {m : ℕ} (y₀ : VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    shiftPt (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ t) = pt3 t y₀ := by
  funext j
  cases j using Fin.lastCases with
  | last => simp only [shiftPt, pt3, Fin.lastCases_last]; rw [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero]
  | cast k => simp only [shiftPt, pt3, Fin.lastCases_castSucc]; rw [Fin.cons_succ]

theorem shiftPt_cons_pt1 {m : ℕ} (y₀ : VFType (M := M)) (v : Fin (m+1+1) → VFType (M := M)) :
    shiftPt (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ (pt1 v)) = pt4 v y₀ := by
  funext j
  cases j using Fin.lastCases with
  | last =>
    simp only [shiftPt, pt4, Fin.lastCases_last]
    rw [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero]
    simp only [pt1, Fin.lastCases_last]
  | cast k =>
    simp only [shiftPt, pt4, Fin.lastCases_castSucc]
    rw [Fin.cons_succ]
    simp only [pt1, Fin.lastCases_castSucc]

theorem fibre_value_eq_krcExt2 {m : ℕ} (f : S.Fn (m+2)) (x : Fin (m+1+1) → VFType (M := M))
    (y : Fin (0+1) → VFType (M := M)) :
    (f.fibre x).value y = krcExt (le_of_eq' (S.extendVF_cons x y).symm) (f.value (Fin.cons (y 0) x)) :=
  fibre_value_eq_krcExt f x y

/-- The value of `actG c X` at `(y₀, x)`, base-changed anywhere. -/
theorem actG_value_cons {m : ℕ} (c0 : S.Fn 0) (X : S.Fn (m+1)) (y₀ : VFType (M := M)) (x : Fin (m+1+1) → VFType (M := M))
    {U : Setting M} (h : (S.extendVF (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ x)).Le U)
    (a0 : (S.extendVF (fun _ : Fin (0+1) => y₀)).Le U)
    (a1 : (S.extendVF (shiftPt (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ x))).Le U) :
    krcExt h ((actG S c0 X).value (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ x)) =
      krcExt a0 (c0.value (fun _ => y₀)) * krcExt a1 (X.value (shiftPt (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ x))) := by
  have hv := Fn.value_mul (c0.pull (headProj S m)) (X.pull (shiftPointMap S m)) (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ x)
  refine (congrArg (krcExt h) (hv.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  refine (map_mul (krcExt h) _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (krcExt_comp _ _ _).trans (krcExt_value_congr S c0 (by funext _; rfl) _ _)
  · exact (krcExt_comp _ _ _).trans (krcExt_value_congr S X rfl _ _)

theorem fixLast_Phi2 {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M))
    (y : Fin (0+1) → VFType (M := M))
    (Bc : (S.extendVF (fun _ : Fin (0+1) => y 0)).Le ((S.extendVF t).extendVF y))
    (B : (S.extendVF (pt3 t (y 0))).Le ((S.extendVF t).extendVF y)) :
    fixLast (S.extendVF t) (Phi2Fn S c0 F G t) y =
      krcExt Bc (c0.value (fun _ => y 0)) • baseChangeFn B (fixTail S (convK S F G) (pt3 t (y 0))) := by
  apply Fn.ext
  intro v
  have hU : S.Le (((S.extendVF t).extendVF y).extendVF v) :=
    Le.trans' (S.le_extendVF t) (Le.trans' ((S.extendVF t).le_extendVF y) (((S.extendVF t).extendVF y).le_extendVF v))
  have hvU : ∀ i, (v i).val ∈ (((S.extendVF t).extendVF y).extendVF v).base.real :=
    ((S.extendVF t).extendVF y).extendVF_contains v
  have hptU : ∀ i, (pt3 t (y 0) i).val ∈ (((S.extendVF t).extendVF y).extendVF v).base.real :=
    fun i => (((S.extendVF t).extendVF y).le_extendVF v).real (B.real (S.extendVF_contains (pt3 t (y 0)) i))
  have P := snoc_le (Le.trans' ((S.extendVF t).le_extendVF y) (((S.extendVF t).extendVF y).le_extendVF v)) v (y 0) hvU
    ((((S.extendVF t).extendVF y).le_extendVF v).real ((S.extendVF t).extendVF_contains y 0))
  have a0 : (S.extendVF (fun _ : Fin (0+1) => y 0)).Le (((S.extendVF t).extendVF y).extendVF v) :=
    Le.trans' Bc (((S.extendVF t).extendVF y).le_extendVF v)
  have a1 : (S.extendVF (pt1 v)).Le (((S.extendVF t).extendVF y).extendVF v) := le_extendVF_of_le hU _ (pt1_mem v hvU)
  have a2 : (S.extendVF (pt2 (pt3 t (y 0)) v)).Le (((S.extendVF t).extendVF y).extendVF v) :=
    le_extendVF_of_le hU _ (pt2_mem _ v hptU hvU)
  have hb : (S.extendVF (appendPt (appendArity (m+1) (m+1)) v (pt3 t (y 0)))).Le (((S.extendVF t).extendVF y).extendVF v) :=
    appendPt_le hU _ v _ hvU hptU
  have hSv : S.Le ((S.extendVF (pt3 t (y 0))).extendVF v) := Le.trans' (S.le_extendVF _) ((S.extendVF _).le_extendVF v)
  have P' := appendPt_le hSv (appendArity (m+1) (m+1)) v (pt3 t (y 0)) ((S.extendVF _).extendVF_contains v)
    (fun i => ((S.extendVF _).le_extendVF v).real (S.extendVF_contains (pt3 t (y 0)) i))
  have l := (fixLast_value (Phi2Fn S c0 F G t) y v P).trans (Phi2_value c0 F G t v (y 0) P a0 a1 a2 hb)
  have r1 := Fn.value_smul (krcExt Bc (c0.value (fun _ => y 0))) (baseChangeFn B (fixTail S (convK S F G) (pt3 t (y 0)))) v
  have r2 := value_baseChangeFn B (fixTail S (convK S F G) (pt3 t (y 0))) v
  have r3 := fixTail_value (convK S F G) (pt3 t (y 0)) v P'
  have r4 := krcExt_comp P' (extendVF_mono B v) ((convK S F G).value (appendPt (appendArity (m+1) (m+1)) v (pt3 t (y 0))))
  have r5 := convK_value_append F G v (pt3 t (y 0)) (Le.trans' P' (extendVF_mono B v)) a1 a2
  refine l.trans (Eq.trans ?_ r1.symm)
  refine congrArg₂ (· * ·) ((krcExt_comp _ _ _).symm) ?_
  exact (r5.symm.trans r4.symm).trans ((congrArg (krcExt (extendVF_mono B v)) r3.symm).trans r2.symm)

/-- **`c ⋆ (F * G)`'s integrand at `t`, as a function of `y₀`, is `𝐪 leb Φ₂`.** -/
theorem fibre_actG_convRep {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    (actG S c0 (convRep S F G)).fibre t = (S.extendVF t).q • lebIter ((m+1)+1) (Phi2Fn S c0 F G t) := by
  apply Fn.ext
  intro y
  have hTy : S.Le ((S.extendVF t).extendVF y) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF y)
  have hyT : (y 0).val ∈ ((S.extendVF t).extendVF y).base.real := (S.extendVF t).extendVF_contains y 0
  have htT : ∀ i, (t i).val ∈ ((S.extendVF t).extendVF y).base.real :=
    fun i => ((S.extendVF t).le_extendVF y).real (S.extendVF_contains t i)
  have Bc : (S.extendVF (fun _ : Fin (0+1) => y 0)).Le ((S.extendVF t).extendVF y) := pt_le hTy (y 0) hyT
  have hpt3 : ∀ i, (pt3 t (y 0) i).val ∈ ((S.extendVF t).extendVF y).base.real := fun i => by
    cases i using Fin.lastCases with
    | last => simp only [pt3, Fin.lastCases_last]; exact sub_mem_base _ (htT _) hyT
    | cast k => simp only [pt3, Fin.lastCases_castSucc]; exact htT _
  have B : (S.extendVF (pt3 t (y 0))).Le ((S.extendVF t).extendVF y) := le_extendVF_of_le hTy _ hpt3
  have B' : (S.extendVF (shiftPt (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) (y 0) t))).Le ((S.extendVF t).extendVF y) := by
    rw [shiftPt_cons_t]; exact B
  -- left-hand side
  have l1 := fibre_value_eq_krcExt2 (actG S c0 (convRep S F G)) t y
  have l2 := actG_value_cons c0 (convRep S F G) (y 0) t (le_of_eq' (S.extendVF_cons t y).symm) Bc B'
  have l3 := krcExt_value_congr S (convRep S F G) (shiftPt_cons_t (y 0) t) B' B
  have l4 := Fn.value_smul S.q (Fn.headIntegralIter ((m+1)+1) (convK S F G)) (pt3 t (y 0))
  have l5 := headIntegralIter_value (m+1) (convK S F G) (pt3 t (y 0))
  have l6 : krcExt B (S.toPoint (pt3 t (y 0)) S.q) = ((S.extendVF t).extendVF y).q := (krcExt_comp _ _ _).trans (krcExt_q _)
  -- right-hand side
  have r1 := Fn.value_smul (S.extendVF t).q (lebIter ((m+1)+1) (Phi2Fn S c0 F G t)) y
  have r2 := lebIter_value_eq (m+1) (Phi2Fn S c0 F G t) y
  have r3 := congrArg Fn.integral (fixLast_Phi2 c0 F G t y Bc B)
  have r4 := Fn.integral_smul (krcExt Bc (c0.value (fun _ => y 0))) (baseChangeFn B (fixTail S (convK S F G) (pt3 t (y 0))))
  have r5 := integral_baseChangeFn B (fixTail S (convK S F G) (pt3 t (y 0)))
  have lhs : ((actG S c0 (convRep S F G)).fibre t).value y = krcExt Bc (c0.value (fun _ => y 0)) *
      (((S.extendVF t).extendVF y).q * krcExt B ((fixTail S (convK S F G) (pt3 t (y 0))).integral)) := by
    refine l1.trans (l2.trans ?_)
    refine congrArg (fun z => krcExt Bc (c0.value (fun _ => y 0)) * z) (l3.trans ?_)
    refine (congrArg (krcExt B) (l4.trans (congrArg (fun z => S.toPoint (pt3 t (y 0)) S.q * z) l5))).trans ?_
    exact (map_mul _ _ _).trans (congrArg (fun z => z * krcExt B ((fixTail S (convK S F G) (pt3 t (y 0))).integral)) l6)
  have rhs : ((S.extendVF t).q • lebIter ((m+1)+1) (Phi2Fn S c0 F G t)).value y = ((S.extendVF t).extendVF y).q *
      (krcExt Bc (c0.value (fun _ => y 0)) * krcExt B ((fixTail S (convK S F G) (pt3 t (y 0))).integral)) :=
    r1.trans (congrArg₂ (· * ·) (krcExt_q _) (r2.trans (r3.trans (r4.trans
      (congrArg (fun z => krcExt Bc (c0.value (fun _ => y 0)) * z) r5)))))
  exact lhs.trans ((mul_left_comm _ _ _).trans rhs.symm)

theorem fibre_Psi2 {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) (t v : Fin (m+1+1) → VFType (M := M))
    (Bg : (S.extendVF (pt2 t v)).Le ((S.extendVF t).extendVF v))
    (B4 : (S.extendVF (pt1 v)).Le ((S.extendVF t).extendVF v)) :
    (Psi2Fn S c0 F G t).fibre v =
      krcExt Bg (G.value (pt2 t v)) • baseChangeFn B4 ((actG S c0 F).fibre (pt1 v)) := by
  apply Fn.ext
  intro y
  have hU : S.Le (((S.extendVF t).extendVF v).extendVF y) :=
    Le.trans' (S.le_extendVF t) (Le.trans' ((S.extendVF t).le_extendVF v) (((S.extendVF t).extendVF v).le_extendVF y))
  have hyU : (y 0).val ∈ (((S.extendVF t).extendVF v).extendVF y).base.real := ((S.extendVF t).extendVF v).extendVF_contains y 0
  have hvU : ∀ i, (v i).val ∈ (((S.extendVF t).extendVF v).extendVF y).base.real :=
    fun i => (((S.extendVF t).extendVF v).le_extendVF y).real ((S.extendVF t).extendVF_contains v i)
  have a0 := pt_le hU (y 0) hyU
  have hpt4 : ∀ i, (pt4 v (y 0) i).val ∈ (((S.extendVF t).extendVF v).extendVF y).base.real := fun i => by
    cases i using Fin.lastCases with
    | last => simp only [pt4, Fin.lastCases_last]; exact sub_mem_base _ (hvU 0) hyU
    | cast k => simp only [pt4, Fin.lastCases_castSucc]; exact hvU _
  have a1 : (S.extendVF (pt4 v (y 0))).Le (((S.extendVF t).extendVF v).extendVF y) := le_extendVF_of_le hU _ hpt4
  have a2 : (S.extendVF (pt2 t v)).Le (((S.extendVF t).extendVF v).extendVF y) :=
    Le.trans' Bg (((S.extendVF t).extendVF v).le_extendVF y)
  have l1 := fibre_value_eq_krcExt (Psi2Fn S c0 F G t) v y
  have l2 := Psi2_value c0 F G t v (y 0) (le_of_eq' ((S.extendVF t).extendVF_cons v y).symm) a0 a1 a2
  -- right-hand side
  have r1 := Fn.value_smul (krcExt Bg (G.value (pt2 t v))) (baseChangeFn B4 ((actG S c0 F).fibre (pt1 v))) y
  have r2 := value_baseChangeFn B4 ((actG S c0 F).fibre (pt1 v)) y
  have r3 := fibre_value_eq_krcExt2 (actG S c0 F) (pt1 v) y
  have a1' : (S.extendVF (shiftPt (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) (y 0) (pt1 v)))).Le
      (((S.extendVF t).extendVF v).extendVF y) := by rw [shiftPt_cons_pt1]; exact a1
  have r4 := actG_value_cons c0 F (y 0) (pt1 v)
    (Le.trans' (le_of_eq' (S.extendVF_cons (pt1 v) y).symm) (extendVF_mono B4 y)) a0 a1'
  have r5 := krcExt_value_congr S F (shiftPt_cons_pt1 (y 0) v) a1' a1
  have eR : (krcExt Bg (G.value (pt2 t v)) • baseChangeFn B4 ((actG S c0 F).fibre (pt1 v))).value y =
      krcExt a2 (G.value (pt2 t v)) * (krcExt a0 (c0.value (fun _ => y 0)) * krcExt a1 (F.value (pt4 v (y 0)))) := by
    refine r1.trans (congrArg₂ (· * ·) (krcExt_comp _ _ _) ?_)
    refine r2.trans ?_
    refine (congrArg (krcExt (extendVF_mono B4 y)) r3).trans ((krcExt_comp _ _ _).trans ?_)
    exact r4.trans (congrArg (fun z => krcExt a0 (c0.value (fun _ => y 0)) * z) r5)
  exact (l1.trans l2).trans ((mul_comm _ _).trans eR.symm)

/-- **`(c ⋆ F) * G`'s integrand at `t`, as a function of `v`, is `𝐪 ∫_{y₀} Ψ₂(y₀, v)`.** -/
theorem fixTail_convK_actRep {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    fixTail S (convK S (actRep S c0 F) G) t = (S.extendVF t).q • Fn.headIntegral (Psi2Fn S c0 F G t) := by
  apply Fn.ext
  intro v
  have hTv : S.Le ((S.extendVF t).extendVF v) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF v)
  have hvT : ∀ i, (v i).val ∈ ((S.extendVF t).extendVF v).base.real := (S.extendVF t).extendVF_contains v
  have htT : ∀ i, (t i).val ∈ ((S.extendVF t).extendVF v).base.real :=
    fun i => ((S.extendVF t).le_extendVF v).real (S.extendVF_contains t i)
  have P0 := appendPt_le hTv (appendArity (m+1) (m+1)) v t hvT htT
  have B4 : (S.extendVF (pt1 v)).Le ((S.extendVF t).extendVF v) := le_extendVF_of_le hTv _ (pt1_mem v hvT)
  have Bg : (S.extendVF (pt2 t v)).Le ((S.extendVF t).extendVF v) := le_extendVF_of_le hTv _ (pt2_mem t v htT hvT)
  have l1 := fixTail_value (convK S (actRep S c0 F) G) t v P0
  have l2 := convK_value_append (actRep S c0 F) G v t P0 B4 Bg
  have l3 := Fn.value_smul S.q (Fn.headIntegral (actG S c0 F)) (pt1 v)
  have l4 := Fn.value_headIntegral (actG S c0 F) (pt1 v)
  have l5 : krcExt B4 (S.toPoint (pt1 v) S.q) = ((S.extendVF t).extendVF v).q := (krcExt_comp _ _ _).trans (krcExt_q _)
  have r1 := Fn.value_smul (S.extendVF t).q (Fn.headIntegral (Psi2Fn S c0 F G t)) v
  have r2 := Fn.value_headIntegral (Psi2Fn S c0 F G t) v
  have r3 := congrArg Fn.integral (fibre_Psi2 c0 F G t v Bg B4)
  have r4 := Fn.integral_smul (krcExt Bg (G.value (pt2 t v))) (baseChangeFn B4 ((actG S c0 F).fibre (pt1 v)))
  have r5 := integral_baseChangeFn B4 ((actG S c0 F).fibre (pt1 v))
  have lhs : (fixTail S (convK S (actRep S c0 F) G) t).value v =
      ((S.extendVF t).extendVF v).q * krcExt B4 (((actG S c0 F).fibre (pt1 v)).integral) * krcExt Bg (G.value (pt2 t v)) := by
    refine l1.trans (l2.trans (congrArg (fun z => z * krcExt Bg (G.value (pt2 t v))) ?_))
    show krcExt B4 ((S.q • Fn.headIntegral (actG S c0 F)).value (pt1 v)) = _
    refine (congrArg (krcExt B4) (l3.trans (congrArg (fun z => S.toPoint (pt1 v) S.q * z) l4))).trans ?_
    exact (map_mul _ _ _).trans (congrArg (fun z => z * krcExt B4 (((actG S c0 F).fibre (pt1 v)).integral)) l5)
  have rhs : ((S.extendVF t).q • Fn.headIntegral (Psi2Fn S c0 F G t)).value v =
      ((S.extendVF t).extendVF v).q * (krcExt Bg (G.value (pt2 t v)) *
        krcExt B4 (((actG S c0 F).fibre (pt1 v)).integral)) :=
    r1.trans (congrArg₂ (· * ·) (krcExt_q _) (r2.trans (r3.trans (r4.trans
      (congrArg (fun z => krcExt Bg (G.value (pt2 t v)) * z) r5)))))
  exact lhs.trans (((mul_assoc _ _ _).trans (congrArg (fun z => ((S.extendVF t).extendVF v).q * z) (mul_comm _ _))).trans rhs.symm)

theorem rot_snoc {m : ℕ} (w : Fin (m+1+1) → VFType (M := M)) (y₀ : VFType (M := M)) :
    (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) w y₀) ∘ (rotPerm (m+1)) =
      @Fin.cons (m+1+1) (fun _ => VFType (M := M)) y₀ w := by
  funext i
  cases i using Fin.cases with
  | zero => show (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) w y₀) (rotPerm (m+1) 0) = _; simp [rotPerm]
  | succ j => show (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) w y₀) (rotPerm (m+1) j.succ) = _; simp [rotPerm]

/-- `(-y₀, 0, …, 0)`. -/
def shiftY {m : ℕ} (y₀ : VFType (M := M)) : Fin (m+1+1) → VFType (M := M) := Fin.cons (-y₀) (fun _ => 0)

theorem pt4_transl {m : ℕ} (v : Fin (m+1+1) → VFType (M := M)) (y₀ : VFType (M := M)) :
    pt4 (fun i => affScalar false (shiftY y₀ i) (v i)) y₀ = pt1 v := by
  funext k
  cases k using Fin.lastCases with
  | last => simp only [pt4, pt1, Fin.lastCases_last, affScalar_false, shiftY, Fin.cons_zero]; ring
  | cast j => simp only [pt4, pt1, Fin.lastCases_castSucc, affScalar_false, shiftY, Fin.cons_succ]; ring

theorem pt2_transl {m : ℕ} (t v : Fin (m+1+1) → VFType (M := M)) (y₀ : VFType (M := M)) :
    pt2 t (fun i => affScalar false (shiftY y₀ i) (v i)) = pt2 (pt3 t y₀) v := by
  funext k
  cases k using Fin.lastCases with
  | last => simp only [pt2, pt3, Fin.lastCases_last, affScalar_false, shiftY, Fin.cons_zero]; ring
  | cast j => simp only [pt2, pt3, Fin.lastCases_castSucc, affScalar_false, shiftY, Fin.cons_succ]; ring

theorem shiftY_mem {m : ℕ} {U : Setting M} (y₀ : VFType (M := M)) (hy : y₀.val ∈ U.base.real) :
    ∀ i, ((shiftY (m := m) y₀) i).val ∈ U.base.real := fun i => by
  cases i using Fin.cases with
  | zero => exact neg_mem_base _ hy
  | succ j => exact zero_mem_base _

/-- **The slices of `Ψ₂` (with `y₀` moved last) and of `Φ₂` at `y₀` differ by the translation of `y` by `y₀`.** -/
theorem fixLast_Psi2_transl {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M))
    (y : Fin (0+1) → VFType (M := M)) :
    (fixLast (S.extendVF t) ((Psi2Fn S c0 F G t).pull (permPointMap (S.extendVF t) (rotPerm (m+1)))) y).pull
        (affVFPointMap ((S.extendVF t).extendVF y) false (shiftY (y 0)) (shiftY_mem (y 0) ((S.extendVF t).extendVF_contains y 0))) =
      fixLast (S.extendVF t) (Phi2Fn S c0 F G t) y := by
  apply Fn.ext
  intro v
  have hU : S.Le (((S.extendVF t).extendVF y).extendVF v) :=
    Le.trans' (S.le_extendVF t) (Le.trans' ((S.extendVF t).le_extendVF y) (((S.extendVF t).extendVF y).le_extendVF v))
  have hvU : ∀ i, (v i).val ∈ (((S.extendVF t).extendVF y).extendVF v).base.real :=
    ((S.extendVF t).extendVF y).extendVF_contains v
  have hyU : (y 0).val ∈ (((S.extendVF t).extendVF y).extendVF v).base.real :=
    (((S.extendVF t).extendVF y).le_extendVF v).real ((S.extendVF t).extendVF_contains y 0)
  have htU : ∀ i, (t i).val ∈ (((S.extendVF t).extendVF y).extendVF v).base.real := fun i =>
    (((S.extendVF t).extendVF y).le_extendVF v).real (((S.extendVF t).le_extendVF y).real (S.extendVF_contains t i))
  have hpt3U : ∀ i, (pt3 t (y 0) i).val ∈ (((S.extendVF t).extendVF y).extendVF v).base.real := fun i => by
    cases i using Fin.lastCases with
    | last => simp only [pt3, Fin.lastCases_last]; exact sub_mem_base _ (htU _) hyU
    | cast k => simp only [pt3, Fin.lastCases_castSucc]; exact htU _
  have hτU : ∀ i, ((fun i => affScalar false (shiftY (m := m) (y 0) i) (v i)) i).val ∈
      (((S.extendVF t).extendVF y).extendVF v).base.real :=
    fun i => affScalar_mem false (shiftY_mem (y 0) hyU i) (hvU i)
  have a0 := pt_le hU (y 0) hyU
  have a1 : (S.extendVF (pt1 v)).Le (((S.extendVF t).extendVF y).extendVF v) := le_extendVF_of_le hU _ (pt1_mem v hvU)
  have a2 : (S.extendVF (pt2 (pt3 t (y 0)) v)).Le (((S.extendVF t).extendVF y).extendVF v) :=
    le_extendVF_of_le hU _ (pt2_mem _ v hpt3U hvU)
  have hb : (S.extendVF (appendPt (appendArity (m+1) (m+1)) v (pt3 t (y 0)))).Le (((S.extendVF t).extendVF y).extendVF v) :=
    appendPt_le hU _ v _ hvU hpt3U
  have a1' : (S.extendVF (pt4 (fun i => affScalar false (shiftY (m := m) (y 0) i) (v i)) (y 0))).Le
      (((S.extendVF t).extendVF y).extendVF v) := by rw [pt4_transl]; exact a1
  have a2' : (S.extendVF (pt2 t (fun i => affScalar false (shiftY (m := m) (y 0) i) (v i)))).Le
      (((S.extendVF t).extendVF y).extendVF v) := by rw [pt2_transl]; exact a2
  -- the right-hand side
  have P2 := snoc_le (Le.trans' ((S.extendVF t).le_extendVF y) (((S.extendVF t).extendVF y).le_extendVF v)) v (y 0) hvU hyU
  have rr := (fixLast_value (Phi2Fn S c0 F G t) y v P2).trans (Phi2_value c0 F G t v (y 0) P2 a0 a1 a2 hb)
  -- the left-hand side
  have hTτ : (S.extendVF t).Le (((S.extendVF t).extendVF y).extendVF (fun i => affScalar false (shiftY (m := m) (y 0) i) (v i))) :=
    Le.trans' ((S.extendVF t).le_extendVF y) (((S.extendVF t).extendVF y).le_extendVF _)
  have P1 := snoc_le hTτ (fun i => affScalar false (shiftY (m := m) (y 0) i) (v i)) (y 0)
    (((S.extendVF t).extendVF y).extendVF_contains _)
    ((((S.extendVF t).extendVF y).le_extendVF _).real ((S.extendVF t).extendVF_contains y 0))
  have Q : ((S.extendVF t).extendVF (@Fin.cons (m+1+1) (fun _ => VFType (M := M)) (y 0)
      (fun i => affScalar false (shiftY (m := m) (y 0) i) (v i)))).Le (((S.extendVF t).extendVF y).extendVF v) :=
    le_extendVF_of_le (Le.trans' ((S.extendVF t).le_extendVF y) (((S.extendVF t).extendVF y).le_extendVF v)) _
      (fun i => by
        cases i using Fin.cases with
        | zero => exact hyU
        | succ j => exact hτU j)
  have ll1 := Fn.value_pull (affVFPointMap ((S.extendVF t).extendVF y) false (shiftY (y 0))
      (shiftY_mem (y 0) ((S.extendVF t).extendVF_contains y 0)))
    (fixLast (S.extendVF t) ((Psi2Fn S c0 F G t).pull (permPointMap (S.extendVF t) (rotPerm (m+1)))) y) v
  have ll2 := fixLast_value ((Psi2Fn S c0 F G t).pull (permPointMap (S.extendVF t) (rotPerm (m+1)))) y
    (fun i => affScalar false (shiftY (m := m) (y 0) i) (v i)) P1
  have ll3 := Fn.value_pull (permPointMap (S.extendVF t) (rotPerm (m+1))) (Psi2Fn S c0 F G t)
    (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) (fun i => affScalar false (shiftY (m := m) (y 0) i) (v i)) (y 0))
  have ll4 := Psi2_value c0 F G t (fun i => affScalar false (shiftY (m := m) (y 0) i) (v i)) (y 0) Q a0 a1' a2'
  refine ll1.trans ((congrArg _ ll2).trans ?_)
  refine Eq.trans ?_ rr.symm
  refine (congrArg _ (congrArg _ ll3)).trans ?_
  refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
  refine (krcExt_value_congr (S.extendVF t) (Psi2Fn S c0 F G t) (rot_snoc _ (y 0)) _ Q).trans ?_
  refine ll4.trans ((mul_assoc _ _ _).trans (congrArg (fun z => krcExt a0 (c0.value (fun _ => y 0)) * z) ?_))
  exact congrArg₂ (· * ·) (krcExt_value_congr S F (pt4_transl v (y 0)) a1' a1)
    (krcExt_value_congr S G (pt2_transl t v (y 0)) a2' a2)

theorem integral_Phi2_eq_Psi2 {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    (Phi2Fn S c0 F G t).integral = (Psi2Fn S c0 F G t).integral := by
  have hL : lebIter ((m+1)+1) ((Psi2Fn S c0 F G t).pull (permPointMap (S.extendVF t) (rotPerm (m+1)))) =
      lebIter ((m+1)+1) (Phi2Fn S c0 F G t) := by
    apply Fn.ext
    intro y
    calc (lebIter ((m+1)+1) ((Psi2Fn S c0 F G t).pull (permPointMap (S.extendVF t) (rotPerm (m+1))))).value y
        = (fixLast (S.extendVF t) ((Psi2Fn S c0 F G t).pull (permPointMap (S.extendVF t) (rotPerm (m+1)))) y).integral :=
          lebIter_value_eq (m+1) _ y
      _ = ((fixLast (S.extendVF t) ((Psi2Fn S c0 F G t).pull (permPointMap (S.extendVF t) (rotPerm (m+1)))) y).pull
            (affVFPointMap ((S.extendVF t).extendVF y) false (shiftY (y 0))
              (shiftY_mem (y 0) ((S.extendVF t).extendVF_contains y 0)))).integral :=
          (integral_pull_aff _ false _ _ _).symm
      _ = (fixLast (S.extendVF t) (Phi2Fn S c0 F G t) y).integral := congrArg _ (fixLast_Psi2_transl c0 F G t y)
      _ = _ := (lebIter_value_eq (m+1) _ y).symm
  calc (Phi2Fn S c0 F G t).integral
      = (lebIter ((m+1)+1) (Phi2Fn S c0 F G t)).integral := (integral_lebIter _ _).symm
    _ = (lebIter ((m+1)+1) ((Psi2Fn S c0 F G t).pull (permPointMap (S.extendVF t) (rotPerm (m+1))))).integral :=
        congrArg _ hL.symm
    _ = ((Psi2Fn S c0 F G t).pull (permPointMap (S.extendVF t) (rotPerm (m+1)))).integral := integral_lebIter _ _
    _ = _ := integral_pull_perm _ _ _

/-- **`c ⋆ (F * G) = (c ⋆ F) * G`** on representatives (`KCC`-linearity of the convolution). -/
theorem actRep_convRep {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) :
    actRep S c0 (convRep S F G) = convRep S (actRep S c0 F) G := by
  apply Fn.ext
  intro t
  have l1 := Fn.value_smul S.q (Fn.headIntegral (actG S c0 (convRep S F G))) t
  have l2 := Fn.value_headIntegral (actG S c0 (convRep S F G)) t
  have l3 := congrArg Fn.integral (fibre_actG_convRep c0 F G t)
  have l4 := Fn.integral_smul (S.extendVF t).q (lebIter ((m+1)+1) (Phi2Fn S c0 F G t))
  have l5 := integral_lebIter ((m+1)+1) (Phi2Fn S c0 F G t)
  have r1 := Fn.value_smul S.q (Fn.headIntegralIter ((m+1)+1) (convK S (actRep S c0 F) G)) t
  have r2 := headIntegralIter_value (m+1) (convK S (actRep S c0 F) G) t
  have r3 := congrArg Fn.integral (fixTail_convK_actRep c0 F G t)
  have r4 := Fn.integral_smul (S.extendVF t).q (Fn.headIntegral (Psi2Fn S c0 F G t))
  have r5 := Fn.integral_headIntegral (Psi2Fn S c0 F G t)
  show (S.q • Fn.headIntegral (actG S c0 (convRep S F G))).value t =
    (S.q • Fn.headIntegralIter ((m+1)+1) (convK S (actRep S c0 F) G)).value t
  refine l1.trans (Eq.trans ?_ r1.symm)
  refine congrArg (fun z => S.toPoint t S.q * z) ?_
  refine l2.trans (l3.trans (l4.trans ((congrArg (fun z => (S.extendVF t).q * z) (l5.trans (integral_Phi2_eq_Psi2 c0 F G t))).trans ?_)))
  exact (r2.trans (r3.trans (r4.trans (congrArg (fun z => (S.extendVF t).q * z) r5)))).symm

theorem actRep_convRep_right {m : ℕ} (c0 : S.Fn 0) (F G : S.Fn (m+1)) :
    actRep S c0 (convRep S F G) = convRep S F (actRep S c0 G) := by
  rw [convRep_comm, actRep_convRep, convRep_comm]

/-- **The convolution on `ifn` is `KCC`-bilinear** (Proposition 3.16): `(x f) * g = x (f * g)`. -/
theorem convIfn_actKCC_left {m : ℕ} (x : KCC S) (f g : Ifn S m) :
    convIfn S m (actKCC S m x f) g = actKCC S m x (convIfn S m f g) :=
  Submodule.Quotient.induction_on _ x fun c => Submodule.Quotient.induction_on _ f fun F =>
    Submodule.Quotient.induction_on _ g fun G =>
      congrArg (Submodule.Quotient.mk (p := oInvSubmodule S m))
        (Subtype.ext (actRep_convRep (c : S.Fn 0) (F : S.Fn (m+1)) G).symm)

theorem convIfn_actKCC_right {m : ℕ} (x : KCC S) (f g : Ifn S m) :
    convIfn S m f (actKCC S m x g) = actKCC S m x (convIfn S m f g) :=
  (convIfn_comm f (actKCC S m x g)).trans ((convIfn_actKCC_left x g f).trans
    (congrArg (actKCC S m x) (convIfn_comm g f)))

end FourierSection3
