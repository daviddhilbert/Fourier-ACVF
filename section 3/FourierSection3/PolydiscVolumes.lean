import FourierSection3.SphereVolumes

/-!
# Products over blocks and volumes of polydiscs

`∫ g(z) h(x) = (∫ g)(∫ h)` for functions of two blocks of coordinates (`integral_prod_blocks`), and
hence the volumes of the polydiscs with all radii equal: `vol(𝔬(a, γ)) = 𝐨_γ^{n}`
(`integral_openPoly`) and `vol(𝔠(0, γ)) = 𝐜_γ^{n}` (`integral_closedPoly`).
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

variable {S : Setting M}

/-- The first block `Fin (j+1)` of `Fin (P + (j+1) + 1)`. -/
def headBlock (P j : ℕ) : Fin (j+1) → Fin (P + (j+1) + 1) := fun i => ⟨i.val, by omega⟩

/-- The second block `Fin (P+1)` of `Fin (P + (j+1) + 1)`. -/
def tailBlock (P j : ℕ) : Fin (P+1) → Fin (P + (j+1) + 1) := fun i => ⟨i.val + (j+1), by omega⟩

theorem appendPt_headBlock {P j : ℕ} (z : Fin (j+1) → VFType (M := M)) (t : Fin (P+1) → VFType (M := M)) :
    (appendPt (appendArity P j) z t) ∘ (headBlock P j) = z := by
  funext i
  simp only [Function.comp_apply, headBlock]
  rw [appendPt_lt _ _ _ _ (by show i.val < j+1; exact i.isLt)]

theorem appendPt_tailBlock {P j : ℕ} (z : Fin (j+1) → VFType (M := M)) (t : Fin (P+1) → VFType (M := M)) :
    (appendPt (appendArity P j) z t) ∘ (tailBlock P j) = t := by
  funext i
  simp only [Function.comp_apply, tailBlock]
  rw [appendPt_ge _ _ _ _ (by show ¬ (i.val + (j+1) < j+1); omega)]
  congr 1; ext; simp

/-- The slice of `g(z)` at `t` is the base change of `g`. -/
theorem fixTail_pull_head {P j : ℕ} (g : S.Fn j) (t : Fin (P+1) → VFType (M := M)) :
    fixTail S (g.pull (selPointMap S (headBlock P j))) t = baseChangeFn (S.le_extendVF t) g := by
  apply Fn.ext
  intro z
  have hSz : S.Le ((S.extendVF t).extendVF z) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF z)
  have P0 := appendPt_le hSz (appendArity P j) z t ((S.extendVF t).extendVF_contains z)
    (fun i => ((S.extendVF t).le_extendVF z).real (S.extendVF_contains t i))
  refine (fixTail_value _ t z P0).trans ?_
  refine (congrArg (krcExt P0) (Fn.value_pull _ _ _)).trans ?_
  refine (krcExt_comp _ _ _).trans ?_
  refine (krcExt_value_congr S g (appendPt_headBlock z t) _ (extendVF_mono (S.le_extendVF t) z)).trans ?_
  exact (value_baseChangeFn _ _ z).symm

/-- **Integrating out the first block of `g(z)` gives the constant `∫ g`.** -/
theorem headIntegralIter_pull_head {P j : ℕ} (g : S.Fn j) :
    Fn.headIntegralIter (j+1) (g.pull (selPointMap S (headBlock P j)) : S.Fn (P + (j+1))) = g.integral • (1 : S.Fn P) := by
  apply Fn.ext
  intro t
  calc (Fn.headIntegralIter (j+1) (g.pull (selPointMap S (headBlock P j)) : S.Fn (P + (j+1)))).value t
      = (fixTail S (g.pull (selPointMap S (headBlock P j))) t).integral := headIntegralIter_value j _ t
    _ = (baseChangeFn (S.le_extendVF t) g).integral := congrArg _ (fixTail_pull_head g t)
    _ = S.toPoint t g.integral := integral_baseChangeFn _ _
    _ = S.toPoint t g.integral * (1 : S.Fn P).value t := by rw [Fn.value_one, mul_one]
    _ = _ := (Fn.value_smul _ _ t).symm

/-- **`∫ g(z) h(t) = (∫ g)(∫ h)`** for functions of two blocks. -/
theorem integral_prod_blocks {P j : ℕ} (g : S.Fn j) (h : S.Fn P) :
    (g.pull (selPointMap S (headBlock P j)) * h.pull (selPointMap S (tailBlock P j)) : S.Fn (P + (j+1))).integral =
      g.integral * h.integral := by
  have hsh : tailBlock P j = shiftIdx (j+1) (id : Fin (P+1) → Fin (P+1)) := by
    funext i; ext; simp [tailBlock, shiftIdx]
  have hid : h.pull (selPointMap S (id : Fin (P+1) → Fin (P+1))) = h :=
    Fn.ext fun t => (Fn.value_pull _ h t).trans (krcExt_refl (S.extendVF t) _ _)
  rw [← Fn.integral_headIntegralIter (j+1), hsh, headIntegralIter_mul_sel h (j+1), headIntegralIter_pull_head,
    smul_mul_assoc, one_mul, Fn.integral_smul, hid]

/-! ### Polydiscs as products -/

theorem integral_prod_head1 {m : ℕ} (g : S.Fn 0) (h : S.Fn m) :
    (g.pull (selPointMap S (headBlock m 0)) * h.pull (selPointMap S (tailBlock m 0)) : S.Fn (m+1)).integral =
      g.integral * h.integral :=
  integral_prod_blocks g h

variable (S) in
/-- `𝟙_{𝔠(0,γ)}` on `VF^{m+1}` (all radii `γ`), a product of one-dimensional indicators. -/
def closedPolyInd (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) : (m : ℕ) → S.Fn m
  | 0 => closedBallInd S γ hγ
  | m+1 => (closedBallInd S γ hγ).pull (selPointMap S (headBlock m 0)) *
      (closedPolyInd γ hγ m).pull (selPointMap S (tailBlock m 0))

variable (S) in
/-- `𝟙_{𝔬(0,γ)}` on `VF^{m+1}` (all radii `γ`), a product of one-dimensional indicators. -/
def openPolyInd (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) : (m : ℕ) → S.Fn m
  | 0 => indicator S (ballVF S γ hγ)
  | m+1 => (indicator S (ballVF S γ hγ)).pull (selPointMap S (headBlock m 0)) *
      (openPolyInd γ hγ m).pull (selPointMap S (tailBlock m 0))

/-- **`vol(𝔠(0, γ)) = 𝐜_γ^{m+1}`.** -/
theorem integral_closedPolyInd (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) :
    ∀ m : ℕ, (closedPolyInd S γ hγ m).integral = S.cBall hγ ^ (m+1)
  | 0 => (integral_closedBall S γ hγ).trans (pow_one _).symm
  | m+1 => by
    show ((closedBallInd S γ hγ).pull (selPointMap S (headBlock m 0)) *
      (closedPolyInd S γ hγ m).pull (selPointMap S (tailBlock m 0))).integral = _
    rw [integral_prod_head1, integral_closedBall, integral_closedPolyInd γ hγ m]
    exact (pow_succ' _ _).symm

/-- **`vol(𝔬(0, γ)) = 𝐨_γ^{m+1}`.** -/
theorem integral_openPolyInd (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) :
    ∀ m : ℕ, (openPolyInd S γ hγ m).integral = S.oBall hγ ^ (m+1)
  | 0 => (integral_ball S γ hγ).trans (pow_one _).symm
  | m+1 => by
    show ((indicator S (ballVF S γ hγ)).pull (selPointMap S (headBlock m 0)) *
      (openPolyInd S γ hγ m).pull (selPointMap S (tailBlock m 0))).integral = _
    rw [integral_prod_head1, integral_ball, integral_openPolyInd γ hγ m]
    exact (pow_succ' _ _).symm

theorem headBlock_zero (m : ℕ) (z : Fin (m+1+1) → VFType (M := M)) :
    (selPointMap S (headBlock m 0)).toFun z = fun _ => z 0 := by
  funext i; rw [fin1_eq_zero i]; show z ⟨0, _⟩ = z 0; rfl

theorem tailBlock_zero (m : ℕ) (z : Fin (m+1+1) → VFType (M := M)) :
    (selPointMap S (tailBlock m 0)).toFun z = fun i => z i.succ := by
  funext i; show z ⟨i.val + (0+1), _⟩ = z i.succ; congr 1

/-- The value of `𝟙_{𝔠(0,γ)}`. -/
theorem closedPolyInd_value (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) :
    ∀ (m : ℕ) (z : Fin (m+1) → VFType (M := M)),
      (closedPolyInd S γ hγ m).value z = if ∀ i, γ.val ≤ vval (z i) then 1 else 0
  | 0, z => by
    refine (closedBallInd_value S γ hγ z).trans (if_congr ?_ rfl rfl)
    exact ⟨fun h i => by rw [fin1_eq_zero i]; exact h, fun h => h 0⟩
  | m+1, z => by
    have hA : ((closedBallInd S γ hγ).pull (selPointMap S (headBlock m 0))).value z =
        if γ.val ≤ vval (z 0) then 1 else 0 := by
      refine (Fn.value_pull _ _ z).trans ((congrArg _ (closedBallInd_value S γ hγ _)).trans
        ((krcExt_ite_one _ _).trans (if_congr ?_ rfl rfl)))
      rw [headBlock_zero]
    have hB : ((closedPolyInd S γ hγ m).pull (selPointMap S (tailBlock m 0))).value z =
        if ∀ i : Fin (m+1), γ.val ≤ vval (z i.succ) then 1 else 0 := by
      refine (Fn.value_pull _ _ z).trans ((congrArg _ (closedPolyInd_value γ hγ m _)).trans
        ((krcExt_ite_one _ _).trans (if_congr ?_ rfl rfl)))
      rw [tailBlock_zero]
    have hv := Fn.value_mul ((closedBallInd S γ hγ).pull (selPointMap S (headBlock m 0)))
      ((closedPolyInd S γ hγ m).pull (selPointMap S (tailBlock m 0))) z
    refine hv.trans ((congrArg₂ (· * ·) hA hB).trans ?_)
    by_cases ha : γ.val ≤ vval (z 0)
    · by_cases hb : ∀ i : Fin (m+1), γ.val ≤ vval (z i.succ)
      · have hall : ∀ i, γ.val ≤ vval (z i) := fun i => by
          cases i using Fin.cases with
          | zero => exact ha
          | succ k => exact hb k
        have e1 : (if γ.val ≤ vval (z 0) then (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos ha
        have e2 : (if ∀ i : Fin (m+1), γ.val ≤ vval (z i.succ) then (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos hb
        have e3 : (if ∀ i, γ.val ≤ vval (z i) then (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos hall
        simp only [e1, e2, e3, one_mul]
      · have hall : ¬ ∀ i, γ.val ≤ vval (z i) := fun h => hb fun k => h k.succ
        have e2 : (if ∀ i : Fin (m+1), γ.val ≤ vval (z i.succ) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg hb
        have e3 : (if ∀ i, γ.val ≤ vval (z i) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg hall
        simp only [e2, e3, mul_zero]
    · have hall : ¬ ∀ i, γ.val ≤ vval (z i) := fun h => ha (h 0)
      have e1 : (if γ.val ≤ vval (z 0) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg ha
      have e3 : (if ∀ i, γ.val ≤ vval (z i) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg hall
      simp only [e1, e3, zero_mul]

/-- The value of `𝟙_{𝔬(0,γ)}`. -/
theorem openPolyInd_value (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) :
    ∀ (m : ℕ) (z : Fin (m+1) → VFType (M := M)),
      (openPolyInd S γ hγ m).value z = if ∀ i, γ.val < vval (z i) then 1 else 0
  | 0, z => by
    refine (value_pull_ind (selPointMap S (id : Fin 1 → Fin 1)) (ballVF S γ hγ) z |>.symm.trans ?_ |>.symm.trans ?_)
    · exact (Fn.value_pull _ _ z).trans (krcExt_refl (S.extendVF z) _ _)
    · refine if_congr ?_ rfl rfl
      exact ⟨fun h i => by rw [fin1_eq_zero i]; exact h, fun h => h 0⟩
  | m+1, z => by
    have hA : ((indicator S (ballVF S γ hγ)).pull (selPointMap S (headBlock m 0))).value z =
        if γ.val < vval (z 0) then 1 else 0 := by
      refine (value_pull_ind _ _ z).trans (if_congr ?_ rfl rfl)
      show γ.val < vval ((selPointMap S (headBlock m 0)).toFun z 0) ↔ _
      rw [headBlock_zero]
    have hB : ((openPolyInd S γ hγ m).pull (selPointMap S (tailBlock m 0))).value z =
        if ∀ i : Fin (m+1), γ.val < vval (z i.succ) then 1 else 0 := by
      refine (Fn.value_pull _ _ z).trans ((congrArg _ (openPolyInd_value γ hγ m _)).trans
        ((krcExt_ite_one _ _).trans (if_congr ?_ rfl rfl)))
      rw [tailBlock_zero]
    have hv := Fn.value_mul ((indicator S (ballVF S γ hγ)).pull (selPointMap S (headBlock m 0)))
      ((openPolyInd S γ hγ m).pull (selPointMap S (tailBlock m 0))) z
    refine hv.trans ((congrArg₂ (· * ·) hA hB).trans ?_)
    by_cases ha : γ.val < vval (z 0)
    · by_cases hb : ∀ i : Fin (m+1), γ.val < vval (z i.succ)
      · have hall : ∀ i, γ.val < vval (z i) := fun i => by
          cases i using Fin.cases with
          | zero => exact ha
          | succ k => exact hb k
        have e1 : (if γ.val < vval (z 0) then (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos ha
        have e2 : (if ∀ i : Fin (m+1), γ.val < vval (z i.succ) then (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos hb
        have e3 : (if ∀ i, γ.val < vval (z i) then (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos hall
        simp only [e1, e2, e3, one_mul]
      · have hall : ¬ ∀ i, γ.val < vval (z i) := fun h => hb fun k => h k.succ
        have e2 : (if ∀ i : Fin (m+1), γ.val < vval (z i.succ) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg hb
        have e3 : (if ∀ i, γ.val < vval (z i) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg hall
        simp only [e2, e3, mul_zero]
    · have hall : ¬ ∀ i, γ.val < vval (z i) := fun h => ha (h 0)
      have e1 : (if γ.val < vval (z 0) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg ha
      have e3 : (if ∀ i, γ.val < vval (z i) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg hall
      simp only [e1, e3, zero_mul]

end FourierSection3
