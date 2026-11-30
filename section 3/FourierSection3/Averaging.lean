import FourierSection3.PolydiscVolumes

/-!
# Lemma 3.15 (averaging formula), conditional on `𝐨_γ 𝐜_{-γ} = 1`

Let `f ∈ ifn(VF^{m+1})` with representative `f̃`, `A ⊆ VF^{m+1}` definable and `p : A → Γ` an
`𝔬`-partition with `𝔬(a, p(a)) ⊆ A`; `p(x) ∈ Γ(S⟨x⟩)`. With
`W = {(z, y, x) : x ∈ A, z ∈ 𝔠(0, -p(x)), y ∈ 𝔬(x, p(x))}` (given as a definable set) and
`F̃(z, y, x, d) = 𝟙_W(z, y, x) f̃(y, d)`, the function `x ↦ o_{p(x)}^{-n} ∫_{y ∈ 𝔬(x, p(x))} f(y)` is
represented by `R = ∫_{(z, y)} F̃` (`avgRep`; `avgRep_value`: `o_{p(x)}^{n} R(x, d) = 𝟙_A(x) ∫_{y ∈
𝔬(x,p(x))} f̃(y, d)`), and **`∫_A f = ∫ R`** (`lemma_3_15`): integrating `(z, x)` first instead gives
`𝟙_A(y) f̃(y, d)` because `W` is also `{(z, y, x) : y ∈ A, z ∈ 𝔠(0, -p(y)), x ∈ 𝔬(y, p(y))}` and
`vol(𝔠(0, -γ)) vol(𝔬(y, γ)) = (𝐜_{-γ} 𝐨_γ)^n = 1`.

The identity `𝐨_γ 𝐜_{-γ} = 1` for `γ ∈ Γ(S)` enters as an argument (`BallProductHyp`); it is
proved in `BallProduct.lean` (`ballProductHyp`), where `lemma_3_15'` is the statement without it.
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

/-- **The hypothesis** `𝐨_γ 𝐜_{-γ} = 1` in `KRC` over every setting (hypothesis). -/
def BallProductHyp (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] : Prop :=
  ∀ (T : Setting M) (γ : Values.Gamma (M := M)) (h1 : γ ∈ T.base.gamma) (h2 : γ⁻¹ ∈ T.base.gamma),
    T.oBall h1 * T.cBall h2 = 1

/-- The size of the inner block `(z, y)`, minus one. -/
abbrev avgJ (m : ℕ) : ℕ := m + (m+1)

/-- The size of the block `(z, y, x)`, minus one. -/
abbrev avgK (m : ℕ) : ℕ := (m+1) + avgJ m

/-- `(z, y, x)` inside `(z, y, x, d)`. -/
def idxW (m : ℕ) : Fin (avgK m + 1) → Fin ((m+1) + (avgJ m + 1) + 1) := fun j => ⟨j.val, by have := j.isLt; simp only [avgK, avgJ] at *; omega⟩

/-- `(y, d)` inside `(z, y, x, d)`. -/
def idxYD (m : ℕ) : Fin (m+1+1) → Fin ((m+1) + (avgJ m + 1) + 1) :=
  Fin.lastCases (Fin.last _) (fun i => ⟨m + 1 + i.val, by have := i.isLt; simp only [avgK, avgJ] at *; omega⟩)

/-- The coordinates `z`, `y`, `x` of a point of `VF^{3(m+1)}`. -/
def zOf {m : ℕ} (u : Fin (avgK m + 1) → VFType (M := M)) : Fin (m+1) → VFType (M := M) := fun i => u ⟨i.val, by have := i.isLt; simp only [avgK, avgJ] at *; omega⟩
def yOf {m : ℕ} (u : Fin (avgK m + 1) → VFType (M := M)) : Fin (m+1) → VFType (M := M) :=
  fun i => u ⟨m + 1 + i.val, by have := i.isLt; simp only [avgK, avgJ] at *; omega⟩
def xOf {m : ℕ} (u : Fin (avgK m + 1) → VFType (M := M)) : Fin (m+1) → VFType (M := M) :=
  fun i => u ⟨2 * (m + 1) + i.val, by have := i.isLt; simp only [avgK, avgJ] at *; omega⟩

/-- The data of Lemma 3.15. -/
structure AvgData (S : Setting M) (m : ℕ) where
  A : VFSet S m
  p : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)
  hp : ∀ x, p x ∈ (S.extendVF x).base.gamma
  hp' : ∀ x, (p x)⁻¹ ∈ (S.extendVF x).base.gamma
  /-- `p` is an `𝔬`-partition of `A`. -/
  part : ∀ x ∈ A.carrier, ∀ x' ∈ A.carrier, (∀ i, (p x).val < vval (x' i - x i)) → p x' = p x
  /-- `𝔬(a, p(a)) ⊆ A`. -/
  sub : ∀ x ∈ A.carrier, ∀ y, (∀ i, (p x).val < vval (y i - x i)) → y ∈ A.carrier
  W : VFSet S (avgK m)
  memW : ∀ u, u ∈ W.carrier ↔ xOf u ∈ A.carrier ∧ (∀ i, (p (xOf u))⁻¹.val ≤ vval (zOf u i)) ∧
    (∀ i, (p (xOf u)).val < vval (yOf u i - xOf u i))

variable {S : Setting M}

/-- **`F̃(z, y, x, d) = 𝟙_W(z, y, x) f̃(y, d)`.** -/
def avgF {m : ℕ} (D : AvgData S m) (f : S.Fn (m+1)) : S.Fn ((m+1) + (avgJ m + 1)) :=
  (indicator S D.W).pull (selPointMap S (idxW m)) * f.pull (selPointMap S (idxYD m))

/-! ### Points -/

theorem zOf_W {m : ℕ} (w : Fin (avgJ m + 1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    zOf ((appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m) = fun i => w (headBlock m m i) := by
  funext i
  simp only [zOf, Function.comp_apply, idxW]
  rw [appendPt_lt _ _ _ _ (by show i.val < avgJ m + 1; simp only [avgJ]; omega)]
  rfl

theorem yOf_W {m : ℕ} (w : Fin (avgJ m + 1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    yOf ((appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m) = fun i => w (tailBlock m m i) := by
  funext i
  simp only [yOf, Function.comp_apply, idxW]
  rw [appendPt_lt _ _ _ _ (by show m + 1 + i.val < avgJ m + 1; simp only [avgJ]; omega)]
  congr 1; ext; simp [tailBlock]; omega

theorem xOf_W {m : ℕ} (w : Fin (avgJ m + 1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    xOf ((appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m) = fun i => t i.castSucc := by
  funext i
  simp only [xOf, Function.comp_apply, idxW]
  rw [appendPt_ge _ _ _ _ (by show ¬ (2 * (m + 1) + i.val < avgJ m + 1); simp only [avgJ]; omega)]
  congr 1; ext; simp [avgJ]; omega

theorem yd_point {m : ℕ} (w : Fin (avgJ m + 1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    (selPointMap S (idxYD m)).toFun (appendPt (appendArity (m+1) (avgJ m)) w t) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => w (tailBlock m m i)) (t (Fin.last (m+1))) := by
  funext i
  show appendPt (appendArity (m+1) (avgJ m)) w t (idxYD m i) = _
  cases i using Fin.lastCases with
  | last =>
    simp only [idxYD, Fin.lastCases_last, Fin.snoc_last]
    rw [appendPt_ge _ _ _ _ (by simp [avgJ]; omega)]
    congr 1; ext; simp [avgJ]
  | cast k =>
    simp only [idxYD, Fin.lastCases_castSucc, Fin.snoc_castSucc]
    rw [appendPt_lt _ _ _ _ (by show m + 1 + k.val < avgJ m + 1; simp only [avgJ]; omega)]
    congr 1; ext; simp [tailBlock]; omega

/-- The value of `F̃` at `(w, t)`, base-changed anywhere. -/
theorem avgF_value {m : ℕ} (D : AvgData S m) (f : S.Fn (m+1)) (w : Fin (avgJ m + 1) → VFType (M := M))
    (t : Fin (m+1+1) → VFType (M := M)) {U : Setting M}
    (h : (S.extendVF (appendPt (appendArity (m+1) (avgJ m)) w t)).Le U)
    (a1 : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => w (tailBlock m m i))
      (t (Fin.last (m+1))))).Le U) :
    krcExt h ((avgF D f).value (appendPt (appendArity (m+1) (avgJ m)) w t)) =
      (if (appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m ∈ D.W.carrier then 1 else 0) *
        krcExt a1 (f.value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => w (tailBlock m m i))
          (t (Fin.last (m+1))))) := by
  have hv := Fn.value_mul ((indicator S D.W).pull (selPointMap S (idxW m))) (f.pull (selPointMap S (idxYD m)))
    (appendPt (appendArity (m+1) (avgJ m)) w t)
  refine (congrArg (krcExt h) (hv.trans (congrArg₂ (· * ·) (value_pull_ind _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  refine (map_mul (krcExt h) _ _).trans (congrArg₂ (· * ·) (krcExt_ite_one _ _) ?_)
  exact (krcExt_comp _ _ _).trans (krcExt_value_congr S f (yd_point w t) _ a1)

/-! ### The slice at `t = (x, d)` -/

/-- `x = (t₀, …, t_m)` for `t = (x, d)`. -/
def tInit {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) : Fin (m+1) → VFType (M := M) := fun i => t i.castSucc

theorem tInit_mem {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) : ∀ i, (tInit t i).val ∈ (S.extendVF t).base.real :=
  fun i => S.extendVF_contains t i.castSucc

theorem tInit_le {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) : (S.extendVF (tInit t)).Le (S.extendVF t) :=
  S.le_extendVF_of_mem _ _ (tInit_mem t)

/-- `y ↦ f̃(y, d)` over `S⟨t⟩`. -/
def fSlice {m : ℕ} (f : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) : (S.extendVF t).Fn m :=
  (baseChangeFn (S.le_extendVF t) f).pull (snocPointMap (S.extendVF t) (t (Fin.last (m+1))) (S.extendVF_contains t _))

/-- `y ↦ 𝟙_{𝔬(c, γ)}(y)` over `T`, `c` a point of `T`. -/
def openAround {T : Setting M} {m : ℕ} (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma)
    (c : Fin (m+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ T.base.real) : T.Fn m :=
  (openPolyInd T γ hγ m).pull (affVFPointMap T false c hc)

theorem openAround_value {T : Setting M} {m : ℕ} (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma)
    (c : Fin (m+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ T.base.real) (y : Fin (m+1) → VFType (M := M)) :
    (openAround γ hγ c hc).value y = if ∀ i, γ.val < vval (y i - c i) then 1 else 0 :=
  (Fn.value_pull _ _ y).trans ((congrArg _ (openPolyInd_value γ hγ m _)).trans (krcExt_ite_one _ _))

theorem integral_openAround {T : Setting M} {m : ℕ} (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma)
    (c : Fin (m+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ T.base.real) :
    (openAround γ hγ c hc).integral = T.oBall hγ ^ (m+1) :=
  (integral_pull_aff T false c hc _).trans (integral_openPolyInd γ hγ m)

theorem fSlice_value {m : ℕ} (f : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) (y : Fin (m+1) → VFType (M := M))
    {U : Setting M} (h : ((S.extendVF t).extendVF y).Le U)
    (a : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y (t (Fin.last (m+1))))).Le U) :
    krcExt h ((fSlice f t).value y) = krcExt a (f.value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y (t (Fin.last (m+1))))) := by
  refine (congrArg (krcExt h) ((Fn.value_pull _ _ y).trans (congrArg _ (value_baseChangeFn _ _ _)))).trans ?_
  exact (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans (krcExt_value_congr S f rfl _ _))

/-- **The slice of `F̃` at `t = (x, d)`**: `𝟙_A(x) · 𝟙_{𝔠(0,-p(x))}(z) · 𝟙_{𝔬(x,p(x))}(y) f̃(y, d)`. -/
theorem fixTail_avgF {m : ℕ} (D : AvgData S m) (f : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    fixTail S (avgF D f) t =
      (if tInit t ∈ D.A.carrier then (1 : (S.extendVF t).KRC) else 0) •
        ((closedPolyInd (S.extendVF t) (D.p (tInit t))⁻¹ ((tInit_le t).gamma (D.hp' _)) m).pull
            (selPointMap (S.extendVF t) (headBlock m m)) *
          (openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t) * fSlice f t).pull
            (selPointMap (S.extendVF t) (tailBlock m m))) := by
  apply Fn.ext
  intro w
  have hSw : S.Le ((S.extendVF t).extendVF w) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF w)
  have P0 := appendPt_le hSw (appendArity (m+1) (avgJ m)) w t ((S.extendVF t).extendVF_contains w)
    (fun i => ((S.extendVF t).le_extendVF w).real (S.extendVF_contains t i))
  have hyw : ∀ i, (w (tailBlock m m i)).val ∈ ((S.extendVF t).extendVF w).base.real :=
    fun i => (S.extendVF t).extendVF_contains w _
  have a1 := snoc_le hSw (fun i => w (tailBlock m m i)) (t (Fin.last (m+1))) hyw
    (((S.extendVF t).le_extendVF w).real (S.extendVF_contains t _))
  -- the left-hand side
  have hL := (fixTail_value (avgF D f) t w P0).trans (avgF_value D f w t P0 a1)
  have hmem := D.memW ((appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m)
  rw [zOf_W, yOf_W, xOf_W] at hmem
  -- the right-hand side
  have hC : ((closedPolyInd (S.extendVF t) (D.p (tInit t))⁻¹ ((tInit_le t).gamma (D.hp' _)) m).pull
      (selPointMap (S.extendVF t) (headBlock m m))).value w =
      if ∀ i, (D.p (tInit t))⁻¹.val ≤ vval (w (headBlock m m i)) then 1 else 0 :=
    (Fn.value_pull _ _ w).trans ((congrArg _ (closedPolyInd_value _ _ m _)).trans (krcExt_ite_one _ _))
  have hY : ((openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t) * fSlice f t).pull
      (selPointMap (S.extendVF t) (tailBlock m m))).value w =
      (if ∀ i, (D.p (tInit t)).val < vval (w (tailBlock m m i) - tInit t i) then 1 else 0) *
        krcExt a1 (f.value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => w (tailBlock m m i))
          (t (Fin.last (m+1))))) := by
    refine (Fn.value_pull _ _ w).trans ?_
    refine (congrArg _ (Fn.value_mul _ _ _)).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_))
    · exact (congrArg _ (openAround_value _ _ _ _ _)).trans (krcExt_ite_one _ _)
    · exact fSlice_value f t _ _ a1
  have hR := (Fn.value_smul (if tInit t ∈ D.A.carrier then (1 : (S.extendVF t).KRC) else 0) _ w).trans
    (congrArg₂ (· * ·) ((krcExt_ite_one _ _)) ((Fn.value_mul _ _ w).trans (congrArg₂ (· * ·) hC hY)))
  refine hL.trans (Eq.trans ?_ hR.symm)
  by_cases hA : tInit t ∈ D.A.carrier
  · by_cases hc : ∀ i, (D.p (tInit t))⁻¹.val ≤ vval (w (headBlock m m i))
    · by_cases hy : ∀ i, (D.p (tInit t)).val < vval (w (tailBlock m m i) - tInit t i)
      · have hW : (appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m ∈ D.W.carrier := hmem.mpr ⟨hA, hc, hy⟩
        have e0 : (if (appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m ∈ D.W.carrier then
          (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 1 := if_pos hW
        have e1 : (if tInit t ∈ D.A.carrier then (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 1 := if_pos hA
        have e2 : (if ∀ i, (D.p (tInit t))⁻¹.val ≤ vval (w (headBlock m m i)) then
          (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 1 := if_pos hc
        have e3 : (if ∀ i, (D.p (tInit t)).val < vval (w (tailBlock m m i) - tInit t i) then
          (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 1 := if_pos hy
        simp only [e0, e1, e2, e3, one_mul]
      · have hW : ¬ (appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m ∈ D.W.carrier := fun h => hy (hmem.mp h).2.2
        have e0 : (if (appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m ∈ D.W.carrier then
          (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 := if_neg hW
        have e3 : (if ∀ i, (D.p (tInit t)).val < vval (w (tailBlock m m i) - tInit t i) then
          (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 := if_neg hy
        simp only [e0, e3, zero_mul, mul_zero]
    · have hW : ¬ (appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m ∈ D.W.carrier := fun h => hc (hmem.mp h).2.1
      have e0 : (if (appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m ∈ D.W.carrier then
        (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 := if_neg hW
      have e2 : (if ∀ i, (D.p (tInit t))⁻¹.val ≤ vval (w (headBlock m m i)) then
        (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 := if_neg hc
      simp only [e0, e2, zero_mul, mul_zero]
  · have hW : ¬ (appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m ∈ D.W.carrier := fun h => hA (hmem.mp h).1
    have e0 : (if (appendPt (appendArity (m+1) (avgJ m)) w t) ∘ idxW m ∈ D.W.carrier then
      (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 := if_neg hW
    have e1 : (if tInit t ∈ D.A.carrier then (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 := if_neg hA
    simp only [e0, e1, zero_mul]

/-- **The representative `R(x, d) = ∫_{(z, y)} F̃(z, y, x, d)`** of `x ↦ o_{p(x)}^{-n} ∫_{𝔬(x,p(x))} f`. -/
def avgRep {m : ℕ} (D : AvgData S m) (f : S.Fn (m+1)) : S.Fn (m+1) :=
  Fn.headIntegralIter (avgJ m + 1) (avgF D f)

/-- **The value of `R`** (assuming `𝐨_γ 𝐜_{-γ} = 1`): `o_{p(x)}^{n} R(x, d) = 𝟙_A(x) ∫ 𝟙_{𝔬(x,p(x))}(y) f̃(y, d) dy`
over `S⟨x, d⟩`, i.e. `R(x) = o_{p(x)}^{-n} ∫_{y ∈ 𝔬(x, p(x))} f(y)`. -/
theorem avgRep_value (hR : BallProductHyp M) {m : ℕ} (D : AvgData S m) (f : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    (S.extendVF t).oBall ((tInit_le t).gamma (D.hp _)) ^ (m+1) * (avgRep D f).value t =
      (if tInit t ∈ D.A.carrier then 1 else 0) *
        (openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t) * fSlice f t).integral := by
  have h1 := headIntegralIter_value (avgJ m) (avgF D f) t
  have h2 := congrArg Fn.integral (fixTail_avgF D f t)
  have h3 := integral_prod_blocks (S := S.extendVF t) (P := m) (j := m)
    (closedPolyInd (S.extendVF t) (D.p (tInit t))⁻¹ ((tInit_le t).gamma (D.hp' _)) m)
    (openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t) * fSlice f t)
  have h4 := integral_closedPolyInd (S := S.extendVF t) (D.p (tInit t))⁻¹ ((tInit_le t).gamma (D.hp' _)) m
  have h5 := hR (S.extendVF t) (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) ((tInit_le t).gamma (D.hp' _))
  have hval : (avgRep D f).value t = (if tInit t ∈ D.A.carrier then (1 : (S.extendVF t).KRC) else 0) *
      ((S.extendVF t).cBall ((tInit_le t).gamma (D.hp' _)) ^ (m+1) *
        (openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t) * fSlice f t).integral) :=
    h1.trans (h2.trans ((Fn.integral_smul _ _).trans (congrArg (fun z => (if tInit t ∈ D.A.carrier then
      (1 : (S.extendVF t).KRC) else 0) * z) (h3.trans (congrArg (fun z => z *
        (openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t) * fSlice f t).integral) h4)))))
  rw [hval]
  calc (S.extendVF t).oBall ((tInit_le t).gamma (D.hp _)) ^ (m+1) *
        ((if tInit t ∈ D.A.carrier then 1 else 0) *
          ((S.extendVF t).cBall ((tInit_le t).gamma (D.hp' _)) ^ (m+1) *
            (openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t) * fSlice f t).integral))
      = (if tInit t ∈ D.A.carrier then 1 else 0) *
          (((S.extendVF t).oBall ((tInit_le t).gamma (D.hp _)) * (S.extendVF t).cBall ((tInit_le t).gamma (D.hp' _))) ^ (m+1) *
            (openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t) * fSlice f t).integral) := by
        ring
    _ = _ := by rw [h5, one_pow, one_mul]

/-! ### The other order: `(z, x)` first -/

theorem swapYX_lt1 {m : ℕ} (j : Fin (avgK m + 1)) (h2 : ¬ j.val < m+1) (h3 : j.val < 2*(m+1)) :
    j.val + (m+1) < avgK m + 1 := by simp only [avgK, avgJ]; omega

theorem swapYX_lt2 {m : ℕ} (j : Fin (avgK m + 1)) : j.val - (m+1) < avgK m + 1 := by have := j.isLt; omega

/-- Exchange of the blocks `y` and `x` of `(z, y, x)`. -/
def swapYXfun (m : ℕ) (j : Fin (avgK m + 1)) : Fin (avgK m + 1) :=
  if h1 : j.val < m+1 then j
  else if h2 : j.val < 2*(m+1) then ⟨j.val + (m+1), swapYX_lt1 j h1 h2⟩ else ⟨j.val - (m+1), swapYX_lt2 j⟩

theorem swapYXfun_invol (m : ℕ) (j : Fin (avgK m + 1)) : swapYXfun m (swapYXfun m j) = j := by
  have hj := j.isLt
  simp only [avgK, avgJ] at hj
  unfold swapYXfun
  by_cases h1 : j.val < m+1
  · simp only [h1, dif_pos]
  · by_cases h2 : j.val < 2*(m+1)
    · simp only [h1, h2, dif_neg, dif_pos, not_false_eq_true]
      have a : ¬ (j.val + (m+1) < m+1) := by omega
      have b : ¬ (j.val + (m+1) < 2*(m+1)) := by omega
      simp only [a, b, dif_neg, not_false_eq_true]
      ext; simp
    · simp only [h1, h2, dif_neg, not_false_eq_true]
      have a : ¬ (j.val - (m+1) < m+1) := by omega
      have b : j.val - (m+1) < 2*(m+1) := by omega
      simp only [a, b, dif_neg, dif_pos, not_false_eq_true]
      ext; simp; omega

def swapYX (m : ℕ) : Equiv.Perm (Fin (avgK m + 1)) where
  toFun := swapYXfun m
  invFun := swapYXfun m
  left_inv := swapYXfun_invol m
  right_inv := swapYXfun_invol m

/-- **`F̃₂(z, x, y, d) = F̃(z, y, x, d)`.** -/
def avgF2 {m : ℕ} (D : AvgData S m) (f : S.Fn (m+1)) : S.Fn ((m+1) + (avgJ m + 1)) :=
  (avgF D f).pull (permPointMap S (liftPerm (swapYX m)))

/-- The value of `F̃` at any point, base-changed anywhere. -/
theorem avgF_value' {m : ℕ} (D : AvgData S m) (f : S.Fn (m+1)) (Z : Fin ((m+1) + (avgJ m + 1) + 1) → VFType (M := M))
    {U : Setting M} (h : (S.extendVF Z).Le U) (a1 : (S.extendVF ((selPointMap S (idxYD m)).toFun Z)).Le U) :
    krcExt h ((avgF D f).value Z) =
      (if Z ∘ idxW m ∈ D.W.carrier then 1 else 0) * krcExt a1 (f.value ((selPointMap S (idxYD m)).toFun Z)) := by
  have hv := Fn.value_mul ((indicator S D.W).pull (selPointMap S (idxW m))) (f.pull (selPointMap S (idxYD m))) Z
  refine (congrArg (krcExt h) (hv.trans (congrArg₂ (· * ·) (value_pull_ind _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  exact (map_mul (krcExt h) _ _).trans (congrArg₂ (· * ·) (krcExt_ite_one _ _) (krcExt_comp _ _ _))

theorem liftPerm_castSucc' {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) (j : Fin (k+1)) :
    liftPerm σ j.castSucc = (σ j).castSucc := by simp [liftPerm]

theorem liftPerm_last' {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) : liftPerm σ (Fin.last (k+1)) = Fin.last (k+1) := by
  simp [liftPerm]

theorem swapYX_apply_z {m : ℕ} (i : Fin (m+1)) :
    swapYX m ⟨i.val, by have := i.isLt; simp only [avgK, avgJ]; omega⟩ =
      ⟨i.val, by have := i.isLt; simp only [avgK, avgJ]; omega⟩ := by
  show swapYXfun m _ = _
  unfold swapYXfun; rw [dif_pos (by show i.val < m+1; exact i.isLt)]

theorem swapYX_apply_y {m : ℕ} (i : Fin (m+1)) :
    swapYX m ⟨m + 1 + i.val, by have := i.isLt; simp only [avgK, avgJ]; omega⟩ =
      ⟨2 * (m+1) + i.val, by have := i.isLt; simp only [avgK, avgJ]; omega⟩ := by
  show swapYXfun m _ = _
  have := i.isLt
  unfold swapYXfun
  rw [dif_neg (by show ¬ (m + 1 + i.val < m+1); omega), dif_pos (by show m + 1 + i.val < 2*(m+1); omega)]
  ext; simp; omega

theorem swapYX_apply_x {m : ℕ} (i : Fin (m+1)) :
    swapYX m ⟨2 * (m + 1) + i.val, by have := i.isLt; simp only [avgK, avgJ]; omega⟩ =
      ⟨m + 1 + i.val, by have := i.isLt; simp only [avgK, avgJ]; omega⟩ := by
  show swapYXfun m _ = _
  have := i.isLt
  unfold swapYXfun
  rw [dif_neg (by show ¬ (2 * (m + 1) + i.val < m+1); omega), dif_neg (by show ¬ (2 * (m + 1) + i.val < 2*(m+1)); omega)]
  ext; simp; omega

/-- The point `(w', t') ↦ (z, y, x, d)` after the exchange. -/
abbrev swPt {m : ℕ} (w' : Fin (avgJ m + 1) → VFType (M := M)) (t' : Fin (m+1+1) → VFType (M := M)) :
    Fin ((m+1) + (avgJ m + 1) + 1) → VFType (M := M) :=
  (permPointMap S (liftPerm (swapYX m))).toFun (appendPt (appendArity (m+1) (avgJ m)) w' t')

theorem swPt_castSucc {m : ℕ} (w' : Fin (avgJ m + 1) → VFType (M := M)) (t' : Fin (m+1+1) → VFType (M := M))
    (j : Fin (avgK m + 1)) :
    swPt (S := S) w' t' j.castSucc = appendPt (appendArity (m+1) (avgJ m)) w' t' (swapYX m j).castSucc := by
  show appendPt (appendArity (m+1) (avgJ m)) w' t' (liftPerm (swapYX m) j.castSucc) = _
  rw [liftPerm_castSucc']

theorem zOf_sw {m : ℕ} (w' : Fin (avgJ m + 1) → VFType (M := M)) (t' : Fin (m+1+1) → VFType (M := M)) :
    zOf ((swPt (S := S) w' t') ∘ idxW m) = fun i => w' (headBlock m m i) := by
  funext i
  have e := swPt_castSucc (S := S) w' t' ⟨i.val, by have := i.isLt; simp only [avgK, avgJ]; omega⟩
  rw [swapYX_apply_z] at e
  show swPt (S := S) w' t' (idxW m ⟨i.val, _⟩) = _
  refine (congrArg (swPt (S := S) w' t') (Fin.ext rfl)).trans (e.trans ?_)
  rw [appendPt_lt _ _ _ _ (by show i.val < avgJ m + 1; simp only [avgJ]; omega)]
  rfl

theorem yOf_sw {m : ℕ} (w' : Fin (avgJ m + 1) → VFType (M := M)) (t' : Fin (m+1+1) → VFType (M := M)) :
    yOf ((swPt (S := S) w' t') ∘ idxW m) = tInit t' := by
  funext i
  have e := swPt_castSucc (S := S) w' t' ⟨m + 1 + i.val, by have := i.isLt; simp only [avgK, avgJ]; omega⟩
  rw [swapYX_apply_y] at e
  show swPt (S := S) w' t' (idxW m ⟨m + 1 + i.val, _⟩) = _
  refine (congrArg (swPt (S := S) w' t') (Fin.ext rfl)).trans (e.trans ?_)
  rw [appendPt_ge _ _ _ _ (by show ¬ (2 * (m+1) + i.val < avgJ m + 1); simp only [avgJ]; omega)]
  show t' _ = t' i.castSucc
  congr 1; ext; simp [avgJ]; omega

theorem xOf_sw {m : ℕ} (w' : Fin (avgJ m + 1) → VFType (M := M)) (t' : Fin (m+1+1) → VFType (M := M)) :
    xOf ((swPt (S := S) w' t') ∘ idxW m) = fun i => w' (tailBlock m m i) := by
  funext i
  have e := swPt_castSucc (S := S) w' t' ⟨2 * (m + 1) + i.val, by have := i.isLt; simp only [avgK, avgJ]; omega⟩
  rw [swapYX_apply_x] at e
  show swPt (S := S) w' t' (idxW m ⟨2 * (m + 1) + i.val, _⟩) = _
  refine (congrArg (swPt (S := S) w' t') (Fin.ext rfl)).trans (e.trans ?_)
  rw [appendPt_lt _ _ _ _ (by show m + 1 + i.val < avgJ m + 1; simp only [avgJ]; omega)]
  congr 1; ext; simp [tailBlock]; omega

theorem yd_sw {m : ℕ} (w' : Fin (avgJ m + 1) → VFType (M := M)) (t' : Fin (m+1+1) → VFType (M := M)) :
    (selPointMap S (idxYD m)).toFun (swPt (S := S) w' t') = t' := by
  funext i
  show swPt (S := S) w' t' (idxYD m i) = t' i
  cases i using Fin.lastCases with
  | last =>
    simp only [idxYD, Fin.lastCases_last]
    show appendPt (appendArity (m+1) (avgJ m)) w' t' (liftPerm (swapYX m) (Fin.last _)) = _
    rw [liftPerm_last', appendPt_ge _ _ _ _ (by simp [avgJ])]
    congr 1; ext; simp [avgJ]
  | cast k =>
    simp only [idxYD, Fin.lastCases_castSucc]
    have e := swPt_castSucc (S := S) w' t' ⟨m + 1 + k.val, by have := k.isLt; simp only [avgK, avgJ]; omega⟩
    rw [swapYX_apply_y] at e
    refine (congrArg (swPt (S := S) w' t') (Fin.ext rfl)).trans (e.trans ?_)
    rw [appendPt_ge _ _ _ _ (by show ¬ (2 * (m+1) + k.val < avgJ m + 1); simp only [avgJ]; omega)]
    congr 1; ext; simp [avgJ]; omega

theorem vval_sub_comm (a b : VFType (M := M)) : vval (a - b) = vval (b - a) := by
  rw [← neg_sub, vval_neg]

/-- **The `𝔬`-partition symmetry**: `x ∈ A, y ∈ 𝔬(x, p(x))` iff `y ∈ A, x ∈ 𝔬(y, p(y))`, and then
`p(x) = p(y)`. -/
theorem avg_symm {m : ℕ} (D : AvgData S m) (x y z : Fin (m+1) → VFType (M := M)) :
    (x ∈ D.A.carrier ∧ (∀ i, (D.p x)⁻¹.val ≤ vval (z i)) ∧ (∀ i, (D.p x).val < vval (y i - x i))) ↔
      (y ∈ D.A.carrier ∧ (∀ i, (D.p y)⁻¹.val ≤ vval (z i)) ∧ (∀ i, (D.p y).val < vval (x i - y i))) := by
  constructor
  · rintro ⟨hx, hz, hy⟩
    have hyA := D.sub x hx y hy
    have hp := D.part x hx y hyA hy
    refine ⟨hyA, fun i => by rw [hp]; exact hz i, fun i => by rw [hp, vval_sub_comm]; exact hy i⟩
  · rintro ⟨hy, hz, hx⟩
    have hxA := D.sub y hy x hx
    have hp := D.part y hy x hxA hx
    refine ⟨hxA, fun i => by rw [hp]; exact hz i, fun i => by rw [hp, vval_sub_comm]; exact hx i⟩

/-- **The slice of `F̃₂` at `t' = (y, d)`**: `𝟙_A(y) f̃(y, d) · 𝟙_{𝔠(0,-p(y))}(z) 𝟙_{𝔬(y,p(y))}(x)`. -/
theorem fixTail_avgF2 {m : ℕ} (D : AvgData S m) (f : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    fixTail S (avgF2 D f) t =
      ((if tInit t ∈ D.A.carrier then (1 : (S.extendVF t).KRC) else 0) * f.value t) •
        ((closedPolyInd (S.extendVF t) (D.p (tInit t))⁻¹ ((tInit_le t).gamma (D.hp' _)) m).pull
            (selPointMap (S.extendVF t) (headBlock m m)) *
          (openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t)).pull
            (selPointMap (S.extendVF t) (tailBlock m m))) := by
  apply Fn.ext
  intro w
  have hSw : S.Le ((S.extendVF t).extendVF w) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF w)
  have P0 := appendPt_le hSw (appendArity (m+1) (avgJ m)) w t ((S.extendVF t).extendVF_contains w)
    (fun i => ((S.extendVF t).le_extendVF w).real (S.extendVF_contains t i))
  have hX : (S.extendVF (swPt (S := S) w t)).Le ((S.extendVF t).extendVF w) :=
    Le.trans' ((permPointMap S (liftPerm (swapYX m))).le _) P0
  have a1 : (S.extendVF ((selPointMap S (idxYD m)).toFun (swPt (S := S) w t))).Le ((S.extendVF t).extendVF w) := by
    rw [yd_sw]; exact (S.extendVF t).le_extendVF w
  have hL : (fixTail S (avgF2 D f) t).value w =
      (if (swPt (S := S) w t) ∘ idxW m ∈ D.W.carrier then 1 else 0) *
        krcExt ((S.extendVF t).le_extendVF w) (f.value t) := by
    refine (fixTail_value (avgF2 D f) t w P0).trans ?_
    refine (congrArg (krcExt P0) (Fn.value_pull _ _ _)).trans ?_
    refine (krcExt_comp _ _ _).trans ?_
    refine (avgF_value' D f _ hX a1).trans (congrArg (fun z => (if (swPt (S := S) w t) ∘ idxW m ∈ D.W.carrier then
      (1 : ((S.extendVF t).extendVF w).KRC) else 0) * z) ?_)
    exact krcExt_value_congr S f (yd_sw w t) a1 _
  have hmem := D.memW ((swPt (S := S) w t) ∘ idxW m)
  rw [zOf_sw, yOf_sw, xOf_sw, avg_symm] at hmem
  have hC : ((closedPolyInd (S.extendVF t) (D.p (tInit t))⁻¹ ((tInit_le t).gamma (D.hp' _)) m).pull
      (selPointMap (S.extendVF t) (headBlock m m))).value w =
      if ∀ i, (D.p (tInit t))⁻¹.val ≤ vval (w (headBlock m m i)) then 1 else 0 :=
    (Fn.value_pull _ _ w).trans ((congrArg _ (closedPolyInd_value _ _ m _)).trans (krcExt_ite_one _ _))
  have hO : ((openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t)).pull
      (selPointMap (S.extendVF t) (tailBlock m m))).value w =
      if ∀ i, (D.p (tInit t)).val < vval (w (tailBlock m m i) - tInit t i) then 1 else 0 :=
    (Fn.value_pull _ _ w).trans ((congrArg _ (openAround_value _ _ _ _ _)).trans (krcExt_ite_one _ _))
  have hR := (Fn.value_smul ((if tInit t ∈ D.A.carrier then (1 : (S.extendVF t).KRC) else 0) * f.value t) _ w).trans
    (congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) (krcExt_ite_one _ _) rfl))
      ((Fn.value_mul _ _ w).trans (congrArg₂ (· * ·) hC hO)))
  refine hL.trans (Eq.trans ?_ hR.symm)
  by_cases hA : tInit t ∈ D.A.carrier
  · by_cases hc : ∀ i, (D.p (tInit t))⁻¹.val ≤ vval (w (headBlock m m i))
    · by_cases hy : ∀ i, (D.p (tInit t)).val < vval (w (tailBlock m m i) - tInit t i)
      · have hW : (swPt (S := S) w t) ∘ idxW m ∈ D.W.carrier := hmem.mpr ⟨hA, hc, hy⟩
        have e0 : (if (swPt (S := S) w t) ∘ idxW m ∈ D.W.carrier then (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 1 :=
          if_pos hW
        have e1 : (if tInit t ∈ D.A.carrier then (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 1 := if_pos hA
        have e2 : (if ∀ i, (D.p (tInit t))⁻¹.val ≤ vval (w (headBlock m m i)) then
          (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 1 := if_pos hc
        have e3 : (if ∀ i, (D.p (tInit t)).val < vval (w (tailBlock m m i) - tInit t i) then
          (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 1 := if_pos hy
        simp only [e0, e1, e2, e3, one_mul, mul_one]
      · have hW : ¬ (swPt (S := S) w t) ∘ idxW m ∈ D.W.carrier := fun h => hy (hmem.mp h).2.2
        have e0 : (if (swPt (S := S) w t) ∘ idxW m ∈ D.W.carrier then (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 :=
          if_neg hW
        have e3 : (if ∀ i, (D.p (tInit t)).val < vval (w (tailBlock m m i) - tInit t i) then
          (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 := if_neg hy
        simp only [e0, e3, zero_mul, mul_zero]
    · have hW : ¬ (swPt (S := S) w t) ∘ idxW m ∈ D.W.carrier := fun h => hc (hmem.mp h).2.1
      have e0 : (if (swPt (S := S) w t) ∘ idxW m ∈ D.W.carrier then (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 :=
        if_neg hW
      have e2 : (if ∀ i, (D.p (tInit t))⁻¹.val ≤ vval (w (headBlock m m i)) then
        (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 := if_neg hc
      simp only [e0, e2, zero_mul, mul_zero]
  · have hW : ¬ (swPt (S := S) w t) ∘ idxW m ∈ D.W.carrier := fun h => hA (hmem.mp h).1
    have e0 : (if (swPt (S := S) w t) ∘ idxW m ∈ D.W.carrier then (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 :=
      if_neg hW
    have e1 : (if tInit t ∈ D.A.carrier then (1 : ((S.extendVF t).extendVF w).KRC) else 0) = 0 := if_neg hA
    simp only [e0, e1, zero_mul]

variable (S) in
/-- `𝟙_A(y) f̃(y, d)`: the restriction of `f` to `A`. -/
def restrA {m : ℕ} (A : VFSet S m) (f : S.Fn (m+1)) : S.Fn (m+1) := (indicator S A).pull (selInit S m) * f

/-- **Integrating `(z, x)` first gives `𝟙_A(y) f̃(y, d)`** (assuming `𝐨_γ 𝐜_{-γ} = 1`). -/
theorem headIntegralIter_avgF2 (hR : BallProductHyp M) {m : ℕ} (D : AvgData S m) (f : S.Fn (m+1)) :
    Fn.headIntegralIter (avgJ m + 1) (avgF2 D f) = restrA S D.A f := by
  apply Fn.ext
  intro t
  have h1 := headIntegralIter_value (avgJ m) (avgF2 D f) t
  have h2 := congrArg Fn.integral (fixTail_avgF2 D f t)
  have h3 := integral_prod_blocks (S := S.extendVF t) (P := m) (j := m)
    (closedPolyInd (S.extendVF t) (D.p (tInit t))⁻¹ ((tInit_le t).gamma (D.hp' _)) m)
    (openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t))
  have h4 := integral_closedPolyInd (S := S.extendVF t) (D.p (tInit t))⁻¹ ((tInit_le t).gamma (D.hp' _)) m
  have h5 := integral_openAround (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t)
  have h6 := hR (S.extendVF t) (D.p (tInit t)) ((tInit_le t).gamma (D.hp _)) ((tInit_le t).gamma (D.hp' _))
  have hvol : (S.extendVF t).cBall ((tInit_le t).gamma (D.hp' _)) ^ (m+1) *
      (S.extendVF t).oBall ((tInit_le t).gamma (D.hp _)) ^ (m+1) = 1 := by
    rw [← mul_pow, mul_comm, h6, one_pow]
  have hr : (restrA S D.A f).value t = (if tInit t ∈ D.A.carrier then 1 else 0) * f.value t :=
    (Fn.value_mul _ _ t).trans (congrArg (· * f.value t) (value_pull_ind _ _ t))
  refine h1.trans (h2.trans ((Fn.integral_smul _ _).trans (Eq.trans ?_ hr.symm)))
  refine (congrArg (fun z => ((if tInit t ∈ D.A.carrier then (1 : (S.extendVF t).KRC) else 0) * f.value t) * z)
    (h3.trans (congrArg₂ (· * ·) h4 h5))).trans ?_
  rw [hvol, mul_one]

theorem lastBound_mul_left {γ : Values.Gamma (M := M)} {k : ℕ} (g : S.Fn k) {f : S.Fn k} (hf : LastBound γ f) :
    LastBound γ (g * f) := fun x hx => by
  rw [Fn.value_mul, hf x hx, mul_zero]

theorem restrA_mem {m : ℕ} (A : VFSet S m) {f : S.Fn (m+1)} (hf : f ∈ intRepSubmodule S m) :
    restrA S A f ∈ intRepSubmodule S m := by
  obtain ⟨hinv, γ, hγ⟩ := hf
  exact ⟨LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) hinv, γ, lastBound_mul_left _ hγ⟩

theorem idxW_ignoreLast {m : ℕ} (x x' : Fin ((m+1) + (avgJ m + 1) + 1) → VFType (M := M))
    (hin : ∀ i : Fin ((m+1) + (avgJ m + 1)), x' i.castSucc = x i.castSucc) :
    (selPointMap S (idxW m)).toFun x' = (selPointMap S (idxW m)).toFun x := by
  funext j
  show x' (idxW m j) = x (idxW m j)
  have : idxW m j = Fin.castSucc ⟨j.val, by have := j.isLt; simp only [avgK, avgJ] at *; omega⟩ := Fin.ext rfl
  rw [this, hin]

theorem idxYD_shift {m : ℕ} (x x' : Fin ((m+1) + (avgJ m + 1) + 1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin ((m+1) + (avgJ m + 1)), x' i.castSucc = x i.castSucc)
    (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    (∀ i : Fin (m+1), (selPointMap S (idxYD m)).toFun x' i.castSucc = (selPointMap S (idxYD m)).toFun x i.castSucc) ∧
      (selPointMap S (idxYD m)).toFun x' (Fin.last (m+1)) = (selPointMap S (idxYD m)).toFun x (Fin.last (m+1)) - e := by
  refine ⟨fun i => ?_, ?_⟩
  · show x' (idxYD m i.castSucc) = x (idxYD m i.castSucc)
    simp only [idxYD, Fin.lastCases_castSucc]
    have : (⟨m + 1 + i.val, by have := i.isLt; simp only [avgK, avgJ] at *; omega⟩ : Fin ((m+1) + (avgJ m + 1) + 1)) =
        Fin.castSucc ⟨m + 1 + i.val, by have := i.isLt; simp only [avgK, avgJ] at *; omega⟩ := Fin.ext rfl
    rw [this, hin]
  · show x' (idxYD m (Fin.last (m+1))) = x (idxYD m (Fin.last (m+1))) - e
    simp only [idxYD, Fin.lastCases_last]
    exact hlast

theorem avgRep_mem {m : ℕ} (D : AvgData S m) {f : S.Fn (m+1)} (hf : f ∈ intRepSubmodule S m) :
    avgRep D f ∈ intRepSubmodule S m := by
  obtain ⟨hinv, γ, hγ⟩ := hf
  refine ⟨LastInv.headIntegralIter (avgJ m + 1)
    (LastInv.mul (LastInv.pull_ignoreLast _ idxW_ignoreLast _) (LastInv.pull_shift _ idxYD_shift hinv)), γ,
    LastBound.headIntegralIter (avgJ m + 1) ?_⟩
  intro Z hZ
  show ((indicator S D.W).pull (selPointMap S (idxW m)) * f.pull (selPointMap S (idxYD m))).value Z = 0
  rw [Fn.value_mul, Fn.value_pull (selPointMap S (idxYD m)) f Z]
  have h0 : f.value ((selPointMap S (idxYD m)).toFun Z) = 0 := by
    apply hγ
    show ¬ γ.val < vval (Z (idxYD m (Fin.last (m+1))))
    simp only [idxYD, Fin.lastCases_last]
    exact hZ
  rw [h0, map_zero, mul_zero]

/-- **Lemma 3.15 (averaging formula)**, conditional on `𝐨_γ 𝐜_{-γ} = 1`: `∫_A f = ∫_{x ∈ A} o_{p(x)}^{-n}
∫_{y ∈ 𝔬(x, p(x))} f(y)`, the right-hand side being represented by `avgRep` (`avgRep_value`). -/
theorem lemma_3_15 (hR : BallProductHyp M) {m : ℕ} (D : AvgData S m) (f : intRepSubmodule S m) :
    integralIfn (S := S) m (Submodule.Quotient.mk ⟨restrA S D.A f, restrA_mem D.A f.2⟩) =
      integralIfn (S := S) m (Submodule.Quotient.mk ⟨avgRep D f, avgRep_mem D f.2⟩) := by
  refine congrArg (kccMk S) (Subtype.ext ?_)
  show lebIter (m+1) (restrA S D.A f) = lebIter (m+1) (avgRep D f)
  calc lebIter (m+1) (restrA S D.A f)
      = lebIter (m+1) (Fn.headIntegralIter (avgJ m + 1) (avgF2 D (f : S.Fn (m+1)))) :=
        congrArg _ (headIntegralIter_avgF2 hR D f).symm
    _ = lebIter ((m+1) + (avgJ m + 1)) (avgF2 D (f : S.Fn (m+1))) := (lebIter_headIntegralIter _ _).symm
    _ = lebIter ((m+1) + (avgJ m + 1)) (avgF D (f : S.Fn (m+1))) := lebIter_pull_perm (swapYX m) _
    _ = lebIter (m+1) (avgRep D f) := lebIter_headIntegralIter _ _

/-- **What Section 2 gives of the hypothesis**: `𝐨_γ 𝐜_{-γ} = 1` when `γ = v(c)` for a unit `c` of `RV(S)`
(from `oBall_of_unit`, `cBall_of_unit`). For `γ ∈ Γ(S)` given only as a `Γ`-name this is not
available, so Lemma 3.15 keeps it as a hypothesis. -/
theorem ballProduct_of_unit (T : Setting M) (c : T.RVUnit) {γ : Values.Gamma (M := M)} (h1 : γ ∈ T.base.gamma)
    (h2 : γ⁻¹ ∈ T.base.gamma) (hc : γ.val = Values.vrv c.val) : T.oBall h1 * T.cBall h2 = 1 := by
  have hc' : (γ⁻¹).val = Values.vrv c.inv.val := by
    rw [Values.gamma_val_inv, hc]
    show (Values.vrv c.val)⁻¹ = Values.vrv (c.val⁻¹)
    have hm := RVOperations.vrv_mul c.val c.val⁻¹
    rw [mul_inv_cancel₀ c.ne_zero, RVOperations.vrv_one] at hm
    exact (eq_inv_of_mul_eq_one_right hm.symm).symm
  rw [T.oBall_of_unit c h1 hc, T.cBall_of_unit c.inv h2 hc']
  have hu : T.rv0 c * T.rv0 c.inv = 1 := by
    have h1' : (RVUnit.one T).val = c.val * c.inv.val := by
      change (1 : CanonicalRV.RVSort M) = c.val * c.val⁻¹
      rw [mul_inv_cancel₀ c.ne_zero]
    rw [T.rv0_mul c c.inv (RVUnit.one T) h1', T.rv0_one']
  calc T.rv0 c * T.qInv * (T.rv0 c.inv * T.q) = (T.rv0 c * T.rv0 c.inv) * (T.q * T.qInv) := by ring
    _ = 1 := by rw [hu, T.q_mul_qInv, one_mul]

end FourierSection3
