import FourierSection5.Regular

/-!
# Coherence of regular predistributions

`𝐨_{γ'}^{m+1} ∫_{𝔬(a,γ)} f = ∫_{x ∈ 𝔬(a, γ)} ∫_{𝔬(x, γ')} f` for `γ ≤ γ'` (the averaging formula,
Lemma 3.15, with `A = 𝔬(a, γ)` and the constant radius `γ'`). So `𝔡_f` is a predistribution
(`regular`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3 FourierSection4

namespace FourierSection5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {m : ℕ}

theorem restrA_restrA {T : Setting M} (A : VFSet T m) (F : T.Fn (m+1)) : restrA T A (restrA T A F) = restrA T A F := by
  apply Fn.ext
  intro w
  rw [restrA_value, restrA_value]
  by_cases hw : (selInit T m).toFun w ∈ A.carrier
  · have e : (if (selInit T m).toFun w ∈ A.carrier then (1 : (T.extendVF w).KRC) else 0) = 1 := if_pos hw
    simp only [e, one_mul]
  · have e : (if (selInit T m).toFun w ∈ A.carrier then (1 : (T.extendVF w).KRC) else 0) = 0 := if_neg hw
    simp only [e, zero_mul]

/-- The ball `𝔬(a, γ)` contains `𝔬(x, γ')` for `x ∈ 𝔬(a, γ)` and `γ ≤ γ'`. -/
theorem ballT_sub (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    {γ γ' : Values.Gamma (M := M)} (hγ : γ ∈ T.base.gamma) (hle : γ ≤ γ') :
    ∀ x ∈ (ballT T a ha γ hγ).carrier, ∀ y, (∀ i, γ'.val < vval (y i - x i)) → y ∈ (ballT T a ha γ hγ).carrier := by
  intro x hx y hy i
  have e : y i - a i = (y i - x i) + (x i - a i) := by ring
  rw [e]
  exact lt_vval_add (lt_of_le_of_lt (show γ.val ≤ γ'.val from hle) (hy i)) (hx i)

variable {U : Setting M}

/-- **The key identity**: `𝐨_{γ'}^{m+1} R = 𝟙_A · 𝔡_{f,γ'}` for the averaging representative `R` of
`A = 𝔬(a, γ)` and the constant radius `γ'`, applied to `𝟙_A f`. -/
theorem smul_avgRep_eq {T : Setting M} (hUT : U.Le T) (γ' : Values.Gamma (M := M)) (hγ'U : γ' ∈ U.base.gamma)
    (hγ'T : γ' ∈ T.base.gamma)
    (g : U.Fn (m+1)) (A : VFSet T m) (hsub : ∀ x ∈ A.carrier, ∀ y, (∀ i, γ'.val < vval (y i - x i)) → y ∈ A.carrier) :
    @Eq (T.Fn (m+1)) (HSMul.hSMul (T.oBall hγ'T ^ (m+1) : T.KRC)
        (avgRep (avgConst T A γ' hγ'T hsub) (restrA T A (baseChangeFn hUT g)) : T.Fn (m+1)))
      (restrA T A (baseChangeFn hUT (regRep U γ' hγ'U g))) := by
  apply Fn.ext
  intro t
  let D := avgConst T A γ' hγ'T hsub
  have hav := avgRep_value ballProductHyp D (restrA T A (baseChangeFn hUT g)) t
  have hpow : T.toPoint t (T.oBall hγ'T ^ (m+1)) =
      (T.extendVF t).oBall ((tInit_le t).gamma (D.hp (tInit t))) ^ (m+1) := by
    rw [map_pow]
    exact congrArg (· ^ (m+1)) (krcExt_oBall _ hγ'T)
  have L : ((T.oBall hγ'T ^ (m+1) : T.KRC) • avgRep D (restrA T A (baseChangeFn hUT g))).value t =
      (if tInit t ∈ A.carrier then 1 else 0) *
        (openAround γ' ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t) *
          fSlice (restrA T A (baseChangeFn hUT g)) t).integral :=
    (Fn.value_smul _ _ t).trans ((congrArg (· * _) hpow).trans hav)
  have hUt : (U.extendVF t).Le (T.extendVF t) := extendVF_mono hUT t
  have R : (restrA T A (baseChangeFn hUT (regRep U γ' hγ'U g))).value t =
      (if (selInit T m).toFun t ∈ A.carrier then 1 else 0) * (baseChangeFn hUt (fixTail U (regK U γ' hγ'U g) t)).integral :=
    (restrA_value _ _ t).trans (congrArg (_ * ·) ((value_baseChangeFn hUT _ t).trans
      ((congrArg _ (headIntegralIter_value m _ t)).trans (integral_baseChangeFn hUt _).symm)))
  refine L.trans (Eq.trans ?_ R.symm)
  have hsel : (selInit T m).toFun t = tInit t := rfl
  rw [hsel]
  by_cases hx : tInit t ∈ A.carrier
  · have e : (if tInit t ∈ A.carrier then (1 : (T.extendVF t).KRC) else 0) = 1 := if_pos hx
    simp only [e, one_mul]
    congr 1
    apply Fn.ext
    intro y
    -- the left side at `y`
    have Pa : (T.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y (t (Fin.last (m+1))))).Le
        ((T.extendVF t).extendVF y) :=
      snoc_le (FourierSection3.Le.trans' (T.le_extendVF t) ((T.extendVF t).le_extendVF y)) y _
        ((T.extendVF t).extendVF_contains y) (((T.extendVF t).le_extendVF y).real (T.extendVF_contains t _))
    have hfs := fSlice_value (restrA T A (baseChangeFn hUT g)) t y (FourierSection3.Le.refl' _) Pa
    rw [krcExt_refl] at hfs
    have Lv : (openAround γ' ((tInit_le t).gamma (D.hp _)) (tInit t) (tInit_mem t) *
          fSlice (restrA T A (baseChangeFn hUT g)) t).value y =
        (if ∀ i, γ'.val < vval (y i - tInit t i) then 1 else 0) *
          krcExt Pa ((if (selInit T m).toFun (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y (t (Fin.last (m+1))))
              ∈ A.carrier then 1 else 0) *
            krcExt (extendVF_mono hUT _) (g.value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y (t (Fin.last (m+1)))))) :=
      (Fn.value_mul _ _ y).trans (congrArg₂ (· * ·) (openAround_value _ _ _ _ y)
        (hfs.trans (congrArg _ ((restrA_value _ _ _).trans (congrArg (_ * ·) (value_baseChangeFn hUT g _))))))
    -- the right side at `y`
    have Q1 : (U.extendVF (appendPt (appendArity (m+1) m) y t)).Le ((U.extendVF t).extendVF y) :=
      appendPt_le (FourierSection3.Le.trans' (U.le_extendVF t) ((U.extendVF t).le_extendVF y)) _ y t
        ((U.extendVF t).extendVF_contains y) (fun i => ((U.extendVF t).le_extendVF y).real (U.extendVF_contains t i))
    have Rv : (baseChangeFn hUt (fixTail U (regK U γ' hγ'U g) t)).value y =
        krcExt (FourierSection3.Le.trans' Q1 (extendVF_mono hUt y))
          ((if InPoly γ' ((diffPM U m).toFun (appendPt (appendArity (m+1) m) y t)) then 1 else 0) *
            krcExt ((selYD U m).le _) (g.value ((selYD U m).toFun (appendPt (appendArity (m+1) m) y t)))) :=
      (value_baseChangeFn _ _ y).trans ((congrArg _ (fixTail_value _ t y Q1)).trans
        ((krcExt_comp _ _ _).trans (congrArg _ (regK_value γ' hγ'U g _))))
    refine Lv.trans (Eq.trans ?_ Rv.symm)
    have hdiff : ∀ i, (diffPM U m).toFun (appendPt (appendArity (m+1) m) y t) i - 0 = y i - tInit t i := fun i => by
      rw [sub_zero, diffPM_apply]
      unfold appendPt
      have h1 : i.val < m+1 := i.isLt
      have h2 : ¬ (m + 1 + i.val < m+1) := by omega
      rw [dif_pos h1, dif_neg h2]
      have e : (⟨m + 1 + i.val - (m+1), by omega⟩ : Fin (m+1+1)) = i.castSucc := Fin.ext (by simp)
      rw [e]
      rfl
    have hselYD : (selYD U m).toFun (appendPt (appendArity (m+1) m) y t) =
        @Fin.snoc (m+1) (fun _ => VFType (M := M)) y (t (Fin.last (m+1))) := by
      funext k
      cases k using Fin.lastCases with
      | last =>
        rw [selYD_last, Fin.snoc_last]
        unfold appendPt
        have h1 : ¬ ((Fin.last ((m+1) + (m+1))).val < m+1) := by rw [Fin.val_last]; omega
        rw [dif_neg h1]
        congr 1
        exact Fin.ext (by simp)
      | cast i =>
        rw [selYD_castSucc, Fin.snoc_castSucc]
        unfold appendPt
        have h1 : (⟨i.val, by omega⟩ : Fin ((m+1) + (m+1) + 1)).val < m+1 := i.isLt
        rw [dif_pos h1]
    by_cases hy : ∀ i, γ'.val < vval (y i - tInit t i)
    · have c2 : (selInit T m).toFun (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y (t (Fin.last (m+1)))) ∈ A.carrier := by
        rw [selInit_snoc]; exact hsub _ hx y hy
      have c3 : InPoly γ' ((diffPM U m).toFun (appendPt (appendArity (m+1) m) y t)) := fun i => by
        rw [hdiff]; exact hy i
      have e1 : (if ∀ i, γ'.val < vval (y i - tInit t i) then (1 : ((T.extendVF t).extendVF y).KRC) else 0) = 1 :=
        if_pos hy
      have e2 : (if (selInit T m).toFun (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y (t (Fin.last (m+1)))) ∈ A.carrier
          then (1 : (T.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y (t (Fin.last (m+1))))).KRC) else 0) = 1 :=
        if_pos c2
      have e3 : (if InPoly γ' ((diffPM U m).toFun (appendPt (appendArity (m+1) m) y t)) then
          (1 : (U.extendVF (appendPt (appendArity (m+1) m) y t)).KRC) else 0) = 1 := if_pos c3
      simp only [e1, e2, e3, one_mul]
      exact (krcExt_comp _ _ _).trans ((krcExt_value_congr U g hselYD.symm _ _).trans (krcExt_comp _ _ _).symm)
    · have c3 : ¬ InPoly γ' ((diffPM U m).toFun (appendPt (appendArity (m+1) m) y t)) := fun hc =>
        hy fun i => by have := hc i; rwa [hdiff] at this
      have e1 : (if ∀ i, γ'.val < vval (y i - tInit t i) then (1 : ((T.extendVF t).extendVF y).KRC) else 0) = 0 :=
        if_neg hy
      have e3 : (if InPoly γ' ((diffPM U m).toFun (appendPt (appendArity (m+1) m) y t)) then
          (1 : (U.extendVF (appendPt (appendArity (m+1) m) y t)).KRC) else 0) = 0 := if_neg c3
      simp only [e1, e3, zero_mul, map_zero]
  · have e : (if tInit t ∈ A.carrier then (1 : (T.extendVF t).KRC) else 0) = 0 := if_neg hx
    simp only [e, zero_mul]

variable {S : Setting M}

/-- **Coherence of `𝔡_f`.** -/
theorem regData_coh (f : S.Fn (m+1)) (hf : AlmostIntRep S f) {T : Setting M} (h : S.Le T)
    (γ γ' : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (hγ' : γ' ∈ T.base.gamma) (hle : γ ≤ γ')
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) :
    T.oBall hγ' ^ (m+1) • (regData f hf).val h γ hγ a ha = (regData f hf).ballInt h γ' hγ' a ha γ hγ := by
  have hsub := ballT_sub T a ha hγ hle
  have hUT := extG_le h hγ'
  have hg := (hf.baseChange (le_extG S γ')).baseChange hUT
  have p1 := restrA_ballT_mem hg a ha γ hγ
  have key := smul_avgRep_eq hUT γ' (extG_contains S γ') hγ' (baseChangeFn (le_extG S γ') f)
    (ballT T a ha γ hγ) hsub
  have e0 : (regData f hf).val h γ hγ a ha =
      integralIfn (S := T) m (Submodule.Quotient.mk ⟨restrA T (ballT T a ha γ hγ)
        (baseChangeFn hUT (baseChangeFn (le_extG S γ') f)), p1⟩) :=
    (regData_val f hf h γ hγ a ha).trans (congrArg (fun F : intRepSubmodule T m =>
      integralIfn (S := T) m (Submodule.Quotient.mk F)) (Subtype.ext (congrArg (restrA T _)
        (baseChangeFn_comp _ _ f).symm)))
  have e1 : integralIfn (S := T) m (Submodule.Quotient.mk ⟨restrA T (ballT T a ha γ hγ)
        (baseChangeFn hUT (baseChangeFn (le_extG S γ') f)), p1⟩) =
      integralIfn (S := T) m (Submodule.Quotient.mk ⟨avgRep (avgConst T (ballT T a ha γ hγ) γ' hγ' hsub)
        (restrA T (ballT T a ha γ hγ) (baseChangeFn hUT (baseChangeFn (le_extG S γ') f))),
        avgRep_mem _ p1⟩) :=
    Eq.trans (congrArg (fun F : intRepSubmodule T m => integralIfn (S := T) m (Submodule.Quotient.mk F))
      (Subtype.ext (restrA_restrA _ _).symm)) (lemma_3_15' (avgConst T (ballT T a ha γ hγ) γ' hγ' hsub) ⟨_, p1⟩)
  rw [e0, e1, ← map_smul, ← Submodule.Quotient.mk_smul]
  exact congrArg (fun F : intRepSubmodule T m => integralIfn (S := T) m (Submodule.Quotient.mk F))
    (Subtype.ext key)

/-- **Definition 5.1: the regular predistribution `𝔡_f`**, `𝔡_f(a, γ) = ∫_{𝔬(a, γ)} f`, for an almost
integrable `f`. -/
def regular (f : S.Fn (m+1)) (hf : AlmostIntRep S f) : Predist S m where
  toPreData := regData f hf
  inv h γ hγ a a' ha ha' hclose := (regData_val f hf h γ hγ a ha).trans
    ((intBall_congr_center _ a a' ha ha' γ hγ hclose).trans (regData_val f hf h γ hγ a' ha').symm)
  coh h γ γ' hγ hγ' hle a ha := regData_coh f hf h γ γ' hγ hγ' hle a ha

theorem regular_val (f : S.Fn (m+1)) (hf : AlmostIntRep S f) {T : Setting M} (h : S.Le T)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) :
    (regular f hf).val h γ hγ a ha = intBall T (hf.baseChange h) a ha γ hγ :=
  regData_val f hf h γ hγ a ha

end FourierSection5
