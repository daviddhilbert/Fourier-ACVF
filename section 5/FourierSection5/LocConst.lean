import FourierSection5.Product

/-!
# Integrals of functions constant on a ball; `h` is determined by `𝔡_h`

* `integral_indRep_ball`: `∫ 𝟙_{𝔬(a, γ)} = 𝐨_γ^{m+1}` in `KCC`.
* `intBall_of_pairConst`: if `g` is constant on `𝔬(a, γ)`, then `∫_{𝔬(a,γ)} g = 𝐨_γ^{m+1} g(a)`.
* `regular_val_of_pairConst`: **for `h` constant on `𝔬(a, γ)`, `𝔡_h(a, γ) = 𝐨_γ^{m+1} h(a)`**, so a locally constant `h`
  is determined by `𝔡_h` (Definition 5.15: `h(a) = 𝐨_γ^{-n} 𝔡_h(a, γ)` for `γ ≥ ι_h(a)`).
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

theorem indicator_ballT_eq (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    indicator T (ballT T a ha γ hγ) = openAround γ hγ a ha := by
  apply Fn.ext
  intro y
  rw [openAround_value]
  by_cases hy : ∀ i, γ.val < vval (y i - a i)
  · rw [value_indicator_mem T (ballT T a ha γ hγ) y hy, if_pos hy]
  · rw [value_indicator_not_mem T (ballT T a ha γ hγ) y hy, if_neg hy]

theorem integral_indicator_ballT (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    (indicator T (ballT T a ha γ hγ)).integral = T.oBall hγ ^ (m+1) := by
  rw [indicator_ballT_eq, integral_openAround]

theorem indRep_eq_prod (T : Setting M) (A : VFSet T m) :
    indRep T A = (indicator T A).pull (projInit T m) * (indicator T (mmVF T)).pull (projLast T m) := by
  unfold indRep restrA
  congr 1

/-- **`∫ 𝟙_{𝔬(a, γ)} = 𝐨_γ^{m+1}`** in `KCC`. -/
theorem integral_indRep_ball (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    integralIfn (S := T) m (Submodule.Quotient.mk ⟨indRep T (ballT T a ha γ hγ), indRep_mem T _⟩) =
      T.oBall hγ ^ (m+1) • (1 : KCC T) := by
  rw [integralIfn_mk, kcc_one_def, ← map_smul]
  congr 1
  apply Subtype.ext
  show lebIter (m+1) (indRep T (ballT T a ha γ hγ)) = T.oBall hγ ^ (m+1) • indicator T (mmVF T)
  rw [indRep_eq_prod, lebIter_prod, integral_indicator_ballT]

set_option maxHeartbeats 1000000 in
/-- **`∫_{𝔬(a, γ)} g = 𝐨_γ^{m+1} g(a)`** when `g` is constant on `𝔬(a, γ)`. -/
theorem intBall_of_pairConst {T : Setting M} {G : T.Fn (m+1)} (hG : AlmostIntRep T G)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (hP : PairConst T G (Disc a γ (vfUniv m))) :
    intBall T hG a ha γ hγ = T.oBall hγ ^ (m+1) • valK T hG a ha := by
  have hc : valueAt T a ha G ∈ fnbOmega T := valueAt_mem_of_almost hG a ha
  have hI := indRep_mem T (ballT T a ha γ hγ)
  have hR : T.oBall hγ ^ (m+1) • valK T hG a ha = integralIfn (S := T) m (Submodule.Quotient.mk
      ⟨actRep T (valueAt T a ha G) (indRep T (ballT T a ha γ hγ)), actRep_mem hc hI⟩) := by
    rw [← smul_one_mul, ← integral_indRep_ball T a ha γ hγ, mul_comm]
    exact (integralIfn_actKCC (valK T hG a ha) (Submodule.Quotient.mk ⟨_, hI⟩)).symm
  rw [hR]
  unfold intBall
  apply integralIfn_congr
  rw [← mulRep_const_eq_actRep]
  have hL := hG.restrA (ballT T a ha γ hγ)
  have hRr := almostIntRep_mulRep (almostIntRep_pullLast (m := m) hc) (almostIntRep_of_mem hI)
  refine lastInv_sub_of_valK hL hRr (fun x => ?_)
  have hV := T.le_extendVF x
  have hxV := T.extendVF_contains x
  have haV : ∀ i, (a i).val ∈ (T.extendVF x).base.real := fun i => hV.real (ha i)
  have hGV := hG.baseChange hV
  have hc' : baseChangeFn hV (valueAt T a ha G) ∈ fnbOmega (T.extendVF x) := by
    rw [← valueAt_baseChange hV G a ha]; exact valueAt_mem_of_almost hGV a haV
  have hIV := almostIntRep_of_mem (indRep_mem (T.extendVF x) (ballT (T.extendVF x) a haV γ (hV.gamma hγ)))
  have e1 := baseChangeFn_restrA_ballT hV a ha γ hγ G
  have e2 : baseChangeFn hV (FourierSection4.mulRep T ((valueAt T a ha G).pull (projLast T m))
      (indRep T (ballT T a ha γ hγ))) = FourierSection4.mulRep (T.extendVF x)
        ((baseChangeFn hV (valueAt T a ha G)).pull (projLast (T.extendVF x) m))
        (indRep (T.extendVF x) (ballT (T.extendVF x) a haV γ (hV.gamma hγ))) :=
    (baseChangeFn_mulRep hV _ _).trans (congrArg₂ _ (baseChangeFn_pull hV _ _ _ (fun _ => rfl)).symm
      (baseChangeFn_indRep_ball hV a ha γ hγ))
  rw [valK_congr e1 _ (hGV.restrA _), valK_congr e2 _ (almostIntRep_mulRep (almostIntRep_pullLast (m := m) hc') hIV),
    valK_mulRep (almostIntRep_pullLast (m := m) hc') hIV]
  by_cases hxB : x ∈ (ballT (T.extendVF x) a haV γ (hV.gamma hγ)).carrier
  · rw [valK_restrA_mem hGV _ x hxV hxB, valK_indRep _ _ x hxV hxB, mul_one]
    have hPV := PairConst.baseChange hV hP
    have hxD : x ∈ Disc a γ (vfUniv m) := ⟨fun i => hxB i, vfValues_mem_vfUniv x⟩
    refine (valK_eq_of_pairConst hGV hPV x a hxV haV hxD (disc_self_mem a γ)).trans ?_
    exact congrArg (kccMk _) (Subtype.ext ((valueAt_baseChange hV G a ha).trans (valueAt_pullLast _ x hxV).symm))
  · rw [valK_restrA_not_mem hGV _ x hxV hxB, valK_indRep_not_mem _ _ x hxV hxB, mul_zero]

/-- **`𝔡_h(a, γ) = 𝐨_γ^{m+1} h(a)`** when `h` is constant on `𝔬(a, γ)` (Definition 5.15: a locally constant `h`
is determined by the regular predistribution `𝔡_h`). -/
theorem regular_val_of_pairConst {S : Setting M} (f : S.Fn (m+1)) (hf : AlmostIntRep S f) {T : Setting M}
    (h : S.Le T) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) (hP : PairConst T (baseChangeFn h f) (Disc a γ (vfUniv m))) :
    (regular f hf).val h γ hγ a ha = T.oBall hγ ^ (m+1) • valK T (hf.baseChange h) a ha :=
  (regular_val f hf h γ hγ a ha).trans (intBall_of_pairConst _ a ha γ hγ hP)

end FourierSection5
