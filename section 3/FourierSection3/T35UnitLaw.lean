import FourierSection3.T35ConvLaws

/-!
# Theorem 3.5: `𝟙_{𝔐×𝔐}` is the unit of `fn(K × Ω)`

For `p` invariant under `𝔐` in both coordinates, `𝟙_{𝔐×𝔐} ⋆ p = p` (`oneK_starFn`): over
`S⟨t⟩` the slice `w ↦ 𝟙_𝔐(w₀) 𝟙_𝔐(w₁) p(t - w)` is `p(t) 𝟙_{𝔐²}` (invariance in the last and
then in the first coordinate, `fnKO_shift2`), of integral `p(t) 𝐨₁² = p(t) 𝐪⁻²`. So `fn(K)[Ω]`,
with the normalized convolution `⋆`, is a commutative ring with unit `𝟙_{𝔐×𝔐}` before the
quotient (`starK_comm`, `starK_assoc`, `oneK_starK`, `starK_oneK`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-- **Invariance under `𝔐²`**: `p(t) = p(t - w)` for `w ∈ 𝔐²`, in any `U` containing `t` and `w`. -/
theorem fnKO_shift2 {p : S.Fn 1} (hp1 : FirstInv S MMset p) (hp2 : LastInv S MMset p)
    (t w y : Fin (1+1) → VFType (M := M)) (hw0 : w 0 ∈ MMset) (hw1 : w 1 ∈ MMset)
    (hy0 : y 0 = t 0 - w 0) (hy1 : y 1 = t 1 - w 1)
    {U : Setting M} (hSU : S.Le U) (ht : ∀ i, (t i).val ∈ U.base.real) (hw : ∀ i, (w i).val ∈ U.base.real)
    (h : (S.extendVF t).Le U) (h' : (S.extendVF y).Le U) :
    krcExt h (p.value t) = krcExt h' (p.value y) := by
  let x' : Fin (1+1) → VFType (M := M) := ![t 0, t 1 - w 1]
  have hx'U : ∀ i, (x' i).val ∈ U.base.real := fun i => by
    fin_cases i
    · exact ht 0
    · exact sub_mem_base _ (ht 1) (hw 1)
  have a1 : (S.extendVF t).Le (S.extendVF (Fin.snoc t (w 1))) := S.le_extendVF_of_mem _ _ (snoc_left_mem t _)
  have a2 : (S.extendVF x').Le (S.extendVF (Fin.snoc t (w 1))) := S.le_extendVF_of_mem _ _ (fun i => by
    fin_cases i
    · exact snoc_left_mem t (w 1) 0
    · exact sub_mem_base _ (snoc_left_mem t (w 1) 1) (snoc_right_mem t (w 1)))
  have A := hp2 t x' (w 1) hw1 (fun i => by fin_cases i; rfl) rfl a1 a2
  have aU : (S.extendVF (Fin.snoc t (w 1))).Le U := le_extendVF_of_le hSU _ (snoc_mem t (w 1) ht (hw 1))
  have b1 : (S.extendVF x').Le (S.extendVF (Fin.snoc x' (w 0))) := S.le_extendVF_of_mem _ _ (snoc_left_mem x' _)
  have b2 : (S.extendVF y).Le (S.extendVF (Fin.snoc x' (w 0))) := S.le_extendVF_of_mem _ _ (fun i => by
    fin_cases i
    · show (y 0).val ∈ _
      rw [hy0]; exact sub_mem_base _ (snoc_left_mem x' (w 0) 0) (snoc_right_mem x' (w 0))
    · show (y 1).val ∈ _
      rw [hy1]; exact snoc_left_mem x' (w 0) 1)
  have B := hp1 x' y (w 0) hw0 (by rw [hy1]; rfl) (by rw [hy0]; rfl) b1 b2
  have bU : (S.extendVF (Fin.snoc x' (w 0))).Le U := le_extendVF_of_le hSU _ (snoc_mem x' (w 0) hx'U (hw 0))
  calc krcExt h (p.value t) = krcExt aU (krcExt a1 (p.value t)) := (krcExt_comp a1 aU _).symm
    _ = krcExt aU (krcExt a2 (p.value x')) := congrArg _ A
    _ = krcExt bU (krcExt b1 (p.value x')) := (krcExt_comp a2 aU _).trans (krcExt_comp b1 bU _).symm
    _ = krcExt bU (krcExt b2 (p.value y)) := congrArg _ B
    _ = krcExt h' (p.value y) := krcExt_comp b2 bU _

/-- **The slice of `𝟙_{𝔐×𝔐} * p` at `t`** is `p(t) 𝟙_{𝔐²}` over `S⟨t⟩`. -/
theorem fixTail_conv_one {p : S.Fn 1} (hp1 : FirstInv S MMset p) (hp2 : LastInv S MMset p)
    (t : Fin (1+1) → VFType (M := M)) :
    fixTail S (P := 1) (j := 1) (Fn.convIntegrand (oneKFn S) p) t =
      p.value t • openPolyInd (S.extendVF t) 1 (S.extendVF t).gamma_one_mem 1 := by
  apply Fn.ext
  intro w
  let S' := S.extendVF t
  let z := appendPt (appendArity 1 1) w t
  have hSt : S.Le (S'.extendVF w) := Le.trans' (S.le_extendVF t) (S'.le_extendVF w)
  have htU : ∀ i, (t i).val ∈ (S'.extendVF w).base.real :=
    fun i => (S'.le_extendVF w).real (S.extendVF_contains t i)
  have hwU : ∀ i, (w i).val ∈ (S'.extendVF w).base.real := S'.extendVF_contains w
  have P1 := appendPt_le hSt (appendArity 1 1) w t hwU htU
  have L1 := fixTail_value (P := 1) (j := 1) (Fn.convIntegrand (oneKFn S) p) t w P1
  have L2 := Fn.value_convIntegrand (oneKFn S) p z
  have e0 : (S.projFirst 1).toFun z 0 = w 0 := rfl
  have e1 : (S.projFirst 1).toFun z 1 = w 1 := rfl
  have F1 : krcExt P1 (krcExt ((S.projFirst 1).le z) ((oneKFn S).value ((S.projFirst 1).toFun z))) =
      (if w 0 ∈ MMset then 1 else 0) * (if w 1 ∈ MMset then 1 else 0) :=
    (krcExt_comp _ _ _).trans ((krcExt_oneKFn _ _).trans (by rw [e0, e1]))
  have R1 : (p.value t • openPolyInd S' 1 S'.gamma_one_mem 1).value w =
      krcExt (S'.le_extendVF w) (p.value t) * (if ∀ i, (1 : Values.Gamma (M := M)).val < vval (w i) then 1 else 0) :=
    (Fn.value_smul _ _ w).trans (congrArg _ (openPolyInd_value 1 S'.gamma_one_mem 1 w))
  refine L1.trans ((congrArg (krcExt P1) L2).trans ((map_mul _ _ _).trans (Eq.trans ?_ R1.symm)))
  rw [F1]
  by_cases hw : w 0 ∈ MMset ∧ w 1 ∈ MMset
  · have hall : ∀ i, (1 : Values.Gamma (M := M)).val < vval (w i) := fun i => by
      fin_cases i
      · exact hw.1
      · exact hw.2
    simp only [if_pos hw.1, if_pos hw.2, if_pos hall, one_mul, mul_one]
    refine (krcExt_comp _ _ _).trans ?_
    exact (fnKO_shift2 hp1 hp2 t w _ hw.1 hw.2 rfl rfl hSt htU hwU _ _).symm
  · have hn : ¬ ∀ i, (1 : Values.Gamma (M := M)).val < vval (w i) := fun h => hw ⟨h 0, h 1⟩
    simp only [if_neg hn, mul_zero]
    by_cases h0 : w 0 ∈ MMset
    · have h1 : w 1 ∉ MMset := fun h1 => hw ⟨h0, h1⟩
      simp only [if_neg h1, mul_zero, zero_mul]
    · simp only [if_neg h0, zero_mul]

theorem oBall_one_eq (T : Setting M) : T.oBall T.gamma_one_mem = T.qInv :=
  (integral_ball T 1 T.gamma_one_mem).symm.trans (integral_mm (S := T))

/-- **`𝟙_{𝔐×𝔐} ⋆ p = p`** for `p` invariant under `𝔐` in both coordinates. -/
theorem oneK_starFn {p : S.Fn 1} (hp1 : FirstInv S MMset p) (hp2 : LastInv S MMset p) :
    starFn S (oneKFn S) p = p := by
  apply Fn.ext
  intro t
  let S' := S.extendVF t
  have hc : (Fn.conv (oneKFn S) p).value t = p.value t * (S'.qInv * S'.qInv) := by
    calc (Fn.conv (oneKFn S) p).value t
        = (fixTail S (P := 1) (j := 1) (Fn.convIntegrand (oneKFn S) p) t).integral := conv_value_fixTail _ _ t
      _ = (p.value t • openPolyInd S' 1 S'.gamma_one_mem 1).integral := congrArg _ (fixTail_conv_one hp1 hp2 t)
      _ = p.value t * S'.oBall S'.gamma_one_mem ^ (1+1) :=
          (Fn.integral_smul _ _).trans (congrArg _ (integral_openPolyInd 1 S'.gamma_one_mem 1))
      _ = p.value t * (S'.qInv * S'.qInv) := by rw [oBall_one_eq, pow_two]
  have hq : S.toPoint t (S.q * S.q) = S'.q * S'.q := (map_mul _ _ _).trans (congrArg₂ (· * ·) (krcExt_q _) (krcExt_q _))
  calc (starFn S (oneKFn S) p).value t = S.toPoint t (S.q * S.q) * (Fn.conv (oneKFn S) p).value t :=
        Fn.value_smul _ _ t
    _ = S'.q * S'.q * (p.value t * (S'.qInv * S'.qInv)) := congrArg₂ (· * ·) hq hc
    _ = p.value t := by
        rw [mul_comm (p.value t), ← mul_assoc, mul_mul_mul_comm, S'.q_mul_qInv, one_mul, one_mul]

variable (S) in
/-- **`𝟙_{𝔐×𝔐}` is a left unit of `⋆` on `fn(K)[Ω]`.** -/
theorem oneK_starK (p : fnKOfin S) : starK S (oneK S) p = p :=
  Subtype.ext (oneK_starFn p.2.1.2.1 p.2.1.2.2)

variable (S) in
/-- **`𝟙_{𝔐×𝔐}` is a right unit of `⋆` on `fn(K)[Ω]`.** -/
theorem starK_oneK (p : fnKOfin S) : starK S p (oneK S) = p :=
  (starK_comm p (oneK S)).trans (oneK_starK S p)

end FourierSection3
