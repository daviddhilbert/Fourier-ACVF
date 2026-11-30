import FourierSection3.BallVolumes

/-!
# The unit of the normalized convolution

`𝟙_𝔐 ⋆ g = 𝐪 (𝟙_𝔐 * g) = g` for every `𝔐`-invariant `g` (`one_mulOmegaFn`): over `S⟨a⟩` the
integrand `x ↦ 𝟙_𝔐(x) g(a - x)` is `g(a) 𝟙_𝔐` (invariance of `g`), and `vol(𝔐) = 𝐪⁻¹`
(`integral_mm`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

theorem indicator_mm_value (y : Fin 1 → VFType (M := M)) :
    (indicator S (mmVF S)).value y = if y 0 ∈ MMset then 1 else 0 := by
  by_cases h : y 0 ∈ MMset
  · rw [if_pos h, value_indicator_mem S _ y ((mem_mmVF S y).mpr h)]
  · rw [if_neg h, value_indicator_not_mem S _ y (fun h' => h ((mem_mmVF S y).mp h'))]

theorem krcExt_indicator_value {T : Setting M} {n : ℕ} (D : VFSet S n) (y : Fin (n+1) → VFType (M := M))
    (h : (S.extendVF y).Le T) :
    krcExt h ((indicator S D).value y) = if y ∈ D.carrier then 1 else 0 := by
  split_ifs with hy
  · rw [value_indicator_mem S D _ hy, map_one]
  · rw [value_indicator_not_mem S D _ hy, map_zero]

theorem fibre_conv_one (g : S.Fn 0) (hg : IsInvariant S MMset g) (a : Fin 1 → VFType (M := M)) :
    (Fn.convIntegrand (indicator S (mmVF S)) g).fibre a =
      g.value a • baseChangeFn (S.le_extendVF a) (indicator S (mmVF S)) := by
  apply Fn.ext
  intro y
  have hSy : S.Le ((S.extendVF a).extendVF y) := Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF y)
  have Q1 : (S.extendVF y).Le ((S.extendVF a).extendVF y) :=
    le_extendVF_of_le hSy y ((S.extendVF a).extendVF_contains y)
  have hay : (a 0).val ∈ ((S.extendVF a).extendVF y).base.real :=
    ((S.extendVF a).le_extendVF y).real (S.extendVF_contains a 0)
  have hyy : (y 0).val ∈ ((S.extendVF a).extendVF y).base.real := (S.extendVF a).extendVF_contains y 0
  have Q2 : (S.extendVF (fun _ : Fin 1 => a 0 - y 0)).Le ((S.extendVF a).extendVF y) :=
    le_extendVF_of_le hSy _ (fun _ => sub_mem_base _ hay hyy)
  have hv1 := conv_fibre_value (indicator S (mmVF S)) g a y Q1 Q2
  have hv2 : (g.value a • baseChangeFn (S.le_extendVF a) (indicator S (mmVF S))).value y =
      (S.extendVF a).toPoint y (g.value a) *
        krcExt (extendVF_mono (S.le_extendVF a) y) ((indicator S (mmVF S)).value y) :=
    (Fn.value_smul _ _ y).trans (congrArg _ (value_baseChangeFn _ _ y))
  refine hv1.trans (Eq.trans ?_ hv2.symm)
  rw [krcExt_indicator_value]
  by_cases hy : y ∈ (mmVF S).carrier
  · rw [if_pos hy, one_mul, mul_one]
    have hy' : y 0 ∈ MMset := (mem_mmVF S y).mp hy
    have hsn : ∀ i, ((Fin.snoc a (y 0) : Fin 2 → VFType (M := M)) i).val ∈ ((S.extendVF a).extendVF y).base.real :=
      snoc_mem a (y 0) (fun i => by rw [fin1_eq_zero i]; exact hay) hyy
    have hT : (S.extendVF (Fin.snoc a (y 0))).Le ((S.extendVF a).extendVF y) := le_extendVF_of_le hSy _ hsn
    have h1 : (S.extendVF a).Le (S.extendVF (Fin.snoc a (y 0))) := S.le_extendVF_of_mem _ _ (snoc_left_mem a _)
    have h2 : (S.extendVF (fun _ : Fin 1 => a 0 - y 0)).Le (S.extendVF (Fin.snoc a (y 0))) :=
      S.le_extendVF_of_mem _ _ (fun _ => sub_mem_base _ (snoc_left_mem a (y 0) 0) (snoc_right_mem a (y 0)))
    have key := congrArg (krcExt hT) (hg a (fun _ => a 0 - y 0) (y 0) hy' (fun i => i.elim0) rfl h1 h2)
    exact (krcExt_comp h2 hT _).symm.trans (key.symm.trans (krcExt_comp h1 hT _))
  · have e : (if y ∈ (mmVF S).carrier then (1 : ((S.extendVF a).extendVF y).KRC) else 0) = 0 := if_neg hy
    simp only [e, zero_mul, mul_zero]

/-- **`𝟙_𝔐` is the unit of `⋆`** on `𝔐`-invariant functions. -/
theorem one_mulOmegaFn (g : S.Fn 0) (hg : IsInvariant S MMset g) :
    mulOmegaFn S (indicator S (mmVF S)) g = g := by
  apply Fn.ext
  intro a
  have hc : (Fn.conv (indicator S (mmVF S)) g).value a = g.value a * (S.extendVF a).qInv := by
    calc (Fn.conv (indicator S (mmVF S)) g).value a
        = ((Fn.convIntegrand (indicator S (mmVF S)) g).fibre a).integral := Fn.value_conv _ _ a
      _ = (g.value a • baseChangeFn (S.le_extendVF a) (indicator S (mmVF S))).integral :=
          congrArg _ (fibre_conv_one g hg a)
      _ = g.value a * S.toPoint a (indicator S (mmVF S)).integral := by
          rw [Fn.integral_smul, integral_baseChangeFn]
      _ = g.value a * (S.extendVF a).qInv := by rw [integral_mm, toPoint, krcExt_qInv]
  rw [mulOmegaFn, Fn.value_smul, hc, toPoint, krcExt_q, mul_comm, mul_assoc, mul_comm _ (S.extendVF a).q,
    (S.extendVF a).q_mul_qInv, mul_one]

theorem mm_mem_fnbOmega : indicator S (mmVF S) ∈ fnbOmega S := by
  have h := expFn_mem (S := S) 0 (zero_mem_base S)
  have e : expFn S 0 (zero_mem_base S) = indicator S (mmVF S) := by
    apply Fn.ext
    intro d
    rw [expFn_value, indicator_mm_value, sub_zero]
  rwa [e] at h

end FourierSection3
