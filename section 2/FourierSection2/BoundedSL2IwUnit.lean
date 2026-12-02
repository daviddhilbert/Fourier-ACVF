import FourierSection2.BoundedSL2RightClosure

/-!
# The unit `𝟙_I` of the Iwahori–Hecke algebra

* `SL2Psi.IwM`: the Iwahori matrices (`v(m₀₀) = v(m₁₁) = 0`, `v(m₀₁) ≥ 0`, `v(m₁₀) > 0`), closed under products
  (`iwM_mmul`) and adjugates (`iwM_adj`); `iwM_ent`, `psi_mem_iwSet`: `x ∈ Î` exactly when `Ψ⁻¹(x)` is an Iwahori
  matrix. Hence `I I ⊆ I` (`prod_mem_iwSet`), `I I⁻¹ ⊆ I` (`mu_mem_iwSet`), and the converses for one factor in `I`.
* **`Setting.Fun.iwI_isHecke`**: `𝟙_I` is left and right `I`-invariant and bounded, so it lies in the
  Iwahori–Hecke algebra; **`Setting.Fun.iwI_unit`**: `𝟙_I * f = 𝐥 f = f * 𝟙_I` for every `f` in the algebra.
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

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem one_lt_add {u w : VF M} (hu : (1 : Gamma M).val < vfValue u) (hw : (1 : Gamma M).val < vfValue w) :
    (1 : Gamma M).val < vfValue (u + w) :=
  lt_of_lt_of_le (lt_min hu hw) (min_le_value_add u w)

theorem one_le_mul {u w : VF M} (hu : (1 : Gamma M).val ≤ vfValue u) (hw : (1 : Gamma M).val ≤ vfValue w) :
    (1 : Gamma M).val ≤ vfValue (u * w) := by
  have h := lb_mul hu hw
  rwa [mul_one] at h

theorem le_mul_lt {u w : VF M} (hu : (1 : Gamma M).val ≤ vfValue u) (hw : (1 : Gamma M).val < vfValue w) :
    (1 : Gamma M).val < vfValue (u * w) := by
  rw [mul_comm]
  exact one_lt_mul_le hw hu

theorem value_add_eq_one {u w : VF M} (hu : vfValue u = (1 : Gamma M).val) (hw : (1 : Gamma M).val < vfValue w) :
    vfValue (u + w) = (1 : Gamma M).val := by
  have hlt : (1 : Gamma M).val < vfValue (u - (u + w)) := by
    rw [show u - (u + w) = -w by ring, vfValue_neg']
    exact hw
  rw [vfValue_eq_of_close (α := 1) hu.le hlt, hu]

theorem value_mul_eq_one {u w : VF M} (hu : vfValue u = (1 : Gamma M).val) (hw : vfValue w = (1 : Gamma M).val) :
    vfValue (u * w) = (1 : Gamma M).val := by
  rw [vfValue_mul_eq, hu, hw, Values.gamma_val_one, mul_one]

/-- **The Iwahori matrices**: `v(m₀₀) = v(m₁₁) = 0`, `v(m₀₁) ≥ 0`, `v(m₁₀) > 0`. -/
def IwM (m : Fin 2 → Fin 2 → VF M) : Prop :=
  vfValue (m 0 0) = (1 : Gamma M).val ∧ (1 : Gamma M).val ≤ vfValue (m 0 1) ∧
    (1 : Gamma M).val < vfValue (m 1 0) ∧ vfValue (m 1 1) = (1 : Gamma M).val

theorem iwM_mmul {A B : Fin 2 → Fin 2 → VF M} (hA : IwM A) (hB : IwM B) : IwM (mmul A B) := by
  obtain ⟨a0, a1, a2, a3⟩ := hA
  obtain ⟨b0, b1, b2, b3⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · show vfValue (A 0 0 * B 0 0 + A 0 1 * B 1 0) = _
    exact value_add_eq_one (value_mul_eq_one a0 b0) (le_mul_lt a1 b2)
  · show _ ≤ vfValue (A 0 0 * B 0 1 + A 0 1 * B 1 1)
    exact lb_add (one_le_mul a0.ge b1) (one_le_mul a1 b3.ge)
  · show _ < vfValue (A 1 0 * B 0 0 + A 1 1 * B 1 0)
    exact one_lt_add (one_lt_mul_le a2 b0.ge) (le_mul_lt a3.ge b2)
  · show vfValue (A 1 0 * B 0 1 + A 1 1 * B 1 1) = _
    rw [add_comm]
    exact value_add_eq_one (value_mul_eq_one a3 b3) (one_lt_mul_le a2 b1)

theorem iwM_adj {A : Fin 2 → Fin 2 → VF M} (hA : IwM A) : IwM (adj A) := by
  obtain ⟨a0, a1, a2, a3⟩ := hA
  refine ⟨a3, ?_, ?_, a0⟩
  · show _ ≤ vfValue (-A 0 1)
    rw [vfValue_neg']
    exact a1
  · show _ < vfValue (-A 1 0)
    rw [vfValue_neg']
    exact a2

theorem iwM_ent {p : Fin 3 → VF M} (hp : p ∈ iwSet) : IwM (ent p) := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hp
  have hoff : OffLine p := Or.inl (ne_zero_of_vfValue_le h0.le)
  have hc : Chart1 p := by
    show vfValue (p 0) ≤ vfValue (p 1)
    rw [h0]
    exact h1
  have hp0 : p 0 ≠ 0 := ne0_of_chart1 hoff hc
  have e10 : ent p 1 0 = p 2 * p 0 := by rw [ent10, if_pos hc]
  have e11 : ent p 1 1 = (p 0)⁻¹ + p 2 * p 1 := by rw [ent11, if_pos hc]
  have hinv : vfValue (p 0)⁻¹ = (1 : Gamma M).val := by
    rw [vfValue_inv_eq hp0, h0, ← Values.gamma_val_inv, inv_one]
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [e10]
    exact one_lt_mul_le h2 h0.ge
  · rw [e11]
    exact value_add_eq_one hinv (one_lt_mul_le h2 h1)

theorem psi_mem_iwSet {m : Fin 2 → Fin 2 → VF M} (hm : IwM m) : psi m ∈ iwSet := by
  obtain ⟨h0, h1, h2, -⟩ := hm
  have hc : vfValue (m 0 0) ≤ vfValue (m 0 1) := by
    rw [h0]
    exact h1
  have hm0 : m 0 0 ≠ 0 := ne_zero_of_vfValue_le h0.le
  refine ⟨⟨h0, h1⟩, ?_⟩
  show _ < vfValue (if vfValue (m 0 0) ≤ vfValue (m 0 1) then m 1 0 * (m 0 0)⁻¹ else m 1 1 * (m 0 1)⁻¹)
  rw [if_pos hc, vfValue_mul_eq, vfValue_inv_eq hm0, h0]
  have e : vfValue (m 1 0) * ((1 : Gamma M).val)⁻¹ = vfValue (m 1 0) := by
    rw [Values.gamma_val_one, inv_one, mul_one]
  rw [e]
  exact h2

theorem mmul_adj_left (A B : Fin 2 → Fin 2 → VF M) (hB : det B = 1) : mmul (adj B) (mmul B A) = A := by
  have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := hB
  funext i j
  fin_cases i
  · show B 1 1 * (B 0 0 * A 0 j + B 0 1 * A 1 j) + -B 0 1 * (B 1 0 * A 0 j + B 1 1 * A 1 j) = A 0 j
    linear_combination (A 0 j) * hd
  · show -B 1 0 * (B 0 0 * A 0 j + B 0 1 * A 1 j) + B 0 0 * (B 1 0 * A 0 j + B 1 1 * A 1 j) = A 1 j
    linear_combination (A 1 j) * hd

/-- **`I I ⊆ I`.** -/
theorem prod_mem_iwSet {j a : Fin 3 → VF M} (hj : j ∈ iwSet) (ha : a ∈ iwSet) : prod j a ∈ iwSet := by
  rw [prod_eq]
  exact psi_mem_iwSet (iwM_mmul (iwM_ent hj) (iwM_ent ha))

/-- **`I I⁻¹ ⊆ I`.** -/
theorem mu_mem_iwSet {a x : Fin 3 → VF M} (ha : a ∈ iwSet) (hx : x ∈ iwSet) : mu a x ∈ iwSet := by
  rw [mu_eq]
  exact psi_mem_iwSet (iwM_mmul (iwM_ent ha) (iwM_adj (iwM_ent hx)))

/-- `j a ∈ I` and `j ∈ I` imply `a ∈ I`. -/
theorem mem_of_prod_mem {j a : Fin 3 → VF M} (hj : j ∈ iwSet) (ha : OffLine a) (h : prod j a ∈ iwSet) :
    a ∈ iwSet := by
  have hjoff : OffLine j := offLine_of_gDom (iwSet_gDom hj)
  have e : a = psi (mmul (adj (ent j)) (ent (prod j a))) := by
    rw [ent_prod hjoff ha, mmul_adj_left _ _ (det_ent hjoff), psi_ent ha]
  rw [e]
  exact psi_mem_iwSet (iwM_mmul (iwM_adj (iwM_ent hj)) (iwM_ent h))

/-- `a x⁻¹ ∈ I` and `x ∈ I` imply `a ∈ I`. -/
theorem mem_of_mu_mem {a x : Fin 3 → VF M} (hx : x ∈ iwSet) (ha : OffLine a) (h : mu a x ∈ iwSet) : a ∈ iwSet := by
  have hxoff : OffLine x := offLine_of_gDom (iwSet_gDom hx)
  rw [← prod_mu hxoff ha]
  exact prod_mem_iwSet h hx

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M} [S.FieldGenerated]

theorem Fun.iwI_isLeft : Fun.IsLeftIwahori (Fun.iwI S) := by
  intro j a hj ha
  rw [Fun.iwI_value, Fun.iwI_value]
  by_cases h : a ∈ iwSet
  · rw [if_pos (prod_mem_iwSet hj h), if_pos h, map_one, map_one]
  · rw [if_neg (fun h' => h (mem_of_prod_mem hj ha h')), if_neg h, map_zero, map_zero]

theorem Fun.iwI_isRight : Fun.IsRightIwahori (Fun.iwI S) := by
  intro a x ha hx
  rw [Fun.iwI_value, Fun.iwI_value]
  by_cases h : a ∈ iwSet
  · rw [if_pos (mu_mem_iwSet h hx), if_pos h, map_one, map_one]
  · rw [if_neg (fun h' => h (mem_of_mu_mem hx ha h')), if_neg h, map_zero, map_zero]

/-- **`𝟙_I` lies in the Iwahori–Hecke algebra.** -/
theorem Fun.iwI_isHecke : Fun.IsHecke (Fun.iwI S) :=
  ⟨⟨1, Fun.iwI_inside⟩, Fun.iwI_isLeft, Fun.iwI_isRight⟩

/-- **`𝟙_I` is the unit** of the Iwahori–Hecke algebra with the convolution normalized by `𝐥⁻¹`:
`𝟙_I * f = 𝐥 f = f * 𝟙_I`. -/
theorem Fun.iwI_unit {N : S.Gam} {f : S.Fun 3} (hf : Fun.InsideOn S (GDom (N : Gamma M)) f) (hfH : Fun.IsHecke f) :
    Fun.conv S 1 N (Fun.iwI S) f = S.ell • f ∧ Fun.conv S N 1 f (Fun.iwI S) = S.ell • f :=
  ⟨Fun.conv_iwI_left N f hf hfH.2.2, Fun.conv_iwI_right N f hf hfH.2.1⟩

end FourierSection2.Setting
