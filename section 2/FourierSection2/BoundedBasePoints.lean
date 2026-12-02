import FourierSection2.BoundedFibreIntegral
import «section 3».GammaDivisibleHull
import «section 6».NamedVFValues
import «section 7».Lemma720Val

/-!
# Points of the base field of large value

`Setting.exists_point_above`: for every value `γ` definable over the base of a setting `S` there is
a nonzero point `e` of the base field with `v(e) > γ`; its value is named over the base.

Proof. By Remark 3.14 of Forey and Yin (`remark_3_14`), `nγ = v(c)` for some `n ≥ 1` and a nonzero
point `c` of the base field. The base field has a point `u` with `v(u) > 0`. If `γ ≤ 0` take `u`; if
`γ > 0` then `γ ≤ nγ`, take `c u`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : Setting M)

/-- The value of a nonzero point of the base is named over the base. -/
theorem finiteValue_named_of_mem (e : VF M) (he0 : e ≠ 0) (he : e.val ∈ (S.C.base : Set M)) :
    Bounded.GammaNamed (S.C.base : Set M) (finiteValue e he0) :=
  finiteValue_named e he0 (show (S.C.base : Set M).Definable LRV {z : Fin 1 → M | z 0 = e.val} from
    (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ he))

/-- The base field has a point of value `> 0`. -/
theorem exists_point_pos : ∃ u : VF M, u ≠ 0 ∧ u.val ∈ (S.C.base : Set M) ∧ Valued.v u < 1 := by
  obtain ⟨x, hx0, hx1⟩ := S.fieldBase_nontrivial
  have hx0' : (x.val : VF M) ≠ 0 := fun h => hx0 (Subtype.ext h)
  rcases lt_or_gt_of_ne hx1 with h | h
  · exact ⟨x.val, hx0', x.property, h⟩
  · refine ⟨x.val⁻¹, inv_ne_zero hx0', S.base_inv_mem x.val x.property, ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

/-- **A point of the base field above a definable value.** -/
theorem exists_point_above (γ : Gamma M) (hγ : Bounded.GammaNamed (S.C.base : Set M) γ) :
    ∃ (e : VF M) (he0 : e ≠ 0), e.val ∈ (S.C.base : Set M) ∧
      Bounded.GammaNamed (S.C.base : Set M) (finiteValue e he0) ∧ γ.val < vfValue e := by
  obtain ⟨u, hu0, huS, hu1⟩ := S.exists_point_pos
  have hu : (1 : Gamma M).val < vfValue u := by
    rw [← Bounded.vfValue_one]
    exact (DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible 1 u).mpr (by rwa [map_one])
  rcases le_or_gt γ 1 with hγ1 | hγ1
  · exact ⟨u, hu0, huS, S.finiteValue_named_of_mem u hu0 huS,
      lt_of_le_of_lt (show γ.val ≤ (1 : Gamma M).val from hγ1) hu⟩
  · obtain ⟨n, hn, c, hcF, hc0, hval⟩ := DiamondIntegral.Section3.remark_3_14 S.hc S.C.model00 Valued.v
      modelValued_compatible S.supportNames (S.C.base : Set M) S.support.1 S.support.2.2.1 S.support.2.2.2 γ hγ
    have hcS : c.val ∈ (S.C.base : Set M) := by
      have hle : vfParameterField S.supportNames ≤ S.fieldBase.field := by
        apply Subfield.closure_le.mpr
        rintro x (⟨y, hy, hyx⟩ | ⟨i, -⟩)
        · have : x = y := Subtype.ext hyx.symm
          rw [this]
          exact hy
        · exact i.elim0
      exact (S.fieldBase.mem_iff c).mp (hle hcF)
    have hcu0 : c * u ≠ 0 := mul_ne_zero hc0 hu0
    have hcuS : (c * u).val ∈ (S.C.base : Set M) :=
      (S.fieldBase.mem_iff (c * u)).mp (mul_mem ((S.fieldBase.mem_iff c).mpr hcS) ((S.fieldBase.mem_iff u).mpr huS))
    refine ⟨c * u, hcu0, hcuS, S.finiteValue_named_of_mem _ hcu0 hcuS, ?_⟩
    have hle : γ ≤ γ ^ n := le_self_pow hγ1.le hn
    have hu' : (1 : Gamma M) < finiteValue u hu0 := hu
    have hlt : γ < γ ^ n * finiteValue u hu0 := by
      calc γ = γ * 1 := (mul_one γ).symm
        _ < γ ^ n * finiteValue u hu0 := mul_lt_mul_of_le_of_lt hle hu'
    have hv : (γ ^ n * finiteValue u hu0).val = vfValue (c * u) := by
      rw [vfValue_mul_eq, ← hval]
      rfl
    rw [← hv]
    exact hlt

end FourierSection2.Setting
