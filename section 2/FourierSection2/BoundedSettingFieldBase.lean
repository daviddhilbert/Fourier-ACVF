import FourierSection2.BoundedSetting
import FourierSection2.BoundedFieldBase

/-!
# The base of a setting has a `VF`-generated field base

This is proved, not assumed.

For a `Setting` `S`, the real part `S.C.base` of the base is the real part of `dcl(A, G)` for a set
`A` of `VF`-points and a set `G` of `Γ`-names. So

* `Setting.base_inv_mem`: its `VF`-points form a field;
* `Setting.base_rv_lift`: each of its `RV`-points is `rv x` for a `VF`-point `x` of the base
  (`Bounded.closureBase_rv_lift`);
* `Setting.fieldBase : VFGeneratedFieldBase S.C.base`, the hypothesis of diamond's Proposition 7.24
  and Theorem 7.26;
* `Setting.fieldBase_nontrivial`: the field contains a nonzero point of value `≠ 0`.

Since `S.extend X hX hXs D hDs` (in particular `S⟨a⟩`) is again a setting, the same holds for the
definable closures `S⟨a⟩`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section2

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF] (S : Setting M)

/-- The `VF`-points of the base are closed under inverses. -/
theorem base_inv_mem (x : VF M) (hx : x.val ∈ S.C.base) : (x⁻¹).val ∈ S.C.base := by
  obtain ⟨A, G', -, -, -, hgen⟩ := S.generated
  let F := IntegrationInACVF.Section6.closureBase_field (⟨A, G'⟩ : Base (M := M))
  have hreal : (closureBase (⟨A, G'⟩ : Base (M := M))).real = (S.C.base : Set M) :=
    congrArg Base.real hgen
  have hx' : x ∈ F.field := (F.mem_iff x).mpr (hreal ▸ hx)
  have := (F.mem_iff x⁻¹).mp (F.field.inv_mem hx')
  rwa [hreal] at this

/-- **Every `RV`-point of the base is `rv` of a `VF`-point of the base.** -/
theorem base_rv_lift (t : M) (ht : t ∈ S.C.base) (htRV : iRV t) :
    ∃ x : VF M, x.val ∈ S.C.base ∧ iRv x.val = t := by
  obtain ⟨A, G', hAB, -, hA, hgen⟩ := S.generated
  have hreal : (closureBase (⟨A, G'⟩ : Base (M := M))).real = (S.C.base : Set M) :=
    congrArg Base.real hgen
  have hsmall : Cardinal.mk A < S.C.κ := (Cardinal.mk_le_mk_of_subset hAB).trans_lt S.C.small
  obtain ⟨x, hx, hxt⟩ := Bounded.closureBase_rv_lift S.C.model00 S.C.uncountable.le S.C.saturated
    A hA hsmall G' ⟨t, htRV⟩ (hreal ▸ ht)
  exact ⟨x, (hreal ▸ hx : x.val ∈ (S.C.base : Set M)), congrArg Subtype.val hxt⟩

/-- **The `VF`-generated field base of the base of a setting.** -/
def fieldBase : VFGeneratedFieldBase S.C.base where
  toVFFieldBase := VFFieldBase.ofSubstructure S.C.base S.base_inv_mem
  rv_lift := fun t ht htRV => by
    obtain ⟨x, hx, hxt⟩ := S.base_rv_lift t ht htRV
    exact ⟨⟨x, hx⟩, hxt⟩

theorem mem_fieldBase (x : VF M) : x ∈ S.fieldBase.field ↔ x.val ∈ S.C.base := Iff.rfl

/-- The field of the base contains a nonzero point whose value is not `0`. -/
theorem fieldBase_nontrivial : ∃ x : S.fieldBase.field, x ≠ 0 ∧ Valued.v x.val ≠ 1 := by
  obtain ⟨a, b, ha, hb, ha0, hb0, hab⟩ := S.C.nontrivial_values
  obtain ⟨x, hx, hxa⟩ := S.base_rv_lift a.val a.property ha
  obtain ⟨y, hy, hyb⟩ := S.base_rv_lift b.val b.property hb
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ha0 (hxa.symm.trans (congrArg Subtype.val (rv_zero (M := M))))
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hb0 (hyb.symm.trans (congrArg Subtype.val (rv_zero (M := M))))
  let X : S.fieldBase.field := ⟨x, hx⟩
  let Y : S.fieldBase.field := ⟨y, hy⟩
  refine ⟨X / Y, div_ne_zero (fun h => hx0 (congrArg Subtype.val h))
    (fun h => hy0 (congrArg Subtype.val h)), ?_⟩
  intro h1
  have hv : Valued.v x = Valued.v y := by
    have h2 : Valued.v (x / y) = 1 := h1
    rw [map_div₀] at h2
    exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hy0)).mp h2
  apply hab
  constructor
  · have : VFValued.predV y x := (modelValued_compatible y x).mpr hv.ge
    have h' : iLe (iRv x.val) (iRv y.val) := this
    rwa [hxa, hyb] at h'
  · have : VFValued.predV x y := (modelValued_compatible x y).mpr hv.le
    have h' : iLe (iRv y.val) (iRv x.val) := this
    rwa [hxa, hyb] at h'

end FourierSection2.Setting
