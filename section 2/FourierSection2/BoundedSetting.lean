import FourierSection2.Setting
import FourierSection2.BoundedNonzero

/-!
# `KRC^⋄` over the base of a setting

For a `Setting` `S` of the paper, `KRC^⋄` is formed over the real part of the base of `S` (its
`VF` and `RV` elements), with the valuation of the model as the `Valued` structure that the
morphisms of `μ_Γ VF^⋄` refer to. Since `S.extendVF a` is again a setting, this also gives
`KRC^⋄_a` over `S⟨a⟩`.

* `Setting.KRCDiamond`, `Setting.KDiamond`: the rings.
* `Setting.uDiamond_not_nilpotent`, `Setting.krcDiamond_nontrivial`: **`𝐜₀ 𝐨₀` is not nilpotent
  and `KRC^⋄ ≠ 0`**, for every setting. No hypothesis `KRC ≠ 0` remains.

Objects of diamond's categories are definable over real parameters. A `Γ`-name of the base of
`S` that is not named by a real element of the base is not available as a parameter.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open DiamondIntegral.Section2

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The value group of the model's compatible valuation. -/
abbrev ModelValueGroup (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] : Type :=
  Values.presentationType (M := M)

/-- The valuation of the model, as a `Valued` structure on `VF`. -/
instance modelValued : Valued (VF M) (ModelValueGroup M) := Valued.mk' Values.presentationValuation

/-- The valuation is compatible with the language. -/
theorem modelValued_compatible (x y : VF M) : VFValued.predV x y ↔ Valued.v x ≤ Valued.v y :=
  Values.presentation_compatible x y

namespace Setting

variable (S : Setting M)

/-- **`K μ_Γ VF^⋄[*]`** over the real part of the base of `S`. -/
abbrev KDiamond : Type := Bounded.KD S.hc (ModelValueGroup M) S.base.real

/-- **`KRC^⋄`** over the real part of the base of `S`. -/
abbrev KRCDiamond : Type := Bounded.KRCD S.hc (ModelValueGroup M) S.base.real

theorem base_real_small : Cardinal.mk S.base.real < S.C.κ := S.C.small

/-- **Proposition.** `𝐜₀ 𝐨₀` is not nilpotent in `K μ_Γ VF^⋄[*]`. -/
theorem uDiamond_not_nilpotent : ¬ IsNilpotent (Bounded.uD S.hc (ModelValueGroup M) S.base.real) :=
  Bounded.uD_not_nilpotent (ModelValueGroup M) S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible S.base.real S.base_real_small

/-- **Proposition.** `KRC^⋄ ≠ 0`. -/
theorem krcDiamond_nontrivial : Nontrivial S.KRCDiamond :=
  Bounded.krcD_nontrivial (ModelValueGroup M) S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible S.base.real S.base_real_small

/-- `KRC^⋄_a ≠ 0` for every tuple `a` of `VF`. -/
theorem krcDiamond_extendVF_nontrivial {p : ℕ} (a : Fin p → VF M) :
    Nontrivial (S.extendVF a).KRCDiamond :=
  (S.extendVF a).krcDiamond_nontrivial

/-- `𝐪 𝐪⁻¹ = 1` in `KRC^⋄`. -/
theorem qDiamond_mul_qInv :
    Bounded.qD S.hc (ModelValueGroup M) S.base.real * Bounded.qInvD S.hc (ModelValueGroup M) S.base.real = 1 :=
  Bounded.qD_mul_qInvD _ _ _

/-- `𝐥 = 𝐪 - 𝐪⁻¹` in `KRC^⋄`. -/
theorem ellDiamond_eq :
    Bounded.ellD S.hc (ModelValueGroup M) S.base.real =
      Bounded.qD S.hc (ModelValueGroup M) S.base.real - Bounded.qInvD S.hc (ModelValueGroup M) S.base.real :=
  Bounded.ellD_eq _ _ _

end Setting

end FourierSection2
