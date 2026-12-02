import FourierSection2.BoundedLibrary
import FourierSection2.BoundedSliceBase
import FourierSection2.BoundedScalar
import FourierSection2.BoundedLinearG
import FourierSection2.BoundedAffine
import FourierSection2.BoundedFunOn
import FourierSection2.BoundedNotationFacts
import FourierSection2.BoundedSettingExists

/-!
# Section 2 over the bounded ring: the statements of the paper in full

A separate entry point, so that the sections that import `FourierSection2.BoundedLibrary` keep it
unchanged.

* `BoundedSliceBase`: for a field-generated base, the bases of `S⟨a⟩` and of `S.reduce⟨a⟩` are equal
  (`Setting.extendVF_base_eq_reduce`), and the base change of `KRC^⋄` from `S ∪ {a}` to the base of
  `S⟨a⟩`, used by the pointwise form of Fubini, is injective
  (`Setting.baseChangeKRC_extendVF_injective_of_fieldGenerated`, `Setting.Fun.pint_value_eq_iff`).
* `BoundedScalar`: `S.Fun n` is a `KRC^⋄`-module (`Setting.Fun.instModule`, `(c • f)(a) = c f(a)`), and
  the integral is a homomorphism of `KRC^⋄`-modules (`Setting.Fun.integralLinear`): Lemma A in the
  form of the paper. Constant volume forms act on functions (`Setting.Fun.shiftForm`), as
  multiplication by `[γ]_0 = 𝐣_γ` (`Setting.Fun.shiftForm_eq_smul`, `Setting.Fun.integral_shiftForm`).
* `BoundedLinearG`: scalings in any number of variables (`Setting.Fun.scale`,
  `Setting.Fun.integral_scale`) and shears (`Setting.Fun.unaryG`).
* `BoundedAffine`: composition of transports; the change of variables for every affine map
  `x ↦ L x + w` over `VF(S)` (`Setting.Fun.affine`, `Setting.Fun.affine_value`,
  `Setting.Fun.integral_affine`); the Jacobian transformation `Setting.Fun.jcb` with
  `Setting.Fun.integral_jcb : ∫_A f = ∫_B φ^jcb f`; permutations of the coordinates and the Fubini
  property for any set of coordinates (`Setting.Fun.prPerm`, `Setting.Fun.prE`,
  `Setting.Fun.integral_prE`, `Setting.Fun.integral_prE_eq`).
* `BoundedFunOn`: functions on a definable set `A ⊆ VFⁿ` (`Setting.funOn A`, a submodule closed
  under products), Lemma A on `A` (`Setting.lemmaA_on`), the integral on `A`
  (`Setting.Fun.integralOn`), stability under affine maps and partial integrals, and the bound of
  the support: every function vanishes outside `𝔬(0, γ)ⁿ` for some `γ ∈ Γ(S)`
  (`Setting.Fun.exists_support_bound`).
* `BoundedNotationFacts`: the decomposition `KRC = T₀ ⊕ T₋₁ √u` in the quotient presentation
  (`Bounded.toKRC_parity_exists`, `Bounded.toKRC_parity_unique`); `𝐨_{γ + v(a)} = [v(a)]_0 𝐨_γ` and the
  same for `𝐜`, `𝐚` (`Setting.oo_mul_value`, `Setting.cc_mul_value`, `Setting.aa_mul_value`); the
  coordinates on `SL₂` of Example 2.18 (`SL2.chart_xyz_injective`, `SL2.chart_xyw_injective`, …,
  `Bounded.iwahori_chart`, `Bounded.k1_chart`, `Bounded.k2_chart`).
* `BoundedSettingExists`: **a field-generated setting exists** (`setting_exists`,
  `setting_exists_krc_nontrivial`), built from the saturated ambient of the Puiseux model of
  `fubini_theorems` with the definable closure of `ℂ((t))` as base (`Setting.puiseuxSetting`).
-/
