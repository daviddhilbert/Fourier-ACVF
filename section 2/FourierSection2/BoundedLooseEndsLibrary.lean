import FourierSection2.BoundedUnaryChart
import FourierSection2.BoundedUnaryMaps
import FourierSection2.BoundedVFInv
import FourierSection2.BoundedUnaryFun
import FourierSection2.BoundedFibreAffine
import FourierSection2.BoundedExample218Maps
import FourierSection2.BoundedVFExpr
import FourierSection2.BoundedSL2Psi
import FourierSection2.BoundedPullback
import FourierSection2.BoundedSL2Conv
import FourierSection2.BoundedSL2Hecke
import FourierSection2.BoundedSL2Right
import FourierSection2.BoundedSL2Units
import FourierSection2.BoundedSettingBC
import FourierSection2.BoundedSL2Closure
import FourierSection2.BoundedSL2Restrict
import FourierSection2.BoundedSL2RightClosure
import FourierSection2.BoundedSL2Triple
import FourierSection2.BoundedSL2TripleFun
import FourierSection2.BoundedSL2Assoc
import FourierSection2.BoundedSL2IwUnit
import FourierSection2.BoundedUniformRadius
import FourierSection2.BoundedPolyBall
import FourierSection2.BoundedGraphFun
import FourierSection2.BoundedGraphInt
import FourierSection2.BoundedJacobianCoV
import FourierSection2.BoundedJacobianMaps
import FourierSection2.BoundedJacobianUnits

/-!
# Section 2 over `KRC^⋄`: the loose ends (2 December 2026)

Kept outside `FourierSection2.BoundedLibrary`, so that Sections 3–5 need no rebuild.

* **Change of variables beyond affine maps.** `UnaryChart`, `UnaryMap` (relatively unary proper covariant
  homeomorphisms of a clopen definable set), `UnaryMap.iso`, `UnaryMap.cls_push`; at the level of functions
  `Setting.Fun.pushT` and **`Setting.Fun.integral_pushT`** (`∫ φ^* f · |Jac φ| = ∫ f`). Fibrewise affine maps
  `FibreAffine` (`x_i ↦ a(x̂) x_i + b(x̂)`). The chart map of Example 2.18, `(x, y, z) ↦ (x, y, (z + y⁻¹)/x)`
  (`kppMap`, `Setting.Fun.integral_kpp`) and the chart transition (`chartMap`, `Setting.Fun.integral_chart`).
* **The Iwahori–Hecke algebra of Example 2.18.** Functions on `G = SL₂` in the coordinates `Ψ`
  (`SL2Psi.psi`, `SL2Psi.ent`, `SL2Psi.mu`), the convolution `Setting.Fun.conv` with value
  `∫_x f(x) g(a x⁻¹)`, the Iwahori indicator `Setting.Fun.iwI` with `∫ 𝟙_I = 𝐥`;
  unit laws `Setting.Fun.conv_iwI_left`, `Setting.Fun.conv_iwI_right`; right invariance of the Haar integral
  `Setting.Fun.integral_rtrans`; closure `Setting.Fun.conv_isHecke` (with `conv_isLeft`, `conv_isRight`,
  `conv_inside`, `conv_congr`); associativity **`Setting.Fun.conv_assoc`**; `𝟙_I` in the algebra and its unit
  (`Setting.Fun.iwI_isHecke`, `Setting.Fun.iwI_unit`).
* **Change of variables for definable bijections with the Jacobian property** (no decomposition into maps that
  change one coordinate). `Setting.Fun.exists_uniform_radius` (every function is locally constant at a uniform
  radius in `Γ(S)`); `Setting.Fun.graphInt` (a function spread over a neighbourhood of the graph of a continuous
  definable map); `Setting.JacobianMap`, `Setting.Fun.cov` (`φ^jcb f`), `Setting.Fun.cov_value`
  (`𝐣_{v(det jac(y))} f(ψ(y))` at `y ∈ B`, `0` outside `B`) and **`Setting.Fun.integral_cov : ∫ φ^jcb f = ∫ f`**;
  `JacobianMap.ofInclusions`; the instance `Setting.unitInv` (inversion on `𝒰 = GL₁(𝒪)`), with
  `Setting.Fun.integral_unitInv`.
-/
