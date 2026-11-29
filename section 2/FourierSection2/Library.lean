import FourierSection2.Setting
import FourierSection2.KRCAlgebra
import FourierSection2.IntegrationTheorem
import FourierSection2.NormalizedCommutativity
import FourierSection2.Coefficients
import FourierSection2.RowValues
import FourierSection2.LemmaAAlgebra
import FourierSection2.Transport
import FourierSection2.Multipliers
import FourierSection2.LemmaAPointwise
import FourierSection2.SchemaPresentations
import FourierSection2.WitnessRealization
import FourierSection2.RowSchemas
import FourierSection2.LemmaA
import FourierSection2.Functions
import FourierSection2.Fubini
import FourierSection2.FibreFunctions
import FourierSection2.BaseChange
import FourierSection2.FnModule
import FourierSection2.FibreProducts
import FourierSection2.FnProducts
import FourierSection2.FnUnit
import FourierSection2.DegreeZero
import FourierSection2.LabelScaling
import FourierSection2.Balls
import FourierSection2.Forms
import FourierSection2.ChangeOfVariables
import FourierSection2.Convolution
import FourierSection2.Supports
import FourierSection2.CoordinateIntegrals
import FourierSection2.GammaSubgroup
import FourierSection2.IwahoriGroups
import FourierSection2.Example218Groups
import FourierSection2.LiftFunctions
import FourierSection2.LiftFunctions3
import FourierSection2.Example218Volumes
import FourierSection2.PolynomialMaps
import FourierSection2.Example218K2
import FourierSection2.Example218Ell
import FourierSection2.BaseChangeComp
import FourierSection2.RationalMaps
import FourierSection2.Hecke

/-!
# Section 2: Preliminaries

Entry point of the library `FourierSection2`, the Preliminaries of Yimu Yin, *Fourier
transform of the additive group in algebraically closed valued fields*, with corrections, over
the integration theory of the pinned `integration_in_acvf` (no cross-section).

* `FourierSection2.Setting`: the base `S` (saturated `ACVF(0,0)`, small, `(VF, Γ)`-generated,
  `Γ(S)` nontrivial) and the bases `S⟨a⟩` for `a` in `VF` and `Γ`.
* `FourierSection2.IntegrationTheorem`: Theorem 2.13 and the element `𝐣`.
* `FourierSection2.NormalizedCommutativity`: the Gamma-named normalized coefficient ring is
  commutative (needed for `KRC`; not in `integration_in_acvf`).
* `FourierSection2.KRCAlgebra`: the ring `KRC`, `𝐪`, `𝐪⁻¹`, its decomposition and base change,
  as algebra, and the arithmetic of Example 2.18.
* `FourierSection2.Coefficients`: `𝐨₀`, `𝐚₀`, `𝐜₀`, `𝐨₀ = [1]₁` and `KRC` over the base.
* `FourierSection2.RowValues`: values of representatives at points in `S⟨x⟩` and Lemma A in
  core form.
* `FourierSection2.LemmaAAlgebra`: unwinding an equality in `KRC_x` to `𝐊₊ RV(S⟨x⟩)`.
* `FourierSection2.Transport`, `FourierSection2.Multipliers`: values of sums and coefficient
  products of representatives, the multipliers `[1]₁` and `𝐜₀`, and coefficient linearity of
  the integral in `KRC`.
* `FourierSection2.LemmaAPointwise`, `SchemaPresentations`, `WitnessRealization`, `RowSchemas`,
  `LemmaA`: the proof of Lemma A.
* `FourierSection2.Functions`: representatives, `fn(VFⁿ⁺¹, KRC)`, values, supports, the
  integral, and Lemma A in general form.
* `FourierSection2.Fubini`, `FibreFunctions`: Fubini for representatives and on functions
  (fibres, head integrals), change of variables for representatives.
* `FourierSection2.BaseChange`: `𝐊₊ RV(S) → 𝐊₊ RV(S')` and `KRC → KRC_a`.
* `FourierSection2.FnModule`: `fn` is a `KRC`-module and the integral is `KRC`-linear.
* `FourierSection2.FibreProducts`, `FnProducts`, `FnUnit`: products and the unit; `fn` is a
  commutative ring and a `KRC`-algebra.
* `FourierSection2.DegreeZero`: `[r]₀` in `KRC`, `a̲`, `τ`, `𝐥`.
* `FourierSection2.LabelScaling`, `Balls`: label-scaling isomorphisms of `µRV[1]`; `𝐨_γ`,
  `𝐜_γ`, `𝐚_γ` for `γ ∈ Γ(S)` and `𝐨_{γ+η} = [rv a]₀ 𝐨_γ`.
* `FourierSection2.Forms`: forms `ω : VFⁿ⁺¹ → RV^×` acting on `fn` by `a ↦ [ω(a)]₀`.
* `FourierSection2.ChangeOfVariables`: the canonical Jacobian transform `φ^jcb` on `fn`, its
  values and the change of variables.
* `FourierSection2.Convolution`: pullbacks along VF point maps and the convolution on
  `fn(VFⁿ⁺¹, KRC)`, with values in `KRC_a`.
* `FourierSection2.Supports`: the complement of a support is a union of definable sets, and the
  remark on bounded supports.
* `FourierSection2.CoordinateIntegrals`: Fubini on `fn` for any set of retained coordinates.
* `FourierSection2.GammaSubgroup`: `Γ(S)` is a subgroup of `Γ`, so the remark on bounded supports
  holds with an open polydisc of radius in `Γ(S)`.
* `FourierSection2.IwahoriGroups`, `Example218Groups`: the group theory of Example 2.18: `K`, `A`, `N`, `N̄`, `B`, `B̄`, `I`, the Iwasawa decomposition, `N_G(A) = A ∪ wA`,
  `χ_*(A) ≅ Γ`, `W ≅ {±1}`, `W̃ ≅ Γ ⋊ {±1}`, the coordinates `Ĝ`, the sets `Î`, `K̂'`, `K̂''`
  and the Jacobians of the translations (the Haar form).
* `FourierSection2.LiftFunctions`, `LiftFunctions3`: the weighted indicator of the lift of a
  degree-one object `(A, id, ω)` (and of a triple product) as a function in `fn`, its values and
  its integral `[(A, id, ω)]` (base case of the volume computations).
* `FourierSection2.Example218Volumes`: `vol(𝔪) = 𝐪⁻¹`, `vol(𝒰) = 𝐪 - 𝐪⁻¹`, `vol(𝒪) = 𝐪`,
  `vol_τ(𝒰) = 𝐥`, `vol_τ(Î) = 𝐥`, `vol_τ(K̂') = 𝐥𝐪²` as integrals of functions.
* `FourierSection2.PolynomialMaps`: bijections of `{xᵢ ≠ 0, i ∈ I}` given by polynomials with
  coefficients in `VF(S)` as inputs of the change of variables, with their Jacobians.
* `FourierSection2.Example218K2`: `vol_τ(K̂'') = 𝐪 - 𝐪⁻¹` by the changes of variables
  `(x, y, t) ↦ (x, y, xyt)` and `(x, y, t) ↦ (x, y, yt + 1)`, and `vol_τ(K) = 𝐥𝐪² + 𝐪 - 𝐪⁻¹`;
  `τ 1_K` and `τ 1_I` are the indicators of `SL₂(𝒪)` and `I` in the coordinates `Ĝ`.
* `FourierSection2.Example218Ell`: `𝐥 = 𝐪 - 𝐪⁻¹` in `KRC`, by the change of variables
  `(x, t, u) ↦ (x, xt, u)` carrying `1_{𝒰 × 𝒪 × 𝒪}` to `τ 1_{K̂'}`; hence
  `vol_τ(K) = (𝐪² + 1) vol_τ(I)` in `KRC`.
* `FourierSection2.BaseChangeComp`: base changes `KRC_S → KRC_T → KRC_U` compose.
* `FourierSection2.RationalMaps`: the inverse on `VF` is definable and `VF(S)` is a field, so
  polynomials in `(x, x⁻¹)` are VF point maps.
* `FourierSection2.Hecke`: the construction of the Iwahori–Hecke algebra `C_c(I \ G / I)` of
  Example 2.18: the group law of `SL₂` in `Ĝ`, the Haar form, the
  `KRC`-bilinear convolution, `fn(G, KRC[𝐥⁻¹])`, the normalized convolution, the bounded
  `I`-bi-invariant functions and `1_I`. The algebra laws are not claimed.

-/
