import FourierSection4.BoundedTwist
import FourierSection4.BoundedExpSlice
import FourierSection4.BoundedConvFormula
import FourierSection4.BoundedPull
import FourierSection4.BoundedKernelSet
import FourierSection4.BoundedKernel
import FourierSection4.BoundedGlobal
import FourierSection4.BoundedProp410
import FourierSection4.BoundedFourierIFn
import FourierSection4.BoundedSuppRadius
import FourierSection4.BoundedInvA
import FourierSection4.BoundedInvB
import FourierSection4.BoundedInversion
import FourierSection4.BoundedProduct
import FourierSection4.BoundedCor412
import FourierSection4.BoundedPlancherelA
import FourierSection4.BoundedPlancherel
import FourierSection4.BoundedIota
import FourierSection4.BoundedLemmaB
import FourierSection4.BoundedIotaDef
import FourierSection4.BoundedKCCLinear
import FourierSection4.BoundedPaper
import FourierSection4.BoundedClosures
import FourierSection4.BoundedIotaGeneral

/-!
# Section 4 over the bounded coefficient ring `KRC^⋄`: entry point

Section 4 rebuilt over `KRC^⋄`, on Section 3's bounded API (`FourierSection3.Bdd`). Namespace
`FourierSection4.Bdd`. Not imported by `FourierSection4.Library` (the old chain and the bounded chain cannot be
imported together).

* `BoundedTwist`: `f exp_b` for `b ∈ VF(S)ⁿ` (shears), **`fourierAt b`**: `f̂(b) = ∫ f exp_b` (Definition 4.1,
  Lemma 4.2, Remark 4.3: `KRC^⋄`-linear, well defined on classes).
* `BoundedExpSlice`: `(f exp_b)(x) = exp(χ_b(x)) f(x)` in `KCC^⋄` (`lastSlice_twist`); **`KCC^⋄`-linearity**
  (`fourierAt_smul`).
* `BoundedConvFormula`: **Proposition 4.4** at points of the base (`fourierAt_convIFn`).
* `BoundedPull`: pull-back of functions along a surjection of coordinates (products with shared variables).
* `BoundedKernelSet`: the object `{(y, x, b) : y - Σ xᵢbᵢ ∈ 𝔐, |x| < |e₁|, |b| < |e₂|}`, `exp(χ_b(x))` as a
  function of `(x, b)`.
* `BoundedKernel`: `K(d, x, b) = F(d - Σ xᵢbᵢ, x)` on the box (`kerK_value`).
* `BoundedGlobal`: **the global transform** `F̂(d, b) = ∫ K(d, x, b) dx` (`fourierRep`), whose slice at `b` is
  the transform at `b` over `S⁰⟨b⟩` (`lastSlice_fourierRep`).
* `BoundedProp410`: **Proposition 4.10** (constancy of `f̂`, bounded support of `f̂`).
* `BoundedFourierIFn`: values in `KCC^⋄` and `ifn` extensionality; base change of `ifn`; `FourierData`;
  the global transform represents `f̂` at every point (`kccAt_hatRep`).
* `BoundedSuppRadius`: every function vanishes outside a polydisc of radius `v(e)`, `e ∈ VF(S)ˣ`
  (`exists_support_radius`); every representative has Fourier data (`exists_fourierData`: `ifn = 𝒮_n`);
  **`fourierIFn`**: `𝓕 : ifn(VFⁿ) → ifn(VFⁿ)` with `𝓕f(b) = f̂(b)` at every point (`valueKCC_fourierIFn`).
* `BoundedInvA`, `BoundedInvB`: the reflection `f(-·)`; base change of partial integrals; the twist of a
  leading block; Fubini; closed polydiscs `gBox`; **the inversion formula at a point of the base**
  (`inversion_at`: inner integral by Lemma 3.14, outer by the closed polydisc of radius `|e₂|⁻¹`).
* `BoundedInversion`: **Theorem 4.6** (`fourier_inversion`: `𝓕𝓕f = f(-·)` in `ifn`, at every point) and
  **Corollary 4.11** (`fourierIFn_bijective`, `fourierIFn_reflIFn`).
* `BoundedProduct`: the pointwise product `mulIFn` (`(f g)(x) = f(x) g(x)` in `KCC^⋄`, `valueKCC_mulIFn`);
  `reflIFn_mulIFn`.
* `BoundedCor412`: base change commutes with convolution; **Proposition 4.4 on `ifn`**
  (`fourierIFn_convIFn`); **Corollary 4.12** (`fourierIFn_mulIFn`).
* `BoundedPlancherelA`, `BoundedPlancherel`: the product with the bilinear kernel on `VF^{2n}`;
  **Theorem 4.13** (`plancherel`) and its classical form (`plancherel_classical`).
* `BoundedIota`: **`ι_f`** (Definition 4.5) from the Fourier data, constancy, `𝔬`-partition, `ι(a) = v(a)`
  outside the support; **Lemma 4.8** (`lemma_4_8`); **Lemma 4.9** (`lemma_4_9`); **Lemma B** on `VFⁿ` with
  `Γ`-parameters (`lemmaB_bounded`).
* `BoundedLemmaB`: **Lemma B for an open definable `A`** (`lemmaB_open`): `p(a) = max(δ, ρ_A(a))`, the least
  `γ ≥ δ` with `𝔬(a, γ) ⊆ A`, an `𝔬`-partition of `A` with graph definable over the base.
* `BoundedIotaDef`: `ι_f` with values in `Γ` (`iotaG`), **its graph definable over the base**
  (`iotaGraph_definable`), an `𝔬`-partition of `VFⁿ` (`iotaG_partition`).
* `BoundedKCCLinear`: base change of `KCC^⋄`; **`𝓕` is `KCC^⋄`-linear** (`fourierLin`, Remark 4.3) and a
  **`KCC^⋄`-module automorphism** (`fourierEquiv`, Corollary 4.11).
* **`BoundedPaper`: the statements in the paper's wording**, for a field-generated base (`[S.FieldGenerated]`,
  `Γ(S) = S.Gam`): Definition 4.7 (`schwartzSpace`, `schwartzSpace_eq_univ`), Theorem 4.6
  (`fourier_inversion_formula`), Proposition 4.10 (`fourier_mem_schwartz`, `fourier_vanishes_outside`,
  `fourier_constant_on_balls`), Corollary 4.11 (`fourierAutomorphism`), Proposition 4.4 (`convolution_formula`),
  Corollary 4.12 (`fourier_mul`), Theorem 4.13 (`plancherel_formula`), Definition 4.5 and Lemma 4.8 (`iota_f`),
  Lemma B (`GammaFamily`, `lemmaB`).
* `BoundedClosures`: the coding of `Γ`-parameters is narrow (`GammaFamily.value_const_large`, `value_zero_small`);
  base change of the transform (`kccBc_fourierAt`) and Proposition 4.10, constancy, at every pair of points
  (`fourier_constant_on_balls_all`); the radius `h(a)` (`exists_radius_on`); inversion at every point
  (`fourier_inversion_pointwise`); Proposition 4.10, first step: `f̂` vanishes outside `𝔠(0, -γ)` for some `γ ∈ Γ(S)` (`prop_4_10_first_step`).
* `BoundedIotaGeneral`: `ι_f` by the general construction (`DefRadius`, `iota_general`), Lemma 4.8 for a general
  radius function (`lemma_4_8_general`), existence of a radius function (`exists_defRadius`).
-/
