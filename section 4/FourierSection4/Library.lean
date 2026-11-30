import FourierSection4.Terms
import FourierSection4.HeadShift
import FourierSection4.Fourier
import FourierSection4.Pointwise
import FourierSection4.ConvolutionFormula
import FourierSection4.InversionSetup
import FourierSection4.InversionBlocks
import FourierSection4.Inversion
import FourierSection4.Schwartz
import FourierSection4.BoundedSupport
import FourierSection4.Unconditional
import FourierSection4.KCCLinearity
import FourierSection4.Link
import FourierSection4.Global
import FourierSection4.Automorphism
import FourierSection4.GlobalInversion
import FourierSection4.Product
import FourierSection4.ConvolutionGlobal
import FourierSection4.SchwartzProduct
import FourierSection4.Corollary412
import FourierSection4.SchwartzConv
import FourierSection4.Plancherel
import FourierSection4.PlancherelClassical
import FourierSection4.ConstOn
import FourierSection4.LocallyConstant
import FourierSection4.GenericCodes
import FourierSection4.UniformRadius
import FourierSection4.LemmaB
import FourierSection4.PlancherelGeneral
import FourierSection4.IotaF
import FourierSection4.SchwartzPointwise
import FourierSection4.HiddenFamilies
import FourierSection4.UniformRadiusRel
import FourierSection4.LemmaBGamma
import FourierSection4.LemmaBGammaFn
import FourierSection4.Normalization
import FourierSection4.LemmaBDefinable
import FourierSection4.LemmaBZero
import FourierSection4.MuPartition
import FourierSection4.IotaNormalized

/-!
# Section 4: Integration with an additive character

Entry point of the library `FourierSection4`.

* `Terms`, `HeadShift`: point maps given by polynomial terms; translations of the integrated block
  and the invariance of head integrals under them.
* `Fourier`, `Pointwise`: the Fourier transform on representatives, Lemma 4.2, Remark 4.3.
* `ConvolutionFormula`: `∫ (f * g) = ∫ f ∫ g` and Proposition 4.4.
* `InversionSetup`, `InversionBlocks`, `Inversion`: Theorem 4.6.
* `Schwartz`, `BoundedSupport`: Lemma 4.9, uniform constancy, Definition 4.7 (with a uniform radius),
  Proposition 4.10.
* `KCCLinearity`: `(c f)^(b) = [c] f̂(b)`. `Link`: values of the global transform are the pointwise ones.
* `Unconditional`: Theorem 4.6 and Proposition 4.10 with Section 3's proof of `𝐨_γ 𝐜_{-γ} = 1`.
* `Global`: base change of representatives, invariance from slices, Proposition 4.10 in global form.
* `Automorphism`, `GlobalInversion`: Corollary 4.11 (`𝓕` maps `𝒮_n` onto `𝒮_n`, inversion at every
  definable point and as an identity of functions, injectivity, surjectivity).
* `Product`: the pointwise product of `KCC`-valued functions (`mulRep`).
* `ConvolutionGlobal`: `𝓕(f * g) = 𝓕f · 𝓕g` as an identity of functions.
* `SchwartzProduct`, `SchwartzConv`: `𝒮_n` is closed under the pointwise product and under convolution.
* `Corollary412`, `SchwartzConv`: Corollary 4.12, `𝓕(fg) = 𝓕f * 𝓕g` on `𝒮_n`.
* `Plancherel`: Theorem 4.13 and the classical form `∫ f̂ g = ∫ f ĝ` on `𝒮_n`; `𝓕(ǧ) = ĝ(-·)`.
* `ConstOn`: constancy on a polydisc of any radius, in witness form; equivalent to `ConstAt` for
  base radii.
* `LocallyConstant`: Definition 4.5 (`LocConstAt`, on Section 3's `PairConst`); Theorem 4.6 at every
  point of local constancy (with Section 3's definable radius).
* `PlancherelClassical`: the classical form on `ifn^b` (Fubini and a translation), exact on representatives.
* `GenericCodes`: Lemma 8.9 at generic points for the codes of a representative; a generic translate of
  `d` inside its coset of `𝔐`; the codes are locally constant at `(a, d)` for generic `a` and every `d`.
* `UniformRadius`: the least radius of code constancy along the fibre over a generic `a` is an open-disc
  partition with definable graph; Lemma 7.5 (Forey–Yin, Lemma 2.53) bounds it on a closed ball.
* `LemmaB`: Lemma B with `l = 0` (local constancy at every point generic over the base); Theorem 4.6 for
  almost all `a` (at every generic point), pointwise over `S⟨a⟩` and as a statement about slices.
* `PlancherelGeneral`: the integral only sees values at generic points (Lemma A); Theorem 4.13 for
  `f, f̂, g ∈ ifn^b`.
* `IotaF`: `ι_f` (Definition 4.5) from Section 3's definable radius; constancy on `𝔬(a, ι_f(a))`,
  `𝔬`-partition, definable graph; Lemma 4.8 (bounded on closed polydiscs, by Lemma 7.5).
* `HiddenFamilies`, `UniformRadiusRel`, `LemmaBGamma`, `LemmaBGammaFn`: Lemma B with `Γ`-parameters (`γ = v(c)`,
  codes `rv`-invariant in `c`), for normalized representatives and for integrable functions.
* `SchwartzPointwise`: Definition 4.7 in the paper's form (locally constant at every point) implies the
  accepted uniform form (`schwartzRep_of_locConst`).
* `Normalization`, `LemmaBDefinable`, `LemmaBZero`: **Lemma B** as stated: for `f` on `A × Γ^l` (`A` open and
  definable, no bound of the supports), a definable `A' ⊆ A` with `dim_VF (A ∖ A') < n` and a definable
  `𝔬`-partition `p` of `A'` with `𝔬(a, p(a)) ⊆ A'` and `f(-, γ)` constant on `𝔬(a, p(a))` for every `γ`
  (`lemmaB_gamma_definable`, `lemmaB_definable`); Theorem 4.6 outside a definable set of smaller dimension
  (`fourier_inversion_ae_definable`).
* `MuPartition`, `IotaF`, `IotaNormalized`: `ι_f` on a definable set `A` (Definition 4.5), with `h ≥ μ`; for a
  function vanishing outside `𝔬(0, α)`, `ι_f(a) = v(a)` outside `𝔬(0, α)`; **Lemma 4.8**
  (`lemma_4_8_global`, `lemma_4_8_schwartz`).
-/
