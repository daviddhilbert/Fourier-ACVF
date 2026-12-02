import FourierSection5.Basic
import FourierSection5.Kernel
import FourierSection5.Predistribution
import FourierSection5.RegularKernel
import FourierSection5.Sets
import FourierSection5.Regular
import FourierSection5.RegularCoherence
import FourierSection5.Pointwise
import FourierSection5.ConstBall
import FourierSection5.RegAveraging
import FourierSection5.Distribution
import FourierSection5.DistributionWD
import FourierSection5.DistBall
import FourierSection5.Support
import FourierSection5.Product
import FourierSection5.GammaGluing
import FourierSection5.LocConst
import FourierSection5.Tensor
import FourierSection5.TensorFubini
import FourierSection5.TensorPredist
import FourierSection5.GammaHeadIntegral
import FourierSection5.GammaRegular
import FourierSection5.PartitionBound

/-!
# Section 5: Definable distributions

Entry point of the library `FourierSection5`, Section 5 of Yimu Yin, *Fourier transform of the additive
group in algebraically closed valued fields*, over Sections 2–4 (`FourierSection2`–`FourierSection4`).

* `Basic`: `S⟨γ⟩` (`extG`, `extG_le`), almost integrable representatives (`AlmostIntRep`), values
  `valK`, integrals over open polydiscs `intBall`.
* `Kernel`: values of `x ↦ ∫_y K(y, x)` at points (`valueAt_headIntegralIter`).
* `Predistribution`: **Definition 5.1** (`PreData`, `Predist`).
* `RegularKernel`, `Regular`, `RegularCoherence`: the regular predistribution `𝔡_f` (`regular`).
* `Pointwise`, `ConstBall`, `RegAveraging`: products of almost integrable functions, equivalence from values,
  `∫_{𝔬(x,β)} f g = f(x) ∫_{𝔬(x,β)} g` for `f` uniformly constant, the averaging formula `𝐨_β^n ∫ h = ∫ R_β h`.
* `Distribution`, `DistributionWD`: **Definition 5.5** (`distVal`, `dist`), independence of `β`
  (`distVal_mono`, the case of Lemma 5.3 used there), of `α` and of the representative.
* `DistBall`: restriction to a larger base (`Predist.restrict`); `𝔡'(𝟙_{𝔬(a,γ)}) = 𝔡(a, γ)` (`dist_indRep_ball`).
* `Support`: **Definition 5.11** (`Predist.VanishesAt`, `Predist.Vanishes`, `Predist.supp`) and
  `dist_eq_zero_of_vanishesAt`.
* `GammaGluing`: gluing by compactness with `Γ`-parameters invariant under the codes (`exists_gamma_family`,
  `uniformizeGamma`), for the head integrals with `Γ`-parameters.
* `LocConst`: `∫_{𝔬(a,γ)} g = 𝐨_γ^n g(a)` for `g` constant on the ball; `𝔡_h(a, γ) = 𝐨_γ^n h(a)`
  (`regular_val_of_pairConst`, the last claim of Definition 5.15).
* `Tensor`, `TensorFubini`, `TensorPredist`: **Definition 5.16** (`tensorRep`, `PreData.tensor`; block Fubini
  `lebIter_tensorRep`, `integral_tensorRep`; `Predist.tensor`, `Predist.tensor_val`, `Predist.supp_tensor`).
* `GammaHeadIntegral`: head integrals with `Γ`-parameters on Section 2's `GFun` (`gHeadI`), Fubini
  `fibre_gHeadI`, `value_gHeadI`; built from one head preparation uniform in the codes of `γ`.
* `GammaRegular`: **Definition 5.1** with `𝔡 ∈ fn(VFⁿ × Γ, KCC)` (`GPredist`); the regular predistribution as a
  function on `VFⁿ × Γ` (`regG`, `fibre_regG`, `regularG`).
* `PartitionBound`: a definable `𝔬`-partition of `𝔬(a, γ)` is bounded by an element of `Γ(S)`
  (`exists_base_bound_ball`; Lemma 7.5 and definable completeness of `Γ`).
* `Product`: **Definition 5.15** (`f h ∈ 𝒮_n`: `schwartzRep_mulRep_loc`; `prodDist`, `prodDist_eq`).
-/
