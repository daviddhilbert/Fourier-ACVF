import FourierSection3.Indicator
import FourierSection3.BaseChangeFn
import FourierSection3.Bases
import FourierSection3.Invariance
import FourierSection3.Integrable
import FourierSection3.AffineMaps
import FourierSection3.LinearForms
import FourierSection3.Valuations
import FourierSection3.ShiftInvariance
import FourierSection3.ProductFubini
import FourierSection3.Polydiscs
import FourierSection3.CharacterIntegrals
import FourierSection3.Embeddings
import FourierSection3.KCCRing
import FourierSection3.Permutations
import FourierSection3.BallVolumes
import FourierSection3.KCCUnit
import FourierSection3.ConvAssoc
import FourierSection3.KCCAlgebra
import FourierSection3.Fubini
import FourierSection3.IteratedIntegrals
import FourierSection3.IfnChangeOfVariables
import FourierSection3.KCCLinear
import FourierSection3.BlockFubini
import FourierSection3.ConvIfn
import FourierSection3.ConvAssocIfn
import FourierSection3.TermMaps
import FourierSection3.ConvKCCLinear
import FourierSection3.ConvBounded
import FourierSection3.SphereVolumes
import FourierSection3.PolydiscVolumes
import FourierSection3.Averaging
import FourierSection3.GammaFinite
import FourierSection3.FibreRows
import FourierSection3.ExceptionalCosets
import FourierSection3.Decomposition
import FourierSection3.GammaPull
import FourierSection3.Recenter
import FourierSection3.Lemma33
import FourierSection3.CosetCenters
import FourierSection3.T35Basic
import FourierSection3.T35Rho
import FourierSection3.T35Section
import FourierSection3.T35SectionRho
import FourierSection3.T35SectionMem
import FourierSection3.T35Families
import FourierSection3.T35Main
import FourierSection3.LinearCoV
import FourierSection3.T35Mult
import FourierSection3.T35Closure
import FourierSection3.T35Ring
import FourierSection3.T35Unit
import FourierSection3.T35ConvLaws
import FourierSection3.T35UnitLaw
import FourierSection3.BallProduct
import FourierSection3.SubgroupConv
import FourierSection3.RecenterGen
import FourierSection3.Lemma33RV
import FourierSection3.IfnJacobian
import FourierSection3.IfnCoV
import FourierSection3.T35Fn1Ideal
import FourierSection3.IfnModule
import FourierSection3.CharacterIntegralsG
import FourierSection3.Codes
import FourierSection3.ValueWitness
import FourierSection3.Uniformize
import FourierSection3.PairConstancy
import FourierSection3.DiscFamilies
import FourierSection3.DefinableRadius
import FourierSection3.CodeEquality
import FourierSection3.RecenterFamily
import FourierSection3.UniformLemma33
import FourierSection3.LastBoundBase
import FourierSection3.OODecomposition
import FourierSection3.Restriction
import FourierSection3.OODecompositionCodes
import FourierSection3.UniformizeMixed
import FourierSection3.GammaCosetUnion
import FourierSection3.CentresGeneric
import FourierSection3.PhiCodes
import FourierSection3.UniformLemma33Inv
import FourierSection3.UniformCosetBound

/-!
# Section 3: Integrable functions

Entry point of the library `FourierSection3`, Section 3 of Yimu Yin, *Fourier transform of the
additive group in algebraically closed valued fields*, with the corrections of the formalization,
over Section 2 (`FourierSection2`) and the pinned `integration_in_acvf`.

* `FourierSection3.Indicator`: indicator functions `𝟙_D` of definable sets and restrictions.
* `FourierSection3.BaseChangeFn`: base change of representatives, functions and integrals along
  `S ≤ T` (the integral over `S⟨d⟩` maps to the integral over `S⟨d, e⟩`).
* `FourierSection3.Bases`: base changes compose; inclusions of the bases `S⟨x⟩`.
* `FourierSection3.Invariance`: invariance in the last coordinate and its
  preservation by head integrals.
* `FourierSection3.Integrable`: `fn^b(Ω)`, `fn^b(VF/𝒪)`, `KCC`, `leb`, integrable functions and
  Proposition 3.9.
* `FourierSection3.AffineMaps`: `[r]₀ = 1` for `v(r) = 0`; translations and reflections preserve
  integrals.
* `FourierSection3.LinearForms`, `Valuations`: codes of linear forms, the point map
  `(x, d) ↦ d - x·b - c`, balls `{v(x) > γ}`, valuation estimates.
* `FourierSection3.ShiftInvariance`: invariance under `x ↦ x + u e`, preserved by head integrals.
* `FourierSection3.ProductFubini`: `leb(g(x) k(d)) = (∫ g) k`.
* `FourierSection3.Polydiscs`: open polydiscs `𝔬(a, γ)` and their volumes.
* `FourierSection3.CharacterIntegrals`: `e_ω` (`expClass`) and Lemma 3.14.
* `FourierSection3.Embeddings`: `KRC → KCC`, `x ↦ e_x`, injective.
* `FourierSection3.KCCRing`: the normalized convolution on `fn^b(Ω)`: invariance, boundedness,
  commutativity, and `fn^b(VF/𝒪)` an ideal.
* `FourierSection3.Permutations`: coordinate permutations preserve integrals.
* `FourierSection3.BallVolumes`: `∫ 𝟙_{𝔬(0,γ)} = 𝐨_γ` and `vol(𝔐) = 𝐪⁻¹` (`integral_ball`, `integral_mm`).
* `FourierSection3.KCCUnit`: `𝟙_𝔐` is the unit of the normalized convolution.
* `FourierSection3.ConvAssoc`: base change commutes with convolution; the convolution is
  `KRC`-bilinear and associative (`conv_assoc`, `mulOmegaFn_assoc`).
* `FourierSection3.KCCAlgebra`: `KCC` is a commutative `KRC`-algebra; `KRC → KCC`
  is an injective ring map; `C ↦ e_C` is a homomorphism `VF(S) → KCC^×` with kernel `𝔐(S)` when
  `KRC ≠ 0`.
* `FourierSection3.Fubini`: slices `F(·, d)`, `leb(F)(d) = ∫ F(·, d)`; `leb` is invariant under
  permutations and translations of the integrated coordinates.
* `FourierSection3.IteratedIntegrals`: iterated integrals and Proposition 3.11.
* `FourierSection3.IfnChangeOfVariables`: change of variables on `ifn` for permutations and
  translations (special cases).
* `FourierSection3.KCCLinear`: the action of `KCC` on `ifn` (normalized convolution of the values)
  and `∫ x f = x ∫ f` (Proposition 3.9, `KCC`-linearity).
* `FourierSection3.BlockFubini`: slices at a trailing block of coordinates and
  `(headIntegralIter (j+1) K)(t) = ∫ K(·, t)`.
* `FourierSection3.ConvIfn`: the convolution of integrable functions on `VF^{m+1}` (Proposition 3.16):
  integrable, well defined on classes, `KRC`-bilinear, commutative.
* `FourierSection3.ConvAssocIfn`: associativity of that convolution (exchange of two blocks of
  integration and a translation over `S⟨a, d⟩`).
* `FourierSection3.TermMaps`: point maps whose coordinates are terms (projections, constants of the
  base, subtraction).
* `FourierSection3.ConvKCCLinear`: `KCC`-bilinearity of the convolution of integrable functions.
* `FourierSection3.ConvBounded`: Corollary 3.17, `ifn^b(VF^{m+1})` is closed under convolution and is
  a commutative ring (without unit).
* `FourierSection3.SphereVolumes`: `∫ 𝟙_{v⁻¹(γ)} = 𝐚_γ` and `∫ 𝟙_{𝔠(0,γ)} = 𝐜_γ`.
* `FourierSection3.PolydiscVolumes`: `∫ g(z) h(t) = (∫ g)(∫ h)` for two blocks; volumes of polydiscs with
  equal radii, `𝐨_γ^{m+1}` and `𝐜_γ^{m+1}`.
* `FourierSection3.Averaging`: Lemma 3.15 (averaging formula), with `𝐨_γ 𝐜_{-γ} = 1` as an
  explicit hypothesis; the identity for `γ = v(c)`, `c ∈ RV(S)^×` (`ballProduct_of_unit`).
* `FourierSection3.GammaFinite`: Lemma 3.1: a definable family of pairwise disjoint balls
  (in particular of `𝔐`-cosets or `𝒪`-cosets) with a definable finite-to-one map to `Γ^l` is finite.
* `FourierSection3.FibreRows`: equal fibres of a representative at `x` and `y` give equal values
  after base change.
* `FourierSection3.ExceptionalCosets`: fibre codes of representatives on `VF`; by Lemma 3.18 of
  *Special transformations* they are constant on all but finitely many cosets of `𝒪`; the union
  of the exceptional cosets is definable.
* `FourierSection3.Decomposition`: `fn^b(Ω)_fin` and Lemma 3.4,
  `fn^b(Ω) = fn^b(Ω)_fin + fn^b(VF/𝒪)`.
* `FourierSection3.GammaPull`: Section 2's pullback of representatives along maps whose
  preimages of `Γ`-definable sets are `Γ`-definable (`GPointMap`), with `(θ^* F)(z) = F(θ z)`.
* `FourierSection3.Recenter`: the map sending each point of an exceptional coset to the centre of
  the coset (special-transformations Lemmas 3.13 and 3.18).
* `FourierSection3.Lemma33`: Lemma 3.3 for `fn(VF)^𝔐` and `fn(VF)^𝒪` (any additive subgroup
  definable over `S`).
* `FourierSection3.CosetCenters`: centres of a finite definable family of cosets (special-transformations
  Lemma 3.13), the centre relation and the set `E = ⋃ (c(D) + 𝔐)`.
* `FourierSection3.T35Basic`, `T35Rho`: `fn(K × Ω)`, `fn(K)[Ω]`, `fn¹(K)[Ω]` and the `KRC`-linear map
  `ρ : fn(K)[Ω] → fn^b(Ω)`, with `ρ(fn¹) ⊆ fn^b(VF/𝒪)`.
* `FourierSection3.T35Section`, `T35SectionRho`, `T35SectionMem`: the section
  `s(g)(t, s) = 𝟙_E(t) 𝟙_𝒪(s) g(t + s)` with `ρ(s(g)) = g`.
* `FourierSection3.T35Families`: the families of cosets of `𝒪` used for the section.
* `FourierSection3.T35Main`: Theorem 3.5 as an isomorphism of `KRC`-modules
  `fn(K)[Ω]/(fn¹(K)[Ω] + 𝒜) ≃ KCC` induced by `ρ` (`theorem_3_5`).
* `FourierSection3.LinearCoV`: invariance of the integral under linear maps with determinant `±1`
  given by terms.
* `FourierSection3.T35Mult`: `ρ(𝐪² (p * p')) = ρ(p) ⋆ ρ(p')` (`rhoFn_conv`).
* `FourierSection3.T35Closure`: `fn(K)[Ω]` is closed under the normalized convolution (`starFn_mem`).
* `FourierSection3.T35Ring`: Theorem 3.5 as a ring isomorphism (`theorem_3_5_ring`), the product of
  the quotient being induced by the convolution (`kq_mk_mul`).
* `FourierSection3.T35Unit`: `𝟙_{𝔐×𝔐} ∈ fn(K)[Ω]`, `ρ(𝟙_{𝔐×𝔐}) = 𝟙_𝔐`, and the unit of the quotient
  is the class of `𝟙_{𝔐×𝔐}` (`kq_one_eq`).
* `FourierSection3.T35ConvLaws`: the normalized convolution on `VF²` is commutative and associative
  (`starFn_comm`, `starFn_assoc`), so also on `fn(K)[Ω]` before the quotient; `𝒜` and
  `fn¹(K)[Ω] + 𝒜` are ideals.
* `FourierSection3.T35UnitLaw`: `𝟙_{𝔐×𝔐}` is the unit of `⋆` on `fn(K)[Ω]` (`oneK_starK`).
* `FourierSection3.BallProduct`: `𝐨_γ 𝐜_{-γ} = 1` for every `γ ∈ Γ(S)` (`ballProductHyp`), hence
  Lemma 3.15 without hypothesis (`lemma_3_15'`).
* `FourierSection3.SubgroupConv`: Proposition 3.16 and Corollary 3.17 for a definable subgroup
  `A ⊆ VF^{m+1}` (`convIfnA`, `convIfnA_comm`, `convIfnA_assoc`, `IfnBA.nonUnitalCommRing`).
* `FourierSection3.RecenterGen`: recentering along any centre relation definable over `S`.
* `FourierSection3.Lemma33RV`: Lemma 3.3 for `fn(VF^×)^{1+𝔐}` (`lemma_3_3_rv`).
* `FourierSection3.IfnJacobian`: the Jacobian transform `φ^jcb` on `ifn(VF^{m+1})` for a
  `Γ`-definable bijection `φ : X → Y` (`jacIfn`).
* `FourierSection3.IfnCoV`: change of variables on `ifn`, `∫_X f = ∫_Y φ^jcb(f)` for `f ∈ ifn(X)`
  (`integralIfn_jacIfn`), and `φ^jcb(f) ∈ ifn(Y)` (`jacIfn_mem_ifnA`).
* `FourierSection3.T35Fn1Ideal`: `fn¹(K)[Ω]` is an ideal of `fn(K)[Ω]` (`starK_mem_fn1`).
* `FourierSection3.IfnModule`: `ifn(VF^{m+1})` is a `KCC`-module (`IfnK.module`) and `∫` is
  `KCC`-linear (`integralIfnKCC`), Proposition 3.9.
* `FourierSection3.CharacterIntegralsG`: Lemma 3.14 for every polydisc, open, closed or mixed
  (`lemma_3_14_inside_gen`, `lemma_3_14_outside_gen`).

Definable families (inputs of Lemma B, of the definable radius `ι_f` and of Lemma 4.8):
* `FourierSection3.Codes`: the code of a term at a point (the fibre of its density graph), a
  definable function into `P(RV^m)` in the format of *Special transformations*, Lemma 8.9
  (`code`, `codeGraph`, `codeGraph_definable`, `rvFibre_codeGraph`); equal codes give equal values
  (`krcExt_krcValue_eq_of_code`, `CodesEq`, `krcExt_value_eq_of_codesEq`).
* `FourierSection3.ValueWitness`: the points where two functions have equal values form a union of
  definable sets (`fn_value_eq_iff_valid`), with compactness (`fn_eq_on_definable_base`).
* `FourierSection3.Uniformize`: fibres at parameters, promotion of sets definable over `S⟨c⟩` to
  families over `S`, and gluing by compactness (`uniformize`).
* `FourierSection3.PairConstancy`, `DiscFamilies`, `DefinableRadius`: constancy `f(x) = f(x')` in
  `KCC_{x,x'}` (`PairConst`), witnessed by formulas (`pairEq_iff_valid`); a definable radius of
  constancy (`exists_definable_radius`) and, at a definable point, a radius in `Γ(S)`
  (`exists_base_radius`).
* `FourierSection3.CodeEquality`, `RecenterFamily`, `UniformLemma33`: Lemma 3.3 uniformly in a
  parameter: an `𝔐`-invariant function has a representative whose codes are constant on the cosets
  of `𝔐` in the last coordinate (`exists_mm_codes`).
* `FourierSection3.LastBoundBase`: a support bound in the last coordinate can be taken in `Γ(S)`
  (`exists_lastBound_base`, `exists_lastBound_base_of_mem`).
* `FourierSection3.OODecomposition`: Lemma 3.4 uniformly in a parameter: the restriction of an
  integrable function to its `𝒪`-exceptional set, a finite union of cosets of `𝒪` at each parameter,
  has the same class in `ifn` (`exists_ooDecomposition`); normalized representatives
  (`exists_normal_rep`); equal codes give constancy (`pairConst_of_codesEq`).
* `FourierSection3.Restriction`: restriction of representatives to a definable set, with codes empty
  off the set (`resFRep`, `mk_resFRep`, `code_resFRep_not_mem`, `codesEq_resFRep`).
* `FourierSection3.OODecompositionCodes`: the decomposition of Lemma 3.4 uniformly in a parameter, with
  codes empty off a finite union of cosets of `𝒪` (`exists_ooDecomposition_codes`).
* `FourierSection3.UniformizeMixed`: gluing by compactness over parameters with `RV` coordinates
  (`uniformizeMixed`); values of codes of the base are definable `Γ`-points (`gammaClosure_cval`,
  `definable_of_gamma_codes`).
* `FourierSection3.GammaCosetUnion`: over `RV`-parameters, a union of `𝒪`-invariant finite unions of
  cosets of `𝒪` is a finite union of cosets of `𝒪` (`finite_cosets_over_rv`).
* `FourierSection3.CentresGeneric`: centres of the exceptional cosets of a finite list of definable
  functions `VF → P(RV^k)` (`cRelF`).
* `FourierSection3.PhiCodes`, `UniformLemma33Inv`: for `Γ`-parameters coded by a block `c` of `VF`
  coordinates, representatives whose codes depend on `c` only through `rv(c)` (`RvInv`); the
  normalizations of Lemmas 3.3 and 3.4 keep this property (`exists_mm_codes_inv`,
  `exists_ooDecomposition_codes_inv`), the centres being chosen independently of `c`.
* `FourierSection3.UniformCosetBound`: for such a set `E`, one finite family of cosets of `𝒪` at each
  `a` covers the fibres at all `c` (`cosets_uniform_in_c`), so the codes vanish at `(c, a, d)` for
  `d ∉ Fs(a) + 𝒪` (`exists_ooDecomposition_codes_inv_uniform`).
-/
