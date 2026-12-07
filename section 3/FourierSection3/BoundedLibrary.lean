import FourierSection3.BoundedBase
import FourierSection3.BoundedProd
import FourierSection3.BoundedSmul
import FourierSection3.BoundedAgree
import FourierSection3.BoundedConv
import FourierSection3.BoundedSlice
import FourierSection3.BoundedComm
import FourierSection3.BoundedPerm
import FourierSection3.BoundedAssoc
import FourierSection3.BoundedAssoc2
import FourierSection3.BoundedKCC
import FourierSection3.BoundedKCCRing
import FourierSection3.BoundedExp
import FourierSection3.BoundedLemma31
import FourierSection3.BoundedBalls
import FourierSection3.BoundedRadius
import FourierSection3.BoundedReindex
import FourierSection3.BoundedIntegrable
import FourierSection3.BoundedKCCAction
import FourierSection3.BoundedIFnModule
import FourierSection3.BoundedProp39
import FourierSection3.BoundedFubiniIFn
import FourierSection3.BoundedCoVIFn
import FourierSection3.BoundedLemmaBInput
import FourierSection3.BoundedCharacter
import FourierSection3.BoundedCharacterN
import FourierSection3.BoundedLemma33
import FourierSection3.BoundedShearN
import FourierSection3.BoundedConvIFn
import FourierSection3.BoundedAssocN
import FourierSection3.BoundedConvKCC
import FourierSection3.BoundedLebConv
import FourierSection3.BoundedCharacterG
import FourierSection3.BoundedCharacterNG
import FourierSection3.BoundedCodes
import FourierSection3.BoundedConvSubgroup
import FourierSection3.BoundedLemma32
import FourierSection3.BoundedLemma34
import FourierSection3.BoundedLemma34Final
import FourierSection3.BoundedT35Defs
import FourierSection3.BoundedT35Section
import FourierSection3.BoundedT35Ring
import FourierSection3.BoundedT35Final
import FourierSection3.BoundedDualVol
import FourierSection3.BoundedCharacterGNm
import FourierSection3.BoundedCharacterNGNm
import FourierSection3.BoundedPaper
import FourierSection3.BoundedT35Laws

/-!
# Section 3 over the bounded coefficient ring `KRC^⋄`: entry point

Section 3 rebuilt over `KRC^⋄` (the ring of Forey and Yin's bounded objects, Section 2's
`Bounded*` modules). Namespace
`FourierSection3.Bdd`; the modules over the old ring `KRC` (which is the zero ring) are unchanged
and cannot be imported together with these.

* `BoundedBase`: base changes compose; base change of functions between settings (`funBc`);
  `pint_value_agree`: partial integrals of functions with agreeing fibres agree.
* `BoundedProd`: external products `(a, b) ↦ f(a) g(b)` (`prodFun`), `∫ f ⊠ g = ∫ f ∫ g`.
* `BoundedSmul`: `S.Fun n` is a `KRC^⋄`-module (`∫ c f = c ∫ f`); indicator functions of plain
  objects (`indFun`, `∫ 𝟙_D = [D]`).
* `BoundedAgree`: agreement of values over different sets of parameters (`Agr`).
* `BoundedConv`: invariance (`Inv W f`), the shear, the convolution `f * g` and `f ⋆ g = 𝐪 (f * g)`;
  convolution preserves invariance.
* `BoundedSlice`: values of partial integrals through slices; `𝟙_𝔐`, `𝟙_𝒪`; `𝟙_𝔐 ⋆ f = f`.
* `BoundedComm`: the substitution `x ↦ w - x`; `𝐣_{v(-1)} = 1`; commutativity of the convolution.
* `BoundedPerm`: coordinate permutations of functions.
* `BoundedAssoc`, `BoundedAssoc2`: associativity of the convolution.
* `BoundedKCC`, `BoundedKCCRing`: **`fn^b(Ω)`** (`FnOmega`), a commutative `KRC^⋄`-algebra;
  **`fn^b(VF/𝒪)`** (`fnVOIdeal`), an ideal; **`KCC^⋄`** (`KCC`); **`KRC^⋄ → KCC^⋄` injective**
  (`toKCC_injective`).
* `BoundedExp`: `e_c = 𝟙_{c + 𝔐}`, `e_c ⋆ e_d = e_{c + d}`; **`Ω(S) → (KCC^⋄)^×` injective with no
  hypothesis** (`kccExp_eq_iff`).
* `BoundedLemma31`: **Lemma 3.1** (`lemma_3_1`, `lemma_3_1_MM`, `lemma_3_1_OO`), the module `GammaFinite`
  over the bounded modules (it involves no coefficient ring).
* `BoundedBalls`: **`𝐨_γ 𝐜_{-γ} = 1`** for `γ = v(e)`, `e ∈ VF(S)` nonzero (`oD_mul_cD_inv`), with
  `𝐨_γ = 𝐣_γ 𝐪⁻¹` and `𝐜_{-γ} = 𝐣_{-γ} 𝐪`.
* `BoundedRadius`: **every function is locally constant at one radius named over the base**
  (`exists_uniform_radius`), from the uniform invariance of the objects of `μ_Γ VF^⋄`.
* `BoundedReindex`: reindexing of coordinates (`reindexFun`), slices at the last block
  (`lastSlice`), integrals over nested settings (`integral_agr_of_le`).
* `BoundedIntegrable`: representatives `F(d, x)` invariant under `𝔐` in `d`, **`ifn(VFⁿ)`**
  (`IFn`), `leb`, and the `KRC^⋄`-linear integral `integralIFn`; every function is integrable.
* `BoundedKCCAction`, `BoundedIFnModule`: the normalized convolution in `d` (`convFirst`), read off
  the last slices; **`ifn(VFⁿ)` is a `KCC^⋄`-module**.
* `BoundedProp39`: **Proposition 3.9**, `∫ c f = c ∫ f` (`integralIFn_smul`, `integralIFnKCC`),
  through `leb(c ⋆ F) = c ⋆ leb F` (Fubini over `S⁰⟨d⟩`).
* `BoundedFubiniIFn`: **Proposition 3.11** on `VFⁿ`: the inner integral (`innerIFn`,
  `integralIFn_inner`) and permutations of the coordinates (`permIFn`, `integralIFn_perm`), so the
  iterated integral in any order is the integral.
* `BoundedCoVIFn`: **change of variables** on `ifn` for translations (`integralIFn_translate`) and
  for scalings and shears (`integralIFn_unary : ∫ f ∘ φ⁻¹ = 𝐣_{v(c)} ∫ f`).
* `BoundedLemmaBInput`: **uniform local constancy** of representatives in `x`, uniformly in `d`
  and in a parameter block (`irep_uniform_radius`, `irep_uniform_radius_block`): the input of
  Lemma B, `ι_f` and Lemma 4.8 in the bounded setting.
* `BoundedCharacter`: **Lemma 3.14 in one variable** for open discs `𝔬(a, γ)` with `γ = v(e)`:
  `∫_{𝔬(a, γ)} exp(χ_b(x) + θ(c)) = vol(𝔬(a, γ)) exp(χ_b(a) + θ(c))` if `v(b) ≥ -γ`
  (`lemma_3_14_inside_KCC`) and `= 0` otherwise (`lemma_3_14_outside_KCC`); `pint_prodFun`.
* `BoundedCharacterN`: **Lemma 3.14 in `n` variables** for open polydiscs `∏ 𝔬(aᵢ, v(eᵢ))`
  (`charN`, `charNIFn`): `lemma_3_14_N_inside_KCC` (all `v(bᵢ) ≥ -v(eᵢ)`: the volume times
  `exp(χ_b(a) + θ(c))`) and `lemma_3_14_N_outside_KCC` (some `v(bᵢ) < -v(eᵢ)`: `0`), by induction
  through the inner integral of Proposition 3.11 and the one-variable case over `S⁰⟨x'⟩`.
* `BoundedLemma33`: **Lemma 3.3** (`lemma_3_3_MM`, `lemma_3_3_OO`, and `_obj` forms): an `𝔐`-invariant
  (`𝒪`-invariant) function has a representative, `[𝒪] (f * 𝟙_𝔐)` (`[𝔐] (f * 𝟙_𝒪)`), whose terms have the
  same fibre (points and forms) over any two points of one coset; `convFun_oo_left` (`𝟙_𝒪 * f = 𝐪 f`).
* `BoundedShearN`: block shears and negations (`unaryL`, `shearN`, `negN`), the substitution `x ↦ w - x`
  on `VFᵐ` (`integral_reflectN`), and the convolution on `VFᵐ` (`convN`), commutative and bilinear,
  invariant in the first coordinate when a factor is (`convN_firstInv`).
* `BoundedConvIFn`: the convolution of integrable functions (`ifnConv`, `convIFn`), commutative.
* `BoundedAssocN`: associativity (`convN_assoc`, `convIFn_assoc`), through `phiN(a, y, x) =
  h(a - y) g(y - x) f(x)` and the exchange of the inner blocks.
* `BoundedConvKCC`: **Proposition 3.16** completed: `c ⋆ (F * G) = F * (c ⋆ G)` (`convFirst_ifnConv`, a
  Fubini exchange), so the convolution on `ifn(VFⁿ)` is `KCC^⋄`-bilinear (`convIFn_smul_left`,
  `convIFn_smul_right`), associative and commutative.
* `BoundedLebConv`: `leb (F * G) = leb F * leb G` (`leb_convN`), so **`∫ (f * g) = ∫ f ∫ g`**
  (`integralIFn_convIFn`); **Lemma 3.15** for open polydiscs `∏ 𝔬(xᵢ, v(eᵢ))` (`lemma_3_15`:
  `∫ f = (∏ 𝐨_{v(eᵢ)})⁻¹ ∫ (f * box)`, `boxIFn`, `oProd_mul_cProd`).
* `BoundedCharacterG`, `BoundedCharacterNG`: **Lemma 3.14 for open, closed and mixed polydiscs**
  `∏ 𝔟ᵢ`, `𝔟ᵢ = 𝔬(aᵢ, v(eᵢ))` or `𝔠(aᵢ, v(eᵢ))` (`inD`, `dualD`, `volG`, `CharDataG`, `charNGIFn`):
  `lemma_3_14G_N_inside_KCC` (`vol(∏ 𝔟ᵢ) exp(χ_b(a) + θ(c))` when `b ∈ (∏ 𝔟ᵢ)^ι`, i.e. `v(bᵢ) ≥ -v(eᵢ)` for
  open and `> -v(eᵢ)` for closed factors) and `lemma_3_14G_N_outside_KCC` (otherwise `0`).
* `BoundedCodes`: codes of representatives (`CodesEq`, `value_agr_of_codesEq`, `exists_codes_radius`), the
  constant radius of constancy (`exists_definable_radius`), bounded supports (`exists_support_bound`, a radius
  in `Γ`), and **uniform Lemma 3.3** (`exists_mm_rep`: codes constant on the `𝔐`-cosets in `d`, for every `x`).
* `BoundedConvSubgroup`: **Proposition 3.16 for a subgroup `A`** (`ifnA`, `ifnAKCC`, `convIFnA`, commutative,
  associative, `KCC^⋄`-bilinear; functions vanishing off `A`, meaningful for `A` with nonempty interior).
* `BoundedLemma32`: **Lemma 3.2** for the fibres of a coordinate projection (`fibreRep`, `fibreIFn`,
  `lastSlice_innerFun`, `lemma_3_2`).
* `BoundedLemma34`: **Lemma 3.4** from Section 2's `RV`-code statement, taken as the explicit hypothesis
  `RVCodeHyp S` (`lemma_3_4_of_rvCodeHyp`: `f = f' + f''`, `f'` vanishing off finitely many cosets of `𝒪`, `f''`
  `𝒪`-invariant); the exceptional set as a plain bounded object (`excObj`, `FinCosets`); `lemma_3_4_of_exc`,
  `lemma_3_4_of_code`.
* `BoundedLemma34Final`: **Lemma 3.4, unconditional** (`rvCodeHyp`: Section 2's `Setting.exists_rv_code_exc`
  discharges `RVCodeHyp S`; `lemma_3_4_bounded`).
* `BoundedT35Defs`: the objects of **Theorem 3.5** (in a bounded form): `fn(K × Ω)`
  (`fnKO`), `fn(K)[Ω]` (`fnKOfin`: `t`-support a definable finite union of cosets of `𝔐`), `fn¹(K)[Ω]` (`fn1`),
  `ρ(p)(d) = 𝐪 ∫_y p(y, d - y)` (`rhoFun`, `rhoLin`, `rhoKCC = σ ∘ ρ`), `𝒜 = ker ρ`.
* `BoundedT35Section`: **Theorem 3.5 as a `KRC^⋄`-linear isomorphism** `fn(K)[Ω]/(fn¹(K)[Ω] + 𝒜) ≃ KCC^⋄`
  (`theorem_3_5`), from the section `s(g)(t, s) = 𝟙_E(t) 𝟙_𝒪(s) g(t + s)` (`secFun`, `rho_secE`), surjectivity
  (`rhoKCC_surjective`, through `lemma_3_4_bounded`) and the kernel (`ker_rhoKCC`), with two hypotheses discharged
  in `BoundedT35Final`: `CentresHyp S` (definable centres of the cosets of `𝔐`, one in each coset of `𝒪`, for a
  definable finite union of cosets of `𝒪`) and `MinkowskiHyp S` (the sum of two definable subsets of `VF` is
  definable).
* `BoundedT35Ring`: **Theorem 3.5, the product**: `p ⋆ p' = 𝐪² (p * p')` on `VF²` (`starK`); `fn(K)[Ω]` is closed
  under `⋆` (`starK_mem`); `ρ(p ⋆ p') = ρ(p) ⋆ ρ(p')` (`rhoFun_starK`, through `rhoIntegrand_convN`);
  `fn¹(K)[Ω] + 𝒜` absorbs `⋆` (`ker_absorb`); `theorem_3_5_mul`: the isomorphism is multiplicative.
* `BoundedT35Final`: **Theorem 3.5, unconditional**: Section 2's `Setting.exists_coset_centres` and
  `Setting.minkowski_definable` discharge the two hypotheses (`centresHyp`, `minkowskiHyp`);
  `theorem_3_5_bounded`, `theorem_3_5_bounded_mul`, `ker_absorb_bounded`.
* `BoundedDualVol`: **`𝐨_γ 𝐜_{-γ} = 1` for every `γ` with `γ, -γ` named over the base** (`oD_mul_cD_named`), by the
  paper's dual-volume argument on `VF²` (`T = {|x| < |g|, |y| < |h|, |xy| < 1}`, `H` with `|xy - 1| < 1`, `A`; the
  slice of `H` is the slice of `𝟙_T - 𝟙_A` translated by `x⁻¹`; `dual_pair`); **Lemma 3.15 for named radii**
  (`boxFun`, `boxIFnG`, `lemma_3_15G`).
* `BoundedCharacterGNm`, `BoundedCharacterNGNm`: Lemma 3.14 in one and `n` variables with radii `v(e)` named over the
  base, `e` any field element (copies of `BoundedCharacterG`, `BoundedCharacterNG` with suffix `Nm`; the originals,
  with `e` a point of the base, are kept for the callers in Sections 4 and 5).
* **`BoundedPaper`** (namespace `FourierSection3.Bdd.Paper`): **the headline statements for a field-generated base**
  `[S.FieldGenerated]`, radii `γ : S.Gam` (`Γ(S)`), classes `S.oo γ`, `S.cc γ`: `oo_mul_cc_inv` (`𝐨_γ 𝐜_{-γ} = 1`),
  Lemma 3.14 (`lemma_3_14_inside`, `lemma_3_14_outside`, `charIFn`, `volPoly`, `DualCond`), Lemma 3.15 (`lemma_3_15`,
  `lemma_3_15_vol`, `polyDiscIFn`), Lemma 3.4 (`lemma_3_4 : fnOmegaFin S ⊔ fnVO S = ⊤`, with definable finite unions of
  cosets of `𝒪`), `exists_radius_gam`; scaling and `𝐦_η` (`disc_scale`, `oo_mul_valueOf`, `cc_mul_valueOf`,
  `mm_eq_oo_cc`, `mm_eq_cc_oo`), dual polydiscs (`volPoly_mul_dual`, `volPoly_mul_dual_eta`).
* `BoundedT35Laws`: `KCC^⋄ ≠ 0` (`kcc_nontrivial`); `e_ω` for every `ω ∈ Ω(S)` (`exists_base_point_of_coset`,
  `kccExpBall`, `kccExpBall_eq_iff`, `isUnit_kccExpBall`); the unit `𝟙_{𝔐×𝔐}` and associativity of `⋆` (`oneK`,
  `starKb_one_left/right`, `starKb_assoc`); `fn¹(K)[Ω]` an ideal (`fn1_starKb`); `fn(K)` and `fn^b(Ω)_fin` subrings
  (`fnK`, `fnOmegaFinRing`); the embedding `fn(VFⁿ) ↪ ifn(VFⁿ)` (`embIFn`, `embIFn_injective`); the
  generators with a constant shift, `p − A_{(t,−t)} p ∈ 𝒜` (`antiDiag`, `rhoFun_antiDiag`, `gen_mem_ker`); hypothesis-free
  `rhoKCC_surjective_bounded`, `ker_rhoKCC_bounded`, `starKb_comm`.
-/
