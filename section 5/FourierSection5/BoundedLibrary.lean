import FourierSection5.BoundedBall
import FourierSection5.BoundedBC
import FourierSection5.BoundedFourierBall
import FourierSection5.BoundedDist
import FourierSection5.BoundedPBall
import FourierSection5.BoundedTensor
import FourierSection5.BoundedBallOps
import FourierSection5.BoundedQBall
import FourierSection5.BoundedRegular
import FourierSection5.BoundedPieces
import FourierSection5.BoundedFourierDist
import FourierSection5.BoundedProdDirac
import FourierSection5.BoundedTensorDist
import FourierSection5.BoundedSupport
import FourierSection5.BoundedTranslate
import FourierSection5.BoundedConvDist
import FourierSection5.BoundedLocal
import FourierSection5.BoundedUniq
import FourierSection5.BoundedVarPartition
import FourierSection5.BoundedAlmostInt
import FourierSection5.BoundedPaper
import FourierSection5.BoundedPartition
import FourierSection5.BoundedLemma56
import FourierSection5.BoundedLemma56Cases
import FourierSection5.BoundedClosure
import FourierSection5.BoundedConvFormula
import FourierSection5.BoundedLemma53Iota
import FourierSection5.BoundedVarPartitionNm
import FourierSection5.BoundedNested
import FourierSection5.BoundedEscape
import FourierSection5.BoundedPaperUniq
import FourierSection5.BoundedVanishRadius

/-!
# Section 5 over the bounded coefficient ring `KRC^⋄`: entry point

Section 5 rebuilt over `KRC^⋄`, on the bounded chains of Sections 3 and 4 (`FourierSection3.Bdd`,
`FourierSection4.Bdd`). Namespace `FourierSection5.Bdd`. Not imported by `FourierSection5.Library` (the old chain and
the bounded chain cannot be imported together).

* `BoundedBall`: indicators of open polydiscs `𝟙_{𝔬(a, v(e))}`, their integrals `𝐨_{v(e)}ⁿ` and values.
* `BoundedBC`: base change of `KCC^⋄`; values `valAt f x ∈ KCC^⋄(T)` at points of the base.
* `BoundedFourierBall`: Fourier transforms of ball indicators; `(g * 𝟙_{𝔬(0,v(r))})(a) = ∫_{𝔬(a,v(r))} g`; averaging.
* `BoundedDist`: **Definition 5.1** (`Dist`, ball values `Dist.val`), **Definition 5.5** (`Dist.funct`, well defined),
  `𝔡'(𝟙_{𝔬(a,γ)}) = 𝔡(a, γ)` (`funct_indBall`), extensionality (`Dist.ext_funct`).
* `BoundedPBall`: the ball `𝔬(0, v(c))` with the radius a parameter, `pIFn` in `ifn(VF^{1+n})`.
* `BoundedTensor`: the tensor product `tensorIFn`, `(f ⊗ g)(x, y) = f(x) g(y)`.
* `BoundedBallOps`: products and convolutions of balls, the adjunction `∫ k (g * b) = ∫ (k * b(-·)) g`, the closed
  box; the family of a regular distribution and its coherence.
* `BoundedQBall`: the indicator of `{(c, x, y) : |c₂| ≤ |c| ≤ |c₁|, |x| ≤ |e|, |y - x| < |c|}`.
* `BoundedRegular`: fibres of inner integrals; **regular distributions** `regDist g` (all fields, including local
  uniformity), `𝔡_g'(f) = ∫ f g` (`funct_regDist`).
* `BoundedPieces`: distributions given by pieces `G_{c,e}` with ball values `∫_{𝔬(a, v(c))} G_{c,e}` (`Pieces.toDist`).
* `BoundedFourierDist`: **Lemma 5.8, Definition 5.9, Theorem 5.10** (`fourierDist`, `𝔡̂'(f) = 𝔡'(f̂)`); `(𝔡_g)^ = 𝔡_ĝ`.
* `BoundedProdDirac`: **Definition 5.15** (`prodDist`, `(h 𝔡)'(f) = 𝔡'(f h)`); the Dirac distribution; `δ̂₀` is not
  the regular distribution of any `h ∈ ifn(VFⁿ)` (`fourier_dirac_not_regular`), so Lemma 5.14 needs `ifn^a_n`.
* `BoundedTensorDist`: Fubini for tensor products; **Definition 5.16** (`tensorDist`, ball values, functional on
  tensors, `𝓕(𝔡₁ ⊗ 𝔡₂) = 𝔡̂₁ ⊗ 𝔡̂₂`); extensionality by ball values.
* `BoundedSupport`: **Definition 5.11** in the bounded form `supp 𝔡 ⊆ 𝔠(0, γ)` (`Dist.VanishOff`), **Lemma 5.13**
  (bounded form), supports of `δ₀`, `𝔡_g`, `h 𝔡`, `𝔡₁ ⊗ 𝔡₂`.
* `BoundedTranslate`: values of translates, `(f(· - w))^ = f̂ exp_w`, `(g * h)(a) = ∫ g(-y) h(y + a) dy`, additivity of
  `𝔡'`.
* `BoundedConvDist`: **Definition 5.17, Lemma 5.18** (`convDist`, `(𝔡₁ * 𝔡₂)(a, v(c)) = 𝔡₁'(𝔡₂(a - ·, v(c)) 𝟙_{box})`),
  `δ₀ * 𝔡 = 𝔡`.
* `BoundedLocal`: Lemma 5.14 and Theorem 5.19 on a box `U`: `𝟙_U 𝔡̂ = 𝔡_{h_U}`, `𝟙_U 𝓕(𝔡₁ * 𝔡₂) = h_U 𝔡̂₂`.
* `BoundedUniq`: Lemma 5.2 with a uniform radius (`Dist.eq_of_small_radii`).
* `BoundedVarPartition`: **Lemma 5.3 and Corollary 5.4 with a variable `𝔬`-partition** (definable graph; radii values
  of points): the density `𝐨_{p(x)}^{-n} 𝔡(x, p(x))` as an integrable function, `lemma_5_3`, `cor_5_4`.
* `BoundedAlmostInt`: almost integrable functions `ifn^a_n` (`AlmostInt`), `𝔡_h`, `h 𝔡`, the function `h` with
  `𝔡̂ = 𝔡_h` for `𝔡` of bounded support, `h` determined by `𝔡_h`, the convolution independent of the box.
* `BoundedPaper`: **the statements in the paper's wording**, with `[S.FieldGenerated]` and radii in `Γ(S)`: `𝔡(a, γ)`
  (`Dist.ball`), `supp 𝔡 ⊆ 𝔠(0, γ)` (`Dist.SupportIn`), bounded support, Lemma 5.2 with a uniform radius, **Lemma
  5.13** (third assertion), **Lemma 5.14** (`(fourierDist D).IsFn`), **Definition 5.17** (`Dist.conv`), **Theorem 5.19**
  (`𝓕(𝔡₁ * 𝔡₂) = 𝔡̂₁ 𝔡̂₂`).
* `BoundedPartition`: **Lemma 5.2** and **Lemma 5.13, first and second assertions**, with the radius given by a definable
  `𝔬`-partition (`Dist.lemma_5_2`, `Dist.lemma_5_13_essential`); Lemma 6.5 with a bound in the base
  (`exists_point_bound_ball`), definable completeness of `Γ` (`exists_named_bound`).
* `BoundedLemma56`: **Lemma 5.6 from the stabilization data** (`Dist.Stab`: an open `V` and an `𝔬`-partition `p` with
  `𝔡(·, δ)` constant on the `𝔬(a, p(a))`): the density is independent of the radius `≥ p` (`Dist.Stab.density_eq`) and
  `𝔡'(φ) = ∫ φ f` for `φ` supported in `V` (`Dist.Stab.lemma_5_6`).
* `BoundedLemma56Cases`: the stabilization data, hence Lemma 5.6 without hypothesis, for regular distributions
  (`regDist_stab`), Fourier transforms of distributions with bounded support (`fourierDist_stab`) and `δ₀`
  (`dirac_stab`, `V = VFⁿ ∖ {0}`, `p(a) = minᵢ v(aᵢ)`).
* `BoundedClosure`: `𝔡'` is `KCC`-linear (`Dist.funct_smul`, `Dist.functL`); `regDist g = (AlmostInt.ofIFn g).dist`
  (`regDist_eq_ofIFn`); Lemma 5.13, second assertion, both directions (`Dist.lemma_5_13_essential_iff`); **Lemma 5.6 on
  a closed bounded definable `A ⊆ V`**, e.g. a bounded clopen `U` (`Dist.Stab.lemma_5_6_closed`, bound from Lemma 6.5 on
  `A`: `Dist.Stab.exists_bound`); essential points and the consequence in Definition 5.11 (`Dist.VanishesAt`,
  `Dist.IsEssential`, `Dist.funct_eq_zero_of_vanish`); `supp(𝔡₁ ⊗ 𝔡₂) ⊆ supp 𝔡₁ × supp 𝔡₂` (`Dist.isEssential_tensor`);
  `ι_h` in Lemma 5.14 (`fourierA_const`); the second display of Definition 5.15 (`AlmostInt.funct_prod_averaged`);
  Corollary 5.4, second sentence (`densA`, `valAt_densA`).
* `BoundedConvFormula`: the function `f†` (`dagIFn`, `valAt_dagIFn`) and Fubini for it (`integral_dag_tensor`);
  **Definition 5.17, the functional** (`convDist_funct`, `Dist.conv_funct`: `(𝔡₁ * 𝔡₂)(f) = (𝔡₁ ⊗ 𝔡₂)(f†)`); the
  Fourier transform is injective (`fourierDist_injective`); `Dist.conv_comm`; **the symmetric case** (`Dist.convR`,
  `Dist.convR_funct`, `Dist.theorem_5_19_right`, `Dist.convR_eq_conv`).
* `BoundedLemma53Iota`: **Lemma 5.3 with `ι_f`** (`Dist.lemma_5_3_iota`, Section 4's `RadiusData.iotaG`).
* `BoundedVarPartitionNm`: **Lemma 5.3 and Corollary 5.4 with named radii** (`VPartN`, `VPartN.ofPartition`,
  `VPartN.valAt_G`, `VPartN.lemma_5_3`, `VPartN.cor_5_4`, `Dist.lemma_5_3_named`): `p(x)` any radius definable over the
  field part of `T⟨x⟩`, densities with `Dist.ball` and named volumes.
* `BoundedNested`: **Lemma 5.2 in the paper's form by a nested sequence of balls** (radius `γ_a` definable over `S⟨a⟩`,
  no `𝔬`-partition): `Dist.lemma_5_2_countable` (when `Γ(S)` has a countable cofinal sequence), and the general case
  from the escape property `KCCEscape` (`Dist.val_eq_of_ball_of_escape`, `Dist.lemma_5_2_of_escape`).
* `BoundedEscape`: **the escape property of `KCC^⋄`** (`Escape.kccEscape`: a nonzero element of `KCC^⋄(T)` stays nonzero
  after adjoining some point of value above `Γ(T)`; `Escape.krc_escape` for `KRC^⋄`, `Escape.fibrewise_type`);
  **`Dist.lemma_5_2_paper`**, `Dist.val_eq_of_ball_paper`, **`Dist.lemma_5_13_essential_paper`**,
  `Dist.supportIn_of_vanish_paper`.
* `BoundedPaperUniq`: Lemmas 5.2 and 5.13 in the paper's wording (`Dist.AgreeNear`, `Dist.VanishesNear`,
  `Dist.lemma_5_2'`, `Dist.lemma_5_2_ball'`, `Dist.lemma_5_13_ii`, `Dist.supportIn_of_not_essential`,
  `Dist.lemma_5_2_countable'`).
* `BoundedVanishRadius`: **the function `ι_𝔡` of Remark 5.12 on an open definable set without essential points**
  (`Dist.exists_iota`: a definable `𝔬`-partition `p` with `𝔡` vanishing near `a` with the radius `p(a)`), **its bound on a
  closed and bounded definable subset** (`Dist.exists_iota_bounded`, `Dist.exists_uniform_radius`, by Lemma 6.5);
  `Dist.vanishesNear_of_ball`; support and essential points (`Dist.exists_vanishesNear_of_supportIn`,
  `Dist.supportIn_iff_not_essential`, `Dist.hasBoundedSupport_of_supportIn`).
-/
