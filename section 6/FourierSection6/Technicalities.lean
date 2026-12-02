import FourierSection3.BoundedPaper
import FourierSection3.BoundedDualVol
import FourierSection4.BoundedPaper
import FourierSection4.BoundedClosures
import FourierSection4.BoundedLemmaB
import FourierSection4.BoundedIota
import Section3.GeneralBallCenters
import Section8.RVFibreGeneric

/-!
# Section 6: Some technicalities

The technical section of the paper, numbered as in the revised manuscript. Each statement is proved
in a pinned dependency or in the section of this project that uses it; this module collects them under
the names of the paper.

In arXiv:0903.1097v3 the technical section is Section 7, after the Weil representation, which is now a
separate paper. Some modules of Sections 4 and 5 use that numbering: their Lemma 7.5 is Lemma 6.5 here,
and their "Lemma B (Section 7)" is Lemma B of this section.

* **Lemma 6.3** (definable discs have definable centres): Special transformations, Lemma 3.13.
* **Definition 6.4** (`𝔬`-partitions) and **Lemma 6.5** (an `𝔬`-partition of a closed bounded set is
  bounded): Forey and Yin, *Bounded integral and motivic Milnor fiber*, Lemma 2.53.
* **Lemma 6.6** (local constancy off a set of smaller dimension): Special transformations, Lemma 8.9.
* **Lemma B**: proved in Section 4, on an open definable set and with parameters in `Γ`, with the two
  facts that bound the coding of a parameter in `Γ`.
* **Definition 6.7, Corollary 6.8, Notation 6.9** (dual polydiscs, dual volumes, `𝐦_η`): proved in
  Section 3.
-/

namespace FourierSection6

/-- **Lemma 6.3.** A definable disc, more generally a finite definable set of discs, has definable
centres. -/
alias lemma_6_3 := SpecialTransformations.Section3.BallImaginaries.lemma_3_13

/-- **Definition 6.4.** An `𝔬`-partition of a definable set. -/
alias IsOpenDiscPartition := DiamondIntegral.Section2.IsOpenDiscPartition

/-- **Lemma 6.5.** An `𝔬`-partition of a closed and bounded definable set is bounded. -/
alias lemma_6_5 := DiamondIntegral.Section2.lemma_2_53_vf

/-- **Lemma 6.6.** A definable function is locally constant off a definable set of smaller dimension. -/
alias lemma_6_6 := SpecialTransformations.Section8.lemma_8_9_canonical

/-! ### Lemma B -/

/-- A function on `VFⁿ × Γ^l` in the bounded setting: a radius is coded by a point `c` with `v(c) = γ`. -/
alias GammaFamily := FourierSection4.Bdd.GammaFamily

/-- **Lemma B.** -/
alias lemmaB := FourierSection4.Bdd.lemmaB

/-- **Lemma B** on an open definable set. -/
alias lemmaB_open := FourierSection4.Bdd.lemmaB_open

/-- **Lemma B** with a uniform radius. -/
alias lemmaB_bounded := FourierSection4.Bdd.lemmaB_bounded

/-- The coding of a parameter in `Γ` is constant for large radii. -/
alias GammaFamily.value_const_large := FourierSection4.Bdd.GammaFamily.value_const_large

/-- The coding of a parameter in `Γ` vanishes for small radii. -/
alias GammaFamily.value_zero_small := FourierSection4.Bdd.GammaFamily.value_zero_small

/-! ### Dual polydiscs and dual volumes -/

/-- **Definition 6.7.** Dual polydiscs. -/
alias DualCond := FourierSection3.Bdd.Paper.DualCond

/-- **Definition 6.7**, the characterization of dual polydiscs. -/
alias dualD_iff := FourierSection3.Bdd.Paper.dualD_iff

/-- **Corollary 6.8 (1).** `𝐨_γ 𝐜_{-γ} = 1` for every `γ ∈ Γ(S)`. -/
alias corollary_6_8_one := FourierSection3.Bdd.Paper.oo_mul_cc_inv

/-- **Corollary 6.8 (1)**, the form over a named radius. -/
alias corollary_6_8_one_named := FourierSection3.Bdd.oD_mul_cD_named

/-- **Corollary 6.8 (1)**: `𝐨_γ` is a unit. -/
alias isUnit_oo := FourierSection3.Bdd.Paper.isUnit_oo

/-- **Corollary 6.8 (1)**: `𝐜_γ` is a unit. -/
alias isUnit_cc := FourierSection3.Bdd.Paper.isUnit_cc

/-- **Corollary 6.8 (1)**: `vol(𝔟) vol(𝔟^ι) = 1` for a polydisc and its dual. -/
alias corollary_6_8_polydisc := FourierSection3.Bdd.Paper.volPoly_mul_dual

/-- **Corollary 6.8 (2).** `vol(𝔟) vol(𝔟^{ι(η)}) = ∏ 𝐦_{η_i}`. -/
alias corollary_6_8_two := FourierSection3.Bdd.Paper.volPoly_mul_dual_eta

/-- **Notation 6.9.** `𝐦_η = 𝐨_{γ+η} 𝐜_{-γ}`. -/
alias notation_6_9_oo_cc := FourierSection3.Bdd.Paper.mm_eq_oo_cc

/-- **Notation 6.9.** `𝐦_η = 𝐜_{γ+η} 𝐨_{-γ}`. -/
alias notation_6_9_cc_oo := FourierSection3.Bdd.Paper.mm_eq_cc_oo

/-- **Notation 6.9.** `𝐨_{γ+η} = 𝐦_η 𝐨_γ`. -/
alias notation_6_9_oo := FourierSection3.Bdd.Paper.oo_mul_valueOf

/-- **Notation 6.9.** `𝐜_{γ+η} = 𝐦_η 𝐜_γ`. -/
alias notation_6_9_cc := FourierSection3.Bdd.Paper.cc_mul_valueOf

end FourierSection6
