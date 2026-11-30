# Fourier transform in algebraically closed valued fields

A Lean 4 formalization, in progress, of Yimu Yin, *Fourier transform of the additive group
in algebraically closed valued fields* ([arXiv:0903.1097v3](https://arxiv.org/abs/0903.1097v3)).

The paper is written over a theory with a cross-section. This project rederives it without
one, over the integration theory of *Integration in algebraically closed valued fields*
([arXiv:0809.0473v2](https://arxiv.org/abs/0809.0473v2)), formalized in
[integration-in-ACVF](https://github.com/daviddhilbert/integration-in-ACVF).

## Sections 2–4 are being redone

The coefficient ring `KRC` used in Sections 2–4 is built, as in the paper, from the classes of all
definable sets with volume forms. That ring is the zero ring: the form `rv(x)⁻¹` on the bounded
set `𝔐 ∖ {0}` makes `𝐨₀𝐜₀ = 0`, and inverting `√(𝐜₀𝐨₀)` then gives `1 = 0`. This is proved in
Lean, for every base, as `FourierSection2.Setting.subsingleton_KRC : Subsingleton S.KRC`, in the
module `FourierSection2.KRCZero`. So the results of Sections 2–4 listed below compile and are
correct, but every statement in `KRC`, and in `KCC`, which is built from it, holds trivially.

Sections 2–4 are being redone over the bounded objects of Forey and Yin, *Bounded integral and
motivic Milnor fiber*, formalized in [diamond-integral](https://github.com/daviddhilbert/diamond-integral).
These are bounded, locally constant definable sets, with volume forms valued in `Γ` and morphisms
that are bijections everywhere. In that setting `KRC ≠ 0` holds, by an argument that is being formalized. Functions and integrals are
restricted to bounded families that are locally constant at a definable radius, which is the
motivic counterpart of Schwartz–Bruhat functions. The list below describes the current code until
the new version replaces it.

## Status

**Section 2 (Preliminaries)** is formalized in the library `FourierSection2` (entry point
`FourierSection2.Library`). There is no `sorry`, and every declaration depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`. It contains:

* the setting (a small `(VF, Γ)`-generated base with `Γ(S)` nontrivial, and the bases `S⟨a⟩`),
  Theorem 2.13, and the coefficient ring `KRC` with its base changes `KRC → KRC_a`;
* the functions `fn(VFⁿ⁺¹, KRC)` and their integral, Lemma A (functions with the same values at
  generic points have the same integral), the ring and `KRC`-algebra structure, the Fubini
  property, the change of variables, volume forms, pullbacks and the convolution on `VFⁿ⁺¹`,
  supports and bounded functions;
* Example 2.18: the subgroups of `SL₂`, the Iwasawa decomposition, the Weyl groups, the volumes
  `vol_τ(I) = 𝐥`, `vol_τ(K) = 𝐥𝐪² + 𝐪 - 𝐪⁻¹`, the identity `𝐥 = 𝐪 - 𝐪⁻¹` in `KRC`, and the
  construction of the Iwahori–Hecke algebra (its algebra laws are not proved).

**Section 3 (Integrable functions)** is formalized in the library `FourierSection3` (entry point
`FourierSection3.Library`). There is no `sorry`, and every declaration depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`. It contains:

* `fn^b(Ω)`, `fn^b(VF/𝒪)` and `KCC = fn^b(Ω)/fn^b(VF/𝒪)`, a commutative `KRC`-algebra under the
  normalized convolution; `KRC → KCC` is injective, and `ω ↦ e_ω` is a homomorphism
  `Ω(S) → KCC^×`, injective when `KRC ≠ 0` (an explicit hypothesis);
* Lemma 3.1, for any definable family of pairwise disjoint balls (the definability of the map to
  `Γ^l` is assumed fibre by fibre, over `S⟨γ⟩`); Lemma 3.3 for `fn(VF)^𝔐`, `fn(VF)^𝒪` and
  `fn(VF^×)^{1+𝔐}`; Lemma 3.4;
* Theorem 3.5 as a ring isomorphism `fn(K)[Ω]/(fn¹(K)[Ω] + 𝒜) ≅ fn^b(Ω)/fn^b(VF/𝒪)` induced by
  `ρ`; `fn(K)[Ω]` is a commutative ring under the normalized convolution on `VF²`, with unit
  `𝟙_{𝔐×𝔐}`, and `fn¹(K)[Ω]`, `𝒜` and `fn¹(K)[Ω] + 𝒜` are ideals;
* integrable functions on `VF^{m+1}`, a `KCC`-module, and their integral, a homomorphism of
  `KCC`-modules (Proposition 3.9), the Fubini property (Proposition 3.11), the change of variables
  for every `Γ`-definable bijection, Lemma 3.14 for open, closed and mixed polydiscs, and the
  convolution of integrable functions on a definable subgroup of `VF^{m+1}` (Proposition 3.16,
  Corollary 3.17);
* the identity `𝐨_γ 𝐜_{-γ} = 1` for `γ ∈ Γ(S)`, and Lemma 3.15 (the averaging formula);
* definable families, the inputs of Lemma B and of Definition 4.5: the codes of representatives as
  definable functions into `P(RV^m)`, equal codes giving equal values; Lemmas 3.3 and 3.4
  uniformly in a parameter (by compactness), and support bounds with a radius in `Γ(S)`;
  constancy of `KCC`-valued functions witnessed by formulas, and a definable radius of constancy.

**Section 4 (Integration with an additive character)** is formalized in the library `FourierSection4`
(entry point `FourierSection4.Library`). There is no `sorry`, and every declaration depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`. It contains:

* the Fourier transform of bounded integrable functions (Lemma 4.2, Remark 4.3), its `KCC`-linearity,
  and the convolution formula (Proposition 4.4);
* the radius of local constancy `ι_f` (Definition 4.5) on any definable set, and Lemma 4.8;
* Lemma B of Section 7: a function with values in `KCC` is locally constant off a definable set of
  lower dimension, with a definable `𝔬`-partition; also with parameters in `Γ^l`, coded by points
  of `VF^l` on which the representative depends only through `rv`;
* the Fourier inversion formula (Theorem 4.6) at every point of local constancy, hence off a
  definable set of lower dimension;
* the Schwartz–Bruhat space `𝒮_n` (Definition 4.7, with a uniform radius of constancy in `Γ(S)`;
  the pointwise form of the paper is shown to give the same space), Lemma 4.9, Proposition 4.10,
  Corollaries 4.11 and 4.12, and the Plancherel formula (Theorem 4.13) for `f, f̂, g ∈ ifn^b`.

Sections 5–7 are placeholders: their libraries are in the repository but contain no results yet.

## Layout

| Folder | Library | Section of the paper |
| --- | --- | --- |
| `section 2` | `FourierSection2` | Preliminaries |
| `section 3` | `FourierSection3` | Integrable functions |
| `section 4` | `FourierSection4` | Integration with an additive character |
| `section 5` | `FourierSection5` | Definable distributions |
| `section 6` | `FourierSection6` | The (naïve) Weil representation of SL₂ |
| `section 7` | `FourierSection7` | Some technicalities |

`FourierACVF.lean` imports the entry point `FourierSectionN.Library` of every section.

## Building

Lean 4.35.0 and the dependency revisions in `lakefile.toml`.

```sh
lake build FourierSection2
lake build FourierSection3
lake build FourierSection4
lake build
```

The default target `FourierACVF` imports the entry point of every section, including the
placeholders of sections 5–7, so `lake build` builds the whole project.

## Continuous integration

The workflow `.github/workflows/lean.yml` builds the whole project on every push to `main`
and checks with `verification/AxiomAudit.lean` that every theorem and definition of the
libraries `FourierSection2`–`FourierSection7` depends only on `propext`, `Classical.choice` and
`Quot.sound` (so in particular uses no `sorry`).

## License

This repository is licensed under the [Apache License, Version 2.0](LICENSE).
