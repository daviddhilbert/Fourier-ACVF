# Fourier transform in algebraically closed valued fields

A Lean 4 formalization, in progress, of Yimu Yin, *Fourier transform of the additive group
in algebraically closed valued fields* ([arXiv:0903.1097v3](https://arxiv.org/abs/0903.1097v3)).

The paper is written over a theory with a cross-section. This project rederives it without
one, over the integration theory of *Integration in algebraically closed valued fields*
([arXiv:0809.0473v2](https://arxiv.org/abs/0809.0473v2)), formalized in
[integration-in-ACVF](https://github.com/daviddhilbert/integration-in-ACVF).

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
  `Γ^l` is assumed fibre by fibre, over `S⟨γ⟩`); Lemma 3.3 for `fn(VF)^𝔐` and `fn(VF)^𝒪`; Lemma 3.4;
  and Theorem 3.5 as a ring isomorphism `fn(K)[Ω]/(fn¹(K)[Ω] + 𝒜) ≅ fn^b(Ω)/fn^b(VF/𝒪)` induced
  by `ρ`, the product of the quotient being induced by the convolution on `VF²`;
* integrable functions on `VF^{m+1}` and their `KCC`-linear integral (Proposition 3.9), the
  Fubini property (Proposition 3.11), the change of variables for permutations, translations and
  linear maps of determinant `±1`, Lemma 3.14 for open polydiscs, and the convolution of integrable
  functions on `VF^{m+1}` (Proposition 3.16, Corollary 3.17);
* Lemma 3.15 (the averaging formula), **conditional** on the identity `𝐨_γ 𝐜_{-γ} = 1` for
  `γ ∈ Γ(S)`, which enters as an explicit hypothesis; Section 2 gives it only for `γ = v(c)` with
  `c` a unit of `RV(S)`.

Not yet formalized in Section 3: Lemma 3.3 for `fn(VF^×)^{1+𝔐}`, the change of variables for an
arbitrary definable bijection, and Proposition 3.16 and Corollary 3.17 for groups other than
`VF^{m+1}`.

Sections 4–7 are placeholders: their libraries are in the repository but contain no results yet.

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
lake build
```

The default target `FourierACVF` imports the entry point of every section, including the
placeholders of sections 4–7, so `lake build` builds the whole project.

## License

This repository is licensed under the [Apache License, Version 2.0](LICENSE).
