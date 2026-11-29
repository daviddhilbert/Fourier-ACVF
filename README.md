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

The other sections are not yet in this repository.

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
```

The default target `FourierACVF` imports every section and builds once all of them are in the
repository.

## License

This repository is licensed under the [Apache License, Version 2.0](LICENSE).
