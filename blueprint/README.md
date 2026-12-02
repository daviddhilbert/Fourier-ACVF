# Blueprint

Published at <https://daviddhilbert.github.io/Fourier-ACVF/>
([dependency graph](https://daviddhilbert.github.io/Fourier-ACVF/dependency-graph.svg)).

This blueprint follows Yimu Yin, *Fourier transform of the additive group in algebraically closed
valued fields*, in its final form in this repository ([`paper/fourier-acvf.pdf`](../paper/fourier-acvf.pdf)),
and links its numbered results to the Lean formalization. Sections and numbers are the paper's.
Each node is one numbered or lettered item: every definition, notation, convention, lemma,
proposition, theorem, corollary, example and remark, and Lemmas A, B, E and Question C. Each node
has a status (formalized, partial, not formalized); a partial or unformalized node says in a note
what is proved and what is open.

## Files

- `nodes.json`: the registry. One entry per node: paper number and label, statement, proof
  outline, dependencies, formalization status and note, and the Lean declarations with their
  anchors (provider, file, line).
- `sections.json`: the section titles and introductions.
- `src/content.tex` and `src/source-links.tsv` are generated from these two files, and
  `src/common.tex` from the preamble of the paper; do not edit them by hand.
- `proof-source-manifest.json`: the revision the source links point to, the provider pins, and
  fingerprints of the paper, the Lean root, the axiom audit and the dependency manifests.
- `scripts/check.py`: validation and regeneration; `scripts/lean_anchors.py`: the declaration
  index of this repository and its providers; `scripts/make_common.py`: the macros.

## Build and check

The declaration index reads the Lean sources of this repository and of the six providers at
their pinned revisions (diamond-integral, integration-in-ACVF, special-transformations,
Fubini-theorems, ACVF-QE, hilbert-mathlib). In a checkout that has been built they are in
`.lake/packages`; otherwise clone them there at the revisions of `lake-manifest.json` (as the
workflow does), or point `BLUEPRINT_PACKAGES` at a directory holding them. Then, with Python,
Graphviz and its development headers available, at the repository root:

```sh
python -m pip install -r blueprint/requirements.txt
python blueprint/scripts/check.py
leanblueprint web
python blueprint/scripts/check.py --rendered
```

Open `blueprint/web/index.html` and select **Open the theorem dependency graph**. The print
version is `src/print.tex` (`leanblueprint pdf`, or any LaTeX engine run in `src`).

After an edit of `nodes.json` or `sections.json`, or a change of the Lean sources, run
`python blueprint/scripts/make_common.py .` and `python blueprint/scripts/check.py --write` to
regenerate the TeX and the links and to refresh the anchors and fingerprints; `--revision <commit>`
moves the links to a new commit. The check fails when a declaration has moved, lies in a module
that `FourierACVFBounded` does not import (and that the axiom audit therefore does not cover), or
when the Lean sources differ from the linked revision.

The workflow `.github/workflows/blueprint.yml` runs these steps on GitHub and publishes the site
with GitHub Pages (source: GitHub Actions) on every push to `main` that touches its inputs.

## Reuse and attribution

The scaffolding, the clickable graph helper and the validation approach are adapted from the
blueprint of [diamond-integral](https://github.com/daviddhilbert/diamond-integral/tree/main/blueprint),
which adapts the MIT-licensed blueprints of Fubini-theorems and ACVF-QE, which credit the
special-transformations blueprint; `src/dependency_graph.py` keeps its MIT notice. The renderer
is Patrick Massot's `leanblueprint` 0.0.20. The statements and proof outlines are condensed from
the paper, whose author is Yimu Yin; like the paper, they are covered by the repository's Apache-2.0
licence.
