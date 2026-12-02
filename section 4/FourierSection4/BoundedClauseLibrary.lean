import FourierSection4.BoundedLibrary
import FourierSection4.BoundedClausePrep

/-!
# Section 4 over `KRC^⋄`: entry point for the global-representative clause

Kept apart from `FourierSection4.BoundedLibrary`, so that the libraries importing it stay up to date.

* `BoundedClausePrep`: `twistIFn_eq_mulIFn` (the twist is the product with `𝟙_box exp(⟨b, ·⟩)`),
  `exists_opartition_of_good` (least good radii form a definable `𝔬`-partition; the last step of Lemma B in
  global form).
-/
