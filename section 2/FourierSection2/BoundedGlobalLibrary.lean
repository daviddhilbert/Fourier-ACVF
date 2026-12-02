import FourierSection2.BoundedLibrary
import FourierSection2.BoundedGlobalRep
import FourierSection2.BoundedGlobalCode

/-!
# Section 2 over the bounded ring: global representatives

A separate entry point, so that the sections that do not use global representatives keep importing
`FourierSection2.BoundedLibrary` unchanged.

* `BoundedGlobalRep`: **global representatives** (`GObj`, `GRep`): definable sets with `Γ`-forms and
  no condition of properness, for families on all of `VFⁿ` or in a radius `c ≠ 0`. Truncation to a
  definable domain of the parameters (`GObj.ProperOn`, `GRep.trunc`), values at points
  (`GObj.ProperAt`, `GRep.value`), with `GRep.value_trunc` (at a point of the domain the value of the
  truncation is the base change of the value), `GRep.value_trunc_of_not_mem`,
  `GRep.value_trunc_indep`, `GRep.value_trunc_base`; symmetry in a radius variable (`GRep.VSymm`,
  `GRep.value_vsymm`).
* `BoundedGlobalCode`: for a global representative in the variables `(c, x)`, symmetric in the
  radius: **given** an `RV`-valued code `K(c, x)` with graph definable over the base (`GRep.Code`),
  the function `x ↦ {(ρ, t) : t ∈ K(c, x) for all c with rv(c) = ρ}` (`unifGraph`) decides the values
  at every radius (`GRep.Code.uniform`), and Lemma 8.9 of *Special transformations* gives an open
  definable set with small complement on which the values are locally constant in `x`, uniformly in
  `c` (`GRep.Code.lemmaB`). The existence of a code is not proved for families that are proper only
  on blocks.
-/
