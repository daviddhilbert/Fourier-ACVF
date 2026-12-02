import FourierSection2.GammaNative

/-!
# Functions with `Γ`-coordinates: entry point

`fn(VFⁿ⁺¹ × Γˡ, KRC)` of the revised Section 2 (`fn(A, KRC)` for `A ⊆ VFⁿ × Γˡ`), built over
`FourierSection2.Library`. This entry point is not imported by `FourierSection2.Library`.

* `GammaCoordinates`: `v(c) = γ` (`GHasVal`) and its `Γ`-definability; `v(x) ∈ Γ(T)` for
  `x ∈ VF(T)`; the bases `S⟨γ⟩⟨x⟩`, `S⟨x⟩`, `S⟨c, x⟩` and their comparisons.
* `GammaFunctions`: homogeneous representatives on `VFⁿ⁺¹ × Γˡ` (`GRep`: a representative on
  `VFˡ × VFⁿ⁺¹` whose density graph depends on the block `c` only through `v(c)`, supported where
  `c` has no zero coordinate); the fibre over `γ`, a representative over `S⟨γ⟩` (`fibreRep`); the
  comparison of its value with the value at `(c, x)` (`krcExt_krcValue_fibreRep`); comparing rows
  by deleting coordinates (`rvClass_eq_of_select`).
* `GammaFn`: representatives `GFRep`, `fn(VFⁿ⁺¹ × Γˡ, KRC)` (`GFun`), values, fibres, and the
  pullback along `v` (`GFun.pullVal`, with `krcExt_value_pullVal`, `value_pullVal_zero`,
  `GFRep.toFRep_inv`).
* `GammaSections`: `x ↦ F(x, p(x))` for a definable `p : VFⁿ⁺¹ → Γˡ` (`GFun.pullSection`,
  `value_pullSection`); `p(x) ∈ Γ(S⟨x⟩)` and `S⟨p(x)⟩⟨x⟩ = S⟨x⟩`.
* `GammaOfFn`: functions on `VFⁿ⁺¹` as functions on `VFⁿ⁺¹ × Γˡ` (`GFun.ofFn`).
* `GammaProducts`, `GammaAlgebra`: products, the commutative ring and `KRC`-algebra structure.
* `GammaIndicator`: indicators of definable `W ⊆ VFⁿ⁺¹ × Γˡ` (`GFun.indicator`).
* `GammaNative`: representatives from definable sets with the form a coordinate: `GRep.ofNative`
  (block-invariant carrier on `VFˡ × VFⁿ⁺¹ × RVᵐ`) and `CodeSet.toGRep` (`RV`-coded carrier on
  `VFⁿ⁺¹ × RVˡ × RVᵐ`), with their fibre rows and fibre values.
-/
