import FourierSection2.BoundedAlgebra
import FourierSection2.BoundedRing
import FourierSection2.BoundedNonzero
import FourierSection2.BoundedFunctions
import FourierSection2.BoundedSetting
import FourierSection2.BoundedGrading
import FourierSection2.BoundedTranslations
import FourierSection2.BoundedLinear
import FourierSection2.BoundedLinearMaps
import FourierSection2.BoundedPermutations
import FourierSection2.BoundedGroupProduct
import FourierSection2.BoundedGradedRing
import FourierSection2.BoundedStable
import FourierSection2.BoundedFieldBase
import FourierSection2.BoundedSettingFieldBase
import FourierSection2.BoundedIntegralRV
import FourierSection2.BoundedFibreIntegral
import FourierSection2.BoundedRegularize
import FourierSection2.BoundedBasePoints
import FourierSection2.BoundedClassTools
import FourierSection2.BoundedSlices
import FourierSection2.BoundedRelContr
import FourierSection2.BoundedUnaryLink
import FourierSection2.BoundedRelContrStep
import FourierSection2.BoundedRelContrMain
import FourierSection2.BoundedRelContrAll
import FourierSection2.BoundedFamilies
import FourierSection2.BoundedRelabel
import FourierSection2.BoundedTaggedUnion
import FourierSection2.BoundedLabelBound
import FourierSection2.BoundedRealize
import FourierSection2.BoundedCancelCover
import FourierSection2.BoundedCancelSum
import FourierSection2.BoundedShiftFam
import FourierSection2.BoundedShiftRegular
import FourierSection2.BoundedTunionFacts
import FourierSection2.BoundedCancelGlobal
import FourierSection2.BoundedOfSchema
import FourierSection2.BoundedCancelRel
import FourierSection2.BoundedCancelLevels
import FourierSection2.BoundedSliceVF
import FourierSection2.BoundedReduce
import FourierSection2.BoundedSliceLink
import FourierSection2.BoundedLemmaAOne
import FourierSection2.BoundedLemmaAHom
import FourierSection2.BoundedSumObject
import FourierSection2.BoundedLemmaAFull
import FourierSection2.BoundedFnRing
import FourierSection2.BoundedPartialIntegral
import FourierSection2.BoundedDescent
import FourierSection2.BoundedFubini
import FourierSection2.BoundedTransport
import FourierSection2.BoundedLinearTransport
import FourierSection2.BoundedExample218
import FourierSection2.BoundedRVCode
import FourierSection2.BoundedCosetCentres
import FourierSection2.BoundedFieldGenerated

/-!
# Section 2 over the bounded coefficient ring `KRC^⋄`: entry point

* `BoundedAlgebra`: the ring theory (`R ⧸ (u - 1)`, the twist ring).
* `BoundedRing`: `K μ_Γ VF^⋄[*]`, `𝐨_γ`, `𝐜_γ`, `𝐚_γ`, `KRC^⋄`, `𝐪`, `𝐥`, base change.
* `BoundedNonzero`: `𝐜₀ 𝐨₀` is not nilpotent and `KRC^⋄ ≠ 0`.
* `BoundedSetting`: the same over the base of a `Setting`.
* `BoundedFunctions`: bounded families, values, integrals; the statement of Lemma A.
* `BoundedGrading`: the grading of `K μ_Γ VF^⋄[*]`; equality in `KRC^⋄`; Lemma A restated as the
  fibrewise principle.
* `BoundedTranslations`: translations are morphisms of `μ_Γ VF^⋄`; translation invariance.
* `BoundedLinear`: chart maps `(x, t) ↦ (F x, t)` with `F` a homeomorphism are proper covariant
  homeomorphisms; affine chart maps moving one coordinate are morphisms (`AffineChart.iso`).
* `BoundedLinearMaps`: scalings and shears are morphisms (`unary_iso`).
* `BoundedPermutations`: coordinate permutations are isomorphisms (`perm_iso`); products of objects
  commute up to isomorphism (`product_comm_iso`).
* `BoundedGroupProduct`: the product on the Grothendieck groups of `μ_Γ VF^⋄[k]` (`mulK`).
* `BoundedGradedRing`: the graded commutative ring `⨁ m, KGroup m`; equal classes in
  `K μ_Γ VF^⋄[*]` give equal classes in the Grothendieck group (`gcl_eq_of_cls_eq`).
* `BoundedStable`: equal values at a point give stably equal fibres, with a cancelling element
  (`exists_cancel_of_valueAt_eq`).
* `BoundedFieldBase`: every `RV`-point of `dcl(A, G)`, `A ⊆ VF` small, is `rv` of a `VF`-point of
  `dcl(A, G)` (`closureBase_rv_lift`).
* `BoundedSettingFieldBase`: the base of a setting has a `VF`-generated field base
  (`Setting.fieldBase`), with a point of nonzero value (`Setting.fieldBase_nontrivial`).
* `BoundedIntegralRV`: `K μ_Γ VF^⋄[k] → K μ_Γ VF^⋄[*]` (`clsHom`); over a field base, equality in the
  Grothendieck group is stable equality of the bounded integrals (`gcl_eq_iff_integral`).
* `BoundedFibreIntegral`: over a setting, the fibre `X_a` over `S⟨a⟩` (`Setting.fibreAt`), the
  bounded integral (`Setting.rvIntegral`, bijective), the hypothesis of Lemma A at a point on the
  `RV` side (`Setting.integral_fibreAt_of_valueAt_eq`) and the way back
  (`Setting.integral_eq_of_stable`).
* `BoundedRegularize`: for a definable `W ⊆ VF × RVʳ` with no zero label, the fibres over the
  labels are clopen away from a finite definable set (`fibres_clopen_off_finite`); replacing `W`
  by a translate on small balls around that set gives a proper invariant set with the same fibres
  up to the translation (`exists_shift_regularization`, `shiftSet_mem`).
* `BoundedBasePoints`: the base field of a setting has a nonzero point of named value above any
  value definable over the base (`Setting.exists_point_above`).
* `BoundedClassTools`, `BoundedSlices`, `BoundedRelContr`, `BoundedUnaryLink`, `BoundedRelContrStep`,
  `BoundedRelContrMain`: contraction relative to the first coordinate (`exists_relContr`): the
  last coordinates of a family over `VF` are contracted one at a time, and for a generic `a` the
  fibre at `a` of the result is `μIsp^db`-related to the contraction class of the slice at `a`.
  `BoundedRelContrAll`: the same at every point (`exists_relContr_all`).
* `BoundedFamilies`, `BoundedRelabel`, `BoundedTaggedUnion`: families of `RV`-objects over `VF`
  (`Fam`), their fibre classes, and the tagged union, whose fibre class is the sum
  (`Fam.fibreCls_tunion`).
* `BoundedLabelBound`: for a definable `W ⊆ VF × RVʳ` whose rows have bounded labels, the labels
  are uniformly bounded over every clopen bounded definable set that avoids a finite definable set
  (`exists_uniform_label_bound`); so the regularization holds with bounded rows in place of a
  uniform bound (`exists_shift_regularization_rows`).
* `BoundedRealize`: a witness schema of Lemma 7.14 that is valid at a point gives the relation
  `μIsp^db` between the rows at that point (`Realize.muIsp_at`, `Realize.ispRel_extObj`); the
  converse of diamond's `promoteWitness`.
* `BoundedCancelCover`: if at every point some `T`-definable family cancels between the fibres of
  two families, then finitely many families do, each on a `T`-definable set, and these sets cover
  `VF` (`exists_cancel_cover`).
* `BoundedCancelSum`: restriction of a family to a definable set, finite tagged unions, and one
  cancelling family for all points (`exists_cancel_family`).
* `BoundedShiftFam`: the shift of a family on a definable set (`Fam.shift`), with its fibres, form
  and fibre classes (`Fam.fibreCls_shift`).
* `BoundedShiftRegular`: the shift of a `VF`-bounded family on small balls around a finite set is
  proper invariant, and the levels of its form are open (`Fam.exists_shift_regular`).
* `BoundedTunionFacts`: projections of families, pieces of proper invariant sets, and the choice
  of the shift point (`exists_shift_point`).
* `BoundedCancelGlobal`: **Lemma 7.14 with cancellation, in one variable** (`cancel_fibrewise`):
  if at every point `a` some `T`-definable family cancels between the fibres of two head-start
  families, then their contraction classes are `μIsp^db`-related over `T` after adding one class.
* `BoundedOfSchema`: the family of a chart schema (`Fam.ofSchema`); every class over `T⟨a⟩` is the
  fibre class at `a` of a family definable over `T` (`exists_fam_of_class`); so the cancelling
  elements may be arbitrary classes (`cancel_fibrewise_cls`).
* `BoundedCancelRel`: cancellation relative to the first coordinate (`cancel_rel`): for head-start
  families in `p + 2` variables, if the contraction classes of the slices at every point of the
  first coordinate are related after adding one class, so are the head-start classes over `T`.
* `BoundedCancelLevels`: the same for a sequence of pairs, when the slice hypothesis is monotone
  in the index and holds at every point for some index (`cancel_rel_levels`); finitely many
  indices suffice by compactness (`exists_finite_levels`).
* `BoundedSliceVF`: the slice of an object at the first coordinate (`sliceVF`); the slice of a
  product `X × U` is the product of the fibre of `X` with `U` (`sliceVF_product`,
  `cls_sliceVF_product`).
* `BoundedReduce`: the reduced setting (`Setting.reduce`: same real base, definable `Γ`-points),
  whose bases at points transfer to `T⟨a⟩` (`Setting.reduce_transfer`); the hypotheses of
  `cancel_rel_levels` for the base of a setting; the bounded integral in terms of contraction
  classes (`Setting.rvIntegral_vfClass`, `Setting.cls_eq_iff_cancel`).
* `BoundedSliceLink`: the head-start family of an object (`hsVF`) and its slices.
* `BoundedLemmaAOne`: **Lemma A in one variable for a homogeneous pair** (`Setting.lemmaA_hom_one`):
  over the base of a setting, two objects of degree `1 + k` with the same value at every point of
  `VF` have the same integral.
* `BoundedLemmaAHom`: **Lemma A for a homogeneous pair in `n + 1` variables** (`Setting.homLemmaA`),
  by induction on `n` (`Bounded.fibre_fibre`, `Setting.homLemmaA_step`).
* `BoundedSumObject`: the sum `SumObj.sumObj A B` of two objects of `μ_Γ VF^⋄[n]` (tagged union on
  the labels), with `SumObj.cls_sumObj : [A ⊔ B] = [A] + [B]` and `SumObj.fibreObject_sumObj`.
* `BoundedLemmaAFull`: **Lemma A** (`Setting.lemmaA`), for the base of any setting, any number of
  variables and general representatives; `toKRC_parity` (the grading of `KRC^⋄` by parity),
  `fibreObject_product`, `liftDeg`, `lemmaA_of_hom`, `hom_zero`; the integral of a function
  `Setting.fnIntegral` and `Setting.fnIntegral_congr`.
* `BoundedFnRing`: pulled-back objects (`pullObj`), the fibre product of two representatives
  (`fprod`, `fibreObject_fprod`, `valueAt_fprod`), products of functions (`Fn.mul`,
  `Fn.value_mul`); `Setting.Fun S n`, a commutative ring without unit under the pointwise
  operations, with the additive integral `Setting.Fun.integral`.
* `BoundedPartialIntegral`: the partial integral of a representative (`Rep.pint`), Fubini for
  representatives (`Rep.integral_pint`), `fibre_fibre_gen`, the fibre of a representative at a
  point (`Setting.sliceRep`), and `Setting.pint_value_congr` (the partial integral depends only on
  the values, after base change to the base of the setting `S⟨a⟩`).
* `BoundedDescent`: objects, morphisms and classes over `T` descend to `S` when every element of
  `T` is definable over `S` (`descObj`, `descMorphism`, `descend`); the base change to a base with
  the same definable closure is injective (`baseChangeKRC_injective_of_definable`).
* `BoundedFubini`: the partial integral of a function (`Setting.Fun.pint`), **Fubini**
  (`Setting.Fun.integral_pint`), slices (`Setting.Fun.slice`) and `Setting.Fun.pint_value`.
* `BoundedTransport`: transports of functions along definable maps of `VFⁿ` (`Transport`,
  `Fn.push`, `Fn.push_value`); translations (`Setting.Fun.translate`,
  `Setting.Fun.integral_translate`).
* `BoundedLinearTransport`: the object with its form multiplied by a constant (`scaleObj`,
  `cls_scaleObj`); scalings and shears of functions (`Setting.Fun.unary`), with the change of
  variables `Setting.Fun.integral_unary`.
* `BoundedExample218`: Example 2.18 on clopen Iwahori pieces: `K₂ = wI` in the chart `(x, y, w)`
  (`SL2.mem_intSL_small_iff`, `SL2.mem_wSL_coset_iff`), the objects `iwahoriObj`, `k1Obj`,
  `k2Obj`, and `vol_iwahori : vol(I) = 𝐥`, `vol_K : vol(K) = (𝐪² + 1) vol(I)`.
* `BoundedRVCode`: an `RV`-valued code for the values of a bounded object on `VF`
  (`Setting.exists_rv_code`): equal codes at `a` and `a'` give values with the same image over
  `S ∪ {a} ∪ {a'}`. The code is the fibre of a relative contraction (`rvCode`); the key steps are
  `HS.fibreCls_common` and `Setting.value_eq_of_fibre_eq`. With the exceptional set of the code:
  `excSet`, `excSet_cosets`, `excSet_definable`, `Setting.exists_rv_code_exc`.
* `BoundedCosetCentres`: definable centres of finitely many cosets of `𝒪`
  (`Setting.exists_coset_centres`): a definable finite union of cosets of `𝔪` meeting each coset
  of `𝒪` of a definable finite union `D` in exactly one coset of `𝔪`.
* `BoundedFieldGenerated`: **the standing hypothesis of the bounded setting**,
  `Setting.FieldGenerated S` (a class: every `Γ`-point of the base is definable over its real
  part); `S.Gam` (the type of the elements of `Γ(S)`), `Setting.named`, `Setting.mem_gam_iff`,
  `Setting.exists_one_lt_gam`, `Setting.valueOf`; instances for `S.reduce` and `S.extendVF a`;
  the classes `S.oo γ`, `S.cc γ`, `S.aa γ`, `S.jj γ` for `γ : S.Gam`, `S.qq`, `S.qqInv`, `S.ell`,
  and the indicator functions `S.ballFun γ`, `S.cballFun γ`, `S.sphereFun γ` with their integrals.

This entry point is not imported by `FourierSection2.Library`: the modules over the old ring
`KRC` (which is the zero ring, `KRCZero`) are kept as they are.
-/
