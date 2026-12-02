import FourierSection4.BoundedProduct

/-!
# Section 4 over `KRC^⋄`: Proposition 4.4 on `ifn(VFⁿ)` and Corollary 4.12

* Base change commutes with shears, products, scalars and hence with the convolution (`ifnBc_convIFn`).
* **`fourierIFn_convIFn`** (Proposition 4.4): `𝓕(f * g) = 𝓕f · 𝓕g`.
* **`fourierIFn_mulIFn`** (Corollary 4.12): `𝓕(f g) = 𝓕f * 𝓕g`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section BaseChange

variable {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base)

include hST in
theorem funBc_prodFun {k m : ℕ} (f : S.Fun k) (g : S.Fun m) :
    funBc S T hST (prodFun S f g) = prodFun T (funBc S T hST f) (funBc S T hST g) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨a, b, rfl⟩ := exists_append p
  rw [funBc_value, prodFun_value, prodFun_value, funBc_value, funBc_value, map_mul,
    baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC,
    baseChangeKRC_baseChangeKRC]

include hST in
theorem funBc_smul {k : ℕ} (c : KR S) (f : S.Fun k) :
    funBc S T hST (c • f) = Bounded.baseChangeKRC S.hc G hST c • funBc S T hST f := by
  refine Setting.Fun.ext fun p => ?_
  rw [funBc_value, smul_value, smul_value, funBc_value, map_mul, toPt, toPt, baseChangeKRC_baseChangeKRC,
    baseChangeKRC_baseChangeKRC]

include hST in
theorem funBc_shearN {m : ℕ} (F : S.Fun (m + m)) : funBc S T hST (shearN S F) = shearN T (funBc S T hST F) := by
  refine Setting.Fun.ext fun p => Agr.eq ?_
  obtain ⟨w, v, rfl⟩ := exists_append p
  rw [funBc_value]
  have e1 := shearN_value F w v
  have e2 := shearN_value (funBc S T hST F) w v
  rw [funBc_value] at e2
  set Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append w v) with hY
  have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hS0 : (S.C.base : Set M) ⊆ cl Y := hST.trans hBY
  have hw : ∀ i, (w i).val ∈ cl Y := fun i => by
    have := subset_cl Y (coord_mem_adjoinPt (S := (T.C.base : Set M)) (Fin.append w v) (Fin.castAdd m i))
    rwa [Fin.append_left] at this
  have hv : ∀ i, (v i).val ∈ cl Y := fun i => by
    have := subset_cl Y (coord_mem_adjoinPt (S := (T.C.base : Set M)) (Fin.append w v) (Fin.natAdd m i))
    rwa [Fin.append_right] at this
  have hwv : ∀ i, ((w - v) i).val ∈ cl Y := fun i => vf_sub_mem_closure' (hw i) (hv i)
  have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append w v) ⊆ cl Y := adjoinPt_sub_cl hS0 _ (append_closure hw hv)
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (w - v) v) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure hwv hv)
  have hP3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append w v) ⊆ cl Y := subset_cl Y
  have hP4 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (w - v) v) ⊆ cl Y :=
    adjoinPt_sub_cl hBY _ (append_closure hwv hv)
  refine agr_via Y hP3 hP3 (fun c hc => Or.inl hc) ?_
  rw [baseChangeKRC_baseChangeKRC, e1.bc_eq hP1 hP2, e2.bc_eq hP3 hP4, baseChangeKRC_baseChangeKRC]

include hST in
/-- **Base change commutes with the convolution of representatives.** -/
theorem funBc_ifnConv {n : ℕ} (F G' : S.Fun (1 + n)) :
    funBc S T hST (ifnConv S F G') = ifnConv T (funBc S T hST F) (funBc S T hST G') := by
  rw [ifnConv, ifnConv, funBc_smul, convN, convN, funBc_pint, funBc_shearN, funBc_prodFun,
    baseChangeKRC_qD S.hc hST]

include hST in
/-- **Base change commutes with the convolution on `ifn`.** -/
theorem ifnBc_convIFn {n : ℕ} (f g : IFn S n) :
    ifnBc hST (convIFn S n f g) = convIFn T n (ifnBc hST f) (ifnBc hST g) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  rw [convIFn_mk, ifnBc_mk, ifnBc_mk, ifnBc_mk, convIFn_mk]
  exact congrArg _ (Subtype.ext (funBc_ifnConv hST F.1 G'.1))

end BaseChange

section Prop44

variable {S : Setting M} {n : ℕ}

/-- **Proposition 4.4 (convolution formula)**: `𝓕(f * g) = 𝓕f · 𝓕g` in `ifn(VFⁿ)`. -/
theorem fourierIFn_convIFn (f g : IFn S n) :
    fourierIFn S n (convIFn S n f g) = mulIFn S n (fourierIFn S n f) (fourierIFn S n g) := by
  refine ifn_ext fun b => ?_
  rw [valueKCC_mulIFn, valueKCC_fourierIFn, valueKCC_fourierIFn, valueKCC_fourierIFn, ifnBc_convIFn,
    fourierAt_convIFn]

/-- **Corollary 4.12**: `𝓕(f g) = 𝓕f * 𝓕g`. -/
theorem fourierIFn_mulIFn (f g : IFn S n) :
    fourierIFn S n (mulIFn S n f g) = convIFn S n (fourierIFn S n f) (fourierIFn S n g) := by
  refine fourierIFn_bijective.1 ?_
  rw [fourier_inversion, fourierIFn_convIFn, fourier_inversion, fourier_inversion, reflIFn_mulIFn]

end Prop44

end FourierSection4.Bdd
