import FourierSection4.BoundedIotaDef

/-!
# Section 4 over `KRC^⋄`: `𝓕` is a `KCC^⋄`-module automorphism (Remark 4.3, Corollary 4.11)

* `kccBc`: base change `KCC^⋄(S) → KCC^⋄(T)` for `S ⊆ T` (from `funBc`, which commutes with `⋆`).
* `ifnBc_smul`: base change of `ifn` is semilinear along `kccBc`; `ifnBc_add`.
* `valueKCC_smul`: `(k f)(x) = k · f(x)` in `KCC^⋄(S⁰⟨x⟩)`.
* **`fourierLin`**: `𝓕 : ifn(VFⁿ) →ₗ[KCC^⋄] ifn(VFⁿ)` (Remark 4.3); **`fourierEquiv`** (Corollary 4.11):
  `𝓕` is a `KCC^⋄`-module automorphism of `𝒮_n = ifn(VFⁿ)`.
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

section KCCBc

variable {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base)

theorem funBc_zero' {k : ℕ} : funBc S T hST (0 : S.Fun k) = 0 :=
  funBc_eq_zero hST rfl

/-- Base change of `fn^b(Ω)`, a ring homomorphism. -/
def fnOmegaBc : FnOmega S →+* FnOmega T where
  toFun f := ⟨funBc S T hST f.1, funBc_inv hST f.2⟩
  map_one' := Subtype.ext (funBc_mmFun hST)
  map_mul' f g := Subtype.ext (funBc_starFun hST f.1 g.1)
  map_zero' := Subtype.ext (funBc_zero' hST)
  map_add' f g := Subtype.ext (funBc_add hST f.1 g.1)

/-- **Base change of `KCC^⋄`.** -/
def kccBc : KCC S →+* KCC T :=
  Ideal.Quotient.lift (fnVOIdeal S) ((Ideal.Quotient.mk (fnVOIdeal T)).comp (fnOmegaBc hST)) (fun f hf => by
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    exact funBc_inv hST (W := ooSet) hf)

theorem kccBc_mk (f : FnOmega S) :
    kccBc hST (Ideal.Quotient.mk (fnVOIdeal S) f) = Ideal.Quotient.mk (fnVOIdeal T) (fnOmegaBc hST f) := rfl

include hST in
theorem funBc_shearD {n : ℕ} (F : S.Fun (1 + n + 1)) : funBc S T hST (shearD S F) = shearD T (funBc S T hST F) := by
  refine Setting.Fun.ext fun p => Agr.eq ?_
  obtain ⟨q, u, rfl⟩ := exists_append p
  obtain ⟨d, x, rfl⟩ := exists_append q
  rw [funBc_value]
  have e1 := shearD_value F d u x
  have e2 := shearD_value (funBc S T hST F) d u x
  rw [funBc_value] at e2
  set Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append d x) u) with hY
  have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hS0 : (S.C.base : Set M) ⊆ cl Y := hST.trans hBY
  have hall : ∀ i, ((Fin.append (Fin.append d x) u) i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt _ i)
  have hdx : ∀ i, ((Fin.append d x) i).val ∈ cl Y := fun i => by
    simpa only [Fin.append_left] using hall (Fin.castAdd 1 i)
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hdx (Fin.castAdd n i)
  have hx : ∀ i, (x i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using hdx (Fin.natAdd 1 i)
  have hu : ∀ i, (u i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using hall (Fin.natAdd (1 + n) i)
  have hdu : ∀ i, ((d - u) i).val ∈ cl Y := fun i => vf_sub_mem_closure' (hd i) (hu i)
  have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) u) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hx) hu)
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (d - u) x) u) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdu hx) hu)
  have hP3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append d x) u) ⊆ cl Y := subset_cl Y
  have hP4 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append (d - u) x) u) ⊆ cl Y :=
    adjoinPt_sub_cl hBY _ (append_closure (append_closure hdu hx) hu)
  refine agr_via Y hP3 hP3 (fun c hc => Or.inl hc) ?_
  rw [baseChangeKRC_baseChangeKRC, e1.bc_eq hP1 hP2, e2.bc_eq hP3 hP4, baseChangeKRC_baseChangeKRC]

include hST in
theorem funBc_convFirst {n : ℕ} (c : S.Fun 1) (F : S.Fun (1 + n)) :
    funBc S T hST (convFirst S c F) = convFirst T (funBc S T hST c) (funBc S T hST F) := by
  rw [convFirst, convFirst, funBc_smul, funBc_pint, funBc_shearD, funBc_prodFun, baseChangeKRC_qD S.hc hST]

variable {n : ℕ}

include hST in
/-- **Base change of `ifn` is semilinear.** -/
theorem ifnBc_smul (k : KCC S) (f : IFn S n) : ifnBc hST (k • f) = kccBc hST k • ifnBc hST f := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective k
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [kcc_smul_mk, ifnBc_mk, ifnBc_mk, kccBc_mk, kcc_smul_mk]
  exact congrArg _ (Subtype.ext (funBc_convFirst hST c.1 F.1))

include hST in
theorem ifnBc_add (f g : IFn S n) : ifnBc hST (f + g) = ifnBc hST f + ifnBc hST g := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  rw [← Submodule.Quotient.mk_add, ifnBc_mk, ifnBc_mk, ifnBc_mk, ← Submodule.Quotient.mk_add]
  exact congrArg _ (Subtype.ext (funBc_add hST F.1 G'.1))

end KCCBc

section Values

variable {S : Setting M} {n : ℕ}

/-- **`(k f)(x) = k · f(x)`** in `KCC^⋄(S⁰⟨x⟩)`. -/
theorem valueKCC_smul (k : KCC S) (f : IFn S n) (x : Fin n → VF M) :
    valueKCC (k • f) x = kccBc (base_subset_ext0 S x) k * valueKCC f x := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective k
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [kcc_smul_mk, valueKCC_mk, valueKCC_mk, kccBc_mk, kccAt, kccAt, ← RingHom.map_mul]
  congr 1
  exact Subtype.ext (lastSlice_convFirst c.1 F.1 x)

/-- **`𝓕` is additive.** -/
theorem fourierIFn_add (f g : IFn S n) : fourierIFn S n (f + g) = fourierIFn S n f + fourierIFn S n g :=
  ifn_ext fun b => by rw [valueKCC_add, valueKCC_fourierIFn, valueKCC_fourierIFn, valueKCC_fourierIFn,
    ifnBc_add, map_add]

/-- **`𝓕` is `KCC^⋄`-linear** (Remark 4.3). -/
theorem fourierIFn_smul (k : KCC S) (f : IFn S n) : fourierIFn S n (k • f) = k • fourierIFn S n f :=
  ifn_ext fun b => by rw [valueKCC_smul, valueKCC_fourierIFn, valueKCC_fourierIFn, ifnBc_smul, fourierAt_smul]

variable (S n)

/-- **The Fourier transform as a `KCC^⋄`-linear map** (Remark 4.3). -/
def fourierLin : IFn S n →ₗ[KCC S] IFn S n where
  toFun := fourierIFn S n
  map_add' := fourierIFn_add
  map_smul' := fourierIFn_smul

/-- **Corollary 4.11**: the Fourier transform is a `KCC^⋄`-module automorphism of `𝒮_n = ifn(VFⁿ)`. -/
def fourierEquiv : IFn S n ≃ₗ[KCC S] IFn S n :=
  LinearEquiv.ofBijective (fourierLin S n) fourierIFn_bijective

theorem fourierEquiv_apply (f : IFn S n) : fourierEquiv S n f = fourierIFn S n f := rfl

end Values

end FourierSection4.Bdd
