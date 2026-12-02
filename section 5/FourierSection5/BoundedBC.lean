import FourierSection5.BoundedBall

/-!
# Section 5 over `KRC^⋄`: base change of `KCC^⋄` and values at points of the base

* `kccBc`: base change `KCC^⋄(S) → KCC^⋄(T)` for `S ⊆ T` (from `funBc` on `fn^b(Ω)`, Section 3's
  `funBc_starFun`); `kccBc_toKCC`, `kccBc_comp`, `kccBc_refl`.
* `lastSlice_funBc`, `valueKCC_ifnBc`, `integralIFn_ifnBc`: base change commutes with slices, values and integrals;
  `ifnBc_ifnBc`, `ifnBc_refl`, `ifnBc_mulIFn`, `ifnBc_indBall`.
* `valAt f x hx ∈ KCC^⋄(T)`: the value of `f ∈ ifn(VFⁿ)` at a point `x` of the base of `T`; `valAt_ifnBc`,
  `valAt_mulIFn`, `valAt_add`, `valAt_indBall_mem/_not_mem`.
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
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section BC

variable {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base)

theorem funBc_zero' {k : ℕ} : funBc S T hST (0 : S.Fun k) = 0 :=
  Setting.Fun.ext fun a => by rw [funBc_value, Setting.Fun.value_zero, map_zero, Setting.Fun.value_zero]

/-- Base change of `fn^b(Ω)`. -/
def omegaBc : FnOmega S →+* FnOmega T where
  toFun f := ⟨funBc S T hST f.1, funBc_inv hST f.2⟩
  map_one' := Subtype.ext (funBc_mmFun hST)
  map_mul' f g := Subtype.ext (funBc_starFun hST f.1 g.1)
  map_zero' := Subtype.ext (funBc_zero' hST)
  map_add' f g := Subtype.ext (funBc_add hST f.1 g.1)

/-- **Base change of `KCC^⋄`.** -/
def kccBc : KCC S →+* KCC T :=
  Ideal.Quotient.lift (fnVOIdeal S) ((Ideal.Quotient.mk (fnVOIdeal T)).comp (omegaBc hST))
    (fun _ hf => Ideal.Quotient.eq_zero_iff_mem.mpr (funBc_inv hST hf))

theorem kccBc_mk (f : FnOmega S) :
    kccBc hST (Ideal.Quotient.mk (fnVOIdeal S) f) = Ideal.Quotient.mk (fnVOIdeal T) (omegaBc hST f) := rfl

theorem kccBc_toKCC (c : KR S) : kccBc hST (toKCC S c) = toKCC T (Bounded.baseChangeKRC S.hc G hST c) := by
  rw [toKCC, RingHom.comp_apply, kccBc_mk, toKCC, RingHom.comp_apply]
  congr 1
  apply Subtype.ext
  show funBc S T hST (c • mmFun S) = Bounded.baseChangeKRC S.hc G hST c • mmFun T
  rw [funBc_smul hST, funBc_mmFun]

/-- **Base change commutes with taking the last slice.** -/
theorem lastSlice_funBc {n : ℕ} (F : S.Fun (1 + n)) (x : Fin n → VF M) :
    lastSlice T (funBc S T hST F) x = funBc (ext0 S x) (ext0 T x) (ext0_le_of_le hST x) (lastSlice S F x) := by
  refine lastSlice_eq_of_agr _ x _ (fun d => ?_)
  rw [funBc_value, funBc_value]
  have e1 := lastSlice_value F x d
  refine ((Agr.bc _ _).trans e1.symm (fun b hb => Bounded.definable₁_of_mem ?_)).trans (Agr.bc _ _).symm
    (fun b hb => Bounded.definable₁_of_mem ?_)
  · rcases hb with hb | ⟨i, rfl⟩
    · exact Or.inl (Or.inl (hST hb))
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
  · rcases hb with hb | ⟨i, rfl⟩
    · exact Or.inr (Or.inl (ext0_le_of_le hST x hb))
    · exact Or.inr (Or.inr ⟨i, rfl⟩)

theorem kccAt_irepBc {n : ℕ} (F : IRep S n) (x : Fin n → VF M) :
    kccAt (irepBc hST F) x = kccBc (ext0_le_of_le hST x) (kccAt F x) := by
  unfold kccAt
  rw [kccBc_mk]
  congr 1
  exact Subtype.ext (lastSlice_funBc hST F.1 x)

/-- **The value of a base-changed function** is the base change of the value. -/
theorem valueKCC_ifnBc {n : ℕ} (f : IFn S n) (x : Fin n → VF M) :
    valueKCC (ifnBc hST f) x = kccBc (ext0_le_of_le hST x) (valueKCC f x) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [ifnBc_mk, valueKCC_mk, valueKCC_mk]
  exact kccAt_irepBc hST F x

/-- **Base change commutes with the integral.** -/
theorem integralIFn_ifnBc {n : ℕ} (f : IFn S n) :
    integralIFn T n (ifnBc hST f) = kccBc hST (integralIFn S n f) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [ifnBc_mk, integralIFn_mk, integralIFn_mk, kccBc_mk]
  congr 1
  exact Subtype.ext (funBc_pint hST F.1).symm

theorem funBc_funBc {U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base) {k : ℕ} (f : S.Fun k) :
    funBc T U hTU (funBc S T hST f) = funBc S U (hST.trans hTU) f :=
  Setting.Fun.ext fun a => by rw [funBc_value, funBc_value, funBc_value, baseChangeKRC_baseChangeKRC]

theorem funBc_refl {k : ℕ} (f : S.Fun k) : funBc S S (subset_refl (S.C.base : Set M)) f = f :=
  Setting.Fun.ext fun a => by rw [funBc_value]; exact baseChangeKRC_refl S.hc G _

theorem kccBc_comp {U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base) (z : KCC S) :
    kccBc hTU (kccBc hST z) = kccBc (hST.trans hTU) z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [kccBc_mk, kccBc_mk, kccBc_mk]
  congr 1
  exact Subtype.ext (funBc_funBc hST hTU f.1)

theorem kccBc_refl (z : KCC S) : kccBc (subset_refl (S.C.base : Set M)) z = z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [kccBc_mk]
  congr 1
  exact Subtype.ext (funBc_refl f.1)

theorem ifnBc_ifnBc {U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base) {n : ℕ} (f : IFn S n) :
    ifnBc hTU (ifnBc hST f) = ifnBc (hST.trans hTU) f :=
  ifn_ext fun x => by rw [valueKCC_ifnBc, valueKCC_ifnBc, valueKCC_ifnBc, kccBc_comp]

theorem ifnBc_refl {n : ℕ} (f : IFn S n) : ifnBc (subset_refl (S.C.base : Set M)) f = f :=
  ifn_ext fun x => by rw [valueKCC_ifnBc]; exact kccBc_refl _

theorem ifnBc_mulIFn {n : ℕ} (f g : IFn S n) :
    ifnBc hST (mulIFn S n f g) = mulIFn T n (ifnBc hST f) (ifnBc hST g) :=
  ifn_ext fun x => by rw [valueKCC_ifnBc, valueKCC_mulIFn, valueKCC_mulIFn, map_mul, valueKCC_ifnBc, valueKCC_ifnBc]

theorem ifnBc_indBall {n : ℕ} (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) :
    ifnBc hST (indBall S a e he ha heS) = indBall T a e he (fun i => hST (ha i)) (hST heS) := by
  refine ifn_ext fun x => ?_
  rw [valueKCC_ifnBc]
  by_cases hx : ∀ i, Valued.v (x i - a i) < Valued.v e
  · rw [valueKCC_indBall_mem _ _ _ _ _ _ hx, valueKCC_indBall_mem _ _ _ _ _ _ hx, map_one]
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hx, valueKCC_indBall_not_mem _ _ _ _ _ _ hx, map_zero]

end BC

/-! ### Values at points of the base, in `KCC^⋄(T)` -/

section ValAt

variable {T : Setting M} {n : ℕ}

theorem ext0_le_self (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    ((ext0 T x).C.base : Set M) ⊆ T.C.base :=
  reduce_extendVF_le T T x (subset_refl _) hx

/-- **The value of `f ∈ ifn(VFⁿ)` at a point `x` of the base**, in `KCC^⋄(T)`. -/
def valAt (f : IFn T n) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) : KCC T :=
  kccBc (ext0_le_self x hx) (valueKCC f x)

theorem valAt_ifnBc {S : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn S n) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (S.C.base : Set M)) :
    valAt (ifnBc hST f) x (fun i => hST (hx i)) = kccBc hST (valAt f x hx) := by
  rw [valAt, valAt, valueKCC_ifnBc, kccBc_comp, kccBc_comp]

theorem valAt_mulIFn (f g : IFn T n) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    valAt (mulIFn T n f g) x hx = valAt f x hx * valAt g x hx := by
  rw [valAt, valAt, valAt, valueKCC_mulIFn, map_mul]

theorem valAt_add (f g : IFn T n) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    valAt (f + g) x hx = valAt f x hx + valAt g x hx := by
  rw [valAt, valAt, valAt, ← RingHom.map_add]
  congr 1
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  rw [← Submodule.Quotient.mk_add, valueKCC_mk, valueKCC_mk, valueKCC_mk]
  exact kccAt_add F G' x

theorem valAt_indBall_mem (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M))
    (hxa : ∀ i, Valued.v (x i - a i) < Valued.v e) : valAt (indBall T a e he ha heT) x hx = 1 := by
  rw [valAt, valueKCC_indBall_mem _ _ _ _ _ _ hxa, map_one]

theorem valAt_indBall_not_mem (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M))
    (hxa : ¬ ∀ i, Valued.v (x i - a i) < Valued.v e) : valAt (indBall T a e he ha heT) x hx = 0 := by
  rw [valAt, valueKCC_indBall_not_mem _ _ _ _ _ _ hxa, map_zero]

end ValAt

end FourierSection5.Bdd
