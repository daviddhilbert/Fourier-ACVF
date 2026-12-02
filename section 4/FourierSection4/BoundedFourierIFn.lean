import FourierSection4.BoundedGlobal
import FourierSection4.BoundedProp410

/-!
# Section 4 over `KRC^⋄`: values in `KCC^⋄`, and the Fourier transform as a function

* `kccAt F x ∈ KCC^⋄(S⁰⟨x⟩)`: the value at `x` of the function represented by `F` (the class of the last
  slice); `valueKCC f x` on `ifn(VFⁿ)`; **`ifn_ext`**: functions with the same values at every point are equal.
* `ifnBc`: base change of `ifn` to a setting with a larger base.
* `FourierData F`: a support radius `v(e₁)` and a radius of constancy `v(r)`, `e₁, r ∈ VF(S)ˣ`; in the bounded
  setting every function has such data (Definition 4.7 with a uniform radius: `ifn = 𝒮_n`).
* **`valueKCC_fourierRepIFn`** (Lemma 4.2 and Definition 4.1 globally): the global transform `F̂` on the box of
  radius `|e₂| = (|r| |u|)⁻¹` represents `f̂`: at every point `b`, its value is `f̂(b)` computed over `S⁰⟨b⟩`;
  outside the box `f̂(b) = 0` by Proposition 4.10.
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

/-! ### Values in `KCC^⋄` -/

section Values

variable {S : Setting M} {n : ℕ}

/-- The class in `KCC^⋄(S⁰⟨x⟩)` of the last slice of an `𝔐`-invariant representative. -/
def kccAt (F : IRep S n) (x : Fin n → VF M) : KCC (ext0 S x) :=
  Ideal.Quotient.mk (fnVOIdeal (ext0 S x)) ⟨lastSlice S F.1 x, (firstInv_iff_lastSlice mmSet F.1).mp F.2 x⟩

theorem value_sub_fun {T : Setting M} {k : ℕ} (f g : T.Fun k) (a : Fin k → VF M) :
    Setting.Fun.value T (f - g) a = Setting.Fun.value T f a - Setting.Fun.value T g a := by
  rw [sub_eq_add_neg, Setting.Fun.value_add, Setting.Fun.value_neg, ← sub_eq_add_neg]

theorem lastSlice_sub' (F F' : S.Fun (1 + n)) (x : Fin n → VF M) :
    lastSlice S (F - F') x = lastSlice S F x - lastSlice S F' x := by
  refine lastSlice_eq_of_agr _ x _ (fun d => ?_)
  rw [value_sub_fun, value_sub_fun]
  have e1 := (lastSlice_value F x d).symm
  have e2 := (lastSlice_value F' x d).symm
  exact e1.sub e2

theorem kccAt_eq_iff (F F' : IRep S n) (x : Fin n → VF M) :
    kccAt F x = kccAt F' x ↔ Inv (ext0 S x) ooSet (lastSlice S F.1 x - lastSlice S F'.1 x) := by
  rw [kccAt, kccAt, Ideal.Quotient.eq]
  rfl

/-- **Equal values at every point give equal functions.** -/
theorem irep_class_eq (F F' : IRep S n) (h : ∀ x, kccAt F x = kccAt F' x) :
    (Submodule.Quotient.mk F : IFn S n) = Submodule.Quotient.mk F' := by
  rw [Submodule.Quotient.eq]
  show FirstInv S ooSet (F.1 - F'.1)
  refine (firstInv_iff_lastSlice ooSet _).mpr (fun x => ?_)
  rw [lastSlice_sub']
  exact (kccAt_eq_iff F F' x).mp (h x)

theorem kccAt_of_mem (F F' : IRep S n) (h : F - F' ∈ irepO S n) (x : Fin n → VF M) : kccAt F x = kccAt F' x := by
  rw [kccAt_eq_iff, ← lastSlice_sub']
  exact (firstInv_iff_lastSlice ooSet _).mp h x

/-- **The value at `x`** of `f ∈ ifn(VFⁿ)`, in `KCC^⋄(S⁰⟨x⟩)`. -/
def valueKCC (f : IFn S n) (x : Fin n → VF M) : KCC (ext0 S x) :=
  Quotient.liftOn' f (fun F => kccAt F x) (fun F F' h => kccAt_of_mem F F'
    ((Submodule.quotientRel_def _).mp h) x)

theorem valueKCC_mk (F : IRep S n) (x : Fin n → VF M) :
    valueKCC (Submodule.Quotient.mk F) x = kccAt F x := rfl

/-- **`ifn` extensionality.** -/
theorem ifn_ext {f g : IFn S n} (h : ∀ x, valueKCC f x = valueKCC g x) : f = g := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ F' => ?_
  exact irep_class_eq F F' h

end Values

/-! ### Base change of `ifn` -/

section BaseChange

variable {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {n : ℕ}

/-- Base change of representatives. -/
def irepBc (F : IRep S n) : IRep T n := ⟨funBc S T hST F.1, firstInv_funBc hST F.2⟩

/-- **Base change of `ifn`.** -/
def ifnBc (f : IFn S n) : IFn T n :=
  Quotient.liftOn' f (fun F => Submodule.Quotient.mk (irepBc hST F)) (fun F F' h => by
    rw [Submodule.Quotient.eq]
    have h' : FirstInv S ooSet (F.1 - F'.1) := (Submodule.quotientRel_def _).mp h
    show FirstInv T ooSet (funBc S T hST F.1 - funBc S T hST F'.1)
    have e : funBc S T hST F.1 - funBc S T hST F'.1 = funBc S T hST (F.1 - F'.1) := by
      refine Setting.Fun.ext fun a => ?_
      rw [value_sub_fun, funBc_value, funBc_value, funBc_value, value_sub_fun, map_sub]
    rw [e]
    exact firstInv_funBc hST h')

theorem ifnBc_mk (F : IRep S n) : ifnBc hST (Submodule.Quotient.mk F) = Submodule.Quotient.mk (irepBc hST F) := rfl

end BaseChange

/-! ### Data of a Schwartz function -/

section Data

variable {S : Setting M} {n : ℕ}

/-- **A support radius and a radius of constancy** of a representative, both values of points of the base. -/
structure FourierData (F : S.Fun (1 + n)) where
  e₁ : VF M
  r : VF M
  he₁0 : e₁ ≠ 0
  hr0 : r ≠ 0
  he₁ : e₁.val ∈ (S.C.base : Set M)
  hr : r.val ∈ (S.C.base : Set M)
  supp : XSupp e₁ F
  const : XConst r F

theorem XConst.funBc {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {r : VF M} {F : S.Fun (1 + n)}
    (h : XConst r F) : XConst (S := T) r (funBc S T hST F) := fun d x x' hxx => by
  rw [funBc_value, funBc_value]
  exact (h d x x' hxx).mono _ _

theorem XSupp.funBc' {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {e : VF M} {F : S.Fun (1 + n)}
    (h : XSupp e F) : XSupp' (S := T) e (funBc S T hST F) := fun d x hx => by
  rw [funBc_value, h d x hx, map_zero]

variable (S) in
/-- A point of the base of absolute value `< 1`. -/
def uPos : VF M := (S.exists_point_pos).choose

theorem uPos_spec : uPos S ≠ 0 ∧ (uPos S).val ∈ (S.C.base : Set M) ∧ Valued.v (uPos S) < 1 :=
  (S.exists_point_pos).choose_spec

/-- The radius of the box: `e₂ = (r u)⁻¹`, so `|e₂| > |r|⁻¹`. -/
def FourierData.e₂ {F : S.Fun (1 + n)} (D : FourierData F) : VF M := (D.r * uPos S)⁻¹

theorem FourierData.he₂0 {F : S.Fun (1 + n)} (D : FourierData F) : D.e₂ ≠ 0 :=
  inv_ne_zero (mul_ne_zero D.hr0 uPos_spec.1)

theorem FourierData.he₂ {F : S.Fun (1 + n)} (D : FourierData F) : D.e₂.val ∈ (S.C.base : Set M) :=
  S.inv_mem_base (base_closed (Bounded.vf_mul_mem_closure (mem_closure_of_mem D.hr)
    (mem_closure_of_mem uPos_spec.2.1)))

theorem FourierData.out_large {F : S.Fun (1 + n)} (D : FourierData F) {t : VF M}
    (ht : Valued.v D.e₂ ≤ Valued.v t) : 1 < Valued.v t * Valued.v D.r := by
  have hr : 0 < Valued.v D.r := v_pos D.hr0
  have hu : 0 < Valued.v (uPos S) := v_pos uPos_spec.1
  have he : Valued.v D.e₂ * Valued.v D.r = (Valued.v (uPos S))⁻¹ := by
    rw [FourierData.e₂, map_inv₀, map_mul, mul_inv, mul_comm (Valued.v D.r)⁻¹, mul_assoc,
      inv_mul_cancel₀ hr.ne', mul_one]
  calc 1 < (Valued.v (uPos S))⁻¹ := one_lt_inv₀ hu |>.mpr uPos_spec.2.2
    _ = Valued.v D.e₂ * Valued.v D.r := he.symm
    _ ≤ Valued.v t * Valued.v D.r := mul_le_mul_of_nonneg_right ht zero_le'

/-- **The representative of `f̂`.** -/
def FourierData.hatRep {F : IRep S n} (D : FourierData F.1) : IRep S n :=
  ⟨fourierRep S D.he₁0 D.he₂0 D.he₁ D.he₂ F.1, firstInv_fourierRep F.1 F.2 D.supp⟩

/-- **The global transform represents `f̂`**: its value at every point `b` is `f̂(b)` computed over `S⁰⟨b⟩`. -/
theorem kccAt_hatRep {F : IRep S n} (D : FourierData F.1) (b : Fin n → VF M) :
    kccAt D.hatRep b = fourierAt (ext0 S b) b (coord_mem_ext0 (S := S) b)
      (ifnBc (base_subset_ext0 S b) (Submodule.Quotient.mk F)) := by
  rw [ifnBc_mk, fourierAt_mk, kccAt]
  by_cases hb : ∀ i, Valued.v (b i) < Valued.v D.e₂
  · congr 2
    exact lastSlice_fourierRep F.1 F.2 D.supp b hb
  · push Not at hb
    obtain ⟨i₀, hi₀⟩ := hb
    have hz := fourierAt_eq_zero (ext0 S b) (coord_mem_ext0 (S := S) b) (irepBc (base_subset_ext0 S b) F)
      (D.const.funBc (base_subset_ext0 S b)) i₀ (D.out_large hi₀)
    rw [fourierAt_mk] at hz
    rw [hz]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    show Inv _ ooSet (lastSlice S (fourierRep S D.he₁0 D.he₂0 D.he₁ D.he₂ F.1) b)
    rw [lastSlice_fourierRep_out F.1 b (fun h => not_lt.mpr hi₀ (h i₀))]
    exact inv_zero ooSet

end Data

end FourierSection4.Bdd
