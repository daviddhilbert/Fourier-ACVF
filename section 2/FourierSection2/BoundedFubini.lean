import FourierSection2.BoundedPartialIntegral
import FourierSection2.BoundedDescent
import FourierSection2.BoundedFnRing
import Integration7.TermClosureDefinability

/-!
# Partial integrals and Fubini for functions

Over the base of a setting `S`:

* `Setting.extendVF_definable`: every element of the base of the setting `S⟨a⟩` (taken for the
  reduced setting, with the same base as `S`) is definable over `S ∪ {a}`. Hence the base change of
  `KRC^⋄` from `S ∪ {a}` to that base is injective (`Setting.baseChangeKRC_extendVF_injective`).
* `Setting.pint_equivalent`: **the partial integral of a representative depends only on its
  values.**
* `Setting.Fun.pint : S.Fun (n + m) → S.Fun n`, the partial integral over the last `m` variables,
  an additive map, with
  **`Setting.Fun.integral_pint : ∫_{VFⁿ} (∫_{VFᵐ} f) = ∫_{VFⁿ⁺ᵐ} f`** (Fubini).
* `Setting.Fun.slice a f`, the function `b ↦ f(a, b)` on `VFᵐ` over the base of `S⟨a⟩`, and
  `Setting.Fun.pint_value`: the value at `a` of the partial integral is the integral of the slice
  (after the base change to the base of `S⟨a⟩`, which is injective for a field-generated base:
  `Setting.baseChangeKRC_extendVF_injective_of_fieldGenerated`, module `BoundedSliceBase`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension
open DiamondIntegral.Section7.LiftClasses DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.RealBase

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : Setting M) {n m : ℕ}

/-- **Every element of the base of `S⟨a⟩` is definable over `S ∪ {a}`** (for the reduced setting,
which has the base of `S`). -/
theorem extendVF_definable (a : Fin n → VF M) :
    ∀ c ∈ ((S.reduce.extendVF a).C.base : Set M),
      (Bounded.adjoinPt (S.C.base : Set M) a).Definable₁ LRV {c} := by
  intro c hc
  have hmono := (closureBase_mono
    (B := (⟨S.reduce.base.real ∪ Set.range (fun j => (a j).val), S.reduce.base.gamma ∪ ∅⟩ : Base (M := M)))
    (C := closureBase (BT (adjoin S.C.base a))) ?_ ?_).1
  · rw [closureBase_idempotent] at hmono
    obtain ⟨σ, hσ⟩ := hmono hc
    have h1 : (adjoin S.C.base a : Set M).Definable₁ LRV {c} := ((real_base_iff S.hc).mp hσ).1
    exact definable_finite_index_parameter_descent _ h1
      (fun b hb => IntegrationInACVF.Section7.definable_singleton_mem_termClosure hb)
  · rintro x (hx | ⟨j, rfl⟩)
    · exact (subset_closureBase _).1 (subset_adjoin a hx)
    · exact (subset_closureBase _).1 (coordinate_mem_adjoin a j)
  · rintro γ (hγ | hγ)
    · exact (closureBase_mono (B := (⟨S.vfPoints, ∅⟩ : Base (M := M))) (C := BT (adjoin S.C.base a))
        (fun x hx => subset_adjoin a hx.1) (Set.empty_subset _)).2 hγ
    · exact hγ.elim

/-- **The base change of `KRC^⋄` from `S ∪ {a}` to the base of `S⟨a⟩` is injective.** -/
theorem baseChangeKRC_extendVF_injective (a : Fin n → VF M) :
    Function.Injective (Bounded.baseChangeKRC S.hc (ModelValueGroup M)
      (S.reduce.adjoinPt_subset_extendVF a)) :=
  Bounded.baseChangeKRC_injective_of_definable (S.extendVF_definable a) (ModelValueGroup M) S.hc
    (S.reduce.adjoinPt_subset_extendVF a)

/-- **The partial integral of a representative depends only on its values.** -/
theorem pint_equivalent (R R' : Bounded.Rep (M := M) (S.C.base : Set M) (n + m))
    (h : R.Equivalent S.hc (ModelValueGroup M) R') :
    (Bounded.Rep.pint R).Equivalent S.hc (ModelValueGroup M) (Bounded.Rep.pint R') := fun a =>
  S.baseChangeKRC_extendVF_injective a (S.reduce.pint_value_congr R R' h a)

/-- **The partial integral** of a function on `VFⁿ⁺ᵐ` over the last `m` variables. -/
def Fun.pint (f : S.Fun (n + m)) : S.Fun n :=
  Quotient.map Bounded.Rep.pint (fun R R' h => S.pint_equivalent R R' h) f

variable {S}

/-- **Fubini**: the integral over `VFⁿ` of the partial integral is the integral over `VFⁿ⁺ᵐ`. -/
theorem Fun.integral_pint (f : S.Fun (n + m)) : Fun.integral S (Fun.pint S f) = Fun.integral S f := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact S.integral_pint R

theorem Fun.pint_add (f g : S.Fun (n + m)) : Fun.pint S (f + g) = Fun.pint S f + Fun.pint S g := by
  induction f using Quotient.inductionOn with | _ R => ?_
  induction g using Quotient.inductionOn with | _ R' => ?_
  refine congrArg (Quotient.mk (Bounded.repSetoid S.hc (ModelValueGroup M) (S.C.base : Set M) n)) ?_
  simp only [Bounded.Rep.pint, Bounded.Rep.add, List.map_append]

variable (S)

/-- The fibre of a representative at `a` depends only on the values. -/
theorem sliceRep_equivalent (a : Fin n → VF M) (R R' : Bounded.Rep (M := M) (S.C.base : Set M) (n + m))
    (h : R.Equivalent S.hc (ModelValueGroup M) R') :
    (S.sliceRep a R).Equivalent S.hc (ModelValueGroup M) (S.sliceRep a R') := fun b => by
  rw [S.sliceRep_value a b R, S.sliceRep_value a b R', h (Fin.append a b)]

/-- **The slice** `b ↦ f(a, b)` of a function on `VFⁿ⁺ᵐ`, a function on `VFᵐ` over the base of
`S⟨a⟩`. -/
def Fun.slice (a : Fin n → VF M) (f : S.Fun (n + m)) : (S.extendVF a).Fun m :=
  Quotient.map (S.sliceRep a) (fun R R' h => S.sliceRep_equivalent a R R' h) f

variable {S}

/-- The values of the slice at `a` are the values of the function at the points `(a, b)`. -/
theorem Fun.slice_value (a : Fin n → VF M) (b : Fin m → VF M) (f : S.Fun (n + m)) :
    Fun.value (S.extendVF a) (Fun.slice S a f) b =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_append_subset a b)
        (Fun.value S f (Fin.append a b)) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact S.sliceRep_value a b R

/-- **Fubini, pointwise**: the value at `a` of the partial integral is the integral of the slice
at `a`, over the base of `S⟨a⟩`. -/
theorem Fun.pint_value (a : Fin n → VF M) (f : S.Fun (n + m)) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)
        (Fun.value S (Fun.pint S f) a) =
      Fun.integral (S.extendVF a) (Fun.slice S a f) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact (S.sliceRep_integral a R).symm

end FourierSection2.Setting
