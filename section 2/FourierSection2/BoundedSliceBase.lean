import FourierSection2.BoundedFieldGenerated

/-!
# The base of a slice

The slices and the pointwise form of Fubini (`Setting.Fun.slice`, `Setting.Fun.pint_value`) live over
the base of the setting `S⟨a⟩ = S.extendVF a`, while the injectivity of the base change used to define
the partial integral (`Setting.baseChangeKRC_extendVF_injective`) is proved for the reduced setting
`S.reduce.extendVF a`. For a field-generated base the two have the same base:

* `Setting.extendVF_definable_of_fieldGenerated`: every element of the base of `S⟨a⟩` is definable
  over `S ∪ {a}`;
* `Setting.extendVF_base_eq_reduce`: the bases of `S⟨a⟩` and of `S.reduce⟨a⟩` are equal;
* `Setting.baseChangeKRC_extendVF_injective_of_fieldGenerated`: the base change of `KRC^⋄` from
  `S ∪ {a}` to the base of `S⟨a⟩` is injective;
* `Setting.Fun.pint_value_eq_iff`: hence the value at `a` of a partial integral is determined by the
  integral of the slice at `a`, and conversely.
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
variable (S : Setting M) [S.FieldGenerated] {n m : ℕ}

/-- **Every element of the base of `S⟨a⟩` is definable over `S ∪ {a}`**, for a field-generated
base. -/
theorem extendVF_definable_of_fieldGenerated (a : Fin n → VF M) :
    ∀ c ∈ ((S.extendVF a).C.base : Set M),
      (Bounded.adjoinPt (S.C.base : Set M) a).Definable₁ LRV {c} := by
  intro c hc
  have hmono := (closureBase_mono
    (B := (⟨S.base.real ∪ Set.range (fun j => (a j).val), S.base.gamma ∪ ∅⟩ : Base (M := M)))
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
    · have h1 : γ ∈ (closureBase (⟨(S.C.base : Set M), ∅⟩ : Base (M := M))).gamma :=
        (gamma_real_codes_iff S.hc _ _).mpr (FieldGenerated.named γ hγ)
      exact (closureBase_mono (B := (⟨(S.C.base : Set M), ∅⟩ : Base (M := M))) (C := BT (adjoin S.C.base a))
        (fun x hx => subset_adjoin a hx) (Set.empty_subset _)).2 h1
    · exact hγ.elim

/-- **The bases of `S⟨a⟩` and of `S.reduce⟨a⟩` are equal**, for a field-generated base. -/
theorem extendVF_base_eq_reduce (a : Fin n → VF M) :
    ((S.extendVF a).C.base : Set M) = ((S.reduce.extendVF a).C.base : Set M) := by
  let X : Set M := Set.range fun j => (a j).val
  let BS : Base (M := M) := ⟨S.base.real ∪ X, S.base.gamma ∪ ∅⟩
  let BR : Base (M := M) := ⟨S.reduce.base.real ∪ X, S.reduce.base.gamma ∪ ∅⟩
  have h1 : (closureBase BS).real ⊆ (closureBase BR).real := by
    have hle := (closureBase_mono (B := BS) (C := closureBase BR) (subset_closureBase BR).1 (by
      rintro γ (hγ | hγ)
      · have h1 : γ ∈ (closureBase (⟨(S.C.base : Set M), ∅⟩ : Base (M := M))).gamma :=
          (gamma_real_codes_iff S.hc _ _).mpr (FieldGenerated.named γ hγ)
        exact (closureBase_mono (B := (⟨(S.C.base : Set M), ∅⟩ : Base (M := M))) (C := BR)
          (fun x hx => Or.inl hx) (Set.empty_subset _)).2 h1
      · exact hγ.elim)).1
    rwa [closureBase_idempotent] at hle
  have h2 : (closureBase BR).real ⊆ (closureBase BS).real := by
    have hle := (closureBase_mono (B := BR) (C := closureBase BS) (subset_closureBase BS).1 (by
      rintro γ (hγ | hγ)
      · exact (closureBase_mono (B := (⟨S.vfPoints, ∅⟩ : Base (M := M))) (C := BS)
          (fun x hx => Or.inl hx.1) (Set.empty_subset _)).2 hγ
      · exact hγ.elim)).1
    rwa [closureBase_idempotent] at hle
  exact Set.Subset.antisymm h1 h2

/-- **The base change of `KRC^⋄` from `S ∪ {a}` to the base of `S⟨a⟩` is injective**, for a
field-generated base. -/
theorem baseChangeKRC_extendVF_injective_of_fieldGenerated (a : Fin n → VF M) :
    Function.Injective (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)) :=
  Bounded.baseChangeKRC_injective_of_definable (S.extendVF_definable_of_fieldGenerated a) (ModelValueGroup M)
    S.hc (S.adjoinPt_subset_extendVF a)

variable {S}

/-- **The value at `a` of a partial integral is determined by the integral of the slice at `a`**:
two partial integrals agree at `a` exactly when the integrals of the slices at `a` agree. -/
theorem Fun.pint_value_eq_iff (a : Fin n → VF M) (f g : S.Fun (n + m)) :
    Fun.value S (Fun.pint S f) a = Fun.value S (Fun.pint S g) a ↔
      Fun.integral (S.extendVF a) (Fun.slice S a f) = Fun.integral (S.extendVF a) (Fun.slice S a g) := by
  rw [← Fun.pint_value, ← Fun.pint_value]
  exact (S.baseChangeKRC_extendVF_injective_of_fieldGenerated a).eq_iff.symm

end FourierSection2.Setting
