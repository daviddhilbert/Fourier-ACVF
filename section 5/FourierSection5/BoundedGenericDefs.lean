import FourierSection5.BoundedEscape

/-!
# Section 5 over `KRC^⋄`: generic points, property (F), and the statements of the study of Remark 5.12

Definitions shared by the modules that settle the two open points of Remark 5.12 (study of 7 December 2026).

* `GenericOver T t`: `t ≠ 0` and `v(t)` lies above every radius definable over `T` (the type `p_T`).
* `PropertyF M`, **property (F)**: for every setting `U` and every `f ∈ ifn(VFⁿ)` over `U`, the set of points at which
  `f` vanishes is a union of sets definable over `U`.
* `GenericInjective M`: for every setting `T` and every `t` generic over `T`, the base change `KCC(T) → KCC(T⟨t⟩)` is
  injective (Lemma E at *every* point of value above `Γ(T)`).
* `genericFibre Ψ`: the set of `z` such that `(z, s) ∈ Ψ` for every nonzero `s` of small enough value; it defines the
  type `p` (for `Ψ` definable over `S` and `t` generic over `S⟨z⟩`, `(z, t) ∈ Ψ ↔ z ∈ genericFibre Ψ`).
* `SameType S z z'`: `z` and `z'` lie in the same sets definable over `S`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **`t` is generic over `T`**: `t ≠ 0` and its value lies above every radius definable over `T`. -/
def GenericOver (T : Setting M) (t : VF M) : Prop :=
  t ≠ 0 ∧ ∀ γ : Gamma M, Bounded.GammaNamed (T.C.base : Set M) γ → γ.val < vfValue t

variable (M) in
/-- **Property (F)**: the zero set of a function in `ifn(VFⁿ)` over a setting `U` is a union of sets definable over
`U`. -/
def PropertyF : Prop :=
  ∀ (U : Setting M) (n : ℕ) (f : IFn U n) (x : Fin n → VF M), valueKCC f x = 0 →
    ∃ V : Set (Fin n → VF M), (U.C.base : Set M).Definable LRV (vfValues '' V) ∧ x ∈ V ∧
      ∀ y ∈ V, valueKCC f y = 0

variable (M) in
/-- **Injectivity at generic points**: `KCC(T) → KCC(T⟨t⟩)` is injective for every `t` generic over `T`. -/
def GenericInjective : Prop :=
  ∀ (T : Setting M) (t : VF M), GenericOver T t → ∀ u : KCC T,
    kccBc (base_subset_ext0 T (fun _ : Fin 1 => t)) u = 0 → u = 0

/-- **The generic fibre** of `Ψ ⊆ VF^{m+1}`: the `z` with `(z, s) ∈ Ψ` for all nonzero `s` of small enough value. -/
def genericFibre {m : ℕ} (Ψ : Set (Fin (m + 1) → VF M)) : Set (Fin m → VF M) :=
  {z | ∃ ρ : VF M, ρ ≠ 0 ∧ ∀ s : VF M, s ≠ 0 → Valued.v s < Valued.v ρ →
    (Fin.snoc (α := fun _ => VF M) z s) ∈ Ψ}

/-- **`z` and `z'` have the same type over `S`**: they lie in the same sets definable over `S`. -/
def SameType (S : Setting M) {m : ℕ} (z z' : Fin m → VF M) : Prop :=
  ∀ Θ : Set (Fin m → VF M), (S.C.base : Set M).Definable LRV (vfValues '' Θ) → (z ∈ Θ ↔ z' ∈ Θ)

theorem SameType.symm {S : Setting M} {m : ℕ} {z z' : Fin m → VF M} (h : SameType S z z') : SameType S z' z :=
  fun Θ hΘ => (h Θ hΘ).symm

end FourierSection5.Bdd
