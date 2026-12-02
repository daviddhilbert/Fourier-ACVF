import FourierSection3.BoundedComm

/-!
# Section 3 over `KRC^⋄`: coordinate permutations of functions

For a permutation `σ` of the coordinates of `VFⁿ`, `permFun σ f` is the function `y ↦ f(y ∘ σ)`
(`permFun_value`), and it has the same integral as `f` (`permFun_integral`). The terms are
reindexed by `σ` on the first `n` coordinates (`liftPerm`), which is an isomorphism of
`μ_Γ VF^⋄` (Section 2, `perm_iso`).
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
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

/-- A permutation of the first `n` of `n + k` coordinates. -/
def liftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Fin (n + k)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin k))).trans finSumFinEquiv)

theorem append_liftPerm {α : Type*} {n k : ℕ} (σ : Equiv.Perm (Fin n)) (y : Fin n → α) (z : Fin k → α) :
    Fin.append y z ∘ liftPerm σ k = Fin.append (y ∘ σ) z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [liftPerm, Fin.append_left, Fin.append_right]

section Transport

variable {S : Set M} {n : ℕ}

/-- **The transport by a permutation of the coordinates.** -/
def permTransport (σ : Equiv.Perm (Fin n)) : Bounded.Transport (M := M) S n where
  push k X := Bounded.permObj (liftPerm σ k) X
  pt y := y ∘ σ
  definable y c hc' := by
    rcases hc' with hcS | ⟨i, rfl⟩
    · exact Bounded.definable₁_of_mem (Or.inl hcS)
    · exact Bounded.definable₁_of_mem (Or.inr ⟨σ i, rfl⟩)
  fibre k X y := by
    have key : ∀ (q q' : Mixed M (n + k) X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
        q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
      rintro q q' hq hq' rfl
      rfl
    refine Bounded.obj_ext rfl ?_ ?_
    · rintro ⟨z, t⟩
      show (Fin.append y z ∘ liftPerm σ k, t) ∈ X.carrier.carrier ↔ (Fin.append (y ∘ σ) z, t) ∈ X.carrier.carrier
      rw [append_liftPerm]
    · rintro ⟨z, t⟩ hA hB
      exact key _ _ _ _ (Prod.ext (append_liftPerm σ y z) rfl)

end Transport

section Settings

variable (S : Setting M) {n : ℕ}

/-- **The function `y ↦ f(y ∘ σ)`.** -/
def permFun (σ : Equiv.Perm (Fin n)) (f : S.Fun n) : S.Fun n :=
  Bounded.Fn.push S.hc G (permTransport σ) f

variable {S}

theorem permFun_value (σ : Equiv.Perm (Fin n)) (f : S.Fun n) (y : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (permFun S σ f) y) (Setting.Fun.value S f (y ∘ σ)) :=
  Bounded.Fn.push_value S.hc G (permTransport σ) f y

/-- **Coordinate permutations preserve the integral.** -/
theorem permFun_integral (σ : Equiv.Perm (Fin n)) (f : S.Fun n) :
    Setting.Fun.integral S (permFun S σ f) = Setting.Fun.integral S f := by
  induction f using Quotient.inductionOn with | _ R => ?_
  have h := Bounded.Rep.integral_push S.hc G (permTransport (S := (S.C.base : Set M)) σ) 1
    (fun k X => by
      rw [one_mul]
      show Bounded.toKRC S.hc G _ (Bounded.cls S.hc (Bounded.permObj (liftPerm σ k) X)) =
        Bounded.toKRC S.hc G _ (Bounded.cls S.hc X)
      rw [Bounded.cls_permObj X S.one_mem_base S.neg_one_mem_base S.zero_mem_base G S.C.model00 S.hc
        S.C.uncountable S.C.saturated modelValued_compatible S.C.small S.nontrivialGamma (liftPerm σ k)]) R
  rw [one_mul] at h
  exact h

theorem permFun_add (σ : Equiv.Perm (Fin n)) (f g : S.Fun n) :
    permFun S σ (f + g) = permFun S σ f + permFun S σ g := by
  induction f using Quotient.inductionOn with | _ R => ?_
  induction g using Quotient.inductionOn with | _ R' => ?_
  refine congrArg (Quotient.mk (Bounded.repSetoid S.hc G (S.C.base : Set M) n)) ?_
  simp only [Bounded.Rep.push, Bounded.Rep.add, List.map_append]

end Settings

end FourierSection3.Bdd
