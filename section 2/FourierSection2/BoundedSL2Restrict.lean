import FourierSection2.BoundedSL2Hecke

/-!
# Restriction of a function to a clopen definable set

* `Setting.Fun.restr A hA hAc f`: the restriction of `f` to a clopen set `A` definable over the base; its value
  at `y` is `f(y)` for `y ∈ A` and `0` otherwise (`Fun.restr_value`), and it is a function on `A`
  (`Fun.restr_inside`).
* `Setting.Fun.insideOn_of_vanish`: **a function that vanishes outside a clopen definable set `A` is a function
  on `A`.**
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M} {n : ℕ}
variable (A : Set (Fin n → VF M)) (hA : (S.C.base : Set M).Definable LRV (vfValues '' A)) (hAc : IsClopen A)

/-- The restriction of a term to the points over `A`. -/
def restrHom (X : Bounded.HomRep (M := M) (S.C.base : Set M) n) : Bounded.HomRep (M := M) (S.C.base : Set M) n :=
  ⟨X.1, restrictTo (G := ModelValueGroup M) S.C.model00 S.hc S.C.uncountable S.C.saturated modelValued_compatible
    A hA hAc X.2⟩

/-- The restriction of a representative to the points over `A`. -/
def restrRep (R : Bounded.Rep (M := M) (S.C.base : Set M) n) : Bounded.Rep (M := M) (S.C.base : Set M) n :=
  ⟨R.pos.map (restrHom A hA hAc), R.neg.map (restrHom A hA hAc)⟩

theorem restrRep_value (R : Bounded.Rep (M := M) (S.C.base : Set M) n) (y : Fin n → VF M) :
    (restrRep A hA hAc R).value S.hc (ModelValueGroup M) y =
      if y ∈ A then R.value S.hc (ModelValueGroup M) y else 0 := by
  have e : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n),
      ((L.map (restrHom A hA hAc)).map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 y).sum =
        if y ∈ A then (L.map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 y).sum else 0 := by
    intro L
    rw [List.map_map]
    have h1 : ∀ X : Bounded.HomRep (M := M) (S.C.base : Set M) n,
        ((fun X : Bounded.HomRep (M := M) (S.C.base : Set M) n => Bounded.valueAt S.hc (ModelValueGroup M) X.2 y) ∘
          restrHom A hA hAc) X = if y ∈ A then Bounded.valueAt S.hc (ModelValueGroup M) X.2 y else 0 :=
      fun X => valueAt_restrictTo S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
        modelValued_compatible A hA hAc X.2 y
    rw [List.map_congr_left (fun X _ => h1 X)]
    split_ifs with hy
    · rfl
    · simp
  show ((R.pos.map (restrHom A hA hAc)).map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 y).sum -
      ((R.neg.map (restrHom A hA hAc)).map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 y).sum = _
  rw [e, e]
  split_ifs with hy
  · rfl
  · exact sub_zero _

theorem restrRep_inside (R : Bounded.Rep (M := M) (S.C.base : Set M) n) : (restrRep A hA hAc R).Inside A := by
  refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨X, -, rfl⟩ := List.mem_map.mp hY
    intro y hy
    exact fibre_restrictTo_of_not_mem S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
      modelValued_compatible A hA hAc X.2 y hy
  · obtain ⟨X, -, rfl⟩ := List.mem_map.mp hY
    intro y hy
    exact fibre_restrictTo_of_not_mem S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
      modelValued_compatible A hA hAc X.2 y hy

/-- **The restriction of a function** to a clopen set `A` definable over the base. -/
def Fun.restr (f : S.Fun n) : S.Fun n :=
  Quotient.map (restrRep A hA hAc) (fun R R' h y => by rw [restrRep_value, restrRep_value, h y]) f

theorem Fun.restr_value (f : S.Fun n) (y : Fin n → VF M) :
    Fun.value S (Fun.restr A hA hAc f) y = if y ∈ A then Fun.value S f y else 0 := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact restrRep_value A hA hAc R y

theorem Fun.restr_inside (f : S.Fun n) : Fun.InsideOn S A (Fun.restr A hA hAc f) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact ⟨restrRep A hA hAc R, restrRep_inside A hA hAc R, rfl⟩

include hA hAc in
/-- **A function that vanishes outside a clopen definable set `A` is a function on `A`.** -/
theorem Fun.insideOn_of_vanish (f : S.Fun n) (h : ∀ y, y ∉ A → Fun.value S f y = 0) : Fun.InsideOn S A f := by
  have e : Fun.restr A hA hAc f = f := Fun.ext fun y => by
    rw [Fun.restr_value]
    split_ifs with hy
    · rfl
    · exact (h y hy).symm
  rw [← e]
  exact Fun.restr_inside A hA hAc f

end FourierSection2.Setting
