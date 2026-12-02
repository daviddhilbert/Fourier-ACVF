import FourierSection4.BoundedConvFormula

/-!
# Section 4 over `KRC^⋄`: pulling functions back along a surjection of the coordinates

For a surjection `c : Fin k → Fin n`, a function `f` on `VFᵏ` gives the function `a ↦ f(a ∘ c)` on `VFⁿ`
(`pullFun`): coordinates of `f` are identified (a diagonal). It is built from Section 2's `pullObj` on the
terms of representatives (the fibre coordinates are kept, `liftC`). This gives products of functions with
shared variables, for instance `F(d - y, x) E(y, x, b)` on `(d, y, x, b)`.

* `pullFun_value`: the value of `pullFun c f` at `a` is the value of `f` at `a ∘ c`.
* `pullFun_add`, `pullFun_smul`.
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

section Pull

variable {k n : ℕ} (c : Fin k → Fin n) (hsurj : Function.Surjective c)

/-- `c` on the point coordinates, the identity on `m` fibre coordinates. -/
def liftC (m : ℕ) : Fin (k + m) → Fin (n + m) :=
  Fin.addCases (fun i => Fin.castAdd m (c i)) (fun j => Fin.natAdd n j)

include hsurj in
theorem liftC_surjective (m : ℕ) : Function.Surjective (liftC c m) := by
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · obtain ⟨j, rfl⟩ := hsurj a
    exact ⟨Fin.castAdd m j, by simp [liftC]⟩
  · exact ⟨Fin.natAdd k b, by simp [liftC]⟩

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_comp_liftC {α : Type*} {m : ℕ} (a : Fin n → α) (z : Fin m → α) :
    Fin.append a z ∘ liftC c m = Fin.append (a ∘ c) z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [liftC]

omit [M ⊨ Axioms.ACVF] in
include hsurj in
/-- The coordinates of `a ∘ c` are those of `a`. -/
theorem adjoinPt_comp_eq (S₀ : Set M) (a : Fin n → VF M) :
    Bounded.adjoinPt S₀ (a ∘ c) = Bounded.adjoinPt S₀ a := by
  ext x
  constructor
  · rintro (hx | ⟨i, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨c i, rfl⟩
  · rintro (hx | ⟨i, rfl⟩)
    · exact Or.inl hx
    · obtain ⟨j, rfl⟩ := hsurj i
      exact Or.inr ⟨j, rfl⟩

variable (S : Setting M)

/-- The pull-back of a term. -/
def pullHom (X : Bounded.HomRep (M := M) (S.C.base : Set M) k) : Bounded.HomRep (M := M) (S.C.base : Set M) n :=
  ⟨X.1, Bounded.pullObj S.C.model00 S.hc S.C.uncountable S.C.saturated modelValued_compatible (liftC c X.1)
    (liftC_surjective c hsurj X.1) X.2⟩

variable {S}

theorem pullHom_fibre (X : Bounded.HomRep (M := M) (S.C.base : Set M) k) (a : Fin n → VF M) :
    Bounded.extObj ((Set.subset_union_left : Bounded.adjoinPt (S.C.base : Set M) a ⊆ _ ∪ Bounded.adjoinPt (S.C.base : Set M) (a ∘ c)))
        (Bounded.fibreObject (pullHom c hsurj S X).2 a) =
      Bounded.extObj ((Set.subset_union_right : Bounded.adjoinPt (S.C.base : Set M) (a ∘ c) ⊆ Bounded.adjoinPt (S.C.base : Set M) a ∪ _))
        (Bounded.fibreObject X.2 (a ∘ c)) := by
  have key : ∀ (q q' : Mixed M (k + X.1) X.2.labels) (hq : q ∈ X.2.carrier.carrier)
      (hq' : q' ∈ X.2.carrier.carrier),
      q = q' → gammaMapValue X.2.form ⟨q, hq⟩ = gammaMapValue X.2.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  refine Bounded.obj_ext rfl ?_ ?_
  · rintro ⟨z, t⟩
    show (Fin.append a z ∘ liftC c X.1, t) ∈ X.2.carrier.carrier ↔ (Fin.append (a ∘ c) z, t) ∈ X.2.carrier.carrier
    exact ⟨fun h => (append_comp_liftC c a z) ▸ h, fun h => (append_comp_liftC c a z).symm ▸ h⟩
  · rintro ⟨z, t⟩ hA hB
    exact key _ _ _ _ (Prod.ext (append_comp_liftC c a z) rfl)

theorem pullHom_value (X : Bounded.HomRep (M := M) (S.C.base : Set M) k) (a : Fin n → VF M) :
    Bounded.baseChangeKRC S.hc G ((Set.subset_union_left : Bounded.adjoinPt (S.C.base : Set M) a ⊆ _ ∪ Bounded.adjoinPt (S.C.base : Set M) (a ∘ c)))
        (Bounded.valueAt S.hc G (pullHom c hsurj S X).2 a) =
      Bounded.baseChangeKRC S.hc G ((Set.subset_union_right : Bounded.adjoinPt (S.C.base : Set M) (a ∘ c) ⊆ Bounded.adjoinPt (S.C.base : Set M) a ∪ _))
        (Bounded.valueAt S.hc G X.2 (a ∘ c)) := by
  show Bounded.toKRC S.hc G _ (Bounded.baseChange S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject _ a))) =
    Bounded.toKRC S.hc G _ (Bounded.baseChange S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject X.2 (a ∘ c))))
  rw [Bounded.baseChange_cls, Bounded.baseChange_cls, pullHom_fibre]

variable (S)

/-- The pull-back of a representative. -/
def pullRep (R : Bounded.Rep (M := M) (S.C.base : Set M) k) : Bounded.Rep (M := M) (S.C.base : Set M) n :=
  ⟨R.pos.map (pullHom c hsurj S), R.neg.map (pullHom c hsurj S)⟩

variable {S}

theorem pullRep_value (R : Bounded.Rep (M := M) (S.C.base : Set M) k) (a : Fin n → VF M) :
    Bounded.baseChangeKRC S.hc G ((Set.subset_union_left : Bounded.adjoinPt (S.C.base : Set M) a ⊆ _ ∪ Bounded.adjoinPt (S.C.base : Set M) (a ∘ c)))
        ((pullRep c hsurj S R).value S.hc G a) =
      Bounded.baseChangeKRC S.hc G ((Set.subset_union_right : Bounded.adjoinPt (S.C.base : Set M) (a ∘ c) ⊆ Bounded.adjoinPt (S.C.base : Set M) a ∪ _))
        (R.value S.hc G (a ∘ c)) := by
  have e : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) k),
      Bounded.baseChangeKRC S.hc G ((Set.subset_union_left : Bounded.adjoinPt (S.C.base : Set M) a ⊆ _ ∪ Bounded.adjoinPt (S.C.base : Set M) (a ∘ c)))
          ((L.map (pullHom c hsurj S)).map fun X => Bounded.valueAt S.hc G X.2 a).sum =
        Bounded.baseChangeKRC S.hc G ((Set.subset_union_right : Bounded.adjoinPt (S.C.base : Set M) (a ∘ c) ⊆ Bounded.adjoinPt (S.C.base : Set M) a ∪ _))
          (L.map fun X => Bounded.valueAt S.hc G X.2 (a ∘ c)).sum := by
    intro L
    rw [map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => pullHom_value c hsurj X a))
  show Bounded.baseChangeKRC S.hc G _ (((R.pos.map (pullHom c hsurj S)).map fun X => Bounded.valueAt S.hc G X.2 a).sum -
      ((R.neg.map (pullHom c hsurj S)).map fun X => Bounded.valueAt S.hc G X.2 a).sum) =
    Bounded.baseChangeKRC S.hc G _ ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 (a ∘ c)).sum -
      (R.neg.map fun X => Bounded.valueAt S.hc G X.2 (a ∘ c)).sum)
  rw [map_sub, map_sub, e, e]

include hsurj in
theorem pairBase_comp_params (a : Fin n → VF M) :
    ∀ x ∈ Bounded.adjoinPt (S.C.base : Set M) a ∪ Bounded.adjoinPt (S.C.base : Set M) (a ∘ c),
      (Bounded.adjoinPt (S.C.base : Set M) a).Definable₁ LRV {x} := by
  rintro x (hx | hx)
  · exact Bounded.definable₁_of_mem hx
  · rw [adjoinPt_comp_eq c hsurj] at hx
    exact Bounded.definable₁_of_mem hx

theorem pullRep_equivalent (R R' : Bounded.Rep (M := M) (S.C.base : Set M) k) (h : R.Equivalent S.hc G R') :
    (pullRep c hsurj S R).Equivalent S.hc G (pullRep c hsurj S R') := fun a =>
  Bounded.baseChangeKRC_injective_of_definable (pairBase_comp_params c hsurj a) G S.hc
    ((Set.subset_union_left : Bounded.adjoinPt (S.C.base : Set M) a ⊆ _ ∪ Bounded.adjoinPt (S.C.base : Set M) (a ∘ c)))
    (by rw [pullRep_value, pullRep_value, h (a ∘ c)])

variable (S)

/-- **The pull-back of a function** along a surjection of the coordinates: `a ↦ f(a ∘ c)`. -/
def pullFun (f : S.Fun k) : S.Fun n :=
  Quotient.map (pullRep c hsurj S) (fun R R' h => pullRep_equivalent c hsurj R R' h) f

variable {S}

/-- **The value of the pull-back at `a` is the value at `a ∘ c`.** -/
theorem pullFun_value (f : S.Fun k) (a : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (pullFun c hsurj S f) a) (Setting.Fun.value S f (a ∘ c)) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact pullRep_value c hsurj R a

include hsurj in
theorem pullFun_params (a : Fin n → VF M) :
    ∀ x ∈ Bounded.adjoinPt (S.C.base : Set M) (a ∘ c), (Bounded.adjoinPt (S.C.base : Set M) a).Definable₁ LRV {x} := by
  intro x hx
  rw [adjoinPt_comp_eq c hsurj] at hx
  exact Bounded.definable₁_of_mem hx

theorem pullFun_add (f g : S.Fun k) : pullFun c hsurj S (f + g) = pullFun c hsurj S f + pullFun c hsurj S g := by
  refine Setting.Fun.ext fun a => Agr.eq ?_
  rw [Setting.Fun.value_add]
  exact ((pullFun_value c hsurj (f + g) a).trans (by rw [Setting.Fun.value_add]; exact
    ((pullFun_value c hsurj f a).symm.add (pullFun_value c hsurj g a).symm))
    (fun x hx => (pullFun_params c hsurj a x hx).mono Set.subset_union_left))

theorem pullFun_smul (r : KR S) (f : S.Fun k) : pullFun c hsurj S (r • f) = r • pullFun c hsurj S f := by
  refine Setting.Fun.ext fun a => Agr.eq ?_
  rw [smul_value]
  refine (pullFun_value c hsurj (r • f) a).trans ?_ (fun x hx => (pullFun_params c hsurj a x hx).mono Set.subset_union_left)
  rw [smul_value]
  exact (Agr.scalar _ _ r).mul (pullFun_value c hsurj f a).symm

end Pull

end FourierSection4.Bdd
