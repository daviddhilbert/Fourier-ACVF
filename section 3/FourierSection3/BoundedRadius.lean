import FourierSection3.BoundedBalls

/-!
# Section 3 over `KRC^⋄`: functions are locally constant at a uniform named radius

Every object of `μ_Γ VF^⋄` is invariant, with its form, at one radius named over the base
(Forey and Yin, the uniform invariance of proper invariant sets and of the levels of their forms:
`DiamondIntegral.Section6.gamma_form_all_levels_uniform_invariant`, with the rational-affine input
discharged in diamond). Hence:

* `fibre_eq_of_congruent`: the fibres of an object at two points of `VFⁿ` congruent at that radius
  are equal (over `S ∪ {a} ∪ {a'}`);
* **`exists_uniform_radius`**: for every function `f ∈ fn(VFⁿ, KRC^⋄)` there is `δ ∈ Γ`, named over the
  base, `δ ≥ 0`, such that `f(a) = f(a')` over `S ∪ {a} ∪ {a'}` whenever `v(aᵢ - a'ᵢ) > δ` for all
  `i`.

This is the bounded form of the local constancy that Lemma B, the definable radius `ι_f` and
Lemma 4.8 need: in the bounded setting the radius is uniform by construction.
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

section Radius

variable {S : Setting M}

/-- **Uniform radius of an object**: one radius named over the base at which the set and its form
are invariant. -/
theorem obj_uniform_radius {N : ℕ} (X : VFObject (M := M) (S.C.base : Set M) N) :
    ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧ 1 ≤ δ ∧
      ∀ (x x' : Fin N → VF M), DiamondIntegral.Section6.Congruent (fun _ => δ) x x' → ∀ u : Fin X.labels → RVInfinity M,
        ((x, u) ∈ X.carrier.carrier ↔ (x', u) ∈ X.carrier.carrier) ∧
        ∀ (h : (x, u) ∈ X.carrier.carrier) (h' : (x', u) ∈ X.carrier.carrier),
          gammaMapValue X.form ⟨(x, u), h⟩ = gammaMapValue X.form ⟨(x', u), h'⟩ := by
  obtain ⟨δ, hδ, h1, hset, hlev⟩ := gamma_form_all_levels_uniform_invariant S.C.model00 S.hc
    (DiamondIntegral.Section7.LiftClasses.lin (M := M)) S.C.uncountable S.C.saturated modelValued_compatible
    S.C.small S.nontrivialGamma X.proper (gammaFormExtension X.form) (gammaFormExtension_graph_definable X.form)
    (fun u γ => Bounded.vfObject_levels modelValued_compatible X u γ)
  refine ⟨δ, hδ, h1, fun x x' hxx' u => ⟨hset u x x' hxx', fun h h' => ?_⟩⟩
  have hl := (hlev (gammaFormExtension X.form (x, u)) u x x' hxx').mp ⟨h, rfl⟩
  have e := hl.2
  rw [gammaFormExtension, gammaFormExtension, dif_pos h', dif_pos h] at e
  exact e.symm

theorem congruent_append_left {n k : ℕ} {δ : Gamma M} {a a' : Fin n → VF M}
    (h : DiamondIntegral.Section6.Congruent (fun _ => δ) a a') (y : Fin k → VF M) :
    DiamondIntegral.Section6.Congruent (fun _ => δ) (Fin.append a y) (Fin.append a' y) := by
  intro i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simpa only [Fin.append_left] using h l
  · simpa only [Fin.append_right] using DiamondIntegral.Section6.Congruent.refl (fun _ => δ) y l

/-- **The fibres at congruent points are equal.** -/
theorem fibre_eq_of_congruent {n k : ℕ} (X : VFObject (M := M) (S.C.base : Set M) (n + k)) {δ : Gamma M}
    (hδ : ∀ (x x' : Fin (n + k) → VF M), DiamondIntegral.Section6.Congruent (fun _ => δ) x x' → ∀ u : Fin X.labels → RVInfinity M,
        ((x, u) ∈ X.carrier.carrier ↔ (x', u) ∈ X.carrier.carrier) ∧
        ∀ (h : (x, u) ∈ X.carrier.carrier) (h' : (x', u) ∈ X.carrier.carrier),
          gammaMapValue X.form ⟨(x, u), h⟩ = gammaMapValue X.form ⟨(x', u), h'⟩)
    (a a' : Fin n → VF M) (haa : DiamondIntegral.Section6.Congruent (fun _ => δ) a a') :
    Bounded.extObj (Bounded.subset_pairBase_left (S.C.base : Set M) a a') (Bounded.fibreObject X a) =
      Bounded.extObj (Bounded.subset_pairBase_right (S.C.base : Set M) a a') (Bounded.fibreObject X a') := by
  refine Bounded.obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
  · exact (hδ _ _ (congruent_append_left haa p.1) p.2).1
  · exact (hδ _ _ (congruent_append_left haa p.1) p.2).2 hA hB

theorem valueAt_agr_of_congruent {n k : ℕ} (X : VFObject (M := M) (S.C.base : Set M) (n + k)) {δ : Gamma M}
    (hδ : ∀ (x x' : Fin (n + k) → VF M), DiamondIntegral.Section6.Congruent (fun _ => δ) x x' → ∀ u : Fin X.labels → RVInfinity M,
        ((x, u) ∈ X.carrier.carrier ↔ (x', u) ∈ X.carrier.carrier) ∧
        ∀ (h : (x, u) ∈ X.carrier.carrier) (h' : (x', u) ∈ X.carrier.carrier),
          gammaMapValue X.form ⟨(x, u), h⟩ = gammaMapValue X.form ⟨(x', u), h'⟩)
    (a a' : Fin n → VF M) (haa : DiamondIntegral.Section6.Congruent (fun _ => δ) a a') :
    Agr S.hc (Bounded.valueAt S.hc G X a) (Bounded.valueAt S.hc G X a') := by
  show Bounded.toKRC S.hc G _ (Bounded.baseChange S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject X a))) =
    Bounded.toKRC S.hc G _ (Bounded.baseChange S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject X a')))
  rw [Bounded.baseChange_cls, Bounded.baseChange_cls]
  exact congrArg _ (congrArg _ (fibre_eq_of_congruent X hδ a a' haa))

/-- A common radius for a list of terms. -/
theorem exists_radius_list {n : ℕ} (L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n)) :
    ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧ 1 ≤ δ ∧
      ∀ X ∈ L, ∀ a a' : Fin n → VF M, DiamondIntegral.Section6.Congruent (fun _ => δ) a a' →
        Agr S.hc (Bounded.valueAt S.hc G X.2 a) (Bounded.valueAt S.hc G X.2 a') := by
  induction L with
  | nil => exact ⟨1, Bounded.gammaNamed_one S.hc _, le_rfl, fun X hX => absurd hX (List.not_mem_nil)⟩
  | cons X L ih =>
    obtain ⟨δ, hδn, hδ1, hδ⟩ := ih
    obtain ⟨ε, hεn, hε1, hε⟩ := obj_uniform_radius X.2
    refine ⟨max δ ε, gamma_max_named δ ε hδn hεn, hδ1.trans (le_max_left _ _), fun Y hY a a' haa => ?_⟩
    rcases List.mem_cons.mp hY with rfl | hY
    · exact valueAt_agr_of_congruent Y.2 hε a a' (haa.of_larger_radius (fun _ => le_max_right _ _))
    · exact hδ Y hY a a' (haa.of_larger_radius (fun _ => le_max_left _ _))

theorem agr_sum_of_list {n : ℕ} (L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n)) (a a' : Fin n → VF M)
    (h : ∀ X ∈ L, Agr S.hc (Bounded.valueAt S.hc G X.2 a) (Bounded.valueAt S.hc G X.2 a')) :
    Agr S.hc (L.map fun X => Bounded.valueAt S.hc G X.2 a).sum (L.map fun X => Bounded.valueAt S.hc G X.2 a').sum := by
  induction L with
  | nil => exact Agr.zero
  | cons X L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact (h X List.mem_cons_self).add (ih (fun Y hY => h Y (List.mem_cons_of_mem _ hY)))

/-- **Every function is locally constant at a uniform radius named over the base.** -/
theorem exists_uniform_radius {n : ℕ} (f : S.Fun n) :
    ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧ 1 ≤ δ ∧
      ∀ a a' : Fin n → VF M, DiamondIntegral.Section6.Congruent (fun _ => δ) a a' →
        Agr S.hc (Setting.Fun.value S f a) (Setting.Fun.value S f a') := by
  induction f using Quotient.inductionOn with | _ R => ?_
  obtain ⟨δ, hδn, hδ1, hδ⟩ := exists_radius_list (S := S) (R.pos ++ R.neg)
  refine ⟨δ, hδn, hδ1, fun a a' haa => ?_⟩
  show Agr S.hc ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 a).sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 a).sum)
    ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 a').sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 a').sum)
  exact (agr_sum_of_list _ a a' (fun X hX => hδ X (List.mem_append_left _ hX) a a' haa)).sub
    (agr_sum_of_list _ a a' (fun X hX => hδ X (List.mem_append_right _ hX) a a' haa))

end Radius

end FourierSection3.Bdd
