import FourierSection2.BoundedSL2Restrict
import FourierSection2.BoundedSettingBC

/-!
# Functions are locally constant at a uniform radius

* `Bounded.obj_uniform_radius`: every object of `μ_Γ VF^⋄` is invariant, as a set and with its form, at one radius
  `δ` named over the base (from `properInvariant_uniform_named_radius` and `gammaFunction_uniform_named_radius` of
  Forey and Yin's Section 6).
* **`Setting.Fun.exists_uniform_radius`**: for every function `f` on `VFⁿ` there is `ρ ∈ Γ(S)` such that the values
  of `f` at `a` and `a'` agree, over every common base, whenever `v(aᵢ - a'ᵢ) > ρ` for all `i`.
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

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {N : ℕ}
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include h00 hc hκ hs hv hsmall hΓ in
/-- **Every object is invariant at a uniform named radius**, as a set and with its form. -/
theorem obj_uniform_radius (X : VFObject (M := M) S N) :
    ∃ δ : Gamma M, GammaNamed S δ ∧
      (∀ (t : Fin X.labels → RVInfinity M) (x y : Fin N → VF M), Congruent (fun _ => δ) x y →
        ((x, t) ∈ X.carrier.carrier ↔ (y, t) ∈ X.carrier.carrier)) ∧
      ∀ (t : Fin X.labels → RVInfinity M) (x y : Fin N → VF M) (hx : (x, t) ∈ X.carrier.carrier)
        (hy : (y, t) ∈ X.carrier.carrier), Congruent (fun _ => δ) x y →
          gammaMapValue X.form ⟨(x, t), hx⟩ = gammaMapValue X.form ⟨(y, t), hy⟩ := by
  have hlev : ∀ u γ, IsOpen {a : Fin N → VF M | (a, u) ∈ X.carrier.carrier ∧
      gammaFormExtension X.form (a, u) = γ} := by
    intro u γ
    obtain ⟨α, -, hα⟩ := X.proper.radii u
    obtain ⟨β, -, hβ⟩ := X.formCovariant u
    have key : ∀ x y : Fin N → VF M, Congruent (fun i => max (α i) (β i)) x y →
        ((x, u) ∈ X.carrier.carrier ∧ gammaFormExtension X.form (x, u) = γ) →
        ((y, u) ∈ X.carrier.carrier ∧ gammaFormExtension X.form (y, u) = γ) := by
      rintro x y hxy ⟨hx, hγ⟩
      have hxyα : Congruent α x y := fun i => lt_of_le_of_lt (le_max_left _ _) (hxy i)
      have hxyβ : Congruent β x y := fun i => lt_of_le_of_lt (le_max_right _ _) (hxy i)
      have hy : (y, u) ∈ X.carrier.carrier := (hα x y hxyα).mp hx
      have ex := gammaFormExtension_at X.form ⟨(x, u), hx⟩
      have ey := gammaFormExtension_at X.form ⟨(y, u), hy⟩
      exact ⟨hy, ey.trans ((hβ x y hx hy hxyβ).symm.trans (ex.symm.trans hγ))⟩
    have hinv : AlphaInvariant (fun i => max (α i) (β i)) {a : Fin N → VF M | (a, u) ∈ X.carrier.carrier ∧
        gammaFormExtension X.form (a, u) = γ} := fun x y hxy => ⟨key x y hxy, key y x hxy.symm⟩
    exact hinv.isOpen hv
  obtain ⟨δ₁, hδ₁, -, hInv⟩ := properInvariant_uniform_named_radius h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ X.proper
  obtain ⟨δ₂, hδ₂, -, hConst⟩ := gammaFunction_uniform_named_radius h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ X.proper
    (gammaFormExtension X.form) (gammaFormExtension_graph_definable X.form) hlev
  refine ⟨max δ₁ δ₂, gamma_max_named δ₁ δ₂ hδ₁ hδ₂, fun t x y hxy => ?_, fun t x y hx hy hxy => ?_⟩
  · exact hInv t x y (fun i => lt_of_le_of_lt (le_max_left δ₁ δ₂) (hxy i))
  · have h := hConst t x hx y hy (fun i => lt_of_le_of_lt (le_max_right δ₁ δ₂) (hxy i))
    have ex := gammaFormExtension_at X.form ⟨(x, t), hx⟩
    have ey := gammaFormExtension_at X.form ⟨(y, t), hy⟩
    exact ex.symm.trans (h.trans ey)

/-- Points with close heads and the same tail are congruent. -/
theorem congruent_append_head {n k : ℕ} (δ : Gamma M) (a a' : Fin n → VF M) (z : Fin k → VF M)
    (h : ∀ i, δ.val < vfValue (a i - a' i)) :
    Congruent (fun _ => δ) (Fin.append a z) (Fin.append a' z) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · show δ.val < vfValue (Fin.append a z (Fin.castAdd k j) - Fin.append a' z (Fin.castAdd k j))
    rw [Fin.append_left, Fin.append_left]
    exact h j
  · show δ.val < vfValue (Fin.append a z (Fin.natAdd n j) - Fin.append a' z (Fin.natAdd n j))
    rw [Fin.append_right, Fin.append_right, sub_self, (vfValue_eq_infinity_iff (0 : VF M)).mpr rfl]
    exact lt_of_le_of_ne (Values.le_infinity _) δ.property

variable (G)

/-- The values of a term at two points that are close at an invariance radius agree over every common base. -/
theorem valueAt_congr {n k : ℕ} (X : VFObject (M := M) S (n + k)) (δ : Gamma M)
    (hset : ∀ (t : Fin X.labels → RVInfinity M) (x y : Fin (n + k) → VF M), Congruent (fun _ => δ) x y →
      ((x, t) ∈ X.carrier.carrier ↔ (y, t) ∈ X.carrier.carrier))
    (hform : ∀ (t : Fin X.labels → RVInfinity M) (x y : Fin (n + k) → VF M) (hx : (x, t) ∈ X.carrier.carrier)
      (hy : (y, t) ∈ X.carrier.carrier), Congruent (fun _ => δ) x y →
        gammaMapValue X.form ⟨(x, t), hx⟩ = gammaMapValue X.form ⟨(y, t), hy⟩)
    (a a' : Fin n → VF M) (haa' : ∀ i, δ.val < vfValue (a i - a' i)) (B : Set M)
    (h : adjoinPt S a ⊆ B) (h' : adjoinPt S a' ⊆ B) :
    baseChangeKRC hc G h (valueAt hc G X a) = baseChangeKRC hc G h' (valueAt hc G X a') := by
  show toKRC hc G _ (baseChange hc G h (cls hc (fibreObject X a))) =
    toKRC hc G _ (baseChange hc G h' (cls hc (fibreObject X a')))
  rw [baseChange_cls, baseChange_cls]
  have e : extObj h (fibreObject X a) = extObj h' (fibreObject X a') := by
    refine obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
    · show (Fin.append a p.1, p.2) ∈ X.carrier.carrier ↔ (Fin.append a' p.1, p.2) ∈ X.carrier.carrier
      exact hset p.2 _ _ (congruent_append_head δ a a' p.1 haa')
    · exact hform p.2 _ _ hA hB (congruent_append_head δ a a' p.1 haa')
  rw [e]

end FourierSection2.Bounded

namespace FourierSection2.Setting

open Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M} {n : ℕ}

/-- A list of terms has a common invariance radius, named over the base. -/
theorem exists_list_radius (L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n)) :
    ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧
      ∀ X ∈ L, ∀ (a a' : Fin n → VF M), (∀ i, δ.val < vfValue (a i - a' i)) →
        ∀ (B : Set M) (h : Bounded.adjoinPt (S.C.base : Set M) a ⊆ B)
          (h' : Bounded.adjoinPt (S.C.base : Set M) a' ⊆ B),
          Bounded.baseChangeKRC S.hc (ModelValueGroup M) h (Bounded.valueAt S.hc (ModelValueGroup M) X.2 a) =
            Bounded.baseChangeKRC S.hc (ModelValueGroup M) h' (Bounded.valueAt S.hc (ModelValueGroup M) X.2 a') := by
  induction L with
  | nil => exact ⟨1, Bounded.gammaNamed_one S.hc _, fun X hX => by simp at hX⟩
  | cons X L ih =>
    obtain ⟨δ, hδ, hL⟩ := ih
    obtain ⟨δ', hδ', hset, hform⟩ := Bounded.obj_uniform_radius (G := ModelValueGroup M) S.C.model00 S.hc
      S.C.uncountable S.C.saturated modelValued_compatible S.C.small S.nontrivialGamma X.2
    refine ⟨max δ δ', DiamondIntegral.Section6.gamma_max_named δ δ' hδ hδ', fun Y hY a a' haa' B h h' => ?_⟩
    rcases List.mem_cons.mp hY with rfl | hY
    · exact Bounded.valueAt_congr (ModelValueGroup M) S.hc Y.2 δ' hset hform a a'
        (fun i => lt_of_le_of_lt (show δ'.val ≤ (max δ δ').val from le_max_right δ δ') (haa' i)) B h h'
    · exact hL Y hY a a' (fun i => lt_of_le_of_lt (show δ.val ≤ (max δ δ').val from le_max_left δ δ') (haa' i))
        B h h'

/-- **Every function is locally constant at a uniform radius `ρ ∈ Γ(S)`**: the values at `a` and `a'` agree over
every common base when `v(aᵢ - a'ᵢ) > ρ` for all `i`. -/
theorem Fun.exists_uniform_radius (f : S.Fun n) :
    ∃ ρ : S.Gam, ∀ (a a' : Fin n → VF M), (∀ i, (ρ : Gamma M).val < vfValue (a i - a' i)) →
      ∀ (B : Set M) (h : Bounded.adjoinPt (S.C.base : Set M) a ⊆ B)
        (h' : Bounded.adjoinPt (S.C.base : Set M) a' ⊆ B),
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) h (Fun.value S f a) =
          Bounded.baseChangeKRC S.hc (ModelValueGroup M) h' (Fun.value S f a') := by
  induction f using Quotient.inductionOn with | _ R => ?_
  obtain ⟨δ, hδ, hL⟩ := S.exists_list_radius (R.pos ++ R.neg)
  refine ⟨⟨δ, S.gam_of_named hδ⟩, fun a a' haa' B h h' => ?_⟩
  have e : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n), (∀ X ∈ L, X ∈ R.pos ++ R.neg) →
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) h
          (L.map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 a).sum =
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) h'
          (L.map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 a').sum := by
    intro L hsub
    rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X hX => hL X (hsub X hX) a a' haa' B h h'))
  show Bounded.baseChangeKRC S.hc (ModelValueGroup M) h
      ((R.pos.map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 a).sum -
        (R.neg.map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 a).sum) =
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) h'
      ((R.pos.map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 a').sum -
        (R.neg.map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 a').sum)
  rw [map_sub, map_sub, e R.pos (fun X hX => List.mem_append_left _ hX),
    e R.neg (fun X hX => List.mem_append_right _ hX)]

end FourierSection2.Setting
