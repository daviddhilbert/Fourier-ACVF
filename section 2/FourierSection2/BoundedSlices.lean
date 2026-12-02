import FourierSection2.BoundedFunctions
import «section 6».GammaFormMaps

/-!
# Slices at the first `VF`-coordinate

For a definable `X ⊆ VF^{j+1} × RVʳ` over `S` and a point `a` of `VF` named in `S' ⊇ S`:

* `sliceFirst X a : DefSet (rawMixedSpace j r) S'`, the set `{(y, u) | ((a, y), u) ∈ X}`;
* `sliceFirstForm`, the restricted form, with `sliceFirstForm_val`;
* `sliceFirst_proper`: slices of proper invariant sets are proper invariant;
* `sliceFirst_levels`: the level sets of the restricted form are open if those of the form are.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S S' : Set M} {j r : ℕ}

/-- `(a, y)`. -/
def consPt (a : VF M) (y : Fin j → VF M) : Fin (j + 1) → VF M := Fin.cons (α := fun _ => VF M) a y

@[simp] theorem consPt_zero (a : VF M) (y : Fin j → VF M) : consPt a y 0 = a := rfl

@[simp] theorem consPt_succ (a : VF M) (y : Fin j → VF M) (i : Fin j) : consPt a y i.succ = y i := rfl

/-- The real codes of `(y, t) ↦ ((a, y), t)`. -/
def consCodes (a : VF M) (z : Fin j ⊕ Fin r → M) : Fin (j + 1) ⊕ Fin r → M :=
  Sum.elim (Fin.cons (α := fun _ => M) a.val (fun i => z (.inl i))) (fun i => z (.inr i))

omit [M ⊨ Axioms.ACVF] in
theorem consCodes_definable (a : VF M) (ha : a.val ∈ S') :
    S'.DefinableMap LRV (consCodes (j := j) (r := r) a) := by
  rintro (i | i)
  · refine Fin.cases ?_ (fun i' => ?_) i
    · exact LRV.definableFun_const _ ha
    · exact Set.DefinableFun.proj LRV
  · exact Set.DefinableFun.proj LRV

omit [M ⊨ Axioms.ACVF] in
theorem consCodes_mixedValues (a : VF M) (p : Mixed M j r) :
    consCodes a (mixedValues p) = mixedValues ((consPt a p.1, p.2) : Mixed M (j + 1) r) := by
  funext i
  rcases i with i | i
  · refine Fin.cases ?_ (fun i' => ?_) i
    · rfl
    · rfl
  · rfl

omit [M ⊨ Axioms.ACVF] in
theorem consCodes_decode (a : VF M) (c : (rawMixedSpace (M := M) j r).domain) :
    consCodes a c.val = mixedValues
      ((consPt a ((rawMixedSpace (M := M) j r).decode c).1,
        ((rawMixedSpace (M := M) j r).decode c).2) : Mixed M (j + 1) r) := by
  rw [← consCodes_mixedValues, mixedValues_decode]

/-- The definable map `(y, t) ↦ ((a, y), t)` over `S'`. -/
def consMap (a : VF M) (ha : a.val ∈ S') :
    Map (DefSet.univ (rawMixedSpace (M := M) j r) S') (DefSet.univ (rawMixedSpace (M := M) (j + 1) r) S') :=
  Map.ofCodes _ (fun p : Mixed M j r => ((consPt a p.1, p.2) : Mixed M (j + 1) r))
    (consCodes a) (consCodes_definable a ha)
    (fun c => (consCodes_decode a c) ▸ mixedValues_mem_domain _)
    (fun c => mixedValues_injective ((mixedValues_decode _).trans (consCodes_decode a c)))

/-- **The slice at the first coordinate**: `{(y, t) | ((a, y), t) ∈ X}`, over `S'`. -/
def sliceFirst (X : DefSet (rawMixedSpace (M := M) (j + 1) r) S) (a : VF M) (hS : S ⊆ S') (ha : a.val ∈ S') :
    DefSet (rawMixedSpace (M := M) j r) S' where
  carrier := {p | ((consPt a p.1, p.2) : Mixed M (j + 1) r) ∈ X.carrier}
  definable := by
    have h := (consMap (j := j) (r := r) a ha).definable_preimage (X.definable.mono _ hS)
    convert h using 1
    ext p
    constructor
    · intro hp
      exact ⟨⟨p, Set.mem_univ _⟩, rfl, hp⟩
    · rintro ⟨q, rfl, hq⟩
      exact hq

theorem mem_sliceFirst (X : DefSet (rawMixedSpace (M := M) (j + 1) r) S) (a : VF M) (hS : S ⊆ S')
    (ha : a.val ∈ S') (p : Mixed M j r) :
    p ∈ (sliceFirst X a hS ha).carrier ↔ ((consPt a p.1, p.2) : Mixed M (j + 1) r) ∈ X.carrier := Iff.rfl

/-- The point of `X` over a point of the slice, as a definable map over `S'`. -/
def sliceFirstLift (X : DefSet (rawMixedSpace (M := M) (j + 1) r) S) (a : VF M) (hS : S ⊆ S') (ha : a.val ∈ S') :
    Map (sliceFirst X a hS ha) (extendDefSetBase hS X) :=
  ((consMap (j := j) (r := r) a ha).comp (Map.inclusion (fun _ _ => Set.mem_univ _))).corestrict
    (fun q => q.property)

/-- The form restricted to the slice. -/
def sliceFirstForm (X : DefSet (rawMixedSpace (M := M) (j + 1) r) S)
    (ω : Map X (DefSet.univ (rawGammaPresentation (M := M)) S)) (a : VF M) (hS : S ⊆ S') (ha : a.val ∈ S') :
    Map (sliceFirst X a hS ha) (DefSet.univ (rawGammaPresentation (M := M)) S') :=
  (extendMapBase hS ω).comp (sliceFirstLift X a hS ha)

theorem sliceFirstForm_val (X : DefSet (rawMixedSpace (M := M) (j + 1) r) S)
    (ω : Map X (DefSet.univ (rawGammaPresentation (M := M)) S)) (a : VF M) (hS : S ⊆ S') (ha : a.val ∈ S')
    (p : Mixed M j r) (hp : p ∈ (sliceFirst X a hS ha).carrier) :
    (sliceFirstForm X ω a hS ha ⟨p, hp⟩).val = (ω ⟨(consPt a p.1, p.2), hp⟩).val := rfl

theorem congruent_consPt {α : Fin (j + 1) → Gamma M} (a : VF M) {x y : Fin j → VF M}
    (h : Congruent (fun i => α i.succ) x y) : Congruent α (consPt a x) (consPt a y) := by
  intro i
  refine Fin.cases ?_ (fun i' => ?_) i
  · exact DiamondIntegral.Section6.Congruent.refl α (consPt a x) 0
  · exact h i'

theorem sliceFirst_proper {X : DefSet (rawMixedSpace (M := M) (j + 1) r) S}
    (hX : ProperInvariant S X.carrier) (a : VF M) (hS : S ⊆ S') (ha : a.val ∈ S') :
    ProperInvariant S' (sliceFirst X a hS ha).carrier := by
  obtain ⟨γ, hγ⟩ := hX.vfBounded
  obtain ⟨δ, hδ⟩ := hX.rvBounded
  refine ⟨(sliceFirst X a hS ha).definable, ⟨γ, fun p hp i => hγ _ hp i.succ⟩,
    ⟨δ, fun p hp i => hδ _ hp i⟩, fun t => ?_⟩
  obtain ⟨α, hα, hinv⟩ := hX.radii t
  refine ⟨fun i => α i.succ, fun i => (hα i.succ).mono (Set.union_subset_union_left _ hS), fun x y hxy => ?_⟩
  exact hinv _ _ (congruent_consPt a hxy)

variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

theorem continuous_consPt (a : VF M) : Continuous (consPt (j := j) a) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i' => ?_) i
  · exact continuous_const
  · exact continuous_apply i'

/-- The level sets of the restricted form are open. -/
theorem sliceFirst_levels {X : DefSet (rawMixedSpace (M := M) (j + 1) r) S}
    (ω : Map X (DefSet.univ (rawGammaPresentation (M := M)) S))
    (hL : ∀ (u : Fin r → RVInfinity M) (γ : Gamma M),
      IsOpen {x : Fin (j + 1) → VF M | (x, u) ∈ X.carrier ∧ gammaFormExtension ω (x, u) = γ})
    (a : VF M) (hS : S ⊆ S') (ha : a.val ∈ S') (u : Fin r → RVInfinity M) (γ : Gamma M) :
    IsOpen {y : Fin j → VF M | (y, u) ∈ (sliceFirst X a hS ha).carrier ∧
      gammaFormExtension (sliceFirstForm X ω a hS ha) (y, u) = γ} := by
  have h := (hL u γ).preimage (continuous_consPt (j := j) a)
  convert h using 1
  ext y
  constructor
  · rintro ⟨hy, hγ⟩
    refine ⟨hy, ?_⟩
    rw [← hγ, gammaFormExtension, gammaFormExtension, dif_pos hy, dif_pos (show (consPt a y, u) ∈ X.carrier from hy)]
    rfl
  · rintro ⟨hy, hγ⟩
    refine ⟨hy, ?_⟩
    rw [← hγ, gammaFormExtension, gammaFormExtension, dif_pos hy, dif_pos (show (y, u) ∈ (sliceFirst X a hS ha).carrier from hy)]
    rfl

end FourierSection2.Bounded
