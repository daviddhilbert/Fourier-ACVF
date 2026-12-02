import FourierSection2.BoundedSL2Psi

/-!
# Pulling back an object along a continuous definable map

A **pull map** (`PullMap S N N'`) is a map `θ : VFᴺ → VFᴺ'` with a definable code. For an object `W` of
`μ_Γ VF^⋄[N']` such that the points `(w, t)` with `(θ w, t) ∈ W` have bounded `VF`-coordinates and lie over a
clopen set `V` on which `θ` is continuous, **`PullMap.pullObj`** is the object with these points and the
form `ω_W(θ w, t)` (no Jacobian: this is a pull-back of functions, not a change of variables). It is proper
invariant by the clopen criterion (Lemma 6.5 of Forey and Yin) and its form is covariant because `θ` is
continuous. Used for the integrand `(a, x) ↦ f(x) g(a x⁻¹)` of the convolution on `SL₂`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

/-- **A map of `VF`-tuples with a definable code.** -/
structure PullMap (S : Set M) (N N' : ℕ) where
  θ : (Fin N → VF M) → (Fin N' → VF M)
  codes : (Fin N → M) → (Fin N' → M)
  codes_def : S.DefinableMap LRV codes
  codes_eq : ∀ w : Fin N → VF M, codes (vfValues w) = vfValues (θ w)

namespace PullMap

variable {S : Set M} {N N' : ℕ} (Θ : PullMap (M := M) S N N')

/-- The codes of `(w, t) ↦ (θ w, t)`. -/
def mixedCodes {r : ℕ} (z : Fin N ⊕ Fin r → M) : Fin N' ⊕ Fin r → M :=
  Sum.elim (Θ.codes (z ∘ Sum.inl)) (z ∘ Sum.inr)

theorem mixedCodes_def {r : ℕ} : S.DefinableMap LRV (Θ.mixedCodes (r := r)) := by
  rintro (i | i)
  · exact (Θ.codes_def i).comp (fun _ => Set.DefinableFun.proj LRV)
  · exact Set.DefinableFun.proj LRV

omit [M ⊨ Axioms.ACVF] in
theorem mixedCodes_mixedValues {r : ℕ} (p : Mixed M N r) :
    Θ.mixedCodes (mixedValues p) = mixedValues ((Θ.θ p.1, p.2) : Mixed M N' r) := by
  funext l
  rcases l with l | l
  · show Θ.codes (vfValues p.1) l = vfValues (Θ.θ p.1) l
    rw [Θ.codes_eq]
  · rfl

/-- The definable map `(w, t) ↦ (θ w, t)`. -/
def mapUniv (r : ℕ) : Map (DefSet.univ (rawMixedSpace (M := M) N r) S) (DefSet.univ (rawMixedSpace (M := M) N' r) S) :=
  Map.ofCodes _ (fun p : Mixed M N r => ((Θ.θ p.1, p.2) : Mixed M N' r))
    Θ.mixedCodes Θ.mixedCodes_def
    (fun z => by
      have h := Θ.mixedCodes_mixedValues ((rawMixedSpace (M := M) N r).decode z)
      rw [mixedValues_decode] at h
      rw [h]
      exact mixedValues_mem_domain _)
    (fun z => by
      apply mixedValues_injective
      rw [mixedValues_decode]
      have h := Θ.mixedCodes_mixedValues ((rawMixedSpace (M := M) N r).decode z)
      rw [mixedValues_decode] at h
      exact h)

/-- **The pulled-back set** `{(w, t) | (θ w, t) ∈ W}`. -/
def pullSet {r : ℕ} (W : DefSet (rawMixedSpace (M := M) N' r) S) : DefSet (rawMixedSpace (M := M) N r) S where
  carrier := {p | ((Θ.θ p.1, p.2) : Mixed M N' r) ∈ W.carrier}
  definable := by
    have h := (Θ.mapUniv r).definable_preimage W.definable
    convert h using 1
    ext p
    constructor
    · intro hp
      exact ⟨⟨p, Set.mem_univ _⟩, rfl, hp⟩
    · rintro ⟨q, rfl, hq⟩
      exact hq

/-- The map `pullSet W → W`. -/
def pullLift {r : ℕ} (W : DefSet (rawMixedSpace (M := M) N' r) S) : Map (Θ.pullSet W) W :=
  ((Θ.mapUniv r).comp (Map.inclusion (fun _ _ => Set.mem_univ _))).corestrict (fun q => q.property)

theorem pullLift_val {r : ℕ} (W : DefSet (rawMixedSpace (M := M) N' r) S) (p : Θ.pullSet W) :
    (Θ.pullLift W p).val = (Θ.θ p.val.1, p.val.2) := rfl

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- The data making the pull-back an object. -/
structure Good (W : VFObject (M := M) S N') : Prop where
  domain : ∃ V : Set (Fin N → VF M), IsClopen V ∧ ContinuousOn Θ.θ V ∧
    ∀ w t, (Θ.θ w, t) ∈ W.carrier.carrier → w ∈ V
  bounded : VFBounded (Θ.pullSet W.carrier).carrier

theorem vfValue_sub_symm (a b : VF M) : vfValue (a - b) = vfValue (b - a) :=
  SpecialTransformations.Section9.vfValue_sub_comm a b

include h00 hc hκ hs hv in
theorem pull_proper (W : VFObject (M := M) S N') (hW : Θ.Good (G := G) W) :
    ProperInvariant S (Θ.pullSet W.carrier).carrier := by
  obtain ⟨V, hV, hcont, hsub⟩ := hW.domain
  obtain ⟨δ, hδ⟩ := W.proper.rvBounded
  refine (lemma_6_5 h00 hc hκ hs hv _ (Θ.pullSet W.carrier).definable hW.bounded
    ⟨δ, fun q hq i => hδ _ hq i⟩).mpr (fun t => ?_)
  have he : vfFibre (Θ.pullSet W.carrier).carrier t = V ∩ Θ.θ ⁻¹' vfFibre W.carrier.carrier t := by
    ext w
    exact ⟨fun h => ⟨hsub w t h, h⟩, fun h => h.2⟩
  rw [he]
  have hWc := W.proper.clopen_fibres hv t
  exact ⟨hcont.preimage_isClosed_of_isClosed hV.isClosed hWc.isClosed,
    hcont.isOpen_inter_preimage hV.isOpen hWc.isOpen⟩

include hv in
theorem pull_locallyConstant (W : VFObject (M := M) S N') (hW : Θ.Good (G := G) W)
    (t : Fin W.labels → RVInfinity M) (w : Fin N → VF M) (hw : (w, t) ∈ (Θ.pullSet W.carrier).carrier) :
    ∃ ρ : Gamma M, ∀ (w' : Fin N → VF M) (hw' : (w', t) ∈ (Θ.pullSet W.carrier).carrier),
      Congruent (fun _ => ρ) w w' →
        gammaMapValue (W.form.comp (Θ.pullLift W.carrier)) ⟨(w, t), hw⟩ =
          gammaMapValue (W.form.comp (Θ.pullLift W.carrier)) ⟨(w', t), hw'⟩ := by
  obtain ⟨V, hV, hcont, hsub⟩ := hW.domain
  obtain ⟨ρ, hρ⟩ := DiamondIntegral.Section6.DiamondTransport.locallyConstant
    (DiamondIntegral.Section6.DiamondTransport.ofObject W) ⟨(Θ.θ w, t), hw⟩
  have hca : ContinuousAt Θ.θ w := hcont.continuousAt (hV.isOpen.mem_nhds (hsub w t hw))
  obtain ⟨δ, hδ⟩ := exists_vfBall_subset_nhds hv w (hca.preimage_mem_nhds (vfBall_mem_nhds hv (Θ.θ w) ρ))
  refine ⟨δ, fun w' hw' hww' => ?_⟩
  have hb : w' ∈ vfBall w δ := fun i => by
    rw [show Values.vfValueHom (w' i - w i) = vfValue (w i - w' i) from vfValue_sub_symm _ _]
    exact hww' i
  have hθ := hδ hb
  have hc' : Congruent (fun _ => ρ) (Θ.θ w) (Θ.θ w') := fun i => by
    have := hθ i
    rw [show Values.vfValueHom (Θ.θ w' i - Θ.θ w i) = vfValue (Θ.θ w i - Θ.θ w' i) from vfValue_sub_symm _ _]
      at this
    exact this
  exact (hρ ⟨(Θ.θ w', t), hw'⟩ rfl hc').symm

/-- **The pull-back of an object along a continuous definable map.** -/
def pullObj (W : VFObject (M := M) S N') (hW : Θ.Good (G := G) W) : VFObject (M := M) S N where
  labels := W.labels
  carrier := Θ.pullSet W.carrier
  form := W.form.comp (Θ.pullLift W.carrier)
  proper := Θ.pull_proper h00 hc hκ hs hv W hW
  formCovariant := DiamondIntegral.Section6.TransportedForms.covariant_of_locallyConstant (G := G) h00 hc hκ hs hv
    (Θ.pullSet W.carrier) (Θ.pull_proper h00 hc hκ hs hv W hW) _
    (fun t w hw => Θ.pull_locallyConstant hv W hW t w hw)
  finiteRV w := W.finiteRV (Θ.θ w)

theorem mem_pullObj (W : VFObject (M := M) S N') (hW : Θ.Good (G := G) W) (p : Mixed M N W.labels) :
    p ∈ (Θ.pullObj h00 hc hκ hs hv W hW).carrier.carrier ↔ ((Θ.θ p.1, p.2) : Mixed M N' W.labels) ∈ W.carrier.carrier :=
  Iff.rfl

theorem pullObj_form (W : VFObject (M := M) S N') (hW : Θ.Good (G := G) W) (p : Mixed M N W.labels)
    (hp : p ∈ (Θ.pullObj h00 hc hκ hs hv W hW).carrier.carrier) :
    gammaMapValue (Θ.pullObj h00 hc hκ hs hv W hW).form ⟨p, hp⟩ =
      gammaMapValue W.form ⟨((Θ.θ p.1, p.2) : Mixed M N' W.labels), hp⟩ := rfl

end PullMap

end FourierSection2.Bounded
