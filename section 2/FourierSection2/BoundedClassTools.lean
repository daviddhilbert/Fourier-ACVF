import FourierSection2.BoundedRing
import «section 7».Lemma714Final
import «section 7».RestrictContractions
import «section 7».StageBaseChange

/-!
# Classes of head-start contractions and base extension

* `clsExt_clsExt`: base extension of classes of `μ_Γ RV^db` is functorial.
* `nmcCls F π`: the head-start class of a normalized measured contraction `F`, in
  `K₊ μ_Γ RV^db[n + 1 + k]`.
* `nmcCls_extend`: the head-start class of the base change of `F` to a larger substructure is
  the base extension of the head-start class of `F`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.RestrictContractions
open DiamondIntegral.Section7.StageBaseChange

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- Base extension of classes is functorial. -/
theorem clsExt_clsExt {B C D : GammaParameters.Base (M := M)} (h₁ : Transfer B C) (h₂ : Transfer C D)
    (h₃ : Transfer B D) {k : ℕ} (x : Cls B k) : clsExt h₂ (clsExt h₁ x) = clsExt h₃ x := by
  induction x using Quotient.inductionOn with
  | _ a => rfl

variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

section NMC

variable {T : LRV.Substructure M} (hsmall : Cardinal.mk (T : Set M) < κ)
variable (hΓ : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M))
variable {n r k : ℕ} {A : DefSet (rawMixedSpace (M := M) (n + 1) r) (T : Set M)}
variable {ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M))} {e : Equiv.Perm (Fin (n + 1))}

/-- The head-start class of a normalized measured contraction. -/
def nmcCls (F : NormalizedMeasuredContraction (G := G) A ω e) (π : Fin k → Fin r)
    (hFin : ∀ (a : Fin (n + 1) → VF M) (t : Fin k → RVInfinity M),
      {u : Fin r → RVInfinity M | (a, u) ∈ A.carrier ∧ u ∘ π = t}.Finite) : Cls (BT T) (n + 1 + k) :=
  BoundedClasses.cls (objOf hc T (F.headStartMeasuredObject h00 hc lin hκ hs hv hsmall hΓ k π hFin)
    (F.headStartObject_doublyBounded k π))

variable {T' : LRV.Substructure M} (hTT' : (T : Set M) ⊆ (T' : Set M))
variable (hsmall' : Cardinal.mk (T' : Set M) < κ)
variable (hΓ' : NontrivialDefinableGamma (⟨(T' : Set M), ∅⟩ : ParameterBase M))

/-- **The head-start class commutes with base change.** -/
theorem nmcCls_extend (F : NormalizedMeasuredContraction (G := G) A ω e) (π : Fin k → Fin r)
    (hFin : ∀ (a : Fin (n + 1) → VF M) (t : Fin k → RVInfinity M),
      {u : Fin r → RVInfinity M | (a, u) ∈ A.carrier ∧ u ∘ π = t}.Finite) :
    nmcCls hc h00 hκ hs hv hsmall' hΓ' (extendContraction hTT' h00 hc lin hκ hs hv hsmall' hΓ' F) π hFin =
      clsExt (Transfer.ofSubset (B := BT T) (C := BT T') hTT' (fun _ h => h))
        (nmcCls hc h00 hκ hs hv hsmall hΓ F π hFin) := by
  rw [nmcCls, nmcCls, clsExt_cls]
  apply cls_eq_of_iso
  set F' := extendContraction hTT' h00 hc lin hκ hs hv hsmall' hΓ' F with hF'
  set O' := F'.headStartMeasuredObject h00 hc lin hκ hs hv hsmall' hΓ' k π hFin with hO'
  set O := F.headStartMeasuredObject h00 hc lin hκ hs hv hsmall hΓ k π hFin with hO
  have hdom : ∀ u : Fin F.preparedContraction.data.arity → RVInfinity M,
      u ∈ (F'.headStartObject k π).domain.carrier ↔ u ∈ (F.headStartObject k π).domain.carrier := by
    intro u
    rw [mem_headStart_domain, mem_headStart_domain]
    rfl
  have hD : rawDom O' = rawDom O := by
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, (hdom t).mp ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, (hdom t).mpr ht, rfl⟩
  refine isoOfMap _ _ (fun u => u)
    (DiamondIntegral.Section4.RVCoordinateMaps.coordinate_graph_definable _ _ (chartOf hc O').domain_definable
      (id : Fin F.preparedContraction.data.arity → Fin F.preparedContraction.data.arity)) ?_ ?_
  · change Set.BijOn (fun u => u) (rawDom O') (rawDom O)
    rw [hD]
    exact Set.bijOn_id _
  · intro w hw
    change w ∈ rawDom O' at hw
    obtain ⟨t, ht, rfl⟩ := hw
    let t' : O'.object.domain := ⟨t, ht⟩
    let t'' : O.object.domain := ⟨t, (hdom t).mp ht⟩
    change rawVol O' (rvValues t'.val) * ∏ i, GammaParameters.codeValue (rawCoord O' (rvValues t'.val) i) =
      rawVol O (rvValues t''.val) * ∏ i, GammaParameters.codeValue (rawCoord O (rvValues t''.val) i)
    rw [rawVol_of O' t', rawVol_of O t'', rawCoord_of O' t', rawCoord_of O t'']
    have hval : O'.object.value t' = O.object.value t'' := by
      have e1 : O'.object.value t' = _ := headStart_value F' k π t'
      have e2 : O.object.value t'' = _ := headStart_value F k π t''
      have h1 := extendContraction_volumeIndex hTT' h00 hc lin hκ hs hv hsmall' hΓ' F
      have h2 := extendContraction_oldIndex hTT' h00 hc lin hκ hs hv hsmall' hΓ' F
      rw [e1, e2]
      funext i
      show t _ = t _
      rw [h1, h2]
    have hform : gammaMapValue O'.form t' = gammaMapValue O.form t'' := by
      have hz' : (Fin.elim0, t) ∈ F'.preparedContraction.data.rvTarget.carrier :=
        (mem_headStart_domain F' k π t).mp ht
      have hz : (Fin.elim0, t) ∈ F.preparedContraction.data.rvTarget.carrier :=
        (mem_headStart_domain F k π t).mp ((hdom t).mp ht)
      have e1 := headStart_form h00 hc lin hκ hs hv hsmall' hΓ' F' k π hFin t' ⟨_, hz'⟩ rfl
      have e2 := headStart_form h00 hc lin hκ hs hv hsmall hΓ F k π hFin t'' ⟨_, hz⟩ rfl
      exact e1.trans e2.symm
    rw [hval, hform]

end NMC

end FourierSection2.Bounded
