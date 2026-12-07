import FourierSection5.QuestionCU1Step
import FourierSection5.QuestionCU1Object
import FourierSection5.QuestionCU1Dimension
import FourierSection5.QuestionCU1Measure
import FourierSection5.QuestionCU1GraphGeometry

/-!
# Specialization of measured steps

A measured step promotes to a definable graph and exceptional set. The
parameter locus checks the source and target, the graph geometry, the
fixed VF coordinates, and the Jacobian identity off the exceptional set.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

open U1Step U1GraphGeometry U1Measure

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {l k : ℕ}

omit [M ⊨ Axioms.ACVF] in
private theorem mixedValues_mem_preimage {A : Set M} {k r : ℕ}
    (D : DefSet (rawMixedSpace (M := M) k r) A) (p : Mixed M k r) :
    mixedValues p ∈ (rawMixedSpace k r).preimage D.carrier ↔ p ∈ D.carrier := by
  have h := (rawMixedSpace (M := M) k r).preimage_decode D.carrier
    ⟨mixedValues p, mixedValues_mem_domain p⟩
  simpa only [decode_mixedValues] using h

private theorem image_preimage_inter {α β : Type} (f : α → β) (A : Set β) (B : Set α) :
    f '' (f ⁻¹' A ∩ B) = A ∩ f '' B := by
  ext y
  exact ⟨fun ⟨x, hx, he⟩ => ⟨he ▸ hx.1, ⟨x, hx.2, he⟩⟩,
    fun ⟨hy, x, hx, he⟩ => ⟨x, ⟨show f x ∈ A from he.symm ▸ hy, hx⟩, he⟩⟩

/-- Every measured step specializes on a definable parameter locus
containing its original parameter. -/
theorem u1_stepPromotion (S : Setting M) : U1StepPromotion (l := l) (k := k) S := by
  intro a D E ha hb f hf
  let A := carrierFamily D.family.X.carrier
  let B := carrierFamily E.family.X.carrier
  let X := formFamily D.family.X
  let Y := formFamily E.family.X
  have hA b (h : b ∈ D.domain) :
      row A (vfValues b) = (rawMixedSpace k D.family.X.labels).preimage (D.family.obj ⟨b,h⟩).carrier.carrier :=
    carrierFamily_at D.family.X.carrier b
  have hB b (h : b ∈ E.domain) :
      row B (vfValues b) = (rawMixedSpace k E.family.X.labels).preimage (E.family.obj ⟨b,h⟩).carrier.carrier :=
    carrierFamily_at E.family.X.carrier b
  have hX b (h : b ∈ D.domain) :
      row X (vfValues b) = (rawMixedSpace k D.family.X.labels).relation rawGammaPresentation
        (D.family.obj ⟨b,h⟩).form.graph :=
    formFamily_fibre_ext0 S D.family.X b (D.family.ok ⟨b,h⟩)
  have hY b (h : b ∈ E.domain) :
      row Y (vfValues b) = (rawMixedSpace k E.family.X.labels).relation rawGammaPresentation
        (E.family.obj ⟨b,h⟩).form.graph :=
    formFamily_fibre_ext0 S E.family.X b (E.family.ok ⟨b,h⟩)
  obtain ⟨R, hR, hRa⟩ := exists_promoted_relation S a (rawMixedMapGraph f) f.graph_definable
  obtain ⟨bad, hSub, hSmall, hMeas⟩ := hf.measure
  obtain ⟨Bad, hBada⟩ := exists_promoted_mixedTemplate S a bad
  let BadAt := mixedTemplateAt S Bad
  have hBad (b : Fin l → VF M) :
      row Bad.typedGraph (vfValues b) =
        (rawMixedSpace k D.family.X.labels).preimage (BadAt b).carrier :=
    mixedTemplateAt_row S Bad b
  have hBadAt (b : Fin l → VF M) (p : Mixed M k D.family.X.labels) :
      p ∈ (BadAt b).carrier ↔ Sum.elim (vfValues b) (mixedValues p) ∈ Bad.typedGraph := by
    change _ ↔ mixedValues p ∈ row Bad.typedGraph (vfValues b)
    rw [hBad]
    exact (mixedValues_mem_preimage (BadAt b) p).symm
  let Small : Set (Fin l → VF M) := {b |
    vfDim (rawRVSpace (M := M) 1) (BadAt b) < k ∨ (BadAt b).carrier = ∅}
  have hSmallD : (S.C.base : Set M).Definable LRV (vfValues '' Small) :=
    fibre_small_raw_definable S Bad.typedGraph Bad.typedGraph_definable BadAt hBadAt
  let Unary : Set (Fin l → M) :=
    if k = 0 then Set.univ else ⋃ i : Fin k, unaryLocus R i
  have hUnaryD : (S.C.base : Set M).Definable LRV Unary := by
    by_cases hk : k = 0
    · simp only [Unary, ite_eq_left hk]
      exact Set.definable_univ
    · simp only [Unary, ite_eq_right hk]
      exact Set.definable_iUnion_of_finite (unaryLocus_definable hR)
  have hUnary (z : Fin l → M) : z ∈ Unary ↔ k = 0 ∨ ∃ i, z ∈ unaryLocus R i := by
    by_cases hk : k = 0 <;> simp [Unary, hk]
  let V := ((bijectionLocus R A B ∩ graphGeometryLocus R) ∩ Unary) ∩
    (rawRowSubsetParameterLocus Bad.typedGraph A ∩ measureLocus R X Y Bad.typedGraph)
  let U := vfValues ⁻¹' V ∩ Small
  have hV : (S.C.base : Set M).Definable LRV V :=
    (((bijectionLocus_definable hR (carrierFamily_definable D.family.X.carrier)
      (carrierFamily_definable E.family.X.carrier)).inter
        (graphGeometryLocus_definable hR)).inter hUnaryD).inter
      ((rawRowSubsetParameterLocus_definable _ _ Bad.typedGraph_definable
        (carrierFamily_definable D.family.X.carrier)).inter
          (measureLocus_definable S.hc hR (formFamily_definable D.family.X)
            (formFamily_definable E.family.X) Bad.typedGraph_definable))
  have hBadRowA : row Bad.typedGraph (vfValues a) =
      (rawMixedSpace k D.family.X.labels).preimage bad.carrier :=
    (hBad a).trans (congrArg
      (fun E => (rawMixedSpace k D.family.X.labels).preimage E.carrier) hBada)
  have hSa : vfValues a ∈ rawRowSubsetParameterLocus Bad.typedGraph A := by
    apply (rawRowSubsetParameterLocus_at _ _ _).mpr
    intro z hz
    change z ∈ row Bad.typedGraph (vfValues a) at hz
    change z ∈ row A (vfValues a)
    rw [hBadRowA] at hz
    rw [hA a ha]
    exact ⟨hz.1, hSub hz.2⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · change (S.C.base : Set M).Definable LRV (vfValues '' (vfValues ⁻¹' V ∩ Small))
    rw [image_preimage_inter]
    exact hV.inter hSmallD
  · have hBij := mem_bijectionLocus_of_map _ f hRa (hA a ha) (hB a hb) hf.homeo.bijective
    have hGeo := (graphGeometryLocus_at (ext0 S a) _ f hRa hf.homeo.bijective
      (D.family.obj ⟨a,ha⟩).proper (E.family.obj ⟨a,hb⟩).proper).mpr hf.homeo
    have hUn := (hUnary (vfValues a)).mpr
      (hf.unary.imp id (fun ⟨i, hi⟩ => ⟨i, (unaryLocus_at R _ f hRa i).mpr hi⟩))
    have hM := (measureLocus_at (D.family.obj ⟨a,ha⟩) (E.family.obj ⟨a,hb⟩)
      R X Y Bad.typedGraph _ f bad hRa (hX a ha) (hY a hb) hBadRowA).mpr hMeas
    have hVa : vfValues a ∈ V := ⟨⟨⟨hBij, hGeo⟩, hUn⟩, hSa, hM⟩
    refine ⟨hVa, ?_⟩
    change vfDim (rawRVSpace (M := M) 1) (BadAt a) < k ∨ (BadAt a).carrier = ∅
    rw [show BadAt a = bad from hBada]
    exact hSmall
  · intro b hU hd he
    let T := ext0 S b
    obtain ⟨⟨⟨hBij, hGeom⟩, hUn⟩, hSub, hMeasure⟩ := hU.1
    have hRb := (row_definable hR (vfValues b)).mono (adjoinPt_subset_ext0 S b)
    obtain ⟨g, hG, hRow⟩ := exists_map_of_bijectionLocus (vfValues b) hRb (hA b hd) (hB b he) hBij
    have hHome := (graphGeometryLocus_at T _ g hRow.symm hG
      (D.family.obj ⟨b,hd⟩).proper (E.family.obj ⟨b,he⟩).proper).mp hGeom
    have hUn' := (hUnary _).mp hUn
    have hStepUn : k = 0 ∨ ∃ i, VFUnaryRelativeAt g i :=
      hUn'.imp id (fun ⟨i, hi⟩ => ⟨i, (unaryLocus_at R _ g hRow.symm i).mp hi⟩)
    have hSub' : (BadAt b).carrier ⊆ (D.family.obj ⟨b,hd⟩).carrier.carrier := by
      intro p hp
      have hpRaw : mixedValues p ∈ row A (vfValues b) :=
        (rawRowSubsetParameterLocus_at _ _ _).mp hSub _ ((hBadAt b p).mp hp)
      rw [hA b hd] at hpRaw
      exact (mixedValues_mem_preimage (D.family.obj ⟨b,hd⟩).carrier p).mp hpRaw
    have hMeas' := (measureLocus_at (D.family.obj ⟨b,hd⟩) (E.family.obj ⟨b,he⟩)
      R X Y Bad.typedGraph _ g (BadAt b) hRow.symm (hX b hd) (hY b he) (hBad b)).mp hMeasure
    exact ⟨Morphism.ofStep g hHome hStepUn (BadAt b) hSub' hU.2 hMeas'⟩

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.u1_stepPromotion
