import FourierSection5.QuestionCU1LiftFamily
import FourierSection5.QuestionCU1StepProof

/-! Polynomial RV control of the isomorphism classes of bounded fibres. -/

set_option autoImplicit false
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Every bounded definable family has local chart presentations by isomorphisms. -/
theorem localChartPresentation_iso {S : Setting M} {l k : ℕ} {W : Set (Fin l → VF M)}
    (hW : (S.C.base : Set M).Definable LRV (vfValues '' W)) (F : ObjFam S W k) :
    LocalChartPresentation (fun _ X Y => Isomorphic (ModelValueGroup M) X Y) F := by
  have hObj : U1ObjectPromotion (l := l) (k := k) S := by
    intro a X
    obtain ⟨U, D, ha, hU, h⟩ := exists_proper_gobj_presentation S a X
    exact ⟨⟨U, hU, D⟩, ha, h⟩
  exact localChartPresentation_iso_of_promotion S hObj (u1_stepPromotion S)
    (u1ChartLiftFamilies_holds S) hW F

/-- Finitely many polynomial RV values control the isomorphism classes of the fibres
over their joint setting. -/
theorem lemmaU1_holds : LemmaU1 M := by
  intro S l k W hW F
  exact (localChartPresentation_iso hW F).rvControlled_iso hW

/-- Finitely many polynomial RV values control the classes of the fibres in the
coefficient ring over their joint setting. -/
theorem lemmaU1KR_holds : LemmaU1KR M :=
  lemmaU1KR_of_iso lemmaU1_holds

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.localChartPresentation_iso
#print axioms FourierSection5.Bdd.lemmaU1_holds
#print axioms FourierSection5.Bdd.lemmaU1KR_holds
