import FourierSection5.QuestionCSeparationReduce
import «section 4».Section3LinkedRetractionStatements
import «section 4».VariableApertureMeasuredComparison
import «section 4».ReductionDegreeZero

/-!
# Measured Euler evaluation of the stabilizing class

The two measured Euler evaluations descend through the relative annular
quotient and distinguish the classes of named point weights. Both send the
product of the open and closed disc classes to zero.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Filter Topology FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section8
open SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4
open DiamondIntegral.Section7

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private abbrev measuredEuler (T : Setting M) (kind : EulerKind) :=
  RVT001MeasuredDescent.evaluation T.C.model00 DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    T.C.uncountable.le T.C.saturated (LiftClasses.BT T.C.base) T.C.small
    (Bounded.gammaSmall_BT T.C.uncountable T.C.base) T.nontrivialGamma
    (Section3T001Integration.measured (hc := T.hc) T.C.uncountable.le T.C.saturated
      T.C.model00 T.C.small (Bounded.gammaSmall_BT T.C.uncountable T.C.base) T.nontrivialGamma)
    kind

/-- The measured Euler evaluation on the relative annular quotient. -/
def separationMeasuredRetraction (T : Setting M) (kind : EulerKind) :
    RelativeAnnularQuotient.Ring (LiftClasses.BT T.C.base) →+*
      RESMeasuredReduction.ReducedRing (LiftClasses.BT T.C.base) :=
  Ideal.Quotient.lift _ ((measuredEuler T kind).comp (RVBoundedMaps.forget _)) (by
    intro x hx
    let B := LiftClasses.BT T.C.base
    have hspan : Ideal.span {RVMeasuredSpecialClasses.pClass B} ≤ RingHom.ker (measuredEuler T kind) :=
      Ideal.span_le.mpr (fun _ hy => by
        rw [Set.mem_singleton_iff.mp hy]
        exact RingHom.mem_ker.mpr (RVT001MeasuredDescent.evaluation_p ..))
    exact RingHom.mem_ker.mp (hspan
      (VariableApertureMeasuredComparison.functional_ideal_maps_into_p B hx)))

private theorem separationMeasuredRetraction_res (T : Setting M) (kind : EulerKind) {k : ℕ}
    (A : RVMeasuredCharts.RESChart (LiftClasses.BT T.C.base) k) :
    separationMeasuredRetraction T kind
      (RelativeAnnularQuotient.quotient _ (RVBoundedRing.objectClass (RVBoundedCharts.ofRES A))) =
        RESMeasuredReduction.quotient _ (RESChartRing.objectClass A) := by
  change measuredEuler T kind (RVBoundedMaps.forget _ (RVBoundedRing.objectClass (RVBoundedCharts.ofRES A))) = _
  rw [RVBoundedMaps.forget_class]
  change measuredEuler T kind (RVChartRing.objectClass A.toChart) = _
  rw [← RVChartMaps.ofRES_class]
  exact RVT001MeasuredDescent.evaluation_res ..

/-- The measured Euler evaluation distinguishes the graded classes of named weights. -/
theorem separationMeasuredRetraction_rawWeight_injective (T : Setting M) (kind : EulerKind)
    {γ δ : Gamma M} (hγ : Bounded.GammaNamed (qcBase T) γ) (hδ : Bounded.GammaNamed (qcBase T) δ)
    (h : separationMeasuredRetraction T kind (separationToAnnular T (J T hγ)) =
      separationMeasuredRetraction T kind (separationToAnnular T (J T hδ))) : γ = δ := by
  let B := LiftClasses.BT T.C.base
  let Aγ := RVMeasuredCharts.weightedRESUnit B γ (separationGammaName T hγ)
  let Aδ := RVMeasuredCharts.weightedRESUnit B δ (separationGammaName T hδ)
  rw [separationToAnnular_rawWeight, separationToAnnular_rawWeight,
    separationMeasuredRetraction_res, separationMeasuredRetraction_res] at h
  have hclass := (RESGrading.gradingCoaction B).quotient_injective_on_zero _
    (ReductionDegreeZero.measured_ideal_le_zero_ker B)
    (RESRingCoaction.class_mem_gradedPiece B Aγ) (RESRingCoaction.class_mem_gradedPiece B Aδ) h
  have hcount := congrArg (RVZeroWeightedCount.res B) hclass
  change RVZeroWeightedCount.res B (RESChartRing.objectClass Aγ) =
    RVZeroWeightedCount.res B (RESChartRing.objectClass Aδ) at hcount
  rw [RVZeroWeightedCount.res_weightedUnit, RVZeroWeightedCount.res_weightedUnit] at hcount
  exact (MonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).mp hcount

/-- The measured Euler evaluation sends the stabilizing disc product to zero. -/
theorem separationMeasuredRetraction_uD (T : Setting M) (kind : EulerKind) :
    separationMeasuredRetraction T kind (separationToAnnular T (U T)) = 0 := by
  rw [separationToAnnular_uD, map_mul, map_add, separationMeasuredRetraction_res,
    separationMeasuredRetraction_res]
  change (RESMeasuredReduction.pointClass _ + RESMeasuredReduction.torusClass _) *
    RESMeasuredReduction.pointClass _ = 0
  rw [RESMeasuredReduction.point_plus_torus_zero, zero_mul]

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.separationMeasuredRetraction
#print axioms FourierSection5.Bdd.separationMeasuredRetraction_rawWeight_injective
#print axioms FourierSection5.Bdd.separationMeasuredRetraction_uD
