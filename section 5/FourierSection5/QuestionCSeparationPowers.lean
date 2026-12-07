import FourierSection5.QuestionCClosedTube
import FubiniTheorems.Fubini.InflatedFamilyFubiniVol
import «section 4».RESOrdinaryResidueTrace
import «section 4».FieldAffineTranscendence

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
open SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section4 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal

namespace FourierSection5.Bdd

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

local notation "Rloc" => Localization.Away modifiedAffineLineClass

/-- The affine-line class as a unit in the localized coefficient ring. -/
def puiseuxAffineUnit : Rlocˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Rloc) modifiedAffineLineClass).unit

private theorem puiseuxAffineUnit_val : (puiseuxAffineUnit : Rloc) =
    algebraMap EquivariantVariety.ModifiedRing Rloc modifiedAffineLineClass := rfl

private abbrev separationTheta (P : PuiseuxAmbient) :=
  ambientPuiseuxComparisonEquiv P.hc P.e P.G.base P.hB P.hγ

private theorem theta_affineForSeparation (P : PuiseuxAmbient) :
    separationTheta P (RESAffineLocalization.dimensionFreeAffine P.G.base) = modifiedAffineLineClass := by
  let B := P.G.base
  have hp : RESDimensionFreeReduction.fromGradedReduced B (RESDimensionFreeReduction.pointClass B) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one (RESDimensionFreeReduction.fromGradedReduced B), ← map_sub]
    apply RingHom.mem_ker.mp
    rw [RESDimensionFreeReduction.kernel_fromGradedReduced]
    exact Ideal.subset_span (Set.mem_singleton _)
  change separationTheta P (RESDimensionFreeReduction.fromGradedReduced B
    (RESOrdinaryReduction.torusClass B + RESDimensionFreeReduction.pointClass B)) = _
  rw [map_add, hp, map_add, map_one]
  have hTorus : separationTheta P (nativeTorusClass B) = modifiedTorusClass :=
    ambientPuiseuxComparison_nativeTorusClass P.hc P.e B P.hB P.hγ
  rw [← nativeTorusClass, hTorus]
  exact sub_add_cancel _ _

private theorem puiseuxAffine_pow_injective (P : PuiseuxAmbient) :
    Function.Injective (fun n : ℕ => (puiseuxAffineUnit : Rloc) ^ n) := by
  intro a b hab
  simp only [puiseuxAffineUnit_val, ← map_pow] at hab
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq modifiedAffineLineClass hab
  rw [← pow_add, ← pow_add] at hk
  let : IsAlgClosed (VF P.N) := VFAlgClosed.isAlgClosed_vfType
  let : IsAlgClosed (ModelResidue P.N) := ValOneEC.Johnson.isAlgClosed_residueField Values.presentationValuation
  let : CharZero (ModelResidue P.N) := SpecialTransformations.Section7.residueField_charZero_of_model00
    Values.presentationValuation Values.presentation_compatible P.G.model00
  rw [← theta_affineForSeparation P, ← map_pow, ← map_pow] at hk
  have hres := congrArg (RESOrdinaryResidueTrace.dimensionFreeTrace P.hc P.G.base) ((separationTheta P).injective hk)
  simp only [map_pow, RESOrdinaryResidueTrace.dimensionFreeTrace_affine] at hres
  have hpoly : FieldAffineTranscendence.polynomial (ModelResidue P.N) (Polynomial.X ^ (k + a)) =
      FieldAffineTranscendence.polynomial (ModelResidue P.N) (Polynomial.X ^ (k + b)) := by
    simpa only [map_pow, FieldAffineTranscendence.polynomial_X] using hres
  have hdegree := congrArg Polynomial.natDegree (FieldAffineTranscendence.polynomial_injective _ hpoly)
  exact Nat.add_left_cancel (by simpa only [Polynomial.natDegree_X_pow] using hdegree)

/-- Integer powers of the affine-line class are distinct in the localized Puiseux coefficient ring. -/
theorem puiseuxAffine_zpow_injective (P : PuiseuxAmbient) :
    Function.Injective (fun n : ℤ => ((puiseuxAffineUnit ^ n : Rlocˣ) : Rloc)) := by
  intro a b hab
  have h : puiseuxAffineUnit ^ a = puiseuxAffineUnit ^ b := Units.ext hab
  let c : ℤ := max (-a) (-b)
  have ha : 0 ≤ a + c := by have := le_max_left (-a) (-b); omega
  have hb : 0 ≤ b + c := by have := le_max_right (-a) (-b); omega
  have hc : puiseuxAffineUnit ^ (a + c) = puiseuxAffineUnit ^ (b + c) := by rw [zpow_add, zpow_add, h]
  rw [← Int.toNat_of_nonneg ha, ← Int.toNat_of_nonneg hb, zpow_natCast, zpow_natCast] at hc
  have hn : (a + c).toNat = (b + c).toNat := puiseuxAffine_pow_injective P (congrArg Units.val hc)
  omega

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.puiseuxAffine_zpow_injective
