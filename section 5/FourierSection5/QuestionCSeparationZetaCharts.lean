import FourierSection5.QuestionCSeparationProof
import «section 8».ZetaRES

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
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4 RVMeasuredCharts GammaRVChartPresentation
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.PuiseuxValues DiamondIntegral.Section8.RESPieces

namespace FourierSection5.Bdd

variable (P : PuiseuxAmbient) (m : ℕ+)

private theorem hm_constant_codes_weight {r : ℕ} (V : RESChart (base P) r)
    (c : Fin V.arity → Values.Gamma (M := P.N)) (w : Values.Gamma (M := P.N))
    (hne : V.domain.Nonempty) (hc : ∀ v ∈ V.domain, codeValues v = c)
    (hw : ∀ v ∈ V.domain, V.correctedWeight v = w)
    (hl : ∀ i, InLattice (uniformizerValue P) (m : ℕ) (c i)) :
    Hm.hm P m (RVBoundedRing.objectClass (RVBoundedCharts.ofRES V)) =
      AddMonoidAlgebra.single (-(m : ℚ) * ratValue (uniformizerValue P) w)
        (Hm.theta P (nativeRESChartClass V)) := by
  have hpairs : Hm.pairLat P V m = {(c, w)} := by
    ext p
    simp only [Hm.pairLat, Finset.mem_filter, Hm.mem_pairFin, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨v, hv, hv₁, hv₂⟩, -⟩
      exact Prod.ext (hv₁.symm.trans (hc v hv)) (hv₂.symm.trans (hw v hv))
    · rintro rfl
      obtain ⟨v, hv⟩ := hne
      exact ⟨⟨v, hv, hc v hv, hw v hv⟩, hl⟩
  have hpiece : Hm.resPiece P V (c, w) = V.domain := by
    ext v
    exact ⟨fun hv => hv.1, fun hv => ⟨hv, hc v hv, hw v hv⟩⟩
  rw [Hm.hm_objectClass]
  change Hm.hmValue P V.toChart (RVBoundedCharts.ofRES V).domain_bounded m = _
  rw [Hm.hm_res P V m, hpairs, Finset.sum_singleton, hpiece, classOn_domain]

private theorem native_weightedUnit (γ : Values.Gamma (M := P.N))
    (hγ : GammaDefinableClosureAtBase (base P) γ) :
    nativeRESChartClass (weightedRESUnit (base P) γ hγ) = 1 := by
  rw [nativeRESChartClass, ← RESDimensionFreeReduction.fromGradedReduced_raw]
  rw [← RESOrdinaryReduction.forget_objectClass, RESOrdinaryReduction.forget_weightedUnit, map_one]

/-- The image of a weighted degree-zero point is the monomial of its weight. -/
theorem puiseuxHm_weightedUnit (γ : Values.Gamma (M := P.N))
    (hγ : GammaDefinableClosureAtBase (base P) γ) :
    Hm.hm P m (RVBoundedRing.objectClass (RVBoundedCharts.ofRES (weightedRESUnit (base P) γ hγ))) =
      AddMonoidAlgebra.single (-(m : ℚ) * ratValue (uniformizerValue P) γ) 1 := by
  let V := weightedRESUnit (base P) γ hγ
  have hne : V.domain.Nonempty := ⟨Fin.elim0, Set.mem_univ _⟩
  rw [hm_constant_codes_weight P m V Fin.elim0 γ hne (fun v _ => funext fun i => i.elim0)
    (fun v _ => weightedUnit_correctedWeight (base P) γ hγ v) (fun i => i.elim0),
    native_weightedUnit, map_one]

private theorem native_point : nativeRESChartClass (RESFibreObjects.point (base P)) = 1 := by
  rw [nativeRESChartClass, ← RESDimensionFreeReduction.fromGradedReduced_raw]
  change RESDimensionFreeReduction.fromGradedReduced (base P)
    (RESDimensionFreeReduction.pointClass (base P)) = 1
  apply sub_eq_zero.mp
  rw [← map_one (RESDimensionFreeReduction.fromGradedReduced (base P)), ← map_sub]
  apply RingHom.mem_ker.mp
  rw [RESDimensionFreeReduction.kernel_fromGradedReduced]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem point_codes (v : Fin 1 → P.N)
    (hv : v ∈ (RESFibreObjects.point (base P)).domain) : codeValues v = fun _ => 1 := by
  have he : v = ![raw (RVRadiusGenerators.oneCode (M := P.N))] := hv
  subst v
  funext i
  fin_cases i
  change codeValue (raw (RVRadiusGenerators.oneCode (M := P.N))) = 1
  rw [codeValue_raw, RVRadiusGenerators.oneCode_value]

/-- The degree-one point maps to one at every positive level. -/
theorem puiseuxHm_point :
    Hm.hm P m (RVBoundedRing.objectClass (RVBoundedCharts.ofRES (RESFibreObjects.point (base P)))) = 1 := by
  let V := RESFibreObjects.point (base P)
  have hne : V.domain.Nonempty := ⟨![raw (RVRadiusGenerators.oneCode (M := P.N))], rfl⟩
  have hw : ∀ v ∈ V.domain, V.correctedWeight v = 1 := by
    intro v hv
    change 1 * (∏ i : Fin 1, codeValue (v i)) = 1
    rw [Fin.prod_univ_one, one_mul]
    exact congrFun (point_codes P v hv) 0
  rw [hm_constant_codes_weight P m V (fun _ => 1) 1 hne (point_codes P) hw (fun _ => inLattice_one _ _),
    native_point, map_one, ratValue_one (one_lt_uniformizerValue P), mul_zero, AddMonoidAlgebra.one_def]

private theorem torus_codes (v : Fin 1 → P.N)
    (hv : v ∈ (RESFibreObjects.torus (base P)).domain) : codeValues v = fun _ => 1 := by
  have he : codeValues v 0 = 1 := hv.2
  funext i
  fin_cases i
  exact he

/-- The torus maps to its class, the affine line minus one, at every positive level. -/
theorem puiseuxHm_torus :
    Hm.hm P m (RVBoundedRing.objectClass (RVBoundedCharts.ofRES (RESFibreObjects.torus (base P)))) =
      AddMonoidAlgebra.single (0 : ℚ) (modifiedAffineLineClass - 1) := by
  let V := RESFibreObjects.torus (base P)
  have hne : V.domain.Nonempty := by
    refine ⟨![(iRVOne : P.N)], ?_, nativeCodeValue_one⟩
    intro i
    fin_cases i
    exact nativeOne_nonzero
  have hw : ∀ v ∈ V.domain, V.correctedWeight v = 1 := by
    intro v hv
    change 1 * (∏ i : Fin 1, codeValue (v i)) = 1
    rw [Fin.prod_univ_one, one_mul]
    exact congrFun (torus_codes P v hv) 0
  rw [hm_constant_codes_weight P m V (fun _ => 1) 1 hne (torus_codes P) hw (fun _ => inLattice_one _ _),
    ratValue_one (one_lt_uniformizerValue P), mul_zero]
  change AddMonoidAlgebra.single (0 : ℚ) (Hm.theta P (nativeTorusClass (base P))) = _
  rw [Hm.theta_torus]
  rfl

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.puiseuxHm_weightedUnit
#print axioms FourierSection5.Bdd.puiseuxHm_point
#print axioms FourierSection5.Bdd.puiseuxHm_torus
