import FourierSection5.QuestionCClosedTube
import FourierSection2.BoundedNonzero
import «section 4».RVZeroWeightedCount
import «section 7».RealBase

/-!
# Separation of named point weights before normalization

The measured degree-zero count distinguishes named point weights. Equality
after normalization is equivalent to equality after multiplication by a
positive power of the disc class product.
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

abbrev U (T : Setting M) :=
  Bounded.uD T.hc (ModelValueGroup M) (qcBase T)

abbrev J (T : Setting M) {γ : Gamma M} (hγ : Bounded.GammaNamed (qcBase T) γ) :=
  Bounded.jD T.hc hγ (ModelValueGroup M)

abbrev V (T : Setting M) (a : VF M) (ha₀ : a ≠ 0) (ha : a.val ∈ qcBase T) :=
  J T (T.value_named a ha₀ ha)

/-- A value named over the real base is definable in the annular presentation. -/
theorem separationGammaName (T : Setting M) {γ : Gamma M}
    (hγ : Bounded.GammaNamed (qcBase T) γ) :
    GammaDefinableClosureAtBase (LiftClasses.BT T.C.base) γ :=
  RealBase.real_base T.hc (sn := fun _ : Fin 1 => .rv) hγ fun x hx i => by
    rw [Subsingleton.elim i 0]
    exact hx.1

/-- The map from the graded VF ring to the relative annular quotient. -/
def separationToAnnular (T : Setting M) :
    Bounded.KD T.hc (ModelValueGroup M) (qcBase T) →+*
      RelativeAnnularQuotient.Ring (LiftClasses.BT T.C.base) :=
  (Theorem726.theorem_7_26_graded (ModelValueGroup M) T.C.model00 T.hc
    T.C.uncountable T.C.saturated modelValued_compatible T.C.base T.C.small T.nontrivialGamma
    T.fieldBase T.fieldBase_nontrivial).toRingHom.comp
      (Bounded.toKVF (ModelValueGroup M) T.C.model00 T.hc T.C.uncountable T.C.saturated
        modelValued_compatible T.C.base T.C.small T.nontrivialGamma)

private abbrev separationLift (T : Setting M) {k : ℕ}
    (A : RVBoundedCharts.BoundedChart (LiftClasses.BT T.C.base) k) :=
  Theorem726.liftOf (ModelValueGroup M) T.C.model00 T.hc T.C.uncountable T.C.saturated
    modelValued_compatible T.C.base T.C.small T.nontrivialGamma A

private theorem separationToAnnular_lift (T : Setting M) {k : ℕ}
    (A : RVBoundedCharts.BoundedChart (LiftClasses.BT T.C.base) k) :
    separationToAnnular T (Bounded.cls T.hc (separationLift T A)) =
      RelativeAnnularQuotient.quotient _ (RVBoundedRing.objectClass A) := by
  simp only [separationToAnnular, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    Bounded.toKVF_cls, separationLift, Bounded.graded_liftOf]

/-- The graded point weight maps to the class of the corresponding weighted residue point. -/
theorem separationToAnnular_rawWeight (T : Setting M) {γ : Gamma M}
    (hγ : Bounded.GammaNamed (qcBase T) γ) :
    separationToAnnular T (J T hγ) =
      RelativeAnnularQuotient.quotient _
        (RVBoundedRing.objectClass
          (RVBoundedCharts.ofRES (RVMeasuredCharts.weightedRESUnit _ γ (separationGammaName T hγ)))) := by
  let A := RVBoundedCharts.ofRES (RVMeasuredCharts.weightedRESUnit _ γ (separationGammaName T hγ))
  have hIso : Isomorphic (ModelValueGroup M) (Bounded.ptObj T.hc hγ) (separationLift T A) := by
    refine LiftProducts.relabel_isomorphic (G := ModelValueGroup M) T.C.model00 T.hc
      DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine T.C.uncountable T.C.saturated
      modelValued_compatible T.C.small T.nontrivialGamma _ _ (Equiv.refl (Fin 0)) ?_ ?_
    · intro x t
      refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
      refine (LiftProducts.mem_rvLift_strict T.hc T.C.model00 A.toChart x _).mpr
        ⟨Fin.elim0, Set.mem_univ _, funext fun i => i.elim0, funext fun i => i.elim0⟩
    · intro x t hA hB
      change (1 : Gamma M) * γ = γ
      exact one_mul γ
  change separationToAnnular T (Bounded.cls T.hc (Bounded.ptObj T.hc hγ)) = _
  rw [Bounded.cls, ringClass_iso _ _ _ hIso]
  exact separationToAnnular_lift T A

/-- The product of disc classes maps to the corresponding product of residue classes. -/
theorem separationToAnnular_uD (T : Setting M) :
    separationToAnnular T (U T) =
      (RelativeAnnularQuotient.quotient _
          (RVBoundedRing.objectClass (RVBoundedCharts.ofRES (Bounded.pointRES T.C.base))) +
        RelativeAnnularQuotient.quotient _
          (RVBoundedRing.objectClass (RVBoundedCharts.ofRES (Bounded.torusRES T.C.base)))) *
      RelativeAnnularQuotient.quotient _
        (RVBoundedRing.objectClass (RVBoundedCharts.ofRES (Bounded.pointRES T.C.base))) := by
  have ho : separationToAnnular T (Bounded.o0 T.hc (ModelValueGroup M) (qcBase T)) =
      RelativeAnnularQuotient.quotient _
        (RVBoundedRing.objectClass (RVBoundedCharts.ofRES (Bounded.pointRES T.C.base))) := by
    rw [Bounded.o0, Bounded.oD, Bounded.cls,
      ringClass_iso _ _ _ (Bounded.openDisc_iso_point (ModelValueGroup M) T.C.model00 T.hc
        T.C.uncountable T.C.saturated modelValued_compatible T.C.base T.C.small T.nontrivialGamma)]
    exact separationToAnnular_lift T _
  have ha : separationToAnnular T (Bounded.a0 T.hc (ModelValueGroup M) (qcBase T)) =
      RelativeAnnularQuotient.quotient _
        (RVBoundedRing.objectClass (RVBoundedCharts.ofRES (Bounded.torusRES T.C.base))) := by
    rw [Bounded.a0, Bounded.aD, Bounded.cls,
      ringClass_iso _ _ _ (Bounded.sphere_iso_torus (ModelValueGroup M) T.C.model00 T.hc
        T.C.uncountable T.C.saturated modelValued_compatible T.C.base T.C.small T.nontrivialGamma)]
    exact separationToAnnular_lift T _
  rw [U, Bounded.uD, Bounded.c0_eq, map_mul, map_add, ho, ha]

/-- Distinct named values have distinct graded point classes. -/
theorem rawWeight_injective (T : Setting M) {γ δ : Gamma M}
    (hγ : Bounded.GammaNamed (qcBase T) γ)
    (hδ : Bounded.GammaNamed (qcBase T) δ)
    (h : J T hγ = J T hδ) : γ = δ := by
  let B := LiftClasses.BT T.C.base
  let Aγ := RVBoundedCharts.ofRES (RVMeasuredCharts.weightedRESUnit B γ (separationGammaName T hγ))
  let Aδ := RVBoundedCharts.ofRES (RVMeasuredCharts.weightedRESUnit B δ (separationGammaName T hδ))
  have hquot := congrArg (separationToAnnular T) h
  rw [separationToAnnular_rawWeight, separationToAnnular_rawWeight] at hquot
  have hclass := RelativeAnnularQuotient.quotient_injective_on_degree_zero B
    (RVBoundedGrading.class_mem B Aγ) (RVBoundedGrading.class_mem B Aδ) hquot
  have hcount := congrArg (RVZeroWeightedCount.bounded B) hclass
  change RVZeroWeightedCount.bounded B (RVBoundedRing.objectClass Aγ) =
    RVZeroWeightedCount.bounded B (RVBoundedRing.objectClass Aδ) at hcount
  rw [← RVBoundedMaps.ofRES_class, ← RVBoundedMaps.ofRES_class] at hcount
  change ((RVZeroWeightedCount.bounded B).comp (RVBoundedMaps.ofRES B)) _ =
    ((RVZeroWeightedCount.bounded B).comp (RVBoundedMaps.ofRES B)) _ at hcount
  rw [RVZeroWeightedCount.bounded_ofRES, RVZeroWeightedCount.res_weightedUnit,
    RVZeroWeightedCount.res_weightedUnit] at hcount
  exact (MonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).mp hcount

/-- Equality of normalized named Jacobians is equivalent to stabilized equality of their point weights. -/
theorem namedJac_eq_iff_stabilized (T : Setting M) (a b : VF M)
    (ha : a.val ∈ qcBase T) (hb : b.val ∈ qcBase T)
    (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) :
    toKCC T (T.jac a ha₀ ha) = toKCC T (T.jac b hb₀ hb) ↔
      ∃ N : ℕ, U T ^ N * V T a ha₀ ha = U T ^ N * V T b hb₀ hb :=
  (toKCC_injective (S := T)).eq_iff.trans
    (Bounded.toKRC_cls_eq_iff T.hc (ModelValueGroup M) _ _)

/-- Named Jacobian separation is equivalent to separation after every positive stabilization. -/
theorem namedJac_separation_iff_positive :
    NamedJacobianSeparatesValues M ↔
      ∀ (T : Setting M) (a b : VF M)
        (ha : a.val ∈ qcBase T) (hb : b.val ∈ qcBase T)
        (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) (N : ℕ), 0 < N →
        U T ^ N * V T a ha₀ ha = U T ^ N * V T b hb₀ hb →
        vfValue a = vfValue b := by
  constructor
  · intro h T a b ha hb ha₀ hb₀ N _ heq
    exact h T a b ha hb ha₀ hb₀
      ((namedJac_eq_iff_stabilized T a b ha hb ha₀ hb₀).mpr ⟨N, heq⟩)
  · intro h T a b ha hb ha₀ hb₀ heq
    obtain ⟨N, hN⟩ := (namedJac_eq_iff_stabilized T a b ha hb ha₀ hb₀).mp heq
    cases N with
    | zero =>
      have hJ : V T a ha₀ ha = V T b hb₀ hb := by
        simpa only [pow_zero, one_mul] using hN
      exact congrArg Subtype.val
        (rawWeight_injective T (T.value_named a ha₀ ha) (T.value_named b hb₀ hb) hJ)
    | succ N => exact h T a b ha hb ha₀ hb₀ (N + 1) (Nat.succ_pos N) hN

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.separationGammaName
#print axioms FourierSection5.Bdd.separationToAnnular
#print axioms FourierSection5.Bdd.separationToAnnular_rawWeight
#print axioms FourierSection5.Bdd.separationToAnnular_uD
#print axioms FourierSection5.Bdd.rawWeight_injective
#print axioms FourierSection5.Bdd.namedJac_eq_iff_stabilized
#print axioms FourierSection5.Bdd.namedJac_separation_iff_positive
