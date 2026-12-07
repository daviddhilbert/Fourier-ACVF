import FourierSection5.QuestionCUniform
import FourierSection2.BoundedLabelBound
import «section 6».TransportedFormsCov
import Section8.NeighbourhoodRelations
import Section8.ContinuityFormula

/-!
# Definable fibre tests for invariant carriers and covariant forms
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section8 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {A : Set M} {l k : ℕ}

/-- In each fixed-label fibre a single radius preserves membership and the form. -/
def FibreInvariance (X : Bounded.GObj (M := M) A (l + k)) (a : Fin l → VF M) : Prop :=
  ∀ t : Fin X.labels → RVInfinity M, ∃ ρ : Gamma M,
    ∀ x y : Fin k → VF M, Congruent (fun _ => ρ) x y →
      let B := Bounded.fibreSet X.carrier a
      ((x, t) ∈ B.carrier ↔ (y, t) ∈ B.carrier) ∧
        ∀ (hx : (x, t) ∈ B.carrier) (hy : (y, t) ∈ B.carrier),
          gammaMapValue (X.fibreForm a) ⟨(x, t), hx⟩ =
            gammaMapValue (X.fibreForm a) ⟨(y, t), hy⟩

theorem fibreInvariance_of_properAt
    {X : Bounded.GObj (M := M) A (l + k)} {a : Fin l → VF M} (h : X.ProperAt a) :
    FibreInvariance X a := by
  intro t
  obtain ⟨α, _, hα⟩ := h.proper.radii t
  obtain ⟨β, _, hβ⟩ := h.formCovariant t
  obtain ⟨ρ, hρ⟩ := (Set.finite_range (fun i => max (α i) (β i))).bddAbove
  refine ⟨ρ, fun x y hxy => ⟨hα x y ?_, fun hx hy => hβ x y hx hy ?_⟩⟩
  · exact hxy.of_larger_radius (fun i => (le_max_left _ _).trans (hρ (Set.mem_range_self i)))
  · exact hxy.of_larger_radius (fun i => (le_max_right _ _).trans (hρ (Set.mem_range_self i)))

/-- Bounds, finite label fibres and uniform fixed-label radii certify a proper fibre. -/
theorem properAt_of_fibreInvarianceU1 (S : Setting M)
    (X : Bounded.GObj (M := M) (S.C.base : Set M) (l + k)) (a : Fin l → VF M)
    (hInv : FibreInvariance X a)
    (hVF : VFBounded (Bounded.fibreSet X.carrier a).carrier)
    (hRV : RVSupportDoublyBounded (Bounded.fibreSet X.carrier a).carrier)
    (hFin : ∀ y : Fin k → VF M, {t | (y, t) ∈ (Bounded.fibreSet X.carrier a).carrier}.Finite) :
    X.ProperAt a := by
  let B := Bounded.fibreSet X.carrier a
  have hProper : ProperInvariant _ B.carrier :=
    (lemma_6_5 S.C.model00 S.hc S.C.uncountable S.C.saturated modelValued_compatible
      _ B.definable hVF hRV).mpr (fun t => by
        obtain ⟨ρ, hρ⟩ := hInv t
        exact TransportedForms.isClopen_of_locallyInvariant modelValued_compatible
          (vfFibre B.carrier t) (fun x => ⟨ρ, fun y hxy => (hρ x y hxy).1.symm⟩))
  refine ⟨hProper, ?_, hFin⟩
  apply TransportedForms.covariant_of_locallyConstant S.C.model00 S.hc S.C.uncountable
    S.C.saturated modelValued_compatible B hProper
  intro t x hx
  obtain ⟨ρ, hρ⟩ := hInv t
  exact ⟨ρ, fun y hy hxy => (hρ x y hxy).2 hx hy⟩

private abbrev InvarianceIndex (l k r : ℕ) :=
  ((Fin l ⊕ Fin r) ⊕ Fin 1) ⊕ (Fin k ⊕ Fin k)

private def invarianceLeft {r : ℕ} : Fin (l + k) ⊕ Fin r → InvarianceIndex l k r :=
  Sum.elim (Fin.addCases (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
    (Sum.inl ∘ Sum.inl ∘ Sum.inr)

private def invarianceRight {r : ℕ} : Fin (l + k) ⊕ Fin r → InvarianceIndex l k r :=
  Sum.elim (Fin.addCases (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
    (Sum.inl ∘ Sum.inl ∘ Sum.inr)

private def invarianceBall {r : ℕ} : (Fin k ⊕ Fin k) ⊕ Fin 1 → InvarianceIndex l k r :=
  Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)

private def invariancePair {r : ℕ} : Fin ((l + k) + (l + k)) ⊕ Fin r → InvarianceIndex l k r :=
  Sum.elim (Fin.addCases (invarianceLeft ∘ Sum.inl) (invarianceRight ∘ Sum.inl))
    (Sum.inl ∘ Sum.inl ∘ Sum.inr)

private def InvarianceTests (X : Bounded.GObj (M := M) A (l + k))
    (z : InvarianceIndex l k X.labels → M) : Prop :=
  let P := rawMixedSpace (M := M) (l + k) X.labels
  let L := z ∘ invarianceLeft
  let R := z ∘ invarianceRight
  let E := (rawMixedSpace (M := M) ((l + k) + (l + k)) X.labels).preimage
    {p : Mixed M ((l + k) + (l + k)) X.labels |
      ∃ (h1 : (p.1 ∘ Fin.castAdd (l + k), p.2) ∈ X.carrier.carrier)
        (h2 : (p.1 ∘ Fin.natAdd (l + k), p.2) ∈ X.carrier.carrier),
        gammaMapValue X.form ⟨_, h1⟩ = gammaMapValue X.form ⟨_, h2⟩}
  z ∘ invarianceBall ∈ uniformBallRelation k →
    (L ∈ P.preimage X.carrier.carrier ↔ R ∈ P.preimage X.carrier.carrier) ∧
      (L ∈ P.preimage X.carrier.carrier → z ∘ invariancePair ∈ E)

private theorem invarianceTests_definable (X : Bounded.GObj (M := M) A (l + k)) :
    A.Definable LRV {z | InvarianceTests X z} := by
  have hCarrier : A.Definable LRV ((rawMixedSpace (M := M) (l + k) X.labels).preimage
      X.carrier.carrier) := X.carrier.definable
  have hAgree := TransportedForms.agreementPairs_definable X.carrier X.form
  change A.Definable LRV ((rawMixedSpace (M := M) ((l + k) + (l + k)) X.labels).preimage _) at hAgree
  have hBall := (uniformBallRelation_definable A k).preimage_comp (invarianceBall (l := l) (r := X.labels))
  have hLeft := hCarrier.preimage_comp invarianceLeft
  have hRight := hCarrier.preimage_comp invarianceRight
  convert hBall.himp (((hLeft.himp hRight).inter (hRight.himp hLeft)).inter
    (hLeft.himp (hAgree.preimage_comp invariancePair))) using 1
  ext z
  simp only [InvarianceTests, Set.mem_ofPred_eq, Set.mem_himp_iff, Set.mem_inter_iff, Set.mem_preimage]
  tauto

omit [M ⊨ Axioms.ACVF] in
private theorem mem_mixedPreimageU1 {n r : ℕ} (B : Set (Mixed M n r)) (p : Mixed M n r) :
    mixedValues p ∈ (rawMixedSpace (M := M) n r).preimage B ↔ p ∈ B := by
  constructor
  · rintro ⟨hp, hm⟩
    simpa only [decode_mixedValues] using hm
  · intro hp
    exact ⟨mixedValues_mem_domain p, by simpa only [decode_mixedValues] using hp⟩

private theorem invarianceTests_iff (X : Bounded.GObj (M := M) A (l + k))
    (a : Fin l → VF M) (t : Fin X.labels → RVInfinity M) (d : VF M) (hd : d ≠ 0)
    (x y : Fin k → VF M) :
    InvarianceTests X (Sum.elim (Sum.elim (Sum.elim (vfValues a) (rvValues t)) ![d.val])
      (Sum.elim (vfValues x) (vfValues y))) ↔
    (Congruent (fun _ => GammaThresholdGeometry.vfGamma d hd) x y →
      let B := Bounded.fibreSet X.carrier a
      ((x, t) ∈ B.carrier ↔ (y, t) ∈ B.carrier) ∧
        ∀ (hx : (x, t) ∈ B.carrier) (hy : (y, t) ∈ B.carrier),
          gammaMapValue (X.fibreForm a) ⟨(x, t), hx⟩ =
            gammaMapValue (X.fibreForm a) ⟨(y, t), hy⟩) := by
  let z := Sum.elim (Sum.elim (Sum.elim (vfValues a) (rvValues t)) ![d.val])
    (Sum.elim (vfValues x) (vfValues y))
  have hLeft : z ∘ invarianceLeft = mixedValues (Fin.append a x, t) := by
    funext i
    rcases i with i | i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [z, invarianceLeft, vfValues, mixedValues]
    · rfl
  have hRight : z ∘ invarianceRight = mixedValues (Fin.append a y, t) := by
    funext i
    rcases i with i | i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [z, invarianceRight, vfValues, mixedValues]
    · rfl
  have hPair : z ∘ invariancePair = mixedValues (Fin.append (Fin.append a x) (Fin.append a y), t) := by
    funext i
    rcases i with i | i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have h := congrFun hLeft (.inl j)
        simpa only [Function.comp_apply, invariancePair, Sum.elim_inl, Fin.addCases_left,
          mixedValues, vfValues, Fin.append_left] using h
      · have h := congrFun hRight (.inl j)
        simpa only [Function.comp_apply, invariancePair, Sum.elim_inl, Fin.addCases_right,
          mixedValues, vfValues, Fin.append_right] using h
    · rfl
  have hBall : z ∘ invarianceBall ∈ uniformBallRelation k ↔
      Congruent (fun _ => GammaThresholdGeometry.vfGamma d hd) x y := by
    change (∀ i, (y i).val ∈ rawOpenBall (x i).val d.val) ↔ _
    refine forall_congr' fun i => ?_
    rw [mem_rawOpenBall_iff Valued.v modelValued_compatible _ _ _ hd]
    change Valued.v (y i - x i) < Valued.v d ↔ vfValue d < vfValue (x i - y i)
    rw [DiamondIntegral.Section7.Lemma720.vfValue_sub_comm modelValued_compatible (x i) (y i),
      DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible]
  change InvarianceTests X z ↔ _
  unfold InvarianceTests
  dsimp only
  rw [hLeft, hRight, hPair, hBall]
  simp only [mem_mixedPreimageU1,
    Set.mem_ofPred_eq, Fin.append_left, Fin.append_right, Function.comp_def,
    Bounded.GObj.fibreForm_value]
  exact imp_congr_right fun _ => and_congr_right fun h => ⟨fun hform hx hy => by
    obtain ⟨_, _, he⟩ := hform hx
    exact he,
    fun hform hx => ⟨hx, h.mp hx, hform hx (h.mp hx)⟩⟩

/-- The locus of fixed-label carrier invariance and form covariance has a formula over the
family base, with the parameter tuple as the free variables. -/
theorem fibreInvariance_definable (X : Bounded.GObj (M := M) A (l + k)) :
    A.Definable LRV (vfValues '' {a | FibreInvariance X a}) := by
  let I := InvarianceIndex l k X.labels
  let U := (Fin l ⊕ Fin X.labels) ⊕ Fin 1
  let H := Fin l ⊕ Fin X.labels
  have hXY : A.Definable LRV {z : I → M | (∀ i, iVF (z (.inr (.inl i)))) ∧
      ∀ i, iVF (z (.inr (.inr i)))} :=
    ((vfRawUniverse_definable A k).preimage_comp (Sum.inr ∘ Sum.inl)).inter
      ((vfRawUniverse_definable A k).preimage_comp (Sum.inr ∘ Sum.inr))
  have hAll : A.Definable LRV {w : U → M | ∀ xy : Fin k ⊕ Fin k → M,
      ((∀ i, iVF (xy (.inl i))) ∧ ∀ i, iVF (xy (.inr i))) →
        InvarianceTests X (Sum.elim w xy)} :=
    (hXY.himp (invarianceTests_definable X)).forall_of_finite
  have hRad : A.Definable LRV {u : H → M | ∃ d : Fin 1 → M,
      (iVF (d 0) ∧ d 0 ≠ iVFZero) ∧ ∀ xy : Fin k ⊕ Fin k → M,
        ((∀ i, iVF (xy (.inl i))) ∧ ∀ i, iVF (xy (.inr i))) →
          InvarianceTests X (Sum.elim (Sum.elim u d) xy)} :=
    ((properRadiusAt_definable A (.inr 0 : U)).inter hAll).exists_of_finite
  have hRV : A.Definable LRV {u : H → M | ∀ i, iRV (u (.inr i))} := by
    simp only [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite (fun i =>
      ((definableAt_sort A .rv).raw_definable).preimage_comp (fun _ : Fin 1 => (.inr i : H)))
  have hDef := (vfRawUniverse_definable A l).inter (hRV.himp hRad).forall_of_finite
  convert hDef using 1
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i => (a i).property, ?_⟩
    intro t ht
    let t' : Fin X.labels → RVInfinity M := fun i => ⟨t i, ht i⟩
    obtain ⟨ρ, hρ⟩ := ha t'
    obtain ⟨d, hd, hdρ⟩ := gamma_has_vf_representative ρ
    refine ⟨![d.val], ⟨d.property, fun h => hd (Subtype.ext h)⟩, ?_⟩
    intro xy hxy
    let x : Fin k → VF M := fun i => ⟨xy (.inl i), hxy.1 i⟩
    let y : Fin k → VF M := fun i => ⟨xy (.inr i), hxy.2 i⟩
    have he : Sum.elim (vfValues x) (vfValues y) = xy := funext fun i => by cases i <;> rfl
    rw [← he]
    exact (invarianceTests_iff X a t' d hd x y).mpr
      (fun h => hρ x y (fun i => hdρ ▸ h i))
  · rintro ⟨hz, ht⟩
    let a : Fin l → VF M := fun i => ⟨z i, hz i⟩
    refine ⟨a, ?_, rfl⟩
    intro t
    obtain ⟨d, hd, htest⟩ := ht (rvValues t) (fun i => (t i).property)
    let d' : VF M := ⟨d 0, hd.1⟩
    have hd' : d' ≠ 0 := fun h => hd.2 (congrArg Subtype.val h)
    have hcode : d = ![d'.val] := funext fun i => by fin_cases i; rfl
    rw [hcode] at htest
    refine ⟨GammaThresholdGeometry.vfGamma d' hd', fun x y => ?_⟩
    exact (invarianceTests_iff X a t d' hd' x y).mp
      (htest (Sum.elim (vfValues x) (vfValues y))
        ⟨fun i => (x i).property, fun i => (y i).property⟩)

private abbrev BoundsIndex (l k r : ℕ) := ((Fin l ⊕ Fin 1) ⊕ Fin 1) ⊕ (Fin k ⊕ Fin r)

private def boundedCarrierIndex {r : ℕ} : Fin (l + k) ⊕ Fin r → BoundsIndex l k r :=
  Sum.elim (Fin.addCases (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
    (Sum.inr ∘ Sum.inr)

private def FibreBoundsTests {r : ℕ} (B : DefSet (rawMixedSpace (M := M) (l + k) r) A)
    (z : BoundsIndex l k r → M) : Prop :=
  z ∘ boundedCarrierIndex ∈ (rawMixedSpace (M := M) (l + k) r).preimage B.carrier →
    (∀ i, iLe (iRv (z (.inl (.inl (.inr 0))))) (iRv (z (.inr (.inl i))))) ∧
    ∀ j, iLe (z (.inr (.inr j))) (iRv (z (.inl (.inr 0)))) ∧
      iLe iRVOne (iRVMul (z (.inr (.inr j))) (iRv (z (.inl (.inr 0)))))

private theorem fibreBoundsTests_definable {r : ℕ} (B : DefSet (rawMixedSpace (M := M) (l + k) r) A) :
    A.Definable LRV {z | FibreBoundsTests B z} := by
  let I := BoundsIndex l k r
  have hB : A.Definable LRV ((rawMixedSpace (M := M) (l + k) r).preimage B.carrier) := B.definable
  have hRv (j : I) : A.DefinableFun LRV (fun z : I → M => iRv (z j)) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
      (show A.DefinableMap LRV (fun z : I → M => ![z j]) from by
        intro i
        fin_cases i
        exact Set.DefinableFun.proj LRV)
  have hOne : A.DefinableFun LRV (fun _ : I → M => iRVOne) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvOne)).comp
      (show A.DefinableMap LRV (fun _ : I → M => (Fin.elim0 : Fin 0 → M)) from fun j => j.elim0)
  apply (hB.preimage_comp boundedCarrierIndex).himp
  change A.Definable LRV {z : I → M |
    (∀ i : Fin k, iLe (iRv (z (.inl (.inl (.inr 0))))) (iRv (z (.inr (.inl i))))) ∧
    ∀ j : Fin r, iLe (z (.inr (.inr j))) (iRv (z (.inl (.inr 0)))) ∧
      iLe iRVOne (iRVMul (z (.inr (.inr j))) (iRv (z (.inl (.inr 0)))))}
  have hVF : A.Definable LRV {z : I → M |
      ∀ i : Fin k, iLe (iRv (z (.inl (.inl (.inr 0))))) (iRv (z (.inr (.inl i))))} := by
    simp only [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite (fun i =>
      rvCode_compare_definable (hRv (.inl (.inl (.inr 0)))) (hRv (.inr (.inl i))))
  have hRV : A.Definable LRV {z : I → M | ∀ j : Fin r,
      iLe (z (.inr (.inr j))) (iRv (z (.inl (.inr 0)))) ∧
        iLe iRVOne (iRVMul (z (.inr (.inr j))) (iRv (z (.inl (.inr 0)))))} := by
    simp only [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite (fun j =>
      (rvCode_compare_definable (Set.DefinableFun.proj LRV) (hRv (.inl (.inr 0)))).inter
        (rvCode_compare_definable hOne
          (scalarRVMulCode_definable (Set.DefinableFun.proj LRV) (hRv (.inl (.inr 0))))))
  exact hVF.inter hRV

private theorem fibreBoundsTests_iff {r : ℕ} (B : DefSet (rawMixedSpace (M := M) (l + k) r) A)
    (a : Fin l → VF M) (d e : VF M) (x : Fin k → VF M) (t : Fin r → RVInfinity M) :
    FibreBoundsTests B (Sum.elim (Sum.elim (Sum.elim (vfValues a) ![d.val]) ![e.val])
      (mixedValues (x, t))) ↔
    ((x, t) ∈ (Bounded.fibreSet B a).carrier →
      (∀ i, vfValue d ≤ vfValue (x i)) ∧ ∀ j, Bounded.LabelBound (CanonicalRV.encodedRv e) (t j)) := by
  let z := Sum.elim (Sum.elim (Sum.elim (vfValues a) ![d.val]) ![e.val]) (mixedValues (x, t))
  have hCoords : z ∘ boundedCarrierIndex = mixedValues (Fin.append a x, t) := by
    funext i
    rcases i with i | i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [z, boundedCarrierIndex, vfValues, mixedValues]
    · rfl
  change FibreBoundsTests B z ↔ _
  unfold FibreBoundsTests
  rw [hCoords, mem_mixedPreimageU1]
  refine imp_congr_right fun _ => and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · exact (Values.vrv_le_iff (CanonicalRV.encodedRv d) (CanonicalRV.encodedRv (x i))).symm
  · exact (Bounded.labelBound_iff_raw (CanonicalRV.encodedRv e) (t j)).symm

/-- The VF boundedness and RV double boundedness conditions on fibres are definable over
the original parameter base. -/
theorem fibreBounds_definableU1 {r : ℕ} (B : DefSet (rawMixedSpace (M := M) (l + k) r) A) :
    A.Definable LRV (vfValues '' {a : Fin l → VF M |
      VFBounded (Bounded.fibreSet B a).carrier ∧ RVSupportDoublyBounded (Bounded.fibreSet B a).carrier}) := by
  let U := (Fin l ⊕ Fin 1) ⊕ Fin 1
  let I := BoundsIndex l k r
  have hVF : A.Definable LRV {z : I → M | ∀ i, iVF (z (.inr (.inl i)))} :=
    (vfRawUniverse_definable A k).preimage_comp (Sum.inr ∘ Sum.inl)
  have hRV : A.Definable LRV {z : I → M | ∀ i, iRV (z (.inr (.inr i)))} := by
    simp only [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite (fun i => ((definableAt_sort A .rv).raw_definable).preimage_comp
      (fun _ : Fin 1 => (.inr (.inr i) : I)))
  have hFormula := ((properRadiusAt_definable A (.inl (.inr 0) : U)).inter
    ((properRadiusAt_definable A (.inr 0 : U)).inter
      ((hVF.inter hRV).himp (fibreBoundsTests_definable B)).forall_of_finite)).exists_of_finite
  have hFormula' := (vfRawUniverse_definable A l).inter hFormula.exists_of_finite
  convert hFormula' using 1
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨⟨γ, hγ⟩, ⟨δ, hδ⟩⟩ := ha
    obtain ⟨d, hd, hdγ⟩ := gamma_has_vf_representative γ
    obtain ⟨e, he, heδ⟩ := gamma_has_vf_representative δ
    refine ⟨fun i => (a i).property, ![d.val], ![e.val],
      ⟨d.property, fun h => hd (Subtype.ext h)⟩, ⟨e.property, fun h => he (Subtype.ext h)⟩, ?_⟩
    intro w hw
    let x : Fin k → VF M := fun i => ⟨w (.inl i), hw.1 i⟩
    let t : Fin r → RVInfinity M := fun j => ⟨w (.inr j), hw.2 j⟩
    have hCode : w = mixedValues (x, t) := funext fun i => by cases i <;> rfl
    rw [hCode]
    exact (fibreBoundsTests_iff B a d e x t).mpr (fun hp =>
      ⟨fun i => by rw [show vfValue d = γ.val from hdγ]; exact hγ (x, t) hp i,
        fun j => Bounded.labelBound_of_gamma heδ (hδ (x, t) hp j)⟩)
  · rintro ⟨hz, d, e, hd, he, htest⟩
    let a : Fin l → VF M := fun i => ⟨z i, hz i⟩
    let d' : VF M := ⟨d 0, hd.1⟩
    let e' : VF M := ⟨e 0, he.1⟩
    have hd' : d' ≠ 0 := fun h => hd.2 (congrArg Subtype.val h)
    have he' : e' ≠ 0 := fun h => he.2 (congrArg Subtype.val h)
    have hD : d = ![d'.val] := funext fun i => by fin_cases i; rfl
    have hE : e = ![e'.val] := funext fun i => by fin_cases i; rfl
    rw [hD, hE] at htest
    have ht (p : Mixed M k r) (hp : p ∈ (Bounded.fibreSet B a).carrier) :=
      (fibreBoundsTests_iff B a d' e' p.1 p.2).mp
        (htest (mixedValues p) ⟨fun i => (p.1 i).property, fun j => (p.2 j).property⟩) hp
    exact ⟨a, ⟨⟨GammaThresholdGeometry.vfGamma d' hd', fun p hp => (ht p hp).1⟩,
      ⟨GammaThresholdGeometry.vfGamma e' he', fun p hp j => Bounded.gamma_of_labelBound rfl ((ht p hp).2 j)⟩⟩, rfl⟩

private def labelCoordinateRelation {r : ℕ} (B : DefSet (rawMixedSpace (M := M) (l + k) r) A)
    (j : Fin r) : Set ((Fin (l + k) → M) × M) :=
  {p | ∃ t : Fin r → M, Sum.elim p.1 t ∈ (rawMixedSpace (M := M) (l + k) r).preimage B.carrier ∧ t j = p.2}

omit [M ⊨ Axioms.ACVF] in
private theorem labelCoordinateRelation_definable {r : ℕ}
    (B : DefSet (rawMixedSpace (M := M) (l + k) r) A) (j : Fin r) :
    RawClosure.Tuple.RelationDefinable A (labelCoordinateRelation B j) := by
  have hB : A.Definable LRV ((rawMixedSpace (M := M) (l + k) r).preimage B.carrier) := B.definable
  exact (hB.preimage_comp (Sum.map Sum.inl id)).inter
    ((Set.DefinableFun.proj LRV (i := Sum.inr j)).ofPred_eq
      (Set.DefinableFun.proj LRV (i := Sum.inl (Sum.inr 0)))) |>.exists_of_finite

private theorem labelCoordinateRelation_image {r : ℕ}
    (B : DefSet (rawMixedSpace (M := M) (l + k) r) A) (j : Fin r)
    (a : Fin l → VF M) (x : Fin k → VF M) :
    {u | (vfValues (Fin.append a x), u) ∈ labelCoordinateRelation B j} =
      (fun t => (t j).val) '' {t | (x, t) ∈ (Bounded.fibreSet B a).carrier} := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨_, ⟨v, hv⟩⟩ := ht.1
    change rvValues v = t at hv
    refine ⟨v, (mem_mixedPreimageU1 B.carrier (Fin.append a x, v)).mp ?_, congrFun hv j⟩
    change Sum.elim (vfValues (Fin.append a x)) (rvValues v) ∈ _
    rwa [hv]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rvValues t, (mem_mixedPreimageU1 B.carrier (Fin.append a x, t)).mpr ht, rfl⟩

/-- Each coordinate projection of a fixed VF point's label fibre has a prescribed finite bound. -/
def FibreLabelBound {r : ℕ} (B : DefSet (rawMixedSpace (M := M) (l + k) r) A)
    (N : Fin r → ℕ) (a : Fin l → VF M) : Prop :=
  ∀ x : Fin k → VF M, ∀ j : Fin r,
    vfValues (Fin.append a x) ∉ RawClosure.Tuple.HasMore (labelCoordinateRelation B j) (N j)

/-- The locus of the finite coordinate bounds on the labels of every VF point in a fibre. -/
theorem fibreLabelBound_definable (S : Setting M) {r : ℕ}
    (B : DefSet (rawMixedSpace (M := M) (l + k) r) (S.C.base : Set M)) (N : Fin r → ℕ) :
    (S.C.base : Set M).Definable LRV (vfValues '' {a | FibreLabelBound B N a}) := by
  let A : Set M := S.C.base
  let π : Fin (l + k) → Fin l ⊕ Fin k := Fin.addCases Sum.inl Sum.inr
  have hRest (j : Fin r) : A.Definable LRV
      {z : Fin l ⊕ Fin k → M | z ∘ π ∉ RawClosure.Tuple.HasMore (labelCoordinateRelation B j) (N j)} :=
    ((RawClosure.Tuple.hasMore_definable A _ (labelCoordinateRelation_definable B j) (N j)).preimage_comp π).compl
  have hQ := (((vfRawUniverse_definable A k).preimage_comp (Sum.inr : Fin k → Fin l ⊕ Fin k)).himp
    (Set.definable_iInter_of_finite hRest)).forall_of_finite
  have hA := (vfRawUniverse_definable A l).inter hQ
  have hJoin (a : Fin l → VF M) (x : Fin k → VF M) :
      Sum.elim (vfValues a) (vfValues x) ∘ π = vfValues (Fin.append a x) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [π, vfValues, Function.comp_apply, Fin.addCases_left, Sum.elim_inl, Fin.append_left]
    · simp only [π, vfValues, Function.comp_apply, Fin.addCases_right, Sum.elim_inr, Fin.append_right]
  convert hA using 1
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i => (a i).property, ?_⟩
    intro x hx
    let x' : Fin k → VF M := fun i => ⟨x i, hx i⟩
    have hRewrite : Sum.elim (vfValues a) x ∘ π = vfValues (Fin.append a x') := hJoin a x'
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq, hRewrite] using ha x'
  · rintro ⟨hz, h⟩
    let a : Fin l → VF M := fun i => ⟨z i, hz i⟩
    refine ⟨a, fun x j => ?_, rfl⟩
    have h' := Set.mem_iInter.mp (h (vfValues x) (fun i => (x i).property)) j
    change Sum.elim (vfValues a) (vfValues x) ∘ π ∉ _ at h'
    rwa [hJoin] at h'

private theorem finite_of_fibreLabelBound {r : ℕ}
    {B : DefSet (rawMixedSpace (M := M) (l + k) r) A} {N : Fin r → ℕ} {a : Fin l → VF M}
    (h : FibreLabelBound B N a) (x : Fin k → VF M) :
    {t | (x, t) ∈ (Bounded.fibreSet B a).carrier}.Finite := by
  let T := {t : Fin r → RVInfinity M | (x, t) ∈ (Bounded.fibreSet B a).carrier}
  have hfin (j : Fin r) : ((fun t : Fin r → RVInfinity M => (t j).val) '' T).Finite := by
    exact Eq.mp (congrArg Set.Finite (labelCoordinateRelation_image B j a x))
      (RawClosure.no_inj_iff_finite_ncard_le
        (s := {u | (vfValues (Fin.append a x), u) ∈ labelCoordinateRelation B j}) (k := N j)
        |>.mp (h x j)).1
  have hR (j : Fin r) : ((fun t : Fin r → RVInfinity M => t j) '' T).Finite := by
    apply (hfin j).of_injOn (f := Subtype.val) _ (fun _ _ _ _ he => Subtype.ext he)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  exact (Set.Finite.pi' hR).subset (fun t ht j => ⟨t, ht, rfl⟩)

private theorem exists_fibreLabelBound (S : Setting M) {r : ℕ}
    (B : DefSet (rawMixedSpace (M := M) (l + k) r) (S.C.base : Set M)) (a : Fin l → VF M)
    (hfin : ∀ x : Fin k → VF M, {t | (x, t) ∈ (Bounded.fibreSet B a).carrier}.Finite) :
    ∃ N : Fin r → ℕ, FibreLabelBound B N a := by
  let A := Bounded.adjoinPt (S.C.base : Set M) a
  let D : Set (Fin (l + k) → M) := {z | (∀ i, iVF (z i)) ∧ ∀ i, z (Fin.castAdd k i) = (a i).val}
  have hD : A.Definable LRV D := by
    apply (vfRawUniverse_definable A (l + k)).inter
    change A.Definable LRV {z : Fin (l + k) → M | ∀ i, z (Fin.castAdd k i) = (a i).val}
    simp only [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite (fun i => (Set.DefinableFun.proj LRV).ofPred_eq
      (LRV.definableFun_const _ (Or.inr (Set.mem_range_self i) : (a i).val ∈ A)))
  have hN (j : Fin r) : ∃ N : ℕ, ∀ x : Fin k → VF M,
      vfValues (Fin.append a x) ∉ RawClosure.Tuple.HasMore (labelCoordinateRelation B j) N := by
    have hrel : RawClosure.Tuple.RelationDefinable A (labelCoordinateRelation B j) :=
      (labelCoordinateRelation_definable B j).mono Set.subset_union_left
    obtain ⟨N, hN⟩ := RawClosure.Tuple.uniform_finite_rows S.C.saturated A
      (Bounded.adjoinPt_small a S.C.uncountable S.C.small) D hD _ hrel (fun z hz => by
        let x : Fin k → VF M := fun i => ⟨z (Fin.natAdd l i), hz.1 _⟩
        have he : z = vfValues (Fin.append a x) := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa only [vfValues, Fin.append_left] using hz.2 j
          · simp only [vfValues, Fin.append_right, x]
        rw [he, labelCoordinateRelation_image B j a x]
        exact (hfin x).image _)
    refine ⟨N, fun x => RawClosure.no_inj_iff_finite_ncard_le.mpr (hN _ ?_)⟩
    exact ⟨fun i => (Fin.append a x i).property, fun i => by simp only [vfValues, Fin.append_left]⟩
  choose N hN using hN
  exact ⟨N, fun x j => hN j x⟩

/-- Every proper fibre of a definable family belongs to a definable locus of proper fibres. -/
theorem exists_properAt_locus (S : Setting M)
    (X : Bounded.GObj (M := M) (S.C.base : Set M) (l + k)) (a : Fin l → VF M)
    (ha : X.ProperAt a) :
    ∃ U : Set (Fin l → VF M), (S.C.base : Set M).Definable LRV (vfValues '' U) ∧
      a ∈ U ∧ ∀ b ∈ U, X.ProperAt b := by
  obtain ⟨N, hN⟩ := exists_fibreLabelBound S X.carrier a ha.finiteRV
  let U := {b | FibreInvariance X b ∧
    (VFBounded (Bounded.fibreSet X.carrier b).carrier ∧ RVSupportDoublyBounded (Bounded.fibreSet X.carrier b).carrier) ∧
    FibreLabelBound X.carrier N b}
  refine ⟨U, ?_, ⟨fibreInvariance_of_properAt ha, ⟨ha.proper.vfBounded, ha.proper.rvBounded⟩, hN⟩, ?_⟩
  · convert (fibreInvariance_definable X).inter
      ((fibreBounds_definableU1 X.carrier).inter (fibreLabelBound_definable S X.carrier N)) using 1
    change vfValues '' ({b | FibreInvariance X b} ∩
      ({b | VFBounded (Bounded.fibreSet X.carrier b).carrier ∧
        RVSupportDoublyBounded (Bounded.fibreSet X.carrier b).carrier} ∩
        {b | FibreLabelBound X.carrier N b})) = _
    rw [Set.image_inter vfValues_injective, Set.image_inter vfValues_injective]
  · rintro b ⟨hInv, ⟨hVF, hRV⟩, hLabel⟩
    exact properAt_of_fibreInvarianceU1 S X b hInv hVF hRV (finite_of_fibreLabelBound hLabel)

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.properAt_of_fibreInvarianceU1
#print axioms FourierSection5.Bdd.fibreInvariance_definable
#print axioms FourierSection5.Bdd.fibreBounds_definableU1
#print axioms FourierSection5.Bdd.fibreLabelBound_definable
#print axioms FourierSection5.Bdd.exists_properAt_locus
