import FourierSection2.BoundedRing
import «section 7».Theorem726
import «section 7».LiftProducts
import «section 7».ProgramContractions
import «section 4».Section
import «section 4».RESOrdinaryResidueTrace
import «section 4».FieldAffineLocalizationNontrivial
import «section 2».SmallVFGeneratedBase
import «section 6».RVLabelTranslationHomeomorphisms
import «section 6».RVLabelSelection
import «section 6».DiamondGroupoidMaps
import «section 6».ApertureCore

/-!
# `KRC^⋄ ≠ 0` (Proposition)

**Proposition.** `𝐜₀ 𝐨₀` is not nilpotent in `K μ_Γ VF^⋄[*]`; hence `KRC^⋄ ≠ 0`.

The proof:

* Base change (`BoundedRing.baseChange`) to a small elementary substructure `C ⊇ S`
  (downward Löwenheim–Skolem). By `elementaryVFGeneratedFieldBase`, `C` has a `VF` field base
  with representatives of its `RV` elements, so diamond's Theorem 7.26 applies over `C`.
* Theorem 7.26 (`theorem_7_26_graded`), the bounded evaluation `E_b` on the relative annular
  quotient (`RelativeAnnularQuotient.evaluation`), and the residue trace
  (`RESOrdinaryResidueTrace.reducedTrace`) give a ring map
  `resTrace : K μ_Γ VF^⋄[*](C) → K(ACF, residue field)`, the pure-field definable Grothendieck ring.
* `𝔐 = 𝔬(0, 0)` is isomorphic to the lift of the degree-one point chart (translate by `1`, then
  drop the labels), and `v⁻¹(0)` to the lift of the torus chart (drop the labels). So
  `resTrace 𝐨₀ = 1` and `resTrace 𝐜₀ = [𝔸]`, and `resTrace (𝐜₀ 𝐨₀) = [𝔸]`.
* `[𝔸]` is not nilpotent: `[𝔸]ⁿ ([𝔸] - 1) ≠ 0` (hilbert-mathlib, by finite-field point counts).
* A degree twist by `w` with `w² [𝔸] = 1` (`BoundedAlgebra.TwistRing`) sends `u` to `1`, so
  `KRC^⋄ = K ⧸ (u - 1)` maps to a nonzero ring.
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
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing
open SpecialTransformations.Section4.ResiduePurity

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-! ### The change of unit -/

section Unit

variable (T : LRV.Substructure M) (hsmall : Cardinal.mk (T : Set M) < κ)
variable (hΓ : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M))

include hκ hs hv hsmall hΓ in
/-- The point with form `0` is isomorphic to diamond's unit object (the lift of the unit chart). -/
theorem point_iso_unitObj :
    Isomorphic G (pointObject hc (T : Set M))
      (DiamondIntegral.Section7.Theorem726.unitObj G h00 hc hκ hs hv T hsmall hΓ) := by
  refine DiamondIntegral.Section7.LiftProducts.relabel_isomorphic (G := G) h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ _ _ (Equiv.refl (Fin 0)) ?_ ?_
  · intro x t
    refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
    refine (DiamondIntegral.Section7.LiftProducts.mem_rvLift_strict hc h00 _ x _).mpr
      ⟨Fin.elim0, Set.mem_univ _, funext fun i => (Nat.not_lt_zero _ i.2).elim,
        funext fun i => i.elim0⟩
  · intro x t hA hB
    rfl

/-- The ring map `K μ_Γ VF^⋄[*](T) → K μVF^◇[*]` to diamond's presentation (same generators,
isomorphic units). -/
def toKVF : KD hc G (T : Set M) →+* DiamondIntegral.Section7.Theorem726.KVF G h00 hc hκ hs hv T hsmall hΓ :=
  DiamondIntegral.Section7.DiamondRing.lift
    { value := fun _ A => ringClass G hc (DiamondIntegral.Section7.Theorem726.unitObj G h00 hc hκ hs hv T hsmall hΓ) A
      unit := (ringClass_iso G hc _ (point_iso_unitObj G h00 hc hκ hs hv T hsmall hΓ)).trans
        (ringClass_one G hc _)
      product := fun _ _ A B => ringClass_product G hc _ A B
      iso := fun _ A B h => ringClass_iso G hc _ h
      empty := fun k => ringClass_empty G hc _ k
      scissor := fun _ U X hX hP => ringClass_scissor G hc _ U X hX hP }

theorem toKVF_cls {n : ℕ} (A : VFObject (M := M) (T : Set M) n) :
    toKVF G h00 hc hκ hs hv T hsmall hΓ (cls hc A) =
      ringClass G hc (DiamondIntegral.Section7.Theorem726.unitObj G h00 hc hκ hs hv T hsmall hΓ) A :=
  lift_ringClass _ A

end Unit

/-! ### The residue trace -/

section Trace

variable (T : LRV.Substructure M) (hsmall : Cardinal.mk (T : Set M) < κ)
variable (hΓ : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M))
variable (B₀ : VFGeneratedFieldBase T) (hntB : ∃ x : B₀.field, x ≠ 0 ∧ Valued.v x.val ≠ 1)

include hκ in
theorem gammaSmall_BT : Cardinal.mk (DiamondIntegral.Section7.LiftClasses.BT T).gamma < κ := by
  simpa using Cardinal.aleph0_pos.trans hκ

/-- **The residue trace** `K μ_Γ VF^⋄[*](T) → K(ACF)` over the residue field: Theorem 7.26, the
bounded evaluation `E_b`, and the residue trace of `RES`. -/
def resTrace [Infinite (ModelResidue M)] : KD hc G (T : Set M) →+* DiamondIntegral.Section4.FieldDefinableRing.Ring (ModelResidue M) :=
  (DiamondIntegral.Section4.RESOrdinaryResidueTrace.reducedTrace hc (DiamondIntegral.Section7.LiftClasses.BT T)).comp
    ((DiamondIntegral.Section4.RelativeAnnularQuotient.evaluation hc h00 DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
        hκ.le hs (DiamondIntegral.Section7.LiftClasses.BT T) hsmall (gammaSmall_BT hκ T) hΓ
        DiamondIntegral.Section4.EulerKind.bounded).comp
      ((DiamondIntegral.Section7.Theorem726.theorem_7_26_graded G h00 hc hκ hs hv T hsmall hΓ B₀ hntB).toRingHom.comp
        (toKVF G h00 hc hκ hs hv T hsmall hΓ)))

/-- The graded form of Theorem 7.26 on the lift of a chart object. -/
theorem graded_liftOf {k : ℕ} (a : DiamondIntegral.Section7.BoundedClasses.Obj (DiamondIntegral.Section7.LiftClasses.BT T) k) :
    DiamondIntegral.Section7.Theorem726.theorem_7_26_graded G h00 hc hκ hs hv T hsmall hΓ B₀ hntB
        (ringClass G hc (DiamondIntegral.Section7.Theorem726.unitObj G h00 hc hκ hs hv T hsmall hΓ)
          (DiamondIntegral.Section7.Theorem726.liftOf G h00 hc hκ hs hv T hsmall hΓ a)) =
      DiamondIntegral.Section4.RelativeAnnularQuotient.quotient (DiamondIntegral.Section7.LiftClasses.BT T)
        (DiamondIntegral.Section4.RVBoundedRing.objectClass a) := by
  change Ideal.quotEquivOfEq (DiamondIntegral.Section4.RelativeAnnularConverse.ideal_eq_manuscriptIdeal
      (B := DiamondIntegral.Section7.LiftClasses.BT T)).symm
    (DiamondIntegral.Section7.Theorem726.integralRing G h00 hc hκ hs hv T hsmall hΓ B₀ hntB _ _
      (ringClass G hc _ _)) = _
  rw [DiamondIntegral.Section7.Theorem726.integralRing_ringClass, DiamondIntegral.Section7.Theorem726.intQ_lift,
    Ideal.quotEquivOfEq_mk]
  rfl

/-- The residue trace on the lift of a `RES` chart is the residue trace of the chart. -/
theorem resTrace_liftRES [Infinite (ModelResidue M)] {k : ℕ} (a : DiamondIntegral.Section4.RVMeasuredCharts.RESChart
      (DiamondIntegral.Section7.LiftClasses.BT T) k) :
    resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB
        (cls hc (DiamondIntegral.Section7.Theorem726.liftOf G h00 hc hκ hs hv T hsmall hΓ
          (DiamondIntegral.Section4.RVBoundedCharts.ofRES a))) =
      DiamondIntegral.Section4.RESOrdinaryResidueTrace.reducedTrace hc (DiamondIntegral.Section7.LiftClasses.BT T)
        (DiamondIntegral.Section4.RESOrdinaryReduction.quotient _
          (DiamondIntegral.Section4.RESOrdinaryRing.objectClass a)) := by
  simp only [resTrace, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, toKVF_cls,
    graded_liftOf]
  rw [← DiamondIntegral.Section4.RVBoundedMaps.ofRES_class, DiamondIntegral.Section4.RelativeAnnularQuotient.evaluation_res,
    DiamondIntegral.Section4.RESOrdinaryReduction.forget_objectClass]

end Trace

/-! ### Isomorphisms of degree-one objects -/

section Isos

variable {S : Set M} (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include h00 hκ hs hv hsmall hΓ in
/-- **Dropping labels.** If every point of an object `L` of degree `1` with form `0` is determined
by its `VF`-coordinate, and the `VF`-coordinates of `L` form the set `X`, then `L` is isomorphic
to `(X, 0)`. -/
theorem labelDrop_iso (L : VFObject (M := M) S 1) (X : DefSet (rawMixedSpace (M := M) 1 0) S)
    (hP : ProperInvariant S X.carrier)
    (hmem : ∀ p ∈ L.carrier.carrier, (p.1, (Fin.elim0 : Fin 0 → RVInfinity M)) ∈ X.carrier)
    (hinj : ∀ p ∈ L.carrier.carrier, ∀ q ∈ L.carrier.carrier, p.1 = q.1 → p = q)
    (hsurj : ∀ x : Fin 1 → VF M, (x, (Fin.elim0 : Fin 0 → RVInfinity M)) ∈ X.carrier →
      ∃ t, (x, t) ∈ L.carrier.carrier)
    (hform : ∀ p : L.carrier, gammaMapValue L.form p = 1) :
    Isomorphic G L (formZeroObject hc X hP) := by
  have hcod : ∀ a : L.carrier,
      ((selectRVLabelsMap L.carrier (Fin.elim0 : Fin 0 → Fin L.labels)) a).val ∈ X.carrier := by
    intro a
    have he : ((a.val.1, a.val.2 ∘ (Fin.elim0 : Fin 0 → Fin L.labels)) : Mixed M 1 0) =
        (a.val.1, Fin.elim0) := Prod.ext rfl (funext fun i : Fin 0 => i.elim0)
    show ((a.val.1, a.val.2 ∘ (Fin.elim0 : Fin 0 → Fin L.labels)) : Mixed M 1 0) ∈ X.carrier
    rw [he]
    exact hmem a.val a.property
  let f : Map L.carrier (formZeroObject hc X hP).carrier :=
    (selectRVLabelsMap L.carrier (Fin.elim0 : Fin 0 → Fin L.labels)).corestrict hcod
  have hVF : ∀ p : L.carrier, (f p).val.1 = p.val.1 := fun _ => rfl
  have hLab : ∀ p p' : L.carrier, p.val.2 = p'.val.2 → (f p).val.2 = (f p').val.2 :=
    fun _ _ _ => funext fun i => i.elim0
  have hbij : Function.Bijective f := by
    constructor
    · intro p q hpq
      exact Subtype.ext (hinj p.val p.property q.val q.property
        ((hVF p).symm.trans ((congrArg (fun z : (formZeroObject hc X hP).carrier => z.val.1) hpq).trans (hVF q))))
    · intro y
      have hy : (y.val.1, (Fin.elim0 : Fin 0 → RVInfinity M)) ∈ X.carrier := by
        have he : (y.val : Mixed M 1 0) = (y.val.1, Fin.elim0) :=
          Prod.ext rfl (funext fun i : Fin 0 => i.elim0)
        rw [← he]
        exact y.property
      obtain ⟨t, ht⟩ := hsurj y.val.1 hy
      refine ⟨⟨(y.val.1, t), ht⟩, Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))⟩
  have homeo := DiamondIntegral.Section7.ProgramContractions.labelMap_home (G := G) h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ f L.proper hP hbij hVF hLab
  obtain ⟨K, -⟩ := DiamondIntegral.Section6.DiamondGroupoid.morphism_of_step (G := G) h00 hc hs hsmall f homeo
    (Or.inr ⟨0, vfUnaryRelativeAt_degree_one f⟩) (fun p _ => by
      obtain ⟨Lm, hL, hdet⟩ := DiamondIntegral.Section7.ProgramContractions.labelMap_unit hv f L.proper hVF hLab p
      refine ⟨Lm, hL, ?_⟩
      rw [hdet, hform p]
      change vfValue (1 : VF M) = ((1 : Gamma M) / 1).val
      rw [div_one]
      exact Values.vf_value_one)
  exact ⟨K⟩

end Isos


/-! ### The translation `𝔐 → 1 + 𝔐` -/

section Translation

variable {S : Set M} (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

/-- The constant tuple `1`. -/
def oneTuple : Fin 1 → VF M := fun _ => 1

/-- The constant displacement `1` on `𝔐`. -/
def shiftOne : Map (openDiscDefSet (gammaNamed_one hc S))
    (DefSet.univ (rawVFSpace (M := M) 1) S) :=
  Map.ofCodes _ (fun _ => oneTuple) (fun _ _ => SpecialTransformations.Milestone0.Transfer.iVFOne)
    (fun _ => (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfOne)).comp
      (show S.DefinableMap LRV (fun _ : (rawMixedSpace (M := M) 1 0).Index → M => Fin.elim0) from
        fun j => j.elim0))
    (fun _ => ⟨oneTuple, rfl⟩)
    (fun _ => vfValues_injective ((vfValues_decode _).trans rfl))

theorem shiftOne_val (p : (openDiscDefSet (gammaNamed_one hc S)).carrier) :
    (shiftOne hc p).val = oneTuple := rfl

theorem shiftOne_const : ∀ p z : (openDiscDefSet (gammaNamed_one hc S)).carrier,
    p.val.2 = z.val.2 → shiftOne hc p = shiftOne hc z := fun _ _ _ => rfl

/-- `1 + 𝔐 = rv⁻¹(1)`, the image of the translation. -/
def shiftedDisc : DefSet (rawMixedSpace (M := M) 1 0) S :=
  (rvLabelTranslationMap (shiftOne hc (S := S))).image

theorem vfValue_one : vfValue (1 : VF M) = (1 : Gamma M).val := Values.vf_value_one

theorem mem_shiftedDisc (p : Mixed M 1 0) :
    p ∈ (shiftedDisc hc (S := S)).carrier ↔ (1 : Gamma M).val < vfValue (p.1 0 - 1) := by
  constructor
  · rintro ⟨q, rfl⟩
    have hq : (1 : Gamma M).val < vfValue (q.val.1 0) := q.property
    change (1 : Gamma M).val < vfValue ((q.val.1 0 + 1) - 1)
    rwa [add_sub_cancel_right]
  · intro hp
    let q : (openDiscDefSet (gammaNamed_one hc S)).carrier := ⟨(fun _ => p.1 0 - 1, p.2), hp⟩
    refine ⟨q, Prod.ext (funext fun i => ?_) rfl⟩
    rw [Subsingleton.elim i 0]
    change (p.1 0 - 1) + 1 = p.1 0
    rw [sub_add_cancel]

theorem one_ne_zero_vf : (1 : VF M) ≠ 0 := by
  intro h
  have h1 : vfValue (1 : VF M) = Values.infinity := by rw [h, value_zero]
  exact (1 : Gamma M).property (vfValue_one.symm.trans h1)

/-- The points of `1 + 𝔐` are those with `rv x = rv 1`. -/
theorem mem_shiftedDisc_rv (p : Mixed M 1 0) :
    p ∈ (shiftedDisc hc (S := S)).carrier ↔ rv M (p.1 0) = rv M 1 := by
  rw [mem_shiftedDisc, rv_eq_iff_value_close one_ne_zero_vf, vfValue_one]

theorem shiftedDisc_bounded : VFBounded (shiftedDisc hc (S := S)).carrier := by
  refine ⟨1, fun p hp i => ?_⟩
  rw [Subsingleton.elim i 0]
  have h := (mem_shiftedDisc_rv hc p).mp hp
  have hv' : vfValue (p.1 0) = vfValue (1 : VF M) := congrArg Values.vrv h
  rw [hv', vfValue_one]

include h00 hκ hs hv in
theorem shiftedDisc_proper : ProperInvariant S (shiftedDisc hc (S := S)).carrier :=
  rvLabelTranslation_image_proper (shiftOne hc) (shiftOne_const hc) h00 hc hκ hs hv
    (openDisc_proper (gammaNamed_one hc S)) (shiftedDisc_bounded hc)

include hsmall hΓ in
/-- **`(𝔐, 0) ≅ (1 + 𝔐, 0)`** by the translation `x ↦ x + 1`. -/
theorem openDisc_iso_shifted :
    Isomorphic G (openDiscObject hc (gammaNamed_one hc S))
      (formZeroObject hc (shiftedDisc hc) (shiftedDisc_proper G h00 hc hκ hs hv)) := by
  have homeo := rvLabelTranslation_properHomeomorphism (G := G) (shiftOne hc) (shiftOne_const hc) h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ
    (openDisc_proper (gammaNamed_one hc S)) (shiftedDisc_bounded hc)
  obtain ⟨K, -⟩ := DiamondIntegral.Section6.DiamondGroupoid.morphism_of_step (G := G) h00 hc hs hsmall
    (A := openDiscObject hc (gammaNamed_one hc S))
    (B := formZeroObject hc (shiftedDisc hc) (shiftedDisc_proper G h00 hc hκ hs hv))
    (rvLabelTranslation (shiftOne hc)) homeo
    (Or.inr ⟨0, vfUnaryRelativeAt_degree_one _⟩) (fun p _ => by
      obtain ⟨Lm, hL, hdet⟩ := rvLabelTranslation_unit_derivative (G := G) (shiftOne hc) (shiftOne_const hc)
        (openDisc_proper (gammaNamed_one hc S)) hv p
      refine ⟨Lm, hL, ?_⟩
      rw [hdet]
      change _ = ((1 : Gamma M) / 1).val
      rw [div_one]
      exact vfValue_one)
  exact ⟨K⟩

end Translation

/-! ### Non-nilpotence and `KRC^⋄ ≠ 0` -/

section Main

variable (T : LRV.Substructure M) (hsmall : Cardinal.mk (T : Set M) < κ)
variable (hΓ : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M))
variable (B₀ : VFGeneratedFieldBase T) (hntB : ∃ x : B₀.field, x ≠ 0 ∧ Valued.v x.val ≠ 1)
variable [Infinite (ModelResidue M)]

/-- The point chart and the torus chart over `T`. -/
abbrev pointRES := DiamondIntegral.Section4.RESFibreObjects.point (DiamondIntegral.Section7.LiftClasses.BT T)
abbrev torusRES := DiamondIntegral.Section4.RESFibreObjects.torus (DiamondIntegral.Section7.LiftClasses.BT T)

omit [Infinite (ModelResidue M)] in
/-- Membership in the lift of a chart object. -/
theorem mem_liftOf {k : ℕ} (a : DiamondIntegral.Section4.RVBoundedCharts.BoundedChart
      (DiamondIntegral.Section7.LiftClasses.BT T) k) (x : Fin k → VF M)
    (t : Fin (a.toChart.arity + a.toChart.arity) → RVInfinity M) :
    (x, t) ∈ (DiamondIntegral.Section7.Theorem726.liftOf G h00 hc hκ hs hv T hsmall hΓ a).carrier.carrier ↔
      ∃ u ∈ a.toChart.domain, rvValues t = DiamondIntegral.Section7.StrictCharts.encode u ∧
        a.toChart.coordinate u = rvValues (SpecialTransformations.Section4.tupleRV x) :=
  DiamondIntegral.Section7.LiftProducts.mem_rvLift_strict hc h00 a.toChart x t

/-- The code `1` of the point chart. -/
abbrev oneCode : GammaParameters.Code (M := M) :=
  ⟨1, (DiamondIntegral.Section4.GammaRVLifts.unit_nonzero_code 1).2⟩

omit [Infinite (ModelResidue M)] in
theorem rv_eq_one_iff_raw {x : VF M} :
    GammaParameters.raw (oneCode (M := M)) = (rv M x).val ↔ rv M x = rv M 1 := by
  have h1 : (rv M (1 : VF M)).val = GammaParameters.raw (oneCode (M := M)) :=
    congrArg Subtype.val (RVOperations.rv_one (M := M))
  constructor
  · intro h
    exact Subtype.ext (h.symm.trans h1.symm)
  · intro h
    exact h1.symm.trans (congrArg Subtype.val h).symm

omit [Infinite (ModelResidue M)] in
/-- The lift of the point chart: `(1 + 𝔐) × {one label}`. -/
theorem mem_lift_point (x : Fin 1 → VF M) (t : Fin (1 + 1) → RVInfinity M) :
    (x, t) ∈ (DiamondIntegral.Section7.Theorem726.liftOf G h00 hc hκ hs hv T hsmall hΓ
        (DiamondIntegral.Section4.RVBoundedCharts.ofRES (pointRES T))).carrier.carrier ↔
      rvValues t = DiamondIntegral.Section7.StrictCharts.encode
          (![GammaParameters.raw (oneCode (M := M))] : Fin 1 → M) ∧ rv M (x 0) = rv M 1 := by
  refine (mem_liftOf G h00 hc hκ hs hv T hsmall hΓ
    (DiamondIntegral.Section4.RVBoundedCharts.ofRES (pointRES T)) x t).trans ?_
  constructor
  · rintro ⟨u, hu, he, hcoord⟩
    have hu' : u = ![GammaParameters.raw (oneCode (M := M))] := hu
    subst hu'
    exact ⟨he, rv_eq_one_iff_raw.mp (congrFun hcoord 0)⟩
  · rintro ⟨he, hrv⟩
    refine ⟨![GammaParameters.raw (oneCode (M := M))], rfl, he, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact rv_eq_one_iff_raw.mpr hrv

omit [Infinite (ModelResidue M)] in
/-- The lift of the torus chart: `{(x, label of rv x) | v(x) = 0}`. -/
theorem mem_lift_torus (x : Fin 1 → VF M) (t : Fin (1 + 1) → RVInfinity M) :
    (x, t) ∈ (DiamondIntegral.Section7.Theorem726.liftOf G h00 hc hκ hs hv T hsmall hΓ
        (DiamondIntegral.Section4.RVBoundedCharts.ofRES (torusRES T))).carrier.carrier ↔
      rvValues t = DiamondIntegral.Section7.StrictCharts.encode
          (rvValues (SpecialTransformations.Section4.tupleRV x)) ∧ vfValue (x 0) = (1 : Gamma M).val := by
  refine (mem_liftOf G h00 hc hκ hs hv T hsmall hΓ
    (DiamondIntegral.Section4.RVBoundedCharts.ofRES (torusRES T)) x t).trans ?_
  constructor
  · rintro ⟨u, hu, he, hcoord⟩
    have hcoord' : u = rvValues (SpecialTransformations.Section4.tupleRV x) := hcoord
    subst hcoord'
    refine ⟨he, ?_⟩
    have hu' : GammaParameters.Proper (rvValues (SpecialTransformations.Section4.tupleRV x)) ∧
        GammaParameters.codeValue (rv M (x 0)).val = 1 := hu
    have hnz : GammaParameters.NonzeroRV (rv M (x 0)).val := hu'.1 0
    have h := hu'.2
    rw [GammaParameters.codeValue, dif_pos hnz] at h
    exact congrArg Subtype.val h
  · rintro ⟨he, hxv⟩
    have hx0 : x 0 ≠ 0 := by
      intro h0
      rw [h0, value_zero] at hxv
      exact (1 : Gamma M).property hxv.symm
    have hnz : GammaParameters.NonzeroRV (rv M (x 0)).val :=
      ⟨(rv M (x 0)).property, fun h0 => hx0 ((CanonicalRV.encodedRv_zero_iff _).mp h0)⟩
    refine ⟨rvValues (SpecialTransformations.Section4.tupleRV x), ?_, he, rfl⟩
    have hprop : GammaParameters.Proper (rvValues (SpecialTransformations.Section4.tupleRV x)) :=
      fun i => by rw [Subsingleton.elim i 0]; exact hnz
    refine (show GammaParameters.Proper (rvValues (SpecialTransformations.Section4.tupleRV x)) ∧
        GammaParameters.codeValue (rv M (x 0)).val = 1 from ⟨hprop, ?_⟩)
    rw [GammaParameters.codeValue, dif_pos hnz]
    exact Subtype.ext hxv

omit [Infinite (ModelResidue M)] in
/-- A tuple of labels with given nonzero `RV` codes. -/
theorem exists_labels {m : ℕ} (z : Fin m → M) (hz : ∀ i, GammaParameters.NonzeroRV (z i)) :
    ∃ t : Fin m → RVInfinity M, rvValues t = z :=
  ⟨fun i => ⟨z i, (hz i).1⟩, rfl⟩

omit [Infinite (ModelResidue M)] in
theorem openDisc_iso_point :
    Isomorphic G (openDiscObject hc (gammaNamed_one hc (T : Set M)))
      (DiamondIntegral.Section7.Theorem726.liftOf G h00 hc hκ hs hv T hsmall hΓ
        (DiamondIntegral.Section4.RVBoundedCharts.ofRES (pointRES T))) := by
  have hE := DiamondIntegral.Section6.DiamondGroupoid.isomorphic_equivalence (G := G) (S := (T : Set M)) (n := 1)
    h00 hc hκ.le hs hsmall hv
  refine hE.trans (openDisc_iso_shifted G h00 hc hκ hs hv hsmall hΓ) (hE.symm ?_)
  refine labelDrop_iso G h00 hc hκ hs hv hsmall hΓ _ (shiftedDisc hc)
    (shiftedDisc_proper G h00 hc hκ hs hv) ?_ ?_ ?_ ?_
  · intro p hp
    exact (mem_shiftedDisc_rv hc _).mpr ((mem_lift_point G h00 hc hκ hs hv T hsmall hΓ p.1 p.2).mp hp).2
  · intro p hp q hq hpq
    have h1 := ((mem_lift_point G h00 hc hκ hs hv T hsmall hΓ p.1 p.2).mp hp).1
    have h2 := ((mem_lift_point G h00 hc hκ hs hv T hsmall hΓ q.1 q.2).mp hq).1
    exact Prod.ext hpq (rvValues_injective (h1.trans h2.symm))
  · intro x hx
    have hrv := (mem_shiftedDisc_rv hc _).mp hx
    have hu0 : (![GammaParameters.raw (oneCode (M := M))] : Fin 1 → M) ∈
        GammaParameters.sortedUniverse (fun _ : Fin 1 => SortTag.rv) := by
      intro i
      rw [Subsingleton.elim i 0]
      exact GammaParameters.raw_rv (oneCode (M := M))
    obtain ⟨t, ht⟩ := exists_labels _ (DiamondIntegral.Section7.StrictCharts.encode_nonzero hu0)
    exact ⟨t, (mem_lift_point G h00 hc hκ hs hv T hsmall hΓ x t).mpr ⟨ht, hrv⟩⟩
  · intro p
    rfl

omit [Infinite (ModelResidue M)] in
theorem sphere_iso_torus :
    Isomorphic G (sphereObject hc (gammaNamed_one hc (T : Set M)))
      (DiamondIntegral.Section7.Theorem726.liftOf G h00 hc hκ hs hv T hsmall hΓ
        (DiamondIntegral.Section4.RVBoundedCharts.ofRES (torusRES T))) := by
  have hE := DiamondIntegral.Section6.DiamondGroupoid.isomorphic_equivalence (G := G) (S := (T : Set M)) (n := 1)
    h00 hc hκ.le hs hsmall hv
  refine hE.symm ?_
  refine labelDrop_iso G h00 hc hκ hs hv hsmall hΓ _ (sphereDefSet (gammaNamed_one hc (T : Set M)))
    (sphere_proper (gammaNamed_one hc (T : Set M))) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((mem_lift_torus G h00 hc hκ hs hv T hsmall hΓ p.1 p.2).mp hp).2
  · intro p hp q hq hpq
    have h1 := ((mem_lift_torus G h00 hc hκ hs hv T hsmall hΓ p.1 p.2).mp hp).1
    have h2 := ((mem_lift_torus G h00 hc hκ hs hv T hsmall hΓ q.1 q.2).mp hq).1
    rw [hpq] at h1
    exact Prod.ext hpq (rvValues_injective (h1.trans h2.symm))
  · intro x hx
    have hxv : vfValue (x 0) = (1 : Gamma M).val := hx
    have hx0 : x 0 ≠ 0 := by
      intro h0
      rw [h0, value_zero] at hxv
      exact (1 : Gamma M).property hxv.symm
    have hu0 : rvValues (SpecialTransformations.Section4.tupleRV x) ∈
        GammaParameters.sortedUniverse (fun _ : Fin 1 => SortTag.rv) := by
      intro i
      exact (SpecialTransformations.Section4.tupleRV x i).property
    obtain ⟨t, ht⟩ := exists_labels _ (DiamondIntegral.Section7.StrictCharts.encode_nonzero hu0)
    exact ⟨t, (mem_lift_torus G h00 hc hκ hs hv T hsmall hΓ x t).mpr ⟨ht, hxv⟩⟩
  · intro p
    rfl

theorem resTrace_o0 : resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB (o0 hc G (T : Set M)) = 1 := by
  rw [o0, oD, cls, ringClass_iso G hc _ (openDisc_iso_point G h00 hc hκ hs hv T hsmall hΓ)]
  exact (resTrace_liftRES G h00 hc hκ hs hv T hsmall hΓ B₀ hntB (pointRES T)).trans
    (DiamondIntegral.Section4.RESOrdinaryResidueTrace.reducedTrace_point hc
      (DiamondIntegral.Section7.LiftClasses.BT T))

theorem resTrace_c0 : resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB (c0 hc G (T : Set M)) =
    DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M) := by
  have ha : resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB (a0 hc G (T : Set M)) =
      DiamondIntegral.Section4.RESOrdinaryResidueTrace.reducedTrace hc (DiamondIntegral.Section7.LiftClasses.BT T)
        (DiamondIntegral.Section4.RESOrdinaryReduction.torusClass (DiamondIntegral.Section7.LiftClasses.BT T)) := by
    rw [a0, aD, cls, ringClass_iso G hc _ (sphere_iso_torus G h00 hc hκ hs hv T hsmall hΓ)]
    exact resTrace_liftRES G h00 hc hκ hs hv T hsmall hΓ B₀ hntB (torusRES T)
  have hp := DiamondIntegral.Section4.RESOrdinaryResidueTrace.reducedTrace_point hc
    (DiamondIntegral.Section7.LiftClasses.BT T)
  have haff := DiamondIntegral.Section4.RESOrdinaryResidueTrace.reducedTrace_affine hc
    (DiamondIntegral.Section7.LiftClasses.BT T)
  rw [c0_eq, map_add, resTrace_o0, ha, ← haff, DiamondIntegral.Section4.RESAffineLocalization.affineClass,
    map_add, hp, add_comm]

theorem resTrace_uD : resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB (uD hc G (T : Set M)) =
    DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M) := by
  rw [uD, map_mul, resTrace_c0, resTrace_o0, mul_one]

end Main

/-! ### The degree twist -/

section Twist

variable {S : Set M} {R : Type*} [CommRing R]

/-- **The degree twist** of a ring map `F` out of `K μ_Γ VF^⋄[*]` by `w`: an object of degree `k`
goes to `F [A] wᵏ`. -/
def twist (F : KD hc G S →+* R) (w : R) : KD hc G S →+* R :=
  DiamondIntegral.Section7.DiamondRing.lift
    { value := fun k A => F (ringClass G hc (pointObject hc S) A) * w ^ k
      unit := by rw [pow_zero, mul_one, ringClass_one, map_one]
      product := fun k l A B => by rw [ringClass_product, map_mul, pow_add]; ring
      iso := fun k A B h => by rw [ringClass_iso G hc _ h]
      empty := fun k => by rw [ringClass_empty, map_zero, zero_mul]
      scissor := fun k U X hX hP => by rw [← add_mul, ← map_add, ringClass_scissor] }

theorem twist_cls (F : KD hc G S →+* R) (w : R) {n : ℕ} (A : VFObject (M := M) S n) :
    twist G hc F w (cls hc A) = F (cls hc A) * w ^ n :=
  lift_ringClass _ A

theorem twist_uD (F : KD hc G S →+* R) (w : R) :
    twist G hc F w (uD hc G S) = F (uD hc G S) * w ^ 2 := by
  rw [uD, map_mul, c0, o0, cD, oD, twist_cls, twist_cls, map_mul]
  ring

end Twist

/-! ### The theorems -/

section Final

/-- `[𝔸]` is not nilpotent in the definable Grothendieck ring of an algebraically closed field of
characteristic `0`. -/
theorem affine_not_nilpotent (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsNilpotent (DiamondIntegral.Section4.FieldDefinableRing.affineClass K) := by
  rintro ⟨n, hn⟩
  exact DiamondIntegral.Section4.FieldAffineLocalizationNontrivial.power_mul_sub_ne_zero K n
    (by rw [hn, zero_mul])

variable (T : LRV.Substructure M) (hsmall : Cardinal.mk (T : Set M) < κ)
variable (hΓ : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M))
variable (B₀ : VFGeneratedFieldBase T) (hntB : ∃ x : B₀.field, x ≠ 0 ∧ Valued.v x.val ≠ 1)

include h00 hκ hs hv hsmall hΓ B₀ hntB in
/-- `𝐜₀ 𝐨₀` is not nilpotent over a substructure with a `VF` field base. -/
theorem uD_not_nilpotent_of_fieldBase : ¬ IsNilpotent (uD hc G (T : Set M)) := by
  letI : IsAlgClosed (SpecialTransformations.Milestone0.Transfer.VFType (M := M)) :=
    VFAlgClosed.isAlgClosed_vfType
  letI : IsAlgClosed (ModelResidue M) :=
    ValOneEC.Johnson.isAlgClosed_residueField Values.presentationValuation
  letI : CharZero (ModelResidue M) := SpecialTransformations.Section7.residueField_charZero_of_model00
    Values.presentationValuation Values.presentation_compatible h00
  rintro ⟨n, hn⟩
  have h := congrArg (resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB) hn
  rw [map_pow, resTrace_uD, map_zero] at h
  exact affine_not_nilpotent (ModelResidue M) ⟨n, h⟩

include h00 hκ hs hv hsmall hΓ B₀ hntB in
/-- `KRC^⋄ ≠ 0` over a substructure with a `VF` field base. -/
theorem krcD_nontrivial_of_fieldBase : Nontrivial (KRCD hc G (T : Set M)) := by
  letI : IsAlgClosed (SpecialTransformations.Milestone0.Transfer.VFType (M := M)) :=
    VFAlgClosed.isAlgClosed_vfType
  letI : IsAlgClosed (ModelResidue M) :=
    ValOneEC.Johnson.isAlgClosed_residueField Values.presentationValuation
  letI : CharZero (ModelResidue M) := SpecialTransformations.Section7.residueField_charZero_of_model00
    Values.presentationValuation Values.presentation_compatible h00
  have hnil := affine_not_nilpotent (ModelResidue M)
  haveI := TwistRing.nontrivial _ hnil
  refine Dehom.nontrivial_of_lift (uD hc G (T : Set M))
    (twist G hc ((twistOf (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M))).comp
      (resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB))
      (TwistRing.w (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M)))) ?_
  rw [twist_uD, RingHom.comp_apply, resTrace_uD, mul_comm]
  exact TwistRing.w_sq_mul _

include hc hκ hv in
/-- **A base with a `VF` field base above any small parameter set**: a small elementary
substructure (downward Löwenheim–Skolem), which has a `VF` field base
(`elementaryVFGeneratedFieldBase`). -/
theorem exists_fieldBase (S : Set M) (hS : Cardinal.mk S < κ) :
    ∃ T : LRV.Substructure M, S ⊆ (T : Set M) ∧ Cardinal.mk (T : Set M) < κ ∧
      NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M) ∧
      ∃ B₀ : VFGeneratedFieldBase T, ∃ x : B₀.field, x ≠ 0 ∧ Valued.v x.val ≠ 1 := by
  obtain ⟨ε, hε0, hε⟩ := model_valuation_nontrivial hv
  let S' : Set M := insert ε.val S
  have hS' : Cardinal.mk S' < κ :=
    (Cardinal.mk_insert_le).trans_lt (Cardinal.add_lt_of_lt hκ.le hS (Cardinal.one_lt_aleph0.trans hκ))
  letI : IsAlgClosed (VF M) := VFAlgClosed.isAlgClosed_vfType
  have hMcard : Cardinal.aleph0 ≤ Cardinal.mk M :=
    (Cardinal.aleph0_le_mk (VF M)).trans (Cardinal.mk_subtype_le _)
  have hLang : LRV.card ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  obtain ⟨C, hSC, hCard⟩ := LRV.exists_elementarySubstructure_card_eq S'
    (max Cardinal.aleph0 (Cardinal.mk S')) (le_max_left _ _)
    (by simpa only [Cardinal.lift_id] using le_max_right Cardinal.aleph0 (Cardinal.mk S'))
    (by simpa only [Cardinal.lift_id] using hLang.trans (le_max_left _ _))
    (by simpa only [Cardinal.lift_id] using max_le hMcard (Cardinal.mk_set_le S'))
  have hCsmall : Cardinal.mk (C.toSubstructure : Set M) < κ := by
    have h : Cardinal.mk C = max Cardinal.aleph0 (Cardinal.mk S') := by
      simpa only [Cardinal.lift_id] using hCard
    exact h ▸ max_lt hκ hS'
  have hεC : ε.val ∈ (C : Set M) := hSC (Set.mem_insert _ _)
  let B := elementaryVFGeneratedFieldBase C
  have hεB : ε ∈ B.field := (B.mem_iff ε).mpr hεC
  let t : M := (rv M ε).val
  have ht : GammaParameters.NonzeroRV t :=
    ⟨(rv M ε).property, fun h0 => hε0 ((CanonicalRV.encodedRv_zero_iff _).mp h0)⟩
  have htC : t ∈ (C : Set M) := by
    have h := C.toSubstructure.fun_mem Fn.rvMap ![ε.val] (by
      intro i
      fin_cases i
      exact hεC)
    exact h
  have hδ : GammaParameters.GammaDefinableClosureAtBase (⟨(C : Set M), ∅⟩ : ParameterBase M)
      (GammaParameters.codeValue t) :=
    (gamma_real_codes_iff hc (C : Set M) {GammaParameters.codeValue t}).mpr
      (gamma_codeValue_named (C : Set M) t ht htC)
  refine ⟨C.toSubstructure, fun x hx => hSC (Set.mem_insert_of_mem _ hx), hCsmall,
    ⟨GammaParameters.codeValue t, 1, hδ,
      DiamondIntegral.Section4.GammaGroupNames.one_definable_base _, ?_⟩,
    B, ⟨ε, hεB⟩, fun he => hε0 (congrArg (fun x : B.field => x.val) he), ne_of_lt hε⟩
  intro h1
  have hval : vfValue ε = vfValue (1 : VF M) := by
    have h := congrArg Subtype.val h1
    rw [GammaParameters.codeValue, dif_pos ht] at h
    exact h.trans vfValue_one.symm
  have hv1 := (vfValue_eq_iff Valued.v hv ε 1).mp hval
  rw [map_one] at hv1
  exact (ne_of_lt hε) hv1

include h00 hκ hs hv in
/-- **Proposition.** `𝐜₀ 𝐨₀` is not nilpotent in `K μ_Γ VF^⋄[*]`, over every small set of
parameters. -/
theorem uD_not_nilpotent (S : Set M) (hS : Cardinal.mk S < κ) : ¬ IsNilpotent (uD hc G S) := by
  obtain ⟨T, hST, hT, hΓ, B₀, hntB⟩ := exists_fieldBase G hc hκ hv S hS
  intro h
  have h' := h.map (baseChange hc G hST)
  rw [baseChange_uD] at h'
  exact uD_not_nilpotent_of_fieldBase G h00 hc hκ hs hv T hT hΓ B₀ hntB h'

include h00 hκ hs hv in
/-- **Proposition.** `KRC^⋄ ≠ 0` over every small set of parameters. -/
theorem krcD_nontrivial (S : Set M) (hS : Cardinal.mk S < κ) : Nontrivial (KRCD hc G S) := by
  obtain ⟨T, hST, hT, hΓ, B₀, hntB⟩ := exists_fieldBase G hc hκ hv S hS
  haveI := krcD_nontrivial_of_fieldBase G h00 hc hκ hs hv T hT hΓ B₀ hntB
  exact (baseChangeKRC hc G hST).domain_nontrivial

end Final


end FourierSection2.Bounded
