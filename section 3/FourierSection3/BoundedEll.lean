import FourierSection3.BoundedCharZero

/-!
# Section 3 over `KRC^⋄`: `𝐥 = 𝐪 - 𝐪⁻¹` is not nilpotent

**`ell_pow_ne_zero`**: `𝐥ᵐ ≠ 0` in `KRC^⋄` for every `m`, over every setting; **`ell_pow_smul_one_ne_zero`**:
`𝐥ᵐ · 1 ≠ 0` in `KCC^⋄`. So the localizations `KRC^⋄[𝐥⁻¹]` and `KCC^⋄[𝐥⁻¹]` are not zero, and a statement that holds
after inverting `𝐥` (Lemma 3.2 with a parameter in `Γ`, `lemma_3_2_gamma_localized`) has content.

As for `charZero_KR`: the ring map of Section 2's proof of `KRC^⋄ ≠ 0` sends `𝐥` to `([𝔸] - 1) w`, with `w` a unit,
in `R[a⁻¹][w]/(w² - a⁻¹)`, `R` the definable Grothendieck ring of the residue field and `a = [𝔸]`; and
`[𝔸]ᵏ ([𝔸] - 1)ᵐ ≠ 0` in `R` because `ℤ[X] → R`, `X ↦ [𝔸]`, is injective.

Whether `𝐥` is a non-zero-divisor of `KRC^⋄` or of `KCC^⋄` is not decided here. Its image `[𝔸] - 1` is the class of
the multiplicative group in the Grothendieck ring of the residue field.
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
open SpecialTransformations.Section4.ResiduePurity
open FourierSection2 FourierSection2.Bounded
open Polynomial

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace FourierSection3.Bdd

section TwistGeneral

variable {R : Type*} [CommRing R] (a : R)

theorem twistOf_ne_zero (r : R) (h : ∀ k : ℕ, a ^ k * r ≠ 0) : twistOf a r ≠ 0 := by
  have hB : algebraMap R (TwistBase a) r ≠ 0 := by
    intro h0
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers a) (TwistBase a) r).mp h0
    obtain ⟨k, hk⟩ := s.property
    have hk' : a ^ k = s := hk
    refine h k ?_
    rw [hk']
    exact hs
  haveI : Nontrivial (TwistBase a) := ⟨⟨_, _, hB⟩⟩
  intro h0
  let pb := AdjoinRoot.powerBasis' (twistPoly_monic a)
  have hdim : pb.dim = 2 := by
    simp only [pb, AdjoinRoot.powerBasis', twistPoly]
    exact natDegree_X_pow_sub_C
  have hi : 0 < pb.dim := by rw [hdim]; norm_num
  have h1 : pb.basis ⟨0, hi⟩ = 1 := by
    rw [PowerBasis.coe_basis]
    simp
  have h2 : (algebraMap R (TwistBase a) r) • pb.basis ⟨0, hi⟩ = 0 := by
    rw [h1, Algebra.smul_def, mul_one]
    exact h0
  have h3 := congrArg (fun x => pb.basis.repr x ⟨0, hi⟩) h2
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    map_zero, Finsupp.coe_zero, Pi.zero_apply] at h3
  exact hB h3

end TwistGeneral

theorem affine_pow_mul_sub_pow_ne_zero (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (k m : ℕ) :
    DiamondIntegral.Section4.FieldDefinableRing.affineClass K ^ k *
      (DiamondIntegral.Section4.FieldDefinableRing.affineClass K - 1) ^ m ≠ 0 := by
  intro h
  have hX1 : (X : Polynomial ℤ) - 1 ≠ 0 := by
    refine sub_ne_zero.mpr (fun he => ?_)
    have hc := congrArg (fun P : Polynomial ℤ => P.coeff 0) he
    simp at hc
  have hP : (X : Polynomial ℤ) ^ k * (X - 1) ^ m ≠ 0 := mul_ne_zero (pow_ne_zero k X_ne_zero) (pow_ne_zero m hX1)
  have he : DiamondIntegral.Section4.FieldAffineTranscendence.polynomial K ((X : Polynomial ℤ) ^ k * (X - 1) ^ m) =
      DiamondIntegral.Section4.FieldAffineTranscendence.polynomial K 0 := by
    simpa only [map_mul, map_pow, map_sub, DiamondIntegral.Section4.FieldAffineTranscendence.polynomial_X, map_one,
      map_zero] using h
  exact hP (DiamondIntegral.Section4.FieldAffineTranscendence.polynomial_injective K he)

section EllNilpotent

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hκ hs hv in
theorem ellD_pow_ne_zero_of_fieldBase (T : LRV.Substructure M) (hsmall : Cardinal.mk (T : Set M) < κ)
    (hΓ : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M)) (B₀ : VFGeneratedFieldBase T)
    (hntB : ∃ x : B₀.field, x ≠ 0 ∧ Valued.v x.val ≠ 1) (m : ℕ) : ellD hc G (T : Set M) ^ m ≠ 0 := by
  letI : IsAlgClosed (SpecialTransformations.Milestone0.Transfer.VFType (M := M)) :=
    VFAlgClosed.isAlgClosed_vfType
  letI : IsAlgClosed (ModelResidue M) :=
    ValOneEC.Johnson.isAlgClosed_residueField Values.presentationValuation
  letI : CharZero (ModelResidue M) := SpecialTransformations.Section7.residueField_charZero_of_model00
    Values.presentationValuation Values.presentation_compatible h00
  have hF : twist G hc ((twistOf (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M))).comp
      (resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB))
      (TwistRing.w (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M)))
      (uD hc G (T : Set M)) = 1 := by
    rw [twist_uD, RingHom.comp_apply, resTrace_uD, mul_comm]
    exact TwistRing.w_sq_mul _
  have ha0 : a0 hc G (T : Set M) = c0 hc G (T : Set M) - o0 hc G (T : Set M) := by
    rw [c0_eq, add_sub_cancel_left]
  have hell : Dehom.lift (uD hc G (T : Set M))
      (twist G hc ((twistOf (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M))).comp
        (resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB))
        (TwistRing.w (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M)))) hF
      (ellD hc G (T : Set M)) =
      twistOf (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M))
          (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M) - 1) *
        TwistRing.w (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M)) := by
    have h1 := twist_cls G hc ((twistOf (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M))).comp
      (resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB))
      (TwistRing.w (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M)))
      (sphereObject hc (gammaNamed_one hc (T : Set M)))
    refine h1.trans ?_
    rw [pow_one]
    congr 1
    show (twistOf _) (resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB (a0 hc G (T : Set M))) = _
    rw [ha0, map_sub, resTrace_c0, resTrace_o0]
  intro h0
  have h1 := congrArg (Dehom.lift (uD hc G (T : Set M))
    (twist G hc ((twistOf (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M))).comp
      (resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB))
      (TwistRing.w (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M)))) hF) h0
  rw [map_pow, hell, map_zero, mul_pow, ← map_pow] at h1
  have hw : IsUnit (TwistRing.w (DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M)) ^ m) :=
    (TwistRing.w_isUnit _).pow m
  exact twistOf_ne_zero _ _ (fun k => affine_pow_mul_sub_pow_ne_zero (ModelResidue M) k m)
    (hw.mul_left_eq_zero.mp h1)

include h00 hκ hs hv in
/-- **`𝐥ᵐ ≠ 0` in `KRC^⋄`**, over every small set of parameters. -/
theorem ellD_pow_ne_zero (S : Set M) (hS : Cardinal.mk S < κ) (m : ℕ) : ellD hc G S ^ m ≠ 0 := by
  obtain ⟨T, hST, hT, hΓ, B₀, hntB⟩ := exists_fieldBase G hc hκ hv S hS
  intro h0
  have h1 := congrArg (baseChangeKRC hc G hST) h0
  have e : baseChangeKRC hc G hST (ellD hc G S) = ellD hc G (T : Set M) := by
    show toKRC hc G _ (baseChange hc G hST (aD hc G (gammaNamed_one hc S))) = _
    rw [baseChange_aD]
    rfl
  rw [map_pow, e, map_zero] at h1
  exact ellD_pow_ne_zero_of_fieldBase G h00 hc hκ hs hv T hT hΓ B₀ hntB m h1

end EllNilpotent

/-- **`𝐥ᵐ ≠ 0` in `KRC^⋄`**, over the base of every setting. -/
theorem ell_pow_ne_zero {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : Setting M) (m : ℕ) :
    (S.ell : KR S) ^ m ≠ 0 :=
  ellD_pow_ne_zero (ModelValueGroup M) S.C.model00 S.hc S.C.uncountable S.C.saturated modelValued_compatible
    S.base.real S.base_real_small m

/-- **`𝐥` is not nilpotent in `KRC^⋄`.** -/
theorem ell_not_nilpotent {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : Setting M) :
    ¬ IsNilpotent (S.ell : KR S) := fun ⟨m, hm⟩ => ell_pow_ne_zero S m hm

/-- **`𝐥ᵐ · 1 ≠ 0` in `KCC^⋄`**: `KCC^⋄[𝐥⁻¹]` is not the zero module. -/
theorem ell_pow_smul_one_ne_zero {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : Setting M) (m : ℕ) :
    ((S.ell : KR S) ^ m) • (1 : KCC S) ≠ 0 := by
  intro h
  have h1 : toKCC S ((S.ell : KR S) ^ m) = 0 := by
    rw [← h, Algebra.smul_def, mul_one]
    rfl
  exact ell_pow_ne_zero S m (toKCC_injective (by rw [h1, map_zero]))

end FourierSection3.Bdd
