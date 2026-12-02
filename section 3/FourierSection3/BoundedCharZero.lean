import FourierSection3.BoundedT35Laws

/-!
# Section 3 over `KRC^⋄`: `KRC^⋄` has characteristic `0`

**`charZero_KR`**: for every setting `S`, `ℕ → KRC^⋄(S)` is injective; in particular `2 ≠ 0` in `KRC^⋄`.

This is the last step of the example showing that one shift `t ∈ K(S)` for all of `p` does not give the kernel of
`ρ` when `K(S)` lacks square roots: there the class of a
two-point set of `Ω`-points becomes `2` over `S⟨√b⟩`.

The proof follows Section 2's proof of `KRC^⋄ ≠ 0` (`FourierSection2.Bounded.krcD_nontrivial`): after base change
to a small elementary substructure with a `VF` field base, the residue trace and a degree twist give a ring map
`KRC^⋄ → R[a⁻¹][w]/(w² - a⁻¹)` with `R` the definable Grothendieck ring of the residue field (algebraically closed
of characteristic `0`) and `a = [𝔸]`. The target is free of rank `2` over `R[a⁻¹]`, and `m aᵏ ≠ 0` in `R` for
`m ≠ 0`, since `ℤ[X] → R`, `X ↦ [𝔸]`, is injective (hilbert-mathlib, by point counting).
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

/-! ### Natural numbers in the twist ring -/

section TwistNat

variable {R : Type*} [CommRing R] (a : R)

theorem twistBase_natCast_ne_zero (m : ℕ) (h : ∀ k : ℕ, a ^ k * (m : R) ≠ 0) : ((m : ℕ) : TwistBase a) ≠ 0 := by
  intro h0
  rw [← map_natCast (algebraMap R (TwistBase a))] at h0
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers a) (TwistBase a) (m : R)).mp h0
  obtain ⟨k, hk⟩ := s.property
  have hk' : a ^ k = s := hk
  refine h k ?_
  rw [hk']
  exact hs

theorem twistRing_natCast_ne_zero (m : ℕ) (h : ∀ k : ℕ, a ^ k * (m : R) ≠ 0) : ((m : ℕ) : TwistRing a) ≠ 0 := by
  have hB := twistBase_natCast_ne_zero a m h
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
  have h2 : ((m : ℕ) : TwistBase a) • pb.basis ⟨0, hi⟩ = 0 := by
    rw [h1, Algebra.smul_def, mul_one, map_natCast]
    exact h0
  have h3 := congrArg (fun x => pb.basis.repr x ⟨0, hi⟩) h2
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    map_zero, Finsupp.coe_zero, Pi.zero_apply] at h3
  exact hB h3

end TwistNat

/-! ### Natural numbers in the Grothendieck ring of an algebraically closed field -/

theorem affine_pow_mul_natCast_ne_zero (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (m : ℕ) (hm : m ≠ 0)
    (k : ℕ) :
    DiamondIntegral.Section4.FieldDefinableRing.affineClass K ^ k *
      (m : DiamondIntegral.Section4.FieldDefinableRing.Ring K) ≠ 0 := by
  intro h
  have hP : (X : Polynomial ℤ) ^ k * (m : Polynomial ℤ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k X_ne_zero) (Nat.cast_ne_zero.mpr hm)
  have he : DiamondIntegral.Section4.FieldAffineTranscendence.polynomial K ((X : Polynomial ℤ) ^ k * (m : Polynomial ℤ)) =
      DiamondIntegral.Section4.FieldAffineTranscendence.polynomial K 0 := by
    simpa only [map_mul, map_pow, map_natCast, DiamondIntegral.Section4.FieldAffineTranscendence.polynomial_X,
      map_zero] using h
  exact hP (DiamondIntegral.Section4.FieldAffineTranscendence.polynomial_injective K he)

/-! ### `KRC^⋄` -/

section KRCCharZero

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hκ hs hv in
/-- `m ≠ 0` in `KRC^⋄` over a substructure with a `VF` field base, for every natural number `m ≠ 0`. -/
theorem krcD_natCast_ne_zero_of_fieldBase (T : LRV.Substructure M) (hsmall : Cardinal.mk (T : Set M) < κ)
    (hΓ : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M)) (B₀ : VFGeneratedFieldBase T)
    (hntB : ∃ x : B₀.field, x ≠ 0 ∧ Valued.v x.val ≠ 1) (m : ℕ) (hm : m ≠ 0) :
    ((m : ℕ) : KRCD hc G (T : Set M)) ≠ 0 := by
  letI : IsAlgClosed (SpecialTransformations.Milestone0.Transfer.VFType (M := M)) :=
    VFAlgClosed.isAlgClosed_vfType
  letI : IsAlgClosed (ModelResidue M) :=
    ValOneEC.Johnson.isAlgClosed_residueField Values.presentationValuation
  letI : CharZero (ModelResidue M) := SpecialTransformations.Section7.residueField_charZero_of_model00
    Values.presentationValuation Values.presentation_compatible h00
  set a := DiamondIntegral.Section4.FieldDefinableRing.affineClass (ModelResidue M) with ha
  have hF : twist G hc ((twistOf a).comp (resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB)) (TwistRing.w a)
      (uD hc G (T : Set M)) = 1 := by
    rw [twist_uD, RingHom.comp_apply, resTrace_uD, mul_comm]
    exact TwistRing.w_sq_mul _
  intro h0
  have h1 := congrArg (Dehom.lift (uD hc G (T : Set M))
    (twist G hc ((twistOf a).comp (resTrace G h00 hc hκ hs hv T hsmall hΓ B₀ hntB)) (TwistRing.w a)) hF) h0
  rw [map_natCast, map_zero] at h1
  exact twistRing_natCast_ne_zero a m (fun k => affine_pow_mul_natCast_ne_zero (ModelResidue M) m hm k) h1

include h00 hκ hs hv in
/-- **`m ≠ 0` in `KRC^⋄`** over every small set of parameters, for every natural number `m ≠ 0`. -/
theorem krcD_natCast_ne_zero (S : Set M) (hS : Cardinal.mk S < κ) (m : ℕ) (hm : m ≠ 0) :
    ((m : ℕ) : KRCD hc G S) ≠ 0 := by
  obtain ⟨T, hST, hT, hΓ, B₀, hntB⟩ := exists_fieldBase G hc hκ hv S hS
  intro h0
  have h1 := congrArg (baseChangeKRC hc G hST) h0
  rw [map_natCast, map_zero] at h1
  exact krcD_natCast_ne_zero_of_fieldBase G h00 hc hκ hs hv T hT hΓ B₀ hntB m hm h1

end KRCCharZero

/-- **`m ≠ 0` in `KRC^⋄`** over the base of every setting, for every natural number `m ≠ 0`. -/
theorem kr_natCast_ne_zero {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : Setting M) (m : ℕ) (hm : m ≠ 0) :
    ((m : ℕ) : KR S) ≠ 0 :=
  krcD_natCast_ne_zero (ModelValueGroup M) S.C.model00 S.hc S.C.uncountable S.C.saturated modelValued_compatible
    S.base.real S.base_real_small m hm

/-- **`KRC^⋄` has characteristic `0`**, over the base of every setting. -/
theorem charZero_KR {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : Setting M) : CharZero (KR S) :=
  charZero_of_inj_zero (fun m hm => by
    by_contra hne
    exact kr_natCast_ne_zero S m hne hm)

/-- **`2 ≠ 0` in `KRC^⋄`.** -/
theorem kr_two_ne_zero {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : Setting M) : (2 : KR S) ≠ 0 := by
  have h := kr_natCast_ne_zero S 2 (by norm_num)
  exact_mod_cast h

end FourierSection3.Bdd
