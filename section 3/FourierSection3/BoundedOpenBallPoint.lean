import FourierSection3.BoundedT35Laws

/-!
# Section 3 over `KRC^⋄`: a definable coset of `𝔐` contains a point of the base

**`exists_base_point_of_mm_coset`**: let `W ⊆ VF` be a coset `u + 𝔐` whose set of points is definable over
the base of a setting `T`. Then `W` contains a point of `VF(T)`.

The coset is the open ball of radius `v(1)` around `u`. Its singleton family is definable over the base in
the coding of balls of *Special transformations* (`FamilyDefinableBase`): the codes of the balls equal to
`W` are those whose point set is the class of a definable relation (`BallClassCodes.classCodes_definable_base`,
with the relation `{(x, r) : x ∈ W}`). Lemma 3.13 there then gives a point of the base in `W`
(`exists_base_point_of_coset`, in `BoundedT35Laws`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section3.BallImaginaries
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

section OpenBallPoint

/-- The relation `{(x, r) : x ∈ W, r ∈ VF}`: every class over a point of `VF` is `W`. -/
def wRel (W : Set M) : Set (Fin 2 → M) := {z | z 0 ∈ W ∧ iVF (z 1)}

theorem classBody_wRel (W : Set M) {r : M} (hr : iVF r) : BallClassCodes.classBody (wRel W) r = W := by
  ext x
  show (x ∈ W ∧ iVF r) ↔ x ∈ W
  exact and_iff_left hr

/-- The open-ball code `(u, 1)` of `u + 𝔐`. -/
def mmCode (u : VF M) : Fin 2 → M := ![u.val, (1 : VF M).val]

theorem mmCode_proper (u : VF M) : OpenBallCodes.Proper (mmCode u) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact u.property
    · exact (1 : VF M).property
  · intro he
    apply (one_ne_zero : (1 : VF M) ≠ 0)
    exact Subtype.ext he

theorem mem_rawBall_mmCode (u x : VF M) : x.val ∈ OpenBallCodes.rawBall (mmCode u) ↔ x - u ∈ mmSet := by
  rw [OpenBallCodes.rawBall, Set.mem_setOf_eq, OpenBallCodes.body_realize, and_iff_right (mmCode_proper u),
    and_iff_right x.property]
  have hd : (x - u).val = iVFAdd x.val (iVFNeg (mmCode u 0)) := by rw [sub_eq_add_neg]; rfl
  have h1 : iLe (iRv (iVFAdd x.val (iVFNeg (mmCode u 0)))) (iRv (mmCode u 1)) ↔
      vfValue (x - u) ≤ vfValue (1 : VF M) := by
    rw [← hd]
    exact (Values.vrv_le_iff (rv M (x - u)) (rv M 1)).symm
  have h1' : vfValue (1 : VF M) = (1 : Gamma M).val := Values.vf_value_one
  rw [h1, not_le, h1']
  rfl

/-- **A coset of `𝔐` definable over the base of a setting contains a point of the base.** -/
theorem exists_base_point_of_mm_coset (T : Setting M) (W : Set M) (u : VF M)
    (hW : ∀ x : VF M, x.val ∈ W ↔ x - u ∈ mmSet) (hWvf : ∀ x ∈ W, iVF x)
    (hdef : (T.C.base : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ W}) :
    ∃ c : VF M, c.val ∈ (T.C.base : Set M) ∧ c - u ∈ mmSet := by
  -- the ball
  set D : Ball M := ofOpen (Quotient.mk _ (⟨mmCode u, mmCode_proper u⟩ : OpenBallCodes.Code M)) with hD
  have hraw : OpenBallCodes.rawBall (mmCode u) = W := by
    ext x
    constructor
    · intro hx
      have hxv : iVF x := hx.2.1
      have h := (mem_rawBall_mmCode u ⟨x, hxv⟩).mp hx
      exact (hW ⟨x, hxv⟩).mpr h
    · intro hx
      have hxv := hWvf x hx
      exact (mem_rawBall_mmCode u ⟨x, hxv⟩).mpr ((hW ⟨x, hxv⟩).mp hx)
  have hund : underlying D = W := hraw
  have huW : u.val ∈ W := (hW u).mpr (by rw [sub_self]; exact zero_mem_mmSet)
  -- the relation, definable over the base
  have hEraw : (T.C.base : Set M).Definable LRV (wRel W) := by
    have h1 := hdef.preimage_comp (fun _ : Fin 1 => (0 : Fin 2))
    have h2 := (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) 1).preimage_comp
      (fun _ : Fin 1 => (1 : Fin 2))
    convert h1.inter h2 using 1
    ext z
    constructor
    · rintro ⟨hz0, hz1⟩
      exact ⟨hz0, fun _ => hz1⟩
    · rintro ⟨hz0, hz1⟩
      exact ⟨hz0, hz1 0⟩
  have hE : DefinableOverBase T.base (fun _ => .vf) (wRel W) := by
    have h := (DiamondIntegral.Section7.RealBase.real_base_iff (sn := fun _ : Fin 2 => SortTag.vf) T.hc).mpr ⟨hEraw, fun z hz i => by
      fin_cases i
      · exact hWvf _ hz.1
      · exact hz.2⟩
    exact h.mono (fun _ hx => hx) (Set.empty_subset _)
  -- the singleton family is definable
  have hfam : FamilyDefinableBase T.base {D} := by
    constructor
    · convert BallClassCodes.classCodes_definable_base T.base ClosedBallCodes.rawBall (wRel W)
        (CosetBallFamilies.closed_membership_definable_base T.base) hE using 1
      ext t
      constructor
      · rintro ⟨ht, hmem⟩
        have he : ofClosed (Quotient.mk _ (⟨t, ht⟩ : ClosedBallCodes.Code M)) = D := hmem
        have hr : ClosedBallCodes.rawBall t = W := (congrArg underlying he).trans hund
        exact ⟨fun i => ht i, u.val, u.property, by rw [hr, classBody_wRel W u.property]⟩
      · rintro ⟨hq, r, hr, he⟩
        have ht : ∀ i, iVF (t i) := fun i => hq i
        refine ⟨ht, ?_⟩
        show ofClosed (Quotient.mk _ (⟨t, ht⟩ : ClosedBallCodes.Code M)) = D
        apply underlying_injective
        show ClosedBallCodes.rawBall t = underlying D
        rw [he, classBody_wRel W hr, hund]
    · convert BallClassCodes.classCodes_definable_base T.base OpenBallCodes.rawBall (wRel W)
        (real_definableOverBase T.base _ _ (OpenBallCodes.membership_definable T.base.real)) hE using 1
      ext q
      constructor
      · rintro ⟨hq, hmem⟩
        have he : ofOpen (Quotient.mk _ (⟨q, hq⟩ : OpenBallCodes.Code M)) = D := hmem
        have hr : OpenBallCodes.rawBall q = W := (congrArg underlying he).trans hund
        exact ⟨fun i => hq.1 i, u.val, u.property, by rw [hr, classBody_wRel W u.property]⟩
      · rintro ⟨-, r, hr, he⟩
        have hr' : OpenBallCodes.rawBall q = W := by rw [he, classBody_wRel W hr]
        have hq : OpenBallCodes.Proper q := by
          have h := huW
          rw [← hr'] at h
          exact h.1
        refine ⟨hq, ?_⟩
        show ofOpen (Quotient.mk _ (⟨q, hq⟩ : OpenBallCodes.Code M)) = D
        apply underlying_injective
        show OpenBallCodes.rawBall q = underlying D
        rw [hr', hund]
  -- the ball is a coset of `𝔐`
  have hcos : IsCosetOf mmSet D := by
    refine ⟨u, ?_⟩
    rw [hund]
    ext y
    constructor
    · intro hy
      exact ⟨⟨y, hWvf y hy⟩, (hW ⟨y, hWvf y hy⟩).mp hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hW x).mpr hx
  obtain ⟨c, hcT, hcD⟩ := exists_base_point_of_coset T D hfam hcos
  rw [hund] at hcD
  exact ⟨c, hcT, (hW c).mp hcD⟩

end OpenBallPoint

end FourierSection3.Bdd
