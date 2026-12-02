import FourierSection2.BoundedTunionFacts
import FourierSection2.BoundedUnaryLink
import FourierSection2.BoundedRelContrAll

/-!
# From a cancelling family to the global relation

`shift_tunion_cls`: for families `X₁`, `X₂` over `T`, the contraction class of the shift of
`X₁ ⊔ X₂` is the sum of the contraction classes of two pieces, whose fibres at `a` are the fibres
of `X₁` and of `X₂` at the shifted point (`leftNMC`, `rightNMC`, `left_fibre`, `right_fibre`).

`cancel_core` applies Lemma 7.14 of Forey and Yin to the shifts of `X ⊔ W` and `Y ⊔ W`, and to
the two copies of `W`. `cancel_global` chooses the shift (a finite set, and a point of `T` whose
value is above the uniform radii of `Xb` and `Yb` and is not a distance in the finite set) and
takes `W = U ⊔ Xb ⊔ Yb`, so that the two unions have the same projection to `VF`.

`cancel_fibrewise` is the result: **Lemma 7.14 with cancellation, in one variable**.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.Lemma714Reduce
open DiamondIntegral.Section7.FibreObjects DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.FirstStage DiamondIntegral.Section7.Corollary715Fibres
open DiamondIntegral.Section7.FibreComparison DiamondIntegral.Section7.FibreRestriction
open DiamondIntegral.Section7.Lemma714Frozen DiamondIntegral.Section7.Lemma714Head
open DiamondIntegral.Section7.StageBaseChange DiamondIntegral.Section7.BlowupCongruence
open DiamondIntegral.Section7.RestrictContractions

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable {T : LRV.Substructure M} (sp : Supp (G := G) T κ) {k : ℕ}

section Split

variable (X₁ X₂ : Fam (M := M) T k) (Bad : Set (Fin 1 → VF M))
  (hBad : (T : Set M).Definable LRV (vfValues '' Bad)) (e : VF M) (he : e.val ∈ (T : Set M))

include h00 in
theorem shift_tleft_saturated :
    LabelSaturated ((Fam.tleft X₁ X₂).shift Bad hBad e he).A ((X₁.tunion X₂ h00).shift Bad hBad e he).A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, v⟩ hq
    exact ((X₁.tunion X₂ h00).mem_shift Bad hBad e he a v).mpr
      (Or.inl (((Fam.tleft X₁ X₂).mem_shift Bad hBad e he a v).mp hq))
  · rintro ⟨a, v⟩ _ ⟨b, w⟩ hq (hvw : v = w) hpL
    subst hvw
    have hpL' := ((Fam.tleft X₁ X₂).mem_shift Bad hBad e he a v).mp hpL
    rcases ((X₁.tunion X₂ h00).mem_shift Bad hBad e he b v).mp hq with h | h
    · exact ((Fam.tleft X₁ X₂).mem_shift Bad hBad e he b v).mpr h
    · have t1 : v (Fam.ttag X₁ X₂) = branchTag false := Fam.tleft_tag X₁ X₂ (shiftPt Bad e a, v) hpL'
      have t2 : v (Fam.ttag X₁ X₂) = branchTag true := Fam.tright_tag X₁ X₂ (shiftPt Bad e b, v) h
      cases branchTag_injective h00 (t1.symm.trans t2)

include h00 in
theorem shift_tright_saturated :
    LabelSaturated ((Fam.tright X₁ X₂).shift Bad hBad e he).A ((X₁.tunion X₂ h00).shift Bad hBad e he).A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, v⟩ hq
    exact ((X₁.tunion X₂ h00).mem_shift Bad hBad e he a v).mpr
      (Or.inr (((Fam.tright X₁ X₂).mem_shift Bad hBad e he a v).mp hq))
  · rintro ⟨a, v⟩ _ ⟨b, w⟩ hq (hvw : v = w) hpR
    subst hvw
    have hpR' := ((Fam.tright X₁ X₂).mem_shift Bad hBad e he a v).mp hpR
    rcases ((X₁.tunion X₂ h00).mem_shift Bad hBad e he b v).mp hq with h | h
    · have t1 : v (Fam.ttag X₁ X₂) = branchTag false := Fam.tleft_tag X₁ X₂ (shiftPt Bad e b, v) h
      have t2 : v (Fam.ttag X₁ X₂) = branchTag true := Fam.tright_tag X₁ X₂ (shiftPt Bad e a, v) hpR'
      cases branchTag_injective h00 (t1.symm.trans t2)
    · exact ((Fam.tright X₁ X₂).mem_shift Bad hBad e he b v).mpr h

include h00 in
theorem shift_tleft_fibre (t : Fin (k + (X₁.r + X₂.r) + 1) → RVInfinity M) :
    DiamondIntegral.Section2.vfFibre ((Fam.tleft X₁ X₂).shift Bad hBad e he).A.carrier t =
        DiamondIntegral.Section2.vfFibre ((X₁.tunion X₂ h00).shift Bad hBad e he).A.carrier t ∨
      DiamondIntegral.Section2.vfFibre ((Fam.tleft X₁ X₂).shift Bad hBad e he).A.carrier t = ∅ := by
  by_cases ht : t (Fam.ttag X₁ X₂) = branchTag false
  · left
    ext a
    constructor
    · intro ha
      exact (shift_tleft_saturated h00 X₁ X₂ Bad hBad e he).1 ha
    · intro ha
      rcases ((X₁.tunion X₂ h00).mem_shift Bad hBad e he a t).mp ha with h | h
      · exact ((Fam.tleft X₁ X₂).mem_shift Bad hBad e he a t).mpr h
      · have e1 := ht.symm.trans (Fam.tright_tag X₁ X₂ _ h)
        cases branchTag_injective h00 e1
  · right
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    exact ht (Fam.tleft_tag X₁ X₂ _ (((Fam.tleft X₁ X₂).mem_shift Bad hBad e he a t).mp ha))

include h00 in
theorem shift_tright_fibre (t : Fin (k + (X₁.r + X₂.r) + 1) → RVInfinity M) :
    DiamondIntegral.Section2.vfFibre ((Fam.tright X₁ X₂).shift Bad hBad e he).A.carrier t =
        DiamondIntegral.Section2.vfFibre ((X₁.tunion X₂ h00).shift Bad hBad e he).A.carrier t ∨
      DiamondIntegral.Section2.vfFibre ((Fam.tright X₁ X₂).shift Bad hBad e he).A.carrier t = ∅ := by
  by_cases ht : t (Fam.ttag X₁ X₂) = branchTag true
  · left
    ext a
    constructor
    · intro ha
      exact (shift_tright_saturated h00 X₁ X₂ Bad hBad e he).1 ha
    · intro ha
      rcases ((X₁.tunion X₂ h00).mem_shift Bad hBad e he a t).mp ha with h | h
      · have e1 := (Fam.tleft_tag X₁ X₂ _ h).symm.trans ht
        cases branchTag_injective h00 e1
      · exact ((Fam.tright X₁ X₂).mem_shift Bad hBad e he a t).mpr h
  · right
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    exact ht (Fam.tright_tag X₁ X₂ _ (((Fam.tright X₁ X₂).mem_shift Bad hBad e he a t).mp ha))

variable (hP : ProperInvariant (T : Set M) ((X₁.tunion X₂ h00).shift Bad hBad e he).A.carrier)

include hc hκ hs hv hP in
theorem shift_tleft_proper : ProperInvariant (T : Set M) ((Fam.tleft X₁ X₂).shift Bad hBad e he).A.carrier :=
  properInvariant_of_piece h00 hc hκ hs hv hP ((Fam.tleft X₁ X₂).shift Bad hBad e he).A.definable
    (shift_tleft_saturated h00 X₁ X₂ Bad hBad e he).1 (shift_tleft_fibre h00 X₁ X₂ Bad hBad e he)

include hc hκ hs hv hP in
theorem shift_tright_proper : ProperInvariant (T : Set M) ((Fam.tright X₁ X₂).shift Bad hBad e he).A.carrier :=
  properInvariant_of_piece h00 hc hκ hs hv hP ((Fam.tright X₁ X₂).shift Bad hBad e he).A.definable
    (shift_tright_saturated h00 X₁ X₂ Bad hBad e he).1 (shift_tright_fibre h00 X₁ X₂ Bad hBad e he)

theorem shift_tunion_form_left (a : Fin 1 → VF M) (u : Fin (k + (X₁.r + X₂.r) + 1) → RVInfinity M)
    (h : (a, u) ∈ ((X₁.tunion X₂ h00).shift Bad hBad e he).A.carrier)
    (h' : (shiftPt Bad e a, u) ∈ (Fam.tleft X₁ X₂).A.carrier) :
    (((X₁.tunion X₂ h00).shift Bad hBad e he).ω ⟨(a, u), h⟩).val =
      ((Fam.tleft X₁ X₂).ω ⟨(shiftPt Bad e a, u), h'⟩).val := by
  rw [Fam.shift_form]
  exact congrArg Subtype.val (glueMap_left (Fam.tleft X₁ X₂).ω (Fam.tright X₁ X₂).ω (Fam.tdisjoint X₁ X₂ h00)
    (shiftPt Bad e a, u) h')

theorem shift_tunion_form_right (a : Fin 1 → VF M) (u : Fin (k + (X₁.r + X₂.r) + 1) → RVInfinity M)
    (h : (a, u) ∈ ((X₁.tunion X₂ h00).shift Bad hBad e he).A.carrier)
    (h' : (shiftPt Bad e a, u) ∈ (Fam.tright X₁ X₂).A.carrier) :
    (((X₁.tunion X₂ h00).shift Bad hBad e he).ω ⟨(a, u), h⟩).val =
      ((Fam.tright X₁ X₂).ω ⟨(shiftPt Bad e a, u), h'⟩).val := by
  rw [Fam.shift_form]
  exact congrArg Subtype.val (glueMap_right (Fam.tleft X₁ X₂).ω (Fam.tright X₁ X₂).ω (Fam.tdisjoint X₁ X₂ h00)
    (shiftPt Bad e a, u) h')

variable (F : NormalizedMeasuredContraction (G := G) ((X₁.tunion X₂ h00).shift Bad hBad e he).A
  ((X₁.tunion X₂ h00).shift Bad hBad e he).ω 1)

/-- The restriction of the contraction to the copy of `X₁`. -/
def leftNMC : NormalizedMeasuredContraction (G := G) ((Fam.tleft X₁ X₂).shift Bad hBad e he).A
    (((X₁.tunion X₂ h00).shift Bad hBad e he).ω.restrict (shift_tleft_saturated h00 X₁ X₂ Bad hBad e he).1) 1 :=
  restrictContraction h00 hc lin hκ hs hv sp.hsmall sp.hΓ F _ (shift_tleft_saturated h00 X₁ X₂ Bad hBad e he)
    (shift_tleft_proper hc h00 hκ hs hv X₁ X₂ Bad hBad e he hP)

/-- The restriction of the contraction to the copy of `X₂`. -/
def rightNMC : NormalizedMeasuredContraction (G := G) ((Fam.tright X₁ X₂).shift Bad hBad e he).A
    (((X₁.tunion X₂ h00).shift Bad hBad e he).ω.restrict (shift_tright_saturated h00 X₁ X₂ Bad hBad e he).1) 1 :=
  restrictContraction h00 hc lin hκ hs hv sp.hsmall sp.hΓ F _ (shift_tright_saturated h00 X₁ X₂ Bad hBad e he)
    (shift_tright_proper hc h00 hκ hs hv X₁ X₂ Bad hBad e he hP)

/-- **The contraction class of the shifted tagged union is the sum of the classes of the pieces.** -/
theorem shift_tunion_cls :
    nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ F (Fam.tπ X₁ X₂) ((X₁.tunion X₂ h00).shift Bad hBad e he).fin =
      nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ (leftNMC hc h00 hκ hs hv sp X₁ X₂ Bad hBad e he hP F) (Fam.tπ X₁ X₂)
          (restrict_hFin (shift_tleft_saturated h00 X₁ X₂ Bad hBad e he).1
            ((X₁.tunion X₂ h00).shift Bad hBad e he).fin) +
        nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ (rightNMC hc h00 hκ hs hv sp X₁ X₂ Bad hBad e he hP F) (Fam.tπ X₁ X₂)
          (restrict_hFin (shift_tright_saturated h00 X₁ X₂ Bad hBad e he).1
            ((X₁.tunion X₂ h00).shift Bad hBad e he).fin) := by
  refine cls_headStart_split h00 hc lin hκ hs hv sp.hsmall sp.hΓ F _ _
    (shift_tleft_saturated h00 X₁ X₂ Bad hBad e he) (shift_tright_saturated h00 X₁ X₂ Bad hBad e he)
    (shift_tleft_proper hc h00 hκ hs hv X₁ X₂ Bad hBad e he hP)
    (shift_tright_proper hc h00 hκ hs hv X₁ X₂ Bad hBad e he hP) ?_ ?_ k (Fam.tπ X₁ X₂) _
  · rw [Set.disjoint_left]
    rintro ⟨a, v⟩ hL hR
    exact Fam.tdisjoint X₁ X₂ h00 _ (((Fam.tleft X₁ X₂).mem_shift Bad hBad e he a v).mp hL)
      (((Fam.tright X₁ X₂).mem_shift Bad hBad e he a v).mp hR)
  · rintro ⟨a, v⟩ hq
    rcases ((X₁.tunion X₂ h00).mem_shift Bad hBad e he a v).mp hq with h | h
    · exact Or.inl (((Fam.tleft X₁ X₂).mem_shift Bad hBad e he a v).mpr h)
    · exact Or.inr (((Fam.tright X₁ X₂).mem_shift Bad hBad e he a v).mpr h)

/-- **The fibres of the left piece** are the fibres of `X₁` at the shifted point. -/
theorem left_fibre (a : Fin 1 → VF M)
    (hF : ∀ t : Fin k → RVInfinity M, {u : Fin (k + (X₁.r + X₂.r) + 1) → RVInfinity M |
      (a, u) ∈ ((Fam.tleft X₁ X₂).shift Bad hBad e he).A.carrier ∧ u ∘ Fam.tπ X₁ X₂ = t}.Finite)
    (hNZ : ∀ q ∈ ((Fam.tleft X₁ X₂).shift Bad hBad e he).A.carrier, ∀ i, (q.2 (Fam.tπ X₁ X₂ i)).val ≠ iRVZero)
    (hU : (FibreObjects.fibreObject T ((Fam.tleft X₁ X₂).shift Bad hBad e he).A
      (((X₁.tunion X₂ h00).shift Bad hBad e he).ω.restrict (shift_tleft_saturated h00 X₁ X₂ Bad hBad e he).1)
      a (Fam.tπ X₁ X₂) hF hNZ).doublyBounded) :
    BoundedClasses.cls (objOf hc (adjoin T a) _ hU) =
      clsExt (Transfer.ofSubset (B := BT (adjoin T (shiftPt Bad e a))) (C := BT (adjoin T a))
        (adjoin_shiftPt_subset Bad he a) (fun _ h => h)) (X₁.fibreCls hc (shiftPt Bad e a)) := by
  have h := cls_fibre_same hc ((Fam.tleft X₁ X₂).shift Bad hBad e he).A ((Fam.tleft X₁ X₂).shift Bad hBad e he).A
    (((X₁.tunion X₂ h00).shift Bad hBad e he).ω.restrict (shift_tleft_saturated h00 X₁ X₂ Bad hBad e he).1)
    ((Fam.tleft X₁ X₂).shift Bad hBad e he).ω a (Fam.tπ X₁ X₂) hF hNZ
    (((Fam.tleft X₁ X₂).shift Bad hBad e he).fin a) ((Fam.tleft X₁ X₂).shift Bad hBad e he).nz (fun u => Iff.rfl)
    (fun u h₁ h₂ => by
      have hm := ((Fam.tleft X₁ X₂).mem_shift Bad hBad e he a u).mp h₂
      refine (shift_tunion_form_left h00 X₁ X₂ Bad hBad e he a u _ hm).trans ?_
      exact ((Fam.tleft X₁ X₂).shift_form Bad hBad e he a u h₂).symm)
    hU (((Fam.tleft X₁ X₂).shift Bad hBad e he).fibre_bounded a)
  rw [h]
  have h2 := (Fam.tleft X₁ X₂).fibreCls_shift Bad hBad e he hc a
  rw [Fam.tleft_fibreCls] at h2
  exact h2

/-- **The fibres of the right piece** are the fibres of `X₂` at the shifted point. -/
theorem right_fibre (a : Fin 1 → VF M)
    (hF : ∀ t : Fin k → RVInfinity M, {u : Fin (k + (X₁.r + X₂.r) + 1) → RVInfinity M |
      (a, u) ∈ ((Fam.tright X₁ X₂).shift Bad hBad e he).A.carrier ∧ u ∘ Fam.tπ X₁ X₂ = t}.Finite)
    (hNZ : ∀ q ∈ ((Fam.tright X₁ X₂).shift Bad hBad e he).A.carrier, ∀ i, (q.2 (Fam.tπ X₁ X₂ i)).val ≠ iRVZero)
    (hU : (FibreObjects.fibreObject T ((Fam.tright X₁ X₂).shift Bad hBad e he).A
      (((X₁.tunion X₂ h00).shift Bad hBad e he).ω.restrict (shift_tright_saturated h00 X₁ X₂ Bad hBad e he).1)
      a (Fam.tπ X₁ X₂) hF hNZ).doublyBounded) :
    BoundedClasses.cls (objOf hc (adjoin T a) _ hU) =
      clsExt (Transfer.ofSubset (B := BT (adjoin T (shiftPt Bad e a))) (C := BT (adjoin T a))
        (adjoin_shiftPt_subset Bad he a) (fun _ h => h)) (X₂.fibreCls hc (shiftPt Bad e a)) := by
  have h := cls_fibre_same hc ((Fam.tright X₁ X₂).shift Bad hBad e he).A ((Fam.tright X₁ X₂).shift Bad hBad e he).A
    (((X₁.tunion X₂ h00).shift Bad hBad e he).ω.restrict (shift_tright_saturated h00 X₁ X₂ Bad hBad e he).1)
    ((Fam.tright X₁ X₂).shift Bad hBad e he).ω a (Fam.tπ X₁ X₂) hF hNZ
    (((Fam.tright X₁ X₂).shift Bad hBad e he).fin a) ((Fam.tright X₁ X₂).shift Bad hBad e he).nz (fun u => Iff.rfl)
    (fun u h₁ h₂ => by
      have hm := ((Fam.tright X₁ X₂).mem_shift Bad hBad e he a u).mp h₂
      refine (shift_tunion_form_right h00 X₁ X₂ Bad hBad e he a u _ hm).trans ?_
      exact ((Fam.tright X₁ X₂).shift_form Bad hBad e he a u h₂).symm)
    hU (((Fam.tright X₁ X₂).shift Bad hBad e he).fibre_bounded a)
  rw [h]
  have h2 := (Fam.tright X₁ X₂).fibreCls_shift Bad hBad e he hc a
  rw [Fam.tright_fibreCls] at h2
  exact h2

end Split

/-! ### The core: Lemma 7.14 on the two shifted unions -/

section Core

variable {j : ℕ} (X Y W : Fam (M := M) T (1 + j)) (Bad : Set (Fin 1 → VF M))
  (hBad : (T : Set M).Definable LRV (vfValues '' Bad)) (e : VF M) (he : e.val ∈ (T : Set M))
variable (hPX : ProperInvariant (T : Set M) ((X.tunion W h00).shift Bad hBad e he).A.carrier)
  (hPY : ProperInvariant (T : Set M) ((Y.tunion W h00).shift Bad hBad e he).A.carrier)

include hc hκ hs hv sp hPX hPY in
/-- **The core of the cancellation.** If `[X_a] + [W_a]` and `[Y_a] + [W_a]` are `μIsp^db`-related
at every point, and the shifts of `X ⊔ W` and `Y ⊔ W` are proper invariant, then for all
contractions of these shifts the classes of the copies of `X` and `Y` are related after adding one
class. -/
theorem cancel_core (hproj : (X.tunion W h00).proj = (Y.tunion W h00).proj)
    (hfib : ∀ a : Fin 1 → VF M, IspRel (X.fibreCls hc a + W.fibreCls hc a) (Y.fibreCls hc a + W.fibreCls hc a))
    (F' : NormalizedMeasuredContraction (G := G) ((X.tunion W h00).shift Bad hBad e he).A
      ((X.tunion W h00).shift Bad hBad e he).ω 1)
    (F'' : NormalizedMeasuredContraction (G := G) ((Y.tunion W h00).shift Bad hBad e he).A
      ((Y.tunion W h00).shift Bad hBad e he).ω 1) :
    ∃ Wc : Cls (BT T) (0 + 1 + (1 + j)),
      IspRel (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ (leftNMC hc h00 hκ hs hv sp X W Bad hBad e he hPX F') (Fam.tπ X W)
            (restrict_hFin (shift_tleft_saturated h00 X W Bad hBad e he).1
              ((X.tunion W h00).shift Bad hBad e he).fin) + Wc)
        (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ (leftNMC hc h00 hκ hs hv sp Y W Bad hBad e he hPY F'') (Fam.tπ Y W)
            (restrict_hFin (shift_tleft_saturated h00 Y W Bad hBad e he).1
              ((Y.tunion W h00).shift Bad hBad e he).fin) + Wc) := by
  -- the whole unions
  have h1 : IspRel (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ F' (Fam.tπ X W) ((X.tunion W h00).shift Bad hBad e he).fin)
      (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ F'' (Fam.tπ Y W) ((Y.tunion W h00).shift Bad hBad e he).fin) := by
    refine lemma714 hc h00 hκ hs hv T sp.V sp.hV sp.hVT sp.hTV sp.hnt sp.hsmall sp.hΓ
      ((X.tunion W h00).shift Bad hBad e he).A ((Y.tunion W h00).shift Bad hBad e he).A
      ((X.tunion W h00).shift Bad hBad e he).ω ((Y.tunion W h00).shift Bad hBad e he).ω hPX hPY ?_
      (Fam.tπ X W) (Fam.tπ Y W) ((X.tunion W h00).shift Bad hBad e he).fin ((Y.tunion W h00).shift Bad hBad e he).fin
      ((X.tunion W h00).shift Bad hBad e he).nz ((Y.tunion W h00).shift Bad hBad e he).nz (fun a _ => ?_) F' F''
    · intro a
      have hx := (X.tunion W h00).mem_proj_shift Bad hBad e he a
      have hy := (Y.tunion W h00).mem_proj_shift Bad hBad e he a
      rw [hproj] at hx
      exact hx.trans hy.symm
    · refine ⟨((X.tunion W h00).shift Bad hBad e he).fibre_bounded a,
        ((Y.tunion W h00).shift Bad hBad e he).fibre_bounded a, ?_⟩
      have ex := (X.tunion W h00).fibreCls_shift Bad hBad e he hc a
      have ey := (Y.tunion W h00).fibreCls_shift Bad hBad e he hc a
      rw [Fam.fibreCls_tunion] at ex ey
      show IspRel (((X.tunion W h00).shift Bad hBad e he).fibreCls hc a)
        (((Y.tunion W h00).shift Bad hBad e he).fibreCls hc a)
      rw [ex, ey]
      exact ispRel_ext _ (hfib (shiftPt Bad e a))
  -- the copies of `W`
  have h2 : IspRel
      (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ (rightNMC hc h00 hκ hs hv sp Y W Bad hBad e he hPY F'') (Fam.tπ Y W)
        (restrict_hFin (shift_tright_saturated h00 Y W Bad hBad e he).1 ((Y.tunion W h00).shift Bad hBad e he).fin))
      (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ (rightNMC hc h00 hκ hs hv sp X W Bad hBad e he hPX F') (Fam.tπ X W)
        (restrict_hFin (shift_tright_saturated h00 X W Bad hBad e he).1 ((X.tunion W h00).shift Bad hBad e he).fin)) := by
    have hpY := shift_tright_proper hc h00 hκ hs hv Y W Bad hBad e he hPY
    have hpX := shift_tright_proper hc h00 hκ hs hv X W Bad hBad e he hPX
    refine lemma714 hc h00 hκ hs hv T sp.V sp.hV sp.hVT sp.hTV sp.hnt sp.hsmall sp.hΓ
      ((Fam.tright Y W).shift Bad hBad e he).A ((Fam.tright X W).shift Bad hBad e he).A _ _ hpY hpX ?_
      (Fam.tπ Y W) (Fam.tπ X W) _ _ ((Fam.tright Y W).shift Bad hBad e he).nz
      ((Fam.tright X W).shift Bad hBad e he).nz (fun a _ => ?_) _ _
    · intro a
      have hy := (Fam.tright Y W).mem_proj_shift Bad hBad e he a
      have hx := (Fam.tright X W).mem_proj_shift Bad hBad e he a
      rw [Fam.proj_tright] at hx hy
      exact hy.trans hx.symm
    · refine ⟨fibre_doublyBounded _ hpY _ _ _ _ _, fibre_doublyBounded _ hpX _ _ _ _ _, ?_⟩
      rw [right_fibre hc h00 Y W Bad hBad e he a, right_fibre hc h00 X W Bad hBad e he a]
      exact Corollary715.ispRel_refl _
  refine ⟨nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ (rightNMC hc h00 hκ hs hv sp X W Bad hBad e he hPX F') (Fam.tπ X W)
    (restrict_hFin (shift_tright_saturated h00 X W Bad hBad e he).1 ((X.tunion W h00).shift Bad hBad e he).fin), ?_⟩
  rw [shift_tunion_cls hc h00 hκ hs hv sp X W Bad hBad e he hPX F',
    shift_tunion_cls hc h00 hκ hs hv sp Y W Bad hBad e he hPY F''] at h1
  exact Corollary715.ispRel_trans h1 (ispRel_add_pos (j := 1 + j) (Corollary715.ispRel_refl _) h2)

end Core

/-! ### The global statement -/

section Global

variable {j : ℕ}

include hc in
theorem Fam.proj_definable (Z : Fam (M := M) T k) : (T : Set M).Definable LRV (vfValues '' Z.proj) := by
  have h := ((RealBase.real_base_iff hc).mp (Lemma714Schema.vfProj_definable hc Z.A)).1
  convert h using 1
  ext z
  constructor
  · rintro ⟨a, ⟨u, hu⟩, rfl⟩
    exact ⟨a, rfl, u, hu⟩
  · rintro ⟨a, rfl, u, hu⟩
    exact ⟨a, ⟨u, hu⟩, rfl⟩

include hc hκ hs hv sp in
/-- The copy of a head-start family in a shifted union has the contraction class of the family,
when the family is invariant under the shift. -/
theorem left_ispRel (Zb : HS (G := G) T 0 (1 + j)) (W : Fam (M := M) T (1 + j)) (Bad : Set (Fin 1 → VF M))
    (hBad : (T : Set M).Definable LRV (vfValues '' Bad)) (e : VF M) (he : e.val ∈ (T : Set M))
    (hP : ProperInvariant (T : Set M) ((Zb.toFam.tunion W h00).shift Bad hBad e he).A.carrier)
    (hinv : ∀ (a : Fin 1 → VF M) (u : Fin Zb.r → RVInfinity M),
      ((a, u) ∈ Zb.A.carrier ↔ (shiftPt Bad e a, u) ∈ Zb.A.carrier) ∧
      ∀ (h : (a, u) ∈ Zb.A.carrier) (h' : (shiftPt Bad e a, u) ∈ Zb.A.carrier),
        (Zb.ω ⟨(a, u), h⟩).val = (Zb.ω ⟨(shiftPt Bad e a, u), h'⟩).val)
    (F : NormalizedMeasuredContraction (G := G) ((Zb.toFam.tunion W h00).shift Bad hBad e he).A
      ((Zb.toFam.tunion W h00).shift Bad hBad e he).ω 1)
    (FZ : NormalizedMeasuredContraction (G := G) Zb.A Zb.ω 1) :
    IspRel (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ (leftNMC hc h00 hκ hs hv sp Zb.toFam W Bad hBad e he hP F)
        (Fam.tπ Zb.toFam W) (restrict_hFin (shift_tleft_saturated h00 Zb.toFam W Bad hBad e he).1
          ((Zb.toFam.tunion W h00).shift Bad hBad e he).fin))
      (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ FZ Zb.π Zb.fin) := by
  have hpL := shift_tleft_proper hc h00 hκ hs hv Zb.toFam W Bad hBad e he hP
  refine lemma714 hc h00 hκ hs hv T sp.V sp.hV sp.hVT sp.hTV sp.hnt sp.hsmall sp.hΓ
    ((Fam.tleft Zb.toFam W).shift Bad hBad e he).A Zb.A _ Zb.ω hpL Zb.proper ?_ (Fam.tπ Zb.toFam W) Zb.π _ Zb.fin
    ((Fam.tleft Zb.toFam W).shift Bad hBad e he).nz Zb.nz (fun a _ => ?_) _ FZ
  · intro a
    have h1 := (Fam.tleft Zb.toFam W).mem_proj_shift Bad hBad e he a
    rw [Fam.proj_tleft] at h1
    refine h1.trans ?_
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, ((hinv a u).1).mpr hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, ((hinv a u).1).mp hu⟩
  · refine ⟨fibre_doublyBounded _ hpL _ _ _ _ _,
      fibre_doublyBounded Zb.A Zb.proper Zb.ω a Zb.π (Zb.fin a) Zb.nz, ?_⟩
    rw [left_fibre hc h00 Zb.toFam W Bad hBad e he a]
    have hx := cls_fibre_ext hc Zb.A Zb.ω a Zb.A Zb.ω (shiftPt Bad e a) Zb.π (Zb.fin a) Zb.nz (Zb.fin _) Zb.nz
      (Transfer.ofSubset (B := BT (adjoin T (shiftPt Bad e a))) (C := BT (adjoin T a))
        (adjoin_shiftPt_subset Bad he a) (fun _ h => h))
      (fun u => (hinv a u).1) (fun u h₁ h₂ => (hinv a u).2 h₁ h₂)
      (fibre_doublyBounded Zb.A Zb.proper Zb.ω a Zb.π (Zb.fin a) Zb.nz)
      (fibre_doublyBounded Zb.A Zb.proper Zb.ω _ Zb.π (Zb.fin _) Zb.nz)
    rw [hx]
    exact Corollary715.ispRel_refl _

include hc hκ hs hv sp in
/-- **From a cancelling family to the global relation.** Let `Xb`, `Yb` be head-start families in
one variable, of degree `1 + j`, and let `U` be a `T`-definable family such that `[Xb_a] + [U_a]`
and `[Yb_a] + [U_a]` are `μIsp^db`-related over `T⟨a⟩` at every point `a`. If `T` has points of
value above any named value, then the contraction classes of `Xb` and `Yb` are `μIsp^db`-related
over `T` after adding one class. -/
theorem cancel_global (Xb Yb : HS (G := G) T 0 (1 + j)) (U : Fam (M := M) T (1 + j))
    (hU : ∀ a : Fin 1 → VF M, IspRel (Xb.fibreCls hc a + U.fibreCls hc a) (Yb.fibreCls hc a + U.fibreCls hc a))
    (hpt : ∀ γ : Gamma M, GammaNamed (T : Set M) γ →
      ∃ (e : VF M) (_ : e ≠ 0), e.val ∈ (T : Set M) ∧ γ.val < vfValue e) :
    ∃ Wc : Cls (BT T) (0 + 1 + (1 + j)), ∀ (FX : NormalizedMeasuredContraction (G := G) Xb.A Xb.ω 1)
      (FY : NormalizedMeasuredContraction (G := G) Yb.A Yb.ω 1),
      IspRel (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ FX Xb.π Xb.fin + Wc)
        (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ FY Yb.π Yb.fin + Wc) := by
  have hE := (Fam.proj_definable hc Xb.toFam).union (Fam.proj_definable hc Yb.toFam)
  rw [← Set.image_union] at hE
  have hU' : ∀ a : Fin 1 → VF M, IspRel (Xb.toFam.fibreCls hc a + (U.restrict _ hE).fibreCls hc a)
      (Yb.toFam.fibreCls hc a + (U.restrict _ hE).fibreCls hc a) := by
    intro a
    by_cases ha : a ∈ Xb.toFam.proj ∪ Yb.toFam.proj
    · rw [Fam.fibreCls_restrict_of_mem hc U _ hE ha]
      exact hU a
    · rw [Fam.fibreCls_restrict_of_not_mem hc U _ hE ha,
        Fam.fibreCls_eq_zero hc Xb.toFam (fun h => ha (Or.inl h)),
        Fam.fibreCls_eq_zero hc Yb.toFam (fun h => ha (Or.inr h))]
      exact Corollary715.ispRel_refl _
  obtain ⟨Wf, hWf⟩ : ∃ Wf : Fam (M := M) T (1 + j),
      Wf = (U.restrict _ hE).tunion (Xb.toFam.tunion Yb.toFam h00) h00 := ⟨_, rfl⟩
  have hWproj : Wf.proj = Xb.toFam.proj ∪ Yb.toFam.proj := by
    rw [hWf, Fam.proj_tunion, Fam.proj_tunion, Fam.proj_restrict]
    ext a
    constructor
    · rintro (⟨-, h⟩ | h)
      · exact h
      · exact h
    · intro h
      exact Or.inr h
  have hWfib : ∀ a : Fin 1 → VF M, IspRel (Xb.toFam.fibreCls hc a + Wf.fibreCls hc a)
      (Yb.toFam.fibreCls hc a + Wf.fibreCls hc a) := by
    intro a
    rw [hWf, Fam.fibreCls_tunion, ← add_assoc, ← add_assoc]
    exact ispRel_add_pos (hU' a) (Corollary715.ispRel_refl _)
  have hprojX : (Xb.toFam.tunion Wf h00).proj = Xb.toFam.proj ∪ Yb.toFam.proj := by
    rw [Fam.proj_tunion, hWproj]
    ext a
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact h
    · intro h
      exact Or.inr h
  have hprojY : (Yb.toFam.tunion Wf h00).proj = Xb.toFam.proj ∪ Yb.toFam.proj := by
    rw [Fam.proj_tunion, hWproj]
    ext a
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact h
    · intro h
      exact Or.inr h
  obtain ⟨βX, hβX⟩ := Xb.proper.vfBounded
  obtain ⟨βY, hβY⟩ := Yb.proper.vfBounded
  have hbd : ∀ a ∈ Xb.toFam.proj ∪ Yb.toFam.proj, (min βX βY).val ≤ vfValue (a 0) := by
    rintro a (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact (show (min βX βY).val ≤ βX.val from min_le_left _ _).trans (hβX (a, u) hu 0)
    · exact (show (min βX βY).val ≤ βY.val from min_le_right _ _).trans (hβY (a, u) hu 0)
  have hVFX : VFBounded (Xb.toFam.tunion Wf h00).A.carrier :=
    Fam.vfBounded_of_proj _ (min βX βY) (fun a ha => hbd a (hprojX ▸ ha))
  have hVFY : VFBounded (Yb.toFam.tunion Wf h00).A.carrier :=
    Fam.vfBounded_of_proj _ (min βX βY) (fun a ha => hbd a (hprojY ▸ ha))
  obtain ⟨CX, hCXf, hCXdef, hCX⟩ := (Xb.toFam.tunion Wf h00).exists_shift_regular h00 hc hκ hs hv hVFX
  obtain ⟨CY, hCYf, hCYdef, hCY⟩ := (Yb.toFam.tunion Wf h00).exists_shift_regular h00 hc hκ hs hv hVFY
  have hCdef : (T : Set M).Definable LRV (vfValues '' (CX ∪ CY)) := by
    rw [Set.image_union]
    exact hCXdef.union hCYdef
  obtain ⟨δX, hδX, h1X, hinvX⟩ := Xb.uniform hc h00 hκ hs hv sp
  obtain ⟨δY, hδY, h1Y, hinvY⟩ := Yb.uniform hc h00 hκ hs hv sp
  obtain ⟨e, he0, heT, hγ, heX, heY, hsep⟩ := exists_shift_point hpt δX δY hδX hδY h1X h1Y (CX ∪ CY)
    (hCXf.union hCYf)
  obtain ⟨hPX, hLX⟩ := hCX (CX ∪ CY) (hCXf.union hCYf) hCdef Set.subset_union_left e he0 heT hγ hsep
  obtain ⟨hPY, hLY⟩ := hCY (CX ∪ CY) (hCXf.union hCYf) hCdef Set.subset_union_right e he0 heT hγ hsep
  obtain ⟨F'⟩ := exists_nmc hc h00 hκ hs hv sp _ hPX _ hLX
  obtain ⟨F''⟩ := exists_nmc hc h00 hκ hs hv sp _ hPY _ hLY
  obtain ⟨Wc, hWc⟩ := cancel_core hc h00 hκ hs hv sp Xb.toFam Yb.toFam Wf (badSet (CX ∪ CY) (finiteValue e he0))
    (badSet_definable hCdef hγ) e heT hPX hPY (hprojX.trans hprojY.symm) hWfib F' F''
  refine ⟨Wc, fun FX FY => ?_⟩
  have hcong : ∀ δ : Gamma M, δ.val < vfValue e → ∀ a : Fin 1 → VF M,
      Congruent (fun _ => δ) a (shiftPt (badSet (CX ∪ CY) (finiteValue e he0)) e a) := by
    intro δ hδ a i
    unfold shiftPt
    split_ifs
    · show δ.val < vfValue (a i - (a i + e))
      rw [show a i - (a i + e) = -e by ring, DiamondIntegral.Section7.Lemma720.vfValue_neg hv]
      exact hδ
    · show δ.val < vfValue (a i - a i)
      rw [sub_self]
      exact gamma_lt_value_zero δ
  have hLX' := left_ispRel hc h00 hκ hs hv sp Xb Wf (badSet (CX ∪ CY) (finiteValue e he0))
    (badSet_definable hCdef hγ) e heT hPX
    (fun a u => ⟨⟨fun h => (hinvX _ _ (hcong δX heX a) u h).1, fun h => (hinvX _ _ (hcong δX heX a).symm u h).1⟩,
      fun h _ => ((hinvX _ _ (hcong δX heX a) u h).2).symm⟩) F' FX
  have hLY' := left_ispRel hc h00 hκ hs hv sp Yb Wf (badSet (CX ∪ CY) (finiteValue e he0))
    (badSet_definable hCdef hγ) e heT hPY
    (fun a u => ⟨⟨fun h => (hinvY _ _ (hcong δY heY a) u h).1, fun h => (hinvY _ _ (hcong δY heY a).symm u h).1⟩,
      fun h _ => ((hinvY _ _ (hcong δY heY a) u h).2).symm⟩) F'' FY
  exact Corollary715.ispRel_trans
    (ispRel_add_pos (j := 1 + j) (Corollary715.ispRel_symm hLX') (Corollary715.ispRel_refl Wc))
    (Corollary715.ispRel_trans hWc (ispRel_add_pos (j := 1 + j) hLY' (Corollary715.ispRel_refl Wc)))

include hc hκ hs hv sp in
/-- **Lemma 7.14 with cancellation, in one variable.** Let `Xb`, `Yb` be head-start families in one
variable, of degree `1 + j`, over `T`. Suppose that for every point `a` some `T`-definable family
`U` cancels at `a`: `[Xb_a] + [U_a]` and `[Yb_a] + [U_a]` are `μIsp^db`-related over `T⟨a⟩`. If `T`
has points of value above any named value, then the contraction classes of `Xb` and `Yb` are
`μIsp^db`-related over `T` after adding one class. -/
theorem cancel_fibrewise (Xb Yb : HS (G := G) T 0 (1 + j))
    (h : ∀ a : Fin 1 → VF M, ∃ U : Fam (M := M) T (1 + j),
      IspRel (Xb.fibreCls hc a + U.fibreCls hc a) (Yb.fibreCls hc a + U.fibreCls hc a))
    (hpt : ∀ γ : Gamma M, GammaNamed (T : Set M) γ →
      ∃ (e : VF M) (_ : e ≠ 0), e.val ∈ (T : Set M) ∧ γ.val < vfValue e) :
    ∃ Wc : Cls (BT T) (0 + 1 + (1 + j)), ∀ (FX : NormalizedMeasuredContraction (G := G) Xb.A Xb.ω 1)
      (FY : NormalizedMeasuredContraction (G := G) Yb.A Yb.ω 1),
      IspRel (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ FX Xb.π Xb.fin + Wc)
        (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ FY Yb.π Yb.fin + Wc) := by
  obtain ⟨U, hU⟩ := exists_cancel_family hc h00 hκ hs sp.hsmall Xb.toFam Yb.toFam h
  exact cancel_global hc h00 hκ hs hv sp Xb Yb U hU hpt

end Global

end FourierSection2.Bounded
