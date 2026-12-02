import FourierSection2.BoundedCancelLevels
import FourierSection2.BoundedSliceVF
import «section 7».PieceCombination

/-!
# The head-start family of an object of `μ_Γ VF^⋄` (Lemma A, links)

* `vfObject_levels`: the level sets of the form of an object are open.
* `hsVF Z`: the head-start family (with head start `0`) of an object `Z` of degree `p + 2`.
  `hsVF_cls`: its head-start class is related to the class of any contraction of `Z`.
* `VFSliceCancel Z₁ Z₂ a`: the contraction classes over `T⟨a⟩` of the slices of `Z₁` and `Z₂` at
  `a` are related after adding one class; `hsVF_sliceCancel_iff`: this is `SliceCancel` for the
  head-start families.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondStandardContraction
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.Lemma714Reduce
open DiamondIntegral.Section7.FibreObjects DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.FirstStage

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hv in
/-- The level sets of the form of an object are open. -/
theorem vfObject_levels {S : Set M} {n : ℕ} (Z : VFObject (M := M) S n) (u : Fin Z.labels → RVInfinity M)
    (γ : Gamma M) :
    IsOpen {a : Fin n → VF M | (a, u) ∈ Z.carrier.carrier ∧ gammaFormExtension Z.form (a, u) = γ} := by
  have h := ((Z.levelSet_geometry γ).clopen_fibres hv u).isOpen
  convert h using 1
  ext a
  constructor
  · rintro ⟨hm, hval⟩
    refine ⟨hm, ?_⟩
    rw [gammaFormExtension, dite_eq_left hm] at hval
    exact hval
  · rintro ⟨hm, hval⟩
    refine ⟨hm, ?_⟩
    rw [gammaFormExtension, dite_eq_left hm]
    exact hval

variable {T : LRV.Substructure M} (sp : Supp (G := G) T κ) {p : ℕ}

/-- **The head-start family of an object of degree `p + 2`.** -/
def hsVF (Z : VFObject (M := M) (T : Set M) (p + 1 + 1)) : HS (G := G) T (p + 1) 0 where
  r := Z.labels
  A := reindexedVFSet Z.carrier 1
  ω := ωr Z.carrier Z.form 1
  π := Fin.elim0
  proper := reindexedVFSet_properInvariant Z.carrier 1 Z.proper
  fin := hFinR Fin.elim0 (object_hFin Z Fin.elim0)
  nz := fun _ _ i => i.elim0
  levels := fun u γ => by
    have h := vfObject_levels hv Z u γ
    convert h using 1
    ext a
    constructor
    · rintro ⟨hm, hval⟩
      have hm' := (mem_reindexed_one Z.carrier a u).mp hm
      refine ⟨hm', ?_⟩
      rw [gammaFormExtension, dite_eq_left hm] at hval
      rw [gammaFormExtension, dite_eq_left hm', ← hval]
      exact (ωr_one Z.carrier Z.form a u hm).symm
    · rintro ⟨hm', hval⟩
      have hm := (mem_reindexed_one Z.carrier a u).mpr hm'
      refine ⟨hm, ?_⟩
      rw [gammaFormExtension, dite_eq_left hm'] at hval
      rw [gammaFormExtension, dite_eq_left hm, ← hval]
      exact ωr_one Z.carrier Z.form a u hm
  D := prepContrOf (Classical.choice (exists_nmc hc h00 hκ hs hv sp Z.carrier Z.proper Z.form
    (vfObject_levels hv Z))) h00 hc hκ hs hv sp.hsmall sp.hΓ Z.proper

/-- **The head-start class of the family of an object** is related to the class of any contraction
of the object. -/
theorem hsVF_cls (Z : VFObject (M := M) (T : Set M) (p + 1 + 1))
    (F : NormalizedMeasuredContraction (G := G) Z.carrier Z.form 1) :
    IspRel ((hsVF hc h00 hκ hs hv sp Z).cls hc h00 hκ hs sp)
      (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ F Fin.elim0 (object_hFin Z Fin.elim0)) := by
  have e := cls_prepContrOf (Classical.choice (exists_nmc hc h00 hκ hs hv sp Z.carrier Z.proper Z.form
    (vfObject_levels hv Z))) h00 hc hκ hs hv sp.hsmall sp.hΓ Z.proper Fin.elim0 (object_hFin Z Fin.elim0)
  have h2 := nmcCls_ispRel_of_same hc h00 hκ hs hv sp Z.carrier Z.carrier Z.form Z.form Z.proper Z.proper
    (fun _ => Iff.rfl) (fun _ _ _ => rfl) Fin.elim0 (object_hFin Z Fin.elim0) (object_hFin Z Fin.elim0)
    (fun _ _ i => i.elim0) (Classical.choice (exists_nmc hc h00 hκ hs hv sp Z.carrier Z.proper Z.form
      (vfObject_levels hv Z))) F
  show IspRel ((prepContrOf _ h00 hc hκ hs hv sp.hsmall sp.hΓ Z.proper).cls hc h00 hκ hs sp.hsmall Fin.elim0
    (hFinR Fin.elim0 (object_hFin Z Fin.elim0))) _
  rw [e]
  exact h2

/-- The slice of an object at a point of the first coordinate, over `T⟨a⟩`. -/
abbrev sliceAdj (Z : VFObject (M := M) (T : Set M) (p + 1 + 1)) (a : Fin 1 → VF M) :
    VFObject (M := M) (adjoin T a : Set M) (p + 1) :=
  sliceVF Z (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0)

/-- The contraction classes over `T⟨a⟩` of the slices at `a` are related after adding one class. -/
def VFSliceCancel (Z₁ Z₂ : VFObject (M := M) (T : Set M) (p + 1 + 1)) (a : Fin 1 → VF M) : Prop :=
  ∃ w : Cls (BT (adjoin T a)) (p + 1 + 0),
    ∀ (F₁ : NormalizedMeasuredContraction (G := G) (sliceAdj Z₁ a).carrier (sliceAdj Z₁ a).form 1)
      (F₂ : NormalizedMeasuredContraction (G := G) (sliceAdj Z₂ a).carrier (sliceAdj Z₂ a).form 1),
      IspRel (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a).hsmall (sp.adjoin hc hκ a).hΓ F₁ Fin.elim0
            (object_hFin (sliceAdj Z₁ a) Fin.elim0) + w)
        (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a).hsmall (sp.adjoin hc hκ a).hΓ F₂ Fin.elim0
            (object_hFin (sliceAdj Z₂ a) Fin.elim0) + w)

/-- The slices of the head-start family and of the object have related contraction classes. -/
theorem hsVF_slice_rel (Z : VFObject (M := M) (T : Set M) (p + 1 + 1)) (a : Fin 1 → VF M)
    (F : NormalizedMeasuredContraction (G := G)
      (sliceFirst (hsVF hc h00 hκ hs hv sp Z).A (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0))
      (sliceFirstForm (hsVF hc h00 hκ hs hv sp Z).A (hsVF hc h00 hκ hs hv sp Z).ω (a 0) (subset_adjoin a)
        (coordinate_mem_adjoin a 0)) 1)
    (F' : NormalizedMeasuredContraction (G := G) (sliceAdj Z a).carrier (sliceAdj Z a).form 1) :
    IspRel (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a).hsmall (sp.adjoin hc hκ a).hΓ F Fin.elim0
        (fun y t => (hsVF hc h00 hκ hs hv sp Z).fin (consPt (a 0) y) t))
      (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a).hsmall (sp.adjoin hc hκ a).hΓ F' Fin.elim0
        (object_hFin (sliceAdj Z a) Fin.elim0)) :=
  nmcCls_ispRel_of_same hc h00 hκ hs hv (sp.adjoin hc hκ a) _ _ _ _
    (sliceFirst_proper (hsVF hc h00 hκ hs hv sp Z).proper (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0))
    (sliceAdj Z a).proper
    (fun q => mem_reindexed_one Z.carrier (consPt (a 0) q.1) q.2)
    (fun q h₁ _ => ωr_one Z.carrier Z.form (consPt (a 0) q.1) q.2 h₁)
    Fin.elim0 _ _ (fun _ _ i => i.elim0) F F'

include hv in
/-- **The slice hypothesis for the head-start families is the slice hypothesis for the objects.** -/
theorem hsVF_sliceCancel_iff (Z₁ Z₂ : VFObject (M := M) (T : Set M) (p + 1 + 1)) (a : Fin 1 → VF M) :
    SliceCancel hc h00 hκ hs hv sp (hsVF hc h00 hκ hs hv sp Z₁) (hsVF hc h00 hκ hs hv sp Z₂) a ↔
      VFSliceCancel hc h00 hκ hs hv sp Z₁ Z₂ a := by
  constructor
  · rintro ⟨w, F₁, F₂, hw⟩
    refine ⟨w, fun F₁' F₂' => ?_⟩
    have r1 := hsVF_slice_rel hc h00 hκ hs hv sp Z₁ a F₁ F₁'
    have r2 := hsVF_slice_rel hc h00 hκ hs hv sp Z₂ a F₂ F₂'
    exact Corollary715.ispRel_trans
      (PieceCombination.ispRel_add (k := p) (Corollary715.ispRel_symm r1) (Corollary715.ispRel_refl w))
      (Corollary715.ispRel_trans hw (PieceCombination.ispRel_add (k := p) r2 (Corollary715.ispRel_refl w)))
  · rintro ⟨w, hw⟩
    obtain ⟨F₁⟩ := exists_nmc hc h00 hκ hs hv (sp.adjoin hc hκ a) _
      (sliceFirst_proper (hsVF hc h00 hκ hs hv sp Z₁).proper (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0)) _
      (sliceFirst_levels (hsVF hc h00 hκ hs hv sp Z₁).ω (hsVF hc h00 hκ hs hv sp Z₁).levels (a 0)
        (subset_adjoin a) (coordinate_mem_adjoin a 0))
    obtain ⟨F₂⟩ := exists_nmc hc h00 hκ hs hv (sp.adjoin hc hκ a) _
      (sliceFirst_proper (hsVF hc h00 hκ hs hv sp Z₂).proper (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0)) _
      (sliceFirst_levels (hsVF hc h00 hκ hs hv sp Z₂).ω (hsVF hc h00 hκ hs hv sp Z₂).levels (a 0)
        (subset_adjoin a) (coordinate_mem_adjoin a 0))
    obtain ⟨F₁'⟩ := exists_nmc hc h00 hκ hs hv (sp.adjoin hc hκ a) (sliceAdj Z₁ a).carrier (sliceAdj Z₁ a).proper
      (sliceAdj Z₁ a).form (vfObject_levels hv (sliceAdj Z₁ a))
    obtain ⟨F₂'⟩ := exists_nmc hc h00 hκ hs hv (sp.adjoin hc hκ a) (sliceAdj Z₂ a).carrier (sliceAdj Z₂ a).proper
      (sliceAdj Z₂ a).form (vfObject_levels hv (sliceAdj Z₂ a))
    refine ⟨w, F₁, F₂, ?_⟩
    have r1 := hsVF_slice_rel hc h00 hκ hs hv sp Z₁ a F₁ F₁'
    have r2 := hsVF_slice_rel hc h00 hκ hs hv sp Z₂ a F₂ F₂'
    exact Corollary715.ispRel_trans (PieceCombination.ispRel_add (k := p) r1 (Corollary715.ispRel_refl w))
      (Corollary715.ispRel_trans (hw F₁' F₂')
        (PieceCombination.ispRel_add (k := p) (Corollary715.ispRel_symm r2) (Corollary715.ispRel_refl w)))

end FourierSection2.Bounded
