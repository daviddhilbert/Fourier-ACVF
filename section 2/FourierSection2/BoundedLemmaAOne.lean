import FourierSection2.BoundedSliceLink
import FourierSection2.BoundedReduce

/-!
# Lemma A in one variable, for a homogeneous pair

`Setting.vfSliceCancel_iff`: over a setting `S` whose base at the point `a` transfers to `T⟨a⟩`,
the slice hypothesis for two objects `Z₁`, `Z₂` at `a` holds iff the slices of `Z₁` and `Z₂` at
`a` have the same class in `K μ_Γ VF^⋄[*]` over the base of `S⟨a⟩`.

`Setting.fibrewise_one`: for such a setting, two objects of degree `1 + k` whose fibres have the
same class in `KRC^⋄` over the base of `S⟨a⟩` at every point `a` have the same integral. The
stabilized objects are `X × (𝒪 × 𝔐)ᴺ⁺¹` (`stabObj`); the level `N` is uniform by
`cancel_rel_levels`.

`Setting.lemmaA_hom_one`: **Lemma A in one variable for a homogeneous pair**, over the base of any
setting: equal values at every point give equal integrals. It is `fibrewise_one` for the reduced
setting.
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
open DiamondIntegral.Section6.DiamondStandardContraction DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.Lemma714Reduce
open DiamondIntegral.Section7.KernelBaseChange DiamondIntegral.Section7.StageBaseChange
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF] (S : Setting M)

/-- The slice of an object at a point of the first coordinate, over the base of `S⟨a⟩`. -/
abbrev sliceAt {p : ℕ} (Z : VFObject (M := M) (S.C.base : Set M) (p + 1 + 1)) (a : Fin 1 → VF M) :
    VFObject (M := M) ((S.extendVF a).C.base : Set M) (p + 1) :=
  Bounded.sliceVF Z (a 0) (S.base_le_extendVF a).1 (S.extendVF_contains a 0)

/-- The contraction class of a slice over `T⟨a⟩`, moved to the base of `S⟨a⟩`, is related to the
contraction class of the slice over that base. -/
theorem slice_ext_rel {p : ℕ} (Z : VFObject (M := M) (S.C.base : Set M) (p + 1 + 1)) (a : Fin 1 → VF M)
    (F : NormalizedMeasuredContraction (G := ModelValueGroup M) (Bounded.sliceAdj Z a).carrier
      (Bounded.sliceAdj Z a).form 1)
    (G' : NormalizedMeasuredContraction (G := ModelValueGroup M) (S.sliceAt Z a).carrier (S.sliceAt Z a).form 1) :
    IspRel (clsExt (Transfer.ofSubset (B := BT (adjoin S.C.base a)) (C := BT (S.extendVF a).C.base)
          (S.adjoin_subset_extendVF a) (fun _ h => h))
        (Bounded.nmcCls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
          (S.supp.adjoin S.hc S.C.uncountable a).hsmall (S.supp.adjoin S.hc S.C.uncountable a).hΓ F Fin.elim0
          (object_hFin (Bounded.sliceAdj Z a) Fin.elim0)))
      (Bounded.nmcCls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
        (S.extendVF a).C.small (S.extendVF a).nontrivialGamma G' Fin.elim0
        (object_hFin (S.sliceAt Z a) Fin.elim0)) := by
  rw [← Bounded.nmcCls_extend S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.supp.adjoin S.hc S.C.uncountable a).hsmall (S.supp.adjoin S.hc S.C.uncountable a).hΓ
    (S.adjoin_subset_extendVF a) (S.extendVF a).C.small (S.extendVF a).nontrivialGamma F Fin.elim0
    (object_hFin (Bounded.sliceAdj Z a) Fin.elim0)]
  exact Bounded.nmcCls_ispRel_of_same S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.extendVF a).supp _ _ _ _
    ((Bounded.sliceAdj Z a).proper.base_mono (S.adjoin_subset_extendVF a)) (S.sliceAt Z a).proper
    (fun _ => Iff.rfl) (fun _ _ _ => rfl) Fin.elim0 _ _ (fun _ _ i => i.elim0) _ G'

/-- **The slice hypothesis is equality of the classes of the slices over the base of `S⟨a⟩`.** -/
theorem vfSliceCancel_iff {p : ℕ} (Z₁ Z₂ : VFObject (M := M) (S.C.base : Set M) (p + 1 + 1)) (a : Fin 1 → VF M)
    (htr : Transfer (BT (S.extendVF a).C.base) (BT (adjoin S.C.base a))) :
    Bounded.VFSliceCancel S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp Z₁ Z₂ a ↔
      (Bounded.cls S.hc (S.sliceAt Z₁ a) :
          Bounded.KD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M)) =
        Bounded.cls S.hc (S.sliceAt Z₂ a) := by
  obtain ⟨F₁⟩ := Bounded.exists_nmc S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.supp.adjoin S.hc S.C.uncountable a) (Bounded.sliceAdj Z₁ a).carrier (Bounded.sliceAdj Z₁ a).proper
    (Bounded.sliceAdj Z₁ a).form (Bounded.vfObject_levels modelValued_compatible (Bounded.sliceAdj Z₁ a))
  obtain ⟨F₂⟩ := Bounded.exists_nmc S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.supp.adjoin S.hc S.C.uncountable a) (Bounded.sliceAdj Z₂ a).carrier (Bounded.sliceAdj Z₂ a).proper
    (Bounded.sliceAdj Z₂ a).form (Bounded.vfObject_levels modelValued_compatible (Bounded.sliceAdj Z₂ a))
  obtain ⟨G₁⟩ := Bounded.exists_nmc S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.extendVF a).supp (S.sliceAt Z₁ a).carrier (S.sliceAt Z₁ a).proper (S.sliceAt Z₁ a).form
    (Bounded.vfObject_levels modelValued_compatible (S.sliceAt Z₁ a))
  obtain ⟨G₂⟩ := Bounded.exists_nmc S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.extendVF a).supp (S.sliceAt Z₂ a).carrier (S.sliceAt Z₂ a).proper (S.sliceAt Z₂ a).form
    (Bounded.vfObject_levels modelValued_compatible (S.sliceAt Z₂ a))
  have r1 := S.slice_ext_rel Z₁ a F₁ G₁
  have r2 := S.slice_ext_rel Z₂ a F₂ G₂
  constructor
  · rintro ⟨w, hw⟩
    have h1 := ispRel_ext (Transfer.ofSubset (B := BT (adjoin S.C.base a)) (C := BT (S.extendVF a).C.base)
      (S.adjoin_subset_extendVF a) (fun _ h => h)) (hw F₁ F₂)
    rw [map_add, map_add] at h1
    refine ((S.extendVF a).cls_eq_iff_cancel (S.sliceAt Z₁ a) (S.sliceAt Z₂ a) G₁ G₂).mpr
      ⟨clsExt (Transfer.ofSubset (B := BT (adjoin S.C.base a)) (C := BT (S.extendVF a).C.base)
        (S.adjoin_subset_extendVF a) (fun _ h => h)) w, ?_⟩
    exact Corollary715.ispRel_trans
      (PieceCombination.ispRel_add (k := p) (Corollary715.ispRel_symm r1) (Corollary715.ispRel_refl _))
      (Corollary715.ispRel_trans h1 (PieceCombination.ispRel_add (k := p) r2 (Corollary715.ispRel_refl _)))
  · intro h
    obtain ⟨w, hw⟩ := ((S.extendVF a).cls_eq_iff_cancel (S.sliceAt Z₁ a) (S.sliceAt Z₂ a) G₁ G₂).mp h
    have h2 : IspRel
        (clsExt (Transfer.ofSubset (B := BT (adjoin S.C.base a)) (C := BT (S.extendVF a).C.base)
          (S.adjoin_subset_extendVF a) (fun _ h => h))
          (Bounded.nmcCls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
            (S.supp.adjoin S.hc S.C.uncountable a).hsmall (S.supp.adjoin S.hc S.C.uncountable a).hΓ F₁ Fin.elim0
            (object_hFin (Bounded.sliceAdj Z₁ a) Fin.elim0)) + w)
        (clsExt (Transfer.ofSubset (B := BT (adjoin S.C.base a)) (C := BT (S.extendVF a).C.base)
          (S.adjoin_subset_extendVF a) (fun _ h => h))
          (Bounded.nmcCls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
            (S.supp.adjoin S.hc S.C.uncountable a).hsmall (S.supp.adjoin S.hc S.C.uncountable a).hΓ F₂ Fin.elim0
            (object_hFin (Bounded.sliceAdj Z₂ a) Fin.elim0)) + w) :=
      Corollary715.ispRel_trans (PieceCombination.ispRel_add (k := p) r1 (Corollary715.ispRel_refl _))
        (Corollary715.ispRel_trans hw
          (PieceCombination.ispRel_add (k := p) (Corollary715.ispRel_symm r2) (Corollary715.ispRel_refl _)))
    have h3 := ispRel_ext htr h2
    rw [map_add, map_add, Bounded.clsExt_clsExt _ htr (fun h => h), Bounded.clsExt_clsExt _ htr (fun h => h),
      Bounded.clsExt_self, Bounded.clsExt_self] at h3
    refine ⟨clsExt htr w, fun F₁' F₂' => ?_⟩
    have s1 := Bounded.nmcCls_ispRel_of_same S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
      (S.supp.adjoin S.hc S.C.uncountable a) _ _ _ _ (Bounded.sliceAdj Z₁ a).proper (Bounded.sliceAdj Z₁ a).proper
      (fun _ => Iff.rfl) (fun _ _ _ => rfl) Fin.elim0 (object_hFin (Bounded.sliceAdj Z₁ a) Fin.elim0)
      (object_hFin (Bounded.sliceAdj Z₁ a) Fin.elim0) (fun _ _ i => i.elim0) F₁' F₁
    have s2 := Bounded.nmcCls_ispRel_of_same S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
      (S.supp.adjoin S.hc S.C.uncountable a) _ _ _ _ (Bounded.sliceAdj Z₂ a).proper (Bounded.sliceAdj Z₂ a).proper
      (fun _ => Iff.rfl) (fun _ _ _ => rfl) Fin.elim0 (object_hFin (Bounded.sliceAdj Z₂ a) Fin.elim0)
      (object_hFin (Bounded.sliceAdj Z₂ a) Fin.elim0) (fun _ _ i => i.elim0) F₂ F₂'
    exact Corollary715.ispRel_trans (PieceCombination.ispRel_add (k := p) s1 (Corollary715.ispRel_refl _))
      (Corollary715.ispRel_trans h3 (PieceCombination.ispRel_add (k := p) s2 (Corollary715.ispRel_refl _)))

/-! ### The stabilized objects -/

section One

variable {k : ℕ}

/-- The object `(𝒪 × 𝔐)ᴺ⁺¹`. -/
def stab (N : ℕ) : VFObject (M := M) (S.C.base : Set M) (Bounded.uDeg 0 (N + 1)) :=
  Bounded.uPowObj S.hc (Bounded.pointObject S.hc (S.C.base : Set M)) (N + 1)

theorem cls_stab (N : ℕ) :
    (Bounded.cls S.hc (S.stab N) : Bounded.KD S.hc (ModelValueGroup M) (S.C.base : Set M)) =
      Bounded.uD S.hc (ModelValueGroup M) (S.C.base : Set M) ^ (N + 1) := by
  rw [stab, Bounded.cls_uPowObj]
  have h1 : (Bounded.cls S.hc (Bounded.pointObject S.hc (S.C.base : Set M)) :
      Bounded.KD S.hc (ModelValueGroup M) (S.C.base : Set M)) = 1 := ringClass_one _ _ _
  rw [h1, one_mul]

theorem stab_degree (N : ℕ) : (1 + k) + Bounded.uDeg 0 (N + 1) = (1 + k) + Bounded.uDeg 0 N + 1 + 1 := rfl

theorem stab_degree' (N : ℕ) : k + Bounded.uDeg 0 (N + 1) = (1 + k) + Bounded.uDeg 0 N + 1 := by
  show k + (Bounded.uDeg 0 N + (1 + 1)) = _
  omega

/-- **The stabilized object** `X × (𝒪 × 𝔐)ᴺ⁺¹`, read in a degree of the form `p + 1 + 1`. -/
def stabObj (X : VFObject (M := M) (S.C.base : Set M) (1 + k)) (N : ℕ) :
    VFObject (M := M) (S.C.base : Set M) ((1 + k) + Bounded.uDeg 0 N + 1 + 1) :=
  Bounded.permObj (finCongr (stab_degree (k := k) N)) (VFObject.product S.hc X (S.stab N))

theorem cls_stabObj (X : VFObject (M := M) (S.C.base : Set M) (1 + k)) (N : ℕ) :
    (Bounded.cls S.hc (S.stabObj X N) : Bounded.KD S.hc (ModelValueGroup M) (S.C.base : Set M)) =
      Bounded.cls S.hc X * Bounded.uD S.hc (ModelValueGroup M) (S.C.base : Set M) ^ (N + 1) := by
  have h1 := Bounded.permObj_finCongr (stab_degree (k := k) N) (VFObject.product S.hc X (S.stab N))
  show ringClass (ModelValueGroup M) S.hc (Bounded.pointObject S.hc (S.C.base : Set M)) (S.stabObj X N) = _
  rw [stabObj, h1]
  refine (ringClass_cast (ModelValueGroup M) S.hc _ (stab_degree (k := k) N) _).trans
    ((ringClass_product (ModelValueGroup M) S.hc _ X (S.stab N)).trans ?_)
  rw [← S.cls_stab N]
  rfl

/-- **The class of the slice of the stabilized object** over the base of `S⟨a⟩`. -/
theorem cls_sliceAt_stabObj (X : VFObject (M := M) (S.C.base : Set M) (1 + k)) (N : ℕ) (a : Fin 1 → VF M) :
    (Bounded.cls S.hc (S.sliceAt (S.stabObj X N) a) :
        Bounded.KD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M)) =
      Bounded.cls S.hc (S.fibreAt X a) *
        Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) ^ (N + 1) := by
  have h := Bounded.cls_sliceVF_product S.hc (ModelValueGroup M) X (S.stab N) (stab_degree (k := k) N)
    (stab_degree' (k := k) N) a (S.adjoinPt_subset_extendVF a)
  have h2 : (Bounded.cls S.hc (Bounded.extObj ((Bounded.subset_adjoinPt (S.C.base : Set M) a).trans
      (S.adjoinPt_subset_extendVF a)) (S.stab N)) :
        Bounded.KD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M)) =
      Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) ^ (N + 1) := by
    rw [← Bounded.baseChange_cls, S.cls_stab N, map_pow, Bounded.baseChange_uD]
  rw [h2] at h
  exact h

/-! ### Lemma A in one variable, homogeneous pair -/

/-- **The fibrewise principle in one variable.** Let `S` be a setting whose bases at points
transfer to `T⟨a⟩`. If two objects of degree `1 + k` have fibres with the same class in `KRC^⋄`
over the base of `S⟨a⟩` at every point `a` of `VF`, then they have the same integral. -/
theorem fibrewise_one
    (htr : ∀ a : Fin 1 → VF M, Transfer (BT (S.extendVF a).C.base) (BT (adjoin S.C.base a)))
    (X Y : VFObject (M := M) (S.C.base : Set M) (1 + k))
    (h : ∀ a : Fin 1 → VF M,
      Bounded.toKRC S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) (Bounded.cls S.hc (S.fibreAt X a)) =
        Bounded.toKRC S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) (Bounded.cls S.hc (S.fibreAt Y a))) :
    Bounded.integral S.hc (ModelValueGroup M) (n := 1) (k := k) X =
      Bounded.integral S.hc (ModelValueGroup M) (n := 1) (k := k) Y := by
  have hE : ∀ (N : ℕ) (a : Fin 1 → VF M),
      Bounded.SliceCancel S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
          (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj X N))
          (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj Y N))
          a ↔
        (Bounded.cls S.hc (S.fibreAt X a) : Bounded.KD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M)) *
            Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) ^ (N + 1) =
          Bounded.cls S.hc (S.fibreAt Y a) *
            Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) ^ (N + 1) := by
    intro N a
    rw [Bounded.hsVF_sliceCancel_iff, S.vfSliceCancel_iff _ _ a (htr a), S.cls_sliceAt_stabObj X N a,
      S.cls_sliceAt_stabObj Y N a]
  have hmono : ∀ (a : Fin 1 → VF M) (N N' : ℕ), N ≤ N' →
      Bounded.SliceCancel S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
          (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj X N))
          (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj Y N))
          a →
        Bounded.SliceCancel S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
          (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj X N'))
          (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj Y N'))
          a := by
    intro a N N' hNN' hN
    rw [hE] at hN ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNN'
    rw [show N + d + 1 = (N + 1) + d by omega, pow_add, ← mul_assoc, ← mul_assoc, hN]
  have hex : ∀ a : Fin 1 → VF M, ∃ N,
      Bounded.SliceCancel S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
        (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj X N))
        (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj Y N))
        a := by
    intro a
    obtain ⟨N, hN⟩ := (Bounded.toKRC_cls_eq_iff S.hc (ModelValueGroup M) _ _).mp (h a)
    refine ⟨N, (hE N a).mpr ?_⟩
    rw [pow_succ, ← mul_assoc, ← mul_assoc, mul_comm _ (_ ^ N), hN, mul_comm (_ ^ N)]
  obtain ⟨N, W, hW⟩ := Bounded.cancel_rel_levels S.hc S.C.model00 S.C.uncountable S.C.saturated
    modelValued_compatible S.supp S.hdcl S.hpt (fun N => (1 + k) + Bounded.uDeg 0 N) (fun _ => 0)
    (fun N => Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
      (S.stabObj X N))
    (fun N => Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
      (S.stabObj Y N)) hmono hex
  obtain ⟨G₁⟩ := Bounded.exists_nmc S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
    (S.stabObj X N).carrier (S.stabObj X N).proper (S.stabObj X N).form
    (Bounded.vfObject_levels modelValued_compatible (S.stabObj X N))
  obtain ⟨G₂⟩ := Bounded.exists_nmc S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
    (S.stabObj Y N).carrier (S.stabObj Y N).proper (S.stabObj Y N).form
    (Bounded.vfObject_levels modelValued_compatible (S.stabObj Y N))
  have g1 := Bounded.hsVF_cls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
    (S.stabObj X N) G₁
  have g2 := Bounded.hsVF_cls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
    (S.stabObj Y N) G₂
  have hWW := Corollary715.ispRel_trans
    (PieceCombination.ispRel_add (k := (1 + k) + Bounded.uDeg 0 N + 1) (Corollary715.ispRel_symm g1)
      (Corollary715.ispRel_refl W))
    (Corollary715.ispRel_trans hW
      (PieceCombination.ispRel_add (k := (1 + k) + Bounded.uDeg 0 N + 1) g2 (Corollary715.ispRel_refl W)))
  have hcls := (S.cls_eq_iff_cancel (S.stabObj X N) (S.stabObj Y N) G₁ G₂).mpr ⟨W, hWW⟩
  rw [S.cls_stabObj, S.cls_stabObj] at hcls
  exact (Bounded.integral_eq_iff S.hc (ModelValueGroup M) X Y).mpr ⟨N + 1, by rw [mul_comm, hcls, mul_comm]⟩

/-- Equal values at `a` give equal classes in `KRC^⋄` of the fibres over the base of `S⟨a⟩`. -/
theorem toKRC_fibreAt_of_valueAt_eq {n : ℕ} (X Y : VFObject (M := M) (S.C.base : Set M) (n + k))
    (a : Fin n → VF M)
    (h : Bounded.valueAt S.hc (ModelValueGroup M) X a = Bounded.valueAt S.hc (ModelValueGroup M) Y a) :
    Bounded.toKRC S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) (Bounded.cls S.hc (S.fibreAt X a)) =
      Bounded.toKRC S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) (Bounded.cls S.hc (S.fibreAt Y a)) := by
  obtain ⟨N₀, hN₀⟩ := (Bounded.valueAt_eq_iff S.hc (ModelValueGroup M) X Y a).mp h
  have hb := congrArg (Bounded.baseChange S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)) hN₀
  rw [map_mul, map_mul, map_pow, Bounded.baseChange_uD, Bounded.baseChange_cls, Bounded.baseChange_cls] at hb
  exact (Bounded.toKRC_cls_eq_iff S.hc (ModelValueGroup M) _ _).mpr ⟨N₀, hb⟩

/-- **Lemma A in one variable, for a homogeneous pair.** Over the base of any setting: two objects
of degree `1 + k` with the same value at every point of `VF` have the same integral. -/
theorem lemmaA_hom_one (X Y : VFObject (M := M) (S.C.base : Set M) (1 + k))
    (h : ∀ a : Fin 1 → VF M,
      Bounded.valueAt S.hc (ModelValueGroup M) X a = Bounded.valueAt S.hc (ModelValueGroup M) Y a) :
    Bounded.integral S.hc (ModelValueGroup M) (n := 1) (k := k) X =
      Bounded.integral S.hc (ModelValueGroup M) (n := 1) (k := k) Y :=
  S.reduce.fibrewise_one (fun a => S.reduce_transfer a) X Y
    (fun a => S.reduce.toKRC_fibreAt_of_valueAt_eq X Y a (h a))

end One

end FourierSection2.Setting
