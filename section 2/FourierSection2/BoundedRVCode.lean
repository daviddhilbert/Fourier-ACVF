import FourierSection2.BoundedFubini
import Section3.BallFibreConstancy
import Section3.GammaBaseFiniteExceptions
import FourierSection2.BoundedRegularize
import «section 7».RealBase

/-!
# An `RV`-valued code for the values of a bounded object

Let `X` be an object of degree `1 + k` over the base of a setting `S`, read as a representative on
`VF`. Its value at `a` is the class of the fibre `X_a` over `S ∪ {a}`. The fibres are subsets of
`VFᵏ` and move with `a` even where the value does not (for example `X_a = a + 𝔪`). Here the value
is controlled by a set of `RV`-tuples:

* a contraction `Y` of `X × (𝒪 × 𝔪)` relative to the first coordinate (`exists_relContr_all`) is a
  family of `RV`-objects over `VF`, and the class of `X_a` is determined by the class of the fibre
  `Y_a`;
* `HS.fibreCls_common`: if the fibres of `Y` at `a` and `a'` are the same set with the same form,
  their classes agree over any common base;
* `Setting.value_eq_of_fibre_eq`: then the values of `X` at `a` and `a'` have the same image over
  the base of the setting `S⟨a, a'⟩`;
* `rvCode Y x`: the fibre of `Y` at `x` as a set of `RV`-tuples, the last entry coding the value of
  the form; its graph is definable over the base (`rvCode_graph_definable`, `rvCode_sorted`);
* **`Setting.exists_rv_code`**: there are `m` and `c : VF → Set (RVᵐ)` with graph definable over the
  base such that `c a = c a'` implies that the values of `X` at `a` and `a'` have the same image
  over `S ∪ {a} ∪ {a'}`;
* `excSet c`: the points `x` such that `c` is not constant on `x + 𝒪`. It is a finite union of
  cosets of `𝒪` (`excSet_cosets`, by Lemma 3.18 of *Special transformations*) and it is definable
  over the base (`excSet_definable`). **`Setting.exists_rv_code_exc`** gives the code together
  with these two facts.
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
open DiamondIntegral.Section7.FibreObjects DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.FibreInvariance DiamondIntegral.Section7.StageBaseChange
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable {T : LRV.Substructure M} {k : ℕ}

/-- **Equal fibres give equal classes over a common base.** If the fibres of a family at `a` and
`a'` are the same set of `RV`-tuples with the same form, their classes agree over every
substructure `W` containing `T`, `a` and `a'`. -/
theorem HS.fibreCls_common (Y : HS (G := G) T 0 k) (W : LRV.Substructure M) (hTW : (T : Set M) ⊆ (W : Set M))
    (a a' : Fin (0 + 1) → VF M) (haW : (adjoin T a : Set M) ⊆ (W : Set M))
    (ha'W : (adjoin T a' : Set M) ⊆ (W : Set M))
    (hdom : ∀ u, (a, u) ∈ Y.A.carrier ↔ (a', u) ∈ Y.A.carrier)
    (hform : ∀ u (h₁ : (a, u) ∈ Y.A.carrier) (h₂ : (a', u) ∈ Y.A.carrier),
      (Y.ω ⟨(a, u), h₁⟩).val = (Y.ω ⟨(a', u), h₂⟩).val) :
    clsExt (Transfer.ofSubset (B := BT (adjoin T a)) (C := BT W) haW (fun _ h => h)) (Y.fibreCls hc a) =
      clsExt (Transfer.ofSubset (B := BT (adjoin T a')) (C := BT W) ha'W (fun _ h => h)) (Y.fibreCls hc a') := by
  have hWa : (adjoin W a : Set M) ⊆ (W : Set M) := by
    refine (Substructure.closure_le (L := LRV)).mpr ?_
    rintro z (hz | ⟨j, rfl⟩)
    · exact hz
    · exact haW (coordinate_mem_adjoin a j)
  have hsub : ∀ c : Fin (0 + 1) → VF M, (adjoin T c : Set M) ⊆ (W : Set M) →
      (adjoin T c : Set M) ⊆ (adjoin W a : Set M) := fun c h => h.trans (subset_adjoin a)
  have hU : (FibreObjects.fibreObject W (extendDefSetBase hTW Y.A) (extendMapBase hTW Y.ω) a Y.π (Y.fin a) Y.nz).doublyBounded :=
    Corollary715Fibres.fibre_doublyBounded (extendDefSetBase hTW Y.A) (Y.proper.base_mono hTW) (extendMapBase hTW Y.ω) a Y.π
      (Y.fin a) Y.nz
  have e1 := cls_fibre_ext hc (extendDefSetBase hTW Y.A) (extendMapBase hTW Y.ω) a Y.A Y.ω a Y.π (Y.fin a) Y.nz
    (Y.fin a) Y.nz (Transfer.ofSubset (B := BT (adjoin T a)) (C := BT (adjoin W a)) (hsub a haW) (fun _ h => h))
    (fun _ => Iff.rfl) (fun _ _ _ => rfl) hU (Corollary715Fibres.fibre_doublyBounded Y.A Y.proper Y.ω a Y.π (Y.fin a) Y.nz)
  have e2 := cls_fibre_ext hc (extendDefSetBase hTW Y.A) (extendMapBase hTW Y.ω) a Y.A Y.ω a' Y.π (Y.fin a) Y.nz
    (Y.fin a') Y.nz (Transfer.ofSubset (B := BT (adjoin T a')) (C := BT (adjoin W a)) (hsub a' ha'W) (fun _ h => h))
    hdom hform hU (Corollary715Fibres.fibre_doublyBounded Y.A Y.proper Y.ω a' Y.π (Y.fin a') Y.nz)
  have h := congrArg (clsExt (Transfer.ofSubset (B := BT (adjoin W a)) (C := BT W) hWa (fun _ h => h)))
    (e1.symm.trans e2)
  rw [clsExt_clsExt _ _ (Transfer.ofSubset (B := BT (adjoin T a)) (C := BT W) haW (fun _ h => h)),
    clsExt_clsExt _ _ (Transfer.ofSubset (B := BT (adjoin T a')) (C := BT W) ha'W (fun _ h => h))] at h
  exact h

end FourierSection2.Bounded

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S T U : Set M}

theorem extObj_comp (hST : S ⊆ T) (hTU : T ⊆ U) {n : ℕ} (A : VFObject (M := M) S n) :
    extObj hTU (extObj hST A) = extObj (hST.trans hTU) A :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

/-- Base changes compose. -/
theorem baseChangeKRC_comp (hST : S ⊆ T) (hTU : T ⊆ U) (x : KRCD hc G S) :
    baseChangeKRC hc G hTU (baseChangeKRC hc G hST x) = baseChangeKRC hc G (hST.trans hTU) x := by
  obtain ⟨y, rfl⟩ := dehom_surjective _ x
  show toKRC hc G U (baseChange hc G hTU (baseChange hc G hST y)) = toKRC hc G U (baseChange hc G (hST.trans hTU) y)
  have h : (baseChange hc G hTU).comp (baseChange hc G hST) = baseChange hc G (hST.trans hTU) := by
    apply hom_ext
    intro k A
    show baseChange hc G hTU (baseChange hc G hST (cls hc A)) = baseChange hc G (hST.trans hTU) (cls hc A)
    rw [baseChange_cls, baseChange_cls, baseChange_cls, extObj_comp]
  exact congrArg _ (congrFun (congrArg DFunLike.coe h) y)

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF] (S : Setting M)
variable {p q : ℕ} (Z : VFObject (M := M) (S.C.base : Set M) (p + 1 + 1)) (b : Fin q → VF M)

/-- If the coordinate of `c` lies in the base of `S⟨b⟩`, so does `T⟨c⟩`. -/
theorem adjoin_subset_extend (c : Fin 1 → VF M) (hcb : (c 0).val ∈ ((S.extendVF b).C.base : Set M)) :
    (adjoin S.C.base c : Set M) ⊆ ((S.extendVF b).C.base : Set M) := by
  refine (Substructure.closure_le (L := LRV)).mpr ?_
  rintro z (hz | ⟨j, rfl⟩)
  · exact (S.base_le_extendVF b).1 hz
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact hcb

/-- The slice of an object at a point of the first coordinate, over the base of `S⟨b⟩`. -/
abbrev sliceW (c : Fin 1 → VF M) (hcb : (c 0).val ∈ ((S.extendVF b).C.base : Set M)) :
    VFObject (M := M) ((S.extendVF b).C.base : Set M) (p + 1) :=
  Bounded.sliceVF Z (c 0) (S.base_le_extendVF b).1 hcb

/-- The contraction class of a slice over `T⟨c⟩`, moved to the base of `S⟨b⟩`, is related to the
contraction class of the slice over that base. -/
theorem sliceW_ext_rel (c : Fin 1 → VF M) (hcb : (c 0).val ∈ ((S.extendVF b).C.base : Set M))
    (F : NormalizedMeasuredContraction (G := ModelValueGroup M) (Bounded.sliceAdj Z c).carrier
      (Bounded.sliceAdj Z c).form 1)
    (G' : NormalizedMeasuredContraction (G := ModelValueGroup M) (S.sliceW Z b c hcb).carrier
      (S.sliceW Z b c hcb).form 1) :
    IspRel (clsExt (Transfer.ofSubset (B := BT (adjoin S.C.base c)) (C := BT (S.extendVF b).C.base)
          (S.adjoin_subset_extend b c hcb) (fun _ h => h))
        (Bounded.nmcCls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
          (S.supp.adjoin S.hc S.C.uncountable c).hsmall (S.supp.adjoin S.hc S.C.uncountable c).hΓ F Fin.elim0
          (object_hFin (Bounded.sliceAdj Z c) Fin.elim0)))
      (Bounded.nmcCls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
        (S.extendVF b).C.small (S.extendVF b).nontrivialGamma G' Fin.elim0
        (object_hFin (S.sliceW Z b c hcb) Fin.elim0)) := by
  rw [← Bounded.nmcCls_extend S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.supp.adjoin S.hc S.C.uncountable c).hsmall (S.supp.adjoin S.hc S.C.uncountable c).hΓ
    (S.adjoin_subset_extend b c hcb) (S.extendVF b).C.small (S.extendVF b).nontrivialGamma F Fin.elim0
    (object_hFin (Bounded.sliceAdj Z c) Fin.elim0)]
  exact Bounded.nmcCls_ispRel_of_same S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.extendVF b).supp _ _ _ _
    ((Bounded.sliceAdj Z c).proper.base_mono (S.adjoin_subset_extend b c hcb)) (S.sliceW Z b c hcb).proper
    (fun _ => Iff.rfl) (fun _ _ _ => rfl) Fin.elim0 _ _ (fun _ _ i => i.elim0) _ G'

variable {k' : ℕ} (hk : p + 1 + 0 = k') (Y : Bounded.HS (G := ModelValueGroup M) S.C.base 0 k')
variable (hY : Bounded.RelContrAll S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
  (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp Z) k' hk Y)

include hY in
/-- The class of the fibre of the relative contraction at `c`, moved to the base of `S⟨b⟩`, is
related to the contraction class of the slice at `c` over that base. -/
theorem relContr_sliceW (c : Fin 1 → VF M) (hcb : (c 0).val ∈ ((S.extendVF b).C.base : Set M))
    (G' : NormalizedMeasuredContraction (G := ModelValueGroup M) (S.sliceW Z b c hcb).carrier
      (S.sliceW Z b c hcb).form 1) :
    IspRel (clsExt (Transfer.ofSubset (B := BT (adjoin S.C.base c)) (C := BT (S.extendVF b).C.base)
          (S.adjoin_subset_extend b c hcb) (fun _ h => h)) (Y.fibreCls S.hc c))
      (castCls hk (Bounded.nmcCls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
        (S.extendVF b).C.small (S.extendVF b).nontrivialGamma G' Fin.elim0
        (object_hFin (S.sliceW Z b c hcb) Fin.elim0))) := by
  obtain ⟨F''⟩ := Bounded.exists_nmc S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.supp.adjoin S.hc S.C.uncountable c) _
    (Bounded.sliceFirst_proper (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated
      modelValued_compatible S.supp Z).proper (c 0) (subset_adjoin c) (coordinate_mem_adjoin c 0)) _
    (Bounded.sliceFirst_levels (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated
      modelValued_compatible S.supp Z).ω (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated
      modelValued_compatible S.supp Z).levels (c 0) (subset_adjoin c) (coordinate_mem_adjoin c 0))
  obtain ⟨F'⟩ := Bounded.exists_nmc S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.supp.adjoin S.hc S.C.uncountable c) (Bounded.sliceAdj Z c).carrier (Bounded.sliceAdj Z c).proper
    (Bounded.sliceAdj Z c).form (Bounded.vfObject_levels modelValued_compatible (Bounded.sliceAdj Z c))
  have r0 := hY.2.2.2 c F''
  have r1 := Bounded.hsVF_slice_rel S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
    Z c F'' F'
  have r2 := S.sliceW_ext_rel Z b c hcb F' G'
  have r01 := Corollary715.ispRel_trans r0 ((ispRel_castCls hk _ _).mpr r1)
  have r3 := ispRel_ext (Transfer.ofSubset (B := BT (adjoin S.C.base c)) (C := BT (S.extendVF b).C.base)
    (S.adjoin_subset_extend b c hcb) (fun _ h => h)) r01
  rw [clsExt_castCls] at r3
  exact Corollary715.ispRel_trans r3 ((ispRel_castCls hk _ _).mpr r2)

include hY in
/-- **Equal fibres of the relative contraction give equal classes of the slices**, over the base of
`S⟨b⟩`. -/
theorem cls_sliceW_eq (a a' : Fin 1 → VF M) (hab : (a 0).val ∈ ((S.extendVF b).C.base : Set M))
    (ha'b : (a' 0).val ∈ ((S.extendVF b).C.base : Set M))
    (hdom : ∀ u, (a, u) ∈ Y.A.carrier ↔ (a', u) ∈ Y.A.carrier)
    (hform : ∀ u (h₁ : (a, u) ∈ Y.A.carrier) (h₂ : (a', u) ∈ Y.A.carrier),
      (Y.ω ⟨(a, u), h₁⟩).val = (Y.ω ⟨(a', u), h₂⟩).val) :
    (Bounded.cls S.hc (S.sliceW Z b a hab) :
        Bounded.KD S.hc (ModelValueGroup M) ((S.extendVF b).C.base : Set M)) =
      Bounded.cls S.hc (S.sliceW Z b a' ha'b) := by
  obtain ⟨G₁⟩ := Bounded.exists_nmc S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.extendVF b).supp (S.sliceW Z b a hab).carrier (S.sliceW Z b a hab).proper (S.sliceW Z b a hab).form
    (Bounded.vfObject_levels modelValued_compatible (S.sliceW Z b a hab))
  obtain ⟨G₂⟩ := Bounded.exists_nmc S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.extendVF b).supp (S.sliceW Z b a' ha'b).carrier (S.sliceW Z b a' ha'b).proper (S.sliceW Z b a' ha'b).form
    (Bounded.vfObject_levels modelValued_compatible (S.sliceW Z b a' ha'b))
  have e := Bounded.HS.fibreCls_common S.hc Y (S.extendVF b).C.base (S.base_le_extendVF b).1 a a'
    (S.adjoin_subset_extend b a hab) (S.adjoin_subset_extend b a' ha'b) hdom hform
  have ra := S.relContr_sliceW Z b hk Y hY a hab G₁
  have ra' := S.relContr_sliceW Z b hk Y hY a' ha'b G₂
  rw [e] at ra
  have r := Corollary715.ispRel_trans (Corollary715.ispRel_symm ra) ra'
  refine ((S.extendVF b).cls_eq_iff_cancel (S.sliceW Z b a hab) (S.sliceW Z b a' ha'b) G₁ G₂).mpr ⟨0, ?_⟩
  have z : ∀ x : Cls (BT (S.extendVF b).C.base) (p + 1), x + 0 = x := fun x => add_zero x
  rw [z, z]
  exact (ispRel_castCls hk _ _).mp r

end FourierSection2.Setting

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF] (S : Setting M)
variable {k q : ℕ} (X : VFObject (M := M) (S.C.base : Set M) (1 + k)) (b : Fin q → VF M)

theorem adjoinPt_subset_extend (c : Fin 1 → VF M) (hcb : (c 0).val ∈ ((S.extendVF b).C.base : Set M)) :
    Bounded.adjoinPt (S.C.base : Set M) c ⊆ ((S.extendVF b).C.base : Set M) := by
  rintro z (hz | ⟨j, rfl⟩)
  · exact (S.base_le_extendVF b).1 hz
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact hcb

/-- The class of the slice at `c` of `X × (𝒪 × 𝔪)`, over the base of `S⟨b⟩`. -/
theorem cls_sliceW_stabObj (c : Fin 1 → VF M) (hcb : (c 0).val ∈ ((S.extendVF b).C.base : Set M)) :
    (Bounded.cls S.hc (S.sliceW (S.stabObj X 0) b c hcb) :
        Bounded.KD S.hc (ModelValueGroup M) ((S.extendVF b).C.base : Set M)) =
      Bounded.cls S.hc (Bounded.extObj (S.adjoinPt_subset_extend b c hcb) (Bounded.fibreObject X c)) *
        Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF b).C.base : Set M) ^ (0 + 1) := by
  have h := Bounded.cls_sliceVF_product S.hc (ModelValueGroup M) X (S.stab 0) (stab_degree (k := k) 0)
    (stab_degree' (k := k) 0) c (S.adjoinPt_subset_extend b c hcb)
  have h2 : (Bounded.cls S.hc (Bounded.extObj ((Bounded.subset_adjoinPt (S.C.base : Set M) c).trans
      (S.adjoinPt_subset_extend b c hcb)) (S.stab 0)) :
        Bounded.KD S.hc (ModelValueGroup M) ((S.extendVF b).C.base : Set M)) =
      Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF b).C.base : Set M) ^ (0 + 1) := by
    rw [← Bounded.baseChange_cls, S.cls_stab 0, map_pow, Bounded.baseChange_uD]
  rw [h2] at h
  exact h

variable {k' : ℕ} (hk : ((1 + k) + Bounded.uDeg 0 0) + 1 + 0 = k')
variable (Y : Bounded.HS (G := ModelValueGroup M) S.C.base 0 k')
variable (hY : Bounded.RelContrAll S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
  (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj X 0))
  k' hk Y)

include hY in
/-- **Equal fibres of the relative contraction give equal values**, over the base of `S⟨b⟩`. -/
theorem value_eq_of_fibre_eq (a a' : Fin 1 → VF M) (hab : (a 0).val ∈ ((S.extendVF b).C.base : Set M))
    (ha'b : (a' 0).val ∈ ((S.extendVF b).C.base : Set M))
    (hdom : ∀ u, (a, u) ∈ Y.A.carrier ↔ (a', u) ∈ Y.A.carrier)
    (hform : ∀ u (h₁ : (a, u) ∈ Y.A.carrier) (h₂ : (a', u) ∈ Y.A.carrier),
      (Y.ω ⟨(a, u), h₁⟩).val = (Y.ω ⟨(a', u), h₂⟩).val) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extend b a hab)
        (Bounded.valueAt S.hc (ModelValueGroup M) X a) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extend b a' ha'b)
        (Bounded.valueAt S.hc (ModelValueGroup M) X a') := by
  have e := S.cls_sliceW_eq (S.stabObj X 0) b hk Y hY a a' hab ha'b hdom hform
  rw [S.cls_sliceW_stabObj X b a hab, S.cls_sliceW_stabObj X b a' ha'b] at e
  have hu : Bounded.toKRC S.hc (ModelValueGroup M) ((S.extendVF b).C.base : Set M)
      (Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF b).C.base : Set M)) = 1 := Bounded.dehom_u _
  have e' := congrArg (Bounded.toKRC S.hc (ModelValueGroup M) ((S.extendVF b).C.base : Set M)) e
  rw [map_mul, map_mul, map_pow, hu, one_pow, mul_one, mul_one] at e'
  show Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.baseChange S.hc (ModelValueGroup M)
      (S.adjoinPt_subset_extend b a hab) (Bounded.cls S.hc (Bounded.fibreObject X a))) =
    Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.baseChange S.hc (ModelValueGroup M)
      (S.adjoinPt_subset_extend b a' ha'b) (Bounded.cls S.hc (Bounded.fibreObject X a')))
  rw [Bounded.baseChange_cls, Bounded.baseChange_cls]
  exact e'

end FourierSection2.Setting

namespace FourierSection2.Bounded

open SpecialTransformations.Section3.GammaParameters

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {T : LRV.Substructure M} {k : ℕ} (Y : HS (G := G) T 0 k)

/-- **The `RV`-code of the fibre of a family at `x`**: the tuples `(u, t)` with `(x, u)` in the
family and `t` a code of the value of the form at `(x, u)`. -/
def rvCode (x : VF M) : Set (Fin (Y.r + 1) → M) :=
  {ys | ∃ (u : Fin Y.r → RVInfinity M) (h : ((fun _ => x : Fin (0 + 1) → VF M), u) ∈ Y.A.carrier),
    (∀ i : Fin Y.r, ys (Fin.castSucc i) = (u i).val) ∧ NonzeroRV (ys (Fin.last Y.r)) ∧
      codeValue (ys (Fin.last Y.r)) = (Y.ω ⟨((fun _ => x : Fin (0 + 1) → VF M), u), h⟩).val}

theorem rvCode_rv (x : VF M) (ys : Fin (Y.r + 1) → M) (h : ys ∈ rvCode Y x) (i : Fin (Y.r + 1)) :
    iRV (ys i) := by
  obtain ⟨u, -, hu, hnz, -⟩ := h
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hnz.1
  · rw [hu j]
    exact (u j).property

/-- Equal codes at `x` and `x'`: every point of the fibre at `x` is a point of the fibre at `x'`,
with the same value of the form. -/
theorem fibre_of_rvCode_eq (x x' : VF M) (hcode : rvCode Y x = rvCode Y x') (u : Fin Y.r → RVInfinity M)
    (h : ((fun _ => x : Fin (0 + 1) → VF M), u) ∈ Y.A.carrier) :
    ∃ h' : ((fun _ => x' : Fin (0 + 1) → VF M), u) ∈ Y.A.carrier,
      (Y.ω ⟨((fun _ => x' : Fin (0 + 1) → VF M), u), h'⟩).val =
        (Y.ω ⟨((fun _ => x : Fin (0 + 1) → VF M), u), h⟩).val := by
  obtain ⟨t, ht, hval⟩ := EndpointLogic.codeValue_surjective
    ((Y.ω ⟨((fun _ => x : Fin (0 + 1) → VF M), u), h⟩).val)
  have hy : (Fin.snoc (α := fun _ => M) (fun i => (u i).val) t : Fin (Y.r + 1) → M) ∈ rvCode Y x :=
    ⟨u, h, fun i => by rw [Fin.snoc_castSucc], by rw [Fin.snoc_last]; exact ht,
      by rw [Fin.snoc_last]; exact hval⟩
  rw [hcode] at hy
  obtain ⟨u', h', hu', -, hv'⟩ := hy
  have hu : u' = u := by
    funext i
    apply Subtype.ext
    have := hu' i
    rw [Fin.snoc_castSucc] at this
    exact this.symm
  subst hu
  refine ⟨h', ?_⟩
  rw [← hv', Fin.snoc_last]
  exact hval

/-- The indices of the graph of the form, read as indices of the graph of the code. -/
def codeIdx (r : ℕ) : (Fin 1 ⊕ Fin r) ⊕ Fin 1 → Fin (r + 1 + 1) :=
  Sum.elim (Sum.elim (fun _ => 0) (fun i => (Fin.castSucc i).succ)) (fun _ => Fin.last (r + 1))

theorem graph_rvCode_eq :
    BallFibreConstancy.graph (rvCode Y) =
      (fun g : Fin (Y.r + 1 + 1) → M => g ∘ codeIdx Y.r) ⁻¹'
        ((rawMixedSpace (M := M) (0 + 1) Y.r).relation (rawGammaPresentation (M := M))
          (fun x y => ∃ a : Y.A, a.val = x ∧ (Y.ω a).val = y)) := by
  ext z
  constructor
  · rintro ⟨x, hx0, u, h, hu, hnz, hval⟩
    have e : (z ∘ codeIdx Y.r) ∘ Sum.inl =
        mixedValues (((fun _ => x : Fin (0 + 1) → VF M), u) : Mixed M (0 + 1) Y.r) := by
      funext j
      rcases j with j | i
      · exact hx0.symm
      · exact hu i
    have hx : (z ∘ codeIdx Y.r) ∘ Sum.inl ∈ (rawMixedSpace (M := M) (0 + 1) Y.r).domain := by
      rw [e]
      exact mixedValues_mem_domain _
    refine ⟨hx, hnz, ⟨((fun _ => x : Fin (0 + 1) → VF M), u), h⟩, ?_, hval.symm⟩
    apply mixedValues_injective
    rw [mixedValues_decode]
    exact e.symm
  · rintro ⟨hx, hy, p, hp, hval⟩
    have hm : mixedValues p.val = (z ∘ codeIdx Y.r) ∘ Sum.inl := by
      rw [hp, mixedValues_decode]
    have ha : ((fun _ => p.val.1 0 : Fin (0 + 1) → VF M), p.val.2) = p.val := by
      refine Prod.ext (funext fun j => ?_) rfl
      have hj : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
      rw [hj]
    have hmem : ((fun _ => p.val.1 0 : Fin (0 + 1) → VF M), p.val.2) ∈ Y.A.carrier := ha ▸ p.property
    refine ⟨p.val.1 0, congrFun hm (Sum.inl 0), p.val.2, hmem, fun i => (congrFun hm (Sum.inr i)).symm, hy, ?_⟩
    have hp' : (⟨((fun _ => p.val.1 0 : Fin (0 + 1) → VF M), p.val.2), hmem⟩ : Y.A) = p := Subtype.ext ha
    rw [hp']
    exact hval.symm

/-- **The graph of the code is definable over the base.** -/
theorem rvCode_graph_definable : (T : Set M).Definable LRV (BallFibreConstancy.graph (rvCode Y)) := by
  rw [graph_rvCode_eq]
  exact Set.Definable.preimage_comp (codeIdx Y.r) Y.ω.graph_definable

/-- The graph of the code is definable over the base, with its sorts. -/
theorem rvCode_sorted (hc : CanonicalStructure.IsCanonical (M := M)) :
    DefinableOverBase (BT T) MixedPolynomialSyntax.contextSort (BallFibreConstancy.graph (rvCode Y)) := by
  refine (RealBase.real_base_iff hc).mpr ⟨rvCode_graph_definable Y, fun z hz i => ?_⟩
  obtain ⟨x, hx0, hmem⟩ := hz
  refine Fin.cases ?_ (fun j => ?_) i
  · show iVF (z 0)
    rw [← hx0]
    exact x.property
  · exact rvCode_rv Y x _ hmem j

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- **An `RV`-valued code for the values of a bounded object.** For an object `X` of degree
`1 + k` over the base of a setting, there is a function `c` from `VF` to sets of `RV`-tuples, with
graph definable over the base, such that `c a = c a'` implies that the values of `X` at `a` and
at `a'` have the same image in `KRC^⋄` over `S ∪ {a} ∪ {a'}`. -/
theorem exists_rv_code (S : Setting M) {k : ℕ} (X : VFObject (M := M) (S.C.base : Set M) (1 + k)) :
    ∃ (m : ℕ) (c : VF M → Set (Fin m → M)),
      (∀ a ys, ys ∈ c a → ∀ i, iRV (ys i)) ∧
      (S.C.base : Set M).Definable LRV (BallFibreConstancy.graph c) ∧
      SpecialTransformations.Section3.GammaParameters.DefinableOverBase (BT S.C.base)
        MixedPolynomialSyntax.contextSort (BallFibreConstancy.graph c) ∧
      ∀ a a' : VF M, c a = c a' →
        Bounded.baseChangeKRC S.hc (ModelValueGroup M)
            (Set.subset_union_left : Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a) ⊆
              Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a) ∪
                Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a'))
            (Bounded.valueAt S.hc (ModelValueGroup M) X (fun _ => a)) =
          Bounded.baseChangeKRC S.hc (ModelValueGroup M)
            (Set.subset_union_right : Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a') ⊆
              Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a) ∪
                Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a'))
            (Bounded.valueAt S.hc (ModelValueGroup M) X (fun _ => a')) := by
  obtain ⟨k', hk, Y, hY⟩ := Bounded.exists_relContr_all S.reduce.hc S.reduce.C.model00 S.reduce.C.uncountable
    S.reduce.C.saturated modelValued_compatible S.reduce.supp S.reduce.hdcl
    (Bounded.hsVF S.reduce.hc S.reduce.C.model00 S.reduce.C.uncountable S.reduce.C.saturated
      modelValued_compatible S.reduce.supp (S.reduce.stabObj X 0))
  refine ⟨Y.r + 1, Bounded.rvCode Y, fun a ys h i => Bounded.rvCode_rv Y a ys h i,
    Bounded.rvCode_graph_definable Y, Bounded.rvCode_sorted Y S.hc, fun a a' hcode => ?_⟩
  let b : Fin (1 + 1) → VF M := Fin.append (fun _ => a) (fun _ => a')
  have hab : ((fun _ : Fin 1 => a) 0).val ∈ ((S.reduce.extendVF b).C.base : Set M) := by
    have h := S.reduce.extendVF_contains b (Fin.castAdd 1 0)
    simpa only [b, Fin.append_left] using h
  have ha'b : ((fun _ : Fin 1 => a') 0).val ∈ ((S.reduce.extendVF b).C.base : Set M) := by
    have h := S.reduce.extendVF_contains b (Fin.natAdd 1 0)
    simpa only [b, Fin.append_right] using h
  have hdom : ∀ u, ((fun _ : Fin 1 => a), u) ∈ Y.A.carrier ↔ ((fun _ : Fin 1 => a'), u) ∈ Y.A.carrier :=
    fun u => ⟨fun h => (Bounded.fibre_of_rvCode_eq Y a a' hcode u h).1,
      fun h => (Bounded.fibre_of_rvCode_eq Y a' a hcode.symm u h).1⟩
  have hform : ∀ u (h₁ : ((fun _ : Fin 1 => a), u) ∈ Y.A.carrier) (h₂ : ((fun _ : Fin 1 => a'), u) ∈ Y.A.carrier),
      (Y.ω ⟨((fun _ : Fin 1 => a), u), h₁⟩).val = (Y.ω ⟨((fun _ : Fin 1 => a'), u), h₂⟩).val :=
    fun u h₁ h₂ => (Bounded.fibre_of_rvCode_eq Y a a' hcode u h₁).2.symm
  have hval := S.reduce.value_eq_of_fibre_eq X b hk Y hY (fun _ => a) (fun _ => a') hab ha'b hdom hform
  have hsubb : Bounded.adjoinPt (S.C.base : Set M) b ⊆
      Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a) ∪
        Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a') := by
    rintro z (hz | ⟨j, rfl⟩)
    · exact Or.inl (Or.inl hz)
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · refine Or.inl (Or.inr ⟨l, ?_⟩)
        show a.val = (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a') (Fin.castAdd 1 l)).val
        rw [Fin.append_left]
      · refine Or.inr (Or.inr ⟨l, ?_⟩)
        show a'.val = (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a') (Fin.natAdd 1 l)).val
        rw [Fin.append_right]
  have hP : ∀ w ∈ ((S.reduce.extendVF b).C.base : Set M),
      (Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a) ∪
        Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a')).Definable₁ LRV {w} :=
    fun w hw => (S.extendVF_definable b w hw).mono hsubb
  have hUW : Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a) ∪
      Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a') ⊆ ((S.reduce.extendVF b).C.base : Set M) :=
    Set.union_subset (S.reduce.adjoinPt_subset_extend b _ hab) (S.reduce.adjoinPt_subset_extend b _ ha'b)
  apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc hUW
  rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
  exact hval

end FourierSection2.Setting

namespace FourierSection2.Bounded

open SpecialTransformations.Section3.GammaParameters

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {m : ℕ}

/-- **The exceptional set of a code**: the points `x` such that `c` is not constant on `x + 𝒪`. -/
def excSet (c : VF M → Set (Fin m → M)) : Set (VF M) :=
  {x | ∃ y z, (1 : Gamma M).val ≤ vfValue (y - x) ∧ (1 : Gamma M).val ≤ vfValue (z - x) ∧ c y ≠ c z}

/-- `𝒪` as an additive subgroup of `VF`. -/
def ooSubgroup : AddSubgroup (VF M) where
  carrier := {x | (1 : Gamma M).val ≤ vfValue x}
  add_mem' := fun {a b} ha hb => (le_min ha hb).trans (min_le_value_add a b)
  zero_mem' := (gamma_lt_value_zero 1).le
  neg_mem' := fun {a} ha => by
    have h := vfValue_sub_comm (0 : VF M) a
    rw [zero_sub, sub_zero] at h
    exact le_of_le_of_eq ha h.symm

theorem mem_ooSubgroup (x : VF M) : x ∈ (ooSubgroup : AddSubgroup (VF M)) ↔ (1 : Gamma M).val ≤ vfValue x :=
  Iff.rfl

theorem mk_ooSubgroup_eq_iff (a b : VF M) :
    QuotientAddGroup.mk' (ooSubgroup : AddSubgroup (VF M)) a = QuotientAddGroup.mk' ooSubgroup b ↔
      (1 : Gamma M).val ≤ vfValue (b - a) := by
  show ((a : VF M ⧸ (ooSubgroup : AddSubgroup (VF M))) = b) ↔ _
  rw [QuotientAddGroup.eq, neg_add_eq_sub]
  exact Iff.rfl

variable (hc : CanonicalStructure.IsCanonical (M := M))

include hc in
/-- `𝒪` is definable over every base. -/
theorem ooSubgroup_definable (T : LRV.Substructure M) :
    DefinableAtBase (BT T) .vf (Subtype.val '' ((ooSubgroup : AddSubgroup (VF M)) : Set (VF M))) := by
  refine (RealBase.real_base_iff hc).mpr ⟨?_, ?_⟩
  · have h := closedDiscSet_definable (S := (T : Set M)) (gammaNamed_one hc (T : Set M))
    convert h using 1
    ext z
    constructor
    · rintro ⟨x, hx, e⟩
      refine ⟨fun _ => x, hx, funext fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      exact e
    · rintro ⟨a, ha, e⟩
      exact ⟨a 0, ha, congrFun e 0⟩
  · rintro z ⟨x, -, e⟩ i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    show iVF (z 0)
    rw [← e]
    exact x.property

include hc in
/-- **The exceptional set is a finite union of cosets of `𝒪`.** -/
theorem excSet_cosets (h00 : M ⊨ Axioms.ACVF00) (T : LRV.Substructure M) (c : VF M → Set (Fin m → M))
    (hf : ∀ x ys, ys ∈ c x → ∀ i, iRV (ys i))
    (hg : DefinableOverBase (BT T) MixedPolynomialSyntax.contextSort (BallFibreConstancy.graph c)) :
    ∃ Fs : Finset (VF M), ∀ x, x ∈ excSet c ↔ ∃ c₀ ∈ Fs, (1 : Gamma M).val ≤ vfValue (x - c₀) := by
  have hfin := lemma_3_18_1_gamma_base h00 (BT T) (ooSubgroup : AddSubgroup (VF M)) (ooSubgroup_definable hc T)
    c hf hg
  refine ⟨hfin.toFinset.image Quotient.out, fun x => ?_⟩
  constructor
  · rintro ⟨y, z, hy, hz, hne⟩
    refine ⟨Quotient.out (QuotientAddGroup.mk' (ooSubgroup : AddSubgroup (VF M)) x),
      Finset.mem_image.mpr ⟨QuotientAddGroup.mk' ooSubgroup x, hfin.mem_toFinset.mpr ⟨y, z, ?_, ?_, hne⟩, rfl⟩, ?_⟩
    · rw [mk_ooSubgroup_eq_iff]
      exact le_of_le_of_eq hy (vfValue_sub_comm y x)
    · rw [mk_ooSubgroup_eq_iff]
      exact le_of_le_of_eq hz (vfValue_sub_comm z x)
    · exact (mk_ooSubgroup_eq_iff _ _).mp (Quotient.out_eq _)
  · rintro ⟨c₀, hc₀, hx⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc₀
    obtain ⟨y, z, hyd, hzd, hne⟩ := hfin.mem_toFinset.mp hd
    have hxd : QuotientAddGroup.mk' (ooSubgroup : AddSubgroup (VF M)) x = d :=
      ((mk_ooSubgroup_eq_iff _ _).mpr hx).symm.trans (Quotient.out_eq d)
    refine ⟨y, z, ?_, ?_, hne⟩
    · exact (mk_ooSubgroup_eq_iff _ _).mp (hxd.trans hyd.symm)
    · exact (mk_ooSubgroup_eq_iff _ _).mp (hxd.trans hzd.symm)

/-- Two of the three points `x, y, z`. -/
def excIdxPair (m : ℕ) (i j : Fin 3) : Fin 1 ⊕ Fin 1 → Fin 3 ⊕ Fin m :=
  Sum.elim (fun _ => Sum.inl i) (fun _ => Sum.inl j)

/-- One of the three points, with the tuple of `RV`. -/
def excIdxGraph (m : ℕ) (i : Fin 3) : Fin (m + 1) → Fin 3 ⊕ Fin m :=
  Fin.cons (Sum.inl i) (fun l => Sum.inr l)

omit [M ⊨ Axioms.ACVF] in
theorem comp_excIdxGraph (g : Fin 3 ⊕ Fin m → M) (i : Fin 3) :
    g ∘ excIdxGraph m i = Fin.cons (g (Sum.inl i)) (fun l => g (Sum.inr l)) := by
  funext l
  refine Fin.cases ?_ (fun j => ?_) l
  · rfl
  · rfl

include hc in
/-- **The exceptional set is definable over the base**, if the graph of the code is. -/
theorem excSet_definable {S : Set M} (c : VF M → Set (Fin m → M))
    (hG : S.Definable LRV (BallFibreConstancy.graph c)) :
    S.Definable LRV (vfValues '' {a : Fin 1 → VF M | a 0 ∈ excSet c}) := by
  have hD₂ := (closedDiscSet_definable (S := S) (gammaNamed_one hc S)).preimage_map (subCodes_definable S)
  have hR : ∀ i j : Fin 3, S.Definable LRV ((fun g : Fin 3 ⊕ Fin m → M => g ∘ excIdxPair m i j) ⁻¹'
      (subCodes ⁻¹' (vfValues '' closedDiscSet (1 : Gamma M)))) := fun i j => hD₂.preimage_comp (excIdxPair m i j)
  have hV : ∀ i : Fin 3, S.Definable LRV ((fun g : Fin 3 ⊕ Fin m → M => g ∘ (fun _ : Fin 1 => (Sum.inl i : Fin 3 ⊕ Fin m))) ⁻¹'
      (SpecialTransformations.Section8.vfRawUniverse 1)) := fun i =>
    (SpecialTransformations.Section8.vfRawUniverse_definable S 1).preimage_comp _
  have hGi : ∀ i : Fin 3, S.Definable LRV ((fun g : Fin 3 ⊕ Fin m → M => g ∘ excIdxGraph m i) ⁻¹'
      (BallFibreConstancy.graph c)) := fun i => hG.preimage_comp (excIdxGraph m i)
  have hB := ((((hV 0).inter (hV 1)).inter (hV 2)).inter ((hR 0 1).inter (hR 0 2))).inter
    (((hGi 1).inter (hGi 2).compl).union ((hGi 1).compl.inter (hGi 2)))
  have h := hB.image_comp (fun _ : Fin 1 => (Sum.inl 0 : Fin 3 ⊕ Fin m))
  convert h using 1
  ext w
  constructor
  · rintro ⟨a, ⟨y, z, hy, hz, hne⟩, rfl⟩
    obtain ⟨ys, hys⟩ : ∃ ys, (ys ∈ c y ∧ ys ∉ c z) ∨ (ys ∉ c y ∧ ys ∈ c z) := by
      by_contra hcon
      apply hne
      ext ys
      constructor
      · intro h1
        by_contra h2
        exact hcon ⟨ys, Or.inl ⟨h1, h2⟩⟩
      · intro h2
        by_contra h1
        exact hcon ⟨ys, Or.inr ⟨h1, h2⟩⟩
    have eG : ∀ (v : VF M) (i : Fin 3) (g : Fin 3 ⊕ Fin m → M), g (Sum.inl i) = v.val →
        (fun l => g (Sum.inr l)) = ys → (g ∘ excIdxGraph m i ∈ BallFibreConstancy.graph c ↔ ys ∈ c v) := by
      intro v i g h1 h2
      rw [comp_excIdxGraph, h1, h2]
      exact BallFibreConstancy.mem_graph c v ys
    refine ⟨Sum.elim ![(a 0).val, y.val, z.val] ys, ⟨⟨⟨⟨fun _ => (a 0).property, fun _ => y.property⟩,
      fun _ => z.property⟩, ⟨⟨fun _ => y - a 0, hy, rfl⟩, ⟨fun _ => z - a 0, hz, rfl⟩⟩⟩, ?_⟩, ?_⟩
    · rcases hys with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(eG y 1 _ rfl rfl).mpr h1, fun h => h2 ((eG z 2 _ rfl rfl).mp h)⟩
      · exact Or.inr ⟨fun h => h1 ((eG y 1 _ rfl rfl).mp h), (eG z 2 _ rfl rfl).mpr h2⟩
    · funext l
      have hl : l = 0 := Subsingleton.elim _ _
      rw [hl]
      rfl
  · rintro ⟨g, ⟨⟨⟨⟨h0, h1⟩, h2⟩, ⟨⟨d₁, hd₁, e₁⟩, ⟨d₂, hd₂, e₂⟩⟩⟩, hG'⟩, rfl⟩
    let x : VF M := ⟨g (Sum.inl 0), h0 0⟩
    let y : VF M := ⟨g (Sum.inl 1), h1 0⟩
    let z : VF M := ⟨g (Sum.inl 2), h2 0⟩
    have ey : y - x = d₁ 0 := by
      apply Subtype.ext
      exact (congrFun e₁ 0).symm
    have ez : z - x = d₂ 0 := by
      apply Subtype.ext
      exact (congrFun e₂ 0).symm
    have eG : ∀ (v : VF M) (i : Fin 3), g (Sum.inl i) = v.val →
        (g ∘ excIdxGraph m i ∈ BallFibreConstancy.graph c ↔ (fun l => g (Sum.inr l)) ∈ c v) := by
      intro v i h1
      rw [comp_excIdxGraph, h1]
      exact BallFibreConstancy.mem_graph c v _
    refine ⟨fun _ => x, ⟨y, z, ?_, ?_, ?_⟩, ?_⟩
    · show (1 : Gamma M).val ≤ vfValue (y - x)
      rw [ey]
      exact hd₁
    · show (1 : Gamma M).val ≤ vfValue (z - x)
      rw [ez]
      exact hd₂
    · intro heq
      rcases hG' with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · exact hg2 ((eG z 2 rfl).mpr (heq ▸ (eG y 1 rfl).mp hg1))
      · exact hg1 ((eG y 1 rfl).mpr (heq ▸ (eG z 2 rfl).mp hg2))
    · funext l
      have hl : l = 0 := Subsingleton.elim _ _
      rw [hl]
      rfl

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- **An `RV`-valued code with its exceptional set.** For an object `X` of degree `1 + k` over the
base of a setting there is a function `c` from `VF` to sets of `RV`-tuples such that:
`c a = c a'` implies that the values of `X` at `a` and `a'` have the same image over
`S ∪ {a} ∪ {a'}`; the set of the `x` such that `c` is not constant on `x + 𝒪` is a finite union of
cosets of `𝒪`; and that set is definable over the base. -/
theorem exists_rv_code_exc (S : Setting M) {k : ℕ} (X : VFObject (M := M) (S.C.base : Set M) (1 + k)) :
    ∃ (m : ℕ) (c : VF M → Set (Fin m → M)),
      (∀ a a' : VF M, c a = c a' →
        Bounded.baseChangeKRC S.hc (ModelValueGroup M)
            (Set.subset_union_left : Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a) ⊆
              Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a) ∪
                Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a'))
            (Bounded.valueAt S.hc (ModelValueGroup M) X (fun _ => a)) =
          Bounded.baseChangeKRC S.hc (ModelValueGroup M)
            (Set.subset_union_right : Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a') ⊆
              Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a) ∪
                Bounded.adjoinPt (S.C.base : Set M) (fun _ : Fin 1 => a'))
            (Bounded.valueAt S.hc (ModelValueGroup M) X (fun _ => a'))) ∧
      (∃ Fs : Finset (VF M), ∀ x, x ∈ Bounded.excSet c ↔
        ∃ c₀ ∈ Fs, (1 : Gamma M).val ≤ vfValue (x - c₀)) ∧
      (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M)
        {p : Mixed M 1 0 | p.1 0 ∈ Bounded.excSet c} := by
  obtain ⟨m, c, hf, hG, hg, hagr⟩ := S.exists_rv_code X
  exact ⟨m, c, hagr, Bounded.excSet_cosets S.hc S.C.model00 S.C.base c hf hg,
    Bounded.mixed_vf_definable (Bounded.excSet_definable S.hc c hG)⟩

end FourierSection2.Setting
