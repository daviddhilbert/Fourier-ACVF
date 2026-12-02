import FourierSection2.BoundedBasePoints
import FourierSection2.BoundedCancelLevels
import «section 6».ClopenCriterion

/-!
# The reduced setting, and the integral in terms of contraction classes (Lemma A, links)

The bounded ring `KRC^⋄` of a setting `S` depends only on the real part `S.C.base` of the base. The
`Γ`-points `Ξ` of `S` enter the bases `S⟨a⟩`, which are definable closures with the names `Ξ`.

* `Setting.reduce S`: the setting with the same real base and with the `Γ`-points that are
  definable over the `VF`-points of the base. Its bases at points lie in the definable closure of
  `T⟨a⟩` without names, so classes over them can be moved to `T⟨a⟩`
  (`Setting.reduce_transfer`).
* `Setting.supp`, `Setting.hpt`, `Setting.hdcl`: the hypotheses of `cancel_rel_levels` for the base
  of a setting.
* `Setting.rvIntegral_vfClass`: the bounded integral of an object is the class of any of its
  normalized measured contractions.
* `Setting.cls_eq_iff_cancel`: two objects of one degree have the same class in `K μ_Γ VF^⋄[*]` iff
  their contraction classes are `μIsp^db`-related after adding one class.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondGrothendieck
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.LiftClasses DiamondIntegral.Section7.Proposition724
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.PieceCombination DiamondIntegral.Section6.DiamondStandardContraction

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF] (S : Setting M)

/-- The `VF`-points of the base. -/
def vfPoints : Set M := {x | x ∈ (S.C.base : Set M) ∧ iVF x}

/-- The base is the definable closure of its `VF`-points, without `Γ`-names. -/
theorem closure_vfPoints_real :
    (closureBase (⟨S.vfPoints, ∅⟩ : Base (M := M))).real = (S.C.base : Set M) := by
  apply Set.Subset.antisymm
  · have h := (closureBase_mono (B := (⟨S.vfPoints, ∅⟩ : Base (M := M))) (C := S.base) (fun x hx => hx.1)
      (Set.empty_subset _)).1
    rw [S.closureBase_base] at h
    exact h
  · intro c hc
    rcases TypedModelMap.sort_cover (M := M) c with hv | hr
    · exact (subset_closureBase _).1 ⟨hc, hv⟩
    · obtain ⟨x, hx, hxc⟩ := S.base_rv_lift c hc hr
      have hxA : x.val ∈ (closureBase (⟨S.vfPoints, ∅⟩ : Base (M := M))).real :=
        (subset_closureBase _).1 ⟨hx, x.property⟩
      have h := closureBase_real_fun_mem S.hc (⟨S.vfPoints, ∅⟩ : Base (M := M)) Fn.rvMap ![x.val] (by
        intro i
        fin_cases i
        exact hxA)
      rw [← hxc]
      exact h

theorem vfPoints_small : Cardinal.mk S.vfPoints < S.C.κ :=
  (Cardinal.mk_le_mk_of_subset (fun _ hx => hx.1 : S.vfPoints ⊆ (S.C.base : Set M))).trans_lt S.C.small

/-- A point of the base field of value `> 0`, chosen. -/
def posPoint : VF M := Classical.choose S.exists_point_pos

theorem posPoint_ne : S.posPoint ≠ 0 := (Classical.choose_spec S.exists_point_pos).1

theorem posPoint_mem : S.posPoint.val ∈ (S.C.base : Set M) := (Classical.choose_spec S.exists_point_pos).2.1

theorem posPoint_value : (1 : Gamma M) < finiteValue S.posPoint S.posPoint_ne := by
  have h := (Classical.choose_spec S.exists_point_pos).2.2
  show (1 : Gamma M).val < vfValue S.posPoint
  rw [← Bounded.vfValue_one]
  exact (DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible 1 S.posPoint).mpr (by rwa [map_one])

/-- **The reduced setting**: the same real base, with the `Γ`-points definable over it. -/
def reduce : Setting M where
  hc := S.hc
  C := S.C
  Ξ := (closureBase (⟨S.vfPoints, ∅⟩ : Base (M := M))).gamma
  hΞ := IntegrationInACVF.Section6.closureBase_gamma_small S.C.uncountable _ S.vfPoints_small
    (by simpa using Cardinal.aleph0_pos.trans S.C.uncountable)
  generated := ⟨S.vfPoints, ∅, fun _ hx => hx.1, Set.empty_subset _, fun _ hx => hx.2,
    IntegrationInACVF.Section6.gammaBase_eq_of_components S.closure_vfPoints_real rfl⟩
  γ := finiteValue S.posPoint S.posPoint_ne
  hγ := (gamma_real_codes_iff S.hc S.vfPoints _).mpr
    (finiteValue_named S.posPoint S.posPoint_ne
      (show S.vfPoints.Definable LRV {z : Fin 1 → M | z 0 = S.posPoint.val} from
        (Set.DefinableFun.proj LRV).ofPred_eq
          (LRV.definableFun_const _ (⟨S.posPoint_mem, S.posPoint.property⟩ : S.posPoint.val ∈ S.vfPoints))))
  hγ1 := S.posPoint_value

theorem reduce_C : S.reduce.C = S.C := rfl

theorem reduce_hc : S.reduce.hc = S.hc := rfl

/-- **The bases of the reduced setting at points lie in the definable closure of `T⟨a⟩`.** -/
theorem reduce_transfer {p : ℕ} (a : Fin p → VF M) :
    Transfer (BT (S.reduce.extendVF a).C.base) (BT (adjoin S.C.base a)) := by
  refine Transfer.ofDcl (fun c hc => ?_) (fun γ hγ => absurd hγ (Set.notMem_empty γ))
  have hmono := (closureBase_mono
    (B := (⟨S.reduce.base.real ∪ Set.range (fun j => (a j).val), S.reduce.base.gamma ∪ ∅⟩ : Base (M := M)))
    (C := closureBase (BT (adjoin S.C.base a))) ?_ ?_).1
  · rw [closureBase_idempotent] at hmono
    exact hmono hc
  · rintro x (hx | ⟨j, rfl⟩)
    · exact (subset_closureBase _).1 (subset_adjoin a hx)
    · exact (subset_closureBase _).1 (coordinate_mem_adjoin a j)
  · rintro γ (hγ | hγ)
    · exact (closureBase_mono (B := (⟨S.vfPoints, ∅⟩ : Base (M := M))) (C := BT (adjoin S.C.base a))
        (fun x hx => subset_adjoin a hx.1) (Set.empty_subset _)).2 hγ
    · exact hγ.elim

theorem adjoin_subset_extendVF {p : ℕ} (a : Fin p → VF M) :
    (adjoin S.C.base a : Set M) ⊆ ((S.extendVF a).C.base : Set M) := by
  refine (Substructure.closure_le (L := LRV)).mpr ?_
  rintro z (hz | ⟨j, rfl⟩)
  · exact (S.base_le_extendVF a).1 hz
  · exact S.extendVF_contains a j

/-! ### The hypotheses on the base -/

/-- The support data of the base of a setting. -/
def supp : Bounded.Supp (G := ModelValueGroup M) S.C.base S.C.κ where
  V := S.supportNames
  hV := S.support.1
  hVT := S.support.2.1
  hTV := S.support.2.2.1
  hnt := S.support.2.2.2
  hsmall := S.C.small
  hΓ := S.nontrivialGamma

theorem hpt (γ : Gamma M) (hγ : Bounded.GammaNamed (S.C.base : Set M) γ) :
    ∃ (e : VF M) (_ : e ≠ 0), e.val ∈ (S.C.base : Set M) ∧ γ.val < vfValue e := by
  obtain ⟨e, he0, heS, -, hlt⟩ := S.exists_point_above γ hγ
  exact ⟨e, he0, heS, hlt⟩

theorem hdcl (x : VF M) (hx : x ∈ vfDefinableClosureField (S.C.base : Set M)) : x.val ∈ (S.C.base : Set M) := by
  have h : x.val ∈ (closureBase S.base).real := ⟨.vf, real_definableAtBase S.base .vf {x.val} hx⟩
  rwa [S.closureBase_base] at h

/-! ### The integral and contraction classes -/

variable {m : ℕ}

/-- **The bounded integral of an object is the class of a contraction.** -/
theorem rvIntegral_vfClass (Z : VFObject (M := M) (S.C.base : Set M) (m + 1))
    (F : NormalizedMeasuredContraction (G := ModelValueGroup M) Z.carrier Z.form 1) :
    S.rvIntegral m (vfClass (ModelValueGroup M) S.hc Z) =
      (ispCon (BT S.C.base) m).mk' (Bounded.nmcCls S.hc S.C.model00 S.C.uncountable S.C.saturated
        modelValued_compatible S.C.small S.nontrivialGamma F Fin.elim0 (object_hFin Z Fin.elim0)) :=
  (integral_vfClass S.C.model00 S.hc S.C.uncountable S.C.saturated modelValued_compatible S.supportNames
    S.support.1 S.support.2.1 S.support.2.2.1 S.support.2.2.2 S.C.small S.nontrivialGamma _ _ Z).trans
    (contractionClass_eq S.C.model00 S.hc S.C.uncountable S.C.saturated modelValued_compatible S.supportNames
      S.support.1 S.support.2.1 S.support.2.2.1 S.support.2.2.2 S.C.small S.nontrivialGamma Z F)

/-- **Equality of classes in `K μ_Γ VF^⋄[*]` is cancellation of contraction classes.** -/
theorem cls_eq_iff_cancel (Z₁ Z₂ : VFObject (M := M) (S.C.base : Set M) (m + 1))
    (F₁ : NormalizedMeasuredContraction (G := ModelValueGroup M) Z₁.carrier Z₁.form 1)
    (F₂ : NormalizedMeasuredContraction (G := ModelValueGroup M) Z₂.carrier Z₂.form 1) :
    (Bounded.cls S.hc Z₁ : Bounded.KD S.hc (ModelValueGroup M) (S.C.base : Set M)) = Bounded.cls S.hc Z₂ ↔
      ∃ w : Cls (BT S.C.base) (m + 1),
        IspRel (Bounded.nmcCls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.C.small
            S.nontrivialGamma F₁ Fin.elim0 (object_hFin Z₁ Fin.elim0) + w)
          (Bounded.nmcCls S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.C.small
            S.nontrivialGamma F₂ Fin.elim0 (object_hFin Z₂ Fin.elim0) + w) := by
  constructor
  · intro h
    have hg := Bounded.gcl_eq_of_cls_eq S.hc (ModelValueGroup M) S.one_mem_base S.neg_one_mem_base S.zero_mem_base
      S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.C.small S.nontrivialGamma _ _ h
    obtain ⟨q, hq⟩ := (S.gcl_eq_iff_rvIntegral Z₁ Z₂).mp hg
    obtain ⟨w, rfl⟩ := (ispCon (BT S.C.base) m).mk'_surjective q
    rw [S.rvIntegral_vfClass Z₁ F₁, S.rvIntegral_vfClass Z₂ F₂, ← map_add, ← map_add] at hq
    exact ⟨w, (ispCon_mk_eq _ _).mp hq⟩
  · rintro ⟨w, hw⟩
    apply Bounded.cls_eq_of_gcl_eq
    apply (S.gcl_eq_iff_rvIntegral Z₁ Z₂).mpr
    refine ⟨(ispCon (BT S.C.base) m).mk' w, ?_⟩
    rw [S.rvIntegral_vfClass Z₁ F₁, S.rvIntegral_vfClass Z₂ F₂, ← map_add, ← map_add]
    exact (ispCon_mk_eq _ _).mpr hw

end FourierSection2.Setting
