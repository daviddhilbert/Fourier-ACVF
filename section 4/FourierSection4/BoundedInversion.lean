import FourierSection4.BoundedInvB

/-!
# Section 4 over `KRC^⋄`: the inversion formula (Theorem 4.6) and Corollary 4.11

* **`fourier_inversion`** (Theorem 4.6): `𝓕𝓕f = f(-·)` in `ifn(VFⁿ)`, for every `f` (in the bounded setting
  every function is a Schwartz function, `ifn = 𝒮_n`).
* `reflIFn_reflIFn`: the reflection is an involution.
* **`fourierIFn_bijective`** (Corollary 4.11): `𝓕` is a bijection of `𝒮_n = ifn(VFⁿ)`, with inverse `f ↦ 𝓕f(-·)`.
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
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section Thm46

variable {S : Setting M} {n : ℕ}

/-- **Theorem 4.6 (Fourier inversion)**: `𝓕𝓕f = f(-·)`. -/
theorem fourier_inversion (f : IFn S n) : fourierIFn S n (fourierIFn S n f) = reflIFn S n f := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  obtain ⟨D⟩ := exists_fourierData F.1
  rw [fourierIFn_eq F D]
  refine ifn_ext fun z => ?_
  rw [valueKCC_fourierIFn, ifnBc_mk, fourierAt_mk, reflIFn_mk, valueKCC_mk, kccAt]
  refine Ideal.Quotient.eq.mpr ?_
  set T := ext0 S z with hT
  have hST : (S.C.base : Set M) ⊆ T.C.base := base_subset_ext0 S z
  have hz : ∀ i, (z i).val ∈ (T.C.base : Set M) := coord_mem_ext0 (S := S) z
  set K := kerK S F.1 (kernelFun S D.he₁0 D.he₂0 D.he₁ D.he₂) with hK
  set W := funBc S T hST (reindexFun S (swapXB n) K) with hW
  set FT := funBc S T hST F.1 with hFT
  have hrep : (irepBc hST D.hatRep).1 = Setting.Fun.pint T (n := 1 + n) (m := n) W := by
    show funBc S T hST (fourierRep S D.he₁0 D.he₂0 D.he₁ D.he₂ F.1) = _
    rw [fourierRep, funBc_pint]
  show Inv T ooSet (leb (twist T z hz (irepBc hST D.hatRep).1) - lastSlice S (negX S F.1) z)
  rw [hrep]
  -- the closure facts for the points `((d, b), x)`
  have hcl : ∀ (d : Fin 1 → VF M) (b x : Fin n → VF M),
      let Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append d b) x)
      (T.C.base : Set M) ⊆ cl Y ∧ (∀ i, (d i).val ∈ cl Y) ∧ (∀ i, (b i).val ∈ cl Y) ∧ (∀ i, (x i).val ∈ cl Y) := by
    intro d b x
    refine ⟨fun c hc => subset_cl _ (Or.inl hc), fun i => subset_cl _ (Or.inr ⟨Fin.castAdd n (Fin.castAdd n i), ?_⟩),
      fun i => subset_cl _ (Or.inr ⟨Fin.castAdd n (Fin.natAdd 1 i), ?_⟩),
      fun i => subset_cl _ (Or.inr ⟨Fin.natAdd (1 + n) i, ?_⟩)⟩ <;>
    simp [vfValues, Fin.append_left, Fin.append_right]
  refine inversion_at z hz FT (firstInv_funBc hST F.2) (D.const.funBc hST) D.he₂0 (hST D.he₂)
    (D.out_large le_rfl) W ?_ ?_ _ ?_
  · intro d b x hb
    obtain ⟨hS0, hd, hb', hx⟩ := hcl d b x
    set Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append d b) x) with hY
    have hS0' : (S.C.base : Set M) ⊆ cl Y := hST.trans hS0
    have hw : (d 0 - ∑ i, x i * b i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
      (vf_sum_mem_closure Finset.univ _ (hS0 T.zero_mem_base) (fun i _ => Bounded.vf_mul_mem_closure (hx i) (hb' i)))
    have e2 := reindexFun_value (swapXB n) K (Fin.append (Fin.append d b) x)
    rw [comp_swapXB] at e2
    have hP1 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append d b) x) ⊆ cl Y := subset_cl Y
    have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d b) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0' _ (append_closure (append_closure hd hb') hx)
    have hP3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x b)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0' _ (append_closure hd (append_closure hx hb'))
    have hP4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst (d 0 - ∑ i, x i * b i)) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0' _ (append_closure (fin1_closure hw) hx)
    have hP5 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (cst (d 0 - ∑ i, x i * b i)) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (fin1_closure hw) hx)
    refine agr_via Y hP1 hP5 (fun c hc => Or.inl hc) ?_
    rw [hW, hFT, funBc_value, funBc_value, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC,
      e2.bc_eq hP2 hP3]
    by_cases hxin : ∀ i, Valued.v (x i) < Valued.v D.e₁
    · rw [(kerK_value D.he₁0 D.he₂0 D.he₁ D.he₂ F.1 F.2 d x b hxin hb).bc_eq hP3 hP4]
    · rw [kerK_value_out D.he₁0 D.he₂0 D.he₁ D.he₂ F.1 d x b (fun h => hxin h.1), D.supp _ x hxin, map_zero,
        map_zero]
  · intro d b x hb
    have e2 := reindexFun_value (swapXB n) K (Fin.append (Fin.append d b) x)
    rw [comp_swapXB, kerK_value_out D.he₁0 D.he₂0 D.he₁ D.he₂ F.1 d x b (fun h => hb h.2)] at e2
    have hdef := reindex_params (S := S) (swapXB n) (Fin.append (Fin.append d b) x)
    rw [comp_swapXB] at hdef
    rw [hW, funBc_value, Agr.eq_of_def e2 Agr.zero hdef, map_zero]
  · intro d
    have e1 := lastSlice_value (negX S F.1) z d
    have e2 := negX_value F.1 d z
    set Y := Bounded.adjoinPt (T.C.base : Set M) d with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := hST.trans hBY
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt d i)
    have hzY : ∀ i, (z i).val ∈ cl Y := fun i => hBY (hz i)
    have hnz : ∀ i, ((-z) i).val ∈ cl Y := fun i => vf_neg_mem_closure (hzY i)
    have hQ1 : Bounded.adjoinPt (T.C.base : Set M) d ⊆ cl Y := subset_cl Y
    have hQ2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d z) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hd hzY)
    have hQ3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (-z)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hd hnz)
    have hQ4 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d (-z)) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (append_closure hd hnz)
    refine agr_via Y hQ1 hQ4 (fun c hc => Or.inl hc) ?_
    rw [hFT, funBc_value, baseChangeKRC_baseChangeKRC, e1.bc_eq hQ1 hQ2, e2.bc_eq hQ2 hQ3]

end Thm46

/-! ### Corollary 4.11 -/

section Cor411

variable {S : Setting M} {n : ℕ}

theorem negX_negX (F : S.Fun (1 + n)) : negX S (negX S F) = F := by
  refine Setting.Fun.ext fun p => Agr.eq ?_
  obtain ⟨d, x, rfl⟩ := exists_append p
  have e1 := negX_value (negX S F) d x
  have e2 := negX_value F d (-x)
  rw [neg_neg] at e2
  exact e1.trans e2 (fun c hc => (negX_params d x c hc).mono Set.subset_union_left)

/-- The reflection is an involution. -/
theorem reflIFn_reflIFn (f : IFn S n) : reflIFn S n (reflIFn S n f) = f := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [reflIFn_mk, reflIFn_mk]
  exact congrArg _ (Subtype.ext (negX_negX F.1))

/-- **`𝓕` commutes with the reflection.** -/
theorem fourierIFn_reflIFn (f : IFn S n) : fourierIFn S n (reflIFn S n f) = reflIFn S n (fourierIFn S n f) := by
  rw [← fourier_inversion f, fourier_inversion (fourierIFn S n f)]

/-- **Corollary 4.11**: `𝓕` is a bijection of `𝒮_n = ifn(VFⁿ)`; its inverse is `f ↦ 𝓕f(-·)`. -/
theorem fourierIFn_bijective : Function.Bijective (fourierIFn S n) := by
  refine ⟨fun f g h => ?_, fun f => ⟨fourierIFn S n (reflIFn S n f), by rw [fourier_inversion, reflIFn_reflIFn]⟩⟩
  have h' := congrArg (fun k => reflIFn S n (fourierIFn S n k)) h
  simp only [fourier_inversion, reflIFn_reflIFn] at h'
  exact h'

theorem fourierIFn_left_inverse (f : IFn S n) : reflIFn S n (fourierIFn S n (fourierIFn S n f)) = f := by
  rw [fourier_inversion, reflIFn_reflIFn]

end Cor411

end FourierSection4.Bdd
