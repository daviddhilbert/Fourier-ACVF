import FourierSection4.BoundedKernel

/-!
# Section 4 over `KRC^⋄`: the global Fourier transform on a box

For a representative `F(d, x)` vanishing for `|xᵢ| ≥ |e₁|` and `e₂ ∈ VF(S)ˣ`, let
`F̂(d, b) = ∫ K(d, x, b) dx = ∫ F(d - Σ bᵢ xᵢ, x) 𝟙_{|b| < |e₂|} dx` (`fourierRep`), a function on `VF¹⁺ⁿ`.

* **`lastSlice_fourierRep`**: for `|bᵢ| < |e₂|`, the slice `d ↦ F̂(d, b)` over `S⁰⟨b⟩` is
  `leb (F(d - χ_b(x), x))`, the representative of `f̂(b)` computed over `S⁰⟨b⟩` (Definition 4.1 at the
  point `b`, the base being enlarged by `b`).
* `lastSlice_fourierRep_out`: for `b` outside the box, the slice is `0`.
* `firstInv_fourierRep`: `F̂` is `𝔐`-invariant in `d` (an element of `IRep`), and `𝒪`-invariant when `F` is.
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

/-! ### Base change of representatives -/

section BaseChange

variable {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {n : ℕ}

theorem firstInv_funBc {W : Set (VF M)} {F : S.Fun (1 + n)} (hF : FirstInv S W F) :
    FirstInv T W (funBc S T hST F) := fun d d' x h => by
  rw [funBc_value, funBc_value]
  exact (hF d d' x h).mono _ _

end BaseChange

/-! ### The reordering `(d, x, b) ↦ (d, b, x)` -/

section Swap

variable {n : ℕ}

/-- The reindexing between `(d, x, b)` and `(d, b, x)`. -/
def swapXB (n : ℕ) : Fin (1 + (n + n)) ≃ Fin ((1 + n) + n) where
  toFun := Fin.addCases (fun _ => Fin.castAdd n (Fin.castAdd n 0))
    (Fin.addCases (fun i => Fin.natAdd (1 + n) i) (fun i => Fin.castAdd n (Fin.natAdd 1 i)))
  invFun := Fin.addCases (Fin.addCases (fun _ => Fin.castAdd (n + n) 0) (fun i => Fin.natAdd 1 (Fin.natAdd n i)))
    (fun i => Fin.natAdd 1 (Fin.castAdd n i))
  left_inv := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Subsingleton.elim j 0]; simp only [Fin.addCases_left]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [Fin.addCases_left, Fin.addCases_right]
  right_inv := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Subsingleton.elim i 0]; simp only [Fin.addCases_left]
      · simp only [Fin.addCases_left, Fin.addCases_right]
    · simp only [Fin.addCases_left, Fin.addCases_right]

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_swapXB {α : Type*} (d : Fin 1 → α) (b x : Fin n → α) :
    Fin.append (Fin.append d b) x ∘ swapXB n = Fin.append d (Fin.append x b) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Subsingleton.elim j 0]
    simp only [swapXB, Equiv.coe_fn_mk, Function.comp_apply, Fin.addCases_left, Fin.append_left]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [swapXB, Equiv.coe_fn_mk, Function.comp_apply, Fin.addCases_left, Fin.addCases_right,
        Fin.append_left, Fin.append_right]

end Swap

/-! ### The global transform -/

section Global

variable (S : Setting M) {n : ℕ} {e₁ e₂ : VF M} (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0)
  (he₁ : e₁.val ∈ (S.C.base : Set M)) (he₂ : e₂.val ∈ (S.C.base : Set M))

/-- **The global transform on the box `|b| < |e₂|`**: `F̂(d, b) = ∫ K(d, x, b) dx`. -/
def fourierRep (F : S.Fun (1 + n)) : S.Fun (1 + n) :=
  Setting.Fun.pint S (n := 1 + n) (m := n) (reindexFun S (swapXB n) (kerK S F (kernelFun S he₁0 he₂0 he₁ he₂)))

variable {S}

/-- `F` vanishes for `|xᵢ| ≥ |e₁|`. -/
def XSupp (e₁ : VF M) (F : S.Fun (1 + n)) : Prop :=
  ∀ (d : Fin 1 → VF M) (x : Fin n → VF M), ¬ (∀ i, Valued.v (x i) < Valued.v e₁) →
    Setting.Fun.value S F (Fin.append d x) = 0

theorem ext0_append_le (d : Fin 1 → VF M) (b : Fin n → VF M) :
    ((ext0 (ext0 S b) d).C.base : Set M) ⊆ ((ext0 S (Fin.append d b)).C.base : Set M) := by
  have hb : ∀ i, (b i).val ∈ ((ext0 S (Fin.append d b)).C.base : Set M) := fun i => by
    simpa only [Fin.append_right] using coord_mem_ext0 (S := S) (Fin.append d b) (Fin.natAdd 1 i)
  have hd : ∀ i, (d i).val ∈ ((ext0 S (Fin.append d b)).C.base : Set M) := fun i => by
    simpa only [Fin.append_left] using coord_mem_ext0 (S := S) (Fin.append d b) (Fin.castAdd n i)
  have h1 : ((ext0 S b).C.base : Set M) ⊆ ((ext0 S (Fin.append d b)).C.base : Set M) :=
    reduce_extendVF_le S _ b (base_subset_ext0 S _) hb
  exact reduce_extendVF_le (ext0 S b) _ d h1 hd

variable {he₁0 he₂0 he₁ he₂}

/-- **The slice of the global transform at `b` in the box** is the transform at `b` over `S⁰⟨b⟩`. -/
theorem lastSlice_fourierRep (F : S.Fun (1 + n)) (hF : FirstInv S mmSet F) (hsupp : XSupp e₁ F)
    (b : Fin n → VF M) (hb : ∀ i, Valued.v (b i) < Valued.v e₂) :
    lastSlice S (fourierRep S he₁0 he₂0 he₁ he₂ F) b =
      leb (twist (ext0 S b) b (coord_mem_ext0 (S := S) b) (funBc S (ext0 S b) (base_subset_ext0 S b) F)) := by
  set Tb := ext0 S b with hTb
  have hbT : ∀ i, (b i).val ∈ (Tb.C.base : Set M) := coord_mem_ext0 (S := S) b
  set Fb := funBc S Tb (base_subset_ext0 S b) F with hFb
  set K := kerK S F (kernelFun S he₁0 he₂0 he₁ he₂) with hK
  set Gr := reindexFun S (swapXB n) K with hGr
  refine lastSlice_eq_of_agr _ b _ (fun d => ?_)
  set T₁ := ext0 Tb d with hT₁
  set T₂ := ext0 S (Fin.append d b) with hT₂
  have h12 : (T₁.C.base : Set M) ⊆ T₂.C.base := ext0_append_le d b
  have eL := pint_agr_slice (S := S) (n := 1 + n) (m := n) Gr (Fin.append d b)
  have eR := pint_agr_slice (S := Tb) (n := 1) (m := n) (twist Tb b hbT Fb) d
  have hint : Agr S.hc (Setting.Fun.integral T₁ (Setting.Fun.slice Tb.reduce d (twist Tb b hbT Fb)))
      (Setting.Fun.integral T₂ (Setting.Fun.slice S.reduce (Fin.append d b) Gr)) := by
    refine integral_agr_of_le h12 _ _ (fun x => ?_)
    have e1 := slice_agr (S := Tb) (n := 1) (m := n) (twist Tb b hbT Fb) d x
    have e2 := twist_value b hbT Fb d x
    rw [hFb, funBc_value] at e2
    have e3 := slice_agr (S := S) (n := 1 + n) (m := n) Gr (Fin.append d b) x
    have e4 := reindexFun_value (swapXB n) K (Fin.append (Fin.append d b) x)
    rw [comp_swapXB] at e4
    have hsum : ∑ i, b i * x i = ∑ i, x i * b i := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    set Y := Bounded.adjoinPt (T₂.C.base : Set M) x with hY
    have hBY : (T₂.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
    have hT0 : (Tb.C.base : Set M) ⊆ cl Y := (base_subset_ext0 Tb d).trans (h12.trans hBY)
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => hBY (by
      simpa only [Fin.append_left] using coord_mem_ext0 (S := S) (Fin.append d b) (Fin.castAdd n i))
    have hb' : ∀ i, (b i).val ∈ cl Y := fun i => hT0 (hbT i)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt x i)
    have hw : (d 0 - ∑ i, x i * b i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
      (vf_sum_mem_closure Finset.univ (fun i => x i * b i) (hS0 S.zero_mem_base)
        (fun i _ => Bounded.vf_mul_mem_closure (hx i) (hb' i)))
    have hA1 : Bounded.adjoinPt (T₁.C.base : Set M) x ⊆ cl Y := fun c hc => subset_cl Y (adjoinPt_mono h12 x hc)
    have hA2 : Bounded.adjoinPt (T₂.C.base : Set M) x ⊆ cl Y := subset_cl Y
    have hA3 : Bounded.adjoinPt (Tb.C.base : Set M) (Fin.append d x) ⊆ cl Y :=
      adjoinPt_sub_cl hT0 _ (append_closure hd hx)
    have hA4 : Bounded.adjoinPt (Tb.C.base : Set M) (Fin.append (cst (d 0 - ∑ i, b i * x i)) x) ⊆ cl Y := by
      rw [hsum]; exact adjoinPt_sub_cl hT0 _ (append_closure (fin1_closure hw) hx)
    have hA5 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst (d 0 - ∑ i, b i * x i)) x) ⊆ cl Y := by
      rw [hsum]; exact adjoinPt_sub_cl hS0 _ (append_closure (fin1_closure hw) hx)
    have hA6 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d b) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hb') hx)
    have hA7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x b)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hd (append_closure hx hb'))
    have hA8 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst (d 0 - ∑ i, x i * b i)) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (fin1_closure hw) hx)
    refine agr_via Y hA1 hA2 (fun c hc => Or.inr hc) ?_
    rw [e1.bc_eq hA1 hA3, e2.bc_eq hA3 hA4, baseChangeKRC_baseChangeKRC, e3.bc_eq hA2 hA6, e4.bc_eq hA6 hA7]
    by_cases hxin : ∀ i, Valued.v (x i) < Valued.v e₁
    · have e5 := kerK_value he₁0 he₂0 he₁ he₂ F hF d x b hxin hb
      rw [e5.bc_eq hA7 hA8]
      have hpt : Fin.append (cst (d 0 - ∑ i, b i * x i)) x = Fin.append (cst (d 0 - ∑ i, x i * b i)) x := by
        rw [hsum]
      have h6 : Agr S.hc (Setting.Fun.value S F (Fin.append (cst (d 0 - ∑ i, b i * x i)) x))
          (Setting.Fun.value S F (Fin.append (cst (d 0 - ∑ i, x i * b i)) x)) := by
        rw [hpt]; exact Agr.refl _
      exact h6.bc_eq _ _
    · rw [kerK_value_out he₁0 he₂0 he₁ he₂ F d x b (fun h => hxin h.1), map_zero]
      have hz : Setting.Fun.value S F (Fin.append (cst (d 0 - ∑ i, b i * x i)) x) = 0 := hsupp _ x hxin
      rw [hz, map_zero]
  refine (eL.trans hint.symm (fun c hc => ?_)).trans eR.symm (fun c hc => ?_)
  · exact (ext0_definable S _ c hc).mono Set.subset_union_left
  · exact (ext0_definable Tb d c hc).mono Set.subset_union_right

/-- **Outside the box the global transform vanishes.** -/
theorem lastSlice_fourierRep_out (F : S.Fun (1 + n)) (b : Fin n → VF M)
    (hb : ¬ ∀ i, Valued.v (b i) < Valued.v e₂) :
    lastSlice S (fourierRep S he₁0 he₂0 he₁ he₂ F) b = 0 := by
  refine lastSlice_eq_of_agr _ b _ (fun d => ?_)
  rw [Setting.Fun.value_zero]
  set Gr := reindexFun S (swapXB n) (kerK S F (kernelFun S he₁0 he₂0 he₁ he₂)) with hGr
  have hsl : Setting.Fun.slice S.reduce (Fin.append d b) Gr = 0 := by
    refine slice_eq_of_agr _ _ _ (fun x => ?_)
    rw [Setting.Fun.value_zero]
    have e4 := reindexFun_value (swapXB n) (kerK S F (kernelFun S he₁0 he₂0 he₁ he₂)) (Fin.append (Fin.append d b) x)
    rw [comp_swapXB, kerK_value_out he₁0 he₂0 he₁ he₂ F d x b (fun h => hb h.2)] at e4
    refine e4.trans Agr.zero (fun c hc => ?_)
    refine Bounded.definable₁_of_mem (Or.inl ?_)
    rcases hc with hc | ⟨i, rfl⟩
    · exact Or.inl hc
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inr ⟨Fin.castAdd n (Fin.castAdd n j), by simp [vfValues, Fin.append_left]⟩
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
        · exact Or.inr ⟨Fin.natAdd (1 + n) k, by simp [vfValues, Fin.append_left, Fin.append_right]⟩
        · refine Or.inr ⟨Fin.castAdd n (Fin.natAdd 1 k), ?_⟩
          show (Fin.append (Fin.append d b) x (Fin.castAdd n (Fin.natAdd 1 k))).val =
            (Fin.append d (Fin.append x b) (Fin.natAdd 1 (Fin.natAdd n k))).val
          rw [Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_right]
  have hp := pint_agr_slice (S := S) (n := 1 + n) (m := n) Gr (Fin.append d b)
  rw [hsl, Setting.Fun.integral_zero] at hp
  exact hp.trans Agr.zero (fun c hc => (ext0_definable S _ c hc).mono Set.subset_union_left)

/-- **The global transform is `𝔐`-invariant in `d`.** -/
theorem firstInv_fourierRep (F : S.Fun (1 + n)) (hF : FirstInv S mmSet F) (hsupp : XSupp e₁ F) :
    FirstInv S mmSet (fourierRep S he₁0 he₂0 he₁ he₂ F) := by
  refine (firstInv_iff_lastSlice mmSet _).mpr (fun b => ?_)
  by_cases hb : ∀ i, Valued.v (b i) < Valued.v e₂
  · rw [lastSlice_fourierRep F hF hsupp b hb]
    exact leb_inv (firstInv_twist _ _ (firstInv_funBc _ hF))
  · rw [lastSlice_fourierRep_out F b hb]
    exact inv_zero mmSet

end Global

end FourierSection4.Bdd
