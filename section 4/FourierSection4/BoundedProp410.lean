import FourierSection4.BoundedConvFormula

/-!
# Section 4 over `KRC^⋄`: Proposition 4.10 at points of the base

Let `F(d, x)` be a representative.

* **Constancy of `f̂`** (`twist_eq_of_close`, `fourierAt_eq_of_close`): if `F` vanishes for `|xᵢ| ≥ |e|` and
  `|bᵢ - b'ᵢ| |e| ≤ 1`, then `F(d - χ_b(x), x) = F(d - χ_{b'}(x), x)` exactly (`F` is `𝔐`-invariant in `d`),
  so `f̂(b) = f̂(b')`: the radius of constancy of `f̂` is `-v(e)`.
* **Bounded support of `f̂`** (`leb_twist_ooInv`, `fourierAt_eq_zero`): if `F` is constant in `x` on the
  polydiscs `|x - x'| < |r|` and `|b_{i₀}| |r| > 1` for one `i₀`, then `∫ F(d - χ_b(x), x) dx` is
  `𝒪`-invariant in `d`, so `f̂(b) = 0`. Proof: for `u ∈ 𝒪`, `t = u / b_{i₀}` has `|t| < |r|`, and the
  translation `x ↦ x + t e_{i₀}` carries the slice at `d - u` to the slice at `d`.

In the bounded setting every function satisfies both hypotheses for suitable `e`, `r` (bounded support and
local constancy at one radius), so these are the two halves of Proposition 4.10 for every `f ∈ ifn`.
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

section Constancy

theorem mmSet_iff_v (z : VF M) : z ∈ mmSet ↔ Valued.v z < 1 := by
  show (1 : Gamma M).val < vfValue z ↔ _
  rw [← vfValue_one', vlt_iff, map_one]

theorem ooSet_iff_v (z : VF M) : z ∈ ooSet ↔ Valued.v z ≤ 1 := by
  show (1 : Gamma M).val ≤ vfValue z ↔ _
  rw [← vfValue_one', vle_iff, map_one]

variable {S : Setting M} {n : ℕ}

/-- `F` vanishes for `|xᵢ| ≥ |e|` (support in the open polydisc of radius `v(e)`). -/
def XSupp' (e : VF M) (F : S.Fun (1 + n)) : Prop :=
  ∀ (d : Fin 1 → VF M) (x : Fin n → VF M), ¬ (∀ i, Valued.v (x i) < Valued.v e) →
    Setting.Fun.value S F (Fin.append d x) = 0

theorem v_sum_mul_lt_one {e : VF M} {b b' x : Fin n → VF M} (hbb : ∀ i, Valued.v (b i - b' i) * Valued.v e ≤ 1)
    (hx : ∀ i, Valued.v (x i) < Valued.v e) : Valued.v (∑ i, b i * x i - ∑ i, b' i * x i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero (fun i _ => ?_)
  rw [← sub_mul, map_mul]
  rcases eq_or_ne (Valued.v (b i - b' i)) 0 with h0 | h0
  · rw [h0, zero_mul]; exact zero_lt_one
  · calc Valued.v (b i - b' i) * Valued.v (x i) < Valued.v (b i - b' i) * Valued.v e :=
          mul_lt_mul_of_pos_left (hx i) (zero_lt_iff.mpr h0)
      _ ≤ 1 := hbb i

/-- **Constancy of `f̂`, on representatives**: the twists by close frequencies coincide. -/
theorem twist_eq_of_close {e : VF M} {b b' : Fin n → VF M} (hb : ∀ i, (b i).val ∈ (S.C.base : Set M))
    (hb' : ∀ i, (b' i).val ∈ (S.C.base : Set M)) (hbb : ∀ i, Valued.v (b i - b' i) * Valued.v e ≤ 1)
    (F : S.Fun (1 + n)) (hF : FirstInv S mmSet F) (hsupp : XSupp' e F) :
    twist S b hb F = twist S b' hb' F := by
  refine Setting.Fun.ext fun p => Agr.eq ?_
  obtain ⟨d, x, rfl⟩ := exists_append p
  have e1 := twist_value b hb F d x
  have e2 := twist_value b' hb' F d x
  have hmid : Agr S.hc (Setting.Fun.value S F (Fin.append (cst (d 0 - ∑ i, b i * x i)) x))
      (Setting.Fun.value S F (Fin.append (cst (d 0 - ∑ i, b' i * x i)) x)) := by
    by_cases hx : ∀ i, Valued.v (x i) < Valued.v e
    · refine hF _ _ x ?_
      show d 0 - ∑ i, b i * x i - (d 0 - ∑ i, b' i * x i) ∈ mmSet
      rw [mmSet_iff_v, show d 0 - ∑ i, b i * x i - (d 0 - ∑ i, b' i * x i) =
        -(∑ i, b i * x i - ∑ i, b' i * x i) by ring, Valuation.map_neg]
      exact v_sum_mul_lt_one hbb hx
    · rw [hsupp _ x hx, hsupp _ x hx]
      exact Agr.zero
  exact (e1.trans hmid (fun c hc => (twist_params b hb d x c hc).mono Set.subset_union_left)).trans e2.symm
    (fun c hc => (twist_params b' hb' d x c hc).mono Set.subset_union_right)

variable (S) in
/-- **Proposition 4.10, constancy**: `f̂(b) = f̂(b')` for `|bᵢ - b'ᵢ| |e| ≤ 1`, when `f` has a representative
vanishing outside the polydisc of radius `v(e)`. -/
theorem fourierAt_eq_of_close {e : VF M} {b b' : Fin n → VF M} (hb : ∀ i, (b i).val ∈ (S.C.base : Set M))
    (hb' : ∀ i, (b' i).val ∈ (S.C.base : Set M)) (hbb : ∀ i, Valued.v (b i - b' i) * Valued.v e ≤ 1)
    (F : IRep S n) (hsupp : XSupp' e F.1) :
    fourierAt S b hb (Submodule.Quotient.mk F) = fourierAt S b' hb' (Submodule.Quotient.mk F) := by
  rw [fourierAt_mk, fourierAt_mk]
  congr 2
  rw [twist_eq_of_close hb hb' hbb F.1 F.2 hsupp]

end Constancy

/-! ### Bounded support of `f̂` -/

section BoundedSupport

variable {S : Setting M} {n : ℕ}

/-- `F` is constant in `x` on the polydiscs of radius `v(r)`. -/
def XConst (r : VF M) (F : S.Fun (1 + n)) : Prop :=
  ∀ (d : Fin 1 → VF M) (x x' : Fin n → VF M), (∀ i, Valued.v (x i - x' i) < Valued.v r) →
    Agr S.hc (Setting.Fun.value S F (Fin.append d x)) (Setting.Fun.value S F (Fin.append d x'))

/-- The vector `t e_{i₀}`. -/
def unitVec (i₀ : Fin n) (t : VF M) : Fin n → VF M := fun i => if i = i₀ then t else 0

theorem sum_mul_unitVec (b : Fin n → VF M) (i₀ : Fin n) (t : VF M) :
    ∑ i, b i * unitVec i₀ t i = b i₀ * t := by
  rw [Finset.sum_eq_single i₀]
  · simp [unitVec]
  · intro i _ hi; simp [unitVec, hi]
  · intro h; exact absurd (Finset.mem_univ i₀) h

theorem unitVec_mem {T : Setting M} (i₀ : Fin n) {t : VF M} (ht : t.val ∈ (T.C.base : Set M)) :
    ∀ i, (unitVec i₀ t i).val ∈ (T.C.base : Set M) := fun i => by
  unfold unitVec; split_ifs
  · exact ht
  · exact T.zero_mem_base

/-- **Proposition 4.10, bounded support, on representatives**: `∫ F(d - χ_b(x), x) dx` is `𝒪`-invariant
in `d` when `F` is constant at radius `v(r)` and `|b_{i₀}| |r| > 1`. -/
theorem leb_twist_ooInv {r : VF M} {b : Fin n → VF M} (hb : ∀ i, (b i).val ∈ (S.C.base : Set M))
    (F : S.Fun (1 + n)) (hconst : XConst r F) (i₀ : Fin n) (hbr : 1 < Valued.v (b i₀) * Valued.v r) :
    Inv S ooSet (leb (twist S b hb F)) := by
  have hb0 : b i₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul] at hbr; exact absurd hbr (not_lt.mpr zero_le')
  intro a a' haa
  set u := a 0 - a' 0 with hu
  set t := u * (b i₀)⁻¹ with ht
  have hut : b i₀ * t = u := by rw [ht]; field_simp
  have htr : Valued.v t < Valued.v r := by
    have hu1 : Valued.v u ≤ 1 := by
      exact (ooSet_iff_v u).mp haa
    rw [ht, map_mul, map_inv₀]
    have hbpos : 0 < Valued.v (b i₀) := v_pos hb0
    calc Valued.v u * (Valued.v (b i₀))⁻¹ ≤ (Valued.v (b i₀))⁻¹ := by
          simpa using mul_le_mul_of_nonneg_right hu1 (zero_le' (a := (Valued.v (b i₀))⁻¹))
      _ < Valued.v r := by
          rw [inv_lt_iff_one_lt_mul₀ hbpos, mul_comm]; exact hbr
  set T := ext0 S (Fin.append a a') with hT
  have haT : ∀ i, (a i).val ∈ (T.C.base : Set M) := fun i => by
    simpa only [Fin.append_left] using coord_mem_ext0 (S := S) (Fin.append a a') (Fin.castAdd 1 i)
  have ha'T : ∀ i, (a' i).val ∈ (T.C.base : Set M) := fun i => by
    simpa only [Fin.append_right] using coord_mem_ext0 (S := S) (Fin.append a a') (Fin.natAdd 1 i)
  have hbT : ∀ i, (b i).val ∈ (T.C.base : Set M) := fun i => base_subset_ext0 S _ (hb i)
  have htT : t.val ∈ (T.C.base : Set M) := base_closed (Bounded.vf_mul_mem_closure
    (vf_sub_mem_closure' (mem_closure_of_mem (haT 0)) (mem_closure_of_mem (ha'T 0)))
    (mem_closure_of_mem (S.inv_mem_base (hb i₀) |> base_subset_ext0 S _)))
  set w : Fin n → VF M := unitVec i₀ t with hw
  have hwT : ∀ i, (w i).val ∈ (T.C.base : Set M) := unitVec_mem i₀ htT
  have hnw : ∀ i, ((-w) i).val ∈ (T.C.base : Set M) := fun i => by
    simpa using base_closed (vf_neg_mem_closure (mem_closure_of_mem (hwT i)))
  have hTa : ((ext0 S a).C.base : Set M) ⊆ T.C.base := reduce_extendVF_le S T a (base_subset_ext0 S _) haT
  have hTa' : ((ext0 S a').C.base : Set M) ⊆ T.C.base := reduce_extendVF_le S T a' (base_subset_ext0 S _) ha'T
  set sa := Setting.Fun.slice S.reduce a (twist S b hb F) with hsa
  set sa' := Setting.Fun.slice S.reduce a' (twist S b hb F) with hsa'
  -- the slice at `a'` is the translate of the slice at `a` by `-w`
  have hsl : funBc (ext0 S a') T hTa' sa' = Setting.Fun.translate T (-w) hnw (funBc (ext0 S a) T hTa sa) := by
    refine Setting.Fun.ext fun x => Agr.eq ?_
    rw [funBc_value]
    have e1 := slice_agr (S := S) (n := 1) (m := n) (twist S b hb F) a' x
    have e2 := twist_value b hb F a' x
    have e3 : Agr T.hc (Setting.Fun.value T (Setting.Fun.translate T (-w) hnw (funBc (ext0 S a) T hTa sa)) x)
        (Setting.Fun.value T (funBc (ext0 S a) T hTa sa) (x - -w)) :=
      Setting.Fun.translate_value (S := T) (-w) hnw _ x
    rw [sub_neg_eq_add, funBc_value] at e3
    have e4 := slice_agr (S := S) (n := 1) (m := n) (twist S b hb F) a (x + w)
    have e5 := twist_value b hb F a (x + w)
    have hpt : cst (a 0 - ∑ i, b i * (x + w) i) = cst (a' 0 - ∑ i, b i * x i) := by
      funext j
      simp only [cst, Pi.add_apply, mul_add, Finset.sum_add_distrib, hw, sum_mul_unitVec, hut, hu]
      ring
    rw [hpt] at e5
    have e6 := hconst (cst (a' 0 - ∑ i, b i * x i)) (x + w) x (fun i => by
      rw [show (x + w) i - x i = w i by simp]
      simp only [hw, unitVec]
      split_ifs
      · exact htr
      · rw [map_zero]
        exact v_pos (show r ≠ 0 from fun h => by rw [h, map_zero] at htr; exact absurd htr (not_lt.mpr zero_le')))
    set Y := Bounded.adjoinPt (T.C.base : Set M) x with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt x i)
    have hxw : ∀ i, ((x + w) i).val ∈ cl Y := fun i => vf_add_mem_closure (hx i) (hBY (hwT i))
    have ha : ∀ i, (a i).val ∈ cl Y := fun i => hBY (haT i)
    have ha' : ∀ i, (a' i).val ∈ cl Y := fun i => hBY (ha'T i)
    have hc0 : (a' 0 - ∑ i, b i * x i).val ∈ cl Y := vf_sub_mem_closure' (ha' 0)
      (vf_sum_mem_closure Finset.univ (fun i => b i * x i) (hS0 S.zero_mem_base)
        (fun i _ => Bounded.vf_mul_mem_closure (hS0 (hb i)) (hx i)))
    have hA1 : Bounded.adjoinPt ((ext0 S a').C.base : Set M) x ⊆ cl Y := fun c hc => subset_cl Y (adjoinPt_mono hTa' x hc)
    have hA2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a' x) ⊆ cl Y := adjoinPt_sub_cl hS0 _ (append_closure ha' hx)
    have hA3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst (a' 0 - ∑ i, b i * x i)) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (fin1_closure hc0) hx)
    have hA4 : Bounded.adjoinPt (T.C.base : Set M) x ⊆ cl Y := subset_cl Y
    have hA5 : Bounded.adjoinPt (T.C.base : Set M) (x + w) ⊆ cl Y := adjoinPt_sub_cl hBY _ hxw
    have hA6 : Bounded.adjoinPt ((ext0 S a).C.base : Set M) (x + w) ⊆ cl Y :=
      adjoinPt_sub_cl (hTa.trans hBY) _ hxw
    have hA7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a (x + w)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure ha hxw)
    have hA8 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst (a' 0 - ∑ i, b i * x i)) (x + w)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (fin1_closure hc0) hxw)
    have := agr_via (hc := S.hc) Y (A := Bounded.adjoinPt ((ext0 S a').C.base : Set M) x)
      (C := Bounded.adjoinPt (T.C.base : Set M) x) hA1 hA4 (fun c hc => Or.inr hc)
      (x := Setting.Fun.value (ext0 S a') sa' x)
      (z := Setting.Fun.value T (Setting.Fun.translate T (-w) hnw (funBc (ext0 S a) T hTa sa)) x) (by
        rw [e1.bc_eq hA1 hA2, e2.bc_eq hA2 hA3, e3.bc_eq hA4 hA5, baseChangeKRC_baseChangeKRC, e4.bc_eq hA6 hA7,
          e5.bc_eq hA7 hA8, e6.bc_eq hA8 hA3])
    exact (Agr.bc _ _).trans this (fun c hc => Bounded.definable₁_of_mem (Or.inr (adjoinPt_mono hTa' x hc)))
  -- the two integrals over `T`
  have hint : Bounded.baseChangeKRC S.hc G hTa' (Setting.Fun.integral (ext0 S a') sa') =
      Bounded.baseChangeKRC S.hc G hTa (Setting.Fun.integral (ext0 S a) sa) := by
    rw [← funBc_integral, ← funBc_integral, hsl, Setting.Fun.integral_translate]
  have eA := pint_agr_slice (S := S) (n := 1) (m := n) (twist S b hb F) a
  have eA' := pint_agr_slice (S := S) (n := 1) (m := n) (twist S b hb F) a'
  have hmid : Agr S.hc (Setting.Fun.integral (ext0 S a) sa) (Setting.Fun.integral (ext0 S a') sa') := by
    refine agr_of_bc_eq hTa hTa' (fun c hc => ?_) hint.symm
    refine (ext0_definable S (Fin.append a a') c hc).mono (fun c' hc' => ?_)
    rcases hc' with hc' | ⟨i, rfl⟩
    · exact Or.inl (base_subset_ext0 S a hc')
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl (adjoinPt_subset_ext0 S a (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩))
      · exact Or.inr (adjoinPt_subset_ext0 S a' (Or.inr ⟨j, by
          show (a' j).val = (Fin.append a a' (Fin.natAdd 1 j)).val
          rw [Fin.append_right]⟩))
  exact (eA.trans hmid (fun c hc => (ext0_definable S a c hc).mono Set.subset_union_left)).trans eA'.symm
    (fun c hc => (ext0_definable S a' c hc).mono Set.subset_union_right)

variable (S) in
/-- **Proposition 4.10, bounded support**: `f̂(b) = 0` when `|b_{i₀}| |r| > 1`, for `f` with a representative
constant in `x` at radius `v(r)`. -/
theorem fourierAt_eq_zero {r : VF M} {b : Fin n → VF M} (hb : ∀ i, (b i).val ∈ (S.C.base : Set M))
    (F : IRep S n) (hconst : XConst r F.1) (i₀ : Fin n) (hbr : 1 < Valued.v (b i₀) * Valued.v r) :
    fourierAt S b hb (Submodule.Quotient.mk F) = 0 := by
  rw [fourierAt_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (leb_twist_ooInv hb F.1 hconst i₀ hbr)

end BoundedSupport

end FourierSection4.Bdd
