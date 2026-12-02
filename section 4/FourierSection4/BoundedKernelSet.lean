import FourierSection4.BoundedPull

/-!
# Section 4 over `KRC^⋄`: the character `exp(χ_b(x))` as a function of `(x, b)`

For `e₁, e₂ ∈ VF(S)ˣ`, the set
`K(e₁, e₂) = {(y, x, b) ∈ VF × VFⁿ × VFⁿ : y - Σ xᵢ bᵢ ∈ 𝔐, |xᵢ| < |e₁|, |bᵢ| < |e₂|}` (`KSet`)
is definable over `S`, bounded and invariant at a radius `v(c)`, `c ∈ VF(S)`, so it is a plain object of
`μ_Γ VF^⋄` (`kernelObj`). Its indicator `E(y, x, b) = 𝟙_𝔐(y - Σ xᵢ bᵢ) 𝟙_{𝔬(0,v(e₁))ⁿ}(x) 𝟙_{𝔬(0,v(e₂))ⁿ}(b)`
(`kernelFun`) represents `exp(χ_b(x))` on the box, as a function of `(x, b)`. The product `Σ xᵢ bᵢ` is
not a linear map, so this kernel is built directly as an object.

* `kernelSet_definable`: definability (codes of the polynomial `y - Σ xᵢ bᵢ`, comparison of `rv` codes).
* `kernelSet_proper`: proper invariance (bounded, and invariant at radius `v(m₁ m₂)`).
* `kernelFun_value_mem`, `kernelFun_value_not_mem`: its values.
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

section KernelSet

variable {n : ℕ}

/-- The index of `y` in `(y, x, b)`. -/
abbrev yI (n : ℕ) : Fin (1 + (n + n)) := Fin.castAdd (n + n) 0
/-- The index of `xᵢ` in `(y, x, b)`. -/
abbrev xK (i : Fin n) : Fin (1 + (n + n)) := Fin.natAdd 1 (Fin.castAdd n i)
/-- The index of `bᵢ` in `(y, x, b)`. -/
abbrev bK (i : Fin n) : Fin (1 + (n + n)) := Fin.natAdd 1 (Fin.natAdd n i)

/-- **The kernel set** `{(y, x, b) : y - Σ xᵢ bᵢ ∈ 𝔐, |xᵢ| < |e₁|, |bᵢ| < |e₂|}`. -/
def KSet (e₁ e₂ : VF M) : Set (Fin (1 + (n + n)) → VF M) :=
  {p | Valued.v (p (yI n) - ∑ i, p (xK i) * p (bK i)) < 1 ∧ (∀ i, Valued.v (p (xK i)) < Valued.v e₁) ∧
    ∀ i, Valued.v (p (bK i)) < Valued.v e₂}

/-! ### Codes of the polynomial -/

/-- The code of `Σ_{i ∈ l} xᵢ bᵢ`. -/
def dotL (z : Fin (1 + (n + n)) → M) : List (Fin n) → M
  | [] => (0 : VF M).val
  | i :: l => iVFAdd (iVFMul (z (xK i)) (z (bK i))) (dotL z l)

theorem dotL_definable {S : Set M} (h0 : (0 : VF M).val ∈ S) :
    ∀ l : List (Fin n), S.DefinableFun LRV (fun z : Fin (1 + (n + n)) → M => dotL z l)
  | [] => LRV.definableFun_const _ h0
  | i :: l => scalarAddCode_definable (scalarMulCode_definable (Set.DefinableFun.proj LRV)
      (Set.DefinableFun.proj LRV)) (dotL_definable h0 l)

theorem dotL_vf (p : Fin (1 + (n + n)) → VF M) :
    ∀ l : List (Fin n), dotL (vfValues p) l = ((l.map fun i => p (xK i) * p (bK i)).sum).val
  | [] => rfl
  | i :: l => by
    show iVFAdd (iVFMul (p (xK i)).val (p (bK i)).val) (dotL (vfValues p) l) = _
    rw [dotL_vf p l, List.map_cons, List.sum_cons]
    rfl

/-- The code of `y - Σ xᵢ bᵢ`. -/
def polyCode (z : Fin (1 + (n + n)) → M) : M := iVFAdd (z (yI n)) (iVFNeg (dotL z (List.finRange n)))

theorem polyCode_definable {S : Set M} (h0 : (0 : VF M).val ∈ S) :
    S.DefinableFun LRV (fun z : Fin (1 + (n + n)) → M => polyCode z) :=
  scalarAddCode_definable (Set.DefinableFun.proj LRV) (scalarNegCode_definable (dotL_definable h0 _))

theorem polyCode_vf (p : Fin (1 + (n + n)) → VF M) :
    polyCode (vfValues p) = (p (yI n) - ∑ i, p (xK i) * p (bK i)).val := by
  show iVFAdd (p (yI n)).val (iVFNeg (dotL (vfValues p) (List.finRange n))) = _
  rw [dotL_vf, ← Fin.sum_univ_def, sub_eq_add_neg]
  rfl

/-- `|a| < |e|` is `¬ (rv(a) ≤ rv(e))` on codes. -/
theorem v_lt_iff_not_iLe (a e : VF M) : Valued.v a < Valued.v e ↔ ¬ iLe (iRv a.val) (iRv e.val) := by
  have h : iLe (iRv a.val) (iRv e.val) ↔ vfValue a ≤ vfValue e := (Values.vrv_le_iff (rv M a) (rv M e)).symm
  rw [h, vle_iff, not_le]

/-- The raw kernel set. -/
def KRaw (e₁ e₂ : VF M) : Set (Fin (1 + (n + n)) → M) :=
  {z | (∀ k, iVF (z k)) ∧ ¬ iLe (iRv (polyCode z)) (iRv (1 : VF M).val) ∧
    (∀ i, ¬ iLe (iRv (z (xK i))) (iRv e₁.val)) ∧ ∀ i, ¬ iLe (iRv (z (bK i))) (iRv e₂.val)}

theorem vfValues_KSet (e₁ e₂ : VF M) : vfValues '' (KSet (n := n) e₁ e₂) = KRaw e₁ e₂ := by
  ext z
  constructor
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨fun k => (p k).property, ?_, fun i => ?_, fun i => ?_⟩
    · rw [polyCode_vf]; exact (v_lt_iff_not_iLe _ _).mp (by rw [map_one]; exact h1)
    · exact (v_lt_iff_not_iLe _ _).mp (h2 i)
    · exact (v_lt_iff_not_iLe _ _).mp (h3 i)
  · rintro ⟨hvf, h1, h2, h3⟩
    let p : Fin (1 + (n + n)) → VF M := fun k => ⟨z k, hvf k⟩
    have hpz : vfValues p = z := rfl
    refine ⟨p, ⟨?_, fun i => ?_, fun i => ?_⟩, hpz⟩
    · rw [← hpz, polyCode_vf] at h1
      have := (v_lt_iff_not_iLe _ _).mpr h1
      rwa [map_one] at this
    · exact (v_lt_iff_not_iLe _ _).mpr (h2 i)
    · exact (v_lt_iff_not_iLe _ _).mpr (h3 i)

theorem kernelSet_definable {S : Set M} (h0 : (0 : VF M).val ∈ S) (h1 : (1 : VF M).val ∈ S)
    {e₁ e₂ : VF M} (he₁ : e₁.val ∈ S) (he₂ : e₂.val ∈ S) :
    S.Definable LRV (vfValues '' (KSet (n := n) e₁ e₂)) := by
  rw [vfValues_KSet]
  have hU := SpecialTransformations.Section8.vfRawUniverse_definable S (1 + (n + n))
  have hP := (rvCode_compare_definable (rv_scalarCode_definable (polyCode_definable (n := n) h0))
    (rv_scalarCode_definable (LRV.definableFun_const _ h1))).compl
  have hX := Set.definable_iInter_of_finite (L := LRV) (A := S) (f := fun i : Fin n =>
      {z : Fin (1 + (n + n)) → M | iLe (iRv (z (xK i))) (iRv e₁.val)}ᶜ)
    (fun i => (rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV))
      (rv_scalarCode_definable (LRV.definableFun_const _ he₁))).compl)
  have hB := Set.definable_iInter_of_finite (L := LRV) (A := S) (f := fun i : Fin n =>
      {z : Fin (1 + (n + n)) → M | iLe (iRv (z (bK i))) (iRv e₂.val)}ᶜ)
    (fun i => (rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV))
      (rv_scalarCode_definable (LRV.definableFun_const _ he₂))).compl)
  convert hU.inter (hP.inter (hX.inter hB)) using 1
  ext z
  simp only [KRaw, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter]
  rfl

/-! ### Boundedness and invariance -/

theorem v_sum_lt {ι : Type*} (s : Finset ι) (f : ι → VF M) {g : G} (hg : g ≠ 0) (h : ∀ i ∈ s, Valued.v (f i) < g) :
    Valued.v (∑ i ∈ s, f i) < g :=
  Valuation.map_sum_lt _ hg h

theorem v_sum_le {ι : Type*} (s : Finset ι) (f : ι → VF M) {g : G} (h : ∀ i ∈ s, Valued.v (f i) ≤ g) :
    Valued.v (∑ i ∈ s, f i) ≤ g :=
  Valuation.map_sum_le _ h

theorem gamma_le_vfValue_of_v_le {c a : VF M} (hc : c ≠ 0) (h : Valued.v a ≤ Valued.v c) :
    (finiteValue c hc).val ≤ vfValue a := by
  rw [finiteValue_val, vle_iff]; exact h

/-- **The kernel set is bounded.** -/
theorem kernelSet_bounded {e₁ e₂ : VF M} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) :
    VFBounded {q : Mixed M (1 + (n + n)) 0 | q.1 ∈ KSet e₁ e₂} := by
  have h12 : e₁ * e₂ ≠ 0 := mul_ne_zero he₁ he₂
  refine ⟨min (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue e₁ he₁))
    (min (finiteValue e₂ he₂) (finiteValue (e₁ * e₂) h12)), fun q hq k => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hq
  set p := q.1
  have hm1 : (min (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue e₁ he₁))
      (min (finiteValue e₂ he₂) (finiteValue (e₁ * e₂) h12))).val ≤ (finiteValue (1 : VF M) one_ne_zero).val :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : (min (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue e₁ he₁))
      (min (finiteValue e₂ he₂) (finiteValue (e₁ * e₂) h12))).val ≤ (finiteValue e₁ he₁).val :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : (min (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue e₁ he₁))
      (min (finiteValue e₂ he₂) (finiteValue (e₁ * e₂) h12))).val ≤ (finiteValue e₂ he₂).val :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : (min (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue e₁ he₁))
      (min (finiteValue e₂ he₂) (finiteValue (e₁ * e₂) h12))).val ≤ (finiteValue (e₁ * e₂) h12).val :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · -- the coordinate `y`
    rw [Subsingleton.elim j 0]
    have hsum : Valued.v (∑ i, p (xK i) * p (bK i)) ≤ Valued.v (e₁ * e₂) := by
      refine v_sum_le _ _ (fun i _ => ?_)
      rw [map_mul, map_mul]
      exact mul_le_mul' (h2 i).le (h3 i).le
    have hy : Valued.v (p (yI n)) ≤ max 1 (Valued.v (e₁ * e₂)) := by
      have e : p (yI n) = (p (yI n) - ∑ i, p (xK i) * p (bK i)) + ∑ i, p (xK i) * p (bK i) := by ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans (max_le_max h1.le hsum)
    rcases le_max_iff.mp hy with hy | hy
    · exact hm1.trans (gamma_le_vfValue_of_v_le one_ne_zero (by rw [map_one]; exact hy))
    · exact hm4.trans (gamma_le_vfValue_of_v_le h12 hy)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact hm2.trans (gamma_le_vfValue_of_v_le he₁ (h2 i).le)
    · exact hm3.trans (gamma_le_vfValue_of_v_le he₂ (h3 i).le)

/-- `e` if `|e| ≤ 1`, `e⁻¹` otherwise: `|m(e)| = min (|e|, |e|⁻¹)`. -/
def minAbs (e : VF M) : VF M := if Valued.v e ≤ 1 then e else e⁻¹

theorem minAbs_ne_zero {e : VF M} (he : e ≠ 0) : minAbs e ≠ 0 := by
  unfold minAbs; split_ifs <;> simp [he]

theorem minAbs_le_one {e : VF M} (he : e ≠ 0) : Valued.v (minAbs e) ≤ 1 := by
  unfold minAbs
  split_ifs with h
  · exact h
  · rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge h))

theorem minAbs_le {e : VF M} (he : e ≠ 0) : Valued.v (minAbs e) ≤ Valued.v e := by
  unfold minAbs
  split_ifs with h
  · exact le_rfl
  · rw [map_inv₀]
    have h1 : 1 < Valued.v e := lt_of_not_ge h
    exact (inv_le_one_of_one_le₀ h1.le).trans h1.le

theorem minAbs_mul_le {e : VF M} (he : e ≠ 0) : Valued.v (minAbs e) * Valued.v e ≤ 1 := by
  unfold minAbs
  split_ifs with h
  · exact mul_le_one' h h
  · rw [map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr he)]

theorem base_inv {S : Setting M} {e : VF M} (he : e.val ∈ (S.C.base : Set M)) : (e⁻¹).val ∈ (S.C.base : Set M) :=
  S.inv_mem_base he

theorem minAbs_mem {S : Setting M} {e : VF M} (he : e.val ∈ (S.C.base : Set M)) :
    (minAbs e).val ∈ (S.C.base : Set M) := by
  unfold minAbs; split_ifs
  · exact he
  · exact base_inv he

/-- **Invariance of the kernel set** at radius `|m(e₁) m(e₂)|`. -/
theorem kernelSet_invariant {e₁ e₂ : VF M} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) :
    AlphaInvariant (fun _ => finiteValue (minAbs e₁ * minAbs e₂) (mul_ne_zero (minAbs_ne_zero he₁)
      (minAbs_ne_zero he₂))) (KSet (n := n) e₁ e₂) := by
  set c := minAbs e₁ * minAbs e₂ with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (minAbs_ne_zero he₁) (minAbs_ne_zero he₂)
  have hc1 : Valued.v c ≤ Valued.v e₁ := by
    rw [hcdef, map_mul]
    exact (mul_le_of_le_one_right' (minAbs_le_one he₂)).trans (minAbs_le he₁)
  have hc2 : Valued.v c ≤ Valued.v e₂ := by
    rw [hcdef, map_mul]
    exact (mul_le_of_le_one_left' (minAbs_le_one he₁)).trans (minAbs_le he₂)
  have hc3 : Valued.v c * Valued.v e₁ ≤ 1 := by
    rw [hcdef, map_mul, mul_right_comm]
    exact mul_le_one' (minAbs_mul_le he₁) (minAbs_le_one he₂)
  have hc4 : Valued.v c * Valued.v e₂ ≤ 1 := by
    rw [hcdef, map_mul, mul_assoc]
    exact mul_le_one' (minAbs_le_one he₁) (minAbs_mul_le he₂)
  have hc5 : Valued.v c ≤ 1 := by
    rw [hcdef, map_mul]; exact mul_le_one' (minAbs_le_one he₁) (minAbs_le_one he₂)
  have key : ∀ p p' : Fin (1 + (n + n)) → VF M, (∀ k, Valued.v (p k - p' k) < Valued.v c) →
      p ∈ KSet e₁ e₂ → p' ∈ KSet e₁ e₂ := by
    intro p p' hpp ⟨h1, h2, h3⟩
    have hx : ∀ i, Valued.v (p' (xK i)) < Valued.v e₁ := fun i => by
      have e : p' (xK i) = p (xK i) - (p (xK i) - p' (xK i)) := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h2 i) (lt_of_lt_of_le (hpp _) hc1))
    have hb : ∀ i, Valued.v (p' (bK i)) < Valued.v e₂ := fun i => by
      have e : p' (bK i) = p (bK i) - (p (bK i) - p' (bK i)) := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h3 i) (lt_of_lt_of_le (hpp _) hc2))
    refine ⟨?_, hx, hb⟩
    have hdiff : Valued.v ((p (yI n) - ∑ i, p (xK i) * p (bK i)) - (p' (yI n) - ∑ i, p' (xK i) * p' (bK i))) < 1 := by
      have e : (p (yI n) - ∑ i, p (xK i) * p (bK i)) - (p' (yI n) - ∑ i, p' (xK i) * p' (bK i)) =
          (p (yI n) - p' (yI n)) - ∑ i, (p (xK i) * (p (bK i) - p' (bK i)) + (p (xK i) - p' (xK i)) * p' (bK i)) := by
        rw [Finset.sum_add_distrib]
        simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
        ring
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_lt_of_le (hpp _) hc5) ?_)
      refine v_sum_lt _ _ one_ne_zero (fun i _ => ?_)
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc Valued.v (p (xK i)) * Valued.v (p (bK i) - p' (bK i))
            < Valued.v e₁ * Valued.v c := by
              rcases eq_or_ne (Valued.v (p (xK i))) 0 with h0 | h0
              · rw [h0, zero_mul]
                exact mul_pos (v_pos he₁) (v_pos hc0)
              · exact mul_lt_mul'' (h2 i) (hpp _) zero_le' zero_le'
          _ ≤ 1 := by rw [mul_comm]; exact hc3
      · rw [map_mul]
        calc Valued.v (p (xK i) - p' (xK i)) * Valued.v (p' (bK i))
            < Valued.v c * Valued.v e₂ := by
              rcases eq_or_ne (Valued.v (p' (bK i))) 0 with h0 | h0
              · rw [h0, mul_zero]
                exact mul_pos (v_pos hc0) (v_pos he₂)
              · exact mul_lt_mul'' (hpp _) (hb i) zero_le' zero_le'
          _ ≤ 1 := hc4
    have e : p' (yI n) - ∑ i, p' (xK i) * p' (bK i) = (p (yI n) - ∑ i, p (xK i) * p (bK i)) -
        ((p (yI n) - ∑ i, p (xK i) * p (bK i)) - (p' (yI n) - ∑ i, p' (xK i) * p' (bK i))) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hdiff)
  have hcong : ∀ p p' : Fin (1 + (n + n)) → VF M,
      Congruent (fun _ => finiteValue c hc0) p p' → ∀ k, Valued.v (p k - p' k) < Valued.v c := by
    intro p p' h k
    have := h k
    rw [finiteValue_val, vlt_iff] at this
    exact this
  intro p p' hpp
  refine ⟨key p p' (hcong p p' hpp), key p' p (fun k => ?_)⟩
  rw [show p' k - p k = -(p k - p' k) by ring, Valuation.map_neg]
  exact hcong p p' hpp k

variable (S : Setting M)

/-- The kernel set as a definable set of `μ_Γ VF^⋄` coordinates. -/
def kernelDefSet (e₁ e₂ : VF M) (he₁ : e₁.val ∈ (S.C.base : Set M)) (he₂ : e₂.val ∈ (S.C.base : Set M)) :
    DefSet (rawMixedSpace (M := M) (1 + (n + n)) 0) (S.C.base : Set M) :=
  ⟨{q | q.1 ∈ KSet e₁ e₂}, Bounded.mixed_vf_definable (kernelSet_definable S.zero_mem_base S.one_mem_base he₁ he₂)⟩

theorem kernelSet_proper {e₁ e₂ : VF M} (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0) (he₁ : e₁.val ∈ (S.C.base : Set M))
    (he₂ : e₂.val ∈ (S.C.base : Set M)) :
    ProperInvariant (S.C.base : Set M) (kernelDefSet (n := n) S e₁ e₂ he₁ he₂).carrier := by
  have hnamed := S.finiteValue_named_of_mem _ (mul_ne_zero (minAbs_ne_zero he₁0) (minAbs_ne_zero he₂0))
    (base_closed (Bounded.vf_mul_mem_closure (mem_closure_of_mem (minAbs_mem he₁)) (mem_closure_of_mem (minAbs_mem he₂))))
  exact ⟨(kernelDefSet S e₁ e₂ he₁ he₂).definable, kernelSet_bounded he₁0 he₂0, ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨_, fun _ => hnamed.mono Set.subset_union_left, kernelSet_invariant he₁0 he₂0⟩⟩

/-- **The kernel object** `(K(e₁, e₂), 0)`. -/
def kernelObj {e₁ e₂ : VF M} (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0) (he₁ : e₁.val ∈ (S.C.base : Set M))
    (he₂ : e₂.val ∈ (S.C.base : Set M)) : VFObject (M := M) (S.C.base : Set M) (1 + (n + n)) :=
  plainObj S.hc (kernelDefSet S e₁ e₂ he₁ he₂) (kernelSet_proper S he₁0 he₂0 he₁ he₂)

/-- **The kernel** `E(y, x, b) = 𝟙_𝔐(y - Σ xᵢ bᵢ) 𝟙_{|x| < |e₁|} 𝟙_{|b| < |e₂|}`. -/
def kernelFun {e₁ e₂ : VF M} (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0) (he₁ : e₁.val ∈ (S.C.base : Set M))
    (he₂ : e₂.val ∈ (S.C.base : Set M)) : S.Fun (1 + (n + n)) :=
  indFun S (kernelObj S he₁0 he₂0 he₁ he₂)

variable {S}

theorem memObj_kernelObj {e₁ e₂ : VF M} (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0) (he₁ : e₁.val ∈ (S.C.base : Set M))
    (he₂ : e₂.val ∈ (S.C.base : Set M)) (p : Fin (1 + (n + n)) → VF M) :
    MemObj (kernelObj S he₁0 he₂0 he₁ he₂) p ↔ p ∈ KSet e₁ e₂ :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

theorem kernelFun_value_mem {e₁ e₂ : VF M} (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0) (he₁ : e₁.val ∈ (S.C.base : Set M))
    (he₂ : e₂.val ∈ (S.C.base : Set M)) (p : Fin (1 + (n + n)) → VF M) (hp : p ∈ KSet e₁ e₂) :
    Setting.Fun.value S (kernelFun S he₁0 he₂0 he₁ he₂) p = 1 :=
  indFun_value_mem _ (plainObj_isPlain S.hc _ _) p ((memObj_kernelObj he₁0 he₂0 he₁ he₂ p).mpr hp)

theorem kernelFun_value_not_mem {e₁ e₂ : VF M} (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0) (he₁ : e₁.val ∈ (S.C.base : Set M))
    (he₂ : e₂.val ∈ (S.C.base : Set M)) (p : Fin (1 + (n + n)) → VF M) (hp : p ∉ KSet e₁ e₂) :
    Setting.Fun.value S (kernelFun S he₁0 he₂0 he₁ he₂) p = 0 :=
  indFun_value_not_mem _ p (fun h => hp ((memObj_kernelObj he₁0 he₂0 he₁ he₂ p).mp h))

end KernelSet

end FourierSection4.Bdd
