import FourierSection5.BoundedBallOps

/-!
# Section 5 over `KRC^⋄`: the parametrized ball around a point of a box

`QSet c₁ c₂ e = {(d, c, x, y) : d ∈ 𝔐, |c₂| ≤ |c| ≤ |c₁|, |xᵢ| ≤ |e|, |yᵢ - xᵢ| < |c|}` is definable over the base,
bounded and invariant at radius `|m(min(c₂, e))|`, so it is a plain object. Its indicator `qIFn` in
`ifn(VF^{(1+n)+n})` is `(c, x, y) ↦ 𝟙[|c₂| ≤ |c| ≤ |c₁|] 𝟙[|x| ≤ |e|] 𝟙[|y - x| < |c|]`
(`valueKCC_qIFn_mem/_not_mem`). Integrated against `g(y)`, it gives the local uniformity of the regular
distribution `𝔡_g`.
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
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section QBall

variable {n : ℕ}

abbrev dQ (n : ℕ) : Fin (1 + ((1 + n) + n)) := Fin.castAdd ((1 + n) + n) 0
abbrev cQ (n : ℕ) : Fin (1 + ((1 + n) + n)) := Fin.natAdd 1 (Fin.castAdd n (Fin.castAdd n 0))
abbrev xQ (i : Fin n) : Fin (1 + ((1 + n) + n)) := Fin.natAdd 1 (Fin.castAdd n (Fin.natAdd 1 i))
abbrev yQ (i : Fin n) : Fin (1 + ((1 + n) + n)) := Fin.natAdd 1 (Fin.natAdd (1 + n) i)

/-- **The parametrized ball around a point of a box**:
`{(d, c, x, y) : d ∈ 𝔐, |c₂| ≤ |c| ≤ |c₁|, |xᵢ| ≤ |e|, |yᵢ - xᵢ| < |c|}`. -/
def QSet (c₁ c₂ e : VF M) : Set (Fin (1 + ((1 + n) + n)) → VF M) :=
  {p | Valued.v (p (dQ n)) < 1 ∧ Valued.v c₂ ≤ Valued.v (p (cQ n)) ∧ Valued.v (p (cQ n)) ≤ Valued.v c₁ ∧
    (∀ i, Valued.v (p (xQ i)) ≤ Valued.v e) ∧ ∀ i, Valued.v (p (yQ i) - p (xQ i)) < Valued.v (p (cQ n))}

def QRaw (c₁ c₂ e : VF M) : Set (Fin (1 + ((1 + n) + n)) → M) :=
  {z | (∀ k, iVF (z k)) ∧ ¬ iLe (iRv (z (dQ n))) (iRv (1 : VF M).val) ∧ iLe (iRv (z (cQ n))) (iRv c₂.val) ∧
    iLe (iRv c₁.val) (iRv (z (cQ n))) ∧ (∀ i, iLe (iRv e.val) (iRv (z (xQ i)))) ∧
    ∀ i, ¬ iLe (iRv (iVFAdd (z (yQ i)) (iVFNeg (z (xQ i))))) (iRv (z (cQ n)))}

theorem vfValues_QSet (c₁ c₂ e : VF M) : vfValues '' (QSet (n := n) c₁ c₂ e) = QRaw c₁ c₂ e := by
  ext z
  constructor
  · rintro ⟨p, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    refine ⟨fun k => (p k).property, ?_, ?_, ?_, fun i => ?_, fun i => ?_⟩
    · exact (v_lt_iff_not_iLe _ _).mp (by rw [map_one]; exact h1)
    · exact (v_le_iff_iLe _ _).mp h2
    · exact (v_le_iff_iLe _ _).mp h3
    · exact (v_le_iff_iLe _ _).mp (h4 i)
    · exact (v_lt_iff_not_iLe _ _).mp (h5 i)
  · rintro ⟨hvf, h1, h2, h3, h4, h5⟩
    let p : Fin (1 + ((1 + n) + n)) → VF M := fun k => ⟨z k, hvf k⟩
    have hpz : vfValues p = z := rfl
    refine ⟨p, ⟨?_, (v_le_iff_iLe _ _).mpr h2, (v_le_iff_iLe _ _).mpr h3, fun i => (v_le_iff_iLe _ _).mpr (h4 i),
      fun i => (v_lt_iff_not_iLe _ _).mpr (h5 i)⟩, hpz⟩
    have := (v_lt_iff_not_iLe (p (dQ n)) 1).mpr h1
    rwa [map_one] at this

omit [M ⊨ Axioms.ACVF] in
theorem subFun_definable {ι : Type} (S : Set M) (a b : ι) :
    S.DefinableFun LRV (fun z : ι → M => iVFAdd (z a) (iVFNeg (z b))) := by
  refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfAdd)).comp
    (show S.DefinableMap LRV (fun z : ι → M => ![z a, iVFNeg (z b)]) from ?_)
  intro i
  fin_cases i
  · exact Set.DefinableFun.proj LRV
  · exact (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfNeg)).comp
      (show S.DefinableMap LRV (fun z : ι → M => ![z b]) from by
        intro i
        fin_cases i
        exact Set.DefinableFun.proj LRV)

theorem qSet_definable {S : Set M} (h1 : (1 : VF M).val ∈ S) {c₁ c₂ e : VF M} (hc₁ : c₁.val ∈ S) (hc₂ : c₂.val ∈ S)
    (heS : e.val ∈ S) : S.Definable LRV (vfValues '' (QSet (n := n) c₁ c₂ e)) := by
  rw [vfValues_QSet]
  have hU := SpecialTransformations.Section8.vfRawUniverse_definable S (1 + ((1 + n) + n))
  have hD := (rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV (A := S) (i := dQ n)))
    (rv_scalarCode_definable (LRV.definableFun_const _ h1))).compl
  have hC2 := rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV (A := S) (i := cQ n)))
    (rv_scalarCode_definable (LRV.definableFun_const (Fin (1 + ((1 + n) + n))) hc₂))
  have hC1 := rvCode_compare_definable (rv_scalarCode_definable (LRV.definableFun_const (Fin (1 + ((1 + n) + n))) hc₁))
    (rv_scalarCode_definable (Set.DefinableFun.proj LRV (A := S) (i := cQ n)))
  have hX := Set.definable_iInter_of_finite (L := LRV) (A := S) (f := fun i : Fin n =>
      {z : Fin (1 + ((1 + n) + n)) → M | iLe (iRv e.val) (iRv (z (xQ i)))})
    (fun i => rvCode_compare_definable (rv_scalarCode_definable (LRV.definableFun_const _ heS))
      (rv_scalarCode_definable (Set.DefinableFun.proj LRV)))
  have hY := Set.definable_iInter_of_finite (L := LRV) (A := S) (f := fun i : Fin n =>
      {z : Fin (1 + ((1 + n) + n)) → M | iLe (iRv (iVFAdd (z (yQ i)) (iVFNeg (z (xQ i))))) (iRv (z (cQ n)))}ᶜ)
    (fun i => (rvCode_compare_definable (rv_scalarCode_definable (subFun_definable S _ _))
      (rv_scalarCode_definable (Set.DefinableFun.proj LRV))).compl)
  convert hU.inter (hD.inter (hC2.inter (hC1.inter (hX.inter hY)))) using 1
  ext z
  simp only [QRaw, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter]
  rfl

/-- **The parametrized ball is bounded.** -/
theorem qSet_bounded {c₁ c₂ e : VF M} (hc₁ : c₁ ≠ 0) (he : e ≠ 0) :
    VFBounded {q : Mixed M (1 + ((1 + n) + n)) 0 | q.1 ∈ QSet c₁ c₂ e} := by
  refine ⟨min (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue c₁ hc₁)) (finiteValue e he), fun q hq k => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have hm1 : (min (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue c₁ hc₁)) (finiteValue e he)).val ≤
      (finiteValue (1 : VF M) one_ne_zero).val := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : (min (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue c₁ hc₁)) (finiteValue e he)).val ≤
      (finiteValue c₁ hc₁).val := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : (min (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue c₁ hc₁)) (finiteValue e he)).val ≤
      (finiteValue e he).val := min_le_right _ _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Subsingleton.elim j 0]
    exact hm1.trans (gamma_le_vfValue_of_v_le one_ne_zero (by rw [map_one]; exact h1.le))
  · refine Fin.addCases (fun j' => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun j'' => ?_) (fun i => ?_) j'
      · rw [Subsingleton.elim j'' 0]
        exact hm2.trans (gamma_le_vfValue_of_v_le hc₁ h3)
      · exact hm3.trans (gamma_le_vfValue_of_v_le he (h4 i))
    · have hy : q.1 (yQ i) = (q.1 (yQ i) - q.1 (xQ i)) + q.1 (xQ i) := by ring
      by_cases hce : Valued.v c₁ ≤ Valued.v e
      · refine hm3.trans (gamma_le_vfValue_of_v_le he ?_)
        rw [hy]
        exact Valuation.map_add_le _ (((h5 i).le.trans h3).trans hce) (h4 i)
      · push Not at hce
        refine hm2.trans (gamma_le_vfValue_of_v_le hc₁ ?_)
        rw [hy]
        exact Valuation.map_add_le _ ((h5 i).le.trans h3) ((h4 i).trans hce.le)

/-- The smaller of `c₂` and `e`. -/
def minPt (c₂ e : VF M) : VF M := if Valued.v c₂ ≤ Valued.v e then c₂ else e

theorem minPt_ne_zero {c₂ e : VF M} (hc₂ : c₂ ≠ 0) (he : e ≠ 0) : minPt c₂ e ≠ 0 := by
  unfold minPt; split_ifs <;> assumption

theorem minPt_le_left (c₂ e : VF M) : Valued.v (minPt c₂ e) ≤ Valued.v c₂ := by
  unfold minPt; split_ifs with h
  · exact le_rfl
  · push Not at h; exact h.le

theorem minPt_le_right (c₂ e : VF M) : Valued.v (minPt c₂ e) ≤ Valued.v e := by
  unfold minPt; split_ifs with h
  · exact h
  · exact le_rfl

theorem minPt_mem {S : Setting M} {c₂ e : VF M} (hc₂ : c₂.val ∈ (S.C.base : Set M)) (he : e.val ∈ (S.C.base : Set M)) :
    (minPt c₂ e).val ∈ (S.C.base : Set M) := by
  unfold minPt; split_ifs <;> assumption

/-- **Invariance of the parametrized ball** at radius `|m(min(c₂, e))|`. -/
theorem qSet_invariant {c₁ c₂ e : VF M} (hc₂ : c₂ ≠ 0) (he : e ≠ 0) :
    AlphaInvariant (fun _ => finiteValue (minAbs (minPt c₂ e)) (minAbs_ne_zero (minPt_ne_zero hc₂ he)))
      (QSet (n := n) c₁ c₂ e) := by
  set ρ := minAbs (minPt c₂ e) with hρ
  have hr0 := minPt_ne_zero hc₂ he
  have hρ1 : Valued.v ρ ≤ 1 := minAbs_le_one hr0
  have hρ2 : Valued.v ρ ≤ Valued.v c₂ := (minAbs_le hr0).trans (minPt_le_left c₂ e)
  have hρ3 : Valued.v ρ ≤ Valued.v e := (minAbs_le hr0).trans (minPt_le_right c₂ e)
  have key : ∀ p p' : Fin (1 + ((1 + n) + n)) → VF M, (∀ k, Valued.v (p k - p' k) < Valued.v ρ) →
      p ∈ QSet c₁ c₂ e → p' ∈ QSet c₁ c₂ e := by
    intro p p' hpp ⟨h1, h2, h3, h4, h5⟩
    have hc : Valued.v (p' (cQ n)) = Valued.v (p (cQ n)) := by
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap]
      exact lt_of_lt_of_le (hpp _) (hρ2.trans h2)
    refine ⟨?_, hc ▸ h2, hc ▸ h3, fun i => ?_, fun i => ?_⟩
    · have e1 : p' (dQ n) = p (dQ n) - (p (dQ n) - p' (dQ n)) := by ring
      rw [e1]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 (lt_of_lt_of_le (hpp _) hρ1))
    · have e1 : p' (xQ i) = p (xQ i) - (p (xQ i) - p' (xQ i)) := by ring
      rw [e1]
      exact (Valuation.map_sub _ _ _).trans (max_le (h4 i) ((hpp _).le.trans hρ3))
    · have e1 : p' (yQ i) - p' (xQ i) = (p (yQ i) - p (xQ i)) - ((p (yQ i) - p' (yQ i)) - (p (xQ i) - p' (xQ i))) := by
        ring
      rw [e1, hc]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h5 i) ?_)
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_lt_of_le (hpp _) (hρ2.trans h2))
        (lt_of_lt_of_le (hpp _) (hρ2.trans h2)))
  have hcong : ∀ p p' : Fin (1 + ((1 + n) + n)) → VF M,
      Congruent (fun _ => finiteValue ρ (minAbs_ne_zero hr0)) p p' → ∀ k, Valued.v (p k - p' k) < Valued.v ρ := by
    intro p p' h k
    have := h k
    rw [finiteValue_val, vlt_iff] at this
    exact this
  intro p p' hpp
  refine ⟨key p p' (hcong p p' hpp), key p' p (fun k => ?_)⟩
  rw [show p' k - p k = -(p k - p' k) by ring, Valuation.map_neg]
  exact hcong p p' hpp k

variable (S : Setting M)

def qDefSet (c₁ c₂ e : VF M) (hc₁ : c₁.val ∈ (S.C.base : Set M)) (hc₂ : c₂.val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) : DefSet (rawMixedSpace (M := M) (1 + ((1 + n) + n)) 0) (S.C.base : Set M) :=
  ⟨{q | q.1 ∈ QSet c₁ c₂ e}, Bounded.mixed_vf_definable (qSet_definable S.one_mem_base hc₁ hc₂ heS)⟩

theorem qSet_proper {c₁ c₂ e : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (he0 : e ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) (heS : e.val ∈ (S.C.base : Set M)) :
    ProperInvariant (S.C.base : Set M) (qDefSet (n := n) S c₁ c₂ e hc₁ hc₂ heS).carrier := by
  have hnamed := S.finiteValue_named_of_mem _ (minAbs_ne_zero (minPt_ne_zero hc₂0 he0)) (minAbs_mem (minPt_mem hc₂ heS))
  exact ⟨(qDefSet S c₁ c₂ e hc₁ hc₂ heS).definable, qSet_bounded hc₁0 he0, ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨_, fun _ => hnamed.mono Set.subset_union_left, qSet_invariant hc₂0 he0⟩⟩

def qObj {c₁ c₂ e : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (he0 : e ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) (heS : e.val ∈ (S.C.base : Set M)) :
    VFObject (M := M) (S.C.base : Set M) (1 + ((1 + n) + n)) :=
  plainObj S.hc (qDefSet S c₁ c₂ e hc₁ hc₂ heS) (qSet_proper S hc₁0 hc₂0 he0 hc₁ hc₂ heS)

def qFun {c₁ c₂ e : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (he0 : e ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) (heS : e.val ∈ (S.C.base : Set M)) : S.Fun (1 + ((1 + n) + n)) :=
  indFun S (qObj S hc₁0 hc₂0 he0 hc₁ hc₂ heS)

variable {S}

/-- The condition on a point `(c, x, y)` of `VF^{(1+n)+n}`. -/
def InQ (c₁ c₂ e : VF M) (q : Fin ((1 + n) + n) → VF M) : Prop :=
  Valued.v c₂ ≤ Valued.v (q (Fin.castAdd n (Fin.castAdd n 0))) ∧
    Valued.v (q (Fin.castAdd n (Fin.castAdd n 0))) ≤ Valued.v c₁ ∧
    (∀ i, Valued.v (q (Fin.castAdd n (Fin.natAdd 1 i))) ≤ Valued.v e) ∧
    ∀ i, Valued.v (q (Fin.natAdd (1 + n) i) - q (Fin.castAdd n (Fin.natAdd 1 i))) <
      Valued.v (q (Fin.castAdd n (Fin.castAdd n 0)))

theorem mem_QSet_append (c₁ c₂ e : VF M) (d : Fin 1 → VF M) (q : Fin ((1 + n) + n) → VF M) :
    Fin.append d q ∈ QSet c₁ c₂ e ↔ d 0 ∈ mmSet ∧ InQ c₁ c₂ e q := by
  simp only [QSet, InQ, Set.mem_setOf_eq, dQ, cQ, xQ, yQ, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨(mem_mmSet_iff_v _).mpr h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨(mem_mmSet_iff_v _).mp h1, h2, h3, h4, h5⟩

theorem qFun_value_mem {c₁ c₂ e : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (he0 : e ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) (heS : e.val ∈ (S.C.base : Set M)) (p : Fin (1 + ((1 + n) + n)) → VF M)
    (hp : p ∈ QSet c₁ c₂ e) : Setting.Fun.value S (qFun S hc₁0 hc₂0 he0 hc₁ hc₂ heS) p = 1 :=
  indFun_value_mem _ (plainObj_isPlain S.hc _ _) p ⟨Fin.elim0, hp⟩

theorem qFun_value_not_mem {c₁ c₂ e : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (he0 : e ≠ 0)
    (hc₁ : c₁.val ∈ (S.C.base : Set M)) (hc₂ : c₂.val ∈ (S.C.base : Set M)) (heS : e.val ∈ (S.C.base : Set M))
    (p : Fin (1 + ((1 + n) + n)) → VF M) (hp : p ∉ QSet c₁ c₂ e) :
    Setting.Fun.value S (qFun S hc₁0 hc₂0 he0 hc₁ hc₂ heS) p = 0 :=
  indFun_value_not_mem _ p (fun ⟨_, h⟩ => hp h)

theorem firstInv_qFun {c₁ c₂ e : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (he0 : e ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) (heS : e.val ∈ (S.C.base : Set M)) :
    FirstInv S mmSet (qFun (n := n) S hc₁0 hc₂0 he0 hc₁ hc₂ heS) := by
  intro d d' q hdd
  have hmm : d 0 ∈ mmSet ↔ d' 0 ∈ mmSet := by
    constructor
    · intro h
      have e1 : d' 0 = d 0 - (d 0 - d' 0) := by ring
      rw [e1]; exact sub_mem_mmSet h hdd
    · intro h
      have e1 : d 0 = d' 0 + (d 0 - d' 0) := by ring
      rw [e1]; exact add_mem_mmSet h hdd
  by_cases h : d 0 ∈ mmSet ∧ InQ c₁ c₂ e q
  · rw [qFun_value_mem _ _ _ _ _ _ _ ((mem_QSet_append c₁ c₂ e d q).mpr h),
      qFun_value_mem _ _ _ _ _ _ _ ((mem_QSet_append c₁ c₂ e d' q).mpr ⟨hmm.mp h.1, h.2⟩)]
    exact Agr.one
  · rw [qFun_value_not_mem _ _ _ _ _ _ _ (fun h' => h ((mem_QSet_append c₁ c₂ e d q).mp h')),
      qFun_value_not_mem _ _ _ _ _ _ _ (fun h' => h ⟨hmm.mpr ((mem_QSet_append c₁ c₂ e d' q).mp h').1,
        ((mem_QSet_append c₁ c₂ e d' q).mp h').2⟩)]
    exact Agr.zero

variable (S) in
/-- **The indicator of `{(c, x, y) : |c₂| ≤ |c| ≤ |c₁|, |x| ≤ |e|, |y - x| < |c|}`** in `ifn(VF^{(1+n)+n})`. -/
def qIFn {c₁ c₂ e : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (he0 : e ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) (heS : e.val ∈ (S.C.base : Set M)) : IFn S ((1 + n) + n) :=
  Submodule.Quotient.mk ⟨qFun S hc₁0 hc₂0 he0 hc₁ hc₂ heS, firstInv_qFun hc₁0 hc₂0 he0 hc₁ hc₂ heS⟩

theorem valueKCC_qIFn_mem {c₁ c₂ e : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (he0 : e ≠ 0)
    (hc₁ : c₁.val ∈ (S.C.base : Set M)) (hc₂ : c₂.val ∈ (S.C.base : Set M)) (heS : e.val ∈ (S.C.base : Set M))
    (q : Fin ((1 + n) + n) → VF M) (hq : InQ c₁ c₂ e q) :
    valueKCC (qIFn S hc₁0 hc₂0 he0 hc₁ hc₂ heS) q = 1 := by
  rw [qIFn, valueKCC_mk]
  have hsl : lastSlice S (qFun S hc₁0 hc₂0 he0 hc₁ hc₂ heS) q = mmFun (ext0 S q) :=
    lastSlice_eq_of_agr _ q _ (fun d => by
      by_cases hd : d 0 ∈ mmSet
      · rw [qFun_value_mem _ _ _ _ _ _ _ ((mem_QSet_append c₁ c₂ e d q).mpr ⟨hd, hq⟩), mmFun_value_mem _ hd]
        exact Agr.one
      · rw [qFun_value_not_mem _ _ _ _ _ _ _ (fun h => hd ((mem_QSet_append c₁ c₂ e d q).mp h).1),
          mmFun_value_not_mem _ hd]; exact Agr.zero)
  unfold kccAt
  convert map_one (Ideal.Quotient.mk (fnVOIdeal (ext0 S q))) using 2
  exact Subtype.ext hsl

theorem valueKCC_qIFn_not_mem {c₁ c₂ e : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (he0 : e ≠ 0)
    (hc₁ : c₁.val ∈ (S.C.base : Set M)) (hc₂ : c₂.val ∈ (S.C.base : Set M)) (heS : e.val ∈ (S.C.base : Set M))
    (q : Fin ((1 + n) + n) → VF M) (hq : ¬ InQ c₁ c₂ e q) :
    valueKCC (qIFn S hc₁0 hc₂0 he0 hc₁ hc₂ heS) q = 0 := by
  rw [qIFn, valueKCC_mk]
  have hsl : lastSlice S (qFun S hc₁0 hc₂0 he0 hc₁ hc₂ heS) q = 0 :=
    lastSlice_zero_of_value (fun d => qFun_value_not_mem _ _ _ _ _ _ _
      (fun h => hq ((mem_QSet_append c₁ c₂ e d q).mp h).2))
  unfold kccAt
  convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 S q))) using 2
  exact Subtype.ext hsl

end QBall

end FourierSection5.Bdd
