import FourierSection5.BoundedDist

/-!
# Section 5 over `KRC^⋄`: the ball with a radius parameter

`PSet c₁ c₂ = {(d, c, w) : d ∈ 𝔐, |c₂| ≤ |c| ≤ |c₁|, |wᵢ| < |c|}` is definable over the base, bounded and invariant
at radius `|m(c₂)|`, so it is a plain object (as Section 4's kernel object). Its indicator `pIFn` in
`ifn(VF^{1+n})` is `(c, w) ↦ 𝟙[|c₂| ≤ |c| ≤ |c₁|] 𝟙[|w| < |c|]` (`valueKCC_pIFn_mem/_not_mem`): the ball
`𝔬(0, v(c))` with the radius a parameter, the `rv`-coding of `Γ` of the bounded setting.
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

section PBall

variable {n : ℕ}

abbrev dP (n : ℕ) : Fin (1 + (1 + n)) := Fin.castAdd (1 + n) 0
abbrev cP (n : ℕ) : Fin (1 + (1 + n)) := Fin.natAdd 1 (Fin.castAdd n 0)
abbrev wP (i : Fin n) : Fin (1 + (1 + n)) := Fin.natAdd 1 (Fin.natAdd 1 i)

/-- **The `Γ`-parametrized ball** `{(d, c, w) : d ∈ 𝔐, |c₂| ≤ |c| ≤ |c₁|, |wᵢ| < |c|}`. -/
def PSet (c₁ c₂ : VF M) : Set (Fin (1 + (1 + n)) → VF M) :=
  {p | Valued.v (p (dP n)) < 1 ∧ Valued.v c₂ ≤ Valued.v (p (cP n)) ∧ Valued.v (p (cP n)) ≤ Valued.v c₁ ∧
    ∀ i, Valued.v (p (wP i)) < Valued.v (p (cP n))}

/-- `|a| ≤ |e|` is `rv(e) ≤ rv(a)` on codes. -/
theorem v_le_iff_iLe (a e : VF M) : Valued.v a ≤ Valued.v e ↔ iLe (iRv e.val) (iRv a.val) := by
  rw [← not_lt, v_lt_iff_not_iLe, not_not]

def PRaw (c₁ c₂ : VF M) : Set (Fin (1 + (1 + n)) → M) :=
  {z | (∀ k, iVF (z k)) ∧ ¬ iLe (iRv (z (dP n))) (iRv (1 : VF M).val) ∧ iLe (iRv (z (cP n))) (iRv c₂.val) ∧
    iLe (iRv c₁.val) (iRv (z (cP n))) ∧ ∀ i, ¬ iLe (iRv (z (wP i))) (iRv (z (cP n)))}

theorem vfValues_PSet (c₁ c₂ : VF M) : vfValues '' (PSet (n := n) c₁ c₂) = PRaw c₁ c₂ := by
  ext z
  constructor
  · rintro ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨fun k => (p k).property, ?_, ?_, ?_, fun i => ?_⟩
    · exact (v_lt_iff_not_iLe _ _).mp (by rw [map_one]; exact h1)
    · exact (v_le_iff_iLe _ _).mp h2
    · exact (v_le_iff_iLe _ _).mp h3
    · exact (v_lt_iff_not_iLe _ _).mp (h4 i)
  · rintro ⟨hvf, h1, h2, h3, h4⟩
    let p : Fin (1 + (1 + n)) → VF M := fun k => ⟨z k, hvf k⟩
    have hpz : vfValues p = z := rfl
    refine ⟨p, ⟨?_, (v_le_iff_iLe _ _).mpr h2, (v_le_iff_iLe _ _).mpr h3, fun i => (v_lt_iff_not_iLe _ _).mpr (h4 i)⟩, hpz⟩
    have := (v_lt_iff_not_iLe (p (dP n)) 1).mpr h1
    rwa [map_one] at this

theorem pSet_definable {S : Set M} (h1 : (1 : VF M).val ∈ S) {c₁ c₂ : VF M} (hc₁ : c₁.val ∈ S) (hc₂ : c₂.val ∈ S) :
    S.Definable LRV (vfValues '' (PSet (n := n) c₁ c₂)) := by
  rw [vfValues_PSet]
  have hU := SpecialTransformations.Section8.vfRawUniverse_definable S (1 + (1 + n))
  have hD := (rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV (A := S) (i := dP n)))
    (rv_scalarCode_definable (LRV.definableFun_const _ h1))).compl
  have hC2 := rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV (A := S) (i := cP n)))
    (rv_scalarCode_definable (LRV.definableFun_const (Fin (1 + (1 + n))) hc₂))
  have hC1 := rvCode_compare_definable (rv_scalarCode_definable (LRV.definableFun_const (Fin (1 + (1 + n))) hc₁))
    (rv_scalarCode_definable (Set.DefinableFun.proj LRV (A := S) (i := cP n)))
  have hW := Set.definable_iInter_of_finite (L := LRV) (A := S) (f := fun i : Fin n =>
      {z : Fin (1 + (1 + n)) → M | iLe (iRv (z (wP i))) (iRv (z (cP n)))}ᶜ)
    (fun i => (rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV))
      (rv_scalarCode_definable (Set.DefinableFun.proj LRV))).compl)
  convert hU.inter (hD.inter (hC2.inter (hC1.inter hW))) using 1
  ext z
  simp only [PRaw, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter]
  rfl

/-- **The parametrized ball is bounded.** -/
theorem pSet_bounded {c₁ c₂ : VF M} (hc₁ : c₁ ≠ 0) :
    VFBounded {q : Mixed M (1 + (1 + n)) 0 | q.1 ∈ PSet c₁ c₂} := by
  refine ⟨min (finiteValue (1 : VF M) one_ne_zero) (finiteValue c₁ hc₁), fun q hq k => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hm1 : (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue c₁ hc₁)).val ≤
      (finiteValue (1 : VF M) one_ne_zero).val := min_le_left _ _
  have hm2 : (min (finiteValue (1 : VF M) one_ne_zero) (finiteValue c₁ hc₁)).val ≤ (finiteValue c₁ hc₁).val :=
    min_le_right _ _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Subsingleton.elim j 0]
    exact hm1.trans (gamma_le_vfValue_of_v_le one_ne_zero (by rw [map_one]; exact h1.le))
  · refine Fin.addCases (fun j' => ?_) (fun i => ?_) j
    · rw [Subsingleton.elim j' 0]
      exact hm2.trans (gamma_le_vfValue_of_v_le hc₁ h3)
    · exact hm2.trans (gamma_le_vfValue_of_v_le hc₁ ((h4 i).le.trans h3))

/-- **Invariance of the parametrized ball** at radius `|m(c₂)|`. -/
theorem pSet_invariant {c₁ c₂ : VF M} (hc₂ : c₂ ≠ 0) :
    AlphaInvariant (fun _ => finiteValue (minAbs c₂) (minAbs_ne_zero hc₂)) (PSet (n := n) c₁ c₂) := by
  set ρ := minAbs c₂ with hρ
  have hρ1 : Valued.v ρ ≤ 1 := minAbs_le_one hc₂
  have hρ2 : Valued.v ρ ≤ Valued.v c₂ := minAbs_le hc₂
  have key : ∀ p p' : Fin (1 + (1 + n)) → VF M, (∀ k, Valued.v (p k - p' k) < Valued.v ρ) →
      p ∈ PSet c₁ c₂ → p' ∈ PSet c₁ c₂ := by
    intro p p' hpp ⟨h1, h2, h3, h4⟩
    have hc : Valued.v (p' (cP n)) = Valued.v (p (cP n)) := by
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap]
      exact lt_of_lt_of_le (hpp _) (hρ2.trans h2)
    refine ⟨?_, hc ▸ h2, hc ▸ h3, fun i => ?_⟩
    · have e : p' (dP n) = p (dP n) - (p (dP n) - p' (dP n)) := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 (lt_of_lt_of_le (hpp _) hρ1))
    · have e : p' (wP i) = p (wP i) - (p (wP i) - p' (wP i)) := by ring
      rw [e, hc]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h4 i) (lt_of_lt_of_le (hpp _) (hρ2.trans h2)))
  have hcong : ∀ p p' : Fin (1 + (1 + n)) → VF M,
      Congruent (fun _ => finiteValue ρ (minAbs_ne_zero hc₂)) p p' → ∀ k, Valued.v (p k - p' k) < Valued.v ρ := by
    intro p p' h k
    have := h k
    rw [finiteValue_val, vlt_iff] at this
    exact this
  intro p p' hpp
  refine ⟨key p p' (hcong p p' hpp), key p' p (fun k => ?_)⟩
  rw [show p' k - p k = -(p k - p' k) by ring, Valuation.map_neg]
  exact hcong p p' hpp k

variable (S : Setting M)

/-- The parametrized ball as a definable set of coordinates. -/
def pDefSet (c₁ c₂ : VF M) (hc₁ : c₁.val ∈ (S.C.base : Set M)) (hc₂ : c₂.val ∈ (S.C.base : Set M)) :
    DefSet (rawMixedSpace (M := M) (1 + (1 + n)) 0) (S.C.base : Set M) :=
  ⟨{q | q.1 ∈ PSet c₁ c₂}, Bounded.mixed_vf_definable (pSet_definable S.one_mem_base hc₁ hc₂)⟩

theorem pSet_proper {c₁ c₂ : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) :
    ProperInvariant (S.C.base : Set M) (pDefSet (n := n) S c₁ c₂ hc₁ hc₂).carrier := by
  have hnamed := S.finiteValue_named_of_mem _ (minAbs_ne_zero hc₂0) (minAbs_mem hc₂)
  exact ⟨(pDefSet S c₁ c₂ hc₁ hc₂).definable, pSet_bounded hc₁0, ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨_, fun _ => hnamed.mono Set.subset_union_left, pSet_invariant hc₂0⟩⟩

/-- The object of the parametrized ball. -/
def pObj {c₁ c₂ : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) : VFObject (M := M) (S.C.base : Set M) (1 + (1 + n)) :=
  plainObj S.hc (pDefSet S c₁ c₂ hc₁ hc₂) (pSet_proper S hc₁0 hc₂0 hc₁ hc₂)

/-- **`B(d, c, w) = 𝟙_𝔐(d) 𝟙[|c₂| ≤ |c| ≤ |c₁|] 𝟙[|w| < |c|]`.** -/
def pFun {c₁ c₂ : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) : S.Fun (1 + (1 + n)) :=
  indFun S (pObj S hc₁0 hc₂0 hc₁ hc₂)

variable {S}

theorem pFun_value_mem {c₁ c₂ : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) (p : Fin (1 + (1 + n)) → VF M) (hp : p ∈ PSet c₁ c₂) :
    Setting.Fun.value S (pFun S hc₁0 hc₂0 hc₁ hc₂) p = 1 :=
  indFun_value_mem _ (plainObj_isPlain S.hc _ _) p ⟨Fin.elim0, hp⟩

theorem pFun_value_not_mem {c₁ c₂ : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) (p : Fin (1 + (1 + n)) → VF M) (hp : p ∉ PSet c₁ c₂) :
    Setting.Fun.value S (pFun S hc₁0 hc₂0 hc₁ hc₂) p = 0 :=
  indFun_value_not_mem _ p (fun ⟨_, h⟩ => hp h)

/-- The parametrized ball condition on a point `(c, w)` of `VF^{1+n}`. -/
def InPBall (c₁ c₂ : VF M) (q : Fin (1 + n) → VF M) : Prop :=
  Valued.v c₂ ≤ Valued.v (q (Fin.castAdd n 0)) ∧ Valued.v (q (Fin.castAdd n 0)) ≤ Valued.v c₁ ∧
    ∀ i, Valued.v (q (Fin.natAdd 1 i)) < Valued.v (q (Fin.castAdd n 0))

theorem mem_PSet_append (c₁ c₂ : VF M) (d : Fin 1 → VF M) (q : Fin (1 + n) → VF M) :
    Fin.append d q ∈ PSet c₁ c₂ ↔ d 0 ∈ mmSet ∧ InPBall c₁ c₂ q := by
  simp only [PSet, InPBall, Set.mem_setOf_eq, dP, cP, wP, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(mem_mmSet_iff_v _).mpr h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(mem_mmSet_iff_v _).mp h1, h2, h3, h4⟩

theorem firstInv_pFun {c₁ c₂ : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) : FirstInv S mmSet (pFun (n := n) S hc₁0 hc₂0 hc₁ hc₂) := by
  intro d d' q hdd
  have hmm : d 0 ∈ mmSet ↔ d' 0 ∈ mmSet := by
    constructor
    · intro h
      have e : d' 0 = d 0 - (d 0 - d' 0) := by ring
      rw [e]; exact sub_mem_mmSet h hdd
    · intro h
      have e : d 0 = d' 0 + (d 0 - d' 0) := by ring
      rw [e]; exact add_mem_mmSet h hdd
  by_cases h : d 0 ∈ mmSet ∧ InPBall c₁ c₂ q
  · rw [pFun_value_mem _ _ _ _ _ ((mem_PSet_append c₁ c₂ d q).mpr h),
      pFun_value_mem _ _ _ _ _ ((mem_PSet_append c₁ c₂ d' q).mpr ⟨hmm.mp h.1, h.2⟩)]
    exact Agr.one
  · rw [pFun_value_not_mem _ _ _ _ _ (fun h' => h ((mem_PSet_append c₁ c₂ d q).mp h')),
      pFun_value_not_mem _ _ _ _ _ (fun h' => h ⟨hmm.mpr ((mem_PSet_append c₁ c₂ d' q).mp h').1,
        ((mem_PSet_append c₁ c₂ d' q).mp h').2⟩)]
    exact Agr.zero

variable (S) in
/-- **The parametrized ball** `(c, w) ↦ 𝟙[|c₂| ≤ |c| ≤ |c₁|] 𝟙[|w| < |c|]` in `ifn(VF^{1+n})`. -/
def pIFn {c₁ c₂ : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) : IFn S (1 + n) :=
  Submodule.Quotient.mk ⟨pFun S hc₁0 hc₂0 hc₁ hc₂, firstInv_pFun hc₁0 hc₂0 hc₁ hc₂⟩

theorem valueKCC_pIFn_mem {c₁ c₂ : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) (q : Fin (1 + n) → VF M) (hq : InPBall c₁ c₂ q) :
    valueKCC (pIFn S hc₁0 hc₂0 hc₁ hc₂) q = 1 := by
  rw [pIFn, valueKCC_mk]
  have hsl : lastSlice S (pFun S hc₁0 hc₂0 hc₁ hc₂) q = mmFun (ext0 S q) :=
    lastSlice_eq_of_agr _ q _ (fun d => by
      by_cases hd : d 0 ∈ mmSet
      · rw [pFun_value_mem _ _ _ _ _ ((mem_PSet_append c₁ c₂ d q).mpr ⟨hd, hq⟩), mmFun_value_mem _ hd]; exact Agr.one
      · rw [pFun_value_not_mem _ _ _ _ _ (fun h => hd ((mem_PSet_append c₁ c₂ d q).mp h).1),
          mmFun_value_not_mem _ hd]; exact Agr.zero)
  unfold kccAt
  convert map_one (Ideal.Quotient.mk (fnVOIdeal (ext0 S q))) using 2
  exact Subtype.ext hsl

theorem valueKCC_pIFn_not_mem {c₁ c₂ : VF M} (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hc₁ : c₁.val ∈ (S.C.base : Set M))
    (hc₂ : c₂.val ∈ (S.C.base : Set M)) (q : Fin (1 + n) → VF M) (hq : ¬ InPBall c₁ c₂ q) :
    valueKCC (pIFn S hc₁0 hc₂0 hc₁ hc₂) q = 0 := by
  rw [pIFn, valueKCC_mk]
  have hsl : lastSlice S (pFun S hc₁0 hc₂0 hc₁ hc₂) q = 0 :=
    lastSlice_zero_of_value (fun d => pFun_value_not_mem _ _ _ _ _ (fun h => hq ((mem_PSet_append c₁ c₂ d q).mp h).2))
  unfold kccAt
  convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 S q))) using 2
  exact Subtype.ext hsl

end PBall

end FourierSection5.Bdd
