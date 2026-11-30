import FourierSection3.ConvIfn

/-!
# Associativity of the convolution of integrable functions (Proposition 3.16)

Over `T = S⟨a, d⟩` both `((F * G) * H)(a, d)` and `(F * (G * H))(a, d)` are `𝐪²` times the integral of
a function on two blocks `VF^{m+2} × VF^{m+2}`:
`Φ(v, w) = F(b, y) G(c - b, y' - y) H(a - c, d - y')` (`v = (y, b)`, `w = (y', c)`) and
`Ψ(w', v) = F(b, y) G(c', y'') H(a - b - c', d - y - y'')`. Exchanging the blocks and translating the
inner block by the outer one (over `T⟨v⟩`) turns `Φ` into `Ψ`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (PresentedSet pointSpace RawFun rawProj)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- `z ↦ (if flip i then c i - z (σ i) else z (σ i))ᵢ`. -/
def affSelPt {K Nn : ℕ} (σ : Fin Nn → Fin K) (fl : Fin Nn → Bool) (c : Fin Nn → VFType (M := M))
    (z : Fin K → VFType (M := M)) : Fin Nn → VFType (M := M) :=
  fun i => if fl i then c i - z (σ i) else z (σ i)

section PointMaps

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

variable {a : ℕ}

def affSelCodes {K Nn : ℕ} (σ : Fin Nn → Fin K) (fl : Fin Nn → Bool) (c : Fin Nn → VFType (M := M))
    (z : Fin K ⊕ Fin a → M) : Fin Nn ⊕ Fin a → M :=
  Sum.elim (fun i => if fl i then affCode true (c i).val (z (.inl (σ i))) else z (.inl (σ i))) (fun l => z (.inr l))

def affSelMap {K Nn : ℕ} (σ : Fin Nn → Fin K) (fl : Fin Nn → Bool) (c : Fin Nn → VFType (M := M))
    (Sx : Set M) (hc : ∀ i, (c i).val ∈ Sx) :
    Map (PresentedSet.univ (pointSpace (M := M) K a) Sx) (PresentedSet.univ (pointSpace (M := M) Nn a) Sx) :=
  Map.ofCodes _
    (fun q => (affSelPt σ fl c (fun i => (show VF (M := M) from q.1 i)), q.2))
    (affSelCodes σ fl c)
    (by
      intro i
      cases i with
      | inl i =>
        by_cases hf : fl i = true
        · simp only [affSelCodes, Sum.elim_inl, if_pos hf]
          exact affCode_definable Sx (Sum.inl (σ i) : Fin K ⊕ Fin a) (c i).val (hc i) true
        · simp only [affSelCodes, Sum.elim_inl, if_neg hf]
          exact rawProj (α := Fin K ⊕ Fin a) Sx (Sum.inl (σ i))
      | inr i => exact rawProj (α := Fin K ⊕ Fin a) Sx (Sum.inr i))
    (by
      intro q
      refine ⟨fun i => ?_, fun i => q.property.2 i⟩
      by_cases hf : fl i = true
      · simp only [affSelCodes, Sum.elim_inl, Function.comp_apply, if_pos hf]
        let x : VF (M := M) := ⟨q.val (.inl (σ i)), q.property.1 _⟩
        rw [show q.val (.inl (σ i)) = x.val from rfl, affCode_eq]
        exact (affScalar true (c i) x).property
      · simp only [affSelCodes, Sum.elim_inl, Function.comp_apply, if_neg hf]
        exact q.property.1 _)
    (by
      intro q
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      by_cases hf : fl i = true
      · simp only [affSelCodes, affSelPt, Function.comp_apply, Sum.elim_inl, if_pos hf]
        exact affCode_eq true (c i) ⟨q.val (.inl (σ i)), q.property.1 _⟩
      · simp only [affSelCodes, affSelPt, Function.comp_apply, Sum.elim_inl, if_neg hf])

end PointMaps

variable (S : Setting M)

/-- **`z ↦ (c i - z (σ i))` or `z (σ i)` coordinatewise**, `c` points of the base. -/
def affSelPointMap {k n : ℕ} (σ : Fin (n+1) → Fin (k+1)) (fl : Fin (n+1) → Bool) (c : Fin (n+1) → VFType (M := M))
    (hc : ∀ i, (c i).val ∈ S.base.real) : S.VFPointMap k n where
  toFun := affSelPt σ fl c
  map _ := affSelMap σ fl c S.base.real hc
  map_val _ _ := rfl
  mem z i := by
    by_cases hf : fl i = true
    · simp only [affSelPt, if_pos hf]
      exact sub_mem_base _ ((S.le_extendVF z).real (hc i)) (S.extendVF_contains z _)
    · simp only [affSelPt, if_neg hf]
      exact S.extendVF_contains z _

/-! ### Points -/

/-- `(y, b) ↦ (b, y)`. -/
def pt1 {m : ℕ} (w : Fin (m+1+1) → VFType (M := M)) : Fin (m+1+1) → VFType (M := M) :=
  Fin.lastCases (w 0) (fun k => w k.succ)

/-- `((a, d), (y, b)) ↦ (a - b, d - y)`. -/
def pt2 {m : ℕ} (t w : Fin (m+1+1) → VFType (M := M)) : Fin (m+1+1) → VFType (M := M) :=
  Fin.lastCases (t (Fin.last (m+1)) - w 0) (fun k => t k.castSucc - w k.succ)

variable {S}

theorem projBY_append' {m : ℕ} (w t : Fin (m+1+1) → VFType (M := M)) :
    (projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t) = pt1 w := projBY_append w t

theorem diffADBY_append' {m : ℕ} (w t : Fin (m+1+1) → VFType (M := M)) :
    (diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t) = pt2 t w := diffADBY_append w t

/-- `(v, w) ↦ (v, c, y')` for `w = (y', c)`. -/
def idxS1 (m : ℕ) : Fin (convN m + 1) → Fin (convN m + 1) := fun j =>
  if j.val < m+2 then j else if hl : j = Fin.last (convN m) then ⟨m+2, by simp only [convN]; omega⟩
  else ⟨j.val + 1, by have := j.isLt; have : j.val ≠ convN m := fun h => hl (Fin.ext h); omega⟩

/-- `i ↦ m+3+i`, `last ↦ m+2`: the coordinates `(c, y')` of the second block. -/
def idxS2 (m : ℕ) : Fin (m+1+1) → Fin (convN m + 1) :=
  Fin.lastCases ⟨m+2, by simp only [convN]; omega⟩ (fun i => ⟨m + 3 + i.val, by have := i.isLt; simp only [convN]; omega⟩)

theorem appendPt_lt {J Q N : ℕ} (h : J + Q = N) (z : Fin J → VFType (M := M)) (t : Fin Q → VFType (M := M))
    (i : Fin N) (hi : i.val < J) : appendPt h z t i = z ⟨i.val, hi⟩ := by
  simp [appendPt, hi]

theorem appendPt_ge {J Q N : ℕ} (h : J + Q = N) (z : Fin J → VFType (M := M)) (t : Fin Q → VFType (M := M))
    (i : Fin N) (hi : ¬ i.val < J) : appendPt h z t i = t ⟨i.val - J, by omega⟩ := by
  simp [appendPt, hi]

/-- The second block of `appendPt v w` read through `idxS2` is `pt1 w`. -/
theorem sel2_append {m : ℕ} (v w : Fin (m+1+1) → VFType (M := M)) :
    (fun i => appendPt (appendArity (m+1) (m+1)) v w (idxS2 m i)) = pt1 w := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    simp only [idxS2, pt1, Fin.lastCases_last]
    rw [appendPt_ge _ _ _ _ (by simp)]
    congr 1 <;> (try ext) <;> (try simp) <;> (try omega)
  | cast k =>
    simp only [idxS2, pt1, Fin.lastCases_castSucc]
    rw [appendPt_ge _ _ _ _ (by simp; omega)]
    congr 1 <;> (try ext) <;> (try simp) <;> (try omega)

theorem sel1_append {m : ℕ} (v w : Fin (m+1+1) → VFType (M := M)) :
    (appendPt (appendArity (m+1) (m+1)) v w) ∘ (idxS1 m) = appendPt (appendArity (m+1) (m+1)) v (pt1 w) := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j.val < m+2
  · simp only [idxS1, if_pos hj]
    rw [appendPt_lt _ _ _ _ hj, appendPt_lt _ _ _ _ hj]
  · rw [appendPt_ge _ _ _ _ hj]
    by_cases hl : j = Fin.last (convN m)
    · subst hl
      simp only [idxS1, if_neg hj, dif_pos rfl]
      rw [appendPt_ge _ _ _ _ (by simp)]
      have e : (⟨(Fin.last (convN m)).val - (m+1+1), by simp [convN]⟩ : Fin (m+1+1)) = Fin.last (m+1) := by
        ext; simp [convN]
      rw [e]
      simp only [pt1, Fin.lastCases_last]
      congr 1 <;> (try ext) <;> (try simp) <;> (try omega)
    · simp only [idxS1, if_neg hj, dif_neg hl]
      rw [appendPt_ge _ _ _ _ (by simp; omega)]
      have hlt : j.val - (m+1+1) < m+1 := by
        have := j.isLt; have : j.val ≠ convN m := fun h => hl (Fin.ext h); simp [convN] at *; omega
      have e : (⟨j.val - (m+1+1), by have := j.isLt; simp [convN] at *; omega⟩ : Fin (m+1+1)) =
          Fin.castSucc ⟨j.val - (m+1+1), hlt⟩ := Fin.ext rfl
      rw [e]
      simp only [pt1, Fin.lastCases_castSucc]
      congr 1 <;> (try ext) <;> (try simp) <;> (try omega)

theorem affSel2_append {m : ℕ} (t v w : Fin (m+1+1) → VFType (M := M)) :
    affSelPt (idxS2 m) (fun _ => true) t (appendPt (appendArity (m+1) (m+1)) v w) = pt2 t w := by
  have h := sel2_append v w
  funext i
  have hi := congrFun h i
  simp only [affSelPt, if_true]
  rw [hi]
  cases i using Fin.lastCases with
  | last => simp only [pt1, pt2, Fin.lastCases_last]
  | cast k => simp only [pt1, pt2, Fin.lastCases_castSucc]

variable (S) in
/-- **`Φ(v, w) = (F * G)-integrand(v, c, y') · H(a - c, d - y')`** over `S⟨t⟩`, `t = (a, d)`. -/
def PhiFn {m : ℕ} (F G H : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) : (S.extendVF t).Fn (convN m) :=
  (baseChangeFn (S.le_extendVF t) (convK S F G)).pull (selPointMap (S.extendVF t) (idxS1 m)) *
    (baseChangeFn (S.le_extendVF t) H).pull
      (affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t))

theorem pt1_mem {m : ℕ} {U : Setting M} (w : Fin (m+1+1) → VFType (M := M)) (hw : ∀ i, (w i).val ∈ U.base.real) :
    ∀ i, (pt1 w i).val ∈ U.base.real := fun i => by
  cases i using Fin.lastCases with
  | last => simp only [pt1, Fin.lastCases_last]; exact hw 0
  | cast k => simp only [pt1, Fin.lastCases_castSucc]; exact hw _

theorem pt2_mem {m : ℕ} {U : Setting M} (t w : Fin (m+1+1) → VFType (M := M)) (ht : ∀ i, (t i).val ∈ U.base.real)
    (hw : ∀ i, (w i).val ∈ U.base.real) : ∀ i, (pt2 t w i).val ∈ U.base.real := fun i => by
  cases i using Fin.lastCases with
  | last => simp only [pt2, Fin.lastCases_last]; exact sub_mem_base _ (ht _) (hw 0)
  | cast k => simp only [pt2, Fin.lastCases_castSucc]; exact sub_mem_base _ (ht _) (hw _)

/-- The slice of `Φ` at `w` is `H(pt₂ w)` times the base change of the slice of `F * G`'s integrand at
`pt₁ w = (c, y')`. -/
theorem fixTail_PhiFn {m : ℕ} (F G H : S.Fn (m+1)) (t w : Fin (m+1+1) → VFType (M := M))
    (B : (S.extendVF (pt1 w)).Le ((S.extendVF t).extendVF w))
    (Bh : (S.extendVF (pt2 t w)).Le ((S.extendVF t).extendVF w)) :
    fixTail (S.extendVF t) (PhiFn S F G H t) w =
      krcExt Bh (H.value (pt2 t w)) • baseChangeFn B (fixTail S (convK S F G) (pt1 w)) := by
  apply Fn.ext
  intro v
  have hTv : (S.extendVF t).Le (((S.extendVF t).extendVF w).extendVF v) :=
    Le.trans' ((S.extendVF t).le_extendVF w) (((S.extendVF t).extendVF w).le_extendVF v)
  have P := appendPt_le hTv (appendArity (m+1) (m+1)) v w (((S.extendVF t).extendVF w).extendVF_contains v)
    (fun i => (((S.extendVF t).extendVF w).le_extendVF v).real ((S.extendVF t).extendVF_contains w i))
  have hSv : S.Le ((S.extendVF (pt1 w)).extendVF v) := Le.trans' (S.le_extendVF _) ((S.extendVF _).le_extendVF v)
  have P' := appendPt_le hSv (appendArity (m+1) (m+1)) v (pt1 w) ((S.extendVF _).extendVF_contains v)
    (fun i => ((S.extendVF _).le_extendVF v).real (S.extendVF_contains (pt1 w) i))
  -- the two factors
  have hK : krcExt P (krcExt ((selPointMap (S.extendVF t) (idxS1 m)).le (appendPt (appendArity (m+1) (m+1)) v w))
        ((baseChangeFn (S.le_extendVF t) (convK S F G)).value
          ((selPointMap (S.extendVF t) (idxS1 m)).toFun (appendPt (appendArity (m+1) (m+1)) v w)))) =
      (baseChangeFn B (fixTail S (convK S F G) (pt1 w))).value v := by
    have a0 := value_baseChangeFn (S.le_extendVF t) (convK S F G)
      ((selPointMap (S.extendVF t) (idxS1 m)).toFun (appendPt (appendArity (m+1) (m+1)) v w))
    have a1 := krcExt_comp (extendVF_mono (S.le_extendVF t)
        ((selPointMap (S.extendVF t) (idxS1 m)).toFun (appendPt (appendArity (m+1) (m+1)) v w)))
      ((selPointMap (S.extendVF t) (idxS1 m)).le (appendPt (appendArity (m+1) (m+1)) v w))
      ((convK S F G).value ((selPointMap (S.extendVF t) (idxS1 m)).toFun (appendPt (appendArity (m+1) (m+1)) v w)))
    have a2 := krcExt_comp (Le.trans' (extendVF_mono (S.le_extendVF t)
        ((selPointMap (S.extendVF t) (idxS1 m)).toFun (appendPt (appendArity (m+1) (m+1)) v w)))
      ((selPointMap (S.extendVF t) (idxS1 m)).le (appendPt (appendArity (m+1) (m+1)) v w))) P
      ((convK S F G).value ((selPointMap (S.extendVF t) (idxS1 m)).toFun (appendPt (appendArity (m+1) (m+1)) v w)))
    have a3 := krcExt_value_congr S (convK S F G) (sel1_append v w)
      (Le.trans' (Le.trans' (extendVF_mono (S.le_extendVF t)
        ((selPointMap (S.extendVF t) (idxS1 m)).toFun (appendPt (appendArity (m+1) (m+1)) v w)))
      ((selPointMap (S.extendVF t) (idxS1 m)).le (appendPt (appendArity (m+1) (m+1)) v w))) P)
      (Le.trans' P' (extendVF_mono B v))
    have a4 := krcExt_comp P' (extendVF_mono B v) ((convK S F G).value (appendPt (appendArity (m+1) (m+1)) v (pt1 w)))
    have a5 := fixTail_value (convK S F G) (pt1 w) v P'
    have a6 := value_baseChangeFn B (fixTail S (convK S F G) (pt1 w)) v
    exact (congrArg (krcExt P) ((congrArg _ a0).trans a1)).trans (a2.trans (a3.trans (a4.symm.trans
      ((congrArg (krcExt (extendVF_mono B v)) a5.symm).trans a6.symm))))
  have hH : krcExt P (krcExt ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).le
          (appendPt (appendArity (m+1) (m+1)) v w))
        ((baseChangeFn (S.le_extendVF t) H).value
          ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).toFun
            (appendPt (appendArity (m+1) (m+1)) v w)))) =
      ((S.extendVF t).extendVF w).toPoint v (krcExt Bh (H.value (pt2 t w))) := by
    have a0 := value_baseChangeFn (S.le_extendVF t) H
      ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).toFun
        (appendPt (appendArity (m+1) (m+1)) v w))
    have a1 := krcExt_comp (extendVF_mono (S.le_extendVF t)
        ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).toFun
          (appendPt (appendArity (m+1) (m+1)) v w)))
      ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).le
        (appendPt (appendArity (m+1) (m+1)) v w))
      (H.value ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).toFun
        (appendPt (appendArity (m+1) (m+1)) v w)))
    have a2 := krcExt_comp (Le.trans' (extendVF_mono (S.le_extendVF t)
        ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).toFun
          (appendPt (appendArity (m+1) (m+1)) v w)))
      ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).le
        (appendPt (appendArity (m+1) (m+1)) v w))) P
      (H.value ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).toFun
        (appendPt (appendArity (m+1) (m+1)) v w)))
    have a3 := krcExt_value_congr S H (affSel2_append t v w)
      (Le.trans' (Le.trans' (extendVF_mono (S.le_extendVF t)
        ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).toFun
          (appendPt (appendArity (m+1) (m+1)) v w)))
      ((affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)).le
        (appendPt (appendArity (m+1) (m+1)) v w))) P)
      (Le.trans' Bh (((S.extendVF t).extendVF w).le_extendVF v))
    have a4 := krcExt_comp Bh (((S.extendVF t).extendVF w).le_extendVF v) (H.value (pt2 t w))
    exact (congrArg (krcExt P) ((congrArg _ a0).trans a1)).trans (a2.trans (a3.trans a4.symm))
  have hv := Fn.value_mul ((baseChangeFn (S.le_extendVF t) (convK S F G)).pull (selPointMap (S.extendVF t) (idxS1 m)))
    ((baseChangeFn (S.le_extendVF t) H).pull
      (affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)))
    (appendPt (appendArity (m+1) (m+1)) v w)
  have hs := Fn.value_smul (krcExt Bh (H.value (pt2 t w))) (baseChangeFn B (fixTail S (convK S F G) (pt1 w))) v
  refine (fixTail_value _ w v P).trans ?_
  refine Eq.trans ?_ hs.symm
  refine (congrArg (krcExt P) (hv.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  exact (map_mul (krcExt P) _ _).trans ((congrArg₂ (· * ·) hK hH).trans (mul_comm _ _))

/-- **`((F * G) * H)`'s integrand at `t`, as a function of `w`, is `𝐪 ∫_v Φ(v, w)`.** -/
theorem fixTail_convK_convRep_left {m : ℕ} (F G H : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    fixTail S (convK S (convRep S F G) H) t =
      (S.extendVF t).q • Fn.headIntegralIter ((m+1)+1) (PhiFn S F G H t) := by
  apply Fn.ext
  intro w
  have hTw : S.Le ((S.extendVF t).extendVF w) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF w)
  have hwT : ∀ i, (w i).val ∈ ((S.extendVF t).extendVF w).base.real := (S.extendVF t).extendVF_contains w
  have htT : ∀ i, (t i).val ∈ ((S.extendVF t).extendVF w).base.real :=
    fun i => ((S.extendVF t).le_extendVF w).real (S.extendVF_contains t i)
  have P0 := appendPt_le hTw (appendArity (m+1) (m+1)) w t hwT htT
  have B : (S.extendVF (pt1 w)).Le ((S.extendVF t).extendVF w) := le_extendVF_of_le hTw _ (pt1_mem w hwT)
  have Bh : (S.extendVF (pt2 t w)).Le ((S.extendVF t).extendVF w) := le_extendVF_of_le hTw _ (pt2_mem t w htT hwT)
  -- the right-hand side
  have hR : ((S.extendVF t).q • Fn.headIntegralIter ((m+1)+1) (PhiFn S F G H t)).value w =
      ((S.extendVF t).extendVF w).q * (krcExt Bh (H.value (pt2 t w)) *
        krcExt B ((fixTail S (convK S F G) (pt1 w)).integral)) := by
    have r1 := Fn.value_smul (S.extendVF t).q (Fn.headIntegralIter ((m+1)+1) (PhiFn S F G H t)) w
    have r2 := headIntegralIter_value (m+1) (PhiFn S F G H t) w
    have r3 := congrArg Fn.integral (fixTail_PhiFn F G H t w B Bh)
    have r4 := Fn.integral_smul (krcExt Bh (H.value (pt2 t w))) (baseChangeFn B (fixTail S (convK S F G) (pt1 w)))
    have r5 := integral_baseChangeFn B (fixTail S (convK S F G) (pt1 w))
    exact r1.trans (congrArg₂ (· * ·) (krcExt_q _) (r2.trans (r3.trans (r4.trans (congrArg _ r5)))))
  -- the left-hand side
  have hz := Fn.value_mul ((convRep S F G).pull (projBY S m)) (H.pull (diffADBY S m)) (appendPt (appendArity (m+1) (m+1)) w t)
  have hX : krcExt P0 (krcExt ((projBY S m).le (appendPt (appendArity (m+1) (m+1)) w t))
        ((convRep S F G).value ((projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t)))) =
      ((S.extendVF t).extendVF w).q * krcExt B ((fixTail S (convK S F G) (pt1 w)).integral) := by
    have a1 := krcExt_comp ((projBY S m).le (appendPt (appendArity (m+1) (m+1)) w t)) P0
      ((convRep S F G).value ((projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t)))
    have a2 := krcExt_value_congr S (convRep S F G) (projBY_append' (S := S) w t)
      (Le.trans' ((projBY S m).le (appendPt (appendArity (m+1) (m+1)) w t)) P0) B
    have a3 := Fn.value_smul S.q (Fn.headIntegralIter ((m+1)+1) (convK S F G)) (pt1 w)
    have a4 := headIntegralIter_value (m+1) (convK S F G) (pt1 w)
    have a5 : krcExt B (S.toPoint (pt1 w) S.q) = ((S.extendVF t).extendVF w).q :=
      (krcExt_comp _ _ _).trans (krcExt_q _)
    refine a1.trans (a2.trans ?_)
    refine (congrArg (krcExt B) (a3.trans (congrArg (_ * ·) a4))).trans ?_
    exact (map_mul _ _ _).trans (congrArg (· * _) a5)
  have hH : krcExt P0 (krcExt ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1)) w t))
        (H.value ((diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t)))) =
      krcExt Bh (H.value (pt2 t w)) := by
    have a1 := krcExt_comp ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1)) w t)) P0
      (H.value ((diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t)))
    have a2 := krcExt_value_congr S H (diffADBY_append' (S := S) w t)
      (Le.trans' ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1)) w t)) P0) Bh
    exact a1.trans a2
  refine (fixTail_value _ t w P0).trans ?_
  refine Eq.trans ?_ hR.symm
  refine (congrArg (krcExt P0) (hz.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  refine (map_mul (krcExt P0) _ _).trans ((congrArg₂ (· * ·) hX hH).trans ?_)
  exact (mul_assoc _ _ _).trans (congrArg (((S.extendVF t).extendVF w).q * ·) (mul_comm _ _))

/-! ### The integrand `Ψ` of `F * (G * H)` -/

/-- Flip the coordinates of the second block. -/
def fl4 (m : ℕ) : Fin (convN m + 1) → Bool := fun j => decide (m+2 ≤ j.val)

/-- The constants `t` on the second block. -/
def c4 {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) : Fin (convN m + 1) → VFType (M := M) := fun j =>
  if h : m+2 ≤ j.val then t ⟨j.val - (m+2), by have := j.isLt; simp only [convN] at this; omega⟩ else 0

theorem c4_mem {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) : ∀ j, ((c4 t) j).val ∈ (S.extendVF t).base.real := by
  intro j
  unfold c4
  split_ifs
  · exact S.extendVF_contains t _
  · exact zero_mem_base _

theorem pt2_eq {m : ℕ} (t v : Fin (m+1+1) → VFType (M := M)) (k : Fin (m+1+1)) : pt2 t v k = t k - pt1 v k := by
  cases k using Fin.lastCases with
  | last => simp only [pt1, pt2, Fin.lastCases_last]
  | cast j => simp only [pt1, pt2, Fin.lastCases_castSucc]

theorem affSel4_append {m : ℕ} (t w' v : Fin (m+1+1) → VFType (M := M)) :
    affSelPt (idxS1 m) (fl4 m) (c4 t) (appendPt (appendArity (m+1) (m+1)) w' v) =
      appendPt (appendArity (m+1) (m+1)) w' (pt2 t v) := by
  have h := sel1_append w' v
  funext j
  have hj := congrFun h j
  simp only [Function.comp_apply] at hj
  simp only [affSelPt, fl4]
  by_cases hlt : j.val < m+2
  · have hn : ¬ (m+2 ≤ j.val) := by omega
    simp only [hn, decide_false, Bool.false_eq_true, if_false]
    rw [hj, appendPt_lt _ _ _ _ hlt, appendPt_lt _ _ _ _ hlt]
  · have hp : m+2 ≤ j.val := by omega
    simp only [hp, decide_true, if_true]
    rw [hj, appendPt_ge _ _ _ _ hlt, appendPt_ge _ _ _ _ hlt, pt2_eq]
    simp only [c4, dif_pos hp]

variable (S) in
/-- **`Ψ(w', v) = F(b, y) · (G * H)-integrand(w', a - b, d - y)`** over `S⟨t⟩`. -/
def PsiFn {m : ℕ} (F G H : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) : (S.extendVF t).Fn (convN m) :=
  (baseChangeFn (S.le_extendVF t) F).pull (selPointMap (S.extendVF t) (idxS2 m)) *
    (baseChangeFn (S.le_extendVF t) (convK S G H)).pull
      (affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t))

theorem fixTail_PsiFn {m : ℕ} (F G H : S.Fn (m+1)) (t v : Fin (m+1+1) → VFType (M := M))
    (Bf : (S.extendVF (pt1 v)).Le ((S.extendVF t).extendVF v))
    (B2 : (S.extendVF (pt2 t v)).Le ((S.extendVF t).extendVF v)) :
    fixTail (S.extendVF t) (PsiFn S F G H t) v =
      krcExt Bf (F.value (pt1 v)) • baseChangeFn B2 (fixTail S (convK S G H) (pt2 t v)) := by
  apply Fn.ext
  intro w'
  have hTv : (S.extendVF t).Le (((S.extendVF t).extendVF v).extendVF w') :=
    Le.trans' ((S.extendVF t).le_extendVF v) (((S.extendVF t).extendVF v).le_extendVF w')
  have P := appendPt_le hTv (appendArity (m+1) (m+1)) w' v (((S.extendVF t).extendVF v).extendVF_contains w')
    (fun i => (((S.extendVF t).extendVF v).le_extendVF w').real ((S.extendVF t).extendVF_contains v i))
  have hSv : S.Le ((S.extendVF (pt2 t v)).extendVF w') := Le.trans' (S.le_extendVF _) ((S.extendVF _).le_extendVF w')
  have P' := appendPt_le hSv (appendArity (m+1) (m+1)) w' (pt2 t v) ((S.extendVF _).extendVF_contains w')
    (fun i => ((S.extendVF _).le_extendVF w').real (S.extendVF_contains (pt2 t v) i))
  have hK : krcExt P (krcExt ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).le
          (appendPt (appendArity (m+1) (m+1)) w' v))
        ((baseChangeFn (S.le_extendVF t) (convK S G H)).value
          ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).toFun
            (appendPt (appendArity (m+1) (m+1)) w' v)))) =
      (baseChangeFn B2 (fixTail S (convK S G H) (pt2 t v))).value w' := by
    have a0 := value_baseChangeFn (S.le_extendVF t) (convK S G H)
      ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).toFun (appendPt (appendArity (m+1) (m+1)) w' v))
    have a1 := krcExt_comp (extendVF_mono (S.le_extendVF t)
        ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))
      ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).le (appendPt (appendArity (m+1) (m+1)) w' v))
      ((convK S G H).value
        ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))
    have a2 := krcExt_comp (Le.trans' (extendVF_mono (S.le_extendVF t)
        ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))
      ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).le (appendPt (appendArity (m+1) (m+1)) w' v))) P
      ((convK S G H).value
        ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))
    have a3 := krcExt_value_congr S (convK S G H) (affSel4_append t w' v)
      (Le.trans' (Le.trans' (extendVF_mono (S.le_extendVF t)
        ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))
      ((affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)).le (appendPt (appendArity (m+1) (m+1)) w' v))) P)
      (Le.trans' P' (extendVF_mono B2 w'))
    have a4 := krcExt_comp P' (extendVF_mono B2 w') ((convK S G H).value (appendPt (appendArity (m+1) (m+1)) w' (pt2 t v)))
    have a5 := fixTail_value (convK S G H) (pt2 t v) w' P'
    have a6 := value_baseChangeFn B2 (fixTail S (convK S G H) (pt2 t v)) w'
    exact (congrArg (krcExt P) ((congrArg _ a0).trans a1)).trans (a2.trans (a3.trans (a4.symm.trans
      ((congrArg (krcExt (extendVF_mono B2 w')) a5.symm).trans a6.symm))))
  have hF : krcExt P (krcExt ((selPointMap (S.extendVF t) (idxS2 m)).le (appendPt (appendArity (m+1) (m+1)) w' v))
        ((baseChangeFn (S.le_extendVF t) F).value
          ((selPointMap (S.extendVF t) (idxS2 m)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))) =
      ((S.extendVF t).extendVF v).toPoint w' (krcExt Bf (F.value (pt1 v))) := by
    have a0 := value_baseChangeFn (S.le_extendVF t) F
      ((selPointMap (S.extendVF t) (idxS2 m)).toFun (appendPt (appendArity (m+1) (m+1)) w' v))
    have a1 := krcExt_comp (extendVF_mono (S.le_extendVF t)
        ((selPointMap (S.extendVF t) (idxS2 m)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))
      ((selPointMap (S.extendVF t) (idxS2 m)).le (appendPt (appendArity (m+1) (m+1)) w' v))
      (F.value ((selPointMap (S.extendVF t) (idxS2 m)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))
    have a2 := krcExt_comp (Le.trans' (extendVF_mono (S.le_extendVF t)
        ((selPointMap (S.extendVF t) (idxS2 m)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))
      ((selPointMap (S.extendVF t) (idxS2 m)).le (appendPt (appendArity (m+1) (m+1)) w' v))) P
      (F.value ((selPointMap (S.extendVF t) (idxS2 m)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))
    have a3 := krcExt_value_congr S F (sel2_append w' v)
      (Le.trans' (Le.trans' (extendVF_mono (S.le_extendVF t)
        ((selPointMap (S.extendVF t) (idxS2 m)).toFun (appendPt (appendArity (m+1) (m+1)) w' v)))
      ((selPointMap (S.extendVF t) (idxS2 m)).le (appendPt (appendArity (m+1) (m+1)) w' v))) P)
      (Le.trans' Bf (((S.extendVF t).extendVF v).le_extendVF w'))
    have a4 := krcExt_comp Bf (((S.extendVF t).extendVF v).le_extendVF w') (F.value (pt1 v))
    exact (congrArg (krcExt P) ((congrArg _ a0).trans a1)).trans (a2.trans (a3.trans a4.symm))
  have hv := Fn.value_mul ((baseChangeFn (S.le_extendVF t) F).pull (selPointMap (S.extendVF t) (idxS2 m)))
    ((baseChangeFn (S.le_extendVF t) (convK S G H)).pull
      (affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)))
    (appendPt (appendArity (m+1) (m+1)) w' v)
  have hs := Fn.value_smul (krcExt Bf (F.value (pt1 v))) (baseChangeFn B2 (fixTail S (convK S G H) (pt2 t v))) w'
  refine (fixTail_value _ v w' P).trans ?_
  refine Eq.trans ?_ hs.symm
  refine (congrArg (krcExt P) (hv.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  exact (map_mul (krcExt P) _ _).trans (congrArg₂ (· * ·) hF hK)

/-- **`(F * (G * H))`'s integrand at `t`, as a function of `v`, is `𝐪 ∫_{w'} Ψ(w', v)`.** -/
theorem fixTail_convK_convRep_right {m : ℕ} (F G H : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    fixTail S (convK S F (convRep S G H)) t =
      (S.extendVF t).q • Fn.headIntegralIter ((m+1)+1) (PsiFn S F G H t) := by
  apply Fn.ext
  intro v
  have hTv : S.Le ((S.extendVF t).extendVF v) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF v)
  have hvT : ∀ i, (v i).val ∈ ((S.extendVF t).extendVF v).base.real := (S.extendVF t).extendVF_contains v
  have htT : ∀ i, (t i).val ∈ ((S.extendVF t).extendVF v).base.real :=
    fun i => ((S.extendVF t).le_extendVF v).real (S.extendVF_contains t i)
  have P0 := appendPt_le hTv (appendArity (m+1) (m+1)) v t hvT htT
  have Bf : (S.extendVF (pt1 v)).Le ((S.extendVF t).extendVF v) := le_extendVF_of_le hTv _ (pt1_mem v hvT)
  have B2 : (S.extendVF (pt2 t v)).Le ((S.extendVF t).extendVF v) := le_extendVF_of_le hTv _ (pt2_mem t v htT hvT)
  have hR : ((S.extendVF t).q • Fn.headIntegralIter ((m+1)+1) (PsiFn S F G H t)).value v =
      ((S.extendVF t).extendVF v).q * (krcExt Bf (F.value (pt1 v)) *
        krcExt B2 ((fixTail S (convK S G H) (pt2 t v)).integral)) := by
    have r1 := Fn.value_smul (S.extendVF t).q (Fn.headIntegralIter ((m+1)+1) (PsiFn S F G H t)) v
    have r2 := headIntegralIter_value (m+1) (PsiFn S F G H t) v
    have r3 := congrArg Fn.integral (fixTail_PsiFn F G H t v Bf B2)
    have r4 := Fn.integral_smul (krcExt Bf (F.value (pt1 v))) (baseChangeFn B2 (fixTail S (convK S G H) (pt2 t v)))
    have r5 := integral_baseChangeFn B2 (fixTail S (convK S G H) (pt2 t v))
    exact r1.trans (congrArg₂ (· * ·) (krcExt_q _) (r2.trans (r3.trans (r4.trans (congrArg _ r5)))))
  have hz := Fn.value_mul (F.pull (projBY S m)) ((convRep S G H).pull (diffADBY S m)) (appendPt (appendArity (m+1) (m+1)) v t)
  have hY : krcExt P0 (krcExt ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1)) v t))
        ((convRep S G H).value ((diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) v t)))) =
      ((S.extendVF t).extendVF v).q * krcExt B2 ((fixTail S (convK S G H) (pt2 t v)).integral) := by
    have a1 := krcExt_comp ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1)) v t)) P0
      ((convRep S G H).value ((diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) v t)))
    have a2 := krcExt_value_congr S (convRep S G H) (diffADBY_append' (S := S) v t)
      (Le.trans' ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1)) v t)) P0) B2
    have a3 := Fn.value_smul S.q (Fn.headIntegralIter ((m+1)+1) (convK S G H)) (pt2 t v)
    have a4 := headIntegralIter_value (m+1) (convK S G H) (pt2 t v)
    have a5 : krcExt B2 (S.toPoint (pt2 t v) S.q) = ((S.extendVF t).extendVF v).q :=
      (krcExt_comp _ _ _).trans (krcExt_q _)
    refine a1.trans (a2.trans ?_)
    refine (congrArg (krcExt B2) (a3.trans (congrArg (_ * ·) a4))).trans ?_
    exact (map_mul _ _ _).trans (congrArg (· * _) a5)
  have hF : krcExt P0 (krcExt ((projBY S m).le (appendPt (appendArity (m+1) (m+1)) v t))
        (F.value ((projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) v t)))) =
      krcExt Bf (F.value (pt1 v)) := by
    have a1 := krcExt_comp ((projBY S m).le (appendPt (appendArity (m+1) (m+1)) v t)) P0
      (F.value ((projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) v t)))
    have a2 := krcExt_value_congr S F (projBY_append' (S := S) v t)
      (Le.trans' ((projBY S m).le (appendPt (appendArity (m+1) (m+1)) v t)) P0) Bf
    exact a1.trans a2
  refine (fixTail_value _ t v P0).trans ?_
  refine Eq.trans ?_ hR.symm
  refine (congrArg (krcExt P0) (hz.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  refine (map_mul (krcExt P0) _ _).trans ((congrArg₂ (· * ·) hF hY).trans ?_)
  exact mul_left_comm _ _ _

/-! ### `∫ Φ = ∫ Ψ` -/

theorem append_coords_mem {m : ℕ} {T U : Setting M} (v u : Fin (m+1+1) → VFType (M := M))
    (h : (T.extendVF (appendPt (appendArity (m+1) (m+1)) v u)).Le U) :
    (∀ i, (v i).val ∈ U.base.real) ∧ (∀ i, (u i).val ∈ U.base.real) := by
  constructor
  · intro i
    have hlt : i.val < convN m + 1 := by have := i.isLt; simp only [convN]; omega
    have hi : (⟨i.val, hlt⟩ : Fin (convN m + 1)).val < m+1+1 := i.isLt
    have := h.real (T.extendVF_contains (appendPt (appendArity (m+1) (m+1)) v u) ⟨i.val, hlt⟩)
    rwa [appendPt_lt _ _ _ _ hi] at this
  · intro i
    have hlt : m+2+i.val < convN m + 1 := by have := i.isLt; simp only [convN]; omega
    have hi : ¬ (⟨m+2+i.val, hlt⟩ : Fin (convN m + 1)).val < m+1+1 := by
      show ¬ (m+2+i.val < m+1+1); omega
    have := h.real (T.extendVF_contains (appendPt (appendArity (m+1) (m+1)) v u) ⟨m+2+i.val, hlt⟩)
    rw [appendPt_ge _ _ _ _ hi] at this
    have e : (⟨(⟨m+2+i.val, hlt⟩ : Fin (convN m + 1)).val - (m+1+1),
        by have := i.isLt; show m+2+i.val - (m+1+1) < m+1+1; omega⟩ : Fin (m+1+1)) = i := by
      ext; show m+2+i.val - (m+1+1) = i.val; omega
    rwa [e] at this

/-- The value of `convK F G` at `(v, s)`, base-changed anywhere. -/
theorem convK_value_append {m : ℕ} (F G : S.Fn (m+1)) (v s : Fin (m+1+1) → VFType (M := M)) {U : Setting M}
    (h : (S.extendVF (appendPt (appendArity (m+1) (m+1)) v s)).Le U)
    (a1 : (S.extendVF (pt1 v)).Le U) (a2 : (S.extendVF (pt2 s v)).Le U) :
    krcExt h ((convK S F G).value (appendPt (appendArity (m+1) (m+1)) v s)) =
      krcExt a1 (F.value (pt1 v)) * krcExt a2 (G.value (pt2 s v)) := by
  have hv := Fn.value_mul (F.pull (projBY S m)) (G.pull (diffADBY S m)) (appendPt (appendArity (m+1) (m+1)) v s)
  refine (congrArg (krcExt h) (hv.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  refine (map_mul (krcExt h) _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (krcExt_comp _ _ _).trans (krcExt_value_congr S F (projBY_append' (S := S) v s) _ _)
  · exact (krcExt_comp _ _ _).trans (krcExt_value_congr S G (diffADBY_append' (S := S) v s) _ _)

/-- **The value of `Φ` at `(v, u)`**: `F(pt₁ v) G(pt₂ (pt₁ u) v) H(pt₂ t u)`, base-changed anywhere. -/
theorem PhiFn_value {m : ℕ} (F G H : S.Fn (m+1)) (t v u : Fin (m+1+1) → VFType (M := M)) {U : Setting M}
    (h : ((S.extendVF t).extendVF (appendPt (appendArity (m+1) (m+1)) v u)).Le U)
    (a1 : (S.extendVF (pt1 v)).Le U) (a2 : (S.extendVF (pt2 (pt1 u) v)).Le U) (a3 : (S.extendVF (pt2 t u)).Le U) :
    krcExt h ((PhiFn S F G H t).value (appendPt (appendArity (m+1) (m+1)) v u)) =
      krcExt a1 (F.value (pt1 v)) * krcExt a2 (G.value (pt2 (pt1 u) v)) * krcExt a3 (H.value (pt2 t u)) := by
  have hv := Fn.value_mul ((baseChangeFn (S.le_extendVF t) (convK S F G)).pull (selPointMap (S.extendVF t) (idxS1 m)))
    ((baseChangeFn (S.le_extendVF t) H).pull
      (affSelPointMap (S.extendVF t) (idxS2 m) (fun _ => true) t (S.extendVF_contains t)))
    (appendPt (appendArity (m+1) (m+1)) v u)
  refine (congrArg (krcExt h) (hv.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  refine (map_mul (krcExt h) _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · -- the `F * G` factor
    have hb : (S.extendVF (appendPt (appendArity (m+1) (m+1)) v (pt1 u))).Le U :=
      appendPt_le (Le.trans' (S.le_extendVF t) (Le.trans' ((S.extendVF t).le_extendVF _) h)) _ v (pt1 u)
        (append_coords_mem v u h).1 (pt1_mem u (append_coords_mem v u h).2)
    refine (congrArg (krcExt h) (congrArg _ (value_baseChangeFn _ _ _))).trans ?_
    refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
    exact (krcExt_value_congr S (convK S F G) (sel1_append v u) _ hb).trans (convK_value_append F G v (pt1 u) hb a1 a2)
  · refine (congrArg (krcExt h) (congrArg _ (value_baseChangeFn _ _ _))).trans ?_
    refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
    exact krcExt_value_congr S H (affSel2_append t v u) _ a3

/-- **The value of `Ψ` at `(w', v)`**: `F(pt₁ v) G(pt₁ w') H(pt₂ (pt₂ t v) w')`, base-changed anywhere. -/
theorem PsiFn_value {m : ℕ} (F G H : S.Fn (m+1)) (t w' v : Fin (m+1+1) → VFType (M := M)) {U : Setting M}
    (h : ((S.extendVF t).extendVF (appendPt (appendArity (m+1) (m+1)) w' v)).Le U)
    (a1 : (S.extendVF (pt1 v)).Le U) (a2 : (S.extendVF (pt1 w')).Le U) (a3 : (S.extendVF (pt2 (pt2 t v) w')).Le U) :
    krcExt h ((PsiFn S F G H t).value (appendPt (appendArity (m+1) (m+1)) w' v)) =
      krcExt a1 (F.value (pt1 v)) * krcExt a2 (G.value (pt1 w')) * krcExt a3 (H.value (pt2 (pt2 t v) w')) := by
  have hv := Fn.value_mul ((baseChangeFn (S.le_extendVF t) F).pull (selPointMap (S.extendVF t) (idxS2 m)))
    ((baseChangeFn (S.le_extendVF t) (convK S G H)).pull
      (affSelPointMap (S.extendVF t) (idxS1 m) (fl4 m) (c4 t) (c4_mem t)))
    (appendPt (appendArity (m+1) (m+1)) w' v)
  refine (congrArg (krcExt h) (hv.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  refine (map_mul (krcExt h) _ _).trans ?_
  refine Eq.trans ?_ (mul_assoc _ _ _).symm
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (congrArg (krcExt h) (congrArg _ (value_baseChangeFn _ _ _))).trans ?_
    refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
    exact krcExt_value_congr S F (sel2_append w' v) _ a1
  · have htU : ∀ i, (t i).val ∈ U.base.real := fun i =>
      h.real (((S.extendVF t).le_extendVF _).real (S.extendVF_contains t i))
    have hb : (S.extendVF (appendPt (appendArity (m+1) (m+1)) w' (pt2 t v))).Le U :=
      appendPt_le (Le.trans' (S.le_extendVF t) (Le.trans' ((S.extendVF t).le_extendVF _) h)) _ w' (pt2 t v)
        (append_coords_mem w' v h).1 (pt2_mem t v htU (append_coords_mem w' v h).2)
    refine (congrArg (krcExt h) (congrArg _ (value_baseChangeFn _ _ _))).trans ?_
    refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
    exact (krcExt_value_congr S (convK S G H) (affSel4_append t w' v) _ hb).trans
      (convK_value_append G H w' (pt2 t v) hb a2 a3)

theorem swapIdx_lt {m : ℕ} (j : Fin (convN m + 1)) (h : j.val < m+2) : j.val + (m+2) < convN m + 1 := by
  simp only [convN]; omega

theorem swapIdx_ge {m : ℕ} (j : Fin (convN m + 1)) : j.val - (m+2) < convN m + 1 := by
  have := j.isLt; omega

/-- The swap of the two blocks of `Fin (convN m + 1)`. -/
def swapFun (m : ℕ) (j : Fin (convN m + 1)) : Fin (convN m + 1) :=
  if h : j.val < m+2 then ⟨j.val + (m+2), swapIdx_lt j h⟩ else ⟨j.val - (m+2), swapIdx_ge j⟩

theorem swapFun_swapFun (m : ℕ) (j : Fin (convN m + 1)) : swapFun m (swapFun m j) = j := by
  unfold swapFun
  by_cases h : j.val < m+2
  · rw [dif_pos h]
    have h' : ¬ (j.val + (m+2) < m+2) := by omega
    simp only [h', dif_neg, not_false_eq_true]
    ext; simp
  · rw [dif_neg h]
    have hj := j.isLt
    have h' : j.val - (m+2) < m+2 := by simp only [convN] at hj; omega
    simp only [h', dif_pos]
    ext; simp; omega

def swapPerm (m : ℕ) : Equiv.Perm (Fin (convN m + 1)) where
  toFun := swapFun m
  invFun := swapFun m
  left_inv := swapFun_swapFun m
  right_inv := swapFun_swapFun m

theorem swap_append {m : ℕ} (u v : Fin (m+1+1) → VFType (M := M)) :
    (appendPt (appendArity (m+1) (m+1)) u v) ∘ (swapPerm m) = appendPt (appendArity (m+1) (m+1)) v u := by
  funext j
  show appendPt (appendArity (m+1) (m+1)) u v (swapFun m j) = _
  unfold swapFun
  by_cases h : j.val < m+2
  · rw [dif_pos h, appendPt_ge _ _ _ _ (by show ¬ (j.val + (m+2) < m+1+1); omega), appendPt_lt _ _ _ _ h]
    congr 1; ext; simp
  · rw [dif_neg h, appendPt_lt _ _ _ _ (by have := j.isLt; simp only [convN] at this; show j.val - (m+2) < m+1+1; omega),
      appendPt_ge _ _ _ _ h]

theorem pt_transl_G {m : ℕ} (v w' : Fin (m+1+1) → VFType (M := M)) :
    pt2 (pt1 (fun i => affScalar false (-(v i)) (w' i))) v = pt1 w' := by
  funext k
  rw [pt2_eq]
  cases k using Fin.lastCases with
  | last => simp only [pt1, Fin.lastCases_last, affScalar_false]; ring
  | cast j => simp only [pt1, Fin.lastCases_castSucc, affScalar_false]; ring

theorem pt_transl_H {m : ℕ} (t v w' : Fin (m+1+1) → VFType (M := M)) :
    pt2 t (fun i => affScalar false (-(v i)) (w' i)) = pt2 (pt2 t v) w' := by
  funext k
  rw [pt2_eq, pt2_eq, pt2_eq]
  cases k using Fin.lastCases with
  | last => simp only [pt1, Fin.lastCases_last, affScalar_false]; ring
  | cast j => simp only [pt1, Fin.lastCases_castSucc, affScalar_false]; ring

/-- **Exchanging the blocks of `Φ` and translating the inner block by the outer one gives `Ψ`**, slice by
slice. -/
theorem fixTail_Phi_swap_transl {m : ℕ} (F G H : S.Fn (m+1)) (t v : Fin (m+1+1) → VFType (M := M)) :
    (fixTail (S.extendVF t) ((PhiFn S F G H t).pull (permPointMap (S.extendVF t) (swapPerm m))) v).pull
        (affVFPointMap ((S.extendVF t).extendVF v) false (fun i => -(v i))
          (fun i => neg_mem_base _ ((S.extendVF t).extendVF_contains v i))) =
      fixTail (S.extendVF t) (PsiFn S F G H t) v := by
  apply Fn.ext
  intro w'
  have hU : S.Le (((S.extendVF t).extendVF v).extendVF w') :=
    Le.trans' (S.le_extendVF t) (Le.trans' ((S.extendVF t).le_extendVF v) (((S.extendVF t).extendVF v).le_extendVF w'))
  have hvU : ∀ i, (v i).val ∈ (((S.extendVF t).extendVF v).extendVF w').base.real :=
    fun i => (((S.extendVF t).extendVF v).le_extendVF w').real ((S.extendVF t).extendVF_contains v i)
  have hwU : ∀ i, (w' i).val ∈ (((S.extendVF t).extendVF v).extendVF w').base.real :=
    ((S.extendVF t).extendVF v).extendVF_contains w'
  have htU : ∀ i, (t i).val ∈ (((S.extendVF t).extendVF v).extendVF w').base.real := fun i =>
    (((S.extendVF t).extendVF v).le_extendVF w').real (((S.extendVF t).le_extendVF v).real (S.extendVF_contains t i))
  have huU : ∀ i, ((fun i => affScalar false (-(v i)) (w' i)) i).val ∈ (((S.extendVF t).extendVF v).extendVF w').base.real :=
    fun i => affScalar_mem false (neg_mem_base _ (hvU i)) (hwU i)
  have a1 : (S.extendVF (pt1 v)).Le (((S.extendVF t).extendVF v).extendVF w') := le_extendVF_of_le hU _ (pt1_mem v hvU)
  have a2 : (S.extendVF (pt1 w')).Le (((S.extendVF t).extendVF v).extendVF w') := le_extendVF_of_le hU _ (pt1_mem w' hwU)
  have a3 : (S.extendVF (pt2 (pt2 t v) w')).Le (((S.extendVF t).extendVF v).extendVF w') :=
    le_extendVF_of_le hU _ (pt2_mem _ w' (pt2_mem t v htU hvU) hwU)
  have a2' : (S.extendVF (pt2 (pt1 (fun i => affScalar false (-(v i)) (w' i))) v)).Le
      (((S.extendVF t).extendVF v).extendVF w') := le_extendVF_of_le hU _ (pt2_mem _ v (pt1_mem _ huU) hvU)
  have a3' : (S.extendVF (pt2 t (fun i => affScalar false (-(v i)) (w' i)))).Le
      (((S.extendVF t).extendVF v).extendVF w') := le_extendVF_of_le hU _ (pt2_mem t _ htU huU)
  -- the left-hand side
  have hTu : (S.extendVF t).Le (((S.extendVF t).extendVF v).extendVF (fun i => affScalar false (-(v i)) (w' i))) :=
    Le.trans' ((S.extendVF t).le_extendVF v) (((S.extendVF t).extendVF v).le_extendVF _)
  have P1 := appendPt_le hTu (appendArity (m+1) (m+1)) (fun i => affScalar false (-(v i)) (w' i)) v
    (((S.extendVF t).extendVF v).extendVF_contains _)
    (fun i => (((S.extendVF t).extendVF v).le_extendVF _).real ((S.extendVF t).extendVF_contains v i))
  have hTw : (S.extendVF t).Le (((S.extendVF t).extendVF v).extendVF w') :=
    Le.trans' ((S.extendVF t).le_extendVF v) (((S.extendVF t).extendVF v).le_extendVF w')
  have P2 := appendPt_le hTw (appendArity (m+1) (m+1)) w' v hwU hvU
  have X : ((S.extendVF t).extendVF (appendPt (appendArity (m+1) (m+1)) v (fun i => affScalar false (-(v i)) (w' i)))).Le
      (((S.extendVF t).extendVF v).extendVF w') :=
    appendPt_le hTw _ v _ hvU huU
  have l1 := Fn.value_pull (affVFPointMap ((S.extendVF t).extendVF v) false (fun i => -(v i))
      (fun i => neg_mem_base _ ((S.extendVF t).extendVF_contains v i)))
    (fixTail (S.extendVF t) ((PhiFn S F G H t).pull (permPointMap (S.extendVF t) (swapPerm m))) v) w'
  have l2 := fixTail_value ((PhiFn S F G H t).pull (permPointMap (S.extendVF t) (swapPerm m))) v
    (fun i => affScalar false (-(v i)) (w' i)) P1
  have l3 := Fn.value_pull (permPointMap (S.extendVF t) (swapPerm m)) (PhiFn S F G H t)
    (appendPt (appendArity (m+1) (m+1)) (fun i => affScalar false (-(v i)) (w' i)) v)
  have l4 := PhiFn_value F G H t v (fun i => affScalar false (-(v i)) (w' i)) X a1 a2' a3'
  have r1 := fixTail_value (PsiFn S F G H t) v w' P2
  have r2 := PsiFn_value F G H t w' v P2 a1 a2 a3
  refine l1.trans ((congrArg _ l2).trans ?_)
  refine Eq.trans ?_ r1.symm
  refine Eq.trans ?_ r2.symm
  refine (congrArg _ (congrArg _ l3)).trans ?_
  refine (krcExt_comp _ _ _).trans ((krcExt_comp _ _ _).trans ?_)
  refine (krcExt_value_congr (S.extendVF t) (PhiFn S F G H t) (swap_append (fun i => affScalar false (-(v i)) (w' i)) v) _ X).trans ?_
  refine l4.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_)
  · exact krcExt_value_congr S G (pt_transl_G v w') a2' a2
  · exact krcExt_value_congr S H (pt_transl_H t v w') a3' a3

/-- **`∫ Φ = ∫ Ψ`** over `S⟨t⟩` (exchange of the blocks, then a translation over `S⟨t, v⟩`). -/
theorem integral_Phi_eq_Psi {m : ℕ} (F G H : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    (PhiFn S F G H t).integral = (PsiFn S F G H t).integral := by
  have hII : Fn.headIntegralIter ((m+1)+1) ((PhiFn S F G H t).pull (permPointMap (S.extendVF t) (swapPerm m))) =
      Fn.headIntegralIter ((m+1)+1) (PsiFn S F G H t) := by
    apply Fn.ext
    intro v
    calc (Fn.headIntegralIter ((m+1)+1) ((PhiFn S F G H t).pull (permPointMap (S.extendVF t) (swapPerm m)))).value v
        = (fixTail (S.extendVF t) ((PhiFn S F G H t).pull (permPointMap (S.extendVF t) (swapPerm m))) v).integral :=
          headIntegralIter_value (m+1) _ v
      _ = ((fixTail (S.extendVF t) ((PhiFn S F G H t).pull (permPointMap (S.extendVF t) (swapPerm m))) v).pull
            (affVFPointMap ((S.extendVF t).extendVF v) false (fun i => -(v i))
              (fun i => neg_mem_base _ ((S.extendVF t).extendVF_contains v i)))).integral :=
          (integral_pull_aff _ false _ _ _).symm
      _ = (fixTail (S.extendVF t) (PsiFn S F G H t) v).integral := congrArg _ (fixTail_Phi_swap_transl F G H t v)
      _ = _ := (headIntegralIter_value (m+1) _ v).symm
  calc (PhiFn S F G H t).integral
      = ((PhiFn S F G H t).pull (permPointMap (S.extendVF t) (swapPerm m))).integral := (integral_pull_perm _ _ _).symm
    _ = (Fn.headIntegralIter ((m+1)+1) ((PhiFn S F G H t).pull (permPointMap (S.extendVF t) (swapPerm m)))).integral :=
        (Fn.integral_headIntegralIter _ _).symm
    _ = (Fn.headIntegralIter ((m+1)+1) (PsiFn S F G H t)).integral := congrArg _ hII
    _ = _ := Fn.integral_headIntegralIter _ _

/-- **The convolution of integrable functions is associative** (Proposition 3.16), already on
representatives: `(F * G) * H = F * (G * H)`. -/
theorem convRep_assoc {m : ℕ} (F G H : S.Fn (m+1)) :
    convRep S (convRep S F G) H = convRep S F (convRep S G H) := by
  have h : Fn.headIntegralIter ((m+1)+1) (convK S (convRep S F G) H) =
      Fn.headIntegralIter ((m+1)+1) (convK S F (convRep S G H)) := by
    apply Fn.ext
    intro t
    calc (Fn.headIntegralIter ((m+1)+1) (convK S (convRep S F G) H)).value t
        = (fixTail S (convK S (convRep S F G) H) t).integral := headIntegralIter_value (m+1) _ t
      _ = ((S.extendVF t).q • Fn.headIntegralIter ((m+1)+1) (PhiFn S F G H t)).integral :=
          congrArg _ (fixTail_convK_convRep_left F G H t)
      _ = (S.extendVF t).q * (PhiFn S F G H t).integral :=
          (Fn.integral_smul _ _).trans (congrArg (_ * ·) (Fn.integral_headIntegralIter _ _))
      _ = (S.extendVF t).q * (PsiFn S F G H t).integral := congrArg (_ * ·) (integral_Phi_eq_Psi F G H t)
      _ = ((S.extendVF t).q • Fn.headIntegralIter ((m+1)+1) (PsiFn S F G H t)).integral :=
          ((Fn.integral_smul _ _).trans (congrArg (_ * ·) (Fn.integral_headIntegralIter _ _))).symm
      _ = (fixTail S (convK S F (convRep S G H)) t).integral :=
          congrArg _ (fixTail_convK_convRep_right F G H t).symm
      _ = _ := (headIntegralIter_value (m+1) _ t).symm
  show S.q • Fn.headIntegralIter ((m+1)+1) (convK S (convRep S F G) H) =
    S.q • Fn.headIntegralIter ((m+1)+1) (convK S F (convRep S G H))
  rw [h]

theorem convIfn_assoc {m : ℕ} (f g h : Ifn S m) :
    convIfn S m (convIfn S m f g) h = convIfn S m f (convIfn S m g h) :=
  Submodule.Quotient.induction_on _ f fun F => Submodule.Quotient.induction_on _ g fun G =>
    Submodule.Quotient.induction_on _ h fun H =>
      congrArg (Submodule.Quotient.mk (p := oInvSubmodule S m))
        (Subtype.ext (convRep_assoc (F : S.Fn (m+1)) G H))

end FourierSection3
