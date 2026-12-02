import FourierSection5.RegularCoherence

/-!
# Products, values and equivalence of representatives

* `AlmostIntRep.mulRep`, `valK_mulRep`: the pointwise product (Section 4's `mulRep`) of almost integrable
  representatives is almost integrable, and its value at a point is the product of the values in `KCC`.
* `lastInv_sub_of_valK`, `integralIfn_congr`: representatives with the same value in `KCC` at every point
  (over `S⟨a⟩`) are equivalent, and have the same integral.
* `valK_restrA`: the value of `𝟙_A g`.
* `mulRep_const_eq_actRep`: the product with a function of `d` alone is Section 3's action of `KCC`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3 FourierSection4

namespace FourierSection5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {m : ℕ}

/-! ### Products -/

theorem almostIntRep_mulRep {T : Setting M} {P Q : T.Fn (m+1)} (hP : AlmostIntRep T P) (hQ : AlmostIntRep T Q) :
    AlmostIntRep T (FourierSection4.mulRep T P Q) := by
  refine ⟨LastInv.mulRep_right P hQ.1, fun δ => ?_⟩
  obtain ⟨ε₁, h₁⟩ := hP.2 δ
  obtain ⟨ε₂, h₂⟩ := hQ.2 δ
  obtain ⟨ε, hε⟩ := FourierSection3.exists_gamma_lt T (min ε₁.val ε₂.val)
  refine ⟨ε, fun z hz hl => ?_⟩
  have hv : (Fn.headIntegral (mulK T P Q)).value z = 0 := by
    refine Fn.headIntegral_vanish (fun t : Fin (m+1+1) → VFType (M := M) =>
      (∀ i : Fin (m+1), δ.val < vval (t i.castSucc)) ∧ ¬ ε.val < vval (t (Fin.last (m+1))))
      (mulK T P Q) (fun w hw => ?_) z ⟨hz, hl⟩
    refine (mulK_value P Q w).trans ?_
    have hx : ∀ i : Fin (m+1), δ.val < vval (w i.castSucc.succ) := fun i => by
      have := hw.1 i; rwa [Fin.tail] at this
    by_cases hP0 : P.value ((pairPM T m).toFun w) = 0
    · rw [hP0, map_zero, zero_mul]
    · have hy : ε₁.val < vval (w 0) := by
        by_contra hc
        exact hP0 (h₁ _ (fun i => by rw [pairPM_castSucc]; exact hx i) (by rw [pairPM_last]; exact hc))
      have hQ0 : Q.value ((shiftPointMap T m).toFun w) = 0 := by
        apply h₂ _ (fun i => by rw [shiftPointMap_castSucc]; exact hx i)
        intro hlt
        apply hw.2
        rw [shiftPointMap_last] at hlt
        have e : (Fin.tail w) (Fin.last (m+1)) = (w (Fin.last (m+2)) - w 0) + w 0 := by
          show w (Fin.last (m+1)).succ = _
          rw [show (Fin.last (m+1)).succ = Fin.last (m+2) from rfl]; ring
        rw [e]
        exact lt_of_lt_of_le hε (le_vval_add (le_trans (min_le_right _ _) (le_of_lt hlt))
          (le_trans (min_le_left _ _) (le_of_lt hy)))
      exact (congrArg (_ * ·) ((congrArg (krcExt _) hQ0).trans (map_zero _))).trans (mul_zero _)
  exact (mulRep_value P Q z).trans ((congrArg (_ * ·) hv).trans (mul_zero _))

/-- **The value of a product is the product of the values.** -/
theorem valK_mulRep {T : Setting M} {P Q : T.Fn (m+1)} (hP : AlmostIntRep T P) (hQ : AlmostIntRep T Q)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) :
    valK T (almostIntRep_mulRep hP hQ) a ha = valK T hP a ha * valK T hQ a ha := by
  have e : (⟨valueAt T a ha (FourierSection4.mulRep T P Q), valueAt_mem_of_almost (almostIntRep_mulRep hP hQ) a ha⟩ :
      fnbOmega T) = mulBil T ⟨valueAt T a ha P, valueAt_mem_of_almost hP a ha⟩
        ⟨valueAt T a ha Q, valueAt_mem_of_almost hQ a ha⟩ :=
    Subtype.ext ((valueAt_mulRep a ha P Q).trans
      (mulBil_apply T ⟨valueAt T a ha P, valueAt_mem_of_almost hP a ha⟩ ⟨valueAt T a ha Q, valueAt_mem_of_almost hQ a ha⟩).symm)
  exact (congrArg (kccMk T) e).trans (kccMk_mul T _ _).symm

/-! ### Equivalence from the values -/

theorem valueAt_sub' {T : Setting M} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (F G : T.Fn (m+1)) : valueAt T a ha (F - G) = valueAt T a ha F - valueAt T a ha G :=
  pull_sub' _ F G

/-- **Representatives with equal values at every point are equivalent.** -/
theorem lastInv_sub_of_valK {S : Setting M} {G G' : S.Fn (m+1)} (hG : AlmostIntRep S G) (hG' : AlmostIntRep S G')
    (h : ∀ a : Fin (m+1) → VFType (M := M),
      valK (S.extendVF a) (hG.baseChange (S.le_extendVF a)) a (S.extendVF_contains a) =
        valK (S.extendVF a) (hG'.baseChange (S.le_extendVF a)) a (S.extendVF_contains a)) :
    LastInv S OOset (G - G') := by
  refine lastInv_of_slices (G - G') (fun a => ?_)
  have e := (kccMk_eq_iff _ _ _).mp (h a)
  have e2 : valueAt (S.extendVF a) a (S.extendVF_contains a) (baseChangeFn (S.le_extendVF a) (G - G')) =
      valueAt (S.extendVF a) a (S.extendVF_contains a) (baseChangeFn (S.le_extendVF a) G) -
        valueAt (S.extendVF a) a (S.extendVF_contains a) (baseChangeFn (S.le_extendVF a) G') := by
    rw [baseChangeFn_sub']; exact valueAt_sub' a _ _ _
  rw [e2]
  exact e.1

/-- **Equivalent integrable representatives have the same integral.** -/
theorem integralIfn_congr {T : Setting M} {G G' : T.Fn (m+1)} (hG : G ∈ intRepSubmodule T m)
    (hG' : G' ∈ intRepSubmodule T m) (h : LastInv T OOset (G - G')) :
    integralIfn (S := T) m (Submodule.Quotient.mk ⟨G, hG⟩) = integralIfn (S := T) m (Submodule.Quotient.mk ⟨G', hG'⟩) :=
  congrArg _ ((Submodule.Quotient.eq _).mpr h)

/-! ### Values of `𝟙_A g` -/

theorem valueAt_restrA_mem {T : Setting M} (A : VFSet T m) (G : T.Fn (m+1)) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) (hA : a ∈ A.carrier) :
    valueAt T a ha (restrA T A G) = valueAt T a ha G := by
  apply Fn.ext
  intro d
  have hsel : (selInit T m).toFun ((prependPM T a ha).toFun d) ∈ A.carrier := by
    have e : (selInit T m).toFun ((prependPM T a ha).toFun d) = a := funext fun i => prependPM_castSucc a ha d i
    rw [e]; exact hA
  have e : (if (selInit T m).toFun ((prependPM T a ha).toFun d) ∈ A.carrier then
      (1 : (T.extendVF ((prependPM T a ha).toFun d)).KRC) else 0) = 1 := if_pos hsel
  refine (Fn.value_pull _ _ d).trans (Eq.trans ?_ (Fn.value_pull _ _ d).symm)
  refine congrArg _ ((restrA_value _ _ _).trans ?_)
  simp only [e, one_mul]

theorem valueAt_restrA_not_mem {T : Setting M} (A : VFSet T m) (G : T.Fn (m+1)) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) (hA : a ∉ A.carrier) :
    valueAt T a ha (restrA T A G) = 0 := by
  apply Fn.ext
  intro d
  have hsel : (selInit T m).toFun ((prependPM T a ha).toFun d) ∉ A.carrier := by
    have e : (selInit T m).toFun ((prependPM T a ha).toFun d) = a := funext fun i => prependPM_castSucc a ha d i
    rw [e]; exact hA
  refine (Fn.value_pull _ _ d).trans (Eq.trans ?_ (Fn.value_zero d).symm)
  rw [restrA_value_eq_zero G hsel, map_zero]

theorem AlmostIntRep.restrA {T : Setting M} {G : T.Fn (m+1)} (hG : AlmostIntRep T G) (A : VFSet T m) :
    AlmostIntRep T (restrA T A G) := by
  refine ⟨LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) hG.1, fun δ => ?_⟩
  obtain ⟨ε, hε⟩ := hG.2 δ
  refine ⟨ε, fun z hz hl => ?_⟩
  rw [restrA_value, hε z hz hl, mul_zero]

theorem valK_restrA_mem {T : Setting M} {G : T.Fn (m+1)} (hG : AlmostIntRep T G) (A : VFSet T m)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) (hA : a ∈ A.carrier) :
    valK T (hG.restrA A) a ha = valK T hG a ha :=
  congrArg (kccMk T) (Subtype.ext (valueAt_restrA_mem A G a ha hA))

theorem valK_restrA_not_mem {T : Setting M} {G : T.Fn (m+1)} (hG : AlmostIntRep T G) (A : VFSet T m)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) (hA : a ∉ A.carrier) :
    valK T (hG.restrA A) a ha = 0 :=
  (congrArg (kccMk T) (Subtype.ext (valueAt_restrA_not_mem A G a ha hA))).trans (map_zero _)

/-! ### Products with functions of `d` alone -/

theorem mulRep_const_eq_actRep {T : Setting M} (c : T.Fn 0) (Q : T.Fn (m+1)) :
    FourierSection4.mulRep T (c.pull (projLast T m)) Q = actRep T c Q := by
  unfold FourierSection4.mulRep actRep mulK actG
  congr 2
  congr 1
  exact pull_pull_eq' c (projLast T m) (pairPM T m) (headProj T m) (fun z => funext fun _ => pairPM_last (S := T) z)

end FourierSection5
