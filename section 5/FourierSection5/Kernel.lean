import FourierSection5.Basic

/-!
# Integral kernels: values of `x ↦ ∫_y K(y, x)` at points

For `K` on `VF^{m+1} × VF^{m+1} × VF` over a setting `U` (points `(y, a, d)`, the block `y` first), the
function `R = ∫_y K(y, -)` on `VF^{m+1} × VF` is `headIntegralIter (m+1) K`. Over a setting `T ≥ U` and a
point `a` definable over `T`, the slice `(y, d) ↦ K(y, a, d)` is `kslice T h K a` (the pull-back of the base
change of `K` along `(y, d) ↦ (y, a, d)`), and

`(d ↦ R(a, d)) = leb(kslice T h K a)` as functions over `T` (`valueAt_headIntegralIter`).

So the value `R(a) ∈ KCC_T` is the integral over `T` of the slice (`valK_headIntegralIter`).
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

/-- The terms of `(y, d) ↦ (y, a, d)`. -/
def kinsTm (a : Fin (m+1) → VFType (M := M)) : Fin ((m+1) + (m+1) + 1) → PTm M (m+1+1) := fun k =>
  if h : k.val < m+1 then PTm.proj ⟨k.val, by omega⟩
  else if h2 : k.val < (m+1) + (m+1) then PTm.const (a ⟨k.val - (m+1), by omega⟩)
  else PTm.proj (Fin.last (m+1))

theorem kinsTm_base {Sx : Set M} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ Sx) :
    ∀ k, (kinsTm a k).Base Sx := by
  intro k
  unfold kinsTm
  split_ifs
  · exact trivial
  · exact ha _
  · exact trivial

/-- **`(y, d) ↦ (y, a, d)`**, `a` definable over `T`. -/
def kinsPM (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) :
    T.VFPointMap (m+1) ((m+1) + (m+1)) :=
  ptmPointMap T (kinsTm a) (kinsTm_base a ha)

/-- **The slice `(y, d) ↦ K(y, a, d)`** over `T`. -/
def kslice {U T : Setting M} (h : U.Le T) (K : U.Fn ((m+1) + (m+1))) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) : T.Fn (m+1) :=
  (baseChangeFn h K).pull (kinsPM T a ha)

/-- The point `(y, t)` of `appendPt` is the image of `w = (y, d)` under `kinsPM` when `t = (a, d)`. -/
theorem appendPt_eq_ins (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (y : Fin (m+1) → VFType (M := M)) (w t : Fin (m+1+1) → VFType (M := M))
    (hy : ∀ i, w i.castSucc = y i) (hw : w (Fin.last _) = t (Fin.last _)) (ht : ∀ i, t i.castSucc = a i) :
    appendPt (appendArity (m+1) m) y t = (kinsPM T a ha).toFun w := by
  funext k
  rw [kinsPM, ptmPointMap_apply]
  unfold appendPt kinsTm
  by_cases h1 : k.val < m+1
  · rw [dif_pos h1, dif_pos h1]
    exact (hy ⟨k.val, h1⟩).symm
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : k.val < (m+1) + (m+1)
    · rw [dif_pos h2]
      have e : (⟨k.val - (m+1), by omega⟩ : Fin (m+1+1)) = Fin.castSucc ⟨k.val - (m+1), by omega⟩ := rfl
      rw [e, ht]
      rfl
    · rw [dif_neg h2]
      have e : (⟨k.val - (m+1), by omega⟩ : Fin (m+1+1)) = Fin.last (m+1) := Fin.ext (by
        have := k.isLt; simp only [Fin.val_last]; omega)
      rw [e, ← hw]
      rfl

variable {U : Setting M}

/-- **`d ↦ R(a, d)` is `leb` of the slice**, `R = ∫_y K(y, -)`. -/
theorem valueAt_headIntegralIter {T : Setting M} (h : U.Le T) (K : U.Fn ((m+1) + (m+1)))
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) :
    valueAt T a ha (baseChangeFn h (Fn.headIntegralIter (m+1) K)) = lebIter (m+1) (kslice h K a ha) := by
  apply Fn.ext
  intro d
  have ht1' : ∀ i, (prependPM T a ha).toFun d i.castSucc = a i := fun i => prependPM_castSucc a ha d i
  have ht2' : (prependPM T a ha).toFun d (Fin.last _) = d 0 := prependPM_last a ha d
  have htT : ∀ i, ((prependPM T a ha).toFun d i).val ∈ (T.extendVF d).base.real := fun i => by
    cases i using Fin.lastCases with
    | last => rw [ht2']; exact T.extendVF_contains d 0
    | cast i => rw [ht1']; exact (T.le_extendVF d).real (ha i)
  have hUt : (U.extendVF ((prependPM T a ha).toFun d)).Le (T.extendVF d) :=
    le_extendVF_of_le (FourierSection3.Le.trans' h (T.le_extendVF d)) _ htT
  -- the left side
  have L : (valueAt T a ha (baseChangeFn h (Fn.headIntegralIter (m+1) K))).value d =
      (baseChangeFn hUt (fixTail U K ((prependPM T a ha).toFun d))).integral :=
    (Fn.value_pull _ _ d).trans ((congrArg _ (value_baseChangeFn h _ _)).trans ((krcExt_comp _ _ _).trans
      ((congrArg _ (headIntegralIter_value m K _)).trans (integral_baseChangeFn hUt _).symm)))
  rw [L, lebIter_value_eq m (kslice h K a ha) d]
  generalize (prependPM T a ha).toFun d = t at hUt ht1' ht2'
  have ht1 := ht1'
  have ht2 := ht2'
  congr 1
  apply Fn.ext
  intro y
  have hy : ∀ i, (y i).val ∈ ((T.extendVF d).extendVF y).base.real := (T.extendVF d).extendVF_contains y
  have Q1 : (U.extendVF (appendPt (appendArity (m+1) m) y t)).Le ((U.extendVF t).extendVF y) :=
    appendPt_le (FourierSection3.Le.trans' (U.le_extendVF t) ((U.extendVF t).le_extendVF y)) _ y t
      ((U.extendVF t).extendVF_contains y) (fun i => ((U.extendVF t).le_extendVF y).real (U.extendVF_contains t i))
  have P0 : (T.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y (d 0))).Le ((T.extendVF d).extendVF y) :=
    snoc_le (FourierSection3.Le.trans' (T.le_extendVF d) ((T.extendVF d).le_extendVF y)) y (d 0) hy
      (((T.extendVF d).le_extendVF y).real (T.extendVF_contains d 0))
  have hpt : appendPt (appendArity (m+1) m) y t = (kinsPM T a ha).toFun (Fin.snoc y (d 0)) :=
    appendPt_eq_ins T a ha y _ t (fun i => Fin.snoc_castSucc (α := fun _ => VFType (M := M)) ..)
      (by rw [Fin.snoc_last, ht2]) ht1
  have Lv : (baseChangeFn hUt (fixTail U K t)).value y =
      krcExt (FourierSection3.Le.trans' Q1 (extendVF_mono hUt y)) (K.value (appendPt (appendArity (m+1) m) y t)) :=
    (value_baseChangeFn _ _ y).trans ((congrArg _ (fixTail_value K t y Q1)).trans (krcExt_comp _ _ _))
  have Rv : (fixLast T (kslice h K a ha) d).value y =
      krcExt (FourierSection3.Le.trans' (extendVF_mono h _)
        (FourierSection3.Le.trans' ((kinsPM T a ha).le _) P0))
        (K.value ((kinsPM T a ha).toFun (Fin.snoc y (d 0)))) :=
    (fixLast_value _ d y P0).trans ((congrArg _ ((Fn.value_pull _ _ _).trans
      (congrArg _ (value_baseChangeFn _ _ _)))).trans ((congrArg _ (krcExt_comp _ _ _)).trans (krcExt_comp _ _ _)))
  exact Lv.trans ((krcExt_value_congr U K hpt _ _).trans Rv.symm)

/-- **The value `R(a) ∈ KCC_T` is the integral over `T` of the slice** `(y, d) ↦ K(y, a, d)`. -/
theorem valK_headIntegralIter {T : Setting M} (h : U.Le T) (K : U.Fn ((m+1) + (m+1)))
    (hR : AlmostIntRep T (baseChangeFn h (Fn.headIntegralIter (m+1) K)))
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (hk : kslice h K a ha ∈ intRepSubmodule T m) :
    valK T hR a ha = integralIfn (S := T) m (Submodule.Quotient.mk ⟨kslice h K a ha, hk⟩) :=
  congrArg (kccMk T) (Subtype.ext (valueAt_headIntegralIter h K a ha))

end FourierSection5
