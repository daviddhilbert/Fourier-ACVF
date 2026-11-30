import FourierSection3.KCCLinear

/-!
# Slices at a trailing block of coordinates (Fubini for head integrals)

For `K` on `VF^{j+1} × VF^{P+1}` (`K : S.Fn (P + (j+1))`, head block first) and a point `t` of
`VF^{P+1}`, the slice `K(·, t)` over `S⟨t⟩` is the pull-back of the base change of `K` along
`z ↦ (z, t)` (`fixTail`). Then `(headIntegralIter (j+1) K)(t) = ∫ K(·, t)` (`headIntegralIter_value`).
This generalizes `lebIter_value_eq` (the case `P = 0`).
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

/-- `(z, t)` as a point of `Fin N` (`N = J + Q`): the first `J` coordinates from `z`, the rest from `t`. -/
def appendPt {J Q N : ℕ} (h : J + Q = N) (z : Fin J → VFType (M := M)) (t : Fin Q → VFType (M := M)) :
    Fin N → VFType (M := M) :=
  fun i => if hi : i.val < J then z ⟨i.val, hi⟩ else t ⟨i.val - J, by omega⟩

section PointMaps

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

variable {a : ℕ}

def appendCodes {J Q N : ℕ} (h : J + Q = N) (t : Fin Q → VFType (M := M)) (z : Fin J ⊕ Fin a → M) :
    Fin N ⊕ Fin a → M :=
  Sum.elim (fun i => if hi : i.val < J then z (.inl ⟨i.val, hi⟩) else (t ⟨i.val - J, by omega⟩).val)
    (fun l => z (.inr l))

def appendMap {J Q N : ℕ} (h : J + Q = N) (t : Fin Q → VFType (M := M)) (Sx : Set M)
    (ht : ∀ i, (t i).val ∈ Sx) :
    Map (PresentedSet.univ (pointSpace (M := M) J a) Sx) (PresentedSet.univ (pointSpace (M := M) N a) Sx) :=
  Map.ofCodes _
    (fun q => (appendPt h (fun i => (show VF (M := M) from q.1 i)) t, q.2))
    (appendCodes h t)
    (by
      intro i
      cases i with
      | inl i =>
        by_cases hi : i.val < J
        · simp only [appendCodes, Sum.elim_inl, dif_pos hi]
          exact rawProj (α := Fin J ⊕ Fin a) Sx (Sum.inl ⟨i.val, hi⟩)
        · simp only [appendCodes, Sum.elim_inl, dif_neg hi]
          exact RawFun.const' (ht _)
      | inr i => exact rawProj (α := Fin J ⊕ Fin a) Sx (Sum.inr i))
    (by
      intro q
      refine ⟨fun i => ?_, fun i => q.property.2 i⟩
      by_cases hi : i.val < J
      · simp only [appendCodes, Sum.elim_inl, Function.comp_apply, dif_pos hi]
        exact q.property.1 _
      · simp only [appendCodes, Sum.elim_inl, Function.comp_apply, dif_neg hi]
        exact (t _).property)
    (by
      intro q
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      by_cases hi : i.val < J
      · simp [appendCodes, appendPt, hi]
      · simp [appendCodes, appendPt, hi])

end PointMaps

variable (S : Setting M)

/-- **`z ↦ (z, t)`** as a VF point map, `t` a tuple of points of the base. -/
def appendPointMap {j N : ℕ} {Q : ℕ} (h : (j+1) + Q = N + 1) (t : Fin Q → VFType (M := M))
    (ht : ∀ i, (t i).val ∈ S.base.real) : S.VFPointMap j N where
  toFun z := appendPt h z t
  map _ := appendMap h t S.base.real ht
  map_val _ _ := rfl
  mem z i := by
    by_cases hi : i.val < j+1
    · simp only [appendPt, dif_pos hi]; exact S.extendVF_contains z _
    · simp only [appendPt, dif_neg hi]; exact (S.le_extendVF z).real (ht _)

theorem appendArity (P j : ℕ) : (j+1) + (P+1) = (P + (j+1)) + 1 := by omega

/-- **The slice `K(·, t)`** of `K` on `VF^{j+1} × VF^{P+1}`, a function on `VF^{j+1}` over `S⟨t⟩`. -/
def fixTail {P j : ℕ} (K : S.Fn (P + (j+1))) (t : Fin (P+1) → VFType (M := M)) : (S.extendVF t).Fn j :=
  (baseChangeFn (S.le_extendVF t) K).pull
    (appendPointMap (S.extendVF t) (appendArity P j) t (S.extendVF_contains t))

variable {S}

theorem fixTail_value {P j : ℕ} (K : S.Fn (P + (j+1))) (t : Fin (P+1) → VFType (M := M))
    (z : Fin (j+1) → VFType (M := M))
    (h : (S.extendVF (appendPt (appendArity P j) z t)).Le ((S.extendVF t).extendVF z)) :
    (fixTail S K t).value z = krcExt h (K.value (appendPt (appendArity P j) z t)) :=
  (Fn.value_pull _ _ z).trans ((congrArg _ (value_baseChangeFn _ _ _)).trans (krcExt_comp _ _ _))

theorem appendPt_le {U : Setting M} (hSU : S.Le U) {J Q N : ℕ} (h : J + Q = N) (z : Fin J → VFType (M := M))
    (t : Fin Q → VFType (M := M)) (hz : ∀ i, (z i).val ∈ U.base.real) (ht : ∀ i, (t i).val ∈ U.base.real) :
    (S.extendVF (appendPt h z t)).Le U :=
  le_extendVF_of_le hSU _ (fun i => by
    by_cases hi : i.val < J
    · simp only [appendPt, dif_pos hi]; exact hz _
    · simp only [appendPt, dif_neg hi]; exact ht _)

theorem cons_eq_appendPt {P : ℕ} (y : Fin (0+1) → VFType (M := M)) (t : Fin (P+1) → VFType (M := M)) :
    (Fin.cons (y 0) t : Fin (P+1+1) → VFType (M := M)) = appendPt (appendArity P 0) y t := by
  funext i
  cases i using Fin.cases with
  | zero => simp [appendPt]
  | succ k =>
    have hk : ¬ (k.succ.val < 0 + 1) := by simp [Fin.val_succ]
    simp only [appendPt, dif_neg hk, Fin.cons_succ]
    congr 1

theorem appendPt_cons {P j : ℕ} (b : VFType (M := M)) (x : Fin (j+1) → VFType (M := M)) (t : Fin (P+1) → VFType (M := M)) :
    appendPt (appendArity P (j+1)) (Fin.cons b x : Fin (j+1+1) → VFType (M := M)) t =
      (Fin.cons b (appendPt (appendArity P j) x t) : Fin (P + (j+1) + 1 + 1) → VFType (M := M)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [appendPt]
  | succ k =>
    rw [Fin.cons_succ]
    by_cases hk : k.val < j + 1
    · have hk' : k.succ.val < j + 1 + 1 := by simp [Fin.val_succ]; omega
      simp only [appendPt, dif_pos hk, dif_pos hk']
      have : (⟨k.succ.val, hk'⟩ : Fin (j+1+1)) = Fin.succ ⟨k.val, hk⟩ := by ext; simp [Fin.val_succ]
      rw [this, Fin.cons_succ]
    · have hk' : ¬ k.succ.val < j + 1 + 1 := by simp [Fin.val_succ]; omega
      simp only [appendPt, dif_neg hk, dif_neg hk']
      congr 1
      ext
      simp [Fin.val_succ]

theorem fibre_eq_fixTail {P : ℕ} (K : S.Fn (P + (0+1))) (t : Fin (P+1) → VFType (M := M)) :
    K.fibre t = fixTail S K t := by
  apply Fn.ext
  intro y
  have hSy : S.Le ((S.extendVF t).extendVF y) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF y)
  have Q := appendPt_le hSy (appendArity P 0) y t ((S.extendVF t).extendVF_contains y)
    (fun i => ((S.extendVF t).le_extendVF y).real (S.extendVF_contains t i))
  have h1 := fibre_value_eq_krcExt K t y
  have h3 := fixTail_value K t y Q
  have h2 := krcExt_value_congr S K (cons_eq_appendPt y t) (le_of_eq' ((S.extendVF_cons t y).symm)) Q
  exact h1.trans (h2.trans h3.symm)

/-- **The slice of a head integral is the head integral of the slice.** -/
theorem headIntegral_fixTail {P j : ℕ} (K : S.Fn (P + (j+1+1))) (t : Fin (P+1) → VFType (M := M)) :
    fixTail S (Fn.headIntegral K) t = Fn.headIntegral (fixTail S K t) := by
  apply Fn.ext
  intro x
  have hSx : S.Le ((S.extendVF t).extendVF x) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF x)
  have hxt : ∀ i, (t i).val ∈ ((S.extendVF t).extendVF x).base.real :=
    fun i => ((S.extendVF t).le_extendVF x).real (S.extendVF_contains t i)
  have P1 := appendPt_le hSx (appendArity P j) x t ((S.extendVF t).extendVF_contains x) hxt
  have hfib : (fixTail S K t).fibre x = baseChangeFn P1 (K.fibre (appendPt (appendArity P j) x t)) := by
    apply Fn.ext
    intro y
    have Q : (S.extendVF (appendPt (appendArity P (j+1)) (Fin.cons (y 0) x) t)).Le
        ((S.extendVF t).extendVF (Fin.cons (y 0) x)) :=
      appendPt_le (Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF _)) _ _ t
        ((S.extendVF t).extendVF_contains _) (fun i => ((S.extendVF t).le_extendVF _).real (S.extendVF_contains t i))
    have a1 := fibre_value_eq_krcExt (fixTail S K t) x y
    have a2 := fixTail_value K t (Fin.cons (y 0) x) Q
    have a3 := krcExt_comp Q (le_of_eq' ((S.extendVF t).extendVF_cons x y).symm)
      (K.value (appendPt (appendArity P (j+1)) (Fin.cons (y 0) x) t))
    have a4 := krcExt_value_congr S K (appendPt_cons (y 0) x t)
      (Le.trans' Q (le_of_eq' ((S.extendVF t).extendVF_cons x y).symm))
      (Le.trans' (le_of_eq' (S.extendVF_cons (appendPt (appendArity P j) x t) y).symm) (extendVF_mono P1 y))
    have a5 := krcExt_comp (le_of_eq' (S.extendVF_cons (appendPt (appendArity P j) x t) y).symm) (extendVF_mono P1 y)
      (K.value (Fin.cons (y 0) (appendPt (appendArity P j) x t)))
    have a6 := fibre_value_eq_krcExt K (appendPt (appendArity P j) x t) y
    have a7 := value_baseChangeFn P1 (K.fibre (appendPt (appendArity P j) x t)) y
    exact a1.trans ((congrArg (krcExt (le_of_eq' ((S.extendVF t).extendVF_cons x y).symm)) a2).trans
      (a3.trans (a4.trans (a5.symm.trans ((congrArg (krcExt (extendVF_mono P1 y)) a6.symm).trans a7.symm)))))
  calc (fixTail S (Fn.headIntegral K) t).value x
      = krcExt P1 ((Fn.headIntegral K).value (appendPt (appendArity P j) x t)) := fixTail_value _ t x P1
    _ = krcExt P1 ((K.fibre (appendPt (appendArity P j) x t)).integral) := congrArg _ (Fn.value_headIntegral K _)
    _ = (baseChangeFn P1 (K.fibre (appendPt (appendArity P j) x t))).integral := (integral_baseChangeFn P1 _).symm
    _ = ((fixTail S K t).fibre x).integral := congrArg _ hfib.symm
    _ = _ := (Fn.value_headIntegral _ x).symm

/-- **Fubini for head integrals**: `(headIntegralIter (j+1) K)(t) = ∫ K(·, t)` over `S⟨t⟩`. -/
theorem headIntegralIter_value {P : ℕ} : ∀ (j : ℕ) {T : Setting M} (K : T.Fn (P + (j+1))) (t : Fin (P+1) → VFType (M := M)),
    (Fn.headIntegralIter (j+1) K).value t = (fixTail T K t).integral
  | 0, _, K, t => (Fn.value_headIntegral K t).trans (congrArg Fn.integral (fibre_eq_fixTail K t))
  | j+1, _, K, t => (headIntegralIter_value j (Fn.headIntegral K) t).trans
      ((congrArg Fn.integral (headIntegral_fixTail K t)).trans (Fn.integral_headIntegral _))

end FourierSection3
