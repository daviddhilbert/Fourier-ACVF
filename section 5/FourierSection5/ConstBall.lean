import FourierSection5.Pointwise

/-!
# Integrals over a ball of a product with a function constant on the ball

* `valK_eq_of_pairConst`: if `f` is constant on `X` (Section 3's `PairConst`), its values at two points of
  `X` are equal in `KCC`.
* `baseChangeFn_restrA_ballT`, `valueAt_baseChange`: base change of `𝟙_{𝔬(a,γ)} g` and of `g(a)`.
* `intBall_mulRep_unifConst`: if `f` is uniformly constant with radius `β` (Section 4's `UnifConst`), then
  `∫_{𝔬(x, β)} f g = f(x) ∫_{𝔬(x, β)} g` in `KCC` (`KCC`-linearity of the integral, Proposition 3.9).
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

theorem prependPM_eq_snoc {T : Setting M} (x : Fin (m+1) → VFType (M := M)) (hx : ∀ i, (x i).val ∈ T.base.real)
    (d : Fin (0+1) → VFType (M := M)) :
    (prependPM T x hx).toFun d = @Fin.snoc (m+1) (fun _ => VFType (M := M)) x (d 0) := by
  funext k
  cases k using Fin.lastCases with
  | last => rw [prependPM_last, Fin.snoc_last]
  | cast i => rw [prependPM_castSucc, Fin.snoc_castSucc]

theorem valueAt_value_eq {T : Setting M} (F : T.Fn (m+1)) (x : Fin (m+1) → VFType (M := M))
    (hx : ∀ i, (x i).val ∈ T.base.real) (d : Fin (0+1) → VFType (M := M)) {U : Setting M}
    (hU : (T.extendVF d).Le U) (h2 : (T.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x (d 0))).Le U) :
    krcExt hU ((valueAt T x hx F).value d) = krcExt h2 (F.value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x (d 0))) :=
  (congrArg _ (Fn.value_pull _ _ d)).trans ((krcExt_comp _ _ _).trans
    (krcExt_value_congr T F (prependPM_eq_snoc x hx d) _ _))

/-- **Values on a set of constancy are equal.** -/
theorem valK_eq_of_pairConst {T : Setting M} {F : T.Fn (m+1)} (hF : AlmostIntRep T F)
    {X : Set (Fin (m+1) → VFType (M := M))} (hP : PairConst T F X)
    (x x' : Fin (m+1) → VFType (M := M)) (hx : ∀ i, (x i).val ∈ T.base.real) (hx' : ∀ i, (x' i).val ∈ T.base.real)
    (hxX : x ∈ X) (hx'X : x' ∈ X) : valK T hF x hx = valK T hF x' hx' := by
  unfold valK
  rw [kccMk_eq_iff]
  refine ⟨?_, Submodule.sub_mem _ (valueAt_mem_of_almost hF x hx).2 (valueAt_mem_of_almost hF x' hx').2⟩
  intro d d' e he _ hl h h'
  have hd' : d' 0 = d 0 - e := hl
  let U := T.extendVF (Fin.snoc d e)
  have hdU : (d 0).val ∈ U.base.real := snoc_left_mem' d e 0
  have heU : e.val ∈ U.base.real := snoc_right_mem' d e
  have hxU : ∀ i, (x i).val ∈ U.base.real := fun i => (T.le_extendVF _).real (hx i)
  have hx'U : ∀ i, (x' i).val ∈ U.base.real := fun i => (T.le_extendVF _).real (hx' i)
  have h₁ := snoc_le (T.le_extendVF (Fin.snoc d e)) x (d 0) hxU hdU
  have h₂ := snoc_le (T.le_extendVF (Fin.snoc d e)) x' (d 0) hx'U hdU
  have h₃ := snoc_le (T.le_extendVF (Fin.snoc d e)) x (d 0 - e) hxU (sub_mem_base _ hdU heU)
  have h₄ := snoc_le (T.le_extendVF (Fin.snoc d e)) x' (d 0 - e) hx'U (sub_mem_base _ hdU heU)
  have key := hP x hxX x' hx'X (d 0) e he U h₁ h₂ h₃ h₄
  have h₃' : (T.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x (d' 0))).Le U := by rw [hd']; exact h₃
  have h₄' : (T.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x' (d' 0))).Le U := by rw [hd']; exact h₄
  have L : krcExt h ((valueAt T x hx F - valueAt T x' hx' F).value d) =
      krcExt h₁ (F.value (Fin.snoc x (d 0))) - krcExt h₂ (F.value (Fin.snoc x' (d 0))) :=
    (congrArg _ (value_sub' T _ _ d)).trans ((map_sub _ _ _).trans
      (congrArg₂ (· - ·) (valueAt_value_eq F x hx d h h₁) (valueAt_value_eq F x' hx' d h h₂)))
  have R : krcExt h' ((valueAt T x hx F - valueAt T x' hx' F).value d') =
      krcExt h₃ (F.value (Fin.snoc x (d 0 - e))) - krcExt h₄ (F.value (Fin.snoc x' (d 0 - e))) :=
    (congrArg _ (value_sub' T _ _ d')).trans ((map_sub _ _ _).trans
      (congrArg₂ (· - ·) ((valueAt_value_eq F x hx d' h' h₃').trans
          (krcExt_value_congr T F (by rw [hd']) _ _))
        ((valueAt_value_eq F x' hx' d' h' h₄').trans (krcExt_value_congr T F (by rw [hd']) _ _))))
  exact L.trans (key.trans R.symm)

/-! ### Base change -/

theorem valueAt_baseChange {T T' : Setting M} (h : T.Le T') (F : T.Fn (m+1)) (x : Fin (m+1) → VFType (M := M))
    (hx : ∀ i, (x i).val ∈ T.base.real) :
    valueAt T' x (fun i => h.real (hx i)) (baseChangeFn h F) = baseChangeFn h (valueAt T x hx F) := by
  apply Fn.ext
  intro d
  have hP : (T.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x (d 0))).Le (T'.extendVF d) :=
    snoc_le (FourierSection3.Le.trans' h (T'.le_extendVF d)) x (d 0)
      (fun i => (T'.le_extendVF d).real (h.real (hx i))) (T'.extendVF_contains d 0)
  have h2 : (T'.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x (d 0))).Le (T'.extendVF d) :=
    snoc_le (T'.le_extendVF d) x (d 0) (fun i => (T'.le_extendVF d).real (h.real (hx i))) (T'.extendVF_contains d 0)
  have L := valueAt_value_eq (baseChangeFn h F) x (fun i => h.real (hx i)) d (FourierSection3.Le.refl' _) h2
  rw [krcExt_refl, value_baseChangeFn, krcExt_comp] at L
  refine L.trans ?_
  refine Eq.trans ?_ (value_baseChangeFn h _ d).symm
  have R := valueAt_value_eq F x hx d (extendVF_mono h d) hP
  exact R.symm

theorem baseChangeFn_restrA_ballT {T T' : Setting M} (h : T.Le T') (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (G : T.Fn (m+1)) :
    baseChangeFn h (restrA T (ballT T a ha γ hγ) G) =
      restrA T' (ballT T' a (fun i => h.real (ha i)) γ (h.gamma hγ)) (baseChangeFn h G) := by
  apply Fn.ext
  intro w
  rw [value_baseChangeFn, restrA_value, restrA_value, map_mul, krcExt_ite_one, value_baseChangeFn]
  rfl

theorem valK_congr {T : Setting M} {G G' : T.Fn (m+1)} (e : G = G') (hG : AlmostIntRep T G) (hG' : AlmostIntRep T G')
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) : valK T hG a ha = valK T hG' a ha := by
  subst e; rfl

/-! ### Functions of the last coordinate -/

theorem almostIntRep_pullLast {T : Setting M} {c : T.Fn 0} (hc : c ∈ fnbOmega T) :
    AlmostIntRep T (m := m) (c.pull (projLast T m)) := by
  refine ⟨LastInv.pullLast hc.1, fun _ => ?_⟩
  obtain ⟨γ, hγ⟩ := hc.2
  obtain ⟨ε, hε⟩ := FourierSection3.exists_gamma_lt T γ.val
  refine ⟨ε, fun z _ hl => ?_⟩
  rw [Fn.value_pull]
  by_contra hne
  have hne' : c.value ((projLast T m).toFun z) ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  have := hγ _ hne' 0
  exact hl (lt_of_lt_of_le hε this)

theorem valueAt_pullLast {T : Setting M} (c : T.Fn 0) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) : valueAt T a ha (c.pull (projLast T m)) = c := by
  apply Fn.ext
  intro d
  have hp : (projLast T m).toFun ((prependPM T a ha).toFun d) = d := funext fun i => by
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    exact prependPM_last a ha d
  exact (Fn.value_pull _ _ d).trans ((congrArg _ (Fn.value_pull _ _ _)).trans ((krcExt_comp _ _ _).trans
    ((krcExt_value_congr T c hp _ (FourierSection3.Le.refl' _)).trans (krcExt_refl _ _ _))))

/-! ### The integral over a ball of a product with a function constant on the ball -/

/-- **`∫_{𝔬(x, β)} f g = f(x) ∫_{𝔬(x, β)} g`** when `f` is uniformly constant with radius `β`. -/
theorem intBall_mulRep_unifConst {V : Setting M} {F G : V.Fn (m+1)} (hF : AlmostIntRep V F) (hG : AlmostIntRep V G)
    {β : Values.Gamma (M := M)} (hβ : β ∈ V.base.gamma) (hU : UnifConst V β hβ F)
    (x : Fin (m+1) → VFType (M := M)) (hx : ∀ i, (x i).val ∈ V.base.real) :
    intBall V (almostIntRep_mulRep hF hG) x hx β hβ = valK V hF x hx * intBall V hG x hx β hβ := by
  have hc : valueAt V x hx F ∈ fnbOmega V := valueAt_mem_of_almost hF x hx
  have hH : restrA V (ballT V x hx β hβ) G ∈ intRepSubmodule V m := restrA_ballT_mem hG x hx β hβ
  have hR : valK V hF x hx * intBall V hG x hx β hβ = integralIfn (S := V) m (Submodule.Quotient.mk
      ⟨actRep V (valueAt V x hx F) (restrA V (ballT V x hx β hβ) G), actRep_mem hc hH⟩) := by
    exact (integralIfn_actKCC (valK V hF x hx) (Submodule.Quotient.mk ⟨_, hH⟩)).symm
  have hC : FourierSection4.mulRep V ((valueAt V x hx F).pull (projLast V m)) (restrA V (ballT V x hx β hβ) G) =
      actRep V (valueAt V x hx F) (restrA V (ballT V x hx β hβ) G) := mulRep_const_eq_actRep _ _
  rw [hR]
  unfold intBall
  apply integralIfn_congr
  rw [← hC]
  have hL := (almostIntRep_mulRep hF hG).restrA (ballT V x hx β hβ)
  have hRr := almostIntRep_mulRep (almostIntRep_pullLast (m := m) hc) (almostIntRep_of_mem hH)
  refine lastInv_sub_of_valK hL hRr (fun a => ?_)
  -- over `V' = V⟨a⟩`
  have hV := V.le_extendVF a
  have haV := V.extendVF_contains a
  have hxV : ∀ i, (x i).val ∈ (V.extendVF a).base.real := fun i => hV.real (hx i)
  have hF' := hF.baseChange hV
  have hG' := hG.baseChange hV
  have e1 : baseChangeFn hV (restrA V (ballT V x hx β hβ) (FourierSection4.mulRep V F G)) =
      restrA (V.extendVF a) (ballT (V.extendVF a) x hxV β (hV.gamma hβ))
        (FourierSection4.mulRep (V.extendVF a) (baseChangeFn hV F) (baseChangeFn hV G)) :=
    (baseChangeFn_restrA_ballT hV x hx β hβ _).trans (congrArg _ (baseChangeFn_mulRep hV F G))
  have e2 : baseChangeFn hV (FourierSection4.mulRep V ((valueAt V x hx F).pull (projLast V m))
        (restrA V (ballT V x hx β hβ) G)) =
      FourierSection4.mulRep (V.extendVF a) ((baseChangeFn hV (valueAt V x hx F)).pull (projLast (V.extendVF a) m))
        (restrA (V.extendVF a) (ballT (V.extendVF a) x hxV β (hV.gamma hβ)) (baseChangeFn hV G)) :=
    (baseChangeFn_mulRep hV _ _).trans (congrArg₂ _ (baseChangeFn_pull hV _ _ _ (fun _ => rfl)).symm
      (baseChangeFn_restrA_ballT hV x hx β hβ G))
  have hc' : baseChangeFn hV (valueAt V x hx F) ∈ fnbOmega (V.extendVF a) := by
    rw [← valueAt_baseChange hV F x hx]; exact valueAt_mem_of_almost hF' x hxV
  rw [valK_congr e1 _ ((almostIntRep_mulRep hF' hG').restrA _),
    valK_congr e2 _ (almostIntRep_mulRep (almostIntRep_pullLast (m := m) hc') (hG'.restrA _))]
  rw [valK_mulRep (almostIntRep_pullLast (m := m) hc') (hG'.restrA _)]
  by_cases ha : a ∈ (ballT (V.extendVF a) x hxV β (hV.gamma hβ)).carrier
  · rw [valK_restrA_mem (almostIntRep_mulRep hF' hG') _ _ _ ha, valK_restrA_mem hG' _ _ _ ha, valK_mulRep hF' hG']
    congr 1
    -- `f(a) = f(x)`
    have hP := pairConst_of_unifConst (unifConst_baseChangeFn hV hβ hU) x
    have hax : a ∈ Disc x β (vfUniv m) := ⟨ha, vfValues_mem_vfUniv a⟩
    have hxx : x ∈ Disc x β (vfUniv m) := disc_self_mem x β
    refine (valK_eq_of_pairConst hF' hP a x haV hxV hax hxx).trans ?_
    exact congrArg (kccMk _) (Subtype.ext ((valueAt_baseChange hV F x hx).trans
      (valueAt_pullLast _ a haV).symm))
  · rw [valK_restrA_not_mem (almostIntRep_mulRep hF' hG') _ _ _ ha, valK_restrA_not_mem hG' _ _ _ ha, mul_zero]

end FourierSection5
