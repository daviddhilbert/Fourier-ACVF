import FourierSection5.DistributionWD

/-!
# Restriction to a larger base, and `𝔡'(𝟙_{𝔬(a, γ)}) = 𝔡(a, γ)`

* `PreData.restrict`, `Predist.restrict`: a predistribution over `S` is a predistribution over every
  `T ≥ S`, with the same values (`PreData.restrict_val`).
* `indRep T A`: `(x, d) ↦ 𝟙_A(x) 𝟙_𝔐(d)`, the representative of `𝟙_A`; for `A = 𝔬(a, γ)` it is in `𝒮_n`
  (`schwartzRep_indRep_ball`).
* `dist_indRep_ball`: **`𝔡'(𝟙_{𝔬(a, γ)}) = 𝔡(a, γ)`** over any `T ≥ S` containing `a` and `γ` (the remark after
  Definition 5.5: `𝔡'_a(γ) = 𝔡(a, γ)`, so a predistribution and the distribution it induces determine each
  other).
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

variable {m : ℕ} {S : Setting M}

/-! ### Restriction -/

/-- **A predistribution over `S` as one over `T ≥ S`.** -/
def PreData.restrict (D : PreData S m) {T : Setting M} (h : S.Le T) : PreData T m where
  sl γ := baseChangeFn (extG_le (FourierSection3.Le.trans' h (le_extG T γ)) (extG_contains T γ)) (D.sl γ)
  almostInt γ := (D.almostInt γ).baseChange _

theorem PreData.restrict_slAt (D : PreData S m) {T T' : Setting M} (h : S.Le T) (h' : T.Le T')
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T'.base.gamma) :
    (D.restrict h).slAt h' γ hγ = D.slAt (FourierSection3.Le.trans' h h') γ hγ :=
  baseChangeFn_comp _ _ _

theorem PreData.restrict_val (D : PreData S m) {T T' : Setting M} (h : S.Le T) (h' : T.Le T')
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T'.base.gamma) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T'.base.real) :
    (D.restrict h).val h' γ hγ a ha = D.val (FourierSection3.Le.trans' h h') γ hγ a ha :=
  valK_congr (D.restrict_slAt h h' γ hγ) _ _ a ha

theorem PreData.restrict_ballInt (D : PreData S m) {T T' : Setting M} (h : S.Le T) (h' : T.Le T')
    (γ' : Values.Gamma (M := M)) (hγ' : γ' ∈ T'.base.gamma) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T'.base.real) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T'.base.gamma) :
    (D.restrict h).ballInt h' γ' hγ' a ha γ hγ = D.ballInt (FourierSection3.Le.trans' h h') γ' hγ' a ha γ hγ :=
  intBall_congr (D.restrict_slAt h h' γ' hγ') _ _ a ha γ hγ

/-- **A predistribution over `S` is a predistribution over `T ≥ S`.** -/
def Predist.restrict (D : Predist S m) {T : Setting M} (h : S.Le T) : Predist T m where
  toPreData := D.toPreData.restrict h
  inv h' γ hγ a a' ha ha' hc := by
    rw [PreData.restrict_val, PreData.restrict_val]
    exact D.inv _ γ hγ a a' ha ha' hc
  coh h' γ γ' hγ hγ' hle a ha := by
    rw [PreData.restrict_val, PreData.restrict_ballInt]
    exact D.coh _ γ γ' hγ hγ' hle a ha

/-! ### The indicator function of a definable set -/

/-- **`(x, d) ↦ 𝟙_A(x) 𝟙_𝔐(d)`**, the representative of `𝟙_A`. -/
def indRep (T : Setting M) (A : VFSet T m) : T.Fn (m+1) :=
  restrA T A ((indicator T (mmVF T)).pull (projLast T m))

theorem indRep_value (T : Setting M) (A : VFSet T m) (z : Fin (m+1+1) → VFType (M := M)) :
    (indRep T A).value z = (if (selInit T m).toFun z ∈ A.carrier then 1 else 0) *
      krcExt ((projLast T m).le z) ((indicator T (mmVF T)).value ((projLast T m).toFun z)) :=
  (restrA_value _ _ z).trans (congrArg (_ * ·) (Fn.value_pull _ _ z))

theorem indRep_mem (T : Setting M) (A : VFSet T m) : indRep T A ∈ intRepSubmodule T m := by
  refine ⟨LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) (LastInv.pullLast (mm_mem_fnbOmega (S := T)).1),
    1, fun z hz => ?_⟩
  rw [indRep_value]
  have hn : (projLast T m).toFun z ∉ (mmVF T).carrier := fun h => hz h
  rw [value_indicator_not_mem T _ _ hn, map_zero, mul_zero]

theorem valK_indRep (T : Setting M) (A : VFSet T m) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) (hA : a ∈ A.carrier) :
    valK T (almostIntRep_of_mem (indRep_mem T A)) a ha = 1 := by
  refine (valK_restrA_mem (almostIntRep_pullLast (m := m) (mm_mem_fnbOmega (S := T))) A a ha hA).trans ?_
  exact congrArg (kccMk T) (Subtype.ext (valueAt_pullLast _ a ha))

theorem valK_indRep_not_mem (T : Setting M) (A : VFSet T m) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) (hA : a ∉ A.carrier) :
    valK T (almostIntRep_of_mem (indRep_mem T A)) a ha = 0 :=
  valK_restrA_not_mem (almostIntRep_pullLast (m := m) (mm_mem_fnbOmega (S := T))) A a ha hA

theorem baseChangeFn_indicator_mm {T T' : Setting M} (h : T.Le T') :
    baseChangeFn h (indicator T (mmVF T)) = indicator T' (mmVF T') := by
  apply Fn.ext
  intro x
  rw [value_baseChangeFn]
  by_cases hx : x ∈ (mmVF T).carrier
  · rw [value_indicator_mem T _ _ hx, map_one, value_indicator_mem T' _ _ hx]
  · rw [value_indicator_not_mem T _ _ hx, map_zero, value_indicator_not_mem T' _ _ hx]

theorem baseChangeFn_indRep_ball {T T' : Setting M} (h : T.Le T') (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    baseChangeFn h (indRep T (ballT T a ha γ hγ)) = indRep T' (ballT T' a (fun i => h.real (ha i)) γ (h.gamma hγ)) := by
  unfold indRep
  rw [baseChangeFn_restrA_ballT, ← baseChangeFn_pull h _ (projLast T m) (projLast T' m) (fun _ => rfl),
    baseChangeFn_indicator_mm]

/-- `𝟙_{𝔬(a,γ)}` vanishes outside a polydisc `𝔬(0, α)` with `α ∈ Γ(T)`, `α ≤ γ`. -/
theorem xBound_indRep_ball (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    ∃ α ∈ T.base.gamma, α ≤ γ ∧ XBound T α (indRep T (ballT T a ha γ hγ)) := by
  obtain ⟨δ₀, hδ₀⟩ := exists_delta_lt T a
  have hbs : (indRep T (ballT T a ha γ hγ)).HasBoundedSupport := by
    refine ⟨min (min γ δ₀) 1, fun z hz i => ?_⟩
    have hz' : (indRep T (ballT T a ha γ hγ)).value z ≠ 0 := hz
    rw [indRep_value] at hz'
    have h1 : (selInit T m).toFun z ∈ (ballT T a ha γ hγ).carrier := by
      by_contra hn
      apply hz'
      have e : (if (selInit T m).toFun z ∈ (ballT T a ha γ hγ).carrier then (1 : (T.extendVF z).KRC) else 0) = 0 :=
        if_neg hn
      rw [e, zero_mul]
    have h2 : (projLast T m).toFun z ∈ (mmVF T).carrier := by
      by_contra hn
      apply hz'
      rw [value_indicator_not_mem T _ _ hn, map_zero, mul_zero]
    show (min (min γ δ₀) 1).val ≤ vval (z i)
    cases i using Fin.lastCases with
    | last =>
      exact le_of_lt (lt_of_le_of_lt (show (min (min γ δ₀) 1).val ≤ (1 : Values.Gamma (M := M)).val from
        min_le_right _ _) ((mem_MMset_iff _).mp h2 |> fun h => by rw [Values.gamma_val_one]; exact h))
    | cast j =>
      exact le_of_lt (lt_of_le_of_lt (show (min (min γ δ₀) 1).val ≤ (min γ δ₀).val from min_le_left _ _)
        (lt_vval_of_mem_ball h1 hδ₀ j))
  obtain ⟨c, hc, hzero⟩ := Fn.exists_closedPolydisc_of_boundedSupport _ hbs
  obtain ⟨α₀, hα₀, hlt⟩ := T.exists_gamma_lt hc
  refine ⟨min α₀ γ, min_gamma_mem hα₀ hγ, min_le_right _ _, fun z hz => hzero z (fun hcz => hz fun i => ?_)⟩
  have hci : c.val ≤ vval (z i.castSucc) := hcz i.castSucc
  exact lt_of_lt_of_le (lt_of_le_of_lt (show (min α₀ γ).val ≤ α₀.val from min_le_left _ _) hlt) hci

theorem indRep_krcExt_snoc (T : Setting M) (A : VFSet T m) (x : Fin (m+1) → VFType (M := M)) (d : VFType (M := M))
    {U : Setting M} (h : (T.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x d)).Le U)
    (hd : (T.extendVF (fun _ : Fin (0+1) => d)).Le U) :
    krcExt h ((indRep T A).value (Fin.snoc x d)) =
      (if x ∈ A.carrier then 1 else 0) * krcExt hd ((indicator T (mmVF T)).value (fun _ => d)) := by
  have hpl : (projLast T m).toFun (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x d) = fun _ => d :=
    funext fun _ => Fin.snoc_last (α := fun _ => VFType (M := M)) ..
  have hv : krcExt h (krcExt ((projLast T m).le _) ((indicator T (mmVF T)).value
      ((projLast T m).toFun (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x d)))) =
      krcExt hd ((indicator T (mmVF T)).value (fun _ => d)) :=
    (krcExt_comp _ _ _).trans (krcExt_value_congr T _ hpl _ _)
  refine (congrArg (krcExt h) (indRep_value T A _)).trans ((map_mul _ _ _).trans ?_)
  rw [hv, krcExt_ite_one, selInit_snoc]

set_option maxHeartbeats 1000000 in
/-- `𝟙_{𝔬(a,γ)}` is uniformly constant with radius `γ`. -/
theorem unifConst_indRep_ball (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    UnifConst T γ hγ (indRep T (ballT T a ha γ hγ)) := by
  refine unifConst_of_pairConst hγ (fun x₀ => ?_)
  intro x hx x' hx' d e he U h₁ h₂ h₃ h₄
  have key : x ∈ (ballT T a ha γ hγ).carrier ↔ x' ∈ (ballT T a ha γ hγ).carrier := by
    have hxx' : ∀ i, γ.val < vval (x i - x' i) := fun i => by
      have e1 : x i - x' i = (x i - x₀ i) - (x' i - x₀ i) := by ring
      rw [e1]; exact lt_vval_sub (hx.1 i) (hx'.1 i)
    constructor
    · intro hxB i
      have e1 : x' i - a i = (x i - a i) - (x i - x' i) := by ring
      rw [e1]; exact lt_vval_sub (hxB i) (hxx' i)
    · intro hxB i
      have e1 : x i - a i = (x' i - a i) + (x i - x' i) := by ring
      rw [e1]; exact lt_vval_add (hxB i) (hxx' i)
  have hTU : T.Le U := FourierSection3.Le.trans' (T.le_extendVF _) h₁
  have hU : ∀ t : VFType (M := M), t.val ∈ U.base.real → (T.extendVF (fun _ : Fin (0+1) => t)).Le U :=
    fun t ht => le_extendVF_of_le hTU _ (fun _ => ht)
  have hd : d.val ∈ U.base.real := h₁.real (by
    have := T.extendVF_contains (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x d) (Fin.last _)
    rwa [Fin.snoc_last] at this)
  have hde : (d - e).val ∈ U.base.real := h₃.real (by
    have := T.extendVF_contains (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x (d - e)) (Fin.last _)
    rwa [Fin.snoc_last] at this)
  rw [indRep_krcExt_snoc T _ x d h₁ (hU d hd), indRep_krcExt_snoc T _ x' d h₂ (hU d hd),
    indRep_krcExt_snoc T _ x (d - e) h₃ (hU _ hde), indRep_krcExt_snoc T _ x' (d - e) h₄ (hU _ hde)]
  by_cases hxB : x ∈ (ballT T a ha γ hγ).carrier
  · have hx'B := key.mp hxB
    have e1 : (if x ∈ (ballT T a ha γ hγ).carrier then (1 : U.KRC) else 0) = 1 := if_pos hxB
    have e2 : (if x' ∈ (ballT T a ha γ hγ).carrier then (1 : U.KRC) else 0) = 1 := if_pos hx'B
    rw [e1, e2, sub_self, sub_self]
  · have hx'B : x' ∉ (ballT T a ha γ hγ).carrier := fun h => hxB (key.mpr h)
    have e1 : (if x ∈ (ballT T a ha γ hγ).carrier then (1 : U.KRC) else 0) = 0 := if_neg hxB
    have e2 : (if x' ∈ (ballT T a ha γ hγ).carrier then (1 : U.KRC) else 0) = 0 := if_neg hx'B
    rw [e1, e2, sub_self, sub_self]

theorem schwartzRep_indRep_ball (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) : SchwartzRep T (indRep T (ballT T a ha γ hγ)) := by
  obtain ⟨α, hα, -, hX⟩ := xBound_indRep_ball T a ha γ hγ
  exact ⟨indRep_mem T _, ⟨α, hα, hX⟩, γ, hγ, unifConst_indRep_ball T a ha γ hγ⟩

/-- In a ring with `1 = 0` all elements are equal. -/
theorem eq_of_one_eq_zero {R : Type*} [CommRing R] (h : (1 : R) = 0) (x y : R) : x = y := by
  rw [← mul_one x, ← mul_one y, h, mul_zero, mul_zero]

set_option maxHeartbeats 1000000 in
/-- **`𝔡'(𝟙_{𝔬(a, γ)}) = 𝔡(a, γ)`** (the remark after Definition 5.5), over any `T ≥ S` containing `a`, `γ`. -/
theorem dist_indRep_ball (D : Predist S m) {T : Setting M} (h : S.Le T) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    dist (D.restrict h).toPreData (indRep T (ballT T a ha γ hγ)) (schwartzRep_indRep_ball T a ha γ hγ) =
      D.val h γ hγ a ha := by
  obtain ⟨α, hα, hαγ, hX⟩ := xBound_indRep_ball T a ha γ hγ
  rw [dist_eq (D.restrict h) _ hα hγ hγ hX (unifConst_indRep_ball T a ha γ hγ) le_rfl hαγ]
  let D' := (D.restrict h).toPreData
  have hG := D'.almostInt_at (FourierSection3.Le.refl' T) γ hγ
  have hI := almostIntRep_of_mem (indRep_mem T (ballT T a ha γ hγ))
  -- the integrand is `𝟙_{𝔬(a,γ)} 𝔡_γ`
  have hint : integralIfn (S := T) m (Submodule.Quotient.mk
      ⟨distRep D' (indRep T (ballT T a ha γ hγ)) α hα γ hγ, distRep_mem D' (indRep_mem T _) α hα γ hγ⟩) =
      intBall T hG a ha γ hγ := by
    apply integralIfn_congr
    refine lastInv_sub_of_valK (almostIntRep_mulRep hI (hG.restrA _)) (hG.restrA _) (fun x => ?_)
    have hV := T.le_extendVF x
    have hxV := T.extendVF_contains x
    have hIV := hI.baseChange hV
    have hGV := hG.baseChange hV
    have e1 : baseChangeFn hV (distRep D' (indRep T (ballT T a ha γ hγ)) α hα γ hγ) =
        FourierSection4.mulRep (T.extendVF x) (indRep (T.extendVF x) (ballT (T.extendVF x) a (fun i => hV.real (ha i)) γ (hV.gamma hγ)))
          (restrA (T.extendVF x) (ball0 (T.extendVF x) m α (hV.gamma hα)) (baseChangeFn hV (D'.slAt _ γ hγ))) :=
      (baseChangeFn_mulRep hV _ _).trans (congrArg₂ _ (baseChangeFn_indRep_ball hV a ha γ hγ)
        (baseChangeFn_restrA_ballT hV _ _ α hα _))
    have e2 : baseChangeFn hV (restrA T (ballT T a ha γ hγ) (D'.slAt (FourierSection3.Le.refl' T) γ hγ)) =
        restrA (T.extendVF x) (ballT (T.extendVF x) a (fun i => hV.real (ha i)) γ (hV.gamma hγ))
          (baseChangeFn hV (D'.slAt _ γ hγ)) := baseChangeFn_restrA_ballT hV _ _ γ hγ _
    have hIV' := almostIntRep_of_mem (indRep_mem (T.extendVF x)
      (ballT (T.extendVF x) a (fun i => hV.real (ha i)) γ (hV.gamma hγ)))
    rw [valK_congr e1 _ (almostIntRep_mulRep hIV' (hGV.restrA _)), valK_congr e2 _ (hGV.restrA _),
      valK_mulRep hIV' (hGV.restrA _)]
    by_cases hxB : x ∈ (ballT (T.extendVF x) a (fun i => hV.real (ha i)) γ (hV.gamma hγ)).carrier
    · have h1 := valK_indRep _ _ x hxV hxB
      have h3 := valK_restrA_mem hGV _ x hxV hxB
      by_cases hx0 : x ∈ (ball0 (T.extendVF x) m α (hV.gamma hα)).carrier
      · have h2 := valK_restrA_mem hGV _ x hxV hx0
        exact (congrArg₂ (· * ·) h1 h2).trans ((one_mul (valK (T.extendVF x) hGV x hxV)).trans h3.symm)
      · -- then `1 = 0` in `KCC` over `T⟨x⟩`
        have h0 := valK_eq_zero_of_xBound hIV' (by
          rw [← baseChangeFn_indRep_ball hV a ha γ hγ]; exact xBound_baseChangeFn hV hX) x hxV
          (fun hh => hx0 ((mem_ball0 x).mpr hh))
        exact eq_of_one_eq_zero (h1.symm.trans h0) _ _
    · have h1 := valK_indRep_not_mem _ _ x hxV hxB
      have h3 := valK_restrA_not_mem hGV _ x hxV hxB
      exact (congrArg (· * valK (T.extendVF x) (hGV.restrA (ball0 (T.extendVF x) m α (hV.gamma hα))) x hxV) h1).trans
        ((zero_mul (valK (T.extendVF x) (hGV.restrA (ball0 (T.extendVF x) m α (hV.gamma hα))) x hxV)).trans h3.symm)
  unfold distVal
  rw [hint]
  have hcoh := (D.restrict h).coh (FourierSection3.Le.refl' T) γ γ hγ hγ le_rfl a ha
  unfold PreData.ballInt at hcoh
  have e3 : intBall T hG a ha γ hγ = T.oBall hγ ^ (m+1) • (D.restrict h).val (FourierSection3.Le.refl' T) γ hγ a ha :=
    hcoh.symm
  rw [e3, smul_smul, ← mul_pow, mul_comm, oBall_mul_cBall, one_pow, one_smul]
  exact PreData.restrict_val D.toPreData h (FourierSection3.Le.refl' T) γ hγ a ha

end FourierSection5
