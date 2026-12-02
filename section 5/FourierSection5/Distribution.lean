import FourierSection5.RegAveraging

/-!
# Definition 5.5: the distribution induced by a predistribution

For a predistribution `𝔡` and `f ∈ 𝒮_n` (Section 4's `SchwartzRep`: vanishing outside `𝔬(0, α)` and
uniformly constant with a radius `β₀`, `α, β₀ ∈ Γ(S)`),

`𝔡'(f) = ∫ f(x) 𝐨_β^{-n} 𝔡(x, β) = 𝐜_{-β}^n ∫ f(x) 𝔡(x, β)`

for `β ∈ Γ(S)`, `β ≥ β₀` (`distVal`; `𝐨_β^{-1} = 𝐜_{-β}` by Section 3's `ballProductHyp`). The integrand is
the pointwise product (Section 4's `mulRep`) of `f` and `𝔡_β ↾ 𝔬(0, α)` (`distRep`).

* `distVal_mono`: **the value does not depend on `β`** (the case of Lemma 5.3 used in Definition 5.5): for
  `β₀ ≤ β ≤ β'`, the values with `β` and `β'` agree. Proof: the averaging formula `integral_regRep` with
  radius `β`, the constancy of `f` on the balls `𝔬(x, β)` (`intBall_mulRep_unifConst`) and coherence.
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

/-! ### Helpers -/

theorem intBall_congr {T : Setting M} {G G' : T.Fn (m+1)} (e : G = G') (hG : AlmostIntRep T G)
    (hG' : AlmostIntRep T G') (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) : intBall T hG a ha γ hγ = intBall T hG' a ha γ hγ := by
  subst e; rfl

theorem valK_smul {T : Setting M} {G : T.Fn (m+1)} (hG : AlmostIntRep T G) (c : T.KRC)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) :
    valK T (hG.smul c) a ha = c • valK T hG a ha := by
  have e : (⟨valueAt T a ha (c • G), valueAt_mem_of_almost (hG.smul c) a ha⟩ : fnbOmega T) =
      c • ⟨valueAt T a ha G, valueAt_mem_of_almost hG a ha⟩ := Subtype.ext (Fn.pull_smul _ c G)
  exact (congrArg (kccMk T) e).trans (map_smul _ _ _)

/-- The value of `f` vanishes outside `𝔬(0, α)` when `F` does. -/
theorem valK_eq_zero_of_xBound {T : Setting M} {F : T.Fn (m+1)} (hF : AlmostIntRep T F) {α : Values.Gamma (M := M)}
    (hX : XBound T α F) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (hna : ¬ ∀ i, α.val < vval (a i)) : valK T hF a ha = 0 := by
  have e : valueAt T a ha F = 0 := by
    apply Fn.ext
    intro d
    refine (Fn.value_pull _ _ d).trans ?_
    rw [hX _ (fun h => hna fun i => by have := h i; rwa [prependPM_castSucc] at this), map_zero]
    exact (Fn.value_zero d).symm
  exact (congrArg (kccMk T) (Subtype.ext e)).trans (map_zero _)

theorem zero_mem_baseT (T : Setting M) : ∀ _ : Fin (m+1), ((0 : VFType (M := M))).val ∈ T.base.real :=
  fun _ => zero_mem_base T

/-- `𝔬(0, α)`. -/
abbrev ball0 (T : Setting M) (m : ℕ) (α : Values.Gamma (M := M)) (hα : α ∈ T.base.gamma) : VFSet T m :=
  ballT T (fun _ => 0) (fun _ => zero_mem_base T) α hα

theorem mem_ball0 {T : Setting M} {α : Values.Gamma (M := M)} {hα : α ∈ T.base.gamma}
    (a : Fin (m+1) → VFType (M := M)) : a ∈ (ball0 T m α hα).carrier ↔ ∀ i, α.val < vval (a i) := by
  show (∀ i, α.val < vval (a i - 0)) ↔ _
  simp only [sub_zero]

/-! ### The integrand and the value -/

variable {S : Setting M}

/-- **`f(x) 𝔡(x, β)`, restricted to `𝔬(0, α)`.** -/
def distRep (D : PreData S m) (F : S.Fn (m+1)) (α : Values.Gamma (M := M)) (hα : α ∈ S.base.gamma)
    (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) : S.Fn (m+1) :=
  FourierSection4.mulRep S F (restrA S (ball0 S m α hα) (D.slAt (FourierSection3.Le.refl' S) β hβ))

theorem distRep_mem (D : PreData S m) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    (α : Values.Gamma (M := M)) (hα : α ∈ S.base.gamma) (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) :
    distRep D F α hα β hβ ∈ intRepSubmodule S m :=
  mulRep_mem hF (restrA_ballT_mem (D.almostInt_at _ β hβ) _ _ α hα)

/-- **`𝔡'(f) = 𝐜_{-β}^{m+1} ∫ f(x) 𝔡(x, β)`** (Definition 5.5). -/
def distVal (D : PreData S m) (F : S.Fn (m+1)) (hF : F ∈ intRepSubmodule S m)
    (α : Values.Gamma (M := M)) (hα : α ∈ S.base.gamma) (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) : KCC S :=
  S.cBall (S.gamma_inv_mem hβ) ^ (m+1) •
    integralIfn (S := S) m (Submodule.Quotient.mk ⟨distRep D F α hα β hβ, distRep_mem D hF α hα β hβ⟩)

/-! ### Independence of `β` -/

theorem smul_cancel_of_units {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] {o o' c c' : R}
    (hc : o * c = 1) (hc' : o' * c' = 1) {X X' : N} (h : o • X' = o' • X) : c' • X' = c • X :=
  calc c' • X' = (c' * (o * c)) • X' := by rw [hc, mul_one]
    _ = (c * c') • (o • X') := by rw [smul_smul]; ring_nf
    _ = (c * c') • (o' • X) := by rw [h]
    _ = (c * (o' * c')) • X := by rw [smul_smul]; ring_nf
    _ = c • X := by rw [hc', mul_one]

/-- **The key identity**: `R_β(f 𝔡_{β'}) ≡ 𝐨_{β'}^{m+1} f 𝔡_β` for `α ≤ β ≤ β'` and `f` uniformly constant with
radius `β`. -/
theorem regRep_distRep_equiv (D : Predist S m) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (hXB : XBound S α F)
    {β β' : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma) (hβ' : β' ∈ S.base.gamma) (hU : UnifConst S β hβ F)
    (hαβ : α ≤ β) (hle : β ≤ β') :
    LastInv S OOset (regRep S β hβ (distRep D.toPreData F α hα β' hβ') -
      (S.oBall hβ' ^ (m+1) : S.KRC) • distRep D.toPreData F α hα β hβ) := by
  have hFa := almostIntRep_of_mem hF
  have hG' := D.almostInt_at (FourierSection3.Le.refl' S) β' hβ'
  have hG := D.almostInt_at (FourierSection3.Le.refl' S) β hβ
  have hh := almostIntRep_mulRep hFa (hG'.restrA (ball0 S m α hα))
  have hk := almostIntRep_mulRep hFa (hG.restrA (ball0 S m α hα))
  refine lastInv_sub_of_valK (almostIntRep_regRep β hβ hh) (hk.smul _) (fun a => ?_)
  have hV := S.le_extendVF a
  have haV := S.extendVF_contains a
  have hβV := hV.gamma hβ
  have hβ'V := hV.gamma hβ'
  have hαV := hV.gamma hα
  have hFV := hFa.baseChange hV
  -- the left side
  rw [valK_regRep hV β hβ hβV hh a haV]
  have eL : baseChangeFn hV (distRep D.toPreData F α hα β' hβ') =
      FourierSection4.mulRep (S.extendVF a) (baseChangeFn hV F)
        (restrA (S.extendVF a) (ball0 (S.extendVF a) m α hαV) (D.slAt hV β' hβ'V)) :=
    (baseChangeFn_mulRep hV _ _).trans (congrArg _ ((baseChangeFn_restrA_ballT hV _ _ α hα _).trans
      (congrArg _ (baseChangeFn_comp _ _ _))))
  have hG'V := D.almostInt_at hV β' hβ'V
  have hGV := D.almostInt_at hV β hβV
  rw [intBall_congr eL _ (almostIntRep_mulRep hFV (hG'V.restrA _)),
    intBall_mulRep_unifConst hFV (hG'V.restrA _) hβV (unifConst_baseChangeFn hV hβ hU) a haV]
  -- the right side
  have eR : baseChangeFn hV ((S.oBall hβ' ^ (m+1) : S.KRC) • distRep D.toPreData F α hα β hβ) =
      ((S.extendVF a).oBall hβ'V ^ (m+1) : (S.extendVF a).KRC) •
        FourierSection4.mulRep (S.extendVF a) (baseChangeFn hV F)
          (restrA (S.extendVF a) (ball0 (S.extendVF a) m α hαV) (D.slAt hV β hβV)) := by
    rw [baseChangeFn_smul', map_pow, krcExt_oBall]
    exact congrArg _ ((baseChangeFn_mulRep hV _ _).trans (congrArg _ ((baseChangeFn_restrA_ballT hV _ _ α hα _).trans
      (congrArg _ (baseChangeFn_comp _ _ _)))))
  rw [valK_congr eR _ ((almostIntRep_mulRep hFV (hGV.restrA _)).smul _),
    valK_smul (almostIntRep_mulRep hFV (hGV.restrA _)) _ a haV, valK_mulRep hFV (hGV.restrA _)]
  by_cases ha : a ∈ (ball0 (S.extendVF a) m α hαV).carrier
  · rw [valK_restrA_mem hGV _ a haV ha]
    have hsub : (ballT (S.extendVF a) a haV β hβV).carrier ⊆ (ball0 (S.extendVF a) m α hαV).carrier := by
      intro y hy
      have ha' := (mem_ball0 a).mp ha
      refine (mem_ball0 y).mpr (fun i => ?_)
      have e : y i = (y i - a i) + a i := by ring
      rw [e]
      exact lt_vval_add (lt_of_le_of_lt (show α.val ≤ β.val from hαβ) (hy i)) (ha' i)
    rw [intBall_restrA_of_sub hG'V _ a haV β hβV hsub]
    have hcoh := D.coh hV β β' hβV hβ'V hle a haV
    unfold PreData.ballInt at hcoh
    rw [← hcoh, mul_smul_comm]
    rfl
  · have hna : ¬ ∀ i, α.val < vval (a i) := fun h => ha ((mem_ball0 a).mpr h)
    have h0 := valK_eq_zero_of_xBound hFV (xBound_baseChangeFn hV hXB) a haV hna
    rw [h0]
    simp only [zero_mul, smul_zero]

/-- **The value of the distribution does not depend on `β`** (Definition 5.5, by Lemma 5.3). -/
theorem distVal_mono (D : Predist S m) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (hXB : XBound S α F)
    {β β' : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma) (hβ' : β' ∈ S.base.gamma) (hU : UnifConst S β hβ F)
    (hαβ : α ≤ β) (hle : β ≤ β') :
    distVal D.toPreData F hF α hα β' hβ' = distVal D.toPreData F hF α hα β hβ := by
  have h1 := integral_regRep β hβ (distRep_mem D.toPreData hF α hα β' hβ')
  have h2 := integralIfn_congr (regRep_mem β hβ (distRep_mem D.toPreData hF α hα β' hβ'))
    (Submodule.smul_mem _ (S.oBall hβ' ^ (m+1)) (distRep_mem D.toPreData hF α hα β hβ))
    (regRep_distRep_equiv D hF hα hXB hβ hβ' hU hαβ hle)
  have h3 : integralIfn (S := S) m (Submodule.Quotient.mk ⟨(S.oBall hβ' ^ (m+1) : S.KRC) • distRep D.toPreData F α hα β hβ,
      Submodule.smul_mem _ (S.oBall hβ' ^ (m+1)) (distRep_mem D.toPreData hF α hα β hβ)⟩) =
      (S.oBall hβ' ^ (m+1) : S.KRC) • integralIfn (S := S) m
        (Submodule.Quotient.mk ⟨distRep D.toPreData F α hα β hβ, distRep_mem D.toPreData hF α hα β hβ⟩) :=
    (congrArg (integralIfn (S := S) m) (Submodule.Quotient.mk_smul (oInvSubmodule S m) (S.oBall hβ' ^ (m+1) : S.KRC)
      ⟨distRep D.toPreData F α hα β hβ, distRep_mem D.toPreData hF α hα β hβ⟩)).trans
      (map_smul (integralIfn (S := S) m) (S.oBall hβ' ^ (m+1) : S.KRC) _)
  have key := h1.trans (h2.trans h3)
  -- `𝐨_β^n X' = 𝐨_{β'}^n X`; multiply by `𝐜_{-β}^n 𝐜_{-β'}^n`
  have u1 : S.oBall hβ ^ (m+1) * S.cBall (S.gamma_inv_mem hβ) ^ (m+1) = 1 := by
    rw [← mul_pow, oBall_mul_cBall S hβ, one_pow]
  have u2 : S.oBall hβ' ^ (m+1) * S.cBall (S.gamma_inv_mem hβ') ^ (m+1) = 1 := by
    rw [← mul_pow, oBall_mul_cBall S hβ', one_pow]
  exact smul_cancel_of_units u1 u2 key

end FourierSection5
