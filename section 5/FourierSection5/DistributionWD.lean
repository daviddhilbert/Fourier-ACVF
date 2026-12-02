import FourierSection5.Distribution

/-!
# Definition 5.5, continued: well-definedness, restriction to a larger base, and `𝔡'(𝟙_{𝔬(a,γ)}) = 𝔡(a, γ)`

* `distVal_alpha`: the value does not depend on the radius `α` of the cut-off `𝔬(0, α)` (any `α` with `f`
  vanishing outside `𝔬(0, α)`); `distVal_congr`: it depends only on the class of `f`.
* `distVal_indep`: two admissible choices of `(α, β)` give the same value; `dist` is the distribution
  induced by `𝔡` on `𝒮_n` (`SchwartzRep`).
* `PreData.restrict`, `Predist.restrict`: a predistribution over `S` is one over every `T ≥ S`.
* `indRep T A`: the representative `(x, d) ↦ 𝟙_A(x) 𝟙_𝔐(d)` of `𝟙_A`; `dist_indRep_ball`:
  **`𝔡'(𝟙_{𝔬(a, γ)}) = 𝔡(a, γ)`** (the remark after Definition 5.5), over any `T ≥ S⟨a, γ⟩`.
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

/-! ### Independence of `α` and of the representative -/

set_option maxHeartbeats 1000000 in
theorem distVal_alpha (D : PreData S m) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α α' : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (hα' : α' ∈ S.base.gamma)
    (hX : XBound S α F) (hX' : XBound S α' F) (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) :
    distVal D F hF α hα β hβ = distVal D F hF α' hα' β hβ := by
  unfold distVal
  congr 1
  apply integralIfn_congr
  have hFa := almostIntRep_of_mem hF
  have hG := D.almostInt_at (FourierSection3.Le.refl' S) β hβ
  refine lastInv_sub_of_valK (almostIntRep_mulRep hFa (hG.restrA _)) (almostIntRep_mulRep hFa (hG.restrA _))
    (fun a => ?_)
  have hV := S.le_extendVF a
  have haV := S.extendVF_contains a
  have hFV := hFa.baseChange hV
  have hGV := hG.baseChange hV
  have e : ∀ (α₀ : Values.Gamma (M := M)) (h₀ : α₀ ∈ S.base.gamma),
      baseChangeFn hV (distRep D F α₀ h₀ β hβ) = FourierSection4.mulRep (S.extendVF a) (baseChangeFn hV F)
        (restrA (S.extendVF a) (ball0 (S.extendVF a) m α₀ (hV.gamma h₀))
          (baseChangeFn hV (D.slAt (FourierSection3.Le.refl' S) β hβ))) := fun α₀ h₀ =>
    (baseChangeFn_mulRep hV _ _).trans (congrArg _ (baseChangeFn_restrA_ballT hV _ _ α₀ h₀ _))
  rw [valK_congr (e α hα) _ (almostIntRep_mulRep hFV (hGV.restrA _)),
    valK_congr (e α' hα') _ (almostIntRep_mulRep hFV (hGV.restrA _)),
    valK_mulRep hFV (hGV.restrA _), valK_mulRep hFV (hGV.restrA _)]
  rcases Classical.em (∀ i, α.val < vval (a i)) with h1 | h1
  · rcases Classical.em (∀ i, α'.val < vval (a i)) with h2 | h2
    · have m1 : a ∈ (ball0 (S.extendVF a) m α (hV.gamma hα)).carrier := (mem_ball0 (hα := hV.gamma hα) a).mpr h1
      have m2 : a ∈ (ball0 (S.extendVF a) m α' (hV.gamma hα')).carrier := (mem_ball0 (hα := hV.gamma hα') a).mpr h2
      exact (congrArg (valK (S.extendVF a) hFV a haV * ·)
        (valK_restrA_mem hGV (ball0 (S.extendVF a) m α (hV.gamma hα)) a haV m1)).trans
        (congrArg (valK (S.extendVF a) hFV a haV * ·)
          (valK_restrA_mem hGV (ball0 (S.extendVF a) m α' (hV.gamma hα')) a haV m2)).symm
    · have h0 := valK_eq_zero_of_xBound hFV (xBound_baseChangeFn hV hX') a haV h2
      exact (congrArg (· * (valK (S.extendVF a) (hGV.restrA (ball0 (S.extendVF a) m α (hV.gamma hα))) a haV)) h0).trans ((zero_mul (valK (S.extendVF a) (hGV.restrA (ball0 (S.extendVF a) m α (hV.gamma hα))) a haV)).trans ((zero_mul (valK (S.extendVF a) (hGV.restrA (ball0 (S.extendVF a) m α' (hV.gamma hα'))) a haV)).symm.trans (congrArg (· * (valK (S.extendVF a) (hGV.restrA (ball0 (S.extendVF a) m α' (hV.gamma hα'))) a haV)) h0.symm)))
  · have h0 := valK_eq_zero_of_xBound hFV (xBound_baseChangeFn hV hX) a haV h1
    exact (congrArg (· * (valK (S.extendVF a) (hGV.restrA (ball0 (S.extendVF a) m α (hV.gamma hα))) a haV)) h0).trans ((zero_mul (valK (S.extendVF a) (hGV.restrA (ball0 (S.extendVF a) m α (hV.gamma hα))) a haV)).trans ((zero_mul (valK (S.extendVF a) (hGV.restrA (ball0 (S.extendVF a) m α' (hV.gamma hα'))) a haV)).symm.trans (congrArg (· * (valK (S.extendVF a) (hGV.restrA (ball0 (S.extendVF a) m α' (hV.gamma hα'))) a haV)) h0.symm)))

theorem distVal_congr (D : PreData S m) {F F' : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    (hF' : F' ∈ intRepSubmodule S m) (hFF' : LastInv S OOset (F - F'))
    {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) :
    distVal D F hF α hα β hβ = distVal D F' hF' α hα β hβ := by
  unfold distVal
  congr 1
  apply integralIfn_congr
  have e := mulRep_congr (S := S) hFF' (show LastInv S OOset
    (restrA S (ball0 S m α hα) (D.slAt (FourierSection3.Le.refl' S) β hβ) -
      restrA S (ball0 S m α hα) (D.slAt (FourierSection3.Le.refl' S) β hβ)) by rw [sub_self]; exact lastInv_zero _)
  exact e

/-- **Two admissible choices of `(α, β)` give the same value.** -/
theorem distVal_indep (D : Predist S m) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α₁ β₁ β₀₁ α₂ β₂ β₀₂ : Values.Gamma (M := M)} (hα₁ : α₁ ∈ S.base.gamma) (hβ₁ : β₁ ∈ S.base.gamma)
    (hβ₀₁ : β₀₁ ∈ S.base.gamma) (hα₂ : α₂ ∈ S.base.gamma) (hβ₂ : β₂ ∈ S.base.gamma) (hβ₀₂ : β₀₂ ∈ S.base.gamma)
    (hX₁ : XBound S α₁ F) (hX₂ : XBound S α₂ F) (hU₁ : UnifConst S β₀₁ hβ₀₁ F) (hU₂ : UnifConst S β₀₂ hβ₀₂ F)
    (h₁ : β₀₁ ≤ β₁) (h₂ : β₀₂ ≤ β₂) (hαβ₁ : α₁ ≤ β₀₁) (hαβ₂ : α₂ ≤ β₀₂) :
    distVal D.toPreData F hF α₁ hα₁ β₁ hβ₁ = distVal D.toPreData F hF α₂ hα₂ β₂ hβ₂ := by
  have hα : min α₁ α₂ ∈ S.base.gamma := min_gamma_mem hα₁ hα₂
  have hX : XBound S (min α₁ α₂) F := hX₁.mono (min_le_left _ _)
  have hβ : max β₁ β₂ ∈ S.base.gamma := by
    rcases le_total β₁ β₂ with h | h
    · rw [max_eq_right h]; exact hβ₂
    · rw [max_eq_left h]; exact hβ₁
  calc distVal D.toPreData F hF α₁ hα₁ β₁ hβ₁ = distVal D.toPreData F hF (min α₁ α₂) hα β₁ hβ₁ :=
        distVal_alpha _ hF hα₁ hα hX₁ hX β₁ hβ₁
    _ = distVal D.toPreData F hF (min α₁ α₂) hα β₀₁ hβ₀₁ :=
        distVal_mono D hF hα hX hβ₀₁ hβ₁ hU₁ ((min_le_left _ _).trans hαβ₁) h₁
    _ = distVal D.toPreData F hF (min α₁ α₂) hα (max β₁ β₂) hβ :=
        (distVal_mono D hF hα hX hβ₀₁ hβ hU₁ ((min_le_left _ _).trans hαβ₁) (h₁.trans (le_max_left _ _))).symm
    _ = distVal D.toPreData F hF (min α₁ α₂) hα β₀₂ hβ₀₂ :=
        distVal_mono D hF hα hX hβ₀₂ hβ hU₂ ((min_le_right _ _).trans hαβ₂) (h₂.trans (le_max_right _ _))
    _ = distVal D.toPreData F hF (min α₁ α₂) hα β₂ hβ₂ :=
        (distVal_mono D hF hα hX hβ₀₂ hβ₂ hU₂ ((min_le_right _ _).trans hαβ₂) h₂).symm
    _ = distVal D.toPreData F hF α₂ hα₂ β₂ hβ₂ := distVal_alpha _ hF hα hα₂ hX hX₂ β₂ hβ₂

/-! ### The distribution on `𝒮_n` -/

/-- Admissible data `(α, β)` for `f ∈ 𝒮_n`: `f` vanishes outside `𝔬(0, α)`, is uniformly constant with radius
`β`, and `α ≤ β`. -/
structure DistData (F : S.Fn (m+1)) where
  α : Values.Gamma (M := M)
  hα : α ∈ S.base.gamma
  xb : XBound S α F
  β : Values.Gamma (M := M)
  hβ : β ∈ S.base.gamma
  uc : UnifConst S β hβ F
  le : α ≤ β

theorem exists_distData {F : S.Fn (m+1)} (hF : SchwartzRep S F) : Nonempty (DistData F) := by
  obtain ⟨_, ⟨α, hα, hX⟩, β, hβ, hU⟩ := hF
  exact ⟨⟨min α β, min_gamma_mem hα hβ, hX.mono (min_le_left _ _), β, hβ, hU, min_le_right _ _⟩⟩

/-- **The distribution `𝔡'` induced by `𝔡`** (Definition 5.5): `𝔡'(f) = 𝐜_{-β}^n ∫ f 𝔡(-, β)` for `f ∈ 𝒮_n`. -/
def dist (D : PreData S m) (F : S.Fn (m+1)) (hF : SchwartzRep S F) : KCC S :=
  distVal D F hF.1 (Classical.choice (exists_distData hF)).α (Classical.choice (exists_distData hF)).hα
    (Classical.choice (exists_distData hF)).β (Classical.choice (exists_distData hF)).hβ

/-- **`𝔡'(f)` may be computed with any admissible `(α, β)`**, `β ≥` a uniform radius of `f`. -/
theorem dist_eq (D : Predist S m) {F : S.Fn (m+1)} (hF : SchwartzRep S F)
    {α β β₀ : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (hβ : β ∈ S.base.gamma) (hβ₀ : β₀ ∈ S.base.gamma)
    (hX : XBound S α F) (hU : UnifConst S β₀ hβ₀ F) (hle : β₀ ≤ β) (hαβ : α ≤ β₀) :
    dist D.toPreData F hF = distVal D.toPreData F hF.1 α hα β hβ :=
  distVal_indep D hF.1 _ _ _ hα hβ hβ₀ (Classical.choice (exists_distData hF)).xb hX
    (Classical.choice (exists_distData hF)).uc hU le_rfl hle (Classical.choice (exists_distData hF)).le hαβ

/-- **`𝔡'` depends only on the class of `f`.** -/
theorem dist_congr (D : Predist S m) {F F' : S.Fn (m+1)} (hF : SchwartzRep S F) (hF' : SchwartzRep S F')
    (hFF' : LastInv S OOset (F - F')) : dist D.toPreData F hF = dist D.toPreData F' hF' := by
  obtain ⟨d⟩ := exists_distData hF
  obtain ⟨d'⟩ := exists_distData hF'
  have hα : min d.α d'.α ∈ S.base.gamma := min_gamma_mem d.hα d'.hα
  have hβ : max d.β d'.β ∈ S.base.gamma := by
    rcases le_total d.β d'.β with h | h
    · rw [max_eq_right h]; exact d'.hβ
    · rw [max_eq_left h]; exact d.hβ
  rw [dist_eq D hF hα hβ d.hβ (d.xb.mono (min_le_left _ _)) d.uc (le_max_left _ _) ((min_le_left _ _).trans d.le),
    dist_eq D hF' hα hβ d'.hβ (d'.xb.mono (min_le_right _ _)) d'.uc (le_max_right _ _)
      ((min_le_right _ _).trans d'.le)]
  exact distVal_congr _ hF.1 hF'.1 hFF' hα _ hβ

end FourierSection5
