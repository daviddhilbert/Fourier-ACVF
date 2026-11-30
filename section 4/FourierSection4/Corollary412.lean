import FourierSection4.SchwartzProduct

/-!
# Corollary 4.12: `𝓕(fg) = 𝓕f * 𝓕g` on `𝒮_n`

* `mulRep_pull_negPM`: `(fg)(-y) = f(-y) g(-y)`.
* `fourier_mul_schwartz_of`: for `f, g ∈ 𝒮_n`, with `𝓕f`, `𝓕g`, `𝓕(fg)` represented by the
  cut-offs of Corollary 4.11, `𝓕(fg) = 𝓕f * 𝓕g` provided `𝓕f * 𝓕g ∈ 𝒮_n`. The proof is the
  paper's, through injectivity of `𝓕` on `𝒮_n`: both sides have transform `(fg)(-·)`, by the global
  inversion and the global convolution formula.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-! ### `(fg)(-y) = f(-y) g(-y)` -/

/-- The terms of `(y, x, d) ↦ (y, -x, d)`. -/
def liftNegHeadTm (m : ℕ) : Fin (m+2+1) → PTm M (m+2+1) :=
  Fin.cons (PTm.proj 0) (Fin.lastCases (PTm.proj (Fin.last _)) (fun i => PTm.sub (PTm.const 0) (PTm.proj i.castSucc.succ)))

variable (S) in
def liftNegHeadPM (m : ℕ) : S.VFPointMap (m+2) (m+2) :=
  ptmPointMap S (liftNegHeadTm m) (fun k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [liftNegHeadTm, Fin.cons_zero]; exact trivial
    · rw [liftNegHeadTm, Fin.cons_succ]
      cases j using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact trivial
      | cast i => rw [Fin.lastCases_castSucc]; exact ⟨zero_mem_base S, trivial⟩)

theorem liftNegHeadPM_zero {m : ℕ} (z : Fin (m+2+1) → VFType (M := M)) : (liftNegHeadPM S m).toFun z 0 = z 0 := by
  show (liftNegHeadTm m 0).eval z = _
  rw [liftNegHeadTm, Fin.cons_zero]; rfl

theorem liftNegHeadPM_mid {m : ℕ} (z : Fin (m+2+1) → VFType (M := M)) (i : Fin (m+1)) :
    (liftNegHeadPM S m).toFun z i.castSucc.succ = -z i.castSucc.succ := by
  show (liftNegHeadTm m i.castSucc.succ).eval z = _
  rw [liftNegHeadTm, Fin.cons_succ, Fin.lastCases_castSucc]
  show 0 - z i.castSucc.succ = _
  rw [zero_sub]

theorem liftNegHeadPM_last {m : ℕ} (z : Fin (m+2+1) → VFType (M := M)) :
    (liftNegHeadPM S m).toFun z (Fin.last (m+2)) = z (Fin.last (m+2)) := by
  show (liftNegHeadTm m (Fin.last (m+1)).succ).eval z = _
  rw [liftNegHeadTm, Fin.cons_succ, Fin.lastCases_last]; rfl

theorem liftNegHeadPM_cons {m : ℕ} (y : VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    (liftNegHeadPM S m).toFun (Fin.cons y t) = Fin.cons y ((negPM S m).toFun t) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [liftNegHeadPM_zero, Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ]
    cases j using Fin.lastCases with
    | last =>
      rw [show (Fin.last (m+1)).succ = Fin.last (m+2) from rfl, liftNegHeadPM_last, negPM_last]
      rfl
    | cast i => rw [liftNegHeadPM_mid, negPM_castSucc, Fin.cons_succ]

/-- **`(fg)(-y) = f(-y) g(-y)`.** -/
theorem mulRep_pull_negPM {m : ℕ} (P Q : S.Fn (m+1)) :
    (mulRep S P Q).pull (negPM S m) = mulRep S (P.pull (negPM S m)) (Q.pull (negPM S m)) := by
  unfold mulRep
  rw [Fn.pull_smul, headIntegral_pull (mulK S P Q) (negPM S m) (liftNegHeadPM S m) liftNegHeadPM_cons]
  congr 2
  unfold mulK
  rw [Fn.pull_mul]
  congr 1
  · refine pull_pull_congr P _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last => rw [pairPM_last, negPM_last, pairPM_last, liftNegHeadPM_zero]
    | cast i => rw [pairPM_castSucc, liftNegHeadPM_mid, negPM_castSucc, pairPM_castSucc]
  · refine pull_pull_congr Q _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last => rw [shiftPointMap_last, negPM_last, shiftPointMap_last, liftNegHeadPM_zero, liftNegHeadPM_last]
    | cast i => rw [shiftPointMap_castSucc, liftNegHeadPM_mid, negPM_castSucc, shiftPointMap_castSucc]

/-! ### Corollary 4.12 -/

/-- From `𝓕(X)(-y) ≡ x(y)`: `𝓕(X) ≡ x(-·)`. -/
theorem fourierRep_equiv_neg {m : ℕ} {X Y : S.Fn (m+1)}
    (h : LastInv S OOset ((fourierRep S X).pull (negPM S m) - Y)) :
    LastInv S OOset (fourierRep S X - Y.pull (negPM S m)) := by
  have h2 := LastInv.pull_negPM h
  rwa [pull_sub', pull_negPM_negPM] at h2

/-- **Corollary 4.12, assuming `𝓕f * 𝓕g ∈ 𝒮_n`**: for `F, G ∈ 𝒮_n` there are cut-offs `A`, `B`, `H`
representing `𝓕f`, `𝓕g`, `𝓕(fg)` (Corollary 4.11), and if `A * B ∈ 𝒮_n` then `H` and `A * B`
represent the same function. -/
theorem fourier_mul_schwartz_of {m : ℕ} {F G : S.Fn (m+1)} (hF : SchwartzRep S F) (hG : SchwartzRep S G) :
    ∃ (δ₁ : Values.Gamma (M := M)) (hδ₁ : δ₁ ∈ S.base.gamma) (δ₂ : Values.Gamma (M := M))
      (hδ₂ : δ₂ ∈ S.base.gamma) (δ₃ : Values.Gamma (M := M)) (hδ₃ : δ₃ ∈ S.base.gamma),
      HatBounded δ₁ hδ₁ F ∧ HatBounded δ₂ hδ₂ G ∧ HatBounded δ₃ hδ₃ (mulRep S F G) ∧
      SchwartzRep S (fourierCut S δ₁ hδ₁ F) ∧ SchwartzRep S (fourierCut S δ₂ hδ₂ G) ∧
      SchwartzRep S (fourierCut S δ₃ hδ₃ (mulRep S F G)) ∧
      (SchwartzRep S (convRep S (fourierCut S δ₁ hδ₁ F) (fourierCut S δ₂ hδ₂ G)) →
        LastInv S OOset (fourierCut S δ₃ hδ₃ (mulRep S F G) -
          convRep S (fourierCut S δ₁ hδ₁ F) (fourierCut S δ₂ hδ₂ G))) := by
  obtain ⟨δ₁, hδ₁, hh₁, hS₁, hi₁⟩ := fourier_step hF
  obtain ⟨δ₂, hδ₂, hh₂, hS₂, hi₂⟩ := fourier_step hG
  obtain ⟨δ₃, hδ₃, hh₃, hS₃, hi₃⟩ := fourier_step (schwartzRep_mulRep hF hG)
  refine ⟨δ₁, hδ₁, δ₂, hδ₂, δ₃, hδ₃, hh₁, hh₂, hh₃, hS₁, hS₂, hS₃, fun hAB => ?_⟩
  refine (hS₃.sub hAB).eq_zero_of_fourierRep ?_
  rw [fourierRep_sub]
  have e1 := fourierRep_equiv_neg hi₃
  have e2 := fourierRep_convRep_global (S := S) (fourierCut S δ₁ hδ₁ F) (fourierCut S δ₂ hδ₂ G)
  have e3 := mulRep_congr (fourierRep_equiv_neg hi₁) (fourierRep_equiv_neg hi₂)
  rw [← mulRep_pull_negPM] at e3
  have e4 := (e1.sub e2).sub e3
  have e : fourierRep S (fourierCut S δ₃ hδ₃ (mulRep S F G)) -
      fourierRep S (convRep S (fourierCut S δ₁ hδ₁ F) (fourierCut S δ₂ hδ₂ G)) =
      fourierRep S (fourierCut S δ₃ hδ₃ (mulRep S F G)) - (mulRep S F G).pull (negPM S m) -
        (fourierRep S (convRep S (fourierCut S δ₁ hδ₁ F) (fourierCut S δ₂ hδ₂ G)) -
          mulRep S (fourierRep S (fourierCut S δ₁ hδ₁ F)) (fourierRep S (fourierCut S δ₂ hδ₂ G))) -
        (mulRep S (fourierRep S (fourierCut S δ₁ hδ₁ F)) (fourierRep S (fourierCut S δ₂ hδ₂ G)) -
          (mulRep S F G).pull (negPM S m)) := by abel
  rw [e]
  exact e4

end FourierSection4
