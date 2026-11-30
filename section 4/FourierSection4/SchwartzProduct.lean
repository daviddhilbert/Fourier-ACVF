import FourierSection4.ConvolutionGlobal

/-!
# `𝒮_n` is closed under the pointwise product

`schwartzRep_mulRep`: if `F, G ∈ 𝒮_n` then `mulRep F G ∈ 𝒮_n`. The pull-backs of `mulRep P Q` along
`(x, c, d) ↦ (x + c, d)` and `(x, c, d) ↦ (x, d)` are products on `VF^{2(m+1)}` of the pull-backs
(`mulRep_pull_addPM`, `mulRep_pull_projXDPM`); then
`𝟙(c)(fg(x + c) - fg(x)) = 𝟙(c)(g(x + c) - g(x)) f(x + c) + 𝟙(c)(f(x + c) - f(x)) g(x)`, and each term
is `𝒪`-invariant because one factor is (`LastInv.mulRep_left`).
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

/-! ### Lifts through the head coordinate -/

/-- The terms of `(y, x, c, d) ↦ (y, x + c, d)`. -/
def liftAddTm (m : ℕ) : Fin (m+1+1+1) → PTm M ((m+1)+(m+1)+1+1) :=
  Fin.cons (PTm.proj 0) (Fin.lastCases (PTm.proj (Fin.last _))
    (fun i => PTm.add (PTm.proj (idxX m i).succ) (PTm.proj (idxB m i).succ)))

/-- The terms of `(y, x, c, d) ↦ (y, x, d)`. -/
def liftProjTm (m : ℕ) : Fin (m+1+1+1) → PTm M ((m+1)+(m+1)+1+1) :=
  Fin.cons (PTm.proj 0) (Fin.lastCases (PTm.proj (Fin.last _)) (fun i => PTm.proj (idxX m i).succ))

variable (S) in
def liftAddPM (m : ℕ) : S.VFPointMap ((m+1)+(m+1)+1) (m+1+1) :=
  ptmPointMap S (liftAddTm m) (fun k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [liftAddTm, Fin.cons_zero]; exact trivial
    · rw [liftAddTm, Fin.cons_succ]
      cases j using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact trivial
      | cast i => rw [Fin.lastCases_castSucc]; exact ⟨trivial, trivial⟩)

variable (S) in
def liftProjPM (m : ℕ) : S.VFPointMap ((m+1)+(m+1)+1) (m+1+1) :=
  ptmPointMap S (liftProjTm m) (fun k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [liftProjTm, Fin.cons_zero]; exact trivial
    · rw [liftProjTm, Fin.cons_succ]
      cases j using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact trivial
      | cast i => rw [Fin.lastCases_castSucc]; exact trivial)

theorem liftAddPM_zero {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) :
    (liftAddPM S m).toFun z 0 = z 0 := by
  show (liftAddTm m 0).eval z = _
  rw [liftAddTm, Fin.cons_zero]; rfl

theorem liftAddPM_mid {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    (liftAddPM S m).toFun z i.castSucc.succ = z (idxX m i).succ + z (idxB m i).succ := by
  show (liftAddTm m i.castSucc.succ).eval z = _
  rw [liftAddTm, Fin.cons_succ, Fin.lastCases_castSucc]; rfl

theorem liftAddPM_last {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) :
    (liftAddPM S m).toFun z (Fin.last _) = z (Fin.last _) := by
  show (liftAddTm m (Fin.last (m+1)).succ).eval z = _
  rw [liftAddTm, Fin.cons_succ, Fin.lastCases_last]; rfl

theorem liftProjPM_zero {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) :
    (liftProjPM S m).toFun z 0 = z 0 := by
  show (liftProjTm m 0).eval z = _
  rw [liftProjTm, Fin.cons_zero]; rfl

theorem liftProjPM_mid {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    (liftProjPM S m).toFun z i.castSucc.succ = z (idxX m i).succ := by
  show (liftProjTm m i.castSucc.succ).eval z = _
  rw [liftProjTm, Fin.cons_succ, Fin.lastCases_castSucc]; rfl

theorem liftProjPM_last {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) :
    (liftProjPM S m).toFun z (Fin.last _) = z (Fin.last _) := by
  show (liftProjTm m (Fin.last (m+1)).succ).eval z = _
  rw [liftProjTm, Fin.cons_succ, Fin.lastCases_last]; rfl

theorem liftAddPM_cons {m : ℕ} (y : VFType (M := M)) (t : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (liftAddPM S m).toFun (Fin.cons y t) = Fin.cons y ((addPM S m).toFun t) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [liftAddPM_zero, Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ]
    cases j using Fin.lastCases with
    | last =>
      rw [show (Fin.last (m+1)).succ = Fin.last (m+2) from rfl, liftAddPM_last, addPM_last]
      rfl
    | cast i => rw [liftAddPM_mid, addPM_castSucc, Fin.cons_succ, Fin.cons_succ]

theorem liftProjPM_cons {m : ℕ} (y : VFType (M := M)) (t : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (liftProjPM S m).toFun (Fin.cons y t) = Fin.cons y ((projXDPM S m).toFun t) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [liftProjPM_zero, Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ]
    cases j using Fin.lastCases with
    | last =>
      rw [show (Fin.last (m+1)).succ = Fin.last (m+2) from rfl, liftProjPM_last, projXDPM_last]
      rfl
    | cast i => rw [liftProjPM_mid, projXDPM_castSucc, Fin.cons_succ]

/-! ### Pull-backs of the product -/

theorem pairPM_big_idxX {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    (pairPM S ((m+1)+m)).toFun z (idxX m i) = z (idxX m i).succ := by
  rw [idxX_eq, pairPM_castSucc]

theorem pairPM_big_idxB {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    (pairPM S ((m+1)+m)).toFun z (idxB m i) = z (idxB m i).succ := by
  rw [idxB_eq, pairPM_castSucc]

theorem shiftPM_big_idxX {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    (shiftPointMap S ((m+1)+m)).toFun z (idxX m i) = z (idxX m i).succ := by
  rw [idxX_eq, shiftPointMap_castSucc]

theorem shiftPM_big_idxB {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    (shiftPointMap S ((m+1)+m)).toFun z (idxB m i) = z (idxB m i).succ := by
  rw [idxB_eq, shiftPointMap_castSucc]

/-- `fg(x + c) = f(x + c) g(x + c)`: the product commutes with `(x, c, d) ↦ (x + c, d)`. -/
theorem mulRep_pull_addPM {m : ℕ} (P Q : S.Fn (m+1)) :
    (mulRep S P Q).pull (addPM S m) = mulRep (m := (m+1)+m) S (P.pull (addPM S m)) (Q.pull (addPM S m)) := by
  unfold mulRep
  rw [Fn.pull_smul, headIntegral_pull (mulK S P Q) (addPM S m) (liftAddPM S m) liftAddPM_cons]
  congr 2
  unfold mulK
  rw [Fn.pull_mul]
  congr 1
  · refine pull_pull_congr P _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last => rw [pairPM_last, addPM_last, liftAddPM_zero]; exact (pairPM_last (m := (m+1)+m) z).symm
    | cast i => rw [pairPM_castSucc, liftAddPM_mid, addPM_castSucc, pairPM_big_idxX, pairPM_big_idxB]
  · refine pull_pull_congr Q _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [shiftPointMap_last, addPM_last, liftAddPM_zero]
      exact (congrArg (· - z 0) (liftAddPM_last z)).trans (shiftPointMap_last (m := (m+1)+m) z).symm
    | cast i => rw [shiftPointMap_castSucc, liftAddPM_mid, addPM_castSucc, shiftPM_big_idxX, shiftPM_big_idxB]

/-- `fg(x) = f(x) g(x)` on `(x, c, d)`. -/
theorem mulRep_pull_projXDPM {m : ℕ} (P Q : S.Fn (m+1)) :
    (mulRep S P Q).pull (projXDPM S m) =
      mulRep (m := (m+1)+m) S (P.pull (projXDPM S m)) (Q.pull (projXDPM S m)) := by
  unfold mulRep
  rw [Fn.pull_smul, headIntegral_pull (mulK S P Q) (projXDPM S m) (liftProjPM S m) liftProjPM_cons]
  congr 2
  unfold mulK
  rw [Fn.pull_mul]
  congr 1
  · refine pull_pull_congr P _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last => rw [pairPM_last, projXDPM_last, liftProjPM_zero]; exact (pairPM_last (m := (m+1)+m) z).symm
    | cast i => rw [pairPM_castSucc, liftProjPM_mid, projXDPM_castSucc, pairPM_big_idxX]
  · refine pull_pull_congr Q _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [shiftPointMap_last, projXDPM_last, liftProjPM_zero]
      exact (congrArg (· - z 0) (liftProjPM_last z)).trans (shiftPointMap_last (m := (m+1)+m) z).symm
    | cast i => rw [shiftPointMap_castSucc, liftProjPM_mid, projXDPM_castSucc, shiftPM_big_idxX]

/-! ### The indicator of `v(c) > β` enters the product -/

theorem selXB_succ_eq {m : ℕ} (z : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) :
    (selPointMap S (selXB m)).toFun ((pairPM S ((m+1)+m)).toFun z) =
      (selPointMap S (Fin.succ ∘ selXB m)).toFun z := by
  funext i
  rw [selXB_apply, pairPM_big_idxB]
  show z (idxB m i).succ = z (selXB m i).succ
  congr 2
  ext; simp [idxB, shiftIdx]; omega

theorem ind_mul_mulRep {m : ℕ} (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma)
    (X Y : S.Fn ((m+1)+(m+1))) :
    (ballPoly S β hβ).pull (selPointMap S (selXB m)) * mulRep (m := (m+1)+m) S X Y =
      mulRep (m := (m+1)+m) S ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * X) Y := by
  unfold mulRep
  rw [mul_smul_comm, mul_comm, ← headIntegral_mul_sel (mulK (m := (m+1)+m) S X Y) (ballPoly S β hβ) (selXB m)]
  congr 2
  unfold mulK
  rw [Fn.pull_mul, pull_pull_eq' (ballPoly S β hβ) (selPointMap S (selXB m)) (pairPM S ((m+1)+m))
    (selPointMap S (Fin.succ ∘ selXB m)) selXB_succ_eq]
  ring

/-! ### Closure -/

/-- **Uniform constancy of the product.** -/
theorem unifConst_mulRep {m : ℕ} {β : Values.Gamma (M := M)} {hβ : β ∈ S.base.gamma} {P Q : S.Fn (m+1)}
    (hP : UnifConst S β hβ P) (hQ : UnifConst S β hβ Q) : UnifConst S β hβ (mulRep S P Q) := by
  unfold UnifConst at hP hQ ⊢
  rw [mulRep_pull_addPM, mulRep_pull_projXDPM]
  have e : (ballPoly S β hβ).pull (selPointMap S (selXB m)) *
      (mulRep (m := (m+1)+m) S (P.pull (addPM S m)) (Q.pull (addPM S m)) -
        mulRep (m := (m+1)+m) S (P.pull (projXDPM S m)) (Q.pull (projXDPM S m))) =
      mulRep (m := (m+1)+m) S ((ballPoly S β hβ).pull (selPointMap S (selXB m)) *
          (Q.pull (addPM S m) - Q.pull (projXDPM S m))) (P.pull (addPM S m)) +
        mulRep (m := (m+1)+m) S ((ballPoly S β hβ).pull (selPointMap S (selXB m)) *
          (P.pull (addPM S m) - P.pull (projXDPM S m))) (Q.pull (projXDPM S m)) := by
    rw [← ind_mul_mulRep, ← ind_mul_mulRep, ← mul_add, mulRep_sub_left, mulRep_sub_left,
      mulRep_comm (S := S) (m := (m+1)+m) (Q.pull (addPM S m)) (P.pull (addPM S m)),
      mulRep_comm (S := S) (m := (m+1)+m) (Q.pull (projXDPM S m)) (P.pull (addPM S m))]
    congr 1
    abel
  rw [e]
  exact (LastInv.mulRep_left hQ _).add (LastInv.mulRep_left hP _)

/-- **`𝒮_n` is closed under the pointwise product.** -/
theorem schwartzRep_mulRep {m : ℕ} {F G : S.Fn (m+1)} (hF : SchwartzRep S F) (hG : SchwartzRep S G) :
    SchwartzRep S (mulRep S F G) := by
  obtain ⟨hF1, ⟨α₁, hα₁, hFX⟩, β₁, hβ₁, hFU⟩ := hF
  obtain ⟨hG1, _, β₂, hβ₂, hGU⟩ := hG
  have hmax : max β₁ β₂ ∈ S.base.gamma := by
    rcases max_choice β₁ β₂ with h | h <;> rw [h] <;> assumption
  exact ⟨mulRep_mem hF1 hG1, ⟨α₁, hα₁, XBound.mulRep_left hFX G⟩, max β₁ β₂, hmax,
    unifConst_mulRep (hFU.mono hmax (le_max_left _ _)) (hGU.mono hmax (le_max_right _ _))⟩

end FourierSection4
