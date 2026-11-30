import FourierSection4.Corollary412

/-!
# `𝒮_n` is closed under convolution

`schwartzRep_convRep`: if `F, G ∈ 𝒮_n` then `F * G ∈ 𝒮_n`. Uniform constancy of the convolution comes
from that of `G` alone: on `(x, c, d)`,

`𝟙(c)((f * g)(x + c) - (f * g)(x)) = 𝐪 ∫_{(y, b)} F(b, y) · 𝟙(c)(G(x - b + c, d - y) - G(x - b, d - y))`,

and the second factor is the uniform-constancy difference of `G` pulled back along
`ψ : (y, b, x, c, d) ↦ (x - b, c, d - y)`, which is compatible with shifts of `d`.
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

/-! ### The point maps on `(y, b, x, c, d)` -/

/-- The terms of `(y, b, x, c, d) ↦ (y, b, x + c, d)`. -/
def cATm (m : ℕ) : Fin (convN m + 1) → PTm M ((m+1)+(m+1)+((m+1)+1)+1) := fun k =>
  if h1 : k.val < m+1+1 then PTm.proj ⟨k.val, by omega⟩
  else if h2 : k.val < 2*m+3 then
    PTm.add (PTm.proj ⟨k.val, by omega⟩) (PTm.proj ⟨k.val + (m+1), by omega⟩)
  else PTm.proj (Fin.last _)

/-- The terms of `(y, b, x, c, d) ↦ (y, b, x, d)`. -/
def cPTm (m : ℕ) : Fin (convN m + 1) → PTm M ((m+1)+(m+1)+((m+1)+1)+1) := fun k =>
  if h1 : k.val < m+1+1 then PTm.proj ⟨k.val, by omega⟩
  else if h2 : k.val < 2*m+3 then PTm.proj ⟨k.val, by omega⟩
  else PTm.proj (Fin.last _)

/-- The terms of `ψ : (y, b, x, c, d) ↦ (x - b, c, d - y)`. -/
def psiCTm (m : ℕ) : Fin ((m+1)+(m+1)+1) → PTm M ((m+1)+(m+1)+((m+1)+1)+1) := fun k =>
  if h1 : k.val < m+1 then PTm.sub (PTm.proj ⟨k.val + (m+2), by omega⟩) (PTm.proj ⟨k.val + 1, by omega⟩)
  else if h2 : k.val < 2*m+2 then PTm.proj ⟨k.val + (m+2), by omega⟩
  else PTm.sub (PTm.proj (Fin.last _)) (PTm.proj 0)

variable (S) in
def cAPM (m : ℕ) : S.VFPointMap ((m+1)+(m+1)+((m+1)+1)) (convN m) :=
  ptmPointMap S (cATm m) (fun k => by unfold cATm; split_ifs <;> first | exact trivial | exact ⟨trivial, trivial⟩)

variable (S) in
def cPPM (m : ℕ) : S.VFPointMap ((m+1)+(m+1)+((m+1)+1)) (convN m) :=
  ptmPointMap S (cPTm m) (fun k => by unfold cPTm; split_ifs <;> exact trivial)

variable (S) in
def psiCPM (m : ℕ) : S.VFPointMap ((m+1)+(m+1)+((m+1)+1)) ((m+1)+(m+1)) :=
  ptmPointMap S (psiCTm m) (fun k => by unfold psiCTm; split_ifs <;> first | exact trivial | exact ⟨trivial, trivial⟩)

theorem cAPM_apply {m : ℕ} (w : Fin ((m+1)+(m+1)+((m+1)+1)+1) → VFType (M := M)) (k : Fin (convN m + 1)) :
    (cAPM S m).toFun w k =
      if h1 : k.val < m+1+1 then w ⟨k.val, by omega⟩
      else if h2 : k.val < 2*m+3 then w ⟨k.val, by omega⟩ + w ⟨k.val + (m+1), by omega⟩
      else w (Fin.last _) := by
  show (cATm m k).eval w = _
  unfold cATm
  split_ifs <;> rfl

theorem cPPM_apply {m : ℕ} (w : Fin ((m+1)+(m+1)+((m+1)+1)+1) → VFType (M := M)) (k : Fin (convN m + 1)) :
    (cPPM S m).toFun w k =
      if h1 : k.val < m+1+1 then w ⟨k.val, by omega⟩
      else if h2 : k.val < 2*m+3 then w ⟨k.val, by omega⟩
      else w (Fin.last _) := by
  show (cPTm m k).eval w = _
  unfold cPTm
  split_ifs <;> rfl

theorem psiCPM_apply {m : ℕ} (w : Fin ((m+1)+(m+1)+((m+1)+1)+1) → VFType (M := M)) (k : Fin ((m+1)+(m+1)+1)) :
    (psiCPM S m).toFun w k =
      if h1 : k.val < m+1 then w ⟨k.val + (m+2), by omega⟩ - w ⟨k.val + 1, by omega⟩
      else if h2 : k.val < 2*m+2 then w ⟨k.val + (m+2), by omega⟩
      else w (Fin.last _) - w 0 := by
  show (psiCTm m k).eval w = _
  unfold psiCTm
  split_ifs <;> rfl

/-! ### The lifts commute with the head integrals -/

theorem cAPM_append {m : ℕ} (z : Fin (m+1+1) → VFType (M := M)) (t : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (cAPM S m).toFun (appendPt (appendArity ((m+1)+(m+1)) (m+1)) z t) =
      appendPt (appendArity (m+1) (m+1)) z ((addPM S m).toFun t) := by
  funext k
  have hk := k.isLt
  simp only [convN] at hk
  rw [cAPM_apply]
  split_ifs with h1 h2
  · rw [appendPt_lt _ _ _ k h1, appendPt_lt _ _ _ (⟨k.val, by omega⟩ : Fin ((m+1)+(m+1)+((m+1)+1)+1)) h1]
  · rw [appendPt_ge _ _ _ k h1, appendPt_ge _ _ _ (⟨k.val, by omega⟩ : Fin ((m+1)+(m+1)+((m+1)+1)+1)) h1,
      appendPt_ge _ _ _ (⟨k.val + (m+1), by omega⟩ : Fin ((m+1)+(m+1)+((m+1)+1)+1)) (by simp only; omega)]
    have hi : k.val - (m+1+1) < m+1 := by omega
    rw [show (⟨k.val - (m+1+1), by omega⟩ : Fin (m+1+1)) = (⟨k.val - (m+1+1), hi⟩ : Fin (m+1)).castSucc from
      Fin.ext rfl, addPM_castSucc]
    exact congrArg₂ (· + ·) (congrArg t (Fin.ext (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)))) (congrArg t (Fin.ext (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))))
  · rw [appendPt_ge _ _ _ k h1, appendPt_ge _ _ _ (Fin.last ((m+1)+(m+1)+((m+1)+1))) (by simp only [Fin.val_last]; omega)]
    rw [show (⟨k.val - (m+1+1), by omega⟩ : Fin (m+1+1)) = Fin.last (m+1) from Fin.ext (by simp only [Fin.val_last]; omega),
      addPM_last]
    exact congrArg t (Fin.ext (by simp only [Fin.val_last]; omega))

theorem cPPM_append {m : ℕ} (z : Fin (m+1+1) → VFType (M := M)) (t : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (cPPM S m).toFun (appendPt (appendArity ((m+1)+(m+1)) (m+1)) z t) =
      appendPt (appendArity (m+1) (m+1)) z ((projXDPM S m).toFun t) := by
  funext k
  have hk := k.isLt
  simp only [convN] at hk
  rw [cPPM_apply]
  split_ifs with h1 h2
  · rw [appendPt_lt _ _ _ k h1, appendPt_lt _ _ _ (⟨k.val, by omega⟩ : Fin ((m+1)+(m+1)+((m+1)+1)+1)) h1]
  · rw [appendPt_ge _ _ _ k h1, appendPt_ge _ _ _ (⟨k.val, by omega⟩ : Fin ((m+1)+(m+1)+((m+1)+1)+1)) h1]
    have hi : k.val - (m+1+1) < m+1 := by omega
    rw [show (⟨k.val - (m+1+1), by omega⟩ : Fin (m+1+1)) = (⟨k.val - (m+1+1), hi⟩ : Fin (m+1)).castSucc from
      Fin.ext rfl, projXDPM_castSucc]
    exact congrArg t (Fin.ext (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)))
  · rw [appendPt_ge _ _ _ k h1, appendPt_ge _ _ _ (Fin.last ((m+1)+(m+1)+((m+1)+1))) (by simp only [Fin.val_last]; omega)]
    rw [show (⟨k.val - (m+1+1), by omega⟩ : Fin (m+1+1)) = Fin.last (m+1) from Fin.ext (by simp only [Fin.val_last]; omega),
      projXDPM_last]
    exact congrArg t (Fin.ext (by simp only [Fin.val_last]; omega))

/-! ### Points -/

/-- The selection of `(b, y)` from `(y, b, x, c, d)`. -/
def selBYC (m : ℕ) : Fin (m+1+1) → Fin ((m+1)+(m+1)+((m+1)+1)+1) :=
  Fin.lastCases ⟨0, by omega⟩ (fun i => ⟨i.val + 1, by omega⟩)

theorem projBY_cAPM {m : ℕ} (w : Fin ((m+1)+(m+1)+((m+1)+1)+1) → VFType (M := M)) :
    (projBY S m).toFun ((cAPM S m).toFun w) = (selPointMap S (selBYC m)).toFun w := by
  funext k
  show (cAPM S m).toFun w (idxBY m k) = w (selBYC m k)
  cases k using Fin.lastCases with
  | last => rw [idxBY_last, cAPM_apply, dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), selBYC, Fin.lastCases_last]
  | cast i =>
    rw [idxBY_castSucc, cAPM_apply, dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), selBYC, Fin.lastCases_castSucc]

theorem diffADBY_cAPM {m : ℕ} (w : Fin ((m+1)+(m+1)+((m+1)+1)+1) → VFType (M := M)) :
    (diffADBY S m).toFun ((cAPM S m).toFun w) = (addPM S m).toFun ((psiCPM S m).toFun w) := by
  funext k
  show (cAPM S m).toFun w (idxAD m k) - (cAPM S m).toFun w (idxBY m k) = _
  cases k using Fin.lastCases with
  | last =>
    rw [idxAD_last, idxBY_last, addPM_last, cAPM_apply, cAPM_apply, dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)),
      dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), psiCPM_apply, dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)),
      dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))]
    rfl
  | cast i =>
    rw [idxAD_castSucc, idxBY_castSucc, addPM_castSucc, cAPM_apply, cAPM_apply, dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)),
      dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), psiCPM_apply, psiCPM_apply,
      dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))]
    have e1 : (⟨(m + 2 + i.val) + (m+1), by omega⟩ : Fin ((m+1)+(m+1)+((m+1)+1)+1)) =
        ⟨(idxB m i).val + (m+2), by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)⟩ := Fin.ext (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))
    have e2 : (⟨m + 2 + i.val, by omega⟩ : Fin ((m+1)+(m+1)+((m+1)+1)+1)) =
        ⟨(idxX m i).val + (m+2), by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)⟩ := Fin.ext (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))
    have e3 : (⟨i.val + 1, by omega⟩ : Fin ((m+1)+(m+1)+((m+1)+1)+1)) =
        ⟨(idxX m i).val + 1, by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)⟩ := Fin.ext (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))
    rw [e1, e2, e3]
    ring

theorem diffADBY_cPPM {m : ℕ} (w : Fin ((m+1)+(m+1)+((m+1)+1)+1) → VFType (M := M)) :
    (diffADBY S m).toFun ((cPPM S m).toFun w) = (projXDPM S m).toFun ((psiCPM S m).toFun w) := by
  funext k
  show (cPPM S m).toFun w (idxAD m k) - (cPPM S m).toFun w (idxBY m k) = _
  cases k using Fin.lastCases with
  | last =>
    rw [idxAD_last, idxBY_last, projXDPM_last, cPPM_apply, cPPM_apply, dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)),
      dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), psiCPM_apply, dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)),
      dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))]
    rfl
  | cast i =>
    rw [idxAD_castSucc, idxBY_castSucc, projXDPM_castSucc, cPPM_apply, cPPM_apply, dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)),
      dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), psiCPM_apply, dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))]
    have e2 : (⟨m + 2 + i.val, by omega⟩ : Fin ((m+1)+(m+1)+((m+1)+1)+1)) =
        ⟨(idxX m i).val + (m+2), by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)⟩ := Fin.ext (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))
    have e3 : (⟨i.val + 1, by omega⟩ : Fin ((m+1)+(m+1)+((m+1)+1)+1)) =
        ⟨(idxX m i).val + 1, by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)⟩ := Fin.ext (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))
    rw [e2, e3]

theorem selXB_psiCPM {m : ℕ} (w : Fin ((m+1)+(m+1)+((m+1)+1)+1) → VFType (M := M)) :
    (selPointMap S (selXB m)).toFun ((psiCPM S m).toFun w) =
      (selPointMap S (shiftIdx ((m+1)+1) (selXB m))).toFun w := by
  funext i
  rw [selXB_apply, psiCPM_apply, dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))]
  show w _ = w (shiftIdx ((m+1)+1) (selXB m) i)
  congr 1
  exact Fin.ext (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega))

theorem selBYC_ignoreLast {m : ℕ} (x x' : Fin ((m+1)+(m+1)+((m+1)+1)+1) → VFType (M := M))
    (hin : ∀ i : Fin ((m+1)+(m+1)+((m+1)+1)), x' i.castSucc = x i.castSucc) :
    (selPointMap S (selBYC m)).toFun x' = (selPointMap S (selBYC m)).toFun x := by
  funext k
  show x' (selBYC m k) = x (selBYC m k)
  cases k using Fin.lastCases with
  | last =>
    rw [selBYC, Fin.lastCases_last]
    exact hin ⟨0, by omega⟩
  | cast i =>
    rw [selBYC, Fin.lastCases_castSucc]
    exact hin ⟨i.val + 1, by omega⟩

theorem psiCPM_shift {m : ℕ} (x x' : Fin ((m+1)+(m+1)+((m+1)+1)+1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin ((m+1)+(m+1)+((m+1)+1)), x' i.castSucc = x i.castSucc)
    (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    (∀ i : Fin ((m+1)+(m+1)), (psiCPM S m).toFun x' i.castSucc = (psiCPM S m).toFun x i.castSucc) ∧
      (psiCPM S m).toFun x' (Fin.last _) = (psiCPM S m).toFun x (Fin.last _) - e := by
  have hin' : ∀ (v : ℕ) (hv : v < (m+1)+(m+1)+((m+1)+1)), x' ⟨v, by omega⟩ = x ⟨v, by omega⟩ :=
    fun v hv => hin ⟨v, hv⟩
  refine ⟨fun i => ?_, ?_⟩
  · have hi := i.isLt
    rw [psiCPM_apply, psiCPM_apply]
    simp only [Fin.coe_castSucc]
    split_ifs with h1 h2
    · rw [hin' _ (by omega), hin' _ (by omega)]
    · rw [hin' _ (by omega)]
    · exfalso; omega
  · rw [psiCPM_apply, psiCPM_apply, dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)),
      dif_neg (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), hlast, show x' 0 = x 0 from hin' 0 (by omega)]
    ring

/-! ### Closure -/

/-- **Uniform constancy of a convolution** follows from that of the second factor. -/
theorem unifConst_convRep {m : ℕ} {β : Values.Gamma (M := M)} {hβ : β ∈ S.base.gamma} (F : S.Fn (m+1))
    {G : S.Fn (m+1)} (hG : UnifConst S β hβ G) : UnifConst S β hβ (convRep S F G) := by
  unfold UnifConst at hG ⊢
  have hA : (convRep S F G).pull (addPM S m) =
      S.q • Fn.headIntegralIter ((m+1)+1) ((convK S F G).pull (cAPM S m)) := by
    unfold convRep
    rw [Fn.pull_smul, headIntegralIter_pull (P := m+1) (Q := (m+1)+(m+1)) (j := m+1) _ _ _ cAPM_append]
  have hP : (convRep S F G).pull (projXDPM S m) =
      S.q • Fn.headIntegralIter ((m+1)+1) ((convK S F G).pull (cPPM S m)) := by
    unfold convRep
    rw [Fn.pull_smul, headIntegralIter_pull (P := m+1) (Q := (m+1)+(m+1)) (j := m+1) _ _ _ cPPM_append]
  have hsub : ∀ X Y : S.Fn ((m+1)+(m+1)+((m+1)+1)),
      Fn.headIntegralIter ((m+1)+1) X - Fn.headIntegralIter ((m+1)+1) Y = Fn.headIntegralIter ((m+1)+1) (X - Y) := by
    intro X Y
    have h := Fn.headIntegralIter_add (p := (m+1)+(m+1)) ((m+1)+1) (X - Y) Y
    rw [sub_add_cancel] at h
    exact (eq_sub_of_add_eq h.symm).symm
  have hK : ((convK S F G).pull (cAPM S m) - (convK S F G).pull (cPPM S m)) *
      (ballPoly S β hβ).pull (selPointMap S (shiftIdx ((m+1)+1) (selXB m))) =
      F.pull (selPointMap S (selBYC m)) *
        ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (G.pull (addPM S m) - G.pull (projXDPM S m))).pull
          (psiCPM S m) := by
    unfold convK
    rw [Fn.pull_mul, Fn.pull_mul, Fn.pull_mul, pull_sub',
      pull_pull_eq' F (projBY S m) (cAPM S m) (selPointMap S (selBYC m)) projBY_cAPM,
      pull_pull_eq' F (projBY S m) (cPPM S m) (selPointMap S (selBYC m)) (fun w => by
        funext k
        show (cPPM S m).toFun w (idxBY m k) = w (selBYC m k)
        cases k using Fin.lastCases with
        | last => rw [idxBY_last, cPPM_apply, dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), selBYC, Fin.lastCases_last]
        | cast i => rw [idxBY_castSucc, cPPM_apply, dif_pos (by first | omega | (simp [idxX, idxB, convN, shiftIdx] <;> omega)), selBYC, Fin.lastCases_castSucc]),
      pull_pull_congr G (diffADBY S m) (cAPM S m) (addPM S m) (psiCPM S m) diffADBY_cAPM,
      pull_pull_congr G (diffADBY S m) (cPPM S m) (projXDPM S m) (psiCPM S m) diffADBY_cPPM,
      pull_pull_eq' (ballPoly S β hβ) (selPointMap S (selXB m)) (psiCPM S m)
        (selPointMap S (shiftIdx ((m+1)+1) (selXB m))) selXB_psiCPM]
    ring
  rw [hA, hP, ← smul_sub, mul_smul_comm, hsub, mul_comm,
    ← headIntegralIter_mul_sel (ballPoly S β hβ) ((m+1)+1) _ (selXB m), hK]
  exact LastInv.smul (LastInv.headIntegralIter ((m+1)+1)
    (LastInv.mul (LastInv.pull_ignoreLast _ selBYC_ignoreLast F) (LastInv.pull_shift _ psiCPM_shift hG))) S.q

/-- **`𝒮_n` is closed under convolution.** -/
theorem schwartzRep_convRep {m : ℕ} {F G : S.Fn (m+1)} (hF : SchwartzRep S F) (hG : SchwartzRep S G) :
    SchwartzRep S (convRep S F G) := by
  obtain ⟨hF1, ⟨α₁, hα₁, hFX⟩, _⟩ := hF
  obtain ⟨hG1, ⟨α₂, hα₂, hGX⟩, β₂, hβ₂, hGU⟩ := hG
  exact ⟨convRep_mem hF1 hG1, ⟨_, min_gamma_mem hα₁ hα₂, XBound.convRep hFX hGX⟩, β₂, hβ₂,
    unifConst_convRep F hGU⟩

/-! ### Corollary 4.12 -/

/-- **Corollary 4.12**: for `F, G ∈ 𝒮_n` there are `δ₁, δ₂, δ₃ ∈ Γ(S)` such that the cut-offs
`fourierCut δ₁ F`, `fourierCut δ₂ G`, `fourierCut δ₃ (F G)` represent `𝓕f`, `𝓕g`, `𝓕(fg)` and lie in
`𝒮_n` (Corollary 4.11), and `𝓕(fg) = 𝓕f * 𝓕g`: `fourierCut δ₃ (F G)` and
`fourierCut δ₁ F * fourierCut δ₂ G` represent the same function. -/
theorem fourier_mul_schwartz {m : ℕ} {F G : S.Fn (m+1)} (hF : SchwartzRep S F) (hG : SchwartzRep S G) :
    ∃ (δ₁ : Values.Gamma (M := M)) (hδ₁ : δ₁ ∈ S.base.gamma) (δ₂ : Values.Gamma (M := M))
      (hδ₂ : δ₂ ∈ S.base.gamma) (δ₃ : Values.Gamma (M := M)) (hδ₃ : δ₃ ∈ S.base.gamma),
      HatBounded δ₁ hδ₁ F ∧ HatBounded δ₂ hδ₂ G ∧ HatBounded δ₃ hδ₃ (mulRep S F G) ∧
      SchwartzRep S (fourierCut S δ₁ hδ₁ F) ∧ SchwartzRep S (fourierCut S δ₂ hδ₂ G) ∧
      SchwartzRep S (fourierCut S δ₃ hδ₃ (mulRep S F G)) ∧
      LastInv S OOset (fourierCut S δ₃ hδ₃ (mulRep S F G) -
        convRep S (fourierCut S δ₁ hδ₁ F) (fourierCut S δ₂ hδ₂ G)) := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, δ₃, hδ₃, h1, h2, h3, hS₁, hS₂, hS₃, hconv⟩ := fourier_mul_schwartz_of hF hG
  exact ⟨δ₁, hδ₁, δ₂, hδ₂, δ₃, hδ₃, h1, h2, h3, hS₁, hS₂, hS₃, hconv (schwartzRep_convRep hS₁ hS₂)⟩

end FourierSection4
