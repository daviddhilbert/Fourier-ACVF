import FourierSection4.Plancherel

/-!
# The classical form of the Plancherel formula on `ifn^b`

`lebIter_mulRep_fourierRep`: for all representatives `F`, `G`,
`leb(F̂ · G) = leb(F · Ĝ)` exactly, i.e. `∫ 𝓕(f) g = ∫ f 𝓕(g)` "by Fubini only", as in the paper.

Both sides are `𝐪 leb` of a function of `(x, y, b, d)` (`lebIter_mulRep_fourier_left/right`):
`F(x, y - x·b) G(b, d - y)` in the order `(x, y, b)` and `G(b, d - y - b·x) F(x, y)` in the order
`(b, y, x)`. After permuting both to the order `(y, b, x)` (`lebIter_pull_perm`), they differ by the
translation `y ↦ y + x·b` of the head coordinate (`headIntegral_eq_of_aff`).

`plancherel_classical_ifnb`: for integrable `F`, `G` vanishing outside polydiscs `𝔬(0, α)`, `𝔬(0, β)`
(`α, β ∈ Γ(S)`), `∫ f̂ g = ∫ f ĝ` in `KCC`, with `f̂` and `ĝ` cut off at `β` and `α` (`f̂ g` only sees
`f̂` on the support of `g`).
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

/-! ### Keeping the block and acting on the tail -/

/-- The terms of `(z; t) ↦ (z; b, y)` (`pairPM` on the tail `t = (y, b, d)`), `z ∈ VF^{m+1}`. -/
def th1Tm (m : ℕ) : Fin ((m+1)+(m+1)+1) → PTm M ((m+2)+(m+1)+1) := fun k =>
  if h1 : k.val < m+1 then PTm.proj ⟨k.val, by omega⟩
  else if h2 : k.val < 2*m+2 then PTm.proj ⟨k.val + 1, by omega⟩
  else PTm.proj ⟨m+1, by omega⟩

/-- The terms of `(z; t) ↦ (z; x, d - y)` (`shiftPointMap` on the tail `t = (y, x, d)`). -/
def th2Tm (m : ℕ) : Fin ((m+1)+(m+1)+1) → PTm M ((m+2)+(m+1)+1) := fun k =>
  if h1 : k.val < m+1 then PTm.proj ⟨k.val, by omega⟩
  else if h2 : k.val < 2*m+2 then PTm.proj ⟨k.val + 1, by omega⟩
  else PTm.sub (PTm.proj (Fin.last _)) (PTm.proj ⟨m+1, by omega⟩)

variable (S) in
def th1PM (m : ℕ) : S.VFPointMap ((m+2)+(m+1)) ((m+1)+(m+1)) :=
  ptmPointMap S (th1Tm m) (fun k => by unfold th1Tm; split_ifs <;> exact trivial)

variable (S) in
def th2PM (m : ℕ) : S.VFPointMap ((m+2)+(m+1)) ((m+1)+(m+1)) :=
  ptmPointMap S (th2Tm m) (fun k => by unfold th2Tm; split_ifs <;> first | exact trivial | exact ⟨trivial, trivial⟩)

theorem th1PM_apply {m : ℕ} (w : Fin ((m+2)+(m+1)+1) → VFType (M := M)) (k : Fin ((m+1)+(m+1)+1)) :
    (th1PM S m).toFun w k =
      if h1 : k.val < m+1 then w ⟨k.val, by omega⟩
      else if h2 : k.val < 2*m+2 then w ⟨k.val + 1, by omega⟩
      else w ⟨m+1, by omega⟩ := by
  show (th1Tm m k).eval w = _
  unfold th1Tm
  split_ifs <;> rfl

theorem th2PM_apply {m : ℕ} (w : Fin ((m+2)+(m+1)+1) → VFType (M := M)) (k : Fin ((m+1)+(m+1)+1)) :
    (th2PM S m).toFun w k =
      if h1 : k.val < m+1 then w ⟨k.val, by omega⟩
      else if h2 : k.val < 2*m+2 then w ⟨k.val + 1, by omega⟩
      else w (Fin.last _) - w ⟨m+1, by omega⟩ := by
  show (th2Tm m k).eval w = _
  unfold th2Tm
  split_ifs <;> rfl

theorem th1PM_append {m : ℕ} (z : Fin (m+1) → VFType (M := M)) (t : Fin (m+2+1) → VFType (M := M)) :
    (th1PM S m).toFun (appendPt (appendArity (m+2) m) z t) = appendPt (appendArity (m+1) m) z ((pairPM S m).toFun t) := by
  funext k
  have hk := k.isLt
  rw [th1PM_apply]
  split_ifs with h1 h2
  · rw [appendPt_lt _ _ _ k h1, appendPt_lt _ _ _ (⟨k.val, by omega⟩ : Fin ((m+2)+(m+1)+1)) h1]
  · rw [appendPt_ge _ _ _ k h1, appendPt_ge _ _ _ (⟨k.val + 1, by omega⟩ : Fin ((m+2)+(m+1)+1)) (by simp only; omega)]
    have hi : k.val - (m+1) < m+1 := by omega
    rw [show (⟨k.val - (m+1), by omega⟩ : Fin (m+1+1)) = (⟨k.val - (m+1), hi⟩ : Fin (m+1)).castSucc from Fin.ext rfl,
      pairPM_castSucc]
    exact congrArg t (Fin.ext (by simp; omega))
  · rw [appendPt_ge _ _ _ k h1, appendPt_ge _ _ _ (⟨m+1, by omega⟩ : Fin ((m+2)+(m+1)+1)) (by simp only; omega)]
    rw [show (⟨k.val - (m+1), by omega⟩ : Fin (m+1+1)) = Fin.last (m+1) from Fin.ext (by simp; omega), pairPM_last]
    exact congrArg t (Fin.ext (by simp))

theorem th2PM_append {m : ℕ} (z : Fin (m+1) → VFType (M := M)) (t : Fin (m+2+1) → VFType (M := M)) :
    (th2PM S m).toFun (appendPt (appendArity (m+2) m) z t) =
      appendPt (appendArity (m+1) m) z ((shiftPointMap S m).toFun t) := by
  funext k
  have hk := k.isLt
  rw [th2PM_apply]
  split_ifs with h1 h2
  · rw [appendPt_lt _ _ _ k h1, appendPt_lt _ _ _ (⟨k.val, by omega⟩ : Fin ((m+2)+(m+1)+1)) h1]
  · rw [appendPt_ge _ _ _ k h1, appendPt_ge _ _ _ (⟨k.val + 1, by omega⟩ : Fin ((m+2)+(m+1)+1)) (by simp only; omega)]
    have hi : k.val - (m+1) < m+1 := by omega
    rw [show (⟨k.val - (m+1), by omega⟩ : Fin (m+1+1)) = (⟨k.val - (m+1), hi⟩ : Fin (m+1)).castSucc from Fin.ext rfl,
      shiftPointMap_castSucc]
    exact congrArg t (Fin.ext (by simp; omega))
  · rw [appendPt_ge _ _ _ k h1, appendPt_ge _ _ _ (⟨m+1, by omega⟩ : Fin ((m+2)+(m+1)+1)) (by simp only; omega),
      appendPt_ge _ _ _ (Fin.last _) (by simp only [Fin.val_last]; omega)]
    rw [show (⟨k.val - (m+1), by omega⟩ : Fin (m+1+1)) = Fin.last (m+1) from Fin.ext (by simp; omega),
      shiftPointMap_last]
    exact congrArg₂ (· - ·) (congrArg t (Fin.ext (by first | omega | (simp <;> omega)))) (congrArg t (Fin.ext (by simp)))

/-! ### Both sides as full integrals -/

/-- `leb(F̂ · G) = 𝐪 leb` of `F(x, y - x·b) G(b, d - y)` on `(x, y, b, d)`. -/
theorem lebIter_mulRep_fourier_left {m : ℕ} (F G : S.Fn (m+1)) :
    lebIter (m+1) (mulRep S (fourierRep S F) G) = S.q • lebIter ((m+2)+(m+1))
      ((fourierKernel S F).pull (th1PM S m) *
        (G.pull (shiftPointMap S m)).pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1))))) := by
  unfold mulRep
  rw [lebIter_smul]
  congr 1
  show lebIter (m+2) (mulK S (fourierRep S F) G) = _
  unfold mulK fourierRep
  rw [headIntegralIter_pull (P := m+1) (Q := m+2) (j := m) _ _ (th1PM S m) th1PM_append]
  have e := headIntegralIter_mul_sel (G.pull (shiftPointMap S m)) (m+1) ((fourierKernel S F).pull (th1PM S m))
    (id : Fin (m+2+1) → Fin (m+2+1))
  rw [pull_selId] at e
  rw [← e]
  exact (lebIter_headIntegralIter (p := m+2) (m+1) _).symm

/-- `leb(F · Ĝ) = 𝐪 leb` of `G(b, d - y - b·x) F(x, y)` on `(b, y, x, d)`. -/
theorem lebIter_mulRep_fourier_right {m : ℕ} (F G : S.Fn (m+1)) :
    lebIter (m+1) (mulRep S F (fourierRep S G)) = S.q • lebIter ((m+2)+(m+1))
      ((fourierKernel S G).pull (th2PM S m) *
        (F.pull (pairPM S m)).pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1))))) := by
  unfold mulRep
  rw [lebIter_smul]
  congr 1
  show lebIter (m+2) (mulK S F (fourierRep S G)) = _
  unfold mulK fourierRep
  rw [headIntegralIter_pull (P := m+1) (Q := m+2) (j := m) _ _ (th2PM S m) th2PM_append, mul_comm]
  have e := headIntegralIter_mul_sel (F.pull (pairPM S m)) (m+1) ((fourierKernel S G).pull (th2PM S m))
    (id : Fin (m+2+1) → Fin (m+2+1))
  rw [pull_selId] at e
  rw [← e]
  exact (lebIter_headIntegralIter (p := m+2) (m+1) _).symm

/-! ### The permutations `(x, y, b) → (y, b, x)` and `(b, y, x) → (y, b, x)` -/

def fLc (m k : ℕ) : ℕ := if k < m+1 then k + (m+2) else if k = m+1 then 0 else k - (m+1)
def gLc (m j : ℕ) : ℕ := if j = 0 then m+1 else if j < m+2 then j + (m+1) else j - (m+2)
def fRc (m k : ℕ) : ℕ := if k < m+1 then k + 1 else if k = m+1 then 0 else k
def gRc (m j : ℕ) : ℕ := if j = 0 then m+1 else if j < m+2 then j - 1 else j

/-- The `k`-th coordinate of `(x, y, b)` is the `σL k`-th coordinate of `(y, b, x)`. -/
def sigL (m : ℕ) : Equiv.Perm (Fin ((m+2)+m+1)) where
  toFun k := ⟨fLc m k.val, by have := k.isLt; unfold fLc; split_ifs <;> omega⟩
  invFun k := ⟨gLc m k.val, by have := k.isLt; unfold gLc; split_ifs <;> omega⟩
  left_inv k := Fin.ext (by have := k.isLt; show gLc m (fLc m k.val) = k.val; unfold fLc; split_ifs <;> (unfold gLc; split_ifs <;> first | omega | (exfalso; assumption)))
  right_inv k := Fin.ext (by have := k.isLt; show fLc m (gLc m k.val) = k.val; unfold gLc; split_ifs <;> (unfold fLc; split_ifs <;> first | omega | (exfalso; assumption)))

/-- The `k`-th coordinate of `(b, y, x)` is the `σR k`-th coordinate of `(y, b, x)`. -/
def sigR (m : ℕ) : Equiv.Perm (Fin ((m+2)+m+1)) where
  toFun k := ⟨fRc m k.val, by have := k.isLt; unfold fRc; split_ifs <;> omega⟩
  invFun k := ⟨gRc m k.val, by have := k.isLt; unfold gRc; split_ifs <;> omega⟩
  left_inv k := Fin.ext (by have := k.isLt; show gRc m (fRc m k.val) = k.val; unfold fRc; split_ifs <;> (unfold gRc; split_ifs <;> first | omega | (exfalso; assumption)))
  right_inv k := Fin.ext (by have := k.isLt; show fRc m (gRc m k.val) = k.val; unfold gRc; split_ifs <;> (unfold fRc; split_ifs <;> first | omega | (exfalso; assumption)))

theorem permPM_apply {n : ℕ} (σ : Fin (n+1) → Fin (n+1)) (z : Fin (n+1) → VFType (M := M)) (v : Fin (n+1)) :
    (permPointMap S σ).toFun z v = z (σ v) := rfl

theorem consPerm_castSucc {m : ℕ} (σ : Equiv.Perm (Fin ((m+2)+m+1))) (y : VFType (M := M))
    (t : Fin ((m+2)+m+1) → VFType (M := M)) (v : ℕ) (hv : v < (m+2)+m+1) (w : ℕ) (hw : (σ ⟨v, hv⟩).val = w + 1) :
    (permPointMap S (liftPerm σ)).toFun (Fin.cons y t) ⟨v, by omega⟩ = t ⟨w, by have := (σ ⟨v, hv⟩).isLt; omega⟩ := by
  rw [permPM_apply, show (⟨v, by omega⟩ : Fin ((m+2)+m+1+1)) = Fin.castSucc ⟨v, hv⟩ from rfl, liftPerm_castSucc',
    show (σ ⟨v, hv⟩).castSucc = (⟨w + 1, by have := (σ ⟨v, hv⟩).isLt; omega⟩ : Fin ((m+2)+m+1+1)) from
      Fin.ext ((Fin.coe_castSucc _).trans hw)]
  exact cons_at_succ y t w _

theorem consPerm_zero {m : ℕ} (σ : Equiv.Perm (Fin ((m+2)+m+1))) (y : VFType (M := M))
    (t : Fin ((m+2)+m+1) → VFType (M := M)) (v : ℕ) (hv : v < (m+2)+m+1) (hw : (σ ⟨v, hv⟩).val = 0) :
    (permPointMap S (liftPerm σ)).toFun (Fin.cons y t) ⟨v, by omega⟩ = y := by
  rw [permPM_apply, show (⟨v, by omega⟩ : Fin ((m+2)+m+1+1)) = Fin.castSucc ⟨v, hv⟩ from rfl, liftPerm_castSucc',
    show (σ ⟨v, hv⟩).castSucc = (⟨0, by omega⟩ : Fin ((m+2)+m+1+1)) from Fin.ext ((Fin.coe_castSucc _).trans hw)]
  rfl

theorem consPerm_last {m : ℕ} (σ : Equiv.Perm (Fin ((m+2)+m+1))) (y : VFType (M := M))
    (t : Fin ((m+2)+m+1) → VFType (M := M)) :
    (permPointMap S (liftPerm σ)).toFun (Fin.cons y t) (Fin.last _) = t (Fin.last _) := by
  rw [permPM_apply, liftPerm_last']
  exact Fin.cons_succ (α := fun _ => VFType (M := M)) y t (Fin.last _)

/-! ### The points -/

theorem pFL {m : ℕ} (y : VFType (M := M)) (t : Fin ((m+2)+m+1) → VFType (M := M)) :
    (twistBig S m).toFun ((th1PM S m).toFun ((permPointMap S (liftPerm (sigL m))).toFun (Fin.cons y t))) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => t ⟨i.val + (m+1), by omega⟩)
        (y - ∑ i : Fin (m+1), t ⟨i.val + (m+1), by omega⟩ * t ⟨i.val, by omega⟩) := by
  have hx : ∀ i : Fin (m+1), (th1PM S m).toFun ((permPointMap S (liftPerm (sigL m))).toFun (Fin.cons y t)) (idxX m i) =
      t ⟨i.val + (m+1), by omega⟩ := fun i => by
    have hi := i.isLt
    rw [th1PM_apply, dif_pos (show (idxX m i).val < m+1 from hi)]
    exact consPerm_castSucc _ y t i.val (by omega) _
      (by show fLc m i.val = i.val + (m+1) + 1; unfold fLc; rw [if_pos hi]; omega)
  have hb : ∀ i : Fin (m+1), (th1PM S m).toFun ((permPointMap S (liftPerm (sigL m))).toFun (Fin.cons y t)) (idxB m i) =
      t ⟨i.val, by omega⟩ := fun i => by
    have hi := i.isLt
    rw [th1PM_apply, dif_neg (show ¬ (idxB m i).val < m+1 by show ¬ (m+1) + i.val < m+1; omega),
      dif_pos (show (idxB m i).val < 2*m+2 by show (m+1) + i.val < 2*m+2; omega)]
    exact consPerm_castSucc _ y t ((m+1) + i.val + 1) (by omega) _
      (by show fLc m ((m+1) + i.val + 1) = i.val + 1; unfold fLc; rw [if_neg (by omega), if_neg (by omega)]; omega)
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [twistBig_last, Fin.snoc_last]
    simp only [hx, hb]
    congr 1
    rw [th1PM_apply, dif_neg (show ¬ (Fin.last ((m+1)+(m+1))).val < m+1 by simp only [Fin.val_last]; omega),
      dif_neg (show ¬ (Fin.last ((m+1)+(m+1))).val < 2*m+2 by simp only [Fin.val_last]; omega)]
    exact consPerm_zero _ y t (m+1) (by omega) (by show fLc m (m+1) = 0; unfold fLc; simp)
  | cast i => rw [twistBig_castSucc, hx, Fin.snoc_castSucc]

theorem pGL {m : ℕ} (y : VFType (M := M)) (t : Fin ((m+2)+m+1) → VFType (M := M)) :
    (shiftPointMap S m).toFun ((selPointMap S (shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)))).toFun
      ((permPointMap S (liftPerm (sigL m))).toFun (Fin.cons y t))) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => t ⟨i.val, by omega⟩) (t (Fin.last _) - y) := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [shiftPointMap_last, Fin.snoc_last]
    show (permPointMap S (liftPerm (sigL m))).toFun (Fin.cons y t) (shiftIdx (m+1) id (Fin.last _)) -
      (permPointMap S (liftPerm (sigL m))).toFun (Fin.cons y t) (shiftIdx (m+1) id 0) = _
    rw [show shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)) (Fin.last _) = Fin.last ((m+2)+m+1) from
      Fin.ext (by simp [shiftIdx]; omega), consPerm_last,
      show shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)) 0 = ⟨m+1, by omega⟩ from Fin.ext (by simp [shiftIdx]),
      consPerm_zero _ y t (m+1) (by omega) (by show fLc m (m+1) = 0; unfold fLc; simp)]
  | cast i =>
    have hi := i.isLt
    rw [shiftPointMap_castSucc, Fin.snoc_castSucc]
    show (permPointMap S (liftPerm (sigL m))).toFun (Fin.cons y t) (shiftIdx (m+1) id i.castSucc.succ) = _
    rw [show shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)) i.castSucc.succ = ⟨i.val + (m+2), by omega⟩ from
      Fin.ext (by simp [shiftIdx]; omega)]
    exact consPerm_castSucc _ y t (i.val + (m+2)) (by omega) i.val
      (by show fLc m (i.val + (m+2)) = i.val + 1; unfold fLc; rw [if_neg (by omega), if_neg (by omega)]; omega)

theorem pFR {m : ℕ} (y : VFType (M := M)) (t : Fin ((m+2)+m+1) → VFType (M := M)) :
    (pairPM S m).toFun ((selPointMap S (shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)))).toFun
      ((permPointMap S (liftPerm (sigR m))).toFun (Fin.cons y t))) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => t ⟨i.val + (m+1), by omega⟩) y := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [pairPM_last, Fin.snoc_last]
    show (permPointMap S (liftPerm (sigR m))).toFun (Fin.cons y t) (shiftIdx (m+1) id 0) = _
    rw [show shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)) 0 = ⟨m+1, by omega⟩ from Fin.ext (by simp [shiftIdx])]
    exact consPerm_zero _ y t (m+1) (by omega) (by show fRc m (m+1) = 0; unfold fRc; simp)
  | cast i =>
    have hi := i.isLt
    rw [pairPM_castSucc, Fin.snoc_castSucc]
    show (permPointMap S (liftPerm (sigR m))).toFun (Fin.cons y t) (shiftIdx (m+1) id i.castSucc.succ) = _
    rw [show shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)) i.castSucc.succ = ⟨i.val + (m+2), by omega⟩ from
      Fin.ext (by simp [shiftIdx]; omega)]
    exact consPerm_castSucc _ y t (i.val + (m+2)) (by omega) (i.val + (m+1))
      (by show fRc m (i.val + (m+2)) = i.val + (m+1) + 1; unfold fRc; rw [if_neg (by omega), if_neg (by omega)]; omega)

theorem pGR {m : ℕ} (y : VFType (M := M)) (t : Fin ((m+2)+m+1) → VFType (M := M)) :
    (twistBig S m).toFun ((th2PM S m).toFun ((permPointMap S (liftPerm (sigR m))).toFun (Fin.cons y t))) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => t ⟨i.val, by omega⟩)
        (t (Fin.last _) - y - ∑ i : Fin (m+1), t ⟨i.val, by omega⟩ * t ⟨i.val + (m+1), by omega⟩) := by
  have hx : ∀ i : Fin (m+1), (th2PM S m).toFun ((permPointMap S (liftPerm (sigR m))).toFun (Fin.cons y t)) (idxX m i) =
      t ⟨i.val, by omega⟩ := fun i => by
    have hi := i.isLt
    rw [th2PM_apply, dif_pos (show (idxX m i).val < m+1 from hi)]
    exact consPerm_castSucc _ y t i.val (by omega) i.val
      (by show fRc m i.val = i.val + 1; unfold fRc; rw [if_pos hi])
  have hb : ∀ i : Fin (m+1), (th2PM S m).toFun ((permPointMap S (liftPerm (sigR m))).toFun (Fin.cons y t)) (idxB m i) =
      t ⟨i.val + (m+1), by omega⟩ := fun i => by
    have hi := i.isLt
    rw [th2PM_apply, dif_neg (show ¬ (idxB m i).val < m+1 by show ¬ (m+1) + i.val < m+1; omega),
      dif_pos (show (idxB m i).val < 2*m+2 by show (m+1) + i.val < 2*m+2; omega)]
    exact consPerm_castSucc _ y t ((m+1) + i.val + 1) (by omega) (i.val + (m+1))
      (by show fRc m ((m+1) + i.val + 1) = i.val + (m+1) + 1; unfold fRc; rw [if_neg (by omega), if_neg (by omega)]; omega)
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [twistBig_last, Fin.snoc_last]
    simp only [hx, hb]
    congr 1
    rw [th2PM_apply, dif_neg (show ¬ (Fin.last ((m+1)+(m+1))).val < m+1 by simp only [Fin.val_last]; omega),
      dif_neg (show ¬ (Fin.last ((m+1)+(m+1))).val < 2*m+2 by simp only [Fin.val_last]; omega)]
    exact congrArg₂ (· - ·) (consPerm_last _ y t)
      (consPerm_zero _ y t (m+1) (by omega) (by show fRc m (m+1) = 0; unfold fRc; simp))
  | cast i => rw [twistBig_castSucc, hx, Fin.snoc_castSucc]

/-! ### The identity -/

theorem value_pull_pull {k n p : ℕ} (A : S.Fn n) (a : S.VFPointMap p n) (b : S.VFPointMap k p)
    (w : Fin (k+1) → VFType (M := M)) :
    ((A.pull a).pull b).value w = krcExt (FourierSection3.Le.trans' (a.le _) (b.le w)) (A.value (a.toFun (b.toFun w))) :=
  (Fn.value_pull _ _ _).trans ((congrArg _ (Fn.value_pull _ _ _)).trans (krcExt_comp _ _ _))

/-- **The classical form of the Plancherel formula, on representatives**: `leb(F̂ · G) = leb(F · Ĝ)`
for all `F`, `G` (Fubini and a translation only). -/
theorem lebIter_mulRep_fourierRep {m : ℕ} (F G : S.Fn (m+1)) :
    lebIter (m+1) (mulRep S (fourierRep S F) G) = lebIter (m+1) (mulRep S F (fourierRep S G)) := by
  rw [lebIter_mulRep_fourier_left, lebIter_mulRep_fourier_right]
  congr 1
  have hL := lebIter_pull_perm (m := (m+2)+m) (sigL m)
    ((fourierKernel S F).pull (th1PM S m) *
      (G.pull (shiftPointMap S m)).pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)))))
  have hR := lebIter_pull_perm (m := (m+2)+m) (sigR m)
    ((fourierKernel S G).pull (th2PM S m) *
      (F.pull (pairPM S m)).pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)))))
  refine hL.symm.trans (Eq.trans ?_ hR)
  show lebIter ((m+2)+m) (Fn.headIntegral (((fourierKernel S F).pull (th1PM S m) *
      (G.pull (shiftPointMap S m)).pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1))))).pull
        (permPointMap S (liftPerm (sigL m))))) =
    lebIter ((m+2)+m) (Fn.headIntegral (((fourierKernel S G).pull (th2PM S m) *
      (F.pull (pairPM S m)).pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1))))).pull
        (permPointMap S (liftPerm (sigR m)))))
  congr 1
  refine (headIntegral_eq_of_aff (k := (m+2)+m) _ _ false
    (fun t => -(∑ i : Fin (m+1), t ⟨i.val + (m+1), by omega⟩ * t ⟨i.val, by omega⟩))
    (fun t => neg_mem_base _ (sum_mem_base _ _ (fun i => mul_mem_base _ (S.extendVF_contains t _)
      (S.extendVF_contains t _)))) ?_).symm
  intro t y h'
  have hPF : (pairPM S m).toFun ((selPointMap S (shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)))).toFun
        ((permPointMap S (liftPerm (sigR m))).toFun (Fin.cons y t))) =
      (twistBig S m).toFun ((th1PM S m).toFun ((permPointMap S (liftPerm (sigL m))).toFun
        (Fin.cons (affScalar false (-(∑ i : Fin (m+1), t ⟨i.val + (m+1), by omega⟩ * t ⟨i.val, by omega⟩)) y) t))) := by
    rw [pFR, pFL, affScalar_false]
    congr 1
    ring
  have hPG : (twistBig S m).toFun ((th2PM S m).toFun ((permPointMap S (liftPerm (sigR m))).toFun (Fin.cons y t))) =
      (shiftPointMap S m).toFun ((selPointMap S (shiftIdx (m+1) (id : Fin (m+2+1) → Fin (m+2+1)))).toFun
        ((permPointMap S (liftPerm (sigL m))).toFun
          (Fin.cons (affScalar false (-(∑ i : Fin (m+1), t ⟨i.val + (m+1), by omega⟩ * t ⟨i.val, by omega⟩)) y) t))) := by
    rw [pGR, pGL, affScalar_false]
    congr 1
    rw [Finset.sum_congr rfl (fun i _ => mul_comm (t ⟨i.val, by omega⟩) (t ⟨i.val + (m+1), by omega⟩))]
    ring
  refine (Fn.value_pull _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (krcExt h') (Fn.value_pull _ _ _)).symm
  refine (congrArg _ ((Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (value_pull_pull _ _ _ _)
    (value_pull_pull _ _ _ _)))).trans ?_
  refine Eq.trans ?_ (congrArg (krcExt h') (congrArg _ ((Fn.value_mul _ _ _).trans
    (congrArg₂ (· * ·) (value_pull_pull _ _ _ _) (value_pull_pull _ _ _ _))))).symm
  refine (map_mul _ _ _).trans (Eq.trans ?_ ((congrArg (krcExt h') (map_mul _ _ _)).trans (map_mul _ _ _)).symm)
  refine (mul_comm _ _).trans ?_
  exact congrArg₂ (· * ·)
    ((krcExt_comp _ _ _).trans ((krcExt_value_congr S F hPF _ _).trans
      ((krcExt_comp _ _ _).symm.trans (krcExt_comp _ _ _).symm)))
    ((krcExt_comp _ _ _).trans ((krcExt_value_congr S G hPG _ _).trans
      ((krcExt_comp _ _ _).symm.trans (krcExt_comp _ _ _).symm)))

/-! ### The statement in `KCC` -/

/-- `f̂ g` sees `f̂` only on the support of `g`: `mulRep (𝟙_{∁𝔬(0,β)} X) G = 0` when `G` vanishes outside
`𝔬(0, β)`. -/
theorem mulRep_outerRep_zero {m : ℕ} {β : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma) (X : S.Fn (m+1))
    {G : S.Fn (m+1)} (hGX : XBound S β G) : mulRep S (outerRep S β hβ X) G = 0 := by
  have hK : mulK S (outerRep S β hβ X) G = 0 := by
    apply Fn.ext
    intro w
    refine (mulK_value _ _ w).trans (Eq.trans ?_ (Fn.value_zero w).symm)
    by_cases hx : InPoly β ((selInit S m).toFun ((pairPM S m).toFun w))
    · have h0 : (outerRep S β hβ X).value ((pairPM S m).toFun w) = 0 := by
        refine (Fn.value_mul _ _ _).trans ?_
        refine (congrArg (· * _) ((one_sub_ballPoly_pull_value β hβ _ _).trans
          ((congrArg (1 - ·) (if_pos hx)).trans (sub_self 1)))).trans (zero_mul _)
      exact (congrArg (· * _) ((congrArg (krcExt _) h0).trans (map_zero _))).trans (zero_mul _)
    · have h0 : G.value ((shiftPointMap S m).toFun w) = 0 := hGX _ (fun h => hx (fun i => by
        have := h i
        rw [shiftPointMap_castSucc] at this
        show β.val < vval ((pairPM S m).toFun w i.castSucc - 0)
        rw [pairPM_castSucc, sub_zero]
        exact this))
      exact (congrArg (_ * ·) ((congrArg (krcExt _) h0).trans (map_zero _))).trans (mul_zero _)
  unfold mulRep
  rw [hK, FourierSection3.headIntegral_zero, smul_zero]

theorem mulRep_fourierCut_left {m : ℕ} {β : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma) (F : S.Fn (m+1))
    {G : S.Fn (m+1)} (hGX : XBound S β G) : mulRep S (fourierCut S β hβ F) G = mulRep S (fourierRep S F) G := by
  conv_rhs => rw [← outerRep_add_innerRep β hβ (fourierRep S F)]
  rw [mulRep_add_left, mulRep_outerRep_zero hβ _ hGX, zero_add]
  rfl

/-- **The classical form of the Plancherel formula on `ifn^b`**: for integrable `F`, `G` vanishing
outside `𝔬(0, α)`, `𝔬(0, β)` (`α, β ∈ Γ(S)`), `∫ f̂ g = ∫ f ĝ` in `KCC`, where `f̂ g` and `f ĝ` are
represented with the cut-offs of `f̂` at `β` and of `ĝ` at `α` (they do not depend on more). -/
theorem plancherel_classical_ifnb {m : ℕ} {F G : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (hFX : XBound S α F) (hG : G ∈ intRepSubmodule S m)
    {β : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma) (hGX : XBound S β G) :
    integralIfn (S := S) m (Submodule.Quotient.mk ⟨mulRep S (fourierCut S β hβ F) G,
        mulRep_mem (fourierCut_mem hF hFX β hβ) hG⟩) =
      integralIfn (S := S) m (Submodule.Quotient.mk ⟨mulRep S F (fourierCut S α hα G),
        mulRep_mem hF (fourierCut_mem hG hGX α hα)⟩) := by
  refine (integralIfn_mk _).trans (Eq.trans ?_ (integralIfn_mk _).symm)
  refine congrArg (kccMk S) (Subtype.ext ?_)
  show lebIter (m+1) (mulRep S (fourierCut S β hβ F) G) = lebIter (m+1) (mulRep S F (fourierCut S α hα G))
  rw [mulRep_fourierCut_left hβ F hGX, mulRep_comm (S := S) F, mulRep_fourierCut_left hα G hFX,
    mulRep_comm (S := S) _ F]
  exact lebIter_mulRep_fourierRep F G

end FourierSection4
