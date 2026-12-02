import FourierSection5.Tensor

/-!
# Fubini for products on two blocks

`lebIter_tensorRep`: **`leb (g₁ ⊗ g₂) = leb g₁ ⋆ leb g₂`** (the normalized convolution of `fn^b(Ω)`, Section 3's
`mulOmegaFn`), exactly on representatives. Hence `∫ g₁ ⊗ g₂ = ∫ g₁ · ∫ g₂` in `KCC` (`integral_tensorRep`).

Proof: `g₁ ⊗ g₂ = 𝐪 ∫_y K(y, x₁, x₂, d)` with `K = g₁(x₁, y) g₂(x₂, d - y)`; the coordinates are rotated to
`(x₁, y, x₂, d)` (`lebIter_pull_perm`), the block `x₁` is integrated first (`headIntegralIter_mul_sel`,
Section 4's `lebIter_pull`), which gives Section 3's `actG (leb g₁) g₂`, and `lebIter_actG`.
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

variable {m₁ m₂ : ℕ}

/-! ### The rotation `(x₁, y, x₂) ↦ (y, x₁, x₂)` -/

def rotf (m₁ k : ℕ) : ℕ := if k = 0 then m₁ + 1 else if k ≤ m₁ + 1 then k - 1 else k
def rotg (m₁ k : ℕ) : ℕ := if k = m₁ + 1 then 0 else if k ≤ m₁ then k + 1 else k

theorem rotf_lt {k n : ℕ} (hn : m₁ + 2 ≤ n) (hk : k < n) : rotf m₁ k < n := by
  unfold rotf; split_ifs <;> omega
theorem rotg_lt {k n : ℕ} (hn : m₁ + 2 ≤ n) (hk : k < n) : rotg m₁ k < n := by
  unfold rotg; split_ifs <;> omega

theorem rotg_rotf (m₁ k : ℕ) : rotg m₁ (rotf m₁ k) = k := by
  unfold rotf rotg
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h1 : k ≤ m₁ + 1
    · rw [if_neg h0, if_pos h1, if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg (by omega)]

theorem rotf_rotg (m₁ k : ℕ) : rotf m₁ (rotg m₁ k) = k := by
  unfold rotf rotg
  by_cases h0 : k = m₁ + 1
  · simp [h0]
  · by_cases h1 : k ≤ m₁
    · rw [if_neg h0, if_pos h1, if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg (by omega)]

/-- The rotation: the `k`-th coordinate of `(y, x₁, x₂)` is the `rot k`-th coordinate of `(x₁, y, x₂)`. -/
def rotT (m₁ m₂ : ℕ) : Equiv.Perm (Fin ((m₂+2) + m₁ + 1)) where
  toFun k := ⟨rotf m₁ k.val, rotf_lt (by omega) k.isLt⟩
  invFun k := ⟨rotg m₁ k.val, rotg_lt (by omega) k.isLt⟩
  left_inv k := Fin.ext (rotg_rotf m₁ k.val)
  right_inv k := Fin.ext (rotf_rotg m₁ k.val)

theorem arityT (m₁ m₂ : ℕ) : (m₁+1) + m₂ + 2 = (m₂+2) + (m₁+1) := by omega

variable (T : Setting M)

/-- `(x₁, y, x₂, d) ↦ (x₁, y)`. -/
def headPM (m₁ m₂ : ℕ) : T.VFPointMap ((m₂+2) + (m₁+1)) (m₁+1) :=
  selPointMap T (fun i : Fin (m₁+1+1) => ⟨i.val, by omega⟩)

/-- **`K'(x₁, y, x₂, d) = g₁(x₁, y) g₂(x₂, d - y)`.** -/
def kerT (G₁ : T.Fn (m₁+1)) (G₂ : T.Fn (m₂+1)) : T.Fn ((m₂+2) + (m₁+1)) :=
  G₁.pull (headPM T m₁ m₂) *
    (G₂.pull (shiftPointMap T m₂)).pull (selPointMap T (shiftIdx (m₁+1) (id : Fin ((m₂+2)+1) → Fin ((m₂+2)+1))))

variable {T}

/-- **Integrating `x₁` first gives `actG (leb g₁) g₂`.** -/
theorem headIntegralIter_kerT (G₁ : T.Fn (m₁+1)) (G₂ : T.Fn (m₂+1)) :
    Fn.headIntegralIter (m₁+1) (kerT T G₁ G₂) = actG T (lebIter (m₁+1) G₁) G₂ := by
  unfold kerT actG
  rw [headIntegralIter_mul_sel]
  have hid : (G₂.pull (shiftPointMap T m₂)).pull (selPointMap T (id : Fin ((m₂+2)+1) → Fin ((m₂+2)+1))) =
      G₂.pull (shiftPointMap T m₂) :=
    Fn.ext fun t => (Fn.value_pull _ _ t).trans (krcExt_refl (T.extendVF t) _ _)
  rw [hid]
  congr 1
  refine (lebIter_pull (Q := m₂+2) (j := m₁) G₁ (headProj T m₂) (headPM T m₁ m₂) (fun z t => ?_)).symm
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    show appendPt (appendArity (m₂+2) m₁) z t ⟨m₁ + 1, by omega⟩ = t 0
    unfold appendPt
    rw [dif_neg (show ¬ (m₁ + 1 < m₁ + 1) by omega)]
    congr 1
    exact Fin.ext (by simp)
  | cast i =>
    rw [Fin.snoc_castSucc]
    show appendPt (appendArity (m₂+2) m₁) z t ⟨i.val, by omega⟩ = z i
    unfold appendPt
    rw [dif_pos i.isLt]

/-! ### The rotated kernel is the kernel of the product -/

/-- The point `(y, x₁, x₂, d)` read off `(x₁, y, x₂, d)` through the rotation. -/
def rotP (w : Fin ((m₂+2) + (m₁+1) + 1) → VFType (M := M)) : Fin ((m₁+1) + m₂ + 2 + 1) → VFType (M := M) :=
  fun i => w (liftPerm (rotT m₁ m₂) (Fin.cast (by omega) i))

theorem rotP_lt (w : Fin ((m₂+2) + (m₁+1) + 1) → VFType (M := M)) (k : ℕ) (hk : k < (m₂+2) + m₁ + 1) :
    rotP w ⟨k, by omega⟩ = w (Fin.castSucc (rotT m₁ m₂ ⟨k, hk⟩)) := by
  have e : (Fin.cast (show (m₁+1) + m₂ + 2 + 1 = (m₂+2) + (m₁+1) + 1 by omega)
      (⟨k, by omega⟩ : Fin ((m₁+1) + m₂ + 2 + 1)) : Fin ((m₂+2) + (m₁+1) + 1)) =
      Fin.castSucc (⟨k, by omega⟩ : Fin ((m₂+2) + m₁ + 1)) := rfl
  show w (liftPerm (rotT m₁ m₂) (Fin.cast _ ⟨k, _⟩)) = _
  rw [e, FourierSection3.liftPerm_castSucc']

theorem rotP_last (w : Fin ((m₂+2) + (m₁+1) + 1) → VFType (M := M)) :
    rotP w (Fin.last _) = w (Fin.last _) := by
  have e : (Fin.cast (show (m₁+1) + m₂ + 2 + 1 = (m₂+2) + (m₁+1) + 1 by omega)
      (Fin.last ((m₁+1) + m₂ + 2)) : Fin ((m₂+2) + (m₁+1) + 1)) =
      Fin.last ((m₂+2) + m₁ + 1) := Fin.ext (by simp; omega)
  show w (liftPerm (rotT m₁ m₂) (Fin.cast _ (Fin.last _))) = _
  rw [e, FourierSection4.liftPerm_last']
  rfl

theorem pr₁_pair_rotP (w : Fin ((m₂+2) + (m₁+1) + 1) → VFType (M := M)) :
    (pr₁PM T m₁ m₂).toFun ((pairPM T ((m₁+1) + m₂)).toFun (rotP w)) = (headPM T m₁ m₂).toFun w := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [pr₁PM_last]
    refine Eq.trans (pairPM_last (S := T) (m := (m₁+1) + m₂) (rotP w)) ?_
    show rotP w ⟨0, by omega⟩ = w ⟨m₁ + 1, by omega⟩
    rw [rotP_lt w 0 (by omega)]
    exact congrArg w (Fin.ext (by show rotf m₁ 0 = m₁ + 1; unfold rotf; rw [if_pos rfl]))
  | cast i =>
    rw [pr₁PM_castSucc]
    have e : (⟨i.val, by omega⟩ : Fin ((m₁+1) + (m₂+1) + 1)) = Fin.castSucc ⟨i.val, by omega⟩ := rfl
    rw [e, pairPM_castSucc]
    show rotP w ⟨i.val + 1, by omega⟩ = w ⟨i.val, by omega⟩
    rw [rotP_lt w (i.val + 1) (by omega)]
    congr 1
    apply Fin.ext
    show rotf m₁ (i.val + 1) = i.val
    unfold rotf
    rw [if_neg (by omega), if_pos (by omega)]
    omega

theorem pr₂_shift_rotP (w : Fin ((m₂+2) + (m₁+1) + 1) → VFType (M := M)) :
    (pr₂PM T m₁ m₂).toFun ((shiftPointMap T ((m₁+1) + m₂)).toFun (rotP w)) =
      (shiftPointMap T m₂).toFun ((selPointMap T (shiftIdx (m₁+1) (id : Fin ((m₂+2)+1) → Fin ((m₂+2)+1)))).toFun w) := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [pr₂PM_last, shiftPointMap_last]
    refine Eq.trans (shiftPointMap_last (S := T) (m := (m₁+1) + m₂) (rotP w)) ?_
    show rotP w (Fin.last _) - rotP w ⟨0, by omega⟩ = w ⟨(m₂+2) + (m₁+1), by omega⟩ - w ⟨0 + (m₁+1), by omega⟩
    rw [rotP_last, rotP_lt w 0 (by omega)]
    congr 1
    apply congrArg w
    apply Fin.ext
    show rotf m₁ 0 = 0 + (m₁+1)
    unfold rotf
    rw [if_pos rfl]
    omega
  | cast i =>
    rw [pr₂PM_castSucc]
    have e : (⟨m₁ + 1 + i.val, by omega⟩ : Fin ((m₁+1) + (m₂+1) + 1)) = Fin.castSucc ⟨m₁ + 1 + i.val, by omega⟩ := rfl
    rw [e, shiftPointMap_castSucc, shiftPointMap_castSucc]
    show rotP w ⟨m₁ + 1 + i.val + 1, by omega⟩ = w ⟨(i.val + 1) + (m₁+1), by omega⟩
    rw [rotP_lt w (m₁ + 1 + i.val + 1) (by omega)]
    congr 1
    apply Fin.ext
    show rotf m₁ (m₁ + 1 + i.val + 1) = (i.val + 1) + (m₁+1)
    unfold rotf
    rw [if_neg (by omega), if_neg (by omega)]
    omega

theorem kerT_value (G₁ : T.Fn (m₁+1)) (G₂ : T.Fn (m₂+1)) (w : Fin ((m₂+2) + (m₁+1) + 1) → VFType (M := M))
    (h₁ : (T.extendVF ((headPM T m₁ m₂).toFun w)).Le (T.extendVF w))
    (h₂ : (T.extendVF ((shiftPointMap T m₂).toFun ((selPointMap T (shiftIdx (m₁+1)
      (id : Fin ((m₂+2)+1) → Fin ((m₂+2)+1)))).toFun w))).Le (T.extendVF w)) :
    (kerT T G₁ G₂).value w = krcExt h₁ (G₁.value ((headPM T m₁ m₂).toFun w)) *
      krcExt h₂ (G₂.value ((shiftPointMap T m₂).toFun ((selPointMap T (shiftIdx (m₁+1)
        (id : Fin ((m₂+2)+1) → Fin ((m₂+2)+1)))).toFun w))) :=
  (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) ((Fn.value_pull _ _ _).trans
    ((congrArg _ (Fn.value_pull _ _ _)).trans (krcExt_comp _ _ _))))

theorem mulK_rot_value (G₁ : T.Fn (m₁+1)) (G₂ : T.Fn (m₂+1)) (w : Fin ((m₂+2) + (m₁+1) + 1) → VFType (M := M))
    (hle : (T.extendVF (rotP (m₁ := m₁) (m₂ := m₂) w)).Le (T.extendVF w))
    (h₁ : (T.extendVF ((headPM T m₁ m₂).toFun w)).Le (T.extendVF w))
    (h₂ : (T.extendVF ((shiftPointMap T m₂).toFun ((selPointMap T (shiftIdx (m₁+1)
      (id : Fin ((m₂+2)+1) → Fin ((m₂+2)+1)))).toFun w))).Le (T.extendVF w)) :
    krcExt hle ((mulK T (m := (m₁+1) + m₂) (G₁.pull (pr₁PM T m₁ m₂)) (G₂.pull (pr₂PM T m₁ m₂))).value (rotP w)) =
      krcExt h₁ (G₁.value ((headPM T m₁ m₂).toFun w)) *
      krcExt h₂ (G₂.value ((shiftPointMap T m₂).toFun ((selPointMap T (shiftIdx (m₁+1)
        (id : Fin ((m₂+2)+1) → Fin ((m₂+2)+1)))).toFun w))) := by
  refine (congrArg (krcExt hle) (mulK_value _ _ _)).trans ((map_mul (krcExt hle) _ _).trans
    (congrArg₂ (· * ·) ?_ ?_))
  · exact (congrArg (krcExt hle) ((congrArg _ (Fn.value_pull _ _ _)).trans (krcExt_comp _ _ _))).trans
      ((krcExt_comp _ _ _).trans (krcExt_value_congr T G₁ (pr₁_pair_rotP w) _ _))
  · exact (congrArg (krcExt hle) ((congrArg _ (Fn.value_pull _ _ _)).trans (krcExt_comp _ _ _))).trans
      ((krcExt_comp _ _ _).trans (krcExt_value_congr T G₂ (pr₂_shift_rotP w) _ _))

theorem rhs_val (G₁ : T.Fn (m₁+1)) (G₂ : T.Fn (m₂+1)) (w : Fin ((m₂+2) + (m₁+1) + 1) → VFType (M := M))
    (hle : (T.extendVF (fun i : Fin ((m₁+1) + m₂ + 2 + 1) =>
      (permPointMap T (liftPerm (rotT m₁ m₂))).toFun w (Fin.cast (by omega) i))).Le
      (T.extendVF ((permPointMap T (liftPerm (rotT m₁ m₂))).toFun w))) :
    ((castFn (arityT m₁ m₂) (mulK T (m := (m₁+1) + m₂) (G₁.pull (pr₁PM T m₁ m₂))
      (G₂.pull (pr₂PM T m₁ m₂)))).pull (permPointMap T (liftPerm (rotT m₁ m₂)))).value w =
    krcExt (FourierSection3.Le.trans' hle ((permPointMap T (liftPerm (rotT m₁ m₂))).le w))
      ((mulK T (m := (m₁+1) + m₂) (G₁.pull (pr₁PM T m₁ m₂)) (G₂.pull (pr₂PM T m₁ m₂))).value
        (fun i : Fin ((m₁+1) + m₂ + 2 + 1) =>
      (permPointMap T (liftPerm (rotT m₁ m₂))).toFun w (Fin.cast (by omega) i))) :=
  (Fn.value_pull _ _ _).trans ((congrArg _ (castFn_value (arityT m₁ m₂) _ _ hle)).trans (krcExt_comp _ _ _))

theorem rotP_eq (w : Fin ((m₂+2) + (m₁+1) + 1) → VFType (M := M)) :
    (fun i : Fin ((m₁+1) + m₂ + 2 + 1) =>
      (permPointMap T (liftPerm (rotT m₁ m₂))).toFun w (Fin.cast (by omega) i)) = rotP w := rfl

/-- **The rotated kernel of `g₁ ⊗ g₂` is `K'`.** -/
theorem kerT_eq (G₁ : T.Fn (m₁+1)) (G₂ : T.Fn (m₂+1)) :
    kerT T G₁ G₂ = (castFn (arityT m₁ m₂) (mulK T (m := (m₁+1) + m₂) (G₁.pull (pr₁PM T m₁ m₂))
      (G₂.pull (pr₂PM T m₁ m₂)))).pull (permPointMap T (liftPerm (rotT m₁ m₂))) := by
  apply Fn.ext
  intro w
  have hle : (T.extendVF (fun i : Fin ((m₁+1) + m₂ + 2 + 1) =>
      (permPointMap T (liftPerm (rotT m₁ m₂))).toFun w (Fin.cast (by omega) i))).Le
      (T.extendVF ((permPointMap T (liftPerm (rotT m₁ m₂))).toFun w)) :=
    T.le_extendVF_of_mem _ _ (fun i => T.extendVF_contains _ _)
  have hle' : (T.extendVF (rotP (m₁ := m₁) (m₂ := m₂) w)).Le (T.extendVF w) :=
    T.le_extendVF_of_mem _ _ (fun i => T.extendVF_contains _ _)
  have h₁ : (T.extendVF ((headPM T m₁ m₂).toFun w)).Le (T.extendVF w) := (headPM T m₁ m₂).le w
  have h₂ : (T.extendVF ((shiftPointMap T m₂).toFun ((selPointMap T (shiftIdx (m₁+1)
      (id : Fin ((m₂+2)+1) → Fin ((m₂+2)+1)))).toFun w))).Le (T.extendVF w) :=
    FourierSection3.Le.trans' ((shiftPointMap T m₂).le _) ((selPointMap T _).le w)
  exact (kerT_value G₁ G₂ w h₁ h₂).trans ((mulK_rot_value G₁ G₂ w hle' h₁ h₂).symm.trans
    ((krcExt_value_congr T _ (rotP_eq w).symm _ _).trans (rhs_val G₁ G₂ w hle).symm))

/-- **Fubini for products on two blocks**: `leb (g₁ ⊗ g₂) = leb g₁ ⋆ leb g₂`. -/
theorem lebIter_tensorRep (G₁ : T.Fn (m₁+1)) (G₂ : T.Fn (m₂+1)) :
    lebIter ((m₁+1) + (m₂+1)) (tensorRep T G₁ G₂) = mulOmegaFn T (lebIter (m₁+1) G₁) (lebIter (m₂+1) G₂) := by
  have h1 : lebIter ((m₁+1) + (m₂+1)) (tensorRep T G₁ G₂) =
      T.q • lebIter ((m₁+1) + m₂ + 2) (mulK T (m := (m₁+1) + m₂) (G₁.pull (pr₁PM T m₁ m₂)) (G₂.pull (pr₂PM T m₁ m₂))) := by
    unfold tensorRep FourierSection4.mulRep
    rw [lebIter_smul]
    rfl
  have h2 : lebIter ((m₁+1) + m₂ + 2) (mulK T (m := (m₁+1) + m₂) (G₁.pull (pr₁PM T m₁ m₂)) (G₂.pull (pr₂PM T m₁ m₂))) =
      lebIter ((m₂+2) + (m₁+1)) (kerT T G₁ G₂) := by
    rw [kerT_eq]
    exact ((lebIter_pull_perm (m := (m₂+2) + m₁) (rotT m₁ m₂) _).trans (lebIter_castFn _ _)).symm
  rw [h1, h2, lebIter_headIntegralIter (p := m₂+2) (m₁+1), headIntegralIter_kerT, lebIter_actG]
  rfl

/-- **`∫ g₁ ⊗ g₂ = ∫ g₁ · ∫ g₂`** in `KCC`, for integrable `g₁`, `g₂`. -/
theorem integral_tensorRep {G₁ : T.Fn (m₁+1)} {G₂ : T.Fn (m₂+1)} (h₁ : G₁ ∈ intRepSubmodule T m₁)
    (h₂ : G₂ ∈ intRepSubmodule T m₂) (h : tensorRep T G₁ G₂ ∈ intRepSubmodule T ((m₁+1) + m₂)) :
    integralIfn (S := T) ((m₁+1) + m₂) (Submodule.Quotient.mk ⟨tensorRep T G₁ G₂, h⟩) =
      integralIfn (S := T) m₁ (Submodule.Quotient.mk ⟨G₁, h₁⟩) * integralIfn (S := T) m₂ (Submodule.Quotient.mk ⟨G₂, h₂⟩) := by
  have e : (⟨lebIter ((m₁+1) + m₂ + 1) (tensorRep T G₁ G₂), lebIter_mem_fnbOmega ⟨_, h⟩⟩ : fnbOmega T) =
      mulBil T ⟨lebIter (m₁+1) G₁, lebIter_mem_fnbOmega ⟨G₁, h₁⟩⟩ ⟨lebIter (m₂+1) G₂, lebIter_mem_fnbOmega ⟨G₂, h₂⟩⟩ :=
    Subtype.ext ((lebIter_tensorRep G₁ G₂).trans
      (mulBil_apply T ⟨lebIter (m₁+1) G₁, lebIter_mem_fnbOmega ⟨G₁, h₁⟩⟩ ⟨lebIter (m₂+1) G₂, lebIter_mem_fnbOmega ⟨G₂, h₂⟩⟩).symm)
  exact (congrArg (kccMk T) e).trans (kccMk_mul T _ _).symm

end FourierSection5
