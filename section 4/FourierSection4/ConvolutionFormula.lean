import FourierSection4.Pointwise

/-!
# The convolution formula (Proposition 4.4)

For representatives `F`, `G` (integrable, vanishing outside `𝔬(0, α)`, `𝔬(0, β)` in the first block)
and `b` definable:

* `∫ (f * g) = ∫ f · ∫ g` (`lebIter_convRep`): `leb(F * G) = leb G ⋆ leb F` exactly, by moving the
  block `a` of `(y, b', a)` first (`rot3`, a permutation of the integrated coordinates), translating
  it by `b'`, and reflecting `y ↦ d - y`, which brings the integrand to the form of
  `FourierSection3.lebIter_actG`;
* `(f * g) exp_b = (f exp_b) * (g exp_b)` (`twistRep_convRep`): a translation `y ↦ y - b' · b` of the
  head coordinate;
* **Proposition 4.4** (`fourierAt_convRep`): `(f * g)^(b) = f̂(b) ĝ(b)` in `KCC`.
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

local notation "Γ∞" => Values.GammaTop (M := M)

variable {S : Setting M}

/-! ### Points given by `appendPt` -/

theorem appendPt_lt {J Q N : ℕ} (h : J + Q = N) (z : Fin J → VFType (M := M)) (t : Fin Q → VFType (M := M))
    (i : Fin N) (hi : i.val < J) : appendPt h z t i = z ⟨i.val, hi⟩ := dif_pos hi

theorem appendPt_ge {J Q N : ℕ} (h : J + Q = N) (z : Fin J → VFType (M := M)) (t : Fin Q → VFType (M := M))
    (i : Fin N) (hi : ¬ i.val < J) : appendPt h z t i = t ⟨i.val - J, by omega⟩ := dif_neg hi

/-! ### The rearranged integrand `K₃(a, y, b', d) = G(a - b', d - y) F(b', y)` -/

/-- Selection of `(b', y)` from the tail `(y, b', d)`. -/
def selFT (m : ℕ) : Fin (m+1+1) → Fin ((m+1)+1+1) :=
  Fin.lastCases 0 (fun i => ⟨i.val + 1, by omega⟩)

/-- The terms of `(a, y, b', d) ↦ (a - b', d - y)`. -/
def k3GTm (m : ℕ) : Fin (m+1+1) → PTm M ((m+1)+1+m+1+1) :=
  Fin.lastCases (PTm.sub (PTm.proj (Fin.last _)) (PTm.proj ⟨m+1, by omega⟩))
    (fun i => PTm.sub (PTm.proj ⟨i.val, by omega⟩) (PTm.proj ⟨m+2+i.val, by omega⟩))

/-- The terms of `(a, y, b', d) ↦ (a, d - y)`. -/
def k3G'Tm (m : ℕ) : Fin (m+1+1) → PTm M ((m+1)+1+m+1+1) :=
  Fin.lastCases (PTm.sub (PTm.proj (Fin.last _)) (PTm.proj ⟨m+1, by omega⟩))
    (fun i => PTm.proj ⟨i.val, by omega⟩)

theorem k3GTm_base (Sx : Set M) (m : ℕ) : ∀ i, (k3GTm (M := M) m i).Base Sx := by
  intro i
  cases i using Fin.lastCases with
  | last => rw [k3GTm, Fin.lastCases_last]; exact ⟨trivial, trivial⟩
  | cast i => rw [k3GTm, Fin.lastCases_castSucc]; exact ⟨trivial, trivial⟩

theorem k3G'Tm_base (Sx : Set M) (m : ℕ) : ∀ i, (k3G'Tm (M := M) m i).Base Sx := by
  intro i
  cases i using Fin.lastCases with
  | last => rw [k3G'Tm, Fin.lastCases_last]; exact ⟨trivial, trivial⟩
  | cast i => rw [k3G'Tm, Fin.lastCases_castSucc]; exact trivial

variable (S) in
def k3G (m : ℕ) : S.VFPointMap ((m+1)+1+m+1) (m+1) := ptmPointMap S (k3GTm m) (k3GTm_base _ m)

variable (S) in
def k3G' (m : ℕ) : S.VFPointMap ((m+1)+1+m+1) (m+1) := ptmPointMap S (k3G'Tm m) (k3G'Tm_base _ m)

variable (S) in
/-- `(a, y, b', d) ↦ (b', y)`. -/
def k3F (m : ℕ) : S.VFPointMap ((m+1)+1+(m+1)) (m+1) := selPointMap S (shiftIdx (m+1) (selFT m))

variable (S) in
/-- **`K₃(a, y, b', d) = G(a - b', d - y) F(b', y)`.** -/
def k3Fn {m : ℕ} (F G : S.Fn (m+1)) : S.Fn ((m+1)+1+(m+1)) :=
  G.pull (k3G S m) * F.pull (k3F S m)

theorem k3G_castSucc {m : ℕ} (z : Fin ((m+1)+1+m+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    (k3G S m).toFun z i.castSucc = z ⟨i.val, by omega⟩ - z ⟨m+2+i.val, by omega⟩ := by
  show (k3GTm m i.castSucc).eval z = _
  rw [k3GTm, Fin.lastCases_castSucc]; rfl

theorem k3G_last {m : ℕ} (z : Fin ((m+1)+1+m+1+1) → VFType (M := M)) :
    (k3G S m).toFun z (Fin.last (m+1)) = z (Fin.last _) - z ⟨m+1, by omega⟩ := by
  show (k3GTm m (Fin.last _)).eval z = _
  rw [k3GTm, Fin.lastCases_last]; rfl

theorem k3G'_castSucc {m : ℕ} (z : Fin ((m+1)+1+m+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    (k3G' S m).toFun z i.castSucc = z ⟨i.val, by omega⟩ := by
  show (k3G'Tm m i.castSucc).eval z = _
  rw [k3G'Tm, Fin.lastCases_castSucc]; rfl

theorem k3G'_last {m : ℕ} (z : Fin ((m+1)+1+m+1+1) → VFType (M := M)) :
    (k3G' S m).toFun z (Fin.last (m+1)) = z (Fin.last _) - z ⟨m+1, by omega⟩ := by
  show (k3G'Tm m (Fin.last _)).eval z = _
  rw [k3G'Tm, Fin.lastCases_last]; rfl

/-! ### Integrating out `a` -/

variable (S) in
/-- `(y, b', d) ↦ d - y`. -/
def dMinusY (m : ℕ) : S.VFPointMap ((m+1)+1) 0 :=
  ptmPointMap S (fun _ => PTm.sub (PTm.proj (Fin.last _)) (PTm.proj 0)) (fun _ => ⟨trivial, trivial⟩)

theorem appK3_head {m : ℕ} (z : Fin (m+1) → VFType (M := M)) (t : Fin ((m+1)+1+1) → VFType (M := M))
    (i : Fin (m+1)) : appendPt (appendArity ((m+1)+1) m) z t ⟨i.val, by omega⟩ = z i :=
  dif_pos i.isLt

theorem appK3_tail {m : ℕ} {z : Fin (m+1) → VFType (M := M)} {t : Fin ((m+1)+1+1) → VFType (M := M)}
    (n : ℕ) (hn : n < (m+1)+1+(m+1)+1) (hge : m+1 ≤ n) :
    appendPt (appendArity ((m+1)+1) m) z t ⟨n, hn⟩ = t ⟨n - (m+1), by omega⟩ :=
  dif_neg (show ¬ (n < m+1) by omega)

/-- The translation `a ↦ a - b'` of the integrated block. -/
theorem headIntegralIter_k3G {m : ℕ} (G : S.Fn (m+1)) :
    Fn.headIntegralIter (m+1) (G.pull (k3G S m) : S.Fn ((m+1)+1+(m+1))) =
      Fn.headIntegralIter (m+1) (G.pull (k3G' S m) : S.Fn ((m+1)+1+(m+1))) := by
  refine headIntegralIter_eq_of_shift (P := (m+1)+1) (j := m) _ _
    (fun t i => t ⟨i.val + 1, by omega⟩) (fun t i => S.extendVF_contains t _) ?_
  intro t z h h'
  have hpt : (k3G S m).toFun (appendPt (appendArity ((m+1)+1) m) z t) =
      (k3G' S m).toFun (appendPt (appendArity ((m+1)+1) m) (subVec z (fun i => t ⟨i.val + 1, by omega⟩)) t) := by
    funext i
    cases i using Fin.lastCases with
    | last =>
      rw [k3G_last, k3G'_last]
      have e : (Fin.last ((m+1)+1+m+1) : Fin ((m+1)+1+m+1+1)) = ⟨(m+1)+1+m+1, by omega⟩ := rfl
      rw [e]
      simp only [appK3_tail (m := m) ((m+1)+1+m+1) (by omega) (by omega), appK3_tail (m := m) (m+1) (by omega) (by omega)]
    | cast i =>
      rw [k3G_castSucc, k3G'_castSucc]
      simp only [appK3_head, appK3_tail (m := m) (m+2+i.val) (by omega) (by omega)]
      show z i - t _ = z i - t _
      congr 2
      ext; simp; omega
  calc krcExt h ((G.pull (k3G S m)).value (appendPt (appendArity ((m+1)+1) m) z t))
      = krcExt h (krcExt ((k3G S m).le _) (G.value ((k3G S m).toFun (appendPt (appendArity ((m+1)+1) m) z t)))) :=
        congrArg _ (Fn.value_pull _ _ _)
    _ = krcExt (FourierSection3.Le.trans' ((k3G' S m).le _) h')
          (G.value ((k3G' S m).toFun (appendPt (appendArity ((m+1)+1) m)
            (subVec z (fun i => t ⟨i.val + 1, by omega⟩)) t))) :=
        (krcExt_comp _ _ _).trans (krcExt_value_congr S G hpt _ _)
    _ = krcExt h' (krcExt ((k3G' S m).le _) (G.value ((k3G' S m).toFun (appendPt (appendArity ((m+1)+1) m)
            (subVec z (fun i => t ⟨i.val + 1, by omega⟩)) t)))) := (krcExt_comp _ _ _).symm
    _ = _ := congrArg _ (Fn.value_pull _ _ _).symm

theorem headIntegralIter_k3G' {m : ℕ} (G : S.Fn (m+1)) :
    Fn.headIntegralIter (m+1) (G.pull (k3G' S m) : S.Fn ((m+1)+1+(m+1))) =
      (lebIter (m+1) G).pull (dMinusY S m) := by
  refine (lebIter_pull (Q := (m+1)+1) (j := m) G (dMinusY S m) (k3G' S m) ?_).symm
  intro z t
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [k3G'_last, Fin.snoc_last]
    have e : (Fin.last ((m+1)+1+m+1) : Fin ((m+1)+1+m+1+1)) = ⟨(m+1)+1+m+1, by omega⟩ := rfl
    rw [e]
    simp only [appK3_tail (m := m) ((m+1)+1+m+1) (by omega) (by omega), appK3_tail (m := m) (m+1) (by omega) (by omega)]
    show t _ - t _ = t (Fin.last _) - t 0
    congr 2 <;> ext <;> simp
  | cast i =>
    rw [k3G'_castSucc, Fin.snoc_castSucc, appK3_head]

/-! ### The reflection `y ↦ d - y` -/

theorem selFT_castSucc (m : ℕ) (i : Fin (m+1)) : selFT m i.castSucc = ⟨i.val + 1, by omega⟩ := by
  rw [selFT, Fin.lastCases_castSucc]

theorem selFT_last (m : ℕ) : selFT m (Fin.last (m+1)) = 0 := by
  rw [selFT, Fin.lastCases_last]

theorem headIntegral_refl {m : ℕ} (F G : S.Fn (m+1)) :
    Fn.headIntegral ((lebIter (m+1) G).pull (dMinusY S m) * F.pull (selPointMap S (selFT m))) =
      Fn.headIntegral (actG S (lebIter (m+1) G) F) := by
  refine headIntegral_eq_of_aff _ _ true (fun t => t (Fin.last (m+1))) (fun t => S.extendVF_contains t _) ?_
  intro t y h'
  have p1 : (dMinusY S m).toFun (Fin.cons y t) =
      (headProj S m).toFun (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t) := by
    funext i
    show (Fin.cons y t : Fin (m+1+1+1) → VFType (M := M)) (Fin.last _) - (Fin.cons y t : Fin (m+1+1+1) → VFType (M := M)) 0 =
      (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t : Fin (m+1+1+1) → VFType (M := M)) 0
    rw [Fin.cons_zero, Fin.cons_zero, cons_last_eq]
    rfl
  have p2 : (selPointMap S (selFT m)).toFun (Fin.cons y t) =
      (shiftPointMap S m).toFun (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t) := by
    funext i
    cases i using Fin.lastCases with
    | last =>
      show (Fin.cons y t : Fin (m+1+1+1) → VFType (M := M)) (selFT m (Fin.last (m+1))) =
        shiftPt (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t : Fin (m+1+1+1) → VFType (M := M)) (Fin.last _)
      rw [selFT_last, Fin.cons_zero]
      simp only [shiftPt, Fin.lastCases_last]
      rw [cons_last_eq, Fin.cons_zero, affScalar_true]
      ring
    | cast i =>
      show (Fin.cons y t : Fin (m+1+1+1) → VFType (M := M)) (selFT m i.castSucc) =
        shiftPt (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t : Fin (m+1+1+1) → VFType (M := M)) i.castSucc
      rw [selFT_castSucc]
      simp only [shiftPt, Fin.lastCases_castSucc]
      rw [Fin.cons_succ]
      have e : (⟨i.val + 1, by omega⟩ : Fin (m+1+1+1)) = i.castSucc.succ := Fin.ext (by simp)
      rw [e, Fin.cons_succ]
  show ((lebIter (m+1) G).pull (dMinusY S m) * F.pull (selPointMap S (selFT m))).value (Fin.cons y t) =
    krcExt h' ((actG S (lebIter (m+1) G) F).value (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t))
  calc ((lebIter (m+1) G).pull (dMinusY S m) * F.pull (selPointMap S (selFT m))).value (Fin.cons y t)
      = ((lebIter (m+1) G).pull (dMinusY S m)).value (Fin.cons y t) *
          (F.pull (selPointMap S (selFT m))).value (Fin.cons y t) := Fn.value_mul _ _ _
    _ = krcExt ((dMinusY S m).le (Fin.cons y t)) ((lebIter (m+1) G).value ((dMinusY S m).toFun (Fin.cons y t))) *
          krcExt ((selPointMap S (selFT m)).le (Fin.cons y t))
            (F.value ((selPointMap S (selFT m)).toFun (Fin.cons y t))) :=
        congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)
    _ = krcExt h' (krcExt ((headProj S m).le (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t))
            ((lebIter (m+1) G).value ((headProj S m).toFun (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t)))) *
          krcExt h' (krcExt ((shiftPointMap S m).le (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t))
            (F.value ((shiftPointMap S m).toFun (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t)))) :=
        congrArg₂ (· * ·) ((krcExt_value_congr S _ p1 _ _).trans (krcExt_comp _ _ _).symm)
          ((krcExt_value_congr S F p2 _ _).trans (krcExt_comp _ _ _).symm)
    _ = krcExt h' (((lebIter (m+1) G).pull (headProj S m)).value (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t) *
          (F.pull (shiftPointMap S m)).value (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t)) :=
        (map_mul _ _ _).symm.trans (congrArg _ (congrArg₂ (· * ·) (Fn.value_pull _ _ _).symm (Fn.value_pull _ _ _).symm))
    _ = krcExt h' ((actG S (lebIter (m+1) G) F).value (Fin.cons (affScalar true (t (Fin.last (m+1))) y) t)) :=
        congrArg _ (Fn.value_mul _ _ _).symm

/-! ### The rotation of the integrated coordinates -/

/-- The index map of `rot3` on `ℕ`. -/
def rot3f (m k : ℕ) : ℕ := if k < m+2 then k + (m+1) else k - (m+2)

/-- The inverse index map. -/
def rot3g (m k : ℕ) : ℕ := if k < m+1 then k + (m+2) else k - (m+1)

theorem rot3f_lt {m k : ℕ} (hk : k < (m+1)+1+m+1) : rot3f m k < (m+1)+1+m+1 := by
  unfold rot3f; split_ifs <;> omega

theorem rot3g_lt {m k : ℕ} (hk : k < (m+1)+1+m+1) : rot3g m k < (m+1)+1+m+1 := by
  unfold rot3g; split_ifs <;> omega

theorem rot3g_f {m k : ℕ} (hk : k < (m+1)+1+m+1) : rot3g m (rot3f m k) = k := by
  unfold rot3f rot3g; split_ifs <;> omega

theorem rot3f_g {m k : ℕ} (hk : k < (m+1)+1+m+1) : rot3f m (rot3g m k) = k := by
  unfold rot3f rot3g; split_ifs <;> omega

/-- The rotation `(a, y, b') → (y, b', a)` of the integrated coordinates: the `k`-th coordinate of
`(y, b', a)` is the `rot3 k`-th coordinate of `(a, y, b')`. -/
def rot3 (m : ℕ) : Equiv.Perm (Fin ((m+1)+1+m+1)) where
  toFun k := ⟨rot3f m k.val, rot3f_lt k.isLt⟩
  invFun k := ⟨rot3g m k.val, rot3g_lt k.isLt⟩
  left_inv k := Fin.ext (rot3g_f k.isLt)
  right_inv k := Fin.ext (rot3f_g k.isLt)

theorem arity3 (m : ℕ) : (m+1) + ((m+1)+1) = (m+1)+1+m+1 := by omega

theorem liftPerm_castSucc' {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    liftPerm σ i.castSucc = (σ i).castSucc := by
  simp [liftPerm]

theorem liftPerm_last' {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : liftPerm σ (Fin.last (n+1)) = Fin.last (n+1) := by
  simp [liftPerm]

theorem rot3_lift_lt {m : ℕ} (k : ℕ) (hk : k < m+2) :
    liftPerm (rot3 m) ⟨k, by omega⟩ = ⟨k + (m+1), by omega⟩ := by
  have e : (⟨k, by omega⟩ : Fin ((m+1)+1+m+1+1)) = Fin.castSucc ⟨k, by omega⟩ := rfl
  rw [e, liftPerm_castSucc']
  ext
  show rot3f m k = k + (m+1)
  unfold rot3f; rw [if_pos hk]

theorem rot3_lift_ge {m : ℕ} (k : ℕ) (hk : m+2 ≤ k) (hk' : k < (m+1)+1+m+1) :
    liftPerm (rot3 m) ⟨k, by omega⟩ = ⟨k - (m+2), by omega⟩ := by
  have e : (⟨k, by omega⟩ : Fin ((m+1)+1+m+1+1)) = Fin.castSucc ⟨k, hk'⟩ := rfl
  rw [e, liftPerm_castSucc']
  ext
  show rot3f m k = k - (m+2)
  unfold rot3f; rw [if_neg (by omega)]

theorem idxBY_castSucc (m : ℕ) (i : Fin (m+1)) : idxBY m i.castSucc = ⟨i.val + 1, by simp [convN]; omega⟩ := by
  simp [idxBY]

theorem idxBY_last (m : ℕ) : idxBY m (Fin.last (m+1)) = ⟨0, by simp [convN]⟩ := by
  simp [idxBY]

theorem idxAD_castSucc (m : ℕ) (i : Fin (m+1)) : idxAD m i.castSucc = ⟨m + 2 + i.val, by simp [convN]; omega⟩ := by
  simp [idxAD]

theorem idxAD_last (m : ℕ) : idxAD m (Fin.last (m+1)) = Fin.last (convN m) := by
  simp [idxAD]

theorem projBY_apply {m : ℕ} (w : Fin (convN m + 1) → VFType (M := M)) (i : Fin (m+1+1)) :
    (projBY S m).toFun w i = w (idxBY m i) := rfl

theorem diffADBY_apply {m : ℕ} (w : Fin (convN m + 1) → VFType (M := M)) (i : Fin (m+1+1)) :
    (diffADBY S m).toFun w i = w (idxAD m i) - w (idxBY m i) := rfl

/-- The point of `(y, b', a, d)` read off from a point of `(a, y, b', d)`. -/
def rotPt {m : ℕ} (z : Fin ((m+1)+1+m+1+1) → VFType (M := M)) : Fin ((m+1) + ((m+1)+1) + 1) → VFType (M := M) :=
  fun i => z (liftPerm (rot3 m) (Fin.cast (by omega) i))

theorem rotPt_apply {m : ℕ} (z : Fin ((m+1)+1+m+1+1) → VFType (M := M)) (k : ℕ) (hk : k < (m+1) + ((m+1)+1) + 1) :
    rotPt z ⟨k, hk⟩ = z (liftPerm (rot3 m) ⟨k, by omega⟩) := rfl

theorem projBY_rotPt {m : ℕ} (z : Fin ((m+1)+1+m+1+1) → VFType (M := M)) :
    (projBY S m).toFun (rotPt z) = (k3F S m).toFun z := by
  funext i
  rw [projBY_apply]
  show _ = z (shiftIdx (m+1) (selFT m) i)
  cases i using Fin.lastCases with
  | last =>
    rw [idxBY_last, rotPt_apply, rot3_lift_lt 0 (by omega)]
    congr 1; ext; simp [shiftIdx, selFT_last]
  | cast i =>
    rw [idxBY_castSucc, rotPt_apply, rot3_lift_lt (i.val + 1) (by omega)]
    congr 1; ext; simp [shiftIdx, selFT_castSucc]

theorem diffADBY_rotPt {m : ℕ} (z : Fin ((m+1)+1+m+1+1) → VFType (M := M)) :
    (diffADBY S m).toFun (rotPt z) = (k3G S m).toFun z := by
  funext i
  rw [diffADBY_apply]
  cases i using Fin.lastCases with
  | last =>
    rw [k3G_last, idxBY_last, idxAD_last]
    have e : (Fin.last (convN m) : Fin (convN m + 1)) = ⟨(m+1) + ((m+1)+1), by simp [convN]⟩ :=
      Fin.ext (by simp [convN])
    rw [e, rotPt_apply, rotPt_apply, rot3_lift_lt 0 (by omega)]
    have e2 : (⟨(m+1) + ((m+1)+1), by omega⟩ : Fin ((m+1)+1+m+1+1)) = Fin.last ((m+1)+1+m+1) := Fin.ext (by simp; omega)
    rw [e2, liftPerm_last']
    congr 2; ext; simp
  | cast i =>
    rw [k3G_castSucc, idxBY_castSucc, idxAD_castSucc, rotPt_apply, rotPt_apply,
      rot3_lift_ge (m + 2 + i.val) (by omega) (by omega), rot3_lift_lt (i.val + 1) (by omega)]
    congr 2
    · ext; simp
    · ext; simp; omega

/-- **The rotation identifies the integrands**: `K₃` is the integrand of `F * G` read in the
coordinates `(a, y, b')`. -/
theorem k3Fn_eq {m : ℕ} (F G : S.Fn (m+1)) :
    (k3Fn S F G : S.Fn ((m+1)+1+m+1)) =
      (castFn (arity3 m) (convK S F G)).pull (permPointMap S (liftPerm (rot3 m))) := by
  apply Fn.ext
  intro z
  let π := permPointMap S (liftPerm (rot3 m))
  have hle : (S.extendVF (rotPt z)).Le (S.extendVF (π.toFun z)) :=
    S.le_extendVF_of_mem _ _ (fun i => S.extendVF_contains _ _)
  have hcast : (castFn (arity3 m) (convK S F G)).value (π.toFun z) = krcExt hle ((convK S F G).value (rotPt z)) :=
    castFn_value (arity3 m) (convK S F G) (π.toFun z) hle
  have hc : (convK S F G).value (rotPt z) =
      krcExt ((projBY S m).le _) (F.value ((projBY S m).toFun (rotPt z))) *
        krcExt ((diffADBY S m).le _) (G.value ((diffADBY S m).toFun (rotPt z))) :=
    (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _))
  calc (k3Fn S F G).value z
      = (G.pull (k3G S m)).value z * (F.pull (k3F S m)).value z := Fn.value_mul _ _ _
    _ = krcExt ((k3G S m).le z) (G.value ((k3G S m).toFun z)) *
          krcExt ((k3F S m).le z) (F.value ((k3F S m).toFun z)) :=
        congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)
    _ = krcExt (π.le z) (krcExt hle (krcExt ((diffADBY S m).le _) (G.value ((diffADBY S m).toFun (rotPt z))))) *
          krcExt (π.le z) (krcExt hle (krcExt ((projBY S m).le _) (F.value ((projBY S m).toFun (rotPt z))))) :=
        congrArg₂ (· * ·)
          ((krcExt_value_congr S G (diffADBY_rotPt z).symm _ _).trans
            ((krcExt_comp _ _ _).symm.trans (krcExt_comp _ _ _).symm))
          ((krcExt_value_congr S F (projBY_rotPt z).symm _ _).trans
            ((krcExt_comp _ _ _).symm.trans (krcExt_comp _ _ _).symm))
    _ = krcExt (π.le z) (krcExt hle (krcExt ((projBY S m).le _) (F.value ((projBY S m).toFun (rotPt z))) *
          krcExt ((diffADBY S m).le _) (G.value ((diffADBY S m).toFun (rotPt z))))) :=
        (mul_comm _ _).trans (((congrArg (krcExt (π.le z)) (map_mul (krcExt hle) _ _)).trans (map_mul _ _ _)).symm)
    _ = krcExt (π.le z) (krcExt hle ((convK S F G).value (rotPt z))) := congrArg _ (congrArg _ hc.symm)
    _ = krcExt (π.le z) ((castFn (arity3 m) (convK S F G)).value (π.toFun z)) := congrArg _ hcast.symm
    _ = _ := (Fn.value_pull _ _ _).symm

/-- **`∫ (f * g) = ∫ g · ∫ f`** on representatives: `leb(F * G) = leb G ⋆ leb F`. -/
theorem lebIter_convRep {m : ℕ} (F G : S.Fn (m+1)) :
    lebIter (m+1) (convRep S F G) = mulOmegaFn S (lebIter (m+1) G) (lebIter (m+1) F) := by
  have h1 : lebIter (m+1) (convRep S F G) = S.q • lebIter ((m+1)+((m+1)+1)) (convK S F G) := by
    rw [convRep, lebIter_smul, ← lebIter_headIntegralIter (p := m+1) ((m+1)+1)]
  have h2 : lebIter ((m+1)+((m+1)+1)) (convK S F G) = lebIter ((m+1)+1+m+1) (k3Fn S F G) := by
    rw [← lebIter_castFn (arity3 m), k3Fn_eq, lebIter_pull_perm]
  have h3 : lebIter ((m+1)+1+m+1) (k3Fn S F G) =
      lebIter ((m+1)+1) (Fn.headIntegralIter (m+1) (k3Fn S F G : S.Fn ((m+1)+1+(m+1)))) :=
    lebIter_headIntegralIter (p := (m+1)+1) (m+1) _
  have h4 : Fn.headIntegralIter (m+1) (k3Fn S F G : S.Fn ((m+1)+1+(m+1))) =
      (lebIter (m+1) G).pull (dMinusY S m) * F.pull (selPointMap S (selFT m)) := by
    unfold k3Fn k3F
    rw [headIntegralIter_mul_sel, headIntegralIter_k3G, headIntegralIter_k3G']
  have h5 : lebIter ((m+1)+1) ((lebIter (m+1) G).pull (dMinusY S m) * F.pull (selPointMap S (selFT m))) =
      lebIter (m+2) (actG S (lebIter (m+1) G) F) := by
    show lebIter (m+1) (Fn.headIntegral _) = lebIter (m+1) (Fn.headIntegral _)
    rw [headIntegral_refl]
  rw [h1, h2, h3, h4, h5, lebIter_actG]
  rfl

/-! ### `(f * g) exp_b = (f exp_b) * (g exp_b)` -/

/-- The terms of `(y, b', a, d) ↦ (y, b', a, d - a · b)`. -/
def convTwTm {m : ℕ} (b : Fin (m+1) → VFType (M := M)) : Fin (convN m + 1) → PTm M (convN m + 1) :=
  Fin.lastCases
    (PTm.sub (PTm.proj (Fin.last _)) (PTm.dot (m+1) (fun i => PTm.proj (idxAD m i.castSucc)) (fun i => PTm.const (b i))))
    (fun j => PTm.proj j.castSucc)

theorem convTwTm_base {Sx : Set M} (h0 : (0 : VFType (M := M)).val ∈ Sx) {m : ℕ}
    (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ Sx) : ∀ i, (convTwTm b i).Base Sx := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [convTwTm, Fin.lastCases_last]
    exact ⟨trivial, PTm.base_dot h0 _ _ _ (fun _ => trivial) hb⟩
  | cast i => rw [convTwTm, Fin.lastCases_castSucc]; exact trivial

variable (S) in
/-- `(y, b', a, d) ↦ (y, b', a, d - a · b)`. -/
def convTwPM {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real) :
    S.VFPointMap (convN m) (convN m) :=
  ptmPointMap S (convTwTm b) (convTwTm_base (zero_mem_base S) b hb)

theorem convTwPM_castSucc {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin (convN m + 1) → VFType (M := M)) (j : Fin (convN m)) :
    (convTwPM S b hb).toFun z j.castSucc = z j.castSucc := by
  show (convTwTm b j.castSucc).eval z = _
  rw [convTwTm, Fin.lastCases_castSucc]; rfl

theorem convTwPM_last {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin (convN m + 1) → VFType (M := M)) :
    (convTwPM S b hb).toFun z (Fin.last _) = z (Fin.last _) - ∑ i, z (idxAD m i.castSucc) * b i := by
  show (convTwTm b (Fin.last _)).eval z = _
  rw [convTwTm, Fin.lastCases_last]
  show z (Fin.last _) - (PTm.dot (m+1) _ _).eval z = _
  rw [PTm.eval_dot]; rfl

theorem cons_at_succ {n : ℕ} (y : VFType (M := M)) (t : Fin (n+1) → VFType (M := M)) (k : ℕ) (hk : k + 1 < n+1+1) :
    (Fin.cons y t : Fin (n+1+1) → VFType (M := M)) ⟨k+1, hk⟩ = t ⟨k, by omega⟩ := by
  have e : (⟨k+1, hk⟩ : Fin (n+1+1)) = Fin.succ ⟨k, by omega⟩ := rfl
  rw [e, Fin.cons_succ]

theorem twist_appendPt {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z t : Fin (m+1+1) → VFType (M := M)) :
    (convTwPM S b hb).toFun (appendPt (appendArity (m+1) (m+1)) z t) =
      appendPt (appendArity (m+1) (m+1)) z ((twistPM S b hb).toFun t) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [convTwPM_last]
    have e : (Fin.last (convN m) : Fin (convN m + 1)) = ⟨(m+1)+((m+1)+1), by simp [convN]⟩ := Fin.ext (by simp [convN])
    rw [e, appendPt_ge _ _ _ _ (show ¬ ((m+1)+((m+1)+1) < m+1+1) by omega),
      appendPt_ge _ _ _ _ (show ¬ ((m+1)+((m+1)+1) < m+1+1) by omega)]
    have e2 : (⟨(m+1)+((m+1)+1) - (m+1+1), by omega⟩ : Fin (m+1+1)) = Fin.last (m+1) :=
      Fin.ext (by show (m+1)+((m+1)+1) - (m+1+1) = m+1; omega)
    rw [e2, twistPM_last]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [idxAD_castSucc, appendPt_ge _ _ _ _ (show ¬ (m + 2 + i.val < m+1+1) by omega)]
    congr 2
    exact Fin.ext (by show m + 2 + i.val - (m+1+1) = i.val; omega)
  | cast j =>
    rw [convTwPM_castSucc]
    by_cases hj : j.val < m+1+1
    · rw [appendPt_lt _ _ _ _ (show (Fin.castSucc j).val < m+1+1 from hj),
        appendPt_lt _ _ _ _ (show (Fin.castSucc j).val < m+1+1 from hj)]
    · rw [appendPt_ge _ _ _ _ (show ¬ (Fin.castSucc j).val < m+1+1 from hj),
        appendPt_ge _ _ _ _ (show ¬ (Fin.castSucc j).val < m+1+1 from hj)]
      have hj' : j.val < (m+1) + ((m+1)+1) := j.isLt
      have e : (⟨(Fin.castSucc j).val - (m+1+1), by simp only [Fin.coe_castSucc]; omega⟩ : Fin (m+1+1)) =
          Fin.castSucc ⟨j.val - (m+1+1), by omega⟩ := Fin.ext (by simp)
      rw [e, twistPM_castSucc]

theorem cons_at_zero {n : ℕ} (y : VFType (M := M)) (t : Fin (n+1) → VFType (M := M)) (h : 0 < n+1+1) :
    (Fin.cons y t : Fin (n+1+1) → VFType (M := M)) ⟨0, h⟩ = y := rfl

theorem twist_convK_point1 {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (t : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (y : VFType (M := M)) :
    (twistPM S b hb).toFun ((projBY S m).toFun (Fin.cons y t)) =
      (projBY S m).toFun ((convTwPM S b hb).toFun
        (Fin.cons (affScalar false (∑ i : Fin (m+1), t ⟨i.val, by omega⟩ * b i) y) t)) := by
  have hB : ∀ (y' : VFType (M := M)) (i : Fin (m+1)),
      (Fin.cons y' t : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (idxBY m i.castSucc) = t ⟨i.val, by omega⟩ :=
    fun y' i => by rw [idxBY_castSucc]; exact cons_at_succ y' t i.val _
  have hB' : ∀ (y' : VFType (M := M)) (i : Fin (m+1)),
      (convTwPM S b hb).toFun (Fin.cons y' t) (idxBY m i.castSucc) = t ⟨i.val, by omega⟩ := fun y' i => by
    have e0 : idxBY m i.castSucc = Fin.castSucc ⟨i.val + 1, by simp [convN]; omega⟩ := by
      rw [idxBY_castSucc]; rfl
    rw [e0, convTwPM_castSucc, ← e0]
    exact hB y' i
  have hY : ∀ y' : VFType (M := M),
      (Fin.cons y' t : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (idxBY m (Fin.last (m+1))) = y' :=
    fun y' => by rw [idxBY_last]; rfl
  have hY' : ∀ y' : VFType (M := M),
      (convTwPM S b hb).toFun (Fin.cons y' t) (idxBY m (Fin.last (m+1))) = y' := fun y' => by
    have e0 : idxBY m (Fin.last (m+1)) = Fin.castSucc ⟨0, by simp [convN]⟩ := by rw [idxBY_last]; rfl
    rw [e0, convTwPM_castSucc, ← e0]
    exact hY y'
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [twistPM_last, projBY_apply, projBY_apply, hY, hY', affScalar_false]
    simp only [projBY_apply, hB]
  | cast i =>
    rw [twistPM_castSucc, projBY_apply, projBY_apply, hB, hB']

theorem twist_convK_point2 {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (t : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (y : VFType (M := M)) :
    (twistPM S b hb).toFun ((diffADBY S m).toFun (Fin.cons y t)) =
      (diffADBY S m).toFun ((convTwPM S b hb).toFun
        (Fin.cons (affScalar false (∑ i : Fin (m+1), t ⟨i.val, by omega⟩ * b i) y) t)) := by
  have hA : ∀ (y' : VFType (M := M)) (i : Fin (m+1)),
      (Fin.cons y' t : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (idxAD m i.castSucc) = t ⟨m+1+i.val, by omega⟩ :=
    fun y' i => by
      rw [idxAD_castSucc, ← cons_at_succ y' t (m+1+i.val) (by omega)]
      exact congrArg _ (Fin.ext (by show m + 2 + i.val = m + 1 + i.val + 1; omega))
  have hA' : ∀ (y' : VFType (M := M)) (i : Fin (m+1)),
      (convTwPM S b hb).toFun (Fin.cons y' t) (idxAD m i.castSucc) = t ⟨m+1+i.val, by omega⟩ := fun y' i => by
    have e0 : idxAD m i.castSucc = Fin.castSucc ⟨m + 2 + i.val, by simp [convN]; omega⟩ := by
      rw [idxAD_castSucc]; rfl
    rw [e0, convTwPM_castSucc, ← e0]
    exact hA y' i
  have hB : ∀ (y' : VFType (M := M)) (i : Fin (m+1)),
      (Fin.cons y' t : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (idxBY m i.castSucc) = t ⟨i.val, by omega⟩ :=
    fun y' i => by rw [idxBY_castSucc]; exact cons_at_succ y' t i.val _
  have hB' : ∀ (y' : VFType (M := M)) (i : Fin (m+1)),
      (convTwPM S b hb).toFun (Fin.cons y' t) (idxBY m i.castSucc) = t ⟨i.val, by omega⟩ := fun y' i => by
    have e0 : idxBY m i.castSucc = Fin.castSucc ⟨i.val + 1, by simp [convN]; omega⟩ := by
      rw [idxBY_castSucc]; rfl
    rw [e0, convTwPM_castSucc, ← e0]
    exact hB y' i
  have hY : ∀ y' : VFType (M := M),
      (Fin.cons y' t : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (idxBY m (Fin.last (m+1))) = y' :=
    fun y' => by rw [idxBY_last]; rfl
  have hY' : ∀ y' : VFType (M := M),
      (convTwPM S b hb).toFun (Fin.cons y' t) (idxBY m (Fin.last (m+1))) = y' := fun y' => by
    have e0 : idxBY m (Fin.last (m+1)) = Fin.castSucc ⟨0, by simp [convN]⟩ := by rw [idxBY_last]; rfl
    rw [e0, convTwPM_castSucc, ← e0]
    exact hY y'
  have hL : ∀ y' : VFType (M := M),
      (Fin.cons y' t : Fin ((m+1)+(m+1)+1+1) → VFType (M := M)) (idxAD m (Fin.last (m+1))) = t (Fin.last _) :=
    fun y' => by rw [idxAD_last]; exact cons_last_eq y' t
  have hL' : ∀ y' : VFType (M := M),
      (convTwPM S b hb).toFun (Fin.cons y' t) (idxAD m (Fin.last (m+1))) =
        t (Fin.last _) - ∑ i : Fin (m+1), t ⟨m+1+i.val, by omega⟩ * b i := fun y' => by
    rw [idxAD_last, convTwPM_last]
    simp only [hA]
    rw [← idxAD_last, hL]
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [twistPM_last, diffADBY_apply, diffADBY_apply, hL, hY, hL', hY', affScalar_false]
    simp only [diffADBY_apply, hA, hB, sub_mul, Finset.sum_sub_distrib]
    ring
  | cast i =>
    rw [twistPM_castSucc, diffADBY_apply, diffADBY_apply, hA, hB, hA', hB']

/-- The value comparison behind `twistRep_convRep`, at abstract points. -/
theorem convK_twist_value {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (F G : S.Fn (m+1)) (p p' : Fin (convN m + 1) → VFType (M := M)) (h' : (S.extendVF p').Le (S.extendVF p))
    (q1 : (twistPM S b hb).toFun ((projBY S m).toFun p) = (projBY S m).toFun ((convTwPM S b hb).toFun p'))
    (q2 : (twistPM S b hb).toFun ((diffADBY S m).toFun p) = (diffADBY S m).toFun ((convTwPM S b hb).toFun p')) :
    (convK S (twistRep S b hb F) (twistRep S b hb G)).value p =
      krcExt h' (((convK S F G).pull (convTwPM S b hb)).value p') := by
  have A1 : (S.extendVF ((projBY S m).toFun ((convTwPM S b hb).toFun p'))).Le (S.extendVF p) :=
    FourierSection3.Le.trans' ((projBY S m).le _) (FourierSection3.Le.trans' ((convTwPM S b hb).le p') h')
  have A2 : (S.extendVF ((diffADBY S m).toFun ((convTwPM S b hb).toFun p'))).Le (S.extendVF p) :=
    FourierSection3.Le.trans' ((diffADBY S m).le _) (FourierSection3.Le.trans' ((convTwPM S b hb).le p') h')
  have eF : ((twistRep S b hb F).pull (projBY S m)).value p =
      krcExt h' (krcExt ((convTwPM S b hb).le p') ((F.pull (projBY S m)).value ((convTwPM S b hb).toFun p'))) :=
    calc ((twistRep S b hb F).pull (projBY S m)).value p
        = krcExt ((projBY S m).le p) (krcExt ((twistPM S b hb).le _)
            (F.value ((twistPM S b hb).toFun ((projBY S m).toFun p)))) :=
          (Fn.value_pull _ _ _).trans (congrArg _ (Fn.value_pull _ _ _))
      _ = krcExt A1 (F.value ((projBY S m).toFun ((convTwPM S b hb).toFun p'))) :=
          (krcExt_comp _ _ _).trans (krcExt_value_congr S F q1 _ _)
      _ = krcExt h' (krcExt ((convTwPM S b hb).le p') (krcExt ((projBY S m).le _)
            (F.value ((projBY S m).toFun ((convTwPM S b hb).toFun p'))))) := by
          rw [krcExt_comp, krcExt_comp]
      _ = _ := congrArg (krcExt h') (congrArg _ (Fn.value_pull _ _ _).symm)
  have eG : ((twistRep S b hb G).pull (diffADBY S m)).value p =
      krcExt h' (krcExt ((convTwPM S b hb).le p') ((G.pull (diffADBY S m)).value ((convTwPM S b hb).toFun p'))) :=
    calc ((twistRep S b hb G).pull (diffADBY S m)).value p
        = krcExt ((diffADBY S m).le p) (krcExt ((twistPM S b hb).le _)
            (G.value ((twistPM S b hb).toFun ((diffADBY S m).toFun p)))) :=
          (Fn.value_pull _ _ _).trans (congrArg _ (Fn.value_pull _ _ _))
      _ = krcExt A2 (G.value ((diffADBY S m).toFun ((convTwPM S b hb).toFun p'))) :=
          (krcExt_comp _ _ _).trans (krcExt_value_congr S G q2 _ _)
      _ = krcExt h' (krcExt ((convTwPM S b hb).le p') (krcExt ((diffADBY S m).le _)
            (G.value ((diffADBY S m).toFun ((convTwPM S b hb).toFun p'))))) := by
          rw [krcExt_comp, krcExt_comp]
      _ = _ := congrArg (krcExt h') (congrArg _ (Fn.value_pull _ _ _).symm)
  calc (convK S (twistRep S b hb F) (twistRep S b hb G)).value p
      = ((twistRep S b hb F).pull (projBY S m)).value p * ((twistRep S b hb G).pull (diffADBY S m)).value p :=
        Fn.value_mul _ _ _
    _ = krcExt h' (krcExt ((convTwPM S b hb).le p') ((F.pull (projBY S m)).value ((convTwPM S b hb).toFun p'))) *
          krcExt h' (krcExt ((convTwPM S b hb).le p') ((G.pull (diffADBY S m)).value ((convTwPM S b hb).toFun p'))) :=
        congrArg₂ (· * ·) eF eG
    _ = krcExt h' (krcExt ((convTwPM S b hb).le p') ((convK S F G).value ((convTwPM S b hb).toFun p'))) :=
        ((congrArg (krcExt h') ((congrArg (krcExt ((convTwPM S b hb).le p')) (Fn.value_mul _ _ _)).trans
          (map_mul _ _ _))).trans (map_mul _ _ _)).symm
    _ = krcExt h' (((convK S F G).pull (convTwPM S b hb)).value p') := congrArg _ (Fn.value_pull _ _ _).symm

/-- **`(f * g) exp_b = (f exp_b) * (g exp_b)`** on representatives, exactly. -/
theorem twistRep_convRep {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (F G : S.Fn (m+1)) :
    twistRep S b hb (convRep S F G) = convRep S (twistRep S b hb F) (twistRep S b hb G) := by
  have h1 : twistRep S b hb (convRep S F G) =
      S.q • Fn.headIntegralIter ((m+1)+1) ((convK S F G).pull (convTwPM S b hb)) := by
    show (S.q • Fn.headIntegralIter ((m+1)+1) (convK S F G)).pull (twistPM S b hb) = _
    rw [Fn.pull_smul, headIntegralIter_pull (P := m+1) (Q := m+1) (j := m+1) _ _ _ (twist_appendPt b hb)]
  rw [h1]
  show S.q • Fn.headIntegralIter (m+1) (Fn.headIntegral ((convK S F G).pull (convTwPM S b hb))) =
    S.q • Fn.headIntegralIter (m+1) (Fn.headIntegral (convK S (twistRep S b hb F) (twistRep S b hb G)))
  congr 2
  symm
  refine headIntegral_eq_of_aff (k := (m+1)+(m+1)) _ _ false
    (fun t => ∑ i : Fin (m+1), t ⟨i.val, by omega⟩ * b i)
    (fun t => sum_mem_base _ _ (fun i => mul_mem_base _ (S.extendVF_contains t _)
      ((S.le_extendVF t).real (hb i)))) ?_
  intro t y h'
  have q1 := twist_convK_point1 b hb t y
  have q2 := twist_convK_point2 b hb t y
  exact convK_twist_value b hb F G _ _ h' q1 q2

/-! ### Bounded support and Proposition 4.4 -/

/-- **`f * g` vanishes outside `𝔬(0, min(α, β))`** if `f`, `g` vanish outside `𝔬(0, α)`, `𝔬(0, β)`. -/
theorem XBound.convRep {m : ℕ} {F G : S.Fn (m+1)} {α β : Values.Gamma (M := M)} (hF : XBound S α F)
    (hG : XBound S β G) : XBound S (min α β) (convRep S F G) := by
  intro z hz
  have h0 : (Fn.headIntegralIter ((m+1)+1) (convK S F G)).value z = 0 := by
    refine Fn.headIntegralIter_vanish (q := m+1)
      (fun t => ¬ ∀ i : Fin (m+1), (min α β).val < vval (t i.castSucc)) ((m+1)+1) (convK S F G) ?_ z hz
    intro w hw
    have hv : (convK S F G).value w =
        krcExt ((projBY S m).le w) (F.value ((projBY S m).toFun w)) *
          krcExt ((diffADBY S m).le w) (G.value ((diffADBY S m).toFun w)) :=
      (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _))
    refine hv.trans ?_
    by_cases hb : ∀ i : Fin (m+1), α.val < vval ((projBY S m).toFun w i.castSucc)
    · by_cases hg : ∀ i : Fin (m+1), β.val < vval ((diffADBY S m).toFun w i.castSucc)
      · exfalso
        apply hw
        intro i
        have e : Fn.tailN ((m+1)+1) w i.castSucc =
            (diffADBY S m).toFun w i.castSucc + (projBY S m).toFun w i.castSucc := by
          rw [Fn.tailN_apply, diffADBY_apply, projBY_apply, sub_add_cancel, idxAD_castSucc]
          congr 1
        rw [e]
        exact lt_vval_add (lt_of_le_of_lt (show (min α β).val ≤ β.val from min_le_right _ _) (hg i))
          (lt_of_le_of_lt (show (min α β).val ≤ α.val from min_le_left _ _) (hb i))
      · exact (congrArg (_ * ·) ((congrArg (krcExt ((diffADBY S m).le w)) (hG _ hg)).trans (map_zero _))).trans
          (mul_zero _)
    · exact (congrArg (· * _) ((congrArg (krcExt ((projBY S m).le w)) (hF _ hb)).trans (map_zero _))).trans
        (zero_mul _)
  have e : (FourierSection3.convRep S F G).value z =
      S.toPoint z S.q * (Fn.headIntegralIter ((m+1)+1) (convK S F G)).value z :=
    Fn.value_smul _ _ z
  exact e.trans ((congrArg _ h0).trans (mul_zero _))

/-- **Proposition 4.4 (convolution formula)**: for `b` definable,
`(f * g)^(b) = f̂(b) ĝ(b)` in `KCC`. -/
theorem fourierAt_convRep {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    {F G : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) (hG : G ∈ intRepSubmodule S m)
    {α β : Values.Gamma (M := M)} (hFX : XBound S α F) (hGX : XBound S β G) :
    fourierAt b hb (convRep_mem hF hG) (XBound.convRep hFX hGX) = fourierAt b hb hF hFX * fourierAt b hb hG hGX := by
  have e : fourierAtRep b hb (convRep_mem hF hG) (XBound.convRep hFX hGX) =
      mulBil S (fourierAtRep b hb hG hGX) (fourierAtRep b hb hF hFX) := by
    apply Subtype.ext
    show lebIter (m+1) (twistRep S b hb (convRep S F G)) =
      mulOmegaFn S (lebIter (m+1) (twistRep S b hb G)) (lebIter (m+1) (twistRep S b hb F))
    rw [twistRep_convRep, lebIter_convRep]
  calc kccMk S (fourierAtRep b hb (convRep_mem hF hG) (XBound.convRep hFX hGX))
      = kccMk S (mulBil S (fourierAtRep b hb hG hGX) (fourierAtRep b hb hF hFX)) := congrArg _ e
    _ = kccMk S (mulBil S (fourierAtRep b hb hF hFX) (fourierAtRep b hb hG hGX)) := congrArg _ (mulBil_comm S _ _)
    _ = _ := (kccMk_mul S _ _).symm

end FourierSection4
