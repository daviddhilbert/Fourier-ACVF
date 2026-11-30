import FourierSection3.BlockFubini

/-!
# Convolution of integrable functions (Proposition 3.16)

For representatives `F, G` on `VF^{m+1} × VF` of `f, g ∈ ifn(VF^{m+1})`, the function
`b ↦ f(b) g(a - b)` over `S⟨a⟩` is represented by `(b, d) ↦ 𝐪 ∫_y F(b, y) G(a - b, d - y)`, and
`f * g` by `(a, d) ↦ 𝐪 ∫_{(y, b)} K(y, b, a, d)` with `K(y, b, a, d) = F(b, y) G(a - b, d - y)`
(`convRep`). Coordinates of `K`: `y` (index `0`), `b` (`1 … m+1`), `a` (`m+2 … 2m+2`), `d` (last).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-- `z ↦ z ∘ σ`. -/
def selPointMap {k n : ℕ} (σ : Fin (n+1) → Fin (k+1)) : S.VFPointMap k n where
  toFun z := z ∘ σ
  map _ := mixedCoordinatePointMap σ id S.base.real
  map_val _ _ := rfl
  mem z i := S.extendVF_contains z (σ i)

/-- `z ↦ (z (τ i) - z (σ i))ᵢ`. -/
def diffSelPointMap {k n : ℕ} (σ τ : Fin (n+1) → Fin (k+1)) : S.VFPointMap k n where
  toFun z i := z (τ i) - z (σ i)
  map _ := diffPointMap σ τ S.base.real
  map_val _ _ := rfl
  mem z _ := sub_mem_base _ (S.extendVF_contains z _) (S.extendVF_contains z _)

/-- The number of coordinates of `K`, minus one: `(m+1) + (m+2)`. -/
abbrev convN (m : ℕ) : ℕ := (m+1) + ((m+1)+1)

/-- `i ↦ (index of b_i)`, and `last ↦ (index of y)`. -/
def idxBY (m : ℕ) : Fin (m+2) → Fin (convN m + 1) :=
  Fin.lastCases ⟨0, by simp only [convN]; omega⟩ (fun i => ⟨i.val + 1, by have := i.isLt; simp only [convN]; omega⟩)

/-- `i ↦ (index of a_i)`, and `last ↦ (index of d)`. -/
def idxAD (m : ℕ) : Fin (m+2) → Fin (convN m + 1) :=
  Fin.lastCases (Fin.last (convN m)) (fun i => ⟨m + 2 + i.val, by have := i.isLt; simp only [convN]; omega⟩)

/-- `(y, b, a, d) ↦ (b, y)`. -/
def projBY (m : ℕ) : S.VFPointMap (convN m) (m+1) := selPointMap S (idxBY m)

/-- `(y, b, a, d) ↦ (a - b, d - y)`. -/
def diffADBY (m : ℕ) : S.VFPointMap (convN m) (m+1) := diffSelPointMap S (idxBY m) (idxAD m)

/-- **`K(y, b, a, d) = F(b, y) G(a - b, d - y)`.** -/
def convK {m : ℕ} (F G : S.Fn (m+1)) : S.Fn (convN m) :=
  F.pull (projBY S m) * G.pull (diffADBY S m)

/-- **The representative of `f * g`**: `(a, d) ↦ 𝐪 ∫_{(y, b)} F(b, y) G(a - b, d - y)`. -/
def convRep {m : ℕ} (F G : S.Fn (m+1)) : S.Fn (m+1) :=
  S.q • Fn.headIntegralIter ((m+1)+1) (convK S F G)

variable {S}

/-! ### Integrability of `f * g` -/

theorem idxBY_lt (m : ℕ) (i : Fin (m+2)) : (idxBY m i).val < convN m := by
  cases i using Fin.lastCases with
  | last => simp [idxBY, convN]
  | cast j => simp [idxBY, convN]; omega

theorem idxAD_lt (m : ℕ) (i : Fin (m+1)) : (idxAD m i.castSucc).val < convN m := by
  simp [idxAD, convN]; omega

theorem projBY_ignoreLast {m : ℕ} (x x' : Fin (convN m + 1) → VFType (M := M))
    (hin : ∀ i : Fin (convN m), x' i.castSucc = x i.castSucc) :
    (projBY S m).toFun x' = (projBY S m).toFun x := by
  funext i
  show x' (idxBY m i) = x (idxBY m i)
  rw [show idxBY m i = Fin.castSucc ⟨(idxBY m i).val, idxBY_lt m i⟩ from Fin.ext rfl]
  exact hin _

theorem diffADBY_shift {m : ℕ} (x x' : Fin (convN m + 1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin (convN m), x' i.castSucc = x i.castSucc)
    (hlast : x' (Fin.last (convN m)) = x (Fin.last (convN m)) - e) :
    (∀ i : Fin (m+1), (diffADBY S m).toFun x' i.castSucc = (diffADBY S m).toFun x i.castSucc) ∧
      (diffADBY S m).toFun x' (Fin.last (m+1)) = (diffADBY S m).toFun x (Fin.last (m+1)) - e := by
  refine ⟨fun i => ?_, ?_⟩
  · show x' (idxAD m i.castSucc) - x' (idxBY m i.castSucc) = x (idxAD m i.castSucc) - x (idxBY m i.castSucc)
    rw [show idxAD m i.castSucc = Fin.castSucc ⟨(idxAD m i.castSucc).val, idxAD_lt m i⟩ from Fin.ext rfl,
      show idxBY m i.castSucc = Fin.castSucc ⟨(idxBY m i.castSucc).val, idxBY_lt m _⟩ from Fin.ext rfl, hin, hin]
  · show x' (idxAD m (Fin.last (m+1))) - x' (idxBY m (Fin.last (m+1))) =
      x (idxAD m (Fin.last (m+1))) - x (idxBY m (Fin.last (m+1))) - e
    simp only [idxAD, idxBY, Fin.lastCases_last]
    rw [hlast, show (⟨0, by simp only [convN]; omega⟩ : Fin (convN m + 1)) = Fin.castSucc ⟨0, by simp only [convN]; omega⟩
      from Fin.ext rfl, hin]
    ring

theorem LastInv.convK {W : Set (VFType (M := M))} {m : ℕ} (F : S.Fn (m+1)) {G : S.Fn (m+1)}
    (hG : LastInv S W G) : LastInv S W (convK S F G) :=
  LastInv.mul (LastInv.pull_ignoreLast _ projBY_ignoreLast F) (LastInv.pull_shift _ diffADBY_shift hG)

theorem LastBound.headIntegralIter {γ : Values.Gamma (M := M)} {p : ℕ} :
    ∀ (j : ℕ) {f : S.Fn (p + j)}, LastBound γ f → LastBound γ (Fn.headIntegralIter j f)
  | 0, _, hf => hf
  | j+1, f, hf => LastBound.headIntegralIter (p := p) j (f := Fn.headIntegral f) hf.headIntegral

theorem projBY_last {m : ℕ} (z : Fin (convN m + 1) → VFType (M := M)) :
    (projBY S m).toFun z (Fin.last (m+1)) = z 0 := by
  show z (idxBY m (Fin.last (m+1))) = z 0
  simp only [idxBY, Fin.lastCases_last]
  rfl

theorem diffADBY_last {m : ℕ} (z : Fin (convN m + 1) → VFType (M := M)) :
    (diffADBY S m).toFun z (Fin.last (m+1)) = z (Fin.last (convN m)) - z 0 := by
  show z (idxAD m (Fin.last (m+1))) - z (idxBY m (Fin.last (m+1))) = _
  simp only [idxAD, idxBY, Fin.lastCases_last]
  rfl

theorem LastBound.convK {m : ℕ} {F G : S.Fn (m+1)} {α β : Values.Gamma (M := M)} (hF : LastBound α F)
    (hG : LastBound β G) : LastBound (min α β) (convK S F G) := fun z hz => by
  have hv := Fn.value_mul (F.pull (projBY S m)) (G.pull (diffADBY S m)) z
  show (F.pull (projBY S m) * G.pull (diffADBY S m)).value z = 0
  rw [hv, Fn.value_pull, Fn.value_pull]
  by_cases hF0 : F.value ((projBY S m).toFun z) = 0
  · have e0 : krcExt ((projBY S m).le z) (F.value ((projBY S m).toFun z)) = 0 :=
      (congrArg (krcExt ((projBY S m).le z)) hF0).trans (map_zero _)
    exact (congrArg (· * krcExt ((diffADBY S m).le z) (G.value ((diffADBY S m).toFun z))) e0).trans (zero_mul _)
  · have hα : α.val < vval (z 0) := by
      by_contra h
      exact hF0 (hF _ (by rw [projBY_last]; exact h))
    have hG0 : G.value ((diffADBY S m).toFun z) = 0 := by
      apply hG
      intro hβ
      apply hz
      have hβ' : β.val < vval (z (Fin.last (convN m)) - z 0) := by rw [← diffADBY_last]; exact hβ
      have hmα : (min α β).val < vval (z 0) := lt_of_le_of_lt (show (min α β).val ≤ α.val from min_le_left α β) hα
      have hmβ : (min α β).val < vval (z (Fin.last (convN m)) - z 0) :=
        lt_of_le_of_lt (show (min α β).val ≤ β.val from min_le_right α β) hβ'
      have := lt_vval_add hmβ hmα
      rwa [sub_add_cancel] at this
    have e0 : krcExt ((diffADBY S m).le z) (G.value ((diffADBY S m).toFun z)) = 0 :=
      (congrArg (krcExt ((diffADBY S m).le z)) hG0).trans (map_zero _)
    exact (congrArg (krcExt ((projBY S m).le z) (F.value ((projBY S m).toFun z)) * ·) e0).trans (mul_zero _)

/-- **`f * g` is integrable** (Proposition 3.16, first claim). -/
theorem convRep_mem {m : ℕ} {F G : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) (hG : G ∈ intRepSubmodule S m) :
    convRep S F G ∈ intRepSubmodule S m := by
  obtain ⟨_, α, hα⟩ := hF
  obtain ⟨hGi, β, hβ⟩ := hG
  exact ⟨LastInv.smul (LastInv.headIntegralIter ((m+1)+1) (LastInv.convK F hGi)) S.q, min α β,
    (LastBound.headIntegralIter ((m+1)+1) (LastBound.convK hα hβ)).smul S.q⟩

/-- If `G` represents `0` then so does `F * G`. -/
theorem convRep_ooInv_right {m : ℕ} (F : S.Fn (m+1)) {G : S.Fn (m+1)} (hG : LastInv S OOset G) :
    LastInv S OOset (convRep S F G) :=
  LastInv.smul (LastInv.headIntegralIter ((m+1)+1) (LastInv.convK F hG)) S.q

/-! ### If `F` represents `0`, so does `F * G` -/

/-- `(0, …, 0, -1)`. -/
def lastVec (k : ℕ) : Fin (k+1) → VFType (M := M) := fun i => if i = Fin.last k then -1 else 0

/-- `(-1, 0, …, 0, -1)` on the coordinates of `K`. -/
def convShift (m : ℕ) : Fin (convN m + 1) → VFType (M := M) :=
  fun i => if i.val = 0 ∨ i = Fin.last (convN m) then -1 else 0

theorem ShiftInv.congr_u {W : Set (VFType (M := M))} {k : ℕ} {u u' : Fin (k+1) → VFType (M := M)} {f : S.Fn k}
    (h : u = u') (hf : ShiftInv S W u f) : ShiftInv S W u' f := h ▸ hf

theorem lastVec_mem (k : ℕ) : ∀ j, ((lastVec (M := M) k) j).val ∈ S.base.real := fun j => by
  unfold lastVec
  split_ifs
  · exact neg_mem_base S (one_mem_base S)
  · exact zero_mem_base S

theorem convShift_mem (m : ℕ) : ∀ j, ((convShift (M := M) m) j).val ∈ S.base.real := fun j => by
  unfold convShift
  split_ifs
  · exact neg_mem_base S (one_mem_base S)
  · exact zero_mem_base S

theorem tail_lastVec (k : ℕ) : Fin.tail (lastVec (M := M) (k+1)) = lastVec k := by
  funext i
  simp only [Fin.tail, lastVec, ← Fin.succ_last, Fin.succ_inj]

theorem tail_convShift (m : ℕ) : Fin.tail (convShift (M := M) m) = lastVec ((m+1)+(m+1)) := by
  funext i
  simp only [Fin.tail, convShift, lastVec, Fin.val_succ, Nat.add_one_ne_zero, false_or]
  congr 1
  apply propext
  constructor
  · intro h; exact Fin.succ_injective _ (h.trans (Fin.succ_last _).symm)
  · intro h; rw [h]; exact Fin.succ_last _

theorem ShiftInv.headIntegralIter_last {W : Set (VFType (M := M))} {p : ℕ} :
    ∀ (j : ℕ) {f : S.Fn (p + j)}, ShiftInv S W (lastVec (p + j)) f →
      ShiftInv S W (lastVec p) (Fn.headIntegralIter j f)
  | 0, _, hf => hf
  | j+1, f, hf => ShiftInv.headIntegralIter_last (p := p) j (f := Fn.headIntegral f)
      ((ShiftInv.headIntegral (u := lastVec (p + (j+1))) (lastVec_mem (S := S) _) hf).congr_u (tail_lastVec (p+j)))

theorem ShiftInv.lastVec_toLastInv {W : Set (VFType (M := M))} {k : ℕ} {f : S.Fn k}
    (hf : ShiftInv S W (lastVec k) f) : LastInv S W f := by
  intro x x' e he hin hlast h h'
  refine hf x x' e he (fun j => ?_) h h'
  cases j using Fin.lastCases with
  | last =>
    show x' (Fin.last k) = x (Fin.last k) + lastVec k (Fin.last k) * e
    rw [show lastVec (M := M) k (Fin.last k) = -1 from if_pos rfl, hlast]; ring
  | cast l =>
    have hl : l.castSucc ≠ Fin.last k := Fin.castSucc_ne_last l
    simp only [lastVec, if_neg hl, zero_mul, add_zero]
    exact hin l

/-- A pull-back along a map that turns the shift by `u e` into a shift of the last coordinate. -/
theorem ShiftInv.pull_lastShift {W : Set (VFType (M := M))} {k k' : ℕ} (u : Fin (k+1) → VFType (M := M))
    (θ : S.VFPointMap k k')
    (hθ : ∀ (x x' : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)), (∀ j, x' j = x j + u j * e) →
      (∀ i : Fin k', θ.toFun x' i.castSucc = θ.toFun x i.castSucc) ∧
        θ.toFun x' (Fin.last k') = θ.toFun x (Fin.last k') - e)
    {F : S.Fn k'} (hF : LastInv S W F) : ShiftInv S W u (F.pull θ) := by
  intro x x' e he hx' h h'
  obtain ⟨hin', hlast'⟩ := hθ x x' e hx'
  have hxs : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem' x e)
  have hθx : ∀ i, (θ.toFun x i).val ∈ (S.extendVF (Fin.snoc x e)).base.real := fun i => hxs.real (θ.mem x i)
  have B : (S.extendVF (Fin.snoc (θ.toFun x) e)).Le (S.extendVF (Fin.snoc x e)) :=
    S.le_extendVF_of_mem _ _ (snoc_mem' _ e hθx (snoc_right_mem' x e))
  have h1 : (S.extendVF (θ.toFun x)).Le (S.extendVF (Fin.snoc (θ.toFun x) e)) :=
    S.le_extendVF_of_mem _ _ (snoc_left_mem' _ e)
  have h2 : (S.extendVF (θ.toFun x')).Le (S.extendVF (Fin.snoc (θ.toFun x) e)) := by
    apply S.le_extendVF_of_mem
    intro i
    cases i using Fin.lastCases with
    | last => rw [hlast']; exact sub_mem_base _ (snoc_left_mem' _ e _) (snoc_right_mem' _ e)
    | cast j => rw [hin' j]; exact snoc_left_mem' _ e _
  have key := congrArg (krcExt B) (hF (θ.toFun x) (θ.toFun x') e he hin' hlast' h1 h2)
  calc krcExt h ((F.pull θ).value x)
      = krcExt h (krcExt (θ.le x) (F.value (θ.toFun x))) := congrArg _ (Fn.value_pull _ _ x)
    _ = krcExt B (krcExt h1 (F.value (θ.toFun x))) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt B (krcExt h2 (F.value (θ.toFun x'))) := key
    _ = krcExt h' (krcExt (θ.le x') (F.value (θ.toFun x'))) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = _ := congrArg _ (Fn.value_pull _ _ x').symm

theorem convShift_at_by {m : ℕ} (i : Fin (m+1)) : convShift (M := M) m (idxBY m i.castSucc) = 0 := by
  unfold convShift
  rw [if_neg]
  simp only [idxBY, Fin.lastCases_castSucc]
  rintro (h | h)
  · simp at h
  · have := congrArg Fin.val h; simp [convN] at this; omega

theorem convShift_at_ad {m : ℕ} (i : Fin (m+1)) : convShift (M := M) m (idxAD m i.castSucc) = 0 := by
  unfold convShift
  rw [if_neg]
  simp only [idxAD, Fin.lastCases_castSucc]
  rintro (h | h)
  · simp at h
  · have := congrArg Fin.val h; simp [convN] at this; omega

theorem projBY_lastShift {m : ℕ} (x x' : Fin (convN m + 1) → VFType (M := M)) (e : VFType (M := M))
    (hx' : ∀ j, x' j = x j + convShift m j * e) :
    (∀ i : Fin (m+1), (projBY S m).toFun x' i.castSucc = (projBY S m).toFun x i.castSucc) ∧
      (projBY S m).toFun x' (Fin.last (m+1)) = (projBY S m).toFun x (Fin.last (m+1)) - e := by
  refine ⟨fun i => ?_, ?_⟩
  · show x' (idxBY m i.castSucc) = x (idxBY m i.castSucc)
    rw [hx', convShift_at_by, zero_mul, add_zero]
  · rw [projBY_last, projBY_last, hx' 0]
    have : convShift (M := M) m 0 = -1 := by unfold convShift; exact if_pos (Or.inl (by simp))
    rw [this]; ring

theorem diffADBY_const {m : ℕ} (x x' : Fin (convN m + 1) → VFType (M := M)) (e : VFType (M := M))
    (hx' : ∀ j, x' j = x j + convShift m j * e) : (diffADBY S m).toFun x' = (diffADBY S m).toFun x := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [diffADBY_last, diffADBY_last, hx' 0, hx' (Fin.last _)]
    have h0 : convShift (M := M) m 0 = -1 := by unfold convShift; exact if_pos (Or.inl (by simp))
    have hl : convShift (M := M) m (Fin.last (convN m)) = -1 := by unfold convShift; exact if_pos (Or.inr rfl)
    rw [h0, hl]; ring
  | cast j =>
    show x' (idxAD m j.castSucc) - x' (idxBY m j.castSucc) = x (idxAD m j.castSucc) - x (idxBY m j.castSucc)
    rw [hx', hx', convShift_at_ad, convShift_at_by, zero_mul, add_zero, add_zero]

/-- If `F` represents `0` then so does `F * G`. -/
theorem convRep_ooInv_left {m : ℕ} {F : S.Fn (m+1)} (hF : LastInv S OOset F) (G : S.Fn (m+1)) :
    LastInv S OOset (convRep S F G) := by
  have hK : ShiftInv S OOset (convShift m) (convK S F G) :=
    ShiftInv.mul' (ShiftInv.pull_lastShift _ _ projBY_lastShift hF) (ShiftInv.pull_const _ _ diffADBY_const G)
  have h1 := ShiftInv.headIntegral (convShift_mem (S := S) m) hK
  have h2 := h1.congr_u (tail_convShift m)
  have h3 := ShiftInv.headIntegralIter_last (p := m+1) (m+1) h2
  exact LastInv.smul (ShiftInv.lastVec_toLastInv h3) S.q

/-! ### The bilinear convolution on `ifn` -/

theorem headIntegralIter_smul' {p : ℕ} : ∀ (j : ℕ) (r : S.KRC) (f : S.Fn (p + j)),
    Fn.headIntegralIter j (r • f) = r • Fn.headIntegralIter j f
  | 0, _, _ => rfl
  | j+1, r, f => by
    show Fn.headIntegralIter j (Fn.headIntegral (r • f)) = r • Fn.headIntegralIter j (Fn.headIntegral f)
    rw [headIntegral_smul, headIntegralIter_smul' (p := p) j]

theorem convRep_add_left {m : ℕ} (F F' G : S.Fn (m+1)) :
    convRep S (F + F') G = convRep S F G + convRep S F' G := by
  unfold convRep convK
  rw [Fn.pull_add, add_mul, Fn.headIntegralIter_add, smul_add]

theorem convRep_add_right {m : ℕ} (F G G' : S.Fn (m+1)) :
    convRep S F (G + G') = convRep S F G + convRep S F G' := by
  unfold convRep convK
  rw [Fn.pull_add, mul_add, Fn.headIntegralIter_add, smul_add]

theorem convRep_smul_left {m : ℕ} (r : S.KRC) (F G : S.Fn (m+1)) :
    convRep S (r • F) G = r • convRep S F G := by
  unfold convRep convK
  rw [Fn.pull_smul, smul_mul_assoc, headIntegralIter_smul', smul_comm]

theorem convRep_smul_right {m : ℕ} (r : S.KRC) (F G : S.Fn (m+1)) :
    convRep S F (r • G) = r • convRep S F G := by
  unfold convRep convK
  rw [Fn.pull_smul, mul_smul_comm, headIntegralIter_smul', smul_comm]

variable (S) in
/-- The convolution on integrable representatives, `KRC`-bilinear. -/
def convRepBil (m : ℕ) : intRepSubmodule S m →ₗ[S.KRC] intRepSubmodule S m →ₗ[S.KRC] intRepSubmodule S m :=
  LinearMap.mk₂ S.KRC (fun F G => ⟨convRep S F G, convRep_mem F.2 G.2⟩)
    (fun F F' G => Subtype.ext (convRep_add_left (F : S.Fn (m+1)) F' G))
    (fun r F G => Subtype.ext (convRep_smul_left r (F : S.Fn (m+1)) G))
    (fun F G G' => Subtype.ext (convRep_add_right (F : S.Fn (m+1)) G G'))
    (fun r F G => Subtype.ext (convRep_smul_right r (F : S.Fn (m+1)) G))

variable (S) in
def convIfnAux (m : ℕ) : Ifn S m →ₗ[S.KRC] intRepSubmodule S m →ₗ[S.KRC] Ifn S m :=
  (oInvSubmodule S m).liftQ ((convRepBil S m).compr₂ (oInvSubmodule S m).mkQ).flip (by
    intro G hG
    show ((convRepBil S m).compr₂ (oInvSubmodule S m).mkQ).flip G = 0
    refine LinearMap.ext fun F => ?_
    exact (Submodule.Quotient.mk_eq_zero (oInvSubmodule S m)).mpr (convRep_ooInv_right (F : S.Fn (m+1)) hG))

set_option maxHeartbeats 2000000 in
variable (S) in
/-- **The convolution `* : ifn(VF^{m+1})² → ifn(VF^{m+1})`** (Proposition 3.16), `KRC`-bilinear. -/
def convIfn (m : ℕ) : Ifn S m →ₗ[S.KRC] Ifn S m →ₗ[S.KRC] Ifn S m :=
  (oInvSubmodule S m).liftQ (convIfnAux S m).flip (by
    intro F hF
    show (convIfnAux S m).flip F = 0
    refine LinearMap.ext fun y => ?_
    obtain ⟨G, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    show (oInvSubmodule S m).mkQ (convRepBil S m F G) = 0
    exact (Submodule.Quotient.mk_eq_zero (oInvSubmodule S m)).mpr (convRep_ooInv_left hF (G : S.Fn (m+1))))

theorem convIfn_mk {m : ℕ} (F G : intRepSubmodule S m) :
    convIfn S m (Submodule.Quotient.mk F) (Submodule.Quotient.mk G) =
      Submodule.Quotient.mk ⟨convRep S F G, convRep_mem F.2 G.2⟩ := rfl

/-! ### Commutativity -/

theorem projBY_append {m : ℕ} (w : Fin (m+1+1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    (projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t) = Fin.lastCases (w 0) (fun k => w k.succ) := by
  funext i
  show appendPt (appendArity (m+1) (m+1)) w t (idxBY m i) = _
  cases i using Fin.lastCases with
  | last =>
    simp only [idxBY, Fin.lastCases_last, appendPt]
    rw [dif_pos (by simp)]
    rfl
  | cast k =>
    simp only [idxBY, Fin.lastCases_castSucc, appendPt]
    rw [dif_pos (by simp; omega)]
    congr 1

theorem diffADBY_append {m : ℕ} (w : Fin (m+1+1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    (diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t) =
      Fin.lastCases (t (Fin.last (m+1)) - w 0) (fun k => t k.castSucc - w k.succ) := by
  funext i
  show appendPt (appendArity (m+1) (m+1)) w t (idxAD m i) - appendPt (appendArity (m+1) (m+1)) w t (idxBY m i) = _
  cases i using Fin.lastCases with
  | last =>
    simp only [idxAD, idxBY, Fin.lastCases_last, appendPt]
    rw [dif_neg (by simp [convN]), dif_pos (by simp)]
    congr 1
    · congr 1; ext; simp [convN]
  | cast k =>
    simp only [idxAD, idxBY, Fin.lastCases_castSucc, appendPt]
    rw [dif_neg (by simp; omega), dif_pos (by simp; omega)]
    congr 1
    congr 1; ext; simp

/-- The constants `(d, a)` of the substitution `(y, b) ↦ (d - y, a - b)`. -/
def reflConst {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) : Fin (m+1+1) → VFType (M := M) :=
  Fin.cons (t (Fin.last (m+1))) (fun i => t i.castSucc)

theorem reflConst_mem {m : ℕ} (t : Fin (m+1+1) → VFType (M := M)) :
    ∀ i, ((reflConst t) i).val ∈ (S.extendVF t).base.real := fun i => by
  cases i using Fin.cases with
  | zero => exact S.extendVF_contains t _
  | succ k => exact S.extendVF_contains t _

theorem refl_points {m : ℕ} (w : Fin (m+1+1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    (projBY S m).toFun (appendPt (appendArity (m+1) (m+1))
        ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t) =
      (diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t) ∧
    (diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1))
        ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t) =
      (projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t) := by
  rw [projBY_append, diffADBY_append, diffADBY_append, projBY_append]
  constructor
  · funext i
    cases i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; rfl
    | cast k => simp only [Fin.lastCases_castSucc]; rfl
  · funext i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      show t (Fin.last (m+1)) - (t (Fin.last (m+1)) - w 0) = w 0
      ring
    | cast k =>
      simp only [Fin.lastCases_castSucc]
      show t k.castSucc - (t k.castSucc - w k.succ) = w k.succ
      ring

theorem fixTail_convK_refl {m : ℕ} (F G : S.Fn (m+1)) (t : Fin (m+1+1) → VFType (M := M)) :
    (fixTail S (convK S F G) t).pull (affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)) =
      fixTail S (convK S G F) t := by
  apply Fn.ext
  intro w
  have hSt : S.Le ((S.extendVF t).extendVF w) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF w)
  have htw : ∀ i, (t i).val ∈ ((S.extendVF t).extendVF w).base.real :=
    fun i => ((S.extendVF t).le_extendVF w).real (S.extendVF_contains t i)
  have hSt' : S.Le ((S.extendVF t).extendVF
      ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w)) :=
    Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF _)
  have P1 := appendPt_le hSt' (appendArity (m+1) (m+1))
    ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t
    ((S.extendVF t).extendVF_contains _) (fun i => ((S.extendVF t).le_extendVF _).real (S.extendVF_contains t i))
  have P2 := appendPt_le hSt (appendArity (m+1) (m+1)) w t ((S.extendVF t).extendVF_contains w) htw
  have Q1 := Le.trans' P1 ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).le w)
  obtain ⟨pF, pG⟩ := refl_points (S := S) w t
  have hv1 := Fn.value_mul (F.pull (projBY S m)) (G.pull (diffADBY S m))
    (appendPt (appendArity (m+1) (m+1)) ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t)
  have hv2 := Fn.value_mul (G.pull (projBY S m)) (F.pull (diffADBY S m)) (appendPt (appendArity (m+1) (m+1)) w t)
  have hF : krcExt Q1 (krcExt ((projBY S m).le (appendPt (appendArity (m+1) (m+1))
        ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t))
        (F.value ((projBY S m).toFun (appendPt (appendArity (m+1) (m+1))
          ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t)))) =
      krcExt P2 (krcExt ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1)) w t))
        (F.value ((diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t)))) := by
    have a1 := krcExt_comp ((projBY S m).le (appendPt (appendArity (m+1) (m+1))
        ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t)) Q1
      (F.value ((projBY S m).toFun (appendPt (appendArity (m+1) (m+1))
          ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t)))
    have a3 := krcExt_value_congr S F pF
      (Le.trans' ((projBY S m).le (appendPt (appendArity (m+1) (m+1))
        ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t)) Q1)
      (Le.trans' ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1)) w t)) P2)
    have a5 := krcExt_comp ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1)) w t)) P2
      (F.value ((diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t)))
    exact a1.trans (a3.trans a5.symm)
  have hG : krcExt Q1 (krcExt ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1))
        ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t))
        (G.value ((diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1))
          ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t)))) =
      krcExt P2 (krcExt ((projBY S m).le (appendPt (appendArity (m+1) (m+1)) w t))
        (G.value ((projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t)))) := by
    have a1 := krcExt_comp ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1))
        ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t)) Q1
      (G.value ((diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1))
          ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t)))
    have a3 := krcExt_value_congr S G pG
      (Le.trans' ((diffADBY S m).le (appendPt (appendArity (m+1) (m+1))
        ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t)) Q1)
      (Le.trans' ((projBY S m).le (appendPt (appendArity (m+1) (m+1)) w t)) P2)
    have a5 := krcExt_comp ((projBY S m).le (appendPt (appendArity (m+1) (m+1)) w t)) P2
      (G.value ((projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) w t)))
    exact a1.trans (a3.trans a5.symm)
  have h1 := Fn.value_pull (affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t))
    (fixTail S (convK S F G) t) w
  have h2 := fixTail_value (convK S F G) t ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) P1
  have h3 := krcExt_comp P1 ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).le w)
    ((convK S F G).value (appendPt (appendArity (m+1) (m+1))
      ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).toFun w) t))
  have h4 := fixTail_value (convK S G F) t w P2
  refine h1.trans ((congrArg (krcExt ((affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t)).le w)) h2).trans
    (h3.trans (Eq.trans ?_ h4.symm)))
  refine (congrArg (krcExt Q1) (hv1.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).trans ?_
  refine Eq.trans ?_ (congrArg (krcExt P2) (hv2.trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))).symm
  exact (map_mul (krcExt Q1) _ _).trans ((congrArg₂ (· * ·) hF hG).trans ((mul_comm _ _).trans (map_mul (krcExt P2) _ _).symm))

/-- **The convolution is commutative** (Proposition 3.16): `F * G = G * F` as representatives. -/
theorem convRep_comm {m : ℕ} (F G : S.Fn (m+1)) : convRep S F G = convRep S G F := by
  have h : Fn.headIntegralIter ((m+1)+1) (convK S F G) = Fn.headIntegralIter ((m+1)+1) (convK S G F) := by
    apply Fn.ext
    intro t
    calc (Fn.headIntegralIter ((m+1)+1) (convK S F G)).value t
        = (fixTail S (convK S F G) t).integral := headIntegralIter_value (m+1) _ t
      _ = ((fixTail S (convK S F G) t).pull
            (affVFPointMap (S.extendVF t) true (reflConst t) (reflConst_mem t))).integral :=
          (integral_pull_aff _ true _ _ _).symm
      _ = (fixTail S (convK S G F) t).integral := congrArg _ (fixTail_convK_refl F G t)
      _ = _ := (headIntegralIter_value (m+1) _ t).symm
  unfold convRep
  rw [h]

theorem convIfn_comm {m : ℕ} (f g : Ifn S m) : convIfn S m f g = convIfn S m g f :=
  Submodule.Quotient.induction_on _ f fun F => Submodule.Quotient.induction_on _ g fun G =>
    congrArg (Submodule.Quotient.mk (p := oInvSubmodule S m)) (Subtype.ext (convRep_comm (F : S.Fn (m+1)) G))

end FourierSection3
