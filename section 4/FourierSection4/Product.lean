import FourierSection4.GlobalInversion

/-!
# The pointwise product of `KCC`-valued functions

For functions `f, g ∈ fn(VF^{m+1}, KCC)` represented by `P`, `Q` on `VF^{m+1} × VF`, the product
`f(x) g(x)` in the ring `KCC` is the normalized convolution of the values in the last coordinate
(Section 3, `mulOmegaFn`): `fg` is represented by

`mulRep P Q (x, d) = 𝐪 ∫_y P(x, y) Q(x, d - y)`,

the head integral of `mulK P Q (y, x, d) = P(x, y) Q(x, d - y)`. When `P` does not depend on `x`
this is Section 3's action `actRep` of `KCC` on `ifn`.

* `mulRep_comm`: `mulRep P Q = mulRep Q P` (reflection `y ↦ d - y`);
* `LastInv.mulRep_right`, `LastInv.mulRep_left`: invariance in the last coordinate of either factor
  passes to the product; in particular the product respects the equivalence of representatives;
* `mulRep_mem`: the product of integrable representatives is an integrable representative;
* `XBound.mulRep_left`, `XBound.mulRep_right`: bounded support in `x` of either factor passes to the
  product.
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

/-! ### `(y, x, d) ↦ (x, y)` -/

/-- The coordinates of `(x, y)` in `(y, x, d)`. -/
def pairIdx (m : ℕ) : Fin (m+1+1) → Fin (m+2+1) :=
  Fin.lastCases (motive := fun _ => Fin (m+2+1)) 0 (fun i => i.castSucc.succ)

variable (S) in
/-- `(y, x, d) ↦ (x, y)`. -/
def pairPM (m : ℕ) : S.VFPointMap (m+2) (m+1) := selPointMap S (pairIdx m)

theorem pairPM_castSucc {m : ℕ} (z : Fin (m+2+1) → VFType (M := M)) (i : Fin (m+1)) :
    (pairPM S m).toFun z i.castSucc = z i.castSucc.succ := by
  show z (pairIdx m i.castSucc) = _
  rw [pairIdx, Fin.lastCases_castSucc]

theorem pairPM_last {m : ℕ} (z : Fin (m+2+1) → VFType (M := M)) :
    (pairPM S m).toFun z (Fin.last _) = z 0 := by
  show z (pairIdx m (Fin.last _)) = _
  rw [pairIdx, Fin.lastCases_last]

theorem pairPM_ignoreLast {m : ℕ} (x x' : Fin (m+2+1) → VFType (M := M))
    (hin : ∀ i : Fin (m+2), x' i.castSucc = x i.castSucc) : (pairPM S m).toFun x' = (pairPM S m).toFun x := by
  funext k
  cases k using Fin.lastCases with
  | last => rw [pairPM_last, pairPM_last]; exact hin 0
  | cast i => rw [pairPM_castSucc, pairPM_castSucc, Fin.succ_castSucc]; exact hin _

theorem shiftPointMap_castSucc {m : ℕ} (z : Fin (m+2+1) → VFType (M := M)) (i : Fin (m+1)) :
    (shiftPointMap S m).toFun z i.castSucc = z i.castSucc.succ := by
  show shiftPt z i.castSucc = _
  simp only [shiftPt, Fin.lastCases_castSucc]

theorem shiftPointMap_last {m : ℕ} (z : Fin (m+2+1) → VFType (M := M)) :
    (shiftPointMap S m).toFun z (Fin.last _) = z (Fin.last _) - z 0 := by
  show shiftPt z (Fin.last _) = _
  simp only [shiftPt, Fin.lastCases_last]

theorem pairPM_cons {m : ℕ} (y : VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    (pairPM S m).toFun (Fin.cons y t : Fin (m+2+1) → VFType (M := M)) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => t i.castSucc) y := by
  funext k
  cases k using Fin.lastCases with
  | last => rw [pairPM_last, Fin.snoc_last, Fin.cons_zero]
  | cast i => rw [pairPM_castSucc, Fin.snoc_castSucc, Fin.cons_succ]

theorem shiftPointMap_cons {m : ℕ} (y : VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    (shiftPointMap S m).toFun (Fin.cons y t : Fin (m+2+1) → VFType (M := M)) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => t i.castSucc) (t (Fin.last _) - y) := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [shiftPointMap_last, Fin.snoc_last, Fin.cons_zero, show (Fin.last (m+2)) = (Fin.last (m+1)).succ from rfl,
      Fin.cons_succ]
  | cast i => rw [shiftPointMap_castSucc, Fin.snoc_castSucc, Fin.cons_succ]

/-! ### The product -/

variable (S) in
/-- `K(y, x, d) = P(x, y) Q(x, d - y)`. -/
def mulK {m : ℕ} (P Q : S.Fn (m+1)) : S.Fn (m+2) :=
  P.pull (pairPM S m) * Q.pull (shiftPointMap S m)

variable (S) in
/-- **The pointwise product of `KCC`-valued functions**: `(x, d) ↦ 𝐪 ∫_y P(x, y) Q(x, d - y)`. -/
def mulRep {m : ℕ} (P Q : S.Fn (m+1)) : S.Fn (m+1) :=
  S.q • Fn.headIntegral (mulK S P Q)

theorem mulK_value {m : ℕ} (P Q : S.Fn (m+1)) (w : Fin (m+2+1) → VFType (M := M)) :
    (mulK S P Q).value w = krcExt ((pairPM S m).le w) (P.value ((pairPM S m).toFun w)) *
      krcExt ((shiftPointMap S m).le w) (Q.value ((shiftPointMap S m).toFun w)) :=
  (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _))

/-- **The product is commutative** (reflection `y ↦ d - y` of the integrated coordinate). -/
theorem mulRep_comm {m : ℕ} (P Q : S.Fn (m+1)) : mulRep S P Q = mulRep S Q P := by
  unfold mulRep
  congr 1
  refine headIntegral_eq_of_aff (mulK S P Q) (mulK S Q P) true (fun t => t (Fin.last _))
    (fun t => S.extendVF_contains t _) ?_
  intro t y h'
  have e1 : (shiftPointMap S m).toFun (Fin.cons y t : Fin (m+2+1) → VFType (M := M)) =
      (pairPM S m).toFun (Fin.cons (affScalar true (t (Fin.last _)) y) t : Fin (m+2+1) → VFType (M := M)) := by
    rw [shiftPointMap_cons, pairPM_cons, affScalar_true]
  have e2 : (pairPM S m).toFun (Fin.cons y t : Fin (m+2+1) → VFType (M := M)) =
      (shiftPointMap S m).toFun (Fin.cons (affScalar true (t (Fin.last _)) y) t : Fin (m+2+1) → VFType (M := M)) := by
    rw [shiftPointMap_cons, pairPM_cons, affScalar_true, sub_sub_cancel]
  refine (mulK_value P Q _).trans ?_
  refine Eq.trans ?_ (congrArg (krcExt h') (mulK_value Q P _)).symm
  refine (mul_comm _ _).trans (Eq.trans ?_ (map_mul _ _ _).symm)
  exact congrArg₂ (· * ·) ((krcExt_value_congr S Q e1 _ _).trans (krcExt_comp _ _ _).symm)
    ((krcExt_value_congr S P e2 _ _).trans (krcExt_comp _ _ _).symm)

/-- Invariance of the second factor in the last coordinate passes to the product. -/
theorem LastInv.mulRep_right {W : Set (VFType (M := M))} {m : ℕ} (P : S.Fn (m+1)) {Q : S.Fn (m+1)}
    (hQ : LastInv S W Q) : LastInv S W (mulRep S P Q) :=
  LastInv.smul (LastInv.headIntegral (LastInv.mul (LastInv.pull_ignoreLast _ pairPM_ignoreLast P)
    (LastInv.pull_shift _ shiftPointMap_shift hQ))) S.q

/-- Invariance of the first factor in the last coordinate passes to the product. -/
theorem LastInv.mulRep_left {W : Set (VFType (M := M))} {m : ℕ} {P : S.Fn (m+1)} (hP : LastInv S W P)
    (Q : S.Fn (m+1)) : LastInv S W (mulRep S P Q) := by
  rw [mulRep_comm]; exact LastInv.mulRep_right Q hP

theorem mulRep_add_left {m : ℕ} (P P' Q : S.Fn (m+1)) : mulRep S (P + P') Q = mulRep S P Q + mulRep S P' Q := by
  unfold mulRep mulK
  rw [Fn.pull_add, add_mul, Fn.headIntegral_add, smul_add]

theorem mulRep_add_right {m : ℕ} (P Q Q' : S.Fn (m+1)) : mulRep S P (Q + Q') = mulRep S P Q + mulRep S P Q' := by
  unfold mulRep mulK
  rw [Fn.pull_add, mul_add, Fn.headIntegral_add, smul_add]

theorem mulRep_sub_left {m : ℕ} (P P' Q : S.Fn (m+1)) : mulRep S (P - P') Q = mulRep S P Q - mulRep S P' Q := by
  have h := mulRep_add_left (S := S) (P - P') P' Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem mulRep_sub_right {m : ℕ} (P Q Q' : S.Fn (m+1)) : mulRep S P (Q - Q') = mulRep S P Q - mulRep S P Q' := by
  have h := mulRep_add_right (S := S) P (Q - Q') Q'
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- **The product respects the equivalence of representatives** in both factors. -/
theorem mulRep_congr {m : ℕ} {P P' Q Q' : S.Fn (m+1)} (hP : LastInv S OOset (P - P'))
    (hQ : LastInv S OOset (Q - Q')) : LastInv S OOset (mulRep S P Q - mulRep S P' Q') := by
  have e : mulRep S P Q - mulRep S P' Q' = mulRep S (P - P') Q + mulRep S P' (Q - Q') := by
    rw [mulRep_sub_left, mulRep_sub_right]; abel
  rw [e]
  exact (LastInv.mulRep_left hP Q).add (LastInv.mulRep_right P' hQ)

/-! ### Integrability and supports -/

theorem LastBound.mulK {m : ℕ} {P Q : S.Fn (m+1)} {γ₁ γ₂ : Values.Gamma (M := M)} (hP : LastBound γ₁ P)
    (hQ : LastBound γ₂ Q) : ∃ δ : Values.Gamma (M := M), LastBound δ (mulK S P Q) := by
  obtain ⟨δ, hδ⟩ := exists_gamma_lt S (min γ₁.val γ₂.val)
  refine ⟨δ, fun z hz => ?_⟩
  refine (mulK_value P Q z).trans ?_
  by_cases hP0 : P.value ((pairPM S m).toFun z) = 0
  · rw [hP0, map_zero, zero_mul]
  · have h1 : γ₁.val < vval (z 0) := by
      by_contra hc
      exact hP0 (hP _ (by rw [pairPM_last]; exact hc))
    have hQ0 : Q.value ((shiftPointMap S m).toFun z) = 0 := by
      apply hQ
      intro hlt
      apply hz
      rw [shiftPointMap_last] at hlt
      have h3 : min γ₁.val γ₂.val ≤ vval (z (Fin.last (m+2))) := by
        rw [show z (Fin.last (m+2)) = (z (Fin.last (m+2)) - z 0) + z 0 by ring]
        exact le_vval_add (le_trans (min_le_right _ _) (le_of_lt hlt)) (le_trans (min_le_left _ _) (le_of_lt h1))
      exact lt_of_lt_of_le hδ h3
    exact (congrArg (_ * ·) ((congrArg (krcExt _) hQ0).trans (map_zero _))).trans (mul_zero _)

/-- **The product of integrable representatives is an integrable representative.** -/
theorem mulRep_mem {m : ℕ} {P Q : S.Fn (m+1)} (hP : P ∈ intRepSubmodule S m) (hQ : Q ∈ intRepSubmodule S m) :
    mulRep S P Q ∈ intRepSubmodule S m := by
  obtain ⟨_, γ₁, hγ₁⟩ := hP
  obtain ⟨hQinv, γ₂, hγ₂⟩ := hQ
  obtain ⟨δ, hδ⟩ := LastBound.mulK (S := S) hγ₁ hγ₂
  exact ⟨LastInv.mulRep_right P hQinv, δ, (hδ.headIntegral).smul S.q⟩

theorem mulRep_value {m : ℕ} (P Q : S.Fn (m+1)) (z : Fin (m+1+1) → VFType (M := M)) :
    (mulRep S P Q).value z = S.toPoint z S.q * (Fn.headIntegral (mulK S P Q)).value z :=
  Fn.value_smul _ _ z

/-- Bounded support in `x` of the first factor passes to the product. -/
theorem XBound.mulRep_left {m : ℕ} {P : S.Fn (m+1)} {α : Values.Gamma (M := M)} (hP : XBound S α P)
    (Q : S.Fn (m+1)) : XBound S α (mulRep S P Q) := by
  intro z hz
  have h0 : (Fn.headIntegral (mulK S P Q)).value z = 0 := by
    refine Fn.headIntegral_vanish (fun t => ¬ ∀ i : Fin (m+1), α.val < vval (t i.castSucc)) _ ?_ z hz
    intro w hw
    have hP0 : P.value ((pairPM S m).toFun w) = 0 := hP _ (fun h => hw fun i => by
      have := h i
      rw [pairPM_castSucc] at this
      exact this)
    rw [mulK_value, hP0, map_zero, zero_mul]
  exact (mulRep_value P Q z).trans ((congrArg _ h0).trans (mul_zero _))

/-- Bounded support in `x` of the second factor passes to the product. -/
theorem XBound.mulRep_right {m : ℕ} (P : S.Fn (m+1)) {Q : S.Fn (m+1)} {α : Values.Gamma (M := M)}
    (hQ : XBound S α Q) : XBound S α (mulRep S P Q) := by
  rw [mulRep_comm]; exact XBound.mulRep_left hQ P

/-! ### Values at definable points -/

/-- The terms of `(y, d) ↦ (y, a, d)`. -/
def insTm {m : ℕ} (a : Fin (m+1) → VFType (M := M)) : Fin (m+2+1) → PTm M (0+1+1) :=
  Fin.cons (PTm.proj 0) (Fin.lastCases (PTm.proj (Fin.last _)) (fun i => PTm.const (a i)))

variable (S) in
/-- `(y, d) ↦ (y, a, d)`, `a` definable. -/
def insPM {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real) :
    S.VFPointMap (0+1) (m+2) :=
  ptmPointMap S (insTm a) (fun k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [insTm, Fin.cons_zero]; exact trivial
    · rw [insTm, Fin.cons_succ]
      cases j using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact trivial
      | cast i => rw [Fin.lastCases_castSucc]; exact ha i)

theorem insPM_zero {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin (0+1+1) → VFType (M := M)) : (insPM S a ha).toFun z 0 = z 0 := by
  show (insTm a 0).eval z = _
  rw [insTm, Fin.cons_zero]; rfl

theorem insPM_mid {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin (0+1+1) → VFType (M := M)) (i : Fin (m+1)) : (insPM S a ha).toFun z i.castSucc.succ = a i := by
  show (insTm a i.castSucc.succ).eval z = _
  rw [insTm, Fin.cons_succ, Fin.lastCases_castSucc]; rfl

theorem insPM_last {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin (0+1+1) → VFType (M := M)) : (insPM S a ha).toFun z (Fin.last _) = z (Fin.last _) := by
  show (insTm a (Fin.last (m+1)).succ).eval z = _
  rw [insTm, Fin.cons_succ, Fin.lastCases_last]; rfl

theorem insPM_cons {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (y : VFType (M := M)) (t : Fin (0+1) → VFType (M := M)) :
    (insPM S a ha).toFun (Fin.cons y t) = Fin.cons y ((prependPM S a ha).toFun t) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [insPM_zero, Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ]
    cases j using Fin.lastCases with
    | last =>
      rw [show (Fin.last (m+1)).succ = Fin.last (m+2) from rfl, insPM_last, prependPM_last]
      rfl
    | cast i => rw [insPM_mid, prependPM_castSucc]

/-- **At a definable point the product of the values is the product in `KCC`**: the slice of
`mulRep P Q` at `a` is `𝐪 (P(a, ·) * Q(a, ·))`, Section 3's product of `fn^b(Ω)`. -/
theorem valueAt_mulRep {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (P Q : S.Fn (m+1)) :
    valueAt S a ha (mulRep S P Q) = mulOmegaFn S (valueAt S a ha P) (valueAt S a ha Q) := by
  have hP : (P.pull (pairPM S m)).pull (insPM S a ha) = (P.pull (prependPM S a ha)).pull (S.projFirst 0) := by
    refine pull_pull_congr P _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [pairPM_last, prependPM_last, insPM_zero]
      rfl
    | cast i => rw [pairPM_castSucc, prependPM_castSucc, insPM_mid]
  have hQ : (Q.pull (shiftPointMap S m)).pull (insPM S a ha) = (Q.pull (prependPM S a ha)).pull (S.diffMap 0) := by
    refine pull_pull_congr Q _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [shiftPointMap_last, prependPM_last, insPM_zero, insPM_last]
      rfl
    | cast i => rw [shiftPointMap_castSucc, prependPM_castSucc, insPM_mid]
  unfold mulRep valueAt mulOmegaFn
  rw [Fn.pull_smul, headIntegral_pull (mulK S P Q) (prependPM S a ha) (insPM S a ha) (insPM_cons a ha)]
  congr 1
  unfold mulK
  rw [Fn.pull_mul, hP, hQ]
  rfl

/-- **The value of the product at a definable point is the product of the values in `KCC`.** -/
theorem valueKCC_mulRep {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    {P Q : S.Fn (m+1)} (hP : P ∈ intRepSubmodule S m) (hQ : Q ∈ intRepSubmodule S m) :
    valueKCC a ha (mulRep_mem hP hQ) = valueKCC a ha hP * valueKCC a ha hQ := by
  unfold valueKCC
  rw [kccMk_mul]
  congr 1
  exact Subtype.ext (valueAt_mulRep a ha P Q)

end FourierSection4
