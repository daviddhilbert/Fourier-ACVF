import FourierSection4.HeadShift

/-!
# The Fourier transform (Definition 4.1, Lemma 4.2, Remark 4.3)

A function `f ∈ fn(VF^{m+1}, KCC)` is represented by `F` on `VF^{m+1} × VF`, the last coordinate
being the variable `d` of `fn(Ω)`. Multiplication by `exp_b(x) = e_{x · b}` is the translation
`d ↦ d - x · b` of the last coordinate, so `f(x) exp_b(x)` is represented by
`(x, d) ↦ F(x, d - x · b)` and

* the Fourier transform `f̂` is represented by `F̂(b, d) = ∫_x F(x, d - x · b)` (`fourierRep`): the
  head integral, over the block `x`, of the pull-back of `F` along `(x, b, d) ↦ (x, d - x · b)`;
* at a point `b` definable over the setting, `x ↦ f(x) exp_b(x)` is represented by
  `twistRep b F = F(x, d - x · b)`, and `f̂(b) = ∫ f exp_b` is its integral (`fourierAt`).

**Lemma 4.2**: if `F` is an integrable representative vanishing for `x ∉ 𝔬(0, α)` (`XBound`), then
`twistRep b F` is an integrable representative for every definable `b` (`twistRep_mem`); and
`F̂(b, ·)` vanishes for `v(d) ≤ min(γ, α + δ)` when `v(bᵢ) > δ` (`fourierRep_vanish`).

**Remark 4.3**: the bound depends on `b`, so `F̂` is in general not integrable; its restriction to a
polydisc `𝔬(0, δ)` is (`fourierCut_mem`). Hence if `f̂` has bounded support (`F̂` represents `0`
outside `𝔬(0, δ)`), `f̂` is integrable, represented by `fourierCut δ F`. The transform respects the
equivalence of representatives (`LastInv.fourierRep`, `LastInv.twistRep`) and is `KRC`-linear.

In `Γ` (multiplicative notation) `α + δ` is `α * δ` and `-δ` is `δ⁻¹`.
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

/-! ### Coordinates of the kernel `(x, b, d)` -/

/-- The index of `xᵢ` in `(x, b, d)`. -/
def idxX (m : ℕ) (i : Fin (m+1)) : Fin ((m+1)+(m+1)+1) := ⟨i.val, by omega⟩

/-- The index of `bᵢ` in `(x, b, d)`. -/
def idxB (m : ℕ) (i : Fin (m+1)) : Fin ((m+1)+(m+1)+1) := ⟨(m+1) + i.val, by omega⟩

theorem idxX_eq (m : ℕ) (i : Fin (m+1)) : idxX m i = Fin.castSucc ⟨i.val, by omega⟩ := Fin.ext rfl

theorem idxB_eq (m : ℕ) (i : Fin (m+1)) : idxB m i = Fin.castSucc ⟨(m+1) + i.val, by omega⟩ := Fin.ext rfl

theorem appendPt_idxX {m : ℕ} (x : Fin (m+1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M))
    (i : Fin (m+1)) : appendPt (appendArity (m+1) m) x t (idxX m i) = x i := by
  simp only [appendPt, idxX, dif_pos i.isLt]

theorem appendPt_idxB {m : ℕ} (x : Fin (m+1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M))
    (i : Fin (m+1)) : appendPt (appendArity (m+1) m) x t (idxB m i) = t i.castSucc := by
  have h : ¬ ((m+1) + i.val < m+1) := by omega
  simp only [appendPt, idxB, dif_neg h]
  congr 1
  ext
  simp

theorem appendPt_last {m : ℕ} (x : Fin (m+1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    appendPt (appendArity (m+1) m) x t (Fin.last ((m+1)+(m+1))) = t (Fin.last (m+1)) := by
  have h : ¬ ((m+1)+(m+1) < m+1) := by omega
  simp only [appendPt, Fin.val_last, dif_neg h]
  congr 1
  ext
  simp

/-! ### The kernel `(x, b, d) ↦ (x, d - x · b)` -/

/-- The terms of `(x, b, d) ↦ (x, d - x · b)`. -/
def twistBigTm (m : ℕ) : Fin (m+1+1) → PTm M ((m+1)+(m+1)+1) :=
  Fin.lastCases
    (PTm.sub (PTm.proj (Fin.last _)) (PTm.dot (m+1) (fun i => PTm.proj (idxX m i)) (fun i => PTm.proj (idxB m i))))
    (fun i => PTm.proj (idxX m i))

theorem twistBigTm_base (Sx : Set M) (h0 : (0 : VFType (M := M)).val ∈ Sx) (m : ℕ) :
    ∀ i, (twistBigTm (M := M) m i).Base Sx := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [twistBigTm, Fin.lastCases_last]
    exact ⟨trivial, PTm.base_dot h0 _ _ _ (fun _ => trivial) (fun _ => trivial)⟩
  | cast i => rw [twistBigTm, Fin.lastCases_castSucc]; exact trivial

variable (S : Setting M)

/-- **`(x, b, d) ↦ (x, d - x · b)`.** -/
def twistBig (m : ℕ) : S.VFPointMap ((m+1)+(m+1)) (m+1) :=
  ptmPointMap S (twistBigTm m) (twistBigTm_base _ (zero_mem_base S) m)

variable {S}

theorem twistBig_castSucc {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (twistBig S m).toFun z i.castSucc = z (idxX m i) := by
  show (twistBigTm m i.castSucc).eval z = _
  rw [twistBigTm, Fin.lastCases_castSucc]; rfl

theorem twistBig_last {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (twistBig S m).toFun z (Fin.last (m+1)) =
      z (Fin.last _) - ∑ i, z (idxX m i) * z (idxB m i) := by
  show (twistBigTm m (Fin.last (m+1))).eval z = _
  rw [twistBigTm, Fin.lastCases_last]
  show z (Fin.last _) - (PTm.dot (m+1) _ _).eval z = _
  rw [PTm.eval_dot]; rfl

variable (S)

/-- The kernel `K(x, b, d) = F(x, d - x · b)`. -/
def fourierKernel {m : ℕ} (F : S.Fn (m+1)) : S.Fn ((m+1)+(m+1)) := F.pull (twistBig S m)

/-- **The Fourier transform on representatives**: `F̂(b, d) = ∫_x F(x, d - x · b)`. -/
def fourierRep {m : ℕ} (F : S.Fn (m+1)) : S.Fn (m+1) :=
  Fn.headIntegralIter (m+1) (fourierKernel S F)

variable {S}

/-! ### Invariance and linearity -/

theorem twistBig_shift {m : ℕ} (x x' : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin ((m+1)+(m+1)), x' i.castSucc = x i.castSucc)
    (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    (∀ i : Fin (m+1), (twistBig S m).toFun x' i.castSucc = (twistBig S m).toFun x i.castSucc) ∧
      (twistBig S m).toFun x' (Fin.last (m+1)) = (twistBig S m).toFun x (Fin.last (m+1)) - e := by
  have hX : ∀ i, x' (idxX m i) = x (idxX m i) := fun i => by rw [idxX_eq]; exact hin _
  have hB : ∀ i, x' (idxB m i) = x (idxB m i) := fun i => by rw [idxB_eq]; exact hin _
  refine ⟨fun i => ?_, ?_⟩
  · rw [twistBig_castSucc, twistBig_castSucc, hX]
  · rw [twistBig_last, twistBig_last, hlast]
    simp only [hX, hB]
    ring

/-- **The transform preserves invariance in the last coordinate** (so it respects the equivalence
of representatives, `W = 𝒪`, and `F̂` is `𝔐`-invariant, `W = 𝔐`). -/
theorem LastInv.fourierRep {W : Set (VFType (M := M))} {m : ℕ} {F : S.Fn (m+1)} (hF : LastInv S W F) :
    LastInv S W (fourierRep S F) :=
  LastInv.headIntegralIter (m+1) (LastInv.pull_shift _ twistBig_shift hF)

theorem fourierRep_add {m : ℕ} (F G : S.Fn (m+1)) : fourierRep S (F + G) = fourierRep S F + fourierRep S G := by
  unfold fourierRep fourierKernel
  rw [Fn.pull_add, Fn.headIntegralIter_add]

theorem fourierRep_smul {m : ℕ} (c : S.KRC) (F : S.Fn (m+1)) : fourierRep S (c • F) = c • fourierRep S F := by
  unfold fourierRep fourierKernel
  rw [Fn.pull_smul, Fn.headIntegralIter_smul]

theorem fourierRep_sub {m : ℕ} (F G : S.Fn (m+1)) : fourierRep S (F - G) = fourierRep S F - fourierRep S G := by
  have h := fourierRep_add (S := S) (F - G) G
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-! ### Bounded support in the first block -/

variable (S) in
/-- **`F` vanishes for `x ∉ 𝔬(0, α)`** (all coordinates of the first block). -/
def XBound {m : ℕ} (α : Values.Gamma (M := M)) (F : S.Fn (m+1)) : Prop :=
  ∀ z : Fin (m+1+1) → VFType (M := M), ¬ (∀ i : Fin (m+1), α.val < vval (z i.castSucc)) → F.value z = 0

theorem XBound.add {m : ℕ} {α : Values.Gamma (M := M)} {F G : S.Fn (m+1)} (hF : XBound S α F)
    (hG : XBound S α G) : XBound S α (F + G) := fun z hz => by
  have e : (F + G).value z = F.value z + G.value z := Fn.value_add F G z
  rw [e, hF z hz, hG z hz, add_zero]

theorem XBound.smul {m : ℕ} {α : Values.Gamma (M := M)} {F : S.Fn (m+1)} (hF : XBound S α F) (c : S.KRC) :
    XBound S α (c • F) := fun z hz => by
  have e : (c • F).value z = S.toPoint z c * F.value z := Fn.value_smul c F z
  rw [e, hF z hz, mul_zero]

theorem XBound.mono {m : ℕ} {α β : Values.Gamma (M := M)} (hαβ : β ≤ α) {F : S.Fn (m+1)} (hF : XBound S α F) :
    XBound S β F := fun z hz => hF z fun h => hz fun i => lt_of_le_of_lt (show β.val ≤ α.val from hαβ) (h i)

theorem xBound_innerRep {m : ℕ} (α : Values.Gamma (M := M)) (hα : α ∈ S.base.gamma) (F : S.Fn (m+1)) :
    XBound S α (innerRep S α hα F) := fun z hz => by
  rw [innerRep_value]
  have hn : ¬ InPoly α ((selInit S m).toFun z) := fun h => hz fun i => by
    have := h i; rwa [sub_zero] at this
  have e : (if InPoly α ((selInit S m).toFun z) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg hn
  rw [e, zero_mul]

/-- `v(x y) > α δ` when `v(x) > α` and `v(y) > δ`. -/
theorem lt_vval_mul {α δ : Values.Gamma (M := M)} {x y : VFType (M := M)} (hx : α.val < vval x)
    (hy : δ.val < vval y) : (α * δ).val < vval (x * y) := by
  rw [vval_mul, Values.gamma_val_mul]
  have h1 : α.val * δ.val < vval x * δ.val :=
    mul_lt_mul_of_ne_zero hx (SpecialTransformations.Section9.finiteValue_ne_zero δ)
  have h2 : vval x * δ.val ≤ vval x * vval y := by
    rw [mul_comm (vval x), mul_comm (vval x)]; exact mul_le_mul_left (le_of_lt hy) _
  exact lt_of_lt_of_le h1 h2

theorem gamma_val_ne_zero (γ : Values.Gamma (M := M)) : γ.val ≠ 0 :=
  SpecialTransformations.Section9.finiteValue_ne_zero γ

/-- **Lemma 4.2, uniform form.** If `F` vanishes for `x ∉ 𝔬(0, α)` and for `v(d) ≤ γ`, then
`F̂(b, d) = 0` whenever `v(bᵢ) > δ` for all `i` and `v(d) ≤ min(γ, α + δ)`. -/
theorem fourierRep_vanish {m : ℕ} {F : S.Fn (m+1)} {α γ : Values.Gamma (M := M)} (hFX : XBound S α F)
    (hFγ : LastBound γ F) (δ : Values.Gamma (M := M)) (t : Fin (m+1+1) → VFType (M := M))
    (hb : ∀ i : Fin (m+1), δ.val < vval (t i.castSucc)) (hd : ¬ (min γ (α * δ)).val < vval (t (Fin.last (m+1)))) :
    (fourierRep S F).value t = 0 := by
  let P : (Fin (m+1+1) → VFType (M := M)) → Prop := fun t =>
    (∀ i : Fin (m+1), δ.val < vval (t i.castSucc)) ∧ ¬ (min γ (α * δ)).val < vval (t (Fin.last (m+1)))
  refine Fn.headIntegralIter_vanish (q := m+1) P (m+1) (fourierKernel S F) ?_ t ⟨hb, hd⟩
  intro z hz
  obtain ⟨hzb, hzd⟩ := hz
  have hB : ∀ i, δ.val < vval (z (idxB m i)) := fun i => by
    have := hzb i
    rw [Fn.tailN_apply] at this
    have e : idxB m i = ⟨m + 1 + (i.castSucc : Fin (m+1+1)).val, by simp⟩ := Fin.ext (by simp [idxB])
    rw [e]; exact this
  have hD : ¬ (min γ (α * δ)).val < vval (z (Fin.last _)) := by
    rw [Fn.tailN_apply] at hzd
    have e : (Fin.last ((m+1)+(m+1))) = ⟨m + 1 + (Fin.last (m+1)).val, by simp⟩ := Fin.ext (by simp)
    rw [e]; exact hzd
  show (F.pull (twistBig S m)).value z = 0
  rw [Fn.value_pull]
  suffices h : F.value ((twistBig S m).toFun z) = 0 by rw [h, map_zero]
  by_cases hx : ∀ i : Fin (m+1), α.val < vval ((twistBig S m).toFun z i.castSucc)
  · apply hFγ
    intro hγ
    apply hD
    have hX : ∀ i, α.val < vval (z (idxX m i)) := fun i => by
      have := hx i; rwa [twistBig_castSucc] at this
    have hl := twistBig_last (S := S) z
    have e : z (Fin.last _) = (twistBig S m).toFun z (Fin.last (m+1)) + ∑ i, z (idxX m i) * z (idxB m i) := by
      rw [hl]; ring
    rw [e]
    refine lt_vval_add (lt_of_le_of_lt (show (min γ (α * δ)).val ≤ γ.val from min_le_left _ _) hγ) ?_
    refine lt_vval_sum (gamma_val_ne_zero _) _ (fun i => ?_)
    exact lt_of_le_of_lt (show (min γ (α * δ)).val ≤ (α * δ).val from min_le_right _ _) (lt_vval_mul (hX i) (hB i))
  · exact hFX _ hx

/-! ### Restriction to a polydisc (Remark 4.3) -/

variable (S) in
/-- **`𝟙_{𝔬(0,δ)}(b) F̂(b, d)`**: the transform restricted to a polydisc. -/
def fourierCut {m : ℕ} (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (F : S.Fn (m+1)) : S.Fn (m+1) :=
  innerRep S δ hδ (fourierRep S F)

/-- **Remark 4.3**: the restriction of `F̂` to a polydisc is an integrable representative. -/
theorem fourierCut_mem {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) {α : Values.Gamma (M := M)}
    (hFX : XBound S α F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) :
    fourierCut S δ hδ F ∈ intRepSubmodule S m := by
  obtain ⟨hinv, γ, hγ⟩ := hF
  refine ⟨LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) (LastInv.fourierRep hinv),
    min γ (α * δ), fun t ht => ?_⟩
  unfold fourierCut
  rw [innerRep_value]
  by_cases hb : InPoly δ ((selInit S m).toFun t)
  · have hb' : ∀ i : Fin (m+1), δ.val < vval (t i.castSucc) := fun i => by
      have := hb i; rwa [sub_zero] at this
    rw [fourierRep_vanish hFX hγ δ t hb' ht, mul_zero]
  · have e : (if InPoly δ ((selInit S m).toFun t) then (1 : (S.extendVF t).KRC) else 0) = 0 := if_neg hb
    rw [e, zero_mul]

/-- **`f̂` has bounded support**: `F̂` represents `0` outside `𝔬(0, δ)`. -/
def HatBounded {m : ℕ} (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (F : S.Fn (m+1)) : Prop :=
  LastInv S OOset (outerRep S δ hδ (fourierRep S F))

/-- Under `HatBounded`, `fourierCut δ F` and `F̂` represent the same function. -/
theorem fourierRep_sub_fourierCut {m : ℕ} {δ : Values.Gamma (M := M)} {hδ : δ ∈ S.base.gamma}
    {F : S.Fn (m+1)} (h : HatBounded δ hδ F) : LastInv S OOset (fourierRep S F - fourierCut S δ hδ F) := by
  have e : fourierRep S F - fourierCut S δ hδ F = outerRep S δ hδ (fourierRep S F) := by
    have := outerRep_add_innerRep δ hδ (fourierRep S F)
    unfold fourierCut
    exact (eq_sub_of_add_eq this).symm
  rw [e]; exact h

end FourierSection4
