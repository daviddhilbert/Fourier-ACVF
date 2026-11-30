import FourierSection4.ConstOn
import FourierSection3.DefinableRadius

/-!
# Locally constant functions (Definition 4.5) and Theorem 4.6 at every point of local constancy

Built on Section 3's definable-family API (`FourierSection3.PairConstancy`,
`FourierSection3.DefinableRadius`).

* `LocConstAt S a F`: `f` is locally constant at `a`: `f(x) = f(x')` in `KCC_{x,x'}` for `x, x'` in
  some open polydisc around `a` (any radius; Section 3's `PairConst` on `Disc a γ`).
* `constOn_of_pairConst`: pairwise constancy gives constancy w.r.t. the centre (`ConstOn`), hence
  `ConstAt` for radii in `Γ(S)`.
* `LocConstAt.exists_base`: a radius in `Γ(S)` exists (Section 3's `exists_base_radius`).
* `fourier_inversion_locconst`: **Theorem 4.6 at every point of local constancy**.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

/-- All `VF`-points. -/
abbrev vfUniv (m : ℕ) : Set (Fin (m+1) → M) := sortedUniverse (fun _ => SortTag.vf)

theorem vfUniv_definable (m : ℕ) : DefinableOverBase S.base (fun _ => .vf) (vfUniv (M := M) m) :=
  real_definableOverBase S.base _ _ (sortedUniverse_definable S.base.real _)

theorem vfValues_mem_vfUniv {m : ℕ} (x : Fin (m+1) → VFType (M := M)) : vfValues x ∈ vfUniv m :=
  fun j => (x j).property

variable (S) in
/-- **`f` is locally constant at `a`** (Definition 4.5): constant on some open polydisc around `a`. -/
def LocConstAt {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (F : S.Fn (m+1)) : Prop :=
  ∃ γ : Values.Gamma (M := M), PairConst S F (Disc a γ (vfUniv m))

theorem diff_pull_value {m k : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (F : S.Fn (m+1)) (θ : S.VFPointMap k (m+1)) (w : Fin (k+1) → VFType (M := M)) :
    ((F - F.pull (constHeadPM S a ha)).pull θ).value w =
      krcExt (θ.le w) (F.value (θ.toFun w)) -
        krcExt (FourierSection3.Le.trans' ((constHeadPM S a ha).le _) (θ.le w))
          (F.value ((constHeadPM S a ha).toFun (θ.toFun w))) :=
  (Fn.value_pull _ _ _).trans ((congrArg _ ((value_sub' S _ _ _).trans
    (congrArg (_ - ·) (Fn.value_pull _ _ _)))).trans ((map_sub _ _ _).trans (congrArg (_ - ·) (krcExt_comp _ _ _))))

/-- **Pairwise constancy on a polydisc around `a` gives constancy with respect to the centre.** -/
theorem constOn_of_pairConst {m : ℕ} {a : Fin (m+1) → VFType (M := M)} (ha : ∀ i, (a i).val ∈ S.base.real)
    {γ : Values.Gamma (M := M)} {F : S.Fn (m+1)} (h : PairConst S F (Disc a γ (vfUniv m))) :
    ConstOn S a ha γ F := by
  intro w hw he
  let y : Fin (m+1) → VFType (M := M) := fun i => w i.castSucc.castSucc
  let d := w (Fin.last (m+1)).castSucc
  let e := w (Fin.last _)
  have hy : y ∈ Disc a γ (vfUniv m) := ⟨hw, vfValues_mem_vfUniv _⟩
  have hac : a ∈ Disc a γ (vfUniv m) := ⟨fun i => by
    rw [sub_self, vval_zero, ← Values.infinity_eq_zero]
    exact lt_of_le_of_ne (Values.le_infinity _) γ.property, vfValues_mem_vfUniv _⟩
  have hwT : ∀ k, (w k).val ∈ (S.extendVF w).base.real := S.extendVF_contains w
  have haT : ∀ i, (a i).val ∈ (S.extendVF w).base.real := fun i => (S.le_extendVF w).real (ha i)
  have hdT : d.val ∈ (S.extendVF w).base.real := hwT _
  have hdeT : (d - e).val ∈ (S.extendVF w).base.real := sub_mem_base _ (hwT _) (hwT _)
  have h₁ : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y d)).Le (S.extendVF w) :=
    S.le_extendVF_of_mem _ _ (snoc_mem' _ _ (fun i => hwT _) hdT)
  have h₂ : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) a d)).Le (S.extendVF w) :=
    S.le_extendVF_of_mem _ _ (snoc_mem' _ _ haT hdT)
  have h₃ : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) y (d - e))).Le (S.extendVF w) :=
    S.le_extendVF_of_mem _ _ (snoc_mem' _ _ (fun i => hwT _) hdeT)
  have h₄ : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) a (d - e))).Le (S.extendVF w) :=
    S.le_extendVF_of_mem _ _ (snoc_mem' _ _ haT hdeT)
  have key := h y hy a hac d e he (S.extendVF w) h₁ h₂ h₃ h₄
  have hdrop : (dropEPM S m).toFun w = @Fin.snoc (m+1) (fun _ => VFType (M := M)) y d := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [dropEPM_apply, Fin.snoc_last]
    | cast i => rw [dropEPM_apply, Fin.snoc_castSucc]
  have hcd : (constHeadPM S a ha).toFun ((dropEPM S m).toFun w) = @Fin.snoc (m+1) (fun _ => VFType (M := M)) a d := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [constHeadPM_last, dropEPM_apply, Fin.snoc_last]
    | cast i => rw [constHeadPM_castSucc, Fin.snoc_castSucc]
  have hsh : (shiftEPM S m).toFun w = @Fin.snoc (m+1) (fun _ => VFType (M := M)) y (d - e) := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [shiftEPM_last, Fin.snoc_last]
    | cast i => rw [shiftEPM_castSucc, Fin.snoc_castSucc]
  have hcs : (constHeadPM S a ha).toFun ((shiftEPM S m).toFun w) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) a (d - e) := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [constHeadPM_last, shiftEPM_last, Fin.snoc_last]
    | cast i => rw [constHeadPM_castSucc, Fin.snoc_castSucc]
  rw [diff_pull_value, diff_pull_value]
  refine Eq.trans ?_ (key.trans ?_)
  · exact congrArg₂ (· - ·) (krcExt_value_congr S F hdrop _ _) (krcExt_value_congr S F hcd _ _)
  · exact congrArg₂ (· - ·) (krcExt_value_congr S F hsh.symm _ _) (krcExt_value_congr S F hcs.symm _ _)

/-- **A definable radius**: local constancy at `a ∈ VF(S)` holds with a radius in `Γ(S)`. -/
theorem LocConstAt.exists_base {m : ℕ} {a : Fin (m+1) → VFType (M := M)} (ha : ∀ i, (a i).val ∈ S.base.real)
    {F : S.Fn (m+1)} (h : LocConstAt S a F) :
    ∃ (ρ : Values.Gamma (M := M)) (hρ : ρ ∈ S.base.gamma), ConstAt S a ha ρ hρ F := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨ρ, hρ, _, hc⟩ := FourierSection3.exists_base_radius S F (vfUniv m) (vfUniv_definable m) a ha γ hγ
  exact ⟨ρ, hρ, constAt_of_constOn hρ (constOn_of_pairConst ha hc)⟩

/-- **Theorem 4.6 at every point of local constancy**: if `F̂` represents `0` outside `𝔬(0, δ)`, `H`
is an integrable representative of `f̂` vanishing outside a polydisc, and `f` is locally constant at
`a ∈ VF(S)`, then `f̂̂(-a) = f(a)` in `KCC`. -/
theorem fourier_inversion_locconst {m : ℕ} (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ S.base.real) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma)
    (hhat : HatBounded δ hδ F) {H : S.Fn (m+1)} (hH : H ∈ intRepSubmodule S m) {β : Values.Gamma (M := M)}
    (hHX : XBound S β H) (hHF : LastInv S OOset (fourierRep S F - H)) (hc : LocConstAt S a F) :
    fourierAt (fun i => -a i) (neg_mem_base' ha) hH hHX = valueKCC a ha hF := by
  obtain ⟨ρ, hρ, hcρ⟩ := hc.exists_base ha
  obtain ⟨δ₁, hδ₁, hδ₁ρ⟩ := S.exists_gamma_lt (S.gamma_inv_mem hρ)
  have hδ' : min δ δ₁ ∈ S.base.gamma := min_gamma_mem hδ hδ₁
  have hhat' : HatBounded (min δ δ₁) hδ' F := outerRep_mono hδ' hδ (min_le_left _ _) hhat
  have hρδ : ρ < (min δ δ₁)⁻¹ :=
    lt_of_lt_of_le (lt_inv_of_lt_inv hδ₁ρ) (inv_le_inv_iff.mpr (min_le_right _ _))
  exact fourier_inversion' a ha hF hFX (min δ δ₁) hδ' hhat' hH hHX hHF ρ hρ hρδ hcρ

end FourierSection4
