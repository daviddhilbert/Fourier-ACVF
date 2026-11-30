import FourierSection4.LemmaBDefinable
import FourierSection4.LemmaB

/-!
# Lemma B without `Γ`-parameters, and Theorem 4.6 outside a definable set

* `lemmaB_definable`: **Lemma B with `l = 0`**. For `F` on `VF^{m+1} × VF`, `𝔐`-invariant in the last
  coordinate, and `A ⊆ VF^{m+1}` open and definable over `S`: a set `A' ⊆ A` definable over `S` with
  `dim_VF (A ∖ A') < m+1` and an `𝔬`-partition `p` of `A'`, definable over `S`, such that
  `𝔬(a, p(a)) ⊆ A'` and `f` is constant on `𝔬(a, p(a))` for every `a ∈ A'`. It is the case `l = 0` of
  `lemmaB_gamma_definable`, for the pull-back of `F` to `VF^0 × VF^{m+1} × VF` (`zeroPM`); a representative
  is then trivially invariant in the empty block.
* `fourier_inversion_ae_definable`: **Theorem 4.6** in the form of the paper: for `f, f̂ ∈ ifn^b` there is a
  set `A'` definable over `S` whose complement has `VF`-dimension `< m+1` such that `f̂̂(-a) = f(a)` in `KCC`
  over `S⟨a⟩` for every `a ∈ A'`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (rawVFSpace rawRVSpace vfValues rvValues vfDim)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {m : ℕ}

variable (S) in
/-- `(c, a, d) ↦ (a, d)` for the empty block `c ∈ VF^0`. -/
def zeroPM (m : ℕ) : S.VFPointMap (0+m+1) (m+1) :=
  selPointMap S (Fin.natAdd 0 : Fin (m+1+1) → Fin (0 + (m+1+1)))

theorem zeroPM_gpt (c : Fin 0 → VFType (M := M)) (y : Fin (m+1+1) → VFType (M := M)) :
    (zeroPM S m).toFun (gpt c y) = y := by
  funext j
  show (gpt c y) (Fin.natAdd 0 j) = y j
  exact Fin.append_right c y j

theorem lastInv_pull_zeroPM {W : Set (VFType (M := M))} {F : S.Fn (m+1)} (hF : LastInv S W F) :
    LastInv S W (F.pull (zeroPM S m)) := by
  refine LastInv.pull_shift (zeroPM S m) (fun x x' e hin hlast => ⟨fun i => ?_, ?_⟩) hF
  · show x' (Fin.natAdd 0 i.castSucc) = x (Fin.natAdd 0 i.castSucc)
    exact hin (Fin.natAdd 0 i)
  · show x' (Fin.natAdd 0 (Fin.last (m+1))) = x (Fin.natAdd 0 (Fin.last (m+1))) - e
    have hl : (Fin.natAdd 0 (Fin.last (m+1)) : Fin (0 + (m+1+1))) = Fin.last (0+m+1) := Fin.ext (by simp)
    rw [hl]; exact hlast

/-- The value of the pull-back at `(c, y, t)` is the value of `F` at `(y, t)`. -/
theorem value_pull_zeroPM (F : S.Fn (m+1)) (c : Fin 0 → VFType (M := M)) (y : Fin (m+1) → VFType (M := M))
    (t : VFType (M := M)) {T : Setting M} (g : (S.extendVF (Fin.snoc y t)).Le T) :
    ∃ g' : (S.extendVF (Fin.snoc (gx c y) t : Fin (0+m+1+1) → VFType (M := M))).Le T,
      krcExt g' ((F.pull (zeroPM S m)).value (Fin.snoc (gx c y) t)) = krcExt g (F.value (Fin.snoc y t)) := by
  have hpt : (zeroPM S m).toFun (Fin.snoc (gx c y) t) = Fin.snoc y t := by
    rw [snoc_append_eq, zeroPM_gpt]
  have hmem : ∀ j, ((gpt c (Fin.snoc y t) : Fin (0+m+1+1) → VFType (M := M)) j).val ∈ T.base.real := by
    intro j
    refine Fin.addCases (m := 0) (n := m+1+1) (fun i => i.elim0) (fun i => ?_) j
    show ((Fin.append c (Fin.snoc y t) : Fin (0 + (m+1+1)) → VFType (M := M)) (Fin.natAdd 0 i)).val ∈ _
    rw [Fin.append_right]
    exact g.real (S.extendVF_contains (Fin.snoc y t) i)
  rw [← snoc_append_eq] at hmem
  have g' : (S.extendVF (Fin.snoc (gx c y) t : Fin (0+m+1+1) → VFType (M := M))).Le T :=
    le_extendVF_of_le (FourierSection3.Le.trans' (S.le_extendVF (Fin.snoc y t)) g) _ hmem
  exact ⟨g', (congrArg (krcExt g') (Fn.value_pull (zeroPM S m) F _)).trans
    ((krcExt_comp _ _ _).trans (krcExt_value_eq_of_eq F hpt _ _))⟩

set_option maxHeartbeats 800000 in
/-- Constancy of the pull-back to `VF^0 × VF^{m+1} × VF` is constancy of `F`. -/
theorem pairConst_of_pull_zero (F : S.Fn (m+1)) (X : Set (Fin (m+1) → VFType (M := M)))
    (c : Fin 0 → VFType (M := M))
    (h : PairConst S (F.pull (zeroPM S m)) {x | ∃ a' ∈ X, x = gx c a'}) : PairConst S F X := by
  intro x hx x' hx' d e he T h₁ h₂ h₃ h₄
  obtain ⟨g₁, e₁⟩ := value_pull_zeroPM F c x d h₁
  obtain ⟨g₂, e₂⟩ := value_pull_zeroPM F c x' d h₂
  obtain ⟨g₃, e₃⟩ := value_pull_zeroPM F c x (d - e) h₃
  obtain ⟨g₄, e₄⟩ := value_pull_zeroPM F c x' (d - e) h₄
  have key := h (gx c x) ⟨x, hx, rfl⟩ (gx c x') ⟨x', hx', rfl⟩ d e he T g₁ g₂ g₃ g₄
  exact (congrArg₂ (· - ·) e₁ e₂).symm.trans (key.trans (congrArg₂ (· - ·) e₃ e₄))

/-- **Lemma B** (`l = 0`). Let `F` on `VF^{m+1} × VF` be `𝔐`-invariant in the last coordinate, and let
`A ⊆ VF^{m+1}` be open and definable over `S`. There are `A' ⊆ A` definable over `S` with
`dim_VF (A ∖ A') < m+1` and an `𝔬`-partition `p` of `A'` with graph definable over `S` such that
`𝔬(a, p(a)) ⊆ A'` and `f` is constant on `𝔬(a, p(a))`, for every `a ∈ A'`. -/
theorem lemmaB_definable (F : S.Fn (m+1)) (hF : LastInv S MMset F)
    (A : Set (Fin (m+1) → M)) (hA : DefinableOverBase S.base (fun _ => .vf) A) (hopen : IsOpenVF A) :
    Nonempty (LocConstData S m A (fun a ρ => PairConst S F (Disc a ρ (vfUniv m)))) := by
  obtain ⟨Q, hQ⟩ := Quotient.exists_rep (F.pull (zeroPM S m))
  have hinv : RvInv S (l := 0) (m := m) Q := by
    intro c c' a d _
    have hcc : c = c' := Subsingleton.elim _ _
    subst hcc
    exact CodesEq.refl _ _
  obtain ⟨D⟩ := lemmaB_gamma_definable (l := 0) (F.pull (zeroPM S m)) (lastInv_pull_zeroPM hF) Q hQ hinv A hA hopen
  exact ⟨D.imp (fun a ρ h => pairConst_of_pull_zero F _ Fin.elim0 (h Fin.elim0))⟩

/-- **Local constancy outside a set of smaller dimension**: at every `a ∈ A'`, `f` is locally constant. -/
theorem LocConstData.locConstAt {F : S.Fn (m+1)} {A : Set (Fin (m+1) → M)}
    (D : LocConstData S m A (fun a ρ => PairConst S F (Disc a ρ (vfUniv m)))) (a : Fin (m+1) → VFType (M := M))
    (ha : vfValues a ∈ D.A') : LocConstAt S a F :=
  ⟨D.p a, D.const a ha⟩

theorem isOpenVF_vfUniv (m : ℕ) : IsOpenVF (M := M) (vfUniv m) :=
  fun _ _ => ⟨1, fun x _ => vfValues_mem_vfUniv x⟩

/-- **Theorem 4.6 (Fourier inversion)**, as stated: let `F` be an integrable representative vanishing
outside `𝔬(0, α)` such that `F̂` represents `0` outside `𝔬(0, δ)`, `δ ∈ Γ(S)` (`f, f̂ ∈ ifn^b`). There are a
set `A' ⊆ VF^{m+1}` definable over `S` with `dim_VF (VF^{m+1} ∖ A') < m+1` (and an `𝔬`-partition `p` of
`A'` with `f` constant on `𝔬(a, p(a))`) such that `f̂̂(-a) = f(a)` in `KCC` over `S⟨a⟩` for every `a ∈ A'`,
with `f̂` represented by `fourierCut δ F`. -/
theorem fourier_inversion_ae_definable {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma)
    (hhat : HatBounded δ hδ F) :
    ∃ D : LocConstData S m (vfUniv m) (fun a ρ => PairConst S F (Disc a ρ (vfUniv m))),
      ∀ a : Fin (m+1) → VFType (M := M), vfValues a ∈ D.A' →
        fourierAt (S := S.extendVF a) (fun i => -a i) (neg_mem_base' (S.extendVF_contains a))
            (baseChangeFn_mem (S.le_extendVF a) (fourierCut_mem hF hFX δ hδ))
            (xBound_baseChangeFn (S.le_extendVF a) (xBound_innerRep δ hδ (fourierRep S F))) =
          valueKCC (S := S.extendVF a) a (S.extendVF_contains a) (baseChangeFn_mem (S.le_extendVF a) hF) := by
  obtain ⟨D⟩ := lemmaB_definable F hF.1 (vfUniv m) (vfUniv_definable m) (isOpenVF_vfUniv m)
  refine ⟨D, fun a ha => ?_⟩
  have hST : S.Le (S.extendVF a) := S.le_extendVF a
  have hHF : LastInv (S.extendVF a) OOset
      (fourierRep (S.extendVF a) (baseChangeFn hST F) - baseChangeFn hST (fourierCut S δ hδ F)) := by
    rw [fourierRep_baseChangeFn, ← baseChangeFn_sub']
    exact lastInv_baseChangeFn hST (fourierRep_sub_fourierCut hhat)
  exact fourier_inversion_locconst a (S.extendVF_contains a) (baseChangeFn_mem hST hF) (xBound_baseChangeFn hST hFX)
    δ (hST.gamma hδ) (hatBounded_baseChangeFn hST hhat) _ _ hHF ((D.locConstAt a ha).baseChange _)

end FourierSection4
