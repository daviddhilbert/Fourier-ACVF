import FourierSection4.Global

/-!
# Corollary 4.11: the Fourier transform on Schwartz–Bruhat functions

With Definition 4.7 in its uniform-radius form (`SchwartzRep`):

* `UnifConst.congr`: uniform constancy depends only on the class of a representative;
* `schwartzRep_fourierCut`: for `F ∈ 𝒮_n` (radius of support `α`, radius of constancy `β`) and
  `δ ∈ Γ(S)` with `δ < -β`, the transform `f̂` is represented by `fourierCut δ F`, which is again in
  `𝒮_n` (support radius `δ`, constancy radius `-α`);
* `constAt_of_unifConst`: a uniform radius of constancy is a radius of constancy at every point;
* `fourier_inversion_schwartz`: Fourier inversion at every definable point for `f ∈ 𝒮_n`.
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

/-! ### Uniform constancy depends only on the class -/

theorem addPM_shift {m : ℕ} (x x' : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin ((m+1)+(m+1)), x' i.castSucc = x i.castSucc) (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    (∀ i : Fin (m+1), (addPM S m).toFun x' i.castSucc = (addPM S m).toFun x i.castSucc) ∧
      (addPM S m).toFun x' (Fin.last (m+1)) = (addPM S m).toFun x (Fin.last (m+1)) - e :=
  ⟨fun i => by rw [addPM_castSucc, addPM_castSucc, idxX_eq, idxB_eq, hin, hin],
    by rw [addPM_last, addPM_last, hlast]⟩

theorem projXDPM_shift {m : ℕ} (x x' : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin ((m+1)+(m+1)), x' i.castSucc = x i.castSucc) (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    (∀ i : Fin (m+1), (projXDPM S m).toFun x' i.castSucc = (projXDPM S m).toFun x i.castSucc) ∧
      (projXDPM S m).toFun x' (Fin.last (m+1)) = (projXDPM S m).toFun x (Fin.last (m+1)) - e :=
  ⟨fun i => by rw [projXDPM_castSucc, projXDPM_castSucc, idxX_eq, hin],
    by rw [projXDPM_last, projXDPM_last, hlast]⟩

theorem selXB_ignoreLast {m : ℕ} (x x' : Fin ((m+1)+(m+1)+1) → VFType (M := M))
    (hin : ∀ i : Fin ((m+1)+(m+1)), x' i.castSucc = x i.castSucc) :
    (selPointMap S (selXB m)).toFun x' = (selPointMap S (selXB m)).toFun x :=
  funext fun i => by rw [selXB_apply, selXB_apply, idxB_eq, hin]

/-- **Uniform constancy depends only on the class of the representative.** -/
theorem UnifConst.congr {m : ℕ} {β : Values.Gamma (M := M)} {hβ : β ∈ S.base.gamma} {G G' : S.Fn (m+1)}
    (hU : UnifConst S β hβ G) (hGG' : LastInv S OOset (G - G')) : UnifConst S β hβ G' := by
  unfold UnifConst at hU ⊢
  have e : (ballPoly S β hβ).pull (selPointMap S (selXB m)) * (G'.pull (addPM S m) - G'.pull (projXDPM S m)) =
      (ballPoly S β hβ).pull (selPointMap S (selXB m)) * (G.pull (addPM S m) - G.pull (projXDPM S m)) -
        (ballPoly S β hβ).pull (selPointMap S (selXB m)) *
          ((G - G').pull (addPM S m) - (G - G').pull (projXDPM S m)) := by
    rw [pull_sub', pull_sub']; ring
  rw [e]
  exact hU.sub (LastInv.mul (LastInv.pull_ignoreLast _ selXB_ignoreLast _)
    ((LastInv.pull_shift _ addPM_shift hGG').sub (LastInv.pull_shift _ projXDPM_shift hGG')))

/-! ### `𝓕` maps `𝒮_n` to `𝒮_n` -/

theorem lt_inv_of_lt_inv {δ β : Values.Gamma (M := M)} (h : δ < β⁻¹) : β < δ⁻¹ := lt_inv'.mp h

/-- **Corollary 4.11, first part**: for `F ∈ 𝒮_n`, with support in `𝔬(0, α)` and uniform radius of
constancy `β`, and `δ ∈ Γ(S)` with `δ < -β`: `F̂` represents `0` outside `𝔬(0, δ)`, so
`fourierCut δ F` represents `f̂`, and `fourierCut δ F ∈ 𝒮_n`. -/
theorem schwartzRep_fourierCut {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (hFX : XBound S α F) {β : Values.Gamma (M := M)}
    (hβ : β ∈ S.base.gamma) (hUC : UnifConst S β hβ F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma)
    (hδβ : δ < β⁻¹) :
    HatBounded δ hδ F ∧ SchwartzRep S (fourierCut S δ hδ F) := by
  have hhat := hatBounded_of_unifConst hF hFX hβ hUC δ hδ hδβ
  obtain ⟨hinv, _⟩ := id hF
  refine ⟨hhat, fourierCut_mem hF hFX δ hδ, ⟨δ, hδ, xBound_innerRep δ hδ _⟩, α⁻¹, S.gamma_inv_mem hα, ?_⟩
  exact UnifConst.congr (unifConst_fourierRep hinv hFX (S.gamma_inv_mem hα)) (fourierRep_sub_fourierCut hhat)

/-! ### Constancy at every point -/

/-- The terms of `(y, d) ↦ (a, y - a, d)`. -/
def recTm {m : ℕ} (a : Fin (m+1) → VFType (M := M)) : Fin ((m+1)+(m+1)+1) → PTm M (m+1+1) :=
  Fin.lastCases (PTm.proj (Fin.last _))
    (Fin.addCases (fun i => PTm.const (a i)) (fun i => PTm.sub (PTm.proj i.castSucc) (PTm.const (a i))))

variable (S) in
/-- `(y, d) ↦ (a, y - a, d)`. -/
def recPM {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real) :
    S.VFPointMap (m+1) ((m+1)+(m+1)) :=
  ptmPointMap S (recTm a) (fun k => by
    cases k using Fin.lastCases with
    | last => rw [recTm, Fin.lastCases_last]; exact trivial
    | cast k =>
      rw [recTm, Fin.lastCases_castSucc]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · rw [Fin.addCases_left]; exact ha i
      · rw [Fin.addCases_right]; exact ⟨trivial, ha i⟩)

theorem recPM_X {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin (m+1+1) → VFType (M := M)) (i : Fin (m+1)) : (recPM S a ha).toFun z (idxX m i) = a i := by
  show (recTm a (idxX m i)).eval z = _
  rw [show idxX m i = (Fin.castAdd (m+1) i).castSucc from Fin.ext rfl, recTm, Fin.lastCases_castSucc,
    Fin.addCases_left]
  rfl

theorem recPM_B {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin (m+1+1) → VFType (M := M)) (i : Fin (m+1)) : (recPM S a ha).toFun z (idxB m i) = z i.castSucc - a i := by
  show (recTm a (idxB m i)).eval z = _
  rw [show idxB m i = (Fin.natAdd (m+1) i).castSucc from Fin.ext rfl, recTm, Fin.lastCases_castSucc,
    Fin.addCases_right]
  rfl

theorem recPM_last {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin (m+1+1) → VFType (M := M)) : (recPM S a ha).toFun z (Fin.last _) = z (Fin.last _) := by
  show (recTm a (Fin.last _)).eval z = _
  rw [recTm, Fin.lastCases_last]; rfl

theorem recPM_shift {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (x x' : Fin (m+1+1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin (m+1), x' i.castSucc = x i.castSucc) (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    (∀ i : Fin ((m+1)+(m+1)), (recPM S a ha).toFun x' i.castSucc = (recPM S a ha).toFun x i.castSucc) ∧
      (recPM S a ha).toFun x' (Fin.last _) = (recPM S a ha).toFun x (Fin.last _) - e := by
  refine ⟨fun k => ?_, by rw [recPM_last, recPM_last, hlast]⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [show (Fin.castAdd (m+1) i).castSucc = idxX m i from Fin.ext rfl, recPM_X, recPM_X]
  · rw [show (Fin.natAdd (m+1) i).castSucc = idxB m i from Fin.ext rfl, recPM_B, recPM_B, hin]

/-- **A uniform radius of constancy is a radius of constancy at every definable point.** -/
theorem constAt_of_unifConst {m : ℕ} {β : Values.Gamma (M := M)} {hβ : β ∈ S.base.gamma} {F : S.Fn (m+1)}
    (hU : UnifConst S β hβ F) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real) :
    ConstAt S a ha β hβ F := by
  unfold ConstAt
  have e : (indicator S (polydisc S a ha (fun _ => β) (fun _ => hβ))).pull (selInit S m) *
      (F - F.pull (constHeadPM S a ha)) =
      ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (F.pull (addPM S m) - F.pull (projXDPM S m))).pull
        (recPM S a ha) := by
    apply Fn.ext
    intro z
    obtain ⟨w, hw⟩ : ∃ w, w = (recPM S a ha).toFun z := ⟨_, rfl⟩
    have hwX : ∀ i, w (idxX m i) = a i := fun i => by rw [hw]; exact recPM_X a ha z i
    have hwB : ∀ i, w (idxB m i) = z i.castSucc - a i := fun i => by rw [hw]; exact recPM_B a ha z i
    have hwL : w (Fin.last _) = z (Fin.last _) := by rw [hw]; exact recPM_last a ha z
    have hadd : (addPM S m).toFun w = z := by
      funext k
      cases k using Fin.lastCases with
      | last => rw [addPM_last, hwL]
      | cast i => rw [addPM_castSucc, hwX, hwB, add_sub_cancel]
    have hproj : (projXDPM S m).toFun w = (constHeadPM S a ha).toFun z := by
      funext k
      cases k using Fin.lastCases with
      | last => rw [projXDPM_last, hwL, constHeadPM_last]
      | cast i => rw [projXDPM_castSucc, hwX, constHeadPM_castSucc]
    have hcond : ((selInit S m).toFun z ∈ (polydisc S a ha (fun _ => β) (fun _ => hβ)).carrier) ↔
        InPoly β ((selPointMap S (selXB m)).toFun w) := by
      constructor
      · intro h i
        rw [selXB_apply, hwB, sub_zero]
        exact h i
      · intro h i
        have := h i
        rw [selXB_apply, hwB, sub_zero] at this
        exact this
    subst hw
    have vL : ((indicator S (polydisc S a ha (fun _ => β) (fun _ => hβ))).pull (selInit S m) *
        (F - F.pull (constHeadPM S a ha))).value z =
        (if InPoly β ((selPointMap S (selXB m)).toFun ((recPM S a ha).toFun z)) then 1 else 0) *
          (F.value z - krcExt ((constHeadPM S a ha).le z) (F.value ((constHeadPM S a ha).toFun z))) :=
      (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) ((value_pull_ind _ _ z).trans (if_congr hcond rfl rfl))
        ((value_sub' S _ _ z).trans (congrArg (_ - ·) (Fn.value_pull _ _ _))))
    have vU : ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (F.pull (addPM S m) - F.pull (projXDPM S m))).value ((recPM S a ha).toFun z) =
        (if InPoly β ((selPointMap S (selXB m)).toFun ((recPM S a ha).toFun z)) then 1 else 0) *
          (krcExt ((addPM S m).le ((recPM S a ha).toFun z)) (F.value ((addPM S m).toFun ((recPM S a ha).toFun z))) -
            krcExt ((projXDPM S m).le ((recPM S a ha).toFun z)) (F.value ((projXDPM S m).toFun ((recPM S a ha).toFun z)))) :=
      (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (ballPoly_pull_value _ _ _ _)
        ((value_sub' S _ _ ((recPM S a ha).toFun z)).trans (congrArg₂ (· - ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _))))
    have k1 : krcExt ((recPM S a ha).le z) (krcExt ((addPM S m).le ((recPM S a ha).toFun z)) (F.value ((addPM S m).toFun ((recPM S a ha).toFun z)))) = F.value z :=
      (krcExt_comp _ _ _).trans ((krcExt_value_congr S F hadd _ (FourierSection3.Le.refl' _)).trans
        (krcExt_refl _ _ _))
    have k2 : krcExt ((recPM S a ha).le z) (krcExt ((projXDPM S m).le ((recPM S a ha).toFun z)) (F.value ((projXDPM S m).toFun ((recPM S a ha).toFun z)))) =
        krcExt ((constHeadPM S a ha).le z) (F.value ((constHeadPM S a ha).toFun z)) :=
      (krcExt_comp _ _ _).trans (krcExt_value_congr S F hproj _ _)
    refine vL.trans (Eq.trans ?_ (Fn.value_pull _ _ z).symm)
    refine Eq.trans ?_ (congrArg (krcExt ((recPM S a ha).le z)) vU).symm
    refine Eq.trans ?_ (map_mul _ _ _).symm
    exact congrArg₂ (· * ·) (krcExt_ite_one _ _).symm ((congrArg₂ (· - ·) k1.symm k2.symm).trans (map_sub _ _ _).symm)
  rw [e]
  exact LastInv.pull_shift _ (recPM_shift a ha) hU

/-! ### Fourier inversion on `𝒮_n` at every definable point -/

/-- **Corollary 4.11, inversion**: for `F ∈ 𝒮_n` and `δ ∈ Γ(S)` with `δ < -β`, the transform of the
representative `fourierCut δ F` of `f̂` at `-a` is `f(a)`, at every definable point `a`. -/
theorem fourier_inversion_schwartz {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) {α : Values.Gamma (M := M)} (hFX : XBound S α F)
    {β : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma) (hUC : UnifConst S β hβ F)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (hδβ : δ < β⁻¹) :
    fourierAt (fun i => -a i) (neg_mem_base' ha) (fourierCut_mem hF hFX δ hδ) (xBound_innerRep δ hδ (fourierRep S F)) =
      valueKCC a ha hF :=
  fourier_inversion_cut' a ha hF hFX δ hδ β hβ (lt_inv_of_lt_inv hδβ) (constAt_of_unifConst hUC a ha)

/-- **Corollary 4.11 for `F ∈ 𝒮_n`**: there is `δ ∈ Γ(S)` such that `F̂` represents `0` outside
`𝔬(0, δ)`, its representative `fourierCut δ F` is in `𝒮_n`, and `f̂̂(-a) = f(a)` at every definable
point `a`. -/
theorem fourier_schwartz {m : ℕ} {F : S.Fn (m+1)} (hS : SchwartzRep S F) :
    ∃ (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma), HatBounded δ hδ F ∧
      SchwartzRep S (fourierCut S δ hδ F) ∧
      ∀ (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real),
        fourierAt (fun i => -a i) (neg_mem_base' ha) (fourierCut_mem hS.1 hS.2.1.choose_spec.2 δ hδ)
          (xBound_innerRep δ hδ (fourierRep S F)) = valueKCC a ha hS.1 := by
  obtain ⟨hF, hαX, β, hβ, hUC⟩ := hS
  obtain ⟨δ, hδ, hδβ⟩ := S.exists_gamma_lt (S.gamma_inv_mem hβ)
  obtain ⟨h1, h2⟩ := schwartzRep_fourierCut hF hαX.choose_spec.1 hαX.choose_spec.2 hβ hUC δ hδ hδβ
  exact ⟨δ, hδ, h1, h2, fun a ha => fourier_inversion_schwartz a ha hF hαX.choose_spec.2 hβ hUC δ hδ hδβ⟩

end FourierSection4
