import FourierSection4.Automorphism

/-!
# Fourier inversion as an identity of functions (Corollary 4.11)

* `fourierRep_baseChangeFn`: the transform commutes with base change.
* `valueAt_fourierRep_of_mem`: at a point `b` definable over the setting, the slice of `F̂` at `b`
  is the pointwise transform `∫_x F(x, d - x·b)`.
* `fourier_inversion_global`: for `F` an integrable representative vanishing outside a polydisc and
  uniformly constant with radius `β`, and `δ ∈ Γ(S)` with `δ < -β`, the transform of
  `fourierCut δ F` (a representative of `f̂`) pulled back along `y ↦ -y` represents `f`:
  `𝓕(𝓕 f)(-y) = f(y)` as functions, not only at definable points. The proof applies the pointwise
  inversion over `S⟨a⟩` to the base change of `F` and glues the slices (`lastInv_of_slices`).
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

/-! ### The transform commutes with base change -/

theorem fixTail_baseChange {T : Setting M} (h : S.Le T) {P j : ℕ} (K : S.Fn (P + (j+1)))
    (t : Fin (P+1) → VFType (M := M)) :
    fixTail T (baseChangeFn h K) t = baseChangeFn (extendVF_mono h t) (fixTail S K t) := by
  apply Fn.ext
  intro z
  have PT : (T.extendVF (appendPt (appendArity P j) z t)).Le ((T.extendVF t).extendVF z) :=
    appendPt_le (FourierSection3.Le.trans' (T.le_extendVF t) ((T.extendVF t).le_extendVF z)) _ z t
      ((T.extendVF t).extendVF_contains z) (fun i => ((T.extendVF t).le_extendVF z).real (T.extendVF_contains t i))
  have PS : (S.extendVF (appendPt (appendArity P j) z t)).Le ((S.extendVF t).extendVF z) :=
    appendPt_le (FourierSection3.Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF z)) _ z t
      ((S.extendVF t).extendVF_contains z) (fun i => ((S.extendVF t).le_extendVF z).real (S.extendVF_contains t i))
  calc (fixTail T (baseChangeFn h K) t).value z
      = krcExt PT ((baseChangeFn h K).value (appendPt (appendArity P j) z t)) := fixTail_value _ t z PT
    _ = krcExt PT (krcExt (extendVF_mono h _) (K.value (appendPt (appendArity P j) z t))) :=
        congrArg _ (value_baseChangeFn h K _)
    _ = krcExt (extendVF_mono (extendVF_mono h t) z) (krcExt PS (K.value (appendPt (appendArity P j) z t))) :=
        (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt (extendVF_mono (extendVF_mono h t) z) ((fixTail S K t).value z) :=
        congrArg _ (fixTail_value K t z PS).symm
    _ = (baseChangeFn (extendVF_mono h t) (fixTail S K t)).value z := (value_baseChangeFn _ _ z).symm

/-- **Head integrals commute with base change.** -/
theorem headIntegralIter_baseChange {T : Setting M} (h : S.Le T) {P j : ℕ} (K : S.Fn (P + (j+1))) :
    Fn.headIntegralIter (j+1) (baseChangeFn h K) = baseChangeFn h (Fn.headIntegralIter (j+1) K) := by
  apply Fn.ext
  intro t
  calc (Fn.headIntegralIter (j+1) (baseChangeFn h K)).value t
      = (fixTail T (baseChangeFn h K) t).integral := headIntegralIter_value j _ t
    _ = (baseChangeFn (extendVF_mono h t) (fixTail S K t)).integral := congrArg _ (fixTail_baseChange h K t)
    _ = krcExt (extendVF_mono h t) (fixTail S K t).integral := integral_baseChangeFn _ _
    _ = krcExt (extendVF_mono h t) ((Fn.headIntegralIter (j+1) K).value t) :=
        congrArg _ (headIntegralIter_value j K t).symm
    _ = (baseChangeFn h (Fn.headIntegralIter (j+1) K)).value t := (value_baseChangeFn h _ t).symm

/-- **The Fourier transform commutes with base change.** -/
theorem fourierRep_baseChangeFn {T : Setting M} (h : S.Le T) {m : ℕ} (F : S.Fn (m+1)) :
    fourierRep T (baseChangeFn h F) = baseChangeFn h (fourierRep S F) := by
  unfold fourierRep fourierKernel
  rw [baseChangeFn_pull h F (twistBig S m) (twistBig T m) (fun _ => rfl), headIntegralIter_baseChange]

/-! ### Slices of the transform at definable points -/

/-- **At a definable point `b`, the slice of `F̂` is the pointwise transform** `∫_x F(x, d - x·b)`. -/
theorem valueAt_fourierRep_of_mem {m : ℕ} (G : S.Fn (m+1)) (b : Fin (m+1) → VFType (M := M))
    (hb : ∀ i, (b i).val ∈ S.base.real) :
    valueAt S b hb (fourierRep S G) = lebIter (m+1) (twistRep S b hb G) := by
  apply Fn.ext
  intro d
  have h1 : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) b (d 0))).Le (S.extendVF d) :=
    S.le_extendVF_of_mem _ _ (fun j => by
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact S.extendVF_contains d 0
      | cast i => rw [Fin.snoc_castSucc]; exact (S.le_extendVF d).real (hb i))
  have hpt : (prependPM S b hb).toFun d = @Fin.snoc (m+1) (fun _ => VFType (M := M)) b (d 0) := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [prependPM_last, Fin.snoc_last]
    | cast i => rw [prependPM_castSucc, Fin.snoc_castSucc]
  let t : Fin (m+1+1) → VFType (M := M) := Fin.snoc b (d 0)
  have hfib : baseChangeFn h1 (fixTail S (fourierKernel S G) t) = fixLast S (twistRep S b hb G) d := by
    apply Fn.ext
    intro x
    have Q1 : (S.extendVF (appendPt (appendArity (m+1) m) x t)).Le ((S.extendVF t).extendVF x) :=
      appendPt_le (FourierSection3.Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF x)) _ x t
        ((S.extendVF t).extendVF_contains x)
        (fun i => ((S.extendVF t).le_extendVF x).real (S.extendVF_contains t i))
    have P0 : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x (d 0))).Le ((S.extendVF d).extendVF x) :=
      snoc_le (FourierSection3.Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF x)) x (d 0)
        ((S.extendVF d).extendVF_contains x) (((S.extendVF d).le_extendVF x).real (S.extendVF_contains d 0))
    have hpt' : (twistBig S m).toFun (appendPt (appendArity (m+1) m) x t) =
        (twistPM S b hb).toFun (Fin.snoc x (d 0)) := by
      funext k
      cases k using Fin.lastCases with
      | last =>
        rw [twistBig_last, twistPM_last, appendPt_last, Fin.snoc_last]
        simp only [appendPt_idxX, appendPt_idxB, Fin.snoc_castSucc, t]
        rw [Fin.snoc_last]
      | cast i => rw [twistBig_castSucc, twistPM_castSucc, appendPt_idxX, Fin.snoc_castSucc]
    have L : (baseChangeFn h1 (fixTail S (fourierKernel S G) t)).value x =
        krcExt (FourierSection3.Le.trans' ((twistBig S m).le _) (FourierSection3.Le.trans' Q1 (extendVF_mono h1 x)))
          (G.value ((twistBig S m).toFun (appendPt (appendArity (m+1) m) x t))) :=
      (value_baseChangeFn _ _ x).trans ((congrArg _ ((fixTail_value _ t x Q1).trans
        (congrArg _ (Fn.value_pull _ _ _)))).trans ((congrArg _ (krcExt_comp _ _ _)).trans (krcExt_comp _ _ _)))
    have R : (fixLast S (twistRep S b hb G) d).value x =
        krcExt (FourierSection3.Le.trans' ((twistPM S b hb).le _) P0)
          (G.value ((twistPM S b hb).toFun (Fin.snoc x (d 0)))) :=
      (fixLast_value _ d x P0).trans ((congrArg _ (Fn.value_pull _ _ _)).trans (krcExt_comp _ _ _))
    exact L.trans ((krcExt_value_congr S G hpt' _ _).trans R.symm)
  calc (valueAt S b hb (fourierRep S G)).value d
      = krcExt ((prependPM S b hb).le d) ((fourierRep S G).value ((prependPM S b hb).toFun d)) := Fn.value_pull _ _ _
    _ = krcExt h1 ((fourierRep S G).value t) := krcExt_value_congr S _ hpt _ _
    _ = krcExt h1 ((fixTail S (fourierKernel S G) t).integral) := congrArg _ (headIntegralIter_value m _ t)
    _ = (baseChangeFn h1 (fixTail S (fourierKernel S G) t)).integral := (integral_baseChangeFn h1 _).symm
    _ = (fixLast S (twistRep S b hb G) d).integral := congrArg _ hfib
    _ = (lebIter (m+1) (twistRep S b hb G)).value d := (lebIter_value_eq m _ d).symm

/-! ### `y ↦ -y` -/

/-- The terms of `(y, d) ↦ (-y, d)`. -/
def negTm (m : ℕ) : Fin (m+1+1) → PTm M (m+1+1) :=
  Fin.lastCases (PTm.proj (Fin.last _)) (fun i => PTm.sub (PTm.const 0) (PTm.proj i.castSucc))

variable (S) in
/-- `(y, d) ↦ (-y, d)`. -/
def negPM (m : ℕ) : S.VFPointMap (m+1) (m+1) :=
  ptmPointMap S (negTm m) (fun k => by
    cases k using Fin.lastCases with
    | last => rw [negTm, Fin.lastCases_last]; exact trivial
    | cast i => rw [negTm, Fin.lastCases_castSucc]; exact ⟨zero_mem_base S, trivial⟩)

theorem negPM_castSucc {m : ℕ} (z : Fin (m+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    (negPM S m).toFun z i.castSucc = -z i.castSucc := by
  show (negTm m i.castSucc).eval z = _
  rw [negTm, Fin.lastCases_castSucc]
  show 0 - z i.castSucc = _
  rw [zero_sub]

theorem negPM_last {m : ℕ} (z : Fin (m+1+1) → VFType (M := M)) :
    (negPM S m).toFun z (Fin.last _) = z (Fin.last _) := by
  show (negTm m (Fin.last _)).eval z = _
  rw [negTm, Fin.lastCases_last]; rfl

theorem negPM_shift {m : ℕ} (x x' : Fin (m+1+1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin (m+1), x' i.castSucc = x i.castSucc) (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    (∀ i : Fin (m+1), (negPM S m).toFun x' i.castSucc = (negPM S m).toFun x i.castSucc) ∧
      (negPM S m).toFun x' (Fin.last _) = (negPM S m).toFun x (Fin.last _) - e :=
  ⟨fun i => by rw [negPM_castSucc, negPM_castSucc, hin], by rw [negPM_last, negPM_last, hlast]⟩

theorem valueAt_pull_negPM {m : ℕ} (G : S.Fn (m+1)) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ S.base.real) :
    valueAt S a ha (G.pull (negPM S m)) = valueAt S (fun i => -a i) (neg_mem_base' ha) G :=
  pull_pull_eq' G (negPM S m) (prependPM S a ha) (prependPM S (fun i => -a i) (neg_mem_base' ha)) (fun z => by
    funext k
    cases k using Fin.lastCases with
    | last => rw [negPM_last, prependPM_last, prependPM_last]
    | cast i => rw [negPM_castSucc, prependPM_castSucc, prependPM_castSucc])

theorem valueAt_sub {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (F G : S.Fn (m+1)) : valueAt S a ha (F - G) = valueAt S a ha F - valueAt S a ha G :=
  pull_sub' _ F G

/-! ### Global inversion -/

/-- **Corollary 4.11, inversion as an identity of functions**: for `F` an integrable representative
vanishing outside `𝔬(0, α)` and uniformly constant with radius `β`, and `δ ∈ Γ(S)` with `δ < -β`,
`y ↦ 𝓕(fourierCut δ F)(-y)` represents `f`. -/
theorem fourier_inversion_global {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) {β : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma)
    (hUC : UnifConst S β hβ F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (hδβ : δ < β⁻¹) :
    LastInv S OOset ((fourierRep S (fourierCut S δ hδ F)).pull (negPM S m) - F) := by
  have hhat := hatBounded_of_unifConst hF hFX hβ hUC δ hδ hδβ
  apply lastInv_of_slices
  intro a
  have hST : S.Le (S.extendVF a) := S.le_extendVF a
  have ha : ∀ i, (a i).val ∈ (S.extendVF a).base.real := S.extendVF_contains a
  have hFT := baseChangeFn_mem hST hF
  have hFXT := xBound_baseChangeFn hST hFX
  have hUCT := unifConst_baseChangeFn hST hβ hUC
  have hhatT := hatBounded_of_unifConst hFT hFXT (hST.gamma hβ) hUCT δ (hST.gamma hδ) hδβ
  have hHT := baseChangeFn_mem hST (fourierCut_mem hF hFX δ hδ)
  have hHXT := xBound_baseChangeFn hST (xBound_innerRep δ hδ (fourierRep S F))
  have hHF : LastInv (S.extendVF a) OOset
      (fourierRep (S.extendVF a) (baseChangeFn hST F) - baseChangeFn hST (fourierCut S δ hδ F)) := by
    rw [fourierRep_baseChangeFn, ← baseChangeFn_sub']
    exact lastInv_baseChangeFn hST (fourierRep_sub_fourierCut hhat)
  have key := fourier_inversion' a ha hFT hFXT δ (hST.gamma hδ) hhatT hHT hHXT hHF β (hST.gamma hβ)
    (lt_inv_of_lt_inv hδβ) (constAt_of_unifConst hUCT a ha)
  unfold fourierAt valueKCC at key
  rw [kccMk_eq_iff] at key
  have e : valueAt (S.extendVF a) a ha
      (baseChangeFn hST ((fourierRep S (fourierCut S δ hδ F)).pull (negPM S m) - F)) =
      lebIter (m+1) (twistRep (S.extendVF a) (fun i => -a i) (neg_mem_base' ha) (baseChangeFn hST (fourierCut S δ hδ F))) -
        valueAt (S.extendVF a) a ha (baseChangeFn hST F) := by
    rw [baseChangeFn_sub', valueAt_sub,
      ← baseChangeFn_pull hST _ (negPM S m) (negPM (S.extendVF a) m) (fun _ => rfl), valueAt_pull_negPM,
      ← fourierRep_baseChangeFn, valueAt_fourierRep_of_mem]
  rw [e]
  exact key.1

/-! ### `𝓕` is a bijection of `𝒮_n` up to equivalence -/

theorem pull_negPM_negPM {m : ℕ} (Y : S.Fn (m+1)) : (Y.pull (negPM S m)).pull (negPM S m) = Y :=
  (pull_pull_eq' Y _ _ (selPointMap S (id : Fin (m+1+1) → Fin (m+1+1))) (fun z => by
    funext k
    cases k using Fin.lastCases with
    | last => rw [negPM_last, negPM_last]; rfl
    | cast i => rw [negPM_castSucc, negPM_castSucc, neg_neg]; rfl)).trans (pull_selId Y)

theorem LastInv.pull_negPM {m : ℕ} {Y : S.Fn (m+1)} (hY : LastInv S OOset Y) : LastInv S OOset (Y.pull (negPM S m)) :=
  LastInv.pull_shift _ negPM_shift hY

/-- Uniform constancy with radius `β` implies uniform constancy with every radius `β' ≥ β`. -/
theorem UnifConst.mono {m : ℕ} {β β' : Values.Gamma (M := M)} {hβ : β ∈ S.base.gamma} (hβ' : β' ∈ S.base.gamma)
    (hle : β ≤ β') {F : S.Fn (m+1)} (hU : UnifConst S β hβ F) : UnifConst S β' hβ' F := by
  unfold UnifConst at hU ⊢
  have h1 : (ballPoly S β' hβ').pull (selPointMap S (selXB m)) =
      (ballPoly S β' hβ').pull (selPointMap S (selXB m)) * (ballPoly S β hβ).pull (selPointMap S (selXB m)) := by
    apply Fn.ext
    intro z
    refine (ballPoly_pull_value β' hβ' _ z).trans (Eq.trans ?_ (Fn.value_mul _ _ z).symm)
    refine Eq.trans ?_ (congrArg₂ (· * ·) (ballPoly_pull_value β' hβ' _ z).symm (ballPoly_pull_value β hβ _ z).symm)
    by_cases h : InPoly β' ((selPointMap S (selXB m)).toFun z)
    · have h' : InPoly β ((selPointMap S (selXB m)).toFun z) :=
        fun i => lt_of_le_of_lt (show β.val ≤ β'.val from hle) (h i)
      rw [if_pos h, if_pos h', one_mul]
    · rw [if_neg h, zero_mul]
  rw [h1, mul_assoc]
  exact LastInv.mul (LastInv.pull_ignoreLast _ selXB_ignoreLast _) hU

theorem UnifConst.sub {m : ℕ} {β : Values.Gamma (M := M)} {hβ : β ∈ S.base.gamma} {F G : S.Fn (m+1)}
    (hF : UnifConst S β hβ F) (hG : UnifConst S β hβ G) : UnifConst S β hβ (F - G) := by
  unfold UnifConst at hF hG ⊢
  have e : (ballPoly S β hβ).pull (selPointMap S (selXB m)) * ((F - G).pull (addPM S m) - (F - G).pull (projXDPM S m)) =
      (ballPoly S β hβ).pull (selPointMap S (selXB m)) * (F.pull (addPM S m) - F.pull (projXDPM S m)) -
        (ballPoly S β hβ).pull (selPointMap S (selXB m)) * (G.pull (addPM S m) - G.pull (projXDPM S m)) := by
    rw [pull_sub', pull_sub']; ring
  rw [e]
  exact hF.sub hG

theorem XBound.sub {m : ℕ} {α : Values.Gamma (M := M)} {F G : S.Fn (m+1)} (hF : XBound S α F)
    (hG : XBound S α G) : XBound S α (F - G) := fun z hz =>
  (value_sub' S F G z).trans (by rw [hF z hz, hG z hz, sub_zero])

/-- `𝒮_n` is closed under differences. -/
theorem SchwartzRep.sub {m : ℕ} {F G : S.Fn (m+1)} (hF : SchwartzRep S F) (hG : SchwartzRep S G) :
    SchwartzRep S (F - G) := by
  obtain ⟨hF1, ⟨α₁, hα₁, hFX⟩, β₁, hβ₁, hFU⟩ := hF
  obtain ⟨hG1, ⟨α₂, hα₂, hGX⟩, β₂, hβ₂, hGU⟩ := hG
  have hmax : max β₁ β₂ ∈ S.base.gamma := by
    rcases max_choice β₁ β₂ with h | h <;> rw [h] <;> assumption
  refine ⟨Submodule.sub_mem _ hF1 hG1, ⟨min α₁ α₂, min_gamma_mem hα₁ hα₂,
    (hFX.mono (min_le_left _ _)).sub (hGX.mono (min_le_right _ _))⟩, max β₁ β₂, hmax, ?_⟩
  exact (hFU.mono hmax (le_max_left _ _)).sub (hGU.mono hmax (le_max_right _ _))

/-- One step: for `X ∈ 𝒮_n` there is `δ` with `fourierCut δ X ∈ 𝒮_n` representing `x̂`, and
`𝓕(fourierCut δ X)(-y)` represents `x`. -/
theorem fourier_step {m : ℕ} {X : S.Fn (m+1)} (hS : SchwartzRep S X) :
    ∃ (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma), HatBounded δ hδ X ∧
      SchwartzRep S (fourierCut S δ hδ X) ∧
      LastInv S OOset ((fourierRep S (fourierCut S δ hδ X)).pull (negPM S m) - X) := by
  obtain ⟨hF, ⟨α, hα, hFX⟩, β, hβ, hU⟩ := hS
  obtain ⟨δ, hδ, hδβ⟩ := S.exists_gamma_lt (S.gamma_inv_mem hβ)
  obtain ⟨h1, h2⟩ := schwartzRep_fourierCut hF hα hFX hβ hU δ hδ hδβ
  exact ⟨δ, hδ, h1, h2, fourier_inversion_global hF hFX hβ hU δ hδ hδβ⟩

/-- If `f ∈ 𝒮_n` and `f̂ = 0`, then `f = 0`. -/
theorem SchwartzRep.eq_zero_of_fourierRep {m : ℕ} {F : S.Fn (m+1)} (hS : SchwartzRep S F)
    (hz : LastInv S OOset (fourierRep S F)) : LastInv S OOset F := by
  obtain ⟨δ, hδ, _, _, hinv⟩ := fourier_step hS
  have hcut : LastInv S OOset (fourierCut S δ hδ F) :=
    LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) hz
  have h2 := (LastInv.pull_negPM (LastInv.fourierRep hcut)).sub hinv
  rwa [sub_sub_cancel] at h2

/-- **Corollary 4.11, injectivity**: for `f, g ∈ 𝒮_n`, `f̂ = ĝ` implies `f = g`. -/
theorem fourierRep_injective_schwartz {m : ℕ} {F G : S.Fn (m+1)} (hF : SchwartzRep S F) (hG : SchwartzRep S G)
    (h : LastInv S OOset (fourierRep S F - fourierRep S G)) : LastInv S OOset (F - G) :=
  (hF.sub hG).eq_zero_of_fourierRep (by rw [fourierRep_sub]; exact h)

/-- **Corollary 4.11, surjectivity**: every `g ∈ 𝒮_n` is the transform of some `f ∈ 𝒮_n`
(`f = 𝓕³g`, using `𝓕𝓕x = x(-·)` twice). -/
theorem fourierRep_surjective_schwartz {m : ℕ} {G : S.Fn (m+1)} (hS : SchwartzRep S G) :
    ∃ F : S.Fn (m+1), SchwartzRep S F ∧ LastInv S OOset (fourierRep S F - G) := by
  obtain ⟨δ₁, hδ₁, _, hS₁, hi₁⟩ := fourier_step hS
  obtain ⟨δ₂, hδ₂, hh₂, hS₂, _⟩ := fourier_step hS₁
  obtain ⟨δ₃, hδ₃, _, hS₃, hi₃⟩ := fourier_step hS₂
  refine ⟨_, hS₃, ?_⟩
  have a1 := hi₃.sub (fourierRep_sub_fourierCut hh₂)
  rw [sub_sub_sub_cancel_right] at a1
  have a2 := LastInv.pull_negPM a1
  rw [pull_sub', pull_negPM_negPM] at a2
  have a3 := a2.add hi₁
  rwa [sub_add_sub_cancel] at a3

end FourierSection4
