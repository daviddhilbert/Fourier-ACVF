import FourierSection5.Support

/-!
# Definition 5.15: the product of a distribution with a locally constant function

For a locally constant `h ∈ ifn^a_n` (an almost integrable representative `H`, locally constant at every
point in the sense of Section 4's `LocConstAt`) and `f ∈ 𝒮_n` vanishing outside `𝔬(0, α)`:

* `schwartzRep_mulRep_loc`: **`f h ∈ 𝒮_n`**, represented by `f · (𝟙_{𝔬(0,α)} h)` (Section 4's
  `schwartzRep_of_locConst` for `𝟙_{𝔬(0,α)} h`, and `schwartzRep_mulRep`);
* `prodDist D H hH F hF = 𝔡(f h)` (`𝔡 h = h 𝔡`), and `prodDist_eq`: it may be computed with any `α`
  (`mulRep_restrA_equiv`).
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

variable {m : ℕ} {S : Setting M}

/-! ### Constancy of `𝟙_A h` -/

theorem pairConst_congr {F G : S.Fn (m+1)} {X : Set (Fin (m+1) → VFType (M := M))}
    (hFG : ∀ x ∈ X, ∀ d : VFType (M := M), F.value (Fin.snoc x d) = G.value (Fin.snoc x d))
    (hF : PairConst S F X) : PairConst S G X := by
  intro x hx x' hx' d e he T h₁ h₂ h₃ h₄
  have key := hF x hx x' hx' d e he T h₁ h₂ h₃ h₄
  exact (congrArg₂ (· - ·) (congrArg (krcExt h₁) (hFG x hx d).symm) (congrArg (krcExt h₂) (hFG x' hx' d).symm)).trans
    (key.trans (congrArg₂ (· - ·) (congrArg (krcExt h₃) (hFG x hx (d - e)))
      (congrArg (krcExt h₄) (hFG x' hx' (d - e)))))

theorem pairConst_of_zero {F : S.Fn (m+1)} {X : Set (Fin (m+1) → VFType (M := M))}
    (hF : ∀ x ∈ X, ∀ d : VFType (M := M), F.value (Fin.snoc x d) = 0) : PairConst S F X := by
  intro x hx x' hx' d e he T h₁ h₂ h₃ h₄
  exact (congrArg₂ (· - ·) ((congrArg (krcExt h₁) (hF x hx d)).trans (map_zero _))
      ((congrArg (krcExt h₂) (hF x' hx' d)).trans (map_zero _))).trans ((sub_self _).trans ((sub_self _).symm.trans
    (congrArg₂ (· - ·) ((congrArg (krcExt h₃) (hF x hx (d - e))).trans (map_zero _)).symm
      ((congrArg (krcExt h₄) (hF x' hx' (d - e))).trans (map_zero _)).symm)))

theorem restrA_value_snoc (A : VFSet S m) (G : S.Fn (m+1)) (x : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)) :
    (restrA S A G).value (Fin.snoc x d) = (if x ∈ A.carrier then 1 else 0) * G.value (Fin.snoc x d) := by
  rw [restrA_value, selInit_snoc]

/-- **`𝟙_{𝔬(0,α)} h` is locally constant at every point** when `h` is. -/
theorem locConstAt_restrA_ball0 {H : S.Fn (m+1)} (hloc : ∀ c, LocConstAt S c H)
    {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (c : Fin (m+1) → VFType (M := M)) :
    LocConstAt S c (restrA S (ball0 S m α hα) H) := by
  by_cases hc : ∀ i, α.val < vval (c i)
  · obtain ⟨ρ₀, hρ₀⟩ := hloc c
    have hsub : Disc c (max ρ₀ α) (vfUniv m) ⊆ Disc c ρ₀ (vfUniv m) := fun x hx =>
      ⟨fun i => lt_of_le_of_lt (show ρ₀.val ≤ (max ρ₀ α).val from le_max_left _ _) (hx.1 i), hx.2⟩
    refine ⟨max ρ₀ α, pairConst_congr (F := H) (fun x hx d => ?_) (PairConst.mono hsub hρ₀)⟩
    have hxB : x ∈ (ball0 S m α hα).carrier := (mem_ball0 x).mpr fun i => by
      have e : x i = (x i - c i) + c i := by ring
      rw [e]
      exact lt_vval_add (lt_of_le_of_lt (show α.val ≤ (max ρ₀ α).val from le_max_right _ _) (hx.1 i)) (hc i)
    rw [restrA_value_snoc]
    have e : (if x ∈ (ball0 S m α hα).carrier then
        (1 : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x d)).KRC) else 0) = 1 := if_pos hxB
    rw [e, one_mul]
  · refine ⟨α, pairConst_of_zero (fun x hx d => ?_)⟩
    have hxB : x ∉ (ball0 S m α hα).carrier := fun h => hc fun i => by
      have h' := (mem_ball0 x).mp h i
      have e : c i = x i - (x i - c i) := by ring
      rw [e]
      exact lt_vval_sub h' (hx.1 i)
    rw [restrA_value_snoc]
    have e : (if x ∈ (ball0 S m α hα).carrier then
        (1 : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x d)).KRC) else 0) = 0 := if_neg hxB
    rw [e, zero_mul]

theorem xBound_restrA_ball0 (H : S.Fn (m+1)) {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) :
    XBound S α (restrA S (ball0 S m α hα) H) := fun z hz =>
  restrA_value_eq_zero H (fun h => hz fun i => (mem_ball0 _).mp h i)

/-- **`f h ∈ 𝒮_n`** for `f ∈ 𝒮_n` vanishing outside `𝔬(0, α)` and `h` locally constant and almost integrable. -/
theorem schwartzRep_mulRep_loc {F H : S.Fn (m+1)} (hF : SchwartzRep S F) (hH : AlmostIntRep S H)
    (hloc : ∀ c, LocConstAt S c H) {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) :
    SchwartzRep S (FourierSection4.mulRep S F (restrA S (ball0 S m α hα) H)) :=
  schwartzRep_mulRep hF (schwartzRep_of_locConst (restrA_ballT_mem hH _ _ α hα) hα (xBound_restrA_ball0 H hα)
    (locConstAt_restrA_ball0 hloc hα))

/-! ### Independence of the cut-off -/

set_option maxHeartbeats 1000000 in
/-- `f · (𝟙_{𝔬(0,α)} h)` and `f · (𝟙_{𝔬(0,α')} h)` are equivalent when `f` vanishes outside both polydiscs. -/
theorem mulRep_restrA_equiv {F H : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) (hH : AlmostIntRep S H)
    {α α' : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (hα' : α' ∈ S.base.gamma)
    (hX : XBound S α F) (hX' : XBound S α' F) :
    LastInv S OOset (FourierSection4.mulRep S F (restrA S (ball0 S m α hα) H) -
      FourierSection4.mulRep S F (restrA S (ball0 S m α' hα') H)) := by
  have hFa := almostIntRep_of_mem hF
  refine lastInv_sub_of_valK (almostIntRep_mulRep hFa (hH.restrA _)) (almostIntRep_mulRep hFa (hH.restrA _))
    (fun a => ?_)
  have hV := S.le_extendVF a
  have haV := S.extendVF_contains a
  have hFV := hFa.baseChange hV
  have hHV := hH.baseChange hV
  have e : ∀ (α₀ : Values.Gamma (M := M)) (h₀ : α₀ ∈ S.base.gamma),
      baseChangeFn hV (FourierSection4.mulRep S F (restrA S (ball0 S m α₀ h₀) H)) =
        FourierSection4.mulRep (S.extendVF a) (baseChangeFn hV F)
          (restrA (S.extendVF a) (ball0 (S.extendVF a) m α₀ (hV.gamma h₀)) (baseChangeFn hV H)) := fun α₀ h₀ =>
    (baseChangeFn_mulRep hV _ _).trans (congrArg _ (baseChangeFn_restrA_ballT hV _ _ α₀ h₀ _))
  rw [valK_congr (e α hα) _ (almostIntRep_mulRep hFV (hHV.restrA _)),
    valK_congr (e α' hα') _ (almostIntRep_mulRep hFV (hHV.restrA _)),
    valK_mulRep hFV (hHV.restrA _), valK_mulRep hFV (hHV.restrA _)]
  rcases Classical.em (∀ i, α.val < vval (a i)) with h1 | h1
  · rcases Classical.em (∀ i, α'.val < vval (a i)) with h2 | h2
    · have m1 : a ∈ (ball0 (S.extendVF a) m α (hV.gamma hα)).carrier := (mem_ball0 (hα := hV.gamma hα) a).mpr h1
      have m2 : a ∈ (ball0 (S.extendVF a) m α' (hV.gamma hα')).carrier := (mem_ball0 (hα := hV.gamma hα') a).mpr h2
      exact (congrArg (valK (S.extendVF a) hFV a haV * ·)
        (valK_restrA_mem hHV (ball0 (S.extendVF a) m α (hV.gamma hα)) a haV m1)).trans
        (congrArg (valK (S.extendVF a) hFV a haV * ·)
          (valK_restrA_mem hHV (ball0 (S.extendVF a) m α' (hV.gamma hα')) a haV m2)).symm
    · have h0 := valK_eq_zero_of_xBound hFV (xBound_baseChangeFn hV hX') a haV h2
      simp only [h0, zero_mul]
  · have h0 := valK_eq_zero_of_xBound hFV (xBound_baseChangeFn hV hX) a haV h1
    simp only [h0, zero_mul]

/-! ### The product `𝔡 h` -/

/-- **`(𝔡 h)(f) = 𝔡(f h)`** (Definition 5.15), with the cut-off radius of an admissible choice for `f`. -/
def prodDist (D : PreData S m) {H : S.Fn (m+1)} (hH : AlmostIntRep S H) (hloc : ∀ c, LocConstAt S c H)
    (F : S.Fn (m+1)) (hF : SchwartzRep S F) : KCC S :=
  dist D (FourierSection4.mulRep S F (restrA S (ball0 S m (Classical.choice (exists_distData hF)).α
      (Classical.choice (exists_distData hF)).hα) H))
    (schwartzRep_mulRep_loc hF hH hloc _)

/-- **`𝔡(f h)` may be computed with any `α` such that `f` vanishes outside `𝔬(0, α)`.** -/
theorem prodDist_eq (D : Predist S m) {H : S.Fn (m+1)} (hH : AlmostIntRep S H) (hloc : ∀ c, LocConstAt S c H)
    {F : S.Fn (m+1)} (hF : SchwartzRep S F) {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma)
    (hX : XBound S α F) :
    prodDist D.toPreData hH hloc F hF =
      dist D.toPreData (FourierSection4.mulRep S F (restrA S (ball0 S m α hα) H)) (schwartzRep_mulRep_loc hF hH hloc hα) :=
  dist_congr D _ _ (mulRep_restrA_equiv hF.1 hH _ hα (Classical.choice (exists_distData hF)).xb hX)

end FourierSection5
