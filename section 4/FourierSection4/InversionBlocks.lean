import FourierSection4.InversionSetup

/-!
# Fourier inversion: polydisc indicators and the block exchange

* `closedAt a γ`: the indicator of `𝔠(a, γ) = {x : v(xᵢ - aᵢ) ≥ γ}` (a translate of
  `FourierSection3.closedPolyInd`), with `∫ = 𝐜_γ^{m+1}` (`integral_closedAt`);
* `∫ 𝟙_{𝔬(0,δ)} = 𝐨_δ^{m+1}` (`integral_ballPoly`);
* `lebIter_L_eq_L2`: the exchange `(x, b) ↦ (b, x)` of the two integrated blocks.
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

/-! ### Polydisc indicators -/

variable (S) in
/-- **`𝟙_{𝔠(a, γ)}`** on `VF^{m+1}`, `a` definable. -/
def closedAt {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) : S.Fn m :=
  (closedPolyInd S γ hγ m).pull (affVFPointMap S false a ha)

theorem closedAt_pull_value {m k : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (θ : S.VFPointMap k m) (z : Fin (k+1) → VFType (M := M)) :
    ((closedAt S a ha γ hγ).pull θ).value z = if ∀ i, γ.val ≤ vval (θ.toFun z i - a i) then 1 else 0 := by
  refine (Fn.value_pull _ _ z).trans ?_
  refine (congrArg _ (Fn.value_pull _ _ _)).trans ?_
  refine (congrArg _ (congrArg _ (closedPolyInd_value γ hγ m _))).trans ?_
  rw [krcExt_ite_one, krcExt_ite_one]
  rfl

theorem integral_closedAt {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) :
    (closedAt S a ha γ hγ).integral = S.cBall hγ ^ (m+1) :=
  (integral_pull_aff _ false a ha _).trans (integral_closedPolyInd γ hγ m)

theorem ballPoly_eq_openPolyInd {m : ℕ} (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) :
    (ballPoly S δ hδ : S.Fn m) = openPolyInd S δ hδ m := by
  apply Fn.ext
  intro z
  have h1 : (ballPoly S δ hδ : S.Fn m).value z = if InPoly δ z then 1 else 0 := by
    by_cases h : InPoly δ z
    · rw [if_pos h]; exact value_indicator_mem S _ z h
    · rw [if_neg h]; exact value_indicator_not_mem S _ z h
  rw [h1, openPolyInd_value]
  exact if_congr ⟨fun h i => by have := h i; rwa [sub_zero] at this, fun h i => by rw [sub_zero]; exact h i⟩ rfl rfl

theorem integral_ballPoly {m : ℕ} (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) :
    (ballPoly S δ hδ : S.Fn m).integral = S.oBall hδ ^ (m+1) := by
  rw [ballPoly_eq_openPolyInd]; exact integral_openPolyInd δ hδ m

/-! ### The exchange of the two blocks -/

/-- The index map of the exchange on `ℕ`. -/
def swapf (m k : ℕ) : ℕ := if k < m+1 then k + (m+1) else k - (m+1)

theorem swapf_lt {m k : ℕ} (hk : k < (m+1)+(m+1)) : swapf m k < (m+1)+(m+1) := by
  unfold swapf; split_ifs <;> omega

theorem swapf_swapf {m k : ℕ} (hk : k < (m+1)+(m+1)) : swapf m (swapf m k) = k := by
  unfold swapf; split_ifs <;> omega

/-- **The exchange `(u, v) ↦ (v, u)`** of two blocks of size `m+1`. -/
def blockSwap (m : ℕ) : Equiv.Perm (Fin ((m+1)+(m+1))) where
  toFun k := ⟨swapf m k.val, swapf_lt k.isLt⟩
  invFun k := ⟨swapf m k.val, swapf_lt k.isLt⟩
  left_inv k := Fin.ext (swapf_swapf k.isLt)
  right_inv k := Fin.ext (swapf_swapf k.isLt)

theorem blockSwap_X {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (z ∘ liftPerm (blockSwap m)) (idxX m i) = z (idxB m i) := by
  show z (liftPerm (blockSwap m) (idxX m i)) = _
  rw [idxX_eq, liftPerm_castSucc']
  congr 1; ext
  show swapf m i.val = (m+1) + i.val
  unfold swapf; rw [if_pos i.isLt]; omega

theorem blockSwap_B {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (z ∘ liftPerm (blockSwap m)) (idxB m i) = z (idxX m i) := by
  show z (liftPerm (blockSwap m) (idxB m i)) = _
  rw [idxB_eq, liftPerm_castSucc']
  congr 1; ext
  show swapf m ((m+1) + i.val) = i.val
  unfold swapf; rw [if_neg (by omega)]; omega

theorem blockSwap_last {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (z ∘ liftPerm (blockSwap m)) (Fin.last _) = z (Fin.last _) := by
  show z (liftPerm (blockSwap m) (Fin.last _)) = _
  rw [liftPerm_last']
  rfl

variable (S) in
/-- `L(x, b, d) = F(x, d - b · (x - a)) 𝟙_{𝔬(0,δ)}(b)`. -/
def invL {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (F : S.Fn (m+1)) : S.Fn ((m+1)+(m+1)) :=
  F.pull (psiPM S a ha) *
    (ballPoly S δ hδ).pull (selPointMap S (shiftIdx (m+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1))))

variable (S) in
/-- `L₂(b, x, d) = F(x, d - b · (x - a)) 𝟙_{𝔬(0,δ)}(b)`. -/
def invL2 {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (F : S.Fn (m+1)) : S.Fn ((m+1)+(m+1)) :=
  F.pull (psi2PM S a ha) * (ballPoly S δ hδ).pull (selPointMap S (headBlock (m+1) m))

theorem invL_swap {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (F : S.Fn (m+1)) :
    (invL S a ha δ hδ F).pull (permPointMap S (liftPerm (blockSwap m))) = invL2 S a ha δ hδ F := by
  apply Fn.ext
  intro z
  let π := permPointMap S (liftPerm (blockSwap m))
  have p1 : (psiPM S a ha).toFun (π.toFun z) = (psi2PM S a ha).toFun z := by
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [psiPM_last, psi2PM_last]
      show (z ∘ liftPerm (blockSwap m)) (Fin.last _) - ∑ i, (z ∘ liftPerm (blockSwap m)) (idxB m i) * (-a i) -
        ∑ i, (z ∘ liftPerm (blockSwap m)) (idxX m i) * (z ∘ liftPerm (blockSwap m)) (idxB m i) = _
      simp only [blockSwap_X, blockSwap_B, blockSwap_last]
    | cast i =>
      rw [psiPM_castSucc, psi2PM_castSucc]
      exact blockSwap_X z i
  have p2 : (selPointMap S (shiftIdx (m+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1)))).toFun (π.toFun z) =
      (selPointMap S (headBlock (m+1) m)).toFun z := by
    funext i
    show (z ∘ liftPerm (blockSwap m)) (shiftIdx (m+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1)) i) =
      z (headBlock (m+1) m i)
    have e1 : shiftIdx (m+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1)) i = idxB m i := by
      ext; simp [shiftIdx, idxB]; omega
    have e2 : headBlock (m+1) m i = idxX m i := by ext; simp [headBlock, idxX]
    rw [e1, e2]
    exact blockSwap_B z i
  calc ((invL S a ha δ hδ F).pull π).value z
      = krcExt (π.le z) ((invL S a ha δ hδ F).value (π.toFun z)) := Fn.value_pull _ _ _
    _ = krcExt (π.le z) (krcExt ((psiPM S a ha).le _) (F.value ((psiPM S a ha).toFun (π.toFun z))) *
          krcExt ((selPointMap S (shiftIdx (m+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1)))).le _)
            ((ballPoly S δ hδ).value ((selPointMap S (shiftIdx (m+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1)))).toFun
              (π.toFun z)))) :=
        congrArg _ ((Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _)))
    _ = krcExt ((psi2PM S a ha).le z) (F.value ((psi2PM S a ha).toFun z)) *
          krcExt ((selPointMap S (headBlock (m+1) m)).le z)
            ((ballPoly S δ hδ).value ((selPointMap S (headBlock (m+1) m)).toFun z)) :=
        (map_mul _ _ _).trans (congrArg₂ (· * ·) ((krcExt_comp _ _ _).trans (krcExt_value_congr S F p1 _ _))
          ((krcExt_comp _ _ _).trans (krcExt_value_congr S _ p2 _ _)))
    _ = (invL2 S a ha δ hδ F).value z :=
        ((Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _))).symm

/-- **The double transform as one `leb` over the blocks `(b, x)`.** -/
theorem lebIter_twist_fourierCut {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (F : S.Fn (m+1)) :
    lebIter (m+1) (twistRep S (fun i => -a i) (neg_mem_base' ha) (fourierCut S δ hδ F)) =
      lebIter (m+1) (Fn.headIntegralIter (m+1) (invL2 S a ha δ hδ F)) := by
  rw [twistRep_neg_fourierCut, ← lebIter_headIntegralIter (p := m+1) (m+1),
    ← lebIter_headIntegralIter (p := m+1) (m+1)]
  show lebIter ((m+1)+(m+1)) (invL S a ha δ hδ F) = _
  rw [← invL_swap]
  exact (lebIter_pull_perm (m := (m+1)+m) (blockSwap m) (invL S a ha δ hδ F)).symm

end FourierSection4
