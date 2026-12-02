import FourierSection5.LocConst

/-!
# Definition 5.16: the tensor product of predistributions (fibres)

For predistributions `𝔡₁` on `VF^{m₁+1}` and `𝔡₂` on `VF^{m₂+1}`, `(𝔡₁ ⊗ 𝔡₂)(a₁, a₂, γ) = 𝔡₁(a₁, γ) 𝔡₂(a₂, γ)`.
The fibre at `γ` is the pointwise product (Section 4's `mulRep`) of the pull-backs of the fibres along the two
projections `pr₁ : (x₁, x₂, d) ↦ (x₁, d)`, `pr₂ : (x₁, x₂, d) ↦ (x₂, d)` (`tensorRep`).

* `almostIntRep_tensorRep`, `valK_tensorRep`: almost integrable, with value `g₁(a₁) g₂(a₂)`.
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

variable {m₁ m₂ : ℕ}

/-- The indices of `(x₁, d)` in `(x₁, x₂, d)`. -/
def pr₁Idx (m₁ m₂ : ℕ) : Fin (m₁+1+1) → Fin ((m₁+1) + (m₂+1) + 1) :=
  Fin.lastCases (Fin.last _) (fun i => ⟨i.val, by omega⟩)

/-- The indices of `(x₂, d)` in `(x₁, x₂, d)`. -/
def pr₂Idx (m₁ m₂ : ℕ) : Fin (m₂+1+1) → Fin ((m₁+1) + (m₂+1) + 1) :=
  Fin.lastCases (Fin.last _) (fun i => ⟨m₁ + 1 + i.val, by omega⟩)

variable (T : Setting M)

/-- `(x₁, x₂, d) ↦ (x₁, d)`. -/
def pr₁PM (m₁ m₂ : ℕ) : T.VFPointMap ((m₁+1) + (m₂+1)) (m₁+1) := selPointMap T (pr₁Idx m₁ m₂)
/-- `(x₁, x₂, d) ↦ (x₂, d)`. -/
def pr₂PM (m₁ m₂ : ℕ) : T.VFPointMap ((m₁+1) + (m₂+1)) (m₂+1) := selPointMap T (pr₂Idx m₁ m₂)

/-- **The fibre of `𝔡₁ ⊗ 𝔡₂`**: `(x₁, x₂) ↦ g₁(x₁) g₂(x₂)`. -/
def tensorRep (G₁ : T.Fn (m₁+1)) (G₂ : T.Fn (m₂+1)) : T.Fn ((m₁+1) + (m₂+1)) :=
  FourierSection4.mulRep T (G₁.pull (pr₁PM T m₁ m₂)) (G₂.pull (pr₂PM T m₁ m₂))

variable {T}

theorem pr₁PM_castSucc (z : Fin ((m₁+1) + (m₂+1) + 1) → VFType (M := M)) (i : Fin (m₁+1)) :
    (pr₁PM T m₁ m₂).toFun z i.castSucc = z ⟨i.val, by omega⟩ := by
  show z (pr₁Idx m₁ m₂ i.castSucc) = _
  rw [pr₁Idx, Fin.lastCases_castSucc]

theorem pr₁PM_last (z : Fin ((m₁+1) + (m₂+1) + 1) → VFType (M := M)) :
    (pr₁PM T m₁ m₂).toFun z (Fin.last _) = z (Fin.last _) := by
  show z (pr₁Idx m₁ m₂ (Fin.last _)) = _
  rw [pr₁Idx, Fin.lastCases_last]

theorem pr₂PM_castSucc (z : Fin ((m₁+1) + (m₂+1) + 1) → VFType (M := M)) (i : Fin (m₂+1)) :
    (pr₂PM T m₁ m₂).toFun z i.castSucc = z ⟨m₁ + 1 + i.val, by omega⟩ := by
  show z (pr₂Idx m₁ m₂ i.castSucc) = _
  rw [pr₂Idx, Fin.lastCases_castSucc]

theorem pr₂PM_last (z : Fin ((m₁+1) + (m₂+1) + 1) → VFType (M := M)) :
    (pr₂PM T m₁ m₂).toFun z (Fin.last _) = z (Fin.last _) := by
  show z (pr₂Idx m₁ m₂ (Fin.last _)) = _
  rw [pr₂Idx, Fin.lastCases_last]

theorem almostIntRep_pull_pr₁ {G : T.Fn (m₁+1)} (hG : AlmostIntRep T G) :
    AlmostIntRep T (G.pull (pr₁PM T m₁ m₂)) := by
  refine ⟨LastInv.pull_shift _ (fun x x' e hin hl => ⟨fun i => ?_, ?_⟩) hG.1, fun δ => ?_⟩
  · rw [pr₁PM_castSucc, pr₁PM_castSucc]
    exact hin ⟨i.val, by simp only [Nat.add_eq]; omega⟩
  · rw [pr₁PM_last, pr₁PM_last]; exact hl
  · obtain ⟨ε, hε⟩ := hG.2 δ
    refine ⟨ε, fun z hz hl => ?_⟩
    rw [Fn.value_pull, hε _ (fun i => by rw [pr₁PM_castSucc]; exact hz ⟨i.val, by simp only [Nat.add_eq]; omega⟩)
      (by rw [pr₁PM_last]; exact hl), map_zero]

theorem almostIntRep_pull_pr₂ {G : T.Fn (m₂+1)} (hG : AlmostIntRep T G) :
    AlmostIntRep T (G.pull (pr₂PM T m₁ m₂)) := by
  refine ⟨LastInv.pull_shift _ (fun x x' e hin hl => ⟨fun i => ?_, ?_⟩) hG.1, fun δ => ?_⟩
  · rw [pr₂PM_castSucc, pr₂PM_castSucc]
    exact hin ⟨m₁ + 1 + i.val, by simp only [Nat.add_eq]; omega⟩
  · rw [pr₂PM_last, pr₂PM_last]; exact hl
  · obtain ⟨ε, hε⟩ := hG.2 δ
    refine ⟨ε, fun z hz hl => ?_⟩
    rw [Fn.value_pull, hε _ (fun i => by rw [pr₂PM_castSucc]; exact hz ⟨m₁ + 1 + i.val, by simp only [Nat.add_eq]; omega⟩)
      (by rw [pr₂PM_last]; exact hl), map_zero]

theorem almostIntRep_tensorRep {G₁ : T.Fn (m₁+1)} {G₂ : T.Fn (m₂+1)} (h₁ : AlmostIntRep T G₁)
    (h₂ : AlmostIntRep T G₂) : AlmostIntRep (m := (m₁+1) + m₂) T (tensorRep (m₁ := m₁) (m₂ := m₂) T G₁ G₂) :=
  almostIntRep_mulRep (almostIntRep_pull_pr₁ h₁) (almostIntRep_pull_pr₂ h₂)

/-- The first block of a point of `VF^{(m₁+1)+(m₂+1)}`. -/
def blk₁ (a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M)) : Fin (m₁+1) → VFType (M := M) :=
  fun i => a ⟨i.val, by omega⟩
/-- The second block. -/
def blk₂ (a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M)) : Fin (m₂+1) → VFType (M := M) :=
  fun i => a ⟨m₁ + 1 + i.val, by omega⟩

theorem valueAt_pull_pr₁ (G : T.Fn (m₁+1)) (a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) :
    valueAt T a ha (G.pull (pr₁PM T m₁ m₂)) = valueAt T (blk₁ a) (fun i => ha _) G := by
  refine pull_pull_eq' G (pr₁PM T m₁ m₂) (prependPM T a ha) (prependPM T (blk₁ a) (fun i => ha _)) (fun d => ?_)
  · funext k
    cases k using Fin.lastCases with
    | last => rw [pr₁PM_last, prependPM_last]; exact prependPM_last (m := (m₁+1)+m₂) a ha d
    | cast i =>
      rw [pr₁PM_castSucc, prependPM_castSucc]
      have e : (⟨i.val, by omega⟩ : Fin ((m₁+1) + (m₂+1) + 1)) = Fin.castSucc ⟨i.val, by omega⟩ := rfl
      rw [e, prependPM_castSucc]
      rfl

theorem valueAt_pull_pr₂ (G : T.Fn (m₂+1)) (a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) :
    valueAt T a ha (G.pull (pr₂PM T m₁ m₂)) = valueAt T (blk₂ a) (fun i => ha _) G := by
  refine pull_pull_eq' G (pr₂PM T m₁ m₂) (prependPM T a ha) (prependPM T (blk₂ a) (fun i => ha _)) (fun d => ?_)
  · funext k
    cases k using Fin.lastCases with
    | last => rw [pr₂PM_last, prependPM_last]; exact prependPM_last (m := (m₁+1)+m₂) a ha d
    | cast i =>
      rw [pr₂PM_castSucc, prependPM_castSucc]
      have e : (⟨m₁ + 1 + i.val, by omega⟩ : Fin ((m₁+1) + (m₂+1) + 1)) =
          Fin.castSucc ⟨m₁ + 1 + i.val, by omega⟩ := rfl
      rw [e, prependPM_castSucc]
      rfl

/-- **The value of `g₁ ⊗ g₂` at `(a₁, a₂)` is `g₁(a₁) g₂(a₂)`.** -/
theorem valK_tensorRep {G₁ : T.Fn (m₁+1)} {G₂ : T.Fn (m₂+1)} (h₁ : AlmostIntRep T G₁) (h₂ : AlmostIntRep T G₂)
    (a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) :
    valK (m := (m₁+1) + m₂) T (almostIntRep_tensorRep h₁ h₂) a ha =
      valK T h₁ (blk₁ a) (fun i => ha _) * valK T h₂ (blk₂ a) (fun i => ha _) :=
  (valK_mulRep (almostIntRep_pull_pr₁ h₁) (almostIntRep_pull_pr₂ h₂) a ha).trans
    (congrArg₂ (· * ·) (congrArg (kccMk T) (Subtype.ext (valueAt_pull_pr₁ G₁ a ha)))
      (congrArg (kccMk T) (Subtype.ext (valueAt_pull_pr₂ G₂ a ha))))

theorem baseChangeFn_tensorRep {T T' : Setting M} (h : T.Le T') (G₁ : T.Fn (m₁+1)) (G₂ : T.Fn (m₂+1)) :
    baseChangeFn h (tensorRep T G₁ G₂) = tensorRep T' (baseChangeFn h G₁) (baseChangeFn h G₂) :=
  (baseChangeFn_mulRep h _ _).trans (congrArg₂ _ (baseChangeFn_pull h _ _ _ (fun _ => rfl)).symm
    (baseChangeFn_pull h _ _ _ (fun _ => rfl)).symm)

/-! ### The tensor product of predistributions -/

variable {S : Setting M}

/-- **The fibres of `𝔡₁ ⊗ 𝔡₂`.** -/
def PreData.tensor (D₁ : PreData S m₁) (D₂ : PreData S m₂) : PreData S ((m₁+1) + m₂) where
  sl γ := tensorRep (extG S γ) (D₁.sl γ) (D₂.sl γ)
  almostInt γ := almostIntRep_tensorRep (D₁.almostInt γ) (D₂.almostInt γ)

theorem PreData.tensor_slAt (D₁ : PreData S m₁) (D₂ : PreData S m₂) {T : Setting M} (h : S.Le T)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    (D₁.tensor D₂).slAt h γ hγ = tensorRep T (D₁.slAt h γ hγ) (D₂.slAt h γ hγ) :=
  baseChangeFn_tensorRep _ _ _

/-- **`(𝔡₁ ⊗ 𝔡₂)(a₁, a₂, γ) = 𝔡₁(a₁, γ) 𝔡₂(a₂, γ)`.** -/
theorem PreData.tensor_val (D₁ : PreData S m₁) (D₂ : PreData S m₂) {T : Setting M} (h : S.Le T)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) :
    (D₁.tensor D₂).val h γ hγ a ha = D₁.val h γ hγ (blk₁ a) (fun i => ha _) * D₂.val h γ hγ (blk₂ a) (fun i => ha _) :=
  (valK_congr (D₁.tensor_slAt D₂ h γ hγ) _ (almostIntRep_tensorRep (D₁.almostInt_at h γ hγ) (D₂.almostInt_at h γ hγ))
    a ha).trans (valK_tensorRep _ _ a ha)

theorem PreData.tensor_inv (D₁ : Predist S m₁) (D₂ : Predist S m₂) {T : Setting M} (h : S.Le T)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (a a' : Fin ((m₁+1) + (m₂+1)) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) (ha' : ∀ i, (a' i).val ∈ T.base.real)
    (hc : ∀ i, γ.val < vval (a i - a' i)) :
    (D₁.toPreData.tensor D₂.toPreData).val h γ hγ a ha = (D₁.toPreData.tensor D₂.toPreData).val h γ hγ a' ha' := by
  rw [PreData.tensor_val, PreData.tensor_val,
    D₁.inv h γ hγ (blk₁ a) (blk₁ a') (fun i => ha _) (fun i => ha' _) (fun i => hc _),
    D₂.inv h γ hγ (blk₂ a) (blk₂ a') (fun i => ha _) (fun i => ha' _) (fun i => hc _)]

end FourierSection5
