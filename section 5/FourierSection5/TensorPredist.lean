import FourierSection5.TensorFubini

/-!
# Definition 5.16: `𝔡₁ ⊗ 𝔡₂` is a predistribution

* `intBall_tensorRep`: `∫_{𝔬((a₁,a₂), γ)} g₁ ⊗ g₂ = ∫_{𝔬(a₁,γ)} g₁ · ∫_{𝔬(a₂,γ)} g₂` (block Fubini,
  `integral_tensorRep`).
* `Predist.tensor`: **the tensor product of predistributions is a predistribution**, with
  `(𝔡₁ ⊗ 𝔡₂)(a₁, a₂, γ) = 𝔡₁(a₁, γ) 𝔡₂(a₂, γ)` (`PreData.tensor_val`).
* `Predist.supp_tensor`: **`supp(𝔡₁ ⊗ 𝔡₂) ⊆ supp 𝔡₁ × supp 𝔡₂`**.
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

variable {m₁ m₂ : ℕ} {T : Setting M}

theorem pull_pr₁_mem {G : T.Fn (m₁+1)} (hG : G ∈ intRepSubmodule T m₁) :
    G.pull (pr₁PM T m₁ m₂) ∈ intRepSubmodule T ((m₁+1) + m₂) := by
  obtain ⟨hinv, ε, hε⟩ := hG
  refine ⟨(almostIntRep_pull_pr₁ (m₂ := m₂) (almostIntRep_of_mem ⟨hinv, ε, hε⟩)).1, ε, fun z hz => ?_⟩
  rw [Fn.value_pull, hε _ (by rw [pr₁PM_last]; exact hz), map_zero]

theorem pull_pr₂_mem {G : T.Fn (m₂+1)} (hG : G ∈ intRepSubmodule T m₂) :
    G.pull (pr₂PM T m₁ m₂) ∈ intRepSubmodule T ((m₁+1) + m₂) := by
  obtain ⟨hinv, ε, hε⟩ := hG
  refine ⟨(almostIntRep_pull_pr₂ (m₁ := m₁) (almostIntRep_of_mem ⟨hinv, ε, hε⟩)).1, ε, fun z hz => ?_⟩
  rw [Fn.value_pull, hε _ (by rw [pr₂PM_last]; exact hz), map_zero]

theorem tensorRep_mem {G₁ : T.Fn (m₁+1)} {G₂ : T.Fn (m₂+1)} (h₁ : G₁ ∈ intRepSubmodule T m₁)
    (h₂ : G₂ ∈ intRepSubmodule T m₂) : tensorRep T G₁ G₂ ∈ intRepSubmodule T ((m₁+1) + m₂) :=
  mulRep_mem (pull_pr₁_mem h₁) (pull_pr₂_mem h₂)

theorem mem_ballT_tensor (a x : Fin ((m₁+1) + (m₂+1)) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    x ∈ (ballT T a ha γ hγ).carrier ↔ blk₁ x ∈ (ballT T (blk₁ a) (fun i => ha _) γ hγ).carrier ∧
      blk₂ x ∈ (ballT T (blk₂ a) (fun i => ha _) γ hγ).carrier := by
  constructor
  · intro h
    exact ⟨fun i => h _, fun i => h _⟩
  · rintro ⟨h1, h2⟩ k
    have hk' : k.val < (m₁+1) + (m₂+1) := k.isLt
    by_cases hk : k.val < m₁ + 1
    · exact h1 ⟨k.val, hk⟩
    · have h := h2 ⟨k.val - (m₁+1), by omega⟩
      have e : (⟨m₁ + 1 + (k.val - (m₁+1)), by omega⟩ : Fin ((m₁+1) + (m₂+1))) = k :=
        Fin.ext (show m₁ + 1 + (k.val - (m₁+1)) = k.val by omega)
      unfold blk₂ at h
      rw [e] at h
      exact h

set_option maxHeartbeats 1000000 in
/-- **`∫_{𝔬((a₁, a₂), γ)} g₁ ⊗ g₂ = ∫_{𝔬(a₁, γ)} g₁ · ∫_{𝔬(a₂, γ)} g₂`.** -/
theorem intBall_tensorRep {G₁ : T.Fn (m₁+1)} {G₂ : T.Fn (m₂+1)} (h₁ : AlmostIntRep T G₁) (h₂ : AlmostIntRep T G₂)
    (a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    intBall T (almostIntRep_tensorRep h₁ h₂) a ha γ hγ =
      intBall T h₁ (blk₁ a) (fun i => ha _) γ hγ * intBall T h₂ (blk₂ a) (fun i => ha _) γ hγ := by
  have hr₁ := restrA_ballT_mem h₁ (blk₁ a) (fun i => ha _) γ hγ
  have hr₂ := restrA_ballT_mem h₂ (blk₂ a) (fun i => ha _) γ hγ
  have hr := tensorRep_mem hr₁ hr₂
  have key : integralIfn (S := T) ((m₁+1) + m₂) (Submodule.Quotient.mk
      ⟨restrA T (ballT T a ha γ hγ) (tensorRep T G₁ G₂), restrA_ballT_mem (almostIntRep_tensorRep h₁ h₂) a ha γ hγ⟩) =
      integralIfn (S := T) ((m₁+1) + m₂) (Submodule.Quotient.mk ⟨_, hr⟩) := by
    apply integralIfn_congr
    have hA := (almostIntRep_tensorRep h₁ h₂).restrA (ballT T a ha γ hγ)
    have hB := almostIntRep_tensorRep (h₁.restrA (ballT T (blk₁ a) (fun i => ha _) γ hγ))
      (h₂.restrA (ballT T (blk₂ a) (fun i => ha _) γ hγ))
    refine lastInv_sub_of_valK hA hB (fun x => ?_)
    have hV := T.le_extendVF x
    have hxV := T.extendVF_contains x
    have h₁V := h₁.baseChange hV
    have h₂V := h₂.baseChange hV
    have e1 : baseChangeFn hV (restrA T (ballT T a ha γ hγ) (tensorRep T G₁ G₂)) =
        restrA (T.extendVF x) (ballT (T.extendVF x) a (fun i => hV.real (ha i)) γ (hV.gamma hγ))
          (tensorRep (T.extendVF x) (baseChangeFn hV G₁) (baseChangeFn hV G₂)) :=
      (baseChangeFn_restrA_ballT hV a ha γ hγ _).trans (congrArg _ (baseChangeFn_tensorRep hV _ _))
    have e2 : baseChangeFn hV (tensorRep T (restrA T (ballT T (blk₁ a) (fun i => ha _) γ hγ) G₁)
        (restrA T (ballT T (blk₂ a) (fun i => ha _) γ hγ) G₂)) =
        tensorRep (T.extendVF x)
          (restrA (T.extendVF x) (ballT (T.extendVF x) (blk₁ a) (fun i => hV.real (ha _)) γ (hV.gamma hγ)) (baseChangeFn hV G₁))
          (restrA (T.extendVF x) (ballT (T.extendVF x) (blk₂ a) (fun i => hV.real (ha _)) γ (hV.gamma hγ)) (baseChangeFn hV G₂)) :=
      (baseChangeFn_tensorRep hV _ _).trans (congrArg₂ _ (baseChangeFn_restrA_ballT hV _ _ γ hγ _)
        (baseChangeFn_restrA_ballT hV _ _ γ hγ _))
    rw [valK_congr e1 _ ((almostIntRep_tensorRep h₁V h₂V).restrA _),
      valK_congr e2 _ (almostIntRep_tensorRep (h₁V.restrA _) (h₂V.restrA _)),
      valK_tensorRep (h₁V.restrA _) (h₂V.restrA _)]
    by_cases hx : x ∈ (ballT (T.extendVF x) a (fun i => hV.real (ha i)) γ (hV.gamma hγ)).carrier
    · obtain ⟨hx1, hx2⟩ := (mem_ballT_tensor a x (fun i => hV.real (ha i)) γ (hV.gamma hγ)).mp hx
      rw [valK_restrA_mem (almostIntRep_tensorRep h₁V h₂V) _ x hxV hx, valK_tensorRep h₁V h₂V,
        valK_restrA_mem h₁V _ _ _ hx1,
        valK_restrA_mem h₂V _ _ _ hx2]
    · rw [valK_restrA_not_mem (almostIntRep_tensorRep h₁V h₂V) _ x hxV hx]
      by_cases hx1 : blk₁ x ∈ (ballT (T.extendVF x) (blk₁ a) (fun i => hV.real (ha _)) γ (hV.gamma hγ)).carrier
      · have hx2 : blk₂ x ∉ (ballT (T.extendVF x) (blk₂ a) (fun i => hV.real (ha _)) γ (hV.gamma hγ)).carrier :=
          fun h => hx ((mem_ballT_tensor a x (fun i => hV.real (ha i)) γ (hV.gamma hγ)).mpr ⟨hx1, h⟩)
        have h0 := valK_restrA_not_mem h₂V _ _ (fun i => hxV _) hx2
        exact ((congrArg (fun z => _ * z) h0).trans (mul_zero _)).symm
      · have h0 := valK_restrA_not_mem h₁V _ _ (fun i => hxV _) hx1
        exact ((congrArg (fun z => z * _) h0).trans (zero_mul _)).symm
  exact key.trans (integral_tensorRep hr₁ hr₂ hr)

variable {S : Setting M}

/-- **Definition 5.16: the tensor product of predistributions is a predistribution.** -/
def Predist.tensor (D₁ : Predist S m₁) (D₂ : Predist S m₂) : Predist S ((m₁+1) + m₂) where
  toPreData := D₁.toPreData.tensor D₂.toPreData
  inv h γ hγ a a' ha ha' hc := PreData.tensor_inv D₁ D₂ h γ hγ a a' ha ha' hc
  coh h γ γ' hγ hγ' hle a ha := by
    rw [PreData.tensor_val]
    unfold PreData.ballInt
    rw [intBall_congr (D₁.toPreData.tensor_slAt D₂.toPreData h γ' hγ') _
      (almostIntRep_tensorRep (D₁.almostInt_at h γ' hγ') (D₂.almostInt_at h γ' hγ')),
      intBall_tensorRep (D₁.almostInt_at h γ' hγ') (D₂.almostInt_at h γ' hγ')]
    have c₁ := D₁.coh h γ γ' hγ hγ' hle (blk₁ a) (fun i => ha _)
    have c₂ := D₂.coh h γ γ' hγ hγ' hle (blk₂ a) (fun i => ha _)
    unfold PreData.ballInt at c₁ c₂
    rw [← c₁, ← c₂, smul_mul_smul_comm, ← pow_add]
    congr 2

theorem Predist.tensor_val (D₁ : Predist S m₁) (D₂ : Predist S m₂) {T : Setting M} (h : S.Le T)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) :
    (D₁.tensor D₂).val h γ hγ a ha = D₁.val h γ hγ (blk₁ a) (fun i => ha _) * D₂.val h γ hγ (blk₂ a) (fun i => ha _) :=
  PreData.tensor_val D₁.toPreData D₂.toPreData h γ hγ a ha

theorem Predist.vanishesAt_tensor_left (D₁ : Predist S m₁) (D₂ : Predist S m₂)
    {a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M)} {γ : Values.Gamma (M := M)} (hv : D₁.VanishesAt (blk₁ a) γ) :
    (D₁.tensor D₂).VanishesAt a γ := fun T h a' ha' hin γ' hγ' hle => by
  rw [Predist.tensor_val, hv T h (blk₁ a') (fun i => ha' _) (fun i => hin _) γ' hγ' hle, zero_mul]

theorem Predist.vanishesAt_tensor_right (D₁ : Predist S m₁) (D₂ : Predist S m₂)
    {a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M)} {γ : Values.Gamma (M := M)} (hv : D₂.VanishesAt (blk₂ a) γ) :
    (D₁.tensor D₂).VanishesAt a γ := fun T h a' ha' hin γ' hγ' hle => by
  rw [Predist.tensor_val, hv T h (blk₂ a') (fun i => ha' _) (fun i => hin _) γ' hγ' hle, mul_zero]

/-- **`supp(𝔡₁ ⊗ 𝔡₂) ⊆ supp 𝔡₁ × supp 𝔡₂`** (Definition 5.16). -/
theorem Predist.supp_tensor (D₁ : Predist S m₁) (D₂ : Predist S m₂) {a : Fin ((m₁+1) + (m₂+1)) → VFType (M := M)}
    (ha : a ∈ (D₁.tensor D₂).supp) : blk₁ a ∈ D₁.supp ∧ blk₂ a ∈ D₂.supp :=
  ⟨fun ⟨γ, hv⟩ => ha ⟨γ, D₁.vanishesAt_tensor_left D₂ hv⟩, fun ⟨γ, hv⟩ => ha ⟨γ, D₁.vanishesAt_tensor_right D₂ hv⟩⟩

end FourierSection5
