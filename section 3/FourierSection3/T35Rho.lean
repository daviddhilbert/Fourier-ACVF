import FourierSection3.T35Basic

/-!
# Theorem 3.5: `ρ : fn(K)[Ω] → fn^b(Ω)`

`ρ(p)` is `𝔐`-invariant and has bounded support, so `ρ` is a `KRC`-linear map
`fn(K)[Ω] → fn^b(Ω)` (`rho`). A `K`-constant `p` is `𝒪`-invariant in its `K`-coordinate, so
`ρ(fn¹(K)[Ω]) ⊆ fn^b(VF/𝒪)` (`rho_fn1`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "Γ∞" => Values.GammaTop (M := M)

/-- A finite set of elements of `VF` has a common lower bound for its values, below `0`. -/
theorem finset_lower_bound (Fs : Finset (VFType (M := M))) :
    ∃ β : Values.Gamma (M := M), β.val ≤ (1 : Γ∞) ∧ ∀ c ∈ Fs, β.val ≤ vval c := by
  classical
  induction Fs using Finset.induction_on with
  | empty => exact ⟨1, by rw [Values.gamma_val_one], fun c hc => by simp at hc⟩
  | insert c Fs _ ih =>
    obtain ⟨β, hβ1, hβ⟩ := ih
    have hc : ∃ γ : Values.Gamma (M := M), γ.val ≤ (1 : Γ∞) ∧ γ.val ≤ vval c := by
      by_cases h0 : c = 0
      · refine ⟨1, by rw [Values.gamma_val_one], ?_⟩
        rw [h0, Values.gamma_val_one]; exact le_vval_zero 1
      · have hne : vval c ≠ Values.infinity := by
          rw [Values.infinity_eq_zero]
          apply vrv_ne_zero_of_ne
          intro h
          exact h0 ((CanonicalRV.encodedRv_zero_iff c).mp ((congrArg Subtype.val h).trans RVOperations.zero_val))
        let γ : Values.Gamma (M := M) := ⟨vval c, hne⟩
        refine ⟨min γ 1, ?_, ?_⟩
        · exact le_trans (min_le_right _ _) (by rw [Values.gamma_val_one])
        · exact (min_le_left γ 1 : min γ 1 ≤ γ)
    obtain ⟨γ, hγ1, hγ⟩ := hc
    refine ⟨min β γ, le_trans (min_le_left β γ) hβ1, fun d hd => ?_⟩
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact le_trans (min_le_right β γ) hγ
    · exact le_trans (min_le_left β γ) (hβ d hd)

variable {S : Setting M}

theorem rhoFn_value (p : S.Fn 1) (d : Fin (0+1) → VFType (M := M)) :
    (rhoFn S p).value d = S.toPoint d S.q * (Fn.headIntegral (p.pull (sigmaPM S))).value d :=
  Fn.value_smul _ _ d

/-- **`ρ(p)` has bounded support** for `p ∈ fn(K)[Ω]`. -/
theorem rhoFn_bounded {p : S.Fn 1} (hp : p ∈ fnKOfin S) : (rhoFn S p).HasBoundedSupport := by
  obtain ⟨⟨hO, -, -⟩, E, ⟨Fs, hFs⟩, hE⟩ := hp
  obtain ⟨β, hβ1, hβ⟩ := finset_lower_bound Fs
  refine ⟨β, fun d hd => ?_⟩
  by_contra hnot
  apply hd
  rw [rhoFn_value]
  have h0 := Fn.headIntegral_vanish (S := S) (fun y : Fin (0+1) → VFType (M := M) =>
      ¬ InClosedPolydisc β y) (p.pull (sigmaPM S)) (fun z hz => ?_) d hnot
  · rw [h0, mul_zero]
  · rw [Fn.value_pull]
    have hσ := sigmaPM_apply S z
    by_cases hz0 : (fun _ : Fin (0+1) => z 0) ∈ E.carrier
    · by_cases hz1 : z 1 - z 0 ∈ OOset
      · exfalso
        apply hz
        intro i
        rw [fin1_eq_zero i]
        show β.val ≤ vval (z 1)
        obtain ⟨c, hc, hzc⟩ := (hFs _).mp hz0
        have hzc' : z 0 - c ∈ OOset := MMset_subset_OOset hzc
        have he : z 1 = (z 1 - z 0) + ((z 0 - c) + c) := by abel
        rw [he]
        have hb1 : β.val ≤ vval (z 1 - z 0) := le_trans hβ1 ((mem_OOset_iff _).mp hz1)
        have hb2 : β.val ≤ vval (z 0 - c) := le_trans hβ1 ((mem_OOset_iff _).mp hzc')
        exact le_vval_add hb1 (le_vval_add hb2 (hβ c hc))
      · have hv : p.value ((sigmaPM S).toFun z) = 0 := by
          apply hO
          rw [hσ]
          exact hz1
        rw [hv, map_zero]
    · have hv : p.value ((sigmaPM S).toFun z) = 0 := by
        apply hE
        rw [hσ]
        exact hz0
      rw [hv, map_zero]

/-- `ρ(p) ∈ fn^b(Ω)` for `p ∈ fn(K)[Ω]`. -/
theorem rhoFn_mem {p : S.Fn 1} (hp : p ∈ fnKOfin S) : rhoFn S p ∈ fnbOmega S :=
  ⟨rhoFn_lastInv hp.1.2.2, rhoFn_bounded hp⟩

variable (S)

/-- **`ρ : fn(K)[Ω] → fn^b(Ω)`**, `KRC`-linear. -/
def rho : fnKOfin S →ₗ[S.KRC] fnbOmega S where
  toFun p := ⟨rhoFn S p.1, rhoFn_mem p.2⟩
  map_add' p p' := by
    apply Subtype.ext
    show rhoFn S ((p : S.Fn 1) + (p' : S.Fn 1)) = rhoFn S p + rhoFn S p'
    exact rhoFn_add _ _
  map_smul' c p := by
    apply Subtype.ext
    show rhoFn S (c • (p : S.Fn 1)) = c • rhoFn S p
    exact rhoFn_smul _ _

theorem rho_val (p : fnKOfin S) : ((rho S p : fnbOmega S) : S.Fn 0) = rhoFn S p := rfl

variable {S}

/-- A `K`-constant function vanishing off `VF × 𝒪` is `𝒪`-invariant in its `K`-coordinate. -/
theorem lastInv_of_kconst {p : S.Fn 1} (hO : ∀ x, x 1 ∉ OOset → p.value x = 0) (hK : KConst S p) :
    LastInv S OOset p := by
  intro x x' e he hin hlast h h'
  have h0 : x' 0 = x 0 := hin 0
  have h1 : x' 1 = x 1 - e := hlast
  by_cases hx : x 1 ∈ OOset
  · have hx' : x' 1 ∈ OOset := by rw [h1]; exact OOset_sub hx he
    exact hK x x' h0 hx hx' _ h h'
  · have hx' : x' 1 ∉ OOset := by
      intro hx'
      apply hx
      have : x 1 = x' 1 + e := by rw [h1]; abel
      rw [this]; exact OOset_add hx' he
    rw [hO x hx, hO x' hx', map_zero, map_zero]

/-- **`ρ(fn¹(K)[Ω]) ⊆ fn^b(VF/𝒪)`.** -/
theorem rho_fn1 (p : fnKOfin S) (hp : p ∈ fn1 S) : ((rho S p : fnbOmega S) : S.Fn 0) ∈ fnbVFO S :=
  ⟨rhoFn_lastInv (lastInv_of_kconst p.2.1.1 hp), rhoFn_bounded p.2⟩

end FourierSection3
