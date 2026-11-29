import FourierSection2.Multipliers

/-!
# Lemma A, the pointwise step

If two representatives of the same degree have the same value in `KRC_x`, then for some `N`,
`m` and some class `c` of `𝐊₊ RV` over `S⟨x⟩`,

  `c + [1]₁ᵐ 𝐜₀ᴺ · [F_x] = c + [1]₁ᵐ 𝐜₀ᴺ · [G_x]`,

where `[1]₁ᵐ 𝐜₀ᴺ · F` is the representative obtained by `N` multiplications by `𝐜₀` and `m`
multiplications by `[1]₁` (`pointwise_witness`). This is the first step of the proof of
Lemma A, with `u = 𝐨₀𝐜₀` replaced by `𝐜₀` (they agree after normalization, as
`𝐨₀ = [1]₁`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

/-- Degree after `N` multiplications by `𝐜₀` (or by `[1]₁`). -/
def degIter : ℕ → ℕ → ℕ
  | 0, k => k
  | N+1, k => (0+1) + degIter N k

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M) {n : ℕ}

/-- `𝐜₀ᴺ · F`. -/
def iterC : (N : ℕ) → {k : ℕ} → S.Rep n k → S.Rep n (degIter N k)
  | 0, _, F => F
  | N+1, _, F => S.mulC (iterC N F)

/-- `[1]₁ᵐ · F`. -/
def iterP : (m : ℕ) → {k : ℕ} → S.Rep n k → S.Rep n (degIter m k)
  | 0, _, F => F
  | m+1, _, F => S.mulP (iterP m F)

/-- The value of a representative as a homogeneous element of `𝐊₊ RV` over `S⟨x⟩`. -/
abbrev rowVal {k : ℕ} (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) : (S.extendVF x).RVSemiring :=
  DirectSum.of (S.extendVF x).RVClasses (k+1) (S.rowValue F x)

theorem rowVal_iterC (x : Fin (n+1) → VFType (M := M)) :
    ∀ (N : ℕ) {k : ℕ} (F : S.Rep n k),
      S.rowVal (S.iterC N F) x = (S.extendVF x).c0 ^ N * S.rowVal F x
  | 0, _, F => by rw [pow_zero, one_mul]; rfl
  | N+1, k, F => by
    change DirectSum.of (S.extendVF x).RVClasses (((0+1) + degIter N k)+1)
      (S.rowValue (S.mulC (S.iterC N F)) x) = _
    rw [rowValue_mulC, ← rowVal, rowVal_iterC x N F, pow_succ', mul_assoc]

theorem rowVal_iterP (x : Fin (n+1) → VFType (M := M)) :
    ∀ (m : ℕ) {k : ℕ} (F : S.Rep n k),
      S.rowVal (S.iterP m F) x = (S.extendVF x).point ^ m * S.rowVal F x
  | 0, _, F => by rw [pow_zero, one_mul]; rfl
  | m+1, k, F => by
    change DirectSum.of (S.extendVF x).RVClasses (((0+1) + degIter m k)+1)
      (S.rowValue (S.mulP (S.iterP m F)) x) = _
    rw [rowValue_mulP, ← rowVal, rowVal_iterP x m F, pow_succ', mul_assoc]

theorem integralKRC_iterC : ∀ (N : ℕ) {k : ℕ} (F : S.Rep n k),
    S.integralKRC (S.iterC N F) = S.q ^ N * S.integralKRC F
  | 0, _, F => by rw [pow_zero, one_mul]; rfl
  | N+1, _, F => by
    change S.integralKRC (S.mulC (S.iterC N F)) = _
    rw [integralKRC_mulC, integralKRC_iterC N F, pow_succ', mul_assoc]

theorem integralKRC_iterP : ∀ (m : ℕ) {k : ℕ} (F : S.Rep n k),
    S.integralKRC (S.iterP m F) = S.qInv ^ m * S.integralKRC F
  | 0, _, F => by rw [pow_zero, one_mul]; rfl
  | m+1, _, F => by
    change S.integralKRC (S.mulP (S.iterP m F)) = _
    rw [integralKRC_mulP, integralKRC_iterP m F, pow_succ', mul_assoc]

/-- **Lemma A, pointwise step.** -/
theorem pointwise_witness {k : ℕ} (F G : S.Rep n k) (x : Fin (n+1) → VFType (M := M))
    (h : S.krcValue F x = S.krcValue G x) :
    ∃ (N m : ℕ) (c : (S.extendVF x).RVClasses (degIter m (degIter N k) + 1)),
      c + S.rowValue (S.iterP m (S.iterC N F)) x = c + S.rowValue (S.iterP m (S.iterC N G)) x := by
  set S' := S.extendVF x
  -- unwind the equality in `KRC_x`
  obtain ⟨N, hN⟩ := (KRCRing.ofDegree_eq_iff (k+1) _ _).mp h
  have hu : KRCRing.u (S'.NormalizedRing) (S'.normalize S'.o0) (S'.normalize S'.c0) =
      S'.normalize S'.c0 := by
    rw [KRCRing.u, S'.normalize_o0, one_mul]
  rw [hu, ← map_pow, ← map_mul, ← map_mul] at hN
  -- `𝐜₀ᴺ · [F_x]` is the value of `𝐜₀ᴺ · F`
  have hF := S.rowVal_iterC x N F
  have hG := S.rowVal_iterC x N G
  change S'.normalize (S'.c0 ^ N * S.rowVal F x) = S'.normalize (S'.c0 ^ N * S.rowVal G x) at hN
  rw [← hF, ← hG] at hN
  obtain ⟨m, c, hc⟩ := NormalizedCommutativity.normalized_homogeneous_eq S'.hc S'.C S'.Ξ S'.hΞ _ _ hN
  -- `[1]₁ᵐ 𝐜₀ᴺ · [F_x]` is the value of `[1]₁ᵐ 𝐜₀ᴺ · F`
  have hPF := S.rowVal_iterP x m (S.iterC N F)
  have hPG := S.rowVal_iterP x m (S.iterC N G)
  change c + S'.point ^ m * S.rowVal (S.iterC N F) x = c + S'.point ^ m * S.rowVal (S.iterC N G) x at hc
  rw [← hPF, ← hPG] at hc
  refine ⟨N, m, c (degIter m (degIter N k) + 1), ?_⟩
  have := congrArg (fun z : S'.RVSemiring => z (degIter m (degIter N k) + 1)) hc
  simp only [rowVal, DirectSum.add_apply] at this
  rwa [DirectSum.of_eq_same, DirectSum.of_eq_same] at this

end Setting

end FourierSection2
