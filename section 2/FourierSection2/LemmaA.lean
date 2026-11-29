import FourierSection2.WitnessRealization
import FourierSection2.RowSchemas
import Integration7.GammaFunAllDegreeActions
import Integration7.GenericGammaWitnessCovers

/-!
# Lemma A

**Lemma A.** Two representatives of the same degree whose values agree in `KRC_x` at every
point `x` generic over the base have the same integral in `KRC` (`lemmaA`).

The uniformity is obtained by compactness:

1. At each generic `x`, `pointwise_witness` gives `N`, `m` and a class `c` over `S⟨x⟩` with
   `c + [1]₁ᵐ𝐜₀ᴺ·[F_x] = c + [1]₁ᵐ𝐜₀ᴺ·[G_x]`; `witness_realized` writes `c` as the value at `x`
   of `schemaRep σ` for a schema `σ` over the base; so the rows of `schemaRep σ + [1]₁ᵐ𝐜₀ᴺ·F` and
   `schemaRep σ + [1]₁ᵐ𝐜₀ᴺ·G` are equivalent at `x`, and some common schema `W` is valid at `x`
   (`common_of_rowsEquivalent`).
2. The validity of `W` is a definable condition, so finitely many indices `(N, m, σ, W)` cover
   the generic points (`gamma_finite_witnesses_at_generic_points`).
3. With `N'`, `M'` the largest `N`, `m`, let `Z` be the sum of the representatives
   `[1]₁^{M'-m}𝐜₀^{N'-N}·schemaRep σ` over the finite cover. At a generic `x` one summand
   satisfies the equation and the others are added to both sides, so the values of
   `Z + [1]₁^{M'}𝐜₀^{N'}·F` and `Z + [1]₁^{M'}𝐜₀^{N'}·G` agree at generic points
   ([1]₁ is central).
4. Lemma A in core form gives equal integrals; additivity cancels `∫ Z`, and
   `∫ [1]₁^{M'}𝐜₀^{N'}·F = 𝐪^{-M'}𝐪^{N'} ∫ F` with `𝐪` a unit.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

theorem degIter_eq : ∀ N k : ℕ, degIter N k = N + k
  | 0, k => by simp [degIter]
  | N+1, k => by rw [degIter, degIter_eq N k]; omega

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M) {n : ℕ}

/-! ### Degree reindexing -/

/-- Reindexing the degree of a representative. -/
abbrev reindexRep {k k' : ℕ} (h : k = k') (F : S.Rep n k) : S.Rep n k' :=
  F.reindex S.C S.Ξ S.hΞ h

theorem rowVal_reindex {k k' : ℕ} (h : k = k') (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    S.rowVal (S.reindexRep h F) x = S.rowVal F x := by
  subst h; rfl

theorem integralKRC_reindex {k k' : ℕ} (h : k = k') (F : S.Rep n k) :
    S.integralKRC (S.reindexRep h F) = S.integralKRC F := by
  subst h; rfl

theorem rowVal_add {k : ℕ} (F H : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    S.rowVal (F.add S.C S.Ξ S.hΞ H) x = S.rowVal F x + S.rowVal H x := by
  rw [rowVal, rowValue_add, map_add]

theorem integralKRC_add {k : ℕ} (F H : S.Rep n k) :
    S.integralKRC (F.add S.C S.Ξ S.hΞ H) = S.integralKRC F + S.integralKRC H := by
  rw [integralKRC, integralKRC, integralKRC, GammaFun.presentation_appended_integral_add S.hc S.C S.Ξ
    S.hΞ S.generated S.γ S.hγ S.hγ1, krcOf_add]

theorem integralKRC_zero (k : ℕ) :
    S.integralKRC (GammaFun.Presentation.zero S.C S.Ξ S.hΞ n k) = 0 := by
  rw [integralKRC, GammaFun.presentation_appended_integral_zero S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1]
  simp [krcOf, KRCRing.ofDegree_zero]

theorem rowLift_zero (x : Fin (n+1) → VFType (M := M)) (k : ℕ) :
    S.rowLift x (0 : GammaVolumeBlowupClasses S.hc (S.rowContext x) (S.rowBase x) k) = 0 := by
  change (S.extendVF x).rvClass (S.liftObj x (GammaVolumeObjects.empty _ _ k)) =
    gammaVolumeBlowupClass S.hc (S.extCodeContext x) (S.extendVF x).base (GammaVolumeObjects.empty _ _ k)
  congr 1

theorem rowVal_zero (k : ℕ) (x : Fin (n+1) → VFType (M := M)) :
    S.rowVal (GammaFun.Presentation.zero S.C S.Ξ S.hΞ n k) x = 0 := by
  rw [rowVal, rowValue_eq_rowLift, GammaFun.presentation_zero_row_class, rowLift_zero, map_zero]

/-! ### Cancellation -/

/-- If adding a common representative makes the values agree at generic points, the integrals
agree. -/
theorem integralKRC_eq_of_common_summand {k : ℕ} (F G Z : S.Rep n k)
    (h : ∀ x : Fin (n+1) → VFType (M := M), AlgebraicIndependent (vfParameterField S.base.real) x →
      S.rowVal (Z.add S.C S.Ξ S.hΞ F) x = S.rowVal (Z.add S.C S.Ξ S.hΞ G) x) :
    S.integralKRC F = S.integralKRC G := by
  have hcore := S.lemmaA_core_krc (Z.add S.C S.Ξ S.hΞ F) (Z.add S.C S.Ξ S.hΞ G) (fun x hx =>
    DirectSum.of_injective (β := (S.extendVF x).RVClasses) _ (h x hx))
  rw [integralKRC_add, integralKRC_add] at hcore
  exact add_left_cancel hcore

/-- Sum of a list of representatives. -/
def sumReps {k : ℕ} : List (S.Rep n k) → S.Rep n k
  | [] => GammaFun.Presentation.zero S.C S.Ξ S.hΞ n k
  | P :: L => P.add S.C S.Ξ S.hΞ (sumReps L)

/-- One good summand suffices. -/
theorem rowVal_sumReps_add {k : ℕ} (F G : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    ∀ (L : List (S.Rep n k)), (∃ P ∈ L, S.rowVal (P.add S.C S.Ξ S.hΞ F) x = S.rowVal (P.add S.C S.Ξ S.hΞ G) x) →
      S.rowVal ((S.sumReps L).add S.C S.Ξ S.hΞ F) x = S.rowVal ((S.sumReps L).add S.C S.Ξ S.hΞ G) x
  | [], ⟨P, hP, _⟩ => absurd hP (List.not_mem_nil)
  | P0 :: L, ⟨P, hP, hPe⟩ => by
    show S.rowVal ((P0.add S.C S.Ξ S.hΞ (S.sumReps L)).add S.C S.Ξ S.hΞ F) x =
      S.rowVal ((P0.add S.C S.Ξ S.hΞ (S.sumReps L)).add S.C S.Ξ S.hΞ G) x
    rw [S.rowVal_add (P0.add S.C S.Ξ S.hΞ (S.sumReps L)) F, S.rowVal_add P0 (S.sumReps L),
      S.rowVal_add (P0.add S.C S.Ξ S.hΞ (S.sumReps L)) G, S.rowVal_add P0 (S.sumReps L)]
    rw [S.rowVal_add P F, S.rowVal_add P G] at hPe
    rcases List.mem_cons.mp hP with rfl | hP'
    · rw [add_comm (S.rowVal P x) (S.rowVal (S.sumReps L) x), add_assoc, add_assoc, hPe]
    · have ih := rowVal_sumReps_add F G x L ⟨P, hP', by rw [S.rowVal_add P F, S.rowVal_add P G]; exact hPe⟩
      rw [S.rowVal_add (S.sumReps L) F, S.rowVal_add (S.sumReps L) G] at ih
      rw [add_assoc, add_assoc, ih]

/-- Equivalent rows give equal values (the converse direction of the bridge). -/
theorem rowValue_eq_of_rowsEquivalent {k : ℕ} (F H : S.Rep n k) (x : Fin (n+1) → VFType (M := M))
    (h : GammaRowsEquivalent S.hc S.codeContext S.base F.gamma H.gamma x) :
    S.rowValue F x = S.rowValue H x := by
  rw [rowValue_eq_rowLift, rowValue_eq_rowLift]
  exact congrArg (S.rowLift x) ((gammaVolumeBlowupClass_eq_iff S.hc _ _).mpr h)

end Setting

/-- Padding by a central element. -/
theorem pad_eq {R : Type*} [Semiring R] (p c z a : R) (hp : ∀ y, Commute y p)
    {d1 m d2 N M' N' : ℕ} (h1 : d1 + m = M') (h2 : d2 + N = N') :
    p ^ d1 * (c ^ d2 * z) + p ^ M' * (c ^ N' * a) = p ^ d1 * (c ^ d2 * (z + p ^ m * (c ^ N * a))) := by
  subst h1 h2
  rw [mul_add, mul_add]
  congr 1
  have hc : Commute (c ^ d2) (p ^ m) := (hp c).pow_pow d2 m
  rw [pow_add, pow_add]
  calc p ^ d1 * p ^ m * (c ^ d2 * c ^ N * a) = p ^ d1 * ((p ^ m * c ^ d2) * (c ^ N * a)) := by
        simp only [mul_assoc]
    _ = p ^ d1 * ((c ^ d2 * p ^ m) * (c ^ N * a)) := by rw [hc.eq]
    _ = p ^ d1 * (c ^ d2 * (p ^ m * (c ^ N * a))) := by simp only [mul_assoc]

namespace Setting

variable (S : Setting M) {n : ℕ}

/-- **Lemma A**. Two representatives of the same degree whose values agree in `KRC_x` at
every point `x` generic over the base have the same integral in `KRC`. -/
theorem lemmaA {k : ℕ} (F G : S.Rep n k)
    (h : ∀ x : Fin (n+1) → VFType (M := M), AlgebraicIndependent (vfParameterField S.base.real) x →
      S.krcValue F x = S.krcValue G x) :
    S.integralKRC F = S.integralKRC G := by
  classical
  -- the representatives `schemaRep σ + [1]₁ᵐ𝐜₀ᴺ·F` and `schemaRep σ + [1]₁ᵐ𝐜₀ᴺ·G`
  let Lp : (N m a : ℕ) → GammaRVVolumeSchema S.base (n+1) a (degIter m (degIter N k)) (fun _ => .vf) →
      S.Rep n (degIter m (degIter N k)) :=
    fun N m _ σ => (S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N F))
  let Rp : (N m a : ℕ) → GammaRVVolumeSchema S.base (n+1) a (degIter m (degIter N k)) (fun _ => .vf) →
      S.Rep n (degIter m (degIter N k)) :=
    fun N m _ σ => (S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N G))
  let I := Σ (N : ℕ) (m : ℕ) (a : ℕ)
    (σ : GammaRVVolumeSchema S.base (n+1) a (degIter m (degIter N k)) (fun _ => .vf)),
      GammaVolumeCommonSchema (RowSchemas.rowSchema S.hc S.C S.Ξ S.hΞ (Lp N m a σ))
        (RowSchemas.rowSchema S.hc S.C S.Ξ S.hΞ (Rp N m a σ))
  let valid : I → Set (Fin (n+1) → M) := fun i => {z | i.2.2.2.2.valid z}
  have hvalid : ∀ i, DefinableOverBase S.base (fun _ => .vf) (valid i) :=
    fun i => i.2.2.2.2.valid_definable S.hc
  -- every generic point is covered
  have hcover : ∀ x : Fin (n+1) → VFType (M := M),
      AlgebraicIndependent (vfParameterField S.base.real) x → ∃ i, vfValues x ∈ valid i := by
    intro x hx
    obtain ⟨N, m, c, hc⟩ := S.pointwise_witness F G x (h x hx)
    obtain ⟨W, rfl⟩ := HK.gammaNamedRVClass_surjective (S.extendVF x).hc (S.extendVF x).C
      (S.extendVF x).Ξ (S.extendVF x).hΞ _ c
    obtain ⟨a, σ, _, hσ⟩ := S.witness_realized x W
    have hrow : S.rowValue (Lp N m a σ) x = S.rowValue (Rp N m a σ) x := by
      change S.rowValue ((S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N F))) x =
        S.rowValue ((S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N G))) x
      rw [rowValue_add, rowValue_add, ← hσ]
      exact hc
    obtain ⟨W', hW'⟩ := RowSchemas.common_of_rowsEquivalent S.hc S.C S.Ξ S.hΞ _ _ x
      (S.rowsEquivalent_of_rowValue_eq _ _ x hrow)
    exact ⟨⟨N, m, a, σ, W'⟩, hW'⟩
  -- compactness
  obtain ⟨J, hJ⟩ := gamma_finite_witnesses_at_generic_points S.base S.C.uncountable.le S.C.saturated
    S.C.small S.hΞ valid hvalid hcover
  let N' := J.sup (fun i => i.1)
  let M' := J.sup (fun i => i.2.1)
  have hdeg : ∀ i ∈ J, degIter (M' - i.2.1) (degIter (N' - i.1) (degIter i.2.1 (degIter i.1 k))) =
      degIter M' (degIter N' k) := by
    intro i hi
    have h1 : i.1 ≤ N' := Finset.le_sup (f := fun i : I => i.1) hi
    have h2 : i.2.1 ≤ M' := Finset.le_sup (f := fun i : I => i.2.1) hi
    simp only [degIter_eq]
    omega
  let piece : J → S.Rep n (degIter M' (degIter N' k)) := fun i =>
    S.reindexRep (hdeg i.1 i.2) (S.iterP (M' - i.1.2.1) (S.iterC (N' - i.1.1) (S.schemaRep i.1.2.2.2.1)))
  let Z := S.sumReps (J.attach.toList.map piece)
  -- the values of `Z + [1]₁^{M'}𝐜₀^{N'}·F` and `Z + [1]₁^{M'}𝐜₀^{N'}·G` agree at generic points
  have hZ : ∀ x : Fin (n+1) → VFType (M := M), AlgebraicIndependent (vfParameterField S.base.real) x →
      S.rowVal (Z.add S.C S.Ξ S.hΞ (S.iterP M' (S.iterC N' F))) x =
        S.rowVal (Z.add S.C S.Ξ S.hΞ (S.iterP M' (S.iterC N' G))) x := by
    intro x hx
    obtain ⟨i, hiJ, hi⟩ := hJ x hx
    apply S.rowVal_sumReps_add _ _ x
    refine ⟨piece ⟨i, hiJ⟩, List.mem_map.mpr ⟨⟨i, hiJ⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, ?_⟩
    have heq := RowSchemas.rowsEquivalent_of_common S.hc S.C S.Ξ S.hΞ _ _ x i.2.2.2.2 hi
    have hv := congrArg (DirectSum.of (S.extendVF x).RVClasses (degIter i.2.1 (degIter i.1 k) + 1))
      (S.rowValue_eq_of_rowsEquivalent _ _ x heq)
    change S.rowVal ((S.schemaRep i.2.2.2.1).add S.C S.Ξ S.hΞ (S.iterP i.2.1 (S.iterC i.1 F))) x =
      S.rowVal ((S.schemaRep i.2.2.2.1).add S.C S.Ξ S.hΞ (S.iterP i.2.1 (S.iterC i.1 G))) x at hv
    rw [rowVal_add, rowVal_add, rowVal_iterP, rowVal_iterC, rowVal_iterP, rowVal_iterC] at hv
    have h1 : (M' - i.2.1) + i.2.1 = M' := by
      have := Finset.le_sup (f := fun i : I => i.2.1) hiJ; omega
    have h2 : (N' - i.1) + i.1 = N' := by
      have := Finset.le_sup (f := fun i : I => i.1) hiJ; omega
    rw [rowVal_add, rowVal_add, rowVal_reindex, rowVal_iterP, rowVal_iterC, rowVal_iterP, rowVal_iterC,
      rowVal_iterP, rowVal_iterC,
      pad_eq _ _ _ _ (S.extendVF x).point_commutes h1 h2,
      pad_eq _ _ _ _ (S.extendVF x).point_commutes h1 h2, hv]
  -- cancel
  have h1 := S.integralKRC_eq_of_common_summand _ _ Z hZ
  rw [integralKRC_iterP, integralKRC_iterC, integralKRC_iterP, integralKRC_iterC] at h1
  have hu : IsUnit (S.qInv ^ M' * S.q ^ N') :=
    ((Units.isUnit ((KRCRing.qUnit _ _ _)⁻¹) : IsUnit S.qInv).pow M').mul ((S.q_isUnit).pow N')
  rw [← mul_assoc, ← mul_assoc] at h1
  exact hu.mul_left_cancel h1

end Setting

end FourierSection2
