import FourierSection2.Functions
import FourierSection2.Supports
import IntegrationSection6.GammaWitnessUniformity

/-!
# Equality of values is witnessed by definable conditions

For two representatives over `S`, the set of points `x ∈ VF^{n+1}` at which their values agree in
`KRC_x` is a union of `S`-definable sets, each of which consists of points where they agree:

* homogeneous representatives `F`, `G` (`krcValue_eq_iff_eqWitness`): an index is
  `(N, m, σ, W)` with `σ` a volume schema over the base and `W` a common schema of the row schemata
  of `schemaRep σ + [1]₁ᵐ𝐜₀ᴺ·F` and `schemaRep σ + [1]₁ᵐ𝐜₀ᴺ·G`; the condition "`W` is valid at `x`" is
  definable over the base. This is the pointwise half of Section 2's proof of Lemma A
  (`pointwise_witness`, `witness_realized`, `common_of_rowsEquivalent`), which holds at every point,
  together with its converse (`rowsEquivalent_of_common`, cancellation in `KRC_x`).
* representatives and functions (`frep_value_eq_iff_valid`, `fn_value_eq_iff_valid`): split into the two
  parities (`KRC = T₀ ⊕ T₀ √u`).

**Compactness** (`fn_eq_on_definable_base`): if the values agree on a set `A` definable over a small base
`B ⊇ S`, then they agree on an `S`-definable set containing the `VF`-points of `A`
(`gamma_finite_witnesses`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {n : ℕ}

/-! ### Homogeneous representatives -/

/-- The witness indices for the equality of the values of `F` and `G`. -/
def EqWitness {k : ℕ} (F G : S.Rep n k) : Type :=
  Σ (N : ℕ) (m : ℕ) (a : ℕ) (σ : GammaRVVolumeSchema S.base (n+1) a (degIter m (degIter N k)) (fun _ => .vf)),
    GammaVolumeCommonSchema
      (RowSchemas.rowSchema S.hc S.C S.Ξ S.hΞ ((S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N F))))
      (RowSchemas.rowSchema S.hc S.C S.Ξ S.hΞ ((S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N G))))

variable {S}

/-- The points at which a witness is valid. -/
def EqWitness.valid {k : ℕ} {F G : S.Rep n k} (i : EqWitness S F G) : Set (Fin (n+1) → M) :=
  {z | i.2.2.2.2.valid z}

theorem EqWitness.valid_definable {k : ℕ} {F G : S.Rep n k} (i : EqWitness S F G) :
    DefinableOverBase S.base (fun _ => .vf) i.valid :=
  i.2.2.2.2.valid_definable S.hc

/-- **The values of two homogeneous representatives agree at `x` iff some witness is valid at
`x`.** -/
theorem krcValue_eq_iff_eqWitness {k : ℕ} (F G : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    S.krcValue F x = S.krcValue G x ↔ ∃ i : EqWitness S F G, vfValues x ∈ i.valid := by
  constructor
  · intro h
    obtain ⟨N, m, c, hc⟩ := S.pointwise_witness F G x h
    obtain ⟨W, rfl⟩ := HK.gammaNamedRVClass_surjective (S.extendVF x).hc (S.extendVF x).C
      (S.extendVF x).Ξ (S.extendVF x).hΞ _ c
    obtain ⟨a, σ, _, hσ⟩ := S.witness_realized x W
    have hrow : S.rowValue ((S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N F))) x =
        S.rowValue ((S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N G))) x := by
      rw [rowValue_add, rowValue_add, ← hσ]
      exact hc
    obtain ⟨W', hW'⟩ := RowSchemas.common_of_rowsEquivalent S.hc S.C S.Ξ S.hΞ _ _ x
      (S.rowsEquivalent_of_rowValue_eq _ _ x hrow)
    exact ⟨⟨N, m, a, σ, W'⟩, hW'⟩
  · rintro ⟨⟨N, m, a, σ, W⟩, hW⟩
    have heq := RowSchemas.rowsEquivalent_of_common S.hc S.C S.Ξ S.hΞ _ _ x W hW
    have hv := S.rowValue_eq_of_rowsEquivalent _ _ x heq
    rw [rowValue_add, rowValue_add] at hv
    have hk := congrArg ((S.extendVF x).krcOf (degIter m (degIter N k) + 1)) hv
    rw [krcOf_add, krcOf_add] at hk
    have hk' := add_left_cancel hk
    change S.krcValue (S.iterP m (S.iterC N F)) x = S.krcValue (S.iterP m (S.iterC N G)) x at hk'
    rw [krcValue_iterP, krcValue_iterC, krcValue_iterP, krcValue_iterC, ← mul_assoc, ← mul_assoc] at hk'
    have hu : IsUnit ((S.extendVF x).qInv ^ m * (S.extendVF x).q ^ N) :=
      ((Units.isUnit ((KRCRing.qUnit _ _ _)⁻¹) : IsUnit (S.extendVF x).qInv).pow m).mul
        (((S.extendVF x).q_isUnit).pow N)
    exact hu.mul_left_cancel hk'

/-! ### Representatives and functions -/

/-- **The values of two representatives agree exactly on a union of `S`-definable sets.** -/
theorem frep_value_eq_iff_valid (P Q : S.FRep n) :
    ∃ (I : Type) (valid : I → Set (Fin (n+1) → M)),
      (∀ i, DefinableOverBase S.base (fun _ => .vf) (valid i)) ∧
      ∀ x : Fin (n+1) → VFType (M := M), P.value x = Q.value x ↔ ∃ i, vfValues x ∈ valid i := by
  let L₁ := P.pos ++ Q.neg
  let L₂ := Q.pos ++ P.neg
  let K := ((L₁ ++ L₂).map (fun F => F.1)).foldr max 0
  have hK : ∀ F ∈ L₁ ++ L₂, F.1 ≤ K := fun F hF => le_foldr_max (List.mem_map_of_mem hF)
  have h₁ : ∀ F ∈ L₁, F.1 ≤ K := fun F hF => hK F (List.mem_append_left _ hF)
  have h₂ : ∀ F ∈ L₂, F.1 ≤ K := fun F hF => hK F (List.mem_append_right _ hF)
  let E₁ := S.evenPart K L₁ h₁
  let E₂ := S.evenPart K L₂ h₂
  let O₁ := S.oddPart K L₁ h₁
  let O₂ := S.oddPart K L₂ h₂
  refine ⟨EqWitness S E₁ E₂ × EqWitness S O₁ O₂, fun i => i.1.valid ∩ i.2.valid,
    fun i => i.1.valid_definable.inter i.2.valid_definable, fun x => ?_⟩
  have hPQ : P.value x = Q.value x ↔ S.listValue L₁ x = S.listValue L₂ x := by
    simp only [FRep.value, L₁, L₂, listValue, List.map_append, List.sum_append]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  rw [hPQ, ← S.parts_value K x L₁ h₁, ← S.parts_value K x L₂ h₂]
  constructor
  · intro hv
    obtain ⟨he, ho⟩ := KRCRing.ofDegree_parity (K+1) hv
    obtain ⟨i, hi⟩ := (krcValue_eq_iff_eqWitness E₁ E₂ x).mp he
    obtain ⟨j, hj⟩ := (krcValue_eq_iff_eqWitness O₁ O₂ x).mp ho
    exact ⟨(i, j), hi, hj⟩
  · rintro ⟨⟨i, j⟩, hi, hj⟩
    rw [(krcValue_eq_iff_eqWitness E₁ E₂ x).mpr ⟨i, hi⟩, (krcValue_eq_iff_eqWitness O₁ O₂ x).mpr ⟨j, hj⟩]

/-- **The values of two functions in `fn(VF^{n+1}, KRC)` agree exactly on a union of `S`-definable
sets.** -/
theorem fn_value_eq_iff_valid (f g : S.Fn n) :
    ∃ (I : Type) (valid : I → Set (Fin (n+1) → M)),
      (∀ i, DefinableOverBase S.base (fun _ => .vf) (valid i)) ∧
      ∀ x : Fin (n+1) → VFType (M := M), f.value x = g.value x ↔ ∃ i, vfValues x ∈ valid i := by
  obtain ⟨I, valid, hdef, hiff⟩ := frep_value_eq_iff_valid f.out g.out
  refine ⟨I, valid, hdef, fun x => ?_⟩
  have hf : f.value x = f.out.value x := by
    conv_lhs => rw [← Quotient.out_eq f]
    rfl
  have hg : g.value x = g.out.value x := by
    conv_lhs => rw [← Quotient.out_eq g]
    rfl
  rw [hf, hg]
  exact hiff x

/-! ### Compactness -/

/-- **Equality on a definable set is witnessed over `S`**: if the values of `f` and `g` agree at
the `VF`-points of a set `A` definable over a small base `B ⊇ S`, they agree on an `S`-definable set
containing those points. -/
theorem fn_eq_on_definable_base (f g : S.Fn n) {B : Base (M := M)} (hBr : S.base.real ⊆ B.real)
    (hBg : S.base.gamma ⊆ B.gamma) (hsr : Cardinal.mk B.real < S.C.κ) (hsg : Cardinal.mk B.gamma < S.C.κ)
    (A : Set (Fin (n+1) → M)) (hA : DefinableOverBase B (fun _ => .vf) A)
    (hAeq : ∀ x : Fin (n+1) → VFType (M := M), vfValues x ∈ A → f.value x = g.value x) :
    ∃ E : Set (Fin (n+1) → M), DefinableOverBase S.base (fun _ => .vf) E ∧
      (∀ x : Fin (n+1) → VFType (M := M), vfValues x ∈ A → vfValues x ∈ E) ∧
      ∀ x : Fin (n+1) → VFType (M := M), vfValues x ∈ E → f.value x = g.value x := by
  obtain ⟨I, valid, hdef, hiff⟩ := fn_value_eq_iff_valid f g
  let A' := A ∩ sortedUniverse (fun _ : Fin (n+1) => SortTag.vf)
  have hA' : DefinableOverBase B (fun _ => .vf) A' :=
    hA.inter (real_definableOverBase B _ _ (sortedUniverse_definable B.real _))
  have hcover : ∀ z ∈ A', ∃ i, z ∈ valid i := by
    rintro z ⟨hzA, hz⟩
    let x : Fin (n+1) → VFType (M := M) := fun j => ⟨z j, hz j⟩
    have hxz : vfValues x = z := rfl
    exact (hiff x).mp (hAeq x (hxz ▸ hzA))
  obtain ⟨J, hJ⟩ := gamma_finite_witnesses S.C.uncountable.le S.C.saturated hsr hsg
    (fun _ => .vf) A' hA' valid (fun i => (hdef i).mono hBr hBg) hcover
  refine ⟨⋃ i ∈ J, valid i, DefinableOverBase.finite_iUnion J valid (fun i _ => hdef i), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := hJ (vfValues x) ⟨hx, fun j => (x j).property⟩
    exact Set.mem_biUnion hi hxi
  · intro x hx
    obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact (hiff x).mpr ⟨i, hxi⟩

end FourierSection3
