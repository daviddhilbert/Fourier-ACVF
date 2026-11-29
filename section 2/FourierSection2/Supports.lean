import FourierSection2.Convolution
import FourierSection2.GammaSubgroup

/-!
# Supports of functions in `fn(VFⁿ⁺¹, KRC)`

The support `supp f = {x : f(x) ≠ 0}` is in general not definable, but:

* **Its complement is a union of definable sets** (`Fn.exists_definable_zero_set`): if
  `f(x) = 0` in `KRC_x`, then `f` vanishes on a set definable over `S` that contains `x`. This is
  the pointwise step of Lemma A made uniform: the witness of `f(x) = 0` is a common schema of
  two representatives, and its validity is a definable condition (`krcValue_eq_uniform`).
* **Bounded supports** (`Fn.exists_closedPolydisc_of_boundedSupport`): if the values of the
  coordinates of the points of `supp f` are bounded below in `Γ`, then `f` vanishes outside a
  closed polydisc `{x : v(xᵢ) ≥ c}` with `c ∈ Γ(S)`, hence outside `𝔬(0, γ)` for all `γ < c`
  (`Fn.exists_openPolydisc_of_boundedSupport`), and in particular outside `𝔬(0, γ)` for some
  `γ ∈ Γ(S)`, the paper's form (`Fn.exists_openPolydisc_mem_of_boundedSupport`, since `Γ(S)` is a
  subgroup of `Γ`, `GammaSubgroup.lean`). Compactness is upstream
  `gamma_finite_witnesses` over `S` with the lower bound `β` added; o-minimality of `Γ` is
  special-transformations' `gamma_canonical_endpoint_exists`; the greatest lower bound is
  definable by `greatestCodes_definable_base` (the dual of upstream `leastCodes_definable_base`).
* **`fn^b(VFⁿ⁺¹, KRC)`** (`Fn.boundedSubmodule`), a `KRC`-submodule closed under convolution
  (`Fn.HasBoundedSupport.conv`, Conv. 2.17: the group operation of `VFⁿ⁺¹` is bounded), by the
  ultrametric inequality (acvf_qe `rv_ultrametric`) and the vanishing of iterated head integrals
  (`headIntegralIter_vanish`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M) {n : ℕ}

theorem krcValue_iterC (x : Fin (n+1) → VFType (M := M)) :
    ∀ (N : ℕ) {k : ℕ} (F : S.Rep n k), S.krcValue (S.iterC N F) x = (S.extendVF x).q ^ N * S.krcValue F x
  | 0, _, F => by rw [pow_zero, one_mul]; rfl
  | N+1, _, F => by
    show S.krcValue (S.mulC (S.iterC N F)) x = _
    rw [krcValue_mulC, krcValue_iterC x N F, pow_succ, mul_comm _ (S.extendVF x).q, mul_assoc]

theorem krcValue_iterP (x : Fin (n+1) → VFType (M := M)) :
    ∀ (m : ℕ) {k : ℕ} (F : S.Rep n k), S.krcValue (S.iterP m F) x = (S.extendVF x).qInv ^ m * S.krcValue F x
  | 0, _, F => by rw [pow_zero, one_mul]; rfl
  | m+1, _, F => by
    show S.krcValue (S.mulP (S.iterP m F)) x = _
    rw [krcValue_mulP, krcValue_iterP x m F, pow_succ, mul_comm _ (S.extendVF x).qInv, mul_assoc]

/-- **Lemma A, the pointwise step made uniform.** If two representatives of the same degree have
the same value at `x`, they have the same value on a set definable over `S` containing `x`. -/
theorem krcValue_eq_uniform {k : ℕ} (F G : S.Rep n k) (x : Fin (n+1) → VFType (M := M))
    (h : S.krcValue F x = S.krcValue G x) :
    ∃ D : Set (Fin (n+1) → M), DefinableOverBase S.base (fun _ => .vf) D ∧ vfValues x ∈ D ∧
      ∀ y : Fin (n+1) → VFType (M := M), vfValues y ∈ D → S.krcValue F y = S.krcValue G y := by
  obtain ⟨N, m, c, hc⟩ := S.pointwise_witness F G x h
  obtain ⟨W, rfl⟩ := HK.gammaNamedRVClass_surjective (S.extendVF x).hc (S.extendVF x).C
    (S.extendVF x).Ξ (S.extendVF x).hΞ _ c
  obtain ⟨a, σ, _, hσ⟩ := S.witness_realized x W
  let L := (S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N F))
  let R := (S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N G))
  have hrow : S.rowValue L x = S.rowValue R x := by
    change S.rowValue ((S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N F))) x =
      S.rowValue ((S.schemaRep σ).add S.C S.Ξ S.hΞ (S.iterP m (S.iterC N G))) x
    rw [rowValue_add, rowValue_add, ← hσ]
    exact hc
  obtain ⟨W', hW'⟩ := RowSchemas.common_of_rowsEquivalent S.hc S.C S.Ξ S.hΞ _ _ x
    (S.rowsEquivalent_of_rowValue_eq _ _ x hrow)
  refine ⟨{z | W'.valid z}, W'.valid_definable S.hc, hW', fun y hy => ?_⟩
  have heq := RowSchemas.rowsEquivalent_of_common S.hc S.C S.Ξ S.hΞ _ _ y W' hy
  have hk := congrArg ((S.extendVF y).krcOf _) (S.rowValue_eq_of_rowsEquivalent _ _ y heq)
  change S.krcValue L y = S.krcValue R y at hk
  rw [krcValue_add, krcValue_add] at hk
  have hk' := add_left_cancel hk
  rw [krcValue_iterP, krcValue_iterC, krcValue_iterP, krcValue_iterC, ← mul_assoc, ← mul_assoc] at hk'
  have hu : IsUnit ((S.extendVF y).qInv ^ m * (S.extendVF y).q ^ N) :=
    ((Units.isUnit ((KRCRing.qUnit _ _ _)⁻¹) : IsUnit (S.extendVF y).qInv).pow m).mul
      (((S.extendVF y).q_isUnit).pow N)
  exact hu.mul_left_cancel hk'

/-- The uniform step for lists of terms of any degrees. -/
theorem listValue_eq_uniform (L₁ L₂ : List (S.AnyRep n)) (x : Fin (n+1) → VFType (M := M))
    (h : S.listValue L₁ x = S.listValue L₂ x) :
    ∃ D : Set (Fin (n+1) → M), DefinableOverBase S.base (fun _ => .vf) D ∧ vfValues x ∈ D ∧
      ∀ y : Fin (n+1) → VFType (M := M), vfValues y ∈ D → S.listValue L₁ y = S.listValue L₂ y := by
  let K := ((L₁ ++ L₂).map (fun F => F.1)).foldr max 0
  have hK : ∀ F ∈ L₁ ++ L₂, F.1 ≤ K := fun F hF => le_foldr_max (List.mem_map_of_mem hF)
  have h₁ : ∀ F ∈ L₁, F.1 ≤ K := fun F hF => hK F (List.mem_append_left _ hF)
  have h₂ : ∀ F ∈ L₂, F.1 ≤ K := fun F hF => hK F (List.mem_append_right _ hF)
  have hv := (S.parts_value K x L₁ h₁).trans (h.trans (S.parts_value K x L₂ h₂).symm)
  obtain ⟨hE, hO⟩ := KRCRing.ofDegree_parity (K+1) hv
  obtain ⟨D₁, hD₁, hx₁, h₁'⟩ := S.krcValue_eq_uniform _ _ x hE
  obtain ⟨D₂, hD₂, hx₂, h₂'⟩ := S.krcValue_eq_uniform _ _ x hO
  refine ⟨D₁ ∩ D₂, hD₁.inter hD₂, ⟨hx₁, hx₂⟩, fun y hy => ?_⟩
  rw [← S.parts_value K y L₁ h₁, ← S.parts_value K y L₂ h₂, h₁' y hy.1, h₂' y hy.2]

theorem listValue_append (L₁ L₂ : List (S.AnyRep n)) (x : Fin (n+1) → VFType (M := M)) :
    S.listValue (L₁ ++ L₂) x = S.listValue L₁ x + S.listValue L₂ x := by
  simp only [listValue, List.map_append, List.sum_append]

namespace FRep

variable {S}

/-- The uniform step for signed sums of representatives. -/
theorem value_eq_uniform (P Q : S.FRep n) (x : Fin (n+1) → VFType (M := M)) (h : P.value x = Q.value x) :
    ∃ D : Set (Fin (n+1) → M), DefinableOverBase S.base (fun _ => .vf) D ∧ vfValues x ∈ D ∧
      ∀ y : Fin (n+1) → VFType (M := M), vfValues y ∈ D → P.value y = Q.value y := by
  have hl : S.listValue (P.pos ++ Q.neg) x = S.listValue (Q.pos ++ P.neg) x := by
    rw [listValue_append, listValue_append]
    simp only [value] at h
    linear_combination h
  obtain ⟨D, hD, hx, hDy⟩ := S.listValue_eq_uniform _ _ x hl
  refine ⟨D, hD, hx, fun y hy => ?_⟩
  have hl' := hDy y hy
  rw [listValue_append, listValue_append] at hl'
  simp only [value]
  linear_combination hl'

end FRep

/-! ### The greatest element of a definable set of values -/

/-- The codes `t` with `¬ (u ≤ t)` for some `u ∈ U` (the dual of upstream `badLower`). -/
def badUpper (U : Set M) : Set M := {t | iRV t ∧ ∃ u ∈ U, ¬ iLe u t}

theorem badUpper_definable_base (B : Base (M := M)) (U : Set M) (hU : DefinableAtBase B .rv U) :
    DefinableAtBase B .rv (badUpper U) := by
  have hU2 := DefinableOverBase.preimage_real hU (fun _ : Fin 2 => .rv) (fun _ : Fin 1 => (1 : Fin 2))
  have hR := (real_definableOverBase B _ _ (not_le_pair_definable B.real)).preimage_real
    (fun _ : Fin 2 => .rv) ![1, 0]
  have hp := (hU2.inter hR).image_real (fun _ : Fin 1 => (0 : Fin 2))
  change DefinableOverBase B (fun _ : Fin 1 => .rv) {z | z 0 ∈ badUpper U}
  convert hp using 1
  all_goals try rfl
  ext z
  constructor
  · rintro ⟨hz, u, hu, hn⟩
    have hs : ∀ i, iRV ((![z 0, u] : Fin 2 → M) i) := by
      intro i; fin_cases i
      · exact hz
      · exact DefinableAtBase.proper hU u hu
    refine ⟨![z 0, u], ⟨⟨hu, hs⟩, ⟨⟨fun i => by fin_cases i <;> [exact hs 1; exact hs 0], hn⟩, hs⟩⟩, ?_⟩
    funext i
    fin_cases i
    rfl
  · rintro ⟨w, ⟨⟨hu, hs⟩, ⟨_, hn⟩, _⟩, he⟩
    have hz : w 0 = z 0 := congrFun he 0
    show z 0 ∈ badUpper U
    rw [← hz]
    exact ⟨hs 0, w 1, hu, hn⟩

/-- The greatest codes of `U`. -/
def greatestCodes (U : Set M) : Set M := {t | t ∈ U ∧ ∀ u ∈ U, iLe u t}

theorem greatestCodes_definable_base (B : Base (M := M)) (U : Set M)
    (hU : DefinableAtBase B .rv U) : DefinableAtBase B .rv (greatestCodes U) := by
  have h := DefinableOverBase.inter hU (DefinableOverBase.compl (badUpper_definable_base B U hU))
  change DefinableOverBase B (fun _ : Fin 1 => .rv) {z | z 0 ∈ greatestCodes U}
  convert h using 1
  ext z
  change (z 0 ∈ U ∧ ∀ u ∈ U, iLe u (z 0)) ↔
    z 0 ∈ U ∧ ((∀ i : Fin 1, sortEval SortTag.rv (z i)) ∧ z 0 ∉ badUpper U)
  constructor
  · rintro ⟨hz, hle⟩
    refine ⟨hz, ?_, ?_⟩
    · intro i; fin_cases i; exact DefinableAtBase.proper hU (z 0) hz
    · rintro ⟨_, u, hu, hn⟩
      exact hn (hle u hu)
  · rintro ⟨hz, hzs, hn⟩
    refine ⟨hz, fun u hu => ?_⟩
    by_contra hnot
    exact hn ⟨hzs 0, u, hu, hnot⟩

theorem mem_gammaPullback_singleton {u : M} {β : Values.Gamma (M := M)} :
    u ∈ Values.gammaPullback {β} ↔ ∃ h : NonzeroRV u, Values.vrv ⟨u, h.1⟩ = β.val := by
  constructor
  · rintro ⟨hRV, h0, hβ⟩
    exact ⟨⟨hRV, h0⟩, congrArg Subtype.val hβ⟩
  · rintro ⟨⟨hRV, h0⟩, he⟩
    exact ⟨hRV, h0, Subtype.ext he⟩

theorem exists_code (γ : Values.Gamma (M := M)) :
    ∃ u : M, ∃ h : NonzeroRV u, Values.vrv ⟨u, h.1⟩ = γ.val := by
  obtain ⟨a, ha, he⟩ := EndpointLogic.codeValue_surjective γ
  have hmem : a ∈ Values.gammaPullback {γ} := (gammaPullback_mem_codeValue_iff {γ} a ha).mpr he
  obtain ⟨h, hv⟩ := mem_gammaPullback_singleton.mp hmem
  exact ⟨a, h, hv⟩

/-- `v(0) = ∞` lies above every value. -/
theorem le_vrv_zero (γ : Values.Gamma (M := M)) (y : VFType (M := M)) (hy : y = 0) :
    γ.val ≤ Values.vrv (CanonicalRV.encodedRv y) := by
  subst hy
  rw [Values.vf_value_zero, ← Values.infinity_eq_zero]
  exact Values.le_infinity _

/-- `x` lies in the open polydisc `𝔬(0, γ) = {x : v(xᵢ) > γ for all i}`. -/
def InOpenPolydisc (γ : Values.Gamma (M := M)) (x : Fin (n+1) → VFType (M := M)) : Prop :=
  ∀ i, γ.val < Values.vrv (CanonicalRV.encodedRv (x i))

/-- `x` lies in the closed polydisc `{x : v(xᵢ) ≥ γ for all i}`. -/
def InClosedPolydisc (γ : Values.Gamma (M := M)) (x : Fin (n+1) → VFType (M := M)) : Prop :=
  ∀ i, γ.val ≤ Values.vrv (CanonicalRV.encodedRv (x i))

/-! ### Two definable sets -/

open SpecialTransformations.Section5 (rvCode rvCode_eq rvCode_definable rawProj) in
/-- The points one of whose coordinates has value `< β`. -/
def lowSet (n : ℕ) (β : Values.Gamma (M := M)) : Set (Fin (n+1) → M) :=
  ⋃ i ∈ (Finset.univ : Finset (Fin (n+1))),
    {z | (![rvCode (z i)] : Fin 1 → M) ∈ {y : Fin 1 → M | y 0 ∈ badUpper (Values.gammaPullback {β})} ∧
      z ∈ sortedUniverse (fun _ : Fin (n+1) => SortTag.vf)}

open SpecialTransformations.Section5 (rvCode rvCode_eq rvCode_definable rawProj) in
theorem lowSet_definable (B : Base (M := M)) (β : Values.Gamma (M := M)) (hβ : β ∈ B.gamma) :
    DefinableOverBase B (fun _ => .vf) (lowSet n β) := by
  have hP : DefinableAtBase B .rv (badUpper (Values.gammaPullback {β})) :=
    badUpper_definable_base B _ (gamma_name_definable B β hβ)
  apply DefinableOverBase.finite_iUnion
  intro i _
  exact DefinableOverBase.preimage_real_map hP (fun _ => .vf) (fun z => ![rvCode (z i)])
    (fun j => by fin_cases j; exact rvCode_definable B.real i)

open SpecialTransformations.Section5 (rvCode rvCode_eq rvCode_definable rawProj) in
theorem vfValues_mem_lowSet (β : Values.Gamma (M := M)) (x : Fin (n+1) → VFType (M := M)) :
    vfValues x ∈ lowSet n β ↔ ¬ InClosedPolydisc β x := by
  have hcode : ∀ i, rvCode (vfValues x i) = (CanonicalRV.encodedRv (x i)).val :=
    fun i => rvCode_eq _ (x i).property
  simp only [lowSet, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq,
    InClosedPolydisc, not_forall]
  constructor
  · rintro ⟨i, ⟨_, u, hu, hn⟩, _⟩
    refine ⟨i, fun hle => hn ?_⟩
    obtain ⟨h, hv⟩ := mem_gammaPullback_singleton.mp hu
    have := (Values.vrv_le_iff ⟨u, h.1⟩ (CanonicalRV.encodedRv (x i))).mp (hv ▸ hle)
    simpa only [Matrix.cons_val_fin_one, hcode] using this
  · rintro ⟨i, hi⟩
    obtain ⟨u, h, hv⟩ := exists_code β
    refine ⟨i, ⟨?_, u, mem_gammaPullback_singleton.mpr ⟨h, hv⟩, fun hle => hi ?_⟩, fun j => (x j).property⟩
    · simp only [Matrix.cons_val_fin_one, hcode]
      exact (CanonicalRV.encodedRv (x i)).property
    · rw [← hv]
      apply (Values.vrv_le_iff ⟨u, h.1⟩ (CanonicalRV.encodedRv (x i))).mpr
      simpa only [Matrix.cons_val_fin_one, hcode] using hle

theorem mem_lowSet_vf (β : Values.Gamma (M := M)) {z : Fin (n+1) → M} (hz : z ∈ lowSet n β) :
    ∀ i, iVF (z i) := by
  simp only [lowSet, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq] at hz
  obtain ⟨_, _, hs⟩ := hz
  exact hs

open SpecialTransformations.Section5 (rvCode rvCode_eq rvCode_definable rawProj) in
/-- The codes lying below the values of all coordinates of all points of `E`. -/
def lowerCodes (E : Set (Fin (n+1) → M)) : Set M :=
  {t | iRV t ∧ ∀ z ∈ E, ∀ i, iLe t (rvCode (z i))}

open SpecialTransformations.Section5 (rvCode rvCode_eq rvCode_definable rawProj) in
theorem lowerCodes_definable (B : Base (M := M)) (E : Set (Fin (n+1) → M))
    (hE : DefinableOverBase B (fun _ => .vf) E) : DefinableAtBase B .rv (lowerCodes E) := by
  let sw : Fin (n+1+1) → SortTag := Fin.snoc (fun _ : Fin (n+1) => SortTag.vf) SortTag.rv
  have hE' := hE.preimage_real sw Fin.castSucc
  have hNL := real_definableOverBase B _ _ (not_le_pair_definable B.real)
  let G : Fin (n+1) → (Fin (n+1+1) → M) → (Fin 2 → M) :=
    fun i w => ![w (Fin.last (n+1)), rvCode (w (Fin.castSucc i))]
  have hBad := DefinableOverBase.finite_iUnion (B := B) (sn := sw) Finset.univ
    (fun i => {w | G i w ∈ {z : Fin 2 → M | (∀ i, iRV (z i)) ∧ ¬ iLe (z 0) (z 1)} ∧ w ∈ sortedUniverse sw})
    (fun i _ => DefinableOverBase.preimage_real_map hNL sw (G i) (fun j => by
      fin_cases j
      · exact rawProj B.real (Fin.last (n+1))
      · exact rvCode_definable B.real (Fin.castSucc i)))
  have hImg := (hE'.inter hBad).image_real (fun _ : Fin 1 => Fin.last (n+1))
  have hsw : sw ∘ (fun _ : Fin 1 => Fin.last (n+1)) = fun _ => SortTag.rv := by
    funext j
    simp only [sw, Function.comp_apply, Fin.snoc_last]
  rw [hsw] at hImg
  have hT := hImg.compl
  change DefinableOverBase B (fun _ : Fin 1 => .rv) {y | y 0 ∈ lowerCodes E}
  convert hT using 1
  ext y
  have hEvf : ∀ z ∈ E, ∀ i, iVF (z i) := fun z hz i => DefinableOverBase.proper hE z hz i
  constructor
  · rintro ⟨hRV, hall⟩
    refine ⟨fun j => by fin_cases j; exact hRV, ?_⟩
    rintro ⟨w, ⟨⟨hwE, _⟩, hwB⟩, hwy⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq] at hwB
    obtain ⟨i, ⟨_, hn⟩, _⟩ := hwB
    have hy : w (Fin.last (n+1)) = y 0 := congrFun hwy 0
    have h1 := hall _ hwE i
    have h2 : iLe (w (Fin.last (n+1))) (rvCode (w (Fin.castSucc i))) := by rw [hy]; exact h1
    exact hn h2
  · rintro ⟨hys, hyn⟩
    refine ⟨hys 0, fun z hz i => ?_⟩
    by_contra hnot
    apply hyn
    let w : Fin (n+1+1) → M := Fin.snoc z (y 0)
    have hwz : w ∘ Fin.castSucc = z := by funext j; simp only [w, Function.comp_apply, Fin.snoc_castSucc]
    have hws : w ∈ sortedUniverse sw := by
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa only [w, sw, Fin.snoc_last] using hys 0
      · have h := hEvf z hz k
        simp only [w, sw, Fin.snoc_castSucc]
        exact h
    refine ⟨w, ⟨⟨by rw [hwz]; exact hz, hws⟩, ?_⟩, ?_⟩
    · simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
      refine ⟨i, ⟨fun j => ?_, ?_⟩, hws⟩
      · fin_cases j
        · have h := hys 0
          simp only [G, w, Fin.snoc_last]
          exact h
        · have h : iRV (rvCode (z i)) := by
            rw [rvCode_eq _ (hEvf z hz i)]
            exact (CanonicalRV.encodedRv ⟨z i, hEvf z hz i⟩).property
          simp only [G, w, Fin.snoc_castSucc]
          exact h
      · simpa only [G, w, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons] using hnot
    · funext j
      fin_cases j
      simp only [w, Function.comp_apply, Fin.snoc_last]
      rfl

namespace Fn

variable {S}

/-- **Bounded support** (Definition 2.18 of the paper): the values `v(xᵢ)` of the points `x` of
`supp f` are bounded below in `Γ`, by a `β` that need not be definable. -/
def HasBoundedSupport (f : S.Fn n) : Prop :=
  ∃ β : Values.Gamma (M := M), ∀ x ∈ f.support, InClosedPolydisc β x

end Fn

namespace Fn

variable {S}

/-- **The complement of the support is a union of definable sets**: if `f(x) = 0`,
then `f` vanishes on a set definable over `S` containing `x`. -/
theorem exists_definable_zero_set (f : S.Fn n) (x : Fin (n+1) → VFType (M := M)) (hx : x ∉ f.support) :
    ∃ D : Set (Fin (n+1) → M), DefinableOverBase S.base (fun _ => .vf) D ∧ vfValues x ∈ D ∧
      ∀ y : Fin (n+1) → VFType (M := M), vfValues y ∈ D → f.value y = 0 := by
  induction f using Quotient.inductionOn with
  | h P =>
    have h0 : P.value x = (0 : S.FRep n).value x := by
      rw [FRep.value_zero]
      exact not_not.mp hx
    obtain ⟨D, hD, hxD, hDy⟩ := FRep.value_eq_uniform P 0 x h0
    exact ⟨D, hD, hxD, fun y hy => (hDy y hy).trans (FRep.value_zero y)⟩

open SpecialTransformations.Section5 (rvCode rvCode_eq) in
/-- **The remark on bounded supports**. If `supp f` is bounded, then `f` vanishes
outside a closed polydisc `{x : v(xᵢ) ≥ c}` with `c ∈ Γ(S)`.

Proof: the complement of `supp f` is a small union of definable sets
(`exists_definable_zero_set`); the points with a coordinate of value `< β` (`β` a lower bound of
the support) form a set definable over `S` and `β`, covered by finitely many of them
(`gamma_finite_witnesses`, saturation); outside their union `D`, which is definable over `S`, the
values are `≥ β`, and the lower bounds of these values form a set definable over `S` whose greatest
element `c` exists by o-minimality of `Γ` (`gamma_canonical_endpoint_exists`) and is definable
over `S` (`greatestCodes_definable_base`), so `c ∈ Γ(S)`. -/
theorem exists_closedPolydisc_of_boundedSupport (f : S.Fn n) (hf : f.HasBoundedSupport) :
    ∃ c ∈ S.base.gamma, ∀ x : Fin (n+1) → VFType (M := M), ¬ InClosedPolydisc c x → f.value x = 0 := by
  classical
  have hle_iff : ∀ x y : Values.Gamma (M := M), x ≤ y ↔ x.val ≤ y.val := fun _ _ => Iff.rfl
  obtain ⟨β, hβ⟩ := hf
  let B' : Base (M := M) := ⟨S.base.real, insert β S.base.gamma⟩
  have hlow : DefinableOverBase B' (fun _ => .vf) (lowSet n β) :=
    lowSet_definable B' β (Set.mem_insert _ _)
  -- cover the low set by definable sets on which `f` vanishes
  let I := {x : Fin (n+1) → VFType (M := M) // x ∉ f.support}
  let valid : I → Set (Fin (n+1) → M) := fun x => Classical.choose (f.exists_definable_zero_set x.1 x.2)
  have hvalid₀ : ∀ x : I, DefinableOverBase S.base (fun _ => .vf) (valid x) :=
    fun x => (Classical.choose_spec (f.exists_definable_zero_set x.1 x.2)).1
  have hzero : ∀ (x : I) (y : Fin (n+1) → VFType (M := M)), vfValues y ∈ valid x → f.value y = 0 :=
    fun x => (Classical.choose_spec (f.exists_definable_zero_set x.1 x.2)).2.2
  have hcover : ∀ a ∈ lowSet n β, ∃ x : I, a ∈ valid x := by
    intro a ha
    let x : Fin (n+1) → VFType (M := M) := fun i => ⟨a i, mem_lowSet_vf β ha i⟩
    have hxa : vfValues x = a := rfl
    have hx : x ∉ f.support := fun hxs => (vfValues_mem_lowSet β x).mp (hxa ▸ ha) (hβ x hxs)
    exact ⟨⟨x, hx⟩, (Classical.choose_spec (f.exists_definable_zero_set x hx)).2.1⟩
  have hgamma : Cardinal.mk B'.gamma < S.C.κ :=
    lt_of_le_of_lt Cardinal.mk_insert_le
      (Cardinal.add_lt_of_lt S.C.uncountable.le S.hΞ (Cardinal.one_lt_aleph0.trans_le S.C.uncountable.le))
  obtain ⟨J, hJ⟩ := IntegrationInACVF.Section6.gamma_finite_witnesses S.C.uncountable.le S.C.saturated
    S.C.small hgamma (fun _ => .vf) (lowSet n β) hlow valid
    (fun x => (hvalid₀ x).mono (subset_refl _) (Set.subset_insert _ _)) hcover
  let D := ⋃ x ∈ J, valid x
  have hD : DefinableOverBase S.base (fun _ => .vf) D :=
    DefinableOverBase.finite_iUnion J valid (fun x _ => hvalid₀ x)
  have hDzero : ∀ y : Fin (n+1) → VFType (M := M), vfValues y ∈ D → f.value y = 0 := by
    intro y hy
    obtain ⟨x, _, hyx⟩ := Set.mem_iUnion₂.mp hy
    exact hzero x y hyx
  have hlowD : ∀ a ∈ lowSet n β, a ∈ D := by
    intro a ha
    obtain ⟨x, hxJ, hx⟩ := hJ a ha
    exact Set.mem_iUnion₂.mpr ⟨x, hxJ, hx⟩
  -- outside `D` the coordinates have values `≥ β`
  have hβD : ∀ x : Fin (n+1) → VFType (M := M), vfValues x ∉ D → InClosedPolydisc β x := by
    intro x hx
    by_contra h
    exact hx (hlowD _ ((vfValues_mem_lowSet β x).mpr h))
  by_cases hA : ∃ x : Fin (n+1) → VFType (M := M), vfValues x ∉ D ∧ ∃ i, x i ≠ 0
  · -- the lower bounds of the values outside `D`
    let T : Set (Values.Gamma (M := M)) :=
      {γ | ∀ x : Fin (n+1) → VFType (M := M), vfValues x ∉ D → InClosedPolydisc γ x}
    let E := sortedUniverse (fun _ : Fin (n+1) => SortTag.vf) \ D
    have hE : DefinableOverBase S.base (fun _ => .vf) E := DefinableOverBase.compl hD
    have hpull : Values.gammaPullback T = {t | t ∈ lowerCodes E ∧ NonzeroRV t} := by
      ext t
      constructor
      · rintro ⟨hRV, h0, hT⟩
        refine ⟨⟨hRV, fun z hz i => ?_⟩, ⟨hRV, h0⟩⟩
        let x : Fin (n+1) → VFType (M := M) := fun j => ⟨z j, hz.1 j⟩
        have h := hT x hz.2 i
        rw [rvCode_eq _ (hz.1 i)]
        exact (Values.vrv_le_iff ⟨t, hRV⟩ (CanonicalRV.encodedRv (x i))).mp h
      · rintro ⟨⟨hRV, hall⟩, _, h0⟩
        refine ⟨hRV, h0, fun x hx i => ?_⟩
        have h := hall (vfValues x) ⟨fun j => (x j).property, hx⟩ i
        have hcx : rvCode (vfValues x i) = iRv (x i).val := rvCode_eq _ (x i).property
        rw [hcx] at h
        exact (Values.vrv_le_iff ⟨t, hRV⟩ (CanonicalRV.encodedRv (x i))).mpr h
    have hNZ : DefinableAtBase S.base .rv {x | NonzeroRV x} :=
      real_definableAtBase S.base .rv _ (nonzero_rv_sorted_definable S.base.real)
    have hU : DefinableAtBase S.base .rv {t | t ∈ lowerCodes E ∧ NonzeroRV t} :=
      DefinableOverBase.inter (lowerCodes_definable S.base E hE) hNZ
    have hTdef : GammaDefinableOverBase S.base T := by
      change DefinableAtBase S.base .rv (Values.gammaPullback T)
      rw [hpull]
      exact hU
    -- `T` is downward closed, nonempty and proper
    have hdown : ∀ γ ∈ T, ∀ γ' : Values.Gamma (M := M), γ' ≤ γ → γ' ∈ T :=
      fun γ hγ γ' hle x hx i => le_trans ((hle_iff γ' γ).mp hle) (hγ x hx i)
    have hβT : β ∈ T := hβD
    obtain ⟨x₀, hx₀, i₀, hi₀⟩ := hA
    let δ₀ := Values.gammaOf (CanonicalRV.encodedRv (x₀ i₀))
      (fun h => hi₀ ((CanonicalRV.encodedRv_zero_iff _).mp h))
    obtain ⟨η, hη⟩ := exists_gt δ₀
    have hηT : η ∉ T := fun h => absurd ((hle_iff η δ₀).mpr (h x₀ hx₀ i₀)) (not_le.mpr hη)
    obtain ⟨c, hc⟩ := gamma_canonical_endpoint_exists S.C.model00 S.base T hTdef ⟨β, hβT⟩ ⟨η, hηT⟩
    have hnb : ¬ FiniteThresholds.BoundedBelow T := by
      rintro ⟨b, hb⟩
      obtain ⟨b', hb'⟩ := exists_lt b
      exact absurd (hb (min b' β) (hdown β hβT _ (min_le_right _ _)))
        (not_le.mpr (lt_of_le_of_lt (min_le_left _ _) hb'))
    have hinf : FiniteThresholds.IsInfimum Tᶜ c := by
      rcases hc with ⟨hb, _⟩ | ⟨_, h⟩
      · exact absurd hb hnb
      · exact h
    -- `c` is the greatest element of `T`
    have hcT : c ∈ T := by
      intro x hx i
      by_cases hxi : x i = 0
      · exact le_vrv_zero c (x i) hxi
      · let δ := Values.gammaOf (CanonicalRV.encodedRv (x i))
          (fun h => hxi ((CanonicalRV.encodedRv_zero_iff _).mp h))
        show c.val ≤ δ.val
        apply (hle_iff c δ).mp
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨θ, hδθ, hθc⟩ := exists_between hlt
        have hθT : θ ∈ T := by
          by_contra hθ
          exact absurd (hinf.1 θ hθ) (not_le.mpr hθc)
        exact absurd ((hle_iff θ δ).mpr (hθT x hx i)) (not_le.mpr hδθ)
    have hcmax : ∀ γ ∈ T, γ ≤ c := by
      intro γ hγ
      by_contra hlt
      rw [not_le] at hlt
      have hnot : ¬ ∀ y ∈ Tᶜ, γ ≤ y := fun h => absurd (hinf.2 γ h) (not_le.mpr hlt)
      push Not at hnot
      obtain ⟨y, hy, hyγ⟩ := hnot
      exact hy (hdown γ hγ y hyγ.le)
    -- `c` is definable over `S`
    have hcdef : GammaDefinableClosureAtBase S.base c := by
      change DefinableAtBase S.base .rv (Values.gammaPullback {c})
      have heq : Values.gammaPullback {c} = greatestCodes {t | t ∈ lowerCodes E ∧ NonzeroRV t} := by
        rw [← hpull]
        ext t
        constructor
        · intro ht
          obtain ⟨h, hv⟩ := mem_gammaPullback_singleton.mp ht
          have htc : Values.gammaOf ⟨t, h.1⟩ h.2 = c := Subtype.ext hv
          refine ⟨⟨h.1, h.2, htc ▸ hcT⟩, fun u hu => ?_⟩
          obtain ⟨huRV, hu0, huT⟩ := hu
          have hle := hcmax _ huT
          rw [← htc] at hle
          exact (Values.vrv_le_iff ⟨u, huRV⟩ ⟨t, h.1⟩).mp ((hle_iff _ _).mp hle)
        · rintro ⟨⟨hRV, h0, htT⟩, hmax⟩
          apply mem_gammaPullback_singleton.mpr ⟨⟨hRV, h0⟩, ?_⟩
          obtain ⟨u, hu, hv⟩ := exists_code c
          have huc : Values.gammaOf ⟨u, hu.1⟩ hu.2 = c := Subtype.ext hv
          have huT : u ∈ Values.gammaPullback T := ⟨hu.1, hu.2, huc ▸ hcT⟩
          have h1 := (Values.vrv_le_iff ⟨u, hu.1⟩ ⟨t, hRV⟩).mpr (hmax u huT)
          have h2 := (hle_iff _ _).mp (hcmax _ htT)
          rw [hv] at h1
          exact le_antisymm h2 h1
      rw [heq]
      exact greatestCodes_definable_base S.base _ hU
    have hcS : c ∈ S.base.gamma := by
      have h : c ∈ (closureBase S.base).gamma := hcdef
      rwa [S.closureBase_base] at h
    refine ⟨c, hcS, fun x hx => ?_⟩
    by_cases hxD : vfValues x ∈ D
    · exact hDzero x hxD
    · exact absurd (hcT x hxD) hx
  · push Not at hA
    obtain ⟨δ, hδ, _⟩ := S.gamma_nontrivial
    refine ⟨δ, hδ, fun x hx => ?_⟩
    by_cases hxD : vfValues x ∈ D
    · exact hDzero x hxD
    · exact absurd (fun i => le_vrv_zero δ (x i) (hA x hxD i)) hx

/-- **The remark on bounded supports, with open polydiscs**: with `c ∈ Γ(S)` as in
`exists_closedPolydisc_of_boundedSupport`, `f` vanishes outside `𝔬(0, γ)` for every `γ < c`.
The paper's form with `γ ∈ Γ(S)` is `exists_openPolydisc_mem_of_boundedSupport`. -/
theorem exists_openPolydisc_of_boundedSupport (f : S.Fn n) (hf : f.HasBoundedSupport) :
    ∃ c ∈ S.base.gamma, ∀ γ : Values.Gamma (M := M), γ < c →
      ∀ x : Fin (n+1) → VFType (M := M), ¬ InOpenPolydisc γ x → f.value x = 0 := by
  obtain ⟨c, hc, hzero⟩ := exists_closedPolydisc_of_boundedSupport f hf
  refine ⟨c, hc, fun γ hγ x hx => hzero x fun hcx => hx fun i => ?_⟩
  exact lt_of_lt_of_le (show γ.val < c.val from hγ) (hcx i)

/-- **The remark on bounded supports** (the paper's form): if `f` has bounded
support, there is `γ ∈ Γ(S)` such that `f` vanishes outside the open polydisc `𝔬(0, γ)`. The
radius is `c γ₀⁻¹` with `c` as in `exists_closedPolydisc_of_boundedSupport` and `γ₀ > 1` the
named value of `Γ(S)`; it lies in `Γ(S)` because `Γ(S)` is a subgroup (`Setting.gammaSubgroup`). -/
theorem exists_openPolydisc_mem_of_boundedSupport (f : S.Fn n) (hf : f.HasBoundedSupport) :
    ∃ γ ∈ S.base.gamma, ∀ x : Fin (n+1) → VFType (M := M), ¬ InOpenPolydisc γ x → f.value x = 0 := by
  obtain ⟨c, hc, hzero⟩ := exists_openPolydisc_of_boundedSupport f hf
  obtain ⟨γ, hγ, hγc⟩ := S.exists_gamma_lt hc
  exact ⟨γ, hγ, hzero γ hγc⟩

/-! ### Bounded functions: `fn^b(VFⁿ⁺¹, KRC)` -/

theorem hasBoundedSupport_zero : (0 : S.Fn n).HasBoundedSupport :=
  ⟨1, fun x hx => absurd (Fn.value_zero x) hx⟩

theorem HasBoundedSupport.add {f g : S.Fn n} (hf : f.HasBoundedSupport) (hg : g.HasBoundedSupport) :
    (f + g).HasBoundedSupport := by
  obtain ⟨β₁, h₁⟩ := hf
  obtain ⟨β₂, h₂⟩ := hg
  refine ⟨min β₁ β₂, fun x hx i => ?_⟩
  by_cases hfx : f.value x = 0
  · have hgx : g.value x ≠ 0 := fun h => hx (by rw [Fn.value_add, hfx, h, add_zero])
    exact le_trans (show (min β₁ β₂).val ≤ β₂.val from min_le_right β₁ β₂) (h₂ x hgx i)
  · exact le_trans (show (min β₁ β₂).val ≤ β₁.val from min_le_left β₁ β₂) (h₁ x hfx i)

theorem HasBoundedSupport.smul {f : S.Fn n} (hf : f.HasBoundedSupport) (c : S.KRC) :
    (c • f).HasBoundedSupport := by
  obtain ⟨β, h⟩ := hf
  refine ⟨β, fun x hx => h x fun h0 => hx ?_⟩
  rw [Fn.value_smul, h0, mul_zero]

/-- **`fn^b(VFⁿ⁺¹, KRC)`**, the `KRC`-submodule of functions with bounded support. -/
def boundedSubmodule (S : Setting M) (n : ℕ) : Submodule S.KRC (S.Fn n) where
  carrier := {f | f.HasBoundedSupport}
  add_mem' := HasBoundedSupport.add
  zero_mem' := hasBoundedSupport_zero
  smul_mem' c _ hf := HasBoundedSupport.smul hf c

/-- If a function vanishes at every point whose tail satisfies `Q`, its head integral vanishes on
`Q`. -/
theorem headIntegral_vanish {N : ℕ} (Q : (Fin (N+1) → VFType (M := M)) → Prop) (h : S.Fn (N+1))
    (hh : ∀ z : Fin (N+1+1) → VFType (M := M), Q (Fin.tail z) → h.value z = 0)
    (y : Fin (N+1) → VFType (M := M)) (hy : Q y) : (headIntegral h).value y = 0 := by
  rw [value_headIntegral]
  have h0 : h.fibre y = 0 := by
    apply Fn.ext
    intro t
    apply castKRC_injective (S.extendVF_cons y t)
    rw [value_fibre, Fn.value_zero, map_zero]
    apply hh
    rw [Fin.tail_cons]
    exact hy
  rw [h0]
  exact (Fn.integralHom (S := S.extendVF y) (n := 0)).map_zero

omit [M ⊨ Axioms.ACVF] in
/-- The last `q+1` coordinates of a point of `VF^{q+j+1}`. -/
def tailN {q : ℕ} {α : Type} : (j : ℕ) → (Fin (q+j+1) → α) → Fin (q+1) → α
  | 0, z => z
  | j+1, z => tailN j (Fin.tail z)

omit [M ⊨ Axioms.ACVF] in
theorem tailN_apply {q : ℕ} {α : Type} :
    ∀ (j : ℕ) (z : Fin (q+j+1) → α) (i : Fin (q+1)), tailN j z i = z ⟨j + i, by omega⟩
  | 0, z, i => congrArg z (Fin.ext (by simp))
  | j+1, z, i => by
    rw [tailN, tailN_apply j (Fin.tail z) i]
    exact congrArg z (Fin.ext (by simp only [Fin.val_succ]; omega))

theorem headIntegralIter_vanish {q : ℕ} (P : (Fin (q+1) → VFType (M := M)) → Prop) :
    ∀ (j : ℕ) (h : S.Fn (q+j)),
      (∀ z : Fin (q+j+1) → VFType (M := M), P (tailN j z) → h.value z = 0) →
      ∀ y : Fin (q+1) → VFType (M := M), P y → (headIntegralIter j h).value y = 0
  | 0, _, hh, y, hy => hh y hy
  | j+1, h, hh, y, hy => by
    show (headIntegralIter j (headIntegral h)).value y = 0
    exact headIntegralIter_vanish P j (headIntegral h)
      (fun z hz => headIntegral_vanish (fun w => P (tailN j w)) h (fun w hw => hh w hw) z hz) y hy

/-- `v(x + y) ≥ min(v(x), v(y))`, as a lower bound. -/
theorem le_vrv_add (β : Values.Gamma (M := M)) (x y : VFType (M := M))
    (hx : β.val ≤ Values.vrv (CanonicalRV.encodedRv x)) (hy : β.val ≤ Values.vrv (CanonicalRV.encodedRv y)) :
    β.val ≤ Values.vrv (CanonicalRV.encodedRv (x + y)) := by
  rcases RVCalc.rv_ultrametric (inferInstance : M ⊨ Axioms.ACVF) x.property y.property with h | h
  · exact le_trans hx ((Values.vrv_le_iff (CanonicalRV.encodedRv x) (CanonicalRV.encodedRv (x + y))).mpr h)
  · exact le_trans hy ((Values.vrv_le_iff (CanonicalRV.encodedRv y) (CanonicalRV.encodedRv (x + y))).mpr h)

/-- **`fn^b(VFⁿ⁺¹, KRC)` is closed under convolution** (Conv. 2.17: the group operation of
`VFⁿ⁺¹` is bounded): if `f`, `g` vanish outside the closed polydiscs of radii `β₁`, `β₂`, then
`f * g` vanishes outside that of radius `min β₁ β₂`. -/
theorem HasBoundedSupport.conv {f g : S.Fn n} (hf : f.HasBoundedSupport) (hg : g.HasBoundedSupport) :
    (conv f g).HasBoundedSupport := by
  obtain ⟨β₁, h₁⟩ := hf
  obtain ⟨β₂, h₂⟩ := hg
  let β := min β₁ β₂
  refine ⟨β, fun a ha => ?_⟩
  by_contra hna
  apply ha
  let P : (Fin (n+1) → VFType (M := M)) → Prop := fun a => ¬ InClosedPolydisc β a
  rw [Fn.conv]
  apply headIntegral_vanish P _ _ a hna
  intro z hz
  apply headIntegralIter_vanish (q := n+1) (fun y => P (Fin.tail y)) n (convIntegrand f g) _ z hz
  intro w hw
  have hw' : ¬ InClosedPolydisc β (fun i => w (Fin.natAdd (n+1) i)) := by
    have he : Fin.tail (tailN n w) = fun i => w (Fin.natAdd (n+1) i) := by
      funext i
      rw [Fin.tail, tailN_apply]
      exact congrArg w (Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd]; omega))
    rw [← he]
    exact hw
  rw [value_convIntegrand]
  obtain ⟨i, hi⟩ := not_forall.mp hw'
  -- `w = (x, a')`: `v(a'ᵢ) < β` forces `v(xᵢ) < β₁` or `v(a'ᵢ - xᵢ) < β₂`
  by_cases hx : β₁.val ≤ Values.vrv (CanonicalRV.encodedRv (w (Fin.castAdd (n+1) i)))
  · have hg0 : g.value ((S.diffMap n).toFun w) = 0 := by
      by_contra hne
      apply hi
      have hd := h₂ _ hne i
      have hsum := le_vrv_add β _ _ (le_trans (show β.val ≤ β₁.val from min_le_left β₁ β₂) hx)
        (le_trans (show β.val ≤ β₂.val from min_le_right β₁ β₂) hd)
      have he : w (Fin.castAdd (n+1) i) + (S.diffMap n).toFun w i = w (Fin.natAdd (n+1) i) := by
        show w (Fin.castAdd (n+1) i) + (w (Fin.natAdd (n+1) i) - w (Fin.castAdd (n+1) i)) = _
        exact add_sub_cancel _ _
      rwa [he] at hsum
    have hk : krcExt ((S.diffMap n).le w) (g.value ((S.diffMap n).toFun w)) = 0 :=
      (congrArg (krcExt ((S.diffMap n).le w)) hg0).trans (map_zero _)
    exact mul_eq_zero_of_right _ hk
  · have hf0 : f.value ((S.projFirst n).toFun w) = 0 := by
      by_contra hne
      have h1 : β₁.val ≤ Values.vrv (CanonicalRV.encodedRv ((S.projFirst n).toFun w i)) := h₁ _ hne i
      exact hx h1
    have hk : krcExt ((S.projFirst n).le w) (f.value ((S.projFirst n).toFun w)) = 0 :=
      (congrArg (krcExt ((S.projFirst n).le w)) hf0).trans (map_zero _)
    exact mul_eq_zero_of_left hk _

end Fn

end Setting

end FourierSection2
