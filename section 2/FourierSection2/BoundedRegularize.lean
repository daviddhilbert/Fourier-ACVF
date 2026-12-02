import FourierSection2.BoundedTranslations
import «section 2».FibrewiseOpenness
import «section 6».MeasuredRVLiftGeometry
import «section 6».ClopenCriterion
import «section 7».Lemma720Val

/-!
# Fibres over the labels are clopen away from a finite set

Let `W ⊆ VF × RVʳ` be definable over `S`, with no zero label. Then there is a finite set
`C ⊆ VF`, definable over `S`, such that for every label `t` the fibre `W_t ⊆ VF` is open and closed
in `VF ∖ C` (`fibres_clopen_off_finite`).

Proof. Pull `W` back along `rv` of the labels: `Ŵ = {(a, y) ∈ VF × VFʳ | (a, rv y) ∈ W}`. The
fibres of `Ŵ` over `a` are open, since the fibres of `rv` over nonzero labels are open. By
Lemma 2.54 of Forey and Yin (`lemma_2_54_open`) there is a finite `S`-definable `E` such that `Ŵ`
is open over `VF ∖ E`; so every point of `W_t ∖ E` is an interior point of `W_t`. The same for the
complement of `W` inside `VF × (labels of W)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {r : ℕ}

/-- The pull-back of `W ⊆ VF × RVʳ` along `rv` of the labels. -/
def rvPull (W : Set (Mixed M 1 r)) : Set ((Fin 1 → VF M) × (Fin r → VF M)) :=
  {p | (p.1, tupleRV p.2) ∈ W}

/-- `(a, y) ↦ (a, rv y)` on codes. -/
def rvPullCodes (z : Fin 1 ⊕ Fin r → M) : Fin 1 ⊕ Fin r → M :=
  Sum.elim (fun i => z (.inl i)) (fun j => iRv (z (.inr j)))

theorem rvPullCodes_definable (S : Set M) : S.DefinableMap LRV (rvPullCodes (M := M) (r := r)) := by
  rintro (i | j)
  · exact Set.DefinableFun.proj LRV
  · exact (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
      (show S.DefinableMap LRV (fun z : Fin 1 ⊕ Fin r → M => ![z (.inr j)]) from by
        intro i
        fin_cases i
        exact Set.DefinableFun.proj LRV)

theorem rvPullCodes_pair (p : (Fin 1 → VF M) × (Fin r → VF M)) :
    rvPullCodes (vfPairValues p) = mixedValues (p.1, tupleRV p.2) := by
  funext i
  cases i with
  | inl i => rfl
  | inr j => rfl

theorem rvPull_definable {S : Set M} (W : Set (Mixed M 1 r))
    (hW : (rawMixedSpace (M := M) 1 r).Definable S W) :
    S.Definable LRV (vfPairValues '' rvPull W) := by
  have hraw : S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage W) := hW
  have h := (vfPair_base_definable (n := r) (S := S) Set.univ (vf_univ_definable S)).inter
    (hraw.preimage_map (rvPullCodes_definable S))
  convert h using 1
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, ⟨Set.mem_univ _, Set.mem_univ _⟩, rfl⟩, ?_⟩
    show rvPullCodes (vfPairValues p) ∈ (rawMixedSpace (M := M) 1 r).preimage W
    rw [rvPullCodes_pair]
    refine ⟨mixedValues_mem_domain _, ?_⟩
    rw [decode_mixedValues]
    exact hp
  · rintro ⟨⟨p, -, rfl⟩, hz, hdec⟩
    refine ⟨p, ?_, rfl⟩
    have he : (rawMixedSpace (M := M) 1 r).decode ⟨rvPullCodes (vfPairValues p), hz⟩ =
        (p.1, tupleRV p.2) := by
      have h1 := decode_mixedValues (M := M) (n := 1) (r := r) (p.1, tupleRV p.2)
      rw [← h1]
      congr 1
    show (p.1, tupleRV p.2) ∈ W
    rw [← he]
    exact hdec

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hc hκ hs hv in
/-- Every point of a fibre `W_t`, off a finite definable set, is an interior point of `W_t`. -/
theorem fibres_open_off_finite {S : Set M} (W : Set (Mixed M 1 r))
    (hW : (rawMixedSpace (M := M) 1 r).Definable S W)
    (hNZ : ∀ p ∈ W, ∀ i, (p.2 i).val ≠ iRVZero) :
    ∃ E : Set (Fin 1 → VF M), E.Finite ∧ S.Definable LRV (vfValues '' E) ∧
      ∀ t : Fin r → RVInfinity M, IsOpen (vfFibre W t \ E) := by
  have hAI : rvPull W ⊆ (Set.univ : Set (Fin 1 → VF M)) ×ˢ Set.univ := fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hA : S.Definable LRV (vfCorrespondenceGraph (Set.univ : Set (Fin 1 → VF M))
      (fun a => {x | (a, x) ∈ rvPull W})) := by
    rw [vfPair_graph_eq _ _ hAI]
    exact rvPull_definable W hW
  have hopen : ∀ a ∈ (Set.univ : Set (Fin 1 → VF M)), IsOpen {x | (a, x) ∈ rvPull W} := by
    intro a _
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨{y' | tupleRV y' = tupleRV y}, ?_, (nonzero_rvTupleFibre_isClopen hv _ (hNZ _ hy)).isOpen, rfl⟩
    intro y' hy'
    show (a, tupleRV y') ∈ W
    rw [show tupleRV y' = tupleRV y from hy']
    exact hy
  obtain ⟨E, -, hEf, hE, hopenE⟩ := lemma_2_54_open h00 hc hκ hs hv Set.univ (vf_univ_definable S)
    (rvPull W) hAI hA hopen
  refine ⟨E, hEf, hE, fun t => ?_⟩
  by_cases ht : ∀ i, (t i).val ≠ iRVZero
  · obtain ⟨y, rfl⟩ := SpecialTransformations.Section4.tupleRV_surjective t
    have hEopen : IsOpen ((Set.univ : Set (Fin 1 → VF M)) \ E) := by
      rw [← Set.compl_eq_univ_diff]
      exact hEf.isClosed.isOpen_compl
    have hcont : Continuous (fun a : ↥((Set.univ : Set (Fin 1 → VF M)) \ E) => (a, y)) := by fun_prop
    have h := hEopen.isOpenMap_subtype_val _ (hopenE.preimage hcont)
    convert h using 1
    ext a
    constructor
    · rintro ⟨ha, haE⟩
      exact ⟨⟨a, Set.mem_univ _, haE⟩, ha, rfl⟩
    · rintro ⟨a', ha', rfl⟩
      exact ⟨ha', a'.property.2⟩
  · have he : vfFibre W t = ∅ := by
      ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      exact ht (hNZ (a, t) ha)
    rw [he, Set.empty_sdiff]
    exact isOpen_empty

/-- The complement of `W` inside `VF × (labels of W)`. -/
def labelCompl (W : Set (Mixed M 1 r)) : Set (Mixed M 1 r) :=
  {p | p ∉ W ∧ ∃ q ∈ W, q.2 = p.2}

theorem labelCompl_definable {S : Set M} (W : Set (Mixed M 1 r))
    (hW : (rawMixedSpace (M := M) 1 r).Definable S W) :
    (rawMixedSpace (M := M) 1 r).Definable S (labelCompl W) := by
  have hraw : S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage W) := hW
  have huniv : S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage Set.univ) :=
    (DefSet.univ (rawMixedSpace (M := M) 1 r) S).definable
  have hL := (hraw.image_comp (Sum.inr : Fin r → Fin 1 ⊕ Fin r)).preimage_comp (Sum.inr : Fin r → Fin 1 ⊕ Fin r)
  have h := (huniv.sdiff hraw).inter hL
  show S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage (labelCompl W))
  convert h using 1
  ext z
  constructor
  · rintro ⟨hz, hnot, q, hq, hqe⟩
    refine ⟨⟨⟨hz, Set.mem_univ _⟩, fun hR => hnot hR.2⟩, mixedValues q, ⟨mixedValues_mem_domain q, ?_⟩, ?_⟩
    · rw [decode_mixedValues]
      exact hq
    · have hd := mixedValues_decode (M := M) (n := 1) (r := r) ⟨z, hz⟩
      funext i
      have h1 := congrFun hd (.inr i)
      show rvValues q.2 i = z (.inr i)
      rw [hqe]
      exact h1
  · rintro ⟨⟨⟨hz, -⟩, hnR⟩, w, ⟨hw, hwW⟩, hwe⟩
    refine ⟨hz, fun hd => hnR ⟨hz, hd⟩, _, hwW, ?_⟩
    have hd := mixedValues_decode (M := M) (n := 1) (r := r) ⟨z, hz⟩
    have hd' := mixedValues_decode (M := M) (n := 1) (r := r) ⟨w, hw⟩
    funext i
    apply Subtype.ext
    have h1 := congrFun hd (.inr i)
    have h2 := congrFun hd' (.inr i)
    have h3 := congrFun hwe i
    exact h2.trans (h3.trans h1.symm)

include h00 hc hκ hs hv in
/-- **The fibres over the labels are clopen away from a finite definable set.** -/
theorem fibres_clopen_off_finite {S : Set M} (W : Set (Mixed M 1 r))
    (hW : (rawMixedSpace (M := M) 1 r).Definable S W)
    (hNZ : ∀ p ∈ W, ∀ i, (p.2 i).val ≠ iRVZero) :
    ∃ C : Set (Fin 1 → VF M), C.Finite ∧ S.Definable LRV (vfValues '' C) ∧
      ∀ t : Fin r → RVInfinity M, IsOpen (vfFibre W t \ C) ∧ IsOpen ((vfFibre W t)ᶜ \ C) := by
  obtain ⟨E, hEf, hE, hEo⟩ := fibres_open_off_finite h00 hc hκ hs hv W hW hNZ
  obtain ⟨E', hEf', hE', hEo'⟩ := fibres_open_off_finite h00 hc hκ hs hv (labelCompl W)
    (labelCompl_definable W hW) (by
      rintro p ⟨-, q, hq, hqe⟩ i
      rw [← hqe]
      exact hNZ q hq i)
  refine ⟨E ∪ E', hEf.union hEf', by rw [Set.image_union]; exact hE.union hE', fun t => ⟨?_, ?_⟩⟩
  · have he : vfFibre W t \ (E ∪ E') = (vfFibre W t \ E) ∩ E'ᶜ := by
      ext a
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, not_or]
      tauto
    rw [he]
    exact (hEo t).inter hEf'.isClosed.isOpen_compl
  · by_cases ht : ∃ q ∈ W, q.2 = t
    · have he : (vfFibre W t)ᶜ \ (E ∪ E') = (vfFibre (labelCompl W) t \ E') ∩ Eᶜ := by
        ext a
        have h1 : a ∈ vfFibre (labelCompl W) t ↔ a ∉ vfFibre W t := by
          show ((a, t) ∉ W ∧ ∃ q ∈ W, q.2 = t) ↔ (a, t) ∉ W
          exact and_iff_left ht
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, not_or, h1]
        tauto
      rw [he]
      exact (hEo' t).inter hEf.isClosed.isOpen_compl
    · have he : (vfFibre W t)ᶜ \ (E ∪ E') = (E ∪ E')ᶜ := by
        ext a
        have h1 : a ∉ vfFibre W t := fun ha => ht ⟨(a, t), ha, rfl⟩
        simp only [Set.mem_sdiff, Set.mem_compl_iff, h1, not_false_eq_true, true_and]
      rw [he]
      exact (hEf.union hEf').isClosed.isOpen_compl

/-! ### The shifted set -/

section Shift

variable (W : Set (Mixed M 1 r)) (Bad : Set (Fin 1 → VF M)) (e : Fin 1 → VF M)

/-- `W` outside `Bad`, and the translate `W - e` inside `Bad`. -/
def shiftSet : Set (Mixed M 1 r) :=
  {p | (p.1 ∉ Bad ∧ p ∈ W) ∨ (p.1 ∈ Bad ∧ (p.1 + e, p.2) ∈ W)}

theorem shiftSet_fibre (t : Fin r → RVInfinity M) :
    vfFibre (shiftSet W Bad e) t =
      (vfFibre W t \ Bad) ∪ (Bad ∩ (fun a : Fin 1 → VF M => a + e) ⁻¹' vfFibre W t) := by
  ext a
  show ((a ∉ Bad ∧ (a, t) ∈ W) ∨ (a ∈ Bad ∧ (a + e, t) ∈ W)) ↔
    ((a, t) ∈ W ∧ a ∉ Bad) ∨ (a ∈ Bad ∧ (a + e, t) ∈ W)
  tauto

/-- The fibre of the shifted set at `a` is the fibre of `W` at `a` or at `a + e`. -/
theorem shiftSet_mem (a : Fin 1 → VF M) (t : Fin r → RVInfinity M) :
    (a, t) ∈ shiftSet W Bad e ↔ (if a ∈ Bad then (a + e, t) ∈ W else (a, t) ∈ W) := by
  show ((a ∉ Bad ∧ (a, t) ∈ W) ∨ (a ∈ Bad ∧ (a + e, t) ∈ W)) ↔ _
  by_cases ha : a ∈ Bad
  · rw [if_pos ha]
    tauto
  · rw [if_neg ha]
    tauto

variable {W Bad e}

/-- **The label fibres of the shifted set are clopen**, when `Bad` is a clopen neighbourhood of
the finite exceptional set `C` whose translate by `e` misses `C`. -/
theorem shiftSet_fibre_isClopen {C : Set (Fin 1 → VF M)} (hBad : IsClopen Bad) (hCB : C ⊆ Bad)
    (hdisj : ∀ a ∈ Bad, a + e ∉ C) (t : Fin r → RVInfinity M)
    (hC : IsOpen (vfFibre W t \ C) ∧ IsOpen ((vfFibre W t)ᶜ \ C)) :
    IsClopen (vfFibre (shiftSet W Bad e) t) := by
  have hτ : Continuous (fun a : Fin 1 → VF M => a + e) := continuous_id.add continuous_const
  rw [shiftSet_fibre]
  have h1o : IsOpen (vfFibre W t \ Bad) := by
    have he : vfFibre W t \ Bad = (vfFibre W t \ C) ∩ Badᶜ := by
      ext a
      have h1 := @hCB a
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [he]
    exact hC.1.inter hBad.isClosed.isOpen_compl
  have h1c : IsClosed (vfFibre W t \ Bad) := by
    rw [← isOpen_compl_iff]
    have he : (vfFibre W t \ Bad)ᶜ = ((vfFibre W t)ᶜ \ C) ∪ Bad := by
      ext a
      have h1 := @hCB a
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [he]
    exact hC.2.union hBad.isOpen
  have h2o : IsOpen (Bad ∩ (fun a : Fin 1 → VF M => a + e) ⁻¹' vfFibre W t) := by
    have he : Bad ∩ (fun a : Fin 1 → VF M => a + e) ⁻¹' vfFibre W t =
        Bad ∩ (fun a : Fin 1 → VF M => a + e) ⁻¹' (vfFibre W t \ C) := by
      ext a
      have h2 := hdisj a
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage]
      tauto
    rw [he]
    exact hBad.isOpen.inter (hC.1.preimage hτ)
  have h2c : IsClosed (Bad ∩ (fun a : Fin 1 → VF M => a + e) ⁻¹' vfFibre W t) := by
    rw [← isOpen_compl_iff]
    have he : (Bad ∩ (fun a : Fin 1 → VF M => a + e) ⁻¹' vfFibre W t)ᶜ =
        Badᶜ ∪ (Bad ∩ (fun a : Fin 1 → VF M => a + e) ⁻¹' ((vfFibre W t)ᶜ \ C)) := by
      ext a
      have h2 := hdisj a
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage]
      tauto
    rw [he]
    exact hBad.isClosed.isOpen_compl.union (hBad.isOpen.inter (hC.2.preimage hτ))
  exact ⟨h1c.union h2c, h1o.union h2o⟩

include h00 hc hκ hs hv in
/-- **The shifted set is proper invariant**, once it is definable and bounded. -/
theorem shiftSet_proper {S : Set M} {C : Set (Fin 1 → VF M)}
    (hdef : (rawMixedSpace (M := M) 1 r).Definable S (shiftSet W Bad e))
    (hVF : VFBounded (shiftSet W Bad e)) (hRV : RVSupportDoublyBounded W)
    (hBad : IsClopen Bad) (hCB : C ⊆ Bad) (hdisj : ∀ a ∈ Bad, a + e ∉ C)
    (hC : ∀ t : Fin r → RVInfinity M, IsOpen (vfFibre W t \ C) ∧ IsOpen ((vfFibre W t)ᶜ \ C)) :
    ProperInvariant S (shiftSet W Bad e) := by
  have hRV' : RVSupportDoublyBounded (shiftSet W Bad e) := by
    obtain ⟨γ, hγ⟩ := hRV
    refine ⟨γ, ?_⟩
    rintro p (⟨-, hp⟩ | ⟨-, hp⟩) i
    · exact hγ p hp i
    · exact hγ _ hp i
  exact (lemma_6_5 h00 hc hκ hs hv _ hdef hVF hRV').mpr
    (fun t => shiftSet_fibre_isClopen hBad hCB hdisj t (hC t))

end Shift

/-! ### The bad set: small balls around the exceptional points -/

section Bad

/-- The union of the open balls `𝔬(c, γ)`, `c ∈ C`. -/
def badSet (C : Set (Fin 1 → VF M)) (γ : Gamma M) : Set (Fin 1 → VF M) :=
  {a | ∃ c ∈ C, γ.val < vfValue (a 0 - c 0)}

theorem subset_badSet (C : Set (Fin 1 → VF M)) (γ : Gamma M) : C ⊆ badSet C γ := by
  intro c hc
  refine ⟨c, hc, ?_⟩
  rw [sub_self]
  exact gamma_lt_value_zero γ

include hv in
theorem badSet_isClopen {C : Set (Fin 1 → VF M)} (hC : C.Finite) (e : VF M) (he0 : e ≠ 0) :
    IsClopen (badSet C (finiteValue e he0)) := by
  have he : badSet C (finiteValue e he0) =
      ⋃ c ∈ C, {a : Fin 1 → VF M | Valued.v (a 0 - c 0) < Valued.v e} := by
    ext a
    simp only [badSet, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine exists_congr fun c => and_congr_right fun _ => ?_
    exact DiamondIntegral.Section7.Lemma720.vfValue_lt_iff hv e (a 0 - c 0)
  rw [he]
  refine hC.isClopen_biUnion fun c _ => ?_
  have hcl := (Valued.isClopen_ball (VF M) (Valued.v.restrict e)).preimage
    (show Continuous (fun a : Fin 1 → VF M => a 0 - c 0) from (continuous_apply 0).sub continuous_const)
  convert hcl using 1
  ext a
  exact (Valuation.restrict_lt_iff Valued.v).symm

include hv in
/-- The translate of the bad set by `e` misses `C`, when `v(e)` is the radius and exceeds the
distances between distinct points of `C`. -/
theorem badSet_add_not_mem {C : Set (Fin 1 → VF M)} (e : VF M) (he0 : e ≠ 0)
    (hsep : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → vfValue (c 0 - c' 0) < vfValue e)
    (a : Fin 1 → VF M) (ha : a ∈ badSet C (finiteValue e he0)) :
    a + (fun _ => e : Fin 1 → VF M) ∉ C := by
  obtain ⟨c, hc, hac⟩ := ha
  intro hC'
  have hac' : vfValue e < vfValue (a 0 - c 0) := hac
  have hneg : ∀ x : VF M, vfValue (-x) = vfValue x := DiamondIntegral.Section7.Lemma720.vfValue_neg hv
  by_cases hcc : c = a + (fun _ => e : Fin 1 → VF M)
  · have h0 : a 0 - c 0 = -e := by
      rw [hcc]
      show a 0 - (a 0 + e) = -e
      ring
    rw [h0, hneg] at hac'
    exact lt_irrefl _ hac'
  · have h1 := hsep c hc _ hC' hcc
    have hpt : (a + (fun _ => e : Fin 1 → VF M)) 0 = a 0 + e := rfl
    rw [hpt] at h1
    have h2 : c 0 - (a 0 + e) = -(a 0 - c 0 + e) := by ring
    have h3 := min_le_value_of_sub (a 0 - c 0) (a 0 - c 0 + e)
    rw [show a 0 - c 0 - (a 0 - c 0 + e) = -e by ring, hneg] at h3
    rw [h2, hneg] at h1
    exact lt_irrefl _ (((le_min hac'.le le_rfl).trans h3).trans_lt h1)

end Bad

/-! ### Definability and boundedness of the shifted set -/

section ShiftDefinable

variable {S : Set M}

/-- `(c, a) ↦ a - c` on codes. -/
def subCodes (z : Fin 1 ⊕ Fin 1 → M) : Fin 1 → M := fun _ => iVFAdd (z (.inr 0)) (iVFNeg (z (.inl 0)))

theorem subCodes_definable (S : Set M) : S.DefinableMap LRV (subCodes (M := M)) := by
  intro _
  refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfAdd)).comp
    (show S.DefinableMap LRV (fun z : Fin 1 ⊕ Fin 1 → M => ![z (.inr 0), iVFNeg (z (.inl 0))]) from ?_)
  intro i
  fin_cases i
  · exact Set.DefinableFun.proj LRV
  · exact (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfNeg)).comp
      (show S.DefinableMap LRV (fun z : Fin 1 ⊕ Fin 1 → M => ![z (.inl 0)]) from by
        intro i
        fin_cases i
        exact Set.DefinableFun.proj LRV)

/-- The bad set is definable. -/
theorem badSet_definable {C : Set (Fin 1 → VF M)} (hC : S.Definable LRV (vfValues '' C)) {γ : Gamma M}
    (hγ : GammaNamed S γ) : S.Definable LRV (vfValues '' badSet C γ) := by
  have hD := openDiscSet_definable hγ
  have h := (((hC.preimage_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)).inter (hD.preimage_map (subCodes_definable S))).inter
    ((SpecialTransformations.Section8.vfRawUniverse_definable S 1).preimage_comp (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1))).image_comp
      (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1)
  convert h using 1
  ext w
  constructor
  · rintro ⟨a, ⟨c, hc, hac⟩, rfl⟩
    refine ⟨Sum.elim (vfValues c) (vfValues a), ⟨⟨⟨c, hc, rfl⟩, ⟨fun _ => a 0 - c 0, hac, rfl⟩⟩, fun i => (a i).property⟩, rfl⟩
  · rintro ⟨z, ⟨⟨⟨c, hc, hcz⟩, ⟨d, hd, hdz⟩⟩, hvf⟩, rfl⟩
    let a : Fin 1 → VF M := fun i => ⟨z (.inr i), hvf i⟩
    refine ⟨a, ⟨c, hc, ?_⟩, rfl⟩
    have he : a 0 - c 0 = d 0 := by
      apply Subtype.ext
      have h1 : (c 0).val = z (.inl 0) := congrFun hcz 0
      have h2 : (d 0).val = iVFAdd (z (.inr 0)) (iVFNeg (z (.inl 0))) := congrFun hdz 0
      rw [h2, ← h1]
      rfl
    rw [he]
    exact hd

variable (W : Set (Mixed M 1 r)) (Bad : Set (Fin 1 → VF M)) (e : VF M)

/-- `(a, t) ↦ (a + e, t)`. -/
def addPt (p : Mixed M 1 r) : Mixed M 1 r := (p.1 + (fun _ => e : Fin 1 → VF M), p.2)

/-- `(a, t) ↦ (a + e, t)` on codes. -/
def addCodes (z : Fin 1 ⊕ Fin r → M) : Fin 1 ⊕ Fin r → M :=
  Sum.elim (fun i => iVFAdd (z (.inl i)) e.val) (fun j => z (.inr j))

theorem addCodes_definable (he : e.val ∈ S) : S.DefinableMap LRV (addCodes (r := r) e) := by
  rintro (i | j)
  · refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfAdd)).comp
      (show S.DefinableMap LRV (fun z : Fin 1 ⊕ Fin r → M => ![z (.inl i), e.val]) from ?_)
    intro k
    fin_cases k
    · exact Set.DefinableFun.proj LRV
    · exact LRV.definableFun_const _ he
  · exact Set.DefinableFun.proj LRV

theorem addCodes_decode (z : (rawMixedSpace (M := M) 1 r).domain) :
    addCodes e z.val = mixedValues (addPt e ((rawMixedSpace (M := M) 1 r).decode z)) := by
  have hd := mixedValues_decode (M := M) (n := 1) (r := r) z
  funext i
  cases i with
  | inl i =>
    have h1 := congrFun hd (.inl i)
    show iVFAdd (z.val (.inl i)) e.val = _
    rw [← h1]
    rfl
  | inr j =>
    have h1 := congrFun hd (.inr j)
    show z.val (.inr j) = _
    rw [← h1]
    rfl

omit [M ⊨ Axioms.ACVF] in
theorem decode_inl (z : (rawMixedSpace (M := M) 1 r).domain) :
    vfValues ((rawMixedSpace (M := M) 1 r).decode z).1 = fun i => z.val (.inl i) := by
  have hd := mixedValues_decode (M := M) (n := 1) (r := r) z
  funext i
  exact congrFun hd (.inl i)

/-- The shifted set is definable. -/
theorem shiftSet_definable (hW : (rawMixedSpace (M := M) 1 r).Definable S W)
    (hBad : S.Definable LRV (vfValues '' Bad)) (he : e.val ∈ S) :
    (rawMixedSpace (M := M) 1 r).Definable S (shiftSet W Bad (fun _ => e)) := by
  have hraw : S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage W) := hW
  have huniv : S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage Set.univ) :=
    (DefSet.univ (rawMixedSpace (M := M) 1 r) S).definable
  have hB := hBad.preimage_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin r)
  have h := (hraw.sdiff hB).union ((hB.inter (hraw.preimage_map (addCodes_definable e he))).inter huniv)
  show S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage (shiftSet W Bad (fun _ => e)))
  convert h using 1
  ext z
  constructor
  · rintro ⟨hz, hp | hp⟩
    · refine Or.inl ⟨⟨hz, hp.2⟩, ?_⟩
      rintro ⟨a, ha, hae⟩
      apply hp.1
      have h1 := decode_inl (r := r) ⟨z, hz⟩
      have h2 : a = ((rawMixedSpace (M := M) 1 r).decode ⟨z, hz⟩).1 := vfValues_injective (hae.trans h1.symm)
      rw [← h2]
      exact ha
    · refine Or.inr ⟨⟨⟨_, hp.1, decode_inl (r := r) ⟨z, hz⟩⟩, ?_⟩, hz, Set.mem_univ _⟩
      show addCodes e z ∈ (rawMixedSpace (M := M) 1 r).preimage W
      have h1 := addCodes_decode (r := r) e ⟨z, hz⟩
      rw [show addCodes e z = addCodes e (⟨z, hz⟩ : (rawMixedSpace (M := M) 1 r).domain).val from rfl, h1]
      refine ⟨mixedValues_mem_domain _, ?_⟩
      rw [decode_mixedValues]
      exact hp.2
  · rintro (⟨⟨hz, hp⟩, hnB⟩ | ⟨⟨⟨a, ha, hae⟩, hgz, hdec⟩, hz, -⟩)
    · refine ⟨hz, Or.inl ⟨fun hb => hnB ⟨_, hb, decode_inl (r := r) ⟨z, hz⟩⟩, hp⟩⟩
    · refine ⟨hz, Or.inr ⟨?_, ?_⟩⟩
      · have h1 := decode_inl (r := r) ⟨z, hz⟩
        have h2 : a = ((rawMixedSpace (M := M) 1 r).decode ⟨z, hz⟩).1 := vfValues_injective (hae.trans h1.symm)
        rw [← h2]
        exact ha
      · have h1 := addCodes_decode (r := r) e ⟨z, hz⟩
        have h2 : (rawMixedSpace (M := M) 1 r).decode ⟨addCodes e z, hgz⟩ =
            addPt e ((rawMixedSpace (M := M) 1 r).decode ⟨z, hz⟩) := by
          have h3 := decode_mixedValues (M := M) (n := 1) (r := r)
            (addPt e ((rawMixedSpace (M := M) 1 r).decode ⟨z, hz⟩))
          rw [← h3]
          congr 1
          exact Subtype.ext h1
        show addPt e ((rawMixedSpace (M := M) 1 r).decode ⟨z, hz⟩) ∈ W
        rw [← h2]
        exact hdec

variable {W Bad}

/-- The shifted set is `VF`-bounded. -/
theorem shiftSet_vfBounded (hVF : VFBounded W) : VFBounded (shiftSet W Bad (fun _ => e)) := by
  obtain ⟨γ, hγ⟩ := hVF
  obtain ⟨β, hβγ, hβ⟩ := exists_value_bound γ (fun _ : Fin 1 => e)
  refine ⟨β, ?_⟩
  rintro p (⟨-, hp⟩ | ⟨-, hp⟩) i
  · exact (show β.val ≤ γ.val from hβγ).trans (hγ p hp i)
  · have h1 : γ.val ≤ vfValue (p.1 i + e) := hγ _ hp i
    have h2 := min_le_value_of_sub (p.1 i + e) (p.1 i)
    rw [add_sub_cancel_left] at h2
    exact (le_min ((show β.val ≤ γ.val from hβγ).trans h1) (hβ i)).trans h2

end ShiftDefinable

/-! ### The regularization -/

include h00 hc hκ hs hv in
/-- **Regularization of a definable family over `VF`.** Let `W ⊆ VF × RVʳ` be definable over `S`,
`VF`-bounded, with doubly bounded labels, none of them zero. There is a finite `S`-definable
`C ⊆ VF` such that for every nonzero point `e` of `S` with a named value larger than the distances
between distinct points of `C`, the set

`W* = {(a, t) | a ∉ Bad, (a, t) ∈ W} ∪ {(a, t) | a ∈ Bad, (a + e, t) ∈ W}`, `Bad = ⋃_{c ∈ C} 𝔬(c, v(e))`,

is proper invariant. Its fibre at `a` is the fibre of `W` at `a` or at `a + e` (`shiftSet_mem`). -/
theorem exists_shift_regularization {S : Set M} (W : Set (Mixed M 1 r))
    (hW : (rawMixedSpace (M := M) 1 r).Definable S W)
    (hNZ : ∀ p ∈ W, ∀ i, (p.2 i).val ≠ iRVZero)
    (hVF : VFBounded W) (hRV : RVSupportDoublyBounded W) :
    ∃ C : Set (Fin 1 → VF M), C.Finite ∧ S.Definable LRV (vfValues '' C) ∧
      ∀ (e : VF M) (he0 : e ≠ 0), e.val ∈ S → GammaNamed S (finiteValue e he0) →
        (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → vfValue (c 0 - c' 0) < vfValue e) →
        ProperInvariant S (shiftSet W (badSet C (finiteValue e he0)) (fun _ => e)) := by
  obtain ⟨C, hCf, hCdef, hC⟩ := fibres_clopen_off_finite h00 hc hκ hs hv W hW hNZ
  refine ⟨C, hCf, hCdef, fun e he0 heS hγ hsep => ?_⟩
  exact shiftSet_proper h00 hc hκ hs hv
    (shiftSet_definable W _ e hW (badSet_definable hCdef hγ) heS)
    (shiftSet_vfBounded e hVF) hRV (badSet_isClopen hv hCf e he0) (subset_badSet C _)
    (badSet_add_not_mem hv e he0 hsep) hC

end FourierSection2.Bounded
