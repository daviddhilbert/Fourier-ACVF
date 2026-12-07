import FourierSection5.QuestionCRenormPieces
import FourierSection5.QuestionCChartAlgebra
import FourierSection5.QuestionCImplicitBall
import FourierSection5.QuestionCMain
import Section8.GenericOutputBall
import Section4.PolynomialCover
import «section 2».CorrespondenceImages

/-!
# Closed definable tubes

The relative frontier gluing step produces a tube for a closed subset from tubes
for the ambient set and the relative frontier. The algebraic step extends the finite chart
construction of `QuestionCPolyTube` to common zero loci of named ideals. The
uniform signed distribution uses both test differences. Agreement on arbitrary
admissible tests follows from separation of named Jacobian classes.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

noncomputable section

open Classical Filter Topology FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section8
open SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S T : Setting M} {n : ℕ}

local notation "X" k => (Fin k → VF M)
local notation "Poly" k => MvPolynomial (Fin k) (VF M)

abbrev qcBase (S : Setting M) : Set M := S.C.base

abbrev qcDef (S : Setting M) (B : Set (X n)) : Prop :=
  (qcBase S).Definable LRV (vfValues '' B)

abbrev qcBdd (B : Set (X n)) : Prop :=
  ∃ γ : Gamma M, ∀ x ∈ B, ∀ i, γ.val ≤ vfValue (x i)

/-- A definable continuous retraction onto a set from a clopen neighbourhood,
with strict coordinatewise displacement bound. -/
structure ClosedTube (S : Setting M) (B : Set (X n)) where
  W : Set (X n)
  r : (X n) → (X n)
  W_def : qcDef S W
  graph_def : (qcBase S).Definable LRV (vfCorrespondenceGraph W (fun x => {r x}))
  clopen : IsClopen W
  cont : ContinuousOn r W
  fixes : ∀ x ∈ B, x ∈ W ∧ r x = x
  lands : ∀ x ∈ W, r x ∈ B
  small : ∀ x ∈ W, ∀ i, Valued.v (x i - r x i) < 1

private theorem identity_graph_definable {B : Set (X n)} (hB : qcDef S B) :
    (qcBase S).Definable LRV (vfCorrespondenceGraph B (fun x => {x})) := by
  let J := Fin n ⊕ Fin n
  have heq (i : Fin n) : (qcBase S).Definable LRV {z : J → M | z (.inl i) = z (.inr i)} :=
    (Set.DefinableFun.proj LRV (i := (.inl i : J))).ofPred_eq
      (Set.DefinableFun.proj LRV (i := (.inr i : J)))
  convert (hB.preimage_comp (Sum.inl : Fin n → J)).inter
    (Set.definable_iInter_of_finite heq) using 1
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hyx : y = x := hy
    subst y
    exact ⟨⟨x, hx, rfl⟩, Set.mem_iInter.mpr fun _ => rfl⟩
  · rintro ⟨⟨x, hx, hleft⟩, heq⟩
    refine ⟨x, hx, x, rfl, ?_⟩
    funext i
    rcases i with i | i
    · exact congrFun hleft i
    · exact (congrFun hleft i).trans (Set.mem_iInter.mp heq i)

namespace ClosedTube

variable {B : Set (Fin n → VF M)}

def ofClopen (hB : qcDef S B) (hc : IsClopen B) : ClosedTube S B := {
  W := B
  r := id
  W_def := hB
  graph_def := identity_graph_definable hB
  clopen := hc
  cont := continuous_id.continuousOn
  fixes := fun x hx => ⟨hx, rfl⟩
  lands := fun x hx => hx
  small := fun _ _ _ => by simp }

def empty (S : Setting M) (n : ℕ) : ClosedTube S (∅ : Set (X n)) :=
  ofClopen (by rw [qcDef, Set.image_empty]; exact Set.definable_empty) isClopen_empty

def hit (R : ClosedTube S B) (V : Set (X n)) : Set (X n) :=
  {x ∈ R.W | R.r x ∈ V}

theorem hit_definable (R : ClosedTube S B) (hST : qcBase S ⊆ qcBase T)
    {V : Set (X n)} (hd : qcDef T V) : qcDef T (R.hit V) :=
  vf_map_preimage_definable R.W R.r (R.graph_def.mono hST) V hd

theorem hit_clopen (R : ClosedTube S B) {V : Set (X n)} (hc : IsClopen V) :
    IsClopen (R.hit V) :=
  R.cont.preimage_isClopen_of_isClopen R.clopen hc

theorem hit_bounded (R : ClosedTube S B) {V : Set (X n)} (hb : qcBdd V) : qcBdd (R.hit V) := by
  obtain ⟨γ, hγ⟩ := hb
  let e := maxPt (gPt γ) 1
  have he : e ≠ 0 := (Valuation.pos_iff _).mp ((v_pos (gPt_ne γ)).trans_le (le_maxPt_left _ _))
  refine ⟨finiteValue e he, fun x hx i => gamma_le_vfValue_of_v_le he ?_⟩
  have hr : Valued.v (R.r x i) ≤ Valued.v (gPt γ) :=
    (vle_iff _ _).mp (by rw [← finiteValue_val (gPt γ) (gPt_ne γ), finiteValue_gPt]; exact hγ _ hx.2 i)
  have hd : Valued.v (x i - R.r x i) ≤ Valued.v e :=
    (R.small x hx.1 i).le.trans ((map_one Valued.v).symm.le.trans (le_maxPt_right _ _))
  simpa only [sub_add_cancel] using Valuation.map_add_le Valued.v hd
    (hr.trans (le_maxPt_left (gPt γ) 1))

theorem mem_hit_at_root (R : ClosedTube S B) (V : Set (X n)) {x : X n} (hx : x ∈ B) :
    x ∈ R.hit V ↔ x ∈ V := by
  obtain ⟨hxW, hr⟩ := R.fixes x hx
  change (x ∈ R.W ∧ R.r x ∈ V) ↔ x ∈ V
  simp [hxW, hr]

theorem hit_eq_empty (R : ClosedTube S B) {V : Set (X n)} (h : Disjoint V B) :
    R.hit V = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  exact fun x hx => Set.disjoint_left.mp h hx.2 (R.lands x hx.1)

private theorem closedTubeBox_clopen (e : VF M) (he : e ≠ 0) :
    IsClopen {x : Fin n → VF M | InBox e x} := by
  have h (i : Fin n) : IsClopen {x : Fin n → VF M | Valued.v (x i) ≤ Valued.v e} := by
    have he' : Valued.v.restrict e ≠ 0 := Valued.v.restrict.ne_zero_iff.mpr he
    convert (Valued.isClopen_closedBall (VF M) he').preimage (continuous_apply i : Continuous (fun x : Fin n → VF M => x i)) using 1
    ext x
    exact (Valuation.restrict_le_iff Valued.v).symm
  convert isClopen_iInter_of_finite h using 1
  ext x
  exact (Set.mem_iInter (s := fun i : Fin n => {x : Fin n → VF M | Valued.v (x i) ≤ Valued.v e})).symm

private theorem closedTubeBox_definable (T : Setting M) (e : VF M)
    (he : e.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' {x : Fin n → VF M | InBox e x}) := by
  let A : Set M := T.C.base
  have hi (i : Fin n) : A.Definable LRV {z : Fin n → M | iLe (iRv e.val) (iRv (z i))} :=
    rvCode_compare_definable
      (rv_scalarCode_definable (LRV.definableFun_const (Fin n) he))
      (rv_scalarCode_definable (Set.DefinableFun.proj LRV (i := i)))
  convert (SpecialTransformations.Section8.vfRawUniverse_definable A n).inter
    (Set.definable_iInter_of_finite hi) using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => (x i).property, Set.mem_iInter.mpr fun i =>
      (FourierSection4.Bdd.v_le_iff_iLe e (x i)).mp (hx i)⟩
  · rintro ⟨hv, hz⟩
    let x : Fin n → VF M := fun i => ⟨z i, hv i⟩
    exact ⟨x, fun i => (FourierSection4.Bdd.v_le_iff_iLe e (x i)).mpr (Set.mem_iInter.mp hz i), rfl⟩

private theorem near_clopen (R : ClosedTube S B) (γ : Gamma M) :
    IsClopen {x ∈ R.W | R.r x ∈ vfBall x γ} := by
  have h := (R.cont.sub continuous_id.continuousOn).preimage_isClopen_of_isClopen R.clopen
    ⟨vfBall_isClosed (0 : Fin n → VF M) γ, vfBall_isOpen modelValued_compatible _ _⟩
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  apply and_congr_right
  intro _
  change (∀ i, γ.val < vfValue (R.r x i - x i)) ↔
    ∀ i, γ.val < vfValue ((R.r x - x) i - (0 : Fin n → VF M) i)
  have hi (i : Fin n) : R.r x i - x i - (0 : VF M) = R.r x i - x i := sub_zero _
  simp only [Pi.sub_apply, Pi.zero_apply, hi]

private theorem near_definable (R : ClosedTube S B) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (γ : Gamma M) (hγ : (gPt γ).val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' {x ∈ R.W | R.r x ∈ vfBall x γ}) := by
  let A : Set M := T.C.base
  let J := Fin n ⊕ Fin n
  have hcmp (i : Fin n) : A.Definable LRV {z : J → M |
      ¬ iLe (iRv (iVFAdd (z (.inr i)) (iVFNeg (z (.inl i))))) (iRv (gPt γ).val)} :=
    (rvCode_compare_definable
      (rv_scalarCode_definable (scalarSubCode_definable
        (Set.DefinableFun.proj LRV (i := (.inr i : J)))
        (Set.DefinableFun.proj LRV (i := (.inl i : J)))))
      (rv_scalarCode_definable (LRV.definableFun_const J hγ))).compl
  convert ((R.graph_def.mono hST).inter (Set.definable_iInter_of_finite hcmp)).image_comp
    (Sum.inl : Fin n → J) using 1
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨Sum.elim (vfValues x) (vfValues (R.r x)), ⟨⟨x, hx, R.r x, rfl, rfl⟩, ?_⟩, rfl⟩
    exact Set.mem_iInter.mpr fun i =>
      (v_lt_iff_not_iLe _ _).mp ((lt_gPt_iff γ _).mpr (hn i))
  · rintro ⟨a, ⟨⟨x, hx, y, hy, hya⟩, ha⟩, hz⟩
    have hyr : y = R.r x := Set.mem_singleton_iff.mp hy
    subst y
    subst a
    refine ⟨x, ⟨hx, fun i => ?_⟩, hz⟩
    exact (lt_gPt_iff γ _).mp ((v_lt_iff_not_iLe _ _).mpr (Set.mem_iInter.mp ha i))

/-- On a bounded box, a single radius forces points close to the target to lie in the
tube and makes their retraction as close as prescribed. -/
theorem approach (R : ClosedTube S B) (e : VF M) (he : e ≠ 0) (γ : Gamma M) :
    ∃ β : Gamma M, ∀ x, InBox e x → (∃ b ∈ B, x ∈ vfBall b β) →
      x ∈ R.W ∧ R.r x ∈ vfBall x γ := by
  let T := sce S (gPt γ) e
  have hST : qcBase S ⊆ qcBase T := base_subset_ext0 S _
  let N : Set (X n) := {x ∈ R.W | R.r x ∈ vfBall x γ}
  let U : Set (X n) := {x | InBox e x} \ N
  have hd : qcDef T U := vf_sdiff_definable _ _
    (closedTubeBox_definable T e (e_mem_sce S (gPt γ) e))
    (R.near_definable hST γ (c_mem_sce S (gPt γ) e))
  have hc : IsClopen U := (closedTubeBox_clopen e he).diff (R.near_clopen γ)
  have hb : qcBdd U :=
    ⟨finiteValue e he, fun _ hx i => gamma_le_vfValue_of_v_le he (hx.1 i)⟩
  obtain ⟨β, _, hinv⟩ := clopen_has_named_invariant_radius T.C.model00 T.hc
    T.C.uncountable T.C.saturated modelValued_compatible U hd hc hb
  refine ⟨β, fun x hx ⟨b, hb, hxb⟩ => ?_⟩
  by_contra hbad
  have hbU : b ∈ U := (hinv x b hxb).mp ⟨hx, hbad⟩
  obtain ⟨hbW, hfix⟩ := R.fixes b hb
  exact hbU.2 ⟨hbW, hfix.symm ▸ mem_vfBall_self b γ⟩

/-- The bounded-box approach property in terms of nonzero VF radius codes. -/
theorem approach_ballV (R : ClosedTube S B) (e : VF M) (he : e ≠ 0)
    (c : VF M) (hc : c ≠ 0) :
    ∃ d : VF M, d ≠ 0 ∧ ∀ x, InBox e x → (∃ b ∈ B, x ∈ ballV b d) →
      x ∈ R.W ∧ R.r x ∈ ballV x c := by
  obtain ⟨β, hβ⟩ := R.approach e he (finiteValue c hc)
  refine ⟨gPt β, gPt_ne β, fun x hx ⟨b, hb, hxb⟩ => ?_⟩
  rw [ballV_eq b (gPt_ne β), finiteValue_gPt] at hxb
  rw [ballV_eq x hc]
  exact hβ x hx ⟨b, hb, hxb⟩

theorem r_mem_base (R : ClosedTube S B) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hxW : x ∈ R.W) :
    ∀ i, (R.r x i).val ∈ (T.C.base : Set M) := by
  let A : Set M := T.C.base
  let fill (z : Fin n → M) := Sum.elim (vfValues x) z
  have hfill : A.DefinableMap LRV fill := by
    rintro (i | i)
    · exact LRV.definableFun_const _ (hx i)
    · exact Set.DefinableFun.proj LRV
  let Y := fill ⁻¹' vfCorrespondenceGraph R.W (fun a => {R.r a})
  have hY : A.Definable LRV Y := (R.graph_def.mono hST).preimage_map hfill
  have hmem (z : Fin n → M) : z ∈ Y ↔ z = vfValues (R.r x) := by
    constructor
    · rintro ⟨a, ha, y, hy, he⟩
      have hax : a = x := vfValues_injective (funext fun i => congrFun he (.inl i))
      subst a
      have hyr : y = R.r x := Set.mem_singleton_iff.mp hy
      subst y
      exact funext fun i => (congrFun he (.inr i)).symm
    · rintro rfl
      exact ⟨x, hxW, R.r x, rfl, rfl⟩
  intro i
  apply T.hdcl
  refine (definableClosureAt_iff_raw T.hc _ .vf _).mpr ⟨?_, (R.r x i).property⟩
  change A.Definable LRV {z : Fin 1 → M | z 0 = (R.r x i).val}
  convert hY.image_comp (fun _ : Fin 1 => i) using 1
  ext z
  constructor
  · intro hz
    exact ⟨vfValues (R.r x), (hmem _).mpr rfl, funext fun j => by fin_cases j; exact hz.symm⟩
  · rintro ⟨y, hy, rfl⟩
    rw [(hmem _).mp hy]
    rfl

end ClosedTube

/-- Glue a tube for a closed subset using a tube for its frontier in the ambient set. -/
theorem closedTube_of_frontier {A B : Set (X n)} (hBA : B ⊆ A)
    (hd : qcDef S B) (hc : IsClosed B) (tA : ClosedTube S A)
    (tF : ClosedTube S
      (Subtype.val '' frontier ((Subtype.val : A → X n) ⁻¹' B))) :
    Nonempty (ClosedTube S B) := by
  let C : Set A := Subtype.val ⁻¹' B
  let U : Set A := Subtype.val ⁻¹' tF.W
  let N : Set (X n) := B ∪ (A ∩ tF.W)
  let s : (X n) → (X n) := B.piecewise id tF.r
  have hC : IsClosed C := hc.preimage continuous_subtype_val
  have hU : IsClopen U := tF.clopen.preimage continuous_subtype_val
  have hF : frontier C ⊆ U := fun a ha => (tF.fixes a ⟨a, ha, rfl⟩).1
  have hFB : Subtype.val '' frontier C ⊆ B := by
    rintro _ ⟨a, ha, rfl⟩
    change a ∈ C
    rw [← hC.closure_eq]
    exact frontier_subset_closure ha
  have hNcl : IsClopen (C ∪ U) := by
    refine ⟨hC.union hU.isClosed, ?_⟩
    have he : C ∪ U = interior C ∪ U := by
      apply Set.Subset.antisymm _ (Set.union_subset_union_left _ interior_subset)
      rintro a (ha | ha)
      · by_cases hi : a ∈ interior C
        · exact Or.inl hi
        · exact Or.inr (hF ⟨subset_closure ha, hi⟩)
      · exact Or.inr ha
    rw [he]
    exact isOpen_interior.union hU.isOpen
  have hsc : ContinuousOn (s ∘ (Subtype.val : A → X n)) (C ∪ U) := by
    have hFC : frontier C ⊆ C := fun a ha => hFB ⟨a, ha, rfl⟩
    have hEq : C ∩ frontier C = U ∩ frontier C :=
      (Set.inter_eq_right.mpr hFC).trans
        (Set.inter_eq_right.mpr hF).symm
    have hmatch : Set.EqOn (Subtype.val : A → X n) (tF.r ∘ Subtype.val)
        (C ∩ frontier C) := fun a ha => (tF.fixes a ⟨a, ha.2, rfl⟩).2.symm
    have hright : ContinuousOn (tF.r ∘ (Subtype.val : A → X n)) U :=
      tF.cont.comp continuous_subtype_val.continuousOn (fun _ ha => ha)
    have h := continuousOn_piecewise_ite continuous_subtype_val.continuousOn hright hEq hmatch
    have he : C.ite C U = C ∪ U := by
      ext a
      by_cases ha : a ∈ C <;> simp [Set.ite, ha]
    rw [he] at h
    exact h.congr (by intro a _; rfl)
  have hAdef : qcDef S A := by
    have he : tA.r '' tA.W = A := by
      ext y
      exact ⟨fun ⟨x, hx, he⟩ => he ▸ tA.lands x hx,
        fun hy => ⟨y, (tA.fixes y hy).1, (tA.fixes y hy).2⟩⟩
    rw [← he]
    exact vf_map_image_definable tA.W tA.r tA.graph_def
  have hN : qcDef S N := by
    rw [qcDef, show N = B ∪ (A ∩ tF.W) from rfl, Set.image_union,
      Set.image_inter vfValues_injective]
    exact hd.union (hAdef.inter tF.W_def)
  have hNB : qcDef S (N \ B) := vf_sdiff_definable N B hN hd
  have hsgraph : (qcBase S).Definable LRV (vfCorrespondenceGraph N (fun x => {s x})) := by
    have hcut : N \ B ⊆ tF.W := by
      rintro x ⟨hx | hx, hn⟩
      · exact (hn hx).elim
      · exact hx.2
    convert (identity_graph_definable hd).union
      (vf_map_restrict_definable tF.W (N \ B) hcut hNB tF.r tF.graph_def) using 1
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, he⟩
      by_cases hb : x ∈ B
      · exact Or.inl ⟨x, hb, y, by simpa [s, Set.piecewise, hb] using hy, he⟩
      · exact Or.inr ⟨x, ⟨hx, hb⟩, y, by simpa [s, Set.piecewise, hb] using hy, he⟩
    · rintro (⟨x, hx, y, hy, he⟩ | ⟨x, hx, y, hy, he⟩)
      · exact ⟨x, Or.inl hx, y, by simpa [s, Set.piecewise, hx] using hy, he⟩
      · exact ⟨x, hx.1, y, by simpa [s, Set.piecewise, hx.2] using hy, he⟩
  let W := tA.hit N
  have hW : qcDef S W := tA.hit_definable (Set.Subset.rfl) hN
  have hgraph : (qcBase S).Definable LRV
      (vfCorrespondenceGraph W (fun x => {s (tA.r x)})) := by
    have hrestr := vf_map_restrict_definable tA.W W (fun _ hx => hx.1) hW tA.r tA.graph_def
    simpa only [Set.image_singleton] using
      vfCorrespondenceGraph_image_definable W (fun x => {tA.r x}) hrestr N
        (fun x hx y hy => (Set.mem_singleton_iff.mp hy).symm ▸ hx.2) s hsgraph
  have hmap : Continuous (fun x : tA.W => (⟨tA.r x, tA.lands x x.property⟩ : A)) :=
    (continuousOn_iff_continuous_domRestrict.mp tA.cont).subtype_mk _
  have hWcl : IsClopen W := by
    have h := hNcl.preimage hmap
    have he : (fun x : tA.W => (⟨tA.r x, tA.lands x x.property⟩ : A)) ⁻¹' (C ∪ U) =
        Subtype.val ⁻¹' W := by
      ext x
      exact ⟨fun hx => ⟨x.property, hx.elim Or.inl (fun hu => Or.inr ⟨tA.lands x x.property, hu⟩)⟩,
        fun hx => hx.2.elim Or.inl (fun hu => Or.inr hu.2)⟩
    rw [he] at h
    have hw : tA.W ∩ W = W := Set.inter_eq_right.mpr fun _ hx => hx.1
    refine ⟨?_, ?_⟩
    · rw [← hw]
      exact tA.clopen.isClosed.inter_preimage_val_iff.mp h.isClosed
    · rw [← hw]
      exact tA.clopen.isOpen.inter_preimage_val_iff.mp h.isOpen
  refine ⟨{
    W := W
    r := s ∘ tA.r
    W_def := hW
    graph_def := hgraph
    clopen := hWcl
    cont := ?_
    fixes := ?_
    lands := ?_
    small := ?_ }⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Continuous (fun x : W => (⟨x, x.property.1⟩ : tA.W)) :=
      continuous_subtype_val.subtype_mk _
    have hmaps : Set.MapsTo ((fun x : tA.W => (⟨tA.r x, tA.lands x x.property⟩ : A)) ∘
        (fun x : W => (⟨x, x.property.1⟩ : tA.W))) Set.univ (C ∪ U) :=
      fun x _ => x.property.2.elim Or.inl (fun hu => Or.inr hu.2)
    exact continuousOn_univ.mp (hsc.comp (hmap.comp hsub).continuousOn hmaps)
  · intro x hx
    obtain ⟨hxW, he⟩ := tA.fixes x (hBA hx)
    exact ⟨⟨hxW, he.symm ▸ Or.inl hx⟩, by simp [s, he, Set.piecewise, hx]⟩
  · intro x hx
    by_cases hb : tA.r x ∈ B
    · simp [s, Set.piecewise, hb]
    · have hFmem := (hx.2.resolve_left hb).2
      simpa [s, Function.comp_def, Set.piecewise, hb] using hFB (tF.lands _ hFmem)
  · intro x hx i
    have hs : Valued.v (tA.r x i - s (tA.r x) i) < 1 := by
      by_cases hb : tA.r x ∈ B
      · simp [s, hb]
      · simpa [s, Set.piecewise, hb] using tF.small _ (hx.2.resolve_left hb).2 i
    change Valued.v (x i - s (tA.r x) i) < 1
    rw [← map_one (Valued.v : Valuation (VF M) (ModelValueGroup M))]
    exact v_sub_lt_trans
      (by rw [map_one]; exact tA.small x hx.1 i)
      (by rw [map_one]; exact hs)

/-- Expresses the relative frontier in the ambient VF space. -/
theorem relativeFrontier_eq {A B : Set (X n)} (hBA : B ⊆ A) :
    Subtype.val '' frontier ((Subtype.val : A → X n) ⁻¹' B) =
      A ∩ (closure B ∩ closure (A \ B)) := by
  have hB : (Subtype.val : A → X n) '' (Subtype.val ⁻¹' B) = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact fun hx => ⟨⟨x, hBA hx⟩, hx, rfl⟩
  have hD : (Subtype.val : A → X n) '' ((Subtype.val : A → X n) ⁻¹' B)ᶜ = A \ B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · exact fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  rw [frontier_eq_closure_inter_closure]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hB ▸ closure_subtype.mp hy.1, hD ▸ closure_subtype.mp hy.2⟩
  · rintro ⟨hxA, hxB, hxD⟩
    exact ⟨⟨x, hxA⟩, ⟨closure_subtype.mpr (hB.symm ▸ hxB),
      closure_subtype.mpr (hD.symm ▸ hxD)⟩, rfl⟩

/-- The valuation-topological frontier relative to a base-definable set is definable over
that same base after inclusion into the ambient space. -/
theorem qcDef_relativeFrontier {A B : Set (X n)} (hBA : B ⊆ A)
    (hA : qcDef S A) (hB : qcDef S B) :
    qcDef S (Subtype.val '' frontier ((Subtype.val : A → X n) ⁻¹' B)) := by
  rw [relativeFrontier_eq hBA]
  have hD : qcDef S (A \ B) := by
    unfold qcDef
    rw [Set.image_sdiff vfValues_injective]
    exact hA.inter hB.compl
  unfold qcDef
  rw [Set.image_inter vfValues_injective, Set.image_inter vfValues_injective]
  exact hA.inter ((vf_closure_definable modelValued_compatible B hB).inter
    (vf_closure_definable modelValued_compatible (A \ B) hD))

section AlgebraicCharts

open MvPolynomial

universe u v w

variable {K : Type u} {σ : Type v} [Field K]

/-- A chart with a distinguished prime over the input ideal. The single guard
multiplier certifies every element of that prime, including every generator of the
input ideal. -/
structure IdealRelChart (I : Ideal (MvPolynomial σ K)) where
  P : Ideal (MvPolynomial σ K)
  prime : P.IsPrime
  le_prime : I ≤ P
  chart : RelChart (0 : MvPolynomial σ K)
  atPrime : chart.AtPrime P

namespace IdealRelChart

variable {I : Ideal (MvPolynomial σ K)} (c : IdealRelChart I)

theorem certificate {f : MvPolynomial σ K} (hf : f ∈ I) :
    c.chart.s * f ∈ Ideal.span (Set.range c.chart.q) :=
  c.atPrime.2.2.2.2.1 f (c.le_prime hf)

theorem contains_iff {E : Type w} [Field E] (φ : K →+* E) (x : σ → E) :
    c.chart.Contains φ x ↔
      c.P ≤ RingHom.ker (eval₂Hom φ x) ∧
        eval₂Hom φ x (c.chart.s * c.chart.delta) ≠ 0 := by
  rw [map_mul]
  constructor
  · intro h
    refine ⟨fun f hf => ?_, h.2⟩
    have hspan : Ideal.span (Set.range c.chart.q) ≤ RingHom.ker (eval₂Hom φ x) :=
      Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => RingHom.mem_ker.mpr (h.1 i))
    have hz := RingHom.mem_ker.mp (hspan (c.atPrime.2.2.2.2.1 f hf))
    rw [map_mul] at hz
    exact RingHom.mem_ker.mpr ((mul_eq_zero.mp hz).resolve_left (left_ne_zero_of_mul h.2))
  · intro h
    exact ⟨fun i => RingHom.mem_ker.mp (h.1 (c.atPrime.1 i)), h.2⟩

theorem ideal_le_ker_of_contains {E : Type w} [Field E] (φ : K →+* E) (x : σ → E)
    (h : c.chart.Contains φ x) :
    I ≤ RingHom.ker (eval₂Hom φ x) :=
  c.le_prime.trans ((c.contains_iff φ x).mp h).1

end IdealRelChart

section IdealAtlas

variable [Finite σ]

private def idealAtlasCovers (I J : Ideal (MvPolynomial σ K))
    (charts : List (IdealRelChart I)) : Prop :=
  ∀ Q : Ideal (MvPolynomial σ K), Q.IsPrime → J ≤ Q →
    ∃ c ∈ charts, c.P ≤ Q ∧ c.chart.s * c.chart.delta ∉ Q

private theorem idealAtlas_of_minimalPrimes {I J : Ideal (MvPolynomial σ K)}
    (h : ∀ P ∈ J.minimalPrimes, ∃ atlas, idealAtlasCovers I P atlas) :
    ∃ atlas, idealAtlasCovers I J atlas := by
  classical
  let : Finite J.minimalPrimes :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ K) J).to_subtype
  let : Fintype J.minimalPrimes := Fintype.ofFinite _
  choose atlas hatlas using fun p : J.minimalPrimes => h p p.2
  refine ⟨(Finset.univ.toList : List J.minimalPrimes).flatMap atlas, ?_⟩
  intro Q hQ hJQ
  let := hQ
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hJQ
  obtain ⟨c, hc, hle, hg⟩ := hatlas ⟨P, hP⟩ Q hQ hPQ
  exact ⟨c, List.mem_flatMap.mpr ⟨⟨P, hP⟩, by simp, hc⟩, hle, hg⟩

variable [CharZero K]


private theorem idealAtlas_of_prime (I P : Ideal (MvPolynomial σ K))
    (hP : P.IsPrime) (hIP : I ≤ P) :
    ∃ atlas, idealAtlasCovers I P atlas := by
  classical
  induction P using WellFoundedGT.induction with
  | ind P ih =>
    let := hP
    obtain ⟨chart, hchart⟩ := exists_chart_at_prime 0 P P.zero_mem
    let c : IdealRelChart I := ⟨P, hP, hIP, chart, hchart⟩
    let g := chart.s * chart.delta
    have hg : g ∉ P := fun h => (hP.mem_or_mem h).elim hchart.2.1 hchart.2.2.1
    let J := P ⊔ Ideal.span {g}
    have hPJ : P < J := left_lt_sup.mpr (mt P.span_singleton_le_iff_mem.mp hg)
    obtain ⟨atlas, hatlas⟩ := idealAtlas_of_minimalPrimes (I := I) (J := J) (by
      intro Q hQ
      have hJQ := hQ.1.2
      exact ih Q (hPJ.trans_le hJQ) hQ.1.1 (hIP.trans (hPJ.le.trans hJQ)))
    refine ⟨c :: atlas, ?_⟩
    intro Q hQ hPQ
    by_cases hgQ : g ∈ Q
    · have hJQ : J ≤ Q := sup_le hPQ (Q.span_singleton_le_iff_mem.mpr hgQ)
      obtain ⟨d, hd, hdle, hdg⟩ := hatlas Q hQ hJQ
      exact ⟨d, List.mem_cons_of_mem _ hd, hdle, hdg⟩
    · exact ⟨c, by simp, hPQ, hgQ⟩

/-- A finite list of triangular charts describes the zero locus of an arbitrary
ideal in every field extension. Each chart retains a certificate for all the
equations of the ideal. -/
theorem exists_finite_ideal_atlas (I : Ideal (MvPolynomial σ K)) :
    ∃ atlas : List (IdealRelChart I),
      ∀ (E : Type w) [Field E] (φ : K →+* E) (x : σ → E),
        I ≤ RingHom.ker (eval₂Hom φ x) ↔ ∃ c ∈ atlas, c.chart.Contains φ x := by
  obtain ⟨atlas, hatlas⟩ := idealAtlas_of_minimalPrimes (I := I) (J := I)
    (fun P hP => idealAtlas_of_prime I P hP.1.1 hP.1.2)
  refine ⟨atlas, fun E _ φ x => ⟨?_, ?_⟩⟩
  · intro hx
    let f := eval₂Hom φ x
    obtain ⟨c, hc, hle, hg⟩ := hatlas (RingHom.ker f) (RingHom.ker_isPrime f) hx
    exact ⟨c, hc, (c.contains_iff φ x).mpr ⟨hle, hg⟩⟩
  · rintro ⟨c, _, hc⟩
    exact c.ideal_le_ker_of_contains φ x hc

end IdealAtlas

end AlgebraicCharts

section AlgebraicHull

open MvPolynomial

variable {M : Type} [sM : LRV.Structure M] [M ⊨ Axioms.ACVF] {n : ℕ}
variable (S : Setting M)

local notation "R" => MvPolynomial (Fin n) S.fieldBase.field
local notation "Pt" => (Fin n → VF M)

/-- The zero locus of an ideal of polynomials over the field of named elements. -/
def baseZeroLocus (I : Ideal R) : Set Pt :=
  {x | I ≤ RingHom.ker (eval₂Hom S.fieldBase.field.subtype x)}

/-- The ideal of named polynomials vanishing at every point of a set. -/
def baseVanishingIdeal (B : Set Pt) : Ideal R :=
  ⨅ x : B, RingHom.ker (eval₂Hom S.fieldBase.field.subtype x.val)

/-- The algebraic hull over the field of named elements. -/
def baseAlgebraicHull (B : Set Pt) : Set Pt :=
  baseZeroLocus S (baseVanishingIdeal S B)

theorem le_baseVanishingIdeal_iff {I : Ideal R} {B : Set Pt} :
    I ≤ baseVanishingIdeal S B ↔ B ⊆ baseZeroLocus S I := by
  simp only [baseVanishingIdeal, le_iInf_iff]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.property⟩

theorem subset_baseAlgebraicHull (B : Set Pt) :
    B ⊆ baseAlgebraicHull S B :=
  (le_baseVanishingIdeal_iff S).mp le_rfl

theorem baseAlgebraicHull_minimal {I : Ideal R} {B : Set Pt}
    (h : B ⊆ baseZeroLocus S I) :
    baseAlgebraicHull S B ⊆ baseZeroLocus S I :=
  fun _ hx => ((le_baseVanishingIdeal_iff S).mpr h).trans hx

theorem baseVanishingIdeal_hull (B : Set Pt) :
    baseVanishingIdeal S (baseAlgebraicHull S B) = baseVanishingIdeal S B := by
  apply le_antisymm
  · exact (le_baseVanishingIdeal_iff S).mpr
      ((subset_baseAlgebraicHull S B).trans (subset_baseAlgebraicHull S (baseAlgebraicHull S B)))
  · exact (le_baseVanishingIdeal_iff S).mpr Set.Subset.rfl

/-- One finite set of named generators cuts out the whole zero locus. -/
theorem baseZeroLocus_finite (I : Ideal R) :
    ∃ ps : Finset R, baseZeroLocus S I = ⋂ p : ps,
      {x | eval₂Hom S.fieldBase.field.subtype x p.val = 0} := by
  classical
  obtain ⟨ps, hps⟩ := Ideal.fg_of_isNoetherianRing I
  refine ⟨ps, ?_⟩
  ext x
  simp only [baseZeroLocus, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [← hps, Ideal.span_le]
  exact ⟨fun h p => RingHom.mem_ker.mp (h p.property),
    fun h p hp => RingHom.mem_ker.mpr (h ⟨p, hp⟩)⟩

theorem baseZeroLocus_isClosed (I : Ideal R) : IsClosed (baseZeroLocus S I) := by
  obtain ⟨ps, hps⟩ := baseZeroLocus_finite S I
  rw [hps]
  apply isClosed_iInter
  intro p
  simp only [coe_eval₂Hom, eval₂_eq_eval_map]
  exact isClosed_eq (MvPolynomial.continuous_eval _) continuous_const

private theorem basePolynomial_eval_code (p : R) :
    ∃ F : (Fin n → M) → M, (S.C.base : Set M).DefinableFun LRV F ∧
      ∀ x : Pt, F (vfValues x) = (eval₂Hom S.fieldBase.field.subtype x p).val := by
  let P := MvPolynomial.map S.fieldBase.field.subtype p
  have hbase (d : Fin n →₀ ℕ) : (P.coeff d).val ∈ (S.C.base : Set M) := by
    rw [MvPolynomial.coeff_map]
    exact (S.mem_fieldBase _).mp (p.coeff d).property
  have hcode := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0) P hbase
  change @Set.DefinableFun M LRV (@CanonicalStructure.normalize M sM) _ _
    (SpecialTransformations.Section5.mvPolynomialCode P) at hcode
  rw [normalize_eq_of_isCanonical S.hc] at hcode
  refine ⟨fun x => SpecialTransformations.Section5.mvPolynomialCode (m := 0) P (Sum.elim x Fin.elim0),
    hcode.comp (g := fun x => Sum.elim x Fin.elim0) (fun i => by
      rcases i with i | i
      · exact Set.DefinableFun.proj LRV
      · exact i.elim0), fun x => ?_⟩
  rw [coe_eval₂Hom, eval₂_eq_eval_map]
  exact SpecialTransformations.Section5.mvPolynomialCode_eq P _ x (fun _ => rfl)

/-- A named polynomial has a definable valuation-topological zero set. -/
theorem basePolynomial_zero_definable (p : R) :
    (S.C.base : Set M).Definable LRV
      (vfValues '' {x | eval₂Hom S.fieldBase.field.subtype x p = 0}) := by
  obtain ⟨F, hF, hFval⟩ := basePolynomial_eval_code S p
  have h0 : (S.C.base : Set M).DefinableFun LRV (fun _ : Fin n → M => (0 : VF M).val) :=
    LRV.definableFun_const _ S.zero_mem_base
  convert (vfRawUniverse_definable (S.C.base : Set M) n).inter (hF.ofPred_eq h0) using 1
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => (x i).property, (hFval x).trans (congrArg Subtype.val hx)⟩
  · rintro ⟨ha, hz⟩
    let x : Pt := fun i => ⟨a i, ha i⟩
    exact ⟨x, Subtype.ext ((hFval x).symm.trans hz), rfl⟩

theorem baseZeroLocus_definable (I : Ideal R) :
    (S.C.base : Set M).Definable LRV (vfValues '' baseZeroLocus S I) := by
  classical
  obtain ⟨ps, hps⟩ := baseZeroLocus_finite S I
  have hfs (p : ps) := basePolynomial_zero_definable S p.val
  convert (vfRawUniverse_definable (S.C.base : Set M) n).inter
    (Set.definable_iInter_of_finite hfs) using 1
  rw [hps]
  ext a
  simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => (x i).property, fun p => ⟨x, hx p, rfl⟩⟩
  · rintro ⟨ha, hp⟩
    let x : Pt := fun i => ⟨a i, ha i⟩
    refine ⟨x, fun p => ?_, rfl⟩
    obtain ⟨y, hy, he⟩ := hp p
    have hxy : y = x := vfValues_injective he
    rwa [← hxy]

theorem baseAlgebraicHull_geometry (B : Set Pt) :
    (S.C.base : Set M).Definable LRV (vfValues '' baseAlgebraicHull S B) ∧
      IsClosed (baseAlgebraicHull S B) :=
  ⟨baseZeroLocus_definable S _, baseZeroLocus_isClosed S _⟩

end AlgebraicHull

namespace FrontierSupport

variable {C : Set M}

/-- The finite list of VF polynomials below rv nodes. Zero polynomials
are harmless: their root multiset is empty and their RV value is constant. -/
private def term (p : Parameters C) (E : Subfield (VFType (M := M)))
    (hp : ∀ i (h : iVF (p.values i)), (⟨p.values i, h⟩ : VFType (M := M)) ∈ E) :
    LRV.Term (Fin p.length ⊕ Fin n) → List (MvPolynomial (Fin n) E)
  | .var _ => []
  | .func .rvMap ts => [MultivariateSyntax.toPolynomial p E hp (ts 0)]
  | .func _ ts => (List.finRange _).flatMap (fun i => term p E hp (ts i))

omit hM in
private theorem eval_rvMap {α : Type} (ts : Fin 1 → LRV.Term α) (v : α → M) :
    (Term.func Fn.rvMap ts).realize v = iRv ((ts 0).realize v) := by
  change Structure.funMap (L := LRV) Fn.rvMap (fun i => (ts i).realize v) = _
  have he : (fun i => (ts i).realize v) = ![(ts 0).realize v] := by
    funext i
    fin_cases i
    rfl
  rw [he]
  rfl

private theorem rv_term_eq_of_support (p : Parameters C) (E : Subfield (VFType (M := M)))
    (hp : ∀ i (h : iVF (p.values i)), (⟨p.values i, h⟩ : VFType (M := M)) ∈ E)
    (t : LRV.Term (Fin p.length ⊕ Fin n))
    (ht : TmSort p.sorts (fun _ => .vf) t = some .rv)
    (x y : Fin n → VFType (M := M))
    (hP : ∀ q ∈ term p E hp t,
      iRv ((q.eval₂ E.subtype x).val) = iRv ((q.eval₂ E.subtype y).val)) :
    t.realize (Sum.elim p.values (vfValues x)) = t.realize (Sum.elim p.values (vfValues y)) := by
  induction t with
  | var i =>
    cases i with
    | inl i => rfl
    | inr i => cases ht
  | func f ts ih =>
    obtain ⟨harg, hres⟩ := (tmSort_func_iff p.sorts (fun _ => .vf) f ts).mp ht
    have hfunc {k : ℕ} (f : Fn k) (ts : Fin k → LRV.Term (Fin p.length ⊕ Fin n))
        (h : ∀ i, (ts i).realize (Sum.elim p.values (vfValues x)) =
          (ts i).realize (Sum.elim p.values (vfValues y))) :
        (Term.func f ts).realize (Sum.elim p.values (vfValues x)) =
          (Term.func f ts).realize (Sum.elim p.values (vfValues y)) := by
      change Structure.funMap (L := LRV) f _ = Structure.funMap (L := LRV) f _
      congr 1
      funext i
      exact h i
    cases f with
    | vfZero => cases hres
    | vfOne => cases hres
    | vfAdd => cases hres
    | vfMul => cases hres
    | vfNeg => cases hres
    | rvZero => exact hfunc _ _ (fun i => i.elim0)
    | rvOne => exact hfunc _ _ (fun i => i.elim0)
    | rvMul =>
      apply hfunc
      intro i
      apply ih i (harg i)
      intro q hq
      exact hP q (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)
    | rvInv =>
      apply hfunc
      intro i
      apply ih i (harg i)
      intro q hq
      exact hP q (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)
    | kAdd =>
      apply hfunc
      intro i
      apply ih i (harg i)
      intro q hq
      exact hP q (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)
    | kNeg =>
      apply hfunc
      intro i
      apply ih i (harg i)
      intro q hq
      exact hP q (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)
    | rvMap =>
      rw [eval_rvMap, eval_rvMap,
        MultivariateSyntax.realizes p E hp (ts 0) (harg 0) x,
        MultivariateSyntax.realizes p E hp (ts 0) (harg 0) y]
      exact hP _ (List.mem_cons_self)


/-- A finite support for all VF dependence of a quantifier-free formula. -/
private def formula (p : Parameters C) (E : Subfield (VFType (M := M)))
    (hp : ∀ i (h : iVF (p.values i)), (⟨p.values i, h⟩ : VFType (M := M)) ∈ E) :
    LRV.BoundedFormula (Fin p.length) n → List (MvPolynomial (Fin n) E)
  | .falsum => []
  | .equal t u => if TmSort p.sorts (fun _ => .vf) t = some .vf then
      [MultivariateSyntax.toPolynomial p E hp t - MultivariateSyntax.toPolynomial p E hp u]
    else term p E hp t ++ term p E hp u
  | .rel _ ts => (List.finRange _).flatMap (fun i => term p E hp (ts i))
  | .imp φ ψ => formula p E hp φ ++ formula p E hp ψ
  | .all _ => []

private theorem formula_iff_of_support (p : Parameters C) (E : Subfield (VFType (M := M)))
    (hp : ∀ i (h : iVF (p.values i)), (⟨p.values i, h⟩ : VFType (M := M)) ∈ E)
    (φ : LRV.BoundedFormula (Fin p.length) n) (hqf : φ.IsQF)
    (hws : WellSorted p.sorts (fun _ => .vf) φ)
    (x y : Fin n → VFType (M := M))
    (hP : ∀ q ∈ formula p E hp φ,
      iRv ((q.eval₂ E.subtype x).val) = iRv ((q.eval₂ E.subtype y).val)) :
    φ.Realize p.values (vfValues x) ↔ φ.Realize p.values (vfValues y) := by
  induction hqf with
  | falsum => exact Iff.rfl
  | of_isAtomic hatom =>
    cases hatom with
    | equal t u =>
      simp only [Term.bdEqual, formula] at hP
      cases hws with
      | @equal _ _ _ _ σ ht hu =>
        cases σ with
        | rv =>
          have hnot : TmSort p.sorts (fun _ => .vf) t ≠ some .vf := by rw [ht]; decide
          have hsupport (q) (hq : q ∈ term p E hp t ++ term p E hp u) :
              iRv ((q.eval₂ E.subtype x).val) = iRv ((q.eval₂ E.subtype y).val) := by
            apply hP q
            change q ∈ (if TmSort p.sorts (fun _ => .vf) t = some .vf then
              [MultivariateSyntax.toPolynomial p E hp t - MultivariateSyntax.toPolynomial p E hp u]
              else term p E hp t ++ term p E hp u)
            rw [ite_eq_right hnot]
            exact hq
          change t.realize _ = u.realize _ ↔ t.realize _ = u.realize _
          rw [rv_term_eq_of_support p E hp t ht x y (fun q hq => hsupport q (List.mem_append_left _ hq)),
            rv_term_eq_of_support p E hp u hu x y (fun q hq => hsupport q (List.mem_append_right _ hq))]
        | vf =>
          let D := MultivariateSyntax.toPolynomial p E hp t - MultivariateSyntax.toPolynomial p E hp u
          have hD (z : Fin n → VFType (M := M)) : (t.bdEqual u).Realize p.values (vfValues z) ↔
              D.eval₂ E.subtype z = 0 := by
            change t.realize _ = u.realize _ ↔ _
            rw [MultivariateSyntax.realizes p E hp t ht z, MultivariateSyntax.realizes p E hp u hu z]
            refine Subtype.val_inj.trans ?_
            change _ ↔ MvPolynomial.eval₂ E.subtype z
              (MultivariateSyntax.toPolynomial p E hp t - MultivariateSyntax.toPolynomial p E hp u) = 0
            rw [MvPolynomial.eval₂_sub]
            exact (@sub_eq_zero (VFType (M := M)) _ _ _).symm
          have hrv := hP D (by
            change D ∈ (if TmSort p.sorts (fun _ => .vf) t = some .vf then
              [MultivariateSyntax.toPolynomial p E hp t - MultivariateSyntax.toPolynomial p E hp u]
              else term p E hp t ++ term p E hp u)
            rw [ite_eq_left ht]
            exact List.mem_cons_self)
          exact (hD x).trans (((CanonicalRV.encodedRv_zero_iff _).symm.trans
            ((congrArg (fun z : M => z = iRVZero) hrv).to_iff.trans
              (CanonicalRV.encodedRv_zero_iff _))).trans (hD y).symm)
    | rel R ts =>
      simp only [Relations.boundedFormula, formula] at hP
      cases hws with
      | rel _ _ _ hts =>
        have hrel {k : ℕ} (R : Rel k) (ts : Fin k → LRV.Term (Fin p.length ⊕ Fin n))
            (h : ∀ i, (ts i).realize (Sum.elim p.values (vfValues x)) =
              (ts i).realize (Sum.elim p.values (vfValues y))) :
            (BoundedFormula.rel R ts).Realize p.values (vfValues x) ↔
              (BoundedFormula.rel R ts).Realize p.values (vfValues y) := by
          change Structure.RelMap (L := LRV) R _ ↔ Structure.RelMap (L := LRV) R _
          have he : (fun i => (ts i).realize (Sum.elim p.values (vfValues x))) =
              (fun i => (ts i).realize (Sum.elim p.values (vfValues y))) := funext h
          rw [he]
        have hsupport (i) (q) (hq : q ∈ term p E hp (ts i)) :=
          hP q (by
            change q ∈ (List.finRange _).flatMap (fun j => term p E hp (ts j))
            exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩)
        cases R with
        | memUnits => exact hrel _ _ (fun i => rv_term_eq_of_support p E hp (ts i) (hts i) x y (hsupport i))
        | rvLe => exact hrel _ _ (fun i => rv_term_eq_of_support p E hp (ts i) (hts i) x y (hsupport i))
        | memVF =>
          have htrue (z : Fin n → VFType (M := M)) :
              (BoundedFormula.rel Rel.memVF ts).Realize p.values (vfValues z) := by
            have hz (i : Fin n) : sortEval SortTag.vf (vfValues z i) := (z i).property
            have hs := CanonicalStructure.term_sort hM p.sorts (fun _ => .vf) p.values (vfValues z)
              p.sorted hz (ts 0) (hts 0)
            change Structure.RelMap (L := LRV) Rel.memVF (fun i => (ts i).realize _)
            have he : (fun i => (ts i).realize (Sum.elim p.values (vfValues z))) =
                (![(ts 0).realize (Sum.elim p.values (vfValues z))] : Fin 1 → M) := by
              funext i; fin_cases i; rfl
            rw [he]; exact hs
          exact iff_of_true (htrue x) (htrue y)
        | memRV =>
          have htrue (z : Fin n → VFType (M := M)) :
              (BoundedFormula.rel Rel.memRV ts).Realize p.values (vfValues z) := by
            have hz (i : Fin n) : sortEval SortTag.vf (vfValues z i) := (z i).property
            have hs := CanonicalStructure.term_sort hM p.sorts (fun _ => .vf) p.values (vfValues z)
              p.sorted hz (ts 0) (hts 0)
            change Structure.RelMap (L := LRV) Rel.memRV (fun i => (ts i).realize _)
            have he : (fun i => (ts i).realize (Sum.elim p.values (vfValues z))) =
                (![(ts 0).realize (Sum.elim p.values (vfValues z))] : Fin 1 → M) := by
              funext i; fin_cases i; rfl
            rw [he]; exact hs
          exact iff_of_true (htrue x) (htrue y)
  | @imp φ ψ hφ hψ ihφ ihψ =>
    simp only [formula] at hP
    cases hws with
    | imp _ hwφ hwψ =>
      exact imp_congr (ihφ hwφ (fun q hq => hP q (by
        exact List.mem_append_left _ hq)))
        (ihψ hwψ (fun q hq => hP q (by
            exact List.mem_append_right _ hq)))

/-- Dependence of membership in a definable VF set on finitely many polynomial RV values. -/
theorem exists_qcDef_rvSupport {B : Set (X n)} (hB : qcDef S B) :
    ∃ Q : Finset (MvPolynomial (Fin n) S.fieldBase.field),
      ∀ x y : X n, (∀ q ∈ Q, iRv (q.eval₂ S.fieldBase.field.subtype x).val =
        iRv (q.eval₂ S.fieldBase.field.subtype y).val) → (x ∈ B ↔ y ∈ B) := by
  have hsorted := raw_definableOver_sorted S.hc (qcBase S) (fun _ : Fin n => .vf)
    (vfValues '' B) hB (by rintro _ ⟨x, _, rfl⟩ i; exact (x i).property)
  obtain ⟨p, φ, hφ, hw, hreal⟩ := hsorted.quantifier_free hM
  let E := S.fieldBase.field
  have hp (i : Fin p.length) (h : iVF (p.values i)) : (⟨p.values i, h⟩ : VF M) ∈ E :=
    (S.mem_fieldBase _).mpr (p.mem_base i)
  refine ⟨(formula p E hp φ).toFinset, fun x y hxy => ?_⟩
  have hmem (z : X n) : z ∈ B ↔ φ.Realize p.values (vfValues z) := by
    have hz : (∀ i : Fin n, sortEval SortTag.vf (vfValues z i)) := fun i => (z i).property
    have himage : z ∈ B ↔ vfValues z ∈ vfValues '' B := by
      refine ⟨fun h => ⟨z, h, rfl⟩, ?_⟩
      rintro ⟨u, hu, h⟩
      exact vfValues_injective h ▸ hu
    rw [himage, hreal]
    exact and_iff_right hz
  exact (hmem x).trans ((formula_iff_of_support p E hp φ hφ hw x y
    (fun q hq => hxy q (List.mem_toFinset.mpr hq))).trans (hmem y).symm)

end FrontierSupport

open FrontierSupport

/-- Away from zeros of the support polynomials that are nonzero on the relative space,
membership in a definable set is locally constant in the subspace topology. -/
theorem exists_qcDef_locallyConstantSupport {B : Set (X n)} (hB : qcDef S B) :
    ∃ Q : Finset (MvPolynomial (Fin n) S.fieldBase.field), ∀ (A : Set (X n)) (a : X n),
      a ∈ A → (∀ q ∈ Q, (∀ x ∈ A, q.eval₂ S.fieldBase.field.subtype x = 0) ∨
        q.eval₂ S.fieldBase.field.subtype a ≠ 0) → ∀ᶠ z in 𝓝[A] a, (z ∈ B ↔ a ∈ B) := by
  obtain ⟨Q, hQ⟩ := exists_qcDef_rvSupport hB
  refine ⟨Q, fun A a ha hgood => ?_⟩
  have hnear (q) (hq : q ∈ Q) : ∀ᶠ z in 𝓝[A] a,
      iRv (q.eval₂ S.fieldBase.field.subtype z).val =
        iRv (q.eval₂ S.fieldBase.field.subtype a).val := by
    rcases hgood q hq with hzero | hqa
    · filter_upwards [self_mem_nhdsWithin (s := A) (a := a)] with z hz
      rw [hzero z hz, hzero a ha]
    · have hv := multivariate_rv_locally_constant modelValued_compatible
        (q.map S.fieldBase.field.subtype) a (by simpa only [MvPolynomial.eval_map] using hqa)
      have hv' : ∀ᶠ z in 𝓝 a, iRv (q.eval₂ S.fieldBase.field.subtype z).val =
          iRv (q.eval₂ S.fieldBase.field.subtype a).val := by
        change {z | iRv (q.eval₂ S.fieldBase.field.subtype z).val =
          iRv (q.eval₂ S.fieldBase.field.subtype a).val} ∈ 𝓝 a
        simpa only [MvPolynomial.eval_map] using hv
      exact hv'.filter_mono nhdsWithin_le_nhds
  exact ((Q.eventually_all).mpr hnear).mono fun z hz => hQ z a hz

/-- Relative frontier points lie in zero loci of the support polynomials whose restrictions
have a nonzero value on the relative space. The same family works for every space. -/
theorem exists_qcDef_frontierSupport {B : Set (X n)} (hB : qcDef S B) :
    ∃ Q : Finset (MvPolynomial (Fin n) S.fieldBase.field), ∀ A : Set (X n),
      Subtype.val '' frontier ((Subtype.val : A → X n) ⁻¹' B) ⊆
        {a | ∃ q ∈ Q, (∃ x ∈ A, q.eval₂ S.fieldBase.field.subtype x ≠ 0) ∧
          q.eval₂ S.fieldBase.field.subtype a = 0} := by
  obtain ⟨Q, hQ⟩ := exists_qcDef_locallyConstantSupport hB
  refine ⟨Q, fun A a ha => ?_⟩
  obtain ⟨a, ha, rfl⟩ := ha
  by_contra hbad
  have he := hQ A a.val a.property (by
    intro q hq
    by_contra hn
    push Not at hn
    exact hbad ⟨q, hq, hn.1, hn.2⟩)
  rw [nhdsWithin_eq_map_subtype_coe a.property, Filter.eventually_map] at he
  rw [frontier_eq_inter_compl_interior] at ha
  by_cases hm : a.val ∈ B
  · exact ha.1 (mem_interior_iff_mem_nhds.mpr (he.mono (fun z hz => hz.mpr hm)))
  · exact ha.2 (mem_interior_iff_mem_nhds.mpr (he.mono (fun z hz hzB => hm (hz.mp hzB))))

section FrontierInduction

open MvPolynomial

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {n : ℕ}
variable {S : Setting M}

local notation "R" => MvPolynomial (Fin n) S.fieldBase.field
local notation "Pt" => (Fin n → VF M)
local notation "V" => baseZeroLocus S
local notation "ev" => eval₂Hom S.fieldBase.field.subtype

private theorem baseZeroLocus_minimal_prime {I : Ideal R} {x : Pt} (hx : x ∈ V I) :
    ∃ P : I.minimalPrimes, x ∈ V P.val := by
  let f := ev x
  let := RingHom.ker_isPrime f
  obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le (show I ≤ RingHom.ker f from hx)
  exact ⟨⟨P, hP⟩, hle⟩

private theorem lt_of_exists_minimal_guard {I : Ideal R} (x : Pt) (hx : x ∈ V I)
    (g : I.minimalPrimes → R) (hg : ∀ P, g P ∉ P.val) :
    I < I ⊔ Ideal.span (Set.range g) := by
  obtain ⟨P, _⟩ := baseZeroLocus_minimal_prime hx
  apply left_lt_sup.mpr
  intro h
  exact hg P (P.property.1.2 (h (Ideal.subset_span (Set.mem_range_self P))))

private theorem prod_notMem_prime {ι : Type*} (P : Ideal R) (hP : P.IsPrime)
    (t : Finset ι) (f : ι → R) (h : ∀ i ∈ t, f i ∉ P) :
    ∏ i ∈ t, f i ∉ P := by
  let := hP
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_prod]
  exact (Finset.prod_ne_zero_iff (s := t) (f := fun i => Ideal.Quotient.mk P (f i))).mpr
    (fun i hi => (Ideal.Quotient.eq_zero_iff_mem).not.mpr (h i hi))

/-- Membership in each minimal component is locally constant on its guard
patch. Taken together, the guards cut out an exceptional ideal strictly above
the original ideal. -/
theorem exists_strict_ideal_relativeFrontier {I : Ideal R} {B : Set Pt}
    (hI : (V I).Nonempty)
    {ps : Finset R}
    (hSupport : ∀ (A : Set Pt) (x : Pt), x ∈ A →
      (∀ p ∈ ps, (∀ y ∈ A, ev y p = 0) ∨ ev x p ≠ 0) →
      ∀ᶠ y in 𝓝[A] x, (y ∈ B ↔ x ∈ B)) :
    ∃ J : Ideal R, I < J ∧
      (∀ P ∈ I.minimalPrimes, ¬ J ≤ P) ∧
      Subtype.val '' frontier ((Subtype.val : V I → Pt) ⁻¹' B) ⊆ V J := by
  classical
  let : Fintype I.minimalPrimes :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).fintype
  have hsep (P Q : I.minimalPrimes) (h : P ≠ Q) : ∃ f, f ∈ Q.val ∧ f ∉ P.val := by
    by_contra! hsub
    apply h
    exact Subtype.ext (le_antisymm (P.property.2 Q.property.1 hsub) hsub)
  choose d hd using hsep
  let pguard (P : I.minimalPrimes) : R := ∏ p ∈ ps.filter (· ∉ P.val), p
  let cguard (P : I.minimalPrimes) : R :=
    ∏ Q ∈ (Finset.univ.erase P).attach,
      d P Q.val (Ne.symm (Finset.mem_erase.mp Q.property).1)
  let g (P : I.minimalPrimes) : R := pguard P * cguard P
  have hg (P : I.minimalPrimes) : g P ∉ P.val := by
    change pguard P * cguard P ∉ P.val
    rw [P.property.1.1.mul_mem_iff_mem_or_mem, not_or]
    exact ⟨prod_notMem_prime P.val P.property.1.1 _ _ (fun _ hp => (Finset.mem_filter.mp hp).2),
      prod_notMem_prime P.val P.property.1.1 _ _ (fun Q _ => (hd P Q.val _).2)⟩
  have hg_other (P Q : I.minimalPrimes) (h : P ≠ Q) : g P ∈ Q.val := by
    let q : ↥(Finset.univ.erase P) := ⟨Q, by simp [Ne.symm h]⟩
    apply Q.val.mul_mem_left
    exact Q.val.prod_mem (Finset.mem_attach _ q) (hd P Q h).1
  have hpguard (P : I.minimalPrimes) (x : Pt) (hx : ev x (g P) ≠ 0)
      (p : R) (hp : p ∈ ps) (hP : p ∉ P.val) : ev x p ≠ 0 := by
    have hprod : ∏ q ∈ ps.filter (· ∉ P.val), ev x q ≠ 0 := by
      apply left_ne_zero_of_mul (b := ev x (cguard P))
      rwa [← map_prod, ← map_mul]
    exact (Finset.prod_ne_zero_iff.mp hprod) p (Finset.mem_filter.mpr ⟨hp, hP⟩)
  let J := I ⊔ Ideal.span (Set.range g)
  obtain ⟨x₀, hx₀⟩ := hI
  refine ⟨J, lt_of_exists_minimal_guard x₀ hx₀ g hg, ?_, ?_⟩
  · intro P hP hJP
    let p : I.minimalPrimes := ⟨P, hP⟩
    have hspan : Ideal.span (Set.range g) ≤ J := le_sup_right
    exact hg p (hJP (hspan (Ideal.subset_span (Set.mem_range_self p))))
  rintro x ⟨xA, hxfront, rfl⟩
  by_contra hxJ
  have hex : ∃ P : I.minimalPrimes, ev xA.val (g P) ≠ 0 := by
    by_contra! h
    exact hxJ (sup_le xA.property
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr (fun P => RingHom.mem_ker.mpr (h P)))))
  obtain ⟨P, hPx⟩ := hex
  let U : Set Pt := {y | ev y (g P) ≠ 0}
  have hclosed : IsClosed {y : Pt | ev y (g P) = 0} := by
    simp only [coe_eval₂Hom, eval₂_eq_eval_map]
    exact isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hU : IsOpen U := hclosed.isOpen_compl
  have hsub : V I ∩ U ⊆ V P.val := by
    intro y hy
    obtain ⟨Q, hQ⟩ := baseZeroLocus_minimal_prime hy.1
    by_cases hPQ : P = Q
    · rwa [hPQ]
    · exact (hy.2 (RingHom.mem_ker.mp (hQ (hg_other P Q hPQ)))).elim
  have hxP := hsub ⟨xA.property, hPx⟩
  have hVP : V P.val ∈ 𝓝[V I] xA.val := by
    apply Filter.mem_of_superset ?_ hsub
    exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hPx))
  have hnear := hSupport (V P.val) xA.val hxP (fun p hp => by
    by_cases hP : p ∈ P.val
    · exact Or.inl (fun y hy => RingHom.mem_ker.mp (hy hP))
    · exact Or.inr (hpguard P xA.val hPx p hp hP))
  have hle : 𝓝[V I] xA.val ≤ 𝓝[V P.val] xA.val :=
    le_inf inf_le_left (Filter.le_principal_iff.mpr hVP)
  have hnearA := hnear.filter_mono hle
  rw [← map_nhds_subtype_val xA] at hnearA
  change ∀ᶠ y : V I in 𝓝 xA, (y.val ∈ B ↔ xA.val ∈ B) at hnearA
  rw [frontier_eq_inter_compl_interior] at hxfront
  by_cases hxB : xA.val ∈ B
  · exact hxfront.1 (mem_interior_iff_mem_nhds.mpr (hnearA.mono (fun _ hy => hy.mpr hxB)))
  · exact hxfront.2 (mem_interior_iff_mem_nhds.mpr (hnearA.mono (fun _ hy hz => hxB (hy.mp hz))))

/-- Noetherian induction reduces tubes for closed definable sets to tubes for
algebraic loci over the same base. -/
theorem exists_closedTube_of_algebraic
    (hAlg : ∀ I : Ideal R, Nonempty (ClosedTube S (V I)))
    (B : Set Pt) (hd : qcDef S B) (hc : IsClosed B) : Nonempty (ClosedTube S B) := by
  suffices h : ∀ (I : Ideal R) (B : Set Pt), B ⊆ V I → qcDef S B → IsClosed B →
      Nonempty (ClosedTube S B) from
    h (baseVanishingIdeal S B) B (subset_baseAlgebraicHull S B) hd hc
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    intro B hBI hd hc
    by_cases hI : (V I).Nonempty
    · let F := Subtype.val '' frontier ((Subtype.val : V I → Pt) ⁻¹' B)
      obtain ⟨ps, hs⟩ := exists_qcDef_locallyConstantSupport hd
      obtain ⟨J, hIJ, _, hFJ⟩ := exists_strict_ideal_relativeFrontier hI hs
      have hFd : qcDef S F := qcDef_relativeFrontier hBI (baseZeroLocus_definable S I) hd
      have hFc : IsClosed F :=
        (baseZeroLocus_isClosed S I).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_frontier
      obtain ⟨tA⟩ := hAlg I
      obtain ⟨tF⟩ := ih J hIJ F hFJ hFd hFc
      exact closedTube_of_frontier hBI hd hc tA tF
    · have hB : B = ∅ := Set.eq_empty_of_subset_empty
          ((Set.not_nonempty_iff_eq_empty.mp hI) ▸ hBI)
      exact ⟨hB.symm ▸ ClosedTube.empty S n⟩

end FrontierInduction


section AlgebraicGuard

open MvPolynomial

variable {M : Type} [sM : LRV.Structure M] [M ⊨ Axioms.ACVF] {n : ℕ}
variable (S : Setting M)

local notation "R" => MvPolynomial (Fin n) S.fieldBase.field
local notation "Pt" => (Fin n → VF M)

private theorem continuous_maxPt {α : Type*} [TopologicalSpace α] {f g : α → VF M}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => maxPt (f x) (g x) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have heq (k : α → VF M) (hk : ContinuousAt k a) (hka : k a ≠ 0) :
      ∀ᶠ y in 𝓝 a, Valued.v (k y) = Valued.v (k a) :=
    hk.preimage_mem_nhds (Valued.locally_const (Valued.v.ne_zero_iff.mpr hka))
  have hlt (k : α → VF M) (hk : ContinuousAt k a) (hka : k a = 0) {b : VF M} (hb : b ≠ 0) :
      ∀ᶠ y in 𝓝 a, Valued.v (k y) < Valued.v b := by
    have hopen : IsOpen {u : VF M | Valued.v u < Valued.v b} := by
      simpa only [Valuation.restrict_lt_iff] using (Valued.isOpen_ball (VF M) (Valued.v.restrict b))
    apply hk.preimage_mem_nhds (hopen.mem_nhds ?_)
    change Valued.v (k a) < Valued.v b
    rw [hka, map_zero]
    exact (Valuation.pos_iff _).mpr hb
  by_cases h : f a ≠ 0 ∨ g a ≠ 0
  · have he : ∀ᶠ y in 𝓝 a, Valued.v (f y) ≤ Valued.v (g y) ↔ Valued.v (f a) ≤ Valued.v (g a) := by
      by_cases hf0 : f a = 0
      · have hg0 := h.resolve_left (not_not_intro hf0)
        filter_upwards [heq g hg.continuousAt hg0, hlt f hf.continuousAt hf0 hg0] with y hy hz
        rw [hy, hf0, map_zero]
        exact iff_of_true hz.le zero_le
      · by_cases hg0 : g a = 0
        · filter_upwards [heq f hf.continuousAt hf0, hlt g hg.continuousAt hg0 hf0] with y hy hz
          rw [hy, hg0, map_zero]
          exact iff_of_false (not_le.mpr hz) (not_le.mpr ((Valuation.pos_iff _).mpr hf0))
        · filter_upwards [heq f hf.continuousAt hf0, heq g hg.continuousAt hg0] with y hy hz
          rw [hy, hz]
    by_cases hfg : Valued.v (f a) ≤ Valued.v (g a)
    · apply hg.continuousAt.congr_of_eventuallyEq
      filter_upwards [he] with y hy
      exact ite_eq_left (hy.mpr hfg)
    · apply hf.continuousAt.congr_of_eventuallyEq
      filter_upwards [he] with y hy
      exact ite_eq_right (fun hle => hfg (hy.mp hle))
  · push Not at h
    have hz : maxPt (f a) (g a) = 0 := by simp [h.1, h.2, maxPt]
    apply Filter.tendsto_def.mpr
    intro U hU
    have hfU : U ∈ 𝓝 (f a) := by rwa [h.1, ← hz]
    have hgU : U ∈ 𝓝 (g a) := by rwa [h.2, ← hz]
    have hf' := hf.continuousAt.preimage_mem_nhds hfU
    have hg' := hg.continuousAt.preimage_mem_nhds hgU
    filter_upwards [hf', hg'] with y hy hy'
    change (if Valued.v (f y) ≤ Valued.v (g y) then g y else f y) ∈ U
    split_ifs <;> assumption

private theorem maxPt_eq_zero_iff (a b : VF M) : maxPt a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hle (z : VF M) (hz : Valued.v z ≤ Valued.v (maxPt a b)) : z = 0 := by
      rw [h, map_zero] at hz
      exact Valued.v.zero_iff.mp (le_antisymm hz zero_le)
    exact ⟨hle a (le_maxPt_left _ _), hle b (le_maxPt_right _ _)⟩
  · rintro ⟨rfl, rfl⟩
    simp [maxPt]

private theorem exists_finite_guard (ps : Finset R) :
    ∃ (g : Pt → VF M) (F : (Fin n → M) → M), Continuous g ∧
      (S.C.base : Set M).DefinableFun LRV F ∧
      (∀ x, F (vfValues x) = (g x).val) ∧
      (∀ x, g x = 0 ↔ ∀ p ∈ ps, eval₂Hom S.fieldBase.field.subtype x p = 0) := by
  classical
  induction ps using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun _ => (0 : VF M).val, continuous_const,
      LRV.definableFun_const _ S.zero_mem_base, fun _ => rfl, fun _ => by simp⟩
  | insert p ps hp ih =>
    obtain ⟨g, F, hgc, hFd, hF, hg⟩ := ih
    obtain ⟨P, hPd, hP⟩ := basePolynomial_eval_code S p
    let f (x : Pt) : VF M := eval₂Hom S.fieldBase.field.subtype x p
    have hfc : Continuous f := by
      simp only [f, coe_eval₂Hom, eval₂_eq_eval_map]
      exact MvPolynomial.continuous_eval _
    let E (z : Fin n → M) : M := if iLe (iRv (P z)) (iRv (F z)) then P z else F z
    refine ⟨fun x => maxPt (g x) (f x), E, continuous_maxPt hgc hfc,
      Set.DefinableFun.ite (rvCode_compare_definable (rv_scalarCode_definable hPd)
        (rv_scalarCode_definable hFd)) hPd hFd, ?_, ?_⟩
    · intro x
      change (if iLe (iRv (P (vfValues x))) (iRv (F (vfValues x))) then P (vfValues x)
        else F (vfValues x)) = (maxPt (g x) (f x)).val
      rw [hP, hF]
      change (if VFValued.predV (g x) (f x) then (f x).val else (g x).val) =
        (maxPt (g x) (f x)).val
      simp only [modelValued_compatible, maxPt]
      split_ifs <;> rfl
    · intro x
      rw [maxPt_eq_zero_iff, hg, Finset.forall_mem_insert, and_comm]

/-- The common zero locus of an ideal is the zero locus of a continuous definable function.
The function is selected by maximal valuation from finitely many generators. -/
theorem exists_baseZeroLocus_guard (I : Ideal R) :
    ∃ (g : Pt → VF M) (F : (Fin n → M) → M), Continuous g ∧
      (S.C.base : Set M).DefinableFun LRV F ∧
      (∀ x, F (vfValues x) = (g x).val) ∧
      (∀ x, g x = 0 ↔ x ∈ baseZeroLocus S I) := by
  obtain ⟨ps, hps⟩ := baseZeroLocus_finite S I
  obtain ⟨g, F, hg, hF, hcode, hz⟩ := exists_finite_guard S ps
  refine ⟨g, F, hg, hF, hcode, fun x => ?_⟩
  rw [hz, hps, Set.mem_iInter]
  exact ⟨fun h p => h p p.property, fun h p hp => h ⟨p, hp⟩⟩

end AlgebraicGuard

namespace AlgebraicTubeConstruction

open MvPolynomial Prod.Lex SpecialTransformations.Section7

/-- A VF-valued guard with a definable extension to raw tuples. -/
private structure TubeGuard (S : Setting M) (n : ℕ) where
  eval : (Fin n → VF M) → VF M
  continuous_eval : Continuous eval
  code : (Fin n → M) → M
  code_def : (qcBase S).DefinableFun LRV code
  code_eq : ∀ x, code (vfValues x) = (eval x).val

private structure TubeChart (S : Setting M) (n : ℕ) where
  m : ℕ
  k : ℕ
  coords : Fin m ⊕ Fin k ≃ Fin n
  q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M)
  s : MvPolynomial (Fin m ⊕ Fin k) (VF M)
  q_base : ∀ i d, ((q i).coeff d).val ∈ (S.C.base : Set M)
  s_base : ∀ d, (s.coeff d).val ∈ (S.C.base : Set M)

namespace TubeChart

variable {S : Setting M} {n : ℕ} (c : TubeChart S n)

private def free (x : Fin n → VF M) : Fin c.m → VF M :=
  fun i => x (c.coords (.inl i))

private def pivot (x : Fin n → VF M) : Fin c.k → VF M :=
  fun j => x (c.coords (.inr j))

private def join (u : Fin c.m → VF M) (z : Fin c.k → VF M) : Fin n → VF M :=
  Sum.elim u z ∘ c.coords.symm

@[simp] private theorem free_join (u : Fin c.m → VF M) (z : Fin c.k → VF M) :
    c.free (c.join u z) = u := by
  funext i
  simp [free, join]

@[simp] private theorem pivot_join (u : Fin c.m → VF M) (z : Fin c.k → VF M) :
    c.pivot (c.join u z) = z := by
  funext i
  simp [pivot, join]

@[simp] private theorem join_split (x : Fin n → VF M) : c.join (c.free x) (c.pivot x) = x := by
  funext i
  obtain ⟨j, rfl⟩ := c.coords.surjective i
  cases j <;> simp [join, free, pivot]

end TubeChart

section Atlas

variable {n : ℕ} (S : Setting M)

private def tubePolynomialLift {σ : Type} (G : MvPolynomial σ (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) : MvPolynomial σ S.fieldBase.field :=
  ∑ d ∈ G.support, monomial d ⟨G.coeff d, (S.mem_fieldBase _).mpr (hG d)⟩

private theorem tubePolynomialLift_map {σ : Type} (G : MvPolynomial σ (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) :
    MvPolynomial.map S.fieldBase.field.subtype (tubePolynomialLift S G hG) = G := by
  simp only [tubePolynomialLift, map_sum, map_monomial]
  exact G.as_sum.symm

private theorem tubePolynomial_map_base {σ : Type} (p : MvPolynomial σ S.fieldBase.field) (d : σ →₀ ℕ) :
    ((MvPolynomial.map S.fieldBase.field.subtype p).coeff d).val ∈ (S.C.base : Set M) := by
  rw [MvPolynomial.coeff_map]
  exact (S.mem_fieldBase _).mp (p.coeff d).property

variable {S} {P : MvPolynomial (Fin n) S.fieldBase.field}

private abbrev ChartFree (c : RelChart P) := ((Set.range c.pivots)ᶜ : Set (Fin n))

private def chartCoords (c : RelChart P) :
    Fin (Fintype.card (ChartFree c)) ⊕ Fin c.k ≃ Fin n :=
  (Equiv.sumCongr (Fintype.equivFin (ChartFree c)).symm
    (Equiv.ofInjective c.pivots c.pivots.injective)).trans
    ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range c.pivots)))

private theorem chartCoords_pivot (c : RelChart P) (j : Fin c.k) :
    chartCoords c (.inr j) = c.pivots j := by
  rfl

private def chartTransport (c : RelChart P) :
    MvPolynomial (Fin n) S.fieldBase.field →+*
      MvPolynomial (Fin (Fintype.card (ChartFree c)) ⊕ Fin c.k) (VF M) :=
  (MvPolynomial.map S.fieldBase.field.subtype).comp (rename (chartCoords c).symm).toRingHom

private abbrev tubeChartOf (c : RelChart P) : TubeChart S n where
  m := Fintype.card (ChartFree c)
  k := c.k
  coords := chartCoords c
  q i := chartTransport c (c.q i)
  s := chartTransport c c.s
  q_base _ := tubePolynomial_map_base S _
  s_base := tubePolynomial_map_base S _

private theorem chartTransport_eval (c : RelChart P) (p : MvPolynomial (Fin n) S.fieldBase.field)
    (u : Fin (tubeChartOf c).m → VF M) (z : Fin (tubeChartOf c).k → VF M) :
    (chartTransport c p).eval (Sum.elim u z) =
      eval₂Hom S.fieldBase.field.subtype ((tubeChartOf c).join u z) p := by
  change eval (Sum.elim u z)
    (MvPolynomial.map S.fieldBase.field.subtype (rename (chartCoords c).symm p)) = _
  rw [eval_map, eval₂_rename]
  rfl

private theorem chartTransport_delta (c : RelChart P) :
    chartTransport c c.delta = pivotJacobian (tubeChartOf c).q := by
  rw [RelChart.delta, RingHom.map_det, pivotJacobian]
  congr 1
  apply Matrix.ext
  intro i j
  change chartTransport c (pderiv (c.pivots j) (c.q i)) =
    pderiv (.inr j) (chartTransport c (c.q i))
  have hj : (chartCoords c).symm (c.pivots j) = .inr j :=
    (chartCoords c).symm_apply_eq.mpr (chartCoords_pivot c j)
  change MvPolynomial.map S.fieldBase.field.subtype
    (rename (chartCoords c).symm (pderiv (c.pivots j) (c.q i))) =
    pderiv (.inr j) (MvPolynomial.map S.fieldBase.field.subtype
      (rename (chartCoords c).symm (c.q i)))
  rw [pderiv_map]
  congr 1
  rw [← hj, pderiv_rename (chartCoords c).symm.injective]

private theorem tubeChartOf_regular_iff (c : RelChart P)
    (u : Fin (tubeChartOf c).m → VF M) (z : Fin (tubeChartOf c).k → VF M) :
    RegularPoint (tubeChartOf c).q (tubeChartOf c).s u z ↔
      c.Contains S.fieldBase.field.subtype ((tubeChartOf c).join u z) := by
  unfold RegularPoint RelChart.Contains
  change (∀ i, (chartTransport c (c.q i)).eval _ = 0) ∧
    (chartTransport c c.s * pivotJacobian (tubeChartOf c).q).eval _ ≠ 0 ↔ _
  refine and_congr (forall_congr' fun i => ?_) ?_
  · rw [chartTransport_eval c (c.q i) u z]
    rfl
  · rw [← chartTransport_delta c]
    change (eval (Sum.elim u z)) (_ * _) ≠ 0 ↔ _
    rw [map_mul, chartTransport_eval c c.s u z, chartTransport_eval c c.delta u z]
    rfl

private theorem exists_tubeCharts (S : Setting M) (I : Ideal (MvPolynomial (Fin n) S.fieldBase.field)) :
    ∃ (N : ℕ) (charts : Fin N → TubeChart S n),
      (∀ i u z, RegularPoint (charts i).q (charts i).s u z → (charts i).join u z ∈ baseZeroLocus S I) ∧
      ∀ x ∈ baseZeroLocus S I, ∃ i, RegularPoint (charts i).q (charts i).s
        ((charts i).free x) ((charts i).pivot x) := by
  let : CharZero (VF M) := DiamondIntegral.Section6.vf_charZero_of_model00 S.C.model00
  let : CharZero S.fieldBase.field := ⟨fun a b h => Nat.cast_injective
    (by simpa only [map_natCast] using congrArg S.fieldBase.field.subtype h)⟩
  obtain ⟨atlas, hAtlas⟩ := exists_finite_ideal_atlas.{0, 0, 0} I
  refine ⟨atlas.length, fun i => tubeChartOf atlas[i].chart, ?_, ?_⟩
  · intro i u z hreg
    exact atlas[i].ideal_le_ker_of_contains _ _ ((tubeChartOf_regular_iff _ _ _).mp hreg)
  · intro x hx
    obtain ⟨c, hc, hreg⟩ := (hAtlas (VF M) S.fieldBase.field.subtype x).mp hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
    refine ⟨i, (tubeChartOf_regular_iff _ _ _).mpr ?_⟩
    rw [TubeChart.join_split]
    rwa [show atlas[i] = c from hi]

end Atlas

/-- An eligible good product contains the input and the candidate, with the same free
coordinates. Each radius lies between the guard value at the input and one. -/
private def TubeChart.Candidate {S : Setting M} {n : ℕ} (c : TubeChart S n)
    (G : TubeGuard S n) (x y : Fin n → VF M) : Prop :=
  ∃ u₀ z₀ h t, GoodProduct c.q c.s u₀ z₀ h t ∧
    c.free x ∈ implicitBall u₀ h ∧ c.pivot x ∈ implicitBall z₀ t ∧
    Valued.v (G.eval x) ≤ Valued.v h ∧ Valued.v (G.eval x) ≤ Valued.v t ∧
    Valued.v h ≤ 1 ∧ Valued.v t ≤ 1 ∧ c.free y = c.free x ∧
    c.pivot y ∈ implicitBall z₀ t ∧ RegularPoint c.q c.s (c.free x) (c.pivot y)

private def tubeDisplacement {n : ℕ} (x y : Fin n → VF M) : ModelValueGroup M :=
  Finset.univ.sup fun i => Valued.v (x i - y i)

/-- Minimize displacement and use the atlas order to resolve ties. -/
private def TubeWinner {S : Setting M} {n N : ℕ} (cs : Fin N → TubeChart S n)
    (G : TubeGuard S n) (x y : Fin n → VF M) : Prop :=
  ∃ i, (cs i).Candidate G x y ∧ ∀ j z, (cs j).Candidate G x z →
    tubeDisplacement x y ≤ tubeDisplacement x z ∧
      (tubeDisplacement x y = tubeDisplacement x z → i ≤ j)

private def tubeRawGraph {n : ℕ} (R : (Fin n → VF M) → (Fin n → VF M) → Prop) :
    Set ((Fin n ⊕ Fin n) → M) :=
  {a | ∃ x y, R x y ∧ Sum.elim (vfValues x) (vfValues y) = a}

omit [M ⊨ Axioms.ACVF] in
private theorem tubeRawGraph_mem {n : ℕ} {R : (Fin n → VF M) → (Fin n → VF M) → Prop}
    (x y : Fin n → VF M) : Sum.elim (vfValues x) (vfValues y) ∈ tubeRawGraph R ↔ R x y := by
  constructor
  · rintro ⟨x', y', h, he⟩
    have hx : x' = x := vfValues_injective (funext fun i => congrFun he (.inl i))
    have hy : y' = y := vfValues_injective (funext fun i => congrFun he (.inr i))
    rwa [hx, hy] at h
  · intro h
    exact ⟨x, y, h, rfl⟩

private theorem tubeRawGraph_definable_of {S : Setting M} {n : ℕ}
    {R : (Fin n → VF M) → (Fin n → VF M) → Prop} {D : Set ((Fin n ⊕ Fin n) → M)}
    (hD : (S.C.base : Set M).Definable LRV D)
    (h : ∀ x y, Sum.elim (vfValues x) (vfValues y) ∈ D ↔ R x y) :
    (S.C.base : Set M).Definable LRV (tubeRawGraph R) := by
  have hX := (vfRawUniverse_definable (S.C.base : Set M) n).preimage_comp
    (Sum.inl : Fin n → Fin n ⊕ Fin n)
  have hY := (vfRawUniverse_definable (S.C.base : Set M) n).preimage_comp
    (Sum.inr : Fin n → Fin n ⊕ Fin n)
  convert hX.inter (hY.inter hD) using 1
  ext a
  constructor
  · rintro ⟨x, y, hR, rfl⟩
    exact ⟨fun i => (x i).property, fun i => (y i).property, (h x y).mpr hR⟩
  · rintro ⟨hX, hY, ha⟩
    let x (i : Fin n) : VF M := ⟨a (.inl i), hX i⟩
    let y (i : Fin n) : VF M := ⟨a (.inr i), hY i⟩
    have he : Sum.elim (vfValues x) (vfValues y) = a := by
      funext i
      cases i <;> rfl
    exact ⟨x, y, (h x y).mp (he.symm ▸ ha), he⟩

private theorem tubeRawGraph_domain {S : Setting M} {n : ℕ}
    {R : (Fin n → VF M) → (Fin n → VF M) → Prop}
    (hR : (S.C.base : Set M).Definable LRV (tubeRawGraph R)) :
    (S.C.base : Set M).Definable LRV (vfValues '' {x | ∃ y, R x y}) := by
  convert hR.image_comp (Sum.inl : Fin n → Fin n ⊕ Fin n) using 1
  ext a
  constructor
  · rintro ⟨x, ⟨y, hy⟩, rfl⟩
    exact ⟨Sum.elim (vfValues x) (vfValues y), ⟨x, y, hy, rfl⟩, rfl⟩
  · rintro ⟨a', ⟨x, y, hy, rfl⟩, rfl⟩
    exact ⟨x, ⟨y, hy⟩, rfl⟩

private def tubePolynomialCode {n : ℕ} (P : MvPolynomial (Fin n) (VF M)) (x : Fin n → M) : M :=
  SpecialTransformations.Section5.mvPolynomialCode (m := 0) P (Sum.elim x Fin.elim0)

private theorem tubePolynomialCode_eq {n : ℕ} (P : MvPolynomial (Fin n) (VF M))
    (x : Fin n → VF M) : tubePolynomialCode P (vfValues x) = (P.eval x).val :=
  SpecialTransformations.Section5.mvPolynomialCode_eq P _ x (fun _ => rfl)

private theorem tubePolynomialCode_definable (S : Setting M) {n : ℕ}
    (P : MvPolynomial (Fin n) (VF M)) (hP : ∀ d, (P.coeff d).val ∈ (S.C.base : Set M)) :
    (S.C.base : Set M).DefinableFun LRV (tubePolynomialCode P) := by
  have h := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0) P hP
  change @Set.DefinableFun M LRV (@CanonicalStructure.normalize M sM) _ _
    (SpecialTransformations.Section5.mvPolynomialCode P) at h
  rw [normalize_eq_of_isCanonical S.hc] at h
  exact h.comp (g := fun x => Sum.elim x Fin.elim0) (fun i => by
    rcases i with i | i
    · exact Set.DefinableFun.proj LRV
    · exact i.elim0)

private theorem TubeChart.guard_named {S : Setting M} {n : ℕ} (c : TubeChart S n) :
    ∀ d, ((c.s * pivotJacobian c.q).coeff d).val ∈ (S.C.base : Set M) := by
  let q (i : Fin c.k) := tubePolynomialLift S (c.q i) (c.q_base i)
  let s := tubePolynomialLift S c.s c.s_base
  have hq (i : Fin c.k) := tubePolynomialLift_map S (c.q i) (c.q_base i)
  have hs := tubePolynomialLift_map S c.s c.s_base
  let f := MvPolynomial.map (σ := Fin c.m ⊕ Fin c.k) S.fieldBase.field.subtype
  let J : Matrix (Fin c.k) (Fin c.k) (MvPolynomial (Fin c.m ⊕ Fin c.k) S.fieldBase.field) :=
    Matrix.of fun i j => pderiv (Sum.inr j) (q i)
  have hJ : f.mapMatrix J = Matrix.of (fun i j => pderiv (Sum.inr j) (c.q i)) := by
    ext i j : 1
    change MvPolynomial.map S.fieldBase.field.subtype (pderiv (Sum.inr j) (q i)) = _
    rw [← pderiv_map, hq]
    rfl
  have he : f (s * J.det) = c.s * pivotJacobian c.q := by
    rw [map_mul, RingHom.map_det, hJ, pivotJacobian]
    rw [show f s = c.s from hs]
  rw [← he]
  exact tubePolynomial_map_base S _

private theorem tubePolynomial_rename_named {S : Setting M} {σ : Type} {n : ℕ}
    (P : MvPolynomial σ (VF M)) (hP : ∀ d, (P.coeff d).val ∈ (S.C.base : Set M))
    (e : σ ≃ Fin n) : ∀ d, ((rename e P).coeff d).val ∈ (S.C.base : Set M) := by
  intro d
  obtain ⟨d', rfl⟩ : ∃ d', Finsupp.equivMapDomain e d' = d :=
    by
      refine ⟨Finsupp.equivMapDomain e.symm d, ?_⟩
      ext i
      simp
  rw [Finsupp.equivMapDomain_eq_mapDomain, coeff_rename_mapDomain _ e.injective]
  exact hP d'

private def TubeChart.rawRegular {S : Setting M} {n : ℕ} (c : TubeChart S n) : Set (Fin n → M) :=
  {a | (∀ i, tubePolynomialCode (rename c.coords (c.q i)) a = (0 : VF M).val) ∧
    tubePolynomialCode (rename c.coords (c.s * pivotJacobian c.q)) a ≠ (0 : VF M).val}

private theorem TubeChart.rawRegular_definable {S : Setting M} {n : ℕ} (c : TubeChart S n) :
    (S.C.base : Set M).Definable LRV c.rawRegular := by
  have hz : (S.C.base : Set M).DefinableFun LRV (fun _ : Fin n → M => (0 : VF M).val) :=
    LRV.definableFun_const _ S.zero_mem_base
  have hq (i : Fin c.k) := (tubePolynomialCode_definable S _
    (tubePolynomial_rename_named (c.q i) (c.q_base i) c.coords)).ofPred_eq hz
  have hg := (tubePolynomialCode_definable S _
    (tubePolynomial_rename_named _ c.guard_named c.coords)).ofPred_eq hz
  convert (Set.definable_iInter_of_finite hq).inter hg.compl using 1
  ext a
  simp only [TubeChart.rawRegular, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]

private theorem TubeChart.rawRegular_iff {S : Setting M} {n : ℕ} (c : TubeChart S n)
    (x : Fin n → VF M) : vfValues x ∈ c.rawRegular ↔ RegularPoint c.q c.s (c.free x) (c.pivot x) := by
  have he : x ∘ c.coords = Sum.elim (c.free x) (c.pivot x) := by
    funext i
    cases i <;> rfl
  simp only [TubeChart.rawRegular, Set.mem_ofPred_eq, tubePolynomialCode_eq, eval_rename, he,
    RegularPoint]
  exact and_congr (forall_congr' fun _ => Subtype.val_inj) (not_congr Subtype.val_inj)

private theorem tubeRawLe_definable {S : Setting M} {ι : Type} [Finite ι]
    {F H : (ι → M) → M} (hF : (S.C.base : Set M).DefinableFun LRV F)
    (hH : (S.C.base : Set M).DefinableFun LRV H) :
    (S.C.base : Set M).Definable LRV {z | iLe (iRv (H z)) (iRv (F z))} :=
  rvCode_compare_definable (rv_scalarCode_definable hH) (rv_scalarCode_definable hF)

private theorem TubeChart.candidate_definable {S : Setting M} {n : ℕ} (c : TubeChart S n)
    (G : TubeGuard S n) :
    (S.C.base : Set M).Definable LRV (tubeRawGraph (c.Candidate G)) := by
  let A : Set M := S.C.base
  let J := Fin n ⊕ Fin n
  let P := (Fin c.m ⊕ Fin c.k) ⊕ Fin 2
  let K := J ⊕ P
  let u₀ (a : P → M) (i : Fin c.m) := a (.inl (.inl i))
  let z₀ (a : P → M) (i : Fin c.k) := a (.inl (.inr i))
  let hr (a : P → M) := a (.inr 0)
  let tr (a : P → M) := a (.inr 1)
  let ux (x : Fin n → M) (i : Fin c.m) := x (c.coords (.inl i))
  let zx (x : Fin n → M) (i : Fin c.k) := x (c.coords (.inr i))
  let F (x y : Fin n → M) (a : P → M) :=
    a ∈ goodProductCodes c.q c.s ∧
    ux x ∈ uniformBall (u₀ a) (hr a) ∧ zx x ∈ uniformBall (z₀ a) (tr a) ∧
    iLe (iRv (hr a)) (iRv (G.code x)) ∧
    iLe (iRv (tr a)) (iRv (G.code x)) ∧
    iLe (iRv (1 : VF M).val) (iRv (hr a)) ∧
    iLe (iRv (1 : VF M).val) (iRv (tr a)) ∧
    (∀ i, ux y i = ux x i) ∧ zx y ∈ uniformBall (z₀ a) (tr a) ∧ y ∈ c.rawRegular
  let first : Fin n → K := Sum.inl ∘ Sum.inl
  let second : Fin n → K := Sum.inl ∘ Sum.inr
  let params : P → K := Sum.inr
  let uIdx : (Fin c.m ⊕ Fin c.m) ⊕ Fin 1 → K := Sum.elim
    (Sum.elim (fun i => params (.inl (.inl i))) (fun i => first (c.coords (.inl i))))
    (fun _ => params (.inr 0))
  let zIdx (p : Fin n → K) : (Fin c.k ⊕ Fin c.k) ⊕ Fin 1 → K := Sum.elim
    (Sum.elim (fun i => params (.inl (.inr i))) (fun i => p (c.coords (.inr i))))
    (fun _ => params (.inr 1))
  have hGood := (goodProduct_definable S c.q c.s c.q_base c.s_base).preimage_comp params
  have hU := (uniformBallRelation_definable A c.m).preimage_comp uIdx
  have hX := (uniformBallRelation_definable A c.k).preimage_comp (zIdx first)
  have hY := (uniformBallRelation_definable A c.k).preimage_comp (zIdx second)
  have hG' := G.code_def.comp
    (g := fun a : K → M => a ∘ first) (fun i => Set.DefinableFun.proj LRV)
  have hH : A.DefinableFun LRV (fun a : K → M => a (params (.inr 0))) := Set.DefinableFun.proj LRV
  have hT : A.DefinableFun LRV (fun a : K → M => a (params (.inr 1))) := Set.DefinableFun.proj LRV
  have hOne : A.DefinableFun LRV (fun _ : K → M => (1 : VF M).val) :=
    LRV.definableFun_const _ S.one_mem_base
  have hFree (i : Fin c.m) : A.Definable LRV {a : K → M |
      a (second (c.coords (.inl i))) = a (first (c.coords (.inl i)))} :=
    (Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV)
  have hReg := c.rawRegular_definable.preimage_comp second
  have hF : A.Definable LRV {a : K → M | F (a ∘ first) (a ∘ second) (a ∘ params)} := by
    convert hGood.inter (hU.inter (hX.inter ((tubeRawLe_definable hG' hH).inter
      ((tubeRawLe_definable hG' hT).inter ((tubeRawLe_definable hH hOne).inter
      ((tubeRawLe_definable hT hOne).inter ((Set.definable_iInter_of_finite hFree).inter
      (hY.inter hReg)))))))) using 1
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  let D : Set (J → M) := {a | ∃ p : P → M, F (a ∘ Sum.inl) (a ∘ Sum.inr) p}
  have hD : A.Definable LRV D := by
    convert hF.exists_of_finite using 1
    ext a
    rfl
  apply tubeRawGraph_definable_of hD
  intro x y
  have hEq (a : P → VF M) :
      F (vfValues x) (vfValues y) (fun i => (a i).val) ↔
        GoodProduct c.q c.s (fun i => a (.inl (.inl i))) (fun j => a (.inl (.inr j)))
          (a (.inr 0)) (a (.inr 1)) ∧
        c.free x ∈ implicitBall (fun i => a (.inl (.inl i))) (a (.inr 0)) ∧
        c.pivot x ∈ implicitBall (fun i => a (.inl (.inr i))) (a (.inr 1)) ∧
        Valued.v (G.eval x) ≤ Valued.v (a (.inr 0)) ∧
        Valued.v (G.eval x) ≤ Valued.v (a (.inr 1)) ∧ Valued.v (a (.inr 0)) ≤ 1 ∧
        Valued.v (a (.inr 1)) ≤ 1 ∧ c.free y = c.free x ∧
        c.pivot y ∈ implicitBall (fun i => a (.inl (.inr i))) (a (.inr 1)) ∧
        RegularPoint c.q c.s (c.free x) (c.pivot y) := by
    have hGood' : (fun i => (a i).val) ∈ goodProductCodes c.q c.s ↔
        GoodProduct c.q c.s (fun i => a (.inl (.inl i))) (fun j => a (.inl (.inr j)))
          (a (.inr 0)) (a (.inr 1)) := by
      constructor
      · rintro ⟨b, hb, he⟩
        have hba : b = a := funext fun i => Subtype.ext (congrFun he i)
        exact hba ▸ hb
      · intro h
        exact ⟨a, h, rfl⟩
    unfold F
    rw [G.code_eq]
    rw [hGood']
    refine and_congr_right fun hgood => ?_
    change (vfValues (c.free x) ∈ uniformBall (vfValues fun i => a (.inl (.inl i)))
      (a (.inr 0)).val ∧ vfValues (c.pivot x) ∈ uniformBall (vfValues fun j => a (.inl (.inr j)))
      (a (.inr 1)).val ∧ iLe (iRv (a (.inr 0)).val) (iRv (G.eval x).val) ∧
      iLe (iRv (a (.inr 1)).val) (iRv (G.eval x).val) ∧
      iLe (iRv (1 : VF M).val) (iRv (a (.inr 0)).val) ∧
      iLe (iRv (1 : VF M).val) (iRv (a (.inr 1)).val) ∧ _) ↔ _
    rw [mem_uniformBall_iff Valued.v modelValued_compatible _ _ _ hgood.1,
      mem_uniformBall_iff Valued.v modelValued_compatible _ _ _ hgood.2.1]
    rw [← v_le_iff_iLe, ← v_le_iff_iLe, ← v_le_iff_iLe, ← v_le_iff_iLe, map_one]
    refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
      and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => ?_))))))
    have hEqFree : (∀ i, ux (vfValues y) i = ux (vfValues x) i) ↔ c.free y = c.free x :=
      ⟨fun h => funext fun i => Subtype.ext (h i), fun h i => congrArg (fun f => (f i).val) h⟩
    rw [hEqFree]
    refine and_congr_right fun he => ?_
    change (vfValues (c.pivot y) ∈ uniformBall (vfValues fun j => a (.inl (.inr j)))
      (a (.inr 1)).val ∧ vfValues y ∈ c.rawRegular) ↔ _
    rw [mem_uniformBall_iff Valued.v modelValued_compatible _ _ _ hgood.2.1, c.rawRegular_iff, he]
    rfl
  change (∃ p : P → M, F (vfValues x) (vfValues y) p) ↔ c.Candidate G x y
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨a, _, ha⟩ := hp.1
    subst p
    exact ⟨_, _, _, _, (hEq a).mp hp⟩
  · rintro ⟨u, z, h, t, hgood⟩
    let a : P → VF M := Sum.elim (Sum.elim u z) (Fin.cases h (fun _ => t))
    exact ⟨fun i => (a i).val, (hEq a).mpr hgood⟩

private theorem tubeWinner_definable {S : Setting M} {n N : ℕ} (cs : Fin N → TubeChart S n)
    (G : TubeGuard S n) :
    (S.C.base : Set M).Definable LRV (tubeRawGraph (TubeWinner cs G)) := by
  let A : Set M := S.C.base
  let J := Fin n ⊕ Fin n
  let K := J ⊕ Fin n
  let first : Fin n → K := Sum.inl ∘ Sum.inl
  let second : Fin n → K := Sum.inl ∘ Sum.inr
  let third : Fin n → K := Sum.inr
  let other : J → K := Sum.elim first third
  let swap : K → K := Sum.elim other second
  let diff (f : Fin n → K) (a : K → M) (i : Fin n) := iVFAdd (a (first i)) (iVFNeg (a (f i)))
  -- A displacement comparison uses only finite comparisons of coordinate differences.
  let near (a : K → M) := ∀ i : Fin n, ∃ j : Fin n,
    iLe (iRv (diff third a j)) (iRv (diff second a i))
  let cmp := {a : K → M | near a}
  have hd (f : Fin n → K) (i : Fin n) : A.DefinableFun LRV (fun a => diff f a i) :=
    scalarSubCode_definable (Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV)
  have hCmp : A.Definable LRV cmp := by
    have h (i j : Fin n) := tubeRawLe_definable (hd second i) (hd third j)
    convert Set.definable_iInter_of_finite
      (fun i => Set.definable_iUnion_of_finite (h i)) using 1
    ext a
    simp only [cmp, near, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  have hCmpVF (x y z : Fin n → VF M) :
      near (Sum.elim (Sum.elim (vfValues x) (vfValues y)) (vfValues z)) ↔
        tubeDisplacement x y ≤ tubeDisplacement x z := by
    change (∀ i : Fin n, ∃ j : Fin n,
      iLe (iRv (x j - z j).val) (iRv (x i - y i).val)) ↔ _
    simp only [← v_le_iff_iLe, tubeDisplacement]
    constructor
    · intro h
      apply Finset.sup_le
      intro i _
      obtain ⟨j, hj⟩ := h i
      exact hj.trans (Finset.le_sup (f := fun j => Valued.v (x j - z j)) (Finset.mem_univ j))
    · intro h i
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
        ⟨i, Finset.mem_univ i⟩ (fun j => Valued.v (x j - z j))
      exact ⟨j, (Finset.le_sup (Finset.mem_univ i)).trans (h.trans_eq hj)⟩
  have hSwapVF (x y z : Fin n → VF M) :
      (Sum.elim (Sum.elim (vfValues x) (vfValues y)) (vfValues z)) ∘ swap =
        Sum.elim (Sum.elim (vfValues x) (vfValues z)) (vfValues y) := by
    funext j
    rcases j with (j | j) | j <;> rfl
  let score (i j : Fin N) (a : K → M) := near a ∧ (near (a ∘ swap) → i ≤ j)
  have hScore (i j : Fin N) : A.Definable LRV {a : K → M | score i j a} := by
    by_cases hij : i ≤ j
    · simpa only [score, hij, implies_true, and_true] using hCmp
    · convert hCmp.inter (hCmp.preimage_comp swap).compl using 1
      ext a
      simp only [score, hij, imp_false, cmp, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_preimage]
  have hScoreVF (i j : Fin N) (x y z : Fin n → VF M) :
      score i j (Sum.elim (Sum.elim (vfValues x) (vfValues y)) (vfValues z)) ↔
        tubeDisplacement x y ≤ tubeDisplacement x z ∧
          (tubeDisplacement x y = tubeDisplacement x z → i ≤ j) := by
    simp only [score, hSwapVF, hCmpVF]
    exact and_congr_right fun h => ⟨fun hs he => hs he.ge, fun hs he => hs (h.antisymm he)⟩
  let R (i : Fin N) := tubeRawGraph ((cs i).Candidate G)
  have hR (i : Fin N) : A.Definable LRV (R i) := (cs i).candidate_definable G
  let All (i j : Fin N) : Set (J → M) := {a | ∀ b : Fin n → M,
    Sum.elim (a ∘ Sum.inl) b ∈ R j → score i j (Sum.elim a b)}
  have hAll (i j : Fin N) : A.Definable LRV (All i j) := by
    convert (((hR j).preimage_comp other).himp (hScore i j)).forall_of_finite using 1
    ext a
    change (∀ b : Fin n → M, Sum.elim (a ∘ Sum.inl) b ∈ R j → score i j (Sum.elim a b)) ↔ _
    have he (b : Fin n → M) : Sum.elim a b ∘ other = Sum.elim (a ∘ Sum.inl) b := by
      funext i
      cases i <;> rfl
    change _ ↔ ∀ b : Fin n → M, (Sum.elim a b ∘ other) ∈ R j → score i j (Sum.elim a b)
    simp only [he]
  let D : Set (J → M) := {a | ∃ i, a ∈ R i ∧ ∀ j, a ∈ All i j}
  have hD : A.Definable LRV D := by
    convert Set.definable_iUnion_of_finite
      (fun i => (hR i).inter (Set.definable_iInter_of_finite (hAll i))) using 1
    ext a
    simp only [D, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
  apply tubeRawGraph_definable_of hD
  intro x y
  change (∃ i, Sum.elim (vfValues x) (vfValues y) ∈ R i ∧
    ∀ j, Sum.elim (vfValues x) (vfValues y) ∈ All i j) ↔ TubeWinner cs G x y
  have hAllVF (i j : Fin N) : Sum.elim (vfValues x) (vfValues y) ∈ All i j ↔
      ∀ z, (cs j).Candidate G x z →
        tubeDisplacement x y ≤ tubeDisplacement x z ∧
          (tubeDisplacement x y = tubeDisplacement x z → i ≤ j) := by
    change (∀ b : Fin n → M, Sum.elim (vfValues x) b ∈ R j →
      score i j (Sum.elim (Sum.elim (vfValues x) (vfValues y)) b)) ↔ _
    constructor
    · intro h z hz
      exact (hScoreVF i j x y z).mp (h (vfValues z) ((tubeRawGraph_mem x z).mpr hz))
    · rintro h b ⟨x', z, hz, he⟩
      have hx : x' = x := vfValues_injective (funext fun i => congrFun he (.inl i))
      have hb : vfValues z = b := funext fun i => congrFun he (.inr i)
      rw [← hb]
      exact (hScoreVF i j x y z).mpr (h z (hx ▸ hz))
  exact exists_congr fun i => and_congr (tubeRawGraph_mem x y) (forall_congr' (hAllVF i))

section ChartGeometry

variable {S : Setting M} {n d : ℕ} {G : TubeGuard S n}

private theorem tubeBall_self (x : Fin d → VF M) {h : VF M} (hh : h ≠ 0) :
    x ∈ implicitBall x h := fun i => by simpa only [sub_self, map_zero] using v_pos hh

private theorem tubeBall_open (a : Fin d → VF M) {h : VF M} (hh : h ≠ 0) :
    IsOpen (implicitBall a h) := by
  have he : implicitBall a h = vfBall a (finiteValue h hh) :=
    Set.ext fun x => (mem_vfBall_fv a x h hh).symm
  rw [he]
  exact vfBall_isOpen modelValued_compatible _ _

private theorem tubeBall_nhds (x : Fin d → VF M) {h : VF M} (hh : h ≠ 0) :
    implicitBall x h ∈ 𝓝 x :=
  (tubeBall_open x hh).mem_nhds (tubeBall_self x hh)

private theorem tubeBall_basis (x : Fin d → VF M) {U : Set (Fin d → VF M)} (hU : U ∈ 𝓝 x) :
    ∃ h : VF M, h ≠ 0 ∧ implicitBall x h ⊆ U := by
  obtain ⟨h, hh, hsub⟩ := exists_uniformBall_subset_of_mem_nhds modelValued_compatible x hU
  exact ⟨h, hh, fun y hy =>
    hsub ((mem_uniformBall_iff Valued.v modelValued_compatible x y h hh).mpr hy)⟩

private theorem tubeBall_subset {x a : Fin d → VF M} {h t : VF M}
    (hxt : x ∈ implicitBall a t) (hht : Valued.v h ≤ Valued.v t) :
    implicitBall x h ⊆ implicitBall a t :=
  fun _ hy i => v_sub_lt_trans ((hy i).trans_le hht) (hxt i)

private theorem tubeBall_nested {x a b : Fin d → VF M} {h t : VF M}
    (hxa : x ∈ implicitBall a h) (hxb : x ∈ implicitBall b t)
    (hht : Valued.v h ≤ Valued.v t) : implicitBall a h ⊆ implicitBall b t := by
  intro y hy i
  have hax : Valued.v (a i - x i) < Valued.v h := by
    rw [Valuation.map_sub_swap]
    exact hxa i
  exact v_sub_lt_trans ((v_sub_lt_trans (hy i) hax).trans_le hht) (hxb i)

private theorem tubeValuation_le_open {h : VF M} (hh : h ≠ 0) :
    IsOpen {a : VF M | Valued.v a ≤ Valued.v h} := by
  simpa only [Valuation.restrict_le_iff] using
    (Valued.isClopen_closedBall (VF M) (Valued.v.restrict.ne_zero_iff.mpr hh)).2

namespace TubeChart

variable (c : TubeChart S n)

private def available (G : TubeGuard S n) : Set (Fin n → VF M) :=
  {x | ∃ y, c.Candidate G x y}

private theorem candidate_unique {x y z : Fin n → VF M}
    (hy : c.Candidate G x y) (hz : c.Candidate G x z) : y = z := by
  obtain ⟨u₁, z₁, h₁, t₁, good₁, hu₁, hx₁, _, _, _, _, hyfree, hy₁, hyreg⟩ := hy
  obtain ⟨u₂, z₂, h₂, t₂, good₂, hu₂, hx₂, _, _, _, _, hzfree, hz₂, hzreg⟩ := hz
  have hp : c.pivot y = c.pivot z := by
    -- The pivot of the input lies in both discs, so their radii order them by inclusion.
    rcases le_total (Valued.v t₁) (Valued.v t₂) with h | h
    · exact (good₂.2.2 _ hu₂).unique ⟨tubeBall_nested hx₁ hx₂ h hy₁, hyreg⟩ ⟨hz₂, hzreg⟩
    · exact (good₁.2.2 _ hu₁).unique ⟨hy₁, hyreg⟩ ⟨tubeBall_nested hx₂ hx₁ h hz₂, hzreg⟩
  rw [← c.join_split y, ← c.join_split z, hyfree, hzfree, hp]

private theorem candidate_regular {x y : Fin n → VF M} (hy : c.Candidate G x y) :
    RegularPoint c.q c.s (c.free y) (c.pivot y) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, he, _, hreg⟩ := hy
  rw [he]
  exact hreg

private theorem candidate_small {x y : Fin n → VF M} (hy : c.Candidate G x y) :
    ∀ i, Valued.v (x i - y i) < 1 := by
  obtain ⟨_, _, _, t, _, _, hx, _, _, _, ht, hfree, hy, _⟩ := hy
  refine c.coords.surjective.forall.mpr ?_
  rintro (i | i)
  · change Valued.v (c.free x i - c.free y i) < 1
    rw [hfree, sub_self, map_zero]
    exact zero_lt_one
  · change Valued.v (c.pivot x i - c.pivot y i) < 1
    apply lt_of_lt_of_le (v_sub_lt_trans (hx i) ?_) ht
    rw [Valuation.map_sub_swap]
    exact hy i

private theorem section_candidate {x : Fin n → VF M} {u₀ : Fin c.m → VF M}
    {z₀ : Fin c.k → VF M} {h t : VF M} (good : GoodProduct c.q c.s u₀ z₀ h t)
    (hu : c.free x ∈ implicitBall u₀ h) (hz : c.pivot x ∈ implicitBall z₀ t)
    (hG : Valued.v (G.eval x) ≤ Valued.v h) (tG : Valued.v (G.eval x) ≤ Valued.v t)
    (hh : Valued.v h ≤ 1) (ht : Valued.v t ≤ 1) :
    c.Candidate G x (c.join (c.free x) (good.section ⟨c.free x, hu⟩)) := by
  refine ⟨u₀, z₀, h, t, good, hu, hz, hG, tG, hh, ht, by simp, ?_, ?_⟩
  · rw [c.pivot_join]
    exact (good.section_spec ⟨c.free x, hu⟩).1
  · rw [c.pivot_join]
    exact (good.section_spec ⟨c.free x, hu⟩).2

private theorem candidate_self {x : Fin n → VF M} (hx : G.eval x = 0)
    (hreg : RegularPoint c.q c.s (c.free x) (c.pivot x)) : c.Candidate G x x := by
  have hv1 : Valued.v (1 : VF M) = 1 := map_one Valued.v
  have h1 : (1 : VF M) ≠ 0 := by
    intro he
    rw [he, map_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨h, t, ht, good, _⟩ :=
    exists_good_product c.q c.s (c.free x) (c.pivot x) hreg 1 h1
  have ht₁ : Valued.v t ≤ 1 := hv1 ▸ ht.le
  have make (h' : VF M) (hh' : h' ≠ 0) (hle : Valued.v h' ≤ Valued.v h)
      (hh'₁ : Valued.v h' ≤ 1) : c.Candidate G x x :=
    ⟨c.free x, c.pivot x, h', t, ⟨hh', good.2.1,
        fun u hu => good.2.2 u (fun i => (hu i).trans_le hle)⟩,
      tubeBall_self _ hh', tubeBall_self _ good.2.1, by rw [hx, map_zero]; exact zero_le,
      by rw [hx, map_zero]; exact zero_le, hh'₁, ht₁, rfl, tubeBall_self _ good.2.1, hreg⟩
  rcases le_total (Valued.v h) 1 with hh | hh
  · exact make h good.1 le_rfl hh
  · exact make 1 h1 (hv1.symm ▸ hh) hv1.le

private def retract (G : TubeGuard S n) (x : Fin n → VF M) : Fin n → VF M :=
  if hx : x ∈ c.available G then Classical.choose hx else x

private theorem retract_candidate {x : Fin n → VF M} (hx : x ∈ c.available G) :
    c.Candidate G x (c.retract G x) := by
  rw [retract, dite_eq_left hx]
  exact Classical.choose_spec hx

private theorem retract_eq {x y : Fin n → VF M} (hy : c.Candidate G x y) :
    c.retract G x = y :=
  c.candidate_unique (c.retract_candidate ⟨y, hy⟩) hy

private theorem continuous_free : Continuous c.free :=
  continuous_pi fun i => continuous_apply (c.coords (.inl i))

private theorem continuous_pivot : Continuous c.pivot :=
  continuous_pi fun i => continuous_apply (c.coords (.inr i))

private theorem continuous_join :
    Continuous (fun p : (Fin c.m → VF M) × (Fin c.k → VF M) => c.join p.1 p.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : (Fin c.m → VF M) × (Fin c.k → VF M) =>
    Sum.elim p.1 p.2 (c.coords.symm i))
  cases c.coords.symm i with
  | inl j => exact (continuous_apply j).comp continuous_fst
  | inr j => exact (continuous_apply j).comp continuous_snd

private theorem available_near_and_continuous {x : Fin n → VF M} (hx : x ∈ c.available G) :
    c.available G ∈ 𝓝 x ∧ ContinuousAt (c.retract G) x := by
  obtain ⟨y, u₀, z₀, h, t, good, hu, hz, hG, tG, hh, ht, _, _, _⟩ := hx
  let E : Set (Fin n → VF M) := {a | c.free a ∈ implicitBall u₀ h ∧
    c.pivot a ∈ implicitBall z₀ t ∧ Valued.v (G.eval a) ≤ Valued.v h ∧
      Valued.v (G.eval a) ≤ Valued.v t}
  have hE : IsOpen E := ((tubeBall_open u₀ good.1).preimage c.continuous_free).inter
    (((tubeBall_open z₀ good.2.1).preimage c.continuous_pivot).inter
      (((tubeValuation_le_open good.1).preimage G.continuous_eval).inter
        ((tubeValuation_le_open good.2.1).preimage G.continuous_eval)))
  have hxE : x ∈ E := ⟨hu, hz, hG, tG⟩
  have he (a : E) := c.section_candidate good a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 hh ht
  have hsub : E ⊆ c.available G := fun a ha => ⟨_, he ⟨a, ha⟩⟩
  refine ⟨mem_of_superset (hE.mem_nhds hxE) hsub, ?_⟩
  apply ContinuousOn.continuousAt _ (hE.mem_nhds hxE)
  apply continuousOn_iff_continuous_domRestrict.mpr
  let u : E → implicitBall u₀ h := fun a => ⟨c.free a, a.2.1⟩
  have hfree : Continuous (fun a : E => c.free a) :=
    c.continuous_free.comp continuous_subtype_val
  have hcu : Continuous u := hfree.subtype_mk _
  have hcr : Continuous (fun a : E => c.join (c.free a) (good.section (u a))) :=
    c.continuous_join.comp (hfree.prodMk ((goodProduct_section_continuous good).comp hcu))
  convert hcr using 1
  funext a
  exact c.retract_eq (he a)

private theorem available_eventually_iff {x : Fin n → VF M} (hx : G.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ c.available G ↔ x ∈ c.available G := by
  have hg : ∀ᶠ y in 𝓝 x, Valued.v (G.eval y) = Valued.v (G.eval x) :=
    G.continuous_eval.continuousAt (Valued.locally_const ((map_ne_zero _).mpr hx))
  filter_upwards [hg, tubeBall_nhds x hx] with y hval hy
  have transfer {a b : Fin n → VF M} (hab : b ∈ implicitBall a (G.eval a))
      (hv : Valued.v (G.eval b) = Valued.v (G.eval a))
      (ha : a ∈ c.available G) : b ∈ c.available G := by
    obtain ⟨_, u₀, z₀, h, t, good, hu, hz, hG, tG, hh, ht, _, _, _⟩ := ha
    have hu' : c.free b ∈ implicitBall u₀ h :=
      tubeBall_subset hu hG (fun i => hab (c.coords (.inl i)))
    have hz' : c.pivot b ∈ implicitBall z₀ t :=
      tubeBall_subset hz tG (fun i => hab (c.coords (.inr i)))
    exact ⟨_, c.section_candidate good hu' hz' (hv.symm ▸ hG) (hv.symm ▸ tG) hh ht⟩
  refine ⟨transfer ?_ hval.symm, transfer hy hval⟩
  intro i
  rw [Valuation.map_sub_swap, hval]
  exact hy i

end TubeChart

end ChartGeometry

private theorem finite_candidate_minimum {I Y V : Type*} [Finite I] [LinearOrder I]
    [LinearOrder V] (R : I → Y → Prop) (cost : Y → V)
    (hne : ∃ i y, R i y)
    (huniq : ∀ i y z, R i y → R i z → y = z) :
    ∃! y, ∃ i, R i y ∧ ∀ j z, R j z →
      cost y ≤ cost z ∧ (cost y = cost z → i ≤ j) := by
  classical
  obtain ⟨i₀, y₀, hy₀⟩ := hne
  let A : Set I := {i | ∃ y, R i y}
  let out (i : I) : Y := if hi : i ∈ A then Classical.choose hi else y₀
  have hout (i : I) (hi : i ∈ A) : R i (out i) := by
    dsimp only [out]
    rw [dite_eq_left hi]
    exact Classical.choose_spec hi
  let key (i : I) : V ×ₗ I := toLex (cost (out i), i)
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image A key (Set.toFinite A) ⟨i₀, y₀, hy₀⟩
  have hw (j : I) (z : Y) (hz : R j z) :
      cost (out i) ≤ cost z ∧ (cost (out i) = cost z → i ≤ j) := by
    have hj : j ∈ A := ⟨z, hz⟩
    have hk := Prod.Lex.toLex_le_toLex'.mp (hmin j hj)
    simpa only [huniq j (out j) z (hout j hj) hz] using hk
  refine ⟨out i, ⟨i, hout i hi, hw⟩, ?_⟩
  rintro z ⟨j, hz, hj⟩
  have hij := hw j z hz
  have hji := hj i (out i) (hout i hi)
  have heq := le_antisymm hij.1 hji.1
  have hindex := le_antisymm (hij.2 heq) (hji.2 heq.symm)
  subst j
  exact huniq i z (out i) hz (hout i hi)

private theorem eventually_sup_valuation_eq {n : ℕ} {Y : Type*} {l : Filter Y}
    {f : Y → Fin n → VF M} {a : Fin n → VF M}
    (hf : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    ∀ᶠ x in l, (Finset.univ.sup fun i => Valued.v (f x i)) =
      Finset.univ.sup (fun i => Valued.v (a i)) := by
  classical
  let b : ModelValueGroup M := Finset.univ.sup (fun i => Valued.v (a i))
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have hb : 0 < b := (v_pos hi).trans_le (Finset.le_sup (f := fun i => Valued.v (a i))
    (Finset.mem_univ i))
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
    (fun i => Valued.v (a i))
  have hj' : a j ≠ 0 := by
    intro h
    have hb' := hb
    change _ < Finset.univ.sup _ at hb'
    rw [hj, h, map_zero] at hb'
    exact (lt_irrefl 0) hb'
  have hf' (i : Fin n) : Tendsto (fun x => f x i) l (𝓝 (a i)) :=
    ((continuous_apply i).tendsto a).comp hf
  have heq : ∀ᶠ x in l, Valued.v (f x j) = Valued.v (a j) :=
    hf' j (Valued.locally_const ((map_ne_zero _).mpr hj'))
  have hle (i : Fin n) : ∀ᶠ x in l, Valued.v (f x i) ≤ b := by
    have hai : Valued.v (a i) ≤ Valued.v (a j) :=
      (Finset.le_sup (f := fun i => Valued.v (a i)) (Finset.mem_univ i)).trans hj.le
    have hmem : a i ∈ {y : VF M | Valued.v y ≤ Valued.v (a j)} := hai
    filter_upwards [hf' i ((tubeValuation_le_open hj').mem_nhds hmem)] with x hx
    exact hx.trans hj.symm.le
  filter_upwards [Filter.eventually_all.mpr hle, heq] with x hx hxj
  refine le_antisymm (Finset.sup_le fun i _ => hx i) ?_
  rw [hj, ← hxj]
  exact Finset.le_sup (f := fun i => Valued.v (f x i)) (Finset.mem_univ j)

section Gluing

variable {S : Setting M} {n N : ℕ} {G : TubeGuard S n}
variable (cs : Fin N → TubeChart S n)

private def tubeDomain (G : TubeGuard S n) : Set (Fin n → VF M) :=
  {x | ∃ i y, (cs i).Candidate G x y}

private theorem tubeDomain_nhds {x : Fin n → VF M} (hx : x ∈ tubeDomain cs G) :
    tubeDomain cs G ∈ 𝓝 x := by
  obtain ⟨i, y, hy⟩ := hx
  exact mem_of_superset ((cs i).available_near_and_continuous ⟨y, hy⟩).1
    (fun _ ⟨z, hz⟩ => ⟨i, z, hz⟩)

private theorem tubeDomain_clopen
    (cover : ∀ x, G.eval x = 0 → x ∈ tubeDomain cs G) :
    IsClopen (tubeDomain cs G) := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),
    isOpen_iff_mem_nhds.mpr (fun _ hx => tubeDomain_nhds cs hx)⟩
  intro x hx
  have hxG : G.eval x ≠ 0 := fun h => hx (cover x h)
  have he := Filter.eventually_all.mpr (fun i => (cs i).available_eventually_iff hxG)
  filter_upwards [he] with y hy
  exact fun ⟨i, z, hz⟩ => hx ⟨i, (hy i).mp ⟨z, hz⟩⟩

private theorem tubeWinner_existsUnique {x : Fin n → VF M} (hx : x ∈ tubeDomain cs G) :
    ∃! y, TubeWinner cs G x y :=
  finite_candidate_minimum (fun i y => (cs i).Candidate G x y) (tubeDisplacement x) hx
    (fun i _ _ => (cs i).candidate_unique)

private def tubeRetract (G : TubeGuard S n) (x : Fin n → VF M) : Fin n → VF M :=
  if hx : x ∈ tubeDomain cs G then Classical.choose (tubeWinner_existsUnique cs hx).exists else x

private theorem tubeRetract_wins {x : Fin n → VF M} (hx : x ∈ tubeDomain cs G) :
    TubeWinner cs G x (tubeRetract cs G x) := by
  rw [tubeRetract, dite_eq_left hx]
  exact Classical.choose_spec (tubeWinner_existsUnique cs hx).exists

private theorem tubeRetract_eq_of_wins {x y : Fin n → VF M} (hy : TubeWinner cs G x y) :
    tubeRetract cs G x = y := by
  have hx : x ∈ tubeDomain cs G := ⟨hy.choose, y, hy.choose_spec.1⟩
  exact (tubeWinner_existsUnique cs hx).unique (tubeRetract_wins cs hx) hy

private theorem tubeDisplacement_zero_iff {x y : Fin n → VF M} :
    tubeDisplacement x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hle := Finset.le_sup (f := fun j => Valued.v (x j - y j)) (Finset.mem_univ i)
    change Valued.v (x i - y i) ≤ tubeDisplacement x y at hle
    rw [h] at hle
    exact sub_eq_zero.mp (Valued.v.zero_iff.mp (le_antisymm hle zero_le))
  · rintro rfl
    apply le_antisymm _ zero_le
    exact Finset.sup_le (fun i _ => by simp)

private theorem tubeDisplacement_lt_iff {x y : Fin n → VF M} {r : VF M} (hr : r ≠ 0) :
    tubeDisplacement x y < Valued.v r ↔ x ∈ implicitBall y r :=
  (Finset.sup_lt_iff (bot_le.trans_lt (v_pos hr))).trans (by simp [implicitBall])

private theorem tubeRetract_fixes {x : Fin n → VF M} {i : Fin N}
    (hi : (cs i).Candidate G x x) : tubeRetract cs G x = x := by
  obtain ⟨j, _, hmin⟩ := tubeRetract_wins cs (G := G) ⟨i, x, hi⟩
  have hd := (hmin i x hi).1
  rw [tubeDisplacement_zero_iff.mpr rfl] at hd
  exact (tubeDisplacement_zero_iff.mp (le_antisymm hd zero_le)).symm

private theorem tubeRetract_continuous_at_root {x : Fin n → VF M} {i : Fin N}
    (hi : (cs i).Candidate G x x) : ContinuousAt (tubeRetract cs G) x := by
  have hfix := tubeRetract_fixes cs hi
  have hfix' := (cs i).retract_eq hi
  have hci := (cs i).available_near_and_continuous ⟨x, hi⟩
  apply Filter.tendsto_def.mpr
  intro U hU
  rw [hfix] at hU
  obtain ⟨r, hr, hrU⟩ := tubeBall_basis x hU
  have hnear : ∀ᶠ y in 𝓝 x, (cs i).retract G y ∈ implicitBall x r := by
    apply hci.2.preimage_mem_nhds
    rw [hfix']
    exact tubeBall_nhds x hr
  filter_upwards [hci.1, hnear, tubeBall_nhds x hr] with y hy hy' hyball
  have hc := (cs i).retract_candidate hy
  obtain ⟨j, _, hj⟩ := tubeRetract_wins cs (G := G) ⟨i, _, hc⟩
  have hsmall : tubeDisplacement y ((cs i).retract G y) < Valued.v r := by
    apply (tubeDisplacement_lt_iff hr).mpr
    intro k
    apply v_sub_lt_trans (hyball k)
    rw [Valuation.map_sub_swap]
    exact hy' k
  have hbound := (tubeDisplacement_lt_iff hr).mp ((hj i _ hc).1.trans_lt hsmall)
  apply hrU
  intro k
  apply v_sub_lt_trans _ (hyball k)
  rw [Valuation.map_sub_swap]
  exact hbound k

private theorem tubeRetract_continuous_at_nonroot
    (lands : ∀ i y, RegularPoint (cs i).q (cs i).s ((cs i).free y) ((cs i).pivot y) →
      G.eval y = 0)
    {x : Fin n → VF M} (hx : x ∈ tubeDomain cs G) (hxG : G.eval x ≠ 0) :
    ContinuousAt (tubeRetract cs G) x := by
  obtain ⟨i, hi, hmin⟩ := tubeRetract_wins cs hx
  have hiA : x ∈ (cs i).available G := ⟨_, hi⟩
  have hcont := ((cs i).available_near_and_continuous hiA).2
  apply hcont.congr_of_eventuallyEq
  have hloc (j : Fin N) : ∀ᶠ y in 𝓝 x,
      (y ∈ (cs j).available G ↔ x ∈ (cs j).available G) ∧
      (x ∈ (cs j).available G →
        tubeDisplacement y ((cs j).retract G y) = tubeDisplacement x ((cs j).retract G x)) := by
    have he := (cs j).available_eventually_iff hxG
    by_cases hj : x ∈ (cs j).available G
    · have hc := ((cs j).available_near_and_continuous hj).2
      have hne : x - (cs j).retract G x ≠ 0 := by
        intro h
        have he := sub_eq_zero.mp h
        exact hxG (he.symm ▸ lands j _ ((cs j).candidate_regular ((cs j).retract_candidate hj)))
      have hdis := eventually_sup_valuation_eq (continuousAt_id.sub hc) hne
      filter_upwards [he, hdis] with y hye hyd
      exact ⟨hye, fun _ => hyd⟩
    · exact he.mono (fun _ hy => ⟨hy, fun h => (hj h).elim⟩)
  filter_upwards [Filter.eventually_all.mpr hloc] with y hy
  have hiY := (hy i).1.mpr hiA
  apply tubeRetract_eq_of_wins cs
  refine ⟨i, (cs i).retract_candidate hiY, ?_⟩
  intro j z hz
  have hj : x ∈ (cs j).available G := (hy j).1.mp ⟨z, hz⟩
  rw [← (cs j).retract_eq hz, (hy j).2 hj, (hy i).2 hiA, (cs i).retract_eq hi]
  exact hmin j _ ((cs j).retract_candidate hj)

end Gluing

private theorem of_guard (S : Setting M)
    (I : Ideal (MvPolynomial (Fin n) S.fieldBase.field)) (G : TubeGuard S n)
    (hG : ∀ x, G.eval x = 0 ↔ x ∈ baseZeroLocus S I) :
    Nonempty (ClosedTube S (baseZeroLocus S I)) := by
  obtain ⟨N, cs, hlandsI, hcoverI⟩ := exists_tubeCharts S I
  have hlands (i : Fin N) (u) (z) (hr : RegularPoint (cs i).q (cs i).s u z) :
      G.eval ((cs i).join u z) = 0 := (hG _).mpr (hlandsI i u z hr)
  have hcover (x : Fin n → VF M) (hx : G.eval x = 0) :=
    hcoverI x ((hG x).mp hx)
  have hroot (x : Fin n → VF M) (hx : G.eval x = 0) : ∃ i, (cs i).Candidate G x x := by
    obtain ⟨i, hi⟩ := hcover x hx
    exact ⟨i, (cs i).candidate_self hx hi⟩
  have hzero (x : Fin n → VF M) (hx : G.eval x = 0) : x ∈ tubeDomain cs G := by
    obtain ⟨i, hi⟩ := hroot x hx
    exact ⟨i, x, hi⟩
  have hregular (i : Fin N) (y : Fin n → VF M)
      (hy : RegularPoint (cs i).q (cs i).s ((cs i).free y) ((cs i).pivot y)) :
      G.eval y = 0 := by
    simpa only [TubeChart.join_split] using hlands i _ _ hy
  have hw := tubeWinner_definable cs G
  have hdom : {x | ∃ y, TubeWinner cs G x y} = tubeDomain cs G := by
    ext x
    constructor
    · rintro ⟨y, i, hi, _⟩
      exact ⟨i, y, hi⟩
    · intro hx
      exact ⟨_, tubeRetract_wins cs hx⟩
  have hgraph : vfCorrespondenceGraph (tubeDomain cs G) (fun x => {tubeRetract cs G x}) =
      tubeRawGraph (TubeWinner cs G) := by
    ext a
    constructor
    · rintro ⟨x, hx, y, hy, he⟩
      have h : y = tubeRetract cs G x := Set.mem_singleton_iff.mp hy
      subst y
      exact ⟨x, _, tubeRetract_wins cs hx, he⟩
    · rintro ⟨x, y, hy, he⟩
      have h := tubeRetract_eq_of_wins cs hy
      obtain ⟨i, hi, _⟩ := hy
      exact ⟨x, ⟨i, y, hi⟩, y, h.symm, he⟩
  refine ⟨{
    W := tubeDomain cs G
    r := tubeRetract cs G
    W_def := hdom ▸ tubeRawGraph_domain hw
    graph_def := hgraph.symm ▸ hw
    clopen := tubeDomain_clopen cs hzero
    cont := ?_
    fixes := ?_
    lands := ?_
    small := ?_ }⟩
  · intro x hx
    by_cases hg : G.eval x = 0
    · obtain ⟨i, hi⟩ := hroot x hg
      exact (tubeRetract_continuous_at_root cs hi).continuousWithinAt
    · exact (tubeRetract_continuous_at_nonroot cs hregular hx hg).continuousWithinAt
  · intro x hx
    have hg := (hG x).mpr hx
    obtain ⟨i, hi⟩ := hroot x hg
    exact ⟨hzero x hg, tubeRetract_fixes cs hi⟩
  · intro x hx
    obtain ⟨i, hi, _⟩ := tubeRetract_wins cs hx
    exact (hG _).mp (hregular i _ ((cs i).candidate_regular hi))
  · intro x hx
    obtain ⟨i, hi, _⟩ := tubeRetract_wins cs hx
    exact (cs i).candidate_small hi

end AlgebraicTubeConstruction

/-- The finite ideal atlas produces a tube for the common zero locus of
any ideal over the setting's named field. -/
theorem exists_closedTube_baseZeroLocus (S : Setting M)
    (I : Ideal (MvPolynomial (Fin n) S.fieldBase.field)) :
    Nonempty (ClosedTube S (baseZeroLocus S I)) := by
  obtain ⟨g, F, hg, hF, he, hz⟩ := exists_baseZeroLocus_guard S I
  exact AlgebraicTubeConstruction.of_guard S I ⟨g, hg, F, hF, he⟩ hz

/-- Every closed definable set has a definable continuous clopen tube. -/
theorem exists_closedTube (B : Set (X n)) (hd : qcDef S B) (hc : IsClosed B) :
    Nonempty (ClosedTube S B) :=
  exists_closedTube_of_algebraic (exists_closedTube_baseZeroLocus S) B hd hc

section DefinableWeight

variable {S T : Setting M} {n : ℕ} {G : (Fin n → VF M) → VF M}

/-- The graph of a VF-valued function in raw VF codes. -/
def defWeightGraph (G : (Fin n → VF M) → VF M) : Set (Fin n ⊕ Fin 1 → M) :=
  {z | ∃ x, vfValues x = z ∘ Sum.inl ∧ z (.inr 0) = (G x).val}

/-- The function is definable with parameters in the setting's base. -/
def GraphOver (S : Setting M) (G : (Fin n → VF M) → VF M) : Prop :=
  (qcBase S).Definable LRV (defWeightGraph G)

theorem GraphOver.mem_base (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T)
    (x : (Fin n → VF M)) (hx : ∀ i, (x i).val ∈ qcBase T) : (G x).val ∈ qcBase T := by
  let fill (z : Fin 1 → M) := Sum.elim (vfValues x) z
  have hfill : (qcBase T).DefinableMap LRV fill := by
    rintro (i | i)
    · exact LRV.definableFun_const _ (hx i)
    · exact Set.DefinableFun.proj LRV
  have hdef := (hG.mono hST).preimage_map hfill
  apply T.hdcl
  refine (definableClosureAt_iff_raw T.hc _ .vf _).mpr ⟨?_, (G x).property⟩
  change (qcBase T).Definable LRV {z : Fin 1 → M | z 0 = (G x).val}
  convert hdef using 1
  ext z
  constructor
  · intro hz
    exact ⟨x, rfl, hz⟩
  · intro hz
    obtain ⟨y, hy, he⟩ := hz
    have hyx : y = x := vfValues_injective hy
    subst y
    exact he

/-- The weight is the named point with form (v(G(x))) on the nonzero part of the test set. -/
def absDefValue (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T)
    (U : Set ((Fin n → VF M))) (x : (Fin n → VF M)) : KCC (ext0 T x) :=
  if x ∈ U then
    if hGx : G x ≠ 0 then
      toKCC (ext0 T x) ((ext0 T x).jac (G x) hGx
        (hG.mem_base (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 x)))
    else 0
  else 0

/-- The valuation of the function, including its value at zero, is constant on a neighborhood. -/
def regularVal (G : (Fin n → VF M) → VF M) : Set ((Fin n → VF M)) :=
  {x | ∃ γ : Gamma M, ∀ y ∈ vfBall x γ, vfValue (G y) = vfValue (G x)}

theorem regularVal_isOpen (G : (Fin n → VF M) → VF M) : IsOpen (regularVal G) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨γ, hγ⟩
  apply Filter.mem_of_superset
    ((vfBall_isOpen modelValued_compatible x γ).mem_nhds (mem_vfBall_self x γ))
  intro y hy
  refine ⟨γ, fun z hz => ?_⟩
  exact (hγ z (mem_vfBall_of_common_center (vfBall_symm hy) hz)).trans (hγ y hy).symm

/-- Integrable representatives of the absolute weight determine the distribution on indicators. -/
def Dist.AgreesWithAbsDef (D : Dist S n) (hG : GraphOver S G) : Prop :=
  ∀ (T : Setting M) (hST : qcBase S ⊆ qcBase T) (U : Set ((Fin n → VF M)))
    (hd : qcDef T U) (hc : IsClopen U) (hb : qcBdd U) (g : IFn T n),
    (∀ x, valueKCC g x = absDefValue hG hST U x) →
      D.funct T hST (clopenIndicator T U hd hc hb) = integralIFn T n g


/-- The finite form attached to the nonzero values of the weight. -/
def defFiniteValue (G : (Fin n → VF M) → VF M) (x : (Fin n → VF M)) : Gamma M :=
  if h : G x ≠ 0 then finiteValue (G x) h else 1

/-- Deleting the zero values preserves definability. -/
theorem GraphOver.nonzero_definable (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T)
    {U : Set ((Fin n → VF M))} (hd : qcDef T U) : qcDef T {x ∈ U | G x ≠ 0} := by
  let I := Fin n ⊕ Fin 1
  have hneq : (qcBase T).Definable LRV {z : I → M | z (.inr 0) ≠ (0 : VF M).val} :=
    ((Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ T.zero_mem_base)).compl
  have h :=
    ((hG.mono hST).inter ((hd.preimage_comp (Sum.inl : Fin n → I)).inter hneq)).image_comp
      (Sum.inl : Fin n → I)
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, ⟨hx, h₀⟩, rfl⟩
    refine ⟨Sum.elim (vfValues x) (fun _ => (G x).val), ⟨⟨x, rfl, rfl⟩, ⟨x, hx, rfl⟩, ?_⟩, rfl⟩
    exact fun he => h₀ (Subtype.ext he)
  · rintro ⟨w, ⟨⟨x, hx, hGx⟩, ⟨y, hy, hyw⟩, hw⟩, rfl⟩
    have he : y = x := vfValues_injective (hyw.trans hx.symm)
    subst y
    exact ⟨x, ⟨hy, fun h₀ => hw (hGx.trans (congrArg Subtype.val h₀))⟩, hx⟩

private theorem closedTube_nonzero_rv {a : VF M} (ha : a ≠ 0) :
    GammaParameters.NonzeroRV (iRv a.val) :=
  ⟨(rv M a).property, fun h => ha ((rv_eq_zero_iff a).mp (Subtype.ext h))⟩

/-- The finite form graph is definable on a definable set of nonzero values. -/
theorem GraphOver.finiteValue_definable (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T)
    {U : Set ((Fin n → VF M))} (hd : qcDef T U) (h₀ : ∀ x ∈ U, G x ≠ 0) :
    (qcBase T).Definable LRV (vfGammaGraph U (defFiniteValue G)) := by
  let I := Fin n ⊕ Fin 1
  let J := I ⊕ Fin 1
  let φ : I → J := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let atGamma (z : J → M) := z (.inl (.inr 0))
  let atWeight (z : J → M) := z (.inr 0)
  have hΓ : (qcBase T).Definable LRV {z : J → M | GammaParameters.NonzeroRV (atGamma z)} :=
    (GammaParameters.nonzero_rv_definable _).preimage_comp (fun _ : Fin 1 => (.inl (.inr 0) : J))
  have hg : (qcBase T).DefinableFun LRV atGamma := Set.DefinableFun.proj LRV
  have hw : (qcBase T).DefinableFun LRV atWeight := Set.DefinableFun.proj LRV
  have hRel := (((hd.preimage_comp (Sum.inl ∘ Sum.inl : Fin n → J)).inter hΓ).inter
    ((hG.mono hST).preimage_comp φ)).inter
      ((rvCode_compare_definable hg (rv_scalarCode_definable hw)).inter
        (rvCode_compare_definable (rv_scalarCode_definable hw) hg))
  have hCode (x : (Fin n → VF M)) (hx : x ∈ U) (t : M) (ht : GammaParameters.NonzeroRV t) :
      GammaParameters.codeValue t = defFiniteValue G x ↔
        iLe t (iRv (G x).val) ∧ iLe (iRv (G x).val) t := by
    rw [defFiniteValue, dite_eq_left (h₀ x hx), ← codeValue_rv_finite (G x) (h₀ x hx),
      le_antisymm_iff, codeValue_le_iff_iLe _ _ ht (closedTube_nonzero_rv (h₀ x hx)),
      codeValue_le_iff_iLe _ _ (closedTube_nonzero_rv (h₀ x hx)) ht]
  convert hRel.image_comp (Sum.inl : I → J) using 1
  ext z
  constructor
  · rintro ⟨ht, x, hx, he, hγ⟩
    let w : J → M := Sum.elim z (fun _ => (G x).val)
    refine ⟨w, ⟨⟨⟨⟨x, hx, he⟩, ht⟩, ⟨x, he, rfl⟩⟩, (hCode x hx _ ht).mp hγ⟩, rfl⟩
  · rintro ⟨w, ⟨⟨⟨⟨x, hx, he⟩, ht⟩, ⟨y, hey, hGy⟩⟩, hle⟩, rfl⟩
    have hy : y = x := vfValues_injective (hey.trans he.symm)
    subst y
    refine ⟨ht, x, hx, he, (hCode x hx _ ht).mpr ?_⟩
    change iLe (atGamma w) (iRv (atWeight w)) ∧ iLe (iRv (atWeight w)) (atGamma w) at hle
    change atWeight w = (G x).val at hGy
    rwa [hGy] at hle

/-- A clopen set lying in the regular locus stays clopen after deleting the zero values. -/
theorem regularVal.nonzero_clopen {U : Set ((Fin n → VF M))} (hc : IsClopen U)
    (hU : U ⊆ regularVal G) : IsClopen {x ∈ U | G x ≠ 0} := by
  have hsub (x y : (Fin n → VF M)) (hxy : vfValue (G y) = vfValue (G x)) :
      G y ≠ 0 ↔ G x ≠ 0 := by
    rw [ne_eq, ne_eq, ← vfValue_eq_infinity_iff, ← vfValue_eq_infinity_iff, hxy]
  have hopen (P : (Fin n → VF M) → Prop)
      (hP : ∀ x y, vfValue (G y) = vfValue (G x) → (P y ↔ P x)) :
      IsOpen {x ∈ U | P x} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx, hPx⟩
    obtain ⟨γ, hγ⟩ := hU hx
    refine Filter.mem_of_superset
      (Filter.inter_mem (hc.isOpen.mem_nhds hx)
        ((vfBall_isOpen modelValued_compatible x γ).mem_nhds (mem_vfBall_self x γ))) ?_
    rintro y ⟨hy, hyγ⟩
    exact ⟨hy, (hP x y (hγ y hyγ)).mpr hPx⟩
  refine ⟨isOpen_compl_iff.mp ?_, hopen (fun x => G x ≠ 0) hsub⟩
  convert hc.isClosed.isOpen_compl.union
    (hopen (fun x => G x = 0) (fun x y hxy => by simpa only [ne_eq, not_not] using not_congr (hsub x y hxy))) using 1
  ext z
  by_cases hz : z ∈ U <;> simp [hz]


/-- Raw pairs of VF tuples on which the valuations of the weight agree. -/
private def defWeightSameVal (G : (Fin n → VF M) → VF M) : Set (Fin n ⊕ Fin n → M) :=
  {w | ∃ x y, vfValues x = w ∘ Sum.inl ∧ vfValues y = w ∘ Sum.inr ∧
    vfValue (G y) = vfValue (G x)}

private theorem defWeightSameVal_at (G : (Fin n → VF M) → VF M) (x y : (Fin n → VF M)) :
    Sum.elim (vfValues x) (vfValues y) ∈ defWeightSameVal G ↔
      vfValue (G y) = vfValue (G x) := by
  constructor
  · rintro ⟨x', y', hx, hy, hval⟩
    have hx' : x' = x := vfValues_injective hx
    have hy' : y' = y := vfValues_injective hy
    subst x'
    subst y'
    exact hval
  · intro h
    exact ⟨x, y, rfl, rfl, h⟩

private theorem GraphOver.sameVal_definable (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T) :
    (qcBase T).Definable LRV (defWeightSameVal G) := by
  let I := Fin n ⊕ Fin n
  let J := I ⊕ Fin 2
  let a : Fin n ⊕ Fin 1 → J := Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => .inr 0)
  let b : Fin n ⊕ Fin 1 → J := Sum.elim (Sum.inl ∘ Sum.inr) (fun _ => .inr 1)
  let za (z : J → M) := z (.inr 0)
  let zb (z : J → M) := z (.inr 1)
  have hza : (qcBase T).DefinableFun LRV za := Set.DefinableFun.proj LRV
  have hzb : (qcBase T).DefinableFun LRV zb := Set.DefinableFun.proj LRV
  have ha := (hG.mono hST).preimage_comp a
  have hb := (hG.mono hST).preimage_comp b
  have hle := rvCode_compare_definable (rv_scalarCode_definable hza) (rv_scalarCode_definable hzb)
  have hge := rvCode_compare_definable (rv_scalarCode_definable hzb) (rv_scalarCode_definable hza)
  have hval (x y : VF M) :
      iLe (iRv x.val) (iRv y.val) ∧ iLe (iRv y.val) (iRv x.val) ↔ vfValue y = vfValue x := by
    have hl : iLe (iRv x.val) (iRv y.val) ↔ vfValue x ≤ vfValue y :=
      (Values.vrv_le_iff (rv M x) (rv M y)).symm
    have hr : iLe (iRv y.val) (iRv x.val) ↔ vfValue y ≤ vfValue x :=
      (Values.vrv_le_iff (rv M y) (rv M x)).symm
    rw [hl, hr]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  convert ((ha.inter hb).inter (hle.inter hge)).image_comp (Sum.inl : I → J) using 1
  ext w
  constructor
  · rintro ⟨x, y, hx, hy, hv⟩
    let z (i : J) := Sum.elim w (![ (G x).val, (G y).val ] : Fin 2 → M) i
    exact ⟨z, ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, (hval _ _).mpr hv⟩, rfl⟩
  · rintro ⟨z, ⟨⟨⟨x, hx, hxG⟩, ⟨y, hy, hyG⟩⟩, hv⟩, rfl⟩
    change za z = (G x).val at hxG
    change zb z = (G y).val at hyG
    change iLe (iRv (za z)) (iRv (zb z)) ∧ iLe (iRv (zb z)) (iRv (za z)) at hv
    rw [hxG, hyG] at hv
    exact ⟨x, y, hx, hy, (hval _ _).mp hv⟩

private def defWeightRadii (G : (Fin n → VF M) → VF M) (U : Set ((Fin n → VF M))) (x : (Fin n → VF M)) : Set (Gamma M) :=
  InteriorRadii {y ∈ U | vfValue (G y) = vfValue (G x)} x

private theorem GraphOver.weightRadii_definable (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T)
    {U : Set ((Fin n → VF M))} (hd : qcDef T U) :
    (qcBase T).Definable LRV (vfGammaFamilyCodes U (defWeightRadii G U)) := by
  let I := Fin n ⊕ Fin 1
  let J := I ⊕ Fin n
  let ix : Fin n → J := Sum.inl ∘ Sum.inl
  let iy : Fin n → J := Sum.inr
  let ic : Fin 1 → J := Sum.inl ∘ Sum.inr
  let ib : (Fin n ⊕ Fin n) ⊕ Fin 1 → J := Sum.elim (Sum.elim ix iy) ic
  have hball := (rawGammaBallRelation_definable (qcBase T) n).preimage_comp ib
  -- Quantify over points in the ball that leave the valuation fibre.
  have hnot :=
    (hball.inter (((hd.preimage_comp iy).inter
      ((hG.sameVal_definable hST).preimage_comp (Sum.elim ix iy))).compl)).exists_of_finite
  have hge := (gamma_ge_one_codes_definable T.hc (qcBase T)).preimage_comp (Sum.inr : Fin 1 → I)
  convert ((hd.preimage_comp (Sum.inl : Fin n → I)).inter hge).inter hnot.compl using 1
  ext z
  constructor
  · rintro ⟨ht, x, hx, he, hγ, hall⟩
    refine ⟨⟨⟨x, hx, he⟩, ht, hγ⟩, fun ⟨w, hw, hn⟩ => ?_⟩
    let y : (Fin n → VF M) := fun i => ⟨w i, hw.2.2.1 i⟩
    have hz : Sum.elim (Sum.elim (vfValues x) (vfValues y)) (fun _ : Fin 1 => z (.inr 0)) =
        Sum.elim z w ∘ ib := by
      funext i
      rcases i with (i | i) | i
      · exact congrFun he i
      · rfl
      · fin_cases i
        rfl
    have hy := hall ((rawGammaBallRelation_iff x y _ ht).mp (hz ▸ hw))
    apply hn
    refine ⟨⟨y, hy.1, rfl⟩, ⟨x, y, he, rfl, hy.2⟩⟩
  · rintro ⟨⟨⟨x, hx, he⟩, ht, hγ⟩, hn⟩
    refine ⟨ht, x, hx, he, hγ, fun y hy => ?_⟩
    have hz : Sum.elim (Sum.elim (vfValues x) (vfValues y)) (fun _ : Fin 1 => z (.inr 0)) =
        Sum.elim z (vfValues y) ∘ ib := by
      funext i
      rcases i with (i | i) | i
      · exact congrFun he i
      · rfl
      · fin_cases i
        rfl
    have hw := hz ▸ (rawGammaBallRelation_iff x y _ ht).mpr hy
    have hgood := not_not.mp (fun h => hn ⟨vfValues y, hw, h⟩)
    obtain ⟨⟨y', hy', hy'e⟩, ⟨x', y'', hx'e, hy''e, hval⟩⟩ := hgood
    have hy₁ : y' = y := vfValues_injective hy'e
    have hx₁ : x' = x := vfValues_injective (hx'e.trans he.symm)
    have hy₂ : y'' = y := vfValues_injective hy''e
    subst y'
    subst x'
    subst y''
    exact ⟨hy', hval⟩


/-- The regular locus of a definable VF-valued function is definable. -/
theorem GraphOver.regularVal_definable (hG : GraphOver S G) : qcDef S (regularVal G) := by
  have hd : qcDef S (Set.univ : Set (Fin n → VF M)) := vf_univ_definable _
  have h := (hG.weightRadii_definable Set.Subset.rfl hd).image_comp
    (Sum.inl : Fin n → Fin n ⊕ Fin 1)
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, ⟨γ, hγ⟩, rfl⟩
    let δ := max (1 : Gamma M) γ
    obtain ⟨t, ht, htδ⟩ := GammaParameters.EndpointLogic.codeValue_surjective δ
    refine ⟨Sum.elim (vfValues x) (fun _ => t), ⟨ht, x, Set.mem_univ x, rfl, ?_⟩, rfl⟩
    change GammaParameters.codeValue t ∈ defWeightRadii G Set.univ x
    rw [htδ]
    exact ⟨le_max_left _ _, fun y hy => ⟨Set.mem_univ _, hγ y (vfBall_anti (le_max_right _ _) hy)⟩⟩
  · rintro ⟨w, ⟨ht, x, _, he, hγ⟩, rfl⟩
    exact ⟨x, ⟨GammaParameters.codeValue (w (.inr 0)), fun y hy => (hγ.2 hy).2⟩, he⟩

/-- A single base-named ball radius preserves both a bounded clopen test set and the weight's
valuation when the test set lies in the regular locus. -/
theorem GraphOver.exists_uniform_weight_radius (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T)
    {U : Set (Fin n → VF M)} (hd : qcDef T U) (hc : IsClopen U) (hb : qcBdd U)
    (hU : U ⊆ regularVal G) :
    ∃ δ : VF M, ∃ hδ : δ ≠ 0, δ.val ∈ qcBase T ∧
      ∀ x ∈ U, ∀ y ∈ vfBall x (finiteValue δ hδ), y ∈ U ∧ vfValue (G y) = vfValue (G x) := by
  have hne (x : Fin n → VF M) (hx : x ∈ U) : (defWeightRadii G U x).Nonempty := by
    obtain ⟨γ, hγ⟩ := hU hx
    obtain ⟨ρ, hρ⟩ := exists_vfBall_subset_nhds modelValued_compatible x (hc.isOpen.mem_nhds hx)
    let b := max 1 (max γ ρ)
    have hγb : γ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
    have hρb : ρ ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨b, le_max_left _ _, fun y hy => ⟨hρ (vfBall_anti hρb hy), hγ y (vfBall_anti hγb hy)⟩⟩
  obtain ⟨p, hp, hpdef⟩ := exists_least_closed_upper_ray_family T.C.model00 T.hc
    U (defWeightRadii G U) (hG.weightRadii_definable hST hd) hne
      (fun _ _ => ⟨1, fun _ h => h.1⟩)
      (fun _ _ _ h _ hle => interiorRadii_upper h hle)
      (fun x _ γ h => interiorRadii_closed x γ h)
  have hpart : IsOpenDiscPartition U p := by
    intro x hx y hy hxy
    have hsame := ((hp x hx).1.2 hxy).2
    let V := {z ∈ U | vfValue (G z) = vfValue (G x)}
    have hpy : IsLeast (InteriorRadii V y) (p y) := by
      have heq : {z ∈ U | vfValue (G z) = vfValue (G y)} = V := by
        simp only [hsame, V]
      have hl := hp y hy
      change IsLeast (InteriorRadii {z ∈ U | vfValue (G z) = vfValue (G y)} y) (p y) at hl
      rwa [heq] at hl
    have hpx : IsLeast (InteriorRadii V x) (p x) := hp x hx
    have hpxy : p y ≤ p x := hpy.2 ⟨hpx.1.1, fun z hz =>
      hpx.1.2 (mem_vfBall_of_common_center (vfBall_symm hxy) hz)⟩
    refine le_antisymm hpxy (hpx.2 ⟨hpy.1.1, fun z hz => ?_⟩)
    have hyx : x ∈ vfBall y (p y) := vfBall_anti hpxy (vfBall_symm hxy)
    exact hpy.1.2 (mem_vfBall_of_common_center (vfBall_symm hyx) hz)
  obtain ⟨β, hβ, hpβ⟩ := bounded_partition_has_named_bound T.C.model00 T.hc T.C.uncountable
    T.C.saturated modelValued_compatible U hd hc.isClosed hb p hpart hpdef
  obtain ⟨δ, hδ, hδT, _, hv⟩ := T.exists_point_above β hβ
  refine ⟨δ, hδ, hδT, fun x hx y hy => ?_⟩
  exact (hp x hx).1.2 (vfBall_anti ((hpβ x hx).trans hv.le) hy)

private theorem qcWeightGraph_noLabels {U : Set (Fin n → VF M)} {p : (Fin n → VF M) → Gamma M}
    (hp : (T.C.base : Set M).Definable LRV (vfGammaGraph U p)) :
    (T.C.base : Set M).Definable LRV
      (mixedGammaGraph {q : Mixed M n 0 | q.1 ∈ U} (fun q => p q.1)) := by
  have htuple (q : Mixed M n 0) : mixedTuple q = vfValues q.1 :=
    append_elim0 _ _
  convert hp using 1
  ext z
  change (_ ∧ ∃ q : Mixed M n 0, q.1 ∈ U ∧ mixedTuple q = z ∘ Sum.inl ∧ _) ↔ _
  constructor
  · rintro ⟨hz, q, hq, hqz, hpq⟩
    exact ⟨hz, q.1, hq, (htuple q).symm.trans hqz, hpq⟩
  · rintro ⟨hz, x, hx, hxz, hpx⟩
    exact ⟨hz, (x, Fin.elim0), hx, (htuple (x, Fin.elim0)).trans hxz, hpx⟩

private def qcWeightCarrier (U : Set (Fin n → VF M))
    (hU : (T.C.base : Set M).Definable LRV (vfValues '' U)) :
    DefSet (rawMixedSpace (M := M) n 0) (T.C.base : Set M) :=
  ⟨{q | q.1 ∈ U}, Bounded.mixed_vf_definable hU⟩

private def qcWeightObj (U : Set (Fin n → VF M))
    (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (p : (Fin n → VF M) → Gamma M)
    (hp : (T.C.base : Set M).Definable LRV (vfGammaGraph U p))
    (hr : ∃ (r : VF M) (hr0 : r ≠ 0), r.val ∈ (T.C.base : Set M) ∧
      ∀ x ∈ U, ∀ y ∈ vfBall x (finiteValue r hr0), y ∈ U ∧ p y = p x) :
    VFObject (M := M) (T.C.base : Set M) n where
  labels := 0
  carrier := qcWeightCarrier U hU
  form := gammaFormMap (qcWeightCarrier U hU) (fun q => p q.1) (qcWeightGraph_noLabels hp)
  proper := by
    obtain ⟨γ, hγ⟩ := hUb
    obtain ⟨r, hr0, hrT, hr⟩ := hr
    have hrNamed := T.finiteValue_named_of_mem r hr0 hrT
    exact ⟨(qcWeightCarrier U hU).definable, ⟨γ, fun q hq i => hγ q.1 hq i⟩,
      ⟨1, fun _ _ i => i.elim0⟩,
      fun _ => ⟨fun _ => finiteValue r hr0, fun _ => hrNamed.mono Set.subset_union_left,
        fun x y hxy => ⟨fun hx => (hr x hx y hxy.symm).1, fun hy => (hr y hy x hxy).1⟩⟩⟩
  formCovariant := by
    obtain ⟨r, hr0, hrT, hr⟩ := hr
    exact fun _ => ⟨fun _ => finiteValue r hr0,
      fun _ => (T.finiteValue_named_of_mem r hr0 hrT).mono Set.subset_union_left,
      fun x y hx _ hxy => (hr x hx y hxy.symm).2.symm⟩
  finiteRV _ := Set.toFinite _

private theorem qcWeight_valueKCC_embIFn (f : T.Fun n) (x : Fin n → VF M) :
    valueKCC (embIFn T n f) x = toKCC (ext0 T x)
      (Bounded.baseChangeKRC T.hc (ModelValueGroup M) (adjoinPt_subset_ext0 T x)
        (Setting.Fun.value T f x)) := by
  let a : KR (ext0 T x) := Bounded.baseChangeKRC T.hc (ModelValueGroup M) (adjoinPt_subset_ext0 T x)
    (Setting.Fun.value T f x)
  have hslice : lastSlice T (prodFun T (mmFun T) f) x = a • mmFun (ext0 T x) := by
    refine lastSlice_eq_of_agr _ _ _ fun d => ?_
    rw [prodFun_value]
    erw [smul_value (S := ext0 T x) a (mmFun (ext0 T x)) d]
    by_cases hd : d 0 ∈ mmSet
    · rw [mmFun_value_mem d hd, mmFun_value_mem d hd, map_one, one_mul, mul_one]
      unfold Agr toPt
      rw [baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
      dsimp [a]
      rw [baseChangeKRC_baseChangeKRC]
    · rw [mmFun_value_not_mem d hd, mmFun_value_not_mem d hd, map_zero, zero_mul, mul_zero]
      exact Agr.zero
  change kccAt ⟨prodFun T (mmFun T) f, firstInv_prodFun_mm f⟩ x = toKCC (ext0 T x) a
  unfold kccAt toKCC
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (algebraMap _ _ a)
  congr 1
  exact Subtype.ext hslice

private theorem qcWeight_fibre (U : Set (Fin n → VF M))
    (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (p : (Fin n → VF M) → Gamma M)
    (hp : (T.C.base : Set M).Definable LRV (vfGammaGraph U p))
    (hr : ∃ (r : VF M) (hr0 : r ≠ 0), r.val ∈ (T.C.base : Set M) ∧
      ∀ x ∈ U, ∀ y ∈ vfBall x (finiteValue r hr0), y ∈ U ∧ p y = p x)
    (x : Fin n → VF M) (hx : x ∈ U) (hγ : Bounded.GammaNamed ((ext0 T x).C.base : Set M) (p x)) :
    Bounded.extObj (adjoinPt_subset_ext0 T x) (Bounded.fibreObject (qcWeightObj U hU hUb p hp hr) x) =
      Bounded.ptObj T.hc hγ := by
  refine Bounded.obj_ext rfl (fun q => ?_) (fun q h₁ h₂ => ?_)
  · change Fin.append x q.1 ∈ U ↔ True
    rw [append_elim0]
    exact iff_true_intro hx
  · change p (Fin.append x q.1) = 1 * p x
    rw [append_elim0, one_mul]


private theorem qcWeight_valueKCC (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T)
    (U : Set (Fin n → VF M)) (hd : qcDef T U) (hb : qcBdd U)
    (h₀ : ∀ x ∈ U, G x ≠ 0)
    (hr : ∃ (r : VF M) (hr0 : r ≠ 0), r.val ∈ qcBase T ∧
      ∀ x ∈ U, ∀ y ∈ vfBall x (finiteValue r hr0), y ∈ U ∧ defFiniteValue G y = defFiniteValue G x)
    (x : Fin n → VF M) :
    valueKCC (embIFn T n (indFun T (qcWeightObj U hd hb (defFiniteValue G)
      (hG.finiteValue_definable hST hd h₀) hr))) x = absDefValue hG hST U x := by
  rw [qcWeight_valueKCC_embIFn, absDefValue]
  by_cases hx : x ∈ U
  · rw [ite_eq_left hx, dite_eq_left (h₀ x hx), indFun_value]
    unfold Bounded.valueAt
    rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
    have hbase := hG.mem_base (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 x)
    have hγ : Bounded.GammaNamed ((ext0 T x).C.base : Set M) (defFiniteValue G x) := by
      rw [defFiniteValue, dite_eq_left (h₀ x hx)]
      exact (ext0 T x).value_named _ (h₀ x hx) hbase
    rw [qcWeight_fibre U hd hb (defFiniteValue G) (hG.finiteValue_definable hST hd h₀) hr x hx hγ]
    change toKCC (ext0 T x) (Bounded.toKRC _ _ _ (Bounded.jD _ hγ _)) =
      toKCC (ext0 T x) ((ext0 T x).jac _ (h₀ x hx) hbase)
    unfold Setting.jac
    revert hγ
    rw [defFiniteValue, dite_eq_left (h₀ x hx)]
    intro hγ
    rfl
  · rw [ite_eq_right hx, indFun_value_not_mem _ x (fun ⟨_, ht⟩ => hx ht), map_zero, map_zero]

/-- On a bounded clopen test set in the regular locus, the absolute weight has an
integrable representative. -/
theorem GraphOver.exists_absDefIFn (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T)
    (U : Set (Fin n → VF M)) (hd : qcDef T U) (hc : IsClopen U) (hb : qcBdd U)
    (hU : U ⊆ regularVal G) :
    ∃ f : IFn T n, ∀ x, valueKCC f x = absDefValue hG hST U x := by
  let V := {x ∈ U | G x ≠ 0}
  have hdV := hG.nonzero_definable hST hd
  have hcV := regularVal.nonzero_clopen hc hU
  have hbV : qcBdd V := hb.imp fun _ hγ x hx => hγ x hx.1
  have h₀ : ∀ x ∈ V, G x ≠ 0 := fun _ hx => hx.2
  obtain ⟨r, hr0, hrT, hr⟩ := hG.exists_uniform_weight_radius hST hdV hcV hbV
    (fun _ hx => hU hx.1)
  have hr' : ∃ (r : VF M) (hr0 : r ≠ 0), r.val ∈ qcBase T ∧
      ∀ x ∈ V, ∀ y ∈ vfBall x (finiteValue r hr0), y ∈ V ∧ defFiniteValue G y = defFiniteValue G x := by
    refine ⟨r, hr0, hrT, fun x hx y hy => ?_⟩
    obtain ⟨hyV, hval⟩ := hr x hx y hy
    refine ⟨hyV, ?_⟩
    simp only [defFiniteValue, dite_eq_left (h₀ x hx), dite_eq_left (h₀ y hyV)]
    exact Subtype.ext hval
  refine ⟨embIFn T n (indFun T (qcWeightObj V hdV hbV (defFiniteValue G)
    (hG.finiteValue_definable hST hdV h₀) hr')), fun x => ?_⟩
  rw [qcWeight_valueKCC hG hST V hdV hbV h₀ hr']
  by_cases hx : x ∈ U <;> by_cases hGx : G x ≠ 0 <;> simp [absDefValue, V, hx, hGx]

end DefinableWeight

section RegularValueGeometry

open Filter Topology SpecialTransformations.Section8

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {n : ℕ}
variable {G : (Fin n → VF M) → VF M}

private theorem graphOver_vfGraph (hG : GraphOver S G) :
    (qcBase S).Definable LRV (vfGraph (fun x => fun _ : Fin 1 => G x)) := by
  change (qcBase S).Definable LRV (defWeightGraph G) at hG
  convert hG using 1
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl, rfl⟩
  · rintro ⟨x, h₁, h₂⟩
    refine ⟨x, ?_⟩
    funext i
    rcases i with i | i
    · exact congrFun h₁ i
    · fin_cases i
      exact h₂.symm

private theorem qcDef_zero_of_graphOver (hG : GraphOver S G) : qcDef S {x | G x = 0} := by
  let F (z : Fin n → M) : Fin n ⊕ Fin 1 → M := Sum.elim z (fun _ => (0 : VF M).val)
  have hF : (qcBase S).DefinableMap LRV F := by
    rintro (i | i)
    · exact Set.DefinableFun.proj LRV
    · exact LRV.definableFun_const _ S.zero_mem_base
  convert hG.preimage_map hF using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, rfl, (congrArg Subtype.val hy).symm⟩
  · rintro ⟨y, hy, hz⟩
    exact ⟨y, Subtype.ext hz.symm, hy⟩

/-- At an algebraically independent point, the value of a definable VF function is locally constant. -/
theorem mem_regularVal_of_independent (hG : GraphOver S G) (x : Fin n → VF M)
    (hx : AlgebraicIndependent (vfParameterField (qcBase S)) x) : x ∈ regularVal G := by
  by_cases hGx : G x = 0
  · have hz := qcDef_zero_of_graphOver hG
    have hsorted := raw_definableOver_sorted S.hc (qcBase S) (fun _ : Fin n => .vf)
      (vfValues '' {y | G y = 0}) hz (by rintro _ ⟨y, _, rfl⟩ i; exact (y i).property)
    have hnx := independent_definable_mem_nhds modelValued_compatible (qcBase S) _ hsorted
      x hx ⟨x, hGx, rfl⟩
    obtain ⟨γ, hγ⟩ := exists_vfBall_subset_nhds modelValued_compatible x hnx
    refine ⟨γ, fun y hy => ?_⟩
    obtain ⟨z, hz, he⟩ := hγ hy
    have he' := vfValues_injective he
    rw [← he', hz, hGx]
  · have hc := continuousAt_of_independent S.hc S.C.uncountable.le
      S.C.saturated S.C.small modelValued_compatible (fun y => fun _ : Fin 1 => G y)
      (graphOver_vfGraph hG) x hx
    have hcG : ContinuousAt G x := (continuous_apply (0 : Fin 1)).continuousAt.comp hc
    have hnear := hcG.preimage_mem_nhds (Valued.locally_const (Valued.v.ne_zero_iff.mpr hGx))
    obtain ⟨γ, hγ⟩ := exists_vfBall_subset_nhds modelValued_compatible x hnear
    exact ⟨γ, fun y hy => (DiamondIntegral.Section7.Lemma720.vfValue_eq_iff modelValued_compatible _ _).mpr
      (hγ hy)⟩

private theorem vfParameterField_eq_setting (S : Setting M) :
    vfParameterField (qcBase S) = S.fieldBase.field := by
  apply le_antisymm
  · exact Subfield.closure_le.mpr fun x hx => (S.mem_fieldBase x).mpr hx
  · exact fun x hx => Subfield.subset_closure ((S.mem_fieldBase x).mp hx)

/-- The locus where the valuation of a definable VF function is not locally constant has a
proper algebraic cover by one polynomial over the original base. -/
theorem regularVal_exists_exception (hG : GraphOver S G)
    (hBad : qcDef S (regularVal G)ᶜ) :
    ∃ P : MvPolynomial (Fin n) (VF M), P ≠ 0 ∧ OverBase S P ∧
      (regularVal G)ᶜ ⊆ {x | MvPolynomial.eval x P = 0} ∧
      {x | MvPolynomial.eval x P = 0} ≠ Set.univ := by
  let B := vfObjectOfRaw hBad
  have hdep (b : B) : ¬ AlgebraicIndependent (vfParameterField (qcBase S)) (b.val.1 ∘ id) := by
    intro hind
    have hmem : vfValues b.val.1 ∈ vfValues '' (regularVal G)ᶜ := b.property
    obtain ⟨y, hy, he⟩ := hmem
    exact hy (vfValues_injective he ▸ mem_regularVal_of_independent hG b.val.1 hind)
  obtain ⟨p, hp, hz⟩ := exists_polynomial_vanishing_on_selection S.C.saturated S.C.small B id hdep
  let P := p.map (vfParameterField (qcBase S)).subtype
  have hP : P ≠ 0 := by
    intro he
    exact hp ((MvPolynomial.map_injective _ Subtype.val_injective) (by simpa only [map_zero] using he))
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro d
    rw [MvPolynomial.coeff_map]
    exact (S.mem_fieldBase _).mp (vfParameterField_eq_setting S ▸ (p.coeff d).property)
  · intro x hx
    let b : B := ⟨(x, Fin.elim0), x, hx, rfl⟩
    change MvPolynomial.eval x (p.map (vfParameterField (qcBase S)).subtype) = 0
    rw [MvPolynomial.eval_map]
    exact hz b
  · intro he
    obtain ⟨x, -, hx⟩ := poly_exists_nonroot_in_ball P hP 0 1
    have hm : x ∈ {x | MvPolynomial.eval x P = 0} := he.symm ▸ Set.mem_univ x
    exact hx hm

end RegularValueGeometry

/-- The nonregular locus is closed, definable, and contained in a proper named hypersurface. -/
theorem regularVal_geometry {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {S : Setting M} {n : ℕ} {G : (Fin n → VF M) → VF M} (hG : GraphOver S G) :
    qcDef S (regularVal G) ∧ IsOpen (regularVal G) ∧ qcDef S (regularVal G)ᶜ ∧
      ∃ P : MvPolynomial (Fin n) (VF M), P ≠ 0 ∧ OverBase S P ∧
        (regularVal G)ᶜ ⊆ {x | MvPolynomial.eval x P = 0} ∧
        {x | MvPolynomial.eval x P = 0} ≠ Set.univ := by
  have hd := hG.regularVal_definable
  have hc : qcDef S (regularVal G)ᶜ := by
    unfold qcDef
    rw [Set.compl_eq_univ_sdiff, Set.image_sdiff vfValues_injective]
    exact (vf_univ_definable _).inter hd.compl
  exact ⟨hd, regularVal_isOpen G, hc, regularVal_exists_exception hG hc⟩

section SignedTubeTests

variable {G : (Fin n → VF M) → VF M}

namespace ClosedTube

/-- The indicator of a bounded clopen test set minus the indicator of its retraction
preimage, weighted by the definable function, has an integrable representative. -/
theorem exists_signedTestIFn (hG : GraphOver S G) (R : ClosedTube S (regularVal G)ᶜ)
    (hST : qcBase S ⊆ qcBase T) (U : Set (Fin n → VF M))
    (hd : qcDef T U) (hc : IsClopen U) (hb : qcBdd U) :
    ∃ f : IFn T n, ∀ x, valueKCC f x =
      absDefValue hG hST (U \ R.hit U) x - absDefValue hG hST (R.hit U \ U) x := by
  have hHdef := R.hit_definable hST hd
  have hHcl := R.hit_clopen hc
  have hHbd := R.hit_bounded hb
  have hpos : U \ R.hit U ⊆ regularVal G := by
    intro x hx
    by_contra h
    exact hx.2 ((R.mem_hit_at_root U h).mpr hx.1)
  have hneg : R.hit U \ U ⊆ regularVal G := by
    intro x hx
    by_contra h
    exact hx.2 ((R.mem_hit_at_root U h).mp hx.1)
  obtain ⟨p, hp⟩ := hG.exists_absDefIFn hST (U \ R.hit U)
    (by rw [qcDef, Set.image_sdiff vfValues_injective]; exact hd.inter hHdef.compl)
    (hc.diff hHcl) (hb.imp fun _ hγ _ hx => hγ _ hx.1) hpos
  obtain ⟨q, hq⟩ := hG.exists_absDefIFn hST (R.hit U \ U)
    (by rw [qcDef, Set.image_sdiff vfValues_injective]; exact hHdef.inter hd.compl)
    (hHcl.diff hc) (hHbd.imp fun _ hγ _ hx => hγ _ hx.1) hneg
  exact ⟨p - q, fun x => by rw [valueKCC_sub', hp, hq]⟩

/-- On a test set disjoint from the retract, every signed representative is the original
weighted representative. -/
theorem signedTestIFn_eq_of_disjoint {B : Set (Fin n → VF M)} (R : ClosedTube S B)
    (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T) {U : Set (Fin n → VF M)}
    (hU : Disjoint U B) {f g : IFn T n}
    (hf : ∀ x, valueKCC f x =
      absDefValue hG hST (U \ R.hit U) x - absDefValue hG hST (R.hit U \ U) x)
    (hg : ∀ x, valueKCC g x = absDefValue hG hST U x) : f = g := by
  apply ifn_ext
  intro x
  rw [hf, hg, R.hit_eq_empty hU, Set.sdiff_empty, Set.empty_sdiff]
  simp [absDefValue]

end ClosedTube

end SignedTubeTests

section DefinableWeightFamilies

variable {l k j : ℕ}

theorem GraphOver.comp_coords {G : (Fin k → VF M) → VF M} (hG : GraphOver S G)
    (π : Fin k → Fin j) : GraphOver S (fun x : Fin j → VF M => G (x ∘ π)) := by
  change (qcBase S).Definable LRV (defWeightGraph _)
  let φ : Fin k ⊕ Fin 1 → Fin j ⊕ Fin 1 := Sum.map π id
  have hraw := (SpecialTransformations.Section8.vfRawUniverse_definable (qcBase S) j).preimage_comp
    (Sum.inl : Fin j → Fin j ⊕ Fin 1)
  convert hraw.inter (hG.preimage_comp φ) using 1
  ext z
  constructor
  · rintro ⟨x, hxe, hz⟩
    refine ⟨fun i => ?_, x ∘ π, (funext fun i => congrFun hxe (π i)), hz⟩
    have hi : (x i).val = z (.inl i) := congrFun hxe i
    change iVF (z (.inl i))
    rw [← hi]
    exact (x i).property
  · rintro ⟨hx, y, hy, hz⟩
    let x : Fin j → VF M := fun i => ⟨z (.inl i), hx i⟩
    have hxy : y = x ∘ π := vfValues_injective hy
    refine ⟨x, rfl, ?_⟩
    change z (.inr 0) = (G y).val at hz
    simpa only [hxy] using hz

private theorem qcWeight_fibreDef {D : Set (Fin (l + k) → VF M)}
    (hD : qcDef S D) (a : Fin l → VF M) :
    (Bounded.adjoinPt (qcBase S) a).Definable LRV
      (vfValues '' {y : Fin k → VF M | Fin.append a y ∈ D}) := by
  let C := Bounded.fibreSet (qcWeightCarrier D hD) a
  have h := properInvariant_fibre_definable C.carrier C.definable
    (Fin.elim0 : Fin 0 → RVInfinity M)
  have he : Set.range (rvValues (Fin.elim0 : Fin 0 → RVInfinity M)) = ∅ :=
    Set.range_eq_empty _
  rw [he, Set.union_empty] at h
  exact h

/-- A definable family of finite valuation forms on bounded clopen fibres in the regular
locus, with zero values deleted, is a family of bounded VF objects. -/
def GraphOver.objFam {G : (Fin k → VF M) → VF M} (hG : GraphOver S G)
    {W : Set (Fin l → VF M)} (D : Set (Fin (l + k) → VF M)) (hD : qcDef S D)
    (hnz : ∀ p ∈ D, G (p ∘ Fin.natAdd l) ≠ 0)
    (hc : ∀ a ∈ W, IsClopen {y : Fin k → VF M | Fin.append a y ∈ D})
    (hb : ∀ a ∈ W, qcBdd {y : Fin k → VF M | Fin.append a y ∈ D})
    (hr : ∀ a ∈ W, {y : Fin k → VF M | Fin.append a y ∈ D} ⊆ regularVal G) :
    ObjFam S W k := by
  let hG' := hG.comp_coords (Fin.natAdd l : Fin k → Fin (l + k))
  let O : Bounded.GObj (qcBase S) (l + k) :=
    ⟨0, qcWeightCarrier D hD,
      gammaFormMap (qcWeightCarrier D hD) (fun p => defFiniteValue G (p.1 ∘ Fin.natAdd l))
       (qcWeightGraph_noLabels (hG'.finiteValue_definable Set.Subset.rfl hD hnz))⟩
  refine ⟨O, fun a => ?_⟩
  let T := ext0 S a.val
  let V : Set (Fin k → VF M) := {y | Fin.append a.val y ∈ D}
  have hdV : qcDef T V := (qcWeight_fibreDef hD a.val).mono (adjoinPt_subset_ext0 S a.val)
  obtain ⟨r, hr0, hrT, hrv⟩ := hG.exists_uniform_weight_radius (base_subset_ext0 S a.val)
    hdV (hc a.val a.property) (hb a.val a.property) (hr a.val a.property)
  let δ := finiteValue r hr0
  have hδ : Bounded.GammaNamed (Bounded.adjoinPt (qcBase S) a.val) δ :=
    finiteValue_named r hr0 (ext0_definable S a.val r.val hrT)
  have hmem (x : Fin k → VF M) (t : Fin O.labels → RVInfinity M) :
      (x, t) ∈ (Bounded.fibreSet O.carrier a.val).carrier ↔ x ∈ V := Iff.rfl
  have hf (x : Fin k → VF M) (t : Fin O.labels → RVInfinity M)
      (hx : (x, t) ∈ (Bounded.fibreSet O.carrier a.val).carrier) :
      gammaMapValue (O.fibreForm a.val) ⟨(x, t), hx⟩ = defFiniteValue G x := by
    change defFiniteValue G (Fin.append a.val x ∘ Fin.natAdd l) = _
    rw [show Fin.append a.val x ∘ Fin.natAdd l = x from funext (Fin.append_right a.val x)]
  have hnzV (x : Fin k → VF M) (hx : x ∈ V) : G x ≠ 0 := by
    simpa only [Function.comp_def, Fin.append_right] using hnz _ hx
  refine ⟨⟨(Bounded.fibreSet O.carrier a.val).definable, ?_,
    ⟨1, fun _ _ i => i.elim0⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := hb a.val a.property
    exact ⟨γ, fun q hq => hγ q.1 hq⟩
  · intro t
    refine ⟨fun _ => δ, fun _ => hδ.mono Set.subset_union_left, fun x y hxy => ?_⟩
    exact (hmem x t).trans (Iff.trans
      ⟨fun hx => (hrv x hx y hxy.symm).1, fun hy => (hrv y hy x hxy).1⟩ (hmem y t).symm)
  · intro t
    refine ⟨fun _ => δ, fun _ => hδ.mono Set.subset_union_left, fun x y hx hy hxy => ?_⟩
    rw [hf x t hx, hf y t hy]
    simp only [defFiniteValue, dite_eq_left (hnzV x hx), dite_eq_left (hnzV y hy)]
    exact Subtype.ext (hrv y hy x hxy).2
  · intro x
    change {t : Fin 0 → RVInfinity M | (x, t) ∈ _}.Finite
    exact Set.toFinite _

end DefinableWeightFamilies

section MovingTubeTests

variable {B : Set (Fin n → VF M)}

namespace ClosedTube

variable (R : ClosedTube S B)

private theorem hit_inBox (R : ClosedTube S B) {V : Set (Fin n → VF M)}
    {x : Fin n → VF M} {e : VF M} (hx : x ∈ R.hit V) (hbox : ∀ y ∈ V, InBox e y) :
    InBox (maxPt e 1) x := by
  intro i
  have hsmall : Valued.v (x i - R.r x i) ≤ Valued.v (maxPt e 1) :=
    (R.small x hx.1 i).le.trans ((map_one (Valued.v : Valuation (VF M) (ModelValueGroup M))).symm.le.trans (le_maxPt_right e 1))
  simpa only [sub_add_cancel] using Valuation.map_add_le Valued.v hsmall
    ((hbox (R.r x) hx.2 i).trans (le_maxPt_left _ _))

/-- Raw codes for membership in a moving open polydisc. -/
private def signedRawBall {α : Type} (z x : Fin n → (α → M) → M)
    (c : (α → M) → M) : Set (α → M) :=
  {w | ∀ i, ¬ iLe (iRv (iVFAdd (x i w) (iVFNeg (z i w)))) (iRv (c w))}

private theorem signedRawBall_def {α : Type} (T : Setting M) (z x : Fin n → (α → M) → M)
    (c : (α → M) → M) (hz : ∀ i, (T.C.base : Set M).DefinableFun LRV (z i))
    (hx : ∀ i, (T.C.base : Set M).DefinableFun LRV (x i))
    (hc : (T.C.base : Set M).DefinableFun LRV c) :
    (T.C.base : Set M).Definable LRV (signedRawBall z x c) := by
  have hd := Set.definable_iInter_of_finite (L := LRV) (A := (T.C.base : Set M)) (f := fun i : Fin n =>
    {w | iLe (iRv (iVFAdd (x i w) (iVFNeg (z i w)))) (iRv (c w))}ᶜ)
    (fun i => (rvCode_compare_definable
      (rv_scalarCode_definable (scalarSubCode_definable (hx i) (hz i)))
      (rv_scalarCode_definable hc)).compl)
  simpa only [signedRawBall, Set.iInter_ofPred, Set.compl_ofPred] using hd

private theorem signedRawBall_iff {α : Type} {z x : Fin n → (α → M) → M}
    {c : (α → M) → M} {w : α → M} {a y : X n} {b : VF M}
    (hz : ∀ i, z i w = (a i).val) (hx : ∀ i, x i w = (y i).val) (hc : c w = b.val) :
    w ∈ signedRawBall z x c ↔ y ∈ ballV a b := by
  change (∀ i, ¬ iLe (iRv (iVFAdd (x i w) (iVFNeg (z i w)))) (iRv (c w))) ↔ _
  exact forall_congr' fun i => by
    rw [hz, hx, hc]
    exact (v_lt_iff_not_iLe (y i - a i) b).symm

/-- Raw codes for the retraction landing in a moving open polydisc. -/
private def signedRawHit {α : Type} (z x : Fin n → α) (c : (α → M) → M) :
    Set (α → M) :=
  {w | ∃ y : Fin n → M,
    Sum.elim (w ∘ x) y ∈ vfCorrespondenceGraph R.W (fun p => {R.r p}) ∧
    Sum.elim w y ∈ signedRawBall (fun i v => v (.inl (z i))) (fun i v => v (.inr i))
      (fun v => c (v ∘ Sum.inl))}

private theorem signedRawHit_def {α : Type} [Finite α] (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (z x : Fin n → α)
    (c : (α → M) → M) (hc : (T.C.base : Set M).DefinableFun LRV c) :
    (T.C.base : Set M).Definable LRV (R.signedRawHit z x c) := by
  have hg := (R.graph_def.mono hST).preimage_comp
    (Sum.elim (Sum.inl ∘ x) Sum.inr : Fin n ⊕ Fin n → α ⊕ Fin n)
  have hb := signedRawBall_def T (fun i v => v (.inl (z i))) (fun i v => v (.inr i))
    (fun v => c (v ∘ Sum.inl)) (fun _ => Set.DefinableFun.proj LRV)
    (fun _ => Set.DefinableFun.proj LRV) (hc.comp (fun _ => Set.DefinableFun.proj LRV))
  have hd := (hg.inter hb).exists_of_finite
  convert hd using 1
  ext w
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  have h : Sum.elim w y ∘ Sum.elim (Sum.inl ∘ x) Sum.inr = Sum.elim (w ∘ x) y := by
    funext i
    cases i <;> rfl
  simp only [Set.mem_preimage, h]

private theorem signedRawHit_iff {α : Type} {z x : Fin n → α} {c : (α → M) → M}
    {w : α → M} {a p : X n} {b : VF M}
    (hz : ∀ i, w (z i) = (a i).val) (hx : ∀ i, w (x i) = (p i).val) (hc : c w = b.val) :
    w ∈ R.signedRawHit z x c ↔ p ∈ R.W ∧ R.r p ∈ ballV a b := by
  constructor
  · rintro ⟨y, ⟨q, hq, v, hv, he⟩, hb⟩
    have hqp : q = p := vfValues_injective (funext fun i =>
      (congrFun he (.inl i)).trans (hx i))
    subst q
    have hv' : v = R.r p := hv
    subst v
    have hc' : c (Sum.elim w y ∘ Sum.inl) = b.val := hc
    refine ⟨hq, (signedRawBall_iff (w := Sum.elim w y) hz (fun i => ?_) hc').mp hb⟩
    exact (congrFun he (.inr i)).symm
  · rintro ⟨hp, hb⟩
    have hc' : c (Sum.elim w (vfValues (R.r p)) ∘ Sum.inl) = b.val := hc
    refine ⟨vfValues (R.r p), ⟨p, hp, R.r p, rfl, ?_⟩,
      (signedRawBall_iff (w := Sum.elim w (vfValues (R.r p))) hz (fun _ => rfl) hc').mpr hb⟩
    funext i
    cases i with
    | inl i => exact (hx i).symm
    | inr i => rfl

/-- The incidence of a point in the ball about the first block of coordinates. -/
private def signedJointA (c : VF M) : Set (X (n + n)) :=
  {p | p ∘ Fin.natAdd n ∈ ballV (p ∘ Fin.castAdd n) c}

/-- The incidence of the retraction in the ball about the first block of coordinates. -/
private def signedJointH (c : VF M) : Set (X (n + n)) :=
  {p | p ∘ Fin.natAdd n ∈ R.W ∧ R.r (p ∘ Fin.natAdd n) ∈ ballV (p ∘ Fin.castAdd n) c}

private theorem signedJointA_def (T : Setting M) (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' (signedJointA c : Set (X (n + n)))) := by
  have hd := (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) (n + n)).inter
    (signedRawBall_def T (fun i w => w (Fin.castAdd n i)) (fun i w => w (Fin.natAdd n i))
      (fun _ => c.val) (fun _ => Set.DefinableFun.proj LRV) (fun _ => Set.DefinableFun.proj LRV)
      (LRV.definableFun_const _ hc))
  convert hd using 1
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun i => (p i).property, (signedRawBall_iff (fun _ => rfl) (fun _ => rfl) rfl).mpr hp⟩
  · rintro ⟨hw, hball⟩
    exact ⟨fun i => ⟨w i, hw i⟩, (signedRawBall_iff (fun _ => rfl) (fun _ => rfl) rfl).mp hball, rfl⟩

private theorem signedJointH_def (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' R.signedJointH c) := by
  have hd := (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) (n + n)).inter
    (R.signedRawHit_def T hST (Fin.castAdd n) (Fin.natAdd n) (fun _ => c.val) (LRV.definableFun_const _ hc))
  convert hd using 1
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun i => (p i).property,
      (R.signedRawHit_iff (z := Fin.castAdd n) (x := Fin.natAdd n) (w := vfValues p)
        (c := fun _ => c.val) (fun _ => rfl) (fun _ => rfl) rfl).mpr hp⟩
  · rintro ⟨hw, hball⟩
    refine ⟨fun i => ⟨w i, hw i⟩, ?_, rfl⟩
    exact (R.signedRawHit_iff (z := Fin.castAdd n) (x := Fin.natAdd n) (w := w)
        (c := fun _ => c.val) (fun _ => rfl) (fun _ => rfl) rfl).mp hball

private def signedJointPos (V : Set (X n)) (c : VF M) : Set (X (n + n)) :=
  (fun p => p ∘ Fin.castAdd n) ⁻¹' V ∩ (signedJointA c \ R.signedJointH c)

private def signedJointNeg (V : Set (X n)) (c : VF M) : Set (X (n + n)) :=
  (fun p => p ∘ Fin.castAdd n) ⁻¹' V ∩ (R.signedJointH c \ signedJointA c)

omit [M ⊨ Axioms.ACVF] in
private theorem signedAppend_left (z x : X n) :
    Fin.append z x ∘ Fin.castAdd n = z := funext (Fin.append_left z x)

omit [M ⊨ Axioms.ACVF] in
private theorem signedAppend_right (z x : X n) :
    Fin.append z x ∘ Fin.natAdd n = x := funext (Fin.append_right z x)

private theorem signedJointPos_append (V : Set (X n)) (c : VF M) (z x : X n) :
    Fin.append z x ∈ R.signedJointPos V c ↔
      z ∈ V ∧ x ∈ ballV z c ∧ ¬ (x ∈ R.W ∧ R.r x ∈ ballV z c) := by
  simp only [signedJointPos, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, signedJointA, signedJointH,
    signedAppend_left, signedAppend_right, Set.mem_ofPred_eq]

private theorem signedJointNeg_append (V : Set (X n)) (c : VF M) (z x : X n) :
    Fin.append z x ∈ R.signedJointNeg V c ↔
      z ∈ V ∧ (x ∈ R.W ∧ R.r x ∈ ballV z c) ∧ x ∉ ballV z c := by
  simp only [signedJointNeg, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, signedJointA, signedJointH,
    signedAppend_left, signedAppend_right, Set.mem_ofPred_eq]

private theorem signedJointCut_def (T : Setting M) {V : Set (X n)} {A : Set (X (n + n))}
    (hV : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A)) :
    (T.C.base : Set M).Definable LRV (vfValues '' ((fun p => p ∘ Fin.castAdd n) ⁻¹' V ∩ A)) := by
  convert (hV.preimage_comp (Fin.castAdd n)).inter hA using 1
  ext w
  constructor
  · rintro ⟨p, ⟨hp, hA'⟩, rfl⟩
    exact ⟨⟨p ∘ Fin.castAdd n, hp, rfl⟩, ⟨p, hA', rfl⟩⟩
  · rintro ⟨⟨z, hV', he⟩, ⟨p, hA', rfl⟩⟩
    have hp : z = p ∘ Fin.castAdd n := vfValues_injective he
    exact ⟨p, ⟨show p ∘ Fin.castAdd n ∈ V from hp ▸ hV', hA'⟩, rfl⟩

private theorem signedJointPos_def (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (V : Set (X n)) (hV : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' R.signedJointPos V c) :=
  signedJointCut_def T hV
    (vf_sdiff_definable _ _ (signedJointA_def T c hc) (R.signedJointH_def T hST c hc))

private theorem signedJointNeg_def (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (V : Set (X n)) (hV : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' R.signedJointNeg V c) :=
  signedJointCut_def T hV
    (vf_sdiff_definable _ _ (R.signedJointH_def T hST c hc) (signedJointA_def T c hc))

private theorem signedContinuous_left :
    Continuous (fun p : X (n + n) => p ∘ Fin.castAdd n) :=
  continuous_pi fun i => continuous_apply (Fin.castAdd n i)

private theorem signedContinuous_right :
    Continuous (fun p : X (n + n) => p ∘ Fin.natAdd n) :=
  continuous_pi fun i => continuous_apply (Fin.natAdd n i)

private theorem signedBallZero_clopen (c : VF M) (hc : c ≠ 0) :
    IsClopen (ballV (0 : X n) c) :=
  ⟨isClosed_ballV _ c hc, by
    rw [ballV_eq _ hc]
    exact vfBall_isOpen modelValued_compatible _ _⟩

private theorem signedJointA_clopen (c : VF M) (hc : c ≠ 0) :
    IsClopen (signedJointA c : Set (X (n + n))) := by
  have hd : Continuous (fun p : X (n + n) => p ∘ Fin.natAdd n - p ∘ Fin.castAdd n) :=
    signedContinuous_right.sub signedContinuous_left
  convert (signedBallZero_clopen (n := n) c hc).preimage hd using 1
  ext p
  change (∀ i, Valued.v ((p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i) < Valued.v c) ↔
    (∀ i, Valued.v (((p ∘ Fin.natAdd n) - (p ∘ Fin.castAdd n)) i - 0) < Valued.v c)
  have hi (i : Fin n) : (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i - (0 : VF M) =
      (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i := sub_zero _
  simp only [Pi.sub_apply, hi]

private theorem signedJointH_clopen (c : VF M) (hc : c ≠ 0) : IsClopen (R.signedJointH c) := by
  let D : Set (X (n + n)) := (fun p => p ∘ Fin.natAdd n) ⁻¹' R.W
  have hD : IsClopen D := R.clopen.preimage signedContinuous_right
  have hr : ContinuousOn (fun p : X (n + n) => R.r (p ∘ Fin.natAdd n)) D :=
    R.cont.comp signedContinuous_right.continuousOn (fun _ hp => hp)
  have hd : ContinuousOn (fun p : X (n + n) => R.r (p ∘ Fin.natAdd n) - p ∘ Fin.castAdd n) D :=
    hr.sub signedContinuous_left.continuousOn
  convert hd.preimage_isClopen_of_isClopen hD (signedBallZero_clopen c hc) using 1
  ext p
  change (_ ∧ ∀ i, Valued.v (R.r (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i) < Valued.v c) ↔
    (_ ∧ ∀ i, Valued.v ((R.r (p ∘ Fin.natAdd n) - p ∘ Fin.castAdd n) i - 0) < Valued.v c)
  have hi (i : Fin n) : R.r (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i - (0 : VF M) =
      R.r (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i := sub_zero _
  simp only [Pi.sub_apply, hi]
  rfl

private theorem signedJointPos_clopen (V : Set (X n)) (hV : IsClopen V) (c : VF M) (hc : c ≠ 0) :
    IsClopen (R.signedJointPos V c) :=
  (hV.preimage signedContinuous_left).inter ((signedJointA_clopen c hc).diff (R.signedJointH_clopen c hc))

private theorem signedJointNeg_clopen (V : Set (X n)) (hV : IsClopen V) (c : VF M) (hc : c ≠ 0) :
    IsClopen (R.signedJointNeg V c) :=
  (hV.preimage signedContinuous_left).inter ((R.signedJointH_clopen c hc).diff (signedJointA_clopen c hc))

private theorem signedJoint_bounded (V : Set (X n))
    (hV : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (c : VF M) (hc : c ≠ 0) :
    ∃ γ : Gamma M, ∀ p ∈ R.signedJointPos V c ∪ R.signedJointNeg V c,
      ∀ i, γ.val ≤ vfValue (p i) := by
  obtain ⟨γ, hγ⟩ := hV
  let e := gPt γ
  let B := maxPt c e
  let E := maxPt B 1
  have he : e ≠ 0 := gPt_ne γ
  have hcB : Valued.v c ≤ Valued.v B := le_maxPt_left _ _
  have hBE : Valued.v B ≤ Valued.v E := le_maxPt_left _ _
  have hE : E ≠ 0 := (Valuation.pos_iff _).mp ((v_pos hc).trans_le (hcB.trans hBE))
  refine ⟨finiteValue E hE, fun p hp i => ?_⟩
  have hz : p ∘ Fin.castAdd n ∈ V := hp.elim (·.1) (·.1)
  have hzB : InBox B (p ∘ Fin.castAdd n) := fun j => by
    apply le_trans _ (le_maxPt_right c e)
    refine (vle_iff e (p (Fin.castAdd n j))).mp ?_
    change (finiteValue e he).val ≤ vfValue (p (Fin.castAdd n j))
    rw [finiteValue_gPt]
    exact hγ _ hz j
  have hxE : InBox E (p ∘ Fin.natAdd n) := by
    rcases hp with hp | hp
    · exact fun j => (inBox_of_ballV hzB hcB hp.2.1 j).trans hBE
    · exact R.hit_inBox (V := ballV (p ∘ Fin.castAdd n) c) hp.2.1
        (fun _ hy => inBox_of_ballV hzB hcB hy)
  rw [finiteValue_val, vle_iff]
  exact Fin.addCases (motive := fun j => Valued.v (p j) ≤ Valued.v E)
    (fun j => (hzB j).trans hBE) hxE i

/-- The valuation of a pullback along coordinate projection is regular at points whose
projection lies in the regular locus. -/
private theorem regularVal_comp_coords {k j : ℕ} {G : (Fin k → VF M) → VF M}
    (π : Fin k → Fin j) (x : Fin j → VF M) (hx : x ∘ π ∈ regularVal G) :
    x ∈ regularVal (fun y : Fin j → VF M => G (y ∘ π)) := by
  obtain ⟨γ, hγ⟩ := hx
  exact ⟨γ, fun y hy => hγ (y ∘ π) (fun i => hy (π i))⟩

variable {G : (Fin n → VF M) → VF M}

/-- The moving-ball incidence, corrected by the retraction, has an integrable representative
in the centre and point variables. The weight is evaluated at the point variable. -/
theorem exists_signedMovingIFn (hG : GraphOver S G) (R : ClosedTube S (regularVal G)ᶜ)
    (hST : qcBase S ⊆ qcBase T) (V : Set (Fin n → VF M))
    (hd : qcDef T V) (hV : IsClopen V) (hb : qcBdd V)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ qcBase T) :
    ∃ f : IFn T (n + n), ∀ z x : Fin n → VF M,
      valueKCC f (Fin.append z x) =
        absDefValue (hG.comp_coords (Fin.natAdd n : Fin n → Fin (n + n))) hST Set.univ
          (Fin.append z x) *
        ((if z ∈ V ∧ x ∈ ballV z c then 1 else 0) -
          (if z ∈ V ∧ x ∈ R.W ∧ R.r x ∈ ballV z c then 1 else 0)) := by
  let G' (p : Fin (n + n) → VF M) := G (p ∘ Fin.natAdd n)
  let hG' : GraphOver S G' := hG.comp_coords (Fin.natAdd n)
  have hpos : R.signedJointPos V c ⊆ regularVal G' := by
    intro p hp
    apply regularVal_comp_coords
    by_contra h
    obtain ⟨hw, hr⟩ := R.fixes _ h
    exact hp.2.2 ⟨hw, hr.symm ▸ hp.2.1⟩
  have hneg : R.signedJointNeg V c ⊆ regularVal G' := by
    intro p hp
    apply regularVal_comp_coords
    by_contra h
    obtain ⟨_, hr⟩ := R.fixes _ h
    apply hp.2.2
    change p ∘ Fin.natAdd n ∈ ballV (p ∘ Fin.castAdd n) c
    rw [← hr]
    exact hp.2.1.2
  obtain ⟨F, hF⟩ := hG'.exists_absDefIFn hST (R.signedJointPos V c)
    (R.signedJointPos_def T hST V hd c hcT) (R.signedJointPos_clopen V hV c hc)
    ((R.signedJoint_bounded V hb c hc).imp fun _ hγ x hx => hγ x (Or.inl hx)) hpos
  obtain ⟨H, hH⟩ := hG'.exists_absDefIFn hST (R.signedJointNeg V c)
    (R.signedJointNeg_def T hST V hd c hcT) (R.signedJointNeg_clopen V hV c hc)
    ((R.signedJoint_bounded V hb c hc).imp fun _ hγ x hx => hγ x (Or.inr hx)) hneg
  refine ⟨F - H, fun z x => ?_⟩
  rw [valueKCC_sub', hF, hH]
  unfold absDefValue
  rw [R.signedJointPos_append, R.signedJointNeg_append]
  by_cases hz : z ∈ V <;> by_cases hx : x ∈ ballV z c <;>
    by_cases hr : x ∈ R.W ∧ R.r x ∈ ballV z c <;>
    simp [G', hz, hx, hr]

end ClosedTube

end MovingTubeTests

private def namedDefWeight (T : Setting M) (a : VF M) (ha : a.val ∈ (T.C.base : Set M)) :
    KCC T :=
  if h : a ≠ 0 then toKCC T (T.jac a h ha) else 0

private theorem namedDefWeight_congr {T : Setting M} {a b : VF M}
    (ha : a.val ∈ (T.C.base : Set M)) (hb : b.val ∈ (T.C.base : Set M)) (h : a = b) :
    namedDefWeight T a ha = namedDefWeight T b hb := by
  subst b
  rfl

private theorem namedDefWeight_bc {T U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (a : VF M) (ha : a.val ∈ (T.C.base : Set M)) :
    kccBc hTU (namedDefWeight T a ha) = namedDefWeight U a (hTU ha) := by
  by_cases h : a ≠ 0
  · rw [namedDefWeight, namedDefWeight, dite_eq_left h, dite_eq_left h, kccBc_toKCC, jac_bc]
  · rw [namedDefWeight, namedDefWeight, dite_eq_right h, dite_eq_right h, map_zero]

private theorem bc_absDefValue {n : ℕ} {S T U : Setting M}
    {G : (Fin n → VF M) → VF M} (hG : GraphOver S G)
    (hST : qcBase S ⊆ qcBase T) (hTU : qcBase T ⊆ qcBase U)
    (V : Set (Fin n → VF M)) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ qcBase U) :
    kccBc (reduce_extendVF_le T U x hTU hx) (absDefValue hG hST V x) =
      if x ∈ V then namedDefWeight U (G x) (hG.mem_base (hST.trans hTU) x hx) else 0 := by
  by_cases hV : x ∈ V
  · by_cases h : G x ≠ 0
    · rw [absDefValue, ite_eq_left hV, ite_eq_left hV, namedDefWeight,
        dite_eq_left h, dite_eq_left h, kccBc_toKCC, jac_bc]
    · rw [absDefValue, ite_eq_left hV, ite_eq_left hV, namedDefWeight,
        dite_eq_right h, dite_eq_right h, map_zero]
  · rw [absDefValue, ite_eq_right hV, ite_eq_right hV, map_zero]

private theorem ifnBc_inner_renorm {n m : ℕ} {T U : Setting M}
    (hTU : (T.C.base : Set M) ⊆ U.C.base) (H : IFn T (n + m)) :
    ifnBc hTU (innerIFn T n m H) = innerIFn U n m (ifnBc hTU H) := by
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ H
  obtain ⟨F', hF'⟩ := Submodule.Quotient.mk_surjective _
    (ifnBc hTU (Submodule.Quotient.mk F : IFn T (n + m)))
  refine ifn_ext_valAt fun x => ?_
  let V := ext0 U x
  have hUV := base_subset_ext0 U x
  have hx := coord_mem_ext0 (S := U) x
  rw [ifnBc_ifnBc, valAt_innerIFn (hTU.trans hUV) F x hx, ← hF', valAt_innerIFn hUV F' x hx]
  apply congrArg (integralIFn V m)
  refine ifn_ext_valAt fun y => ?_
  have hy := coord_mem_ext0 (S := V) y
  rw [ifnBc_ifnBc, ifnBc_ifnBc, valAt_fibreIFn F x _ y hy, valAt_fibreIFn F' x _ y hy,
    hF', ifnBc_ifnBc]

private theorem valAt_renorm_indicator {n : ℕ} {T U : Setting M}
    (hTU : (T.C.base : Set M) ⊆ U.C.base) {V : Set (Fin n → VF M)}
    {f : IFn T n} (hf : ∀ x, valueKCC f x = if x ∈ V then 1 else 0)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hTU f) x hx = if x ∈ V then 1 else 0 := by
  rw [valAt, valueKCC_ifnBc, hf]
  split_ifs <;> simp only [map_zero, map_one]

private theorem valueKCC_ball_indicator {n : ℕ} {T : Setting M} (a : Fin n → VF M)
    (d : VF M) (hd : d ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hdT : d.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) :
    valueKCC (indBall T a d hd ha hdT) x = if x ∈ ballV a d then 1 else 0 := by
  by_cases hx : x ∈ ballV a d
  · rw [ite_eq_left hx, valueKCC_indBall_mem _ _ _ _ _ _ hx]
  · rw [ite_eq_right hx, valueKCC_indBall_not_mem _ _ _ _ _ _ hx]

private theorem mem_of_indicator_const {n : ℕ} {T : Setting M} {V : Set (Fin n → VF M)}
    {f : IFn T n} (hf : ∀ x, valueKCC f x = if x ∈ V then 1 else 0)
    {c : VF M} (hc : ConstAt c f) {x y : Fin n → VF M}
    (hx : x ∈ V) (hxy : y ∈ ballV x c) : y ∈ V := by
  by_contra hy
  let U := ext0 T (Fin.append x y)
  have hTU := base_subset_ext0 T (Fin.append x y)
  have hxU : ∀ i, (x i).val ∈ (U.C.base : Set M) := append_mem_left (coord_mem_ext0 (S := T) (Fin.append x y))
  have hyU : ∀ i, (y i).val ∈ (U.C.base : Set M) := append_mem_right (coord_mem_ext0 (S := T) (Fin.append x y))
  have heq := hc U hTU y x hyU hxU hxy
  rw [valAt_renorm_indicator hTU hf, valAt_renorm_indicator hTU hf, ite_eq_left hx,
    ite_eq_right hy] at heq
  let := kcc_nontrivial U
  exact zero_ne_one heq

private theorem valAt_renorm_sub {n : ℕ} {T : Setting M} (f g : IFn T n)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    valAt (f - g) x hx = valAt f x hx - valAt g x hx := by
  dsimp only [valAt]
  rw [valueKCC_sub']
  exact (kccBc (ext0_le_self x hx)).map_sub (valueKCC f x) (valueKCC g x)

section FibrePairing

variable {n : ℕ} {T : Setting M}

private def conditionalBall (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (P : Prop) (ha : P → ∀ i, (a i).val ∈ (T.C.base : Set M)) : IFn T n :=
  if h : P then indBall T a c hc (ha h) hcT else 0

private theorem valAt_conditionalBall {U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (P : Prop) (ha : P → ∀ i, (a i).val ∈ (T.C.base : Set M))
    (z : Fin n → VF M) (hz : ∀ i, (z i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hTU (conditionalBall c hc hcT a P ha)) z hz =
      if P ∧ z ∈ ballV a c then 1 else 0 := by
  unfold conditionalBall
  split_ifs with hP hzB
  · exact valAt_renorm_indicator hTU (valueKCC_ball_indicator a c hc (ha hP) hcT) z hz |>.trans
      (ite_eq_left hzB.2)
  · exact valAt_renorm_indicator hTU (valueKCC_ball_indicator a c hc (ha hP) hcT) z hz |>.trans
      (ite_eq_right (fun hz => hzB ⟨hP, hz⟩))
  · exact False.elim (hP (by assumption : P ∧ z ∈ ballV a c).1)
  · exact valAt_zero_bc _ _ _

private theorem integral_conditionalBall (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (P : Prop) (ha : P → ∀ i, (a i).val ∈ (T.C.base : Set M)) :
    integralIFn T n (conditionalBall c hc hcT a P ha) =
      toKCC T (oPow' T n c hc hcT) * (if P then 1 else 0) := by
  unfold conditionalBall
  split_ifs with hP
  · rw [integral_indBall', mul_one]
  · rw [map_zero, mul_zero]

/-- Integrate a signed incidence in the centre variable after exchanging the two blocks.
At a fixed point of the second block, each ball indicator has a scalar coefficient. -/
private theorem integral_signed_incidence (F : IFn T (n + n)) (f : IFn T n)
    (G : (Fin n → VF M) → VF M) (hG : GraphOver T G)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (V H : Set (Fin n → VF M)) (r : (Fin n → VF M) → (Fin n → VF M))
    (hr : ∀ (U : Setting M), (T.C.base : Set M) ⊆ U.C.base →
      ∀ x ∈ H, (∀ i, (x i).val ∈ (U.C.base : Set M)) →
        ∀ i, (r x i).val ∈ (U.C.base : Set M))
    (hF : ∀ (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
      (z x : Fin n → VF M) (hz : ∀ i, (z i).val ∈ (U.C.base : Set M))
      (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
      valAt (ifnBc hTU F) (Fin.append z x) (append_mem_base hz hx) =
        namedDefWeight U (G x)
          (hG.mem_base hTU x hx) *
        ((if x ∈ V ∧ z ∈ ballV x c then 1 else 0) -
          (if x ∈ H ∧ z ∈ ballV (r x) c then 1 else 0)))
    (hf : ∀ (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
      valAt (ifnBc hTU f) x hx =
        namedDefWeight U (G x)
          (hG.mem_base hTU x hx) *
        ((if x ∈ V then 1 else 0) - (if x ∈ H then 1 else 0))) :
    toKCC T (cPow T n c hc hcT) * integralIFn T (n + n) F = integralIFn T n f := by
  have heq : innerIFn T n n (permIFn T (n + n) (swapPerm n) F) =
      toKCC T (oPow' T n c hc hcT) • f := by
    obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (permIFn T (n + n) (swapPerm n) F)
    refine ifn_ext_valAt fun x => ?_
    let U := ext0 T x
    have hTU := base_subset_ext0 T x
    have hx := coord_mem_ext0 (S := T) x
    let w := namedDefWeight U (G x)
      (hG.mem_base hTU x hx)
    let p := conditionalBall c hc (hTU hcT) x (x ∈ V) (fun _ => hx)
    let q := conditionalBall c hc (hTU hcT) (r x) (x ∈ H) (fun h => hr U hTU x h hx)
    have hfibre : ifnBc (reduce_extendVF_le T U x hTU hx) (fibreIFn P x) = w • (p - q) := by
      refine ifn_ext_valAt fun z => ?_
      have hUZ := base_subset_ext0 U z
      have hz := coord_mem_ext0 (S := U) z
      have hxZ := fun i => hUZ (hx i)
      rw [ifnBc_ifnBc, valAt_fibreIFn P x _ z hz, hP, valAt_permIFn]
      rw [valAt_congr_pt _ (append_comp_swap x z) _ (append_mem_base hz hxZ),
        hF (ext0 U z) (hTU.trans hUZ) z x hz hxZ]
      rw [ifnBc_kccSmul, valAt_kccSmul, ifnBc_sub', valAt_renorm_sub]
      dsimp only [w, p, q]
      rw [namedDefWeight_bc, valAt_conditionalBall, valAt_conditionalBall]
    rw [← hP, valAt_innerIFn hTU P x hx, hfibre, integralIFn_smul, map_sub]
    rw [ifnBc_kccSmul, valAt_kccSmul, kccBc_oPow', hf]
    dsimp only [p, q, w]
    rw [integral_conditionalBall, integral_conditionalBall]
    ring
  rw [← integralIFn_perm (swapPerm n) F, ← integralIFn_inner, heq, integralIFn_smul,
    ← mul_assoc, ← map_mul, mul_comm (cPow T n c hc hcT), oPow'_mul_cPow, map_one, one_mul]

end FibrePairing

private theorem ballV_symm_renorm {n : ℕ} {z x : Fin n → VF M} {c : VF M} :
    x ∈ ballV z c ↔ z ∈ ballV x c := by
  constructor <;> intro h i <;> rw [Valuation.map_sub_swap] <;> exact h i

private theorem ballV_saturated_renorm {n : ℕ} {c d : VF M} (a : Fin n → VF M)
    (hcd : Valued.v c ≤ Valued.v d) :
    ∀ {x y}, x ∈ ballV a d → y ∈ ballV x c → y ∈ ballV a d :=
  fun hx hy i => v_sub_lt_trans ((hy i).trans_le hcd) (hx i)

private theorem ballV_clopen_renorm {n : ℕ} (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0) :
    IsClopen (ballV a c) := by
  refine ⟨isClosed_ballV a c hc, ?_⟩
  rw [ballV_eq a hc]
  exact vfBall_isOpen modelValued_compatible a _

private theorem ballV_bounded_renorm {n : ℕ} (a : Fin n → VF M) (c E : VF M) (hE : E ≠ 0)
    (ha : InBox E a) (hcE : Valued.v c ≤ Valued.v E) :
    ∃ γ : Gamma M, ∀ x ∈ ballV a c, ∀ i, γ.val ≤ vfValue (x i) :=
  ⟨finiteValue E hE, fun _ hx i => gamma_le_vfValue_of_v_le hE (inBox_of_ballV ha hcE hx i)⟩

private theorem box_bounded_renorm {n : ℕ} (E : VF M) (hE : E ≠ 0) :
    ∃ γ : Gamma M, ∀ x ∈ {x : Fin n → VF M | InBox E x}, ∀ i, γ.val ≤ vfValue (x i) :=
  ⟨finiteValue E hE, fun _ hx i => gamma_le_vfValue_of_v_le hE (hx i)⟩

private theorem saturated_incidence {n : ℕ} {U : Set (Fin n → VF M)} {c E : VF M}
    (hbox : ∀ z ∈ U, InBox E z)
    (hsat : ∀ {x y}, x ∈ U → y ∈ ballV x c → y ∈ U)
    {x z : Fin n → VF M} :
    (z ∈ U ∧ InBox E z ∧ x ∈ ballV z c) ↔ (x ∈ U ∧ z ∈ ballV x c) := by
  constructor
  · rintro ⟨hz, -, hzx⟩
    exact ⟨hsat hz hzx, ballV_symm_renorm.mp hzx⟩
  · rintro ⟨hx, hxz⟩
    have hz := hsat hx hxz
    exact ⟨hz, hbox z hz, ballV_symm_renorm.mpr hxz⟩


section SignedTubeRepresentatives

variable {G : (Fin n → VF M) → VF M}

namespace GraphOver

theorem mono (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T) : GraphOver T G :=
  (show (qcBase S).Definable LRV (defWeightGraph G) from hG).mono hST

end GraphOver

namespace ClosedTube

variable (R : ClosedTube S (regularVal G)ᶜ)

/-- The integrable weighted difference of a test indicator and its retraction preimage. -/
def signedTestIFn (hG : GraphOver S G)
    (T : Setting M) (hST : qcBase S ⊆ qcBase T) (V : Set (Fin n → VF M))
    (hd : qcDef T V) (hc : IsClopen V) (hb : qcBdd V) : IFn T n :=
  Classical.choose (R.exists_signedTestIFn hG hST V hd hc hb)

theorem valueKCC_signedTestIFn (hG : GraphOver S G)
    (T : Setting M) (hST : qcBase S ⊆ qcBase T) (V : Set (Fin n → VF M))
    (hd : qcDef T V) (hc : IsClopen V) (hb : qcBdd V) (x : Fin n → VF M) :
    valueKCC (R.signedTestIFn hG T hST V hd hc hb) x =
      absDefValue hG hST (V \ R.hit V) x - absDefValue hG hST (R.hit V \ V) x :=
  Classical.choose_spec (R.exists_signedTestIFn hG hST V hd hc hb) x

private def signedMovingIFn (hG : GraphOver S G)
    (T : Setting M) (hST : qcBase S ⊆ qcBase T) (V : Set (Fin n → VF M))
    (hd : qcDef T V) (hV : IsClopen V) (hb : qcBdd V)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ qcBase T) : IFn T (n + n) :=
  Classical.choose (R.exists_signedMovingIFn hG hST V hd hV hb c hc hcT)

private theorem valAt_signedMovingIFn (hG : GraphOver S G)
    (T : Setting M) (hST : qcBase S ⊆ qcBase T) (V : Set (Fin n → VF M))
    (hd : qcDef T V) (hV : IsClopen V) (hb : qcBdd V)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ qcBase T)
    {U : Setting M} (hTU : qcBase T ⊆ qcBase U)
    (z x : Fin n → VF M) (hz : ∀ i, (z i).val ∈ qcBase U)
    (hx : ∀ i, (x i).val ∈ qcBase U) :
    valAt (ifnBc hTU (R.signedMovingIFn hG T hST V hd hV hb c hc hcT))
      (Fin.append z x) (append_mem_base hz hx) =
      namedDefWeight U (G x) (hG.mem_base (hST.trans hTU) x hx) *
      ((if z ∈ V ∧ x ∈ ballV z c then 1 else 0) -
        (if z ∈ V ∧ x ∈ R.W ∧ R.r x ∈ ballV z c then 1 else 0)) := by
  rw [valAt, valueKCC_ifnBc, kccBc_comp]
  unfold signedMovingIFn
  rw [Classical.choose_spec (R.exists_signedMovingIFn hG hST V hd hV hb c hc hcT) z x, map_mul,
    bc_absDefValue _ hST hTU _ _ (append_mem_base hz hx), ite_eq_left (Set.mem_univ _),
    (kccBc _).map_sub]
  have he : (fun p : Fin (n + n) → VF M => G (p ∘ Fin.natAdd n)) (Fin.append z x) = G x :=
    congrArg G (funext fun i => Fin.append_right _ _ i)
  rw [namedDefWeight_congr _ (hG.mem_base (hST.trans hTU) x hx) he]
  split_ifs <;> simp only [map_zero, map_one]

private theorem signedMovingIFn_bc (hG : GraphOver S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (V : Set (X n))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hV : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    {U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base) :
    ifnBc hTU (R.signedMovingIFn hG T hST V hd hV hb c hc hcT) =
      R.signedMovingIFn hG U (hST.trans hTU) V (hd.mono hTU) hV hb c hc (hTU hcT) := by
  refine ifn_ext_valAt fun p => ?_
  obtain ⟨z, x, rfl⟩ : ∃ z x : X n, Fin.append z x = p :=
    ⟨p ∘ Fin.castAdd n, p ∘ Fin.natAdd n, Fin.append_castAdd_natAdd⟩
  let K := ext0 U (Fin.append z x)
  have hk : (U.C.base : Set M) ⊆ K.C.base := base_subset_ext0 U (Fin.append z x)
  have hmem := coord_mem_ext0 (S := U) (Fin.append z x)
  have hz : ∀ i, (z i).val ∈ (K.C.base : Set M) := append_mem_left hmem
  have hx : ∀ i, (x i).val ∈ (K.C.base : Set M) := append_mem_right hmem
  rw [ifnBc_ifnBc]
  exact (R.valAt_signedMovingIFn hG T hST V hd hV hb c hc hcT (hTU.trans hk) z x hz hx).trans
    (R.valAt_signedMovingIFn hG U (hST.trans hTU) V (hd.mono hTU) hV hb c hc (hTU hcT)
      hk z x hz hx).symm

end ClosedTube

end SignedTubeRepresentatives

section RenormalizedPieces

variable {n : ℕ} {S T : Setting M} {G : (Fin n → VF M) → VF M}

namespace ClosedTube

private def signedDensity (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c E : VF M) (hc : c ≠ 0) (hE : E ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M)) : IFn T n :=
  toKCC T (cPow T n c hc hcT) • innerIFn T n n
    (R.signedMovingIFn hG T hST {z | InBox E z} (closedTubeBox_definable T E hET) (closedTubeBox_clopen E hE)
      (box_bounded_renorm E hE) c hc hcT)

private theorem signedDensity_bc (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G)
    {U : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (c E : VF M) (hc : c ≠ 0) (hE : E ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M)) :
    ifnBc hTU (R.signedDensity hG T hST c E hc hE hcT hET) =
      R.signedDensity hG U (hST.trans hTU) c E hc hE (hTU hcT) (hTU hET) := by
  rw [signedDensity, ifnBc_kccSmul, kccBc_cPow, ifnBc_inner_renorm, signedMovingIFn_bc]
  rfl

/-- Pair a density with an indicator constant on its radius-`c` balls. -/
private theorem pairing (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c E : VF M) (hc : c ≠ 0) (hE : E ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M))
    (V : Set (Fin n → VF M)) (hd : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (hcl : IsClopen V) (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (hbox : ∀ z ∈ V, InBox E z)
    (hsat : ∀ {x y}, x ∈ V → y ∈ ballV x c → y ∈ V)
    (f : IFn T n) (hf : ∀ x, valueKCC f x = if x ∈ V then 1 else 0) :
    integralIFn T n (mulIFn T n f (R.signedDensity hG T hST c E hc hE hcT hET)) =
      integralIFn T n (R.signedTestIFn hG T hST V hd hcl hb) := by
  let J := R.signedMovingIFn hG T hST {z | InBox E z} (closedTubeBox_definable T E hET)
    (closedTubeBox_clopen E hE) (box_bounded_renorm E hE) c hc hcT
  obtain ⟨d⟩ := exists_sdata J
  let B : IFn T n := cBox T d.e₁ d.he₁0 d.he₁
  have hB (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
      (z x : Fin n → VF M) (hz : ∀ i, (z i).val ∈ (U.C.base : Set M))
      (hx : ∀ i, (x i).val ∈ (U.C.base : Set M))
      (hn : valAt (ifnBc hTU J) (Fin.append z x) (append_mem_base hz hx) ≠ 0) :
      valAt (ifnBc hTU B) x hx = 1 := by
    have hbox' : InBox d.e₁ x := by
      by_contra hnot
      apply hn
      apply valAt_ifnBc_of_zero hTU (Dist.suppIn_box d.supp _ ?_)
      exact fun h => hnot (fun i => by simpa only [Fin.append_right] using h (Fin.natAdd n i))
    exact (by
      dsimp only [B]
      rw [ifnBc_cBox]
      exact valAt_cBox_mem _ _ _ _ _ hbox')
  let F := mulIFn T (n + n) (tensorIFn T n n f B) J
  have hpull : innerIFn T n n F = mulIFn T n f (innerIFn T n n J) :=
    innerIFn_mul_tensor f B J hB
  change integralIFn T n (mulIFn T n f (toKCC T (cPow T n c hc hcT) • innerIFn T n n J)) = _
  rw [mulIFn_comm f, mulIFn_kccSmul_left, integralIFn_smul, mulIFn_comm _ f, ← hpull, integralIFn_inner]
  apply integral_signed_incidence F (R.signedTestIFn hG T hST V hd hcl hb) G (hG.mono hST)
    c hc hcT V (R.hit V) R.r
  · intro U hTU x hxV hx
    exact R.r_mem_base (hST.trans hTU) x hx hxV.1
  · intro U hTU z x hz hx
    dsimp only [F]
    rw [ifnBc_mulIFn, valAt_mulIFn, ifnBc_tensorIFn, valAt_tensorIFn _ _ z x hz hx,
      valAt_renorm_indicator hTU hf z hz]
    have hstrip : ((if z ∈ V then 1 else 0) : KCC U) * valAt (ifnBc hTU B) x hx *
        valAt (ifnBc hTU J) (Fin.append z x) (append_mem_base hz hx) =
        (if z ∈ V then 1 else 0) * valAt (ifnBc hTU J) (Fin.append z x) (append_mem_base hz hx) := by
      by_cases hJ : valAt (ifnBc hTU J) (Fin.append z x) (append_mem_base hz hx) = 0
      · simp only [hJ, mul_zero]
      · rw [hB U hTU z x hz hx hJ, mul_one]
    rw [hstrip]
    dsimp only [J]
    rw [R.valAt_signedMovingIFn hG T hST _ _ _ _ c hc hcT hTU z x hz hx]
    by_cases hzV : z ∈ V
    · have hA : x ∈ ballV z c ↔ x ∈ V ∧ z ∈ ballV x c := by
        simpa only [hzV, hbox z hzV, true_and] using
          (saturated_incidence (x := x) (z := z) hbox hsat)
      have hH : (x ∈ R.W ∧ R.r x ∈ ballV z c) ↔ x ∈ R.hit V ∧ z ∈ ballV (R.r x) c := by
        have hr : R.r x ∈ ballV z c ↔ R.r x ∈ V ∧ z ∈ ballV (R.r x) c := by
          simpa only [hzV, hbox z hzV, true_and] using
            (saturated_incidence (x := R.r x) (z := z) hbox hsat)
        rw [hr, hit, Set.mem_ofPred_eq, and_assoc]
      simp only [hzV, ite_true, Set.mem_ofPred_eq, hbox z hzV, true_and, one_mul, hH, hA]
    · have hA : ¬ (x ∈ V ∧ z ∈ ballV x c) := fun h => hzV (hsat h.1 h.2)
      have hH : ¬ (x ∈ R.hit V ∧ z ∈ ballV (R.r x) c) := fun h => hzV (hsat h.1.2 h.2)
      simp only [hzV, ite_false, zero_mul, hA, hH, sub_self, mul_zero]
  · intro U hTU x hx
    rw [valAt, valueKCC_ifnBc, kccBc_comp, R.valueKCC_signedTestIFn,
      (kccBc (reduce_extendVF_le T U x hTU hx)).map_sub,
      bc_absDefValue hG hST hTU _ _ hx, bc_absDefValue hG hST hTU _ _ hx]
    by_cases hV : x ∈ V <;> by_cases hH : x ∈ R.hit V <;> simp [hV, hH]

private theorem pairing_ball (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c E d : VF M) (hc : c ≠ 0) (hE : E ≠ 0) (hd : d ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M))
    (hdT : d.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (haE : InBox E a)
    (hcD : Valued.v c ≤ Valued.v d) (hdE : Valued.v d ≤ Valued.v E) :
    integralIFn T n (mulIFn T n (R.signedDensity hG T hST c E hc hE hcT hET)
      (indBall T a d hd ha hdT)) =
      integralIFn T n (R.signedTestIFn hG T hST (ballV a d)
        (by rw [ballV_eq a hd]; exact vfBall_definable a ha (T.finiteValue_named_of_mem d hd hdT))
        (ballV_clopen_renorm a d hd) (ballV_bounded_renorm a d E hE haE hdE)) := by
  rw [mulIFn_comm]
  exact R.pairing hG T hST c E hc hE hcT hET _ _ _ _
    (fun _ hx => inBox_of_ballV haE hdE hx) (ballV_saturated_renorm a hcD) _
    (valueKCC_ball_indicator a d hd ha hdT)

/-- The signed tube correction as normalized ball densities. -/
def signedPieces (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G) : Pieces S n where
  piece c e hc he := R.signedDensity hG (sce S c e) (base_subset_ext0 S (pt2 c e)) c (maxPt c e)
    hc (maxPt_ne_zero hc he) (c_mem_sce S c e) (maxPt_mem (c_mem_sce S c e) (e_mem_sce S c e))
  cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T a ha hv hae hae' := by
    rw [R.signedDensity_bc, R.signedDensity_bc]
    exact (R.pairing_ball hG T hST c' (maxPt c' e') c hc' (maxPt_ne_zero hc' he') hc hc'T
      (maxPt_mem hc'T he'T) hcT a ha (fun i => (hae' i).trans (le_maxPt_right _ _)) hv.le
      (hv.symm.le.trans (le_maxPt_left _ _))).trans
      (R.pairing_ball hG T hST c (maxPt c e) c hc (maxPt_ne_zero hc he) hc hcT
        (maxPt_mem hcT heT) hcT a ha (fun i => (hae i).trans (le_maxPt_right _ _)) le_rfl
        (le_maxPt_left _ _)).symm
  cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc' hce hae := by
    rw [R.signedDensity_bc, R.signedDensity_bc]
    exact (R.pairing_ball hG T hST c' (maxPt c' e) c hc' (maxPt_ne_zero hc' he) hc hc'T
      (maxPt_mem hc'T heT) hcT a ha (fun i => (hae i).trans (le_maxPt_right _ _)) hcc'
      (hce.trans (le_maxPt_right _ _))).trans
      (R.pairing_ball hG T hST c (maxPt c e) c hc (maxPt_ne_zero hc he) hc hcT
        (maxPt_mem hcT heT) hcT a ha (fun i => (hae i).trans (le_maxPt_right _ _)) le_rfl
        (le_maxPt_left _ _)).symm
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    let E := maxPt c₁ e
    have hE : E ≠ 0 := (Valuation.pos_iff _).mp ((v_pos he).trans_le (le_maxPt_right c₁ e))
    have hES := maxPt_mem hc₁S heS
    refine ⟨R.signedDensity hG S Set.Subset.rfl c₂ E hc₂ hE hc₂S hES,
      fun T hST c hc hcT a ha hc₂c hcc₁ hae => ?_⟩
    rw [R.signedDensity_bc, R.signedDensity_bc]
    exact (R.pairing_ball hG T hST c₂ E c hc₂ hE hc (hST hc₂S) (hST hES) hcT a ha
      (fun i => (hae i).trans (le_maxPt_right _ _)) hc₂c (hcc₁.trans (le_maxPt_left _ _))).trans
      (R.pairing_ball hG T hST c (maxPt c e) c hc (maxPt_ne_zero hc he) hc hcT
        (maxPt_mem hcT (hST heS)) hcT a ha (fun i => (hae i).trans (le_maxPt_right _ _)) le_rfl
        (le_maxPt_left _ _)).symm

/-- The ball value is the signed tube integral on that ball. -/
theorem val_pieces (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) :
    (R.signedPieces hG).toDist.val T hST a ha c hc hcT e he heT =
      integralIFn T n (R.signedTestIFn hG T hST (ballV a c)
        (by rw [ballV_eq a hc]; exact vfBall_definable a ha (T.finiteValue_named_of_mem c hc hcT))
        (ballV_clopen_renorm a c hc) (ballV_bounded_renorm a c (maxPt c e) (maxPt_ne_zero hc he)
          (fun i => (hae i).trans (le_maxPt_right _ _)) (le_maxPt_left _ _))) := by
  rw [Pieces.val_toDist _ T hST a ha c hc hcT e he heT hae]
  dsimp only [signedPieces]
  rw [R.signedDensity_bc]
  exact R.pairing_ball hG T hST c (maxPt c e) c hc (maxPt_ne_zero hc he) hc hcT
    (maxPt_mem hcT heT) hcT a ha (fun i => (hae i).trans (le_maxPt_right _ _)) le_rfl (le_maxPt_left _ _)

/-- On bounded clopen indicators the distribution integrates the signed tube correction. -/
theorem funct_indicator (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (U : Set (Fin n → VF M)) (hd : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hc : IsClopen U) (hb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i)) :
    (R.signedPieces hG).toDist.funct T hST (clopenIndicator T U hd hc hb) =
      integralIFn T n (R.signedTestIFn hG T hST U hd hc hb) := by
  let f := clopenIndicator T U hd hc hb
  have hf := valueKCC_clopenIndicator U hd hc hb
  obtain ⟨d⟩ := exists_sdata f
  rw [(R.signedPieces hG).funct_toDist T hST f d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁
    (Dist.suppIn_box d.supp) d.const]
  dsimp only [signedPieces]
  rw [R.signedDensity_bc]
  refine R.pairing hG T hST d.r (maxPt d.r d.e₁) d.hr0 (maxPt_ne_zero d.hr0 d.he₁0) d.hr
    (maxPt_mem d.hr d.he₁) U hd hc hb (fun x hx i => ?_) (mem_of_indicator_const hf d.const) f hf
  have hxe : InBox d.e₁ x := by
    by_contra hnot
    have h0 := Dist.suppIn_box d.supp x hnot
    rw [hf x, ite_eq_left hx] at h0
    let := kcc_nontrivial (ext0 T x)
    exact one_ne_zero h0
  exact (hxe i).trans (le_maxPt_right _ _)


end ClosedTube

end RenormalizedPieces

section SignedFamilyComparison

variable {G : (Fin n → VF M) → VF M}

namespace ClosedTube

private theorem fam_eq_signedMoving_inner (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G)
    (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) :
    (R.signedPieces hG).toDist.fam c e hc he =
      innerIFn (sce S c e) n n (R.signedMovingIFn hG (sce S c e)
        (base_subset_ext0 S (pt2 c e)) {z | InBox e z}
        (closedTubeBox_definable _ e (e_mem_sce S c e)) (closedTubeBox_clopen e he)
        (box_bounded_renorm e he) c hc (c_mem_sce S c e)) := by
  let B := sce S c e
  have hSB : (S.C.base : Set M) ⊆ B.C.base := base_subset_ext0 S (pt2 c e)
  have hcB : c.val ∈ (B.C.base : Set M) := c_mem_sce S c e
  have heB : e.val ∈ (B.C.base : Set M) := e_mem_sce S c e
  let J := R.signedMovingIFn hG B hSB {z | InBox e z}
    (closedTubeBox_definable B e heB) (closedTubeBox_clopen e he) (box_bounded_renorm e he) c hc hcB
  change _ = innerIFn B n n J
  obtain ⟨F, hF⟩ := Submodule.Quotient.mk_surjective _ J
  refine ifn_ext_valAt fun z => ?_
  let T := ext0 B z
  have hBT : (B.C.base : Set M) ⊆ T.C.base := base_subset_ext0 B z
  have hz : ∀ i, (z i).val ∈ (T.C.base : Set M) := coord_mem_ext0 (S := B) z
  change valAt (ifnBc hBT ((R.signedPieces hG).toDist.fam c e hc he)) z hz =
    valAt (ifnBc hBT (innerIFn B n n J)) z hz
  rw [← hF, valAt_innerIFn hBT F z hz]
  have hident : ifnBc (reduce_extendVF_le B T z hBT hz) (fibreIFn F z) = fibreIFn F z :=
    ifnBc_refl _
  rw [hident]
  have hfibre (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
      valAt (ifnBc hTU (fibreIFn F z)) x hx =
        namedDefWeight U (G x)
          (hG.mem_base (hSB.trans (hBT.trans hTU)) x hx) *
          ((if InBox e z ∧ x ∈ ballV z c then 1 else 0) -
            (if InBox e z ∧ x ∈ R.W ∧ R.r x ∈ ballV z c then 1 else 0)) := by
    rw [valAt_fibreIFn F z _ x hx, hF]
    exact R.valAt_signedMovingIFn hG B hSB _ _ _ _ c hc hcB (hBT.trans hTU)
      z x (fun i => hTU (hz i)) hx
  by_cases hbox : InBox e z
  · have hv := R.val_pieces hG T (hSB.trans hBT) z hz c e hc he
      (hBT hcB) (hBT heB) hbox
    change valAt (ifnBc hBT ((R.signedPieces hG).toDist.fam c e hc he)) z hz = _ at hv
    rw [hv]
    apply congrArg (integralIFn T n)
    refine ifn_ext_valAt fun x => ?_
    let U := ext0 T x
    have hTU : (T.C.base : Set M) ⊆ U.C.base := base_subset_ext0 T x
    have hx : ∀ i, (x i).val ∈ (U.C.base : Set M) := coord_mem_ext0 (S := T) x
    rw [hfibre U hTU x hx, valAt, valueKCC_ifnBc, kccBc_comp, R.valueKCC_signedTestIFn,
      (kccBc (reduce_extendVF_le T U x hTU hx)).map_sub,
      bc_absDefValue hG (hSB.trans hBT) hTU _ _ hx, bc_absDefValue hG (hSB.trans hBT) hTU _ _ hx]
    by_cases hA : x ∈ ballV z c <;> by_cases hH : x ∈ R.hit (ballV z c) <;>
      simp [hbox, hA, hH, ← show x ∈ R.hit (ballV z c) ↔
        x ∈ R.W ∧ R.r x ∈ ballV z c from Iff.rfl]

  · rw [valAt_ifnBc_of_zero hBT ((R.signedPieces hG).toDist.vanish c e hc he z hbox)]
    rw [← map_zero (integralIFn T n)]
    apply congrArg (integralIFn T n)
    refine ifn_ext_valAt fun x => ?_
    rw [valAt_zero_bc, hfibre _ _ _ _]
    simp only [hbox, false_and, ite_false, sub_self, mul_zero]

end ClosedTube

end SignedFamilyComparison

section WeightAgreement

variable {G : (Fin n → VF M) → VF M}

private theorem valAt_absDefValue (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T)
    {U : Set (Fin n → VF M)} {f : IFn T n}
    (hf : ∀ x, valueKCC f x = absDefValue hG hST U x)
    {T' : Setting M} (hTT' : qcBase T ⊆ qcBase T')
    {x : Fin n → VF M} (hx : x ∈ U) (hxT' : ∀ i, (x i).val ∈ qcBase T') :
    valAt (ifnBc hTT' f) x hxT' = namedDefWeight T' (G x) (hG.mem_base (hST.trans hTT') x hxT') := by
  rw [valAt, valueKCC_ifnBc, kccBc_comp, hf, bc_absDefValue hG hST hTT' U x hxT',
    ite_eq_left hx]

/-- Separation of the nonzero named valuation classes implies the converse
to existence of an integrable representative on an open test set. -/
theorem absDefIFn_subset_regularVal (hG : GraphOver S G) (hST : qcBase S ⊆ qcBase T)
    (hsep : ∀ (U : Setting M) (a b : VF M) (ha : a.val ∈ qcBase U) (hb : b.val ∈ qcBase U)
      (ha₀ : a ≠ 0) (hb₀ : b ≠ 0),
      toKCC U (U.jac a ha₀ ha) = toKCC U (U.jac b hb₀ hb) → vfValue a = vfValue b)
    {U : Set (Fin n → VF M)} (hU : IsOpen U) (f : IFn T n)
    (hf : ∀ x, valueKCC f x = absDefValue hG hST U x) :
    U ⊆ regularVal G := by
  intro x hx
  obtain ⟨d⟩ := exists_sdata f
  obtain ⟨ρ, hρ⟩ := exists_vfBall_subset_nhds modelValued_compatible x (hU.mem_nhds hx)
  let γ := max ρ (finiteValue d.r d.hr0)
  refine ⟨γ, fun y hy => ?_⟩
  have hyU : y ∈ U := hρ (vfBall_anti (le_max_left _ _) hy)
  let W := ext0 T (Fin.append x y)
  have hTW : qcBase T ⊆ qcBase W := base_subset_ext0 T (Fin.append x y)
  have hxW : ∀ i, (x i).val ∈ qcBase W := append_mem_left (coord_mem_ext0 (S := T) _)
  have hyW : ∀ i, (y i).val ∈ qcBase W := append_mem_right (coord_mem_ext0 (S := T) _)
  have hxy : y ∈ ballV x d.r := fun i =>
    (vlt_iff d.r (y i - x i)).mp
      ((show (finiteValue d.r d.hr0).val ≤ γ.val from le_max_right _ _).trans_lt (hy i))
  have heq := d.const W hTW y x hyW hxW hxy
  rw [valAt_absDefValue hG hST hf hTW hyU hyW, valAt_absDefValue hG hST hf hTW hx hxW] at heq
  unfold namedDefWeight at heq
  by_cases hGy : G y ≠ 0 <;> by_cases hGx : G x ≠ 0
  · rw [dite_eq_left hGy, dite_eq_left hGx] at heq
    exact hsep W (G y) (G x) _ _ hGy hGx heq
  · rw [dite_eq_left hGy, dite_eq_right hGx] at heq
    exact False.elim (toKCC_jac_ne_zero _ _ _ _ heq)
  · rw [dite_eq_right hGy, dite_eq_left hGx] at heq
    exact False.elim (toKCC_jac_ne_zero _ _ _ _ heq.symm)
  · rw [not_not.mp hGy, not_not.mp hGx]

/-- The signed-indicator formula implies agreement on all tests known to admit
an integrable original weight in the regular locus. -/
theorem ClosedTube.agreesWithAbsDef_of_signed (hG : GraphOver S G)
    (R : ClosedTube S (regularVal G)ᶜ) (D : Dist S n)
    (hregular : ∀ (T : Setting M) (hST : qcBase S ⊆ qcBase T) (U : Set (Fin n → VF M))
      (_hc : IsOpen U) (g : IFn T n),
      (∀ x, valueKCC g x = absDefValue hG hST U x) → U ⊆ regularVal G)
    (hsigned : ∀ (T : Setting M) (hST : qcBase S ⊆ qcBase T) (U : Set (Fin n → VF M))
      (hd : qcDef T U) (hc : IsClopen U) (hb : qcBdd U) (f : IFn T n),
      (∀ x, valueKCC f x =
        absDefValue hG hST (U \ R.hit U) x - absDefValue hG hST (R.hit U \ U) x) →
      D.funct T hST (clopenIndicator T U hd hc hb) = integralIFn T n f) :
    D.AgreesWithAbsDef hG := by
  intro T hST U hd hc hb g hg
  have hdis : Disjoint U (regularVal G)ᶜ :=
    Set.disjoint_left.mpr fun _ hx hy => hy (hregular T hST U hc.isOpen g hg hx)
  obtain ⟨f, hf⟩ := R.exists_signedTestIFn hG hST U hd hc hb
  rw [hsigned T hST U hd hc hb f hf, R.signedTestIFn_eq_of_disjoint hG hST hdis hf hg]

end WeightAgreement

section AdmissibleWeight

variable {G : (Fin n → VF M) → VF M} {U : Set (Fin n → VF M)}

/-- An admissible integrable witness forces local constancy at the zero-weight
points of an open test set. Nonzero weights give units in each common value ring. -/
theorem GraphOver.mem_regularVal_at_zero_of_values (hG : GraphOver S G)
    (hST : qcBase S ⊆ qcBase T) (hU : IsOpen U) (g : IFn T n)
    (hg : ∀ x, valueKCC g x = absDefValue hG hST U x)
    {x : Fin n → VF M} (hx : x ∈ U) (hx0 : G x = 0) : x ∈ regularVal G := by
  obtain ⟨D⟩ := exists_sdata g
  obtain ⟨δ, hδ⟩ := exists_vfBall_subset_nhds modelValued_compatible x (hU.mem_nhds hx)
  let γ := max δ (finiteValue D.r D.hr0)
  refine ⟨γ, fun y hy => ?_⟩
  by_cases hy0 : G y = 0
  · rw [hx0, hy0]
  · have hyU : y ∈ U := hδ (fun i => (le_max_left _ _).trans_lt (hy i))
    let V := ext0 T (Fin.append x y)
    have hTV : qcBase T ⊆ qcBase V := base_subset_ext0 T (Fin.append x y)
    have hxV (i : Fin n) : (x i).val ∈ qcBase V := by
      simpa only [Fin.append_left] using coord_mem_ext0 (S := T) (Fin.append x y) (Fin.castAdd n i)
    have hyV (i : Fin n) : (y i).val ∈ qcBase V := by
      simpa only [Fin.append_right] using coord_mem_ext0 (S := T) (Fin.append x y) (Fin.natAdd n i)
    have hnear (i : Fin n) : Valued.v (y i - x i) < Valued.v D.r :=
      (vlt_iff D.r (y i - x i)).mp
        ((show (finiteValue D.r D.hr0).val ≤ γ.val from le_max_right _ _).trans_lt (hy i))
    have hxval : valueKCC g x = 0 := by rw [hg, absDefValue, ite_eq_left hx, dite_eq_right]; simp [hx0]
    have hyval : valAt (ifnBc hTV g) y hyV = 0 :=
      (D.const V hTV y x hyV hxV hnear).trans (valAt_ifnBc_of_zero hTV hxval hxV)
    have hunit : IsUnit (valAt (ifnBc hTV g) y hyV) := by
      rw [valAt, valueKCC_ifnBc, hg, absDefValue, ite_eq_left hyU, dite_eq_left hy0]
      exact (isUnit_toKCC_jac _ _ hy0 _).map _ |>.map _
    let := kcc_nontrivial V
    exact (hunit.ne_zero hyval).elim

end AdmissibleWeight

section SignedDistribution

variable {G : (Fin n → VF M) → VF M}

/-- The signed tube distribution agrees with the original weight on every test
whose support is disjoint from the nonregular locus. -/
theorem ClosedTube.funct_indicator_eq_of_disjoint (hG : GraphOver S G)
    (R : ClosedTube S (regularVal G)ᶜ) (T : Setting M) (hST : qcBase S ⊆ qcBase T)
    (U : Set (Fin n → VF M)) (hd : qcDef T U) (hc : IsClopen U) (hb : qcBdd U)
    (hU : Disjoint U (regularVal G)ᶜ) (f : IFn T n)
    (hf : ∀ x, valueKCC f x = absDefValue hG hST U x) :
    (R.signedPieces hG).toDist.funct T hST (clopenIndicator T U hd hc hb) = integralIFn T n f := by
  rw [R.funct_indicator hG T hST U hd hc hb,
    R.signedTestIFn_eq_of_disjoint hG hST hU (R.valueKCC_signedTestIFn hG T hST U hd hc hb) hf]

/-- The full agreement predicate follows when admissible representatives
have regular support. -/
theorem ClosedTube.signedPieces_agrees_of_regular (hG : GraphOver S G)
    (R : ClosedTube S (regularVal G)ᶜ)
    (hregular : ∀ (T : Setting M) (hST : qcBase S ⊆ qcBase T) (U : Set (Fin n → VF M)),
      IsOpen U → ∀ f : IFn T n,
        (∀ x, valueKCC f x = absDefValue hG hST U x) → U ⊆ regularVal G) :
    (R.signedPieces hG).toDist.AgreesWithAbsDef hG := by
  intro T hST U hd hc hb f hf
  exact R.funct_indicator_eq_of_disjoint hG T hST U hd hc hb
    (Set.disjoint_left.mpr fun _ hx hn => hn (hregular T hST U hc.isOpen f hf hx)) f hf

end SignedDistribution

section WeightFamilyRepresentation

open DiamondIntegral.Section6.DiamondProduct

variable {l : ℕ}

private def qcUniform_assoc (n : ℕ) : Fin (1 + (n + n)) ≃ Fin ((1 + n) + n) :=
  finCongr (Nat.add_assoc 1 n n).symm

private def qcUniform_point {n : ℕ} (q : Fin ((1 + n) + n) → VF M) :
    Fin (n + n) → VF M :=
  q ∘ qcUniform_assoc n ∘ Fin.natAdd 1

private theorem qcUniform_shuffle {j : ℕ} (x : Fin (1 + j) → VF M) :
    x ∘ shuffle 1 0 j 0 = x := by
  obtain ⟨a, b, rfl⟩ := exists_append x
  simpa only [append_elim0] using
    append_shuffle a b (Fin.elim0 : Fin 0 → VF M) (Fin.elim0 : Fin 0 → VF M)

omit [M ⊨ Axioms.ACVF] in
private theorem qcUniform_liftEquiv {n : ℕ} (q : Fin ((1 + n) + n) → VF M) :
    q ∘ liftEquiv (qcUniform_assoc n) 0 = q ∘ qcUniform_assoc n := by
  apply congrArg (fun x : Fin (1 + (n + n)) ≃ Fin ((1 + n) + n) => q ∘ x)
  apply Equiv.ext
  intro i
  apply Fin.ext
  exact liftEquiv_finCongr_val _ i

private theorem qcUniform_pintTerm {n : ℕ} {T : Setting M}
    (O : VFObject (M := M) (T.C.base : Set M) ((1 + n) + n)) :
    (⟨n, O⟩ : Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n)) =
      Bounded.HomRep.pint (n := 1 + n) (m := n) ⟨0, O⟩ := by
  change (⟨n, O⟩ : Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n)) =
    ⟨n, Bounded.permObj (finCongr (Nat.add_assoc (1 + n) n 0)) O⟩
  rw [Bounded.permObj_finCongr]

/-- Including the Ω-coordinate gives the representative used by the inner integral. -/
private theorem qcUniform_productRep {n : ℕ} (T : Setting M)
    {G : (Fin (n + n) → VF M) → VF M} (hG : GraphOver S G)
    (hST : qcBase S ⊆ qcBase T)
    (U : Set (Fin (n + n) → VF M))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (hz : ∀ x ∈ U, G x ≠ 0)
    (hr : ∃ (r : VF M) (hr0 : r ≠ 0), r.val ∈ qcBase T ∧
      ∀ x ∈ U, ∀ y ∈ vfBall x (finiteValue r hr0), y ∈ U ∧ defFiniteValue G y = defFiniteValue G x)
    (O : VFObject (M := M) (T.C.base : Set M) ((1 + n) + n))
    (hlabels : O.labels = 0)
    (hmem : ∀ q : Mixed M ((1 + n) + n) O.labels, q ∈ O.carrier.carrier ↔
      (q.1 ∘ qcUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet ∧ qcUniform_point q.1 ∈ U)
    (hform : ∀ (q : Mixed M ((1 + n) + n) O.labels) (hq : q ∈ O.carrier.carrier),
      gammaMapValue O.form ⟨q, hq⟩ = defFiniteValue G (qcUniform_point q.1)) :
    ∃ F : IRep T (n + n), (∀ x, valueKCC (Submodule.Quotient.mk F : IFn T (n + n)) x =
      absDefValue hG hST U x) ∧
      (innerIRep T n n F).1 =
        (Quotient.mk _ (⟨[⟨n, O⟩], []⟩ : Bounded.Rep (M := M)
          (T.C.base : Set M) (1 + n)) : T.Fun (1 + n)) := by
  let Y := qcWeightObj U hd hb (defFiniteValue G) (hG.finiteValue_definable hST hd hz) hr
  refine ⟨⟨prodFun T (mmFun T) (indFun T Y), firstInv_prodFun_mm _⟩,
    qcWeight_valueKCC hG hST U hd hb hz hr, ?_⟩
  let A := Bounded.maxObj T.hc (T.C.base : Set M)
  change _ = _
  simp only [innerIRep, LinearMap.coe_mk, AddHom.coe_mk, innerFun, mmFun, indFun,
    prodFun]
  change (Quotient.mk _ (⟨[_], []⟩ : Bounded.Rep (M := M) (T.C.base : Set M)
    (1 + n)) : T.Fun (1 + n)) = _
  congr 2
  rw [qcUniform_pintTerm (T := T) O]
  apply congrArg (fun u => [u])
  apply congrArg (Bounded.HomRep.pint (n := 1 + n) (m := n))
  apply congrArg (fun u : VFObject (M := M) (T.C.base : Set M) ((1 + n) + n) =>
    (⟨0, u⟩ : Bounded.HomRep (M := M) (T.C.base : Set M) ((1 + n) + n)))
  refine Bounded.obj_ext hlabels.symm (fun q => ?_) (fun q hp hp' => ?_)
  · refine Iff.trans ?_ (hmem _).symm
    change ((q.1 ∘ liftEquiv (qcUniform_assoc n) 0) ∘ shuffle 1 0 (n + n) 0, _) ∈
        (mixedProductDomain A.carrier _).carrier ↔ _
    erw [qcUniform_shuffle, qcUniform_liftEquiv (n := n) q.1, mem_mixedProductDomain]
    rfl
  · change gammaMapValue (productForm T.hc A _) _ = _
    erw [productForm_value, hform]
    change 1 * defFiniteValue G
      (((q.1 ∘ liftEquiv (qcUniform_assoc n) 0) ∘ shuffle 1 0 (n + n) 0) ∘
        Fin.natAdd 1) = _
    erw [qcUniform_shuffle, qcUniform_liftEquiv (n := n) q.1, one_mul]
    rfl

/-- The global carrier with blocks for radii, the Ω-coordinate, centres and points. -/
private def qcUniform_dom {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) :
    Set (Fin (l + ((1 + n) + n)) → VF M) :=
  {q | ∃ h : Bounded.paramPart q ∈ W,
    let x := q ∘ Fin.natAdd l
    (x ∘ qcUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet ∧
      qcUniform_point x ∈ U ⟨Bounded.paramPart q, h⟩}

private theorem qcUniform_dom_append {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) (a : W) (x : Fin ((1 + n) + n) → VF M) :
    Fin.append a.val x ∈ qcUniform_dom U ↔
      (x ∘ qcUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet ∧
      qcUniform_point x ∈ U a := by
  simp only [qcUniform_dom, Set.mem_ofPred_eq, Bounded.paramPart_append]
  rw [show Fin.append a.val x ∘ Fin.natAdd l = x from funext (Fin.append_right a.val x)]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨a.property, h⟩⟩

private theorem qcUniform_dom_clopen {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) (a : W) (hU : IsClopen (U a)) :
    IsClopen {x | Fin.append a.val x ∈ qcUniform_dom U} := by
  have h₁ : IsClopen {x : VF M | Valued.v x < 1} := by
    have h := Valued.isClopen_ball (VF M) (Valued.v.restrict (1 : VF M))
    convert h using 1
    ext x
    change Valued.v x < 1 ↔ Valued.v.restrict x < Valued.v.restrict (1 : VF M)
    rw [Valuation.restrict_lt_iff, map_one]
  have hp : Continuous (qcUniform_point (M := M) (n := n)) :=
    continuous_pi (fun _ => continuous_apply _)
  convert (h₁.preimage (continuous_apply (qcUniform_assoc n (Fin.castAdd (n + n) 0)))).inter
    (hU.preimage hp) using 1
  ext x
  exact (qcUniform_dom_append U a x).trans (and_congr (mem_mmSet_iff_v _) Iff.rfl)

private theorem qcUniform_dom_bounded {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) (a : W)
    (hU : ∃ γ : Gamma M, ∀ x ∈ U a, ∀ i, γ.val ≤ vfValue (x i)) :
    ∃ γ : Gamma M, ∀ x : Fin ((1 + n) + n) → VF M,
        Fin.append a.val x ∈ qcUniform_dom U → ∀ i, γ.val ≤ vfValue (x i) := by
  obtain ⟨γ, hγ⟩ := hU
  refine ⟨min γ 1, fun x hx i => ?_⟩
  obtain ⟨h₁, h₂⟩ := (qcUniform_dom_append U a x).mp hx
  let σ := qcUniform_assoc n
  have hii : σ (σ.symm i) = i := σ.apply_symm_apply i
  rw [← hii]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (σ.symm i)
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (show (min γ 1).val ≤ (1 : Gamma M).val from min_le_right γ 1).trans
      (show (1 : Gamma M).val < _ from h₁).le
  · exact (show (min γ 1).val ≤ γ.val from min_le_left γ 1).trans (hγ _ h₂ j)

private theorem qcUniform_signed {n : ℕ} {W : Set (Fin l → VF M)} {a : W}
    {T : Setting M} {O Y : ObjFam S W ((1 + n) + n)}
    (haT : ((ext0 S a.val).C.base : Set M) ⊆ T.C.base)
    (F H : IRep T n)
    (hF : F.1 = (Quotient.mk _ (⟨[⟨n, O.over a T haT⟩], []⟩ :
      Bounded.Rep (M := M) (T.C.base : Set M) (1 + n)) : T.Fun (1 + n)))
    (hH : H.1 = (Quotient.mk _ (⟨[⟨n, Y.over a T haT⟩], []⟩ :
      Bounded.Rep (M := M) (T.C.base : Set M) (1 + n)) : T.Fun (1 + n))) :
    (⟨[⟨n, O⟩], [⟨n, Y⟩]⟩ : RepFam S W n).Presents a T haT
      ((Submodule.Quotient.mk F : IFn T n) - Submodule.Quotient.mk H) := by
  have hrep : (F - H).1 = (Quotient.mk _ ((⟨[⟨n, O⟩], [⟨n, Y⟩]⟩ : RepFam S W n).repAt
      a T haT) : T.Fun (1 + n)) := by
    change F.1 - H.1 = _
    rw [hF, hH]
    rfl
  have hInv : FirstInv T mmSet
      (Quotient.mk _ ((⟨[⟨n, O⟩], [⟨n, Y⟩]⟩ : RepFam S W n).repAt a T haT)) :=
    hrep ▸ (F - H).2
  exact ⟨hInv, (congrArg Submodule.Quotient.mk (Subtype.ext hrep.symm)).trans
    (Submodule.Quotient.mk_sub _)⟩


private theorem defFiniteValue_stable {k : ℕ} {G : (Fin k → VF M) → VF M}
    {x y : Fin k → VF M} (hx : G x ≠ 0) (hy : G y ≠ 0)
    (h : vfValue (G y) = vfValue (G x)) :
    defFiniteValue G y = defFiniteValue G x := by
  simp only [defFiniteValue, dite_eq_left hx, dite_eq_left hy]
  exact Subtype.ext h

private def qcUniform_family {W : Set (Fin l → VF M)}
    {G : (Fin (n + n) → VF M) → VF M} (hG : GraphOver S G)
    (U : W → Set (Fin (n + n) → VF M))
    (hD : qcDef S (qcUniform_dom U))
    (hc : ∀ a, IsClopen (U a)) (hb : ∀ a, qcBdd (U a))
    (hz : ∀ a, ∀ x ∈ U a, G x ≠ 0) (hr : ∀ a, U a ⊆ regularVal G) :
    ObjFam S W ((1 + n) + n) := by
  have hG' : GraphOver S (fun x : Fin ((1 + n) + n) → VF M => G (qcUniform_point x)) :=
    hG.comp_coords (qcUniform_assoc n ∘ Fin.natAdd 1)
  refine hG'.objFam (qcUniform_dom U) hD ?_
    (fun a ha => qcUniform_dom_clopen U ⟨a, ha⟩ (hc _))
    (fun a ha => qcUniform_dom_bounded U ⟨a, ha⟩ (hb _)) ?_
  · intro x hx
    let a : W := ⟨Bounded.paramPart x, hx.choose⟩
    let y := x ∘ Fin.natAdd l
    have hxy : Fin.append a.val y = x := Fin.append_castAdd_natAdd
    exact hz a _ ((qcUniform_dom_append U a y).mp (hxy ▸ hx)).2
  · intro a ha x hx
    apply ClosedTube.regularVal_comp_coords
    exact hr ⟨a, ha⟩ ((qcUniform_dom_append U ⟨a, ha⟩ x).mp hx).2

private theorem qcUniform_family_rep {W : Set (Fin l → VF M)}
    {G : (Fin (n + n) → VF M) → VF M} (hG : GraphOver S G)
    (U : W → Set (Fin (n + n) → VF M)) (hD : qcDef S (qcUniform_dom U))
    (hc : ∀ a, IsClopen (U a)) (hb : ∀ a, qcBdd (U a))
    (hz : ∀ a, ∀ x ∈ U a, G x ≠ 0) (hr : ∀ a, U a ⊆ regularVal G)
    (a : W) (hd : qcDef (ext0 S a.val) (U a)) :
    let T := ext0 S a.val
    let O' := (qcUniform_family hG U hD hc hb hz hr).over a T Set.Subset.rfl
    ∃ F : IRep T (n + n), (∀ x, valueKCC (Submodule.Quotient.mk F : IFn T (n + n)) x =
      absDefValue hG (base_subset_ext0 S a.val) (U a) x) ∧
      (innerIRep T n n F).1 = (Quotient.mk _ (⟨[⟨n, O'⟩], []⟩ : Bounded.Rep (M := M)
          (T.C.base : Set M) (1 + n)) : T.Fun (1 + n)) := by
  let T := ext0 S a.val
  let O := (qcUniform_family hG U hD hc hb hz hr).over a T Set.Subset.rfl
  obtain ⟨r, h₀, hT, hρ⟩ := hG.exists_uniform_weight_radius (base_subset_ext0 S a.val)
    hd (hc a) (hb a) (hr a)
  have hρ' : ∃ (r : VF M) (hr0 : r ≠ 0), r.val ∈ qcBase T ∧
      ∀ x ∈ U a, ∀ y ∈ vfBall x (finiteValue r hr0), y ∈ U a ∧ defFiniteValue G y = defFiniteValue G x := by
    refine ⟨r, h₀, hT, fun x hx y hy => ?_⟩
    obtain ⟨hyU, he⟩ := hρ x hx y hy
    exact ⟨hyU, defFiniteValue_stable (hz a x hx) (hz a y hyU) he⟩
  exact qcUniform_productRep T hG (base_subset_ext0 S a.val) (U a) hd (hb a) (hz a) hρ'
    O rfl (fun q => qcUniform_dom_append U a q.1) (fun q hq => by
      change defFiniteValue G (qcUniform_point (Fin.append a.val q.1 ∘ Fin.natAdd l)) = _
      rw [show Fin.append a.val q.1 ∘ Fin.natAdd l = q.1 from funext (Fin.append_right a.val q.1)])

end WeightFamilyRepresentation

section UniformTubeRepresentatives

namespace ClosedTube

variable {G : (Fin n → VF M) → VF M}

private def qcUniform_geo (R : ClosedTube S (regularVal G)ᶜ) (s : Bool) (a : Radii M) :
    Set (Fin (n + n) → VF M) :=
  if s then R.signedJointPos {z | InBox (a.val 1) z} (a.val 0)
  else R.signedJointNeg {z | InBox (a.val 1) z} (a.val 0)

private theorem qcUniform_geo_definable (R : ClosedTube S (regularVal G)ᶜ) (s : Bool) (a : Radii M) :
    ((ext0 S a.val).C.base : Set M).Definable LRV (vfValues '' R.qcUniform_geo s a) := by
  let T := ext0 S a.val
  have hBox := closedTubeBox_definable (n := n) T (a.val 1) (coord_mem_ext0 (S := S) a.val 1)
  have hc := coord_mem_ext0 (S := S) a.val 0
  have hST := base_subset_ext0 S a.val
  cases s
  · exact R.signedJointNeg_def T hST _ hBox _ hc
  · exact R.signedJointPos_def T hST _ hBox _ hc

private theorem qcUniform_geo_clopen (R : ClosedTube S (regularVal G)ᶜ) (s : Bool) (a : Radii M) :
    IsClopen (R.qcUniform_geo s a) := by
  have hBox := closedTubeBox_clopen (n := n) (a.val 1) a.property.2
  cases s
  · exact R.signedJointNeg_clopen _ hBox _ a.property.1
  · exact R.signedJointPos_clopen _ hBox _ a.property.1

private theorem qcUniform_geo_bounded (R : ClosedTube S (regularVal G)ᶜ) (s : Bool) (a : Radii M) :
    ∃ γ : Gamma M, ∀ x ∈ R.qcUniform_geo s a, ∀ i, γ.val ≤ vfValue (x i) := by
  obtain ⟨γ, hγ⟩ := R.signedJoint_bounded {z | InBox (a.val 1) z}
    ((⟨finiteValue (a.val 1) a.property.2, fun _ hx i => gamma_le_vfValue_of_v_le a.property.2 (hx i)⟩)) (a.val 0) a.property.1
  refine ⟨γ, fun x hx => hγ x ?_⟩
  cases s
  · exact Or.inr hx
  · exact Or.inl hx

private theorem qcUniform_geo_def (R : ClosedTube S (regularVal G)ᶜ) (s : Bool) :
    (S.C.base : Set M).Definable LRV (vfValues '' qcUniform_dom (R.qcUniform_geo s)) := by
  let J := Fin (2 + ((1 + n) + n))
  let abc : Fin 2 → J := Fin.castAdd ((1 + n) + n)
  let d : J := Fin.natAdd 2 (qcUniform_assoc n (Fin.castAdd (n + n) 0))
  let z : Fin n → J := Fin.natAdd 2 ∘ qcUniform_assoc n ∘ Fin.natAdd 1 ∘ Fin.castAdd n
  let x : Fin n → J := Fin.natAdd 2 ∘ qcUniform_assoc n ∘ Fin.natAdd 1 ∘ Fin.natAdd n
  let dom := SpecialTransformations.Section8.vfRawUniverse (M := M) (2 + ((1 + n) + n))
  let rad := (fun w : J → M => w ∘ abc) ⁻¹' (vfValues '' Radii M)
  let omega := {w : J → M | ¬ iLe (iRv (w d)) (iRv (1 : VF M).val)}
  let box := {w : J → M | ∀ i, iLe (iRv (w (abc 1))) (iRv (w (z i)))}
  let A := signedRawBall (M := M) (fun i w => w (z i)) (fun i w => w (x i)) (fun w => w (abc 0))
  let H := R.signedRawHit z x (fun w => w (abc 0))
  have hd : (S.C.base : Set M).Definable LRV dom :=
    SpecialTransformations.Section8.vfRawUniverse_definable _ _
  have hr : (S.C.base : Set M).Definable LRV rad := (radii_definable S).preimage_comp abc
  have ho : (S.C.base : Set M).Definable LRV omega :=
    (rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV))
      (rv_scalarCode_definable (LRV.definableFun_const _ S.one_mem_base))).compl
  have hb : (S.C.base : Set M).Definable LRV box := by
    have hh := Set.definable_iInter_of_finite (L := LRV) (A := (S.C.base : Set M)) (f := fun i : Fin n =>
      {w : J → M | iLe (iRv (w (abc 1))) (iRv (w (z i)))})
      (fun i => rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV))
        (rv_scalarCode_definable (Set.DefinableFun.proj LRV)))
    simpa only [box, Set.iInter_ofPred] using hh
  have hA : (S.C.base : Set M).Definable LRV A := signedRawBall_def S _ _ _
    (fun _ => Set.DefinableFun.proj LRV) (fun _ => Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV)
  have hH : (S.C.base : Set M).Definable LRV H := R.signedRawHit_def S Set.Subset.rfl z x _
    (Set.DefinableFun.proj LRV)
  have hh (q : J → VF M) :
      q ∈ qcUniform_dom (R.qcUniform_geo s) ↔ vfValues q ∈ rad ∩ omega ∩ box ∩
        (if s then A \ H else H \ A) := by
    let p := q ∘ Fin.natAdd 2
    have ha : vfValues q ∈ rad ↔ Bounded.paramPart q ∈ Radii M := by
      constructor
      · rintro ⟨a, ha, he⟩
        have hab : a = Bounded.paramPart q := vfValues_injective he
        exact hab ▸ ha
      · intro hq
        exact ⟨Bounded.paramPart q, hq, rfl⟩
    have hω : vfValues q ∈ omega ↔
        (p ∘ qcUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet := by
      rw [mem_mmSet_iff_v, ← map_one (Valued.v (R := VF M))]
      exact (v_lt_iff_not_iLe _ _).symm
    have hbox : vfValues q ∈ box ↔ InBox (q (abc 1)) (qcUniform_point p ∘ Fin.castAdd n) :=
      forall_congr' fun _ => (v_le_iff_iLe _ _).symm
    have hab : vfValues q ∈ A ↔ qcUniform_point p ∈ signedJointA (q (abc 0)) :=
      signedRawBall_iff (fun _ => rfl) (fun _ => rfl) rfl
    have hhit : vfValues q ∈ H ↔ qcUniform_point p ∈ R.signedJointH (q (abc 0)) :=
      R.signedRawHit_iff (z := z) (x := x) (w := vfValues q) (c := fun w => w (abc 0))
        (fun _ => rfl) (fun _ => rfl) rfl
    let Q := qcUniform_point p ∈ signedJointA (q (abc 0))
    let K := qcUniform_point p ∈ R.signedJointH (q (abc 0))
    let B := InBox (q (abc 1)) (qcUniform_point p ∘ Fin.castAdd n)
    let O := (p ∘ qcUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet
    let C := Bounded.paramPart q ∈ Radii M
    have hD : q ∈ qcUniform_dom (R.qcUniform_geo s) ↔
        ∃ _ : C, O ∧ B ∧ (if s then Q ∧ ¬ K else K ∧ ¬ Q) := by
      cases s <;> rfl
    rw [hD]
    simp only [Set.mem_inter_iff, ha, hω, hbox]
    change (∃ _ : C, O ∧ B ∧ (if s then Q ∧ ¬ K else K ∧ ¬ Q)) ↔
      ((C ∧ O) ∧ B) ∧ vfValues q ∈ (if s then A \ H else H \ A)
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_sdiff, hab, hhit] <;>
      change (∃ _ : C, O ∧ B ∧ _) ↔ ((C ∧ O) ∧ B) ∧ _ <;> tauto
  have hgeom : (S.C.base : Set M).Definable LRV
      (dom ∩ (rad ∩ omega ∩ box ∩ (if s then A \ H else H \ A))) :=
    hd.inter (((hr.inter ho).inter hb).inter (by cases s; exact hH.inter hA.compl; exact hA.inter hH.compl))
  convert hgeom using 1
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨fun i => (q i).property, (hh q).mp hq⟩
  · rintro ⟨hw, hq⟩
    let q : J → VF M := fun i => ⟨w i, hw i⟩
    exact ⟨q, (hh q).mpr hq, rfl⟩


private theorem qcUniform_geo_regular (R : ClosedTube S (regularVal G)ᶜ) (s : Bool) (a : Radii M) :
    R.qcUniform_geo s a ⊆ regularVal (fun p : Fin (n + n) → VF M => G (p ∘ Fin.natAdd n)) := by
  intro p hp
  apply regularVal_comp_coords
  by_contra h
  obtain ⟨hw, hr⟩ := R.fixes _ h
  cases s
  · have hn : p ∈ R.signedJointNeg {z | InBox (a.val 1) z} (a.val 0) := hp
    apply hn.2.2
    change p ∘ Fin.natAdd n ∈ ballV (p ∘ Fin.castAdd n) (a.val 0)
    rw [← hr]
    exact hn.2.1.2
  · have hn : p ∈ R.signedJointPos {z | InBox (a.val 1) z} (a.val 0) := hp
    exact hn.2.2 ⟨hw, hr.symm ▸ hn.2.1⟩

private def qcUniform_U (R : ClosedTube S (regularVal G)ᶜ) (s : Bool) (a : Radii M) :
    Set (Fin (n + n) → VF M) :=
  {p ∈ R.qcUniform_geo s a | G (p ∘ Fin.natAdd n) ≠ 0}

private theorem qcUniform_U_def (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G)
    (s : Bool) (a : Radii M) : qcDef (ext0 S a.val) (R.qcUniform_U s a) :=
  (hG.comp_coords (Fin.natAdd n)).nonzero_definable (base_subset_ext0 S a.val)
    (R.qcUniform_geo_definable s a)

private theorem qcUniform_U_clopen (R : ClosedTube S (regularVal G)ᶜ) (s : Bool) (a : Radii M) :
    IsClopen (R.qcUniform_U s a) :=
  regularVal.nonzero_clopen (R.qcUniform_geo_clopen s a) (R.qcUniform_geo_regular s a)

private theorem qcUniform_U_bounded (R : ClosedTube S (regularVal G)ᶜ) (s : Bool) (a : Radii M) :
    qcBdd (R.qcUniform_U s a) :=
  (R.qcUniform_geo_bounded s a).imp fun _ hγ _ hx => hγ _ hx.1

private theorem qcUniform_U_regular (R : ClosedTube S (regularVal G)ᶜ) (s : Bool) (a : Radii M) :
    R.qcUniform_U s a ⊆ regularVal (fun p : Fin (n + n) → VF M => G (p ∘ Fin.natAdd n)) :=
  fun _ hp => R.qcUniform_geo_regular s a hp.1

private theorem qcUniform_D_def (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G)
    (s : Bool) : qcDef S (qcUniform_dom (R.qcUniform_U s)) := by
  let i : Fin n → Fin (2 + ((1 + n) + n)) :=
    Fin.natAdd 2 ∘ qcUniform_assoc n ∘ Fin.natAdd 1 ∘ Fin.natAdd n
  have hd := (hG.comp_coords i).nonzero_definable Set.Subset.rfl (R.qcUniform_geo_def s)
  convert hd using 1
  ext p
  change (∃ _ : Bounded.paramPart p ∈ Radii M, _ ∧ _ ∧ _) ↔
    (∃ _ : Bounded.paramPart p ∈ Radii M, _ ∧ _) ∧ _
  constructor
  · rintro ⟨h, hω, hgeom, hz⟩
    exact ⟨⟨h, hω, hgeom⟩, hz⟩
  · rintro ⟨⟨h, hω, hgeom⟩, hz⟩
    exact ⟨h, hω, hgeom, hz⟩

/-- Once the distribution's slices are identified with the partial integrals of the signed
moving-ball weights, their positive and negative carriers give a single definable family
of bounded representatives. -/
theorem uniform_of_signedMovingIFn (R : ClosedTube S (regularVal G)ᶜ) (hG : GraphOver S G)
    (D : Dist S n)
    (hFam : ∀ (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) (J : IFn (sce S c e) (n + n)),
      (∀ z x : Fin n → VF M, valueKCC J (Fin.append z x) =
        absDefValue (hG.comp_coords (Fin.natAdd n : Fin n → Fin (n + n)))
          (base_subset_ext0 S (pt2 c e)) Set.univ (Fin.append z x) *
        ((if InBox e z ∧ x ∈ ballV z c then 1 else 0) -
          (if InBox e z ∧ x ∈ R.W ∧ R.r x ∈ ballV z c then 1 else 0))) →
      D.fam c e hc he = innerIFn (sce S c e) n n J) :
    D.Uniform := by
  let G' (p : Fin (n + n) → VF M) := G (p ∘ Fin.natAdd n)
  let hG' : GraphOver S G' := hG.comp_coords (Fin.natAdd n)
  let Fm (s : Bool) := qcUniform_family hG' (R.qcUniform_U s) (R.qcUniform_D_def hG s)
    (R.qcUniform_U_clopen s) (R.qcUniform_U_bounded s) (fun _ _ hp => hp.2) (R.qcUniform_U_regular s)
  refine ⟨⟨[⟨n, Fm true⟩], [⟨n, Fm false⟩]⟩, fun c e hc he => ?_⟩
  let a : Radii M := ⟨pt2 c e, hc, he⟩
  let T := sce S c e
  have spec (s : Bool) := qcUniform_family_rep hG' (R.qcUniform_U s) (R.qcUniform_D_def hG s)
    (R.qcUniform_U_clopen s) (R.qcUniform_U_bounded s) (fun _ _ hp => hp.2) (R.qcUniform_U_regular s)
    a (R.qcUniform_U_def hG s a)
  obtain ⟨F, hF, hFX⟩ := spec true
  obtain ⟨H, hH, hHY⟩ := spec false
  have h := qcUniform_signed (a := a) (T := T) (O := Fm true) (Y := Fm false)
    Set.Subset.rfl (innerIRep T n n F) (innerIRep T n n H) hFX hHY
  change (⟨[⟨n, Fm true⟩], [⟨n, Fm false⟩]⟩ : RepFam S (Radii M) n).Presents a T _
    (innerIFn T n n (Submodule.Quotient.mk F) - innerIFn T n n (Submodule.Quotient.mk H)) at h
  rw [← map_sub] at h
  let J : IFn T (n + n) := Submodule.Quotient.mk F - Submodule.Quotient.mk H
  have hJ : D.fam c e hc he = innerIFn T n n J := by
    apply hFam
    intro z x
    change valueKCC ((Submodule.Quotient.mk F : IFn T (n + n)) - Submodule.Quotient.mk H)
      (Fin.append z x) = _
    rw [valueKCC_sub', hF, hH]
    have hpos : Fin.append z x ∈ R.qcUniform_U true a ↔
        (InBox e z ∧ x ∈ ballV z c ∧ ¬ (x ∈ R.W ∧ R.r x ∈ ballV z c)) ∧ G x ≠ 0 := by
      simpa [qcUniform_U, qcUniform_geo, a, pt2, signedAppend_right]
        using and_congr (R.signedJointPos_append {z | InBox e z} c z x) Iff.rfl
    have hneg : Fin.append z x ∈ R.qcUniform_U false a ↔
        (InBox e z ∧ (x ∈ R.W ∧ R.r x ∈ ballV z c) ∧ x ∉ ballV z c) ∧ G x ≠ 0 := by
      simpa [qcUniform_U, qcUniform_geo, a, pt2, signedAppend_right] using and_congr (R.signedJointNeg_append {z | InBox e z} c z x) Iff.rfl
    unfold absDefValue
    rw [hpos, hneg]
    by_cases hz : InBox e z <;> by_cases hx : x ∈ ballV z c <;>
      by_cases hrx : x ∈ R.W ∧ R.r x ∈ ballV z c <;> by_cases hGx : G x ≠ 0 <;>
      simp [a, G', signedAppend_right, hz, hx, hrx, hGx]
  exact hJ.symm ▸ h

end ClosedTube

end UniformTubeRepresentatives

section Renormalization

variable {G : (Fin n → VF M) → VF M}

/-- The distribution obtained from the signed tube correction is uniform. -/
theorem ClosedTube.signedPieces_uniform (hG : GraphOver S G)
    (R : ClosedTube S (regularVal G)ᶜ) : (R.signedPieces hG).toDist.Uniform := by
  apply R.uniform_of_signedMovingIFn hG
  intro c e hc he J hJ
  rw [R.fam_eq_signedMoving_inner hG c e hc he]
  apply congrArg (innerIFn (sce S c e) n n)
  apply ifn_ext
  intro p
  obtain ⟨z, x, rfl⟩ : ∃ z x : Fin n → VF M, Fin.append z x = p :=
    ⟨p ∘ Fin.castAdd n, p ∘ Fin.natAdd n, Fin.append_castAdd_natAdd⟩
  unfold ClosedTube.signedMovingIFn
  exact (Classical.choose_spec (R.exists_signedMovingIFn hG
    (base_subset_ext0 S (pt2 c e)) {z | InBox e z}
    (closedTubeBox_definable _ e (e_mem_sce S c e)) (closedTubeBox_clopen e he)
    (box_bounded_renorm e he) c hc (c_mem_sce S c e)) z x).trans (hJ z x).symm

/-- **Separation hypothesis**, proved in `QuestionCSeparationFinal` (`namedJacobianSeparatesValues_holds`): distinct finite valuations give
distinct named Jacobian classes, i.e. `[v(a)]₀ = [v(b)]₀ ⇒ v(a) = v(b)` over every setting. First taken as a
named hypothesis, a proposition passed as an argument (needed only for definable `G` that are not
polynomials). The proof transfers a coincidence of classes to a base given by a field of Puiseux series,
where a coefficient of the motivic zeta function of Forey–Yin, Section 8, separates them. -/
abbrev NamedJacobianSeparatesValues (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] : Prop :=
  ∀ (T : Setting M) (a b : VF M) (ha : a.val ∈ qcBase T) (hb : b.val ∈ qcBase T)
    (ha₀ : a ≠ 0) (hb₀ : b ≠ 0),
    toKCC T (T.jac a ha₀ ha) = toKCC T (T.jac b hb₀ hb) → vfValue a = vfValue b

/-- Separation of named Jacobian classes upgrades agreement on regular tests
to agreement with every admissible integrable witness. -/
theorem ClosedTube.renorm_of_weight_separation (hG : GraphOver S G)
    (R : ClosedTube S (regularVal G)ᶜ) (hsep : NamedJacobianSeparatesValues M) :
    ∃ D : Dist S n, D.Uniform ∧ D.AgreesWithAbsDef hG :=
  ⟨(R.signedPieces hG).toDist, R.signedPieces_uniform hG,
    R.signedPieces_agrees_of_regular hG fun _ hST _ hc f hf =>
      absDefIFn_subset_regularVal hG hST hsep hc f hf⟩

/-- Under the two hypotheses of Theorem U, the signed tube distribution
has a locally constant Fourier density off a proper named hypersurface.
It agrees with every admissible witness on regular tests. -/
theorem questionC_definable_on_regular (hU1 : LemmaU1 M) (h810 : SpecHK.Lemma810 M)
    (G : (X n) → VF M) (hG : GraphOver S G) :
    ∃ D : Dist S n,
      (∀ (T : Setting M) (hST : qcBase S ⊆ qcBase T) (U : Set (X n))
        (hd : qcDef T U) (hc : IsClopen U) (hb : qcBdd U),
        U ⊆ regularVal G → ∀ g : IFn T n,
          (∀ x, valueKCC g x = absDefValue hG hST U x) →
          D.funct T hST (clopenIndicator T U hd hc hb) = integralIFn T n g) ∧
      ∃ (P : Poly n) (Z : Set (X n)), P ≠ 0 ∧ OverBase S P ∧
        Z = {x | MvPolynomial.eval x P = 0} ∧ Z ≠ Set.univ ∧
        ∃ f : LocIntFn S Zᶜ, f.LocallyConstant ∧ f.Represents (fourierDist D) := by
  obtain ⟨_, ho, hd, _⟩ := regularVal_geometry hG
  obtain ⟨R⟩ := exists_closedTube (regularVal G)ᶜ hd ho.isClosed_compl
  let D := (R.signedPieces hG).toDist
  refine ⟨D, ?_, questionC_of_fourier_stab D (theoremU_fourier hU1 h810 D (R.signedPieces_uniform hG))⟩
  intro T hST U hd hc hb hU g hg
  exact R.funct_indicator_eq_of_disjoint hG T hST U hd hc hb
    (Set.disjoint_left.mpr fun _ hx hy => hy (hU hx)) g hg

/-- Question C for a definable function. **CONDITIONAL** on the named hypotheses `LemmaU1`,
`SpecHK.Lemma810` and `NamedJacobianSeparatesValues` (separation), which are
propositions taken as arguments, not axioms. -/
theorem questionC_definable_of_weight_separation (hU1 : LemmaU1 M)
    (h810 : SpecHK.Lemma810 M) (hsep : NamedJacobianSeparatesValues M)
    (G : (X n) → VF M) (hG : GraphOver S G) :
    ∃ D : Dist S n, D.AgreesWithAbsDef hG ∧
      ∃ (P : Poly n) (Z : Set (X n)), P ≠ 0 ∧ OverBase S P ∧
        Z = {x | MvPolynomial.eval x P = 0} ∧ Z ≠ Set.univ ∧
        ∃ f : LocIntFn S Zᶜ, f.LocallyConstant ∧ f.Represents (fourierDist D) := by
  obtain ⟨_, ho, hd, _⟩ := regularVal_geometry hG
  obtain ⟨R⟩ := exists_closedTube (regularVal G)ᶜ hd ho.isClosed_compl
  obtain ⟨D, hu, ha⟩ := R.renorm_of_weight_separation hG hsep
  exact ⟨D, ha, questionC_of_fourier_stab D (theoremU_fourier hU1 h810 D hu)⟩

end Renormalization

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.ClosedTube.approach_ballV
#print axioms FourierSection5.Bdd.closedTube_of_frontier
#print axioms FourierSection5.Bdd.qcDef_relativeFrontier
#print axioms FourierSection5.Bdd.exists_finite_ideal_atlas
#print axioms FourierSection5.Bdd.baseAlgebraicHull_geometry
#print axioms FourierSection5.Bdd.FrontierSupport.exists_qcDef_rvSupport
#print axioms FourierSection5.Bdd.exists_qcDef_frontierSupport
#print axioms FourierSection5.Bdd.exists_strict_ideal_relativeFrontier
#print axioms FourierSection5.Bdd.exists_closedTube_of_algebraic
#print axioms FourierSection5.Bdd.exists_baseZeroLocus_guard
#print axioms FourierSection5.Bdd.exists_closedTube_baseZeroLocus
#print axioms FourierSection5.Bdd.exists_closedTube
#print axioms FourierSection5.Bdd.GraphOver.regularVal_definable
#print axioms FourierSection5.Bdd.GraphOver.exists_absDefIFn
#print axioms FourierSection5.Bdd.ClosedTube.exists_signedTestIFn
#print axioms FourierSection5.Bdd.ClosedTube.signedTestIFn_eq_of_disjoint
#print axioms FourierSection5.Bdd.regularVal_geometry
#print axioms FourierSection5.Bdd.ClosedTube.exists_signedMovingIFn
#print axioms FourierSection5.Bdd.ClosedTube.signedPieces
#print axioms FourierSection5.Bdd.ClosedTube.funct_indicator_eq_of_disjoint
#print axioms FourierSection5.Bdd.absDefIFn_subset_regularVal
#print axioms FourierSection5.Bdd.ClosedTube.signedPieces_agrees_of_regular
#print axioms FourierSection5.Bdd.ClosedTube.funct_indicator
#print axioms FourierSection5.Bdd.GraphOver.mem_regularVal_at_zero_of_values
#print axioms FourierSection5.Bdd.ClosedTube.uniform_of_signedMovingIFn
#print axioms FourierSection5.Bdd.ClosedTube.signedPieces_uniform
#print axioms FourierSection5.Bdd.ClosedTube.renorm_of_weight_separation
#print axioms FourierSection5.Bdd.questionC_definable_of_weight_separation
#print axioms FourierSection5.Bdd.questionC_definable_on_regular
