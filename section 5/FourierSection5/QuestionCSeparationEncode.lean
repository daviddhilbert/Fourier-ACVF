import FourierSection5.QuestionCSeparationEncodeAnnular
import FourierSection5.QuestionCSeparationEncodeChart
import FourierSection5.QuestionCSeparationEncodeProduct
import FourierSection5.QuestionCSeparationEncodeSpecial

/-! Assembly of the first-order guards for a finite annular certificate. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4 DiamondIntegral.Section4.FiniteTupleBlocks
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section7

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {B : Base (M := M)} {N : ℕ}

/-- Formulas with individual parameter tuples embedded in one common tuple. -/
structure SeparationChartParameters (S : Finset (RVBoundedRing.Generator B)) (I : Type) where
  count : S → ℕ
  indices : ∀ j, Fin (count j) → I
  formula : ∀ j : S, SeparationChartFormula (Fin (count j)) j.val.2.arity j.val.1

namespace SeparationChartParameters

variable {S : Finset (RVBoundedRing.Generator B)} {I : Type}
variable (C : SeparationChartParameters S I)

/-- These formulas viewed over the common parameter tuple. -/
def family : SeparationChartFamily S I :=
  fun j => (C.formula j).renameParameters (C.indices j)

/-- Validity of the charts over the common tuple. -/
def valid : LRV.Formula I :=
  Formula.iInf fun j => (C.formula j).valid.relabel (C.indices j)

/-- A valid tuple over the Laurent base realizes the chart family. -/
theorem reconstruct (P : PuiseuxAmbient) (q : I → P.N) (hq : ∀ i, q i ∈ P.G.real)
    (h : C.valid.Realize q) : Nonempty (C.family.Realization P q) := by
  simp only [valid, Formula.realize_iInf, Formula.realize_relabel] at h
  choose chart arity_eq described using fun j =>
    (C.formula j).reconstruct P.hc (puiseuxLaurentBase P) (q ∘ C.indices j) (fun i => hq _) (h j)
  refine ⟨⟨chart, arity_eq, fun j => ?_⟩⟩
  have he {m m' k : ℕ} (e : m = m') (D : SeparationChartFormula (Fin (C.count j)) m k) :
      (e ▸ D.renameParameters (C.indices j)) =
        (e ▸ D).renameParameters (C.indices j) := by
    cases e
    rfl
  rw [family, he, SeparationChartFormula.describes_renameParameters]
  exact described j

end SeparationChartParameters

namespace SeparationCollisionFormulas

variable {c : AnnularCollisionCertificate B N} (F : SeparationCollisionFormulas c)
variable {S : Finset (RVBoundedRing.Generator B)} (hS : c.generators ⊆ S)

/-- Additional chart formulas which use the original description on the certificate's generators. -/
structure ChartExtension where
  extraCount : ℕ
  charts : SeparationChartParameters S (Fin F.parameterCount ⊕ Fin extraCount)
  agrees : ∀ j : c.generators,
    charts.family ⟨j.val, hS j.property⟩ =
      (F.chart j).renameParameters (Sum.inl ∘ F.chartVariables j)

/-- Extend the chart description to a finite family containing the certificate's generators. -/
theorem extend_charts (T : Setting M)
    {c : AnnularCollisionCertificate (LiftClasses.BT T.C.base) N}
    (F : SeparationCollisionFormulas c) (p : Fin F.parameterCount → M)
    (hd : F.Describes p) (hv : F.valid.Realize p)
    {S : Finset (RVBoundedRing.Generator (LiftClasses.BT T.C.base))}
    (hS : c.generators ⊆ S) :
    ∃ (E : F.ChartExtension hS) (a : Fin E.extraCount → M),
      (∀ i, a i ∈ qcBase T) ∧ E.charts.family.Describes (Sum.elim p a) ∧
      E.charts.valid.Realize (Sum.elim p a) := by
  let extra := S \ c.generators
  choose count φ tuple hbase hdesc hvalid using
    fun j : extra => SeparationChartFormula.ofChart T j.val.2
  let J := Σ j : extra, Fin (count j)
  let e := Fintype.equivFin J
  let m := Fintype.card J
  let a : Fin m → M := fun i => tuple (e.symm i).1 (e.symm i).2
  let I := Fin F.parameterCount ⊕ Fin m
  let old (j : S) (h : j.val ∈ c.generators) : c.generators := ⟨j.val, h⟩
  let new (j : S) (h : j.val ∉ c.generators) : extra :=
    ⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, h⟩⟩
  let data (j : S) : Σ n, (Fin n → I) × SeparationChartFormula (Fin n) j.val.2.arity j.val.1 :=
    if h : j.val ∈ c.generators then
      ⟨F.chartParameterCount (old j h), Sum.inl ∘ F.chartVariables (old j h), F.chart (old j h)⟩
    else ⟨count (new j h), fun i => Sum.inr (e ⟨new j h, i⟩), φ (new j h)⟩
  let C : SeparationChartParameters S I :=
    ⟨fun j => (data j).1, fun j => (data j).2.1, fun j => (data j).2.2⟩
  have hcharts : ∀ j : c.generators,
      (F.chart j).valid.Realize (p ∘ F.chartVariables j) := by
    simp only [SeparationCollisionFormulas.valid, Formula.realize_inf, Formula.realize_iInf,
      Formula.realize_relabel] at hv
    exact hv.2
  have hC (j : S) :
      SeparationChartFormula.Describes j.val.2 (C.formula j) ((Sum.elim p a) ∘ C.indices j) ∧
      (C.formula j).valid.Realize ((Sum.elim p a) ∘ C.indices j) := by
    change SeparationChartFormula.Describes j.val.2 (data j).2.2 ((Sum.elim p a) ∘ (data j).2.1) ∧
      (data j).2.2.valid.Realize ((Sum.elim p a) ∘ (data j).2.1)
    by_cases hj : j.val ∈ c.generators
    · rw [show data j = ⟨F.chartParameterCount (old j hj), Sum.inl ∘ F.chartVariables (old j hj),
          F.chart (old j hj)⟩ by simp only [data, dite_eq_left hj] ]
      exact ⟨hd.2.2 (old j hj), hcharts (old j hj)⟩
    · let j' := new j hj
      rw [show data j = ⟨count j', fun i => Sum.inr (e ⟨j', i⟩), φ j'⟩ by
        simp only [data, dite_eq_right hj, j'] ]
      have ht : (Sum.elim p a) ∘ (fun i : Fin (count j') => Sum.inr (e ⟨j', i⟩)) = tuple j' := by
        funext i
        change tuple (e.symm (e ⟨j', i⟩)).1 (e.symm (e ⟨j', i⟩)).2 = tuple j' i
        rw [e.symm_apply_apply]
      simp only [ht]
      exact ⟨hdesc j', hvalid j'⟩
  let E : F.ChartExtension hS :=
    ⟨m, C, fun j => by
      let j' : S := ⟨j.val, hS j.property⟩
      change (data j').2.2.renameParameters (data j').2.1 = _
      have h : data j' = ⟨F.chartParameterCount j, Sum.inl ∘ F.chartVariables j, F.chart j⟩ :=
        dite_eq_left j.property
      rw [h]⟩
  refine ⟨E, a, fun i => hbase _ _, fun j => ?_, ?_⟩
  · exact (SeparationChartFormula.describes_renameParameters _ _ _ _).mpr (hC j).1
  · exact Formula.realize_iInf.mpr fun j => Formula.realize_relabel.mpr (hC j).2

private theorem class_eq_two_casts {X : Type} [LRV.Structure X] [X ⊨ Axioms.ACVF]
    {B' : Base (M := X)} {I : Type} {m k : ℕ} (A A' : RVBoundedCharts.BoundedChart B' k)
    (e : m = A.arity) (e' : m = A'.arity) (C : SeparationChartFormula I m k)
    (p : I → X) (hA : SeparationChartFormula.Describes A (e ▸ C) p)
    (hA' : SeparationChartFormula.Describes A' (e' ▸ C) p) :
    annularFreeQuotient B' (RVBoundedRing.symbol A) =
      annularFreeQuotient B' (RVBoundedRing.symbol A') := by
  have hcast {u v w : ℕ} (h : u = v) (h' : u = w) (D : SeparationChartFormula I u k) :
      (h.symm.trans h') ▸ (h ▸ D) = h' ▸ D := by
    cases h
    cases h'
    rfl
  exact SeparationChartFormula.class_eq_of_describes A A' (e.symm.trans e') (e ▸ C) p
    hA (by rwa [hcast])

/-- The classes of the original charts agree in either realization of an extended description. -/
theorem ChartExtension.chartClass_eq (E : F.ChartExtension hS) (P : PuiseuxAmbient)
    (q : Fin F.parameterCount → P.N) (b : Fin E.extraCount → P.N)
    (R : F.Realization P q) (A : E.charts.family.Realization P (Sum.elim q b))
    (j : c.generators) : A.chartClass ⟨j.val, hS j.property⟩ = R.chartClass j := by
  let j' : S := ⟨j.val, hS j.property⟩
  have hd := A.described j'
  rw [E.agrees j] at hd
  have hcast {u v k : ℕ} (e : u = v)
      (D : SeparationChartFormula (Fin (F.chartParameterCount j)) u k) :
      (e ▸ D.renameParameters (Sum.inl ∘ F.chartVariables j : _ → Fin F.parameterCount ⊕ Fin E.extraCount)) =
        (e ▸ D).renameParameters (Sum.inl ∘ F.chartVariables j) := by
    cases e
    rfl
  rw [hcast, SeparationChartFormula.describes_renameParameters] at hd
  exact class_eq_two_casts (A.chart j') (R.chart j) (A.arity_eq j') (R.arity_eq j)
    (F.chart j) (q ∘ F.chartVariables j) hd (R.chart_described j)

/-- The four distinguished generators have their prescribed classes. -/
def Realization.Distinguished {F : SeparationCollisionFormulas c}
    {P : PuiseuxAmbient} {q : Fin F.parameterCount → P.N} (R : F.Realization P q) : Prop :=
  R.chartClass ⟨_, c.point_mem⟩ =
    annularFreeQuotient (puiseuxLaurentBase P) (FreeCommRing.of (annularPointGenerator (puiseuxLaurentBase P))) ∧
  R.chartClass ⟨_, c.torus_mem⟩ =
    annularFreeQuotient (puiseuxLaurentBase P) (FreeCommRing.of (annularTorusGenerator (puiseuxLaurentBase P))) ∧
  R.chartClass ⟨_, c.left_mem⟩ = annularWeight (puiseuxLaurentBase P) R.leftNamed ∧
  R.chartClass ⟨_, c.right_mem⟩ = annularWeight (puiseuxLaurentBase P) R.rightNamed

/-- Combine the distinguished class formula with the guards for all relation operands. -/
theorem encode_of_relation_guards (P : PuiseuxAmbient) (T : Setting M)
    {c : AnnularCollisionCertificate (LiftClasses.BT T.C.base) N}
    (F : SeparationCollisionFormulas c) (p : Fin F.parameterCount → M)
    (hp : ∀ i, p i ∈ qcBase T) (hd : F.Describes p) (hv : F.valid.Realize p)
    (distinguished : LRV.Formula (Fin F.parameterCount)) (hdistinguished : distinguished.Realize p)
    (hdecode : ∀ q, distinguished.Realize q → ∀ R : F.Realization P q, R.Distinguished)
    (hencode : ∀ {S : Finset (RVBoundedRing.Generator (LiftClasses.BT T.C.base))} {I : Type}
      (C : SeparationChartFamily S I) (u : I → M),
      (∀ j, u j ∈ qcBase T) → C.Describes u →
      ∀ r : SeparationRelation (LiftClasses.BT T.C.base), r.operands ⊆ S →
        C.Encodes P T u r.polynomial) :
    ∃ (m : ℕ) (guard : LRV.Formula (Fin F.parameterCount ⊕ Fin m)) (a : Fin m → M),
      (∀ i, a i ∈ qcBase T) ∧ guard.Realize (Sum.elim p a) ∧
      ∀ (q : Fin F.parameterCount → P.N) (b : Fin m → P.N),
        (∀ i, q i ∈ P.G.real) → (∀ i, b i ∈ P.G.real) →
        F.valid.Realize q → guard.Realize (Sum.elim q b) →
        ∃ R : F.Realization P q, R.RespectsRelations := by
  choose r hr using fun i : c.relations => SeparationRelation.exists_polynomial i.val
  let S := c.generators ∪ Finset.univ.biUnion (fun i : c.relations => (r i).operands)
  have hs : c.generators ⊆ S := Finset.subset_union_left
  have hsub (i : c.relations) : (r i).operands ⊆ S := by
    intro j hj
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
  obtain ⟨E, a₀, ha₀, hE, hvalid⟩ := F.extend_charts T p hd hv hs
  have named : ∀ j, Sum.elim p a₀ j ∈ qcBase T := by
    rintro (j | j)
    · exact hp j
    · exact ha₀ j
  choose n guards params hparams hguards hkill using fun i : c.relations =>
    hencode E.charts.family (Sum.elim p a₀) named hE (r i) (hsub i)
  let J := Fin E.extraCount ⊕ (Σ i : c.relations, Fin (n i))
  let e := Fintype.equivFin J
  let m := Fintype.card J
  let a : Fin m → M := fun j => match e.symm j with
    | .inl t => a₀ t
    | .inr ⟨i, t⟩ => params i t
  let f : Fin F.parameterCount ⊕ Fin E.extraCount → Fin F.parameterCount ⊕ Fin m :=
    Sum.map id (fun j => e (.inl j))
  let g (i : c.relations) :
      (Fin F.parameterCount ⊕ Fin E.extraCount) ⊕ Fin (n i) → Fin F.parameterCount ⊕ Fin m :=
    Sum.elim f (fun j => Sum.inr (e (.inr ⟨i, j⟩)))
  let guard := (distinguished.relabel Sum.inl) ⊓ (E.charts.valid.relabel f) ⊓
    (Formula.iInf fun i => (guards i).relabel (g i))
  have hf {X : Type} (q : Fin F.parameterCount → X) (b : Fin m → X) :
      Sum.elim q b ∘ f = Sum.elim q (fun j => b (e (.inl j))) := by
    funext j
    cases j <;> rfl
  have hg {X : Type} (q : Fin F.parameterCount → X) (b : Fin m → X) (i : c.relations) :
      Sum.elim q b ∘ g i = Sum.elim (Sum.elim q b ∘ f) (fun j => b (e (.inr ⟨i, j⟩))) := by
    funext j
    cases j <;> rfl
  have ha_left : (fun j => a (e (.inl j))) = a₀ := by
    funext j
    simp [a]
  have ha_right (i : c.relations) : (fun j => a (e (.inr ⟨i, j⟩))) = params i := by
    funext j
    simp [a]
  refine ⟨m, guard, a, ?_, ?_, ?_⟩
  · intro j
    change (match e.symm j with | .inl t => a₀ t | .inr ⟨i, t⟩ => params i t) ∈ qcBase T
    rcases e.symm j with t | ⟨i, t⟩
    · exact ha₀ t
    · exact hparams i t
  · simp only [guard, Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
      Sum.elim_comp_inl, hg, hf, ha_left, ha_right]
    exact ⟨⟨hdistinguished, hvalid⟩, hguards⟩
  · intro q b hq hb hF hG
    simp only [guard, Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
      Sum.elim_comp_inl, hg, hf] at hG
    let b₀ : Fin E.extraCount → P.N := fun j => b (e (.inl j))
    have hqb : ∀ j, Sum.elim q b₀ j ∈ P.G.real := by
      rintro (j | j)
      · exact hq j
      · exact hb _
    obtain ⟨A⟩ := E.charts.reconstruct P (Sum.elim q b₀) hqb hG.1.2
    obtain ⟨R⟩ := F.reconstruct P q hq hF
    obtain ⟨hpoint, htorus, hleft, hright⟩ := hdecode q hG.1.1 R
    refine ⟨R, ⟨hpoint, htorus, hleft, hright, fun i => ?_⟩⟩
    have hk := hkill i (Sum.elim q b₀) (fun j => b (e (.inr ⟨i, j⟩))) hqb
      (fun j => hb _) (hG.2 i) A
    rw [hr i, A.evaluate_supported hs _ (c.relations_supported i)] at hk
    have hclasses : (fun j : c.generators => A.chartClass ⟨j.val, hs j.property⟩) = R.chartClass :=
      funext (ChartExtension.chartClass_eq F hs E P q b₀ R A)
    rwa [hclasses] at hk

end SeparationCollisionFormulas

private theorem encode_annular_relation (T : Setting M) (P : PuiseuxAmbient)
    {S : Finset (RVBoundedRing.Generator (LiftClasses.BT T.C.base))} {I : Type}
    (C : SeparationChartFamily S I) (p : I → M)
    (hd : C.Describes p) (r : SeparationRelation (LiftClasses.BT T.C.base))
    (hs : r.operands ⊆ S) : C.Encodes P T p r.polynomial := by
  cases r with
  | unit =>
    exact SeparationChartFamily.encode_unit C P T p hd (hs (by simp [SeparationRelation.operands]))
  | product A D =>
    exact SeparationChartFamily.encode_product C P T p hd A D
      (hs (by simp [SeparationRelation.operands])) (hs (by simp [SeparationRelation.operands]))
      (hs (by simp [SeparationRelation.operands]))
  | iso A D f =>
    exact SeparationChartFamily.encode_iso T C P p hd A D f
      (hs (by simp [SeparationRelation.operands])) (hs (by simp [SeparationRelation.operands]))
  | empty A h =>
    exact SeparationChartFamily.encode_empty C P T p hd A h (hs (by simp [SeparationRelation.operands]))
  | scissor A D E G h =>
    exact SeparationChartFamily.encode_scissor T C P p hd A D E G h
      (hs (by simp [SeparationRelation.operands])) (hs (by simp [SeparationRelation.operands]))
      (hs (by simp [SeparationRelation.operands])) (hs (by simp [SeparationRelation.operands]))
  | annular D =>
    exact SeparationChartFamily.encode_annular T C P p hd D
      (hs (by simp [SeparationRelation.operands])) (hs (by simp [SeparationRelation.operands]))

/-- A finite certificate has a first-order guard preserving the distinguished
classes and every defining relation after realization over the Laurent base. -/
theorem SeparationCollisionFormulas.encode_relations (P : PuiseuxAmbient) (T : Setting M)
    (c : AnnularCollisionCertificate (LiftClasses.BT T.C.base) N)
    (F : SeparationCollisionFormulas c) (p : Fin F.parameterCount → M)
    (hp : ∀ i, p i ∈ qcBase T) (hd : F.Describes p) (hv : F.valid.Realize p) :
    ∃ (m : ℕ) (guard : LRV.Formula (Fin F.parameterCount ⊕ Fin m)) (a : Fin m → M),
      (∀ i, a i ∈ qcBase T) ∧ guard.Realize (Sum.elim p a) ∧
      ∀ (q : Fin F.parameterCount → P.N) (b : Fin m → P.N),
        (∀ i, q i ∈ P.G.real) → (∀ i, b i ∈ P.G.real) →
        F.valid.Realize q → guard.Realize (Sum.elim q b) →
        ∃ R : F.Realization P q, R.RespectsRelations := by
  obtain ⟨distinguished, hdistinguished, hdecode⟩ := F.encode_distinguished P p hd
  exact F.encode_of_relation_guards P T p hp hd hv distinguished hdistinguished hdecode
    (fun C u _ hC r hs => encode_annular_relation T P C u hC r hs)

/-- A collision of distinct named weights transfers to the Puiseux Laurent base. -/
theorem puiseux_collision_of_collision (P : PuiseuxAmbient) (T : Setting M) (N : ℕ) :
    Bad (LiftClasses.BT T.C.base) N → Bad (puiseuxLaurentBase P) N :=
  puiseux_collision_of_collision_of_relation_guard P T N
    (SeparationCollisionFormulas.encode_relations P T)

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.SeparationChartParameters.reconstruct
#print axioms FourierSection5.Bdd.SeparationCollisionFormulas.extend_charts
#print axioms FourierSection5.Bdd.SeparationCollisionFormulas.ChartExtension.chartClass_eq
#print axioms FourierSection5.Bdd.SeparationCollisionFormulas.encode_of_relation_guards
#print axioms FourierSection5.Bdd.SeparationCollisionFormulas.encode_relations
#print axioms FourierSection5.Bdd.puiseux_collision_of_collision
