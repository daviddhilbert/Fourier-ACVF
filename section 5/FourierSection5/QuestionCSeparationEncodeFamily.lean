import FourierSection5.QuestionCSeparationCollision

/-! First-order guards for the relations in a finite annular certificate. -/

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

namespace SeparationChartFormula

variable {I J : Type} {m k : ℕ}

/-- Rename the parameter variables of a chart description. -/
def renameParameters (C : SeparationChartFormula I m k) (f : I → J) :
    SeparationChartFormula J m k :=
  ⟨C.domain.relabel (Sum.map f id), C.coordinate.relabel (Sum.map f id),
    C.volume.relabel (Sum.map f id), C.fibreBound⟩

variable {X : Type}

private theorem renameParameters_elim {Y : Type} (f : I → J) (p : J → X) (x : Y → X) :
    Sum.elim p x ∘ Sum.map f id = Sum.elim (p ∘ f) x := by
  funext i
  cases i <;> rfl

variable [LRV.Structure X] [X ⊨ Axioms.ACVF]

/-- Renaming parameters amounts to composing the parameter assignment. -/
theorem describes_renameParameters {B : Base (M := X)} (A : RVBoundedCharts.BoundedChart B k)
    (C : SeparationChartFormula I A.arity k) (f : I → J) (p : J → X) :
    Describes A (C.renameParameters f) p ↔ Describes A C (p ∘ f) := by
  simp only [Describes, renameParameters, Formula.realize_relabel, renameParameters_elim]

end SeparationChartFormula

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- An annular relation together with its chart operands. -/
inductive SeparationRelation (B : Base (M := M)) where
  | unit
  | product {k l : ℕ} (A : RVBoundedCharts.BoundedChart B k) (D : RVBoundedCharts.BoundedChart B l)
  | iso {k : ℕ} (A D : RVBoundedCharts.BoundedChart B k) (f : RVMeasuredCharts.Iso A.toChart D.toChart)
  | empty {k : ℕ} (A : RVBoundedCharts.BoundedChart B k) (h : A.domain = ∅)
  | scissor {k : ℕ} (A D C E : RVBoundedCharts.BoundedChart B k)
      (h : RVMeasuredGroup.Scissor A.toChart D.toChart C.toChart E.toChart)
  | annular {k : ℕ} (D : RelativeAnnularGenerators.AnnularDatum B k)

namespace SeparationRelation

variable {B : Base (M := M)}

/-- The defining polynomial of a relation. -/
def polynomial : SeparationRelation B → AnnularFreeRing B
  | .unit => RVBoundedRing.symbol (RVBoundedRing.unit B) - 1
  | .product A D => RVBoundedRing.symbol (RVBoundedCharts.product A D) -
      RVBoundedRing.symbol A * RVBoundedRing.symbol D
  | .iso A D _ => RVBoundedRing.symbol A - RVBoundedRing.symbol D
  | .empty A _ => RVBoundedRing.symbol A
  | .scissor A D C E _ => RVBoundedRing.symbol C + RVBoundedRing.symbol E -
      RVBoundedRing.symbol A - RVBoundedRing.symbol D
  | .annular D => RVBoundedRing.symbol D.annularObject - RVBoundedRing.symbol D.source

/-- A relation index has a witness listing all chart operands. -/
theorem exists_polynomial (i : AnnularRelationIndex B) :
    ∃ r : SeparationRelation B, r.polynomial = annularRelation B i := by
  rcases i with ⟨r, hr⟩ | ⟨k, D⟩
  · change ∃ w : SeparationRelation B, w.polynomial = r
    cases hr with
    | unit => exact ⟨.unit, rfl⟩
    | product a b => exact ⟨.product a b, rfl⟩
    | iso a b f => exact ⟨.iso a b f, rfl⟩
    | empty a h => exact ⟨.empty a h, rfl⟩
    | scissor a b c d h => exact ⟨.scissor a b c d h, rfl⟩
  · exact ⟨.annular D, rfl⟩

/-- The chart operands of a relation, including operands that cancel in its polynomial. -/
def operands : SeparationRelation B → Finset (RVBoundedRing.Generator B)
  | .unit => {⟨_, RVBoundedRing.unit B⟩}
  | .product A D => {⟨_, RVBoundedCharts.product A D⟩, ⟨_, A⟩, ⟨_, D⟩}
  | .iso A D _ => {⟨_, A⟩, ⟨_, D⟩}
  | .empty A _ => {⟨_, A⟩}
  | .scissor A D C E _ => {⟨_, A⟩, ⟨_, D⟩, ⟨_, C⟩, ⟨_, E⟩}
  | .annular D => {⟨_, D.annularObject⟩, ⟨_, D.source⟩}

end SeparationRelation

section Family

variable {B : Base (M := M)} {I : Type}
variable {S : Finset (RVBoundedRing.Generator B)}

/-- Chart descriptions over a common set of parameter variables. -/
abbrev SeparationChartFamily (S : Finset (RVBoundedRing.Generator B)) (I : Type) :=
  ∀ j : S, SeparationChartFormula I j.val.2.arity j.val.1

namespace SeparationChartFamily

variable (C : SeparationChartFamily S I)

/-- A tuple describes all the charts in the source family. -/
def Describes (p : I → M) : Prop :=
  ∀ j : S, SeparationChartFormula.Describes j.val.2 (C j) p

/-- Charts given by the formulas over the Laurent base. -/
structure Realization (P : PuiseuxAmbient) (q : I → P.N) where
  chart : ∀ j : S, RVBoundedCharts.BoundedChart (puiseuxLaurentBase P) j.val.1
  arity_eq : ∀ j : S, j.val.2.arity = (chart j).arity
  described : ∀ j, SeparationChartFormula.Describes (chart j) (arity_eq j ▸ C j) q

variable {C} {P : PuiseuxAmbient} {q : I → P.N}

/-- The quotient class assigned to a chart operand. -/
def Realization.chartClass (R : Realization C P q) (j : S) :
    RelativeAnnularQuotient.Ring (puiseuxLaurentBase P) :=
  annularFreeQuotient (puiseuxLaurentBase P) (RVBoundedRing.symbol (R.chart j))

/-- The chart assignment gives a ring homomorphism on the full free ring by assigning
zero to charts outside the finite family. -/
def Realization.evaluation (R : Realization C P q) :
    AnnularFreeRing B →+* RelativeAnnularQuotient.Ring (puiseuxLaurentBase P) :=
  (FreeCommRing.lift R.chartClass).comp (annularChartRestriction S)

theorem Realization.evaluation_symbol (R : Realization C P q) {k : ℕ}
    (A : RVBoundedCharts.BoundedChart B k) (h : (⟨k, A⟩ : RVBoundedRing.Generator B) ∈ S) :
    R.evaluation (RVBoundedRing.symbol A) = R.chartClass ⟨⟨k, A⟩, h⟩ := by
  have hr := @FreeCommRing.restriction_of _ (↑S : Set (RVBoundedRing.Generator B))
    (Classical.decPred _) ⟨k, A⟩
  rw [dite_eq_left (show (⟨k, A⟩ : RVBoundedRing.Generator B) ∈
    (↑S : Set (RVBoundedRing.Generator B)) from h)] at hr
  change FreeCommRing.lift R.chartClass
    (annularChartRestriction S (FreeCommRing.of ⟨k, A⟩)) = _
  change annularChartRestriction S (FreeCommRing.of ⟨k, A⟩) =
    FreeCommRing.of (⟨⟨k, A⟩, h⟩ : S) at hr
  rw [hr, FreeCommRing.lift_of]

/-- Evaluation of a polynomial supported on a smaller family uses only the classes in that family. -/
theorem Realization.evaluate_supported (R : Realization C P q)
    {S₀ : Finset (RVBoundedRing.Generator B)} (hS : S₀ ⊆ S)
    (r : AnnularFreeRing B) (hr : FreeCommRing.IsSupported r ↑S₀) :
    R.evaluation r =
      FreeCommRing.lift (fun j : S₀ => R.chartClass ⟨j.val, hS j.property⟩)
        (annularChartRestriction S₀ r) := by
  have hmap := @FreeCommRing.map_subtype_val_restriction _ r
    (↑S₀ : Set (RVBoundedRing.Generator B)) (Classical.decPred _) hr
  change FreeCommRing.map (fun j : S₀ => j.val) (annularChartRestriction S₀ r) = r at hmap
  have hhom : R.evaluation.comp (FreeCommRing.map (fun j : S₀ => j.val)) =
      FreeCommRing.lift (fun j : S₀ => R.chartClass ⟨j.val, hS j.property⟩) := by
    apply FreeCommRing.hom_ext
    intro j
    rw [RingHom.comp_apply, FreeCommRing.map_of, FreeCommRing.lift_of]
    exact R.evaluation_symbol j.val.2 (hS j.property)
  conv_lhs => rw [← hmap]
  rw [← RingHom.comp_apply, hhom]

/-- A guard whose realizations annihilate one specified polynomial. -/
def Encodes (C : SeparationChartFamily S I) (P : PuiseuxAmbient) (T : Setting M)
    (p : I → M) (r : AnnularFreeRing B) : Prop :=
  ∃ (n : ℕ) (guard : LRV.Formula (I ⊕ Fin n)) (a : Fin n → M),
    (∀ i, a i ∈ qcBase T) ∧ guard.Realize (Sum.elim p a) ∧
    ∀ (q : I → P.N) (b : Fin n → P.N), (∀ i, q i ∈ P.G.real) →
      (∀ i, b i ∈ P.G.real) → guard.Realize (Sum.elim q b) →
      ∀ R : Realization C P q, R.evaluation r = 0

/-- An empty operand is recognized by the emptiness formula of its chart. -/
theorem encode_empty (C : SeparationChartFamily S I) (P : PuiseuxAmbient) (T : Setting M)
    (p : I → M) (hd : Describes C p) {k : ℕ} (A : RVBoundedCharts.BoundedChart B k)
    (hA : A.domain = ∅) (h : (⟨k, A⟩ : RVBoundedRing.Generator B) ∈ S) :
    Encodes C P T p (RVBoundedRing.symbol A) := by
  let j : S := ⟨⟨k, A⟩, h⟩
  refine ⟨0, (C j).emptyFormula.relabel Sum.inl, Fin.elim0, (fun i => Fin.elim0 i), ?_, ?_⟩
  · rw [Formula.realize_relabel, Sum.elim_comp_inl]
    exact (SeparationChartFormula.emptyFormula_realize A (C j) p (hd j)).mpr hA
  · intro q b _ _ hg R
    rw [Formula.realize_relabel, Sum.elim_comp_inl] at hg
    have cast_empty {m m' : ℕ} (e : m = m') (F : SeparationChartFormula I m k) :
        (e ▸ F).emptyFormula = F.emptyFormula := by
      subst m'
      rfl
    have hempty : (R.chart j).domain = ∅ :=
      (SeparationChartFormula.emptyFormula_realize (R.chart j) _ q (R.described j)).mp
        (by rwa [cast_empty])
    rw [R.evaluation_symbol A h]
    change RelativeAnnularQuotient.quotient _ (RVBoundedRing.objectClass (R.chart j)) = 0
    rw [RVBoundedRing.objectClass_empty _ hempty, map_zero]

end SeparationChartFamily

end Family

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.SeparationRelation.exists_polynomial
#print axioms FourierSection5.Bdd.SeparationChartFamily.Realization.evaluate_supported
#print axioms FourierSection5.Bdd.SeparationChartFamily.encode_empty
