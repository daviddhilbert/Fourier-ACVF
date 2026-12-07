import FourierSection5.QuestionCSeparationEncodeFamily

/-! First-order descriptions of the four distinguished classes in a collision. -/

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

private theorem sum_elim_map_parameters {X Y : Type} (f : I → J) (p : J → X) (x : Y → X) :
    Sum.elim p x ∘ Sum.map f id = Sum.elim (p ∘ f) x := by
  funext i
  cases i <;> rfl

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Agreement of the domain, coordinate graph and volume graph of two chart descriptions. -/
def agree (A C : SeparationChartFormula I m k) : LRV.Formula I :=
  (A.domain.iff C.domain).iAlls (Fin m) ⊓
  (A.coordinate.iff C.coordinate).iAlls (Fin m ⊕ Fin k) ⊓
  (A.volume.iff C.volume).iAlls (Fin m ⊕ Unit)

/-- Agreement with another description preserves all three chart graphs. -/
theorem agrees_describes {B : Base (M := M)} (A : RVBoundedCharts.BoundedChart B k)
    (C D : SeparationChartFormula I A.arity k) (p : I → M) (h : (C.agree D).Realize p) :
    Describes A C p ↔ Describes A D p := by
  simp only [agree, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iff] at h
  obtain ⟨⟨hd, hg⟩, hv⟩ := h
  constructor
  · rintro ⟨hD, hG, hV⟩
    exact ⟨fun x => (hd x).symm.trans (hD x),
      fun x y => (hg (Sum.elim x y)).symm.trans (hG x y),
      fun x t => (hv (Sum.elim x (fun _ => t))).symm.trans (hV x t)⟩
  · rintro ⟨hD, hG, hV⟩
    exact ⟨fun x => (hd x).trans (hD x), fun x y => (hg (Sum.elim x y)).trans (hG x y),
      fun x t => (hv (Sum.elim x (fun _ => t))).trans (hV x t)⟩

/-- Two descriptions of the same chart agree as formulas at the interpreting tuple. -/
theorem agree_of_describes {B : Base (M := M)} (A : RVBoundedCharts.BoundedChart B k)
    (C D : SeparationChartFormula I A.arity k) (p : I → M)
    (hC : Describes A C p) (hD : Describes A D p) : (C.agree D).Realize p := by
  simp only [agree, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iff]
  refine ⟨⟨fun x => (hC.1 x).trans (hD.1 x).symm, ?_⟩, ?_⟩
  · intro z
    rw [← Sum.elim_comp_inl_inr z]
    exact (hC.2.1 _ _).trans (hD.2.1 _ _).symm
  · intro z
    have he : z = Sum.elim (z ∘ Sum.inl) (fun _ => z (.inr ())) := by
      funext j
      rcases j with j | ⟨⟩ <;> rfl
    rw [he]
    exact (hC.2.2 _ _).trans (hD.2.2 _ _).symm

/-- Charts whose descriptions agree have the same annular quotient class. -/
theorem class_eq_of_agree {B : Base (M := M)} (A A' : RVBoundedCharts.BoundedChart B k)
    (e : m = A.arity) (e' : m = A'.arity) (C D : SeparationChartFormula I m k) (p : I → M)
    (hA : Describes A (e ▸ C) p) (hA' : Describes A' (e' ▸ D) p)
    (h : (C.agree D).Realize p) :
    annularFreeQuotient B (RVBoundedRing.symbol A) =
      annularFreeQuotient B (RVBoundedRing.symbol A') := by
  have hcast {a b c : ℕ} (e₁ : a = b) (e₂ : a = c) (E : SeparationChartFormula I a k) :
      (e₁.symm.trans e₂ ▸ e₁ ▸ E) = (e₂ ▸ E) := by
    subst b
    subst c
    rfl
  have hagree {a b : ℕ} (e₁ : a = b) (E G : SeparationChartFormula I a k) :
      (e₁ ▸ E).agree (e₁ ▸ G) = E.agree G := by
    subst b
    rfl
  have h' : ((e ▸ C).agree (e ▸ D)).Realize p := by rwa [hagree]
  exact class_eq_of_describes A A' (e.symm.trans e') (e ▸ D) p
    ((agrees_describes A _ _ _ h').mp hA) (by rwa [hcast])

private def rvOneTerm (I : Type) : LRV.Term I :=
  .func Fn.rvOne Fin.elim0

omit [M ⊨ Axioms.ACVF] in
private theorem realize_rvOneTerm (p : I → M) : (rvOneTerm I).realize p = iRVOne := by
  rw [rvOneTerm, Term.realize_func]
  exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (Subsingleton.elim _ _)

private theorem codeValue_rvOne : codeValue (iRVOne : M) = 1 := by
  let c : Code (M := M) := ⟨1, by rw [RVOperations.one_val]; exact RVCalc.rv_one_ne_zero inferInstance⟩
  have hc : raw c = (iRVOne : M) := RVOperations.one_val
  rw [← hc, codeValue_raw]
  exact Subtype.ext RVOperations.vrv_one

/-- The predicate that an RV variable has value one. -/
def rvUnitValue (i : I) : LRV.Formula I :=
  Relations.formula₁ (L := LRV) Rel.memRV (.var i) ⊓
    ((Term.var i).equal (Term.func Fn.rvZero Fin.elim0)).not ⊓
    Relations.formula₂ (L := LRV) Rel.rvLe (.var i) (rvOneTerm I) ⊓
    Relations.formula₂ (L := LRV) Rel.rvLe (rvOneTerm I) (.var i)

/-- The unit-value predicate describes exactly the nonzero RV fibre of one. -/
theorem rvUnitValue_realize (p : I → M) (i : I) :
    (rvUnitValue i).Realize p ↔ NonzeroRV (p i) ∧ codeValue (p i) = 1 := by
  have hz : (Term.func Fn.rvZero Fin.elim0 : LRV.Term I).realize p = iRVZero := by
    rw [Term.realize_func]
    exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)
  have hone : NonzeroRV (iRVOne : M) :=
    ⟨rv_one_mem inferInstance, RVCalc.rv_one_ne_zero inferInstance⟩
  simp only [rvUnitValue, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_not, Formula.realize_equal, Term.realize_var, hz, realize_rvOneTerm]
  change ((NonzeroRV (p i) ∧ iLe (p i) iRVOne) ∧ iLe iRVOne (p i)) ↔ _
  rw [and_assoc]
  refine and_congr_right fun h => ?_
  rw [original_le_codeValue_iff _ _ h hone, original_le_codeValue_iff _ _ hone h, codeValue_rvOne,
    le_antisymm_iff]

private def diagonalFormula (D : LRV.Formula (I ⊕ Fin 1)) :
    SeparationChartFormula I 1 1 :=
  ⟨D, D.relabel (Sum.map id Sum.inl) ⊓
    (Term.var (.inr (.inl 0))).equal (Term.var (.inr (.inr 0))),
    D.relabel (Sum.map id Sum.inl) ⊓ rvUnitValue (.inr (.inr ())), 1⟩

private theorem describes_diagonal {B : Base (M := M)} (A : RVBoundedCharts.BoundedChart B 1)
    (e : A.arity = 1) (D : LRV.Formula (I ⊕ Fin A.arity)) (p : I → M)
    (hD : ∀ x, D.Realize (Sum.elim p x) ↔ x ∈ A.domain)
    (hG : ∀ x, A.coordinate x = x ∘ Fin.cast e.symm)
    (hV : ∀ x, A.volume x = 1) :
    Describes A (e.symm ▸ diagonalFormula (e ▸ D)) p := by
  rcases A with ⟨⟨a, domain, hd, f, hf, hfp, hfin, v, hv⟩, hb⟩
  change a = 1 at e
  subst a
  have hG' (x : Fin 1 → M) : f x = x := hG x
  have hV' (x : Fin 1 → M) : v x = 1 := hV x
  have hEq (x y : Fin 1 → M) : x 0 = y 0 ↔ x = y :=
    ⟨fun h => funext fun j => by fin_cases j; exact h, fun h => congrFun h 0⟩
  refine ⟨hD, fun x y => ?_, fun x t => ?_⟩
  · have he : (Sum.elim p (Sum.elim x y) ∘ Sum.map id Sum.inl) = Sum.elim p x := by
      funext i
      cases i <;> rfl
    simp only [diagonalFormula, Formula.realize_inf, Formula.realize_relabel, Formula.realize_equal,
      Term.realize_var, he, Sum.elim_inr, Sum.elim_inl, hD, hG', hEq]
  · have he : (Sum.elim p (Sum.elim x (fun _ : Unit => t)) ∘ Sum.map id Sum.inl) = Sum.elim p x := by
      funext i
      cases i <;> rfl
    simp only [diagonalFormula, Formula.realize_inf, Formula.realize_relabel, he, Sum.elim_inr,
      rvUnitValue_realize, hD, hV']

private def residuePoint : SeparationChartFormula I 1 1 :=
  diagonalFormula ((Term.var (.inr 0)).equal (rvOneTerm _))

private def residueTorus : SeparationChartFormula I 1 1 :=
  diagonalFormula (rvUnitValue (.inr 0))

private theorem describes_residuePoint (B : Base (M := M)) (p : I → M) :
    Describes (annularPointGenerator B).2 residuePoint p := by
  apply describes_diagonal _ rfl
  · intro x
    have he (x : Fin 1 → M) : x 0 = iRVOne ↔ x = ![iRVOne] :=
      ⟨fun h => funext fun j => by fin_cases j; exact h, fun h => congrFun h 0⟩
    simp only [Formula.realize_equal, Term.realize_var, realize_rvOneTerm, Sum.elim_inr,
      he, annularPointGenerator, RESFibreObjects.point, RVBoundedCharts.ofRES,
      RVPointChoices.pointRESChart, RVPointChoices.pointChart, Set.mem_singleton_iff,
      raw, RVOperations.one_val]
  · intro x
    rfl
  · intro x
    rfl

private theorem describes_residueTorus (B : Base (M := M)) (p : I → M) :
    Describes (annularTorusGenerator B).2 residueTorus p := by
  apply describes_diagonal _ rfl
  · intro x
    rw [rvUnitValue_realize]
    change NonzeroRV (x (0 : Fin 1)) ∧ codeValue (x (0 : Fin 1)) = 1 ↔
      Proper x ∧ GammaRVChartPresentation.codeValues x (0 : Fin 1) = 1
    have hp : NonzeroRV (x (0 : Fin 1)) ↔ Proper x :=
      ⟨fun h j => by fin_cases j; exact h, fun h => h (0 : Fin 1)⟩
    rw [hp]
    rfl
  · intro x
    rfl
  · intro x
    rfl

/-- An empty-coordinate singleton with its volume fibre given by a formula. -/
def weightedPointFormula (W : LRV.Formula (I ⊕ Fin 1)) : SeparationChartFormula I 0 0 :=
  ⟨⊤, ⊤, W.relabel (Sum.map id (fun _ => Sum.inr ())), 1⟩

/-- The canonical singleton description has the named weight given by its volume fibre. -/
theorem describes_weightedPointFormula (B : Base (M := M)) {γ : Values.Gamma (M := M)}
    (hγ : GammaDefinableClosureAtBase B γ) (W : LRV.Formula (I ⊕ Fin 1)) (p : I → M)
    (hW : ∀ y : Fin 1 → M, W.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {γ}) :
    Describes (annularWeightGenerator B hγ).2 (weightedPointFormula W) p := by
  refine ⟨fun _ => by change (⊤ : LRV.Formula (I ⊕ Fin 0)).Realize _ ↔ True; simp,
    fun x y => ?_, fun x t => ?_⟩
  · have he : (annularWeightGenerator B hγ).2.coordinate x = y := Subsingleton.elim _ _
    change (⊤ : LRV.Formula (I ⊕ (Fin 0 ⊕ Fin 0))).Realize _ ↔ True ∧ _
    simp only [Formula.realize_top, true_and]
    exact ⟨fun _ => he, fun _ => trivial⟩
  · have he (x : Fin 0 → M) (t : M) :
        Sum.elim p (Sum.elim x (fun _ : Unit => t)) ∘ Sum.map id (fun _ : Fin 1 => Sum.inr ()) =
          Sum.elim p (fun _ : Fin 1 => t) := by
      funext i
      cases i <;> rfl
    rw [weightedPointFormula, Formula.realize_relabel, he, hW]
    change t ∈ Values.gammaPullback {γ} ↔ True ∧ NonzeroRV t ∧ codeValue t = γ
    rw [true_and]
    constructor
    · intro ht
      have hn : NonzeroRV t := ⟨ht.1, ht.2.1⟩
      exact ⟨hn, (gammaPullback_mem_codeValue_iff {γ} _ hn).mp ht⟩
    · rintro ⟨ht, he⟩
      exact (gammaPullback_mem_codeValue_iff {γ} _ ht).mpr he

/-- The formula for the bounded ring unit. -/
def unitFormula : SeparationChartFormula I 0 0 :=
  weightedPointFormula (rvUnitValue (.inr 0))

/-- The unit formula describes the weight-one empty-coordinate singleton. -/
theorem describes_unitFormula (B : Base (M := M)) (p : I → M) :
    Describes (RVBoundedRing.unit B) unitFormula p := by
  apply describes_weightedPointFormula B (GammaGroupNames.one_definable_base B)
  intro y
  rw [rvUnitValue_realize]
  constructor
  · rintro ⟨hy, he⟩
    exact (gammaPullback_mem_codeValue_iff {1} _ hy).mpr he
  · intro hy
    have hn : NonzeroRV (y 0) := ⟨hy.1, hy.2.1⟩
    exact ⟨hn, (gammaPullback_mem_codeValue_iff {1} _ hn).mp hy⟩

end SeparationChartFormula

namespace SeparationCollisionFormulas

open SeparationChartFormula

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {B : Base (M := M)} {N : ℕ} {c : AnnularCollisionCertificate B N}
variable (P : PuiseuxAmbient) (F : SeparationCollisionFormulas c)

private def commonChart (j : c.generators) :
    SeparationChartFormula (Fin F.parameterCount) j.val.2.arity j.val.1 :=
  (F.chart j).renameParameters (F.chartVariables j)

private theorem commonChart_describes (p : Fin F.parameterCount → M) (hdesc : F.Describes p)
    (j : c.generators) : SeparationChartFormula.Describes j.val.2 (F.commonChart j) p :=
  (describes_renameParameters _ _ _ _).mpr (hdesc.2.2 j)

private theorem realization_commonChart_describes {q : Fin F.parameterCount → P.N}
    (R : F.Realization P q) (j : c.generators) :
    SeparationChartFormula.Describes (R.chart j) ((R.arity_eq j) ▸ F.commonChart j) q := by
  have hcast {m m' k : ℕ} (e : m = m') (C : SeparationChartFormula (Fin (F.chartParameterCount j)) m k) :
      (e ▸ C.renameParameters (F.chartVariables j)) = (e ▸ C).renameParameters (F.chartVariables j) := by
    subst m'
    rfl
  unfold commonChart
  rw [hcast]
  exact (describes_renameParameters _ _ _ _).mpr (R.chart_described j)

private theorem realization_canonical_class {q : Fin F.parameterCount → P.N}
    (R : F.Realization P q) (j : c.generators)
    (A : RVBoundedCharts.BoundedChart (puiseuxLaurentBase P) j.val.1) (e : j.val.2.arity = A.arity)
    (C : SeparationChartFormula (Fin F.parameterCount) j.val.2.arity j.val.1)
    (hA : SeparationChartFormula.Describes A (e ▸ C) q)
    (h : ((F.commonChart j).agree C).Realize q) :
    R.chartClass j = annularFreeQuotient (puiseuxLaurentBase P) (RVBoundedRing.symbol A) := by
  exact class_eq_of_agree (R.chart j) A (R.arity_eq j) e _ _ q
    (F.realization_commonChart_describes P R j) hA h

/-- A first-order guard identifies the realized point, torus and two weighted singleton classes. -/
theorem encode_distinguished (p : Fin F.parameterCount → M) (hdesc : F.Describes p) :
    ∃ guard : LRV.Formula (Fin F.parameterCount), guard.Realize p ∧
      ∀ (q : Fin F.parameterCount → P.N), guard.Realize q →
      ∀ R : F.Realization P q,
        R.chartClass ⟨_, c.point_mem⟩ =
          annularFreeQuotient (puiseuxLaurentBase P)
            (FreeCommRing.of (annularPointGenerator (puiseuxLaurentBase P))) ∧
        R.chartClass ⟨_, c.torus_mem⟩ =
          annularFreeQuotient (puiseuxLaurentBase P)
            (FreeCommRing.of (annularTorusGenerator (puiseuxLaurentBase P))) ∧
        R.chartClass ⟨_, c.left_mem⟩ = annularWeight (puiseuxLaurentBase P) R.leftNamed ∧
        R.chartClass ⟨_, c.right_mem⟩ = annularWeight (puiseuxLaurentBase P) R.rightNamed := by
  let ip : c.generators := ⟨_, c.point_mem⟩
  let it : c.generators := ⟨_, c.torus_mem⟩
  let il : c.generators := ⟨_, c.left_mem⟩
  let ir : c.generators := ⟨_, c.right_mem⟩
  let WL := F.leftWeight.relabel (Sum.map F.weightVariables id)
  let WR := F.rightWeight.relabel (Sum.map F.weightVariables id)
  let L := weightedPointFormula WL
  let U := weightedPointFormula WR
  refine ⟨(F.commonChart ip).agree residuePoint ⊓ (F.commonChart it).agree residueTorus ⊓
    (F.commonChart il).agree L ⊓ (F.commonChart ir).agree U, ?_, ?_⟩
  · simp only [Formula.realize_inf]
    refine ⟨⟨⟨agree_of_describes _ _ _ _ (F.commonChart_describes p hdesc ip)
      (describes_residuePoint B p),
      agree_of_describes _ _ _ _ (F.commonChart_describes p hdesc it)
        (describes_residueTorus B p)⟩, ?_⟩, ?_⟩
    · apply agree_of_describes _ _ _ _ (F.commonChart_describes p hdesc il)
      apply describes_weightedPointFormula B c.leftNamed
      simpa only [WL, Formula.realize_relabel, sum_elim_map_parameters] using hdesc.1
    · apply agree_of_describes _ _ _ _ (F.commonChart_describes p hdesc ir)
      apply describes_weightedPointFormula B c.rightNamed
      simpa only [WR, Formula.realize_relabel, sum_elim_map_parameters] using hdesc.2.1
  · intro q h R
    simp only [Formula.realize_inf] at h
    obtain ⟨⟨⟨hp, ht⟩, hl⟩, hr⟩ := h
    let B' := puiseuxLaurentBase P
    refine ⟨F.realization_canonical_class P R ip (annularPointGenerator B').2 rfl _
      (describes_residuePoint B' q) hp,
      F.realization_canonical_class P R it (annularTorusGenerator B').2 rfl _
        (describes_residueTorus B' q) ht, ?_, ?_⟩
    · apply F.realization_canonical_class P R il (annularWeightGenerator B' R.leftNamed).2 rfl L _ hl
      apply describes_weightedPointFormula B' R.leftNamed
      simpa only [WL, Formula.realize_relabel, sum_elim_map_parameters] using R.leftFibre
    · apply F.realization_canonical_class P R ir (annularWeightGenerator B' R.rightNamed).2 rfl U _ hr
      apply describes_weightedPointFormula B' R.rightNamed
      simpa only [WR, Formula.realize_relabel, sum_elim_map_parameters] using R.rightFibre

end SeparationCollisionFormulas

namespace SeparationChartFamily

open SeparationChartFormula

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {B : Base (M := M)} {I : Type} {S : Finset (RVBoundedRing.Generator B)}

/-- A ring-unit relation is recognized by the description of the empty-coordinate singleton. -/
theorem encode_unit (C : SeparationChartFamily S I) (P : PuiseuxAmbient) (T : Setting M)
    (p : I → M) (hd : C.Describes p)
    (hm : (⟨0, RVBoundedRing.unit B⟩ : RVBoundedRing.Generator B) ∈ S) :
    C.Encodes P T p (RVBoundedRing.symbol (RVBoundedRing.unit B) - 1) := by
  let j : S := ⟨_, hm⟩
  let guard := (C j).agree unitFormula
  refine ⟨0, guard.relabel Sum.inl, Fin.elim0, fun i => i.elim0, ?_, ?_⟩
  · rw [Formula.realize_relabel, Sum.elim_comp_inl]
    exact agree_of_describes _ _ _ _ (hd j) (describes_unitFormula B p)
  · intro q b _ _ h R
    rw [Formula.realize_relabel, Sum.elim_comp_inl] at h
    let A := RVBoundedRing.unit (puiseuxLaurentBase P)
    have he := class_eq_of_agree (R.chart j) A (R.arity_eq j) rfl _ _ q (R.described j)
      (describes_unitFormula _ q) h
    rw [map_sub, map_one, R.evaluation_symbol _ hm]
    change R.chartClass j - 1 = 0
    rw [sub_eq_zero]
    change annularFreeQuotient _ (RVBoundedRing.symbol (R.chart j)) = 1
    rw [he]
    change RelativeAnnularQuotient.quotient _ (RVBoundedRing.objectClass A) = 1
    rw [RVBoundedRing.objectClass_unit, map_one]

end SeparationChartFamily

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.SeparationChartFormula.agree_of_describes
#print axioms FourierSection5.Bdd.SeparationChartFormula.class_eq_of_agree
#print axioms FourierSection5.Bdd.SeparationChartFormula.describes_weightedPointFormula
#print axioms FourierSection5.Bdd.SeparationChartFamily.encode_unit
#print axioms FourierSection5.Bdd.SeparationCollisionFormulas.encode_distinguished
