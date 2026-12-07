import FourierSection5.QuestionCSeparationEncodeSpecial

/-! First-order descriptions of elementary annular outputs. -/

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

namespace SeparationAnnularOutput

variable {M : Type} [LRV.Structure M]
variable {I J K : Type} {m k : ℕ}

private def rvOne : LRV.Term I := .func Fn.rvOne Fin.elim0
private def rvZero : LRV.Term I := .func Fn.rvZero Fin.elim0

private theorem rvOne_realize (p : I → M) : (rvOne : LRV.Term I).realize p = iRVOne := by
  rw [rvOne, Term.realize_func]
  exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (Subsingleton.elim _ _)

private theorem rvZero_realize (p : I → M) : (rvZero : LRV.Term I).realize p = iRVZero := by
  rw [rvZero, Term.realize_func]
  exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)

private def rvLe (r s : LRV.Term I) : LRV.Formula I :=
  Relations.formula₂ (L := LRV) Rel.rvLe r s

private theorem rvLe_realize (r s : LRV.Term I) (p : I → M) :
    (rvLe r s).Realize p ↔ iLe (r.realize p) (s.realize p) := by
  simp only [rvLe, Formula.realize_rel₂, iLe]

private def rvMul (r s : LRV.Term I) : LRV.Term I := .func Fn.rvMul ![r, s]

private theorem rvMul_realize (r s : LRV.Term I) (p : I → M) :
    (rvMul r s).realize p = iRVMul (r.realize p) (s.realize p) := by
  rw [rvMul, Term.realize_func]
  apply congrArg (Structure.funMap (L := LRV) Fn.rvMul)
  funext i
  fin_cases i <;> rfl

private def nonzero (i : I) : LRV.Formula I :=
  Relations.formula₁ (L := LRV) Rel.memRV (.var i) ⊓ ((Term.var i).equal rvZero).not

private theorem nonzero_realize (i : I) (p : I → M) :
    (nonzero i).Realize p ↔ NonzeroRV (p i) := by
  simp only [nonzero, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, rvZero_realize, NonzeroRV, iRV]

private def input (φ : LRV.Formula (I ⊕ J)) (f : J → K) : LRV.Formula (I ⊕ K) :=
  φ.relabel (Sum.map id f)

private theorem input_realize (φ : LRV.Formula (I ⊕ J)) (f : J → K) (p : I → M) (x : K → M) :
    (input φ f).Realize (Sum.elim p x) ↔ φ.Realize (Sum.elim p (x ∘ f)) := by
  rw [input, Formula.realize_relabel]
  exact iff_of_eq (congrArg φ.Realize (by funext i; cases i <;> rfl))

private def existsOutput (φ : LRV.Formula (I ⊕ (J ⊕ K))) [Finite K] : LRV.Formula (I ⊕ J) :=
  (φ.relabel (Equiv.sumAssoc I J K).symm).iExs K

private theorem existsOutput_realize [Finite K] (φ : LRV.Formula (I ⊕ (J ⊕ K)))
    (p : I → M) (x : J → M) :
    (existsOutput φ).Realize (Sum.elim p x) ↔
      ∃ y : K → M, φ.Realize (Sum.elim p (Sum.elim x y)) := by
  simp only [existsOutput, Formula.realize_iExs, Formula.realize_relabel]
  refine exists_congr fun y => iff_of_eq (congrArg φ.Realize ?_)
  funext i
  rcases i with i | (i | i) <;> rfl

private def eqTuple {J : Type} {k : ℕ} (f g : Fin k → LRV.Term J) : LRV.Formula J :=
  Formula.iInf (fun i => (f i).equal (g i))

private theorem eqTuple_realize {J : Type} {k : ℕ} (f g : Fin k → LRV.Term J) (p : J → M) :
    (eqTuple f g).Realize p ↔ (fun i => (f i).realize p) = fun i => (g i).realize p := by
  simp only [eqTuple, Formula.realize_iInf, Formula.realize_equal, funext_iff]

private def pieceCoordinate {a : ℕ} (C : SeparationChartFormula I m k) (j : Fin k)
    (x : Fin m → Fin a) (s : Fin a) : LRV.Formula (I ⊕ (Fin a ⊕ Fin k)) :=
  let raw (i : Fin a) : (Fin a ⊕ Fin k) ⊕ Fin k := .inl (.inl i)
  let old (i : Fin k) : (Fin a ⊕ Fin k) ⊕ Fin k := .inr i
  let new (i : Fin k) : (Fin a ⊕ Fin k) ⊕ Fin k := .inl (.inr i)
  let eq := eqTuple
    (fun i => if i = j then rvMul (.var (.inr (raw s))) (.var (.inr (old i))) else .var (.inr (old i)))
    (fun i => .var (.inr (new i)))
  existsOutput (input C.coordinate (Sum.elim (raw ∘ x) old) ⊓ eq)

variable [M ⊨ Axioms.ACVF]

private theorem pieceCoordinate_realize {B : Base (M := M)} {a : ℕ}
    (A : RVBoundedCharts.BoundedChart B k) (C : SeparationChartFormula I A.arity k)
    (p : I → M) (h : C.Describes A p) (j : Fin k)
    (x : Fin A.arity → Fin a) (s : Fin a) (w : Fin a → M) (y : Fin k → M) :
    (pieceCoordinate C j x s).Realize (Sum.elim p (Sum.elim w y)) ↔
      w ∘ x ∈ A.domain ∧ AnnularBlowup.blownCoordinate A.toChart j (w ∘ x) (w s) = y := by
  simp only [pieceCoordinate, existsOutput_realize, Formula.realize_inf, input_realize,
    eqTuple_realize]
  have he (z : Fin k → M) :
      Sum.elim (Sum.elim w y) z ∘ Sum.elim ((fun i : Fin a => Sum.inl (Sum.inl i)) ∘ x) Sum.inr =
        Sum.elim (w ∘ x) z := by
    funext i
    cases i <;> rfl
  simp only [he, h.2.1]
  have heq (z : Fin k → M) :
      (fun i : Fin k =>
        (if i = j then rvMul (Term.var (.inr (.inl (.inl s)))) (Term.var (.inr (.inr i)))
          else Term.var (.inr (.inr i))).realize (Sum.elim p (Sum.elim (Sum.elim w y) z))) =
        Function.update z j (iRVMul (w s) (z j)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [ite_true, rvMul_realize, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
        Function.update_self]
    · simp only [hi, ite_false, Term.realize_var, Sum.elim_inr, Function.update_of_ne hi]
  simp only [heq, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨z, ⟨hd, rfl⟩, he⟩
    exact ⟨hd, he⟩
  · rintro ⟨hd, he⟩
    exact ⟨A.coordinate (w ∘ x), ⟨hd, rfl⟩, he⟩

private def pieceFormula {a : ℕ} (C : SeparationChartFormula I m k) (j : Fin k)
    (D : LRV.Formula (I ⊕ Fin a)) (x : Fin m → Fin a) (s : Fin a) :
    SeparationChartFormula I a k where
  domain := D
  coordinate := input D Sum.inl ⊓ pieceCoordinate C j x s
  volume := input D Sum.inl ⊓ input C.volume (Sum.map x id)
  fibreBound := 0

private theorem pieceFormula_describes {B : Base (M := M)}
    (A : RVBoundedCharts.BoundedChart B k) (C : SeparationChartFormula I A.arity k)
    (p : I → M) (h : C.Describes A p) (j : Fin k)
    (E : RVBoundedCharts.BoundedChart B k)
    (D : LRV.Formula (I ⊕ Fin E.arity)) (x : Fin A.arity → Fin E.arity) (s : Fin E.arity)
    (hD : ∀ w, D.Realize (Sum.elim p w) ↔ w ∈ E.domain)
    (hx : ∀ w ∈ E.domain, w ∘ x ∈ A.domain)
    (hc : ∀ w, E.coordinate w = AnnularBlowup.blownCoordinate A.toChart j (w ∘ x) (w s))
    (hv : ∀ w, E.volume w = A.volume (w ∘ x)) :
    (pieceFormula C j D x s).Describes E p := by
  refine ⟨hD, fun w y => ?_, fun w t => ?_⟩
  · simp only [pieceFormula, Formula.realize_inf, input_realize, Sum.elim_comp_inl,
      hD, pieceCoordinate_realize A C p h, hc]
    exact and_congr_right fun hw => and_iff_right (hx w hw)
  · rw [pieceFormula, Formula.realize_inf, input_realize, input_realize, Sum.elim_comp_inl, hD]
    have he : Sum.elim w (fun _ : Unit => t) ∘ Sum.map x id =
        Sum.elim (w ∘ x) (fun _ : Unit => t) := by
      funext i
      cases i <;> rfl
    rw [he, h.2.2, hv]
    exact and_congr_right fun hw => and_iff_right (hx w hw)

private def endpointFormula (C : SeparationChartFormula I m k)
    (F : LRV.Formula (I ⊕ (Fin m ⊕ Fin 1))) (j : Fin k) : SeparationChartFormula I (1 + m) k :=
  pieceFormula C j
    (input F (Sum.elim (headIndex 1 m) (tailIndex 1 m))) (headIndex 1 m) (tailIndex 1 m 0)

private def shellFormula (C : SeparationChartFormula I m k)
    (F : LRV.Formula (I ⊕ (Fin m ⊕ Fin 1))) (j : Fin k) :
    SeparationChartFormula I (1 + (1 + m)) k :=
  let head := headIndex 1 (1 + m)
  let g := Sum.elim (head ∘ headIndex 1 m) (head ∘ tailIndex 1 m)
  let stop : I ⊕ Fin (1 + (1 + m)) := .inr (tailIndex 1 (1 + m) 0)
  let aperture : I ⊕ Fin (1 + (1 + m)) := .inr (head (tailIndex 1 m 0))
  let D := input F g ⊓ nonzero stop ⊓ (rvLe (.var stop) rvOne).not ⊓ rvLe (.var stop) (.var aperture)
  pieceFormula C j D (head ∘ headIndex 1 m) (tailIndex 1 (1 + m) 0)

private theorem one_value : codeValue (iRVOne : M) = 1 := by
  let c : Code (M := M) := ⟨1, by rw [RVOperations.one_val]; exact RVCalc.rv_one_ne_zero inferInstance⟩
  have hc : raw c = (iRVOne : M) := RVOperations.one_val
  rw [← hc, codeValue_raw]
  exact Subtype.ext RVOperations.vrv_one

private theorem one_nonzero : NonzeroRV (iRVOne : M) :=
  ⟨rv_one_mem inferInstance, RVCalc.rv_one_ne_zero inferInstance⟩

private theorem endpoint_describes {B : Base (M := M)} {k : ℕ}
    (D : RelativeAnnularGenerators.AnnularDatum B k)
    (C : SeparationChartFormula I D.chart.arity (1 + k)) (p : I → M)
    (hC : C.Describes D.source p)
    (F : LRV.Formula (I ⊕ (Fin D.chart.arity ⊕ Fin 1)))
    (hF : ∀ x a, F.Realize (Sum.elim p (Sum.elim x a)) ↔
      x ∈ D.chart.domain ∧ D.aperture.aperture x = a 0) :
    (endpointFormula C F D.coordinate).Describes
      (BlowupRelation.endpointBounded D.chart D.coordinate D.finite D.aperture D.bounded) p := by
  apply pieceFormula_describes D.source C p hC
  · intro w
    rw [input_realize]
    have he : w ∘ Sum.elim (headIndex 1 D.chart.arity) (tailIndex 1 D.chart.arity) =
        Sum.elim (w ∘ headIndex 1 D.chart.arity) (w ∘ tailIndex 1 D.chart.arity) := by
      funext i
      cases i <;> rfl
    rw [he, hF]
    change (_ ∧ _) ↔ _ ∧ ![D.aperture.aperture (w ∘ headIndex 1 D.chart.arity)] =
      w ∘ tailIndex 1 D.chart.arity
    exact and_congr_right fun _ =>
      ⟨fun h => funext fun i => Fin.cases h (fun j => j.elim0) i, fun h => congrFun h 0⟩
  · exact fun w hw => hw.1
  · exact fun _ => rfl
  · exact fun _ => rfl

private theorem shell_describes {B : Base (M := M)} {k : ℕ}
    (D : RelativeAnnularGenerators.AnnularDatum B k)
    (C : SeparationChartFormula I D.chart.arity (1 + k)) (p : I → M)
    (hC : C.Describes D.source p)
    (F : LRV.Formula (I ⊕ (Fin D.chart.arity ⊕ Fin 1)))
    (hF : ∀ x a, F.Realize (Sum.elim p (Sum.elim x a)) ↔
      x ∈ D.chart.domain ∧ D.aperture.aperture x = a 0) :
    (shellFormula C F D.coordinate).Describes
      (BlowupRelation.shellBounded D.chart D.coordinate D.finite D.aperture D.bounded) p := by
  apply pieceFormula_describes D.source C p hC
  · intro w
    simp only [Formula.realize_inf, input_realize, nonzero_realize, Formula.realize_not,
      rvLe_realize, Term.realize_var, rvOne_realize, Sum.elim_inr]
    let u := w ∘ headIndex 1 (1 + D.chart.arity)
    let z := w ∘ tailIndex 1 (1 + D.chart.arity)
    have he : w ∘ Sum.elim (headIndex 1 (1 + D.chart.arity) ∘ headIndex 1 D.chart.arity)
        (headIndex 1 (1 + D.chart.arity) ∘ tailIndex 1 D.chart.arity) =
        Sum.elim (u ∘ headIndex 1 D.chart.arity) (u ∘ tailIndex 1 D.chart.arity) := by
      funext i
      cases i <;> rfl
    rw [he, hF]
    have hgraph :
        (u ∘ headIndex 1 D.chart.arity ∈ D.chart.domain ∧
          D.aperture.aperture (u ∘ headIndex 1 D.chart.arity) = (u ∘ tailIndex 1 D.chart.arity) 0) ↔
          u ∈ (BlowupChart.graphChart D.chart D.aperture).domain := by
      change (_ ∧ _) ↔ _ ∧ ![D.aperture.aperture (u ∘ headIndex 1 D.chart.arity)] =
        u ∘ tailIndex 1 D.chart.arity
      exact and_congr_right fun _ =>
        ⟨fun h => funext fun i => Fin.cases h (fun j => j.elim0) i, fun h => congrFun h 0⟩
    rw [hgraph]
    change (((u ∈ (BlowupChart.graphChart D.chart D.aperture).domain ∧ NonzeroRV (z 0)) ∧
      ¬iLe (z 0) iRVOne) ∧ iLe (z 0) (u (BlowupChart.aIdx D.chart))) ↔
      w ∈ BlowupChart.shellDomain D.chart D.aperture
    have hmem := VariableApertureRayCancellation.annularChart_join_iff
      (BlowupChart.graphChart D.chart D.aperture) (BlowupChart.aIdx D.chart)
      (BlowupChart.graph_aperture_nonzero D.chart D.aperture) u z
    change join 1 (1 + D.chart.arity) u z ∈ BlowupChart.shellDomain D.chart D.aperture ↔ _ at hmem
    rw [show join 1 (1 + D.chart.arity) u z = w from join_reconstruct _ _ _] at hmem
    rw [hmem]
    have hproper : Proper z ↔ NonzeroRV (z 0) :=
      ⟨fun h => h 0, fun h i => Fin.cases h (fun j => j.elim0) i⟩
    rw [hproper]
    constructor
    · rintro ⟨⟨⟨hu, hz⟩, hlo⟩, hhi⟩
      have hlo' : 1 < codeValue (z 0) := lt_of_not_ge (fun h =>
        hlo ((original_le_codeValue_iff _ _ hz one_nonzero).mpr (by rwa [one_value])))
      exact ⟨hu, hz, hlo', (original_le_codeValue_iff _ _ hz
        (BlowupChart.graph_aperture_nonzero D.chart D.aperture _ hu)).mp hhi⟩
    · rintro ⟨hu, hz, hlo, hhi⟩
      refine ⟨⟨⟨hu, hz⟩, fun h => not_le_of_gt hlo ?_⟩,
        (original_le_codeValue_iff _ _ hz
          (BlowupChart.graph_aperture_nonzero D.chart D.aperture _ hu)).mpr hhi⟩
      simpa only [one_value] using (original_le_codeValue_iff _ _ hz one_nonzero).mp h
  · exact fun w hw => (BlowupChart.shell_points D.chart D.aperture hw).1
  · exact fun _ => rfl
  · exact fun _ => rfl

private def leftIdx (a b : ℕ) (i : Fin a) : Fin (b + (a + 1)) :=
  headIndex b (a + 1) (tailIndex a 1 i)

private def rightIdx (a b : ℕ) : Fin b → Fin (b + (a + 1)) := tailIndex b (a + 1)

private def tagFormula (a b : ℕ) (left : Bool) : LRV.Formula (I ⊕ Fin (b + (a + 1))) :=
  let tag := (Term.var (.inr (0 : Fin (b + (a + 1))))).equal (if left then rvZero else rvOne)
  let pad := if left then
    eqTuple (fun i => .var (.inr (rightIdx a b i))) (fun _ => rvZero)
  else eqTuple (fun i => .var (.inr (leftIdx a b i))) (fun _ => rvZero)
  tag ⊓ pad

private def taggedFormula {a b : ℕ} (C : SeparationChartFormula I a k)
    (E : SeparationChartFormula I b k) : SeparationChartFormula I (b + (a + 1)) k :=
  let branch {n L : Type} (flag : Bool) (ix : n → Fin (b + (a + 1)))
      (F : LRV.Formula (I ⊕ (n ⊕ L))) : LRV.Formula (I ⊕ (Fin (b + (a + 1)) ⊕ L)) :=
    input (tagFormula a b flag) Sum.inl ⊓ input F (Sum.map ix id)
  ⟨(tagFormula a b true ⊓ input C.domain (leftIdx a b)) ⊔
      (tagFormula a b false ⊓ input E.domain (rightIdx a b)),
    branch true (leftIdx a b) C.coordinate ⊔ branch false (rightIdx a b) E.coordinate,
    branch true (leftIdx a b) C.volume ⊔ branch false (rightIdx a b) E.volume, 0⟩

private theorem left_domain {B : Base (M := M)} (A E : RVMeasuredCharts.Chart B k)
    (p : I → M) (w : Fin (E.arity + (A.arity + 1)) → M) :
    w ∈ (RVTaggedCoproduct.leftData A E).domain ↔
      (tagFormula A.arity E.arity true).Realize (Sum.elim p w) ∧
        w ∘ leftIdx A.arity E.arity ∈ A.domain := by
  rw [RVTaggedCoproduct.leftData, RVNamedTuples.castGrade_domain]
  change ((_ ∧ _) ∧ _) ↔ _
  simp only [tagFormula, Formula.realize_inf, Formula.realize_equal, Term.realize_var, ite_true,
    eqTuple_realize, Sum.elim_inr, rvZero_realize]
  change ((w ∘ headIndex E.arity (A.arity + 1) ∘ headIndex A.arity 1 = ![iRVZero] ∧
      w ∘ leftIdx A.arity E.arity ∈ A.domain) ∧
      w ∘ rightIdx A.arity E.arity = fun _ => iRVZero) ↔ _
  have htag : w ∘ headIndex E.arity (A.arity + 1) ∘ headIndex A.arity 1 = ![iRVZero] ↔
      w 0 = iRVZero :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => Fin.cases h (fun j => j.elim0) i⟩
  rw [htag]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

private theorem right_domain {B : Base (M := M)} (A E : RVMeasuredCharts.Chart B k)
    (p : I → M) (w : Fin (E.arity + (A.arity + 1)) → M) :
    w ∈ (RVTaggedCoproduct.rightData A E).domain ↔
      (tagFormula A.arity E.arity false).Realize (Sum.elim p w) ∧
        w ∘ rightIdx A.arity E.arity ∈ E.domain := by
  change ((_ ∧ _) ∧ _) ↔ _
  simp only [tagFormula, Formula.realize_inf, Formula.realize_equal, Term.realize_var, ite_false,
    Bool.false_eq_true, eqTuple_realize, Sum.elim_inr, rvZero_realize, rvOne_realize]
  change ((w ∘ headIndex E.arity (A.arity + 1) ∘ headIndex A.arity 1 = ![iRVOne] ∧
      w ∘ leftIdx A.arity E.arity = (fun _ => iRVZero)) ∧
      w ∘ rightIdx A.arity E.arity ∈ E.domain) ↔ _
  have htag : w ∘ headIndex E.arity (A.arity + 1) ∘ headIndex A.arity 1 = ![iRVOne] ↔
      w 0 = iRVOne :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => Fin.cases h (fun j => j.elim0) i⟩
  rw [htag]
  rfl

private theorem cast_coordinate {B : Base (M := M)} {a k l : ℕ}
    (e : k = l) (D : RVChartDisjointUnion.Data B a k) (w : Fin a → M) :
    (RVNamedTuples.castGrade e D).coordinate w = D.coordinate w ∘ Fin.cast e.symm := by
  subst l
  rfl

private theorem cast_volume {B : Base (M := M)} {a k l : ℕ}
    (e : k = l) (D : RVChartDisjointUnion.Data B a k) (w : Fin a → M) :
    (RVNamedTuples.castGrade e D).volume w = D.volume w := by
  subst l
  rfl

private theorem left_coordinate {B : Base (M := M)} (A E : RVMeasuredCharts.Chart B k)
    (w : Fin (E.arity + (A.arity + 1)) → M) :
    (RVTaggedCoproduct.leftData A E).coordinate w = A.coordinate (w ∘ leftIdx A.arity E.arity) := by
  rw [RVTaggedCoproduct.leftData, cast_coordinate]
  funext i
  have hi : Fin.cast (Nat.zero_add k).symm i = headIndex 0 k i :=
    Fin.ext (FiniteTupleBlocks.headIndex_val 0 k i).symm
  change join 0 k ((RVMeasuredProduct.product (RVNamedTuples.tagZero B) A).coordinate
    (w ∘ headIndex E.arity (A.arity + 1))) Fin.elim0 (Fin.cast _ i) = _
  rw [hi, join_head]
  rfl

private theorem right_coordinate {B : Base (M := M)} (A E : RVMeasuredCharts.Chart B k)
    (w : Fin (E.arity + (A.arity + 1)) → M) :
    (RVTaggedCoproduct.rightData A E).coordinate w = E.coordinate (w ∘ rightIdx A.arity E.arity) :=
  rfl

private theorem left_volume {B : Base (M := M)} (A E : RVMeasuredCharts.Chart B k)
    (w : Fin (E.arity + (A.arity + 1)) → M) :
    (RVTaggedCoproduct.leftData A E).volume w = A.volume (w ∘ leftIdx A.arity E.arity) := by
  rw [RVTaggedCoproduct.leftData, cast_volume]
  change 1 * A.volume (w ∘ leftIdx A.arity E.arity) * 1 = _
  rw [one_mul, mul_one]

private theorem right_volume {B : Base (M := M)} (A E : RVMeasuredCharts.Chart B k)
    (w : Fin (E.arity + (A.arity + 1)) → M) :
    (RVTaggedCoproduct.rightData A E).volume w = E.volume (w ∘ rightIdx A.arity E.arity) := by
  change 1 * 1 * E.volume (w ∘ rightIdx A.arity E.arity) = _
  rw [one_mul, one_mul]

private theorem tagged_describes {B : Base (M := M)} (A E : RVBoundedCharts.BoundedChart B k)
    (C : SeparationChartFormula I A.arity k) (D : SeparationChartFormula I E.arity k)
    (p : I → M) (hC : C.Describes A p) (hD : D.Describes E p) :
    (taggedFormula C D).Describes (RVTaggedCoproductProperties.boundedCoproduct A E) p := by
  let a := RVTaggedCoproduct.leftData A.toChart E.toChart
  let b := RVTaggedCoproduct.rightData A.toChart E.toChart
  let hd := RVTaggedCoproduct.tagged_disjoint A.toChart E.toChart
  have hbranch {L : Type} (w : Fin (E.arity + (A.arity + 1)) → M) (y : L → M)
      {r : ℕ} (ix : Fin r → Fin (E.arity + (A.arity + 1))) :
      Sum.elim w y ∘ Sum.map ix id = Sum.elim (w ∘ ix) y := by
    funext i
    cases i <;> rfl
  refine ⟨fun w => ?_, fun w y => ?_, fun w t => ?_⟩
  · change _ ↔ w ∈ a.domain ∪ b.domain
    simp only [taggedFormula, Formula.realize_sup, Formula.realize_inf, input_realize, hC.1, hD.1,
      Set.mem_union, a, b, left_domain _ _ p, right_domain _ _ p]
  · change _ ↔ w ∈ a.domain ∪ b.domain ∧
      RVChartDisjointUnion.piecewise a.domain a.coordinate b.coordinate w = y
    simp only [taggedFormula, Formula.realize_sup, Formula.realize_inf, input_realize,
      Sum.elim_comp_inl, hbranch, hC.2.1, hD.2.1, Set.mem_union]
    rw [← left_coordinate A.toChart E.toChart, ← right_coordinate A.toChart E.toChart]
    simp only [← and_assoc, ← left_domain A.toChart E.toChart p, ← right_domain A.toChart E.toChart p]
    change (w ∈ a.domain ∧ a.coordinate w = y ∨ w ∈ b.domain ∧ b.coordinate w = y) ↔ _
    by_cases h : w ∈ a.domain
    · have h' : w ∉ b.domain := fun hb => Set.disjoint_left.mp hd h hb
      simp [RVChartDisjointUnion.piecewise, h, h']
    · simp [RVChartDisjointUnion.piecewise, h]
  · change _ ↔ w ∈ a.domain ∪ b.domain ∧ NonzeroRV t ∧
      codeValue t = RVChartDisjointUnion.piecewise a.domain a.volume b.volume w
    simp only [taggedFormula, Formula.realize_sup, Formula.realize_inf, input_realize,
      Sum.elim_comp_inl, hbranch, hC.2.2, hD.2.2, Set.mem_union]
    rw [← left_volume A.toChart E.toChart, ← right_volume A.toChart E.toChart]
    simp only [← and_assoc, ← left_domain A.toChart E.toChart p, ← right_domain A.toChart E.toChart p]
    change ((w ∈ a.domain ∧ NonzeroRV t) ∧ codeValue t = a.volume w ∨
      (w ∈ b.domain ∧ NonzeroRV t) ∧ codeValue t = b.volume w) ↔ _
    by_cases h : w ∈ a.domain
    · have h' : w ∉ b.domain := fun hb => Set.disjoint_left.mp hd h hb
      simp [RVChartDisjointUnion.piecewise, h, h']
    · simp [RVChartDisjointUnion.piecewise, h, and_assoc]

/-- Formulas for the domain and graphs of a tagged annular output. -/
def formula {k : ℕ} (C : SeparationChartFormula I m (1 + k))
    (F : LRV.Formula (I ⊕ (Fin m ⊕ Fin 1))) (j : Fin (1 + k)) :
    SeparationChartFormula I ((1 + m) + ((1 + (1 + m)) + 1)) (1 + k) :=
  taggedFormula (shellFormula C F j) (endpointFormula C F j)

/-- The annular output construction respects its description by source and aperture formulas. -/
theorem formula_describes {B : Base (M := M)} {k : ℕ}
    (D : RelativeAnnularGenerators.AnnularDatum B k)
    (C : SeparationChartFormula I D.chart.arity (1 + k)) (p : I → M)
    (hC : C.Describes D.source p)
    (F : LRV.Formula (I ⊕ (Fin D.chart.arity ⊕ Fin 1)))
    (hF : ∀ x a, F.Realize (Sum.elim p (Sum.elim x a)) ↔
      x ∈ D.chart.domain ∧ D.aperture.aperture x = a 0) :
    (formula C F D.coordinate).Describes D.annularObject p :=
  tagged_describes _ _ _ _ p (shell_describes D C p hC F hF) (endpoint_describes D C p hC F hF)

private abbrev extend {J : Type} (C : SeparationChartFormula I m k) :
    SeparationChartFormula (I ⊕ J) m k :=
  C.renameParameters Sum.inl

private theorem extend_describes {J : Type} {B : Base (M := M)} (A : RVBoundedCharts.BoundedChart B k)
    (C : SeparationChartFormula I A.arity k) (p : I ⊕ J → M)
    (h : C.Describes A (p ∘ Sum.inl)) : (extend C).Describes A p :=
  (SeparationChartFormula.describes_renameParameters A C Sum.inl p).mpr h

private theorem annular_quotient_eq {B : Base (M := M)} {k : ℕ}
    (D : RelativeAnnularGenerators.AnnularDatum B k) :
    annularFreeQuotient B (RVBoundedRing.symbol D.annularObject) =
      annularFreeQuotient B (RVBoundedRing.symbol D.source) := by
  have h : (RelativeAnnularQuotient.quotient B) D.generator = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (RelativeAnnularGenerators.generator_mem_ideal D)
  rw [RelativeAnnularGenerators.AnnularDatum.generator, map_sub] at h
  exact sub_eq_zero.mp h

private theorem decode {J : Type} {m k : ℕ} (P : PuiseuxAmbient)
    (C : SeparationChartFormula I m (1 + k))
    (E : SeparationChartFormula I ((1 + m) + ((1 + (1 + m)) + 1)) (1 + k))
    (j : Fin (1 + k)) (N : ℕ) (F : LRV.Formula ((I ⊕ J) ⊕ (Fin m ⊕ Fin 1)))
    (q : I ⊕ J → P.N) (hq : ∀ i, q i ∈ P.G.real)
    (hdata : (separationAnnularDataFormula N j (extend C).domain (extend C).coordinate F).Realize q)
    (houtput : ((formula (extend C) F j).agree (extend E)).Realize q)
    (A A' : RVBoundedCharts.BoundedChart (puiseuxLaurentBase P) (1 + k))
    (eC : m = A.arity) (eE : (1 + m) + ((1 + (1 + m)) + 1) = A'.arity)
    (hC : (eC ▸ C).Describes A (q ∘ Sum.inl)) (hE : (eE ▸ E).Describes A' (q ∘ Sum.inl)) :
    annularFreeQuotient (puiseuxLaurentBase P) (RVBoundedRing.symbol A') =
      annularFreeQuotient (puiseuxLaurentBase P) (RVBoundedRing.symbol A) := by
  subst m
  obtain ⟨hfinite, haperture⟩ := Formula.realize_inf.mp hdata
  have hC' := extend_describes A C q hC
  obtain ⟨τ, hτ⟩ := separation_reconstruct_aperture_of_formula P.hc A.toChart (extend C).domain F
    q hq hC'.1 haperture
  let D : RelativeAnnularGenerators.AnnularDatum (puiseuxLaurentBase P) k :=
    ⟨A.toChart, j, separation_reconstruct_inactive_finite A.toChart j N
      (extend C).coordinate q hC'.2.1 hfinite, τ, A.domain_bounded⟩
  have he {a b : ℕ} (e : a = b) (E₀ : SeparationChartFormula I a (1 + k)) :
      (e ▸ extend E₀ : SeparationChartFormula (I ⊕ J) b (1 + k)) = extend (e ▸ E₀) := by
    subst b
    rfl
  have he' : (eE ▸ extend E).Describes A' q := by
    rw [he]
    exact extend_describes A' _ q hE
  exact (SeparationChartFormula.class_eq_of_agree D.annularObject A' rfl eE _ _ q
    (formula_describes D _ q hC' F hτ) he' houtput).symm.trans (annular_quotient_eq D)

/-- One formula preserves the class identity of an annular source and its output. -/
theorem encode {k : ℕ} (T : Setting M) (P : PuiseuxAmbient)
    (D : RelativeAnnularGenerators.AnnularDatum (LiftClasses.BT T.C.base) k)
    (C : SeparationChartFormula I D.source.arity (1 + k))
    (E : SeparationChartFormula I D.annularObject.arity (1 + k))
    (p : I → M) (hC : C.Describes D.source p) (hE : E.Describes D.annularObject p) :
    ∃ (n : ℕ) (guard : LRV.Formula (I ⊕ Fin n)) (a : Fin n → M),
      (∀ i, a i ∈ qcBase T) ∧ guard.Realize (Sum.elim p a) ∧
      ∀ (q : I → P.N) (b : Fin n → P.N),
        (∀ i, q i ∈ P.G.real) → (∀ i, b i ∈ P.G.real) → guard.Realize (Sum.elim q b) →
        ∀ (A A' : RVBoundedCharts.BoundedChart (puiseuxLaurentBase P) (1 + k))
          (eC : D.source.arity = A.arity) (eE : D.annularObject.arity = A'.arity),
          (eC ▸ C).Describes A q → (eE ▸ E).Describes A' q →
            annularFreeQuotient (puiseuxLaurentBase P) (RVBoundedRing.symbol A') =
              annularFreeQuotient (puiseuxLaurentBase P) (RVBoundedRing.symbol A) := by
  obtain ⟨n, F, a, ha, hF⟩ := separation_aperture_formula_of_aperture D.chart D.aperture
  let F' := F.relabel (Sum.map Sum.inr id : _ → (I ⊕ Fin n) ⊕ _)
  have hF' (x : Fin D.chart.arity → M) (t : Fin 1 → M) :
      F'.Realize (Sum.elim (Sum.elim p a) (Sum.elim x t)) ↔
        x ∈ D.chart.domain ∧ D.aperture.aperture x = t 0 := by
    rw [show F' = _ from rfl, Formula.realize_relabel]
    have he : Sum.elim (Sum.elim p a) (Sum.elim x t) ∘ Sum.map Sum.inr id =
        Sum.elim a (Sum.elim x t) := by
      funext i
      cases i <;> rfl
    rw [he, hF]
  have hc := extend_describes D.source C (Sum.elim p a) (by simpa only [Sum.elim_comp_inl] using hC)
  have he := extend_describes D.annularObject E (Sum.elim p a) (by simpa only [Sum.elim_comp_inl] using hE)
  obtain ⟨N, hN⟩ := separation_encode_annular_data T D (extend C).domain
    (extend C).coordinate F' (Sum.elim p a) hc.1 hc.2.1 hF'
  refine ⟨n, separationAnnularDataFormula N D.coordinate (extend C).domain (extend C).coordinate F' ⊓
    (formula (extend C) F' D.coordinate).agree (extend E), a, ha, ?_, ?_⟩
  · exact Formula.realize_inf.mpr ⟨hN, SeparationChartFormula.agree_of_describes D.annularObject _ _ _
      (formula_describes D _ _ hc F' hF') he⟩
  · intro q b hq hb hg A A' eC eE hA hA'
    obtain ⟨hg₁, hg₂⟩ := Formula.realize_inf.mp hg
    exact decode P C E D.coordinate N F' (Sum.elim q b) (Sum.rec hq hb) hg₁ hg₂
      A A' eC eE hA hA'

end SeparationAnnularOutput

namespace SeparationChartFamily

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {I : Type} {k : ℕ} (T : Setting M)
variable {S : Finset (RVBoundedRing.Generator (LiftClasses.BT T.C.base))}

/-- An annular relation vanishes under the chart assignment determined by its guard. -/
theorem encode_annular (C : SeparationChartFamily S I) (P : PuiseuxAmbient)
    (p : I → M) (hd : C.Describes p)
    (D : RelativeAnnularGenerators.AnnularDatum (LiftClasses.BT T.C.base) k)
    (houtput : (⟨_, D.annularObject⟩ : RVBoundedRing.Generator (LiftClasses.BT T.C.base)) ∈ S)
    (hsource : (⟨_, D.source⟩ : RVBoundedRing.Generator (LiftClasses.BT T.C.base)) ∈ S) :
    Encodes C P T p (RVBoundedRing.symbol D.annularObject - RVBoundedRing.symbol D.source) := by
  let jo : S := ⟨⟨_, D.annularObject⟩, houtput⟩
  let js : S := ⟨⟨_, D.source⟩, hsource⟩
  obtain ⟨n, guard, a, ha, hg, hres⟩ :=
    SeparationAnnularOutput.encode T P D (C js) (C jo) p (hd js) (hd jo)
  refine ⟨n, guard, a, ha, hg, fun q b hq hb hG R => ?_⟩
  rw [map_sub, R.evaluation_symbol _ houtput, R.evaluation_symbol _ hsource]
  exact sub_eq_zero.mpr (hres q b hq hb hG (R.chart js) (R.chart jo)
    (R.arity_eq js) (R.arity_eq jo) (R.described js) (R.described jo))

end SeparationChartFamily

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.SeparationAnnularOutput.formula
#print axioms FourierSection5.Bdd.SeparationAnnularOutput.formula_describes
#print axioms FourierSection5.Bdd.SeparationAnnularOutput.encode
#print axioms FourierSection5.Bdd.SeparationChartFamily.encode_annular
