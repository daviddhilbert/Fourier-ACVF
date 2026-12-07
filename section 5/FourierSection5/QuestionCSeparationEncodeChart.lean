import FourierSection5.QuestionCSeparationEncodeFamily

/-! First-order descriptions of corrected weights and measured isomorphisms. -/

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

private def oneTerm {I : Type} : LRV.Term I := Term.func Fn.rvOne Fin.elim0

private def mulTerm {I : Type} (a b : LRV.Term I) : LRV.Term I :=
  Term.func Fn.rvMul ![a, b]

private def productTerm {I : Type} : (k : ℕ) → (Fin k → LRV.Term I) → LRV.Term I
  | 0, _ => oneTerm
  | k + 1, f => mulTerm (f 0) (productTerm k (Fin.tail f))

private def rvNonzero {I : Type} (a : LRV.Term I) : LRV.Formula I :=
  Relations.formula₁ (L := LRV) Rel.memRV a ⊓
    (a.equal (Term.func Fn.rvZero Fin.elim0)).not

private def rvValueEqual {I : Type} (a b : LRV.Term I) : LRV.Formula I :=
  Relations.formula₂ (L := LRV) Rel.rvLe a b ⊓ Relations.formula₂ (L := LRV) Rel.rvLe b a

section Realize

variable {M I : Type} [LRV.Structure M]

private theorem oneTerm_realize (p : I → M) :
    oneTerm.realize p = iRVOne := by
  rw [oneTerm, Term.realize_func]
  exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (Subsingleton.elim _ _)

private theorem mulTerm_realize (p : I → M) (a b : LRV.Term I) :
    (mulTerm a b).realize p = iRVMul (a.realize p) (b.realize p) := by
  rw [mulTerm, Term.realize_func, iRVMul]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem rvNonzero_realize (p : I → M) (a : LRV.Term I) :
    (rvNonzero a).Realize p ↔ NonzeroRV (a.realize p) := by
  have hz : (Term.func Fn.rvZero Fin.elim0 : LRV.Term I).realize p = iRVZero := by
    rw [Term.realize_func]
    exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)
  simp only [rvNonzero, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_not,
    Formula.realize_equal, hz, NonzeroRV, iRV]

variable [hM : M ⊨ Axioms.ACVF]

private theorem one_value : codeValue (iRVOne : M) = 1 := by
  let c : Code (M := M) := ⟨1, by rw [RVOperations.one_val]; exact RVCalc.rv_one_ne_zero hM⟩
  have hc : raw c = (iRVOne : M) := RVOperations.one_val
  rw [← hc, codeValue_raw]
  exact Subtype.ext RVOperations.vrv_one

private theorem productTerm_realize (p : I → M) (k : ℕ) (f : Fin k → LRV.Term I)
    (hf : ∀ i, NonzeroRV ((f i).realize p)) :
    NonzeroRV ((productTerm k f).realize p) ∧
      codeValue ((productTerm k f).realize p) = ∏ i, codeValue ((f i).realize p) := by
  induction k with
  | zero =>
    rw [productTerm, oneTerm_realize, Fin.prod_univ_zero]
    exact ⟨⟨rv_one_mem hM, RVCalc.rv_one_ne_zero hM⟩, one_value⟩
  | succ k ih =>
    obtain ⟨hn, he⟩ := ih (Fin.tail f) (fun i => hf i.succ)
    rw [productTerm, mulTerm_realize, Fin.prod_univ_succ,
      GammaGroupNames.codeValue_mul _ _ (hf 0) hn, he]
    exact ⟨BlowupChart.nonzero_mul (hf 0) hn, rfl⟩

private theorem rvValueEqual_realize (p : I → M) (a b : LRV.Term I)
    (ha : NonzeroRV (a.realize p)) (hb : NonzeroRV (b.realize p)) :
    (rvValueEqual a b).Realize p ↔ codeValue (a.realize p) = codeValue (b.realize p) := by
  simp only [rvValueEqual, Formula.realize_inf, Formula.realize_rel₂]
  change (iLe (a.realize p) (b.realize p) ∧ iLe (b.realize p) (a.realize p)) ↔ _
  rw [original_le_codeValue_iff _ _ ha hb, original_le_codeValue_iff _ _ hb ha, le_antisymm_iff]

end Realize

/-- The RV pullback of the corrected weight graph of a measured chart. -/
def weightGraph {I : Type} {m k : ℕ} (C : SeparationChartFormula I m k) :
    LRV.Formula (I ⊕ (Fin m ⊕ Unit)) :=
  let X := (I ⊕ (Fin m ⊕ Unit)) ⊕ (Fin k ⊕ Unit)
  let coord := C.coordinate.relabel (Sum.elim (Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) : _ → X)
  let vol := C.volume.relabel (Sum.elim (Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)) : _ → X)
  let w : LRV.Term X := .var (.inl (.inr (.inr ())))
  let t : LRV.Term X := .var (.inr (.inr ()))
  let y (i : Fin k) : LRV.Term X := .var (.inr (.inl i))
  ((coord ⊓ vol) ⊓ (rvNonzero w ⊓ rvValueEqual w (mulTerm t (productTerm k y)))).iExs _

private theorem weightGraph_lift {I M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {m k : ℕ} (C : SeparationChartFormula I m k) (p : I → M)
    (x : Fin m → M) (w : M) :
    C.weightGraph.Realize (Sum.elim p (Sum.elim x (fun _ => w))) ↔
      ∃ (y : Fin k → M) (t : M),
        C.coordinate.Realize (Sum.elim p (Sum.elim x y)) ∧
        C.volume.Realize (Sum.elim p (Sum.elim x (fun _ => t))) ∧
        NonzeroRV w ∧
        let q := Sum.elim (Sum.elim p (Sum.elim x (fun _ => w))) (Sum.elim y (fun _ => t))
        (rvValueEqual (.var (.inl (.inr (.inr ()))))
          (mulTerm (.var (.inr (.inr ()))) (productTerm k (fun i => .var (.inr (.inl i)))))).Realize q := by
  simp only [weightGraph, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    rvNonzero_realize, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  have hg (z : Fin k ⊕ Unit → M) :
      Sum.elim (Sum.elim p (Sum.elim x (fun _ : Unit => w))) z ∘
          Sum.elim (Sum.inl ∘ Sum.inl)
            (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) =
        Sum.elim p (Sum.elim x (z ∘ Sum.inl)) := by
    funext j
    rcases j with j | (j | j) <;> rfl
  have hv (z : Fin k ⊕ Unit → M) :
      Sum.elim (Sum.elim p (Sum.elim x (fun _ : Unit => w))) z ∘
          Sum.elim (Sum.inl ∘ Sum.inl)
            (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)) =
        Sum.elim p (Sum.elim x (fun _ : Unit => z (.inr ()))) := by
    funext j
    rcases j with j | (j | ⟨⟩) <;> rfl
  simp only [Function.comp_def] at hg hv
  simp only [Function.comp_def, hg, hv]
  constructor
  · rintro ⟨z, ⟨hc, hv⟩, hw, he⟩
    exact ⟨z ∘ Sum.inl, z (.inr ()), hc, hv, hw, by
      have hz : Sum.elim (z ∘ Sum.inl) (fun _ : Unit => z (.inr ())) = z := by
        funext j
        rcases j with j | ⟨⟩ <;> rfl
      rw [hz]
      exact he⟩
  · rintro ⟨y, t, hc, hv, hw, he⟩
    exact ⟨Sum.elim y (fun _ => t), ⟨hc, hv⟩, hw, he⟩

/-- A realization of the weight graph gives the corrected weight of the described chart. -/
theorem weightGraph_realize {I M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {B : Base (M := M)} {k : ℕ} (A : RVBoundedCharts.BoundedChart B k)
    (C : SeparationChartFormula I A.arity k) (p : I → M) (h : Describes A C p)
    (x : Fin A.arity → M) (w : M) :
    C.weightGraph.Realize (Sum.elim p (Sum.elim x (fun _ => w))) ↔
      x ∈ A.domain ∧ NonzeroRV w ∧ codeValue w = A.toChart.correctedWeight x := by
  rw [weightGraph_lift]
  have hv (y : Fin k → M) (t : M) (hc : x ∈ A.domain) (hy : A.coordinate x = y)
      (ht : NonzeroRV t) (htv : codeValue t = A.volume x) (hw : NonzeroRV w) :
      let q := Sum.elim (Sum.elim p (Sum.elim x (fun _ => w))) (Sum.elim y (fun _ => t))
      (rvValueEqual (.var (.inl (.inr (.inr ()))))
        (mulTerm (.var (.inr (.inr ()))) (productTerm k (fun i => .var (.inr (.inl i)))))).Realize q ↔
        codeValue w = A.toChart.correctedWeight x := by
    intro q
    let Y (i : Fin k) : LRV.Term ((I ⊕ (Fin A.arity ⊕ Unit)) ⊕ (Fin k ⊕ Unit)) :=
      .var (.inr (.inl i))
    obtain ⟨hn, he⟩ := productTerm_realize q k Y (fun i => by
      change NonzeroRV (y i)
      rw [← hy]
      exact A.coordinate_proper x hc i)
    have ht' : NonzeroRV ((Term.var (.inr (.inr ())) : LRV.Term _).realize q) := ht
    have hw' : NonzeroRV ((Term.var (.inl (.inr (.inr ()))) : LRV.Term _).realize q) := hw
    rw [rvValueEqual_realize _ _ _ hw' (by
      rw [mulTerm_realize]
      exact BlowupChart.nonzero_mul ht' hn),
      mulTerm_realize, GammaGroupNames.codeValue_mul _ _ ht' hn, he]
    change codeValue w = codeValue t * ∏ i, codeValue (y i) ↔ _
    rw [htv, ← hy]
    rfl
  simp only [h.2.1, h.2.2]
  constructor
  · rintro ⟨y, t, ⟨hx, hy⟩, ⟨_, ht, htv⟩, hw, he⟩
    exact ⟨hx, hw, (hv y t hx hy ht htv hw).mp he⟩
  · rintro ⟨hx, hw, he⟩
    obtain ⟨t, ht, htv⟩ := EndpointLogic.codeValue_surjective (A.volume x)
    exact ⟨A.coordinate x, t, ⟨hx, rfl⟩, ⟨hx, ht, htv⟩, hw,
      (hv _ t hx rfl ht htv hw).mpr he⟩


private def totalFunctional {I X Y : Type} [Fintype X] [Fintype Y]
    (D : LRV.Formula (I ⊕ X)) (G : LRV.Formula (I ⊕ (X ⊕ Y))) : LRV.Formula I :=
  let left := G.relabel (Sum.map id (Sum.map id (Sum.inl : Y → Y ⊕ Y)))
  let right := G.relabel (Sum.map id (Sum.map id (Sum.inr : Y → Y ⊕ Y)))
  let equal : LRV.Formula (I ⊕ (X ⊕ (Y ⊕ Y))) := Formula.iInf fun i : Y =>
    (Term.var (.inr (.inr (.inl i)))).equal (Term.var (.inr (.inr (.inr i))))
  (D.imp ((G.relabel (Equiv.sumAssoc I X Y).symm).iExs Y)).iAlls X ⊓
    ((left ⊓ right).imp equal).iAlls (X ⊕ (Y ⊕ Y))

private theorem totalFunctional_realize {I X Y M : Type} [Fintype X] [Fintype Y]
    [LRV.Structure M] (D : LRV.Formula (I ⊕ X)) (G : LRV.Formula (I ⊕ (X ⊕ Y)))
    (p : I → M)
    (hdom : ∀ x y, G.Realize (Sum.elim p (Sum.elim x y)) → D.Realize (Sum.elim p x)) :
    (totalFunctional D G).Realize p ↔
      ∀ x, D.Realize (Sum.elim p x) → ∃! y, G.Realize (Sum.elim p (Sum.elim x y)) := by
  have htot (x : X → M) (y : Y → M) :
      Sum.elim (Sum.elim p x) y ∘ (Equiv.sumAssoc I X Y).symm =
          Sum.elim p (Sum.elim x y) := by
    funext j
    rcases j with j | (j | j) <;> rfl
  have hl (z : X ⊕ (Y ⊕ Y) → M) :
      Sum.elim p z ∘ Sum.map id (Sum.map id (Sum.inl : Y → Y ⊕ Y)) =
          Sum.elim p (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl)) := by
    funext j
    rcases j with j | (j | j) <;> rfl
  have hr (z : X ⊕ (Y ⊕ Y) → M) :
      Sum.elim p z ∘ Sum.map id (Sum.map id (Sum.inr : Y → Y ⊕ Y)) =
          Sum.elim p (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)) := by
    funext j
    rcases j with j | (j | j) <;> rfl
  simp only [totalFunctional, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_relabel, Formula.realize_iInf, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, htot, hl, hr]
  constructor
  · rintro ⟨ht, hu⟩ x hx
    obtain ⟨y, hy⟩ := ht x hx
    refine ⟨y, hy, fun y' hy' => funext fun i => ?_⟩
    exact hu (Sum.elim x (Sum.elim y' y)) ⟨hy', hy⟩ i
  · intro h
    refine ⟨fun x hx => (h x hx).exists, ?_⟩
    rintro z ⟨hy, hz⟩ i
    obtain ⟨_, _, hu⟩ := h _ (hdom _ _ hy)
    exact congrFun ((hu _ hy).trans (hu _ hz).symm) i

/-- A graph between two chart domains is a bijection preserving corrected weights. -/
def isoFormula {I : Type} {m n k : ℕ} (A : SeparationChartFormula I m k)
    (B : SeparationChartFormula I n k) (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin n))) :
    LRV.Formula I :=
  let X := I ⊕ ((Fin m ⊕ Fin n) ⊕ Unit)
  let atL (j : Fin m) : X := .inr (.inl (.inl j))
  let atR (j : Fin n) : X := .inr (.inl (.inr j))
  let w (i : Unit) : X := .inr (.inr i)
  let g := G.relabel (Sum.map id (Sum.inl : Fin m ⊕ Fin n → (Fin m ⊕ Fin n) ⊕ Unit))
  let dA := A.domain.relabel (Sum.elim Sum.inl atL)
  let dB := B.domain.relabel (Sum.elim Sum.inl atR)
  let wA := A.weightGraph.relabel (Sum.elim Sum.inl (Sum.elim atL w))
  let wB := B.weightGraph.relabel (Sum.elim Sum.inl (Sum.elim atR w))
  (g.imp ((dA ⊓ dB) ⊓ wA.iff wB)).iAlls _ ⊓
    (totalFunctional A.domain G ⊓
      totalFunctional B.domain (G.relabel (Sum.map id (Equiv.sumComm (Fin m) (Fin n)))))

private theorem isoFormula_graph {I M : Type} [LRV.Structure M] {m n k : ℕ}
    (A : SeparationChartFormula I m k) (B : SeparationChartFormula I n k)
    (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin n))) (p : I → M) :
    let D (x : Fin m → M) := A.domain.Realize (Sum.elim p x)
    let E (y : Fin n → M) := B.domain.Realize (Sum.elim p y)
    let R (x : Fin m → M) (y : Fin n → M) := G.Realize (Sum.elim p (Sum.elim x y))
    (isoFormula A B G).Realize p ↔
      (∀ x y, R x y → D x ∧ E y ∧
        ∀ t : Unit → M, A.weightGraph.Realize (Sum.elim p (Sum.elim x t)) ↔
          B.weightGraph.Realize (Sum.elim p (Sum.elim y t))) ∧
      (∀ x, D x → ∃! y, R x y) ∧ (∀ y, E y → ∃! x, R x y) := by
  let X := (Fin m ⊕ Fin n) ⊕ Unit
  let D (x : Fin m → M) := A.domain.Realize (Sum.elim p x)
  let E (y : Fin n → M) := B.domain.Realize (Sum.elim p y)
  let R (x : Fin m → M) (y : Fin n → M) := G.Realize (Sum.elim p (Sum.elim x y))
  let C (x : Fin m → M) (y : Fin n → M) (t : Unit → M) :=
    A.weightGraph.Realize (Sum.elim p (Sum.elim x t)) ↔
      B.weightGraph.Realize (Sum.elim p (Sum.elim y t))
  let left (z : X → M) (i : Fin m) := z (.inl (.inl i))
  let right (z : X → M) (i : Fin n) := z (.inl (.inr i))
  let weight (z : X → M) (i : Unit) := z (.inr i)
  have hg (z : X → M) :
      Sum.elim p z ∘ Sum.map id (Sum.inl : Fin m ⊕ Fin n → X) =
        Sum.elim p (Sum.elim (left z) (right z)) := by
    funext j
    rcases j with j | (j | j) <;> rfl
  have hdA (z : X → M) :
      Sum.elim p z ∘ Sum.elim Sum.inl (fun j : Fin m => Sum.inr (.inl (.inl j))) =
        Sum.elim p (left z) := by
    funext j
    rcases j with j | j <;> rfl
  have hdB (z : X → M) :
      Sum.elim p z ∘ Sum.elim Sum.inl (fun j : Fin n => Sum.inr (.inl (.inr j))) =
        Sum.elim p (right z) := by
    funext j
    rcases j with j | j <;> rfl
  have hwA (z : X → M) :
      Sum.elim p z ∘ Sum.elim Sum.inl (Sum.elim
        (fun j : Fin m => Sum.inr (.inl (.inl j))) (fun i : Unit => Sum.inr (.inr i))) =
        Sum.elim p (Sum.elim (left z) (weight z)) := by
    funext j
    rcases j with j | (j | j) <;> rfl
  have hwB (z : X → M) :
      Sum.elim p z ∘ Sum.elim Sum.inl (Sum.elim
        (fun j : Fin n => Sum.inr (.inl (.inr j))) (fun i : Unit => Sum.inr (.inr i))) =
        Sum.elim p (Sum.elim (right z) (weight z)) := by
    funext j
    rcases j with j | (j | j) <;> rfl
  have hswap (x : Fin m → M) (y : Fin n → M) :
      (G.relabel (Sum.map id (Equiv.sumComm (Fin m) (Fin n)))).Realize
        (Sum.elim p (Sum.elim y x)) ↔ R x y := by
    rw [Formula.realize_relabel]
    have he : Sum.elim p (Sum.elim y x) ∘ Sum.map id (Equiv.sumComm (Fin m) (Fin n)) =
        Sum.elim p (Sum.elim x y) := by
      funext j
      rcases j with j | (j | j) <;> rfl
    rw [he]
  simp only [Function.comp_def] at hg hdA hdB hwA hwB
  simp only [isoFormula, Formula.realize_inf, Formula.realize_imp, Formula.realize_iAlls,
    Formula.realize_iff, Formula.realize_relabel, Function.comp_def, hg, hdA, hdB, hwA, hwB]
  change ((∀ z : X → M, R (left z) (right z) →
    (D (left z) ∧ E (right z)) ∧ C (left z) (right z) (weight z)) ∧ _) ↔ _
  have hs : (∀ z : X → M, R (left z) (right z) →
      (D (left z) ∧ E (right z)) ∧ C (left z) (right z) (weight z)) ↔
      (∀ x y, R x y → D x ∧ E y ∧ ∀ t, C x y t) := by
    constructor
    · intro h x y hxy
      let z (t : Unit → M) : X → M := Sum.elim (Sum.elim x y) t
      obtain ⟨⟨hx, hy⟩, _⟩ := h (z (fun _ => iRVOne)) hxy
      exact ⟨hx, hy, fun t => (h (z t) hxy).2⟩
    · intro h z hz
      obtain ⟨hx, hy, ht⟩ := h (left z) (right z) hz
      exact ⟨⟨hx, hy⟩, ht (weight z)⟩
  rw [hs]
  refine and_congr_right fun h => ?_
  rw [totalFunctional_realize _ _ _ (fun x y hxy => (h x y hxy).1),
    totalFunctional_realize _ _ _ (fun y x hxy => (h x y ((hswap x y).mp hxy)).2.1)]
  simp only [hswap]
  rfl


section Iso

variable {I M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {B : Base (M := M)} {k : ℕ} (A D : RVBoundedCharts.BoundedChart B k)
variable (C : SeparationChartFormula I A.arity k) (E : SeparationChartFormula I D.arity k)
variable (G : LRV.Formula (I ⊕ (Fin A.arity ⊕ Fin D.arity))) (p : I → M)

private theorem isograph_realize (hC : Describes A C p) (hE : Describes D E p) :
    let R (x : Fin A.arity → M) (y : Fin D.arity → M) := G.Realize (Sum.elim p (Sum.elim x y))
    (isoFormula C E G).Realize p ↔
      (∀ x y, R x y → x ∈ A.domain ∧ y ∈ D.domain ∧
        A.toChart.correctedWeight x = D.toChart.correctedWeight y) ∧
      (∀ x ∈ A.domain, ∃! y, R x y) ∧ (∀ y ∈ D.domain, ∃! x, R x y) := by
  have h := isoFormula_graph C E G p
  dsimp only at h
  rw [h]
  simp only [hC.1, hE.1]
  refine and_congr_left' ?_
  constructor
  · intro h x y hxy
    obtain ⟨hx, hy, hw⟩ := h x y hxy
    obtain ⟨t, ht, he⟩ := EndpointLogic.codeValue_surjective (A.toChart.correctedWeight x)
    have hCw := (weightGraph_realize A C p hC x t).mpr ⟨hx, ht, he⟩
    have hEw := (weightGraph_realize D E p hE y t).mp ((hw (fun _ => t)).mp hCw)
    exact ⟨hx, hy, he.symm.trans hEw.2.2⟩
  · intro h x y hxy
    obtain ⟨hx, hy, hw⟩ := h x y hxy
    refine ⟨hx, hy, ?_⟩
    intro t
    have ht : t = fun _ => t () := funext fun ⟨⟩ => rfl
    rw [ht, weightGraph_realize A C p hC, weightGraph_realize D E p hE]
    simp only [hx, hy, true_and, hw]

private theorem isoJoin_comp {X Y : Type} (n m : ℕ) (f : X → Y)
    (x : Fin m → X) (y : Fin n → X) :
    f ∘ join n m x y = join n m (f ∘ x) (f ∘ y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    exact congrFun (ih (Fin.tail x)) i

/-- Extract a finite tuple of real parameters for the graph of a measured isomorphism. -/
theorem isoGraph_of_iso (F : RVMeasuredCharts.Iso A.toChart D.toChart) (hB : B.gamma = ∅) :
    ∃ (n : ℕ) (H : LRV.Formula (Fin n ⊕ (Fin A.arity ⊕ Fin D.arity))) (a : Fin n → M),
      (∀ i, a i ∈ B.real) ∧ ∀ x y,
        H.Realize (Sum.elim a (Sum.elim x y)) ↔
          ∃ hx : x ∈ A.domain, (F.equiv ⟨x, hx⟩).val = y := by
  rcases B with ⟨S₀, Γ⟩
  change Γ = ∅ at hB
  subst Γ
  have hd := ((base_empty_iff S₀ _ _).mp F.graph_definable).raw_definable
  obtain ⟨S, hS, h⟩ := Set.definable_iff_finitely_definable.mp hd
  obtain ⟨H, hH⟩ := Set.definable_iff_exists_formula_sum.mp h
  let e := S.equivFin
  let a (i : Fin S.card) := (e.symm i).val
  let H' := H.relabel (Sum.map e (join D.arity A.arity Sum.inl Sum.inr))
  refine ⟨S.card, H', a, fun i => hS (e.symm i).property, ?_⟩
  intro x y
  have hsub : Sum.elim a (Sum.elim x y) ∘ Sum.map e (join D.arity A.arity Sum.inl Sum.inr) =
      Sum.elim Subtype.val (join D.arity A.arity x y) := by
    funext j
    cases j with
    | inl j => simp [a]
    | inr j =>
      exact congrFun (isoJoin_comp D.arity A.arity (Sum.elim x y) Sum.inl Sum.inr) j
  rw [Formula.realize_relabel, hsub]
  change join D.arity A.arity x y ∈ {v | H.Realize (Sum.elim Subtype.val v)} ↔ _
  rw [← hH]
  change (∃ u : A.domain, join D.arity A.arity x y =
    join D.arity A.arity u.val (F.equiv u).val) ↔ _
  constructor
  · rintro ⟨u, hu⟩
    have hxu : x = u.val := funext fun i => by
      have h := congrFun hu (headIndex D.arity A.arity i)
      simpa only [join_head] using h
    subst x
    exact ⟨u.property, funext fun i => by
      have h := congrFun hu.symm (tailIndex D.arity A.arity i)
      simpa only [join_tail] using h⟩
  · rintro ⟨hx, he⟩
    exact ⟨⟨x, hx⟩, by rw [he]⟩

/-- A formula for the graph of an existing measured isomorphism satisfies its graph conditions. -/
theorem isoFormula_of_isomorphism
    (hC : Describes A C p) (hE : Describes D E p)
    (F : RVMeasuredCharts.Iso A.toChart D.toChart)
    (hG : ∀ x y, G.Realize (Sum.elim p (Sum.elim x y)) ↔
      ∃ hx : x ∈ A.domain, (F.equiv ⟨x, hx⟩).val = y) :
    (isoFormula C E G).Realize p := by
  have h := isograph_realize A D C E G p hC hE
  dsimp only at h
  rw [h]
  simp only [hG]
  refine ⟨?_, ?_, ?_⟩
  · rintro x y ⟨hx, rfl⟩
    exact ⟨hx, (F.equiv ⟨x, hx⟩).property, F.weight_eq ⟨x, hx⟩⟩
  · intro x hx
    exact ⟨(F.equiv ⟨x, hx⟩).val, ⟨hx, rfl⟩, fun y ⟨_, he⟩ => he.symm⟩
  · intro y hy
    let x := F.equiv.symm ⟨y, hy⟩
    have hx : F.equiv x = ⟨y, hy⟩ := F.equiv.apply_symm_apply _
    refine ⟨x.val, ⟨x.property, congrArg Subtype.val hx⟩, ?_⟩
    rintro z ⟨hz, hzy⟩
    have he : F.equiv ⟨z, hz⟩ = F.equiv x := by
      apply Subtype.ext
      exact hzy.trans (congrArg Subtype.val hx).symm
    exact congrArg Subtype.val (F.equiv.injective he)

/-- A realized graph condition gives a measured isomorphism over the real parameter base. -/
theorem iso_of_isoFormula (hc : CanonicalStructure.IsCanonical (M := M)) (hp : ∀ i, p i ∈ B.real)
    (hC : Describes A C p) (hE : Describes D E p) (h : (isoFormula C E G).Realize p) :
    Nonempty (RVMeasuredCharts.Iso A.toChart D.toChart) := by
  obtain ⟨hs, ha, hb⟩ := (isograph_realize A D C E G p hC hE).mp h
  let R (x : Fin A.arity → M) (y : Fin D.arity → M) := G.Realize (Sum.elim p (Sum.elim x y))
  let f (x : A.domain) : D.domain :=
    ⟨(ha x.val x.property).exists.choose,
      (hs _ _ (ha x.val x.property).exists.choose_spec).2.1⟩
  let g (y : D.domain) : A.domain :=
    ⟨(hb y.val y.property).exists.choose,
      (hs _ _ (hb y.val y.property).exists.choose_spec).1⟩
  have hf (x : A.domain) : R x.val (f x).val := (ha x.val x.property).exists.choose_spec
  have hg (y : D.domain) : R (g y).val y.val := (hb y.val y.property).exists.choose_spec
  have hunique (x : A.domain) (y : Fin D.arity → M) (hy : R x.val y) : y = (f x).val := by
    obtain ⟨_, _, hu⟩ := ha x.val x.property
    exact (hu _ hy).trans (hu _ (hf x)).symm
  let e : A.domain ≃ D.domain :=
    ⟨f, g, fun x => Subtype.ext (by
      obtain ⟨_, _, hu⟩ := hb (f x).val (f x).property
      exact (hu _ (hg (f x))).trans (hu _ (hf x)).symm),
      fun y => Subtype.ext (hunique (g y) y.val (hg y)).symm⟩
  let H := G.relabel (Sum.map (fun i => (⟨p i, hp i⟩ : B.real))
    (Sum.elim (headIndex D.arity A.arity) (tailIndex D.arity A.arity)))
  have hdef : B.real.Definable LRV {w | ∃ x : A.domain, w = join D.arity A.arity x.val (e x).val} := by
    apply Set.definable_iff_exists_formula_sum.mpr
    refine ⟨H, ?_⟩
    ext w
    change _ ↔ H.Realize (Sum.elim Subtype.val w)
    rw [show H = _ from rfl, Formula.realize_relabel]
    have he : Sum.elim Subtype.val w ∘ Sum.map (fun i => (⟨p i, hp i⟩ : B.real))
        (Sum.elim (headIndex D.arity A.arity) (tailIndex D.arity A.arity)) =
          Sum.elim p (Sum.elim (w ∘ headIndex D.arity A.arity) (w ∘ tailIndex D.arity A.arity)) := by
      funext j
      rcases j with j | (j | j) <;> rfl
    rw [he]
    change (∃ x : A.domain, w = join D.arity A.arity x.val (e x).val) ↔
      R (w ∘ headIndex D.arity A.arity) (w ∘ tailIndex D.arity A.arity)
    constructor
    · rintro ⟨x, rfl⟩
      rw [show join D.arity A.arity x.val (e x).val ∘ headIndex D.arity A.arity = x.val from
        funext (join_head _ _ _ _),
        show join D.arity A.arity x.val (e x).val ∘ tailIndex D.arity A.arity = (e x).val from
        funext (join_tail _ _ _ _)]
      exact hf x
    · intro hw
      let x : A.domain := ⟨w ∘ headIndex D.arity A.arity, (hs _ _ hw).1⟩
      have he : w ∘ tailIndex D.arity A.arity = (e x).val := hunique x _ hw
      refine ⟨x, ?_⟩
      rw [← he]
      exact (join_reconstruct D.arity A.arity w).symm
  refine ⟨⟨e, real_definableOverBase B _ _ (raw_definableOver_sorted hc B.real _ _ hdef ?_),
    fun x => (hs _ _ (hf x)).2.2⟩⟩
  rintro w ⟨x, rfl⟩
  apply GammaBoundedProducts.all_coordinates D.arity A.arity iRV
  · intro i
    rw [join_head]
    exact A.domain_definable.proper x.val x.property i
  · intro i
    rw [join_tail]
    exact D.domain_definable.proper (e x).val (e x).property i

/-- A realized isomorphism guard identifies the chart classes in the annular quotient. -/
theorem class_eq_of_isoFormula (hc : CanonicalStructure.IsCanonical (M := M)) (hp : ∀ i, p i ∈ B.real)
    (hC : Describes A C p) (hE : Describes D E p) (h : (isoFormula C E G).Realize p) :
    annularFreeQuotient B (RVBoundedRing.symbol A) = annularFreeQuotient B (RVBoundedRing.symbol D) := by
  obtain ⟨F⟩ := iso_of_isoFormula A D C E G p hc hp hC hE h
  exact congrArg (RelativeAnnularQuotient.quotient B) (RVBoundedRing.objectClass_iso F)

end Iso



/-- The corrected weight sets of two charts have the indicated union and intersection. -/
def scissorFormula {I : Type} {m k : ℕ} (A D C E : SeparationChartFormula I m k) :
    LRV.Formula I :=
  ((C.weightGraph.iff (A.weightGraph ⊔ D.weightGraph)) ⊓
    (E.weightGraph.iff (A.weightGraph ⊓ D.weightGraph))).iAlls (Fin m ⊕ Unit)

private theorem packed_sigma_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {B : Base (M := M)} {k : ℕ} (A : RVBoundedCharts.BoundedChart B k)
    (x : Fin A.arity → M) (γ : Values.Gamma (M := M)) :
    (⟨A.arity, x, γ⟩ : Σ n : ℕ, (Fin n → M) × Values.Gamma (M := M)) ∈
        RVMeasuredGroup.packed A.toChart ↔ x ∈ A.domain ∧ γ = A.toChart.correctedWeight x := by
  change (∃ u : A.domain,
    (⟨A.arity, u.val, A.toChart.correctedWeight u.val⟩ :
      Σ n : ℕ, (Fin n → M) × Values.Gamma (M := M)) = ⟨A.arity, x, γ⟩) ↔ _
  constructor
  · rintro ⟨u, hu⟩
    have h : (u.val, A.toChart.correctedWeight u.val) = (x, γ) := eq_of_heq (Sigma.mk.inj_iff.mp hu).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨u.property, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem arity_of_packed {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {B : Base (M := M)} {k : ℕ} (A : RVBoundedCharts.BoundedChart B k)
    {z : Σ n : ℕ, (Fin n → M) × Values.Gamma (M := M)}
    (hz : z ∈ RVMeasuredGroup.packed A.toChart) : A.arity = z.1 := by
  obtain ⟨u, hu⟩ := hz
  exact congrArg Sigma.fst hu

/-- The first-order scissors formula expresses the bounded chart scissors relation. -/
theorem scissorFormula_realize {I M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {B : Base (M := M)} {m k : ℕ} (A D C E : RVBoundedCharts.BoundedChart B k)
    (eA : m = A.arity) (eD : m = D.arity) (eC : m = C.arity) (eE : m = E.arity)
    (FA FD FC FE : SeparationChartFormula I m k) (p : I → M)
    (hA : Describes A (eA ▸ FA) p) (hD : Describes D (eD ▸ FD) p)
    (hC : Describes C (eC ▸ FC) p) (hE : Describes E (eE ▸ FE) p) :
    (scissorFormula FA FD FC FE).Realize p ↔
      RVMeasuredGroup.Scissor A.toChart D.toChart C.toChart E.toChart := by
  rcases A with ⟨⟨a, AD, Ahd, Af, Ahf, Ahp, Ahn, Av, Ahv⟩, Ahb⟩
  rcases D with ⟨⟨d, DD, Dhd, Df, Dhf, Dhp, Dhn, Dv, Dhv⟩, Dhb⟩
  rcases C with ⟨⟨c, CD, Chd, Cf, Chf, Chp, Chn, Cv, Chv⟩, Chb⟩
  rcases E with ⟨⟨e, ED, Ehd, Ef, Ehf, Ehp, Ehn, Ev, Ehv⟩, Ehb⟩
  change m = a at eA
  change m = d at eD
  change m = c at eC
  change m = e at eE
  subst a
  subst d
  subst c
  subst e
  let A : RVBoundedCharts.BoundedChart B k := ⟨⟨m, AD, Ahd, Af, Ahf, Ahp, Ahn, Av, Ahv⟩, Ahb⟩
  let D : RVBoundedCharts.BoundedChart B k := ⟨⟨m, DD, Dhd, Df, Dhf, Dhp, Dhn, Dv, Dhv⟩, Dhb⟩
  let C : RVBoundedCharts.BoundedChart B k := ⟨⟨m, CD, Chd, Cf, Chf, Chp, Chn, Cv, Chv⟩, Chb⟩
  let E : RVBoundedCharts.BoundedChart B k := ⟨⟨m, ED, Ehd, Ef, Ehf, Ehp, Ehn, Ev, Ehv⟩, Ehb⟩
  change Describes A FA p at hA
  change Describes D FD p at hD
  change Describes C FC p at hC
  change Describes E FE p at hE
  let K (Q : RVBoundedCharts.BoundedChart B k) := RVMeasuredGroup.packed Q.toChart
  have hw (Q : RVBoundedCharts.BoundedChart B k)
      (F : SeparationChartFormula I Q.arity k) (h : Describes Q F p) (x : Fin Q.arity → M) (t : M) :
      F.weightGraph.Realize (Sum.elim p (Sum.elim x (fun _ => t))) ↔
        NonzeroRV t ∧ Sigma.mk Q.arity (x, codeValue t) ∈ K Q := by
    rw [weightGraph_realize Q F p h, packed_sigma_iff]
    tauto
  change _ ↔ RVMeasuredGroup.Scissor A.toChart D.toChart C.toChart E.toChart
  rw [RVMeasuredGroup.Scissor]
  change _ ↔ m = m ∧ m = m ∧ m = m ∧ K C = K A ∪ K D ∧ K E = K A ∩ K D
  simp only [scissorFormula, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iff, true_and]
  let P (Q : RVBoundedCharts.BoundedChart B k) (z : Σ n : ℕ, (Fin n → M) × Values.Gamma (M := M)) :=
    z ∈ K Q
  have hx (z : Fin m ⊕ Unit → M) : Sum.elim (z ∘ Sum.inl) (fun _ : Unit => z (.inr ())) = z := by
    funext j
    rcases j with j | ⟨⟩ <;> rfl
  constructor
  · intro h
    have hmain (x : Fin m → M) (γ : Values.Gamma (M := M)) :
        (P C ⟨m, x, γ⟩ ↔ P A ⟨m, x, γ⟩ ∨ P D ⟨m, x, γ⟩) ∧
        (P E ⟨m, x, γ⟩ ↔ P A ⟨m, x, γ⟩ ∧ P D ⟨m, x, γ⟩) := by
      obtain ⟨t, ht, hval⟩ := EndpointLogic.codeValue_surjective γ
      have he := h (Sum.elim x (fun _ : Unit => t))
      rw [hw A FA hA, hw D FD hD, hw C FC hC, hw E FE hE] at he
      simpa only [ht, true_and, hval] using he
    constructor
    · ext ⟨n, x, γ⟩
      by_cases hn : m = n
      · subst n
        exact (hmain x γ).1
      · exact ⟨fun hz => (hn (arity_of_packed C hz)).elim, fun hz =>
          hz.elim (fun h => (hn (arity_of_packed A h)).elim) (fun h => (hn (arity_of_packed D h)).elim)⟩
    · ext ⟨n, x, γ⟩
      by_cases hn : m = n
      · subst n
        exact (hmain x γ).2
      · exact ⟨fun hz => (hn (arity_of_packed E hz)).elim, fun hz => (hn (arity_of_packed A hz.1)).elim⟩
  · rintro ⟨hu, hi⟩ z
    rw [← hx z, hw A FA hA, hw D FD hD, hw C FC hC, hw E FE hE]
    rw [hu, hi, Set.mem_union, Set.mem_inter_iff]
    tauto

private theorem renameParameters_cast {I J : Type} {m m' k : ℕ}
    (e : m = m') (C : SeparationChartFormula I m k) (f : I → J) :
    (e ▸ C.renameParameters f : SeparationChartFormula J m' k) = (e ▸ C).renameParameters f := by
  subst m'
  rfl

private theorem isoFormula_cast {I : Type} {m m' n n' k : ℕ} (em : m = m') (en : n = n')
    (C : SeparationChartFormula I m k) (E : SeparationChartFormula I n k)
    (H : LRV.Formula (I ⊕ (Fin m ⊕ Fin n))) :
    isoFormula (em ▸ C) (en ▸ E)
      (em ▸ en ▸ H : LRV.Formula (I ⊕ (Fin m' ⊕ Fin n'))) = isoFormula C E H := by
  subst m'
  subst n'
  rfl

end SeparationChartFormula

namespace SeparationChartFamily

variable {M I : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The graph of a measured isomorphism is a guard for the corresponding defining polynomial. -/
theorem encode_iso (T : Setting M)
    {S : Finset (RVBoundedRing.Generator (LiftClasses.BT T.C.base))}
    (F : SeparationChartFamily S I) (P : PuiseuxAmbient) (p : I → M) (hd : F.Describes p)
    {k : ℕ} (A D : RVBoundedCharts.BoundedChart (LiftClasses.BT T.C.base) k)
    (f : RVMeasuredCharts.Iso A.toChart D.toChart)
    (hA : (⟨k, A⟩ : RVBoundedRing.Generator (LiftClasses.BT T.C.base)) ∈ S)
    (hD : (⟨k, D⟩ : RVBoundedRing.Generator (LiftClasses.BT T.C.base)) ∈ S) :
    Encodes F P T p (RVBoundedRing.symbol A - RVBoundedRing.symbol D) := by
  obtain ⟨n, G, a, ha, hG⟩ := SeparationChartFormula.isoGraph_of_iso A D f rfl
  let j : S := ⟨⟨k, A⟩, hA⟩
  let l : S := ⟨⟨k, D⟩, hD⟩
  let C := (F j).renameParameters (Sum.inl : I → I ⊕ Fin n)
  let E := (F l).renameParameters (Sum.inl : I → I ⊕ Fin n)
  let H := G.relabel (Sum.map (Sum.inr : Fin n → I ⊕ Fin n) id)
  have hgraph (x : Fin A.arity → M) (y : Fin D.arity → M) :
      H.Realize (Sum.elim (Sum.elim p a) (Sum.elim x y)) ↔
        ∃ hx : x ∈ A.domain, (f.equiv ⟨x, hx⟩).val = y := by
    have he : Sum.elim (Sum.elim p a) (Sum.elim x y) ∘
        Sum.map (Sum.inr : Fin n → I ⊕ Fin n) id = Sum.elim a (Sum.elim x y) := by
      funext r
      cases r <;> rfl
    simpa only [H, Formula.realize_relabel, he] using hG x y
  have hc : SeparationChartFormula.Describes A C (Sum.elim p a) :=
    (SeparationChartFormula.describes_renameParameters A (F j) _ _).mpr (hd j)
  have he : SeparationChartFormula.Describes D E (Sum.elim p a) :=
    (SeparationChartFormula.describes_renameParameters D (F l) _ _).mpr (hd l)
  refine ⟨n, SeparationChartFormula.isoFormula C E H, a, ha,
    SeparationChartFormula.isoFormula_of_isomorphism A D C E H _ hc he f hgraph, ?_⟩
  intro q b hq hb hg R
  let w := Sum.elim q b
  have hw : ∀ i, w i ∈ P.G.real := by
    rintro (i | i)
    · exact hq i
    · exact hb i
  have hC : SeparationChartFormula.Describes (R.chart j)
      (R.arity_eq j ▸ C) w := by
    change SeparationChartFormula.Describes (R.chart j) (R.arity_eq j ▸ (F j).renameParameters _) w
    rw [SeparationChartFormula.renameParameters_cast, SeparationChartFormula.describes_renameParameters]
    exact R.described j
  have hE : SeparationChartFormula.Describes (R.chart l)
      (R.arity_eq l ▸ E) w := by
    change SeparationChartFormula.Describes (R.chart l) (R.arity_eq l ▸ (F l).renameParameters _) w
    rw [SeparationChartFormula.renameParameters_cast, SeparationChartFormula.describes_renameParameters]
    exact R.described l
  have hum : (SeparationChartFormula.isoFormula (R.arity_eq j ▸ C) (R.arity_eq l ▸ E)
      (R.arity_eq j ▸ R.arity_eq l ▸ H)).Realize w := by
    rwa [SeparationChartFormula.isoFormula_cast]
  have heq := SeparationChartFormula.class_eq_of_isoFormula (R.chart j) (R.chart l) _ _ _ _
    P.hc hw hC hE hum
  rw [map_sub, R.evaluation_symbol A hA, R.evaluation_symbol D hD]
  exact sub_eq_zero.mpr heq


private theorem cast_description {m n n' k : ℕ} (e : m = n) (e' : n = n')
    (C : SeparationChartFormula I n k) :
    (e.trans e' ▸ (e.symm ▸ C : SeparationChartFormula I m k) :
      SeparationChartFormula I n' k) = (e' ▸ C) := by
  subst n
  subst n'
  rfl

/-- The corrected weight sets yield a guard for the defining scissors polynomial. -/
theorem encode_scissor (T : Setting M)
    {S : Finset (RVBoundedRing.Generator (LiftClasses.BT T.C.base))}
    (F : SeparationChartFamily S I) (P : PuiseuxAmbient) (p : I → M) (hd : F.Describes p)
    {k : ℕ} (A D C E : RVBoundedCharts.BoundedChart (LiftClasses.BT T.C.base) k)
    (h : RVMeasuredGroup.Scissor A.toChart D.toChart C.toChart E.toChart)
    (hA : (⟨k, A⟩ : RVBoundedRing.Generator (LiftClasses.BT T.C.base)) ∈ S)
    (hD : (⟨k, D⟩ : RVBoundedRing.Generator (LiftClasses.BT T.C.base)) ∈ S)
    (hC : (⟨k, C⟩ : RVBoundedRing.Generator (LiftClasses.BT T.C.base)) ∈ S)
    (hE : (⟨k, E⟩ : RVBoundedRing.Generator (LiftClasses.BT T.C.base)) ∈ S) :
    Encodes F P T p (RVBoundedRing.symbol C + RVBoundedRing.symbol E -
      RVBoundedRing.symbol A - RVBoundedRing.symbol D) := by
  let jA : S := ⟨⟨k, A⟩, hA⟩
  let jD : S := ⟨⟨k, D⟩, hD⟩
  let jC : S := ⟨⟨k, C⟩, hC⟩
  let jE : S := ⟨⟨k, E⟩, hE⟩
  let d : A.arity = D.arity := h.1
  let c : A.arity = C.arity := h.2.1
  let e : A.arity = E.arity := h.2.2.1
  let FA := F jA
  let FD : SeparationChartFormula I A.arity k := d.symm ▸ F jD
  let FC : SeparationChartFormula I A.arity k := c.symm ▸ F jC
  let FE : SeparationChartFormula I A.arity k := e.symm ▸ F jE
  let G := SeparationChartFormula.scissorFormula FA FD FC FE
  refine ⟨0, G.relabel Sum.inl, Fin.elim0, (fun i => Fin.elim0 i), ?_, ?_⟩
  · rw [Formula.realize_relabel, Sum.elim_comp_inl]
    have hd' : SeparationChartFormula.Describes D (d ▸ FD) p := by
      change SeparationChartFormula.Describes D (d.trans rfl ▸ d.symm ▸ F jD) p
      rw [cast_description d rfl (F jD)]
      exact hd jD
    have hc' : SeparationChartFormula.Describes C (c ▸ FC) p := by
      change SeparationChartFormula.Describes C (c.trans rfl ▸ c.symm ▸ F jC) p
      rw [cast_description c rfl (F jC)]
      exact hd jC
    have he' : SeparationChartFormula.Describes E (e ▸ FE) p := by
      change SeparationChartFormula.Describes E (e.trans rfl ▸ e.symm ▸ F jE) p
      rw [cast_description e rfl (F jE)]
      exact hd jE
    exact (SeparationChartFormula.scissorFormula_realize A D C E rfl d c e
      FA FD FC FE p (hd jA) hd' hc' he').mpr h
  · intro q b _ _ hg R
    rw [Formula.realize_relabel, Sum.elim_comp_inl] at hg
    have hd' : SeparationChartFormula.Describes (R.chart jD) (d.trans (R.arity_eq jD) ▸ FD) q := by
      change SeparationChartFormula.Describes (R.chart jD)
        (d.trans (R.arity_eq jD) ▸ d.symm ▸ F jD) q
      rw [cast_description d (R.arity_eq jD) (F jD)]
      exact R.described jD
    have hc' : SeparationChartFormula.Describes (R.chart jC) (c.trans (R.arity_eq jC) ▸ FC) q := by
      change SeparationChartFormula.Describes (R.chart jC)
        (c.trans (R.arity_eq jC) ▸ c.symm ▸ F jC) q
      rw [cast_description c (R.arity_eq jC) (F jC)]
      exact R.described jC
    have he' : SeparationChartFormula.Describes (R.chart jE) (e.trans (R.arity_eq jE) ▸ FE) q := by
      change SeparationChartFormula.Describes (R.chart jE)
        (e.trans (R.arity_eq jE) ▸ e.symm ▸ F jE) q
      rw [cast_description e (R.arity_eq jE) (F jE)]
      exact R.described jE
    have hscr := (SeparationChartFormula.scissorFormula_realize (R.chart jA) (R.chart jD)
      (R.chart jC) (R.chart jE) (R.arity_eq jA) (d.trans (R.arity_eq jD))
      (c.trans (R.arity_eq jC)) (e.trans (R.arity_eq jE)) FA FD FC FE q
      (R.described jA) hd' hc' he').mp hg
    have hclass := congrArg (RelativeAnnularQuotient.quotient (puiseuxLaurentBase P))
      (RVBoundedRing.objectClass_scissor (R.chart jA) (R.chart jD) (R.chart jC) (R.chart jE) hscr)
    rw [map_add, map_add] at hclass
    simp only [map_sub, map_add, R.evaluation_symbol A hA, R.evaluation_symbol D hD,
      R.evaluation_symbol C hC, R.evaluation_symbol E hE, sub_sub]
    exact sub_eq_zero.mpr hclass

end SeparationChartFamily

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.SeparationChartFormula.weightGraph_realize

#print axioms FourierSection5.Bdd.SeparationChartFormula.isoGraph_of_iso
#print axioms FourierSection5.Bdd.SeparationChartFormula.isoFormula_of_isomorphism
#print axioms FourierSection5.Bdd.SeparationChartFormula.class_eq_of_isoFormula

#print axioms FourierSection5.Bdd.SeparationChartFamily.encode_iso

#print axioms FourierSection5.Bdd.SeparationChartFormula.scissorFormula_realize

#print axioms FourierSection5.Bdd.SeparationChartFamily.encode_scissor
