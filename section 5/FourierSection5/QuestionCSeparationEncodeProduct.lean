import FourierSection5.QuestionCSeparationEncodeSpecial

/-! First-order descriptions of bounded chart products. -/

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

variable {I J X : Type} [LRV.Structure X] [X ⊨ Axioms.ACVF]
variable {m n k l : ℕ}

private def productInput {K : Type} (φ : LRV.Formula (I ⊕ J)) (f : J → K) :
    LRV.Formula (I ⊕ K) := φ.relabel (Sum.map id f)

omit [X ⊨ Axioms.ACVF] in
private theorem productInput_realize {K : Type} (φ : LRV.Formula (I ⊕ J)) (f : J → K)
    (p : I → X) (x : K → X) :
    (productInput φ f).Realize (Sum.elim p x) ↔ φ.Realize (Sum.elim p (x ∘ f)) := by
  rw [productInput, Formula.realize_relabel]
  exact iff_of_eq (congrArg φ.Realize (by funext i; cases i <;> rfl))

private def productExists (φ : LRV.Formula (I ⊕ (J ⊕ Fin 2))) : LRV.Formula (I ⊕ J) :=
  (φ.relabel (Equiv.sumAssoc I J (Fin 2)).symm).iExs (Fin 2)

omit [X ⊨ Axioms.ACVF] in
private theorem productExists_realize (φ : LRV.Formula (I ⊕ (J ⊕ Fin 2))) (p : I → X) (x : J → X) :
    (productExists φ).Realize (Sum.elim p x) ↔
      ∃ y : Fin 2 → X, φ.Realize (Sum.elim p (Sum.elim x y)) := by
  simp only [productExists, Formula.realize_iExs, Formula.realize_relabel]
  refine exists_congr fun y => iff_of_eq (congrArg φ.Realize ?_)
  funext i
  rcases i with i | (i | i) <;> rfl

private def productVolumeCondition {V : Type} (t a b : V) : LRV.Formula V :=
  let out := Term.var t
  let prod := Term.func Fn.rvMul ![Term.var a, Term.var b]
  Relations.formula₁ (L := LRV) Rel.memRV out ⊓
    (out.equal (Term.func Fn.rvZero Fin.elim0)).not ⊓
    Relations.formula₂ (L := LRV) Rel.rvLe out prod ⊓
    Relations.formula₂ (L := LRV) Rel.rvLe prod out

private theorem productVolumeCondition_realize {V : Type} (p : V → X) (t a b : V)
    (ha : NonzeroRV (p a)) (hb : NonzeroRV (p b)) :
    (productVolumeCondition t a b).Realize p ↔
      NonzeroRV (p t) ∧ codeValue (p t) = codeValue (p a) * codeValue (p b) := by
  have hm : (Term.func Fn.rvMul ![Term.var a, Term.var b] : LRV.Term V).realize p =
      iRVMul (p a) (p b) := by
    rw [Term.realize_func]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hz : (Term.func Fn.rvZero Fin.elim0 : LRV.Term V).realize p = iRVZero := by
    rw [Term.realize_func]
    exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)
  simp only [productVolumeCondition, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_not,
    Formula.realize_equal, Formula.realize_rel₂, Term.realize_var, hz, hm]
  change (NonzeroRV (p t) ∧ iLe (p t) (iRVMul (p a) (p b))) ∧
    iLe (iRVMul (p a) (p b)) (p t) ↔ _
  rw [and_assoc]
  refine and_congr_right fun ht => ?_
  have h := BlowupChart.nonzero_mul ha hb
  rw [original_le_codeValue_iff _ _ ht h, original_le_codeValue_iff _ _ h ht,
    GammaGroupNames.codeValue_mul _ _ ha hb, le_antisymm_iff]

/-- The chart graphs of a product are obtained by projecting the two factors and
multiplying their volume values. -/
def productFormula (A : SeparationChartFormula I m k) (D : SeparationChartFormula I n l) :
    SeparationChartFormula I (n + m) (l + k) :=
  let blockA := headIndex n m
  let blockD := tailIndex n m
  let dom := productInput A.domain blockA ⊓ productInput D.domain blockD
  let coord := productInput A.coordinate (Sum.map blockA (headIndex l k)) ⊓
    productInput D.coordinate (Sum.map blockD (tailIndex l k))
  let vol := productExists <|
    productInput A.volume (Sum.elim (fun i => .inl (.inl (blockA i))) (fun _ => .inr 0)) ⊓
    productInput D.volume (Sum.elim (fun i => .inl (.inl (blockD i))) (fun _ => .inr 1)) ⊓
    productVolumeCondition (.inr (.inl (.inr ()))) (.inr (.inr 0)) (.inr (.inr 1))
  ⟨dom, coord, vol, A.fibreBound * D.fibreBound⟩

private theorem productFormula_cast {m' n' : ℕ} (e : m = m') (f : n = n')
    (A : SeparationChartFormula I m k) (D : SeparationChartFormula I n l) :
    Eq.ndrec (motive := fun t => SeparationChartFormula I t (l + k)) (A.productFormula D)
      (congrArg₂ (fun a b : ℕ => a + b) f e) = (e ▸ A).productFormula (f ▸ D) := by
  cases e
  cases f
  rfl

/-- The product formula describes the bounded product of the described charts. -/
theorem describes_productFormula {B : Base (M := X)}
    (A : RVBoundedCharts.BoundedChart B k) (D : RVBoundedCharts.BoundedChart B l)
    (C : SeparationChartFormula I A.arity k) (E : SeparationChartFormula I D.arity l) (p : I → X)
    (hC : Describes A C p) (hE : Describes D E p) :
    Describes (RVBoundedCharts.product A D) (C.productFormula E) p := by
  let xA (x : Fin (D.arity + A.arity) → X) := x ∘ headIndex D.arity A.arity
  let xD (x : Fin (D.arity + A.arity) → X) := x ∘ tailIndex D.arity A.arity
  have hdom (x : Fin (D.arity + A.arity) → X) :
      x ∈ (RVBoundedCharts.product A D).domain ↔ xA x ∈ A.domain ∧ xD x ∈ D.domain := Iff.rfl
  refine ⟨fun x => ?_, fun x y => ?_, fun x t => ?_⟩
  · simp only [productFormula, Formula.realize_inf, productInput_realize, hC.1, hE.1, hdom, xA, xD]
  · have hl : Sum.elim x y ∘ Sum.map (headIndex D.arity A.arity) (headIndex l k) =
        Sum.elim (xA x) (y ∘ headIndex l k) := by
      funext i
      cases i <;> rfl
    have hr : Sum.elim x y ∘ Sum.map (tailIndex D.arity A.arity) (tailIndex l k) =
        Sum.elim (xD x) (y ∘ tailIndex l k) := by
      funext i
      cases i <;> rfl
    simp only [productFormula, Formula.realize_inf, productInput_realize, hl, hr, hC.2.1, hE.2.1, hdom]
    change (xA x ∈ A.domain ∧ A.coordinate (xA x) = y ∘ headIndex l k) ∧
      (xD x ∈ D.domain ∧ D.coordinate (xD x) = y ∘ tailIndex l k) ↔
      (xA x ∈ A.domain ∧ xD x ∈ D.domain) ∧
        join l k (A.coordinate (xA x)) (D.coordinate (xD x)) = y
    constructor
    · rintro ⟨⟨ha, hea⟩, hd, hed⟩
      rw [hea, hed, join_reconstruct]
      exact ⟨⟨ha, hd⟩, rfl⟩
    · rintro ⟨⟨ha, hd⟩, he⟩
      rw [← he]
      exact ⟨⟨ha, (funext (join_head _ _ _ _)).symm⟩, hd, (funext (join_tail _ _ _ _)).symm⟩
  · have hl (z : Fin 2 → X) : Sum.elim (Sum.elim x (fun _ : Unit => t)) z ∘
          Sum.elim (fun i => Sum.inl (Sum.inl (headIndex D.arity A.arity i))) (fun _ : Unit => Sum.inr 0) =
        Sum.elim (xA x) (fun _ : Unit => z 0) := by
      funext i
      cases i <;> rfl
    have hr (z : Fin 2 → X) : Sum.elim (Sum.elim x (fun _ : Unit => t)) z ∘
          Sum.elim (fun i => Sum.inl (Sum.inl (tailIndex D.arity A.arity i))) (fun _ : Unit => Sum.inr 1) =
        Sum.elim (xD x) (fun _ : Unit => z 1) := by
      funext i
      cases i <;> rfl
    simp only [productFormula, productExists_realize, Formula.realize_inf, productInput_realize,
      hl, hr, hC.2.2, hE.2.2, hdom]
    change (∃ z : Fin 2 → X, ((xA x ∈ A.domain ∧ NonzeroRV (z 0) ∧ codeValue (z 0) = A.volume (xA x)) ∧
          (xD x ∈ D.domain ∧ NonzeroRV (z 1) ∧ codeValue (z 1) = D.volume (xD x))) ∧
        (productVolumeCondition (.inr (.inl (.inr ()))) (.inr (.inr 0)) (.inr (.inr 1))).Realize
          (Sum.elim p (Sum.elim (Sum.elim x (fun _ : Unit => t)) z))) ↔
      (xA x ∈ A.domain ∧ xD x ∈ D.domain) ∧
        NonzeroRV t ∧ codeValue t = A.volume (xA x) * D.volume (xD x)
    constructor
    · rintro ⟨z, ⟨⟨ha, hza, hva⟩, hd, hzd, hvd⟩, hz⟩
      have hh := (productVolumeCondition_realize (Sum.elim p (Sum.elim
        (Sum.elim x (fun _ : Unit => t)) z)) (.inr (.inl (.inr ()))) (.inr (.inr 0))
        (.inr (.inr 1)) hza hzd).mp hz
      change NonzeroRV t ∧ codeValue t = codeValue (z 0) * codeValue (z 1) at hh
      exact ⟨⟨ha, hd⟩, hh.1, by rw [hh.2, hva, hvd]⟩
    · rintro ⟨⟨ha, hd⟩, ht, he⟩
      obtain ⟨a, hna, hva⟩ := EndpointLogic.codeValue_surjective (A.volume (xA x))
      obtain ⟨b, hnb, hvb⟩ := EndpointLogic.codeValue_surjective (D.volume (xD x))
      refine ⟨![a, b], ⟨⟨ha, hna, hva⟩, hd, hnb, hvb⟩, ?_⟩
      apply (productVolumeCondition_realize (Sum.elim p (Sum.elim
        (Sum.elim x (fun _ : Unit => t)) ![a, b])) (.inr (.inl (.inr ()))) (.inr (.inr 0))
        (.inr (.inr 1)) hna hnb).mpr
      change NonzeroRV t ∧ codeValue t = codeValue a * codeValue b
      exact ⟨ht, by rw [he, hva, hvb]⟩

end SeparationChartFormula

namespace SeparationChartFamily

open SeparationChartFormula

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {B : Base (M := M)} {I : Type} {S : Finset (RVBoundedRing.Generator B)}

/-- The graph of a product recognizes its defining polynomial in a realized chart family. -/
theorem encode_product (C : SeparationChartFamily S I) (P : PuiseuxAmbient) (T : Setting M)
    (p : I → M) (hd : C.Describes p) {k l : ℕ}
    (A : RVBoundedCharts.BoundedChart B k) (D : RVBoundedCharts.BoundedChart B l)
    (hproduct : (⟨l + k, RVBoundedCharts.product A D⟩ : RVBoundedRing.Generator B) ∈ S)
    (hA : (⟨k, A⟩ : RVBoundedRing.Generator B) ∈ S)
    (hD : (⟨l, D⟩ : RVBoundedRing.Generator B) ∈ S) :
    C.Encodes P T p (RVBoundedRing.symbol (RVBoundedCharts.product A D) -
      RVBoundedRing.symbol A * RVBoundedRing.symbol D) := by
  let j : S := ⟨_, hproduct⟩
  let a : S := ⟨_, hA⟩
  let d : S := ⟨_, hD⟩
  let guard := (C j).agree ((C a).productFormula (C d))
  refine ⟨0, guard.relabel Sum.inl, Fin.elim0, fun i => i.elim0, ?_, ?_⟩
  · rw [Formula.realize_relabel, Sum.elim_comp_inl]
    exact agree_of_describes _ _ _ _ (hd j) (describes_productFormula A D _ _ p (hd a) (hd d))
  · intro q b _ _ h R
    rw [Formula.realize_relabel, Sum.elim_comp_inl] at h
    let AD := RVBoundedCharts.product (R.chart a) (R.chart d)
    have hs : d.val.2.arity + a.val.2.arity = AD.arity :=
      congrArg₂ (fun a b : ℕ => a + b) (R.arity_eq d) (R.arity_eq a)
    have hAD : SeparationChartFormula.Describes AD
        (Eq.ndrec (motive := fun t => SeparationChartFormula I t (l + k))
          ((C a).productFormula (C d)) hs) q := by
      rw [show hs = congrArg₂ (fun a b : ℕ => a + b) (R.arity_eq d) (R.arity_eq a) from rfl,
        productFormula_cast (R.arity_eq a) (R.arity_eq d)]
      exact describes_productFormula _ _ _ _ q (R.described a) (R.described d)
    have he := class_eq_of_agree (R.chart j) AD (R.arity_eq j) hs _ _ q (R.described j) hAD h
    rw [map_sub, map_mul, R.evaluation_symbol A hA, R.evaluation_symbol D hD,
      R.evaluation_symbol _ hproduct, sub_eq_zero]
    change annularFreeQuotient _ (RVBoundedRing.symbol (R.chart j)) =
      R.chartClass a * R.chartClass d
    rw [he]
    change RelativeAnnularQuotient.quotient _ (RVBoundedRing.objectClass AD) = _
    rw [show RVBoundedRing.objectClass AD = RVBoundedRing.objectClass (R.chart a) *
      RVBoundedRing.objectClass (R.chart d) from RVBoundedRing.objectClass_product _ _, map_mul]
    rfl

end SeparationChartFamily

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.SeparationChartFormula.describes_productFormula
#print axioms FourierSection5.Bdd.SeparationChartFamily.encode_product
