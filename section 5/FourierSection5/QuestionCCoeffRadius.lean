import FourierSection5.QuestionCCoeffOneVar
import FourierSection5.QuestionCCoeffTensor
import FourierSection5.QuestionCCoeffUniform

/-!
# Definable stabilization radii for Fourier transforms

The coefficient ratios supply a radius for each unary Fourier transform.
For products the radius code of smallest multiplicative valuation supplies a common radius.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open scoped BigOperators

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private def coeffRadius_reindex {A : Set M} {p l : ℕ} (φ : Bounded.PullMap A p 1)
    (i : Fin p → Fin l) : Bounded.PullMap A l 1 where
  θ a j := φ.θ (a ∘ i) j
  codes z j := φ.codes (z ∘ i) j
  codes_def j := (φ.codes_def j).comp (fun _ => Set.DefinableFun.proj LRV)
  codes_eq a := φ.codes_eq (a ∘ i)

private def coeffRadius_minMap {A : Set M} {p : ℕ} (φ ψ : Bounded.PullMap A p 1) :
    Bounded.PullMap A p 1 where
  θ a _ := minPt (φ.θ a 0) (ψ.θ a 0)
  codes z _ := if iLe (iRv (ψ.codes z 0)) (iRv (φ.codes z 0)) then φ.codes z 0 else ψ.codes z 0
  codes_def _ := Set.DefinableFun.ite (rvCode_compare_definable
    (rv_scalarCode_definable (ψ.codes_def 0)) (rv_scalarCode_definable (φ.codes_def 0)))
    (φ.codes_def 0) (ψ.codes_def 0)
  codes_eq a := by
    funext i
    change (if iLe (iRv (ψ.codes (vfValues a) 0)) (iRv (φ.codes (vfValues a) 0))
      then φ.codes (vfValues a) 0 else ψ.codes (vfValues a) 0) =
      (minPt (φ.θ a 0) (ψ.θ a 0)).val
    rw [φ.codes_eq, ψ.codes_eq]
    simp only [vfValues, minPt, ← Bounded.VExpr.le_iff_iLe,
      DiamondIntegral.Section7.Lemma720.vfValue_le_iff modelValued_compatible]
    split_ifs <;> rfl

private def coeffRadius_invMap {A : Set M} {p : ℕ} (φ : Bounded.PullMap A p 1) :
    Bounded.PullMap A p 1 where
  θ a i := (φ.θ a i)⁻¹
  codes z i := Bounded.invCode (φ.codes z i)
  codes_def i := (Bounded.invCode_definableFun A i).comp φ.codes_def
  codes_eq a := by
    funext i
    change Bounded.invCode (φ.codes (vfValues a) i) = ((φ.θ a i)⁻¹).val
    rw [φ.codes_eq]
    exact Bounded.invCode_vf _

/-- The smaller multiplicative radius has the larger additive value. -/
private theorem coeff_vfValue_minPt (a b : VF M) :
    vfValue (minPt a b) = max (vfValue a) (vfValue b) := by
  by_cases h : Valued.v a ≤ Valued.v b
  · rw [minPt, ite_eq_left h, max_eq_left ((vle_iff b a).mpr h)]
  · rw [minPt, ite_eq_right h, max_eq_right ((vle_iff a b).mpr (le_of_not_ge h))]

private theorem coeff_radius_one_ne_zero : (1 : VF M) ≠ 0 := by
  intro h
  have hv := congrArg (fun a : VF M => Valued.v a) h
  rw [map_one, map_zero] at hv
  exact one_ne_zero hv

section UnaryRadius

variable {S : Setting M}

local notation "VF₁" => Fin 1 → VF M
local notation "Poly₁" => MvPolynomial (Fin 1) (VF M)

omit [M ⊨ Axioms.ACVF] in
private theorem coeff_radius_const_coord (x : VF₁) : (fun _ : Fin 1 => x 0) = x :=
  funext fun i => congrArg x (Subsingleton.elim 0 i)

private theorem coeff_radius_punctured :
    {x : VF₁ | x ≠ 0} = {x : VF₁ | x 0 ≠ 0} := by
  ext x
  change x ≠ 0 ↔ x 0 ≠ 0
  constructor
  · intro hx hx₀
    apply hx
    rw [← coeff_radius_const_coord x, hx₀]
    rfl
  · exact fun hx hx₀ => hx (congrFun hx₀ 0)

private theorem coeff_unary_radius_value {x : VF₁} (hx : x 0 ≠ 0) (q : VF M)
    (hq : q ≠ 0) :
    (max (vminG x) (finiteValue q hq)⁻¹).val = vfValue (minPt (x 0) q⁻¹) := by
  rw [vminG_eq hx (fun i => by rw [Subsingleton.elim i 0]), ← finiteValue_inv' q hq,
    coeff_vfValue_minPt]
  exact Monotone.map_max (fun _ _ hle => hle)

/-- The Fourier transform of the renormalized distribution of a nonzero polynomial
stabilizes off zero with additive radius bounded by the maximum of the coordinate value
and the value of the inverse coefficient-ratio radius. -/
theorem PolyTube.oneVar_fourier_stab_radius {G : Poly₁} (R : PolyTube S G) (hG : OverBase S G)
    (hG0 : G ≠ 0) (q : VF M) (hq : q ≠ 0) (hqS : q.val ∈ (S.C.base : Set M))
    (hq1 : 1 ≤ Valued.v q)
    (hqr : ∀ j < (oneVarPolynomial G).natDegree, (oneVarPolynomial G).coeff j ≠ 0 →
      Valued.v ((oneVarPolynomial G).coeff j / (oneVarPolynomial G).leadingCoeff) ≤ Valued.v q) :
    ∃ K : (fourierDist (R.pieces hG).toDist).Stab, K.V = {x : VF₁ | x 0 ≠ 0} ∧
      ∀ x ∈ K.V, (K.p x).val ≤ vfValue (minPt (x 0) q⁻¹) := by
  obtain ⟨E, hsplit, hE, _⟩ := R.oneVar_decompose hG hG0 q hq hqS hq1 hqr
  let tail := oneVarDistTail G hG hG0 q hq hqS
  have htail : tail.UnitInvariant := oneVarTail_unitInvariant S _ _ _ _ q hq hqS
  let Ktail := Dist.Stab.ofUnary (fourierDist tail.dist) (finiteValue q hq)
    (S.finiteValue_named_of_mem q hq hqS) (fun T hST a b ha hb ha₀ hab c hc hcT => by
      have hv : Valued.v (b 0 - a 0) < Valued.v (a 0) :=
        (vlt_iff (a 0) (b 0 - a 0)).mp ((le_max_left _ _).trans_lt hab)
      have heq := tail.fourierDist_ball_eq_of_sub_lt htail T hST (a 0) (b 0) c
        (ha 0) (hb 0) ha₀ hv hc hcT
      simpa only [coeff_radius_const_coord a, coeff_radius_const_coord b] using heq)
  let K := Ktail.add (fourierDist_stab_of_vanishOff E hq hqS hE)
  have hKV : K.V = {x : VF₁ | x 0 ≠ 0} := by
    change {x : VF₁ | x ≠ 0} ∩ Set.univ = _
    rw [Set.inter_univ, coeff_radius_punctured]
  rw [hsplit, fourierDist_add]
  refine ⟨K, hKV, fun x hx => ?_⟩
  have hx₀ : x 0 ≠ 0 := by rwa [hKV] at hx
  change (max (max (vminG x) (finiteValue q hq)⁻¹)
    (finiteValue q⁻¹ (inv_ne_zero hq))).val ≤ _
  rw [finiteValue_inv' q hq, max_eq_left (le_max_right _ _), coeff_unary_radius_value hx₀ q hq]

/-- The renormalized distribution of the zero polynomial is the regular distribution of zero. -/
theorem PolyTube.pieces_toDist_eq_zero {G : Poly₁} (R : PolyTube S G) (hG : OverBase S G)
    (hG0 : G = 0) : (R.pieces hG).toDist = regDist (0 : IFn S 1) := by
  apply Dist.ext_val
  intro T hST a ha c hc hcT e he heT hae hce
  rw [← (regDist (0 : IFn S 1)).ball_eq_val T hST a ha c hc hcT e he heT hae hce
    (T.finiteValue_named_of_mem c hc hcT), Dist.ball_regDist_zero,
    R.val_pieces hG T hST a ha c e hc he hcT heT hae]
  have hz : ∀ x : VF₁, MvPolynomial.eval x G = 0 := by
    intro x
    rw [hG0, map_zero]
  rw [← map_zero (integralIFn T 1)]
  apply congrArg (integralIFn T 1)
  apply ifn_ext
  intro x
  rw [R.valueKCC_testIFn, valueKCC_zero']
  simp [absPolyValue, hz x]

/-- The Fourier transform of the renormalized distribution of the zero polynomial is zero. -/
theorem PolyTube.fourier_pieces_toDist_eq_zero {G : Poly₁} (R : PolyTube S G)
    (hG : OverBase S G) (hG0 : G = 0) :
    fourierDist (R.pieces hG).toDist = regDist (0 : IFn S 1) := by
  rw [R.pieces_toDist_eq_zero hG hG0]
  apply Dist.ext_funct
  intro T hST f
  have hz (g : IFn T 1) : (regDist (0 : IFn S 1)).funct T hST g = 0 := by
    rw [funct_regDist]
    have hmul : mulIFn T 1 g (ifnBc hST (0 : IFn S 1)) = 0 := ifn_ext fun x => by
      rw [valueKCC_mulIFn, valueKCC_ifnBc, valueKCC_zero', map_zero, mul_zero, valueKCC_zero']
    rw [hmul, map_zero]
  rw [funct_fourierDist, hz, hz]

/-- The Fourier transform of the renormalized distribution of the zero polynomial
has radius one on the entire line. -/
theorem PolyTube.oneVar_fourier_stab_zero_univ {G : Poly₁} (R : PolyTube S G)
    (hG : OverBase S G) (hG0 : G = 0) :
    ∃ K : (fourierDist (R.pieces hG).toDist).Stab, K.V = Set.univ ∧
      ∀ x, (K.p x).val = vfValue (1 : VF M) := by
  rw [R.fourier_pieces_toDist_eq_zero hG hG0]
  let K := Dist.Stab.ofUniform (regDist (0 : IFn S 1)) 1 coeff_radius_one_ne_zero S.one_mem_base
    (fun T hST a b ha hb _ c hc hcT e he heT hae hbe hce _ => by
      rw [← Dist.ball_eq_val _ T hST a ha c hc hcT e he heT hae hce
          (T.finiteValue_named_of_mem c hc hcT),
        ← Dist.ball_eq_val _ T hST b hb c hc hcT e he heT hbe hce
          (T.finiteValue_named_of_mem c hc hcT), Dist.ball_regDist_zero, Dist.ball_regDist_zero])
  exact ⟨K, rfl, fun _ => rfl⟩

/-- The Fourier transform of the renormalized distribution of the zero polynomial
stabilizes off zero with additive radius bounded by the maximum of the coordinate value
and the value of one. -/
theorem PolyTube.oneVar_fourier_stab_zero_radius {G : Poly₁} (R : PolyTube S G)
    (hG : OverBase S G) (hG0 : G = 0) :
    ∃ K : (fourierDist (R.pieces hG).toDist).Stab, K.V = {x : VF₁ | x 0 ≠ 0} ∧
      ∀ x ∈ K.V, (K.p x).val ≤ vfValue (minPt (x 0) 1) := by
  rw [R.fourier_pieces_toDist_eq_zero hG hG0]
  let K := Dist.Stab.ofUnary (regDist (0 : IFn S 1)) (finiteValue 1 coeff_radius_one_ne_zero)
    (S.finiteValue_named_of_mem 1 coeff_radius_one_ne_zero S.one_mem_base) (fun T hST a b ha hb _ _ c hc hcT => by
      rw [Dist.ball_regDist_zero, Dist.ball_regDist_zero])
  have hKV : K.V = {x : VF₁ | x 0 ≠ 0} := coeff_radius_punctured
  refine ⟨K, hKV, fun x hx => ?_⟩
  have hx₀ : x 0 ≠ 0 := by rwa [hKV] at hx
  change (max (vminG x) (finiteValue 1 coeff_radius_one_ne_zero)⁻¹).val ≤ _
  have h1 : (1 : VF M)⁻¹ = 1 := inv_one
  rw [coeff_unary_radius_value hx₀ 1 coeff_radius_one_ne_zero, h1]

/-- A unit-radius bound cannot hold on all of the punctured line, because the
stabilization balls must stay inside their domain. -/
theorem Dist.Stab.not_unit_radius_of_punctured {D : Dist S 1} (K : D.Stab)
    (hV : K.V = {x : VF₁ | x 0 ≠ 0}) :
    ¬ ∀ x ∈ K.V, (K.p x).val ≤ vfValue (1 : VF M) := by
  intro h
  obtain ⟨u, hu, huv⟩ := model_valuation_nontrivial (M := M) modelValued_compatible
  let a : VF₁ := fun _ => u
  have ha : a ∈ K.V := by simpa only [hV, Set.mem_ofPred_eq, a] using hu
  have hball : 0 ∈ vfBall a (K.p a) := by
    intro i
    change (K.p a).val < vfValue ((0 : VF₁) i - a i)
    apply (h a ha).trans_lt ((vlt_iff 1 ((0 : VF M) - u)).mpr ?_)
    have hzero : u - (0 : VF M) = u := sub_zero u
    have hone : Valued.v (1 : VF M) = 1 := map_one Valued.v
    rw [Valuation.map_sub_swap, hzero, hone]
    exact huv
  have hz : (0 : VF₁) ∈ K.V := K.ball_sub a ha hball
  rw [hV] at hz
  exact hz rfl

end UnaryRadius

section CoefficientRadius

variable {k : ℕ}

private def coeffRadius_addExpr : List (Bounded.VExpr k) → Bounded.VExpr k
  | [] => .zero
  | e :: es => .add e (coeffRadius_addExpr es)

private theorem coeffRadius_addExpr_eval (es : List (Bounded.VExpr k)) (c : Fin k → VF M) :
    (coeffRadius_addExpr es).eval c = (es.map (fun e => e.eval c)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [coeffRadius_addExpr, Bounded.VExpr.eval, List.map_cons, List.sum_cons, ih]

/-- The coefficient of degree `j` is the sum of the entries of the template at that degree. -/
theorem oneVarPolynomial_coeffPoly_coeff (m : Fin k → (Fin 1 →₀ ℕ)) (c : Fin k → VF M) (j : ℕ) :
    (oneVarPolynomial (coeffPoly m c)).coeff j =
      ∑ i : Fin k, if m i = Finsupp.single 0 j then c i else 0 := by
  rw [oneVarPolynomial, MvPolynomial.coeff_uniqueAlgEquiv, coeffPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Fin.default_eq_zero]

private def coeffRadius_coeffExpr (m : Fin k → (Fin 1 →₀ ℕ)) (j : ℕ) : Bounded.VExpr k :=
  coeffRadius_addExpr ((Finset.univ : Finset (Fin k)).toList.map fun i =>
    if m i = Finsupp.single 0 j then .var i else .zero)

private theorem coeffRadius_coeffExpr_eval (m : Fin k → (Fin 1 →₀ ℕ)) (j : ℕ) (c : Fin k → VF M) :
    (coeffRadius_coeffExpr m j).eval c = (oneVarPolynomial (coeffPoly m c)).coeff j := by
  rw [coeffRadius_coeffExpr, coeffRadius_addExpr_eval, List.map_map, Finset.sum_map_toList,
    oneVarPolynomial_coeffPoly_coeff]
  apply Finset.sum_congr rfl
  intro i _
  change (Bounded.VExpr.eval (if m i = Finsupp.single 0 j then .var i else .zero) c) = _
  split_ifs <;> rfl

private def coeffRadius_degreeBound (m : Fin k → (Fin 1 →₀ ℕ)) : ℕ :=
  Finset.univ.sup (fun i => m i 0)

private theorem coeffRadius_natDegree_le (m : Fin k → (Fin 1 →₀ ℕ)) (c : Fin k → VF M) :
    (oneVarPolynomial (coeffPoly m c)).natDegree ≤ coeffRadius_degreeBound m := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [oneVarPolynomial_coeffPoly_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs with he
  · have hdeg : m i 0 ≤ coeffRadius_degreeBound m :=
      Finset.le_sup (f := fun i : Fin k => m i 0) hi
    rw [he, Finsupp.single_eq_same] at hdeg
    exact (not_le_of_gt hj hdeg).elim
  · rfl

/-- The additive valuation of zero is at most the valuation of precisely the zero field point. -/
private theorem coeffRadius_vfValue_zero_le_iff (a : VF M) : vfValue (0 : VF M) ≤ vfValue a ↔ a = 0 := by
  rw [DiamondIntegral.Section7.Lemma720.vfValue_le_iff modelValued_compatible, map_zero]
  exact ⟨fun h => Valued.v.zero_iff.mp (le_antisymm h zero_le), fun h => by rw [h, map_zero]⟩

private def coeffRadius_leadingUpTo (m : Fin k → (Fin 1 →₀ ℕ)) : ℕ → Bounded.VExpr k
  | 0 => coeffRadius_coeffExpr m 0
  | j + 1 =>
    let b := coeffRadius_coeffExpr m (j + 1)
    .ite .zero b (coeffRadius_leadingUpTo m j) b

private theorem coeffRadius_leadingUpTo_eval (m : Fin k → (Fin 1 →₀ ℕ)) (c : Fin k → VF M) (d : ℕ)
    (hd : (oneVarPolynomial (coeffPoly m c)).natDegree ≤ d) :
    (coeffRadius_leadingUpTo m d).eval c = (oneVarPolynomial (coeffPoly m c)).leadingCoeff := by
  induction d with
  | zero =>
    rw [coeffRadius_leadingUpTo, coeffRadius_coeffExpr_eval, ← Polynomial.coeff_natDegree,
      Nat.eq_zero_of_le_zero hd]
  | succ d ih =>
    simp only [coeffRadius_leadingUpTo, Bounded.VExpr.eval, coeffRadius_coeffExpr_eval,
      coeffRadius_vfValue_zero_le_iff]
    split_ifs with hb
    · apply ih
      have hne : (oneVarPolynomial (coeffPoly m c)).natDegree ≠ d + 1 := by
        intro he
        have hl : (oneVarPolynomial (coeffPoly m c)).leadingCoeff = 0 := by
          rw [← Polynomial.coeff_natDegree, he, hb]
        have hz := Polynomial.leadingCoeff_eq_zero.mp hl
        simp [hz] at he
      exact Nat.le_of_lt_succ (lt_of_le_of_ne hd hne)
    · rw [← Polynomial.coeff_natDegree,
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd hb]

/-- The leading coefficient of a polynomial in the template, with value zero for the zero polynomial. -/
private def coeffRadius_leadingExpr (m : Fin k → (Fin 1 →₀ ℕ)) : Bounded.VExpr k :=
  coeffRadius_leadingUpTo m (coeffRadius_degreeBound m)

/-- The expression for the leading coefficient evaluates to the leading coefficient after cancellation. -/
private theorem coeffRadius_leadingExpr_eval (m : Fin k → (Fin 1 →₀ ℕ)) (c : Fin k → VF M) :
    (coeffRadius_leadingExpr m).eval c = (oneVarPolynomial (coeffPoly m c)).leadingCoeff :=
  coeffRadius_leadingUpTo_eval m c _ (coeffRadius_natDegree_le m c)

private def coeffRadius_ratioExpr (m : Fin k → (Fin 1 →₀ ℕ)) (j : ℕ) : Bounded.VExpr k :=
  .mul (coeffRadius_coeffExpr m j) (.inv (coeffRadius_leadingExpr m))

private theorem coeffRadius_ratioExpr_eval (m : Fin k → (Fin 1 →₀ ℕ)) (j : ℕ) (c : Fin k → VF M) :
    (coeffRadius_ratioExpr m j).eval c =
      (oneVarPolynomial (coeffPoly m c)).coeff j / (oneVarPolynomial (coeffPoly m c)).leadingCoeff := by
  simp only [coeffRadius_ratioExpr, Bounded.VExpr.eval, coeffRadius_coeffExpr_eval,
    coeffRadius_leadingExpr_eval, div_eq_mul_inv]

private def coeffRadius_chooseExpr (f : ℕ → Bounded.VExpr k) : ℕ → Bounded.VExpr k
  | 0 => .one
  | j + 1 =>
    let q := coeffRadius_chooseExpr f j
    .ite q (f j) q (f j)

private theorem coeffRadius_chooseExpr_spec (f : ℕ → Bounded.VExpr k) (d : ℕ) (c : Fin k → VF M) :
    let q := (coeffRadius_chooseExpr f d).eval c
    1 ≤ Valued.v q ∧ (∀ j < d, Valued.v ((f j).eval c) ≤ Valued.v q) ∧
    (q = 1 ∨ ∃ j < d, q = (f j).eval c ∧ 1 < Valued.v q ∧
      ∀ i < j, Valued.v ((f i).eval c) < Valued.v q) := by
  induction d with
  | zero =>
    simp [coeffRadius_chooseExpr, Bounded.VExpr.eval, map_one (Valued.v : Valuation (VF M) (ModelValueGroup M))]
  | succ d ih =>
    obtain ⟨hq, hmax, hfirst⟩ := ih
    simp only [coeffRadius_chooseExpr, Bounded.VExpr.eval,
      DiamondIntegral.Section7.Lemma720.vfValue_le_iff modelValued_compatible]
    split_ifs with h
    · refine ⟨hq, ?_, ?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hmax j hj
        · exact h
      · rcases hfirst with h1 | ⟨j, hj, hqj, h1, hprev⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self d), hqj, h1, hprev⟩
    · have hlt := lt_of_not_ge h
      refine ⟨hq.trans hlt.le, fun j hj => ?_,
        Or.inr ⟨d, Nat.lt_succ_self d, rfl, hq.trans_lt hlt, fun i hi => (hmax i hi).trans_lt hlt⟩⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hj) with hj | rfl
      · exact (hmax j hj).trans hlt.le
      · exact le_rfl

/-- The first entry of largest valuation among one and the nonzero lower coefficient ratios. -/
private def coeffLeadingRadiusExpr (m : Fin k → (Fin 1 →₀ ℕ)) : Bounded.VExpr k :=
  coeffRadius_chooseExpr (coeffRadius_ratioExpr m) (coeffRadius_degreeBound m)

/-- A scalar expression presented as a definable map to one field coordinate. -/
private def coeffRadius_exprMap (S : Setting M) {l : ℕ} (p : Bounded.VExpr l) :
    Bounded.PullMap (S.C.base : Set M) l 1 where
  θ c _ := p.eval c
  codes z _ := p.code z
  codes_def _ := p.code_definable _
  codes_eq c := funext fun _ => p.code_vfValues c

/-- The leading-term radius as a definable map of the coefficient tuple. -/
def coeffLeadingRadiusMap (S : Setting M) (m : Fin k → (Fin 1 →₀ ℕ)) :
    Bounded.PullMap (S.C.base : Set M) k 1 :=
  coeffRadius_exprMap S (coeffLeadingRadiusExpr m)

/-- The leading-term radius is named over the coefficient fibre and selects the first
maximizer, with one preceding the ratios in order of increasing degree. -/
theorem coeffLeadingRadiusMap_spec (S : Setting M) (m : Fin k → (Fin 1 →₀ ℕ)) (c : Fin k → VF M) :
    let p := oneVarPolynomial (coeffPoly m c)
    let q := (coeffLeadingRadiusMap S m).θ c 0
    q ≠ 0 ∧ q.val ∈ ((ext0 S c).C.base : Set M) ∧ 1 ≤ Valued.v q ∧
      (∀ j < p.natDegree, p.coeff j ≠ 0 → Valued.v (p.coeff j / p.leadingCoeff) ≤ Valued.v q) ∧
      (q = 1 ∨ ∃ j < p.natDegree, p.coeff j ≠ 0 ∧ q = p.coeff j / p.leadingCoeff ∧
        1 < Valued.v q ∧ ∀ i < j, Valued.v (p.coeff i / p.leadingCoeff) < Valued.v q) := by
  let p := oneVarPolynomial (coeffPoly m c)
  let q := (coeffLeadingRadiusMap S m).θ c 0
  have hs := coeffRadius_chooseExpr_spec (coeffRadius_ratioExpr m) (coeffRadius_degreeBound m) c
  change 1 ≤ Valued.v q ∧
    (∀ j < coeffRadius_degreeBound m, Valued.v ((coeffRadius_ratioExpr m j).eval c) ≤ Valued.v q) ∧
    (q = 1 ∨ ∃ j < coeffRadius_degreeBound m, q = (coeffRadius_ratioExpr m j).eval c ∧
      1 < Valued.v q ∧ ∀ i < j, Valued.v ((coeffRadius_ratioExpr m i).eval c) < Valued.v q) at hs
  simp only [coeffRadius_ratioExpr_eval] at hs
  obtain ⟨hq1, hmax, hfirst⟩ := hs
  have hq : q ≠ 0 := Valued.v.pos_iff.mp (zero_lt_one.trans_le hq1)
  have hsource : q = 1 ∨ ∃ j < p.natDegree, p.coeff j ≠ 0 ∧ q = p.coeff j / p.leadingCoeff ∧
      1 < Valued.v q ∧ ∀ i < j, Valued.v (p.coeff i / p.leadingCoeff) < Valued.v q := by
    rcases hfirst with hone | ⟨j, hj, hqj, h1, hprev⟩
    · exact Or.inl hone
    · change q = p.coeff j / p.leadingCoeff at hqj
      have hb : p.coeff j ≠ 0 := fun hz => hq (hqj.trans (by rw [hz, zero_div p.leadingCoeff]))
      have hjle : j ≤ p.natDegree := le_of_not_gt fun h => hb (Polynomial.coeff_eq_zero_of_natDegree_lt h)
      have hjlt : j < p.natDegree := lt_of_le_of_ne hjle fun he => by
        have hl : p.leadingCoeff ≠ 0 := by rwa [← Polynomial.coeff_natDegree, ← he]
        rw [he, Polynomial.coeff_natDegree, div_self hl] at hqj
        rw [hqj, map_one] at h1
        exact (lt_irrefl _ h1)
      exact Or.inr ⟨j, hjlt, hb, hqj, h1, hprev⟩
  refine ⟨hq, ?_, hq1, fun j hj _ => hmax j (hj.trans_le (coeffRadius_natDegree_le m c)), hsource⟩
  change q.val ∈ _
  rcases hsource with hqeq | ⟨j, -, -, hqj, -, -⟩
  · rw [hqeq]
    exact (ext0 S c).one_mem_base
  · rw [hqj]
    apply ((ext0 S c).mem_fieldBase _).mp
    apply div_mem
    · apply ((ext0 S c).mem_fieldBase _).mpr
      change ((oneVarPolynomial (coeffPoly m c)).coeff j).val ∈ _
      rw [oneVarPolynomial, MvPolynomial.coeff_uniqueAlgEquiv]
      exact coeffPoly_over S m c _
    · exact ((ext0 S c).mem_fieldBase _).mpr
        (oneVarLeadingCoeff_mem_base (ext0 S c) _ (coeffPoly_over S m c))

/-- The leading-term radius is one on the zero-polynomial locus. -/
theorem coeffLeadingRadiusMap_zero (S : Setting M) (m : Fin k → (Fin 1 →₀ ℕ)) (c : Fin k → VF M)
    (hc : coeffPoly m c = 0) : (coeffLeadingRadiusMap S m).θ c 0 = 1 := by
  rcases (coeffLeadingRadiusMap_spec S m c).2.2.2.2 with h | ⟨j, hj, _, _, _, _⟩
  · exact h
  · simp [hc, oneVarPolynomial] at hj

end CoefficientRadius

private def coeffRadius_oneVarMap (S : Setting M) {k : ℕ} (m : Fin k → (Fin 1 →₀ ℕ)) :
    Bounded.PullMap (S.C.base : Set M) (k + 1) 1 :=
  coeffRadius_minMap (coeffRadius_exprMap S (.var (Fin.natAdd k (0 : Fin 1))))
    (coeffRadius_invMap (coeffRadius_reindex (coeffLeadingRadiusMap S m) (Fin.castAdd 1)))

private theorem coeffRadius_oneVarMap_append (S : Setting M) {k : ℕ} (m : Fin k → (Fin 1 →₀ ℕ))
    (c : Fin k → VF M) (x : Fin 1 → VF M) :
    (coeffRadius_oneVarMap S m).θ (Fin.append c x) 0 =
      minPt (x 0) ((coeffLeadingRadiusMap S m).θ c 0)⁻¹ := by
  change minPt (Fin.append c x (Fin.natAdd k (0 : Fin 1)))
    ((coeffLeadingRadiusMap S m).θ (Fin.append c x ∘ Fin.castAdd 1) 0)⁻¹ = _
  rw [Fin.append_right, show Fin.append c x ∘ Fin.castAdd 1 = c from funext (Fin.append_left c x)]

/-- The Fourier transforms of the unary coefficient fibres stabilize on the punctured line,
with the minimum of the frequency coordinate and the inverse leading-term radius
as a radius code definable over the base. -/
theorem oneVar_coeff_stab_radius (S : Setting M) {k : ℕ} (m : Fin k → (Fin 1 →₀ ℕ))
    (J : JointTube S (coeffPoly m)) :
    ∃ (K : ∀ c, (fourierDist (J.dist (coeffPoly_over S m) c)).Stab)
      (ρ : Bounded.PullMap (S.C.base : Set M) (k + 1) 1),
      (∀ c, (K c).V = {x : Fin 1 → VF M | x 0 ≠ 0}) ∧
      ∀ c x, x ∈ (K c).V → ρ.θ (Fin.append c x) 0 ≠ 0 ∧
        ((K c).p x).val ≤ vfValue (ρ.θ (Fin.append c x) 0) := by
  have hfibre : ∀ c, ∃ K : (fourierDist (J.dist (coeffPoly_over S m) c)).Stab,
      K.V = {x : Fin 1 → VF M | x 0 ≠ 0} ∧
      ∀ x ∈ K.V, (K.p x).val ≤ vfValue (minPt (x 0) ((coeffLeadingRadiusMap S m).θ c 0)⁻¹) := by
    intro c
    by_cases hG : coeffPoly m c = 0
    · have hone : (1 : VF M)⁻¹ = 1 := inv_one
      rw [coeffLeadingRadiusMap_zero S m c hG, hone]
      exact (J.fibre c).oneVar_fourier_stab_zero_radius (coeffPoly_over S m c) hG
    · obtain ⟨hq, hqS, hq1, hqr, _⟩ := coeffLeadingRadiusMap_spec S m c
      exact (J.fibre c).oneVar_fourier_stab_radius (coeffPoly_over S m c) hG _ hq hqS hq1 hqr
  choose K hK using hfibre
  refine ⟨K, coeffRadius_oneVarMap S m, fun c => (hK c).1, ?_⟩
  intro c x hx
  rw [coeffRadius_oneVarMap_append]
  have hx₀ : x 0 ≠ 0 := (Set.ext_iff.mp (hK c).1 x).mp hx
  exact ⟨minPt_ne_zero hx₀ (inv_ne_zero (coeffLeadingRadiusMap_spec S m c).1), (hK c).2 x hx⟩

section ProductRadius

variable {S : Setting M} {n : ℕ}

/-- The tensor stabilization is bounded by the maximum of the two additive radius bounds. -/
theorem tensorDist_stab_radius {n₁ n₂ : ℕ} {D₁ : Dist S n₁} {D₂ : Dist S n₂}
    (K₁ : D₁.Stab) (K₂ : D₂.Stab)
    (r₁ : (Fin n₁ → VF M) → VF M) (r₂ : (Fin n₂ → VF M) → VF M)
    (h₁ : ∀ x ∈ K₁.V, r₁ x ≠ 0 ∧ (K₁.p x).val ≤ vfValue (r₁ x))
    (h₂ : ∀ x ∈ K₂.V, r₂ x ≠ 0 ∧ (K₂.p x).val ≤ vfValue (r₂ x)) :
    ∃ K : (tensorDist D₁ D₂).Stab,
      K.V = {x | x ∘ Fin.castAdd n₂ ∈ K₁.V ∧ x ∘ Fin.natAdd n₁ ∈ K₂.V} ∧
      ∀ x ∈ K.V,
        minPt (r₁ (x ∘ Fin.castAdd n₂)) (r₂ (x ∘ Fin.natAdd n₁)) ≠ 0 ∧
          (K.p x).val ≤ vfValue (minPt (r₁ (x ∘ Fin.castAdd n₂)) (r₂ (x ∘ Fin.natAdd n₁))) := by
  refine ⟨tensorDist_stab K₁ K₂, rfl, fun x hx => ?_⟩
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hne₁, hle₁⟩ := h₁ (x ∘ Fin.castAdd n₂) hx₁
  obtain ⟨hne₂, hle₂⟩ := h₂ (x ∘ Fin.natAdd n₁) hx₂
  refine ⟨minPt_ne_zero hne₁ hne₂, ?_⟩
  change (max (K₁.p (x ∘ Fin.castAdd n₂)) (K₂.p (x ∘ Fin.natAdd n₁))).val ≤ _
  rw [Monotone.map_max (f := fun γ : Gamma M => γ.val) (fun _ _ h => h), coeff_vfValue_minPt]
  exact max_le_max hle₁ hle₂

/-- Scalar multiplication preserves the domain, nonvanishing bound and radius inequality. -/
theorem Dist.Stab.kccSmul_radius {D : Dist S n} (K : D.Stab) (q : KCC S)
    (r : (Fin n → VF M) → VF M)
    (hr : ∀ x ∈ K.V, r x ≠ 0 ∧ (K.p x).val ≤ vfValue (r x)) :
    ∃ L : (D.kccSmul q).Stab, L.V = K.V ∧
      ∀ x ∈ L.V, r x ≠ 0 ∧ (L.p x).val ≤ vfValue (r x) :=
  ⟨K.kccSmul q, rfl, hr⟩

/-- The point with the largest additive valuation among the entries, with value one for the empty tuple. -/
def coeffTensorRadius : {n : ℕ} → (Fin n → VF M) → VF M
  | 0, _ => 1
  | 1, r => r 0
  | n + 2, r => minPt (coeffTensorRadius (fun i : Fin (n + 1) => r i.castSucc)) (r (Fin.last (n + 1)))

private theorem coeff_radius_iteratedTensor_one (D : Fin 1 → Dist S 1) :
    iteratedTensorDist D = D 0 := by
  apply Dist.ext_val
  intro T hST x hx c hc hcT e he heT hxe _
  obtain ⟨z, rfl⟩ : ∃ z : VF M, (fun _ : Fin 1 => z) = x :=
    ⟨x 0, coeff_radius_const_coord x⟩
  rw [val_iteratedTensorDist D T hST _ hx c hc hcT e he heT hxe, Fin.prod_univ_one]

/-- The Fourier transform of a tensor of unary distributions is stable off the coordinate
hyperplanes, with its radius bounded by the maximum of the unary bounds. In dimension zero
the bound is the valuation of one. -/
theorem iteratedTensorDist_fourier_stab_radius (D : Fin n → Dist S 1)
    (K : ∀ i, (fourierDist (D i)).Stab)
    (hK : ∀ i, (K i).V = {x : Fin 1 → VF M | x 0 ≠ 0})
    (r : Fin n → (Fin 1 → VF M) → VF M)
    (hr : ∀ i x, x ∈ (K i).V → r i x ≠ 0 ∧ ((K i).p x).val ≤ vfValue (r i x)) :
    ∃ L : (fourierDist (iteratedTensorDist D)).Stab, L.V = {x | ∀ i, x i ≠ 0} ∧
      ∀ x ∈ L.V,
        coeffTensorRadius (fun i => r i (fun _ => x i)) ≠ 0 ∧
          (L.p x).val ≤ vfValue (coeffTensorRadius (fun i => r i (fun _ => x i))) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    let L := Dist.Stab.ofUniform (fourierDist (iteratedTensorDist D)) 1 coeff_radius_one_ne_zero
      S.one_mem_base (by
        intro T hST a b ha hb hab c hc hcT e he heT hae hbe hce hcr
        have hba : b = a := Subsingleton.elim _ _
        subst b
        rfl)
    refine ⟨L, ?_, fun x _ => ?_⟩
    · ext x
      exact ⟨fun _ i => i.elim0, fun _ => Set.mem_univ x⟩
    · exact ⟨coeff_radius_one_ne_zero, le_rfl⟩
  | one =>
    rw [coeff_radius_iteratedTensor_one]
    refine ⟨K 0, ?_, fun x hx => ?_⟩
    · rw [hK]
      ext x
      change x 0 ≠ 0 ↔ ∀ i : Fin 1, x i ≠ 0
      exact (Fin.forall_fin_one (p := fun i => x i ≠ 0)).symm
    · simpa only [coeffTensorRadius, coeff_radius_const_coord] using hr 0 x hx
  | more n _ ih =>
    rw [iteratedTensorDist, fourierDist_tensorDist]
    obtain ⟨L₁, hL₁, hr₁⟩ := ih (fun i => D i.castSucc) (fun i => K i.castSucc)
      (fun i => hK i.castSucc) (fun i => r i.castSucc) (fun i => hr i.castSucc)
    obtain ⟨L, hL, hbound⟩ := tensorDist_stab_radius L₁ (K (Fin.last (n + 1)))
      (fun x => coeffTensorRadius (fun i => r i.castSucc (fun _ => x i)))
      (r (Fin.last (n + 1))) hr₁ (hr (Fin.last (n + 1)))
    refine ⟨L, ?_, fun x hx => ?_⟩
    · ext x
      rw [hL]
      change (x ∘ Fin.castAdd 1) ∈ L₁.V ∧
        (x ∘ Fin.natAdd (n + 1)) ∈ (K (Fin.last (n + 1))).V ↔ ∀ i, x i ≠ 0
      rw [hL₁, hK, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      change (∀ i : Fin (n + 1), x i.castSucc ≠ 0) ∧ x (Fin.last (n + 1)) ≠ 0 ↔
        ∀ i : Fin (n + 2), x i ≠ 0
      exact and_comm.trans (Fin.forall_iff_castSucc (P := fun i => x i ≠ 0)).symm
    · have he : (x ∘ Fin.natAdd (n + 1)) = (fun _ : Fin 1 => x (Fin.last (n + 1))) :=
        (coeff_radius_const_coord _).symm
      simpa only [coeffTensorRadius, he, Function.comp_apply,
        show ∀ i : Fin (n + 1), Fin.castAdd 1 i = i.castSucc from fun _ => rfl] using hbound x hx

end ProductRadius

private def coeffRadius_foldMaps (S : Setting M) {p : ℕ} :
    {n : ℕ} → (Fin n → Bounded.PullMap (S.C.base : Set M) p 1) →
      Bounded.PullMap (S.C.base : Set M) p 1
  | 0, _ => coeffRadius_exprMap S .one
  | 1, ρ => ρ 0
  | n + 2, ρ => coeffRadius_minMap
      (coeffRadius_foldMaps S (fun i => ρ i.castSucc)) (ρ (Fin.last (n + 1)))

private theorem coeffRadius_foldMaps_apply (S : Setting M) {p : ℕ} :
    {n : ℕ} → ∀ (ρ : Fin n → Bounded.PullMap (S.C.base : Set M) p 1) (a : Fin p → VF M),
      (coeffRadius_foldMaps S ρ).θ a 0 = coeffTensorRadius (fun i => (ρ i).θ a 0)
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | n + 2, ρ, a => by
    change minPt ((coeffRadius_foldMaps S (fun i => ρ i.castSucc)).θ a 0)
      ((ρ (Fin.last (n + 1))).θ a 0) =
      minPt (coeffTensorRadius (fun i => (ρ i.castSucc).θ a 0)) ((ρ (Fin.last (n + 1))).θ a 0)
    rw [coeffRadius_foldMaps_apply]

private def coeffRadius_factorCoords (k : ℕ) {n : ℕ} (j : Fin n) : Fin (k + 1) → Fin (k + n) :=
  Fin.addCases (Fin.castAdd n) (fun _ : Fin 1 => Fin.natAdd k j)

omit [M ⊨ Axioms.ACVF] in
private theorem coeffRadius_factorCoords_append {k n : ℕ}
    (c : Fin k → VF M) (x : Fin n → VF M) (j : Fin n) :
    Fin.append c x ∘ coeffRadius_factorCoords k j = Fin.append c (fun _ : Fin 1 => x j) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    simp [coeffRadius_factorCoords, Function.comp_apply]

private def coeffRadius_productMap (S : Setting M) {k n : ℕ}
    (ρ : Fin n → Bounded.PullMap (S.C.base : Set M) (k + 1) 1) :
    Bounded.PullMap (S.C.base : Set M) (k + n) 1 :=
  coeffRadius_foldMaps S (fun j => coeffRadius_reindex (ρ j) (coeffRadius_factorCoords k j))

private theorem coeffRadius_productMap_append (S : Setting M) {k n : ℕ}
    (ρ : Fin n → Bounded.PullMap (S.C.base : Set M) (k + 1) 1)
    (c : Fin k → VF M) (x : Fin n → VF M) :
    (coeffRadius_productMap S ρ).θ (Fin.append c x) 0 =
      coeffTensorRadius (fun j => (ρ j).θ (Fin.append c (fun _ : Fin 1 => x j)) 0) := by
  rw [coeffRadius_productMap, coeffRadius_foldMaps_apply]
  simp only [coeffRadius_reindex, coeffRadius_factorCoords_append]

/-- The Fourier transforms of a family of scaled tensor products stabilize on the
coordinatewise punctured locus. Their common radius map takes the smallest valuation
among the factor codes, with code one in dimension zero. -/
theorem iteratedTensorDist_coeff_stab_radius (S : Setting M) {k n : ℕ}
    (D : Fin n → ∀ c : Fin k → VF M, Dist (ext0 S c) 1)
    (s : ∀ c : Fin k → VF M, KCC (ext0 S c))
    (K : ∀ j c, (fourierDist (D j c)).Stab)
    (ρ : Fin n → Bounded.PullMap (S.C.base : Set M) (k + 1) 1)
    (hK : ∀ j c, (K j c).V = {x : Fin 1 → VF M | x 0 ≠ 0})
    (hρ : ∀ j c x, x ∈ (K j c).V → (ρ j).θ (Fin.append c x) 0 ≠ 0 ∧
      ((K j c).p x).val ≤ vfValue ((ρ j).θ (Fin.append c x) 0)) :
    ∃ (L : ∀ c, (fourierDist ((iteratedTensorDist (fun j => D j c)).kccSmul (s c))).Stab)
      (R : Bounded.PullMap (S.C.base : Set M) (k + n) 1),
      (∀ c, (L c).V = {x : Fin n → VF M | ∀ j, x j ≠ 0}) ∧
      (∀ c x, R.θ (Fin.append c x) 0 =
        coeffTensorRadius (fun j => (ρ j).θ (Fin.append c (fun _ : Fin 1 => x j)) 0)) ∧
      ∀ c x, x ∈ (L c).V → R.θ (Fin.append c x) 0 ≠ 0 ∧
        ((L c).p x).val ≤ vfValue (R.θ (Fin.append c x) 0) := by
  let R := coeffRadius_productMap S ρ
  have hR := coeffRadius_productMap_append S ρ
  have hfibre : ∀ c,
      ∃ L : (fourierDist ((iteratedTensorDist (fun j => D j c)).kccSmul (s c))).Stab,
        L.V = {x : Fin n → VF M | ∀ j, x j ≠ 0} ∧
        ∀ x ∈ L.V, R.θ (Fin.append c x) 0 ≠ 0 ∧
          (L.p x).val ≤ vfValue (R.θ (Fin.append c x) 0) := by
    intro c
    rw [fourierDist_kccSmul]
    obtain ⟨L, hLV, hL⟩ := iteratedTensorDist_fourier_stab_radius (fun j => D j c)
      (fun j => K j c) (fun j => hK j c) (fun j x => (ρ j).θ (Fin.append c x) 0)
      (fun j x => hρ j c x)
    have hBound : ∀ x ∈ L.V, R.θ (Fin.append c x) 0 ≠ 0 ∧
        (L.p x).val ≤ vfValue (R.θ (Fin.append c x) 0) := by
      intro x hx
      rw [show R.θ (Fin.append c x) 0 = _ from hR c x]
      exact hL x hx
    obtain ⟨L', hL'V, hL'⟩ := L.kccSmul_radius (s c) (fun x => R.θ (Fin.append c x) 0) hBound
    exact ⟨L', hL'V.trans hLV, hL'⟩
  choose L hL using hfibre
  exact ⟨L, R, fun c => (hL c).1, hR, fun c => (hL c).2⟩

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.PolyTube.oneVar_fourier_stab_radius
#print axioms FourierSection5.Bdd.PolyTube.pieces_toDist_eq_zero
#print axioms FourierSection5.Bdd.PolyTube.fourier_pieces_toDist_eq_zero
#print axioms FourierSection5.Bdd.PolyTube.oneVar_fourier_stab_zero_univ
#print axioms FourierSection5.Bdd.PolyTube.oneVar_fourier_stab_zero_radius
#print axioms FourierSection5.Bdd.Dist.Stab.not_unit_radius_of_punctured
#print axioms FourierSection5.Bdd.oneVarPolynomial_coeffPoly_coeff
#print axioms FourierSection5.Bdd.coeffLeadingRadiusMap
#print axioms FourierSection5.Bdd.coeffLeadingRadiusMap_spec
#print axioms FourierSection5.Bdd.coeffLeadingRadiusMap_zero
#print axioms FourierSection5.Bdd.oneVar_coeff_stab_radius
#print axioms FourierSection5.Bdd.tensorDist_stab_radius
#print axioms FourierSection5.Bdd.Dist.Stab.kccSmul_radius
#print axioms FourierSection5.Bdd.coeffTensorRadius
#print axioms FourierSection5.Bdd.iteratedTensorDist_fourier_stab_radius
#print axioms FourierSection5.Bdd.iteratedTensorDist_coeff_stab_radius
