import FourierSection5.QuestionCOneVar

/-!
# Fourier stabilization in Question C for one variable

Outside a base-named box containing the roots, the absolute polynomial agrees with
the absolute leading monomial. Its extension by zero on the box is unit-invariant.
The difference of the polynomial distribution and this regular distribution has
bounded support, so their Fourier stabilizations combine on the punctured line.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

local notation "VF₁" => Fin 1 → VF M
local notation "Poly₁" => MvPolynomial (Fin 1) (VF M)

omit [M ⊨ Axioms.ACVF] in
private theorem oneVar_const_coord (a : VF₁) : (fun _ : Fin 1 => a 0) = a :=
  funext fun i => congrArg a (Subsingleton.elim 0 i)

/-! ### The leading term and the coefficient-ratio radius -/

private theorem leadingPolynomial_ne_zero {G : Poly₁} (hG0 : G ≠ 0) :
    oneVarPolynomial G ≠ 0 := by
  intro h
  apply hG0
  apply (MvPolynomial.uniqueAlgEquiv (VF M) (Fin 1)).injective
  simpa only [map_zero, oneVarPolynomial] using h

private theorem oneVarCoeff_mem_base (S : Setting M) (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) (j : ℕ) :
    ((oneVarPolynomial G).coeff j).val ∈ (S.C.base : Set M) := by
  rw [oneVarPolynomial, MvPolynomial.coeff_uniqueAlgEquiv]
  exact hG _

/-- The leading coefficient of a base polynomial is named in the base. -/
theorem oneVarLeadingCoeff_mem_base (S : Setting M) (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) :
    (oneVarPolynomial G).leadingCoeff.val ∈ (S.C.base : Set M) :=
  oneVarCoeff_mem_base S G hG _

/-- The minimum of zero and the additive valuations of the nonzero lower coefficient
ratios is represented by one of the corresponding base points. -/
theorem oneVarLeadingRadius_spec (S : Setting M) (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) (hG0 : G ≠ 0) :
    let p := oneVarPolynomial G
    ∃ c : VF M, c ≠ 0 ∧ c.val ∈ (S.C.base : Set M) ∧
      (c = 1 ∨ ∃ j < p.natDegree, p.coeff j ≠ 0 ∧ c = p.coeff j / p.leadingCoeff) ∧
      1 ≤ Valued.v c ∧ ∀ j < p.natDegree, p.coeff j ≠ 0 →
        Valued.v (p.coeff j / p.leadingCoeff) ≤ Valued.v c := by
  let p := oneVarPolynomial G
  let J := (Finset.range p.natDegree).filter (fun j => p.coeff j ≠ 0)
  let ratio (j : ℕ) := p.coeff j / p.leadingCoeff
  let C := insert (1 : VF M) (J.image ratio)
  have h1 : (1 : VF M) ∈ C := Finset.mem_insert_self _ _
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image C (fun a : VF M => Valued.v a) ⟨1, h1⟩
  have hc1 : 1 ≤ Valued.v c := by
    have h := hmax 1 h1
    change Valued.v (1 : VF M) ≤ Valued.v c at h
    rwa [map_one] at h
  have hcSource : c = 1 ∨ ∃ j < p.natDegree, p.coeff j ≠ 0 ∧ c = ratio j := by
    rcases Finset.mem_insert.mp hc with hc | hc
    · exact Or.inl hc
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hj, hj0⟩ := Finset.mem_filter.mp hj
      exact Or.inr ⟨j, Finset.mem_range.mp hj, hj0, rfl⟩
  refine ⟨c, ?_, ?_, hcSource, hc1, ?_⟩
  · rcases hcSource with rfl | ⟨j, _, hj, rfl⟩
    · exact (Valuation.pos_iff _).mp (zero_lt_one.trans_le hc1)
    · exact div_ne_zero hj (Polynomial.leadingCoeff_ne_zero.mpr (leadingPolynomial_ne_zero hG0))
  · rcases hcSource with rfl | ⟨j, _, _, rfl⟩
    · exact S.one_mem_base
    · exact (S.mem_fieldBase _).mp (div_mem
        ((S.mem_fieldBase _).mpr (oneVarCoeff_mem_base S G hG j))
        ((S.mem_fieldBase _).mpr (oneVarLeadingCoeff_mem_base S G hG)))
  · intro j hj hj0
    exact hmax _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj0⟩, rfl⟩))

/-- Outside the closed box determined by the coefficient ratios, the leading monomial
strictly dominates all lower terms and computes the valuation of the polynomial. -/
theorem oneVar_valuation_eq (G : Poly₁) (hG0 : G ≠ 0) (c : VF M)
    (hc1 : 1 ≤ Valued.v c)
    (hc : ∀ j < (oneVarPolynomial G).natDegree, (oneVarPolynomial G).coeff j ≠ 0 →
      Valued.v ((oneVarPolynomial G).coeff j / (oneVarPolynomial G).leadingCoeff) ≤
        Valued.v c)
    (x : VF₁) (hx : Valued.v c < Valued.v (x 0)) :
    Valued.v (MvPolynomial.eval x G) =
      Valued.v ((oneVarPolynomial G).leadingCoeff * x 0 ^ (oneVarPolynomial G).natDegree) := by
  let p := oneVarPolynomial G
  let y := x 0
  let v : Valuation (VF M) (ModelValueGroup M) := Valued.v
  have hp := leadingPolynomial_ne_zero hG0
  have hA : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hy1 : 1 < v y := hc1.trans_lt hx
  have hy0 : 0 < v y := zero_lt_one.trans hy1
  have hA0 : 0 < v p.leadingCoeff := (Valuation.pos_iff _).mpr hA
  have heval : p.eval y = MvPolynomial.eval x G := by
    rw [← Polynomial.eval₂_id, ← MvPolynomial.eval₂_id]
    exact MvPolynomial.eval₂_uniqueAlgEquiv
  rw [← heval, Polynomial.eval_eq_sum_range]
  change v (∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * y ^ j) =
    v (p.coeff p.natDegree * y ^ p.natDegree)
  apply v.map_sum_eq_of_lt (Finset.mem_range.mpr (Nat.lt_succ_self _))
  intro j hj
  obtain ⟨hj, hjne⟩ := Finset.mem_sdiff.mp hj
  have hlt : j < p.natDegree := by
    have hjle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact lt_of_le_of_ne hjle (by simpa only [Finset.mem_singleton] using hjne)
  change v (p.coeff j * y ^ j) < v (p.leadingCoeff * y ^ p.natDegree)
  rw [map_mul, map_mul, map_pow, map_pow]
  by_cases hj0 : p.coeff j = 0
  · rw [hj0, map_zero, zero_mul]
    exact mul_pos hA0 (pow_pos hy0 _)
  · have hratio : v (p.coeff j / p.leadingCoeff) < v y := (hc j hlt hj0).trans_lt hx
    rw [map_div₀] at hratio
    have hsmall := (div_lt_iff₀ hA0).mp hratio
    calc
      _ < v p.leadingCoeff * v y ^ (j + 1) := by
        rw [pow_succ, mul_comm _ (v y), ← mul_assoc, mul_comm (v p.leadingCoeff) (v y)]
        exact mul_lt_mul_of_pos_right hsmall (pow_pos hy0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1.le (Nat.succ_le_of_lt hlt)) zero_le

/-- The coefficient-ratio box contains every root. -/
theorem oneVar_roots_mem_leadingBox (G : Poly₁) (hG0 : G ≠ 0) (c : VF M)
    (hc1 : 1 ≤ Valued.v c)
    (hc : ∀ j < (oneVarPolynomial G).natDegree, (oneVarPolynomial G).coeff j ≠ 0 →
      Valued.v ((oneVarPolynomial G).coeff j / (oneVarPolynomial G).leadingCoeff) ≤
        Valued.v c)
    {x : VF M} (hx : x ∈ oneVarRoots G) : Valued.v x ≤ Valued.v c := by
  by_contra! hout
  have hx0 : 0 < Valued.v x := zero_lt_one.trans (hc1.trans_lt hout)
  have hA := Polynomial.leadingCoeff_ne_zero.mpr (leadingPolynomial_ne_zero hG0)
  have hA0 := (Valuation.pos_iff Valued.v).mpr hA
  have heq := oneVar_valuation_eq G hG0 c hc1 hc (fun _ => x) hout
  change MvPolynomial.eval (fun _ : Fin 1 => x) G = 0 at hx
  rw [hx, map_zero, map_mul, map_pow] at heq
  exact (mul_pos hA0 (pow_pos hx0 _)).ne' heq.symm

/-! ### The unit-invariant tail -/

private theorem tail_box_clopen (e : VF M) (he : e ≠ 0) :
    IsClopen {x : VF₁ | InBox e x} := by
  have he' : Valued.v.restrict e ≠ 0 := Valued.v.restrict.ne_zero_iff.mpr he
  have h := (Valued.isClopen_closedBall (VF M) he').preimage
    (continuous_apply (0 : Fin 1) : Continuous (fun x : VF₁ => x 0))
  convert h using 1
  ext x
  have hbox : InBox e x ↔ Valued.v (x 0) ≤ Valued.v e :=
    ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  exact hbox.trans (Valuation.restrict_le_iff Valued.v).symm

private theorem tail_box_definable (T : Setting M) (e : VF M)
    (he : e.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' {x : VF₁ | InBox e x}) := by
  have h := (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) 1).inter
    (rvCode_compare_definable
      (rv_scalarCode_definable (LRV.definableFun_const (Fin 1) he))
      (rv_scalarCode_definable (Set.DefinableFun.proj LRV (i := (0 : Fin 1)))))
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => (x i).property, (FourierSection4.Bdd.v_le_iff_iLe e (x 0)).mp (hx 0)⟩
  · rintro ⟨hv, hz⟩
    let x : VF₁ := fun i => ⟨z i, hv i⟩
    refine ⟨x, fun i => ?_, rfl⟩
    rw [Subsingleton.elim i 0]
    exact (FourierSection4.Bdd.v_le_iff_iLe e (x 0)).mpr hz

/-- The monomial `A * X^d` in the polynomial ring indexed by `Fin 1`. -/
def oneVarLeadingMonomial (A : VF M) (d : ℕ) : Poly₁ :=
  MvPolynomial.C A * MvPolynomial.X 0 ^ d

private theorem oneVarLeadingMonomial_eval (A : VF M) (d : ℕ) (x : VF₁) :
    MvPolynomial.eval x (oneVarLeadingMonomial A d) = A * x 0 ^ d := by
  rw [oneVarLeadingMonomial, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- A monomial with a base coefficient has all of its coefficients in the base. -/
theorem oneVarLeadingMonomial_coeff_mem {T : Setting M} {A : VF M}
    (hA : A.val ∈ (T.C.base : Set M)) (d : ℕ) (j : Fin 1 →₀ ℕ) :
    ((oneVarLeadingMonomial A d).coeff j).val ∈ (T.C.base : Set M) := by
  rw [oneVarLeadingMonomial, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  split
  · exact hA
  · exact T.zero_mem_base

/-- The part of the box coded by `e` exterior to the box coded by `r`. -/
def oneVarTailDomain (e r : VF M) : Set VF₁ :=
  {x | InBox e x} \ {x | InBox r x}

private theorem oneVarTail_eval_ne {A e r : VF M} (hA : A ≠ 0) (d : ℕ)
    {x : VF₁} (hx : x ∈ oneVarTailDomain e r) :
    MvPolynomial.eval x (oneVarLeadingMonomial A d) ≠ 0 := by
  rw [oneVarLeadingMonomial_eval]
  have hx0 : x 0 ≠ 0 := fun hz => hx.2
    (fun i => by rw [Subsingleton.elim i 0, hz, map_zero]; exact zero_le)
  apply Valued.v.ne_zero_iff.mp
  erw [Valued.v.map_mul, Valued.v.map_pow]
  exact mul_ne_zero (Valued.v.ne_zero_iff.mpr hA) (pow_ne_zero _ (Valued.v.ne_zero_iff.mpr hx0))

private theorem tail_jac_bc {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : VF M) (ha : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) :
    kccBc hST (toKCC S (S.jac a ha haS)) = toKCC T (T.jac a ha (hST haS)) := by
  rw [kccBc_toKCC, jac_bc]

private theorem tail_jac_eq_of_valuation (T : Setting M) {a b : VF M}
    (ha : a ≠ 0) (hb : b ≠ 0) (haT : a.val ∈ (T.C.base : Set M))
    (hbT : b.val ∈ (T.C.base : Set M)) (hv : Valued.v a = Valued.v b) :
    T.jac a ha haT = T.jac b hb hbT := by
  have h := (finiteValue_eq_iff _ _ ha hb).mpr hv
  unfold Setting.jac Bounded.jD
  congr 3

private theorem tail_absPolyValue_bc {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base)
    (G : Poly₁) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (U : Set VF₁) (x : VF₁) :
    kccBc (ext0_le_of_le hST x) (absPolyValue S G hG U x) =
      absPolyValue T G (fun d => hST (hG d)) U x := by
  unfold absPolyValue
  split_ifs
  · exact tail_jac_bc _ _ _ _
  all_goals exact map_zero _

private theorem absPolyValue_eq_of_valuation (T : Setting M) (G H : Poly₁)
    (hG : ∀ j, (G.coeff j).val ∈ (T.C.base : Set M))
    (hH : ∀ j, (H.coeff j).val ∈ (T.C.base : Set M))
    {U V : Set VF₁} {x : VF₁} (hxU : x ∈ U) (hxV : x ∈ V)
    (hv : Valued.v (MvPolynomial.eval x G) = Valued.v (MvPolynomial.eval x H)) :
    absPolyValue T G hG U x = absPolyValue T H hH V x := by
  have hzero : MvPolynomial.eval x G = 0 ↔ MvPolynomial.eval x H = 0 := by
    exact Valued.v.zero_iff.symm.trans ((congrArg (· = 0) hv).to_iff.trans Valued.v.zero_iff)
  rw [absPolyValue, absPolyValue, ite_eq_left hxU, ite_eq_left hxV]
  by_cases h : MvPolynomial.eval x G = 0
  · rw [dite_eq_right (not_not_intro h), dite_eq_right (not_not_intro (hzero.mp h))]
  · rw [dite_eq_left h, dite_eq_left (h ∘ hzero.mpr)]
    exact congrArg (toKCC _) (tail_jac_eq_of_valuation _ _ _ _ _ hv)

section Tail

variable (S : Setting M) (A : VF M) (d : ℕ) (hA : A ≠ 0)
  (hAS : A.val ∈ (S.C.base : Set M)) (r : VF M) (hr : r ≠ 0)
  (hrS : r.val ∈ (S.C.base : Set M))

private def oneVarTailPiece (e : VF M) (he : e ≠ 0) : IFn (sbox S e) 1 := by
  refine absPolyIFn S (sbox S e) (base_subset_ext0 S _) (oneVarLeadingMonomial A d)
    (oneVarLeadingMonomial_coeff_mem hAS d) (oneVarTailDomain e r) ?_ ?_ ?_ ?_
  · rw [oneVarTailDomain, Set.image_sdiff vfValues_injective]
    exact (tail_box_definable _ _ (e_mem_sbox S e)).inter
      (tail_box_definable _ _ (base_subset_ext0 S _ hrS)).compl
  · exact (tail_box_clopen e he).diff (tail_box_clopen r hr)
  · exact ⟨finiteValue e he, fun _ hx i => gamma_le_vfValue_of_v_le he (hx.1 i)⟩
  · exact fun _ hx => oneVarTail_eval_ne hA d hx

private theorem valueKCC_oneVarTailPiece (e : VF M) (he : e ≠ 0) (x : VF₁) :
    valueKCC (oneVarTailPiece S A d hA hAS r hr hrS e he) x =
      absPolyValue (sbox S e) (oneVarLeadingMonomial A d)
        (oneVarLeadingMonomial_coeff_mem (base_subset_ext0 S _ hAS) d) (oneVarTailDomain e r) x :=
  valueKCC_absPolyIFn _ _ _ _ _ _ _ _ _ _ _

/-- The regular density which equals the absolute leading monomial outside the closed
box of radius v(r), and vanishes inside that box. -/
def oneVarTail : AlmostInt S 1 where
  piece := oneVarTailPiece S A d hA hAS r hr hrS
  vanish e he x hx := by
    rw [valueKCC_oneVarTailPiece, absPolyValue, ite_eq_right (fun h => hx h.1)]
  compat T hST e e' he he' heT he'T x hx hxe hxe' := by
    rw [valAt, valAt, valueKCC_ifnBc, valueKCC_ifnBc,
      valueKCC_oneVarTailPiece, valueKCC_oneVarTailPiece,
      tail_absPolyValue_bc (sbox_le hST heT), tail_absPolyValue_bc (sbox_le hST he'T)]
    have heq : (x ∈ oneVarTailDomain e r) = (x ∈ oneVarTailDomain e' r) :=
      propext ⟨fun h => ⟨hxe', h.2⟩, fun h => ⟨hxe, h.2⟩⟩
    unfold absPolyValue
    rw [heq]

/-- On each box, the tail has the absolute monomial weight on the exterior part. -/
theorem valueKCC_oneVarTail_on (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (x : VF₁) :
    valueKCC ((oneVarTail S A d hA hAS r hr hrS).on T hST e he heT) x =
      absPolyValue T (oneVarLeadingMonomial A d) (oneVarLeadingMonomial_coeff_mem (hST hAS) d)
        (oneVarTailDomain e r) x := by
  rw [AlmostInt.on, valueKCC_ifnBc]
  change kccBc _ (valueKCC (oneVarTailPiece S A d hA hAS r hr hrS e he) x) = _
  rw [valueKCC_oneVarTailPiece, tail_absPolyValue_bc (sbox_le hST heT)]

/-- Multiplication by a unit preserves the boxes and the valuation of the monomial. -/
theorem oneVarTail_unitInvariant : (oneVarTail S A d hA hAS r hr hrS).UnitInvariant := by
  intro T hST e he heT u hu huT x hx hxe
  have hbox (b : VF M) : InBox b (fun i => u * x i) ↔ InBox b x := by
    unfold InBox
    refine forall_congr' fun i => ?_
    erw [Valuation.map_mul, hu, one_mul]
  have hval : Valued.v (MvPolynomial.eval (fun i => u * x i) (oneVarLeadingMonomial A d)) =
      Valued.v (MvPolynomial.eval x (oneVarLeadingMonomial A d)) := by
    simp only [oneVarLeadingMonomial_eval]
    erw [Valued.v.map_mul, Valued.v.map_mul, Valued.v.map_pow, Valued.v.map_pow,
      Valued.v.map_mul, hu, one_mul]
  rw [valAt, valAt, valueKCC_oneVarTail_on, valueKCC_oneVarTail_on]
  by_cases hxr : InBox r x
  · rw [absPolyValue, absPolyValue,
      ite_eq_right (fun h => (h.2 ((hbox r).mpr hxr))), ite_eq_right (fun h => h.2 hxr), map_zero, map_zero]
  · have htail : x ∈ oneVarTailDomain e r := ⟨hxe, hxr⟩
    have htail' : (fun i => u * x i) ∈ oneVarTailDomain e r :=
      ⟨(hbox e).mpr hxe, fun h => hxr ((hbox r).mp h)⟩
    rw [absPolyValue, absPolyValue, ite_eq_left htail', ite_eq_left htail,
      dite_eq_left (oneVarTail_eval_ne hA d htail'), dite_eq_left (oneVarTail_eval_ne hA d htail),
      tail_jac_bc, tail_jac_bc]
    exact congrArg (toKCC T) (tail_jac_eq_of_valuation T _ _ _ _ hval)

end Tail

/-! ### The bounded-support correction -/

/-- The almost integrable leading term of `G` outside the box coded by `q`. -/
def oneVarDistTail (G : Poly₁) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (hG0 : G ≠ 0) (q : VF M) (hq : q ≠ 0) (hqS : q.val ∈ (S.C.base : Set M)) :
    AlmostInt S 1 :=
  oneVarTail S (oneVarPolynomial G).leadingCoeff (oneVarPolynomial G).natDegree
    (Polynomial.leadingCoeff_ne_zero.mpr (leadingPolynomial_ne_zero hG0))
    (oneVarLeadingCoeff_mem_base S G hG) q hq hqS

/-- The polynomial distribution and its leading term have the same value on every
ball disjoint from the coefficient-ratio box. -/
theorem oneVarDist_val_eq_tail_of_disjoint (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) (hG0 : G ≠ 0)
    (q : VF M) (hq : q ≠ 0) (hqS : q.val ∈ (S.C.base : Set M))
    (hq1 : 1 ≤ Valued.v q)
    (hqr : ∀ j < (oneVarPolynomial G).natDegree, (oneVarPolynomial G).coeff j ≠ 0 →
      Valued.v ((oneVarPolynomial G).coeff j / (oneVarPolynomial G).leadingCoeff) ≤ Valued.v q)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : VF₁) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (hae : InBox e a) (hBq : ∀ x ∈ ballV a c, ¬ InBox q x) :
    (oneVarDist G hG hG0).val T hST a ha c hc hcT e he heT =
      (oneVarDistTail G hG hG0 q hq hqS).dist.val T hST a ha c hc hcT e he heT := by
  obtain ⟨F, hF, hv, _, _⟩ := oneVarDist_val_cases G hG hG0 T hST a ha c e hc he hcT heT hae
  have hfree : ∀ z ∈ oneVarRoots G, (fun _ : Fin 1 => z) ∉ ballV a c :=
    fun z hz hB => hBq _ hB (fun _ => oneVar_roots_mem_leadingBox G hG0 q hq1 hqr hz)
  rw [hF, AlmostInt.val_dist _ T hST a ha c hc hcT e he heT hae]
  congr 1
  apply ifn_ext
  intro x
  rw [hv hfree, valueKCC_mulIFn]
  by_cases hx : x ∈ ballV a c
  · have hxbox : InBox (maxPt c e) x := by
      by_contra hxout
      exact AlmostInt.ballInBox (fun i => (hae i).trans (le_maxPt_right c e))
        (le_maxPt_left c e) x hxout hx
    have hxq := hBq x hx
    have hxlt : Valued.v q < Valued.v (x 0) := lt_of_not_ge (fun h => hxq (fun i => by
      rw [Subsingleton.elim i 0]
      exact h))
    rw [valueKCC_indBall_mem a c hc ha hcT x hx, mul_one]
    have htail := valueKCC_oneVarTail_on S (oneVarPolynomial G).leadingCoeff
      (oneVarPolynomial G).natDegree
      (Polynomial.leadingCoeff_ne_zero.mpr (leadingPolynomial_ne_zero hG0))
      (oneVarLeadingCoeff_mem_base S G hG) q hq hqS T hST (maxPt c e)
      (maxPt_ne_zero hc he) (maxPt_mem hcT heT) x
    have hxTail : x ∈ oneVarTailDomain (maxPt c e) q := ⟨hxbox, hxq⟩
    refine (absPolyValue_eq_of_valuation T G _ _ _ hx hxTail ?_).trans htail.symm
    rw [oneVarLeadingMonomial_eval]
    exact oneVar_valuation_eq G hG0 q hq1 hqr x hxlt
  · rw [valueKCC_indBall_not_mem a c hc ha hcT x hx, mul_zero, absPolyValue, ite_eq_right hx]

private theorem ifnBc_neg_oneVar {T U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (f : IFn T 1) : ifnBc hTU (-f) = -ifnBc hTU f := by
  have hzero : ifnBc hTU (0 : IFn T 1) = 0 := by
    apply ifn_ext
    intro x
    rw [valueKCC_ifnBc, valueKCC_zero', map_zero, valueKCC_zero']
  rw [← zero_sub f, ifnBc_sub', hzero, zero_sub]

private theorem valueKCC_neg_oneVar {T : Setting M} (f : IFn T 1) (x : VF₁) :
    valueKCC (-f) x = -valueKCC f x := by
  rw [← zero_sub f, valueKCC_sub', valueKCC_zero', zero_sub]

private def negOneVarAlmostInt (h : AlmostInt S 1) : AlmostInt S 1 where
  piece e he := -h.piece e he
  vanish e he x hx := by rw [valueKCC_neg_oneVar, h.vanish e he x hx, neg_zero]
  compat T hST e e' he he' heT he'T x hx hxe hxe' := by
    rw [ifnBc_neg_oneVar, ifnBc_neg_oneVar]
    have hv := h.compat T hST e e' he he' heT he'T x hx hxe hxe'
    unfold valAt at hv ⊢
    rw [valueKCC_neg_oneVar, valueKCC_neg_oneVar, RingHom.map_neg, RingHom.map_neg, hv]

private theorem val_dist_negOneVarAlmostInt (h : AlmostInt S 1)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : VF₁) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) :
    (negOneVarAlmostInt h).dist.val T hST a ha c hc hcT e he heT =
      -h.dist.val T hST a ha c hc hcT e he heT := by
  rw [AlmostInt.val_dist _ T hST a ha c hc hcT e he heT hae,
    AlmostInt.val_dist _ T hST a ha c hc hcT e he heT hae]
  have hon : (negOneVarAlmostInt h).on T hST (maxPt c e) (maxPt_ne_zero hc he)
      (maxPt_mem hcT heT) = -h.on T hST (maxPt c e) (maxPt_ne_zero hc he) (maxPt_mem hcT heT) :=
    ifnBc_neg_oneVar _ _
  rw [hon]
  have hmul (f g : IFn T 1) : mulIFn T 1 (-f) g = -mulIFn T 1 f g := by
    rw [← neg_one_smul (KCC T) f, mulIFn_kccSmul_left, neg_one_smul]
  rw [hmul, map_neg]

/-- The difference from the regular leading term has support in the coefficient-ratio box. -/
theorem oneVarDist_decompose (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) (hG0 : G ≠ 0)
    (q : VF M) (hq : q ≠ 0) (hqS : q.val ∈ (S.C.base : Set M))
    (hq1 : 1 ≤ Valued.v q)
    (hqr : ∀ j < (oneVarPolynomial G).natDegree, (oneVarPolynomial G).coeff j ≠ 0 →
      Valued.v ((oneVarPolynomial G).coeff j / (oneVarPolynomial G).leadingCoeff) ≤ Valued.v q) :
    ∃ E : Dist S 1, oneVarDist G hG hG0 = (oneVarDistTail G hG hG0 q hq hqS).dist + E ∧
      E.VanishOff q ∧ E.HasBoundedSupport := by
  let h := oneVarDistTail G hG hG0 q hq hqS
  let E := oneVarDist G hG hG0 + (negOneVarAlmostInt h).dist
  have hsplit : oneVarDist G hG hG0 = h.dist + E := by
    apply Dist.ext_val
    intro T hST a ha c hc hcT e he heT hae _
    dsimp only [E]
    rw [Dist.val_add, Dist.val_add, val_dist_negOneVarAlmostInt h T hST a ha c hc hcT e he heT hae]
    rw [add_left_comm, add_neg_cancel, add_zero]
  have hvanish (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
      (a : VF₁) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
      (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
      (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
      (hae : InBox e a) (hBq : ∀ x ∈ ballV a c, ¬ InBox q x) :
      E.val T hST a ha c hc hcT e he heT = 0 := by
    dsimp only [E]
    rw [Dist.val_add, val_dist_negOneVarAlmostInt h T hST a ha c hc hcT e he heT hae]
    rw [oneVarDist_val_eq_tail_of_disjoint G hG hG0 q hq hqS hq1 hqr T hST a ha c hc hcT
      e he heT hae hBq]
    exact add_neg_cancel _
  have hE : E.VanishOff q := by
    apply Dist.vanishOff_of_val hq hqS
    intro T hST a ha c hc hcT e he heT hae _ _ hoff
    exact hvanish T hST a ha c hc hcT e he heT hae (fun _ hx => not_inBox_of_offBox hoff hx)
  exact ⟨E, hsplit, hE, S.valueOf q hq hqS, (E.supportIn_iff_vanishOff q hq).mpr hE⟩

/-! ### Fourier stabilization -/

private def oneVarTailFourierStab (h : AlmostInt S 1) (hh : h.UnitInvariant)
    (q : VF M) (hq : q ≠ 0) (hqS : q.val ∈ (S.C.base : Set M)) : (fourierDist h.dist).Stab :=
  Dist.Stab.ofUnary (fourierDist h.dist) (finiteValue q hq) (S.finiteValue_named_of_mem q hq hqS)
    (fun T hST a b ha hb ha₀ hab c hc hcT => by
      have hv : Valued.v (b 0 - a 0) < Valued.v (a 0) :=
        (DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible (a 0) (b 0 - a 0)).mp
          ((le_max_left _ _).trans_lt hab)
      have heq := h.fourierDist_ball_eq_of_sub_lt hh T hST (a 0) (b 0) c
        (ha 0) (hb 0) ha₀ hv hc hcT
      simpa only [oneVar_const_coord a, oneVar_const_coord b] using heq)

private theorem oneVarSumFourierStab (h : AlmostInt S 1) (hh : h.UnitInvariant)
    (E : Dist S 1) (q : VF M) (hq : q ≠ 0) (hqS : q.val ∈ (S.C.base : Set M))
    (hE : E.VanishOff q) :
    ∃ K : (fourierDist (h.dist + E)).Stab, K.V = {a | a 0 ≠ 0} := by
  let K := (oneVarTailFourierStab h hh q hq hqS).add (fourierDist_stab_of_vanishOff E hq hqS hE)
  have hKV : K.V = {a | a 0 ≠ 0} := by
    change {a : VF₁ | a ≠ 0} ∩ Set.univ = _
    rw [Set.inter_univ]
    ext a
    change a ≠ 0 ↔ a 0 ≠ 0
    constructor
    · intro ha ha₀
      apply ha
      rw [← oneVar_const_coord a, ha₀]
      rfl
    · intro ha ha₀
      exact ha (congrFun ha₀ 0)
  rw [fourierDist_add]
  exact ⟨K, hKV⟩

/-- The Fourier transform of the one-variable polynomial distribution stabilizes off zero. -/
theorem oneVarDist_fourier_stab (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) (hG0 : G ≠ 0) :
    ∃ K : (fourierDist (oneVarDist G hG hG0)).Stab, K.V = {x | x 0 ≠ 0} := by
  obtain ⟨q, hq, hqS, _, hq1, hqr⟩ := oneVarLeadingRadius_spec S G hG hG0
  obtain ⟨E, hsplit, hE, _⟩ := oneVarDist_decompose G hG hG0 q hq hqS hq1 hqr
  rw [hsplit]
  exact oneVarSumFourierStab _ (oneVarTail_unitInvariant S _ _ _ _ q hq hqS) E q hq hqS hE

/-- Question C for polynomials in one variable, unconditional. -/
theorem questionC_oneVar (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) (hG0 : G ≠ 0) :
    ∃ D : Dist S 1,
      (∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
        (U : Set VF₁) (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
        (hUcl : IsClopen U) (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
        (f : IFn T 1), (∀ x, valueKCC f x = absPolyValue T G (fun d => hST (hG d)) U x) →
          D.funct T hST (clopenIndicator T U hU hUcl hUb) = integralIFn T 1 f) ∧
      ∃ K : (fourierDist D).Stab, K.V = {x | x 0 ≠ 0} :=
  ⟨oneVarDist G hG hG0, oneVarDist_agree_of_values G hG hG0, oneVarDist_fourier_stab G hG hG0⟩

set_option pp.fullNames true

#print axioms oneVarLeadingCoeff_mem_base
#print axioms oneVarLeadingRadius_spec
#print axioms oneVar_valuation_eq
#print axioms oneVar_roots_mem_leadingBox
#print axioms oneVarLeadingMonomial_coeff_mem
#print axioms oneVarTail
#print axioms valueKCC_oneVarTail_on
#print axioms oneVarTail_unitInvariant
#print axioms oneVarDistTail
#print axioms oneVarDist_val_eq_tail_of_disjoint
#print axioms oneVarDist_decompose
#print axioms oneVarDist_fourier_stab
#print axioms questionC_oneVar

end FourierSection5.Bdd
