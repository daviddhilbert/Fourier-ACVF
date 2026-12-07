import FourierSection5.QuestionCHypotheses
import FourierSection5.QuestionCPoly
import Mathlib.Algebra.Group.ForwardDiff

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section9
open DiamondIntegral.Section2 FourierSection2
open scoped BigOperators

namespace FourierSection5.SpecHK

section ShiftEstimate

open Polynomial

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- In the multiplicative valuation order, some value on the arithmetic progression
has valuation at least that of the top finite difference. -/
private theorem shifted_eval_ge (v : Valuation K Γ) (P : Polynomial K) (hP : P ≠ 0)
    (pi z : K) (hpi : pi ≠ 0) (hUnits : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) :
    ∃ i : ℕ, i ≤ P.natDegree ∧
      v P.leadingCoeff * v pi ^ P.natDegree ≤ v (P.eval (z + (i : K) * pi)) := by
  let d := P.natDegree
  let A : Polynomial K := C pi * X + C z
  let R := P.comp A
  have hdegA : A.natDegree = 1 := natDegree_linear hpi
  have hdeg : R.natDegree = d := by simp [R, natDegree_comp, hdegA, d]
  have hlead : R.leadingCoeff = P.leadingCoeff * pi ^ d := by
    rw [show R = P.comp A from rfl, leadingCoeff_comp (by simp [hdegA])]
    rw [show A.leadingCoeff = pi from leadingCoeff_linear hpi]
  have hdiff : (fwdDiff (1 : K))^[d] R.eval 0 =
      P.leadingCoeff * pi ^ d * (d.factorial : K) := by
    have h := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial R) (0 : K)
    rw [hdeg] at h
    change (fwdDiff (1 : K))^[d] R.eval 0 = R.leadingCoeff * (d.factorial : K) at h
    simpa only [hlead] using h
  have hvalue : v ((fwdDiff (1 : K))^[d] R.eval 0) = v P.leadingCoeff * v pi ^ d := by
    rw [hdiff, map_mul, hUnits _ (Nat.factorial_ne_zero _), mul_one, map_mul, map_pow]
  have hpos : 0 < v P.leadingCoeff * v pi ^ d :=
    mul_pos (zero_lt_iff.mpr (v.ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hP)))
      (pow_pos (zero_lt_iff.mpr (v.ne_zero_iff.mpr hpi)) _)
  have hNat (n : ℕ) : v (n : K) ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    · rw [hUnits _ hn]
  by_contra h
  push Not at h
  have hlt : v ((fwdDiff (1 : K))^[d] R.eval 0) < v P.leadingCoeff * v pi ^ d := by
    rw [fwdDiff_iter_eq_sum_shift]
    refine v.map_sum_lt' hpos fun i hi => ?_
    have hEval : R.eval (0 + i • (1 : K)) = P.eval (z + (i : K) * pi) := by
      change (P.comp (C pi * X + C z)).eval (0 + i • (1 : K)) = _
      rw [eval_comp, eval_add, eval_C_mul, eval_X, eval_C, zero_add, nsmul_eq_mul, mul_one]
      rw [mul_comm pi, add_comm]
    rw [zsmul_eq_mul, map_mul, hEval]
    refine (mul_le_of_le_one_left zero_le ?_).trans_lt (h i (by
      have := Finset.mem_range.mp hi
      omega))
    push_cast
    rw [map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul]
    exact hNat _
  exact (lt_irrefl _ (hvalue ▸ hlt))

private theorem eval_valuation_le (v : Valuation K Γ) (P : Polynomial K)
    (c : Γ) (hCoeff : ∀ k, v (P.coeff k) ≤ c⁻¹) (z : K) :
    v (P.eval z) ≤ c⁻¹ * max 1 (v z) ^ P.natDegree := by
  rw [eval_eq_sum_range]
  refine v.map_sum_le fun k hk => ?_
  rw [map_mul, map_pow]
  have hk' : k ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hp := (pow_le_pow_left₀ zero_le (le_max_right 1 (v z)) k).trans
    (pow_le_pow_right₀ (le_max_left 1 (v z)) hk')
  exact mul_le_mul (hCoeff k) hp zero_le zero_le

private theorem eval_valuation_of_large (v : Valuation K Γ) (P : Polynomial K)
    (c : Γ) (hc : 0 < c) (hc1 : c < 1)
    (hCoeff : ∀ k, v (P.coeff k) ≤ c⁻¹) (hLead : c ≤ v P.leadingCoeff)
    (z : K) (hz : c⁻¹ ^ 2 < v z) :
    v (P.eval z) = v P.leadingCoeff * v z ^ P.natDegree := by
  have hz1 : 1 < v z := (one_le_pow₀ ((one_le_inv₀ hc).mpr hc1.le)).trans_lt hz
  have hstep : c⁻¹ < c * v z := by
    have h := mul_lt_mul_of_pos_left hz hc
    rwa [pow_two, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h
  calc
    v (P.eval z) = v (P.coeff P.natDegree * z ^ P.natDegree) := by
      rw [eval_eq_sum_range]
      refine v.map_sum_eq_of_lt (Finset.mem_range.mpr (Nat.lt_succ_self _)) fun k hk => ?_
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hk
      have hk' : k + 1 ≤ P.natDegree := by
        have := Finset.mem_range.mp h₁
        have := Finset.notMem_singleton.mp h₂
        omega
      rw [map_mul, map_mul, map_pow, map_pow, coeff_natDegree]
      calc
        v (P.coeff k) * v z ^ k ≤ c⁻¹ * v z ^ k :=
          mul_le_mul_of_nonneg_right (hCoeff k) zero_le
        _ < (c * v z) * v z ^ k :=
          mul_lt_mul_of_pos_right hstep (pow_pos (zero_lt_one.trans hz1) _)
        _ = c * v z ^ (k + 1) := by rw [pow_succ']; ac_rfl
        _ ≤ c * v z ^ P.natDegree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1.le hk') hc.le
        _ ≤ v P.leadingCoeff * v z ^ P.natDegree :=
          mul_le_mul_of_nonneg_right hLead zero_le
    _ = _ := by rw [map_mul, map_pow, coeff_natDegree]

/-- A single shift bounds all evaluations below, relative to the size of the shifted point. -/
private theorem exists_quantitative_shift (v : Valuation K Γ) {m : ℕ}
    (P : Fin m → Polynomial K) (c : Γ) (hc : 0 < c) (hc1 : c < 1)
    (pi : K) (hpi : c ≤ v pi) (hpi1 : v pi ≤ 1)
    (hCoeff : ∀ j k, v ((P j).coeff k) ≤ c⁻¹)
    (hLead : ∀ j, c ≤ v (P j).leadingCoeff)
    (hUnits : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (z₀ : K) :
    let D := ∑ j, (P j).natDegree
    ∃ i : ℕ, i ≤ D ∧
      ∀ j, c ^ (3 * D + 2 * m + 1) * max 1 (v (z₀ + (i : K) * pi)) ^ (P j).natDegree ≤
        v ((P j).eval (z₀ + (i : K) * pi)) := by
  let D := ∑ j, (P j).natDegree
  change ∃ i : ℕ, i ≤ D ∧ _
  have hcInv1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hc1.le
  have hpow : c ^ (3 * D + 2 * m + 1) ≤ c ^ 1 :=
    (pow_le_pow_iff_right_of_lt_one₀ hc hc1).mpr (by omega)
  by_cases hlarge : c⁻¹ ^ 2 < v z₀
  · have hz₀1 : 1 < v z₀ := (one_le_pow₀ hcInv1).trans_lt hlarge
    refine ⟨0, Nat.zero_le _, fun j => ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero, max_eq_right hz₀1.le]
    rw [eval_valuation_of_large v (P j) c hc hc1 (hCoeff j) (hLead j) z₀ hlarge]
    rw [pow_one] at hpow
    exact mul_le_mul_of_nonneg_right (hpow.trans (hLead j)) zero_le
  let Q := ∏ j, P j
  have hP (j) : P j ≠ 0 := by
    intro h
    have hh := hLead j
    rw [h, leadingCoeff_zero, map_zero] at hh
    exact (not_le_of_gt hc) hh
  have hQdeg : Q.natDegree = D := natDegree_prod _ _ (fun j _ => hP j)
  have hQlead : c ^ m ≤ v Q.leadingCoeff := by
    rw [show Q = ∏ j, P j from rfl, leadingCoeff_prod, map_prod]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin m => c)
        (fun _ _ => hc.le) (fun j _ => hLead j))
  obtain ⟨i, hi, hQi⟩ := shifted_eval_ge v Q (Finset.prod_ne_zero_iff.mpr (fun j _ => hP j)) pi z₀
    (v.ne_zero_iff.mp (hc.trans_le hpi).ne') hUnits
  rw [hQdeg] at hi hQi
  let z := z₀ + (i : K) * pi
  let x := max 1 (v z)
  have hx : 0 < x := zero_lt_one.trans_le (le_max_left _ _)
  have hxUpper : x ≤ c⁻¹ ^ 2 := by
    have h₁ : 1 ≤ c⁻¹ ^ 2 := one_le_pow₀ hcInv1
    refine max_le h₁ (v.map_add_le (le_of_not_gt hlarge) ?_)
    rw [map_mul]
    have hNat : v (i : K) ≤ 1 := by
      by_cases hi0 : i = 0
      · simp [hi0]
      · rw [hUnits _ hi0]
    exact (mul_le_of_le_one_left zero_le hNat).trans (hpi1.trans h₁)
  have hProd : c ^ (D + m) ≤ v (Q.eval z) := by
    rw [add_comm, pow_add]
    refine (mul_le_mul hQlead (pow_le_pow_left₀ hc.le hpi D) zero_le zero_le).trans hQi
  -- After scaling, all factors are at most one, so each is at least their product.
  let norm : Fin m → Γ := fun j => c * v ((P j).eval z) / x ^ (P j).natDegree
  have hNormLe (j) : norm j ≤ 1 := by
    apply (div_le_one₀ (pow_pos hx _)).mpr
    calc
      c * v ((P j).eval z) ≤ c * (c⁻¹ * x ^ (P j).natDegree) :=
        mul_le_mul_of_nonneg_left (eval_valuation_le v (P j) c (hCoeff j) z) hc.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hNormProd : c ^ (3 * D + 2 * m) ≤ ∏ j, norm j := by
    simp only [norm, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, ← map_prod, ← eval_prod]
    change c ^ (3 * D + 2 * m) ≤ c ^ m * v (Q.eval z) / x ^ D
    apply (le_div_iff₀ (pow_pos hx _)).mpr
    calc
      c ^ (3 * D + 2 * m) * x ^ D ≤ c ^ (3 * D + 2 * m) * (c⁻¹ ^ 2) ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxUpper _) zero_le
      _ = c ^ m * c ^ (D + m) := by
        rw [show c ^ (3 * D + 2 * m) = (c ^ m * c ^ (D + m)) * c ^ (2 * D) by
          rw [← pow_add, ← pow_add]
          congr 1
          omega]
        rw [← pow_mul, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), mul_one]
      _ ≤ c ^ m * v (Q.eval z) := mul_le_mul_of_nonneg_left hProd zero_le
  refine ⟨i, hi, fun j => ?_⟩
  have hjProd : (∏ l, norm l) ≤ ∏ l ∈ ({j} : Finset (Fin m)), norm l :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _) (fun _ _ => zero_le)
      (fun l _ _ => hNormLe l)
  have hj : c ^ (3 * D + 2 * m) ≤ norm j := hNormProd.trans (by simpa using hjProd)
  have hEval := (le_div_iff₀ (pow_pos hx ((P j).natDegree))).mp hj
  exact (mul_le_mul_of_nonneg_right ((pow_le_pow_iff_right_of_lt_one₀ hc hc1).mpr
    (Nat.le_succ _)) zero_le).trans (hEval.trans (mul_le_of_le_one_left zero_le hc1.le))

end ShiftEstimate

section Coefficients

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private noncomputable def phasePolynomial810 {n : ℕ}
    (Q : MvPolynomial (Fin (n + 1)) (VF M)) : Polynomial (MvPolynomial (Fin n) (VF M)) :=
  MvPolynomial.optionEquivLeft (VF M) (Fin n) (MvPolynomial.rename finSuccEquivLast Q)

private theorem phaseCoeff_mem_base810 {n : ℕ} (S : Setting M)
    {Q : MvPolynomial (Fin (n + 1)) (VF M)}
    (hQ : ∀ d, (Q.coeff d).val ∈ (S.C.base : Set M)) (k : ℕ) (d : Fin n →₀ ℕ) :
    (((phasePolynomial810 Q).coeff k).coeff d).val ∈ (S.C.base : Set M) := by
  rw [phasePolynomial810, MvPolynomial.optionEquivLeft_coeff_coeff]
  let e := (finSuccEquivLast (n := n))
  let d' := Finsupp.equivMapDomain e.symm (d.optionElim k)
  have h : Finsupp.mapDomain e d' = d.optionElim k := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext i
    simp [d']
  change ((MvPolynomial.rename e Q).coeff (d.optionElim k)).val ∈ _
  rw [← h, MvPolynomial.coeff_rename_mapDomain e e.injective]
  exact hQ _

private theorem phaseEval810 {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) (VF M))
    (a : Fin n → VF M) (z : VF M) :
    Polynomial.eval z ((phasePolynomial810 Q).map (MvPolynomial.eval a)) =
      MvPolynomial.eval (Fin.snoc a z) Q := by
  rw [phasePolynomial810, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename]
  have he : (fun x => Option.elim x z a) ∘ finSuccEquivLast = Fin.snoc a z := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [he]

private theorem rv_eq_of_sub_lt810 {x y : VF M} (h : Valued.v (x - y) < Valued.v y) :
    SpecialTransformations.Section5.rv x = SpecialTransformations.Section5.rv y := by
  have hy : y ≠ 0 := by
    intro hy
    rw [hy, map_zero] at h
    exact (not_lt_of_ge zero_le) h
  apply (DiamondIntegral.Section6.rv_eq_iff_value_close hy).mpr
  exact (DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible _ _).mpr h

private theorem valuation_nat_unit810 (S : Setting M) (k : ℕ) (hk : k ≠ 0) :
    Valued.v (k : VF M) = 1 := by
  let v : Valuation (VF M) (ModelValueGroup M) := Valued.v
  let : CharZero (IsLocalRing.ResidueField v.valuationSubring) :=
    SpecialTransformations.Section7.residueField_charZero_of_model00 v modelValued_compatible S.C.model00
  let x : v.valuationSubring := k
  have hx : v (k : VF M) ≤ 1 := x.property
  refine hx.antisymm (le_of_not_gt fun hl => ?_)
  have hz := (IsLocalRing.residue_eq_zero_iff x).mpr (v.mem_maximalIdeal_iff.mpr hl)
  exact (Nat.cast_ne_zero.mpr hk : (k : IsLocalRing.ResidueField v.valuationSubring) ≠ 0)
    (by simpa only [x, map_natCast] using hz)

end Coefficients

section DefinableRadius

open Classical DiamondIntegral.Section6
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section8

variable {M : Type} [sM : LRV.Structure M] [M ⊨ Axioms.ACVF] {n : ℕ}

private theorem lemma810_polynomial_code (S : Setting M) (p : MvPolynomial (Fin n) (VF M))
    (hp : ∀ d, (p.coeff d).val ∈ (S.C.base : Set M)) :
    ∃ F : (Fin n → M) → M, (S.C.base : Set M).DefinableFun LRV F ∧
      ∀ a, F (vfValues a) = (p.eval a).val := by
  have hcode := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0) p hp
  change @Set.DefinableFun M LRV (@CanonicalStructure.normalize M sM) _ _
    (SpecialTransformations.Section5.mvPolynomialCode p) at hcode
  rw [normalize_eq_of_isCanonical S.hc] at hcode
  refine ⟨fun x => SpecialTransformations.Section5.mvPolynomialCode (m := 0) p
    (Sum.elim x Fin.elim0), hcode.comp (g := fun x => Sum.elim x Fin.elim0) ?_, ?_⟩
  · rintro (i | i)
    · exact Set.DefinableFun.proj LRV
    · exact i.elim0
  · intro a
    exact SpecialTransformations.Section5.mvPolynomialCode_eq p _ a (fun _ => rfl)

private theorem lemma810_nonzero_locus_definable (S : Setting M)
    (p : MvPolynomial (Fin n) (VF M))
    (hp : ∀ d, (p.coeff d).val ∈ (S.C.base : Set M)) :
    (S.C.base : Set M).Definable LRV (vfValues '' {a | p.eval a ≠ 0}) := by
  obtain ⟨F, hF, hval⟩ := lemma810_polynomial_code S p hp
  have hzero : (S.C.base : Set M).DefinableFun LRV (fun _ : Fin n → M => (0 : VF M).val) :=
    LRV.definableFun_const _ S.zero_mem_base
  convert (vfRawUniverse_definable (S.C.base : Set M) n).inter
    (hF.ofPred_eq hzero).compl using 1
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i => (a i).property, fun h =>
      ha (Subtype.ext ((hval a).symm.trans h))⟩
  · rintro ⟨hz, hn⟩
    let a : Fin n → VF M := fun i => ⟨z i, hz i⟩
    exact ⟨a, fun h => hn ((hval a).trans (congrArg Subtype.val h)), rfl⟩

private theorem lemma810_nonzero_product_locus_definable (S : Setting M) {m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) (VF M))
    (hP : ∀ j d, ((P j).coeff d).val ∈ (S.C.base : Set M)) :
    (S.C.base : Set M).Definable LRV (vfValues '' {a | (∏ j, (P j).eval a) ≠ 0}) := by
  have h := Set.definable_iInter_of_finite (fun j =>
    lemma810_nonzero_locus_definable S (P j) (hP j))
  convert (vfRawUniverse_definable (S.C.base : Set M) n).inter h using 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i => (a i).property, fun j =>
      ⟨a, Finset.prod_ne_zero_iff.mp ha j (Finset.mem_univ j), rfl⟩⟩
  · rintro ⟨hz, h⟩
    let a : Fin n → VF M := fun i => ⟨z i, hz i⟩
    refine ⟨a, Finset.prod_ne_zero_iff.mpr (fun j _ => ?_), rfl⟩
    obtain ⟨b, hb, hbz⟩ := h j
    rwa [← vfValues_injective (show vfValues b = vfValues a from hbz)]

private noncomputable def lemma810_min_code (v w : M) : M :=
  if iLe (iRv w) (iRv v) then v else w

private theorem lemma810_min_code_definable (S : Setting M) {F G : (Fin n → M) → M}
    (hF : (S.C.base : Set M).DefinableFun LRV F) (hG : (S.C.base : Set M).DefinableFun LRV G) :
    (S.C.base : Set M).DefinableFun LRV (fun z => lemma810_min_code (F z) (G z)) :=
  Set.DefinableFun.ite (rvCode_compare_definable (rv_scalarCode_definable hG)
    (rv_scalarCode_definable hF)) hF hG

private theorem lemma810_min_code_val (v w : VF M) :
    lemma810_min_code v.val w.val = (FourierSection5.Bdd.minPt v w).val := by
  change (if VFValued.predV v w then v.val else w.val) = (FourierSection5.Bdd.minPt v w).val
  simp only [modelValued_compatible, FourierSection5.Bdd.minPt]
  split_ifs <;> rfl

/-- Select a nonzero element of minimum valuation from `pi` and the nonzero polynomial
values and their inverses. -/
private theorem exists_lemma810_radius_scale (S : Setting M) (pi : VF M)
    (hpiS : pi.val ∈ (S.C.base : Set M)) (hpi : pi ≠ 0)
    (polys : List (MvPolynomial (Fin n) (VF M)))
    (hpolys : ∀ p ∈ polys, ∀ d, (p.coeff d).val ∈ (S.C.base : Set M)) :
    ∃ (g : (Fin n → VF M) → VF M) (G : (Fin n → M) → M),
      (S.C.base : Set M).DefinableFun LRV G ∧
      (∀ a, G (vfValues a) = (g a).val) ∧
      (∀ a, g a ≠ 0) ∧ (∀ a, Valued.v (g a) ≤ Valued.v pi) ∧
      (∀ a p, p ∈ polys → p.eval a ≠ 0 →
        Valued.v (g a) ≤ Valued.v (p.eval a) ∧ Valued.v (p.eval a) ≤ (Valued.v (g a))⁻¹) := by
  induction polys with
  | nil =>
    exact ⟨fun _ => pi, fun _ => pi.val, LRV.definableFun_const _ hpiS,
      fun _ => rfl, fun _ => hpi, fun _ => le_rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨g, G, hG, hGval, hg, hgpi, hgb⟩ :=
      ih (fun q hq => hpolys q (List.mem_cons_of_mem _ hq))
    obtain ⟨F, hF, hFval⟩ := lemma810_polynomial_code S p (hpolys p (List.mem_cons_self ..))
    let I (z : Fin n → M) : M := FourierSection2.Bounded.invCode (F z)
    have hI : (S.C.base : Set M).DefinableFun LRV I :=
      (FourierSection2.Bounded.invCode_definableFun (S.C.base : Set M) (0 : Fin 1)).comp
        (g := fun z _ => F z) (fun _ => hF)
    have hz : (S.C.base : Set M).DefinableFun LRV (fun _ : Fin n → M => (0 : VF M).val) :=
      LRV.definableFun_const _ S.zero_mem_base
    let k (a : Fin n → VF M) : VF M := if p.eval a = 0 then g a else
      FourierSection5.Bdd.minPt (FourierSection5.Bdd.minPt (g a) (p.eval a)) (p.eval a)⁻¹
    let K (z : Fin n → M) : M := if F z = (0 : VF M).val then G z else
      lemma810_min_code (lemma810_min_code (G z) (F z)) (I z)
    have hK : (S.C.base : Set M).DefinableFun LRV K :=
      Set.DefinableFun.ite (hF.ofPred_eq hz) hG
        (lemma810_min_code_definable S (lemma810_min_code_definable S hG hF) hI)
    have hkg (a : Fin n → VF M) : Valued.v (k a) ≤ Valued.v (g a) := by
      unfold k
      split_ifs
      · exact le_rfl
      · exact (FourierSection5.Bdd.minPt_le_left _ _).trans
          (FourierSection5.Bdd.minPt_le_left _ _)
    have hk (a : Fin n → VF M) : k a ≠ 0 := by
      unfold k
      split_ifs with h
      · exact hg a
      · exact FourierSection5.Bdd.minPt_ne_zero
          (FourierSection5.Bdd.minPt_ne_zero (hg a) h) (inv_ne_zero h)
    refine ⟨k, K, hK, ?_, hk, fun a => (hkg a).trans (hgpi a), ?_⟩
    · intro a
      have hzero : F (vfValues a) = (0 : VF M).val ↔ p.eval a = 0 :=
        (hFval a) ▸ Subtype.val_injective.eq_iff
      simp only [K, k, hzero]
      split_ifs
      · exact hGval a
      · simp only [I, hGval a, hFval a, FourierSection2.Bounded.invCode_val,
          lemma810_min_code_val]
    · intro a q hq hq0
      have hkpos : 0 < Valued.v (k a) :=
        pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr (hk a))
      rcases List.mem_cons.mp hq with hqp | hmem
      · subst q
        refine ⟨?_, ?_⟩
        · simpa only [k, ite_eq_right hq0] using
            (FourierSection5.Bdd.minPt_le_left
              (FourierSection5.Bdd.minPt (g a) (p.eval a)) (p.eval a)⁻¹).trans
              (FourierSection5.Bdd.minPt_le_right (g a) (p.eval a))
        have hb := FourierSection5.Bdd.minPt_le_right
          (FourierSection5.Bdd.minPt (g a) (p.eval a)) (p.eval a)⁻¹
        have hinv : Valued.v ((p.eval a : VF M)⁻¹) = (Valued.v (p.eval a))⁻¹ :=
          Valued.v.map_inv (p.eval a)
        exact (le_inv_comm₀ hkpos (pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr hq0))).mp
          (by simpa only [k, ite_eq_right hq0] using hb.trans_eq hinv)
      · obtain ⟨hl, hu⟩ := hgb a q hmem hq0
        exact ⟨(hkg a).trans hl, hu.trans (inv_anti₀ hkpos (hkg a))⟩

private noncomputable def lemma810_pow_code (G : (Fin n → M) → M)
    (z : Fin n → M) : ℕ → M
  | 0 => (1 : VF M).val
  | k + 1 => iVFMul (lemma810_pow_code G z k) (G z)

/-- The graph of a fixed power of a definable function restricts to a definable graph on
a definable set of VF tuples. -/
private theorem lemma810_definable_pow_graph (S : Setting M)
    {U : Set (Fin n → VF M)} (hU : (S.C.base : Set M).Definable LRV (vfValues '' U))
    {g : (Fin n → VF M) → VF M} {G : (Fin n → M) → M}
    (hG : (S.C.base : Set M).DefinableFun LRV G)
    (hval : ∀ a, G (vfValues a) = (g a).val) (N : ℕ) :
    (S.C.base : Set M).Definable LRV
      (Set.range fun a : U => Fin.snoc (vfValues a.val) ((g a.val) ^ N).val) := by
  let powCode := lemma810_pow_code G
  have hD (k : ℕ) : (S.C.base : Set M).DefinableFun LRV (fun z => powCode z k) := by
    induction k with
    | zero => exact LRV.definableFun_const _ S.one_mem_base
    | succ k ih => exact scalarMulCode_definable ih hG
  have hP (a : Fin n → VF M) (k : ℕ) : powCode (vfValues a) k = ((g a) ^ k).val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change iVFMul (powCode (vfValues a) k) (G (vfValues a)) = ((g a) ^ (k + 1)).val
      rw [ih, hval a, pow_succ]
      rfl
  have hComp : (S.C.base : Set M).DefinableFun LRV
      (fun z : Fin (n + 1) → M => powCode (Fin.init z) N) :=
    (hD N).comp (g := Fin.init) (fun _ => Set.DefinableFun.proj LRV)
  have hLast : (S.C.base : Set M).DefinableFun LRV
      (fun z : Fin (n + 1) → M => z (Fin.last n)) := Set.DefinableFun.proj LRV
  convert (hU.preimage_comp Fin.castSucc).inter (hComp.ofPred_eq hLast) using 1
  ext z
  change (∃ a : U, Fin.snoc (vfValues a.val) ((g a.val) ^ N).val = z) ↔
    (Fin.init z ∈ vfValues '' U ∧ powCode (Fin.init z) N = z (Fin.last n))
  constructor
  · rintro ⟨a, rfl⟩
    rw [Fin.init_snoc, Fin.snoc_last]
    exact ⟨⟨a, a.property, rfl⟩, hP a N⟩
  · rintro ⟨⟨a, ha, hz⟩, he⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    change Fin.snoc (vfValues a) ((g a) ^ N).val = z
    rw [← hP, hz, he, Fin.snoc_init_self]

end DefinableRadius

section Variation

open MvPolynomial
open FourierSection5.Bdd FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {n : ℕ}

/-- On a box of size `t ≥ 1`, a polynomial admits a bound and a Lipschitz bound
with the same constant, given by a base value times a fixed power of `t`. -/
private theorem polynomial_box_bound810 (S : Setting M)
    (G : MvPolynomial (Fin n) (VF M)) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) :
    ∃ (l : VF M) (N : ℕ), l.val ∈ (S.C.base : Set M) ∧ 1 ≤ Valued.v l ∧
      ∀ (t δ : ModelValueGroup M) (x y : Fin n → VF M), 1 ≤ t →
        (∀ i, Valued.v (x i) ≤ t) → (∀ i, Valued.v (y i) ≤ t) →
        (∀ i, Valued.v (x i - y i) ≤ δ) →
        Valued.v (eval x G) ≤ Valued.v l * t ^ N ∧
        Valued.v (eval x G - eval y G) ≤ Valued.v l * t ^ N * δ := by
  classical
  let P : MvPolynomial (Fin n) S.fieldBase.field :=
    ∑ d ∈ G.support, monomial d ⟨G.coeff d, (S.mem_fieldBase _).mpr (hG d)⟩
  have hP : MvPolynomial.map S.fieldBase.field.subtype P = G := by
    simp only [P, map_sum, map_monomial]
    exact G.as_sum.symm
  rw [← hP]
  simp only [← eval₂_eq_eval_map]
  induction P using MvPolynomial.induction_on with
  | C a =>
    let v : Valuation (VF M) (ModelValueGroup M) := Valued.v
    let l := maxPt (S.fieldBase.field.subtype a) 1
    have hl : 1 ≤ Valued.v l := by
      have h : v 1 ≤ v l := le_maxPt_right _ _
      rwa [map_one] at h
    refine ⟨l, 0, maxPt_mem ((S.mem_fieldBase a).mp a.property) S.one_mem_base, hl, ?_⟩
    intro t δ x y ht hx hy hd
    rw [eval₂_C, eval₂_C, pow_zero, mul_one, sub_self, map_zero]
    exact ⟨le_maxPt_left _ _, zero_le⟩
  | add P Q hP hQ =>
    obtain ⟨l, N, hl, hl₁, hP⟩ := hP
    obtain ⟨r, K, hr, hr₁, hQ⟩ := hQ
    let b := maxPt l r
    refine ⟨b, max N K, maxPt_mem hl hr, hl₁.trans (le_maxPt_left l r), ?_⟩
    intro t δ x y ht hx hy hd
    obtain ⟨hPx, hPd⟩ := hP t δ x y ht hx hy hd
    obtain ⟨hQx, hQd⟩ := hQ t δ x y ht hx hy hd
    have hbP : Valued.v l * t ^ N ≤ Valued.v b * t ^ max N K :=
      mul_le_mul' (le_maxPt_left l r) (pow_le_pow_right' ht (le_max_left N K))
    have hbQ : Valued.v r * t ^ K ≤ Valued.v b * t ^ max N K :=
      mul_le_mul' (le_maxPt_right l r) (pow_le_pow_right' ht (le_max_right N K))
    simp only [eval₂_add]
    refine ⟨Valuation.map_add_le _ (hPx.trans hbP) (hQx.trans hbQ), ?_⟩
    rw [add_sub_add_comm]
    exact Valuation.map_add_le _ (hPd.trans (mul_le_mul' hbP le_rfl))
      (hQd.trans (mul_le_mul' hbQ le_rfl))
  | mul_X P i hP =>
    obtain ⟨l, N, hl, hl₁, hP⟩ := hP
    refine ⟨l, N + 1, hl, hl₁, ?_⟩
    intro t δ x y ht hx hy hd
    obtain ⟨hPx, hPd⟩ := hP t δ x y ht hx hy hd
    let A : VF M := eval₂ S.fieldBase.field.subtype x P
    let B : VF M := eval₂ S.fieldBase.field.subtype y P
    let v : Valuation (VF M) (ModelValueGroup M) := Valued.v
    simp only [eval₂_mul, eval₂_X, pow_succ, ← mul_assoc]
    change v (A * x i) ≤ v l * t ^ N * t ∧ v (A * x i - B * y i) ≤ v l * t ^ N * t * δ
    refine ⟨(map_mul v A (x i)).trans_le (mul_le_mul' hPx (hx i)), ?_⟩
    have heq : A * x i - B * y i = A * (x i - y i) + (A - B) * y i := by
      have h {R : Type} [Ring R] (a b u w : R) :
          a * u - b * w = a * (u - w) + (a - b) * w := by
        rw [mul_sub, sub_mul, sub_add_sub_cancel]
      exact h (R := VF M) A B (x i) (y i)
    rw [heq]
    apply v.map_add_le
    · rw [map_mul]
      exact (mul_le_mul' hPx (hd i)).trans (mul_le_mul' (le_mul_of_one_le_right' ht) le_rfl)
    · rw [map_mul]
      exact (mul_le_mul' hPd (hy i)).trans_eq (by ac_rfl)

/-- A coefficientwise error bound gives an evaluation bound after multiplying by
the largest possible power of `max 1 (v z)`. -/
private theorem phase_variation810 {K Γ : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {P U : Polynomial K} {d : ℕ}
    (hP : P.natDegree ≤ d) (hU : U.natDegree ≤ d) {b : Γ}
    (h : ∀ k ≤ d, v (U.coeff k - P.coeff k) ≤ b) (z : K) :
    v (U.eval z - P.eval z) ≤ b * (max 1 (v z)) ^ d := by
  have hd : (U - P).natDegree ≤ d := (Polynomial.natDegree_sub_le_of_le hU hP).trans (max_self d).le
  rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  apply v.map_sum_le
  intro k hk
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [map_mul, map_pow, Polynomial.coeff_sub]
  exact mul_le_mul' (h k hk') ((pow_le_pow_left' (le_max_right 1 (v z)) k).trans
    (pow_le_pow_right' (le_max_left 1 (v z)) hk'))

end Variation

/-- Lemma 8.10. A definable polydisc around each point of the leading-coefficient
locus works for every phase after one of the specified integer shifts. -/
theorem specHK_lemma810 {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] : Lemma810 M := by
  classical
  intro S n m pi hpiS hpi hpi1 Q _ hQ
  let v : Valuation (VF M) (ModelValueGroup M) := Valued.v
  let R := fun j => phasePolynomial810 (Q j)
  let d := fun j => (R j).natDegree
  let D := ∑ j, d j
  let L := fun j => (R j).leadingCoeff
  let V : Set (Fin n → VF M) := {a | (∏ j, MvPolynomial.eval a (L j)) ≠ 0}
  let I := Σ j : Fin m, Fin (d j + 1)
  let C : I → MvPolynomial (Fin n) (VF M) := fun k => (R k.1).coeff k.2
  have hC (k : I) (b : Fin n →₀ ℕ) : ((C k).coeff b).val ∈ (S.C.base : Set M) :=
    phaseCoeff_mem_base810 S (hQ k.1) k.2 b
  have hL (j : Fin m) (b : Fin n →₀ ℕ) : ((L j).coeff b).val ∈ (S.C.base : Set M) :=
    phaseCoeff_mem_base810 S (hQ j) (d j) b
  choose l N hlS hl1 hbox using fun k : I => polynomial_box_bound810 S (C k) (hC k)
  let A : ℕ := ∑ k : I, N k
  let H : ℕ := 5 * D + 2 * m + 2
  let E : ℕ := (A + 1) * (H + 1)
  have hE : A + 1 + H ≤ E := by
    have h : A ≤ A * (H + 1) := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left A (show 1 ≤ H + 1 from Nat.succ_pos H)
    calc
      A + 1 + H = A + (H + 1) := by omega
      _ ≤ A * (H + 1) + (H + 1) := Nat.add_le_add_right h _
      _ = E := by simp only [E, Nat.add_mul, Nat.one_mul]
  let indices : List I := Finset.univ.toList
  have hi (k : I) : k ∈ indices := Finset.mem_toList.mpr (Finset.mem_univ k)
  let polys := (indices.map C ++ List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (VF M))) ++
    indices.map (fun k => MvPolynomial.C (l k))
  have hCmem (k : I) : C k ∈ polys :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, hi k, rfl⟩))
  have hpolys (p) (hp : p ∈ polys) (b) : (p.coeff b).val ∈ (S.C.base : Set M) := by
    simp only [polys, List.mem_append, List.mem_map, List.mem_ofFn] at hp
    rcases hp with (⟨k, _, rfl⟩ | ⟨i, rfl⟩) | ⟨k, _, rfl⟩
    · exact hC k b
    · rw [MvPolynomial.coeff_X]
      split_ifs <;> first | exact S.one_mem_base | exact S.zero_mem_base
    · rw [MvPolynomial.coeff_C]
      split_ifs <;> first | exact S.zero_mem_base | exact hlS k
  obtain ⟨g, G, hG, hGval, hg0, hgpi, hg⟩ := exists_lemma810_radius_scale S pi hpiS hpi polys hpolys
  have hV := lemma810_nonzero_product_locus_definable S L hL
  -- Enlarge the additive scale by `A + 1` to absorb the polynomial box constants.
  -- The radius is `5 * D + 2 * m + 3` times this enlarged scale.
  let e : V → {r : VF M // r ≠ 0} := fun a => ⟨g a.val ^ E, pow_ne_zero E (hg0 a.val)⟩
  refine ⟨e, lemma810_definable_pow_graph S hV hG hGval E, ?_⟩
  intro a
  let c := v (g a.val)
  have hc : 0 < c := zero_lt_iff.mpr (v.ne_zero_iff.mpr (hg0 a.val))
  have hc1 : c < 1 := (hgpi a.val).trans_lt hpi1
  have ht : 1 ≤ c⁻¹ := one_le_inv_iff₀.mpr ⟨hc, hc1.le⟩
  have hax (i : Fin n) : v (a.val i) ≤ c⁻¹ := by
    by_cases hz : a.val i = 0
    · rw [hz, map_zero]
      exact zero_le
    have hmem : MvPolynomial.X i ∈ polys := by
      simp only [polys, List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inr ⟨i, rfl⟩)
    have heval : MvPolynomial.eval a.val (MvPolynomial.X i) = a.val i := MvPolynomial.eval_X i
    simpa only [heval] using (hg a.val _ hmem (heval.trans_ne hz)).2
  have hl (k : I) : v (l k) ≤ c⁻¹ := by
    have h0 : l k ≠ 0 := fun h => by
      have hk : 1 ≤ v (l k) := hl1 k
      rw [h, map_zero] at hk
      exact (not_le_of_gt zero_lt_one) hk
    have hmem : MvPolynomial.C (l k) ∈ polys :=
      List.mem_append_right _ (List.mem_map.mpr ⟨k, hi k, rfl⟩)
    simpa only [MvPolynomial.eval_C] using
      (hg a.val _ hmem (by simpa only [MvPolynomial.eval_C] using h0)).2
  let B := vfBall a.val (finiteValue (e a).val (e a).property)
  have hvar (u) (hu : u ∈ B) (k : I) :
      v (MvPolynomial.eval u (C k) - MvPolynomial.eval a.val (C k)) ≤ c ^ H := by
    have hdx (i : Fin n) : v (u i - a.val i) ≤ c ^ (A + 1 + H) := by
      have hh := (FourierSection3.Bdd.vlt_iff (e a).val (u i - a.val i)).mp (hu i)
      have hv : v (e a).val = c ^ E := map_pow v (g a.val) E
      exact (hh.le.trans_eq hv).trans (pow_le_pow_right_of_le_one' hc1.le hE)
    have hux (i : Fin n) : v (u i) ≤ c⁻¹ := by
      have hh := v.map_add_le ((hdx i).trans ((pow_le_one₀ (zero_le : 0 ≤ c) hc1.le).trans ht)) (hax i)
      simpa only [sub_add_cancel] using hh
    have hN : N k ≤ A := Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) (Finset.mem_univ k)
    have hbound : v (l k) * c⁻¹ ^ N k ≤ c⁻¹ ^ (A + 1) := by
      rw [pow_succ']
      exact mul_le_mul' (hl k) (pow_le_pow_right' ht hN)
    refine (hbox k c⁻¹ (c ^ (A + 1 + H)) u a.val ht hux hax hdx).2.trans ?_
    calc
      v (l k) * c⁻¹ ^ N k * c ^ (A + 1 + H) ≤ c⁻¹ ^ (A + 1) * c ^ (A + 1 + H) :=
        mul_le_mul' hbound le_rfl
      _ = c ^ H := by
        rw [pow_add c (A + 1) H, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hc.ne')]
  have hLead (j : Fin m) : MvPolynomial.eval a.val (L j) ≠ 0 := fun hz =>
    a.property (Finset.prod_eq_zero (Finset.mem_univ j) hz)
  have hLeadVal (j : Fin m) : c ≤ v (MvPolynomial.eval a.val (L j)) := by
    let k : I := ⟨j, ⟨d j, Nat.lt_succ_self _⟩⟩
    exact (hg a.val (C k) (hCmem k) (hLead j)).1
  have hsmall : c ^ H < c := by
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ hc hc1 (m := 1) (n := H) (by dsimp [H]; omega)
  refine ⟨fun u hu => ?_, ?_⟩
  · change (∏ j, MvPolynomial.eval u (L j)) ≠ 0
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    let k : I := ⟨j, ⟨d j, Nat.lt_succ_self _⟩⟩
    have hv := v.map_eq_of_sub_lt ((hvar u hu k).trans_lt (hsmall.trans_le (hLeadVal j)))
    exact v.ne_zero_iff.mp (hv.trans_ne (v.ne_zero_iff.mpr (hLead j)))
  · intro z₀
    let P := fun j => (R j).map (MvPolynomial.eval a.val)
    have hdeg (j : Fin m) : (P j).natDegree = d j :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hLead j)
    have hlc (j : Fin m) : c ≤ v (P j).leadingCoeff := by
      dsimp only [P]
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (hLead j)]
      exact hLeadVal j
    have hcoeff (j : Fin m) (k : ℕ) : v ((P j).coeff k) ≤ c⁻¹ := by
      by_cases hzero : (P j).coeff k = 0
      · rw [hzero, map_zero]
        exact zero_le
      have hk : k ≤ d j := (Polynomial.le_natDegree_of_ne_zero hzero).trans_eq (hdeg j)
      let ix : I := ⟨j, ⟨k, Nat.lt_succ_of_le hk⟩⟩
      have heq : (P j).coeff k = MvPolynomial.eval a.val (C ix) := Polynomial.coeff_map _ _
      exact heq ▸ (hg a.val (C ix) (hCmem ix) (heq.symm.trans_ne hzero)).2
    obtain ⟨i, hiD, hshift⟩ := exists_quantitative_shift v P c hc hc1 pi (hgpi a.val) hpi1.le
      hcoeff hlc (valuation_nat_unit810 S) z₀
    have hsum : ∑ j, (P j).natDegree = D := Finset.sum_congr rfl fun j _ => hdeg j
    refine ⟨(i : ℤ), by omega, ?_, ?_⟩
    · change (i : ℤ) ≤ (D : ℤ)
      exact_mod_cast (hsum ▸ hiD : i ≤ D)
    dsimp only
    intro u hu j
    let z : VF M := z₀ + (i : VF M) * pi
    let U := (R j).map (MvPolynomial.eval u)
    change u ∈ B at hu
    have hdiff := phase_variation810 v (hdeg j).le (Polynomial.natDegree_map_le)
      (fun k hk => by
        simp only [P, Polynomial.coeff_map]
        exact hvar u hu ⟨j, ⟨k, Nat.lt_succ_of_le hk⟩⟩) z
    have hval := hshift j
    change c ^ (3 * (∑ j, (P j).natDegree) + 2 * m + 1) * (max 1 (v z)) ^ (P j).natDegree ≤
      v ((P j).eval z) at hval
    rw [hsum, hdeg j] at hval
    have hp : 0 < (max 1 (v z)) ^ d j := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
    have hb : c ^ H < c ^ (3 * D + 2 * m + 1) :=
      pow_lt_pow_right_of_lt_one₀ hc hc1 (by dsimp [H]; omega)
    have hnear := hdiff.trans_lt ((mul_lt_mul_of_pos_right hb hp).trans_le hval)
    have h0 : (P j).eval z ≠ 0 := by
      apply v.ne_zero_iff.mp
      exact (zero_le.trans_lt hnear).ne'
    have hrv := rv_eq_of_sub_lt810 hnear
    change SpecialTransformations.Section5.rv (U.eval z) =
      SpecialTransformations.Section5.rv ((P j).eval z) at hrv
    rw [phaseEval810 (Q j) u z, phaseEval810 (Q j) a.val z] at hrv
    rw [phaseEval810 (Q j) a.val z] at h0
    simpa only [z, Int.cast_natCast] using And.intro hrv h0

end FourierSection5.SpecHK

#print axioms FourierSection5.SpecHK.specHK_lemma810
