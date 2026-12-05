import FourierSection5.QuestionCPoly
import Section7.MultivariateHensel
import Section7.ValuationHenselian

/-!
# Good products for regular polynomial charts

The variables of a chart are indexed by `Fin m ⊕ Fin k`, with the right summand
indexing the pivot coordinates. The two open polydiscs use independent VF radius
codes, in the multiplicative valuation order.
-/

set_option autoImplicit false
noncomputable section

open FirstOrder FirstOrder.Language Filter Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section7 SpecialTransformations.Section8 SpecialTransformations.Section9
open DiamondIntegral.Section2 FourierSection2
open MvPolynomial IsLocalRing
open scoped Matrix

namespace FourierSection5.Bdd

variable {M : Type} [sM : LRV.Structure M] [M ⊨ Axioms.ACVF] {m k d : ℕ}

/-- The Jacobian determinant in the pivot coordinates. -/
def pivotJacobian (q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M)) :
    MvPolynomial (Fin m ⊕ Fin k) (VF M) :=
  (Matrix.of (fun i j => pderiv (Sum.inr j) (q i)) : Matrix (Fin k) (Fin k) _).det

/-- The common zero locus of the chart equations with the guard and the pivot
Jacobian determinant both nonzero. -/
def RegularPoint (q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M))
    (s : MvPolynomial (Fin m ⊕ Fin k) (VF M)) (u : Fin m → VF M) (z : Fin k → VF M) : Prop :=
  (∀ i, (q i).eval (Sum.elim u z) = 0) ∧ (s * pivotJacobian q).eval (Sum.elim u z) ≠ 0

/-- The open polydisc with a single VF radius code. -/
def implicitBall (a : Fin d → VF M) (r : VF M) : Set (Fin d → VF M) :=
  {x | ∀ i, Valued.v (x i - a i) < Valued.v r}

/-- Every free point in a good product has exactly one regular point in its pivot disc. -/
def GoodProduct (q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M))
    (s : MvPolynomial (Fin m ⊕ Fin k) (VF M)) (u₀ : Fin m → VF M) (z₀ : Fin k → VF M)
    (h t : VF M) : Prop :=
  h ≠ 0 ∧ t ≠ 0 ∧ ∀ u ∈ implicitBall u₀ h,
    ∃! z, z ∈ implicitBall z₀ t ∧ RegularPoint q s u z

private theorem implicitBall_isOpen (a : Fin d → VF M) (r : VF M) (hr : r ≠ 0) :
    IsOpen (implicitBall a r) := by
  have hEq : implicitBall a r = vfBall a (finiteValue r hr) :=
    Set.ext fun x => (mem_vfBall_fv a x r hr).symm
  rw [hEq]
  exact vfBall_isOpen modelValued_compatible _ _

private theorem implicitBall_self (a : Fin d → VF M) {r : VF M} (hr : r ≠ 0) :
    a ∈ implicitBall a r := by
  intro i
  rw [sub_self, map_zero]
  exact pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr hr)

private theorem exists_implicitBall_subset (a : Fin d → VF M) {U : Set (Fin d → VF M)}
    (hU : U ∈ 𝓝 a) : ∃ r : VF M, r ≠ 0 ∧ implicitBall a r ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := exists_uniformBall_subset_of_mem_nhds modelValued_compatible a hU
  exact ⟨r, hr, fun x hx => hsub ((mem_uniformBall_iff Valued.v modelValued_compatible a x r hr).mpr hx)⟩

private theorem implicitBall_mono (a : Fin d → VF M) {r t : VF M}
    (h : Valued.v r ≤ Valued.v t) : implicitBall a r ⊆ implicitBall a t :=
  fun _ hx i => (hx i).trans_le h

private theorem valuation_lt_one_isOpen : IsOpen {x : VF M | Valued.v x < 1} := by
  have hv1 : Valued.v (1 : VF M) = 1 := map_one Valued.v
  simpa only [Valuation.restrict_lt_iff, hv1] using
    (Valued.isOpen_ball (VF M) (Valued.v.restrict (1 : VF M)))

private theorem valuation_eq_one_isOpen : IsOpen {x : VF M | Valued.v x = 1} := by
  have hv1 : Valued.v (1 : VF M) = 1 := map_one Valued.v
  simpa only [Valuation.restrict_inj, hv1] using
    (Valued.isClopen_sphere (VF M) (r := Valued.v.restrict (1 : VF M))
      (by rw [map_one]; exact one_ne_zero)).2

section PivotTaylor

variable {α β R : Type*} [CommRing R]

private def pivotTaylor (z : β → R) :
    MvPolynomial (α ⊕ β) R →+* MvPolynomial β (MvPolynomial α R) :=
  eval₂Hom (C.comp C) (Sum.elim (fun i => C (X i)) (fun i => C (C (z i)) + X i))

private theorem eval_pivotTaylor (p : MvPolynomial (α ⊕ β) R) (u : α → R) (z w : β → R) :
    eval₂ (eval u) w (pivotTaylor z p) = p.eval (Sum.elim u (z + w)) := by
  change eval₂Hom (eval u) w (pivotTaylor z p) = _
  unfold pivotTaylor
  rw [map_eval₂Hom]
  congr 2
  · ext r
    simp
  · funext i
    cases i <;> simp

private theorem eval_pivotTaylor_constant (p : MvPolynomial (α ⊕ β) R) (u : α → R) (z : β → R) :
    ((pivotTaylor z p).coeff 0).eval u = p.eval (Sum.elim u z) := by
  calc
    _ = eval₂Hom (eval u) (0 : β → R) (pivotTaylor z p) :=
      (eval₂Hom_zero_apply _ _).symm
    _ = _ := by simpa only [coe_eval₂Hom, add_zero] using eval_pivotTaylor p u z 0

private theorem pderiv_pivotTaylor (p : MvPolynomial (α ⊕ β) R) (z : β → R) (j : β) :
    pderiv j (pivotTaylor z p) = pivotTaylor z (pderiv (Sum.inr j) p) := by
  classical
  have hX (i : α ⊕ β) :
      pderiv j (pivotTaylor z (X i)) = pivotTaylor z (pderiv (Sum.inr j) (X i)) := by
    rcases i with i | i
    · rw [pderiv_X_of_ne Sum.inl_ne_inr, map_zero]
      change pderiv j (eval₂Hom (C.comp C) _ (X (Sum.inl i))) = 0
      simp
    · by_cases h : i = j
      · subst i
        simp [pivotTaylor]
      · rw [pderiv_X_of_ne (fun h' => h (Sum.inr.inj h')), map_zero]
        simp [pivotTaylor, pderiv_X_of_ne h]
  induction p using MvPolynomial.induction_on with
  | C a => simp [pivotTaylor]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hX i]

private theorem eval_pivotTaylor_linear (p : MvPolynomial (α ⊕ β) R) (u : α → R) (z : β → R)
    (j : β) :
    ((pivotTaylor z p).coeff (Finsupp.single j 1)).eval u =
      (pderiv (Sum.inr j) p).eval (Sum.elim u z) := by
  have hc : (pderiv j (pivotTaylor z p)).coeff 0 =
      (pivotTaylor z p).coeff (Finsupp.single j 1) := by
    rw [coeff_pderiv]
    simp
  rw [← hc, pderiv_pivotTaylor, eval_pivotTaylor_constant]

end PivotTaylor

/-- After translating the pivot variables and preconditioning by the inverse
Jacobian, the system at the centre has zero constant term and identity linear part. -/
private theorem prepare_pivot_system
    (q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M))
    (s : MvPolynomial (Fin m ⊕ Fin k) (VF M))
    (u₀ : Fin m → VF M) (z₀ : Fin k → VF M) (hreg : RegularPoint q s u₀ z₀) :
    ∃ p : Fin k → MvPolynomial (Fin k) (MvPolynomial (Fin m) (VF M)),
      (∀ u w, (∀ i, eval₂ (eval u) w (p i) = 0) ↔
        ∀ i, (q i).eval (Sum.elim u (z₀ + w)) = 0) ∧
      (∀ i, ((p i).coeff 0).eval u₀ = 0) ∧
      Matrix.of (fun i j => ((p i).coeff (Finsupp.single j 1)).eval u₀) = 1 := by
  classical
  let A : Matrix (Fin k) (Fin k) (VF M) :=
    Matrix.of fun i j => (pderiv (Sum.inr j) (q i)).eval (Sum.elim u₀ z₀)
  have hdet : A.det ≠ 0 := by
    have h := hreg.2
    rw [eval_mul] at h
    have he : (pivotJacobian q).eval (Sum.elim u₀ z₀) = A.det := by
      rw [pivotJacobian, RingHom.map_det]
      rfl
    rw [he] at h
    exact right_ne_zero_of_mul h
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  let p (i : Fin k) : MvPolynomial (Fin k) (MvPolynomial (Fin m) (VF M)) :=
    ∑ j, C (C (A⁻¹ i j)) * pivotTaylor z₀ (q j)
  have heval (u : Fin m → VF M) (w : Fin k → VF M) :
      (fun i => eval₂ (eval u) w (p i)) =
        A⁻¹ *ᵥ (fun j => (q j).eval (Sum.elim u (z₀ + w))) := by
    funext i
    change eval₂Hom (eval u) w (p i) = _
    simp only [p, map_sum, coe_eval₂Hom, eval₂_mul, eval₂_C, eval_C, eval_pivotTaylor,
      Matrix.mulVec, dotProduct]
    rfl
  refine ⟨p, ?_, ?_, ?_⟩
  · intro u w
    let y := fun j => (q j).eval (Sum.elim u (z₀ + w))
    have hzero (B : Matrix (Fin k) (Fin k) (VF M)) :
        B *ᵥ (0 : Fin k → VF M) = 0 := Matrix.mulVec_zero B
    have hmul : A⁻¹ *ᵥ y = 0 ↔ y = 0 := by
      constructor
      · intro he
        have hh := congrArg (fun x => A *ᵥ x) he
        rwa [Matrix.mulVec_mulVec, A.mul_nonsing_inv hA, Matrix.one_mulVec, hzero A] at hh
      · intro he
        exact he ▸ hzero A⁻¹
    have he : A⁻¹ *ᵥ y = (fun i => eval₂ (eval u) w (p i)) := (heval u w).symm
    simpa only [he, _root_.funext_iff, Pi.zero_apply] using hmul
  · intro i
    simp only [p, coeff_sum, coeff_C_mul, map_sum, eval_mul, eval_C,
      eval_pivotTaylor_constant, hreg.1]
    exact Finset.sum_eq_zero fun j _ => mul_zero (A⁻¹ i j)
  · apply Matrix.ext
    intro i j
    change ((p i).coeff (Finsupp.single j 1)).eval u₀ = (1 : Matrix (Fin k) (Fin k) (VF M)) i j
    calc
      _ = (A⁻¹ * A) i j := by
        simp only [p, coeff_sum, coeff_C_mul, map_sum, eval_mul, eval_C,
          eval_pivotTaylor_linear, Matrix.mul_apply, A, Matrix.of_apply]
        rfl
      _ = _ := congrArg (fun B : Matrix (Fin k) (Fin k) (VF M) => B i j) (A.nonsing_inv_mul hA)

private theorem exists_regular_product_neighbourhood
    (q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M))
    (s : MvPolynomial (Fin m ⊕ Fin k) (VF M))
    (u₀ : Fin m → VF M) (z₀ : Fin k → VF M) (hreg : RegularPoint q s u₀ z₀) :
    ∃ U ∈ 𝓝 u₀, ∃ V ∈ 𝓝 z₀,
      ∀ u ∈ U, ∀ z ∈ V, (s * pivotJacobian q).eval (Sum.elim u z) ≠ 0 := by
  have hjoin : Continuous (fun x : (Fin m → VF M) × (Fin k → VF M) => Sum.elim x.1 x.2) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  have hopen : IsOpen {x : (Fin m → VF M) × (Fin k → VF M) |
      (s * pivotJacobian q).eval (Sum.elim x.1 x.2) ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage ((s * pivotJacobian q).continuous_eval.comp hjoin)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hopen.mem_nhds hreg.2)
  exact ⟨U, hU, V, hV, fun u hu z hz => @hUV (u,z) ⟨hu,hz⟩⟩

private theorem hensel_zero_in_unit_polydisc
    {K Γ : Type*} [Field K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ]
    {k : ℕ} (v : Valuation K Γ) (F : Fin k → MvPolynomial (Fin k) K)
    (hcoeff : ∀ i d, v ((F i).coeff d) ≤ 1) (hconst : ∀ i, v ((F i).eval 0) < 1)
    (hdet : v ((jacobianPolynomial F).eval 0) = 1) :
    ∃! y : Fin k → K, (∀ i, v (y i) < 1) ∧ ∀ i, (F i).eval y = 0 := by
  classical
  let O := v.valuationSubring
  let ι : O →+* K := v.valuationSubring.subtype
  have hmap (i : Fin k) : ∃ H : MvPolynomial (Fin k) O, H.map ι = F i := by
    apply (mem_range_map_iff_coeffs_subset (f := ι)).mpr
    intro c hc
    obtain ⟨d, _, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff v _).mpr (hcoeff i d)⟩, rfl⟩
  choose H hH using hmap
  have heval (a : Fin k → O) (i : Fin k) :
      ι ((H i).eval a) = (F i).eval (fun j => ι (a j)) := by
    rw [MvPolynomial.map_eval, hH i]
    rfl
  have hzero (i : Fin k) : (H i).eval 0 ∈ maximalIdeal O := by
    apply (Valuation.mem_maximalIdeal_iff K v).mpr
    change v (ι ((H i).eval 0)) < 1
    rw [heval]
    simpa [Pi.zero_apply] using hconst i
  have hJac : IsUnit ((jacobianPolynomial H).eval 0) := by
    apply (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.valuationSubring.integers v)).mpr
    change v (ι ((jacobianPolynomial H).eval 0)) = 1
    rw [MvPolynomial.map_eval, map_jacobianPolynomial]
    simp only [hH]
    simpa [Function.comp_def, Pi.zero_apply] using hdet
  let : HenselianLocalRing O := valuationRing_henselian v
  obtain ⟨a, ha, huniq⟩ := multivariate_simpleRoot_lift H 0 hzero hJac
  have hsmall (i : Fin k) : v (ι (a i)) < 1 := by
    apply (Valuation.mem_maximalIdeal_iff K v).mp
    simpa using ha.2 i
  refine ⟨fun i => ι (a i), ⟨hsmall, fun i => ?_⟩, ?_⟩
  · rw [← heval, ha.1 i, map_zero]
  · intro y hy
    let b : Fin k → O := fun i =>
      ⟨y i, (Valuation.mem_valuationSubring_iff v _).mpr (hy.1 i).le⟩
    have hby (i : Fin k) : ι (b i) = y i := rfl
    have hb₀ (i : Fin k) : (H i).eval b = 0 := by
      apply (show Function.Injective ι from Subtype.val_injective)
      rw [heval, map_zero]
      simpa only [hby] using hy.2 i
    have hbsmall (i : Fin k) : b i - (0 : Fin k → O) i ∈ maximalIdeal O := by
      simp only [Pi.zero_apply, sub_zero]
      exact (Valuation.mem_maximalIdeal_iff K v).mpr (hy.1 i)
    have hba : b = a := huniq b ⟨hb₀, hbsmall⟩
    funext i
    rw [← hby, hba]

private theorem coeff_diagonalScale {K : Type*} [Field K] {k : ℕ}
    (c : Fin k → K) (P : MvPolynomial (Fin k) K) (d : Fin k →₀ ℕ) :
    (diagonalScale c P).coeff d = P.coeff d * d.prod (fun j e => c j ^ e) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_eq_single d]
  · rw [diagonalScale_monomial, coeff_monomial, ite_eq_left rfl]
  · intro e he hne
    rw [diagonalScale_monomial, coeff_monomial, ite_eq_right hne]
  · intro hd
    simp [notMem_support_iff.mp hd]

private theorem coeff_normalizePolynomial_const {K : Type*} [Field K] {k : ℕ}
    (b : K) (P : MvPolynomial (Fin k) K) (d : Fin k →₀ ℕ) :
    (normalizePolynomial (fun _ => b) b⁻¹ P).coeff d =
      b⁻¹ * (P.coeff d * b ^ (∑ j, d j)) := by
  classical
  rw [normalizePolynomial, coeff_C_mul, coeff_diagonalScale]
  congr 2
  rw [Finsupp.prod_fintype, Finset.prod_pow_eq_pow_sum]
  simp

private theorem coeff_normalizePolynomial_const_pos {K : Type*} [Field K] {k : ℕ}
    {b : K} (hb : b ≠ 0) (P : MvPolynomial (Fin k) K) (d : Fin k →₀ ℕ)
    (hd : 0 < ∑ j, d j) :
    (normalizePolynomial (fun _ => b) b⁻¹ P).coeff d =
      P.coeff d * b ^ ((∑ j, d j) - 1) := by
  rw [coeff_normalizePolynomial_const]
  nth_rw 1 [← Nat.sub_add_cancel hd]
  rw [pow_succ]
  field_simp

private theorem degree_zero_single_or_ge_two {k : ℕ} (d : Fin k →₀ ℕ) :
    d = 0 ∨ (∃ j, d = Finsupp.single j 1) ∨ 2 ≤ ∑ j, d j := by
  classical
  rcases Nat.lt_or_ge (∑ j, d j) 2 with h | h
  · rcases Nat.eq_zero_or_pos (∑ j, d j) with hz | hp
    · left
      ext j
      exact (Finset.sum_eq_zero_iff.mp hz) j (Finset.mem_univ _)
    · right
      left
      apply (Finsupp.sum_eq_one_iff d).mp
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      omega
  · exact Or.inr (Or.inr h)

private theorem exists_small_high_coefficients
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {k : ℕ} (v : Valuation K Γ)
    (hsmall : ∀ c : K, c ≠ 0 → ∃ b : K, b ≠ 0 ∧ v b < v c)
    (P : Fin k → MvPolynomial (Fin k) K) (r : K) (hr : r ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ v b < v r ∧
      ∀ i d, 2 ≤ ∑ j, d j →
        v ((normalizePolynomial (fun _ => b) b⁻¹ (P i)).coeff d) < 1 := by
  classical
  let D := Finset.univ.biUnion fun i : Fin k => (P i).coeffs
  obtain ⟨c, hc, hc1, hcC⟩ : ∃ c : K, c ≠ 0 ∧ 1 ≤ v c ∧ ∀ a ∈ D, v a ≤ v c := by
    induction D using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by rw [map_one], by simp⟩
    | insert a s _ ih =>
      obtain ⟨c, hc, hc1, hs⟩ := ih
      rcases le_total (v a) (v c) with h | h
      · exact ⟨c, hc, hc1, fun e he => (Finset.mem_insert.mp he).elim (fun he => he ▸ h) (hs e)⟩
      · have ha : a ≠ 0 := by
          intro ha
          have hh := hc1.trans h
          rw [ha, map_zero] at hh
          exact not_le_of_gt zero_lt_one hh
        exact ⟨a, ha, hc1.trans h,
          fun e he => (Finset.mem_insert.mp he).elim (fun he => he ▸ le_rfl)
            (fun he => (hs e he).trans h)⟩
  obtain ⟨b, hb, hbr, hbc⟩ : ∃ b : K, b ≠ 0 ∧ v b < v r ∧ v b < v c⁻¹ := by
    rcases le_total (v r) (v c⁻¹) with h | h
    · obtain ⟨b, hb, hbr⟩ := hsmall r hr
      exact ⟨b, hb, hbr, hbr.trans_le h⟩
    · obtain ⟨b, hb, hbc⟩ := hsmall c⁻¹ (inv_ne_zero hc)
      exact ⟨b, hb, hbc.trans_le h, hbc⟩
  have hvci : v c⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hc1
  have hb1 : v b < 1 := hbc.trans_le hvci
  refine ⟨b, hb, hbr, fun i d hd => ?_⟩
  have hcpos : 0 < v c := zero_lt_one.trans_le hc1
  have hcoeff : v ((P i).coeff d) ≤ v c := by
    by_cases hp : (P i).coeff d = 0
    · rw [hp, map_zero]
      exact zero_le
    · exact hcC _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, coeff_mem_coeffs d hp⟩)
  have hpow : v b ^ ((∑ j, d j) - 1) ≤ v b := by
    have heq : (∑ j, d j) - 1 = ((∑ j, d j) - 2) + 1 := by omega
    rw [heq, pow_succ']
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hb1.le)
  rw [coeff_normalizePolynomial_const_pos hb _ _ (by omega), map_mul, map_pow]
  calc
    _ ≤ v c * v b := mul_le_mul' hcoeff hpow
    _ < v c * v c⁻¹ := mul_lt_mul_of_pos_left hbc hcpos
    _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]

private theorem coeff_normalizePolynomial_const_zero {K : Type*} [Field K] {k : ℕ}
    (b : K) (P : MvPolynomial (Fin k) K) :
    (normalizePolynomial (fun _ => b) b⁻¹ P).coeff 0 = b⁻¹ * P.coeff 0 := by
  simp [coeff_normalizePolynomial_const]

private theorem coeff_normalizePolynomial_const_single {K : Type*} [Field K] {k : ℕ}
    {b : K} (hb : b ≠ 0) (P : MvPolynomial (Fin k) K) (j : Fin k) :
    (normalizePolynomial (fun _ => b) b⁻¹ P).coeff (Finsupp.single j 1) =
      P.coeff (Finsupp.single j 1) := by
  classical
  have hd : (∑ i, Finsupp.single j (1 : ℕ) i) = 1 := by
    rw [← Finsupp.sum_fintype _ (fun _ n => n) (fun _ => rfl)]
    exact Finsupp.sum_single_index rfl
  rw [coeff_normalizePolynomial_const_pos hb _ _ (by rw [hd]; decide), hd]
  simp

private theorem eval_zero_eq_coeff {R : Type*} [CommSemiring R] {σ : Type*}
    (P : MvPolynomial σ R) : P.eval 0 = P.coeff 0 := by
  rw [eval_zero, constantCoeff_eq]

private theorem eval_jacobianPolynomial_zero_coeff {K : Type*} [CommRing K] {k : ℕ}
    (F : Fin k → MvPolynomial (Fin k) K) :
    (jacobianPolynomial F).eval 0 = (Matrix.of fun i j => (F i).coeff (Finsupp.single j 1)).det := by
  rw [eval_jacobianPolynomial]
  apply congrArg Matrix.det
  ext i j
  simp [jacobianMatrix, eval_zero, constantCoeff_eq, coeff_pderiv]

private theorem existsUnique_pivotAffine {K Γ ι : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (z₀ : ι → K)
    {b : K} (hb : b ≠ 0) (P Q : (ι → K) → Prop)
    (hPQ : ∀ y, Q y ↔ P (fun i => z₀ i + b * y i))
    (h : ∃! y, (∀ i, v (y i) < 1) ∧ Q y) :
    ∃! z, (∀ i, v (z i - z₀ i) < v b) ∧ P z := by
  let e : (ι → K) ≃ (ι → K) :=
   { toFun := fun y i => z₀ i + b * y i
     invFun := fun z i => (z i - z₀ i) / b
     left_inv := fun y => by
       funext i
       simp [hb]
     right_inv := fun z => by
       funext i
       change z₀ i + b * ((z i - z₀ i) / b) = z i
       rw [← mul_div_assoc, mul_comm b, mul_div_cancel_right₀ _ hb,
         add_comm (z₀ i), sub_add_cancel] }
  apply (e.existsUnique_congr (p := fun y => (∀ i, v (y i) < 1) ∧ Q y) ?_).mp h
  intro y
  change ((∀ i, v (y i) < 1) ∧ Q y) ↔
    (∀ i, v (z₀ i + b * y i - z₀ i) < v b) ∧ P (fun i => z₀ i + b * y i)
  rw [hPQ y]
  refine and_congr (forall_congr' fun i => ?_) Iff.rfl
  simpa only [add_sub_cancel_left, map_mul, mul_one] using
    (mul_lt_mul_iff_right₀ (b := v (y i)) (c := (1 : Γ)) (v.pos_iff.mpr hb)).symm

private theorem normalized_coefficients_near (p : Fin k → MvPolynomial (Fin k) (MvPolynomial (Fin m) (VF M)))
    (b : VF M) (u₀ : Fin m → VF M)
    (h₀ : ∀ i d, Valued.v ((normalizePolynomial (fun _ => b) b⁻¹ ((p i).map (eval u₀))).coeff d) ≤ 1) :
    ∀ᶠ u in 𝓝 u₀, ∀ i d,
      Valued.v ((normalizePolynomial (fun _ => b) b⁻¹ ((p i).map (eval u))).coeff d) ≤ 1 := by
  classical
  let c (i : Fin k) (d : Fin k →₀ ℕ) (u : Fin m → VF M) :=
    (normalizePolynomial (fun _ => b) b⁻¹ ((p i).map (eval u))).coeff d
  have hform (i d u) : c i d u = b⁻¹ * (((p i).coeff d).eval u * b ^ (∑ j, d j)) := by
    change (normalizePolynomial (fun _ => b) b⁻¹ ((p i).map (eval u))).coeff d = _
    calc
      _ = b⁻¹ * (((p i).map (eval u)).coeff d * b ^ (∑ j, d j)) :=
        coeff_normalizePolynomial_const b _ d
      _ = _ := by rw [coeff_map]
  have hcont (i d) : Continuous (c i d) := by
    let f : MvPolynomial (Fin m) (VF M) :=
      C b⁻¹ * ((p i).coeff d * C (b ^ (∑ j, d j)))
    have hf (u : Fin m → VF M) : f.eval u = c i d u := by
      rw [hform]
      simp only [f, eval_mul, eval_C]
      rfl
    exact f.continuous_eval.congr hf
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ i, ∀ d ∈ (p i).support, Valued.v (c i d u) ≤ 1 := by
    rw [Filter.eventually_all]
    intro i
    apply ((p i).support.eventually_all).mpr
    intro d _
    exact ((Valued.isOpen_integer (VF M)).preimage (hcont i d)).mem_nhds (h₀ i d)
  filter_upwards [hev] with u hu
  intro i d
  change Valued.v (c i d u) ≤ 1
  by_cases hd : d ∈ (p i).support
  · exact hu i d hd
  · have hzero : c i d u = 0 := by
      rw [hform, notMem_support_iff.mp hd, (eval u).map_zero]
      exact mul_eq_zero.mpr (Or.inr (zero_mul _))
    rw [hzero, map_zero]
    exact zero_le_one

private theorem exists_strictly_smaller_radius (r : VF M) (hr : r ≠ 0) :
    ∃ b : VF M, b ≠ 0 ∧ Valued.v b < Valued.v r := by
  obtain ⟨ε, hε, hεv⟩ := model_valuation_nontrivial (M := M) modelValued_compatible
  refine ⟨r * ε, ?_, ?_⟩
  · apply Valued.v.ne_zero_iff.mp
    rw [map_mul]
    exact mul_ne_zero (Valued.v.ne_zero_iff.mpr hr) (Valued.v.ne_zero_iff.mpr hε)
  · rw [map_mul]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hεv (Valued.v.pos_iff.mpr hr)

/-- At a regular point there are good products with arbitrarily small pivot
radius. The guard is nonzero on the entire product, so on this product the
chart equations alone also have a unique root in each pivot fibre. -/
theorem exists_good_product (q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M))
    (s : MvPolynomial (Fin m ⊕ Fin k) (VF M)) (u₀ : Fin m → VF M) (z₀ : Fin k → VF M)
    (hreg : RegularPoint q s u₀ z₀) (r : VF M) (hr : r ≠ 0) :
    ∃ h t : VF M, Valued.v t < Valued.v r ∧ GoodProduct q s u₀ z₀ h t ∧
      ∀ u ∈ implicitBall u₀ h, ∀ z ∈ implicitBall z₀ t,
        (s * pivotJacobian q).eval (Sum.elim u z) ≠ 0 := by
  classical
  obtain ⟨p, hp, hpzero, hplinear⟩ := prepare_pivot_system q s u₀ z₀ hreg
  obtain ⟨U, hU, V, hV, hguard⟩ := exists_regular_product_neighbourhood q s u₀ z₀ hreg
  obtain ⟨rV, hrV, hVsub⟩ := exists_implicitBall_subset z₀ hV
  obtain ⟨r', hr', hrr, hrV'⟩ : ∃ r' : VF M, r' ≠ 0 ∧
      Valued.v r' ≤ Valued.v r ∧ Valued.v r' ≤ Valued.v rV := by
    rcases le_total (Valued.v r) (Valued.v rV) with h | h
    · exact ⟨r, hr, le_rfl, h⟩
    · exact ⟨rV, hrV, h, le_rfl⟩
  let P (u : Fin m → VF M) (i : Fin k) := (p i).map (eval u)
  obtain ⟨t, ht, htr', hhigh⟩ := exists_small_high_coefficients Valued.v
    exists_strictly_smaller_radius (P u₀) r' hr'
  let F (u : Fin m → VF M) (i : Fin k) := normalizePolynomial (fun _ => t) t⁻¹ (P u i)
  have hFzero (u : Fin m → VF M) (i : Fin k) :
      (F u i).eval 0 = t⁻¹ * ((p i).coeff 0).eval u := by
    calc
      _ = (F u i).coeff 0 := eval_zero_eq_coeff _
      _ = t⁻¹ * (P u i).coeff 0 := coeff_normalizePolynomial_const_zero t _
      _ = _ := by rw [show P u i = (p i).map (eval u) from rfl, coeff_map]
  have hFlinear (u : Fin m → VF M) (i j : Fin k) :
      (F u i).coeff (Finsupp.single j 1) = ((p i).coeff (Finsupp.single j 1)).eval u := by
    calc
      _ = (P u i).coeff (Finsupp.single j 1) := coeff_normalizePolynomial_const_single ht _ j
      _ = _ := coeff_map _ _ _
  have hFdet (u : Fin m → VF M) : (jacobianPolynomial (F u)).eval 0 =
      (Matrix.of fun i j => ((p i).coeff (Finsupp.single j 1)).eval u).det := by
    calc
      _ = (Matrix.of fun i j => (F u i).coeff (Finsupp.single j 1)).det :=
        eval_jacobianPolynomial_zero_coeff (F u)
      _ = _ := congrArg Matrix.det (Matrix.ext fun i j => hFlinear u i j)
  have hFzero_centre (i : Fin k) : (F u₀ i).eval 0 = 0 := by
    calc
      _ = t⁻¹ * ((p i).coeff 0).eval u₀ := hFzero u₀ i
      _ = t⁻¹ * (0 : VF M) := congrArg (fun x : VF M => t⁻¹ * x) (hpzero i)
      _ = _ := mul_zero _
  have hcentre : ∀ i d, Valued.v ((F u₀ i).coeff d) ≤ 1 := by
    intro i d
    rcases degree_zero_single_or_ge_two d with rfl | ⟨j, rfl⟩ | hdeg
    · have he : (F u₀ i).coeff 0 = 0 := (eval_zero_eq_coeff (F u₀ i)).symm.trans (hFzero_centre i)
      rw [he, map_zero]
      exact zero_le
    · have he : ((p i).coeff (Finsupp.single j 1)).eval u₀ =
          (1 : Matrix (Fin k) (Fin k) (VF M)) i j :=
        congrArg (fun B : Matrix (Fin k) (Fin k) (VF M) => B i j) hplinear
      rw [hFlinear, he, Matrix.one_apply]
      split
      · exact (show Valued.v (1 : VF M) = 1 from map_one Valued.v).le
      · exact (show Valued.v (0 : VF M) = 0 from map_zero Valued.v).trans_le zero_le
    · exact (hhigh i d hdeg).le
  have hconst : ∀ᶠ u in 𝓝 u₀, ∀ i, Valued.v ((F u i).eval 0) < 1 := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun u : Fin m → VF M => (F u i).eval 0) := by
      apply (C t⁻¹ * (p i).coeff 0).continuous_eval.congr
      intro u
      rw [eval_mul, eval_C]
      exact (hFzero u i).symm
    apply hc.continuousAt.preimage_mem_nhds (valuation_lt_one_isOpen.mem_nhds ?_)
    change Valued.v ((F u₀ i).eval 0) < 1
    rw [hFzero_centre i, map_zero]
    exact zero_lt_one
  have hdet : ∀ᶠ u in 𝓝 u₀, Valued.v ((jacobianPolynomial (F u)).eval 0) = 1 := by
    have hc : Continuous (fun u : Fin m → VF M => (jacobianPolynomial (F u)).eval 0) := by
      simp only [hFdet]
      apply Continuous.matrix_det
      exact continuous_pi fun i => continuous_pi fun j =>
        ((p i).coeff (Finsupp.single j 1)).continuous_eval
    apply hc.continuousAt.preimage_mem_nhds (valuation_eq_one_isOpen.mem_nhds ?_)
    change Valued.v ((jacobianPolynomial (F u₀)).eval 0) = 1
    rw [hFdet, hplinear, show (1 : Matrix (Fin k) (Fin k) (VF M)).det = 1 from Matrix.det_one]
    exact map_one Valued.v
  have hcoeff : ∀ᶠ u in 𝓝 u₀, ∀ i j, Valued.v ((F u i).coeff j) ≤ 1 :=
    normalized_coefficients_near p t u₀ hcentre
  have hnear : {u | u ∈ U ∧ (∀ i j, Valued.v ((F u i).coeff j) ≤ 1) ∧
      (∀ i, Valued.v ((F u i).eval 0) < 1) ∧
      Valued.v ((jacobianPolynomial (F u)).eval 0) = 1} ∈ 𝓝 u₀ :=
    Filter.Eventually.and (show ∀ᶠ u in 𝓝 u₀, u ∈ U from hU) (hcoeff.and (hconst.and hdet))
  obtain ⟨h, hh, hhsub⟩ := exists_implicitBall_subset u₀ hnear
  have hprod (u : Fin m → VF M) (hu : u ∈ implicitBall u₀ h)
      (z : Fin k → VF M) (hz : z ∈ implicitBall z₀ t) :
      (s * pivotJacobian q).eval (Sum.elim u z) ≠ 0 :=
    hguard u (hhsub hu).1 z (hVsub (implicitBall_mono z₀ (htr'.le.trans hrV') hz))
  refine ⟨h, t, htr'.trans_le hrr, ⟨hh, ht, ?_⟩, hprod⟩
  intro u hu
  obtain ⟨_, hi, hz, hj⟩ := hhsub hu
  let : IsAlgClosed (VF M) := VFAlgClosed.isAlgClosed_vfType
  have hlift := hensel_zero_in_unit_polydisc Valued.v (F u) hi hz hj
  have hsol (y : Fin k → VF M) : (∀ i, (F u i).eval y = 0) ↔
      ∀ i, (q i).eval (Sum.elim u (fun j => z₀ j + t * y j)) = 0 := by
    change (∀ i, (F u i).eval y = 0) ↔
      ∀ i, (q i).eval (Sum.elim u (z₀ + fun j => t * y j)) = 0
    refine Iff.trans (forall_congr' fun i => ?_) (hp u (fun j => t * y j))
    have he : (F u i).eval y = t⁻¹ * eval₂ (eval u) (fun j => t * y j) (p i) := by
      exact (eval_normalizePolynomial (fun _ => t) t⁻¹ (P u i) y).trans
        (congrArg (fun x : VF M => t⁻¹ * x) (eval_map _ _ _))
    rw [he]
    exact mul_eq_zero_iff_left (inv_ne_zero ht)
  obtain ⟨z, hz, huniq⟩ := existsUnique_pivotAffine Valued.v z₀ ht
    (fun z => ∀ i, (q i).eval (Sum.elim u z) = 0) _ hsol hlift
  exact ⟨z, ⟨hz.1, hz.2, hprod u hu z hz.1⟩, fun z' hz' => huniq z' ⟨hz'.1, hz'.2.1⟩⟩

/-- The unique regular pivot root over a free point of a good product. -/
def GoodProduct.section
    {q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M)}
    {s : MvPolynomial (Fin m ⊕ Fin k) (VF M)}
    {u₀ : Fin m → VF M} {z₀ : Fin k → VF M} {h t : VF M}
    (good : GoodProduct q s u₀ z₀ h t) (u : implicitBall u₀ h) : Fin k → VF M :=
  Classical.choose ((good.2.2 u u.property).exists)

theorem GoodProduct.section_spec
    {q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M)}
    {s : MvPolynomial (Fin m ⊕ Fin k) (VF M)}
    {u₀ : Fin m → VF M} {z₀ : Fin k → VF M} {h t : VF M}
    (good : GoodProduct q s u₀ z₀ h t) (u : implicitBall u₀ h) :
    good.section u ∈ implicitBall z₀ t ∧ RegularPoint q s u (good.section u) :=
  Classical.choose_spec ((good.2.2 u u.property).exists)

/-- The section of any good product is continuous on its free polydisc. -/
theorem goodProduct_section_continuous
    {q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M)}
    {s : MvPolynomial (Fin m ⊕ Fin k) (VF M)}
    {u₀ : Fin m → VF M} {z₀ : Fin k → VF M} {h t : VF M}
    (good : GoodProduct q s u₀ z₀ h t) :
    Continuous good.section := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Filter.tendsto_def.mpr
  intro U hU
  have hV : U ∩ implicitBall z₀ t ∈ 𝓝 (good.section a) :=
    inter_mem hU ((implicitBall_isOpen _ _ good.2.1).mem_nhds (good.section_spec a).1)
  obtain ⟨r, hr, hsub⟩ := exists_implicitBall_subset (good.section a) hV
  obtain ⟨h', t', ht', good', _⟩ :=
    exists_good_product q s a (good.section a) (good.section_spec a).2 r hr
  have hnear : Subtype.val ⁻¹' implicitBall a.val h' ∈ 𝓝 a :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((implicitBall_isOpen _ _ good'.1).mem_nhds (implicitBall_self _ good'.1))
  filter_upwards [hnear] with u hu
  have hs := good'.section_spec ⟨u.val, hu⟩
  have hz := hsub (implicitBall_mono (good.section a) ht'.le hs.1)
  have heq := (good.2.2 u u.property).unique ⟨hz.2, hs.2⟩ (good.section_spec u)
  change good.section u ∈ U
  exact heq ▸ hz.1

local notation "ChartPoly" => MvPolynomial (Fin m ⊕ Fin k) (VF M)

section Definability

private def implicitPolynomialLift (S : Setting M) {σ : Type} (P : MvPolynomial σ (VF M))
    (hP : ∀ d, (P.coeff d).val ∈ (S.C.base : Set M)) : MvPolynomial σ S.fieldBase.field :=
  ∑ d ∈ P.support, monomial d ⟨P.coeff d, (S.mem_fieldBase _).mpr (hP d)⟩

private theorem implicitPolynomialLift_map (S : Setting M) {σ : Type} (P : MvPolynomial σ (VF M))
    (hP : ∀ d, (P.coeff d).val ∈ (S.C.base : Set M)) :
    MvPolynomial.map S.fieldBase.field.subtype (implicitPolynomialLift S P hP) = P := by
  simp only [implicitPolynomialLift, map_sum, map_monomial]
  exact P.as_sum.symm

private theorem implicit_guard_named (S : Setting M) (q : Fin k → ChartPoly) (s : ChartPoly)
    (hq : ∀ i d, ((q i).coeff d).val ∈ (S.C.base : Set M))
    (hs : ∀ d, (s.coeff d).val ∈ (S.C.base : Set M)) :
    ∀ d, ((s * pivotJacobian q).coeff d).val ∈ (S.C.base : Set M) := by
  let f := MvPolynomial.map (σ := Fin m ⊕ Fin k) S.fieldBase.field.subtype
  let A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m ⊕ Fin k) S.fieldBase.field) :=
    Matrix.of fun i j => pderiv (Sum.inr j) (implicitPolynomialLift S (q i) (hq i))
  have hA : f.mapMatrix A = Matrix.of (fun i j => pderiv (Sum.inr j) (q i)) := by
    ext i j : 1
    change MvPolynomial.map S.fieldBase.field.subtype
        (pderiv (Sum.inr j) (implicitPolynomialLift S (q i) (hq i))) = _
    rw [← pderiv_map, implicitPolynomialLift_map]
    rfl
  have he : f (implicitPolynomialLift S s hs * A.det) = s * pivotJacobian q := by
    rw [map_mul, RingHom.map_det, hA, pivotJacobian]
    rw [show f (implicitPolynomialLift S s hs) = s from implicitPolynomialLift_map S s hs]
  intro d
  rw [← he, show f = MvPolynomial.map S.fieldBase.field.subtype from rfl, coeff_map]
  exact (S.mem_fieldBase _).mp (Subtype.property _)

private def implicitPolynomialCode (P : ChartPoly) (x : (Fin m ⊕ Fin k) → M) : M :=
  SpecialTransformations.Section5.mvPolynomialCode (m := 0) (rename finSumFinEquiv P)
    (Sum.elim (x ∘ finSumFinEquiv.symm) Fin.elim0)

private theorem implicitPolynomialCode_eq (P : ChartPoly) (x : (Fin m ⊕ Fin k) → VF M) :
    implicitPolynomialCode P (fun i => (x i).val) = (eval x P).val := by
  unfold implicitPolynomialCode
  rw [SpecialTransformations.Section5.mvPolynomialCode_eq _ _ (x ∘ finSumFinEquiv.symm)
    (fun _ => rfl), eval_rename]
  simp only [Function.comp_def, Equiv.symm_apply_apply]

private theorem implicitPolynomialCode_definable (S : Setting M) (P : ChartPoly)
    (hP : ∀ d, (P.coeff d).val ∈ (S.C.base : Set M)) :
    (S.C.base : Set M).DefinableFun LRV (implicitPolynomialCode P) := by
  let e : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  have hrename (d : Fin (m + k) →₀ ℕ) :
      ((rename e P).coeff d).val ∈ (S.C.base : Set M) := by
    obtain ⟨d', rfl⟩ : ∃ d', Finsupp.equivMapDomain e d' = d := by
      refine ⟨Finsupp.equivMapDomain e.symm d, ?_⟩
      ext i
      simp
    rw [Finsupp.equivMapDomain_eq_mapDomain, coeff_rename_mapDomain _ e.injective]
    exact hP d'
  have hcode := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0) _ hrename
  change @Set.DefinableFun M LRV (@CanonicalStructure.normalize M sM) _ _
    (SpecialTransformations.Section5.mvPolynomialCode (rename e P)) at hcode
  rw [normalize_eq_of_isCanonical S.hc] at hcode
  exact hcode.comp (g := fun x => Sum.elim (x ∘ e.symm) Fin.elim0) (fun i => by
    rcases i with i | i
    · exact Set.DefinableFun.proj LRV
    · exact i.elim0)

private def rawImplicitRegular (q : Fin k → ChartPoly) (s : ChartPoly) :
    Set ((Fin m ⊕ Fin k) → M) :=
  {x | (∀ i, implicitPolynomialCode (q i) x = (0 : VF M).val) ∧
      implicitPolynomialCode (s * pivotJacobian q) x ≠ (0 : VF M).val}

private theorem rawImplicitRegular_definable (S : Setting M)
    (q : Fin k → ChartPoly) (s : ChartPoly)
    (hq : ∀ i d, ((q i).coeff d).val ∈ (S.C.base : Set M))
    (hs : ∀ d, (s.coeff d).val ∈ (S.C.base : Set M)) :
    (S.C.base : Set M).Definable LRV (rawImplicitRegular q s) := by
  have hz : (S.C.base : Set M).DefinableFun LRV
      (fun _ : (Fin m ⊕ Fin k) → M => (0 : VF M).val) :=
    LRV.definableFun_const _ S.zero_mem_base
  have hq' := Set.definable_iInter_of_finite
    (fun i => (implicitPolynomialCode_definable S (q i) (hq i)).ofPred_eq hz)
  have hs' := ((implicitPolynomialCode_definable S _
    (implicit_guard_named S q s hq hs)).ofPred_eq hz).compl
  convert hq'.inter hs' using 1
  ext x
  simp only [rawImplicitRegular, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]

private theorem rawImplicitRegular_iff (q : Fin k → ChartPoly) (s : ChartPoly)
    (u : Fin m → VF M) (z : Fin k → VF M) :
    Sum.elim (vfValues u) (vfValues z) ∈ rawImplicitRegular q s ↔ RegularPoint q s u z := by
  have he : Sum.elim (vfValues u) (vfValues z) =
      fun i => (Sum.elim u z i).val := by
    funext i
    cases i <;> rfl
  simp only [rawImplicitRegular, Set.mem_ofPred_eq, RegularPoint, he, implicitPolynomialCode_eq]
  exact and_congr (forall_congr' fun _ => Subtype.val_inj) (not_congr Subtype.val_inj)

private theorem implicitBall_raw_iff {d : ℕ} (a x : Fin d → VF M) (r : VF M) (hr : r ≠ 0) :
    vfValues x ∈ uniformBall (vfValues a) r.val ↔ x ∈ implicitBall a r :=
  mem_uniformBall_iff Valued.v modelValued_compatible a x r hr

private theorem implicitBall_raw_existsUnique {d : ℕ} (a : Fin d → VF M) (r : VF M)
    (hr : r ≠ 0) (P : (Fin d → M) → Prop) (Q : (Fin d → VF M) → Prop)
    (hPQ : ∀ x, P (vfValues x) ↔ Q x) :
    (∃! x, x ∈ uniformBall (vfValues a) r.val ∧ P x) ↔
      (∃! x, x ∈ implicitBall a r ∧ Q x) := by
  constructor
  · rintro ⟨x, ⟨hx, hPx⟩, huniq⟩
    let y : Fin d → VF M := fun i => ⟨x i, (hx i).2.1⟩
    refine ⟨y, ⟨(implicitBall_raw_iff a y r hr).mp hx, (hPQ y).mp hPx⟩, ?_⟩
    intro y' hy'
    exact vfValues_injective (huniq _ ⟨(implicitBall_raw_iff a y' r hr).mpr hy'.1,
      (hPQ y').mpr hy'.2⟩)
  · rintro ⟨y, ⟨hy, hQy⟩, huniq⟩
    refine ⟨vfValues y, ⟨(implicitBall_raw_iff a y r hr).mpr hy, (hPQ y).mpr hQy⟩, ?_⟩
    rintro x ⟨hx, hPx⟩
    let y' : Fin d → VF M := fun i => ⟨x i, (hx i).2.1⟩
    exact congrArg vfValues (huniq y' ⟨(implicitBall_raw_iff a y' r hr).mp hx, (hPQ y').mp hPx⟩)

local notation "Param" => (Fin m ⊕ Fin k) ⊕ Fin 2

/-- Codes for the free centre, pivot centre, free radius, and pivot radius of a good product. -/
def goodProductCodes (q : Fin k → ChartPoly) (s : ChartPoly) : Set (Param → M) :=
  (fun (a : Param → VF M) i => (a i).val) '' {a | GoodProduct q s
    (fun i => a (.inl (.inl i))) (fun j => a (.inl (.inr j))) (a (.inr 0)) (a (.inr 1))}

/-- Good products of a chart whose polynomial coefficients belong to the base are definable over
that base. Both centres and both radius representatives are variables. Definability over
an extending base follows by `Set.Definable.mono`. -/
theorem goodProduct_definable (S : Setting M) (q : Fin k → ChartPoly) (s : ChartPoly)
    (hq : ∀ i d, ((q i).coeff d).val ∈ (S.C.base : Set M))
    (hs : ∀ d, (s.coeff d).val ∈ (S.C.base : Set M)) :
    (S.C.base : Set M).Definable LRV (goodProductCodes q s) := by
  let B : Set M := S.C.base
  let U := Param ⊕ Fin m
  let W := U ⊕ Fin k
  let c₁ (a : Param → M) (i : Fin m) := a (.inl (.inl i))
  let c₂ (a : Param → M) (j : Fin k) := a (.inl (.inr j))
  let inFree (a : Param → M) (u : Fin m → M) :=
    u ∈ uniformBall (c₁ a) (a (.inr 0))
  let inRoot (a : Param → M) (u : Fin m → M) (z : Fin k → M) :=
    z ∈ uniformBall (c₂ a) (a (.inr 1)) ∧ Sum.elim u z ∈ rawImplicitRegular q s
  let freeIndex : (Fin m ⊕ Fin m) ⊕ Fin 1 → U :=
    Sum.elim (Sum.elim (fun i => .inl (.inl (.inl i))) Sum.inr) (fun _ => .inl (.inr 0))
  have hFree : B.Definable LRV {x : U → M | inFree (x ∘ Sum.inl) (x ∘ Sum.inr)} :=
    (uniformBallRelation_definable B m).preimage_comp freeIndex
  let pivotIndex : (Fin k ⊕ Fin k) ⊕ Fin 1 → W :=
    Sum.elim (Sum.elim (fun j => .inl (.inl (.inl (.inr j)))) Sum.inr)
      (fun _ => .inl (.inl (.inr 1)))
  let rootIndex : Fin m ⊕ Fin k → W := Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr
  have hRoot : B.Definable LRV {x : W → M |
      inRoot (x ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inl ∘ Sum.inr) (x ∘ Sum.inr)} := by
    convert ((uniformBallRelation_definable B k).preimage_comp pivotIndex).inter
      ((rawImplicitRegular_definable S q s hq hs).preimage_comp rootIndex) using 1
    ext x
    have he : Sum.elim (x ∘ Sum.inl ∘ Sum.inr) (x ∘ Sum.inr) = x ∘ rootIndex := by
      funext i
      cases i <;> rfl
    change (_ ∧ _ ∈ rawImplicitRegular q s) ↔ (_ ∧ _ ∈ rawImplicitRegular q s)
    rw [he]
    rfl
  have hUnique := definable_existsUnique_tuple
    (fun (x : U → M) z => inRoot (x ∘ Sum.inl) (x ∘ Sum.inr) z) hRoot
  have hAll : B.Definable LRV {a : Param → M | ∀ u, inFree a u → ∃! z, inRoot a u z} := by
    convert (hFree.himp hUnique).forall_of_finite using 1
    ext a
    change (∀ u, inFree a u → ∃! z, inRoot a u z) ↔
      ∀ u, Sum.elim a u ∈ _ ⇨ _
    rfl
  have hc₁ : B.Definable LRV {a : Param → M | ∀ i, iVF (c₁ a i)} :=
    (vfRawUniverse_definable B m).preimage_comp (fun i => (.inl (.inl i) : Param))
  have hc₂ : B.Definable LRV {a : Param → M | ∀ j, iVF (c₂ a j)} :=
    (vfRawUniverse_definable B k).preimage_comp (fun j => (.inl (.inr j) : Param))
  convert hc₁.inter (hc₂.inter ((properRadiusAt_definable B (.inr 0 : Param)).inter
      ((properRadiusAt_definable B (.inr 1 : Param)).inter hAll))) using 1
  ext a
  have hAll_iff (p : Param → VF M) (hh : p (.inr 0) ≠ 0) (ht : p (.inr 1) ≠ 0) :
      (∀ u, inFree (fun i => (p i).val) u → ∃! z, inRoot (fun i => (p i).val) u z) ↔
      (∀ u ∈ implicitBall (fun i => p (.inl (.inl i))) (p (.inr 0)),
        ∃! z, z ∈ implicitBall (fun j => p (.inl (.inr j))) (p (.inr 1)) ∧
          RegularPoint q s u z) := by
    have roots (u : Fin m → VF M) :
        (∃! z, inRoot (fun i => (p i).val) (vfValues u) z) ↔
        (∃! z, z ∈ implicitBall (fun j => p (.inl (.inr j))) (p (.inr 1)) ∧
          RegularPoint q s u z) :=
      implicitBall_raw_existsUnique _ _ ht _ _ (rawImplicitRegular_iff q s u)
    constructor
    · intro H u hu
      exact (roots u).mp (H (vfValues u) ((implicitBall_raw_iff _ _ _ hh).mpr hu))
    · intro H u hu
      let x : Fin m → VF M := fun i => ⟨u i, (hu i).2.1⟩
      exact (roots x).mpr (H x ((implicitBall_raw_iff _ _ _ hh).mp hu))
  constructor
  · rintro ⟨p, ⟨hh, ht, hgood⟩, rfl⟩
    exact ⟨fun i => (p _).property, fun j => (p _).property,
      ⟨(p _).property, fun h => hh (Subtype.ext h)⟩,
      ⟨(p _).property, fun h => ht (Subtype.ext h)⟩, (hAll_iff p hh ht).mpr hgood⟩
  · rintro ⟨h₁, h₂, ⟨hhf, hhn⟩, ⟨htf, htn⟩, hall⟩
    have hvf (i : Param) : iVF (a i) := by
      rcases i with (i | j) | l
      · exact h₁ i
      · exact h₂ j
      · fin_cases l
        · exact hhf
        · exact htf
    let p (i : Param) : VF M := ⟨a i, hvf i⟩
    have hh : p (.inr 0) ≠ 0 := fun h => hhn (congrArg Subtype.val h)
    have ht : p (.inr 1) ≠ 0 := fun h => htn (congrArg Subtype.val h)
    exact ⟨p, ⟨hh, ht, (hAll_iff p hh ht).mp hall⟩, rfl⟩

end Definability

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.exists_good_product
#print axioms FourierSection5.Bdd.goodProduct_section_continuous
#print axioms FourierSection5.Bdd.goodProduct_definable
