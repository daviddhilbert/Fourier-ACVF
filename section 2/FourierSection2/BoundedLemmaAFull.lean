import FourierSection2.BoundedSumObject
import FourierSection2.BoundedLemmaAHom

/-!
# Lemma A for general representatives

A representative is a finite formal sum, with signs, of homogeneous representatives of arbitrary
degrees. Lemma A for such representatives follows from Lemma A for one pair of homogeneous
representatives of one degree (`Setting.homLemmaA`):

* `toKRC_parity`: `KRC^⋄ = K ⧸ (u - 1)` is graded by the parity of the degree. If `x` is
  homogeneous of degree `K`, `y` of degree `K + 1` and `x + y = 0` in `KRC^⋄`, then `x = 0` and
  `y = 0` in `KRC^⋄`. (No division by `2`.)
* `fibreObject_product`: the fibre of `X × U` at `a` is `X_a × U`.
* `liftDeg X j`: the object `X × (𝒪 × 𝔐)ʲ`, of degree `k + 2j`, with the same integral and the same
  values as `X`.
* `exists_parts`: a list of homogeneous representatives of degrees at most `2J + 1` has the same
  values and the same integral as the sum of one representative of degree `2J` and one of degree
  `2J + 1`.
* `lemmaA_of_hom`: Lemma A for pairs of one degree gives Lemma A.
* `hom_zero`: the case of no variables.
* **`Setting.lemmaA`: Lemma A, for the base of any setting and any number of variables.**
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language Polynomial
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

open SumObj

/-! ### Ring theory -/

/-- If `(u X² - 1) P = d Xᵏ + e Xᵏ⁺¹` for a polynomial `P`, then `uᵐ d = 0` and `uᵐ e = 0` for
some `m`. -/
theorem exists_pow_mul_eq_zero₂ {R : Type*} [CommRing R] (u d e : R) (k : ℕ) (P : R[X])
    (h : (C u * X ^ 2 - 1) * P = C d * X ^ k + C e * X ^ (k + 1)) :
    ∃ m : ℕ, u ^ m * d = 0 ∧ u ^ m * e = 0 := by
  have hc : ∀ j, P.coeff j =
      u * (if 2 ≤ j then P.coeff (j - 2) else 0) - (if j = k then d else 0) -
        (if j = k + 1 then e else 0) := by
    intro j
    have h2 : (C u * X ^ 2 - 1) * P = C u * (P * X ^ 2) - P := by ring
    have h1 : (C u * (P * X ^ 2) - P).coeff j = (C d * X ^ k + C e * X ^ (k + 1)).coeff j := by rw [← h2, h]
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_sub, coeff_C_mul, coeff_mul_X_pow'] at h1
    linear_combination -h1
  have hA : ∀ j, j < k → P.coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rw [hc j, if_neg (ne_of_lt hj), if_neg (show ¬ j = k + 1 by omega), sub_zero, sub_zero]
      split_ifs with h2
      · rw [ih (j - 2) (by omega) (by omega), mul_zero]
      · rw [mul_zero]
  have hB : ∀ m, P.coeff (k + 2 * m) = -(u ^ m * d) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, hc k, if_pos rfl, if_neg (show ¬ k = k + 1 by omega), pow_zero, one_mul, sub_zero]
      split_ifs with h2
      · rw [hA _ (by omega), mul_zero, zero_sub]
      · rw [mul_zero, zero_sub]
    | succ m ih =>
      rw [hc, if_pos (show 2 ≤ k + 2 * (m + 1) by omega), if_neg (show ¬ k + 2 * (m + 1) = k by omega),
        if_neg (show ¬ k + 2 * (m + 1) = k + 1 by omega), sub_zero, sub_zero,
        show k + 2 * (m + 1) - 2 = k + 2 * m by omega, ih, pow_succ]
      ring
  have hB' : ∀ m, P.coeff (k + 1 + 2 * m) = -(u ^ m * e) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, hc (k + 1), if_neg (show ¬ k + 1 = k by omega), if_pos rfl, pow_zero, one_mul,
        sub_zero]
      split_ifs with h2
      · rw [hA _ (by omega), mul_zero, zero_sub]
      · rw [mul_zero, zero_sub]
    | succ m ih =>
      rw [hc, if_pos (show 2 ≤ k + 1 + 2 * (m + 1) by omega), if_neg (show ¬ k + 1 + 2 * (m + 1) = k by omega),
        if_neg (show ¬ k + 1 + 2 * (m + 1) = k + 1 by omega), sub_zero, sub_zero,
        show k + 1 + 2 * (m + 1) - 2 = k + 1 + 2 * m by omega, ih, pow_succ]
      ring
  refine ⟨P.natDegree + 1, ?_, ?_⟩
  · have h0 := hB (P.natDegree + 1)
    rw [coeff_eq_zero_of_natDegree_lt (by omega)] at h0
    exact neg_eq_zero.mp h0.symm
  · have h0 := hB' (P.natDegree + 1)
    rw [coeff_eq_zero_of_natDegree_lt (by omega)] at h0
    exact neg_eq_zero.mp h0.symm

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-! ### The grading of `KRC^⋄` by parity -/

section Parity

variable {S : Set M}

/-- **`KRC^⋄` is graded by the parity of the degree.** -/
theorem toKRC_parity {K : ℕ} {x y : KD hc G S} (hx : IsHomogeneous hc G K x)
    (hy : IsHomogeneous hc G (K + 1) y) (h : toKRC hc G S (x + y) = 0) :
    toKRC hc G S x = 0 ∧ toKRC hc G S y = 0 := by
  have hmem : x + y ∈ Ideal.span {uD hc G S - 1} := Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hmem
  have hρ := congrArg (degCoaction hc G S) hz
  rw [map_mul, map_sub, map_one, isHomogeneous_uD hc G, map_add, hx, hy] at hρ
  obtain ⟨m, h1, h2⟩ := exists_pow_mul_eq_zero₂ (uD hc G S) x y K (degCoaction hc G S z)
    (by rw [← hρ]; ring)
  have hu : toKRC hc G S (uD hc G S) = 1 := dehom_u _
  constructor
  · have := congrArg (toKRC hc G S) h1
    rwa [map_mul, map_pow, hu, one_pow, one_mul, map_zero] at this
  · have := congrArg (toKRC hc G S) h2
    rwa [map_mul, map_pow, hu, one_pow, one_mul, map_zero] at this

end Parity

/-! ### The fibre of a product -/

section FibreProduct

variable {S : Set M} {n k d K : ℕ}

omit [M ⊨ Axioms.ACVF] in
theorem append_of_lt {α : Type*} (a : Fin n → α) (x : Fin K → α) (i : Fin (n + K)) (l : Fin n)
    (h : i.val = l.val) : Fin.append a x i = a l := by
  have : i = Fin.castAdd K l := Fin.ext h
  rw [this, Fin.append_left]

omit [M ⊨ Axioms.ACVF] in
theorem append_of_ge {α : Type*} (a : Fin n → α) (x : Fin K → α) (i : Fin (n + K)) (l : Fin K)
    (h : i.val = n + l.val) : Fin.append a x i = x l := by
  have : i = Fin.natAdd n l := Fin.ext h
  rw [this, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem fibre_point_left (a : Fin n → VF M) (x : Fin K → VF M) (h : (n + k) + d = n + K) (h' : k + d = K) :
    (Fin.append a x ∘ finCongr h) ∘ Fin.castAdd d = Fin.append a ((x ∘ finCongr h') ∘ Fin.castAdd d) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [Fin.append_left]
    exact append_of_lt _ _ _ l (by simp)
  · rw [Fin.append_right]
    exact append_of_ge _ _ _ (finCongr h' (Fin.castAdd d l)) (by simp)

omit [M ⊨ Axioms.ACVF] in
theorem fibre_point_right (a : Fin n → VF M) (x : Fin K → VF M) (h : (n + k) + d = n + K) (h' : k + d = K) :
    (Fin.append a x ∘ finCongr h) ∘ Fin.natAdd (n + k) = (x ∘ finCongr h') ∘ Fin.natAdd k := by
  funext l
  exact append_of_ge _ _ _ (finCongr h' (Fin.natAdd k l)) (by simp; omega)

/-- **The fibre of a product**: `(X × U)_a = X_a × U`. -/
theorem fibreObject_product (X : VFObject (M := M) S (n + k)) (U : VFObject (M := M) S d)
    (h : (n + k) + d = n + K) (h' : k + d = K) (a : Fin n → VF M) :
    fibreObject (permObj (finCongr h) (VFObject.product hc X U)) a =
      permObj (finCongr h') (VFObject.product hc (fibreObject X a) (extObj (subset_adjoinPt S a) U)) := by
  have key : ∀ (q q' : Mixed M (n + k) X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
      q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  have keyU : ∀ (q q' : Mixed M d U.labels) (hq : q ∈ U.carrier.carrier) (hq' : q' ∈ U.carrier.carrier),
      q = q' → gammaMapValue U.form ⟨q, hq⟩ = gammaMapValue U.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  refine obj_ext rfl ?_ ?_
  · rintro ⟨x, t⟩
    show (Fin.append a x ∘ finCongr h, t) ∈ (mixedProductDomain X.carrier U.carrier).carrier ↔
      (x ∘ finCongr h', t) ∈ (mixedProductDomain (fibreObject X a).carrier
        (extObj (subset_adjoinPt S a) U).carrier).carrier
    rw [mem_mixedProductDomain, mem_mixedProductDomain]
    show ((Fin.append a x ∘ finCongr h) ∘ Fin.castAdd d, t ∘ Fin.castAdd U.labels) ∈ X.carrier.carrier ∧
        ((Fin.append a x ∘ finCongr h) ∘ Fin.natAdd (n + k), t ∘ Fin.natAdd X.labels) ∈ U.carrier.carrier ↔
      (Fin.append a ((x ∘ finCongr h') ∘ Fin.castAdd d), t ∘ Fin.castAdd U.labels) ∈ X.carrier.carrier ∧
        ((x ∘ finCongr h') ∘ Fin.natAdd k, t ∘ Fin.natAdd X.labels) ∈ U.carrier.carrier
    rw [fibre_point_left a x h h', fibre_point_right a x h h']
  · rintro ⟨x, t⟩ hA hB
    have hA' : (Fin.append a x ∘ finCongr h, t) ∈ (mixedProductDomain X.carrier U.carrier).carrier := hA
    have hB' : (x ∘ finCongr h', t) ∈ (mixedProductDomain (fibreObject X a).carrier
        (extObj (subset_adjoinPt S a) U).carrier).carrier := hB
    have e1 := productForm_value hc X U (Fin.append a x ∘ finCongr h) t hA'
    have e2 := productForm_value hc (fibreObject X a) (extObj (subset_adjoinPt S a) U) (x ∘ finCongr h') t hB'
    refine e1.trans (Eq.trans ?_ e2.symm)
    congr 1
    · exact key _ _ _ _ (Prod.ext (fibre_point_left a x h h') rfl)
    · exact keyU _ _ _ _ (Prod.ext (fibre_point_right a x h h') rfl)

end FibreProduct

/-! ### Raising the degree by an even number -/

section Lift

variable (S : Set M)

/-- `(𝒪 × 𝔐)ʲ`, of class `uʲ`. -/
def uPow (j : ℕ) : VFObject (M := M) S (uDeg 0 j) := uPowObj hc (pointObject hc S) j

theorem cls_uPow (j : ℕ) : (cls hc (uPow hc S j) : KD hc G S) = uD hc G S ^ j := by
  rw [uPow, cls_uPowObj]
  have h1 : (cls hc (pointObject hc S) : KD hc G S) = 1 := ringClass_one _ _ _
  rw [h1, one_mul]

theorem uDeg_eq (m N : ℕ) : uDeg m N = m + 2 * N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show uDeg m N + (1 + 1) = _
    omega

variable {S} {n k K : ℕ}

/-- `X × (𝒪 × 𝔐)ʲ`, read as a representative of degree `K = k + 2j` on `VFⁿ`. -/
def liftDeg (X : VFObject (M := M) S (n + k)) (j : ℕ) (h : (n + k) + uDeg 0 j = n + K) :
    VFObject (M := M) S (n + K) :=
  permObj (finCongr h) (VFObject.product hc X (uPow hc S j))

theorem cls_liftDeg (X : VFObject (M := M) S (n + k)) (j : ℕ) (h : (n + k) + uDeg 0 j = n + K) :
    (cls hc (liftDeg hc X j h) : KD hc G S) = cls hc X * uD hc G S ^ j := by
  have h1 := permObj_finCongr h (VFObject.product hc X (uPow hc S j))
  show ringClass G hc (pointObject hc S) (liftDeg hc X j h) = _
  rw [liftDeg, h1]
  refine (ringClass_cast G hc _ h _).trans ((ringClass_product G hc _ X (uPow hc S j)).trans ?_)
  rw [← cls_uPow hc G S j]
  rfl

theorem integral_liftDeg (X : VFObject (M := M) S (n + k)) (j : ℕ) (h : (n + k) + uDeg 0 j = n + K) :
    integral hc G (n := n) (k := K) (liftDeg hc X j h) = integral hc G X := by
  have hu : toKRC hc G S (uD hc G S) = 1 := dehom_u _
  show toKRC hc G S (cls hc (liftDeg hc X j h)) = toKRC hc G S (cls hc X)
  rw [cls_liftDeg, map_mul, map_pow, hu, one_pow, mul_one]

theorem valueAt_liftDeg (X : VFObject (M := M) S (n + k)) (j : ℕ) (h : (n + k) + uDeg 0 j = n + K)
    (h' : k + uDeg 0 j = K) (a : Fin n → VF M) :
    valueAt hc G (liftDeg hc X j h) a = valueAt hc G X a := by
  have hu : toKRC hc G (adjoinPt S a) (uD hc G (adjoinPt S a)) = 1 := dehom_u _
  have e : fibreObject (liftDeg hc X j h) a = permObj (finCongr h')
      (VFObject.product hc (fibreObject X a) (extObj (subset_adjoinPt S a) (uPow hc S j))) :=
    fibreObject_product hc X (uPow hc S j) h h' a
  have e2 : (cls hc (fibreObject (liftDeg hc X j h) a) : KD hc G (adjoinPt S a)) =
      cls hc (fibreObject X a) * uD hc G (adjoinPt S a) ^ j := by
    show ringClass G hc (pointObject hc (adjoinPt S a)) (fibreObject (liftDeg hc X j h) a) = _
    rw [e, permObj_finCongr]
    refine (ringClass_cast G hc _ h' _).trans ((ringClass_product G hc _ _ _).trans ?_)
    have e3 : (cls hc (extObj (subset_adjoinPt S a) (uPow hc S j)) : KD hc G (adjoinPt S a)) =
        uD hc G (adjoinPt S a) ^ j := by
      rw [← baseChange_cls, cls_uPow, map_pow, baseChange_uD]
    rw [← e3]
    rfl
  show toKRC hc G _ (cls hc (fibreObject (liftDeg hc X j h) a)) = toKRC hc G _ (cls hc (fibreObject X a))
  rw [e2, map_mul, map_pow, hu, one_pow, mul_one]

end Lift

/-! ### The empty object and sums -/

section Sums

variable {S : Set M} {n k : ℕ}

theorem cls_of_empty {m : ℕ} (A : VFObject (M := M) S m) (hA : A.carrier.carrier = ∅) :
    (cls hc A : KD hc G S) = 0 :=
  (ringClass_iso G hc _ (DiamondIntegral.Section6.DiamondEmpty.isomorphic_empty hc hA)).trans
    (ringClass_empty G hc _ m)

theorem integral_empty : integral hc G (n := n) (k := k) (emptyObject (S := S) hc (n + k)) = 0 := by
  show toKRC hc G S (cls hc (emptyObject (S := S) hc (n + k))) = 0
  rw [cls_of_empty hc G _ rfl, map_zero]

theorem valueAt_empty (a : Fin n → VF M) :
    valueAt hc G (n := n) (k := k) (emptyObject (S := S) hc (n + k)) a = 0 := by
  show toKRC hc G _ (cls hc (fibreObject (emptyObject (S := S) hc (n + k)) a)) = 0
  have hE : (fibreObject (emptyObject (S := S) hc (n + k)) a).carrier.carrier = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun p hp => hp)
  rw [cls_of_empty hc G _ hE, map_zero]

variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include hsmall hΓ in
theorem integral_sumObj (X Y : VFObject (M := M) S (n + k)) :
    integral hc G (n := n) (k := k) (sumObj h00 hc hκ hs hv X Y) = integral hc G X + integral hc G Y := by
  show toKRC hc G S (cls hc (sumObj h00 hc hκ hs hv X Y)) = toKRC hc G S (cls hc X) + toKRC hc G S (cls hc Y)
  rw [cls_sumObj G h00 hc hκ hs hv hsmall hΓ, map_add]

include hsmall hΓ in
theorem valueAt_sumObj (X Y : VFObject (M := M) S (n + k)) (a : Fin n → VF M) :
    valueAt hc G (sumObj h00 hc hκ hs hv X Y) a = valueAt hc G X a + valueAt hc G Y a := by
  show toKRC hc G _ (cls hc (fibreObject (sumObj h00 hc hκ hs hv X Y) a)) =
    toKRC hc G _ (cls hc (fibreObject X a)) + toKRC hc G _ (cls hc (fibreObject Y a))
  rw [fibreObject_sumObj, cls_sumObj G h00 hc hκ hs hv (adjoinPt_small a hκ hsmall) (adjoinPt_gamma a hΓ),
    map_add]

/-! ### From lists to one representative of each parity -/

theorem exists_degree_bound (L : List (HomRep (M := M) S n)) : ∃ B : ℕ, ∀ X ∈ L, X.1 ≤ B := by
  induction L with
  | nil => exact ⟨0, fun X hX => absurd hX List.not_mem_nil⟩
  | cons X L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max X.1 B, fun Y hY => ?_⟩
    rcases List.mem_cons.mp hY with rfl | hY
    · exact le_max_left _ _
    · exact (hB Y hY).trans (le_max_right _ _)

include h00 hκ hs hv hsmall hΓ in
/-- **A list of homogeneous representatives of degrees at most `2J + 1`** has the values and the
integral of the sum of one representative of degree `2J` and one of degree `2J + 1`. -/
theorem exists_parts (J : ℕ) (L : List (HomRep (M := M) S n)) (hL : ∀ X ∈ L, X.1 ≤ 2 * J + 1) :
    ∃ (E : VFObject (M := M) S (n + 2 * J)) (O : VFObject (M := M) S (n + (2 * J + 1))),
      (∀ a : Fin n → VF M,
        (L.map fun X => valueAt hc G X.2 a).sum = valueAt hc G E a + valueAt hc G O a) ∧
      (L.map fun X => integral hc G X.2).sum = integral hc G E + integral hc G O := by
  induction L with
  | nil =>
    refine ⟨emptyObject hc _, emptyObject hc _, fun a => ?_, ?_⟩
    · rw [List.map_nil, List.sum_nil, valueAt_empty, valueAt_empty, add_zero]
    · rw [List.map_nil, List.sum_nil, integral_empty, integral_empty, add_zero]
  | cons X L ih =>
    obtain ⟨E, O, hv', hi'⟩ := ih (fun Y hY => hL Y (List.mem_cons_of_mem _ hY))
    obtain ⟨k, X⟩ := X
    have hk : k ≤ 2 * J + 1 := hL ⟨k, X⟩ List.mem_cons_self
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have h : (n + 2 * i) + uDeg 0 (J - i) = n + 2 * J := by rw [uDeg_eq]; omega
      have h' : 2 * i + uDeg 0 (J - i) = 2 * J := by rw [uDeg_eq]; omega
      refine ⟨sumObj h00 hc hκ hs hv (liftDeg hc X (J - i) h) E, O, fun a => ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, hv' a, valueAt_sumObj hc G h00 hκ hs hv hsmall hΓ,
          valueAt_liftDeg hc G X (J - i) h h' a, add_assoc]
      · rw [List.map_cons, List.sum_cons, hi', integral_sumObj hc G h00 hκ hs hv hsmall hΓ,
          integral_liftDeg hc G X (J - i) h, add_assoc]
    · have h : (n + (2 * i + 1)) + uDeg 0 (J - i) = n + (2 * J + 1) := by rw [uDeg_eq]; omega
      have h' : (2 * i + 1) + uDeg 0 (J - i) = 2 * J + 1 := by rw [uDeg_eq]; omega
      refine ⟨E, sumObj h00 hc hκ hs hv (liftDeg hc X (J - i) h) O, fun a => ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, hv' a, valueAt_sumObj hc G h00 hκ hs hv hsmall hΓ,
          valueAt_liftDeg hc G X (J - i) h h' a, add_left_comm]
      · rw [List.map_cons, List.sum_cons, hi', integral_sumObj hc G h00 hκ hs hv hsmall hΓ,
          integral_liftDeg hc G X (J - i) h, add_left_comm]

variable (hH : ∀ (K : ℕ) (X Y : VFObject (M := M) S (n + K)),
  (∀ a : Fin n → VF M, valueAt hc G X a = valueAt hc G Y a) →
    integral hc G (n := n) (k := K) X = integral hc G (n := n) (k := K) Y)

include h00 hκ hs hv hsmall hΓ hH in
/-- Two lists of homogeneous representatives with the same sum of values at every point have the
same sum of integrals, if this holds for two representatives of one degree. -/
theorem lists_of_hom (P Q : List (HomRep (M := M) S n))
    (h : ∀ a : Fin n → VF M,
      (P.map fun X => valueAt hc G X.2 a).sum = (Q.map fun X => valueAt hc G X.2 a).sum) :
    (P.map fun X => integral hc G X.2).sum = (Q.map fun X => integral hc G X.2).sum := by
  obtain ⟨J, hJ⟩ : ∃ B : ℕ, ∀ X ∈ P ++ Q, X.1 ≤ B := exists_degree_bound (P ++ Q)
  have hJ' : ∀ X ∈ P ++ Q, X.1 ≤ 2 * J + 1 := fun X hX => (hJ X hX).trans (by omega)
  obtain ⟨Pe, Po, hPv, hPi⟩ := exists_parts hc G h00 hκ hs hv hsmall hΓ J P
    (fun X hX => hJ' X (List.mem_append_left _ hX))
  obtain ⟨Qe, Qo, hQv, hQi⟩ := exists_parts hc G h00 hκ hs hv hsmall hΓ J Q
    (fun X hX => hJ' X (List.mem_append_right _ hX))
  have key : ∀ a : Fin n → VF M,
      valueAt hc G Pe a = valueAt hc G Qe a ∧ valueAt hc G Po a = valueAt hc G Qo a := by
    intro a
    have e := h a
    rw [hPv a, hQv a] at e
    have e' : toKRC hc G (adjoinPt S a) (cls hc (fibreObject Pe a)) +
        toKRC hc G (adjoinPt S a) (cls hc (fibreObject Po a)) =
        toKRC hc G (adjoinPt S a) (cls hc (fibreObject Qe a)) +
          toKRC hc G (adjoinPt S a) (cls hc (fibreObject Qo a)) := e
    have hx : IsHomogeneous hc G (2 * J) (cls hc (fibreObject Pe a) - cls hc (fibreObject Qe a) :
        KD hc G (adjoinPt S a)) :=
      (isHomogeneous_cls hc G _).sub hc G (isHomogeneous_cls hc G _)
    have hy : IsHomogeneous hc G (2 * J + 1) (cls hc (fibreObject Po a) - cls hc (fibreObject Qo a) :
        KD hc G (adjoinPt S a)) :=
      (isHomogeneous_cls hc G _).sub hc G (isHomogeneous_cls hc G _)
    have h0 : toKRC hc G (adjoinPt S a) ((cls hc (fibreObject Pe a) - cls hc (fibreObject Qe a)) +
        (cls hc (fibreObject Po a) - cls hc (fibreObject Qo a))) = 0 := by
      rw [map_add, map_sub, map_sub]
      linear_combination e'
    obtain ⟨p1, p2⟩ := toKRC_parity hc G hx hy h0
    rw [map_sub] at p1 p2
    exact ⟨sub_eq_zero.mp p1, sub_eq_zero.mp p2⟩
  rw [hPi, hQi, hH _ Pe Qe (fun a => (key a).1), hH _ Po Qo (fun a => (key a).2)]

include h00 hκ hs hv hsmall hΓ hH in
/-- **Lemma A from Lemma A for pairs of one degree.** -/
theorem lemmaA_of_hom : LemmaA hc G S n := by
  intro R R' hRR'
  have h := lists_of_hom hc G h00 hκ hs hv hsmall hΓ hH (R.pos ++ R'.neg) (R'.pos ++ R.neg) (fun a => by
    have e : (R.pos.map fun X => valueAt hc G X.2 a).sum - (R.neg.map fun X => valueAt hc G X.2 a).sum =
        (R'.pos.map fun X => valueAt hc G X.2 a).sum - (R'.neg.map fun X => valueAt hc G X.2 a).sum :=
      hRR' a
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    linear_combination e)
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append] at h
  show (R.pos.map fun X => integral hc G X.2).sum - (R.neg.map fun X => integral hc G X.2).sum =
    (R'.pos.map fun X => integral hc G X.2).sum - (R'.neg.map fun X => integral hc G X.2).sum
  linear_combination h

end Sums

/-! ### No variables -/

section Zero

variable {S : Set M} {K : ℕ}

theorem ext_fibre_zero (X : VFObject (M := M) S (0 + K)) (a : Fin 0 → VF M) (hsub : adjoinPt S a ⊆ S) :
    extObj hsub (fibreObject X a) = permObj (finCongr (Nat.zero_add K)) X := by
  have e : ∀ y : Fin K → VF M, Fin.append a y = y ∘ finCongr (Nat.zero_add K) := by
    intro y
    funext i
    exact append_of_ge a y i (finCongr (Nat.zero_add K) i) (by simp)
  have key : ∀ (q q' : Mixed M (0 + K) X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
      q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  refine obj_ext rfl ?_ ?_
  · rintro ⟨y, t⟩
    show (Fin.append a y, t) ∈ X.carrier.carrier ↔ (y ∘ finCongr (Nat.zero_add K), t) ∈ X.carrier.carrier
    rw [e y]
  · rintro ⟨y, t⟩ hA hB
    have hB' : (y ∘ finCongr (Nat.zero_add K), t) ∈ X.carrier.carrier := hB
    show gammaMapValue X.form ⟨(Fin.append a y, t), hA⟩ =
      gammaMapValue X.form ⟨(y ∘ finCongr (Nat.zero_add K), t), hB'⟩
    exact key _ _ _ _ (Prod.ext (e y) rfl)

/-- **Lemma A for a pair of one degree, with no variables.** -/
theorem hom_zero (X Y : VFObject (M := M) S (0 + K))
    (h : ∀ a : Fin 0 → VF M, valueAt hc G X a = valueAt hc G Y a) :
    integral hc G (n := 0) (k := K) X = integral hc G (n := 0) (k := K) Y := by
  have hsub : adjoinPt S (Fin.elim0 : Fin 0 → VF M) ⊆ S := by
    rintro z (hz | ⟨i, _⟩)
    · exact hz
    · exact i.elim0
  have eI : ∀ Z : VFObject (M := M) S (0 + K),
      baseChangeKRC hc G hsub (valueAt hc G Z Fin.elim0) = integral hc G (n := 0) (k := K) Z := by
    intro Z
    show toKRC hc G S (baseChange hc G hsub (cls hc (fibreObject Z Fin.elim0))) = toKRC hc G S (cls hc Z)
    rw [baseChange_cls, ext_fibre_zero, permObj_finCongr]
    exact congrArg _ (ringClass_cast G hc _ (Nat.zero_add K) Z)
  rw [← eI X, ← eI Y, h]

end Zero

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- **Lemma A** for bounded, locally constant families, over the base of any setting and in any
number of variables: two representatives with the same value at every point have the same
integral. -/
theorem lemmaA (S : Setting M) :
    ∀ n : ℕ, Bounded.LemmaA S.hc (ModelValueGroup M) (S.C.base : Set M) n
  | 0 => Bounded.lemmaA_of_hom S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
      modelValued_compatible S.C.small S.nontrivialGamma
      (fun _ X Y h => Bounded.hom_zero S.hc (ModelValueGroup M) X Y h)
  | n + 1 => Bounded.lemmaA_of_hom S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
      modelValued_compatible S.C.small S.nontrivialGamma
      (fun K X Y h => homLemmaA n S K X Y h)

/-- **The integral of a function** on `VFⁿ` with values in `KRC^⋄`, over the base of a setting. It
is defined on representatives and does not depend on the representative, by Lemma A. -/
def fnIntegral (S : Setting M) (n : ℕ) (f : Bounded.Fn S.hc (ModelValueGroup M) (S.C.base : Set M) n) :
    Bounded.KRCD S.hc (ModelValueGroup M) (S.C.base : Set M) :=
  Bounded.Fn.integral S.hc (ModelValueGroup M) (S.lemmaA n) f

theorem fnIntegral_mk (S : Setting M) (n : ℕ) (R : Bounded.Rep (M := M) (S.C.base : Set M) n) :
    S.fnIntegral n (Quotient.mk (Bounded.repSetoid S.hc (ModelValueGroup M) (S.C.base : Set M) n) R) =
      R.integral S.hc (ModelValueGroup M) := rfl

/-- **The integral depends only on the values**: two functions with the same value at every point
have the same integral. -/
theorem fnIntegral_congr (S : Setting M) (n : ℕ)
    (f g : Bounded.Fn S.hc (ModelValueGroup M) (S.C.base : Set M) n)
    (h : ∀ a : Fin n → VF M, Bounded.Fn.value S.hc (ModelValueGroup M) f a =
      Bounded.Fn.value S.hc (ModelValueGroup M) g a) :
    S.fnIntegral n f = S.fnIntegral n g :=
  congrArg (S.fnIntegral n) (Bounded.Fn.ext S.hc (ModelValueGroup M) h)

theorem fnIntegral_add (S : Setting M) (n : ℕ)
    (f g : Bounded.Fn S.hc (ModelValueGroup M) (S.C.base : Set M) n) :
    S.fnIntegral n (f + g) = S.fnIntegral n f + S.fnIntegral n g :=
  Bounded.Fn.integral_add S.hc (ModelValueGroup M) (S.lemmaA n) f g

end FourierSection2.Setting
