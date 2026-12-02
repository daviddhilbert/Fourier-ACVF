import FourierSection2.BoundedNonzero
import FourierSection2.BoundedFunctions
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# The grading of `K μ_Γ VF^⋄[*]`, and equality in `KRC^⋄`

Diamond's ring `K μ_Γ VF^⋄[*]` is a ring presentation, with no grading in its definition. Its
relations are homogeneous, so it is graded by the number of `VF`-coordinates. Here:

* `degCoaction : K → K[X]` sends the class of an object of degree `k` to `[A] Xᵏ`.
  `IsHomogeneous k x` means `degCoaction x = x Xᵏ`.
* `eval_one_degCoaction`, `isHomogeneous_coeff`: every `x` is the sum of the coefficients of
  `degCoaction x`, and the `k`-th coefficient is homogeneous of degree `k`. A decomposition into
  homogeneous elements is unique (`coeff_degCoaction_of_isHomogeneous`). So **`K` is the direct sum
  of its homogeneous pieces.**
* `toKRC_eq_iff`: **for `x`, `y` homogeneous of one degree, `x = y` in `KRC^⋄ = K ⧸ (u - 1)` if and
  only if `uᴺ x = uᴺ y` in `K` for some `N`.** This is the description of the zeroth graded piece of
  `K[√u⁻¹]` (an element is `x √u⁻ᵏ` with `x` of degree `k`, and equality is equality after
  multiplying by a power of `u`), so `KRCD` is that piece.
* `lemmaA_homogeneous_iff`: **Lemma A for two homogeneous representatives of one degree is
  equivalent to the fibrewise principle** `FibrewisePrinciple`: if for every `a` the classes of the
  fibres `X_a`, `Y_a` agree in `K μ_Γ VF^⋄[*]` over `S⟨a⟩` after multiplying by a power of `u`, then
  the classes of `X`, `Y` agree over `S` after multiplying by a power of `u`. The fibrewise
  principle is a statement here; for the base of a setting it follows from `Setting.homLemmaA`
  (module `BoundedLemmaAHom`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Polynomial
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace FourierSection2.Bounded

/-! ### Ring theory -/

/-- If `(u X² - 1) P = d Xᵏ` for a polynomial `P`, then `uᵐ d = 0` for some `m`. -/
theorem exists_pow_mul_eq_zero {R : Type*} [CommRing R] (u d : R) (k : ℕ) (P : R[X])
    (h : (C u * X ^ 2 - 1) * P = C d * X ^ k) : ∃ m : ℕ, u ^ m * d = 0 := by
  have hc : ∀ j, P.coeff j =
      u * (if 2 ≤ j then P.coeff (j - 2) else 0) - (if j = k then d else 0) := by
    intro j
    have h2 : (C u * X ^ 2 - 1) * P = C u * (P * X ^ 2) - P := by ring
    have h1 : (C u * (P * X ^ 2) - P).coeff j = (C d * X ^ k).coeff j := by rw [← h2, h]
    rw [coeff_C_mul_X_pow, coeff_sub, coeff_C_mul, coeff_mul_X_pow'] at h1
    linear_combination -h1
  have hA : ∀ j, j < k → P.coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rw [hc j, if_neg (ne_of_lt hj), sub_zero]
      split_ifs with h2
      · rw [ih (j - 2) (by omega) (by omega), mul_zero]
      · rw [mul_zero]
  have hB : ∀ m, P.coeff (k + 2 * m) = -(u ^ m * d) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, hc k, if_pos rfl, pow_zero, one_mul]
      split_ifs with h2
      · rw [hA _ (by omega), mul_zero, zero_sub]
      · rw [mul_zero, zero_sub]
    | succ m ih =>
      rw [hc, if_pos (by omega), if_neg (by omega), sub_zero,
        show k + 2 * (m + 1) - 2 = k + 2 * m by omega, ih, pow_succ]
      ring
  refine ⟨P.natDegree + 1, ?_⟩
  have h0 := hB (P.natDegree + 1)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)] at h0
  exact neg_eq_zero.mp h0.symm

/-! ### The degree coaction -/

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] (S : Set M)

/-- **The degree coaction** `K → K[X]`: the class of an object of degree `k` goes to `[A] Xᵏ`. -/
def degCoaction : KD hc G S →+* (KD hc G S)[X] := twist G hc (C : KD hc G S →+* (KD hc G S)[X]) X

variable {S}

theorem degCoaction_cls {n : ℕ} (A : VFObject (M := M) S n) :
    degCoaction hc G S (cls hc A) = C (cls hc A) * X ^ n := twist_cls G hc _ _ A

/-- `x` is homogeneous of degree `k`. -/
def IsHomogeneous (k : ℕ) (x : KD hc G S) : Prop := degCoaction hc G S x = C x * X ^ k

theorem isHomogeneous_cls {n : ℕ} (A : VFObject (M := M) S n) : IsHomogeneous hc G n (cls hc A) :=
  degCoaction_cls hc G A

theorem IsHomogeneous.add {k : ℕ} {x y : KD hc G S} (hx : IsHomogeneous hc G k x)
    (hy : IsHomogeneous hc G k y) : IsHomogeneous hc G k (x + y) := by
  rw [IsHomogeneous, map_add, hx, hy, map_add, add_mul]

theorem IsHomogeneous.neg {k : ℕ} {x : KD hc G S} (hx : IsHomogeneous hc G k x) :
    IsHomogeneous hc G k (-x) := by
  rw [IsHomogeneous, map_neg, hx, map_neg, neg_mul]

theorem IsHomogeneous.sub {k : ℕ} {x y : KD hc G S} (hx : IsHomogeneous hc G k x)
    (hy : IsHomogeneous hc G k y) : IsHomogeneous hc G k (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hc G (hy.neg hc G)

theorem IsHomogeneous.mul {k l : ℕ} {x y : KD hc G S} (hx : IsHomogeneous hc G k x)
    (hy : IsHomogeneous hc G l y) : IsHomogeneous hc G (k + l) (x * y) := by
  rw [IsHomogeneous, map_mul, hx, hy, map_mul, pow_add]
  ring

theorem isHomogeneous_zero (k : ℕ) : IsHomogeneous hc G k (0 : KD hc G S) := by
  rw [IsHomogeneous, map_zero, map_zero, zero_mul]

theorem isHomogeneous_uD : IsHomogeneous hc G 2 (uD hc G S) :=
  twist_uD G hc (C : KD hc G S →+* (KD hc G S)[X]) X

theorem IsHomogeneous.uD_pow_mul {k : ℕ} {x : KD hc G S} (hx : IsHomogeneous hc G k x) (N : ℕ) :
    IsHomogeneous hc G (2 * N + k) (uD hc G S ^ N * x) := by
  induction N with
  | zero => simpa using hx
  | succ N ih =>
    have h := (isHomogeneous_uD hc G (S := S)).mul hc G ih
    have e : uD hc G S ^ (N + 1) * x = uD hc G S * (uD hc G S ^ N * x) := by ring
    have e2 : 2 * (N + 1) + k = 2 + (2 * N + k) := by omega
    rw [e, e2]
    exact h

/-- The counit: setting `X = 1` in the coaction gives back the element. -/
theorem eval_one_degCoaction (x : KD hc G S) : (degCoaction hc G S x).eval 1 = x := by
  have h : (Polynomial.evalRingHom (1 : KD hc G S)).comp (degCoaction hc G S) = RingHom.id _ := by
    apply hom_ext
    intro k A
    show (degCoaction hc G S (cls hc A)).eval 1 = cls hc A
    rw [degCoaction_cls]
    simp
  exact congrArg (fun F : KD hc G S →+* KD hc G S => F x) h

/-- **Every element is the sum of its homogeneous components.** -/
theorem sum_coeff_degCoaction (x : KD hc G S) :
    ((degCoaction hc G S x).sum fun _ a => a) = x := by
  have h := eval_one_degCoaction hc G x
  rw [Polynomial.eval_eq_sum] at h
  simpa using h

/-- Coassociativity of the coaction. -/
theorem coassoc_degCoaction (x : KD hc G S) :
    (degCoaction hc G S x).map (degCoaction hc G S) =
      (degCoaction hc G S x).eval₂ (C.comp C) (C X * X) := by
  have h : (Polynomial.mapRingHom (degCoaction hc G S)).comp (degCoaction hc G S) =
      (Polynomial.eval₂RingHom (C.comp C) (C X * X)).comp (degCoaction hc G S) := by
    apply hom_ext
    intro k A
    show (degCoaction hc G S (cls hc A)).map (degCoaction hc G S) =
      (degCoaction hc G S (cls hc A)).eval₂ (C.comp C) (C X * X)
    rw [degCoaction_cls]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      degCoaction_cls, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RingHom.comp_apply, mul_pow, map_mul,
      map_pow]
    ring
  exact congrArg (fun F : KD hc G S →+* (KD hc G S)[X][X] => F x) h

theorem coeff_eval₂_CX {R : Type*} [CommRing R] (P : R[X]) (j : ℕ) :
    (P.eval₂ (C.comp C) (C X * X : R[X][X])).coeff j = C (P.coeff j) * X ^ j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, coeff_add, hp, hq, coeff_add, map_add, add_mul]
  | monomial n a =>
    rw [eval₂_monomial, RingHom.comp_apply, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · simp

/-- **The components are homogeneous**: the `k`-th coefficient of `degCoaction x` is homogeneous of
degree `k`. -/
theorem isHomogeneous_coeff (x : KD hc G S) (k : ℕ) :
    IsHomogeneous hc G k ((degCoaction hc G S x).coeff k) := by
  have h := congrArg (fun Q : (KD hc G S)[X][X] => Q.coeff k) (coassoc_degCoaction hc G x)
  simp only [coeff_map, coeff_eval₂_CX] at h
  exact h

/-- A homogeneous element is its own component, and its other components vanish. -/
theorem coeff_degCoaction_of_isHomogeneous {k : ℕ} {x : KD hc G S} (hx : IsHomogeneous hc G k x)
    (j : ℕ) : (degCoaction hc G S x).coeff j = if j = k then x else 0 := by
  rw [hx, coeff_C_mul_X_pow]

/-! ### Equality in `KRC^⋄` -/

/-- **Equality in `KRC^⋄` of homogeneous elements of one degree** is equality in
`K μ_Γ VF^⋄[*]` after multiplication by a power of `u = 𝐜₀ 𝐨₀`. -/
theorem toKRC_eq_iff {k : ℕ} {x y : KD hc G S} (hx : IsHomogeneous hc G k x)
    (hy : IsHomogeneous hc G k y) :
    toKRC hc G S x = toKRC hc G S y ↔ ∃ N : ℕ, uD hc G S ^ N * x = uD hc G S ^ N * y := by
  constructor
  · intro h
    have hmem : x - y ∈ Ideal.span {uD hc G S - 1} := (Ideal.Quotient.eq).mp h
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hmem
    have hd := (hx.sub hc G hy)
    have hρ := congrArg (degCoaction hc G S) hz
    rw [map_mul, map_sub, map_one, isHomogeneous_uD hc G, hd] at hρ
    obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero (uD hc G S) (x - y) k (degCoaction hc G S z)
      (by rw [← hρ]; ring)
    exact ⟨N, by rw [← sub_eq_zero, ← mul_sub]; exact hN⟩
  · rintro ⟨N, hN⟩
    have h := congrArg (toKRC hc G S) hN
    have hu : toKRC hc G S (uD hc G S) = 1 := dehom_u _
    rwa [map_mul, map_mul, map_pow, hu, one_pow, one_mul, one_mul] at h

/-- For classes of objects of one degree. -/
theorem toKRC_cls_eq_iff {n : ℕ} (A B : VFObject (M := M) S n) :
    toKRC hc G S (cls hc A) = toKRC hc G S (cls hc B) ↔
      ∃ N : ℕ, uD hc G S ^ N * cls hc A = uD hc G S ^ N * cls hc B :=
  toKRC_eq_iff hc G (isHomogeneous_cls hc G A) (isHomogeneous_cls hc G B)

/-! ### Lemma A, restated in `K μ_Γ VF^⋄[*]` -/

section LemmaA

variable {n k : ℕ}

theorem valueAt_eq_iff (X Y : VFObject (M := M) S (n + k)) (a : Fin n → VF M) :
    valueAt hc G X a = valueAt hc G Y a ↔
      ∃ N : ℕ, uD hc G (adjoinPt S a) ^ N * cls hc (fibreObject X a) =
        uD hc G (adjoinPt S a) ^ N * cls hc (fibreObject Y a) :=
  toKRC_cls_eq_iff hc G _ _

theorem integral_eq_iff (X Y : VFObject (M := M) S (n + k)) :
    integral hc G X = integral hc G Y ↔
      ∃ N : ℕ, uD hc G S ^ N * cls hc X = uD hc G S ^ N * cls hc Y :=
  toKRC_cls_eq_iff hc G _ _

variable (S n k) in
/-- **The fibrewise principle** (a statement; for the base of a setting it follows from
`Setting.homLemmaA`, module `BoundedLemmaAHom`): two objects of `μ_Γ VF^⋄[n + k]`
whose fibres over every `a ∈ VFⁿ` have the same class over `S⟨a⟩`, up to a power of `u`, have the
same class over `S`, up to a power of `u`. -/
def FibrewisePrinciple : Prop :=
  ∀ X Y : VFObject (M := M) S (n + k),
    (∀ a : Fin n → VF M, ∃ N : ℕ, uD hc G (adjoinPt S a) ^ N * cls hc (fibreObject X a) =
      uD hc G (adjoinPt S a) ^ N * cls hc (fibreObject Y a)) →
    ∃ N : ℕ, uD hc G S ^ N * cls hc X = uD hc G S ^ N * cls hc Y

/-- **Lemma A for two homogeneous representatives of one degree is the fibrewise principle.** -/
theorem lemmaA_homogeneous_iff :
    (∀ X Y : VFObject (M := M) S (n + k), (∀ a, valueAt hc G X a = valueAt hc G Y a) →
      integral hc G X = integral hc G Y) ↔ FibrewisePrinciple hc G S n k := by
  constructor
  · intro h X Y hXY
    exact (integral_eq_iff hc G X Y).mp (h X Y fun a => (valueAt_eq_iff hc G X Y a).mpr (hXY a))
  · intro h X Y hXY
    exact (integral_eq_iff hc G X Y).mpr (h X Y fun a => (valueAt_eq_iff hc G X Y a).mp (hXY a))

end LemmaA

/-! ### Classes generate additively -/

section Span

/-- The classes of objects, of all degrees. -/
def classSet : Set (KD hc G S) := {y | ∃ (n : ℕ) (A : VFObject (M := M) S n), y = cls hc A}

/-- The classes of objects form a submonoid: the unit is the class of the point, and a product of
classes is the class of the product. -/
def classSubmonoid : Submonoid (KD hc G S) where
  carrier := classSet hc G
  one_mem' := ⟨0, pointObject hc S, (ringClass_one G hc _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨n, A, rfl⟩ ⟨m, B, rfl⟩
    exact ⟨n + m, DiamondIntegral.Section6.DiamondProduct.VFObject.product hc A B,
      (ringClass_product G hc _ A B).symm⟩

/-- **Every element of `K μ_Γ VF^⋄[*]` is a sum of classes of objects with signs.** -/
theorem mem_closure_classSet (x : KD hc G S) : x ∈ AddSubgroup.closure (classSet hc G (S := S)) := by
  have hall : ∀ z : FreeCommRing (Gen (M := M) S),
      Ideal.Quotient.mk (relationIdeal G hc (pointObject hc S)) z ∈
        Subring.closure (classSet hc G (S := S)) := by
    intro z
    induction z using FreeCommRing.induction_on with
    | neg_one =>
      rw [map_neg, map_one]
      exact (Subring.closure _).neg_mem (Subring.closure _).one_mem
    | of a => exact Subring.subset_closure ⟨a.1, a.2, rfl⟩
    | add a b ha hb => rw [map_add]; exact (Subring.closure _).add_mem ha hb
    | mul a b ha hb => rw [map_mul]; exact (Subring.closure _).mul_mem ha hb
  have hx : x ∈ Subring.closure (classSet hc G (S := S)) := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hall z
  rw [Subring.mem_closure_iff] at hx
  have hsub : Submonoid.closure (classSet hc G (S := S)) = classSubmonoid hc G :=
    Submonoid.closure_eq (classSubmonoid hc G)
  rw [hsub] at hx
  exact hx

end Span

end FourierSection2.Bounded
