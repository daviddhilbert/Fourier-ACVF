import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Finite polynomial charts in the original coordinates

At a prime of a polynomial ring, choose free coordinates from the coordinate
images in the residue fraction field. Over the fraction field of the free
polynomial ring, successively lift the minimal polynomials of the pivot
coordinates. Clearing denominators gives triangular equations and a single
multiplier for the prime. Noetherian induction over primes gives the atlas.
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial
open scoped nonZeroDivisors

namespace FourierSection5.Bdd

universe u v w

variable {K : Type u} {σ : Type v} [Field K]

/-- A chart for the zero locus of a polynomial, using an ordered subset of the
original coordinates as pivots. -/
structure RelChart (G : MvPolynomial σ K) where
  k : ℕ
  pivots : Fin k ↪ σ
  q : Fin k → MvPolynomial σ K
  s : MvPolynomial σ K
  certificate : s * G ∈ Ideal.span (Set.range q)

/-- The determinant of the Jacobian in the pivot coordinates. -/
def RelChart.delta {G : MvPolynomial σ K} (c : RelChart G) : MvPolynomial σ K :=
  (Matrix.of fun i j => pderiv (c.pivots j) (c.q i)).det

/-- The equations of the chart lie in the prime, the guard is nonzero there, and one
multiplier clears the whole prime. The pivot count is the height, and the Jacobian is
lower triangular in the given pivot order. -/
def RelChart.AtPrime {G : MvPolynomial σ K} (c : RelChart G)
    (P : Ideal (MvPolynomial σ K)) : Prop :=
  (∀ i, c.q i ∈ P) ∧ c.s ∉ P ∧ c.delta ∉ P ∧ P.height = c.k ∧
    (∀ f ∈ P, c.s * f ∈ Ideal.span (Set.range c.q)) ∧
    (∀ i j, i < j → pderiv (c.pivots j) (c.q i) = 0)

/-- The equations and nonvanishing condition of a chart at a field-valued point. -/
def RelChart.Contains {G : MvPolynomial σ K} (c : RelChart G) {E : Type w} [Field E]
    (φ : K →+* E) (x : σ → E) : Prop :=
  (∀ i, eval₂Hom φ x (c.q i) = 0) ∧
    eval₂Hom φ x c.s * eval₂Hom φ x c.delta ≠ 0

/-- Every field-valued point of a chart is a zero of the polynomial. -/
theorem RelChart.zero_of_contains {G : MvPolynomial σ K} (c : RelChart G)
    {E : Type w} [Field E] (φ : K →+* E) (x : σ → E)
    (hx : c.Contains φ x) : eval₂Hom φ x G = 0 := by
  have hspan : Ideal.span (Set.range c.q) ≤ RingHom.ker (eval₂Hom φ x) :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => RingHom.mem_ker.mpr (hx.1 i))
  have hzero := RingHom.mem_ker.mp (hspan c.certificate)
  rw [map_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (left_ne_zero_of_mul hx.2)

private theorem clearIdealDenominators {R D : Type*} [CommRing R] [CommRing D]
    [Algebra R D] (M : Submonoid R) [IsLocalization M D] {P Q : Ideal R}
    (hP : P.FG) (hle : P.map (algebraMap R D) ≤ Q.map (algebraMap R D)) :
    ∃ s ∈ M, ∀ f ∈ P, s * f ∈ Q := by
  classical
  obtain ⟨a, ha, hspan⟩ := Submodule.fg_def.mp hP
  have hspan' : Ideal.span a = P := hspan
  have hden (f : a) : ∃ d : M, (d : R) * (f : R) ∈ Q := by
    obtain ⟨d, hd, hmem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M D Q f).mp
      (hle (Ideal.mem_map_of_mem (algebraMap R D) (hspan' ▸ Ideal.subset_span f.property)))
    exact ⟨⟨d, hd⟩, hmem⟩
  choose d hd using hden
  let : Fintype a := ha.fintype
  let s : M := ∏ i, d i
  refine ⟨s, s.property, ?_⟩
  intro f hf
  rw [← hspan'] at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg
    let i : a := ⟨g, hg⟩
    have hi : s = (∏ j ∈ Finset.univ.erase i, d j) * d i :=
      (Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i)).symm
    rw [hi, Submonoid.coe_mul, mul_assoc]
    exact Q.mul_mem_left _ (hd i)
  · simp
  · intro g h _ _ hg hh
    rw [mul_add]
    exact Q.add_mem hg hh
  · intro r g _ hg
    rw [smul_eq_mul, mul_left_comm]
    exact Q.mul_mem_left _ hg

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem clearEquationDenominators {A : Type*} [CommRing A] [IsDomain A]
    (L : Type*) [Field L] [Algebra A L] [IsFractionRing A L] {ι : Type*}
    (q₀ : ι → MvPolynomial ι L) :
    ∃ (q : ι → MvPolynomial ι A) (d : ι → A⁰),
      (∀ i, map (algebraMap A L) (q i) = C (algebraMap A L (d i)) * q₀ i) ∧
      (Ideal.span (Set.range q)).map (map (algebraMap A L)) = Ideal.span (Set.range q₀) := by
  classical
  let M := (A⁰).map (C (σ := ι))
  have heach (i : ι) : ∃ (q : MvPolynomial ι A) (d : A⁰),
      map (algebraMap A L) q = C (algebraMap A L d) * q₀ i := by
    obtain ⟨⟨q, b⟩, hb⟩ := IsLocalization.surj M (q₀ i)
    obtain ⟨d, hd, he⟩ := b.property
    refine ⟨q, ⟨d, hd⟩, ?_⟩
    simpa only [algebraMap_def, ← he, map_C, mul_comm] using hb.symm
  choose q d hqd using heach
  have hu (i : ι) : IsUnit (C (σ := ι) (algebraMap A L (d i))) := by
    have := IsLocalization.map_units (M := M) (MvPolynomial ι L)
      ⟨C (d i : A), Submonoid.mem_map_of_mem C (d i).property⟩
    simpa only [algebraMap_def, map_C] using this
  refine ⟨q, d, hqd, ?_⟩
  rw [Ideal.map_span]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [hqd]
    exact (Ideal.span _).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine (Ideal.unit_mul_mem_iff_mem _ (hu i)).mp ?_
    rw [← hqd]
    exact Ideal.subset_span ⟨q i, Set.mem_range_self i, rfl⟩

private def coordinateSplit {τ : Type*} {k : ℕ} (e : (Fin k ⊕ τ) ≃ σ) :
    MvPolynomial σ K ≃+* MvPolynomial (Fin k) (MvPolynomial τ K) :=
  (renameEquiv K e.symm).toRingEquiv.trans (sumRingEquiv K (Fin k) τ)

private theorem coordinateSplit_symm_X {τ : Type*} {k : ℕ} (e : (Fin k ⊕ τ) ≃ σ)
    (i : Fin k) : (coordinateSplit (K := K) e).symm (X i) = X (e (.inl i)) := by
  simp [coordinateSplit, sumRingEquiv_symm_X, renameEquiv]

private theorem coordinateSplit_symm_C {τ : Type*} {k : ℕ} (e : (Fin k ⊕ τ) ≃ σ)
    (a : MvPolynomial τ K) :
    (coordinateSplit e).symm (C a) = rename (fun i => e (.inr i)) a := by
  have h : (coordinateSplit e).symm.toRingHom.comp C =
      (rename (R := K) (fun i => e (.inr i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [coordinateSplit, sumRingEquiv_symm_C_C, renameEquiv]
    · intro i
      simp [coordinateSplit, sumRingEquiv_symm_C_X, renameEquiv]
  exact DFunLike.congr_fun h a

private theorem pderiv_coordinateSplit_symm {τ : Type*} {k : ℕ} (e : (Fin k ⊕ τ) ≃ σ)
    (f : MvPolynomial (Fin k) (MvPolynomial τ K)) (i : Fin k) :
    pderiv (e (.inl i)) ((coordinateSplit e).symm f) =
      (coordinateSplit e).symm (pderiv i f) := by
  change pderiv (e (.inl i)) (rename e ((sumRingEquiv K (Fin k) τ).symm f)) = _
  rw [pderiv_rename e.injective]
  change rename e (pderiv (.inl i) ((sumRingEquiv K (Fin k) τ).symm f)) =
    rename e ((sumRingEquiv K (Fin k) τ).symm (pderiv i f))
  congr 1
  apply (sumRingEquiv K (Fin k) τ).injective
  rw [← pderiv_sumRingEquiv, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

private abbrev ChartField (P : Ideal (MvPolynomial σ K)) :=
  FractionRing (MvPolynomial σ K ⧸ P)

private noncomputable def chartGeneric (P : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ K →ₐ[K] ChartField P :=
  (IsScalarTower.toAlgHom K (MvPolynomial σ K ⧸ P) (ChartField P)).comp
    (Ideal.Quotient.mkₐ K P)

private theorem chartGeneric_ker (P : Ideal (MvPolynomial σ K)) [P.IsPrime] :
    RingHom.ker (chartGeneric P).toRingHom = P := by
  ext r
  change algebraMap (MvPolynomial σ K ⧸ P) (ChartField P) (Ideal.Quotient.mk P r) = 0 ↔ r ∈ P
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem exists_chartCoordinates [Finite σ] (P : Ideal (MvPolynomial σ K)) [P.IsPrime] :
    ∃ (I : Set σ) (k : ℕ) (e : Fin k ⊕ I ≃ σ),
      IsTranscendenceBasis K (fun i : I => chartGeneric P (X (e (Sum.inr i)))) := by
  classical
  let A := MvPolynomial σ K ⧸ P
  let x : σ → A := fun i => Ideal.Quotient.mkₐ K P (X i)
  have hEval : aeval x = Ideal.Quotient.mkₐ K P := by
    ext i
    exact aeval_X x i
  have hTop : Algebra.adjoin K (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, hEval]
    ext a
    exact ⟨fun _ => trivial, fun _ => Ideal.Quotient.mkₐ_surjective K P a⟩
  let B := Algebra.adjoin K (Set.range x)
  let : Algebra.IsAlgebraic B A := ⟨fun a => by
    have ha : a ∈ B := by simp [B, hTop]
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : B)⟩
  obtain ⟨S, hS, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range x)
  have hr : ∀ s : S, ∃ i, x i = s.val := fun s => hS s.property
  choose j hj using hr
  have hInj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    rw [← hj a, ← hj b, hab]
  let I := Set.range j
  let f : S ≃ I := Equiv.ofInjective j hInj
  have hbI : IsTranscendenceBasis K (fun i : I => x i.val) := by
    have h := hb.comp_equiv f.symm
    convert h using 1
    funext i
    change x i.val = (f.symm i).val
    rw [← hj (f.symm i)]
    congr 1
    exact congrArg Subtype.val ((f.apply_symm_apply i).symm)
  let : Fintype (Iᶜ : Set σ) := Fintype.ofFinite _
  let k := Fintype.card (Iᶜ : Set σ)
  let e : Fin k ⊕ I ≃ σ :=
    (Equiv.sumCongr (Fintype.equivFin _).symm (Equiv.refl I)).trans
      ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl I))
  let : Algebra.IsAlgebraic A (ChartField P) :=
    IsLocalization.isAlgebraic (ChartField P) (nonZeroDivisors A)
  refine ⟨I, k, e, ?_⟩
  convert hbI.algebraMap_comp (A := ChartField P) using 1
  funext i
  have he : e (Sum.inr i) = i.val := by
    rfl
  simp only [chartGeneric, AlgHom.comp_apply, he, Function.comp_apply, x]
  rfl

private theorem exists_chartCoefficientAlgebra {E ι : Type*} [Field E] [Algebra K E]
    {x : ι → E} (hb : IsTranscendenceBasis K x) :
    ∃ a : Algebra (FractionRing (MvPolynomial ι K)) E,
      @Algebra.IsAlgebraic (FractionRing (MvPolynomial ι K)) E _ _ a ∧
      ∀ r : MvPolynomial ι K, @algebraMap (FractionRing (MvPolynomial ι K)) E _ _ a
        (algebraMap _ _ r) = aeval x r := by
  let F := IntermediateField.adjoin K (Set.range x)
  let L := FractionRing (MvPolynomial ι K)
  let e : L ≃ₐ[K] F := hb.1.aevalEquivField
  let a : L →+* E := (algebraMap F E).comp e.toRingHom
  let : Algebra L E := a.toAlgebra
  let : Algebra.IsAlgebraic F E := hb.isAlgebraic_field
  refine ⟨a.toAlgebra, ?_, ?_⟩
  · exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq
      (f := e.toRingHom) (g := RingHom.id E) e.surjective Function.injective_id rfl
  · intro r
    exact hb.1.aevalEquivField_algebraMap_apply_coe r

private def lastPolynomialEquiv (L : Type*) [CommRing L] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) L ≃ₐ[L] Polynomial (MvPolynomial (Fin n) L) :=
  (renameEquiv L finSuccEquivLast).trans (optionEquivLeft L (Fin n))

private theorem lastPolynomialEquiv_X_last (L : Type*) [CommRing L] (n : ℕ) :
    lastPolynomialEquiv L n (X (Fin.last n)) = Polynomial.X := by
  simp [lastPolynomialEquiv]

private theorem lastPolynomialEquiv_X_castSucc (L : Type*) [CommRing L] {n : ℕ}
    (i : Fin n) :
    lastPolynomialEquiv L n (X i.castSucc) = Polynomial.C (X i) := by
  simp [lastPolynomialEquiv]

private theorem lastPolynomialEquiv_rename (L : Type*) [CommRing L] {n : ℕ}
    (p : MvPolynomial (Fin n) L) :
    lastPolynomialEquiv L n (rename Fin.castSucc p) = Polynomial.C p := by
  suffices (lastPolynomialEquiv L n).toAlgHom.comp (rename Fin.castSucc) =
      (IsScalarTower.toAlgHom L (MvPolynomial (Fin n) L)
        (Polynomial (MvPolynomial (Fin n) L))) by
    exact DFunLike.congr_fun this p
  ext i
  simp [lastPolynomialEquiv_X_castSucc]

private theorem lastPolynomialEquiv_pderiv (L : Type*) [CommRing L] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) L) :
    lastPolynomialEquiv L n (pderiv (Fin.last n) p) =
      (lastPolynomialEquiv L n p).derivative := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [lastPolynomialEquiv]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [hp, lastPolynomialEquiv_X_last, Polynomial.derivative_mul, mul_comm]
    · have h : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
      simp [hp, pderiv_X_of_ne h, lastPolynomialEquiv_X_castSucc,
        Polynomial.derivative_mul, mul_comm]

private theorem pderiv_last_rename (L : Type*) [CommRing L] {n : ℕ}
    (p : MvPolynomial (Fin n) L) :
    pderiv (Fin.last n) (rename Fin.castSucc p) = 0 := by
  apply (lastPolynomialEquiv L n).injective
  rw [lastPolynomialEquiv_pderiv, lastPolynomialEquiv_rename, Polynomial.derivative_C, map_zero]

private theorem aeval_lastPolynomialEquiv {L E : Type*} [Field L] [Field E]
    [Algebra L E] {n : ℕ} (x : Fin (n + 1) → E)
    (F : IntermediateField L E) (y : Fin n → F)
    (hy : ∀ i, (y i : E) = x i.castSucc) :
    (aeval x).toRingHom =
      (Polynomial.aeval (x (Fin.last n))).toRingHom.comp
        ((Polynomial.mapRingHom (aeval y).toRingHom).comp (lastPolynomialEquiv L n).toRingHom) := by
  let e := lastPolynomialEquiv L n
  let m : Polynomial (MvPolynomial (Fin n) L) →ₐ[L] Polynomial F :=
    { Polynomial.mapRingHom (aeval y).toRingHom with
      commutes' := by intro l; simp [Polynomial.algebraMap_apply, algebraMap_eq] }
  suffices aeval x = ((Polynomial.aeval (x (Fin.last n))).restrictScalars L).comp
      (m.comp e.toAlgHom) from congrArg AlgHom.toRingHom this
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [e, m, lastPolynomialEquiv_X_last]
  · simp [e, m, lastPolynomialEquiv_X_castSucc, hy]

/-- Successively lift the minimal polynomial of each coordinate over the field generated
by its predecessors. The lifted equations generate the evaluation kernel, and their pivot
derivatives form a triangular matrix with nonzero diagonal at the given coordinates. -/
private theorem exists_triangularEquations
    {L E : Type*} [Field L] [CharZero L] [Field E] [Algebra L E] {k : ℕ}
    (x : Fin k → E) (hx : ∀ i, IsIntegral L (x i)) :
    ∃ q : Fin k → MvPolynomial (Fin k) L,
      RingHom.ker (MvPolynomial.aeval x).toRingHom = Ideal.span (Set.range q) ∧
      (∀ i j, i < j → MvPolynomial.pderiv j (q i) = 0) ∧
      ∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (q i)) ≠ 0 := by
  classical
  induction k with
  | zero =>
    let q : Fin 0 → MvPolynomial (Fin 0) L := Fin.elim0
    refine ⟨q, ?_, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    rw [Set.range_eq_empty q, Ideal.span_empty]
    apply (RingHom.injective_iff_ker_eq_bot _).mp
    intro p p' h
    obtain ⟨a, rfl⟩ := MvPolynomial.C_surjective (Fin 0) p
    obtain ⟨a', rfl⟩ := MvPolynomial.C_surjective (Fin 0) p'
    simpa using congrArg (MvPolynomial.C (σ := Fin 0)) ((algebraMap L E).injective (by simpa using h))
  | succ k ih =>
    let w : Fin k → E := x ∘ Fin.castSucc
    obtain ⟨q, hker, htri, hdiag⟩ := ih w (fun i ↦ hx i.castSucc)
    let F := IntermediateField.adjoin L (Set.range w)
    let y : Fin k → F := fun i ↦ ⟨w i, IntermediateField.subset_adjoin L _ (Set.mem_range_self i)⟩
    let f : MvPolynomial (Fin k) L →+* F := (aeval y).toRingHom
    have hy : F.val.comp (aeval y) = aeval w := by
      ext i
      simp [w, y]
    have hf : Function.Surjective f := by
      intro z
      have hz : (z : E) ∈ Algebra.adjoin L (Set.range w) := by
        rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
          (fun z hz ↦ by obtain ⟨i, rfl⟩ := hz; exact (hx i.castSucc).isAlgebraic)]
        exact z.property
      rw [Algebra.adjoin_range_eq_range_aeval] at hz
      obtain ⟨p, hp⟩ := hz
      refine ⟨p, Subtype.ext ?_⟩
      exact (DFunLike.congr_fun hy p).trans hp
    have hkerf : RingHom.ker f = Ideal.span (Set.range q) := by
      rw [← hker]
      ext p
      change aeval y p = 0 ↔ aeval w p = 0
      rw [← DFunLike.congr_fun hy p]
      exact (map_eq_zero_iff F.val Subtype.val_injective).symm
    let a := x (Fin.last k)
    have hint : IsIntegral F a := (hx (Fin.last k)).tower_top
    obtain ⟨r, hr, _, _⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.mem_lifts_of_surjective hf (minpoly F a)) (minpoly.monic hint)
    let e := lastPolynomialEquiv L k
    have he (p : MvPolynomial (Fin k) L) : e.symm (Polynomial.C p) = rename Fin.castSucc p :=
      e.symm_apply_eq.mpr (lastPolynomialEquiv_rename L p).symm
    let Q : Fin (k + 1) → MvPolynomial (Fin (k + 1)) L :=
      Fin.lastCases (e.symm r) (fun i ↦ rename Fin.castSucc (q i))
    have heval := aeval_lastPolynomialEquiv x F y (fun _ ↦ rfl)
    change (aeval x).toRingHom =
      (Polynomial.aeval a).toRingHom.comp ((Polynomial.mapRingHom f).comp e.toRingHom) at heval
    refine ⟨Q, ?_, ?_, ?_⟩
    · have h := Ideal.comap_map_of_surjective' (Polynomial.mapRingHom f)
        (Polynomial.map_surjective f hf) (Ideal.span {r})
      rw [Ideal.map_span, Set.image_singleton, Polynomial.coe_mapRingHom, hr] at h
      have hkpoly : RingHom.ker (Polynomial.aeval a).toRingHom =
          Ideal.span {minpoly F a} := minpoly.ker_aeval_eq_span_minpoly F a
      rw [heval, ← RingHom.comap_ker, ← Ideal.comap_comap, hkpoly, h,
        Polynomial.ker_mapRingHom, hkerf, Ideal.map_span, ← Ideal.span_union]
      change Ideal.comap e.toRingEquiv (Ideal.span ({r} ∪ Polynomial.C '' Set.range q)) = _
      rw [← Ideal.map_symm e.toRingEquiv, Ideal.map_span]
      congr 1
      ext p
      constructor
      · rintro ⟨r', hr', rfl⟩
        rcases hr' with hr' | ⟨v, ⟨i, rfl⟩, rfl⟩
        · rw [Set.mem_singleton_iff] at hr'
          exact ⟨Fin.last k, by simp [Q, hr', e]⟩
        · refine ⟨i.castSucc, ?_⟩
          simp only [Q, Fin.lastCases_castSucc]
          exact (he (q i)).symm
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact ⟨r, Or.inl rfl, by simp [Q]⟩
        · refine ⟨Polynomial.C (q j), Or.inr ⟨q j, Set.mem_range_self j, rfl⟩, ?_⟩
          simp only [Q, Fin.lastCases_castSucc]
          exact he (q j)
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · intro h
        exact ((Fin.le_last j).not_gt h).elim
      · refine Fin.lastCases ?_ (fun j h ↦ ?_) j
        · intro _
          simpa [Q] using pderiv_last_rename L (q i)
        · simp [Q, pderiv_rename (Fin.castSucc_injective k), htri i j (Fin.castSucc_lt_castSucc_iff.mp h)]
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hsep : (minpoly F a).Separable := by
          let : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
          exact (minpoly.irreducible hint).separable
        have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval F a)
        change (aeval x).toRingHom (pderiv (Fin.last k) (Q (Fin.last k))) ≠ 0
        rw [heval]
        simp only [Q, Fin.lastCases_last, RingHom.comp_apply,
          Polynomial.coe_mapRingHom]
        change Polynomial.aeval a (Polynomial.map f
          (lastPolynomialEquiv L k (pderiv (Fin.last k) (e.symm r)))) ≠ 0
        rw [lastPolynomialEquiv_pderiv]
        change Polynomial.aeval a (Polynomial.map f (e (e.symm r)).derivative) ≠ 0
        rw [AlgEquiv.apply_symm_apply, ← Polynomial.derivative_map, hr]
        exact hne
      · simp only [Q, Fin.lastCases_castSucc, pderiv_rename (Fin.castSucc_injective k), aeval_rename]
        exact hdiag j

private theorem chart_maximal_height {L : Type*} [Field L] (k : ℕ)
    (P : Ideal (MvPolynomial (Fin k) L)) [P.IsMaximal] : P.height = k := by
  induction k with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv L (Fin 0)
    let Q := P.map e.toRingHom
    have hQ : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hQ0 : Q = ⊥ := Q.eq_bot_or_top.resolve_right hQ.ne_top
    rw [← e.height_map P]
    change Q.height = (0 : ℕ)
    rw [hQ0, Ideal.height_bot]
    simp
  | succ k ih =>
    let e := (MvPolynomial.finSuccEquiv L k).toRingEquiv
    let Q := P.map e.toRingHom
    have hQ : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let I := Q.comap Polynomial.C
    have hI : I.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    have hLie : Q.LiesOver I := ⟨rfl⟩
    rw [← e.height_map P]
    change Q.height = ((k + 1 : ℕ) : ℕ∞)
    rw [Polynomial.height_eq_height_add_one I Q, ih I]
    simp

private theorem chart_algebraic_kernel_height {L E : Type*} [Field L] [Field E] [Algebra L E]
    {k : ℕ} (z : Fin k → E) (hz : ∀ i, IsAlgebraic L (z i)) :
    (RingHom.ker (MvPolynomial.aeval z : MvPolynomial (Fin k) L →ₐ[L] E).toRingHom).height = k := by
  let A := IntermediateField.adjoin L (Set.range z)
  let f : MvPolynomial (Fin k) L →ₐ[L] E := MvPolynomial.aeval z
  have hr : A.toSubalgebra = f.range := by
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by
      rintro _ ⟨i, rfl⟩
      exact hz i)]
    exact (MvPolynomial.aeval_range z).symm
  let g : MvPolynomial (Fin k) L →ₐ[L] A :=
    f.codRestrict A.toSubalgebra (fun p => hr.symm ▸ f.mem_range_self p)
  have hg : Function.Surjective g := by
    intro a
    have ha : (a : E) ∈ A.toSubalgebra := a.property
    obtain ⟨p, hp⟩ := f.mem_range.mp (hr ▸ ha)
    exact ⟨p, Subtype.ext hp⟩
  have hker : RingHom.ker g.toRingHom = RingHom.ker f.toRingHom := by
    ext p
    simp only [RingHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hm : (RingHom.ker f.toRingHom).IsMaximal :=
    hker ▸ RingHom.ker_isMaximal_of_surjective g.toRingHom hg
  exact chart_maximal_height k _

section PrimeChart

variable [Finite σ] [CharZero K]

/-- A prime containing `G` admits a triangular chart in the original coordinates. -/
theorem exists_chart_at_prime (G : MvPolynomial σ K)
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime] (hG : G ∈ P) :
    ∃ c : RelChart G, c.AtPrime P := by
  classical
  -- Regard the free coordinates as coefficients, then pass to their fraction field.
  obtain ⟨I, k, e, hb⟩ := exists_chartCoordinates P
  let A := MvPolynomial I K
  let L := FractionRing A
  let E := ChartField P
  let B := MvPolynomial (Fin k) A
  let D := MvPolynomial (Fin k) L
  let M : Submonoid B := A⁰.map C
  let split : MvPolynomial σ K ≃+* B := coordinateSplit e
  let loc : B →+* D := map (algebraMap A L)
  let ev : MvPolynomial σ K →+* E := (chartGeneric P).toRingHom
  let x : Fin k → E := fun i => ev (X (e (.inl i)))
  obtain ⟨a, ha, hEval⟩ := exists_chartCoefficientAlgebra hb
  let : Algebra L E := a
  let : Algebra.IsAlgebraic L E := ha
  let : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective A L)
  have hGeneric : chartGeneric P = aeval (fun i : σ => ev (X i)) := by
    ext i
    exact (aeval_X (R := K) (fun i : σ => ev (X i)) i).symm
  have hx (i : Fin k) : IsIntegral L (x i) := Algebra.IsIntegral.isIntegral (x i)
  let f : D →+* E := (aeval x).toRingHom
  have hComm : f.comp loc = ev.comp split.symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change f (map (algebraMap A L) (C r)) = ev ((coordinateSplit e).symm (C r))
      rw [map_C, coordinateSplit_symm_C]
      change (aeval x) (C (algebraMap A L r)) = (chartGeneric P) (rename _ r)
      rw [aeval_C, hEval]
      conv_rhs => rw [hGeneric, aeval_rename]
      rfl
    · intro i
      change (aeval x) (map (algebraMap A L) (X i)) =
        ev ((coordinateSplit e).symm (X i))
      rw [map_X, aeval_X, coordinateSplit_symm_X]
  have hComm' (p : B) : f (loc p) = ev (split.symm p) := DFunLike.congr_fun hComm p
  have hker : (RingHom.ker f).comap loc = P.comap split.symm.toRingHom := by
    rw [RingHom.comap_ker, hComm, ← RingHom.comap_ker, chartGeneric_ker]
  -- Row denominators are units after localization, so the cleared equations
  -- still generate the localized kernel.
  obtain ⟨q₀, hker₀, htr₀, hdiag₀⟩ := exists_triangularEquations x hx
  obtain ⟨q, d, hq, hmap⟩ := clearEquationDenominators (A := A) L q₀
  let Q : Ideal B := Ideal.span (Set.range q)
  have hmap' : Q.map loc = RingHom.ker f := hmap.trans hker₀.symm
  have hQ (i : Fin k) : q i ∈ P.comap split.symm.toRingHom := by
    rw [← hker, ← hmap']
    exact Ideal.mem_map_of_mem loc (Ideal.subset_span (Set.mem_range_self i))
  have hclear : ∃ s ∈ M, ∀ g ∈ P.comap split.symm.toRingHom, s * g ∈ Q := by
    refine clearIdealDenominators (D := D) M (Ideal.fg_of_isNoetherianRing _) ?_
    change (P.comap split.symm.toRingHom).map loc ≤ Q.map loc
    rw [hmap', ← hker]
    exact Ideal.map_comap_le
  obtain ⟨s, hs, hcert⟩ := hclear
  have hcert' (g : MvPolynomial σ K) (hg : g ∈ P) :
      split.symm s * g ∈ Ideal.span (Set.range (fun i => split.symm (q i))) := by
    have heq : Q.map split.symm.toRingHom =
        Ideal.span (Set.range (fun i => split.symm (q i))) := by
      rw [Ideal.map_span]
      congr 1
      exact (Set.range_comp split.symm q).symm
    rw [← heq]
    have hmem : split g ∈ P.comap split.symm.toRingHom := by
      change split.symm (split g) ∈ P
      simpa only [RingEquiv.symm_apply_apply] using hg
    have hm := Ideal.mem_map_of_mem split.symm.toRingHom (hcert (split g) hmem)
    change split.symm (s * split g) ∈ Q.map split.symm.toRingHom at hm
    simpa only [map_mul, RingEquiv.symm_apply_apply] using hm
  let c : RelChart G := ⟨k, ⟨fun i => e (.inl i), e.injective.comp Sum.inl_injective⟩,
    fun i => split.symm (q i), split.symm s, hcert' G hG⟩
  have hc_s : c.s ∉ P := by
    obtain ⟨r, hr, hrs⟩ := hs
    intro hcs
    have hsz : f (loc s) = 0 := by
      rw [hComm']
      exact RingHom.mem_ker.mp ((chartGeneric_ker P).symm ▸ hcs)
    rw [← hrs] at hsz
    change (aeval x) (map (algebraMap A L) (C r)) = 0 at hsz
    rw [map_C, aeval_C] at hsz
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hr)
      ((IsFractionRing.injective A L) ((algebraMap L E).injective (by simpa using hsz)))
  have hderiv (i j : Fin k) :
      loc (pderiv j (q i)) = C (algebraMap A L (d i)) * pderiv j (q₀ i) := by
    change map (algebraMap A L) (pderiv j (q i)) = _
    rw [← pderiv_map, hq, pderiv_mul, pderiv_C, zero_mul, zero_add]
  have htr (i j : Fin k) (hij : i < j) : pderiv (c.pivots j) (c.q i) = 0 := by
    change pderiv (e (.inl j)) ((coordinateSplit e).symm (q i)) = 0
    rw [pderiv_coordinateSplit_symm]
    suffices pderiv j (q i) = 0 by simp [this]
    apply MvPolynomial.map_injective (algebraMap A L) (IsFractionRing.injective A L)
    change loc (pderiv j (q i)) = loc 0
    rw [hderiv, htr₀ i j hij, mul_zero, map_zero]
  have hc_delta : c.delta ∉ P := by
    intro hd
    have hdz : ev c.delta = 0 :=
      RingHom.mem_ker.mp ((chartGeneric_ker P).symm ▸ hd)
    let J : Matrix (Fin k) (Fin k) E := Matrix.of fun i j =>
      ev (pderiv (c.pivots j) (c.q i))
    have hJL : J.IsLowerTriangular := by
      intro i j hij
      change ev (pderiv (c.pivots j) (c.q i)) = 0
      rw [htr i j hij, map_zero]
    have hJ : J.det ≠ 0 := hJL.det_ne_zero_iff.mpr fun i => by
      change ev (pderiv (e (.inl i)) ((coordinateSplit e).symm (q i))) ≠ 0
      rw [pderiv_coordinateSplit_symm]
      change ev (split.symm (pderiv i (q i))) ≠ 0
      rw [← hComm', hderiv, map_mul]
      refine mul_ne_zero ?_ (hdiag₀ i)
      change aeval x (C (algebraMap A L (d i))) ≠ 0
      rw [aeval_C]
      have hd := mem_nonZeroDivisors_iff_ne_zero.mp (d i).property
      simpa only [map_zero] using
        (algebraMap L E).injective.ne ((IsFractionRing.injective A L).ne hd)
    apply hJ
    rw [RelChart.delta, RingHom.map_det] at hdz
    exact hdz
  have hheight : P.height = c.k := by
    calc
      P.height = (P.comap split.symm.toRingHom).height := (split.symm.height_comap P).symm
      _ = (RingHom.ker f).height := by
        rw [← hker]
        exact IsLocalization.height_under M _
      _ = c.k := chart_algebraic_kernel_height x (fun i => (hx i).isAlgebraic)
  exact ⟨c, hQ, hc_s, hc_delta, hheight, hcert', htr⟩

end PrimeChart

private def ChartsCoverPrimes {R C : Type*} [CommRing R]
    (equations : C → Ideal R) (guard : C → R) (I : Ideal R) (charts : List C) : Prop :=
  ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → ∃ c ∈ charts, equations c ≤ Q ∧ guard c ∉ Q

private theorem covers_over_minimalPrimes {R C : Type*} [CommRing R] [IsNoetherianRing R]
    (equations : C → Ideal R) (guard : C → R) (I : Ideal R)
    (h : ∀ p ∈ I.minimalPrimes, ∃ A, ChartsCoverPrimes equations guard p A) :
    ∃ A, ChartsCoverPrimes equations guard I A := by
  classical
  let : Finite I.minimalPrimes := (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).to_subtype
  let : Fintype I.minimalPrimes := Fintype.ofFinite _
  choose charts hcharts using fun p : I.minimalPrimes => h p p.2
  refine ⟨(Finset.univ.toList : List I.minimalPrimes).flatMap charts, ?_⟩
  intro Q hQ hIQ
  let := hQ
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hIQ
  obtain ⟨c, hc, heq, hguard⟩ := hcharts ⟨P, hP⟩ Q hQ hPQ
  exact ⟨c, List.mem_flatMap.mpr ⟨⟨P, hP⟩, by simp, hc⟩, heq, hguard⟩

private theorem exists_finite_prime_cover {R C : Type*} [CommRing R] [IsNoetherianRing R]
    (equations : C → Ideal R) (guard : C → R) (I : Ideal R)
    (available : ∀ P : Ideal R, P.IsPrime → I ≤ P →
      ∃ c, equations c ≤ P ∧ guard c ∉ P) :
    ∃ A, ChartsCoverPrimes equations guard I A := by
  apply covers_over_minimalPrimes equations guard I
  suffices ∀ P : Ideal R, P.IsPrime → I ≤ P →
      ∃ A, ChartsCoverPrimes equations guard P A by
    exact fun P hP => this P hP.1.1 hP.1.2
  intro P
  induction P using WellFoundedGT.induction with
  | ind P ih =>
    intro hP hIP
    obtain ⟨c, hce, hcg⟩ := available P hP hIP
    -- Inside V(P), the chart leaves only the primes that contain its guard.
    let J := P ⊔ Ideal.span {guard c}
    have hPJ : P < J := left_lt_sup.mpr (mt P.span_singleton_le_iff_mem.mp hcg)
    obtain ⟨A, hA⟩ := covers_over_minimalPrimes equations guard J (by
      intro Q hQ
      have hJQ := hQ.1.2
      exact ih Q (lt_of_lt_of_le hPJ hJQ) hQ.1.1 (hIP.trans (hPJ.le.trans hJQ)))
    refine ⟨c :: A, ?_⟩
    intro Q hQ hPQ
    by_cases hcQ : guard c ∈ Q
    · have hJQ : J ≤ Q := sup_le hPQ (Q.span_singleton_le_iff_mem.mpr hcQ)
      obtain ⟨d, hd, hde, hdg⟩ := hA Q hQ hJQ
      exact ⟨d, List.mem_cons_of_mem _ hd, hde, hdg⟩
    · exact ⟨c, by simp, hce.trans hPQ, hcQ⟩

variable [Finite σ] [CharZero K]

/-- One finite list of charts describes the zero set in every field extension.
Each chart in the list comes from a prime containing the polynomial. -/
theorem exists_finite_atlas (G : MvPolynomial σ K) :
    ∃ charts : List (RelChart G),
      (∀ c ∈ charts, ∃ P : Ideal (MvPolynomial σ K), P.IsPrime ∧ G ∈ P ∧ c.AtPrime P) ∧
      ∀ (E : Type w) [Field E] (φ : K →+* E) (x : σ → E),
        eval₂Hom φ x G = 0 ↔ ∃ c ∈ charts, c.Contains φ x := by
  classical
  let C := {c : RelChart G // ∃ P : Ideal (MvPolynomial σ K), P.IsPrime ∧ G ∈ P ∧ c.AtPrime P}
  obtain ⟨charts, hcharts⟩ := exists_finite_prime_cover
    (fun c : C => Ideal.span (Set.range c.val.q)) (fun c => c.val.s * c.val.delta)
    (Ideal.span {G}) (by
      intro P hP hG
      let := hP
      have hGP := P.span_singleton_le_iff_mem.mp hG
      obtain ⟨c, hc⟩ := exists_chart_at_prime G P hGP
      have ⟨hq, hs, hd, _⟩ := hc
      exact ⟨⟨c, P, hP, hGP, hc⟩, Ideal.span_le.mpr (Set.range_subset_iff.mpr hq),
        fun h => (hP.mem_or_mem h).elim hs hd⟩)
  refine ⟨charts.map Subtype.val, ?_, fun E _ φ x => ⟨?_, ?_⟩⟩
  · intro c hc
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
    exact d.property
  · intro hx
    let f := eval₂Hom φ x
    obtain ⟨c, hc, he, hg⟩ := hcharts (RingHom.ker f) (RingHom.ker_isPrime f)
      ((RingHom.ker f).span_singleton_le_iff_mem.mpr (RingHom.mem_ker.mpr hx))
    refine ⟨c.val, List.mem_map_of_mem hc,
      fun i => RingHom.mem_ker.mp (he (Ideal.subset_span (Set.mem_range_self i))), ?_⟩
    simpa only [RingHom.mem_ker, map_mul, f] using hg
  · rintro ⟨c, -, hc⟩
    exact c.zero_of_contains φ x hc

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.exists_chart_at_prime
#print axioms FourierSection5.Bdd.RelChart.zero_of_contains
#print axioms FourierSection5.Bdd.exists_finite_atlas
