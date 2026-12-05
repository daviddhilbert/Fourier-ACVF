import FourierSection5.QuestionCUniform
import FourierSection5.QuestionCHypotheses

/-! # The local constancy of normalized values of a uniform distribution -/

set_option autoImplicit false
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

private abbrev UBase (T : Setting M) : Set M := T.C.base
local notation "Pt" n => (Fin n → VF M)
local notation "Poly" n => MvPolynomial (Fin n) (VF M)
local notation "rv" => SpecialTransformations.Section5.rv
local notation "G" => ModelValueGroup M

private theorem overBase_map {n : ℕ} (S : Setting M) (P : Poly n) (hP : OverBase S P) :
    ∃ Q : MvPolynomial (Fin n) S.fieldBase.field, MvPolynomial.map S.fieldBase.field.subtype Q = P := by
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, hP d⟩, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  exact P.as_sum.symm

private theorem overBase_prod {n m : ℕ} (S : Setting M) (P : Fin m → Poly n)
    (hP : ∀ i, OverBase S (P i)) : OverBase S (∏ i, P i) := by
  choose Q hQ using fun i => overBase_map S (P i) (hP i)
  rw [show (∏ i, P i) = MvPolynomial.map S.fieldBase.field.subtype (∏ i, Q i) by
    simp only [map_prod, hQ] ]
  intro d
  rw [MvPolynomial.coeff_map]
  exact (show S.fieldBase.field from (∏ i, Q i).coeff d).property

private theorem overBase_eval {n : ℕ} {S T : Setting M} (hST : UBase S ⊆ UBase T)
    {P : Poly n} (hP : OverBase S P) (x : Pt n) (hx : ∀ i, (x i).val ∈ UBase T) :
    (MvPolynomial.eval x P).val ∈ UBase T := by
  let y : Fin n → T.fieldBase.field := fun i => ⟨x i, hx i⟩
  obtain ⟨Q, rfl⟩ := overBase_map T P (fun m => hST (hP m))
  rw [MvPolynomial.eval_map]
  have he : MvPolynomial.eval₂ T.fieldBase.field.subtype x Q =
      T.fieldBase.field.subtype (MvPolynomial.eval y Q) := by
    exact (Q.hom_eval₂ (RingHom.id _) T.fieldBase.field.subtype y).symm
  exact he.symm ▸ (MvPolynomial.eval y Q).property

private def phasePolynomial {n : ℕ} (P : Poly (n + 1)) : Polynomial (Poly n) :=
  MvPolynomial.optionEquivLeft (VF M) (Fin n) (MvPolynomial.rename finSuccEquivLast P)

private theorem overBase_leadingCoeff {n : ℕ} (S : Setting M) {P : Poly (n + 1)}
    (hP : OverBase S P) : OverBase S (phasePolynomial P).leadingCoeff := by
  intro d
  let f := (finSuccEquivLast (n := n))
  let l := d.optionElim (Polynomial.natDegree (phasePolynomial P))
  have hsurj : ↑l.support ⊆ Set.range f := fun z _ => f.surjective z
  obtain ⟨d', hd'⟩ : ∃ d', Finsupp.mapDomain f d' = l :=
    ⟨_, Finsupp.mapDomain_comapDomain f f.injective l hsurj⟩
  have he : (phasePolynomial P).leadingCoeff.coeff d = P.coeff d' := by
    rw [phasePolynomial, Polynomial.leadingCoeff, MvPolynomial.optionEquivLeft_coeff_coeff]
    change (MvPolynomial.rename f P).coeff l = P.coeff d'
    rw [← hd', MvPolynomial.coeff_rename_mapDomain f f.injective]
  exact he.symm ▸ hP _

private theorem phasePolynomial_ne_zero {n : ℕ} {P : Poly (n + 1)} (hP : P ≠ 0) :
    phasePolynomial P ≠ 0 := by
  intro h
  apply hP
  apply (MvPolynomial.rename_injective _ finSuccEquivLast.injective)
  apply (MvPolynomial.optionEquivLeft (VF M) (Fin n)).injective
  simpa only [map_zero, phasePolynomial] using h

private theorem phase_shift_mem {S T : Setting M} (hST : UBase S ⊆ UBase T)
    {pi d : VF M} (hpi : pi.val ∈ UBase S) (hd : d.val ∈ UBase T) (j : ℤ) :
    (d + (j : VF M) * pi).val ∈ UBase T := by
  change d + (j : VF M) * pi ∈ T.fieldBase.field
  exact add_mem hd (mul_mem (T.fieldBase.field.intCast_mem j) (hST hpi))

private theorem phase_shift_small {pi d : VF M} (hpi : Valued.v pi < 1) (j : ℤ) :
    d - (d + (j : VF M) * pi) ∈ mmSet := by
  let v : Valuation (VF M) G := Valued.v
  have hj : v (j : VF M) ≤ 1 :=
    (Valuation.mem_integer_iff v _).mp (intCast_mem v.integer j)
  have hsub : d - (d + (j : VF M) * pi) = -((j : VF M) * pi) := by
    exact (sub_add_eq_sub_sub d d ((j : VF M) * pi)).trans
      ((congrArg (· - ((j : VF M) * pi)) (sub_self d)).trans (zero_sub _))
  rw [mem_mmSet_iff_v, hsub]
  have hneg (x : VF M) : Valued.v (-x) = Valued.v x := Valuation.map_neg Valued.v x
  rw [hneg, map_mul]
  exact (mul_le_of_le_one_left' hj).trans_lt hpi

private theorem adjoinPt_le {T U : Setting M} (hTU : UBase T ⊆ UBase U)
    {k : ℕ} {y : Pt k} (hy : ∀ i, (y i).val ∈ UBase U) :
    Bounded.adjoinPt (UBase T) y ⊆ UBase U := by
  rintro z (hz | ⟨i, rfl⟩)
  · exact hTU hz
  · exact hy i

private theorem rep_phase_agreement {n : ℕ} {U : Setting M} (F : IRep U n)
    {a x : Pt n} {d : Pt 1} {z : VF M}
    (ha : ∀ i, (a i).val ∈ UBase U) (hd : ∀ i, (d i).val ∈ UBase U)
    (hz : z.val ∈ UBase U) (hsmall : d 0 - z ∈ mmSet)
    (heq :
      let W := ext0 U x
      ∀ (hl : Bounded.adjoinPt (UBase U) (Fin.append (fun _ : Fin 1 => z) x) ⊆ UBase W)
        (hr : Bounded.adjoinPt (UBase U) (Fin.append (fun _ : Fin 1 => z) a) ⊆ UBase W),
        Bounded.baseChangeKRC U.hc G hl
          (Setting.Fun.value U F.1 (Fin.append (fun _ : Fin 1 => z) x)) =
        Bounded.baseChangeKRC U.hc G hr
          (Setting.Fun.value U F.1 (Fin.append (fun _ : Fin 1 => z) a))) :
    Agr U.hc (Setting.Fun.value U F.1 (Fin.append d x))
      (Setting.Fun.value U F.1 (Fin.append d a)) := by
  let W := ext0 U x
  have hUW : UBase U ⊆ UBase W := base_subset_ext0 U x
  have hxW : ∀ i, (x i).val ∈ UBase W := coord_mem_ext0 (S := U) x
  have hl := adjoinPt_le hUW (append_mem_base (fun i => hUW (hd i)) hxW)
  have hr := adjoinPt_le hUW (append_mem_base (fun i => hUW (hd i)) (fun i => hUW (ha i)))
  have hl' := adjoinPt_le hUW (append_mem_base (fun _ : Fin 1 => hUW hz) hxW)
  have hr' := adjoinPt_le hUW (append_mem_base (fun _ : Fin 1 => hUW hz) (fun i => hUW (ha i)))
  refine agr_of_bc_eq hl hr (fun v hv => (ext0_definable U x v hv).mono ?_) ?_
  · rintro v (hv | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr ⟨Fin.natAdd 1 i, by simp [vfValues, Fin.append_right]⟩)
  · exact ((F.2 d (fun _ => z) x hsmall).bc_eq hl hl').trans
      ((heq hl' hr').trans ((F.2 d (fun _ => z) a hsmall).bc_eq hr hr').symm)

private theorem rep_value_over {n : ℕ} {S U W : Setting M} (R : RepFam S (Radii M) n)
    (p : Radii M) (hU : UBase (ext0 S p.val) ⊆ UBase U) (hUW : UBase U ⊆ UBase W)
    (y : Pt (1 + n)) (hy : ∀ i, (y i).val ∈ UBase W)
    (hSy : UBase (ext0 S (Fin.append p.val y)) ⊆ UBase W) :
    Bounded.baseChangeKRC U.hc G (adjoinPt_le hUW hy)
      (Setting.Fun.value U
        (funBc _ U hU (Quotient.mk _ (R.repAt p (ext0 S p.val) Set.Subset.rfl))) y) =
      R.pointValue (fibreParam p y) W hSy := by
  let F : (ext0 S p.val).Fun (1 + n) := Quotient.mk _ (R.repAt p (ext0 S p.val) Set.Subset.rfl)
  change Bounded.baseChangeKRC U.hc G (adjoinPt_le hUW hy)
    (Setting.Fun.value U (funBc _ U hU F) y) = _
  rw [funBc_value hU F y, baseChangeKRC_baseChangeKRC]
  exact R.repAt_value_over p y (ext0 S p.val) W Set.Subset.rfl (hU.trans hUW) hSy

private theorem exists_small_for_finset (T : Setting M) {ι : Type} (J : Finset ι) (p : ι → VF M)
    (hp : ∀ j ∈ J, p j ≠ 0) (hpT : ∀ j ∈ J, (p j).val ∈ UBase T)
    (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ UBase T) :
    ∃ s : VF M, s ≠ 0 ∧ s.val ∈ UBase T ∧ Valued.v s ≤ Valued.v r ∧
      ∀ j ∈ J, Valued.v s < Valued.v (p j) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨r, hr, hrT, le_rfl, by simp⟩
  | insert j J _ ih =>
    obtain ⟨s, hs, hsT, hsle, hJ⟩ := ih
      (fun k hk => hp k (Finset.mem_insert_of_mem hk))
      (fun k hk => hpT k (Finset.mem_insert_of_mem hk))
    have hjm := Finset.mem_insert_self j J
    obtain ⟨t, ht, htT, -, hlt⟩ := T.exists_point_above (finiteValue (p j) (hp j hjm))
      (T.finiteValue_named_of_mem _ (hp j hjm) (hpT j hjm))
    have htv : Valued.v t < Valued.v (p j) :=
      (DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible _ _).mp hlt
    refine ⟨minPt s t, minPt_ne_zero hs ht, minPt_mem hsT htT,
      (minPt_le_left _ _).trans hsle, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact (minPt_le_right _ _).trans_lt htv
    · exact (minPt_le_left _ _).trans_lt (hJ k hk)

private theorem rv_sum_of_dominant {I : Finset ℕ} {f : ℕ → VF M} {j : ℕ}
    (hj : j ∈ I) (hn : f j ≠ 0) (hsmall : ∀ k ∈ I \ {j}, Valued.v (f k) < Valued.v (f j)) :
    rv (∑ k ∈ I, f k) = rv (f j) := by
  apply (DiamondIntegral.Section6.rv_eq_iff_value_close hn).mpr
  apply (DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible _ _).mpr
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hj, add_sub_cancel_left]
  exact Valuation.map_sum_lt _ (Valued.v.ne_zero_iff.mpr hn) hsmall

/-- For small enough `s`, the RV of each sum is the RV of its least nonzero term. -/
private theorem small_eval (T : Setting M) {ι τ : Type} [Fintype ι]
    (A : Set τ) (a : τ) (I : ι → Finset ℕ) (f : ι → ℕ → τ → VF M)
    (hf : ∀ i k, k ∈ I i → (f i k a).val ∈ UBase T)
    (hne : ∀ i k, k ∈ I i → f i k a ≠ 0)
    (hRV : ∀ u ∈ A, ∀ i k, k ∈ I i → rv (f i k u) = rv (f i k a))
    (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ UBase T) :
    ∃ s : VF M, s ≠ 0 ∧ s.val ∈ UBase T ∧ Valued.v s ≤ Valued.v r ∧
      ∀ u ∈ A, ∀ i, rv (∑ k ∈ I i, f i k u * s^k) = rv (∑ k ∈ I i, f i k a * s^k) := by
  classical
  obtain ⟨p, hp, hpT, hpv⟩ := T.exists_point_pos
  let J := Σ i : ι, {j : ℕ // j ∈ I i} × {k : ℕ // k ∈ I i}
  let q (b : J) := f b.1 b.2.1 a / f b.1 b.2.2 a
  obtain ⟨s, hs, hsT, hsle, hsq⟩ := exists_small_for_finset T (Finset.univ : Finset J) q
    (fun b _ => div_ne_zero (hne _ _ b.2.1.2) (hne _ _ b.2.2.2))
    (fun b _ => (T.mem_fieldBase _).mp
      (div_mem ((T.mem_fieldBase _).mpr (hf _ _ b.2.1.2))
        ((T.mem_fieldBase _).mpr (hf _ _ b.2.2.2))))
    (minPt r p) (minPt_ne_zero hr hp) (minPt_mem hrT hpT)
  have hs1 := (hsle.trans (minPt_le_right r p)).trans hpv.le
  refine ⟨s, hs, hsT, hsle.trans (minPt_le_left _ _), fun u hu i => ?_⟩
  by_cases hI : (I i).Nonempty
  · let j := (I i).min' hI
    have hj : j ∈ I i := Finset.min'_mem _ _
    have hv (k : ℕ) (hk : k ∈ I i) : Valued.v (f i k u) = Valued.v (f i k a) :=
      (DiamondIntegral.Section7.Lemma720.vfValue_eq_iff modelValued_compatible _ _).mp
        (congrArg Values.vrv (hRV u hu i k hk))
    have hnu : f i j u ≠ 0 := by
      intro h
      apply Valued.v.ne_zero_iff.mpr (hne i j hj)
      rw [← hv j hj, h, map_zero]
    have hdom (k : ℕ) (hk : k ∈ I i \ {j}) :
        Valued.v (f i k a * s^k) < Valued.v (f i j a * s^j) := by
      have hkI := (Finset.mem_sdiff.mp hk).1
      have hkj : k ≠ j := by simpa using (Finset.mem_sdiff.mp hk).2
      have hjk : j < k := lt_of_le_of_ne (Finset.min'_le _ _ hkI) (Ne.symm hkj)
      have hqk := hsq (⟨i, ⟨j, hj⟩, ⟨k, hkI⟩⟩ : J) (Finset.mem_univ _)
      change Valued.v s < Valued.v (f i j a / f i k a) at hqk
      rw [map_div₀] at hqk
      have hqk' := (lt_div_iff₀ ((Valuation.pos_iff _).mpr (hne i k hkI))).mp hqk
      have hpow : Valued.v s ^ (k - j) ≤ Valued.v s := by
        simpa only [pow_one] using pow_le_pow_right_of_le_one' hs1 (show 1 ≤ k - j by omega)
      have hbound : Valued.v (f i k a) * Valued.v s ^ (k - j) < Valued.v (f i j a) := by
        calc
          _ ≤ Valued.v (f i k a) * Valued.v s := mul_le_mul_of_nonneg_left hpow zero_le
          _ < _ := by simpa only [mul_comm] using hqk'
      have hspos : 0 < Valued.v s := (Valuation.pos_iff _).mpr hs
      have hbound' := mul_lt_mul_of_pos_right hbound (pow_pos hspos j)
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjk.le] at hbound'
      rw [map_mul, map_mul, map_pow, map_pow]
      exact hbound'
    have hdomu (k : ℕ) (hk : k ∈ I i \ {j}) :
        Valued.v (f i k u * s^k) < Valued.v (f i j u * s^j) := by
      rw [map_mul, map_mul, hv k (Finset.mem_sdiff.mp hk).1, hv j hj, ← map_mul, ← map_mul]
      exact hdom k hk
    have hprod (x : VF M) (hx : x ≠ 0) : x * s^j ≠ 0 := by
      apply Valued.v.ne_zero_iff.mp
      rw [map_mul, map_pow]
      exact mul_ne_zero (Valued.v.ne_zero_iff.mpr hx) (pow_ne_zero _ (Valued.v.ne_zero_iff.mpr hs))
    refine (rv_sum_of_dominant hj (hprod _ hnu) hdomu).trans ?_
    refine Eq.trans ?_ (rv_sum_of_dominant hj (hprod _ (hne i j hj)) hdom).symm
    change DiamondIntegral.Section2.rv M (f i j u * s^j) =
      DiamondIntegral.Section2.rv M (f i j a * s^j)
    rw [DiamondIntegral.Section7.Lemma720.rv_mul_eq, DiamondIntegral.Section7.Lemma720.rv_mul_eq]
    exact congrArg (· * DiamondIntegral.Section2.rv M (s^j)) (hRV u hu i j hj)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp

private theorem rv_cancel_mul {x y c : VF M} (hc : c ≠ 0)
    (h : rv (c * x) = rv (c * y)) : rv x = rv y := by
  change DiamondIntegral.Section2.rv M x = DiamondIntegral.Section2.rv M y
  change DiamondIntegral.Section2.rv M (c * x) = DiamondIntegral.Section2.rv M (c * y) at h
  have he := DiamondIntegral.Section6.rv_multiply_same_leading_term c⁻¹ _ _ h
  change DiamondIntegral.Section2.rv M (c⁻¹ * (c * x)) =
    DiamondIntegral.Section2.rv M (c⁻¹ * (c * y)) at he
  have hx : c⁻¹ * (c * x) = x := inv_mul_cancel_left₀ hc x
  have hy : c⁻¹ * (c * y) = y := inv_mul_cancel_left₀ hc y
  rwa [hx, hy] at he

private theorem clearInverse {K : Type*} [Field K] (F : Subfield K) {n : ℕ}
    (P : MvPolynomial (Fin (2 + (1 + n))) F) :
    ∃ (l : ℕ) (Q : Polynomial (MvPolynomial (Fin (n + 1)) F)),
      ∀ (s : K), s ≠ 0 → ∀ (u : Fin n → K) (z : K),
        Polynomial.eval₂ (MvPolynomial.eval₂Hom F.subtype (Fin.snoc u z)) s Q =
          s ^ l * MvPolynomial.eval₂ F.subtype
            (Fin.append ![s, s⁻¹] (Fin.append (fun _ : Fin 1 => z) u)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, Polynomial.C (MvPolynomial.C c), fun s _ u z => by simp⟩
  | add A B ihA ihB =>
    obtain ⟨a, Q, hQ⟩ := ihA
    obtain ⟨b, R, hR⟩ := ihB
    refine ⟨a + b, Polynomial.X ^ b * Q + Polynomial.X ^ a * R, fun s hs u z => ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, hQ s hs u z, hR s hs u z, MvPolynomial.eval₂_add, pow_add]
    ring
  | mul_X A j ih =>
    obtain ⟨a, Q, hQ⟩ := ih
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.cases ?_ (fun j' => ?_) i
      · refine ⟨a, Q * Polynomial.X, fun s hs u z => ?_⟩
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, hQ s hs u z,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Fin.append_left]
        simp
        ring
      · have hj' : j' = (0 : Fin 1) := Subsingleton.elim _ _
        subst j'
        refine ⟨a + 1, Q, fun s hs u z => ?_⟩
        rw [hQ s hs u z, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
          Fin.append_left, pow_succ]
        simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        symm
        calc
          _ = s ^ a * (MvPolynomial.eval₂ F.subtype
            (Fin.append ![s, s⁻¹] (Fin.append (fun _ : Fin 1 => z) u)) A * (s * s⁻¹)) := by ring
          _ = _ := by simp [hs]
    · let k : Fin (n + 1) := Fin.addCases (fun _ : Fin 1 => Fin.last n) Fin.castSucc i
      refine ⟨a, Q * Polynomial.C (MvPolynomial.X k), fun s hs u z => ?_⟩
      have hk : Fin.snoc (α := fun _ => K) u z k = Fin.append (fun _ : Fin 1 => z) u i := by
        dsimp only [k]
        refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
        · simp
        · simp
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hQ s hs u z,
        MvPolynomial.eval₂Hom_X', hk, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        Fin.append_right, mul_assoc]

private theorem clearInverseCoeffs {n : ℕ} (S : Setting M) (P : Poly (2 + (1 + n)))
    (hP : OverBase S P) :
    ∃ (l : ℕ) (I : Finset ℕ) (Q : ℕ → Poly (n + 1)),
      (∀ k ∈ I, Q k ≠ 0) ∧ (∀ k, OverBase S (Q k)) ∧
      ∀ (s : VF M), s ≠ 0 → ∀ (u : Pt n) (z : VF M),
        (∑ k ∈ I, MvPolynomial.eval (Fin.snoc u z) (Q k) * s ^ k) =
          s ^ l * MvPolynomial.eval (Fin.append (pt2 s s⁻¹) (Fin.append (fun _ : Fin 1 => z) u)) P := by
  let F := S.fieldBase.field
  obtain ⟨A, hA⟩ := overBase_map S P hP
  obtain ⟨l, Q, hQ⟩ := clearInverse F A
  refine ⟨l, Q.support, fun k => MvPolynomial.map F.subtype (Q.coeff k), ?_, ?_, ?_⟩
  · intro k hk hz
    apply Polynomial.mem_support_iff.mp hk
    apply MvPolynomial.map_injective Subtype.val_injective (f := F.subtype)
    simpa only [map_zero] using hz
  · intro k d
    rw [MvPolynomial.coeff_map]
    exact (S.mem_fieldBase _).mp ((Q.coeff k).coeff d).property
  · intro s hs u z
    have h := hQ s hs u z
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum, MvPolynomial.eval₂_eq_eval_map, hA] at h
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq_eval_map] at h
    exact h

private theorem specialize_coefficients (h810 : SpecHK.Lemma810 M) (S : Setting M)
    {n N : ℕ} (I : Fin N → Finset ℕ) (Q : Fin N → ℕ → Poly (n + 1))
    (hQ : ∀ i k, k ∈ I i → Q i k ≠ 0) (hQS : ∀ i k, OverBase S (Q i k))
    (pi : VF M) (hpiS : pi.val ∈ UBase S) (hpi : pi ≠ 0) (hpos : Valued.v pi < 1) :
    ∃ P : Poly n, P ≠ 0 ∧ OverBase S P ∧
      let V : Set (Pt n) := {a | MvPolynomial.eval a P ≠ 0}
      ∃ e : V → {r : VF M // r ≠ 0},
        (UBase S).Definable LRV (Set.range fun a : V => Fin.snoc (vfValues a.val) (e a).val.val) ∧
        ∀ a : V,
          let B := ballV a.val (e a).val
          B ⊆ V ∧ ∀ d : VF M, ∃ j : ℤ,
            let z := d + (j : VF M) * pi
            ∀ u ∈ B, ∀ i k, k ∈ I i →
              rv (MvPolynomial.eval (Fin.snoc u z) (Q i k)) =
                rv (MvPolynomial.eval (Fin.snoc a.val z) (Q i k)) ∧
              MvPolynomial.eval (Fin.snoc a.val z) (Q i k) ≠ 0 := by
  classical
  let J := Unit ⊕ (Σ i : Fin N, {k : ℕ // k ∈ I i})
  let f := Fintype.equivFin J
  let A : J → Poly (n + 1) := Sum.elim (fun _ => 1) (fun ik => Q ik.1 ik.2)
  let C := A ∘ f.symm
  have hC (j) : C j ≠ 0 := by
    change A (f.symm j) ≠ 0
    rcases f.symm j with _ | ik
    · exact one_ne_zero
    · exact hQ _ _ ik.2.property
  have hCS (j) : OverBase S (C j) := by
    change OverBase S (A (f.symm j))
    rcases f.symm j with _ | ik
    · intro d
      change ((1 : Poly (n + 1)).coeff d).val ∈ UBase S
      rw [MvPolynomial.coeff_one]
      split <;> first | exact S.one_mem_base | exact S.zero_mem_base
    · exact hQS _ _
  let P := ∏ j, (phasePolynomial (C j)).leadingCoeff
  have hP : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ =>
      Polynomial.leadingCoeff_ne_zero.mpr (phasePolynomial_ne_zero (hC j)))
  let V : Set (Pt n) := {a | MvPolynomial.eval a P ≠ 0}
  have heval (a : Pt n) : MvPolynomial.eval a P =
      ∏ j, MvPolynomial.eval a (phasePolynomial (C j)).leadingCoeff :=
    map_prod (MvPolynomial.eval a) _ _
  let V₀ : Set (Pt n) := {a | (∏ j, MvPolynomial.eval a (phasePolynomial (C j)).leadingCoeff) ≠ 0}
  have hV (a : Pt n) : a ∈ V ↔ a ∈ V₀ := by
    change (MvPolynomial.eval a P ≠ 0) ↔ _
    rw [heval]
    rfl
  let fV (a : V) : V₀ := ⟨a.val, (hV a.val).mp a.property⟩
  obtain ⟨e, he, hloc⟩ := h810 S n _ pi hpiS hpi hpos C hC hCS
  refine ⟨P, hP, overBase_prod S _ (fun j => overBase_leadingCoeff S (hCS j)),
    fun a => e (fV a), ?_, ?_⟩
  · convert he using 1
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fV a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a.val, (hV a.val).mpr a.property⟩, rfl⟩
  · intro a
    obtain ⟨hB, hD⟩ := hloc (fV a)
    have hBall := ballV_eq a.val (e (fV a)).property
    refine ⟨fun x hx => (hV x).mpr (hB (hBall ▸ hx)), fun d => ?_⟩
    obtain ⟨j, _, _, hj⟩ := hD d
    refine ⟨j, fun u hu i k hk => ?_⟩
    have hj' := hj u (hBall ▸ hu) (f (Sum.inr ⟨i, ⟨k, hk⟩⟩))
    simpa only [C, Function.comp_apply, Equiv.symm_apply_apply, A, Sum.elim_inr] using hj'

section Coherence

set_option maxHeartbeats 4000000

section Phases

variable {T : Setting M} {n m : ℕ}

private theorem namedTuple_le {x : Fin n → VF M} (hx : ∀ i, (x i).val ∈ UBase T) :
    Bounded.adjoinPt (UBase T) x ⊆ UBase T :=
  adjoinPt_le Set.Subset.rfl hx

private def namedValue (F : T.Fun n) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ UBase T) : KR T :=
  Bounded.baseChangeKRC T.hc G (namedTuple_le hx) (Setting.Fun.value T F x)

private theorem namedValue_pint_agree (F F' : T.Fun (n + m)) (d d' : Fin n → VF M)
    (hd : ∀ i, (d i).val ∈ UBase T) (hd' : ∀ i, (d' i).val ∈ UBase T)
    (h : ∀ x, Agr T.hc (Setting.Fun.value T F (Fin.append d x))
      (Setting.Fun.value T F' (Fin.append d' x))) :
    namedValue (Setting.Fun.pint T F) d hd = namedValue (Setting.Fun.pint T F') d' hd' := by
  have hT := ext0_le_self d hd
  have hT' := ext0_le_self d' hd'
  have hslice : funBc (ext0 T d) T hT (Setting.Fun.slice T.reduce d F) =
      funBc (ext0 T d') T hT' (Setting.Fun.slice T.reduce d' F') := by
    apply Setting.Fun.ext
    intro x
    erw [funBc_value, funBc_value, Setting.Fun.slice_value, Setting.Fun.slice_value,
      baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
    exact (h x).bc_eq _ _
  have h1 := (pint_agr_slice F d).bc_eq (namedTuple_le hd) hT
  have h2 := (pint_agr_slice F' d').bc_eq (namedTuple_le hd') hT'
  rw [← funBc_integral] at h1 h2
  -- The integral on the quotient of representatives uses Lemma A.
  exact h1.trans (congrArg (Setting.Fun.integral T) hslice |>.trans h2.symm)

private theorem namedValue_smul (c : KR T) (F : T.Fun n) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ UBase T) :
    namedValue (c • F) x hx = c * namedValue F x hx := by
  unfold namedValue
  erw [smul_value, map_mul, toPt, baseChangeKRC_baseChangeKRC, baseChangeKRC_refl]

private theorem namedValue_sub (F F' : T.Fun n) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ UBase T) :
    namedValue (F - F') x hx = namedValue F x hx - namedValue F' x hx := by
  simp only [namedValue, sub_eq_add_neg, Setting.Fun.value_add, Setting.Fun.value_neg, map_add, map_neg]

end Phases

section BallAveraging

variable {T : Setting M} {n : ℕ}

private def ballRep (y : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (hy : ∀ i, (y i).val ∈ UBase T) (hcT : c.val ∈ UBase T) : IRep T n :=
  ⟨charNG T n (ballData T y c hc hy hcT) 0 T.zero_mem_base,
    firstInv_charNG (ballData T y c hc hy hcT) 0 T.zero_mem_base⟩

private theorem ballRep_value (y : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (hy : ∀ i, (y i).val ∈ UBase T) (hcT : c.val ∈ UBase T) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Setting.Fun.value T (ballRep y c hc hy hcT).1 (Fin.append d x) =
      if d 0 ∈ mmSet ∧ x ∈ ballV y c then 1 else 0 := by
  change Setting.Fun.value T (charNG T n (ballData T y c hc hy hcT) 0 T.zero_mem_base) _ = _
  rw [charN_valueG]
  exact if_congr (charCond_ball y c hc hy hcT d x) rfl rfl

private theorem mulBall_value (F : IRep T n) (y : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (hy : ∀ i, (y i).val ∈ UBase T) (hcT : c.val ∈ UBase T) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Setting.Fun.value T (mulIRep (ballRep y c hc hy hcT) F).1 (Fin.append d x) =
      if x ∈ ballV y c then Setting.Fun.value T F.1 (Fin.append d x) else 0 := by
  by_cases hx : x ∈ ballV y c
  · rw [ite_eq_left hx]
    have hball : lastSlice T (ballRep y c hc hy hcT).1 x = mmFun (ext0 T x) := by
      apply lastSlice_eq_of_agr
      intro e
      rw [ballRep_value]
      by_cases he : e 0 ∈ mmSet
      · rw [ite_eq_left ⟨he, hx⟩, mmFun_value_mem _ he]
        exact Agr.one
      · rw [ite_eq_right (fun h => he h.1), mmFun_value_not_mem _ he]
        exact Agr.zero
    have hsl : lastSlice T (mulIRep (ballRep y c hc hy hcT) F).1 x = lastSlice T F.1 x := by
      change lastSlice T (mulFun T (ballRep y c hc hy hcT).1 F.1) x = _
      rw [lastSlice_mulFun, hball, starFun_mm_right _ ((firstInv_iff_lastSlice mmSet _).mp F.2 x)]
    have h1 := lastSlice_value (mulIRep (ballRep y c hc hy hcT) F).1 x d
    rw [hsl] at h1
    refine (h1.symm.trans (lastSlice_value F.1 x d) ?_).eq
    rintro z (hz | ⟨i, rfl⟩)
    · exact (ext0_definable T x z hz).mono
        ((adjoinPt_append_right d x).trans Set.subset_union_left)
    · exact Bounded.definable₁_of_mem (Set.subset_union_left
        (adjoinPt_append_left d x (coord_mem_adjoinPt d i)))
  · rw [ite_eq_right hx]
    apply value_zero_of_lastSlice
    change lastSlice T (mulFun T (ballRep y c hc hy hcT).1 F.1) x = _
    rw [lastSlice_mulFun, lastSlice_zero_of_value (F := (ballRep y c hc hy hcT).1)
      (fun d => by rw [ballRep_value, ite_eq_right (fun h => hx h.2)]), starFun_zero_right]

private theorem ballRep_integral (y : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (hy : ∀ i, (y i).val ∈ UBase T) (hcT : c.val ∈ UBase T) :
    leb (ballRep y c hc hy hcT).1 = oPow' T n c hc hcT • mmFun T := by
  change leb (charNG T n (ballData T y c hc hy hcT) 0 T.zero_mem_base) = _
  rw [leb_charN_insideG _ _ _ _ (fun i => by
    show (0 : VF M) * c ∈ ooSet
    erw [zero_mul]
    exact zero_mem_ooSet)]
  have h0 : (0 : VF M) + ∑ i, (ballData T y c hc hy hcT).a i * (ballData T y c hc hy hcT).b i = 0 := by
    have hmulzero (x : VF M) : x * 0 = 0 := mul_zero x
    have hsum : (∑ _ : Fin n, (0 : VF M)) = 0 := Finset.sum_const_zero
    simp only [ballData, hmulzero]
    erw [hsum]
    exact add_zero _
  have hec : ecFun T _ (sumAB_memG (ballData T y c hc hy hcT) 0 T.zero_mem_base) = mmFun T := by
    rw [← ecFun_zero]
    exact ecFun_congr h0 _ _
  rw [hec]
  rfl

end BallAveraging

section QuotientPhases

variable {T U : Setting M} {n : ℕ}

private def phaseDiff (F : FnOmega T) (d d' : Fin 1 → VF M)
    (hd : ∀ i, (d i).val ∈ UBase T) (hd' : ∀ i, (d' i).val ∈ UBase T) : KR T :=
  namedValue F.1 d hd - namedValue F.1 d' hd'

private theorem phaseDiff_eq {F F' : FnOmega T}
    (h : Ideal.Quotient.mk (fnVOIdeal T) F = Ideal.Quotient.mk (fnVOIdeal T) F')
    (d d' : Fin 1 → VF M) (hd : ∀ i, (d i).val ∈ UBase T)
    (hd' : ∀ i, (d' i).val ∈ UBase T) (hdd' : d 0 - d' 0 ∈ ooSet) :
    phaseDiff F d d' hd hd' = phaseDiff F' d d' hd hd' := by
  have hi := ((mem_fnVOIdeal (F - F')).mp (Ideal.Quotient.eq.mp h)) d d' hdd'
  have he : namedValue (F.1 - F'.1) d hd = namedValue (F.1 - F'.1) d' hd' :=
    hi.bc_eq (namedTuple_le hd) (namedTuple_le hd')
  rw [namedValue_sub, namedValue_sub] at he
  unfold phaseDiff
  linear_combination he

private theorem kcc_eq_of_phaseDiff (L R : KCC T)
    (h : ∀ (U : Setting M) (hTU : UBase T ⊆ UBase U)
      (d d' : Fin 1 → VF M) (hd : ∀ i, (d i).val ∈ UBase U)
      (hd' : ∀ i, (d' i).val ∈ UBase U), d 0 - d' 0 ∈ ooSet →
      ∃ F F' : FnOmega U, Ideal.Quotient.mk (fnVOIdeal U) F = kccBc hTU L ∧
        Ideal.Quotient.mk (fnVOIdeal U) F' = kccBc hTU R ∧
        phaseDiff F d d' hd hd' = phaseDiff F' d d' hd hd') :
    L = R := by
  obtain ⟨L, rfl⟩ := Ideal.Quotient.mk_surjective L
  obtain ⟨R, rfl⟩ := Ideal.Quotient.mk_surjective R
  refine Ideal.Quotient.eq.mpr ((mem_fnVOIdeal (L - R)).mpr (fun d d' hdd' => ?_))
  let U := ext0 T (Fin.append d d')
  have hTU := base_subset_ext0 T (Fin.append d d')
  have hd : ∀ i, (d i).val ∈ UBase U := fun i => by
    simpa only [Fin.append_left] using coord_mem_ext0 (S := T) (Fin.append d d') (Fin.castAdd 1 i)
  have hd' : ∀ i, (d' i).val ∈ UBase U := fun i => by
    simpa only [Fin.append_right] using coord_mem_ext0 (S := T) (Fin.append d d') (Fin.natAdd 1 i)
  obtain ⟨F, F', hF, hF', he⟩ := h U hTU d d' hd hd' hdd'
  rw [kccBc_mk] at hF hF'
  have hphase := (phaseDiff_eq hF d d' hd hd' hdd').symm.trans
    (he.trans (phaseDiff_eq hF' d d' hd hd' hdd'))
  have hjoint : Bounded.adjoinPt (UBase T) d ∪ Bounded.adjoinPt (UBase T) d' =
      Bounded.adjoinPt (UBase T) (Fin.append d d') := by
    refine Set.Subset.antisymm (Set.union_subset (adjoinPt_append_left d d') (adjoinPt_append_right d d')) ?_
    rintro z (hz | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hz)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩)
      · exact Or.inr (Or.inr ⟨j, by
          change (d' j).val = ((Fin.append d d') (Fin.natAdd 1 j)).val
          rw [Fin.append_right]⟩)
  refine agr_of_bc_eq (adjoinPt_append_left d d' |>.trans (adjoinPt_subset_ext0 T _))
    (adjoinPt_append_right d d' |>.trans (adjoinPt_subset_ext0 T _))
    (fun z hz => hjoint ▸ ext0_definable T (Fin.append d d') z hz) ?_
  change namedValue (funBc T U hTU L.1) d hd - namedValue (funBc T U hTU L.1) d' hd' =
    namedValue (funBc T U hTU R.1) d hd - namedValue (funBc T U hTU R.1) d' hd' at hphase
  simp only [namedValue, funBc_value, baseChangeKRC_baseChangeKRC] at hphase
  change Bounded.baseChangeKRC T.hc G _ (Setting.Fun.value T (L.1 - R.1) d) =
    Bounded.baseChangeKRC T.hc G _ (Setting.Fun.value T (L.1 - R.1) d')
  simp only [sub_eq_add_neg, Setting.Fun.value_add, Setting.Fun.value_neg, map_add, map_neg] at hphase ⊢
  linear_combination hphase

end QuotientPhases

section Normalization

variable {T : Setting M} {n : ℕ}

private def scaledLeb (k : KR T) (F : IRep T n) : FnOmega T :=
  k • lebIRep T n F

private theorem scaledLeb_mk (k : KR T) (F : IRep T n) :
    Ideal.Quotient.mk (fnVOIdeal T) (scaledLeb k F) =
      toKCC T k * integralIFn T n (Submodule.Quotient.mk F) := by
  rw [integralIFn_mk, toKCC, RingHom.comp_apply, ← map_mul]
  exact congrArg (Ideal.Quotient.mk (fnVOIdeal T)) (Algebra.smul_def k (lebIRep T n F))

private theorem avg_namedValue (F : IRep T n) (a y : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ UBase T) (hy : ∀ i, (y i).val ∈ UBase T)
    (hcT : c.val ∈ UBase T) (d : Fin 1 → VF M) (hd : ∀ i, (d i).val ∈ UBase T)
    (hF : ∀ x ∈ ballV y c, Agr T.hc (Setting.Fun.value T F.1 (Fin.append d x))
      (Setting.Fun.value T F.1 (Fin.append d a))) :
    let hda : ∀ i, ((Fin.append d a) i).val ∈ UBase T := fun i =>
      Fin.addCases (fun j => by simpa only [Fin.append_left] using hd j)
        (fun j => by simpa only [Fin.append_right] using ha j) i
    namedValue (leb (mulIRep (ballRep y c hc hy hcT) F).1) d hd =
      oPow' T n c hc hcT * namedValue F.1 (Fin.append d a) hda := by
  intro hda
  let k := namedValue F.1 (Fin.append d a) hda
  let hzero : ∀ i : Fin 1, ((0 : Fin 1 → VF M) i).val ∈ UBase T := fun _ => T.zero_mem_base
  have hcmp : namedValue (leb (mulIRep (ballRep y c hc hy hcT) F).1) d hd =
      namedValue (leb (k • (ballRep y c hc hy hcT).1)) 0 hzero := by
    apply namedValue_pint_agree
    intro x
    erw [mulBall_value, smul_value, ballRep_value]
    by_cases hx : x ∈ ballV y c
    · rw [ite_eq_left hx, ite_eq_left ⟨zero_mem_mmSet, hx⟩, mul_one]
      refine (hF x hx).trans_sub ((Agr.bc (namedTuple_le hda) _).symm.trans_sub
        (Agr.bc _ k).symm ?_) ?_
      · exact fun _ hz => Or.inl (Or.inl hz)
      · exact fun _ hz => Or.inr (Or.inl (namedTuple_le hda hz))
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.2), mul_zero]
      exact Agr.zero
  have hrhs := congrArg (fun G' : T.Fun 1 => namedValue G' 0 hzero)
    (leb_smul (S := T) k (ballRep y c hc hy hcT).1)
  replace hcmp := hcmp.trans hrhs
  erw [ballRep_integral, namedValue_smul, namedValue_smul] at hcmp
  have h1 : namedValue (mmFun T) (0 : Fin 1 → VF M) hzero = 1 := by
    rw [namedValue, mmFun_value_mem _ zero_mem_mmSet, map_one]
  rw [h1, mul_one, mul_comm] at hcmp
  exact hcmp

private theorem normalized_average_phase (F : IRep T n) (a y : Fin n → VF M)
    (s c : VF M) (hs : s ≠ 0) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ UBase T) (hy : ∀ i, (y i).val ∈ UBase T)
    (hsT : s.val ∈ UBase T) (hcT : c.val ∈ UBase T) (d : Fin 1 → VF M) (hd : ∀ i, (d i).val ∈ UBase T)
    (hF : ∀ x ∈ ballV y c, Agr T.hc (Setting.Fun.value T F.1 (Fin.append d x))
      (Setting.Fun.value T F.1 (Fin.append d a))) :
    let hda : ∀ i, ((Fin.append d a) i).val ∈ UBase T := fun i =>
      Fin.addCases (fun j => by simpa only [Fin.append_left] using hd j)
        (fun j => by simpa only [Fin.append_right] using ha j) i
    namedValue (scaledLeb (cPow T n s hs hsT * cPow T n c hc hcT)
      (mulIRep (ballRep y c hc hy hcT) F)).1 d hd =
      cPow T n s hs hsT * namedValue F.1 (Fin.append d a) hda := by
  intro hda
  change namedValue ((cPow T n s hs hsT * cPow T n c hc hcT) •
    leb (mulIRep (ballRep y c hc hy hcT) F).1) d hd = _
  rw [namedValue_smul, avg_namedValue F a y c hc ha hy hcT d hd hF, mul_assoc, ← mul_assoc (cPow T n c hc hcT),
    mul_comm (cPow T n c hc hcT), oPow'_mul_cPow, one_mul]

end Normalization

section LocalConstancy

variable {S T : Setting M} {n : ℕ}

private theorem ball_baseChange (D : Dist S n) {U : Setting M}
    (hST : UBase S ⊆ UBase T) (hTU : UBase T ⊆ UBase U)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ UBase T)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ UBase T) :
    kccBc hTU (D.ball T hST a ha (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT)) =
      D.ball U (hST.trans hTU) a (fun i => hTU (ha i)) (finiteValue c hc)
        (U.finiteValue_named_of_mem c hc (hTU hcT)) := by
  obtain ⟨E, hE, hET, haE, hcE⟩ := exists_box_pt T a ha c hc hcT
  rw [D.ball_eq_val T hST a ha c hc hcT E hE hET haE hcE,
    D.ball_eq_val U (hST.trans hTU) a _ c hc (hTU hcT) E hE (hTU hET) haE hcE,
    D.val_bc]

private theorem normalized_ball_rep (D : Dist S n) (hST : UBase S ⊆ UBase T)
    (y : Fin n → VF M) (hy : ∀ i, (y i).val ∈ UBase T)
    (c s E : VF M) (hc : c ≠ 0) (hs : s ≠ 0) (hE : E ≠ 0)
    (hcT : c.val ∈ UBase T) (hsT : s.val ∈ UBase T) (hET : E.val ∈ UBase T)
    (hsc : Valued.v s ≤ Valued.v c) (hcE : Valued.v c ≤ Valued.v E) (hyE : InBox E y)
    (F : IRep T n)
    (hF : Submodule.Quotient.mk F = ifnBc (sce_le hST hsT hET) (D.fam s E hs hE)) :
    Ideal.Quotient.mk (fnVOIdeal T)
      (scaledLeb (cPow T n s hs hsT * cPow T n c hc hcT) (mulIRep (ballRep y c hc hy hcT) F)) =
      toKCC T (cPow T n c hc hcT) *
        D.ball T hST y hy (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT) := by
  rw [scaledLeb_mk, ← mulIFn_mk, hF]
  change toKCC T (cPow T n s hs hsT * cPow T n c hc hcT) *
    integralIFn T n (mulIFn T n (indBall T y c hc hy hcT) (ifnBc (sce_le hST hsT hET) (D.fam s E hs hE))) = _
  rw [D.ball_eq_val T hST y hy c hc hcT E hE hET hyE hcE,
    ← D.coh T hST c s E hc hs hE hcT hsT hET y hy hsc hyE hcE]
  rw [← mul_assoc, ← map_mul, mul_right_comm, mul_comm (cPow T n s hs hsT), oPow'_mul_cPow, one_mul]
  rfl

private theorem normalized_ball_localConst (D : Dist S n) (T : Setting M) (hST : UBase S ⊆ UBase T)
    (center a b : Fin n → VF M) (ha : ∀ i, (a i).val ∈ UBase T) (hb : ∀ i, (b i).val ∈ UBase T)
    (r p q : VF M) (hr : r ≠ 0) (hp : p ≠ 0) (hrT : r.val ∈ UBase T) (hpT : p.val ∈ UBase T)
    (haB : a ∈ ballV center q) (hbB : b ∈ ballV center q)
    (hrq : Valued.v r ≤ Valued.v q) (hpq : Valued.v p ≤ Valued.v q)
    (hFine : ∀ (U : Setting M) (hTU : UBase T ⊆ UBase U) (d d' : Fin 1 → VF M)
      (_hd : ∀ i, (d i).val ∈ UBase U) (_hd' : ∀ i, (d' i).val ∈ UBase U),
      d 0 - d' 0 ∈ ooSet →
      ∃ (s : VF M) (hs : s ≠ 0) (hsU : s.val ∈ UBase U),
        Valued.v s ≤ Valued.v r ∧ Valued.v s ≤ Valued.v p ∧
        Valued.v r ≤ Valued.v s⁻¹ ∧ Valued.v p ≤ Valued.v s⁻¹ ∧
        InBox s⁻¹ a ∧ InBox s⁻¹ b ∧
        ∃ F : IRep U n, Submodule.Quotient.mk F =
          ifnBc (sce_le (hST.trans hTU) hsU (base_inv hsU)) (D.fam s s⁻¹ hs (inv_ne_zero hs)) ∧
          ∀ (d₀ : Fin 1 → VF M), d₀ = d ∨ d₀ = d' → ∀ x ∈ ballV center q,
            Agr U.hc (Setting.Fun.value U F.1 (Fin.append d₀ x))
              (Setting.Fun.value U F.1 (Fin.append d₀ a))) :
    toKCC T (cPow T n r hr hrT) * D.ball T hST b hb (finiteValue r hr) (T.finiteValue_named_of_mem r hr hrT) =
      toKCC T (cPow T n p hp hpT) * D.ball T hST a ha (finiteValue p hp) (T.finiteValue_named_of_mem p hp hpT) := by
  apply kcc_eq_of_phaseDiff
  intro U hTU d d' hd hd' hdd'
  obtain ⟨s, hs, hsU, hsr, hsp, hrBox, hpBox, haBox, hbBox, F, hF, hval⟩ := hFine U hTU d d' hd hd' hdd'
  have hsub (y : Fin n → VF M) (c : VF M) (hy : y ∈ ballV center q)
      (hc : Valued.v c ≤ Valued.v q) : ballV y c ⊆ ballV center q := by
    intro x hx i
    have he : x i - center i = (x i - y i) + (y i - center i) :=
      (sub_add_sub_cancel (x i) (y i) (center i)).symm
    rw [he]
    exact Valuation.map_add_lt _ ((hx i).trans_le hc) (hy i)
  let haU : ∀ i, (a i).val ∈ UBase U := fun i => hTU (ha i)
  let hbU : ∀ i, (b i).val ∈ UBase U := fun i => hTU (hb i)
  let Fr := scaledLeb (cPow U n s hs hsU * cPow U n r hr (hTU hrT))
    (mulIRep (ballRep b r hr hbU (hTU hrT)) F)
  let Fp := scaledLeb (cPow U n s hs hsU * cPow U n p hp (hTU hpT))
    (mulIRep (ballRep a p hp haU (hTU hpT)) F)
  refine ⟨Fr, Fp, ?_, ?_, ?_⟩
  · rw [map_mul, kccBc_cPow, ball_baseChange D hST hTU b hb r hr hrT]
    exact normalized_ball_rep D (hST.trans hTU) b hbU r s s⁻¹ hr hs (inv_ne_zero hs)
      (hTU hrT) hsU (base_inv hsU) hsr hrBox hbBox F hF
  · rw [map_mul, kccBc_cPow, ball_baseChange D hST hTU a ha p hp hpT]
    exact normalized_ball_rep D (hST.trans hTU) a haU p s s⁻¹ hp hs (inv_ne_zero hs)
      (hTU hpT) hsU (base_inv hsU) hsp hpBox haBox F hF
  · unfold phaseDiff Fr Fp
    rw [normalized_average_phase F a b s r hs hr haU hbU hsU (hTU hrT) d hd
        (fun x hx => hval d (Or.inl rfl) x (hsub b r hbB hrq hx)),
      normalized_average_phase F a b s r hs hr haU hbU hsU (hTU hrT) d' hd'
        (fun x hx => hval d' (Or.inr rfl) x (hsub b r hbB hrq hx)),
      normalized_average_phase F a a s p hs hp haU haU hsU (hTU hpT) d hd
        (fun x hx => hval d (Or.inl rfl) x (hsub a p haB hpq hx)),
      normalized_average_phase F a a s p hs hp haU haU hsU (hTU hpT) d' hd'
        (fun x hx => hval d' (Or.inr rfl) x (hsub a p haB hpq hx))]

end LocalConstancy

end Coherence

private theorem uniform_fine_rep {n N : ℕ} {S U : Setting M} {D : Dist S n}
    (R : RepFam S (Radii M) n) (P : Fin N → Poly (2 + (1 + n)))
    (hCtrl : ∀ p p' : fibreParams (Radii M) (1 + n),
      (∀ i, rv (MvPolynomial.eval p.val (P i)) = rv (MvPolynomial.eval p'.val (P i))) →
      ∀ (W : Setting M) (hW : UBase (joint S p.val p'.val) ⊆ UBase W),
        R.pointValue p W ((ext0_left_le (S := S) p.val p'.val).trans hW) =
        R.pointValue p' W ((ext0_right_le (S := S) p.val p'.val).trans hW))
    (hSU : UBase S ⊆ UBase U) {s : VF M} (hs : s ≠ 0) (hsU : s.val ∈ UBase U)
    (hR : R.Presents ⟨pt2 s s⁻¹, hs, inv_ne_zero hs⟩ (sce S s s⁻¹) Set.Subset.rfl
      (D.fam s s⁻¹ hs (inv_ne_zero hs)))
    (A : Set (Pt n)) (a : Pt n) (ha : ∀ i, (a i).val ∈ UBase U)
    {ι : Type} (d : ι → Pt 1) (hd : ∀ j i, (d j i).val ∈ UBase U)
    (z : ι → VF M) (hz : ∀ j, (z j).val ∈ UBase U) (hsmall : ∀ j, d j 0 - z j ∈ mmSet)
    (hsame : ∀ j x, x ∈ A → ∀ i,
      rv (MvPolynomial.eval (Fin.append (pt2 s s⁻¹) (Fin.append (fun _ : Fin 1 => z j) x)) (P i)) =
      rv (MvPolynomial.eval (Fin.append (pt2 s s⁻¹) (Fin.append (fun _ : Fin 1 => z j) a)) (P i))) :
    ∃ F : IRep U n, Submodule.Quotient.mk F =
      ifnBc (sce_le hSU hsU (base_inv hsU)) (D.fam s s⁻¹ hs (inv_ne_zero hs)) ∧
      ∀ j x, x ∈ A → Agr U.hc
        (Setting.Fun.value U F.1 (Fin.append (d j) x))
        (Setting.Fun.value U F.1 (Fin.append (d j) a)) := by
  let p : Radii M := ⟨pt2 s s⁻¹, hs, inv_ne_zero hs⟩
  let hU := sce_le hSU hsU (base_inv hsU)
  obtain ⟨hInv, hF⟩ := hR
  let F₀ : IRep (sce S s s⁻¹) n := ⟨Quotient.mk _ (R.repAt p _ Set.Subset.rfl), hInv⟩
  refine ⟨irepBc hU F₀, ?_, fun j x hx => ?_⟩
  · change Submodule.Quotient.mk (irepBc hU F₀) = ifnBc hU _
    rw [← ifnBc_mk hU F₀]
    exact congrArg (ifnBc hU) hF
  refine rep_phase_agreement (irepBc hU F₀) ha (hd j) (hz j) (hsmall j) (fun hl hr => ?_)
  let W := ext0 U x
  have hUW : UBase U ⊆ UBase W := base_subset_ext0 U x
  let dz : Pt 1 := fun _ => z j
  let y := Fin.append dz x
  let y' := Fin.append dz a
  have hy : ∀ i, (y i).val ∈ UBase W :=
    append_mem_base (fun _ => hUW (hz j)) (coord_mem_ext0 (S := U) x)
  have hy' : ∀ i, (y' i).val ∈ UBase W :=
    append_mem_base (fun _ => hUW (hz j)) (fun i => hUW (ha i))
  have hp : ∀ i, (p.val i).val ∈ UBase W := by
    intro i
    fin_cases i
    · exact hUW hsU
    · exact hUW (base_inv hsU)
  have hSy : UBase (ext0 S (Fin.append p.val y)) ⊆ UBase W :=
    reduce_extendVF_le S W _ (hSU.trans hUW) (append_mem_base hp hy)
  have hSy' : UBase (ext0 S (Fin.append p.val y')) ⊆ UBase W :=
    reduce_extendVF_le S W _ (hSU.trans hUW) (append_mem_base hp hy')
  have hJ : UBase (joint S (fibreParam p y).val (fibreParam p y').val) ⊆ UBase W :=
    reduce_extendVF_le S W _ (hSU.trans hUW)
      (append_mem_base (append_mem_base hp hy) (append_mem_base hp hy'))
  exact (rep_value_over R p hU hUW y hy hSy).trans
    ((hCtrl (fibreParam p y) (fibreParam p y') (hsame j x hx) W hJ).trans
      (rep_value_over R p hU hUW y' hy' hSy').symm)

/-- Compare normalized values at any two points and finer radii in the same ball.
The center and its radius code may lie outside the comparison setting. -/
theorem theoremU_localConst_pairwise {S : Setting M} {n : ℕ} (D : Dist S n)
    (hUniform : D.Uniform) (hU1 : LemmaU1KR M) (h810 : SpecHK.Lemma810 M) :
    ∃ P : Poly n, P ≠ 0 ∧ OverBase S P ∧
      let V : Set (Pt n) := {a | MvPolynomial.eval a P ≠ 0}
      ∃ e : V → {q : VF M // q ≠ 0},
        (UBase S).Definable LRV (Set.range fun z : V => Fin.snoc (vfValues z.val) (e z).val.val) ∧
        ∀ z : V,
          let B := vfBall z.val (finiteValue (e z).val (e z).property)
          B ⊆ V ∧
          ∀ (T : Setting M) (hST : UBase S ⊆ UBase T)
            (a b : Pt n) (ha : ∀ i, (a i).val ∈ UBase T) (hb : ∀ i, (b i).val ∈ UBase T),
            a ∈ B → b ∈ B →
            ∀ (r p : VF M) (hr : r ≠ 0) (hp : p ≠ 0)
              (hrT : r.val ∈ UBase T) (hpT : p.val ∈ UBase T),
              Valued.v r ≤ Valued.v (e z).val → Valued.v p ≤ Valued.v (e z).val →
              toKCC T (cPow T n r hr hrT) *
                D.ball T hST b hb (finiteValue r hr) (T.finiteValue_named_of_mem r hr hrT) =
              toKCC T (cPow T n p hp hpT) *
                D.ball T hST a ha (finiteValue p hp) (T.finiteValue_named_of_mem p hp hpT) := by
  classical
  obtain ⟨R, hR⟩ := hUniform
  obtain ⟨N, A, hA, hCtrl⟩ := R.pointValue_rvControlled hU1 (radii_definable S)
  choose l I Q hQ hQS hEval using fun i => clearInverseCoeffs S (A i) (hA i)
  obtain ⟨pi, hpi, hpiS, hpos⟩ := S.exists_point_pos
  obtain ⟨P, hP, hPS, e, he, hLoc⟩ := specialize_coefficients h810 S I Q hQ hQS pi hpiS hpi hpos
  refine ⟨P, hP, hPS, e, he, fun center => ?_⟩
  let q := (e center).val
  have hq := (e center).property
  have hB := ballV_eq center.val hq
  obtain ⟨hBV, hLoc⟩ := hLoc center
  refine ⟨hB ▸ hBV, ?_⟩
  intro T hST a b ha hb haB hbB r p hr hp hrT hpT hrq hpq
  have haB' : a ∈ ballV center.val q := hB.symm ▸ haB
  have hbB' : b ∈ ballV center.val q := hB.symm ▸ hbB
  apply normalized_ball_localConst D T hST center.val a b ha hb r p q hr hp hrT hpT haB' hbB' hrq hpq
  intro U hTU d d' hd hd' _
  have hSU := hST.trans hTU
  let d₀ : Fin 2 → Pt 1 := Fin.cases d (fun _ => d')
  have hd₀ (j : Fin 2) (i : Fin 1) : (d₀ j i).val ∈ UBase U :=
    Fin.cases (hd i) (fun _ => hd' i) j
  choose shift hshift using fun j : Fin 2 => hLoc (d₀ j 0)
  let z (j : Fin 2) : VF M := d₀ j 0 + (shift j : VF M) * pi
  have hz (j : Fin 2) : (z j).val ∈ UBase U := phase_shift_mem hSU hpiS (hd₀ j 0) (shift j)
  let f (ji : Fin 2 × Fin N) (k : ℕ) (u : Pt n) :=
    MvPolynomial.eval (Fin.snoc u (z ji.1)) (Q ji.2 k)
  have hf (ji : Fin 2 × Fin N) (k : ℕ) (_ : k ∈ I ji.2) : (f ji k a).val ∈ UBase U :=
    overBase_eval hSU (hQS ji.2 k) _ (Fin.lastCases (by simpa only [Fin.snoc_last] using hz ji.1)
      (fun i => by simpa only [Fin.snoc_castSucc] using hTU (ha i)))
  have hne (ji : Fin 2 × Fin N) (k : ℕ) (hk : k ∈ I ji.2) : f ji k a ≠ 0 := by
    have h := hshift ji.1 a haB' ji.2 k hk
    intro hz₀
    apply h.2
    have heq := h.1.symm.trans (congrArg SpecialTransformations.Section5.rv hz₀)
    exact (SpecialTransformations.Section5.rv_eq_zero_iff _).mp heq
  have hRV (x : Pt n) (hx : x ∈ ballV center.val q) (ji : Fin 2 × Fin N)
      (k : ℕ) (hk : k ∈ I ji.2) : rv (f ji k x) = rv (f ji k a) :=
    (hshift ji.1 x hx ji.2 k hk).1.trans (hshift ji.1 a haB' ji.2 k hk).1.symm
  obtain ⟨E₁, hE₁, hE₁U, haE, hpE⟩ := exists_box_pt U a (fun i => hTU (ha i)) p hp (hTU hpT)
  obtain ⟨E₂, hE₂, hE₂U, hbE, hrE⟩ := exists_box_pt U b (fun i => hTU (hb i)) r hr (hTU hrT)
  let E := maxPt E₁ E₂
  have hE := maxPt_ne_zero hE₁ hE₂
  have hEU := maxPt_mem hE₁U hE₂U
  let c := minPt (minPt r p) E⁻¹
  have hc := minPt_ne_zero (minPt_ne_zero hr hp) (inv_ne_zero hE)
  have hcU := minPt_mem (minPt_mem (hTU hrT) (hTU hpT)) (U.base_inv_mem E hEU)
  obtain ⟨s, hs, hsU, hsc, hsum⟩ := small_eval U (ballV center.val q) a
    (fun ji : Fin 2 × Fin N => I ji.2) f hf hne hRV c hc hcU
  have hsE : Valued.v E ≤ Valued.v s⁻¹ := by
    have h := hsc.trans (minPt_le_right (minPt r p) E⁻¹)
    have v_inv (x : VF M) : Valued.v x⁻¹ = (Valued.v x)⁻¹ := map_inv₀ Valued.v x
    rw [v_inv] at h ⊢
    exact (le_inv_comm₀ (v_pos hs) (v_pos hE)).mp h
  have hsr := hsc.trans ((minPt_le_left (minPt r p) E⁻¹).trans (minPt_le_left r p))
  have hsp := hsc.trans ((minPt_le_left (minPt r p) E⁻¹).trans (minPt_le_right r p))
  have hE₁s := (le_maxPt_left E₁ E₂).trans hsE
  have hE₂s := (le_maxPt_right E₁ E₂).trans hsE
  refine ⟨s, hs, hsU, hsr, hsp, hrE.trans hE₂s, hpE.trans hE₁s,
    (fun i => (haE i).trans hE₁s), (fun i => (hbE i).trans hE₂s), ?_⟩
  have hSame (j : Fin 2) (x : Pt n) (hx : x ∈ ballV center.val q) (i : Fin N) :
      rv (MvPolynomial.eval (Fin.append (pt2 s s⁻¹) (Fin.append (fun _ : Fin 1 => z j) x)) (A i)) =
      rv (MvPolynomial.eval (Fin.append (pt2 s s⁻¹) (Fin.append (fun _ : Fin 1 => z j) a)) (A i)) := by
    have h := hsum x hx (j, i)
    change rv (∑ k ∈ I i, MvPolynomial.eval (Fin.snoc x (z j)) (Q i k) * s ^ k) =
      rv (∑ k ∈ I i, MvPolynomial.eval (Fin.snoc a (z j)) (Q i k) * s ^ k) at h
    rw [hEval i s hs x (z j), hEval i s hs a (z j)] at h
    exact rv_cancel_mul (pow_ne_zero _ hs) h
  obtain ⟨F, hF, hAgr⟩ := uniform_fine_rep R A hCtrl hSU hs hsU (hR s s⁻¹ hs (inv_ne_zero hs))
    (ballV center.val q) a (fun i => hTU (ha i)) d₀ hd₀ z hz
    (fun j => phase_shift_small hpos (shift j)) hSame
  refine ⟨F, hF, fun d₁ hd₁ x hx => ?_⟩
  rcases hd₁ with rfl | rfl
  · exact hAgr 0 x hx
  · exact hAgr 1 x hx

private theorem radius_mem_of_graph {n : ℕ} {S T : Setting M} (hST : UBase S ⊆ UBase T)
    {V : Set (Pt n)} {e : V → {r : VF M // r ≠ 0}}
    (he : (UBase S).Definable LRV (Set.range fun a : V =>
      Fin.snoc (vfValues a.val) (e a).val.val)) (a : V)
    (ha : ∀ i, (a.val i).val ∈ UBase T) :
    (e a).val.val ∈ UBase T := by
  let fill (d : Fin 1 → M) : Fin (n + 1) → M := Fin.snoc (vfValues a.val) (d 0)
  have hf : (UBase T).DefinableMap LRV fill := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [fill, Fin.snoc_last] using
        (Set.DefinableFun.proj LRV : (UBase T).DefinableFun LRV (fun d : Fin 1 → M => d 0))
    · simpa only [fill, Fin.snoc_castSucc, vfValues] using
        (LRV.definableFun_const (Fin 1) (ha j))
  have hY := (he.mono hST).preimage_map hf
  apply T.hdcl
  refine (definableClosureAt_iff_raw T.hc _ .vf _).mpr ⟨?_, (e a).val.property⟩
  change (UBase T).Definable LRV {d : Fin 1 → M | d 0 = (e a).val.val}
  convert hY using 1
  ext d
  constructor
  · intro hd
    change d 0 = (e a).val.val at hd
    exact ⟨a, by simp [fill, hd]⟩
  · rintro ⟨b, hb⟩
    have hba : b = a := by
      apply Subtype.ext
      funext i
      apply Subtype.ext
      simpa only [fill, Fin.snoc_castSucc, vfValues] using congrFun hb i.castSucc
    subst b
    have eq : (e a).val.val = d 0 := by
      simpa only [fill, Fin.snoc_last] using congrFun hb (Fin.last n)
    exact eq.symm

/-- Theorem U, core: CONDITIONAL on the named hypotheses Lemma U1 and specializing-HK Lemma 8.10 -/
theorem theoremU_localConst {S : Setting M} {n : ℕ} (D : Dist S n)
    (hUniform : D.Uniform) (hU1 : LemmaU1KR M) (h810 : SpecHK.Lemma810 M) :
    ∃ P : Poly n, P ≠ 0 ∧ OverBase S P ∧
      let V : Set (Pt n) := {a | MvPolynomial.eval a P ≠ 0}
      ∃ e : V → {q : VF M // q ≠ 0},
        (UBase S).Definable LRV (Set.range fun a : V => Fin.snoc (vfValues a.val) (e a).val.val) ∧
        ∀ a : V,
          let q := (e a).val
          let hq := (e a).property
          let B := vfBall a.val (finiteValue q hq)
          B ⊆ V ∧
          ∀ (T : Setting M) (hST : UBase S ⊆ UBase T) (b : Pt n)
            (ha : ∀ i, (a.val i).val ∈ UBase T) (hb : ∀ i, (b i).val ∈ UBase T),
            b ∈ B → ∀ (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ UBase T),
              finiteValue q hq ≤ finiteValue r hr →
              ∃ hqT : q.val ∈ UBase T,
                toKCC T (cPow T n r hr hrT) *
                  D.ball T hST b hb (finiteValue r hr) (T.finiteValue_named_of_mem r hr hrT) =
                toKCC T (cPow T n q hq hqT) *
                  D.ball T hST a.val ha (finiteValue q hq) (T.finiteValue_named_of_mem q hq hqT) := by
  obtain ⟨P, hP, hPS, e, he, h⟩ := theoremU_localConst_pairwise D hUniform hU1 h810
  refine ⟨P, hP, hPS, e, he, fun a => ⟨(h a).1, ?_⟩⟩
  intro T hST b ha hb hbB r hr hrT hrq
  have hqT := radius_mem_of_graph hST he a ha
  refine ⟨hqT, (h a).2 T hST a.val b ha hb (mem_vfBall_self _ _) hbB
    r (e a).val hr (e a).property hrT hqT ((finiteValue_le_iff _ _ _ _).mp hrq) le_rfl⟩

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.theoremU_localConst
#print axioms FourierSection5.Bdd.theoremU_localConst_pairwise
