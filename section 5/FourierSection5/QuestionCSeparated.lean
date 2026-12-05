import FourierSection5.QuestionCOneVarFourier
import FourierSection5.QuestionCStab
import FourierSection2.BoundedAffine

/-!
# Question C for separated polynomials

The tensors append the last coordinate at each step. In dimension zero the empty
tensor is the regular distribution of the unit function on `VF⁰`.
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
open scoped BigOperators

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {n : ℕ} {S : Setting M}

local notation "Pt" n => (Fin n → VF M)
local notation "Poly" n => MvPolynomial (Fin n) (VF M)
private abbrev Base (T : Setting M) : Set M := T.C.base

/-- The scalar times the product of the unary polynomials in their respective coordinates. -/
def separatedPoly (c : VF M) (G : Fin n → Poly 1) : Poly n :=
  MvPolynomial.C c * ∏ i, MvPolynomial.rename (fun _ : Fin 1 => i) (G i)

private theorem eval_separatedPoly (c : VF M) (G : Fin n → Poly 1) (x : Pt n) :
    MvPolynomial.eval x (separatedPoly c G) =
      c * ∏ i, MvPolynomial.eval (fun _ : Fin 1 => x i) (G i) := by
  simp only [separatedPoly, MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_C,
    MvPolynomial.eval_rename, Function.comp_def]
  rfl

/-- The separated product has coefficients over the common base. -/
theorem separatedPoly_coeff_mem (c : VF M) (hcS : c.val ∈ Base S) (G : Fin n → Poly 1)
    (hG : ∀ i d, ((G i).coeff d).val ∈ Base S) (d : Fin n →₀ ℕ) :
    ((separatedPoly c G).coeff d).val ∈ Base S := by
  let Q (i : Fin n) : MvPolynomial (Fin 1) S.fieldBase.field :=
    ∑ m ∈ (G i).support,
      MvPolynomial.monomial m ⟨(G i).coeff m, (S.mem_fieldBase _).mpr (hG i m)⟩
  have hQ (i : Fin n) : MvPolynomial.map S.fieldBase.field.subtype (Q i) = G i := by
    simp only [Q, map_sum, MvPolynomial.map_monomial]
    exact (G i).as_sum.symm
  let P : MvPolynomial (Fin n) S.fieldBase.field :=
    MvPolynomial.C ⟨c, (S.mem_fieldBase _).mpr hcS⟩ *
      ∏ i, MvPolynomial.rename (fun _ : Fin 1 => i) (Q i)
  have hP : MvPolynomial.map S.fieldBase.field.subtype P = separatedPoly c G := by
    simp [P, separatedPoly, MvPolynomial.map_rename, hQ]
  rw [← hP, MvPolynomial.coeff_map]
  exact (S.mem_fieldBase _).mp (P.coeff d).property

omit [M ⊨ Axioms.ACVF] in
private theorem unary_from_coord (x : Pt 1) : (fun _ : Fin 1 => x 0) = x :=
  funext fun i => congrArg x (Subsingleton.elim 0 i)

private theorem separated_one_ne_zero : (1 : VF M) ≠ 0 := by
  intro h
  have hv := congrArg (fun a : VF M => Valued.v a) h
  rw [map_one, map_zero] at hv
  exact one_ne_zero hv

private theorem separated_mul_ne_zero {a b : VF M} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  apply Valued.v.ne_zero_iff.mp
  rw [map_mul]
  exact mul_ne_zero (Valued.v.ne_zero_iff.mpr ha) (Valued.v.ne_zero_iff.mpr hb)

private theorem separated_prod_ne_zero {ι : Type*} (s : Finset ι) (a : ι → VF M)
    (ha : ∀ i, a i ≠ 0) : (∏ i ∈ s, a i) ≠ 0 := by
  apply Valued.v.ne_zero_iff.mp
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Valued.v.ne_zero_iff.mpr (ha i)

private theorem separatedPoly_ne_zero (c : VF M) (hc : c ≠ 0) (G : Fin n → Poly 1)
    (hG0 : ∀ i, G i ≠ 0) : separatedPoly c G ≠ 0 := by
  have h (i : Fin n) : ∃ a : VF M, MvPolynomial.eval (fun _ : Fin 1 => a) (G i) ≠ 0 := by
    obtain ⟨x, -, hx⟩ := poly_exists_nonroot_in_ball (G i) (hG0 i) 0 1
    exact ⟨x 0, by simpa only [unary_from_coord] using hx⟩
  choose x hx using h
  intro hz
  have hval : MvPolynomial.eval x (separatedPoly c G) ≠ 0 := by
    rw [eval_separatedPoly]
    exact separated_mul_ne_zero hc (separated_prod_ne_zero Finset.univ _ hx)
  exact hval (by rw [hz, map_zero])

private theorem valAt_absPolyValue {T V : Setting M} (hTV : Base T ⊆ Base V)
    (G : Poly n) (hG : ∀ d, (G.coeff d).val ∈ Base T) {U : Set (Pt n)}
    {f : IFn T n} (hf : ∀ x, valueKCC f x = absPolyValue T G hG U x)
    (x : Pt n) (hx : ∀ i, (x i).val ∈ Base V) (hxU : x ∈ U)
    (hxG : MvPolynomial.eval x G ≠ 0) :
    valAt (ifnBc hTV f) x hx = toKCC V (V.jac (MvPolynomial.eval x G) hxG
      (polyEval_mem_base V G (fun d => hTV (hG d)) x hx)) := by
  rw [valAt, valueKCC_ifnBc, kccBc_comp, hf, absPolyValue, ite_eq_left hxU, dite_eq_left hxG,
    kccBc_toKCC, jac_bc]

private theorem jac_finset_prod (T : Setting M) {ι : Type*} (s : Finset ι) (a : ι → VF M)
    (ha : ∀ i, a i ≠ 0) (haT : ∀ i, (a i).val ∈ Base T)
    (hprod : (∏ i ∈ s, a i) ≠ 0) (hprodT : (∏ i ∈ s, a i).val ∈ Base T) :
    toKCC T (T.jac (∏ i ∈ s, a i) hprod hprodT) =
      ∏ i ∈ s, toKCC T (T.jac (a i) (ha i) (haT i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    calc
      _ = toKCC T (T.jac 1 separated_one_ne_zero T.one_mem_base) :=
        congrArg (toKCC T) (Setting.jac_congr (Finset.prod_empty (f := a)))
      _ = 1 := (congrArg (toKCC T) (FourierSection4.Bdd.jac_one T)).trans (map_one _)
      _ = _ := Finset.prod_empty.symm
  | @insert i s hi ih =>
    have hs : (∏ j ∈ s, a j) ≠ 0 := separated_prod_ne_zero s a ha
    have hsT : (∏ j ∈ s, a j).val ∈ Base T :=
      (T.mem_fieldBase _).mp (prod_mem fun j _ => (T.mem_fieldBase _).mpr (haT j))
    calc
      _ = toKCC T (T.jac (a i * ∏ j ∈ s, a j)
          (separated_mul_ne_zero (ha i) hs) (T.mul_mem_base (haT i) hsT)) :=
        congrArg (toKCC T) (Setting.jac_congr (Finset.prod_insert hi))
      _ = toKCC T (T.jac (a i) (ha i) (haT i) * T.jac (∏ j ∈ s, a j) hs hsT) :=
        congrArg (toKCC T) (T.jac_mul (a i) (∏ j ∈ s, a j) (ha i) (haT i) hs hsT)
      _ = _ := by rw [map_mul, ih hs hsT, Finset.prod_insert hi]

private theorem jac_separatedPoly (T : Setting M) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ Base T) (G : Fin n → Poly 1) (x : Pt n)
    (hx0 : MvPolynomial.eval x (separatedPoly c G) ≠ 0)
    (hxT : (MvPolynomial.eval x (separatedPoly c G)).val ∈ Base T)
    (ha : ∀ i, MvPolynomial.eval (fun _ : Fin 1 => x i) (G i) ≠ 0)
    (haT : ∀ i, (MvPolynomial.eval (fun _ : Fin 1 => x i) (G i)).val ∈ Base T) :
    toKCC T (T.jac _ hx0 hxT) = toKCC T (T.jac c hc hcT) *
      ∏ i, toKCC T (T.jac (MvPolynomial.eval (fun _ : Fin 1 => x i) (G i)) (ha i) (haT i)) := by
  let a (i : Fin n) := MvPolynomial.eval (fun _ : Fin 1 => x i) (G i)
  have hp : (∏ i, a i) ≠ 0 := separated_prod_ne_zero Finset.univ a ha
  have hpT : (∏ i, a i).val ∈ Base T :=
    (T.mem_fieldBase _).mp (prod_mem fun i _ => (T.mem_fieldBase _).mpr (haT i))
  calc
    _ = toKCC T (T.jac (c * ∏ i, a i) (separated_mul_ne_zero hc hp) (T.mul_mem_base hcT hpT)) :=
      congrArg (toKCC T) (Setting.jac_congr (eval_separatedPoly c G x))
    _ = toKCC T (T.jac c hc hcT * T.jac (∏ i, a i) hp hpT) :=
      congrArg (toKCC T) (T.jac_mul c (∏ i, a i) hc hcT hp hpT)
    _ = _ := by rw [map_mul, jac_finset_prod T Finset.univ a ha haT hp hpT]

/-- Multiply a distribution by a coefficient over its base. -/
def Dist.kccSmul (D : Dist S n) (q : KCC S) : Dist S n where
  fam c e hc he := kccBc (base_subset_ext0 S (pt2 c e)) q • D.fam c e hc he
  vanish c e hc he x hx := by
    rw [valueKCC_kccSmul, D.vanish c e hc he x hx, mul_zero]
  compat T hST c c' e e' hc hc' he he' hcT hc'T heT he'T hv x hx hxe hxe' := by
    simp only [ifnBc_kccSmul, valAt_kccSmul, kccBc_comp]
    rw [D.compat T hST c c' e e' hc hc' he he' hcT hc'T heT he'T hv x hx hxe hxe']
  inv T hST c e hc he hcT heT x x' hx hx' hxe hx'e hxx' := by
    simp only [ifnBc_kccSmul, valAt_kccSmul, kccBc_comp]
    rw [D.inv T hST c e hc he hcT heT x x' hx hx' hxe hx'e hxx']
  coh T hST c c' e hc hc' he hcT hc'T heT a ha hcc' hae hce := by
    simp only [ifnBc_kccSmul, valAt_kccSmul, kccBc_comp]
    rw [mulIFn_comm, mulIFn_kccSmul_left, integralIFn_smul, mulIFn_comm,
      ← D.coh T hST c c' e hc hc' he hcT hc'T heT a ha hcc' hae hce]
    ring
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    obtain ⟨F, hF⟩ := D.unif e c₁ c₂ he hc₂ heS hc₁S hc₂S
    refine ⟨q • F, fun T hST c hc hcT x hx h₂ h₁ hxe => ?_⟩
    simp only [ifnBc_kccSmul, valAt_kccSmul, kccBc_comp]
    rw [hF T hST c hc hcT x hx h₂ h₁ hxe]

theorem Dist.val_kccSmul (D : Dist S n) (q : KCC S) (T : Setting M)
    (hST : Base S ⊆ Base T) (a : Pt n) (ha : ∀ i, (a i).val ∈ Base T)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ Base T)
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ Base T) :
    (D.kccSmul q).val T hST a ha c hc hcT e he heT =
      kccBc hST q * D.val T hST a ha c hc hcT e he heT := by
  unfold Dist.val
  change valAt (ifnBc _ (kccBc _ q • D.fam c e hc he)) a ha = _
  rw [ifnBc_kccSmul, valAt_kccSmul, kccBc_comp]

theorem Dist.kccSmul_funct (D : Dist S n) (q : KCC S) (T : Setting M)
    (hST : Base S ⊆ Base T) (f : IFn T n) :
    (D.kccSmul q).funct T hST f = kccBc hST q * D.funct T hST f := by
  obtain ⟨d⟩ := exists_sdata f
  have hs := Dist.suppIn_box d.supp
  rw [(D.kccSmul q).funct_eq T hST f d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁ hs d.const,
    D.funct_eq T hST f d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁ hs d.const]
  unfold Dist.phi
  change _ * integralIFn T n (mulIFn T n f
    (ifnBc (sce_le hST d.hr d.he₁) (kccBc _ q • D.fam d.r d.e₁ d.hr0 d.he₁0))) = _
  rw [ifnBc_kccSmul, kccBc_comp, mulIFn_comm, mulIFn_kccSmul_left, integralIFn_smul,
    mulIFn_comm]
  ring

theorem fourierDist_kccSmul (D : Dist S n) (q : KCC S) :
    fourierDist (D.kccSmul q) = (fourierDist D).kccSmul q := by
  apply Dist.ext_funct
  intro T hST f
  simp only [funct_fourierDist, Dist.kccSmul_funct]

/-- Rescaling a distribution preserves its stabilization data. -/
def Dist.Stab.kccSmul {D : Dist S n} (K : D.Stab) (q : KCC S) : (D.kccSmul q).Stab where
  V := K.V
  p := K.p
  V_def := K.V_def
  V_open := K.V_open
  p_def := K.p_def
  p_part := K.p_part
  ball_sub := K.ball_sub
  const := fun T hST a b ha hb haV hab c hc hcT e he heT hae hbe hce => by
    rw [Dist.val_kccSmul, Dist.val_kccSmul,
      K.const T hST a b ha hb haV hab c hc hcT e he heT hae hbe hce]

private def zeroDimUnit (T : Setting M) : IFn T 0 :=
  indBall T (0 : Pt 0) 1 separated_one_ne_zero (fun i => i.elim0) T.one_mem_base

private theorem valueKCC_zeroDimUnit (T : Setting M) (x : Pt 0) :
    valueKCC (zeroDimUnit T) x = 1 :=
  valueKCC_indBall_mem _ _ _ _ _ _ fun i => i.elim0

/-- The iterated tensor product in coordinate order, with the regular unit in dimension zero. -/
def iteratedTensorDist : {n : ℕ} → (Fin n → Dist S 1) → Dist S n
  | 0, _ => regDist (zeroDimUnit S)
  | n + 1, D => tensorDist (iteratedTensorDist (fun i => D i.castSucc)) (D (Fin.last n))

theorem val_iteratedTensorDist (D : Fin n → Dist S 1) (T : Setting M)
    (hST : Base S ⊆ Base T) (a : Pt n) (ha : ∀ i, (a i).val ∈ Base T)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ Base T)
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ Base T) (hae : InBox e a) :
    (iteratedTensorDist D).val T hST a ha c hc hcT e he heT =
      ∏ i, (D i).val T hST (fun _ => a i) (fun _ => ha i) c hc hcT e he heT := by
  induction n with
  | zero =>
    rw [iteratedTensorDist, Finset.univ_eq_empty, Finset.prod_empty,
      val_regDist _ T hST a ha c hc hcT e he heT hae]
    have hunit : mulIFn T 0 (ifnBc hST (zeroDimUnit S)) (indBall T a c hc ha hcT) =
        indBall T a c hc ha hcT := by
      apply ifn_ext
      intro x
      rw [valueKCC_mulIFn, valueKCC_ifnBc, valueKCC_zeroDimUnit, map_one, one_mul]
    rw [hunit, integral_indBall']
    simp [oPow']
  | succ n ih =>
    obtain ⟨b, b', hsplit⟩ : ∃ (b : Pt n) (b' : Pt 1), Fin.append b b' = a :=
      ⟨_, _, append_split a⟩
    obtain ⟨b, z, rfl⟩ : ∃ (b : Pt n) (z : VF M), Fin.append b (fun _ : Fin 1 => z) = a :=
      ⟨b, b' 0, by rw [unary_from_coord, hsplit]⟩
    obtain ⟨hbe, hze⟩ := (inBox_append_iff e b (fun _ : Fin 1 => z)).mp hae
    rw [iteratedTensorDist, val_tensorDist _ _ T hST _ _ (append_mem_left ha) (append_mem_right ha)
      c hc hcT e he heT hbe hze, ih _ _ (append_mem_left ha) hbe, Fin.prod_univ_castSucc]
    simp only [show (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) from rfl,
      show ∀ i : Fin n, (i.castSucc : Fin (n + 1)) = Fin.castAdd 1 i from fun _ => rfl,
      Fin.append_left, Fin.append_right]

private theorem fourierIFn_zeroDimUnit (T : Setting M) :
    fourierIFn T 0 (zeroDimUnit T) = zeroDimUnit T := by
  apply ifn_ext
  intro x
  rw [valueKCC_fourierIFn, valueKCC_zeroDimUnit, zeroDimUnit, ifnBc_indBall,
    fourierAt_indBall_in _ _ _ _ _ _ _ (fun i => i.elim0)]
  have h : (0 : VF M) + ∑ i : Fin 0, (0 : Pt 0) i * x i = 0 := by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact add_zero (0 : VF M)
  have hexp : kccExp (ext0 T x) _ (h.symm ▸ (ext0 T x).zero_mem_base) = 1 :=
    (kccExp_congr _ h).trans kccExp_zero
  exact (congrArg₂ (· * ·) (by simp [oPow']) hexp).trans (one_mul _)

theorem fourierDist_iteratedTensorDist (D : Fin n → Dist S 1) :
    fourierDist (iteratedTensorDist D) = iteratedTensorDist (fun i => fourierDist (D i)) := by
  induction n with
  | zero => rw [iteratedTensorDist, iteratedTensorDist, fourierDist_regDist, fourierIFn_zeroDimUnit]
  | succ n ih => rw [iteratedTensorDist, iteratedTensorDist, fourierDist_tensorDist, ih]

theorem iteratedTensorDist_fourier_stab (D : Fin n → Dist S 1)
    (hD : ∀ i, ∃ K : (fourierDist (D i)).Stab, K.V = {x | x 0 ≠ 0}) :
    ∃ K : (fourierDist (iteratedTensorDist D)).Stab, K.V = {x | ∀ i, x i ≠ 0} := by
  induction n with
  | zero =>
    rw [iteratedTensorDist, fourierDist_regDist]
    refine ⟨regDist_stab _, ?_⟩
    ext x
    change x ∈ Set.univ ↔ ∀ i : Fin 0, x i ≠ 0
    exact ⟨fun _ i => i.elim0, fun _ => Set.mem_univ x⟩
  | succ n ih =>
    rw [iteratedTensorDist, fourierDist_tensorDist]
    obtain ⟨K₁, hK₁⟩ := ih (fun i => D i.castSucc) (fun i => hD i.castSucc)
    obtain ⟨K₂, hK₂⟩ := hD (Fin.last n)
    refine ⟨tensorDist_stab K₁ K₂, ?_⟩
    ext x
    change (x ∘ Fin.castAdd 1) ∈ K₁.V ∧ (x ∘ Fin.natAdd n) ∈ K₂.V ↔ ∀ i, x i ≠ 0
    rw [hK₁, hK₂, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Fin.forall_iff_castSucc]
    exact and_comm

private theorem mem_of_indicator_const {T : Setting M} {U : Set (Pt n)} {I : IFn T n}
    (hI : ∀ x, valueKCC I x = if x ∈ U then 1 else 0) {r : VF M} (hconst : ConstAt r I)
    {x y : Pt n} (hx : x ∈ U) (hxy : y ∈ ballV x r) : y ∈ U := by
  by_contra hy
  let V := ext0 T (Fin.append y x)
  have hTV : Base T ⊆ Base V := base_subset_ext0 T (Fin.append y x)
  have hV := coord_mem_ext0 (S := T) (Fin.append y x)
  have hxV : ∀ i, (x i).val ∈ Base V := append_mem_right hV
  have hyV : ∀ i, (y i).val ∈ Base V := append_mem_left hV
  have h := hconst V hTV y x hyV hxV hxy
  rw [valAt_ifnBc_of_zero hTV (by rw [hI, ite_eq_right hy]) hyV,
    valAt_ifnBc_of_one hTV (by rw [hI, ite_eq_left hx]) hxV] at h
  let := kcc_nontrivial V
  exact zero_ne_one h

private theorem funct_eq_integral_of_ball {T : Setting M} (hST : Base S ⊆ Base T)
    (D : Dist S n) {U : Set (Pt n)} (I f : IFn T n)
    (hI : ∀ x, valueKCC I x = if x ∈ U then 1 else 0)
    (hf : ∀ x ∉ U, valueKCC f x = 0)
    (hball : ∀ (V : Setting M) (hTV : Base T ⊆ Base V) (a : Pt n)
      (ha : ∀ i, (a i).val ∈ Base V) (r e : VF M) (hr : r ≠ 0) (he : e ≠ 0)
      (hrV : r.val ∈ Base V) (heV : e.val ∈ Base V), InBox e a → ballV a r ⊆ U →
      D.val V (hST.trans hTV) a ha r hr hrV e he heV =
        integralIFn V n (mulIFn V n (ifnBc hTV f) (indBall V a r hr ha hrV))) :
    D.funct T hST I = integralIFn T n f := by
  obtain ⟨d⟩ := exists_sdata I
  have hs := Dist.suppIn_box d.supp
  rw [D.funct_eq T hST I d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁ hs d.const,
    averaging_ball f d.r d.hr0 d.hr]
  unfold Dist.phi
  congr 2
  apply ifn_ext_valAt
  intro a
  let V := ext0 T a
  have hTV : Base T ⊆ Base V := base_subset_ext0 T a
  have ha : ∀ i, (a i).val ∈ Base V := coord_mem_ext0 a
  rw [ifnBc_mulIFn, valAt_mulIFn, ifnBc_ifnBc, ifnBc_convIFn, ifnBc_indBall, valAt_convIFn_indBall]
  by_cases haU : a ∈ U
  · have hae : InBox d.e₁ a := by
      by_contra hnot
      have h := hs a hnot
      rw [hI, ite_eq_left haU] at h
      let := kcc_nontrivial V
      exact one_ne_zero h
    rw [valAt_ifnBc_of_one hTV (by rw [hI, ite_eq_left haU]) ha, one_mul]
    exact hball V hTV a ha d.r d.e₁ d.hr0 d.he₁0 (hTV d.hr) (hTV d.he₁) hae
      (fun _ hx => mem_of_indicator_const hI d.const haU hx)
  · rw [valAt_ifnBc_of_zero hTV (by rw [hI, ite_eq_right haU]) ha, zero_mul]
    have hzero : mulIFn V n (ifnBc hTV f) (indBall V a d.r d.hr0 ha (hTV d.hr)) = 0 := by
      apply ifn_ext
      intro x
      rw [valueKCC_mulIFn, valueKCC_zero']
      by_cases hx : x ∈ ballV a d.r
      · have hxU : x ∉ U := fun h => haU (mem_of_indicator_const hI d.const h
          (fun i => by rw [Valuation.map_sub_swap]; exact hx i))
        rw [valueKCC_ifnBc, hf x hxU, map_zero, zero_mul]
      · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hx, mul_zero]
    rw [hzero, map_zero]

private def iteratedTensorIFn (T : Setting M) : (n : ℕ) → (Fin n → IFn T 1) → IFn T n
  | 0, _ => zeroDimUnit T
  | n + 1, F => tensorIFn T n 1 (iteratedTensorIFn T n (fun i => F i.castSucc)) (F (Fin.last n))

private theorem integral_iteratedTensorIFn (T : Setting M) (F : Fin n → IFn T 1) :
    integralIFn T n (iteratedTensorIFn T n F) = ∏ i, integralIFn T 1 (F i) := by
  induction n with
  | zero => simp [iteratedTensorIFn, zeroDimUnit, integral_indBall', oPow']
  | succ n ih => rw [iteratedTensorIFn, integralIFn_tensorIFn, ih, Fin.prod_univ_castSucc]

private theorem valAt_iteratedTensorIFn {T V : Setting M} (hTV : Base T ⊆ Base V)
    (F : Fin n → IFn T 1) (x : Pt n) (hx : ∀ i, (x i).val ∈ Base V) :
    valAt (ifnBc hTV (iteratedTensorIFn T n F)) x hx =
      ∏ i, valAt (ifnBc hTV (F i)) (fun _ : Fin 1 => x i) (fun _ => hx i) := by
  induction n with
  | zero =>
    rw [iteratedTensorIFn, Fin.prod_univ_zero]
    exact valAt_ifnBc_of_one hTV (valueKCC_zeroDimUnit T x) hx
  | succ n ih =>
    let x₁ : Pt n := fun i => x i.castSucc
    let x₂ : Pt 1 := fun _ => x (Fin.last n)
    have h₁ : ∀ i, (x₁ i).val ∈ Base V := fun i => hx i.castSucc
    have h₂ : ∀ i, (x₂ i).val ∈ Base V := fun _ => hx (Fin.last n)
    have hs : Fin.append x₁ x₂ = x := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right, Subsingleton.elim j 0]; rfl
    rw [iteratedTensorIFn, ifnBc_tensorIFn, Fin.prod_univ_castSucc, ← ih _ x₁ h₁]
    let H := ifnBc hTV (iteratedTensorIFn T n (fun i => F i.castSucc))
    let K := ifnBc hTV (F (Fin.last n))
    have ht (z : Pt (n + 1)) (hz : ∀ i, (z i).val ∈ Base V) (h : Fin.append x₁ x₂ = z) :
        valAt (tensorIFn V n 1 H K) z hz = valAt H x₁ h₁ * valAt K x₂ h₂ := by
      subst z
      exact valAt_tensorIFn H K x₁ x₂ h₁ h₂
    exact ht x hx hs

section SeparatedDistribution

variable (c : VF M) (hc : c ≠ 0) (hcS : c.val ∈ Base S) (G : Fin n → MvPolynomial (Fin 1) (VF M))
  (hG : ∀ i d, ((G i).coeff d).val ∈ Base S) (hG0 : ∀ i, G i ≠ 0)

/-- The tensor product of the unary polynomial distributions, scaled by the class of `v(c)`. -/
def separatedDist : Dist S n :=
  (iteratedTensorDist (S := S) fun i => oneVarDist (S := S) (G i) (hG i) (hG0 i)).kccSmul
    (toKCC S (S.jac c hc hcS))

private theorem separated_ball_no_root (a : Pt n) (r : VF M) (hr : r ≠ 0)
    (hball : ∀ x ∈ ballV a r, MvPolynomial.eval x (separatedPoly c G) ≠ 0)
    (i : Fin n) (z : VF M) (hz : z ∈ oneVarRoots (G i)) :
    (fun _ : Fin 1 => z) ∉ ballV (fun _ : Fin 1 => a i) r := by
  intro hza
  let x := Function.update a i z
  have hx : x ∈ ballV a r := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [x, Function.update_self] using hza 0
    · change Valued.v (Function.update a i z j - a j) < Valued.v r
      rw [Function.update_of_ne hji, sub_self, map_zero]
      exact v_pos hr
  have hz' : MvPolynomial.eval (fun _ : Fin 1 => x i) (G i) = 0 := by
    simpa only [x, Function.update_self, oneVarRoots, Set.mem_ofPred_eq] using hz
  apply hball x hx
  rw [eval_separatedPoly, Finset.prod_eq_zero (Finset.mem_univ i) hz']
  exact mul_zero c

private theorem separatedDist_ball_integral (T : Setting M) (hST : Base S ⊆ Base T)
    (U : Set (Pt n)) (f : IFn T n)
    (hf : ∀ x, valueKCC f x = absPolyValue T (separatedPoly c G)
      (fun d => hST (separatedPoly_coeff_mem (S := S) c hcS G hG d)) U x)
    (hU0 : ∀ x ∈ U, MvPolynomial.eval x (separatedPoly c G) ≠ 0)
    (V : Setting M) (hTV : Base T ⊆ Base V) (a : Pt n) (ha : ∀ i, (a i).val ∈ Base V)
    (r e : VF M) (hr : r ≠ 0) (he : e ≠ 0) (hrV : r.val ∈ Base V) (heV : e.val ∈ Base V)
    (hae : InBox e a) (hball : ballV a r ⊆ U) :
    (separatedDist (S := S) c hc hcS G hG hG0).val V (hST.trans hTV) a ha r hr hrV e he heV =
      integralIFn V n (mulIFn V n (ifnBc hTV f) (indBall V a r hr ha hrV)) := by
  have hcases (i : Fin n) := oneVarDist_val_cases (S := S) (G i) (hG i) (hG0 i) V (hST.trans hTV)
    (fun _ : Fin 1 => a i) (fun _ => ha i) r e hr he hrV heV (fun _ => hae i)
  have hlocal (i : Fin n) : ∃ F : IFn V 1,
      (oneVarDist (S := S) (G i) (hG i) (hG0 i)).val V (hST.trans hTV)
          (fun _ : Fin 1 => a i) (fun _ => ha i) r hr hrV e he heV = integralIFn V 1 F ∧
        ∀ x, valueKCC F x = absPolyValue V (G i) (fun d => hTV (hST (hG i d)))
          (ballV (fun _ : Fin 1 => a i) r) x := by
    obtain ⟨F, hF, hfree, -, -⟩ := hcases i
    exact ⟨F, hF, hfree (separated_ball_no_root c G a r hr (fun x hx => hU0 x (hball hx)) i)⟩
  choose F hF hvalues using hlocal
  rw [separatedDist, Dist.val_kccSmul, val_iteratedTensorDist _ V (hST.trans hTV) a ha r hr hrV e he heV hae]
  simp only [hF]
  rw [← integral_iteratedTensorIFn V F, ← integralIFn_smul]
  congr 1
  apply ifn_ext_valAt
  intro x
  let W := ext0 V x
  have hVW : Base V ⊆ Base W := base_subset_ext0 V x
  have hxW : ∀ i, (x i).val ∈ Base W := coord_mem_ext0 x
  rw [ifnBc_kccSmul, valAt_kccSmul, valAt_iteratedTensorIFn, ifnBc_mulIFn, valAt_mulIFn,
    ifnBc_ifnBc, ifnBc_indBall]
  by_cases hx : x ∈ ballV a r
  · rw [valAt_indBall_mem a r hr (fun i => hVW (ha i)) (hVW hrV) x hxW hx, mul_one]
    have hp (i : Fin n) : MvPolynomial.eval (fun _ : Fin 1 => x i) (G i) ≠ 0 := by
      intro hz
      apply hU0 x (hball hx)
      rw [eval_separatedPoly, Finset.prod_eq_zero (Finset.mem_univ i) hz]
      exact mul_zero c
    have hcoeff := separatedPoly_coeff_mem (S := S) c hcS G hG
    have hxp := hU0 x (hball hx)
    rw [valAt_absPolyValue (hTV.trans hVW) _ _ hf x hxW (hball hx) hxp,
      kccBc_comp, kccBc_toKCC, jac_bc,
      jac_separatedPoly W c hc (hVW (hTV (hST hcS))) G x hxp
        (polyEval_mem_base W _ (fun d => hVW (hTV (hST (hcoeff d)))) x hxW) hp
        (fun i => polyEval_mem_base W (G i) (fun d => hVW (hTV (hST (hG i d)))) _ (fun _ => hxW i))]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact valAt_absPolyValue hVW _ _ (hvalues i) _ _ (fun _ => hx i) (hp i)
  · rw [valAt_indBall_not_mem a r hr (fun i => hVW (ha i)) (hVW hrV) x hxW hx, mul_zero]
    have ⟨i, hi⟩ : ∃ i, ¬ Valued.v (x i - a i) < Valued.v r := not_forall.mp hx
    have hi0 : valueKCC (F i) (fun _ : Fin 1 => x i) = 0 := by
      rw [hvalues, absPolyValue, ite_eq_right fun hp => hi (hp 0)]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (valAt_ifnBc_of_zero hVW hi0 (fun _ => hxW i)), mul_zero]

/-- The separated distribution integrates the prescribed absolute polynomial on every bounded clopen set. -/
theorem separatedDist_agree_of_values (T : Setting M) (hST : Base S ⊆ Base T)
    (U : Set (Pt n)) (hU : (Base T).Definable LRV (vfValues '' U))
    (hUcl : IsClopen U) (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (f : IFn T n) (hf : ∀ x, valueKCC f x = absPolyValue T (separatedPoly c G)
      (fun d => hST (separatedPoly_coeff_mem (S := S) c hcS G hG d)) U x) :
    (separatedDist (S := S) c hc hcS G hG hG0).funct T hST (clopenIndicator T U hU hUcl hUb) =
      integralIFn T n f := by
  have hU0 := absPolyIFn_converse T (separatedPoly c G)
    (fun d => hST (separatedPoly_coeff_mem (S := S) c hcS G hG d))
    (separatedPoly_ne_zero c hc G hG0) hUcl.isOpen f hf
  refine funct_eq_integral_of_ball (S := S) hST _ _ f (valueKCC_clopenIndicator U hU hUcl hUb)
    (fun x hx => by rw [hf, absPolyValue, ite_eq_right hx]) ?_
  exact separatedDist_ball_integral (S := S) c hc hcS G hG hG0 T hST U f hf hU0

/-- The Fourier transform is the same scalar times the tensor of the unary Fourier transforms. -/
theorem fourierDist_separatedDist :
    fourierDist (separatedDist (S := S) c hc hcS G hG hG0) =
      (iteratedTensorDist (S := S) fun i => fourierDist (oneVarDist (S := S) (G i) (hG i) (hG0 i))).kccSmul
        (toKCC S (S.jac c hc hcS)) := by
  rw [separatedDist, fourierDist_kccSmul, fourierDist_iteratedTensorDist]

/-- The Fourier transform stabilizes wherever all the coordinates are nonzero. -/
theorem separatedDist_fourier_stab :
    ∃ K : (fourierDist (separatedDist (S := S) c hc hcS G hG hG0)).Stab, K.V = {x | ∀ i, x i ≠ 0} := by
  rw [separatedDist, fourierDist_kccSmul]
  obtain ⟨K, hK⟩ := iteratedTensorDist_fourier_stab (S := S) (fun i => oneVarDist (G i) (hG i) (hG0 i))
    (fun i => oneVarDist_fourier_stab (S := S) (G i) (hG i) (hG0 i))
  exact ⟨K.kccSmul _, hK⟩

/-- The Fourier stability locus is the complement of the zero set of the coordinate product. -/
theorem separated_locus_eq_prod_ne_zero :
    {x : Pt n | ∀ i, x i ≠ 0} = {x | (∏ i, x i) ≠ 0} := by
  ext x
  exact ⟨fun h => separated_prod_ne_zero Finset.univ x h,
    fun h i hi => h (Finset.prod_eq_zero (Finset.mem_univ i) hi)⟩

include hc hG0 in
/-- Question C for polynomials in separated variables, unconditional. -/
theorem questionC_separated :
    ∃ D : Dist S n,
      (∀ (T : Setting M) (hST : Base S ⊆ Base T)
        (U : Set (Pt n)) (hU : (Base T).Definable LRV (vfValues '' U))
        (hUcl : IsClopen U) (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
        (f : IFn T n), (∀ x, valueKCC f x = absPolyValue T (separatedPoly c G)
          (fun d => hST (separatedPoly_coeff_mem (S := S) c hcS G hG d)) U x) →
          D.funct T hST (clopenIndicator T U hU hUcl hUb) = integralIFn T n f) ∧
      ∃ K : (fourierDist D).Stab, K.V = {x | ∀ i, x i ≠ 0} :=
  ⟨separatedDist (S := S) c hc hcS G hG hG0, separatedDist_agree_of_values (S := S) c hc hcS G hG hG0,
    separatedDist_fourier_stab (S := S) c hc hcS G hG hG0⟩

end SeparatedDistribution

set_option pp.fullNames true

#print axioms separatedDist_agree_of_values
#print axioms fourierDist_separatedDist
#print axioms separatedDist_fourier_stab
#print axioms separated_locus_eq_prod_ne_zero
#print axioms questionC_separated

end FourierSection5.Bdd
