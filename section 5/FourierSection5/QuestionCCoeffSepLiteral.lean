import FourierSection5.QuestionCCoeffFull

/-!
# Question C with the coefficients of the separated product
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

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {n d : ℕ}

/-- The template of all monomials with each exponent at most `d`. -/
def sepTemplate (n d : ℕ) : Fin ((d + 1) ^ n) → (Fin n →₀ ℕ) :=
  fun b => Finsupp.equivFunOnFinite.symm (fun i => (finFunctionFinEquiv.symm b i).val)

/-- Distinct indices in the separated template have distinct monomials. -/
theorem sepTemplate_injective (n d : ℕ) : Function.Injective (sepTemplate n d) := by
  intro b b' h
  apply finFunctionFinEquiv.symm.injective
  funext i
  exact Fin.ext (congrArg (fun e : Fin n →₀ ℕ => e i) h)

private def literalUnaryTemplate (d : ℕ) (j : Fin (d + 1)) : Fin 1 →₀ ℕ :=
  Finsupp.single 0 j.val

private theorem literalUnaryTemplate_injective (d : ℕ) :
    Function.Injective (literalUnaryTemplate d) := by
  intro i j h
  apply Fin.ext
  simpa [literalUnaryTemplate] using congrArg (fun e : Fin 1 →₀ ℕ => e 0) h

private def literalSliceIndex {n d : ℕ} (b : Fin ((d + 1) ^ n)) (i : Fin n)
    (j : Fin (d + 1)) : Fin ((d + 1) ^ n) :=
  finFunctionFinEquiv (Function.update (finFunctionFinEquiv.symm b) i j)

private theorem literalCoeff_at {k m : ℕ} (t : Fin k → (Fin m →₀ ℕ))
    (ht : Function.Injective t) (a : Fin k → VF M) (b : Fin k) :
    (coeffPoly t a).coeff (t b) = a b := by
  rw [coeffPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    rw [MvPolynomial.coeff_monomial, ite_eq_right (show t j ≠ t b from fun h => hj (ht h))]
  · simp

/-- The coefficient tuple of a polynomial on the separated template is recovered by
reading the coefficient at each template monomial. -/
theorem coeff_sepTemplate (a : Fin ((d + 1) ^ n) → VF M) (b : Fin ((d + 1) ^ n)) :
    (coeffPoly (sepTemplate n d) a).coeff (sepTemplate n d b) = a b :=
  literalCoeff_at _ (sepTemplate_injective n d) a b

private theorem literalUnaryExpansion (P : MvPolynomial (Fin 1) (VF M))
    (hP : P.totalDegree ≤ d) :
    P = coeffPoly (literalUnaryTemplate d) (fun j => P.coeff (literalUnaryTemplate d j)) := by
  ext q
  by_cases hq : q 0 ≤ d
  · let j : Fin (d + 1) := ⟨q 0, by omega⟩
    have hj : literalUnaryTemplate d j = q := by
      apply Finsupp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [literalUnaryTemplate, j]
    rw [← hj, literalCoeff_at _ (literalUnaryTemplate_injective d)]
  · rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt (f := P) (d := q) (by
          change P.totalDegree < q.sum (fun _ e => e)
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]
          omega), coeffPoly, MvPolynomial.coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro hj
    apply hq
    have he := congrArg (fun e : Fin 1 →₀ ℕ => e 0) hj
    simp only [literalUnaryTemplate, Finsupp.single_eq_same] at he
    have := j.isLt
    omega

private theorem literalTemplate_sum_single (b : Fin ((d + 1) ^ n)) :
    sepTemplate n d b = ∑ i : Fin n, Finsupp.single i (finFunctionFinEquiv.symm b i).val := by
  ext i
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [sepTemplate]
  · intro j _ hj
    exact Finsupp.single_eq_of_ne (Ne.symm hj)
  · simp

private theorem literalSeparated_expansion (c : VF M) (G : Fin n → MvPolynomial (Fin 1) (VF M))
    (hdeg : ∀ i, (G i).totalDegree ≤ d) :
    separatedPoly c G = coeffPoly (sepTemplate n d) (fun b =>
      c * ∏ i, (G i).coeff (literalUnaryTemplate d (finFunctionFinEquiv.symm b i))) := by
  unfold separatedPoly
  have hrename (i : Fin n) : MvPolynomial.rename (fun _ : Fin 1 => i) (G i) =
      ∑ j : Fin (d + 1), MvPolynomial.monomial (Finsupp.single i j.val)
        ((G i).coeff (literalUnaryTemplate d j)) := by
    conv_lhs => rw [literalUnaryExpansion (G i) (hdeg i)]
    simp only [coeffPoly, map_sum, MvPolynomial.rename_monomial, literalUnaryTemplate,
      Finsupp.mapDomain_single]
  simp_rw [hrename]
  rw [Fintype.prod_sum, Finset.mul_sum, coeffPoly]
  apply Fintype.sum_equiv (finFunctionFinEquiv : (Fin n → Fin (d + 1)) ≃ Fin ((d + 1) ^ n))
  intro b
  simp only [literalTemplate_sum_single, Equiv.symm_apply_apply]
  rw [← MvPolynomial.monomial_sum_prod, MvPolynomial.C_mul_monomial]
  rfl

private theorem literalSeparatedNeZero (c : VF M) (hc : c ≠ 0)
    (G : Fin n → MvPolynomial (Fin 1) (VF M)) (hG : ∀ i, G i ≠ 0) : separatedPoly c G ≠ 0 := by
  have h (i : Fin n) : ∃ t : VF M, MvPolynomial.eval (fun _ : Fin 1 => t) (G i) ≠ 0 := by
    obtain ⟨x, -, hx⟩ := poly_exists_nonroot_in_ball (G i) (hG i) 0 1
    have hx₀ : (fun _ : Fin 1 => x 0) = x := funext fun j => congrArg x (Subsingleton.elim _ _)
    exact ⟨x 0, by rwa [hx₀]⟩
  choose x hx using h
  have he : MvPolynomial.eval x (separatedPoly c G) ≠ 0 := by
    simp only [separatedPoly, MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_C,
      MvPolynomial.eval_rename, Function.comp_def]
    apply Valued.v.ne_zero_iff.mp
    rw [map_mul, map_prod]
    exact mul_ne_zero (Valued.v.ne_zero_iff.mpr hc)
      (Finset.prod_ne_zero_iff.mpr fun i _ => Valued.v.ne_zero_iff.mpr (hx i))
  intro hz
  exact he (by rw [hz, map_zero])

private theorem literalScalar_norm {K : Type*} [Field K] (b c : K) (p q : Fin n → K)
    (hb : b ≠ 0) (hq : ∀ i, q i * p i = b) (hprod : b = c * ∏ i, p i) :
    b ^ (1 - (n : ℤ)) * ∏ i, q i = c := by
  have hQ : (∏ i, q i) * ∏ i, p i = b ^ n := by
    rw [← Finset.prod_mul_distrib]
    simp [hq]
  have hp : (∏ i, p i) ≠ 0 := by
    intro hz
    exact hb (by rwa [hz, mul_zero] at hprod)
  apply mul_right_cancel₀ hp
  rw [mul_assoc, hQ, zpow_sub₀ hb, zpow_one, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hb)]
  exact hprod

/-- At a nonzero coefficient, the unary slices are nonzero and their product recovers
the original separated polynomial after rescaling. -/
private theorem literalReconstruct (a : Fin ((d + 1) ^ n) → VF M)
    (b : Fin ((d + 1) ^ n)) (hb : a b ≠ 0) (c : VF M)
    (G : Fin n → MvPolynomial (Fin 1) (VF M)) (hdeg : ∀ i, (G i).totalDegree ≤ d)
    (hEq : coeffPoly (sepTemplate n d) a = separatedPoly c G) :
    (∀ i, coeffPoly (literalUnaryTemplate d) (a ∘ literalSliceIndex b i) ≠ 0) ∧
    coeffPoly (sepTemplate n d) a = separatedPoly ((a b) ^ (1 - (n : ℤ)))
      (fun i => coeffPoly (literalUnaryTemplate d) (a ∘ literalSliceIndex b i)) := by
  let β := finFunctionFinEquiv.symm b
  let g (i : Fin n) (j : Fin (d + 1)) := (G i).coeff (literalUnaryTemplate d j)
  let p (i : Fin n) := g i (β i)
  let q (i : Fin n) := c * ∏ l ∈ Finset.univ.erase i, p l
  have hcoeff (t : Fin ((d + 1) ^ n)) : a t = c * ∏ i, g i (finFunctionFinEquiv.symm t i) := by
    rw [← coeff_sepTemplate a t, hEq, literalSeparated_expansion c G hdeg, coeff_sepTemplate]
  have hq (i : Fin n) : q i * p i = a b := by
    calc
      _ = c * ((∏ l ∈ Finset.univ.erase i, p l) * p i) := mul_assoc _ _ _
      _ = c * ∏ l, p l :=
        congrArg (fun e : VF M => c * e) (Finset.prod_erase_mul _ p (Finset.mem_univ i))
      _ = _ := (hcoeff b).symm
  have hs (i : Fin n) (j : Fin (d + 1)) : a (literalSliceIndex b i j) = q i * g i j := by
    rw [hcoeff, literalSliceIndex, Equiv.symm_apply_apply,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    have hprod : (∏ l ∈ Finset.univ.erase i, g l (Function.update β i j l)) =
        ∏ l ∈ Finset.univ.erase i, p l := by
      apply Finset.prod_congr rfl
      intro l hl
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hprod]
    exact (mul_assoc c _ _).symm
  have hfactor (i : Fin n) : coeffPoly (literalUnaryTemplate d) (a ∘ literalSliceIndex b i) =
      MvPolynomial.C (q i) * G i := by
    calc
      _ = coeffPoly (literalUnaryTemplate d) (fun j => q i * g i j) := by
        congr 1
        exact funext (hs i)
      _ = MvPolynomial.C (q i) * coeffPoly (literalUnaryTemplate d) (g i) := by
        simp only [coeffPoly, Finset.mul_sum, MvPolynomial.C_mul_monomial]
        rfl
      _ = _ := by rw [← literalUnaryExpansion (G i) (hdeg i)]
  refine ⟨?_, ?_⟩
  · intro i hz
    have h := literalCoeff_at _ (literalUnaryTemplate_injective d) (a ∘ literalSliceIndex b i) (β i)
    rw [hz, show (0 : MvPolynomial (Fin 1) (VF M)).coeff (literalUnaryTemplate d (β i)) = 0 by rfl,
      Function.comp_apply, hs, hq] at h
    exact hb h.symm
  · have hnorm : (a b) ^ (1 - (n : ℤ)) * ∏ i, q i = c :=
      literalScalar_norm (a b) c p q hb hq (hcoeff b)
    rw [hEq, separatedPoly, separatedPoly]
    simp only [hfactor, map_mul, MvPolynomial.rename_C, Finset.prod_mul_distrib]
    rw [← map_prod, ← mul_assoc, ← map_mul, hnorm]

section Scalar

set_option backward.isDefEq.respectTransparency false

variable {k n : ℕ} {S : Setting M}

private theorem literal_scale_mem (φ : Bounded.PullMap (M := M) (S.C.base : Set M) k 1)
    (a : Fin k → VF M) : (φ.θ a 0).val ∈ (ext0 S a).C.base :=
  pullback_base_le φ a (coord_mem_ext0 (S := S) (φ.θ a) 0)

/-- The coefficient-ring class of the valuation of a nonzero definable scalar. -/
private def literal_scale (S : Setting M) (φ : Bounded.PullMap (M := M) (S.C.base : Set M) k 1)
    (hφ : ∀ a, φ.θ a 0 ≠ 0) (a : Fin k → VF M) : KCC (ext0 S a) :=
  toKCC (ext0 S a) ((ext0 S a).jac _ (hφ a) (literal_scale_mem φ a))

private def literal_scalarProj (φ : Bounded.PullMap (M := M) (S.C.base : Set M) k 1) :
    Map (DefSet.univ (rawMixedSpace (M := M) (k + 0) 0) (S.C.base : Set M))
      (DefSet.univ (rawVFSpace (M := M) 1) (S.C.base : Set M)) := by
  let P := rawMixedSpace (M := M) k 0
  let value (p : Mixed M k 0) := φ.θ p.1
  let codes (z : Fin k ⊕ Fin 0 → M) := φ.codes (z ∘ Sum.inl)
  have hc (z : P.domain) : vfValues (value (P.decode z)) = codes z.val := by
    change vfValues (φ.θ (P.decode z).1) = φ.codes (z.val ∘ Sum.inl)
    rw [← φ.codes_eq]
    exact congrArg φ.codes (funext fun i => congrFun (mixedValues_decode (M := M) z) (.inl i))
  exact Map.ofCodes _ value codes (fun i => (φ.codes_def i).comp (fun _ => Set.DefinableFun.proj LRV))
    (fun z => ⟨value (P.decode z), hc z⟩)
    (fun z => vfValues_injective ((vfValues_decode _).trans (hc z).symm))

private def literal_scalarGObj (φ : Bounded.PullMap (M := M) (S.C.base : Set M) k 1) :
    Bounded.GObj (S.C.base : Set M) (k + 0) :=
  ⟨0, DefSet.univ _ _, (scalarGammaValueMap _).comp (literal_scalarProj φ)⟩

private def literal_scalarFam (φ : Bounded.PullMap (M := M) (S.C.base : Set M) k 1) :
    ObjFam S (Set.univ : Set (Fin k → VF M)) 0 where
  X := literal_scalarGObj φ
  ok a := by
    refine ⟨⟨(Bounded.fibreSet (literal_scalarGObj φ).carrier a.val).definable,
      ⟨1, fun _ _ j => j.elim0⟩, ⟨1, fun _ _ j => j.elim0⟩,
      fun _ => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩,
      fun _ => ⟨Fin.elim0, fun j => j.elim0, ?_⟩, fun y => ?_⟩
    · intro x y _
      rw [show x = y from funext (fun j : Fin 0 => j.elim0)]
    · intro x y hx hy _
      exact congrArg _ (Subtype.ext (Prod.ext (funext (fun j : Fin 0 => j.elim0)) rfl))
    · change {t : Fin 0 → RVInfinity M | (y, t) ∈ _}.Finite
      exact Set.toFinite _

private theorem literal_scalarFam_class (φ : Bounded.PullMap (M := M) (S.C.base : Set M) k 1)
    (hφ : ∀ a, φ.θ a 0 ≠ 0) (a : Fin k → VF M) :
    classKR (ext0 S a) ((literal_scalarFam φ).obj ⟨a, Set.mem_univ _⟩) =
      (ext0 S a).jac _ (hφ a) (literal_scale_mem φ a) := by
  let T := ext0 S a
  let A := (literal_scalarFam φ).obj ⟨a, Set.mem_univ _⟩
  have he : A = Bounded.ptObj T.hc (T.value_named _ (hφ a) (literal_scale_mem φ a)) := by
    refine Bounded.obj_ext rfl (fun _ => iff_of_true (Set.mem_univ _) trivial) (fun p hA hB => ?_)
    apply Subtype.ext
    have e : Fin.append a p.1 = a := by
      rw [show p.1 = Fin.elim0 from Subsingleton.elim _ _, Bounded.append_elim0_eq]
    change ((scalarGammaValueMap (S.C.base : Set M) ⟨φ.θ (Fin.append a p.1), Set.mem_univ _⟩).val : Gamma M).val =
      (1 * finiteValue (φ.θ a 0) (hφ a) : Gamma M).val
    rw [e, one_mul, finiteValue_val, scalarGammaValueMap_nonzero _ _ (hφ a)]
  change classKR T A = _
  rw [he]
  rfl

/-- Scaling a jointly presented distribution by the valuation class of a nonzero definable scalar preserves its joint presentation. -/
private theorem JointSlices.kccSmul_pullMap {D : ∀ a : Fin k → VF M, Dist (ext0 S a) n}
    (h : JointSlices S D) (φ : Bounded.PullMap (M := M) (S.C.base : Set M) k 1)
    (hφ : ∀ a, φ.θ a 0 ≠ 0) :
    JointSlices S (fun a => (D a).kccSmul (literal_scale S φ hφ a)) := by
  have hs := h.kccSmul_obj (literal_scalarFam φ)
  convert hs using 1
  ext a
  simp only [literal_scale, literal_scalarFam_class φ hφ a]

private def literal_powExpr (i : Fin k) : ℕ → Bounded.VExpr k
  | 0 => .one
  | n + 1 => .mul (literal_powExpr i n) (.var i)

private theorem literal_powExpr_eval (i : Fin k) (n : ℕ) (a : Fin k → VF M) :
    (literal_powExpr i n).eval a = a i ^ n := by
  induction n with
  | zero => simp only [literal_powExpr, Bounded.VExpr.eval, pow_zero]
  | succ n ih => simp only [literal_powExpr, Bounded.VExpr.eval, ih, pow_succ]

private def literal_scalarExpr (n : ℕ) (i : Fin k) : Bounded.VExpr k :=
  .ite .zero (.var i) .one (.mul (.var i) (.inv (literal_powExpr i n)))

private def literal_scalarMap (S : Setting M) (n : ℕ) (i : Fin k) :
    Bounded.PullMap (M := M) (S.C.base : Set M) k 1 where
  θ a _ := (literal_scalarExpr n i).eval a
  codes z _ := (literal_scalarExpr n i).code z
  codes_def _ := Bounded.VExpr.code_definable _ _
  codes_eq a := funext fun _ => Bounded.VExpr.code_vfValues _ a

private theorem literal_vfValue_zero_le_iff (a : VF M) : vfValue (0 : VF M) ≤ vfValue a ↔ a = 0 := by
  rw [DiamondIntegral.Section7.Lemma720.vfValue_le_iff modelValued_compatible, map_zero]
  exact ⟨fun h => Valued.v.zero_iff.mp (le_antisymm h zero_le), fun h => by rw [h, map_zero]⟩

private theorem literal_scalarMap_apply (S : Setting M) (n : ℕ) (i : Fin k) (a : Fin k → VF M) :
    (literal_scalarMap S n i).θ a 0 = if a i = 0 then 1 else a i * (a i ^ n)⁻¹ := by
  change (literal_scalarExpr n i).eval a = _
  simp only [literal_scalarExpr, Bounded.VExpr.eval, literal_powExpr_eval, literal_vfValue_zero_le_iff]

private theorem literal_scalarMap_nonzero (S : Setting M) (n : ℕ) (i : Fin k) (a : Fin k → VF M) :
    (literal_scalarMap S n i).θ a 0 ≠ 0 := by
  rw [literal_scalarMap_apply]
  split_ifs with hi
  · exact one_ne_zero
  · exact mul_ne_zero hi (inv_ne_zero (pow_ne_zero n hi))

private theorem literal_scalarMap_apply_of_ne_zero (S : Setting M) (n : ℕ) (i : Fin k)
    (a : Fin k → VF M) (hi : a i ≠ 0) :
    (literal_scalarMap S n i).θ a 0 = a i ^ ((1 : ℤ) - (n : ℤ)) := by
  rw [literal_scalarMap_apply, ite_eq_right hi, zpow_sub₀ hi, zpow_one, zpow_natCast, div_eq_mul_inv]

end Scalar

section LiteralCases

set_option backward.isDefEq.respectTransparency false

variable {S : Setting M} {k l n : ℕ} {W : Set (Fin l → VF M)}

/-- Restricting a family to a definable subset of its parameter space leaves empty fibres elsewhere. -/
private def literalRestrict (F : ObjFam S W n) (B : Set (Fin l → VF M))
    (hB : (S.C.base : Set M).Definable LRV (vfValues '' B)) : ObjFam S W n where
  X := ⟨F.X.labels, F.X.truncSet Set.Subset.rfl B hB, F.X.truncForm Set.Subset.rfl B hB⟩
  ok a := by
    let X : Bounded.GObj (S.C.base : Set M) (l + n) :=
      ⟨F.X.labels, F.X.truncSet Set.Subset.rfl B hB, F.X.truncForm Set.Subset.rfl B hB⟩
    change X.ProperAt a.val
    by_cases ha : a.val ∈ B
    · have hcar : (Bounded.fibreSet X.carrier a.val).carrier =
          (Bounded.fibreSet F.X.carrier a.val).carrier := by
        ext p
        change (_ ∧ Bounded.paramPart (Fin.append a.val p.1) ∈ B) ↔ _
        rw [Bounded.paramPart_append]
        exact ⟨And.left, fun h => ⟨h, ha⟩⟩
      refine ⟨hcar ▸ (F.ok a).proper, fun t => ?_, fun y => ?_⟩
      · obtain ⟨α, hα, hc⟩ := (F.ok a).formCovariant t
        exact ⟨α, hα, fun x y hx hy hxy => hc x y hx.1 hy.1 hxy⟩
      · rw [hcar]
        exact (F.ok a).finiteRV y
    · have hcar : (Bounded.fibreSet X.carrier a.val).carrier = ∅ := by
        ext p
        change (_ ∧ Bounded.paramPart (Fin.append a.val p.1) ∈ B) ↔ False
        rw [Bounded.paramPart_append]
        exact ⟨fun h => ha h.2, False.elim⟩
      refine ⟨?_, fun _ => ⟨fun _ => 1, fun _ => (gamma_one_named S.hc).mono
        Set.subset_union_left, fun _ _ hx _ _ => (hcar ▸ hx).elim⟩, fun y => ?_⟩
      · rw [hcar]
        exact DiamondGrothendieck.properInvariant_empty S.hc
      · rw [hcar]
        exact Set.finite_empty

private theorem literalRestrict_over (F : ObjFam S W n) (B : Set (Fin l → VF M))
    (hB : (S.C.base : Set M).Definable LRV (vfValues '' B)) (a : W) (T : Setting M)
    (h : ((ext0 S a.val).C.base : Set M) ⊆ T.C.base) (ha : a.val ∈ B) :
    (literalRestrict F B hB).over a T h = F.over a T h := by
  refine Bounded.obj_ext rfl (fun p => ?_) (fun _ _ _ => rfl)
  change (_ ∧ Bounded.paramPart (Fin.append a.val p.1) ∈ B) ↔ _
  rw [Bounded.paramPart_append]
  exact ⟨And.left, fun hp => ⟨hp, ha⟩⟩

private theorem literalRestrict_value (F : ObjFam S W (n + k)) (B : Set (Fin l → VF M))
    (hB : (S.C.base : Set M).Definable LRV (vfValues '' B)) (a : W) (T : Setting M)
    (h : ((ext0 S a.val).C.base : Set M) ⊆ T.C.base) (ha : a.val ∉ B) (x : Fin n → VF M) :
    Bounded.integral T.hc (ModelValueGroup M) (n := k) (k := 0)
      (Bounded.fibreObject ((literalRestrict F B hB).over a T h) x) = 0 := by
  apply Bounded.valueAt_eq_zero_of_empty T.hc (ModelValueGroup M)
  ext p
  change (_ ∧ Bounded.paramPart (Fin.append a.val (Fin.append x p.1)) ∈ B) ↔ False
  rw [Bounded.paramPart_append]
  exact ⟨fun hp => ha hp.2, False.elim⟩

/-- Selecting one member of a finite list of jointly presented families on each definable stratum
preserves joint presentation. -/
private theorem literalJointSlices_cases {I : Type} [Fintype I] (σ : (Fin k → VF M) → I)
    (hσ : ∀ i, (S.C.base : Set M).Definable LRV (vfValues '' {a | σ a = i}))
    (D : ∀ _i (a : Fin k → VF M), Dist (ext0 S a) n) (hD : ∀ i, JointSlices S (D i)) :
    JointSlices S (fun a => D (σ a) a) := by
  choose R hR using hD
  let B (i : I) := fibreParams {a | σ a = i} 2
  have hB (i : I) : (S.C.base : Set M).Definable LRV (vfValues '' B i) :=
    fibreParams_definable (hσ i)
  let term (i : I) (F : Σ j : ℕ, ObjFam S (coeffRadii M k) ((1 + n) + j)) :=
    (⟨F.1, literalRestrict F.2 (B i) (hB i)⟩ :
      Σ j : ℕ, ObjFam S (coeffRadii M k) ((1 + n) + j))
  let L : List I := (Finset.univ : Finset I).toList
  let ℛ : RepFam S (coeffRadii M k) n :=
    ⟨L.flatMap (fun i => (R i).pos.map (term i)), L.flatMap (fun i => (R i).neg.map (term i))⟩
  refine ⟨ℛ, fun a r e hr he => ?_⟩
  obtain ⟨h, hinv, hp⟩ := hR (σ a) a r e hr he
  let p := coeffRadiiPt a r e hr he
  let T := sce (ext0 S a) r e
  have hmem (i : I) : p.val ∈ B i ↔ σ a = i := by
    change σ (Bounded.paramPart (Fin.append a (pt2 r e))) = i ↔ _
    rw [Bounded.paramPart_append]
  have heq : (Quotient.mk _ (ℛ.repAt p T h) : T.Fun (1 + n)) =
      Quotient.mk _ ((R (σ a)).repAt p T h) := by
    refine Setting.Fun.ext fun x => ?_
    change (ℛ.repAt p T h).value T.hc (ModelValueGroup M) x =
      ((R (σ a)).repAt p T h).value T.hc (ModelValueGroup M) x
    let value (F : Σ j : ℕ, ObjFam S (coeffRadii M k) ((1 + n) + j)) :
        Bounded.KRCD T.hc (ModelValueGroup M) (Bounded.adjoinPt (T.C.base : Set M) x) :=
      Bounded.integral T.hc (ModelValueGroup M) (n := F.1) (k := 0)
        (Bounded.fibreObject (F.2.over p T h) x)
    have hsum (U : I → List (Σ j : ℕ, ObjFam S (coeffRadii M k) ((1 + n) + j))) :
        ((L.flatMap fun i => (U i).map (term i)).map value).sum =
          ((U (σ a)).map value).sum := by
      let v (i : I) := ((U i).map (value ∘ term i)).sum
      have aux (L' : List I) :
          ((L'.flatMap fun i => (U i).map (term i)).map value).sum = (L'.map v).sum := by
        induction L' with
        | nil => rfl
        | cons i L' ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
            List.map_cons, List.sum_cons, ih, v]
      rw [aux]
      change (((Finset.univ : Finset I).toList).map v).sum = _
      rw [Finset.sum_map_toList, Finset.sum_eq_single (σ a)]
      · apply congrArg List.sum
        exact List.map_congr_left fun F _ => by
          dsimp only [Function.comp_apply, value, term]
          rw [literalRestrict_over _ _ _ p T h ((hmem _).mpr rfl)]
      · intro i _ hi
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨F, _, rfl⟩ := List.mem_map.mp hy
        exact literalRestrict_value _ _ _ p T h (fun hz => hi ((hmem i).mp hz).symm) x
      · simp
    rw [RepFam.repAt_value, RepFam.repAt_value]
    exact congrArg₂ (· - ·) (hsum fun i => (R i).pos) (hsum fun i => (R i).neg)
  refine ⟨h, heq.symm ▸ hinv, ?_⟩
  exact (congrArg Submodule.Quotient.mk (Subtype.ext heq)).trans hp

/-- A finite selection between definable maps is definable when the selection strata are definable. -/
private def literalPullMap_cases {I : Type} [Finite I] {m : ℕ}
    (σ : (Fin l → VF M) → I) (pick : (Fin l → M) → I)
    (hpick : ∀ i, (S.C.base : Set M).Definable LRV {z | pick z = i})
    (hσ : ∀ a, pick (vfValues a) = σ a)
    (ρ : I → Bounded.PullMap (S.C.base : Set M) l m) :
    Bounded.PullMap (S.C.base : Set M) l m where
  θ a := (ρ (σ a)).θ a
  codes z := (ρ (pick z)).codes z
  codes_def j := by
    unfold Set.DefinableFun
    have h (i : I) : (S.C.base : Set M).Definable LRV
        ((fun z : Option (Fin l) → M => z ∘ some) ⁻¹' {v | pick v = i} ∩
          (fun v => (ρ i).codes v j).tupleGraph) :=
      ((hpick i).preimage_comp some).inter ((ρ i).codes_def j)
    convert Set.definable_iUnion_of_finite h using 1
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Function.tupleGraph]
    exact ⟨fun hz => ⟨pick (z ∘ some), rfl, hz⟩, fun ⟨i, hi, hz⟩ => hi.symm ▸ hz⟩
  codes_eq a := by rw [hσ, (ρ (σ a)).codes_eq]

/-- Selecting between finitely many maps by the definable stratum of the initial coordinates
gives a definable map. -/
private def literalPullMap_paramCases {I : Type} [Finite I] {m : ℕ} (i₀ : I)
    (σ : (Fin k → VF M) → I)
    (hσ : ∀ i, (S.C.base : Set M).Definable LRV (vfValues '' {a | σ a = i}))
    (ρ : I → Bounded.PullMap (S.C.base : Set M) (k + n) m) :
    Bounded.PullMap (S.C.base : Set M) (k + n) m := by
  let U := SpecialTransformations.Section8.vfRawUniverse (M := M) k
  let pick (z : Fin k → M) : I := if hz : z ∈ U then σ (fun j => ⟨z j, hz j⟩) else i₀
  have hpick (a : Fin k → VF M) : pick (vfValues a) = σ a := by
    simp only [pick, dite_eq_left (show vfValues a ∈ U from fun j => (a j).property)]
    rfl
  have hU := SpecialTransformations.Section8.vfRawUniverse_definable (S.C.base : Set M) k
  have hpdef (i : I) : (S.C.base : Set M).Definable LRV {z | pick z = i} := by
    have he : {z | pick z = i} = (vfValues '' {a | σ a = i}) ∪
        (if i₀ = i then Uᶜ else ∅) := by
      ext z
      constructor
      · intro hz
        by_cases hzu : z ∈ U
        · left
          exact ⟨fun j => ⟨z j, hzu j⟩,
            by simpa only [Set.mem_ofPred_eq, pick, dite_eq_left hzu] using hz, rfl⟩
        · right
          have hi : i₀ = i := by simpa only [Set.mem_ofPred_eq, pick, dite_eq_right hzu] using hz
          simpa only [ite_eq_left hi, Set.mem_compl_iff] using hzu
      · rintro (⟨a, ha, rfl⟩ | hz)
        · exact (hpick a).trans ha
        · by_cases hi : i₀ = i
          · have hzu : z ∉ U := by simpa only [ite_eq_left hi, Set.mem_compl_iff] using hz
            simpa only [Set.mem_ofPred_eq, pick, dite_eq_right hzu] using hi
          · simp only [ite_eq_right hi, Set.mem_empty_iff_false] at hz
    rw [he]
    apply (hσ i).union
    split
    · exact hU.compl
    · exact Set.definable_empty
  exact literalPullMap_cases (fun a => σ (Bounded.paramPart a))
    (fun z => pick (z ∘ Fin.castAdd n)) (fun i => (hpdef i).preimage_comp (Fin.castAdd n))
    (fun a => hpick (Bounded.paramPart a)) ρ

@[simp]
private theorem literalPullMap_paramCases_append {I : Type} [Finite I] {m : ℕ} (i₀ : I)
    (σ : (Fin k → VF M) → I)
    (hσ : ∀ i, (S.C.base : Set M).Definable LRV (vfValues '' {a | σ a = i}))
    (ρ : I → Bounded.PullMap (S.C.base : Set M) (k + n) m)
    (a : Fin k → VF M) (x : Fin n → VF M) :
    (literalPullMap_paramCases i₀ σ hσ ρ).θ (Fin.append a x) =
      (ρ (σ a)).θ (Fin.append a x) := by
  change (ρ (σ (Bounded.paramPart (Fin.append a x)))).θ (Fin.append a x) = _
  rw [Bounded.paramPart_append]

end LiteralCases

section Pivot

variable {k : ℕ}

private def literalSupport (a : Fin k → VF M) : Finset (Fin k) :=
  Finset.univ.filter fun i => a i ≠ 0

private theorem literal_mem_support (a : Fin k → VF M) (i : Fin k) :
    i ∈ literalSupport a ↔ a i ≠ 0 := by
  simp [literalSupport]

/-- The first nonzero coefficient index, with a fixed choice for the zero tuple. -/
private def literalPivot (b₀ : Fin k) (a : Fin k → VF M) : Fin k :=
  if h : (literalSupport a).Nonempty then (literalSupport a).min' h else b₀

private theorem literalPivot_ne_zero (b₀ : Fin k) (a : Fin k → VF M)
    (ha : ∃ i, a i ≠ 0) : a (literalPivot b₀ a) ≠ 0 := by
  obtain ⟨i, hi⟩ := ha
  have h : (literalSupport a).Nonempty := ⟨i, (literal_mem_support a i).mpr hi⟩
  rw [literalPivot, dite_eq_left h]
  exact (literal_mem_support a _).mp (Finset.min'_mem _ _)

private theorem literalPivot_eq_iff (b₀ b : Fin k) (a : Fin k → VF M) :
    literalPivot b₀ a = b ↔
      (a b ≠ 0 ∧ ∀ i, i < b → a i = 0) ∨ (b₀ = b ∧ ∀ i, a i = 0) := by
  classical
  unfold literalPivot
  by_cases h : (literalSupport a).Nonempty
  · rw [dite_eq_left h, Finset.min'_eq_iff, literal_mem_support]
    obtain ⟨i, hi⟩ := h
    have hz : ¬ (∀ j, a j = 0) := fun hz => (literal_mem_support a i).mp hi (hz i)
    simp only [hz, and_false, or_false]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hle j hj
      by_contra hne
      exact (not_le_of_gt hj) (hle j ((literal_mem_support a j).mpr hne))
    · intro hz j hj
      exact le_of_not_gt (fun hjb => (literal_mem_support a j).mp hj (hz j hjb))
  · have hz (i : Fin k) : a i = 0 := by
      by_contra hi
      exact h ⟨i, (literal_mem_support a i).mpr hi⟩
    simp [h, hz]

/-- The coefficients with a specified first nonzero index form a definable stratum. -/
private theorem literalPivot_definable (S : Setting M) (b₀ b : Fin k) :
    (S.C.base : Set M).Definable LRV (vfValues '' {a | literalPivot b₀ a = b}) := by
  let E (i : Fin k) : Set (Fin k → M) := {z | z i = (0 : VF M).val}
  have hE (i : Fin k) : (S.C.base : Set M).Definable LRV (E i) :=
    (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ S.zero_mem_base)
  let L (i : Fin k) : Set (Fin k → M) := if i < b then E i else Set.univ
  have hL (i : Fin k) : (S.C.base : Set M).Definable LRV (L i) := by
    by_cases hi : i < b
    · simpa only [L, ite_eq_left hi] using hE i
    · simpa only [L, ite_eq_right hi] using (Set.definable_univ :
        (S.C.base : Set M).Definable LRV (Set.univ : Set (Fin k → M)))
  let O : Set (Fin k → M) := if b₀ = b then ⋂ i, E i else ∅
  have hO : (S.C.base : Set M).Definable LRV O := by
    by_cases hb : b₀ = b
    · simpa only [O, ite_eq_left hb] using Set.definable_iInter_of_finite hE
    · simpa only [O, ite_eq_right hb] using (Set.definable_empty :
        (S.C.base : Set M).Definable LRV (∅ : Set (Fin k → M)))
  have hmem (a : Fin k → VF M) :
      vfValues a ∈ ((E b)ᶜ ∩ ⋂ i, L i) ∪ O ↔ literalPivot b₀ a = b := by
    have hzero (i : Fin k) : vfValues a ∈ E i ↔ a i = 0 :=
      ⟨Subtype.ext, congrArg Subtype.val⟩
    have hLmem : (∀ i, vfValues a ∈ L i) ↔ ∀ i, i < b → a i = 0 := by
      constructor
      · intro h i hi
        exact (hzero i).mp (by simpa only [L, ite_eq_left hi] using h i)
      · intro h i
        by_cases hi : i < b
        · simpa only [L, ite_eq_left hi] using (hzero i).mpr (h i hi)
        · simp [L, hi]
    have hOmem : vfValues a ∈ O ↔ b₀ = b ∧ ∀ i, a i = 0 := by
      by_cases hb : b₀ = b <;> simp [O, hb, hzero]
    rw [literalPivot_eq_iff]
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter,
      hzero, hLmem, hOmem]
  convert (SpecialTransformations.Section8.vfRawUniverse_definable (S.C.base : Set M) k).inter
    (((hE b).compl.inter (Set.definable_iInter_of_finite hL)).union hO) using 1
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i => (a i).property, (hmem a).mpr ha⟩
  · rintro ⟨hz, h⟩
    let a : Fin k → VF M := fun i => ⟨z i, hz i⟩
    exact ⟨a, (hmem a).mp h, rfl⟩

end Pivot

section FourierHelpers

variable {k n : ℕ}

private theorem literal_jointDef_compl {S : Setting M}
    {Z : (Fin k → VF M) → Set (Fin n → VF M)} (hZ : JointDef S Z) :
    JointDef S (fun c => (Z c)ᶜ) := by
  have hdom : jointDom (fun c => (Z c)ᶜ) = (jointDom Z)ᶜ := rfl
  unfold JointDef at hZ ⊢
  rw [hdom, Set.compl_eq_univ_sdiff, Set.image_sdiff vfValues_injective, vfValues_image_univ']
  exact (SpecialTransformations.Section8.vfRawUniverse_definable _ _).sdiff hZ

private theorem literal_coordinateZero_jointDef (S : Setting M) :
    JointDef S (fun _ : Fin k → VF M => {x : Fin n → VF M | ∃ i, x i = 0}) := by
  have hzero := Set.definable_iUnion_of_finite (L := LRV) (A := (S.C.base : Set M))
    (f := fun i : Fin n => {z : Fin (k + n) → M | z (Fin.natAdd k i) = (0 : VF M).val})
    (fun _ => (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ S.zero_mem_base))
  unfold JointDef
  convert (SpecialTransformations.Section8.vfRawUniverse_definable (S.C.base : Set M) (k + n)).inter
    hzero using 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := hp
    exact ⟨fun j => (p j).property, i, congrArg Subtype.val hi⟩
  · rintro ⟨hz, i, hi⟩
    exact ⟨fun j => ⟨z j, hz j⟩, ⟨i, Subtype.ext hi⟩, rfl⟩

private theorem literal_exists_jointDensity_on {S : Setting M}
    {D : ∀ c : Fin k → VF M, Dist (ext0 S c) n}
    {V : (Fin k → VF M) → Set (Fin n → VF M)}
    (hD : JointSlices S D) (K : ∀ c, (D c).Stab) (hK : ∀ c, (K c).V = V c)
    (hV : JointDef S V) (ρ : Bounded.PullMap (S.C.base : Set M) (k + n) 1)
    (hρ : ∀ c x, x ∈ (K c).V → ρ.θ (Fin.append c x) 0 ≠ 0 ∧
      ((K c).p x).val ≤ vfValue (ρ.θ (Fin.append c x) 0)) :
    ∃ f : ∀ c, LocIntFn (ext0 S c) (V c),
      JointDensity S V f ∧ ∀ c, (f c).LocallyConstant ∧ (f c).Represents (D c) := by
  have hKV : (fun c => (K c).V) = V := funext hK
  subst V
  exact hD.exists_jointDensity K hV ρ hρ

section ReindexedRadius

variable {l : ℕ}

private def literal_radiusExpr : Bounded.VExpr 2 :=
  .ite (.inv (.var 1)) (.var 0) (.var 0) (.inv (.var 1))

private def literal_reindexedRadiusMap
    (S : Setting M) (m : Fin k → (Fin 1 →₀ ℕ)) (σ : Fin k → Fin l) :
    Bounded.PullMap (S.C.base : Set M) (l + 1) 1 where
  θ a _ := minPt (a (Fin.natAdd l (0 : Fin 1)))
    ((coeffLeadingRadiusMap S m).θ (a ∘ Fin.castAdd 1 ∘ σ) 0)⁻¹
  codes z _ := literal_radiusExpr.code
    ![z (Fin.natAdd l (0 : Fin 1)), (coeffLeadingRadiusMap S m).codes (z ∘ Fin.castAdd 1 ∘ σ) 0]
  codes_def _ := by
    apply (literal_radiusExpr.code_definable _).comp
    intro i
    fin_cases i
    · exact Set.DefinableFun.proj LRV
    · exact ((coeffLeadingRadiusMap S m).codes_def 0).comp (fun _ => Set.DefinableFun.proj LRV)
  codes_eq a := by
    funext i
    change literal_radiusExpr.code
      ![(a (Fin.natAdd l (0 : Fin 1))).val, (coeffLeadingRadiusMap S m).codes
        (vfValues (a ∘ Fin.castAdd 1 ∘ σ)) 0] = _
    rw [(coeffLeadingRadiusMap S m).codes_eq]
    let x := a (Fin.natAdd l (0 : Fin 1))
    let q := (coeffLeadingRadiusMap S m).θ (a ∘ Fin.castAdd 1 ∘ σ) 0
    have h := literal_radiusExpr.code_vfValues (![x, q] : Fin 2 → VF M)
    have hinput : vfValues (![x, q] : Fin 2 → VF M) = ![x.val, q.val] := by
      funext j
      fin_cases j <;> rfl
    rw [hinput] at h
    change literal_radiusExpr.code ![x.val, q.val] = (minPt x q⁻¹).val
    rw [h]
    simp only [literal_radiusExpr, Bounded.VExpr.eval, Matrix.cons_val_zero,
      Matrix.cons_val_one, minPt,
      DiamondIntegral.Section7.Lemma720.vfValue_le_iff modelValued_compatible]

private theorem literal_reindexedRadiusMap_append
    (S : Setting M) (m : Fin k → (Fin 1 →₀ ℕ)) (σ : Fin k → Fin l)
    (p : Fin l → VF M) (x : Fin 1 → VF M) :
    (literal_reindexedRadiusMap S m σ).θ (Fin.append p x) 0 =
      minPt (x 0) ((coeffLeadingRadiusMap S m).θ (p ∘ σ) 0)⁻¹ := by
  change minPt (Fin.append p x (Fin.natAdd l (0 : Fin 1)))
    ((coeffLeadingRadiusMap S m).θ (Fin.append p x ∘ Fin.castAdd 1 ∘ σ) 0)⁻¹ = _
  rw [Fin.append_right, show Fin.append p x ∘ Fin.castAdd 1 ∘ σ = p ∘ σ from
    funext (fun i => Fin.append_left p x (σ i))]

/-- The unary Fourier stabilization radius remains definable when the
coefficients are coordinates of a larger parameter tuple. -/
private theorem literal_reindexed_stab_radius
    (S : Setting M) (m : Fin k → (Fin 1 →₀ ℕ)) (σ : Fin k → Fin l)
    (J : JointTube S (fun p => coeffPoly m (p ∘ σ))) :
    ∃ (K : ∀ p, (fourierDist (J.dist (coeff_reindex_over S m σ) p)).Stab)
      (ρ : Bounded.PullMap (S.C.base : Set M) (l + 1) 1),
      (∀ p, (K p).V = {x : Fin 1 → VF M | x 0 ≠ 0}) ∧
      ∀ p x, x ∈ (K p).V → ρ.θ (Fin.append p x) 0 ≠ 0 ∧
        ((K p).p x).val ≤ vfValue (ρ.θ (Fin.append p x) 0) := by
  have hfibre : ∀ p, ∃ K : (fourierDist (J.dist (coeff_reindex_over S m σ) p)).Stab,
      K.V = {x : Fin 1 → VF M | x 0 ≠ 0} ∧
      ∀ x ∈ K.V, (K.p x).val ≤ vfValue
        (minPt (x 0) ((coeffLeadingRadiusMap S m).θ (p ∘ σ) 0)⁻¹) := by
    intro p
    by_cases hG : coeffPoly m (p ∘ σ) = 0
    · have hone : (1 : VF M)⁻¹ = 1 := inv_one
      rw [coeffLeadingRadiusMap_zero S m (p ∘ σ) hG, hone]
      exact (J.fibre p).oneVar_fourier_stab_zero_radius (coeff_reindex_over S m σ p) hG
    · obtain ⟨hq, hqS, hq1, hqr, _⟩ := coeffLeadingRadiusMap_spec S m (p ∘ σ)
      have hsub := reduce_extendVF_le S (ext0 S p) (p ∘ σ) (base_subset_ext0 S p)
        (fun i => coord_mem_ext0 (S := S) p (σ i))
      exact (J.fibre p).oneVar_fourier_stab_radius (coeff_reindex_over S m σ p)
        hG _ hq (hsub hqS) hq1 hqr
  choose K hK using hfibre
  refine ⟨K, literal_reindexedRadiusMap S m σ, fun p => (hK p).1, ?_⟩
  intro p x hx
  rw [literal_reindexedRadiusMap_append]
  have hx₀ : x 0 ≠ 0 := (Set.ext_iff.mp (hK p).1 x).mp hx
  exact ⟨minPt_ne_zero hx₀ (inv_ne_zero (coeffLeadingRadiusMap_spec S m (p ∘ σ)).1),
    (hK p).2 x hx⟩

end ReindexedRadius

section

variable {S : Setting M}

local notation "Pt" n => (Fin n → VF M)
local notation "Poly" n => MvPolynomial (Fin n) (VF M)
private abbrev literal_sepBase (T : Setting M) : Set M := T.C.base

private theorem literal_eval_separatedPoly (c : VF M) (G : Fin n → Poly 1) (x : Pt n) :
    MvPolynomial.eval x (separatedPoly c G) =
      c * ∏ i, MvPolynomial.eval (fun _ : Fin 1 => x i) (G i) := by
  simp only [separatedPoly, MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_C,
    MvPolynomial.eval_rename, Function.comp_def]
  rfl

omit [M ⊨ Axioms.ACVF] in
private theorem literal_unary_from_coord (x : Pt 1) : (fun _ : Fin 1 => x 0) = x :=
  funext fun i => congrArg x (Subsingleton.elim 0 i)

private theorem literal_separated_one_ne_zero : (1 : VF M) ≠ 0 := by
  intro h
  have hv := congrArg (fun a : VF M => Valued.v a) h
  rw [map_one, map_zero] at hv
  exact one_ne_zero hv

private theorem literal_mem_of_indicator_const {T : Setting M} {U : Set (Pt n)} {I : IFn T n}
    (hI : ∀ x, valueKCC I x = if x ∈ U then 1 else 0) {r : VF M} (hconst : ConstAt r I)
    {x y : Pt n} (hx : x ∈ U) (hxy : y ∈ ballV x r) : y ∈ U := by
  by_contra hy
  let V := ext0 T (Fin.append y x)
  have hTV : literal_sepBase T ⊆ literal_sepBase V := base_subset_ext0 T (Fin.append y x)
  have hV := coord_mem_ext0 (S := T) (Fin.append y x)
  have hxV : ∀ i, (x i).val ∈ literal_sepBase V := append_mem_right hV
  have hyV : ∀ i, (y i).val ∈ literal_sepBase V := append_mem_left hV
  have h := hconst V hTV y x hyV hxV hxy
  rw [valAt_ifnBc_of_zero hTV (by rw [hI, ite_eq_right hy]) hyV,
    valAt_ifnBc_of_one hTV (by rw [hI, ite_eq_left hx]) hxV] at h
  let := kcc_nontrivial V
  exact zero_ne_one h

/-- A unary distribution agreeing with the absolute polynomial has the same
value as the unary polynomial distribution on any ball disjoint from the zero set. -/
private theorem literal_ball_eq_oneVarDist {D : Dist S 1} {G : Poly 1} {hG : OverBase S G}
    (hD : D.AgreesWithAbsPoly G hG) (hG0 : G ≠ 0)
    (T : Setting M) (hST : literal_sepBase S ⊆ literal_sepBase T) (a : Pt 1)
    (ha : ∀ i, (a i).val ∈ literal_sepBase T)
    (r e : VF M) (hr : r ≠ 0) (he : e ≠ 0) (hrT : r.val ∈ literal_sepBase T) (heT : e.val ∈ literal_sepBase T)
    (hae : InBox e a) (hfree : ∀ x ∈ ballV a r, MvPolynomial.eval x G ≠ 0) :
    D.val T hST a ha r hr hrT e he heT =
      (oneVarDist G hG hG0).val T hST a ha r hr hrT e he heT := by
  obtain ⟨E, hE, hET, haE, hrE⟩ := exists_box_pt T a ha r hr hrT
  have hdef : (literal_sepBase T).Definable LRV (vfValues '' ballV a r) := by
    rw [ballV_eq a hr]
    exact vfBall_definable a ha (T.finiteValue_named_of_mem r hr hrT)
  have hcl : IsClopen (ballV a r) := by
    refine ⟨isClosed_ballV a r hr, ?_⟩
    rw [ballV_eq a hr]
    exact vfBall_isOpen modelValued_compatible a _
  have hb : ∃ γ : Gamma M, ∀ x ∈ ballV a r, ∀ i, γ.val ≤ vfValue (x i) :=
    ⟨finiteValue E hE, fun _ hx i => gamma_le_vfValue_of_v_le hE (inBox_of_ballV haE hrE hx i)⟩
  have hi : clopenIndicator T _ hdef hcl hb = indBall T a r hr ha hrT := by
    apply ifn_ext
    intro x
    rw [valueKCC_clopenIndicator]
    by_cases hx : x ∈ ballV a r
    · rw [ite_eq_left hx, valueKCC_indBall_mem _ _ _ _ _ _ hx]
    · rw [ite_eq_right hx, valueKCC_indBall_not_mem _ _ _ _ _ _ hx]
  let f := absPolyIFn S T hST G hG _ hdef hcl hb hfree
  have hf := valueKCC_absPolyIFn S T hST G hG _ hdef hcl hb hfree
  let D' := oneVarDist G hG hG0
  change _ = D'.val T hST a ha r hr hrT e he heT
  rw [D.val_indep T hST a ha r r hr hr hrT hrT rfl e E he hE heT hET hae haE,
    D'.val_indep T hST a ha r r hr hr hrT hrT rfl e E he hE heT hET hae haE,
    ← D.funct_indBall T hST a ha r hr hrT E hE hET haE hrE,
    ← D'.funct_indBall T hST a ha r hr hrT E hE hET haE hrE, ← hi]
  exact (hD T hST _ hdef hcl hb f hf).trans
    (oneVarDist_agree_of_values G hG hG0 T hST _ hdef hcl hb f hf).symm

private theorem literal_separated_factor_ball (c : VF M) (G : Fin n → Poly 1) (a : Pt n)
    (r : VF M) (hr : r ≠ 0) (hfree : ∀ x ∈ ballV a r, MvPolynomial.eval x (separatedPoly c G) ≠ 0)
    (i : Fin n) (z : Pt 1) (hz : z ∈ ballV (fun _ : Fin 1 => a i) r) :
    MvPolynomial.eval z (G i) ≠ 0 := by
  intro hzero
  let x := Function.update a i (z 0)
  have hx : x ∈ ballV a r := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [x, Function.update_self] using hz 0
    · change Valued.v (Function.update a i (z 0) j - a j) < Valued.v r
      rw [Function.update_of_ne hji, sub_self, map_zero]
      exact v_pos hr
  have hzi : MvPolynomial.eval (fun _ : Fin 1 => x i) (G i) = 0 := by
    simpa only [x, Function.update_self, literal_unary_from_coord] using hzero
  apply hfree x hx
  rw [literal_eval_separatedPoly, Finset.prod_eq_zero (Finset.mem_univ i) hzi]
  exact mul_zero c

set_option maxHeartbeats 1000000 in
/-- The scaled tensor of unary distributions agreeing with their absolute
polynomials agrees with the absolute separated polynomial. -/
private theorem literal_tensor_agrees (c : VF M) (hc : c ≠ 0)
    (hcS : c.val ∈ literal_sepBase S) (G : Fin n → Poly 1)
    (hG : ∀ i, OverBase S (G i)) (hG0 : ∀ i, G i ≠ 0)
    (D : Fin n → Dist S 1) (hD : ∀ i, (D i).AgreesWithAbsPoly (G i) (hG i))
    (hProd : OverBase S (separatedPoly c G)) :
    ((iteratedTensorDist D).kccSmul (toKCC S (S.jac c hc hcS))).AgreesWithAbsPoly
      (separatedPoly c G) hProd := by
  intro T hST U hU hUcl hUb f hf
  have hU0 := absPolyIFn_converse T (separatedPoly c G) (fun d => hST (hProd d))
    (literalSeparatedNeZero c hc G hG0) hUcl.isOpen f hf
  let I := clopenIndicator T U hU hUcl hUb
  let E := (iteratedTensorDist D).kccSmul (toKCC S (S.jac c hc hcS))
  let E' := separatedDist c hc hcS G hG hG0
  change E.funct T hST I = _
  refine Eq.trans ?_ (separatedDist_agree_of_values c hc hcS G hG hG0 T hST U hU hUcl hUb f hf)
  change E.funct T hST I = E'.funct T hST I
  obtain ⟨d⟩ := exists_sdata I
  have hs := Dist.suppIn_box d.supp
  rw [E.funct_eq T hST I d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁ hs d.const,
    E'.funct_eq T hST I d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁ hs d.const]
  unfold Dist.phi
  congr 2
  apply ifn_ext_valAt
  intro a
  let V := ext0 T a
  have hTV : literal_sepBase T ⊆ literal_sepBase V := base_subset_ext0 T a
  have ha : ∀ i, (a i).val ∈ literal_sepBase V := coord_mem_ext0 a
  rw [ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn]
  by_cases haU : a ∈ U
  · have hae : InBox d.e₁ a := by
      by_contra hnot
      have h := hs a hnot
      rw [valueKCC_clopenIndicator, ite_eq_left haU] at h
      let := kcc_nontrivial V
      exact one_ne_zero h
    congr 1
    rw [ifnBc_ifnBc, ifnBc_ifnBc]
    change E.val V (hST.trans hTV) a ha d.r d.hr0 (hTV d.hr) d.e₁ d.he₁0 (hTV d.he₁) =
      E'.val V (hST.trans hTV) a ha d.r d.hr0 (hTV d.hr) d.e₁ d.he₁0 (hTV d.he₁)
    dsimp only [E, E', separatedDist]
    rw [Dist.val_kccSmul, Dist.val_kccSmul,
      val_iteratedTensorDist _ V (hST.trans hTV) a ha d.r d.hr0 (hTV d.hr) d.e₁ d.he₁0 (hTV d.he₁) hae,
      val_iteratedTensorDist _ V (hST.trans hTV) a ha d.r d.hr0 (hTV d.hr) d.e₁ d.he₁0 (hTV d.he₁) hae]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact literal_ball_eq_oneVarDist (hD i) (hG0 i) V (hST.trans hTV) _ _ d.r d.e₁ d.hr0 d.he₁0
      (hTV d.hr) (hTV d.he₁) (fun _ => hae i)
      (literal_separated_factor_ball c G a d.r d.hr0 (fun x hx =>
        hU0 x (literal_mem_of_indicator_const
          (valueKCC_clopenIndicator U hU hUcl hUb) d.const haU hx)) i)
  · rw [valAt_ifnBc_of_zero hTV (by rw [valueKCC_clopenIndicator, ite_eq_right haU]) ha, zero_mul, zero_mul]

end

private theorem literal_coordinateProduct_zero (n : ℕ) :
    {x : Fin n → VF M | MvPolynomial.eval x (coordinateProduct n) = 0} = {x | ∃ i, x i = 0} := by
  ext x
  change MvPolynomial.eval x (coordinateProduct n) = 0 ↔ ∃ i, x i = 0
  simp only [coordinateProduct, MvPolynomial.eval_prod, MvPolynomial.eval_X]
  have h := Set.ext_iff.mp (separated_locus_eq_prod_ne_zero (M := M) (n := n)) x
  change (∀ i, x i ≠ 0) ↔ (∏ i, x i) ≠ 0 at h
  exact not_iff_not.mp (h.symm.trans not_exists.symm)

private theorem literal_coordinateProduct_zero_ne_univ (n : ℕ) :
    {x : Fin n → VF M | MvPolynomial.eval x (coordinateProduct n) = 0} ≠ Set.univ := by
  rw [literal_coordinateProduct_zero]
  intro h
  have hmem : (fun _ : Fin n => (1 : VF M)) ∈ {x : Fin n → VF M | ∃ i, x i = 0} :=
    h ▸ Set.mem_univ _
  obtain ⟨_, hi⟩ := hmem
  exact literal_separated_one_ne_zero hi

end FourierHelpers

section Separated

variable {k n : ℕ}

private theorem literal_agreement_congr {T : Setting M} {D : Dist T n}
    {P Q : MvPolynomial (Fin n) (VF M)} {hP : OverBase T P} {hQ : OverBase T Q}
    (h : P = Q) (hD : D.AgreesWithAbsPoly Q hQ) : D.AgreesWithAbsPoly P hP := by
  subst Q
  exact hD

private theorem literal_exists_pivot {n d : ℕ}
    (a : Fin ((d + 1) ^ n) → VF M) (h : coeffPoly (sepTemplate n d) a ≠ 0) :
    ∃ b, a b ≠ 0 := by
  by_contra! hz
  apply h
  unfold coeffPoly
  exact Finset.sum_eq_zero (fun b _ => by rw [hz b, map_zero])

/-- A fixed nonzero coefficient gives unary factors, joint slices, and a common Fourier radius map. -/
private theorem literal_branch (S : Setting M) (n d : ℕ) (b : Fin ((d + 1) ^ n)) :
    ∃ (D : ∀ a : Fin ((d + 1) ^ n) → VF M, Dist (ext0 S a) n)
      (K : ∀ a, (fourierDist (D a)).Stab)
      (ρ : Bounded.PullMap (S.C.base : Set M) (((d + 1) ^ n) + n) 1),
      JointSlices S D ∧
      (∀ a, (K a).V = {x : Fin n → VF M | ∀ i, x i ≠ 0}) ∧
      (∀ a x, x ∈ (K a).V → ρ.θ (Fin.append a x) 0 ≠ 0 ∧
        ((K a).p x).val ≤ vfValue (ρ.θ (Fin.append a x) 0)) ∧
      ∀ (a : Fin ((d + 1) ^ n) → VF M) (c : VF M) (G : Fin n → MvPolynomial (Fin 1) (VF M)),
        a b ≠ 0 → (∀ i, (G i).totalDegree ≤ d) →
        coeffPoly (sepTemplate n d) a = separatedPoly c G →
        (D a).AgreesWithAbsPoly (coeffPoly (sepTemplate n d) a) (coeffPoly_over S (sepTemplate n d) a) := by
  let m := literalUnaryTemplate d
  let σ (i : Fin n) := literalSliceIndex (n := n) (d := d) b i
  let H (a : Fin ((d + 1) ^ n) → VF M) (i : Fin n) := coeffPoly m (a ∘ σ i)
  let J (i : Fin n) : JointTube S (fun a => H a i) :=
    Classical.choice (exists_jointTube_comp S m (σ i))
  let U (i : Fin n) := (J i).dist (coeff_reindex_over S m (σ i))
  let φ := literal_scalarMap S n b
  have hφ := literal_scalarMap_nonzero S n b
  let s := literal_scale S φ hφ
  let D (a : Fin ((d + 1) ^ n) → VF M) := (iteratedTensorDist (fun i => U i a)).kccSmul (s a)
  have hU (i : Fin n) : JointSlices S (U i) :=
    (J i).jointSlices_coeff_reindex (σ i)
  have hD : JointSlices S D := (JointSlices.iteratedTensor hU).kccSmul_pullMap φ hφ
  have hRadius (i : Fin n) := literal_reindexed_stab_radius S m (σ i) (J i)
  choose K ρ hK hρ using hRadius
  obtain ⟨L, R, hL, _, hR⟩ := iteratedTensorDist_coeff_stab_radius S U s K ρ hK hρ
  refine ⟨D, L, R, hD, hL, hR, ?_⟩
  intro a c G hb hdeg heq
  obtain ⟨hH0, hrec⟩ := literalReconstruct a b hb c G hdeg heq
  have hEq : coeffPoly (sepTemplate n d) a = separatedPoly (φ.θ a 0) (H a) := by
    change _ = separatedPoly ((literal_scalarMap S n b).θ a 0) (H a)
    rw [literal_scalarMap_apply_of_ne_zero S n b a hb]
    exact hrec
  let hH (i : Fin n) := coeff_reindex_over S m (σ i) a
  have hProd : OverBase (ext0 S a) (separatedPoly (φ.θ a 0) (H a)) := by
    rw [← hEq]
    exact coeffPoly_over S (sepTemplate n d) a
  apply literal_agreement_congr hEq
  exact literal_tensor_agrees _ (hφ a) (literal_scale_mem φ a) _ hH hH0 (fun i => U i a)
    (fun i => ((J i).fibre a).agree_of_values (hH i) (hH0 i)) hProd

end Separated

/-- For a polynomial with separated factors of degree at most `d`, the renormalized
distribution and its locally constant Fourier density off the coordinate hyperplanes
are jointly definable in the coefficients of the product polynomial. -/
theorem questionC_separated_coeff_literal (S : Setting M) (n d : ℕ) :
    let Z : Set (Fin n → VF M) := {x | MvPolynomial.eval x (coordinateProduct n) = 0}
    Z = {x | ∃ i, x i = 0} ∧ Z ≠ Set.univ ∧
    ∃ (D : ∀ a : Fin ((d + 1) ^ n) → VF M, Dist (ext0 S a) n) (f : ∀ a, LocIntFn (ext0 S a) Zᶜ),
      JointSlices S D ∧ JointDensity S (fun _ => Zᶜ) f ∧
      ∀ (a : Fin ((d + 1) ^ n) → VF M) (c : VF M) (G : Fin n → MvPolynomial (Fin 1) (VF M)),
        c ≠ 0 → (∀ i, G i ≠ 0) → (∀ i, (G i).totalDegree ≤ d) →
        coeffPoly (sepTemplate n d) a = separatedPoly c G →
        (D a).AgreesWithAbsPoly (coeffPoly (sepTemplate n d) a) (coeffPoly_over S (sepTemplate n d) a) ∧
        (f a).LocallyConstant ∧ (f a).Represents (fourierDist (D a)) := by
  dsimp only
  let Z : Set (Fin n → VF M) := {x | MvPolynomial.eval x (coordinateProduct n) = 0}
  have hZ : Z = {x | ∃ i, x i = 0} := literal_coordinateProduct_zero n
  refine ⟨hZ, literal_coordinateProduct_zero_ne_univ n, ?_⟩
  let b₀ : Fin ((d + 1) ^ n) := ⟨0, pow_pos (Nat.succ_pos d) n⟩
  let pick (a : Fin ((d + 1) ^ n) → VF M) := literalPivot b₀ a
  have hpick := literalPivot_definable S b₀
  have hBranch (b : Fin ((d + 1) ^ n)) := literal_branch S n d b
  choose D K ρ hD hK hρ hAgree using hBranch
  let E (a : Fin ((d + 1) ^ n) → VF M) := D (pick a) a
  have hE : JointSlices S E := literalJointSlices_cases pick hpick D hD
  let L (a : Fin ((d + 1) ^ n) → VF M) : (fourierDist (E a)).Stab := K (pick a) a
  have hL (a : Fin ((d + 1) ^ n) → VF M) : (L a).V = Zᶜ := by
    change (K (pick a) a).V = Zᶜ
    rw [hK, hZ]
    exact Set.ext fun _ => not_exists.symm
  have hZdef : JointDef S (fun _ : Fin ((d + 1) ^ n) → VF M => Z) := by
    rw [hZ]
    exact literal_coordinateZero_jointDef S
  let R := literalPullMap_paramCases b₀ pick hpick ρ
  have hR (a : Fin ((d + 1) ^ n) → VF M) (x : Fin n → VF M) (hx : x ∈ (L a).V) :
      R.θ (Fin.append a x) 0 ≠ 0 ∧ ((L a).p x).val ≤ vfValue (R.θ (Fin.append a x) 0) := by
    simpa only [R, literalPullMap_paramCases_append] using hρ (pick a) a x hx
  obtain ⟨f, hf, hF⟩ := literal_exists_jointDensity_on hE.fourier L hL
    (literal_jointDef_compl hZdef) R hR
  refine ⟨E, f, hE, hf, fun a c G hc hG hdeg heq => ⟨?_, hF a⟩⟩
  have ha : coeffPoly (sepTemplate n d) a ≠ 0 := by
    rw [heq]
    exact literalSeparatedNeZero c hc G hG
  have hb : a (pick a) ≠ 0 := literalPivot_ne_zero b₀ a (literal_exists_pivot a ha)
  exact hAgree (pick a) a c G hb hdeg heq

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.sepTemplate
#print axioms FourierSection5.Bdd.sepTemplate_injective
#print axioms FourierSection5.Bdd.coeff_sepTemplate
#print axioms FourierSection5.Bdd.questionC_separated_coeff_literal
