import FourierSection5.QuestionCCoeffDefs

/-!
# Fourier stabilization for one-variable tube renormalization

The retraction tube lies in the coefficient-ratio box. Outside that box, the
renormalized distribution agrees with the regular distribution of the absolute
leading monomial. The Fourier transform has a locally constant density off zero.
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

namespace PolyTube

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

local notation "VF₁" => Fin 1 → VF M
local notation "Poly₁" => MvPolynomial (Fin 1) (VF M)

omit [M ⊨ Axioms.ACVF] in
private theorem coeff_oneVar_const_coord (x : VF₁) : (fun _ : Fin 1 => x 0) = x :=
  funext fun i => congrArg x (Subsingleton.elim 0 i)

/-- On each ball disjoint from the coefficient-ratio box, the tube-renormalized
distribution has the same value as the regular leading term. -/
theorem oneVar_val_eq_tail_of_disjoint {G : Poly₁}
    (R : PolyTube S G) (hG : OverBase S G) (hG0 : G ≠ 0)
    (q : VF M) (hq : q ≠ 0) (hqS : q.val ∈ (S.C.base : Set M))
    (hq1 : 1 ≤ Valued.v q)
    (hqr : ∀ j < (oneVarPolynomial G).natDegree, (oneVarPolynomial G).coeff j ≠ 0 →
      Valued.v ((oneVarPolynomial G).coeff j / (oneVarPolynomial G).leadingCoeff) ≤ Valued.v q)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : VF₁) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (hae : InBox e a) (hBq : ∀ x ∈ ballV a c, ¬ InBox q x) :
    (R.pieces hG).toDist.val T hST a ha c hc hcT e he heT =
      (oneVarDistTail G hG hG0 q hq hqS).dist.val T hST a ha c hc hcT e he heT := by
  have hroot (z : VF M) (hz : z ∈ oneVarRoots G) : InBox q (fun _ : Fin 1 => z) :=
    fun _ => oneVar_roots_mem_leadingBox G hG0 q hq1 hqr hz
  have hW (x : VF₁) (hx : x ∈ R.W) : InBox q x := by
    have hz : R.r x 0 ∈ oneVarRoots G := by
      change MvPolynomial.eval (fun _ : Fin 1 => R.r x 0) G = 0
      rw [coeff_oneVar_const_coord]
      exact R.lands x hx
    have hr : InBox q (R.r x) := by
      rw [← coeff_oneVar_const_coord (R.r x)]
      exact hroot _ hz
    intro i
    simpa only [sub_add_cancel] using
      Valuation.map_add_le Valued.v ((R.small x hx i).le.trans hq1) (hr i)
  have hfree : ∀ z ∈ oneVarRoots G, (fun _ : Fin 1 => z) ∉ ballV a c :=
    fun z hz hB => hBq _ hB (hroot z hz)
  obtain ⟨F, hF, hv, _, _⟩ := oneVarDist_val_cases G hG hG0 T hST a ha c e hc he hcT heT hae
  refine Eq.trans ?_ (oneVarDist_val_eq_tail_of_disjoint G hG hG0 q hq hqS hq1 hqr
    T hST a ha c hc hcT e he heT hae hBq)
  rw [R.val_pieces hG T hST a ha c e hc he hcT heT hae, hF]
  apply congrArg (integralIFn T 1)
  apply ifn_ext
  intro x
  have hhit : x ∉ R.hit (ballV a c) := fun hx =>
    hBq _ hx.2 (hW (R.r x) (R.fixes _ (R.lands x hx.1)).1)
  rw [R.valueKCC_testIFn, hv hfree, ite_eq_right hhit, sub_zero]
  by_cases hx : x ∈ ballV a c <;> simp [absPolyValue, hx]

/-- The difference between the tube-renormalized distribution and the regular
leading term is supported in the coefficient-ratio box. -/
theorem oneVar_decompose {G : Poly₁} (R : PolyTube S G) (hG : OverBase S G) (hG0 : G ≠ 0)
    (q : VF M) (hq : q ≠ 0) (hqS : q.val ∈ (S.C.base : Set M))
    (hq1 : 1 ≤ Valued.v q)
    (hqr : ∀ j < (oneVarPolynomial G).natDegree, (oneVarPolynomial G).coeff j ≠ 0 →
      Valued.v ((oneVarPolynomial G).coeff j / (oneVarPolynomial G).leadingCoeff) ≤ Valued.v q) :
    ∃ E : Dist S 1, (R.pieces hG).toDist = (oneVarDistTail G hG hG0 q hq hqS).dist + E ∧
      E.VanishOff q ∧ E.HasBoundedSupport := by
  let tail := (oneVarDistTail G hG hG0 q hq hqS).dist
  let E := (R.pieces hG).toDist + tail.kccSmul (-1)
  have hsplit : (R.pieces hG).toDist = tail + E := by
    apply Dist.ext_val
    intro T hST a ha c hc hcT e he heT _ _
    dsimp only [E]
    rw [Dist.val_add, Dist.val_add, Dist.val_kccSmul,
      (kccBc hST).map_neg (1 : KCC S), (kccBc hST).map_one, neg_one_mul,
      add_left_comm, add_neg_cancel, add_zero]
  have hE : E.VanishOff q := by
    apply Dist.vanishOff_of_val hq hqS
    intro T hST a ha c hc hcT e he heT hae _ _ hoff
    dsimp only [E, tail]
    rw [Dist.val_add, Dist.val_kccSmul,
      (kccBc hST).map_neg (1 : KCC S), (kccBc hST).map_one, neg_one_mul,
      R.oneVar_val_eq_tail_of_disjoint hG hG0 q hq hqS hq1 hqr T hST a ha c hc hcT e he heT hae
        (fun _ hx => not_inBox_of_offBox hoff hx), add_neg_cancel]
  exact ⟨E, hsplit, hE, S.valueOf q hq hqS, (E.supportIn_iff_vanishOff q hq).mpr hE⟩

/-- The Fourier transform of the one-variable tube-renormalized distribution
stabilizes on the punctured line. -/
theorem oneVar_fourier_stab {G : Poly₁} (R : PolyTube S G) (hG : OverBase S G) (hG0 : G ≠ 0) :
    ∃ K : (fourierDist (R.pieces hG).toDist).Stab, K.V = {x : VF₁ | x 0 ≠ 0} := by
  obtain ⟨q, hq, hqS, _, hq1, hqr⟩ := oneVarLeadingRadius_spec S G hG hG0
  obtain ⟨E, hsplit, hE, _⟩ := R.oneVar_decompose hG hG0 q hq hqS hq1 hqr
  let tail := oneVarDistTail G hG hG0 q hq hqS
  have htail : tail.UnitInvariant := oneVarTail_unitInvariant S _ _ _ _ q hq hqS
  let Ktail := Dist.Stab.ofUnary (fourierDist tail.dist) (finiteValue q hq)
    (S.finiteValue_named_of_mem q hq hqS) (fun T hST a b ha hb ha₀ hab c hc hcT => by
      have hv : Valued.v (b 0 - a 0) < Valued.v (a 0) :=
        (DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible (a 0) (b 0 - a 0)).mp
          ((le_max_left _ _).trans_lt hab)
      have heq := tail.fourierDist_ball_eq_of_sub_lt htail T hST (a 0) (b 0) c
        (ha 0) (hb 0) ha₀ hv hc hcT
      simpa only [coeff_oneVar_const_coord a, coeff_oneVar_const_coord b] using heq)
  let K := Ktail.add (fourierDist_stab_of_vanishOff E hq hqS hE)
  have hKV : K.V = {x | x 0 ≠ 0} := by
    change {x : VF₁ | x ≠ 0} ∩ Set.univ = _
    rw [Set.inter_univ]
    ext x
    change x ≠ 0 ↔ x 0 ≠ 0
    constructor
    · intro hx hx₀
      apply hx
      rw [← coeff_oneVar_const_coord x, hx₀]
      rfl
    · intro hx hx₀
      exact hx (congrFun hx₀ 0)
  rw [hsplit, fourierDist_add]
  exact ⟨K, hKV⟩

/-- The one-variable tube-renormalized distribution agrees with the absolute
polynomial, and its Fourier transform has a locally constant density off zero. -/
theorem questionC_oneVar_main {G : Poly₁} (R : PolyTube S G) (hG : OverBase S G) (hG0 : G ≠ 0) :
    (R.pieces hG).toDist.AgreesWithAbsPoly G hG ∧
      ∃ f : LocIntFn S {x : VF₁ | x 0 ≠ 0},
        f.LocallyConstant ∧ f.Represents (fourierDist (R.pieces hG).toDist) := by
  refine ⟨R.agree_of_values hG hG0, ?_⟩
  obtain ⟨K, hK⟩ := R.oneVar_fourier_stab hG hG0
  rw [← hK]
  exact K.toLocInt

end PolyTube

set_option pp.fullNames true

#print axioms PolyTube.oneVar_val_eq_tail_of_disjoint
#print axioms PolyTube.oneVar_decompose
#print axioms PolyTube.oneVar_fourier_stab
#print axioms PolyTube.questionC_oneVar_main

end FourierSection5.Bdd
