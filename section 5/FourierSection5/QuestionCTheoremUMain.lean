import FourierSection5.QuestionCTheoremU
import FourierSection5.QuestionCStabInf
import FourierSection5.QuestionCFourierUniform

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {n : ℕ}

private theorem radiusGraph_definable {V : Set (Fin n → VF M)}
    (e : V → {q : VF M // q ≠ 0})
    (he : (S.C.base : Set M).Definable LRV
      (Set.range fun x : V => Fin.snoc (vfValues x.val) (e x).val.val))
    (ρ : (Fin n → VF M) → Gamma M)
    (hρ : ∀ x : V, ρ x.val = finiteValue (e x).val (e x).property) :
    (S.C.base : Set M).Definable LRV (vfGammaGraph V ρ) := by
  let coords : Fin (n + 1) → (Fin n ⊕ Fin 1) ⊕ Fin 1 :=
    Fin.snoc (fun i => Sum.inl (Sum.inl i)) (Sum.inr 0)
  let rvCoord (z : (Fin n ⊕ Fin 1) ⊕ Fin 1 → M) := z (.inl (.inr 0))
  let radiusCoord (z : (Fin n ⊕ Fin 1) ⊕ Fin 1 → M) := z (.inr 0)
  have hrv : (S.C.base : Set M).DefinableFun LRV rvCoord := Set.DefinableFun.proj LRV
  have hr := rv_scalarCode_definable
    (show (S.C.base : Set M).DefinableFun LRV radiusCoord from Set.DefinableFun.proj LRV)
  have hNZ := (GammaParameters.nonzero_rv_definable (S.C.base : Set M)).preimage_comp
    (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
  have hgraph := ((he.preimage_comp coords).inter
    ((rvCode_compare_definable hrv hr).inter (rvCode_compare_definable hr hrv))).exists_of_finite
  have hcompare (x : V) {t : M} (ht : GammaParameters.NonzeroRV t) :
      GammaParameters.codeValue t = ρ x.val ↔
        iLe t (iRv (e x).val.val) ∧ iLe (iRv (e x).val.val) t := by
    have hrNZ : GammaParameters.NonzeroRV (iRv (e x).val.val) :=
      ⟨(rv M (e x).val).property,
        fun h => (e x).property ((rv_eq_zero_iff (e x).val).mp (Subtype.ext h))⟩
    rw [hρ x, ← codeValue_rv_finite (e x).val (e x).property, le_antisymm_iff,
      codeValue_le_iff_iLe _ _ ht hrNZ, codeValue_le_iff_iLe _ _ hrNZ ht]
  convert hNZ.inter hgraph using 1
  ext z
  change (GammaParameters.NonzeroRV (z (.inr 0)) ∧
    ∃ x ∈ V, vfValues x = z ∘ Sum.inl ∧ GammaParameters.codeValue (z (.inr 0)) = ρ x) ↔
    GammaParameters.NonzeroRV (z (.inr 0)) ∧ ∃ r : Fin 1 → M,
      (∃ x : V, Fin.snoc (vfValues x.val) (e x).val.val = Sum.elim z r ∘ coords) ∧
        (iLe (z (.inr 0)) (iRv (r 0)) ∧ iLe (iRv (r 0)) (z (.inr 0)))
  constructor
  · rintro ⟨ht, x, hx, hcoords, hvalue⟩
    let a : V := ⟨x, hx⟩
    refine ⟨ht, fun _ => (e a).val.val, ⟨a, ?_⟩, (hcompare a ht).mp hvalue⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [coords]
    · simpa [coords, a] using congrFun hcoords j
  · rintro ⟨ht, r, ⟨x, hx⟩, hle⟩
    have hradius : (e x).val.val = r 0 := by
      simpa [coords] using congrFun hx (Fin.last n)
    refine ⟨ht, x.val, x.property, funext fun i => ?_, (hcompare x ht).mpr ?_⟩
    · simpa [coords] using congrFun hx i.castSucc
    · simpa only [hradius] using hle

/-- Theorem U. CONDITIONAL on the named hypotheses Lemma U1 (LemmaU1) and Lemma 8.10 of specializing-HK (SpecHK.Lemma810), which are propositions taken as arguments, not axioms.

This gives, for uniform distributions, the data V and p of Lemma 5.6 (the open item after Lemma 5.6). -/
theorem theoremU (hU1 : LemmaU1 M) (h810 : SpecHK.Lemma810 M) (D : Dist S n) (hD : D.Uniform) :
    ∃ P : MvPolynomial (Fin n) (VF M), P ≠ 0 ∧ OverBase S P ∧
      ∃ K : D.Stab, K.V = {x | MvPolynomial.eval x P ≠ 0} := by
  classical
  obtain ⟨P, hP, hPS, e, he, hpair⟩ := theoremU_localConst_pairwise D hD (lemmaU1KR_of_iso hU1) h810
  let V : Set (Fin n → VF M) := {x | MvPolynomial.eval x P ≠ 0}
  let ρ (x : Fin n → VF M) : Gamma M :=
    if hx : x ∈ V then finiteValue (e ⟨x, hx⟩).val (e ⟨x, hx⟩).property else 1
  have hρ (x : V) : ρ x.val = finiteValue (e x).val (e x).property := dite_eq_left x.property
  have hgraph := radiusGraph_definable e he ρ hρ
  have hsub (x : Fin n → VF M) (hx : x ∈ V) : vfBall x (ρ x) ⊆ V := by
    rw [hρ (⟨x, hx⟩ : V)]
    exact (hpair ⟨x, hx⟩).1
  have hopen : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.mem_of_superset
      ((vfBall_isOpen modelValued_compatible x (ρ x)).mem_nhds (mem_vfBall_self x (ρ x)))
      (hsub x hx)
  have hlocal : D.LocalConstOn V ρ := by
    intro z hz T hST a b ha hb haz hbz c hc hcT hρc
    let x : V := ⟨z, hz⟩
    rw [hρ x] at haz hbz hρc
    have hcq := (finiteValue_le_iff _ _ _ _).mp hρc
    have heq := (hpair x).2 T hST a b ha hb haz hbz c c hc hc hcT hcT hcq hcq
    have hunit : toKCC T (oPow' T n c hc hcT) * toKCC T (cPow T n c hc hcT) = 1 := by
      rw [← map_mul, oPow'_mul_cPow, map_one]
    have hball := congrArg (fun k => toKCC T (oPow' T n c hc hcT) * k) heq
    simpa only [← mul_assoc, hunit, one_mul] using hball
  exact ⟨P, hP, hPS, Dist.Stab.ofLocalConst D V ρ (domain_definable hgraph) hopen hgraph hsub hlocal, rfl⟩

/-- Theorem U. CONDITIONAL on the named hypotheses Lemma U1 (LemmaU1) and Lemma 8.10 of specializing-HK (SpecHK.Lemma810), which are propositions taken as arguments, not axioms. -/
theorem theoremU_fourier (hU1 : LemmaU1 M) (h810 : SpecHK.Lemma810 M) (D : Dist S n)
    (hD : D.Uniform) :
    ∃ P : MvPolynomial (Fin n) (VF M), P ≠ 0 ∧ OverBase S P ∧
      ∃ K : (fourierDist D).Stab, K.V = {x | MvPolynomial.eval x P ≠ 0} :=
  theoremU hU1 h810 (fourierDist D) (fourierDist_uniform D hD)

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.theoremU
#print axioms FourierSection5.Bdd.theoremU_fourier
