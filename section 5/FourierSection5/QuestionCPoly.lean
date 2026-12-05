import FourierSection5.BoundedLibrary
import FourierSection2.BoundedVFInv
import Section5.PolynomialPreparation
import «section 6».GammaFormMaps

/-!
# Polynomial valuations in Question C

Polynomials are `MvPolynomial (Fin n) (VF M)` with coefficients whose VF codes belong
to the base. The Taylor estimate uses the multiplicative valuation `Valued.v`.
The radius and boundedness statements use `vfValue`, in the paper's order.
On a bounded clopen set disjoint from the zeros, the form `v(G(x))` gives a
proper invariant VF object and its indicator gives an IFn.

For the converse, the zero polynomial gives the zero IFn on every set.
For a nonzero polynomial, openness suffices for the absence of zeros.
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

namespace FourierSection5.Bdd

variable {M : Type} [sM : LRV.Structure M] [M ⊨ Axioms.ACVF] {n : ℕ}

private theorem poly_vf_one_ne_zero : (1 : VF M) ≠ 0 := by
  intro h
  have hv := congrArg (fun x : VF M => Valued.v x) h
  rw [map_one, map_zero] at hv
  exact one_ne_zero hv

private theorem poly_vf_mul_ne_zero {a b : VF M} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  exact mul_ne_zero (Valued.v.ne_zero_iff.mpr ha) (Valued.v.ne_zero_iff.mpr hb) (by
    rw [← map_mul, h, map_zero])

section Taylor

open MvPolynomial

private theorem poly_taylor_factor {R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (P : MvPolynomial (Fin n) R) :
    ∃ Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) R, ∀ x h : Fin n → K,
      eval₂ φ (x + h) P - eval₂ φ x P =
        ∑ i, h i * eval₂ φ (Sum.elim x h) (Q i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨fun _ => 0, fun x h => by simp⟩
  | add P R hP hR =>
    obtain ⟨Q, hQ⟩ := hP
    obtain ⟨Q', hQ'⟩ := hR
    refine ⟨fun i => Q i + Q' i, fun x h => ?_⟩
    simp only [eval₂_add, mul_add, Finset.sum_add_distrib, ← hQ, ← hQ']
    ring
  | mul_X P j hP =>
    obtain ⟨Q, hQ⟩ := hP
    let A : MvPolynomial (Fin n ⊕ Fin n) R :=
      eval₂Hom C (fun i => X (Sum.inl i) + X (Sum.inr i)) P
    refine ⟨fun i => X (Sum.inl j) * Q i + if i = j then A else 0, fun x h => ?_⟩
    have hA : eval₂ φ (Sum.elim x h) A = eval₂ φ (x + h) P := by
      change eval₂Hom φ (Sum.elim x h)
        (eval₂Hom C (fun i => X (Sum.inl i) + X (Sum.inr i)) P) =
          eval₂Hom φ (x + h) P
      rw [map_eval₂Hom]
      simp
      rfl
    have hs : (∑ i : Fin n, h i * eval₂ φ (Sum.elim x h) (if i = j then A else 0)) =
        h j * eval₂ φ (x + h) P := by
      simp [apply_ite, hA]
    simp only [eval₂_mul, eval₂_X, Pi.add_apply, eval₂_add, Sum.elim_inl,
      mul_add, Finset.sum_add_distrib, hs]
    conv_rhs =>
      congr
      · enter [2, i]
        rw [← mul_left_comm]
    rw [← Finset.mul_sum, ← hQ]
    ring

private theorem poly_bound (S : Setting M) {σ : Type*}
    (P : MvPolynomial σ S.fieldBase.field)
    (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M)) :
    ∃ l : VF M, l ≠ 0 ∧ l.val ∈ (S.C.base : Set M) ∧
      ∀ x : σ → VF M, (∀ i, Valued.v (x i) ≤ Valued.v e) →
        Valued.v (eval₂ S.fieldBase.field.subtype x P) ≤ Valued.v l := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨maxPt (c : VF M) 1, ?_, maxPt_mem ((S.mem_fieldBase c).mp c.property) S.one_mem_base, ?_⟩
    · intro h
      have hle := le_maxPt_right (c : VF M) 1
      rw [h, map_zero, map_one] at hle
      exact (not_le_of_gt zero_lt_one) hle
    · intro x _
      rw [eval₂_C]
      exact le_maxPt_left (c : VF M) 1
  | add P Q hP hQ =>
    obtain ⟨a, ha, haS, hPa⟩ := hP
    obtain ⟨b, hb, hbS, hQb⟩ := hQ
    refine ⟨maxPt a b, maxPt_ne_zero ha hb, maxPt_mem haS hbS, fun x hx => ?_⟩
    rw [eval₂_add]
    exact Valuation.map_add_le _ ((hPa x hx).trans (le_maxPt_left a b))
      ((hQb x hx).trans (le_maxPt_right a b))
  | mul_X P i hP =>
    obtain ⟨a, ha, haS, hPa⟩ := hP
    have hae : (a * e).val ∈ (S.C.base : Set M) :=
      (S.mem_fieldBase _).mp (mul_mem ((S.mem_fieldBase _).mpr haS) ((S.mem_fieldBase _).mpr heS))
    refine ⟨a * e, poly_vf_mul_ne_zero ha he, hae, fun x hx => ?_⟩
    rw [eval₂_mul, eval₂_X, map_mul, map_mul]
    exact mul_le_mul' (hPa x hx) (hx i)

/-- A base-named Taylor bound on the box of radius `v(e)`. The supremum of an empty tuple
of differences is zero in the multiplicative valuation order. -/
theorem poly_taylor_bound (S : Setting M) (G : MvPolynomial (Fin n) (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M)) :
    ∃ l : VF M, l ≠ 0 ∧ l.val ∈ (S.C.base : Set M) ∧
      ∀ x y : Fin n → VF M, InBox e x → InBox e y →
        Valued.v (MvPolynomial.eval x G - MvPolynomial.eval y G) ≤
          Valued.v l * Finset.univ.sup (fun i => Valued.v (x i - y i)) := by
  classical
  let P : MvPolynomial (Fin n) S.fieldBase.field :=
    ∑ d ∈ G.support, monomial d ⟨G.coeff d, (S.mem_fieldBase _).mpr (hG d)⟩
  have hP : MvPolynomial.map S.fieldBase.field.subtype P = G := by
    simp only [P, map_sum, map_monomial]
    exact G.as_sum.symm
  obtain ⟨Q, hQ⟩ := poly_taylor_factor S.fieldBase.field.subtype P
  have hbounds := fun i => poly_bound S (Q i) e he heS
  choose a ha haS hb using hbounds
  obtain ⟨l, hl, hlS, hmax⟩ : ∃ l : VF M, l ≠ 0 ∧ l.val ∈ (S.C.base : Set M) ∧
      ∀ i, Valued.v (a i) ≤ Valued.v l := by
    suffices ∀ s : Finset (Fin n), ∃ l : VF M, l ≠ 0 ∧ l.val ∈ (S.C.base : Set M) ∧
        ∀ i ∈ s, Valued.v (a i) ≤ Valued.v l by
      obtain ⟨l, hl, hlS, hmax⟩ := this Finset.univ
      exact ⟨l, hl, hlS, fun i => hmax i (Finset.mem_univ _)⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, poly_vf_one_ne_zero, S.one_mem_base, by simp⟩
    | insert i s _ ih =>
      obtain ⟨l, hl, hlS, hmax⟩ := ih
      refine ⟨maxPt (a i) l, maxPt_ne_zero (ha i) hl, maxPt_mem (haS i) hlS, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_maxPt_left _ _
      · exact (hmax j hj).trans (le_maxPt_right _ _)
  refine ⟨l, hl, hlS, fun x y hx hy => ?_⟩
  have h := hQ y (x - y)
  rw [add_sub_cancel] at h
  rw [eval₂_eq_eval_map, hP, eval₂_eq_eval_map, hP] at h
  rw [h]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, mul_comm (Valued.v l)]
  refine mul_le_mul' (Finset.le_sup (f := fun j => Valued.v (x j - y j)) (Finset.mem_univ i))
    ((hb i _ ?_).trans (hmax i))
  intro j
  cases j with
  | inl j => exact hy j
  | inr j => exact Valuation.map_sub_le _ (hx j) (hy j)

end Taylor

private theorem poly_finiteValue_mul {a b : VF M} (ha : a ≠ 0) (hb : b ≠ 0) :
    finiteValue (a * b) (poly_vf_mul_ne_zero ha hb) = finiteValue a ha * finiteValue b hb :=
  Subtype.ext (vfValue_mul_eq a b)

private theorem poly_nonzero_rv {a : VF M} (ha : a ≠ 0) :
    GammaParameters.NonzeroRV (iRv a.val) :=
  ⟨(rv M a).property, fun h => ha ((rv_eq_zero_iff a).mp (Subtype.ext h))⟩

private theorem code_eq_finiteValue_iff {a : VF M} (ha : a ≠ 0) {t : M}
    (ht : GammaParameters.NonzeroRV t) :
    GammaParameters.codeValue t = finiteValue a ha ↔ iLe t (iRv a.val) ∧ iLe (iRv a.val) t := by
  rw [← codeValue_rv_finite a ha, le_antisymm_iff, codeValue_le_iff_iLe _ _ ht (poly_nonzero_rv ha),
    codeValue_le_iff_iLe _ _ (poly_nonzero_rv ha) ht]

private theorem finite_value_graph_definable {A : Set M} {U : Set (Fin n → VF M)}
    (hU : A.Definable LRV (vfValues '' U)) (F : (Fin n → VF M) → VF M)
    (p : (Fin n → VF M) → Gamma M)
    (h0 : ∀ x ∈ U, F x ≠ 0)
    (hp : ∀ x (hx : x ∈ U), p x = finiteValue (F x) (h0 x hx))
    (code : (Fin n ⊕ Fin 1 → M) → M) (hcode : A.DefinableFun LRV code)
    (hcodeVal : ∀ z x, vfValues x = z ∘ Sum.inl → code z = (F x).val) :
    A.Definable LRV (vfGammaGraph U p) := by
  have hrv := rv_scalarCode_definable hcode
  have hproj : A.DefinableFun LRV (fun z : Fin n ⊕ Fin 1 → M => z (.inr 0)) := Set.DefinableFun.proj LRV
  have hNZ : A.Definable LRV {z : Fin n ⊕ Fin 1 → M | GammaParameters.NonzeroRV (z (.inr 0))} :=
    (GammaParameters.nonzero_rv_definable A).preimage_comp Sum.inr
  convert (hNZ.inter (hU.preimage_comp Sum.inl)).inter
    ((rvCode_compare_definable hproj hrv).inter (rvCode_compare_definable hrv hproj)) using 1
  ext z
  constructor
  · rintro ⟨ht, x, hx, hval, hγ⟩
    refine ⟨⟨ht, x, hx, hval⟩, ?_⟩
    change iLe (z (.inr 0)) (iRv (code z)) ∧ iLe (iRv (code z)) (z (.inr 0))
    rw [hcodeVal z x hval]
    exact (code_eq_finiteValue_iff (h0 x hx) ht).mp (hγ.trans (hp x hx))
  · rintro ⟨⟨ht, x, hx, hval⟩, hle⟩
    refine ⟨ht, x, hx, hval, ?_⟩
    change iLe (z (.inr 0)) (iRv (code z)) ∧ iLe (iRv (code z)) (z (.inr 0)) at hle
    rw [hcodeVal z x hval] at hle
    exact ((code_eq_finiteValue_iff (h0 x hx) ht).mpr hle).trans (hp x hx).symm

/-- The finite valuation of a polynomial evaluation, with a default outside the nonvanishing locus. -/
def polyFiniteValue (G : MvPolynomial (Fin n) (VF M)) (x : Fin n → VF M) : Gamma M :=
  if h : MvPolynomial.eval x G ≠ 0 then finiteValue _ h else 1

theorem polyFiniteValue_graph_definable {T : Setting M} (G : MvPolynomial (Fin n) (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M))
    {U : Set (Fin n → VF M)} (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (h0 : ∀ x ∈ U, MvPolynomial.eval x G ≠ 0) :
    (T.C.base : Set M).Definable LRV (vfGammaGraph U (polyFiniteValue G)) := by
  have hcode := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 1) G hG
  change @Set.DefinableFun M LRV (@CanonicalStructure.normalize M sM) _ _
    (SpecialTransformations.Section5.mvPolynomialCode G) at hcode
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical T.hc] at hcode
  refine finite_value_graph_definable hU (fun x => MvPolynomial.eval x G) _ h0
    (fun x hx => dite_eq_left (h0 x hx)) _ hcode ?_
  exact fun z x hx => SpecialTransformations.Section5.mvPolynomialCode_eq G z x
    (fun i => (congrFun hx i).symm)

private theorem vfGammaGraph_max_one_definable {T : Setting M} {U : Set (Fin n → VF M)}
    (hU : (T.C.base : Set M).Definable LRV (vfValues '' U)) (F : (Fin n → VF M) → VF M)
    (q : (Fin n → VF M) → Gamma M)
    (h0 : ∀ x ∈ U, F x ≠ 0)
    (hq : ∀ x (hx : x ∈ U), q x = finiteValue (F x) (h0 x hx))
    (code : (Fin n ⊕ Fin 1 → M) → M) (hcode : (T.C.base : Set M).DefinableFun LRV code)
    (hcodeVal : ∀ z x, vfValues x = z ∘ Sum.inl → code z = (F x).val) :
    (T.C.base : Set M).Definable LRV (vfGammaGraph U (fun x => max 1 (q x))) := by
  let A : Set M := T.C.base
  have hgraph := finite_value_graph_definable hU F q h0 hq code hcode hcodeVal
  have hOneGraph := vfGammaGraph_const_definable hU (Bounded.gammaNamed_one T.hc A)
  have hRvOne : A.DefinableFun LRV (fun _ : Fin n ⊕ Fin 1 → M => iRv (1 : VF M).val) :=
    rv_scalarCode_definable (LRV.definableFun_const _ T.one_mem_base)
  have hLeOne := rvCode_compare_definable (rv_scalarCode_definable hcode) hRvOne
  have hOneLe := rvCode_compare_definable hRvOne
    (Set.DefinableFun.proj LRV : A.DefinableFun LRV (fun z : Fin n ⊕ Fin 1 → M => z (.inr 0)))
  have hOne0 : (1 : VF M) ≠ 0 := poly_vf_one_ne_zero
  have hOneVal : GammaParameters.codeValue (iRv (1 : VF M).val) = 1 :=
    (codeValue_rv_finite _ hOne0).trans (FourierSection3.Bdd.finiteValue_one' hOne0)
  have hQLe (z) (x) (hx : x ∈ U) (hval : vfValues x = z ∘ Sum.inl) :
      iLe (iRv (code z)) (iRv (1 : VF M).val) ↔ q x ≤ 1 := by
    rw [hcodeVal z x hval, hq x hx, ← codeValue_rv_finite (F x) (h0 x hx),
      ← hOneVal]
    exact (codeValue_le_iff_iLe _ _ (poly_nonzero_rv (h0 x hx)) (poly_nonzero_rv hOne0)).symm
  have hQGe (z : Fin n ⊕ Fin 1 → M) (ht : GammaParameters.NonzeroRV (z (.inr 0))) :
      iLe (iRv (1 : VF M).val) (z (.inr 0)) ↔ 1 ≤ GammaParameters.codeValue (z (.inr 0)) := by
    rw [← hOneVal]
    exact (codeValue_le_iff_iLe _ _ (poly_nonzero_rv hOne0) ht).symm
  convert (hOneGraph.inter hLeOne).union (hgraph.inter hOneLe) using 1
  ext z
  constructor
  · rintro ⟨ht, x, hx, hval, hγ⟩
    rcases le_total (q x) 1 with h | h
    · exact Or.inl ⟨⟨ht, x, hx, hval, hγ.trans (max_eq_left h)⟩, (hQLe z x hx hval).mpr h⟩
    · exact Or.inr ⟨⟨ht, x, hx, hval, hγ.trans (max_eq_right h)⟩,
        (hQGe z ht).mpr (h.trans_eq (hγ.trans (max_eq_right h)).symm)⟩
  · rintro (⟨⟨ht, x, hx, hval, hγ⟩, hle⟩ | ⟨⟨ht, x, hx, hval, hγ⟩, hge⟩)
    · exact ⟨ht, x, hx, hval, hγ.trans (max_eq_left ((hQLe z x hx hval).mp hle)).symm⟩
    · exact ⟨ht, x, hx, hval, hγ.trans (max_eq_right ((hQGe z ht).mp hge |>.trans_eq hγ)).symm⟩

private theorem exists_named_poly_box (T : Setting M) {U : Set (Fin n → VF M)}
    (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i)) :
    ∃ e : VF M, e ≠ 0 ∧ e.val ∈ (T.C.base : Set M) ∧ ∀ x ∈ U, InBox e x := by
  classical
  obtain ⟨B, hB⟩ := hUb
  have hcoord (i : Fin n) : ∃ β : Gamma M, Bounded.GammaNamed (T.C.base : Set M) β ∧
      ∀ x ∈ U, ∀ hx : x i ≠ 0, (β⁻¹ : Gamma M).val ≤ (finiteValue (x i) hx).val := by
    let V : Set (Fin n → VF M) := {x ∈ U | x i ≠ 0}
    let p (x : Fin n → VF M) := if hx : x i ≠ 0 then finiteValue ((x i)⁻¹) (inv_ne_zero hx) else 1
    have hV : (T.C.base : Set M).Definable LRV (vfValues '' V) := by
      have hzero : (T.C.base : Set M).DefinableFun LRV (fun _ : Fin n → M => (0 : VF M).val) :=
        LRV.definableFun_const _ T.zero_mem_base
      convert hU.inter ((Set.DefinableFun.proj LRV (i := i)).ofPred_eq hzero).compl using 1
      ext z
      constructor
      · rintro ⟨x, ⟨hx, hi⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun he => hi (Subtype.ext he)⟩
      · rintro ⟨⟨x, hx, rfl⟩, hi⟩
        exact ⟨x, ⟨hx, fun he => hi (congrArg Subtype.val he)⟩, rfl⟩
    have hgraph := finite_value_graph_definable hV (fun x => (x i)⁻¹) p
      (fun _ hx => inv_ne_zero hx.2) (fun _ hx => dite_eq_left hx.2)
      _ (Bounded.invCode_definableFun (T.C.base : Set M) (Sum.inl i : Fin n ⊕ Fin 1)) (by
        intro z x hz
        rw [← (show (x i).val = z (.inl i) from congrFun hz i)]
        exact Bounded.invCode_val (x i))
    by_cases hne : V.Nonempty
    · have hbound : BddAbove (p '' V) := by
        refine ⟨B⁻¹, ?_⟩
        rintro _ ⟨x, ⟨hx, hi⟩, rfl⟩
        change (if h : x i ≠ 0 then finiteValue ((x i)⁻¹) (inv_ne_zero h) else 1) ≤ B⁻¹
        rw [dite_eq_left hi, finiteValue_inv' _ hi, inv_le_inv_iff]
        exact hB x hx i
      obtain ⟨β, hβ, hB'⟩ := exists_named_bound T.C.model00 T.hc hgraph hne hbound
      refine ⟨β, hβ, fun x hx hi => ?_⟩
      have h := hB' x (show x ∈ V from ⟨hx, hi⟩)
      change (if h : x i ≠ 0 then finiteValue ((x i)⁻¹) (inv_ne_zero h) else 1) ≤ β at h
      rw [dite_eq_left hi, finiteValue_inv' _ hi, inv_le'] at h
      exact h
    · exact ⟨1, Bounded.gammaNamed_one T.hc _, fun x hx hi => (hne ⟨x, hx, hi⟩).elim⟩
  choose β hβ hβb using hcoord
  obtain ⟨Γ, hΓ, _, hΓβ⟩ := finite_named_gamma_bound T.hc β hβ
  obtain ⟨r, hr, hrT, _, hΓr⟩ := T.exists_point_above Γ hΓ
  refine ⟨r⁻¹, inv_ne_zero hr, T.inv_mem_base hrT, fun x hx i => ?_⟩
  by_cases hi : x i = 0
  · rw [hi, map_zero]; exact zero_le
  · apply (vle_iff r⁻¹ (x i)).mp
    change finiteValue r⁻¹ (inv_ne_zero hr) ≤ finiteValue (x i) hi
    rw [finiteValue_inv' _ hr]
    exact ((inv_le_inv_iff.mpr ((hΓβ i).trans (show Γ ≤ finiteValue r hr from hΓr.le))) :
      (finiteValue r hr)⁻¹ ≤ (β i)⁻¹).trans (show (β i)⁻¹ ≤ finiteValue (x i) hi from hβb i x hx hi)

/-- The finite valuations of a polynomial on a bounded clopen set avoiding the zeros are bounded,
and are constant on open polydiscs of a single radius named by a point of the base. -/
theorem poly_exists_uniform_radius (S T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (G : MvPolynomial (Fin n) (VF M)) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (U : Set (Fin n → VF M)) (hUdef : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUcl : IsClopen U) (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (hU0 : ∀ x ∈ U, MvPolynomial.eval x G ≠ 0) :
    (∃ B : Gamma M, ∀ x ∈ U, vfValue (MvPolynomial.eval x G) ≤ B.val) ∧
    ∃ (δ : VF M) (hδ : δ ≠ 0), δ.val ∈ (T.C.base : Set M) ∧
      ∀ x ∈ U, ∀ y ∈ vfBall x (finiteValue δ hδ),
        y ∈ U ∧ vfValue (MvPolynomial.eval y G) = vfValue (MvPolynomial.eval x G) := by
  by_cases hne : U.Nonempty
  · have hGT : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M) := fun d => hST (hG d)
    obtain ⟨e, he, heT, hbox⟩ := exists_named_poly_box T hUdef hUb
    obtain ⟨l, hl, hlT, htaylor⟩ := poly_taylor_bound T G hGT e he heT
    let L : Gamma M := finiteValue l hl
    let F (x : Fin n → VF M) : VF M := MvPolynomial.eval x G * l⁻¹
    have hF0 (x) (hx : x ∈ U) : F x ≠ 0 := poly_vf_mul_ne_zero (hU0 x hx) (inv_ne_zero hl)
    let q (x : Fin n → VF M) : Gamma M := if h : F x ≠ 0 then finiteValue _ h else 1
    -- In additive notation, the partition radius is max(0, v(G(x)) - v(l)).
    let p (x : Fin n → VF M) : Gamma M := max 1 (q x)
    have hq (x) (hx : x ∈ U) : q x = finiteValue (F x) (hF0 x hx) := dite_eq_left (hF0 x hx)
    have hq_mul (x) (hx : x ∈ U) : q x * L = finiteValue (MvPolynomial.eval x G) (hU0 x hx) := by
      rw [hq x hx]
      apply Subtype.ext
      change vfValue (MvPolynomial.eval x G * l⁻¹) * vfValue l = vfValue (MvPolynomial.eval x G)
      rw [vfValue_mul_eq, mul_assoc, vfValue_inv_mul hl, mul_one]
    have hcode := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 1) G hGT
    change @Set.DefinableFun M LRV (@CanonicalStructure.normalize M sM) _ _
      (SpecialTransformations.Section5.mvPolynomialCode G) at hcode
    rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical T.hc] at hcode
    have hFdef := scalarMulCode_definable hcode
      (LRV.definableFun_const _ (T.inv_mem_base hlT))
    have hpdef : (T.C.base : Set M).Definable LRV (vfGammaGraph U p) := by
      refine vfGammaGraph_max_one_definable hUdef F q hF0 hq _ hFdef ?_
      intro z x hx
      rw [SpecialTransformations.Section5.mvPolynomialCode_eq G z x (fun i => (congrFun hx i).symm)]
      rfl
    have hv (x) (hx : x ∈ U) (y) (hy : y ∈ U) (γ : Gamma M) (hγ : q x ≤ γ)
        (hxy : y ∈ vfBall x γ) :
        Valued.v (MvPolynomial.eval y G) = Valued.v (MvPolynomial.eval x G) := by
      let r := gPt γ
      have hr := gPt_ne γ
      have hvr : ∀ i, Valued.v (y i - x i) < Valued.v r := fun i =>
        (lt_gPt_iff γ _).mpr (hxy i)
      have hb : (⊥ : ModelValueGroup M) < Valued.v r := bot_le.trans_lt (v_pos hr)
      have hs := (Finset.sup_lt_iff hb).mpr (fun i (_ : i ∈ Finset.univ) => hvr i)
      have hvlt := (htaylor y x (hbox y hy) (hbox x hx)).trans_lt
        (mul_lt_mul_of_pos_left hs (v_pos hl))
      have hle : finiteValue (MvPolynomial.eval x G) (hU0 x hx) ≤
          finiteValue (l * r) (poly_vf_mul_ne_zero hl hr) := by
        rw [← hq_mul x hx, poly_finiteValue_mul hl hr, finiteValue_gPt]
        exact (mul_le_mul' hγ (le_refl L)).trans_eq (mul_comm _ _)
      apply v_eq_of_sub_lt
      rw [← map_mul] at hvlt
      exact hvlt.trans_le ((vle_iff _ _).mp hle)
    have hpart : IsOpenDiscPartition U p := by
      intro x hx y hy hxy
      have hvxy := hv x hx y hy (p x) (le_max_right _ _) hxy
      have hqxy : q y = q x := by
        apply mul_right_cancel (b := L)
        rw [hq_mul y hy, hq_mul x hx]
        exact (finiteValue_eq_iff _ _ (hU0 y hy) (hU0 x hx)).mpr hvxy
      change max 1 (q y) = max 1 (q x)
      rw [hqxy]
    have hpbound := (lemma_2_53_vf T.C.model00 T.hc T.C.uncountable T.C.saturated
      modelValued_compatible U hUdef hUcl.isClosed hUb p hpart hpdef).2
    obtain ⟨β, hβ, hpβ⟩ := exists_named_bound T.C.model00 T.hc hpdef hne hpbound
    refine ⟨⟨β * L, fun x hx => ?_⟩, ?_⟩
    · change finiteValue (MvPolynomial.eval x G) (hU0 x hx) ≤ β * L
      rw [← hq_mul x hx]
      exact mul_le_mul' ((le_max_right 1 (q x)).trans (hpβ x hx)) le_rfl
    obtain ⟨ρ, hρ, hUinv⟩ := clopen_has_named_invariant_radius T.C.model00 T.hc
      T.C.uncountable T.C.saturated modelValued_compatible U hUdef hUcl hUb
    obtain ⟨δ, hδ, hδT, _, hδval⟩ := T.exists_point_above (max β ρ) (gamma_max_named β ρ hβ hρ)
    have hβδ : β ≤ finiteValue δ hδ := (le_max_left _ _).trans hδval.le
    have hρδ : ρ ≤ finiteValue δ hδ := (le_max_right _ _).trans hδval.le
    refine ⟨δ, hδ, hδT, fun x hx y hxy => ?_⟩
    have hy : y ∈ U := (hUinv y x (fun i => (show ρ.val ≤ (finiteValue δ hδ).val from hρδ).trans_lt (hxy i))).mpr hx
    have heq := hv x hx y hy (finiteValue δ hδ) ((le_max_right 1 (q x)).trans ((hpβ x hx).trans hβδ)) hxy
    exact ⟨hy, le_antisymm ((vle_iff _ _).mpr heq.ge) ((vle_iff _ _).mpr heq.le)⟩
  · exact ⟨⟨1, fun x hx => (hne ⟨x, hx⟩).elim⟩,
      1, poly_vf_one_ne_zero, T.one_mem_base, fun x hx => (hne ⟨x, hx⟩).elim⟩

/-- Evaluating a polynomial over the base at a tuple from the base stays in the base. -/
theorem polyEval_mem_base (T : Setting M) (G : MvPolynomial (Fin n) (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M))
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    (MvPolynomial.eval x G).val ∈ (T.C.base : Set M) :=
  T.hdcl _ (MvPolynomial.eval_mem (s := vfDefinableClosureField (T.C.base : Set M))
    (fun d _ => definableClosureAt_of_mem (hG d) (G.coeff d).property)
    (fun i => definableClosureAt_of_mem (hx i) (x i).property))

/-- The class of the point with form `v(G(x))` on `U` at a nonroot, and zero elsewhere. -/
def absPolyValue (T : Setting M) (G : MvPolynomial (Fin n) (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M))
    (U : Set (Fin n → VF M)) (x : Fin n → VF M) : KCC (ext0 T x) :=
  if x ∈ U then
    if hz : MvPolynomial.eval x G ≠ 0 then
      toKCC (ext0 T x) ((ext0 T x).jac (MvPolynomial.eval x G) hz
        (polyEval_mem_base (ext0 T x) G (fun d => base_subset_ext0 T x (hG d)) x (coord_mem_ext0 x)))
    else 0
  else 0

section WeightedIndicator

variable {T : Setting M}

private theorem mixedGraph_noLabels {U : Set (Fin n → VF M)} {p : (Fin n → VF M) → Gamma M}
    (hp : (T.C.base : Set M).Definable LRV (vfGammaGraph U p)) :
    (T.C.base : Set M).Definable LRV
      (mixedGammaGraph {q : Mixed M n 0 | q.1 ∈ U} (fun q => p q.1)) := by
  have htuple (q : Mixed M n 0) : mixedTuple q = vfValues q.1 :=
    append_elim0 _ _
  convert hp using 1
  ext z
  change (_ ∧ ∃ q : Mixed M n 0, q.1 ∈ U ∧ mixedTuple q = z ∘ Sum.inl ∧ _) ↔ _
  constructor
  · rintro ⟨hz, q, hq, hqz, hpq⟩
    exact ⟨hz, q.1, hq, (htuple q).symm.trans hqz, hpq⟩
  · rintro ⟨hz, x, hx, hxz, hpx⟩
    exact ⟨hz, (x, Fin.elim0), hx, (htuple (x, Fin.elim0)).trans hxz, hpx⟩

private def absPolyCarrier (U : Set (Fin n → VF M))
    (hU : (T.C.base : Set M).Definable LRV (vfValues '' U)) :
    DefSet (rawMixedSpace (M := M) n 0) (T.C.base : Set M) :=
  ⟨{q | q.1 ∈ U}, Bounded.mixed_vf_definable hU⟩

private def polyFormObj (U : Set (Fin n → VF M))
    (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (p : (Fin n → VF M) → Gamma M)
    (hp : (T.C.base : Set M).Definable LRV (vfGammaGraph U p))
    (hr : ∃ (r : VF M) (hr0 : r ≠ 0), r.val ∈ (T.C.base : Set M) ∧
      ∀ x ∈ U, ∀ y ∈ vfBall x (finiteValue r hr0), y ∈ U ∧ p y = p x) :
    VFObject (M := M) (T.C.base : Set M) n where
  labels := 0
  carrier := absPolyCarrier U hU
  form := gammaFormMap (absPolyCarrier U hU) (fun q => p q.1) (mixedGraph_noLabels hp)
  proper := by
    obtain ⟨γ, hγ⟩ := hUb
    obtain ⟨r, hr0, hrT, hr⟩ := hr
    have hrNamed := T.finiteValue_named_of_mem r hr0 hrT
    exact ⟨(absPolyCarrier U hU).definable, ⟨γ, fun q hq i => hγ q.1 hq i⟩,
      ⟨1, fun _ _ i => i.elim0⟩,
      fun _ => ⟨fun _ => finiteValue r hr0, fun _ => hrNamed.mono Set.subset_union_left,
        fun x y hxy => ⟨fun hx => (hr x hx y hxy.symm).1, fun hy => (hr y hy x hxy).1⟩⟩⟩
  formCovariant := by
    obtain ⟨r, hr0, hrT, hr⟩ := hr
    exact fun _ => ⟨fun _ => finiteValue r hr0,
      fun _ => (T.finiteValue_named_of_mem r hr0 hrT).mono Set.subset_union_left,
      fun x y hx _ hxy => (hr x hx y hxy.symm).2.symm⟩
  finiteRV _ := Set.toFinite _

private theorem valueKCC_embIFn_base (f : T.Fun n) (x : Fin n → VF M) :
    valueKCC (embIFn T n f) x = toKCC (ext0 T x)
      (Bounded.baseChangeKRC T.hc (ModelValueGroup M) (adjoinPt_subset_ext0 T x)
        (Setting.Fun.value T f x)) := by
  let a : KR (ext0 T x) := Bounded.baseChangeKRC T.hc (ModelValueGroup M) (adjoinPt_subset_ext0 T x)
    (Setting.Fun.value T f x)
  have hslice : lastSlice T (prodFun T (mmFun T) f) x = a • mmFun (ext0 T x) := by
    refine lastSlice_eq_of_agr _ _ _ fun d => ?_
    rw [prodFun_value]
    erw [smul_value (S := ext0 T x) a (mmFun (ext0 T x)) d]
    by_cases hd : d 0 ∈ mmSet
    · rw [mmFun_value_mem d hd, mmFun_value_mem d hd, map_one, one_mul, mul_one]
      unfold Agr toPt
      rw [baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
      dsimp [a]
      rw [baseChangeKRC_baseChangeKRC]
    · rw [mmFun_value_not_mem d hd, mmFun_value_not_mem d hd, map_zero, zero_mul, mul_zero]
      exact Agr.zero
  change kccAt ⟨prodFun T (mmFun T) f, firstInv_prodFun_mm f⟩ x = toKCC (ext0 T x) a
  unfold kccAt toKCC
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (algebraMap _ _ a)
  congr 1
  exact Subtype.ext hslice

private theorem absPolyFibre (U : Set (Fin n → VF M))
    (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (p : (Fin n → VF M) → Gamma M)
    (hp : (T.C.base : Set M).Definable LRV (vfGammaGraph U p))
    (hr : ∃ (r : VF M) (hr0 : r ≠ 0), r.val ∈ (T.C.base : Set M) ∧
      ∀ x ∈ U, ∀ y ∈ vfBall x (finiteValue r hr0), y ∈ U ∧ p y = p x)
    (x : Fin n → VF M) (hx : x ∈ U) (hγ : Bounded.GammaNamed ((ext0 T x).C.base : Set M) (p x)) :
    Bounded.extObj (adjoinPt_subset_ext0 T x) (Bounded.fibreObject (polyFormObj U hU hUb p hp hr) x) =
      Bounded.ptObj T.hc hγ := by
  refine Bounded.obj_ext rfl (fun q => ?_) (fun q h₁ h₂ => ?_)
  · change Fin.append x q.1 ∈ U ↔ True
    rw [append_elim0]
    exact iff_true_intro hx
  · change p (Fin.append x q.1) = 1 * p x
    rw [append_elim0, one_mul]

private theorem valueKCC_polyFormObj (U : Set (Fin n → VF M))
    (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (G : MvPolynomial (Fin n) (VF M)) (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M))
    (p : (Fin n → VF M) → Gamma M)
    (hp : (T.C.base : Set M).Definable LRV (vfGammaGraph U p))
    (hr : ∃ (r : VF M) (hr0 : r ≠ 0), r.val ∈ (T.C.base : Set M) ∧
      ∀ x ∈ U, ∀ y ∈ vfBall x (finiteValue r hr0), y ∈ U ∧ p y = p x)
    (hU0 : ∀ x ∈ U, MvPolynomial.eval x G ≠ 0)
    (hpval : ∀ x (hx : x ∈ U), p x = finiteValue (MvPolynomial.eval x G) (hU0 x hx))
    (x : Fin n → VF M) :
    valueKCC (embIFn T n (indFun T (polyFormObj U hU hUb p hp hr))) x =
      absPolyValue T G hG U x := by
  rw [valueKCC_embIFn_base, absPolyValue]
  by_cases hx : x ∈ U
  · rw [ite_eq_left hx, dite_eq_left (hU0 x hx), indFun_value]
    unfold Bounded.valueAt
    rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
    have hbase := polyEval_mem_base (ext0 T x) G (fun d => base_subset_ext0 T x (hG d)) x
      (coord_mem_ext0 x)
    have hγ : Bounded.GammaNamed ((ext0 T x).C.base : Set M) (p x) := by
      rw [hpval x hx]
      exact (ext0 T x).value_named _ (hU0 x hx) hbase
    rw [absPolyFibre U hU hUb p hp hr x hx hγ]
    change toKCC (ext0 T x) (Bounded.toKRC _ _ _ (Bounded.jD _ hγ _)) =
      toKCC (ext0 T x) ((ext0 T x).jac _ (hU0 x hx) hbase)
    unfold Setting.jac
    revert hγ
    rw [hpval x hx]
    intro hγ
    rfl
  · rw [ite_eq_right hx, indFun_value_not_mem _ x (fun ⟨_, ht⟩ => hx ht), map_zero, map_zero]

end WeightedIndicator

section AbsolutePolynomial

variable (S T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (G : MvPolynomial (Fin n) (VF M)) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (U : Set (Fin n → VF M)) (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUcl : IsClopen U) (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (hU0 : ∀ x ∈ U, MvPolynomial.eval x G ≠ 0)

include S hST hG hU hUcl hUb hU0 in
private theorem absPoly_radius :
    ∃ (r : VF M) (hr0 : r ≠ 0), r.val ∈ (T.C.base : Set M) ∧
      ∀ x ∈ U, ∀ y ∈ vfBall x (finiteValue r hr0), y ∈ U ∧
        polyFiniteValue G y = polyFiniteValue G x := by
  obtain ⟨-, r, hr0, hrT, hr⟩ := poly_exists_uniform_radius S T hST G hG U hU hUcl hUb hU0
  refine ⟨r, hr0, hrT, fun x hx y hy => ?_⟩
  obtain ⟨hyU, heq⟩ := hr x hx y hy
  refine ⟨hyU, ?_⟩
  simp only [polyFiniteValue, dite_eq_left (hU0 y hyU), dite_eq_left (hU0 x hx)]
  exact Subtype.ext heq

/-- The IFn represented by the indicator of the proper invariant object `(U, v(G))`. -/
def absPolyIFn : IFn T n :=
  embIFn T n (indFun T (polyFormObj U hU hUb (polyFiniteValue G)
    (polyFiniteValue_graph_definable G (fun d => hST (hG d)) hU hU0)
    (absPoly_radius S T hST G hG U hU hUcl hUb hU0)))

/-- On `U`, the value is the image in KCC of the point with form `v(G(x))`. Outside `U` it is zero. -/
theorem valueKCC_absPolyIFn (x : Fin n → VF M) :
    valueKCC (absPolyIFn S T hST G hG U hU hUcl hUb hU0) x =
      absPolyValue T G (fun d => hST (hG d)) U x :=
  valueKCC_polyFormObj U hU hUb G (fun d => hST (hG d)) (polyFiniteValue G)
    (polyFiniteValue_graph_definable G (fun d => hST (hG d)) hU hU0)
    (absPoly_radius S T hST G hG U hU hUcl hUb hU0) hU0
    (fun _ hx => dite_eq_left (hU0 _ hx)) x

end AbsolutePolynomial

private theorem absPolyValue_eq_zero_of_eval_eq_zero (T : Setting M)
    (G : MvPolynomial (Fin n) (VF M)) (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M))
    {U : Set (Fin n → VF M)} {x : Fin n → VF M} (hx : MvPolynomial.eval x G = 0) :
    absPolyValue T G hG U x = 0 := by
  simp [absPolyValue, hx]

/-- A point with form named by a nonzero base point gives a unit in KCC. -/
theorem isUnit_toKCC_jac (T : Setting M) (a : VF M) (ha : a ≠ 0)
    (haT : a.val ∈ (T.C.base : Set M)) : IsUnit (toKCC T (T.jac a ha haT)) := by
  apply IsUnit.map (toKCC T)
  exact isUnit_iff_exists_inv.mpr ⟨_, jac_mul_inv T a ha haT⟩

/-- A point with a named valuation form has nonzero class over every setting. -/
theorem toKCC_jac_ne_zero (T : Setting M) (a : VF M) (ha : a ≠ 0)
    (haT : a.val ∈ (T.C.base : Set M)) : toKCC T (T.jac a ha haT) ≠ 0 := by
  let := kcc_nontrivial T
  exact (isUnit_toKCC_jac T a ha haT).ne_zero

/-- The absolute polynomial value at a nonroot in the set is a unit in its value ring. -/
theorem isUnit_absPolyValue (T : Setting M) (G : MvPolynomial (Fin n) (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M))
    {U : Set (Fin n → VF M)} {x : Fin n → VF M} (hx : x ∈ U)
    (hne : MvPolynomial.eval x G ≠ 0) : IsUnit (absPolyValue T G hG U x) := by
  simp only [absPolyValue, ite_eq_left hx, dite_eq_left hne]
  exact isUnit_toKCC_jac _ _ _ _

/-- A nonzero polynomial has a nonroot in every open polydisc. -/
theorem poly_exists_nonroot_in_ball (G : MvPolynomial (Fin n) (VF M)) (hG : G ≠ 0)
    (x : Fin n → VF M) (δ : Gamma M) :
    ∃ y ∈ vfBall x δ, MvPolynomial.eval y G ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := exists_gt (max δ (1 : Gamma M))
  obtain ⟨c, hc⟩ := vfValue_surjective (M := M) ρ.val
  have hc0 : c ≠ 0 := by
    intro hz
    have hzv := gamma_lt_value_zero ρ
    change ρ.val < vfValue (0 : VF M) at hzv
    rw [← hz, hc] at hzv
    exact (lt_irrefl _) hzv
  have hρ1 : (1 : Gamma M) < ρ := (le_max_right _ _).trans_lt hρ
  have hc1 : 1 < vfValue c := by
    rw [hc]
    exact hρ1
  let C : Finset (VF M) := (Finset.range (G.totalDegree + 1)).image (fun k => c ^ (k + 1))
  have hC : C.card = G.totalDegree + 1 := by
    rw [Finset.card_image_of_injective _
      (DiamondIntegral.Section7.FibreInvariance.pow_injective_of_one_lt hc0 hc1), Finset.card_range]
  obtain ⟨t, ht, hy⟩ := DiamondIntegral.Section7.GoodPoints.exists_grid_nonzero G hG x C (by omega)
  refine ⟨x + t, fun i => ?_, hy⟩
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (ht i)
  have ht' : (x + t) i - x i = c ^ (k + 1) := by
    calc
      (x + t) i - x i = t i := add_sub_cancel_left (x i) (t i)
      _ = c ^ (k + 1) := hk.symm
  have hδ : δ < ρ := (le_max_left _ _).trans_lt hρ
  calc
    δ.val < ρ.val := hδ
    _ = vfValue c := hc.symm
    _ ≤ vfValue c ^ (k + 1) := le_self_pow hc1.le (Nat.succ_ne_zero k)
    _ = vfValue (c ^ (k + 1)) := (DiamondIntegral.Section7.FibreInvariance.vfValue_pow c _).symm
    _ = vfValue ((x + t) i - x i) := congrArg vfValue ht'.symm

/-- Claim 0 for a nonzero polynomial. Openness of the set suffices. -/
theorem absPolyIFn_converse (T : Setting M) (G : MvPolynomial (Fin n) (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M)) (hG0 : G ≠ 0)
    {U : Set (Fin n → VF M)} (hU : IsOpen U) (f : IFn T n)
    (hf : ∀ x, valueKCC f x = absPolyValue T G hG U x) :
    ∀ x ∈ U, MvPolynomial.eval x G ≠ 0 := by
  intro x hx hxzero
  obtain ⟨D⟩ := exists_sdata f
  obtain ⟨δ, hδ⟩ := exists_vfBall_subset_nhds modelValued_compatible x (hU.mem_nhds hx)
  obtain ⟨y, hy, hyroot⟩ := poly_exists_nonroot_in_ball G hG0 x (max δ (finiteValue D.r D.hr0))
  have hyU : y ∈ U := hδ (fun i => (show δ.val ≤ (max δ (finiteValue D.r D.hr0)).val from
    le_max_left _ _).trans_lt (hy i))
  let V := ext0 T (Fin.append x y)
  have hTV : (T.C.base : Set M) ⊆ V.C.base := base_subset_ext0 T (Fin.append x y)
  have hxV : ∀ i, (x i).val ∈ (V.C.base : Set M) := fun i => by
    simpa only [Fin.append_left] using coord_mem_ext0 (S := T) (Fin.append x y) (Fin.castAdd n i)
  have hyV : ∀ i, (y i).val ∈ (V.C.base : Set M) := fun i => by
    simpa only [Fin.append_right] using coord_mem_ext0 (S := T) (Fin.append x y) (Fin.natAdd n i)
  have hnear : ∀ i, Valued.v (y i - x i) < Valued.v D.r := fun i =>
    (vlt_iff D.r (y i - x i)).mp
      (lt_of_le_of_lt (show (finiteValue D.r D.hr0).val ≤ (max δ (finiteValue D.r D.hr0)).val from
        le_max_right _ _) (hy i))
  have hxval : valueKCC f x = 0 := (hf x).trans (absPolyValue_eq_zero_of_eval_eq_zero T G hG hxzero)
  have hyval : valAt (ifnBc hTV f) y hyV = 0 :=
    (D.const V hTV y x hyV hxV hnear).trans (valAt_ifnBc_of_zero hTV hxval hxV)
  have hunit : IsUnit (valAt (ifnBc hTV f) y hyV) := by
    rw [valAt, valueKCC_ifnBc, hf]
    exact (isUnit_absPolyValue T G hG hyU hyroot).map _ |>.map _
  let := kcc_nontrivial V
  exact hunit.ne_zero hyval

/-- The zero polynomial is the only possible exception to Claim 0. -/
theorem absPolyIFn_converse_or_zero (T : Setting M) (G : MvPolynomial (Fin n) (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M))
    {U : Set (Fin n → VF M)} (hU : IsOpen U) (f : IFn T n)
    (hf : ∀ x, valueKCC f x = absPolyValue T G hG U x) :
    G = 0 ∨ ∀ x ∈ U, MvPolynomial.eval x G ≠ 0 := by
  by_cases hG0 : G = 0
  · exact Or.inl hG0
  · exact Or.inr (absPolyIFn_converse T G hG hG0 hU f hf)

/-- The zero polynomial has the zero function as a representative on every set. -/
theorem valueKCC_zero_absPolyValue_zero (T : Setting M) (U : Set (Fin n → VF M))
    (hG : ∀ d, ((0 : MvPolynomial (Fin n) (VF M)).coeff d).val ∈ (T.C.base : Set M))
    (x : Fin n → VF M) :
    valueKCC (0 : IFn T n) x = absPolyValue T 0 hG U x := by
  rw [valueKCC_zero', absPolyValue_eq_zero_of_eval_eq_zero T 0 hG (map_zero _)]

set_option pp.fullNames true

#print axioms poly_taylor_bound
#print axioms polyFiniteValue_graph_definable
#print axioms poly_exists_uniform_radius
#print axioms absPolyIFn
#print axioms valueKCC_absPolyIFn
#print axioms isUnit_toKCC_jac
#print axioms toKCC_jac_ne_zero
#print axioms isUnit_absPolyValue
#print axioms poly_exists_nonroot_in_ball
#print axioms absPolyIFn_converse
#print axioms absPolyIFn_converse_or_zero
#print axioms valueKCC_zero_absPolyValue_zero

end FourierSection5.Bdd
