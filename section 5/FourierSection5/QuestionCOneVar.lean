import FourierSection5.QuestionCPoly
import FourierSection5.QuestionCStab
import FourierSection5.QuestionCScaling
import «section 6».FiniteCenterSeparation

/-!
# Question C, polynomials in one variable

The correction to the truncated polynomial weight is supported on smaller balls around
the roots. It is inserted as a density on these balls, using their inverse volume, so
that its integral against a locally constant test function evaluates the test at the
root. The pieces construction then gives the distribution and its functional.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [sM : LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "VF₁" => Fin 1 → VF M
local notation "Poly₁" => MvPolynomial (Fin 1) (VF M)

omit [M ⊨ Axioms.ACVF] in
private theorem unary_eq (x : VF₁) : (fun _ : Fin 1 => x 0) = x :=
  funext fun i => congrArg x (Subsingleton.elim 0 i)

/-- The set of scalar roots of a polynomial indexed by `Fin 1`. -/
def oneVarRoots (G : Poly₁) : Set (VF M) :=
  {a | MvPolynomial.eval (fun _ : Fin 1 => a) G = 0}

/-- The ordinary univariate polynomial associated to a polynomial indexed by `Fin 1`. -/
def oneVarPolynomial (G : Poly₁) : Polynomial (VF M) :=
  MvPolynomial.uniqueAlgEquiv (VF M) (Fin 1) G

private theorem oneVarPolynomial_eval (G : Poly₁) (x : VF M) :
    (oneVarPolynomial G).eval x = MvPolynomial.eval (fun _ => x) G := by
  rw [← Polynomial.eval₂_id, ← MvPolynomial.eval₂_id]
  exact MvPolynomial.eval₂_const_uniqueAlgEquiv

private theorem oneVarPolynomial_ne {G : Poly₁} (hG0 : G ≠ 0) : oneVarPolynomial G ≠ 0 := by
  intro h
  apply hG0
  apply (MvPolynomial.uniqueAlgEquiv (VF M) (Fin 1)).injective
  simpa only [map_zero, oneVarPolynomial] using h

private theorem oneVarRoots_finite (G : Poly₁) (hG0 : G ≠ 0) :
    (oneVarRoots G).Finite := by
  apply ((oneVarPolynomial G).roots.toFinset.finite_toSet).subset
  intro x hx
  exact Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (oneVarPolynomial_ne hG0)).mpr ((oneVarPolynomial_eval G x).trans hx))

private theorem oneVarRoots_definable (S : Setting M) (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) :
    (S.C.base : Set M).Definable₁ LRV (Subtype.val '' oneVarRoots G) := by
  have hcode := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 1) G hG
  change @Set.DefinableFun M LRV (@CanonicalStructure.normalize M sM) _ _
    (SpecialTransformations.Section5.mvPolynomialCode G) at hcode
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical S.hc] at hcode
  have hpol : (S.C.base : Set M).DefinableFun LRV
      (fun z : Fin 1 → M => SpecialTransformations.Section5.mvPolynomialCode G (Sum.elim z z)) :=
    hcode.comp (fun i => by cases i <;> exact Set.DefinableFun.proj LRV)
  change (S.C.base : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Subtype.val '' oneVarRoots G}
  convert (vf_univ_definable (S.C.base : Set M) (n := 1)).inter
    (hpol.ofPred_eq (LRV.definableFun_const _ S.zero_mem_base)) using 1
  ext z
  constructor
  · rintro ⟨x, hx, hxz⟩
    have hz : vfValues (fun _ : Fin 1 => x) = z := funext (fun i => Subsingleton.elim 0 i ▸ hxz)
    refine ⟨⟨fun _ => x, Set.mem_univ _, hz⟩, ?_⟩
    change SpecialTransformations.Section5.mvPolynomialCode G (Sum.elim z z) = (0 : VF M).val
    rw [SpecialTransformations.Section5.mvPolynomialCode_eq G _ (fun _ => x)
      (fun i => (congrFun hz i).symm)]
    exact congrArg (fun a : VF M => a.val) (show x ∈ oneVarRoots G from hx)
  · rintro ⟨⟨x, -, rfl⟩, hx⟩
    refine ⟨x 0, ?_, rfl⟩
    change MvPolynomial.eval (fun _ => x 0) G = 0
    rw [unary_eq]
    apply Subtype.ext
    change SpecialTransformations.Section5.mvPolynomialCode G (Sum.elim (vfValues x) (vfValues x)) =
      (0 : VF M).val at hx
    rwa [SpecialTransformations.Section5.mvPolynomialCode_eq G _ x (fun _ => rfl)] at hx

/-- Question C, polynomials in one variable. A base-named radius strictly
separates the roots. -/
theorem oneVar_exists_radius (S : Setting M) (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) (hG0 : G ≠ 0) :
    ∃ r : VF M, r ≠ 0 ∧ r.val ∈ (S.C.base : Set M) ∧
      ∀ x ∈ oneVarRoots G, ∀ y ∈ oneVarRoots G, x ≠ y → Valued.v r < Valued.v (x - y) := by
  let E := oneVarRoots G
  obtain ⟨r, hr, hrDef, -, hBound⟩ := exists_named_vf_above_finite_family S.C.model00 S.hc
    modelValued_compatible S.supportNames S.support.1 S.support.2.1 S.support.2.2.1 S.support.2.2.2
    (finiteCenterDifferences E) (finiteCenterDifferences_definable E (oneVarRoots_definable S G hG))
    (finiteCenterDifferences_finite E (oneVarRoots_finite G hG0)) (finiteCenterDifferences_nonzero E)
  refine ⟨r, hr, S.hdcl r ((definableClosureAt_iff_raw S.hc _ .vf _).mpr ⟨hrDef, r.property⟩), ?_⟩
  intro x hx y hy hxy
  exact (DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible _ _).mp
    (hBound (x - y) ⟨x, hx, y, hy, hxy, rfl⟩)

private theorem root_iff (G : Poly₁) (x : VF₁) :
    x 0 ∈ oneVarRoots G ↔ MvPolynomial.eval x G = 0 := by
  change MvPolynomial.eval (fun _ : Fin 1 => x 0) G = 0 ↔ _
  rw [unary_eq]

/-- The union of the open balls of the given radius about all the polynomial roots. -/
def oneVarTube (G : Poly₁) (r : VF M) : Set VF₁ :=
  {x | ∃ a ∈ oneVarRoots G, Valued.v (x 0 - a) < Valued.v r}

/-- Question C, polynomials in one variable. Away from the root tube, the
leading coefficient and degree bound the valuation of the absolute polynomial weight. -/
theorem oneVar_valuation_bound (G : Poly₁) (hG0 : G ≠ 0)
    (r : VF M) (x : VF₁) (hx : x ∉ oneVarTube G r) :
    Valued.v (oneVarPolynomial G).leadingCoeff * Valued.v r ^ (oneVarPolynomial G).natDegree ≤
      Valued.v (MvPolynomial.eval x G) := by
  let p := oneVarPolynomial G
  have hp : p ≠ 0 := oneVarPolynomial_ne hG0
  let : IsAlgClosed (VF M) := VFAlgClosed.isAlgClosed_vfType
  have hsplit := IsAlgClosed.splits p
  change Valued.v p.leadingCoeff * Valued.v r ^ p.natDegree ≤ _
  rw [← unary_eq x, ← oneVarPolynomial_eval G (x 0)]
  change _ ≤ Valued.v (p.eval (x 0))
  rw [hsplit.eval_eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map]
  refine mul_le_mul' le_rfl ?_
  have hprod := Multiset.prod_map_le_prod_map
    (s := p.roots) (Function.const (VF M) (Valued.v r)) (fun a => Valued.v (x 0 - a))
    (fun a ha => le_of_not_gt (fun h => hx ⟨a, (oneVarPolynomial_eval G a).symm.trans
      ((Polynomial.mem_roots hp).mp ha), h⟩))
  rwa [Multiset.map_const, Multiset.prod_replicate, ← hsplit.natDegree_eq_card_roots] at hprod

private theorem tube_mono (G : Poly₁) {r r' : VF M} (h : Valued.v r ≤ Valued.v r') :
    oneVarTube G r ⊆ oneVarTube G r' :=
  fun _ ⟨a, ha, hxa⟩ => ⟨a, ha, hxa.trans_le h⟩

private theorem root_mem_tube (G : Poly₁) {r : VF M} (hr : r ≠ 0)
    {x : VF₁} (hx : MvPolynomial.eval x G = 0) : x ∈ oneVarTube G r :=
  ⟨x 0, (root_iff G x).mpr hx, by
    rw [sub_self, map_zero]
    exact (Valuation.pos_iff _).mpr hr⟩

private theorem box_clopen (e : VF M) (he : e ≠ 0) :
    IsClopen {x : VF₁ | InBox e x} := by
  have he' : Valued.v.restrict e ≠ 0 := Valued.v.restrict.ne_zero_iff.mpr he
  have h := (Valued.isClopen_closedBall (VF M) he').preimage
    (continuous_apply (0 : Fin 1) : Continuous (fun x : VF₁ => x 0))
  convert h using 1
  ext x
  have hbox : InBox e x ↔ Valued.v (x 0) ≤ Valued.v e :=
    ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  exact hbox.trans (Valuation.restrict_le_iff Valued.v).symm

private theorem box_definable (T : Setting M) (e : VF M)
    (he : e.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' {x : VF₁ | InBox e x}) := by
  have h := (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) 1).inter
    (rvCode_compare_definable
      (rv_scalarCode_definable (LRV.definableFun_const (Fin 1) he))
      (rv_scalarCode_definable (Set.DefinableFun.proj LRV (i := (0 : Fin 1)))))
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => (x i).property, (FourierSection4.Bdd.v_le_iff_iLe e (x 0)).mp (hx 0)⟩
  · rintro ⟨hv, hz⟩
    let x : VF₁ := fun i => ⟨z i, hv i⟩
    refine ⟨x, fun i => ?_, rfl⟩
    rw [Subsingleton.elim i 0]
    exact (FourierSection4.Bdd.v_le_iff_iLe e (x 0)).mpr hz

private theorem tube_clopen (G : Poly₁) (hfin : (oneVarRoots G).Finite) (r : VF M) :
    IsClopen (oneVarTube G r) := by
  let : Finite (oneVarRoots G) := hfin.to_subtype
  have h : oneVarTube G r =
      ⋃ a : oneVarRoots G, {x : VF₁ | Valued.v (x 0 - a.val) < Valued.v r} := by
    ext x
    constructor
    · rintro ⟨a, ha, hx⟩
      exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hx⟩
    · intro hx
      obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx
      exact ⟨a.val, a.property, hxa⟩
  rw [h]
  apply isClopen_iUnion_of_finite
  intro a
  have h' := (Valued.isClopen_ball (VF M) (Valued.v.restrict r)).preimage
    ((continuous_apply (0 : Fin 1)).sub continuous_const :
      Continuous (fun x : VF₁ => x 0 - a.val))
  convert h' using 1
  ext x
  exact (Valuation.restrict_lt_iff Valued.v).symm

private theorem tube_definable (T : Setting M) (G : Poly₁)
    (hG : (T.C.base : Set M).Definable₁ LRV (Subtype.val '' oneVarRoots G))
    (r : VF M) (hr : r.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' oneVarTube G r) := by
  let I := Fin 1 ⊕ Fin 1
  have hroot := hG.preimage_comp (Sum.inr : Fin 1 → I)
  have hball := (rvCode_compare_definable
    (rv_scalarCode_definable (scalarSubCode_definable
      (Set.DefinableFun.proj LRV (i := (Sum.inl 0 : I)))
      (Set.DefinableFun.proj LRV (i := (Sum.inr 0 : I)))))
    (rv_scalarCode_definable (LRV.definableFun_const I hr))).compl
  have h := (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) 1).inter
    (hroot.inter hball).exists_of_finite
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, ⟨a, ha, hxa⟩, rfl⟩
    exact ⟨fun i => (x i).property, (fun _ => a.val), ⟨a, ha, rfl⟩,
      (v_lt_iff_not_iLe (x 0 - a) r).mp hxa⟩
  · rintro ⟨hv, q, ⟨a, ha, hqa⟩, hz⟩
    let x : VF₁ := fun i => ⟨z i, hv i⟩
    let a' : VF M := a
    refine ⟨x, ⟨a', ha, (v_lt_iff_not_iLe (x 0 - a') r).mpr ?_⟩, rfl⟩
    change ¬ iLe (iRv (iVFAdd (z 0) (iVFNeg a.val))) (iRv r.val)
    change a.val = q 0 at hqa
    rw [hqa]
    exact hz

private theorem tube_subset_box (G : Poly₁) (hfin : (oneVarRoots G).Finite) (r : VF M)
    (hr : r ≠ 0) :
    ∃ e : VF M, e ≠ 0 ∧ ∀ x ∈ oneVarTube G r, InBox e x := by
  let F := insert r hfin.toFinset
  have hrF : r ∈ F := Finset.mem_insert_self _ _
  obtain ⟨e, -, he⟩ := Finset.exists_max_image F (fun a : VF M => Valued.v a) ⟨r, hrF⟩
  refine ⟨e, (Valuation.pos_iff _).mp ((v_pos hr).trans_le (he r hrF)), ?_⟩
  rintro x ⟨a, ha, hxa⟩ i
  have haF : a ∈ F := Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ha)
  rw [Subsingleton.elim i 0]
  calc
    Valued.v (x 0) = Valued.v (x 0 - a + a) := congrArg _ (sub_add_cancel _ _).symm
    _ ≤ Valued.v e := Valuation.map_add_le _ (hxa.le.trans (he r hrF)) (he a haF)

private theorem absPolyValue_bc {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base)
    (G : Poly₁) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (U : Set VF₁) (x : VF₁) :
    kccBc (ext0_le_of_le hST x) (absPolyValue S G hG U x) =
      absPolyValue T G (fun d => hST (hG d)) U x := by
  unfold absPolyValue
  split_ifs with hU hne
  · rw [kccBc_toKCC, Setting.jac, Setting.jac, Bounded.baseChangeKRC_toKRC,
      Bounded.jD, Bounded.jD, Bounded.baseChange_cls, Bounded.extObj_ptObj]
  all_goals exact map_zero _


section Indicators

variable {T : Setting M} {n : ℕ}

private theorem indicatorOneNeZero : (1 : VF M) ≠ 0 := by
  intro h
  have hv := congrArg (fun x : VF M => Valued.v x) h
  rw [map_one, map_zero] at hv
  exact one_ne_zero hv

private theorem indicatorPolyCoeff (T : Setting M) (d : Fin n →₀ ℕ) :
    ((1 : MvPolynomial (Fin n) (VF M)).coeff d).val ∈ (T.C.base : Set M) := by
  rw [MvPolynomial.coeff_one]
  split
  · exact T.one_mem_base
  · exact T.zero_mem_base

/-- The indicator of a bounded definable clopen set, represented in `IFn`. -/
def clopenIndicator (T : Setting M) (U : Set (Fin n → VF M))
    (hUdef : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUcl : IsClopen U)
    (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i)) : IFn T n :=
  absPolyIFn T T Set.Subset.rfl 1 (indicatorPolyCoeff T) U hUdef hUcl hUb
    (fun x _ => by rw [map_one]; exact indicatorOneNeZero)

theorem valueKCC_clopenIndicator (U : Set (Fin n → VF M))
    (hUdef : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUcl : IsClopen U)
    (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (x : Fin n → VF M) :
    valueKCC (clopenIndicator T U hUdef hUcl hUb) x = if x ∈ U then 1 else 0 := by
  rw [clopenIndicator, valueKCC_absPolyIFn, absPolyValue]
  by_cases hx : x ∈ U
  · simp only [ite_eq_left hx]
    have h1 : MvPolynomial.eval x (1 : MvPolynomial (Fin n) (VF M)) = 1 := map_one _
    split
    · have hj (a : VF M) (ha : a ≠ 0) (haT : a.val ∈ ((ext0 T x).C.base : Set M))
          (h : a = 1) : (ext0 T x).jac a ha haT = 1 := by
        subst a
        exact FourierSection4.Bdd.jac_one _
      rw [hj _ _ _ h1, map_one]
    · exact False.elim (‹¬ MvPolynomial.eval x (1 : MvPolynomial (Fin n) (VF M)) ≠ 0›
        (h1.trans_ne indicatorOneNeZero))
  · simp only [ite_eq_right hx]

private theorem clopenIndicator_bc {T' : Setting M} (hTT' : (T.C.base : Set M) ⊆ T'.C.base)
    (U : Set (Fin n → VF M)) (hUdef : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUcl : IsClopen U) (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i)) :
    ifnBc hTT' (clopenIndicator T U hUdef hUcl hUb) =
      clopenIndicator T' U (hUdef.mono hTT') hUcl hUb := by
  apply ifn_ext
  intro x
  rw [valueKCC_ifnBc, valueKCC_clopenIndicator, valueKCC_clopenIndicator]
  split_ifs <;> simp only [map_zero, map_one]

private theorem indicator_mem_of_const {U : Set (Fin n → VF M)} {f : IFn T n}
    (hf : ∀ x, valueKCC f x = if x ∈ U then 1 else 0)
    {r : VF M} (hc : ConstAt r f) {x y : Fin n → VF M}
    (hx : x ∈ U) (hxy : ∀ i, Valued.v (x i - y i) < Valued.v r) : y ∈ U := by
  by_contra hy
  let V := ext0 T (Fin.append x y)
  have hTV : (T.C.base : Set M) ⊆ V.C.base := base_subset_ext0 T (Fin.append x y)
  have hxV : ∀ i, (x i).val ∈ (V.C.base : Set M) := fun i => by
    simpa only [Fin.append_left] using coord_mem_ext0 (S := T) (Fin.append x y) (Fin.castAdd n i)
  have hyV : ∀ i, (y i).val ∈ (V.C.base : Set M) := fun i => by
    simpa only [Fin.append_right] using coord_mem_ext0 (S := T) (Fin.append x y) (Fin.natAdd n i)
  have hone : valueKCC f x = 1 := by rw [hf, ite_eq_left hx]
  have hzero : valueKCC f y = 0 := by rw [hf, ite_eq_right hy]
  have heq := hc V hTV x y hxV hyV hxy
  rw [valAt_ifnBc_of_one hTV hone hxV, valAt_ifnBc_of_zero hTV hzero hyV] at heq
  let := kcc_nontrivial V
  exact one_ne_zero heq

end Indicators

private structure OneVarScale (T : Setting M) where
  point : VF M
  ne : point ≠ 0
  mem : point.val ∈ (T.C.base : Set M)

namespace OneVarScale

variable {S T : Setting M}

private def bc (r : OneVarScale S) (hST : (S.C.base : Set M) ⊆ T.C.base) : OneVarScale T :=
  ⟨r.point, r.ne, hST r.mem⟩

private def finer (r s : OneVarScale T) : OneVarScale T :=
  ⟨minPt r.point s.point, minPt_ne_zero r.ne s.ne, minPt_mem r.mem s.mem⟩

private def larger (r s : OneVarScale T) : OneVarScale T :=
  ⟨maxPt r.point s.point, maxPt_ne_zero r.ne s.ne, maxPt_mem r.mem s.mem⟩

end OneVarScale

private structure OneVarData (T : Setting M) (G : Poly₁) where
  coeff : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M)
  finite : (oneVarRoots G).Finite
  definable : (T.C.base : Set M).Definable₁ LRV (Subtype.val '' oneVarRoots G)
  radius : OneVarScale T
  sep : ∀ a ∈ oneVarRoots G, ∀ b ∈ oneVarRoots G, a ≠ b →
    Valued.v radius.point < Valued.v (a - b)

private def oneVarData (S : Setting M) (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) (hG0 : G ≠ 0) : OneVarData S G :=
  let h := oneVar_exists_radius S G hG hG0
  ⟨hG, oneVarRoots_finite G hG0, oneVarRoots_definable S G hG,
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩, h.choose_spec.2.2⟩

private def OneVarData.bc {S T : Setting M} {G : Poly₁} (A : OneVarData S G)
    (hST : (S.C.base : Set M) ⊆ T.C.base) : OneVarData T G :=
  ⟨fun d => hST (A.coeff d), A.finite, A.definable.mono hST, A.radius.bc hST, A.sep⟩

/-- The point lies in the radius-`v(δ)` tube of a root belonging to the test set. -/
def rootInTest (G : Poly₁) (δ : VF M) (U : Set VF₁) (x : VF₁) : Prop :=
  ∃ a ∈ oneVarRoots G, Valued.v (x 0 - a) < Valued.v δ ∧ (fun _ : Fin 1 => a) ∈ U

section Cutoffs

variable {T : Setting M}

private theorem tube_bounded (G : Poly₁) (hfin : (oneVarRoots G).Finite) (r : OneVarScale T) :
    ∃ γ : Gamma M, ∀ x ∈ oneVarTube G r.point, ∀ i, γ.val ≤ vfValue (x i) := by
  obtain ⟨e, he, hbox⟩ := tube_subset_box G hfin r.point r.ne
  exact ⟨finiteValue e he, fun x hx i => gamma_le_vfValue_of_v_le he (hbox x hx i)⟩

private def tubeIndicator (G : Poly₁) (hfin : (oneVarRoots G).Finite)
    (hdef : (T.C.base : Set M).Definable₁ LRV (Subtype.val '' oneVarRoots G))
    (r : OneVarScale T) : IFn T 1 :=
  clopenIndicator T (oneVarTube G r.point) (tube_definable T G hdef r.point r.mem)
    (tube_clopen G hfin r.point) (tube_bounded G hfin r)

private theorem valueKCC_tubeIndicator (G : Poly₁) (hfin : (oneVarRoots G).Finite)
    (hdef : (T.C.base : Set M).Definable₁ LRV (Subtype.val '' oneVarRoots G))
    (r : OneVarScale T) (x : VF₁) :
    valueKCC (tubeIndicator G hfin hdef r) x = if x ∈ oneVarTube G r.point then 1 else 0 :=
  valueKCC_clopenIndicator _ _ _ _ x

private theorem tubeIndicator_bc (G : Poly₁) {T' : Setting M} (hTT' : (T.C.base : Set M) ⊆ T'.C.base)
    (hfin : (oneVarRoots G).Finite)
    (hdef : (T.C.base : Set M).Definable₁ LRV (Subtype.val '' oneVarRoots G))
    (r : OneVarScale T) :
    ifnBc hTT' (tubeIndicator G hfin hdef r) = tubeIndicator G hfin (hdef.mono hTT') (r.bc hTT') :=
  clopenIndicator_bc hTT' _ _ _ _

private def weightDomain (G : Poly₁) (δ h E : VF M) : Set VF₁ :=
  ({x | InBox E x} ∪ oneVarTube G δ) \ oneVarTube G h

private def cutoffWeight (G : Poly₁) (hfin : (oneVarRoots G).Finite)
    (hdef : (T.C.base : Set M).Definable₁ LRV (Subtype.val '' oneVarRoots G))
    (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M)) (δ h E : OneVarScale T) : IFn T 1 := by
  refine absPolyIFn T T Set.Subset.rfl G hG (weightDomain G δ.point h.point E.point) ?_ ?_ ?_ ?_
  · rw [weightDomain, Set.image_sdiff vfValues_injective, Set.image_union]
    exact ((box_definable T E.point E.mem).union (tube_definable T G hdef δ.point δ.mem)).inter
      (tube_definable T G hdef h.point h.mem).compl
  · exact ((box_clopen E.point E.ne).union (tube_clopen G hfin δ.point)).diff
      (tube_clopen G hfin h.point)
  · obtain ⟨γ, hγ⟩ := tube_bounded G hfin δ
    refine ⟨min (finiteValue E.point E.ne) γ, fun x hx i => ?_⟩
    rcases hx.1 with hb | ht
    · exact (min_le_left _ _).trans (gamma_le_vfValue_of_v_le E.ne (hb i))
    · exact (min_le_right _ _).trans (hγ x ht i)
  · exact fun x hx hz => hx.2 (root_mem_tube G h.ne hz)

private theorem valueKCC_cutoffWeight (G : Poly₁) (hfin : (oneVarRoots G).Finite)
    (hdef : (T.C.base : Set M).Definable₁ LRV (Subtype.val '' oneVarRoots G))
    (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M)) (δ h E : OneVarScale T) (x : VF₁) :
    valueKCC (cutoffWeight G hfin hdef hG δ h E) x =
      absPolyValue T G hG (weightDomain G δ.point h.point E.point) x :=
  valueKCC_absPolyIFn T T Set.Subset.rfl G hG _ _ _ _ _ x

private theorem cutoffWeight_bc (G : Poly₁) {T' : Setting M} (hTT' : (T.C.base : Set M) ⊆ T'.C.base)
    (hfin : (oneVarRoots G).Finite)
    (hdef : (T.C.base : Set M).Definable₁ LRV (Subtype.val '' oneVarRoots G))
    (hG : ∀ d, (G.coeff d).val ∈ (T.C.base : Set M)) (δ h E : OneVarScale T) :
    ifnBc hTT' (cutoffWeight G hfin hdef hG δ h E) =
      cutoffWeight G hfin (hdef.mono hTT') (fun d => hTT' (hG d))
        (δ.bc hTT') (h.bc hTT') (E.bc hTT') :=
  ifn_ext fun x => by
    rw [valueKCC_ifnBc, valueKCC_cutoffWeight, absPolyValue_bc]
    exact (valueKCC_cutoffWeight G hfin (hdef.mono hTT') (fun d => hTT' (hG d))
      (δ.bc hTT') (h.bc hTT') (E.bc hTT') x).symm

end Cutoffs

section Averaging

variable {T : Setting M} {n : ℕ}

private def oneVarAvg (c δ : OneVarScale T) (t f : IFn T n) : IFn T n :=
  toKCC T (cPow T n c.point c.ne c.mem) •
    convIFn T n (mulIFn T n t f) (indBall T 0 δ.point δ.ne (fun _ => T.zero_mem_base) δ.mem)

private theorem oneVar_pairing (c δ : OneVarScale T) (t u w f : IFn T n) :
    integralIFn T n (mulIFn T n f (w - mulIFn T n t (oneVarAvg c δ u w))) =
      integralIFn T n (mulIFn T n w (f - mulIFn T n u (oneVarAvg c δ t f))) := by
  unfold oneVarAvg
  rw [mulIFn_sub_right', mulIFn_sub_right', map_sub, map_sub, mulIFn_comm f w,
    ← mulIFn_assoc, mulIFn_kccSmul_right', integralIFn_smul, integral_mul_conv, reflIFn_indBall]
  have hz : indBall T (-0 : Fin n → VF M) δ.point δ.ne (neg_mem_base' (fun _ => T.zero_mem_base)) δ.mem =
      indBall T 0 δ.point δ.ne (fun _ => T.zero_mem_base) δ.mem := by
    congr 1
    exact neg_zero
  rw [hz, ← mulIFn_assoc, mulIFn_kccSmul_right', mulIFn_kccSmul_right', integralIFn_smul,
    mulIFn_comm f t, mulIFn_comm (mulIFn T n (convIFn T n _ _) u) w, mulIFn_comm (convIFn T n _ _) u]

private theorem oneVar_avg_val (c δ : OneVarScale T) (t f : IFn T n) (hf : ConstAt c.point f)
    (y z : Fin n → VF M)
    (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)) (hz : ∀ i, (z i).val ∈ (T.C.base : Set M))
    (hball : mulIFn T n t (indBall T y δ.point δ.ne hy δ.mem) =
      indBall T z c.point c.ne hz c.mem) :
    valAt (oneVarAvg c δ t f) y hy = valAt f z hz := by
  rw [oneVarAvg, valAt_kccSmul, valAt_convIFn_indBall, mulIFn_comm t f, mulIFn_assoc,
    hball, mulIFn_indBall_of_constAt f c.point c.ne c.mem z hz hf, integralIFn_smul,
    integral_indBall', mul_left_comm, ← map_mul, mul_comm (cPow T n c.point c.ne c.mem),
    oPow'_mul_cPow, map_one, mul_one]

private theorem oneVar_avg_bc {T' : Setting M} (hTT' : (T.C.base : Set M) ⊆ T'.C.base)
    (c δ : OneVarScale T) (t f : IFn T n) :
    ifnBc hTT' (oneVarAvg c δ t f) =
      oneVarAvg (c.bc hTT') (δ.bc hTT') (ifnBc hTT' t) (ifnBc hTT' f) := by
  rw [oneVarAvg, oneVarAvg, ifnBc_kccSmul, ifnBc_convIFn, ifnBc_mulIFn, ifnBc_indBall, kccBc_cPow]
  rfl

end Averaging

section RootCorrection

variable {T : Setting M}

private theorem oneVar_near_root_unique (Z : Set (VF M)) (δ : VF M)
    (hsep : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → Valued.v δ ≤ Valued.v (a - b))
    {a b y : VF M} (ha : a ∈ Z) (hb : b ∈ Z)
    (hya : Valued.v (y - a) < Valued.v δ) (hyb : Valued.v (y - b) < Valued.v δ) : a = b := by
  by_contra hne
  exact (not_lt_of_ge (hsep a ha b hb hne))
    (v_sub_lt_trans (by rwa [Valuation.map_sub_swap]) hyb)

private theorem oneVar_near_root_mem_base (Z : Set (VF M))
    (hZ : (T.C.base : Set M).Definable₁ LRV (Subtype.val '' Z))
    (δ : VF M) (hδ : δ ≠ 0) (hδT : δ.val ∈ (T.C.base : Set M))
    (hsep : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → Valued.v δ ≤ Valued.v (a - b))
    (y : VF₁) (hy : ∀ i, (y i).val ∈ (T.C.base : Set M))
    (z : VF M) (hz : z ∈ Z) (hyz : Valued.v (y 0 - z) < Valued.v δ) :
    z.val ∈ (T.C.base : Set M) := by
  apply T.hdcl
  change DefinableAt (T.C.base : Set M) .vf {z.val}
  refine raw_definable_sorted T.hc _ _ _ ?_ (by rintro _ rfl; exact z.property)
  have hball : (T.C.base : Set M).Definable LRV (vfValues '' ballV y δ) := by
    rw [ballV_eq y hδ]
    exact vfBall_definable y hy (T.finiteValue_named_of_mem δ hδ hδT)
  have heq : {p : Fin 1 → M | p 0 ∈ ({z.val} : Set M)} =
      {p | p 0 ∈ Subtype.val '' Z} ∩ vfValues '' ballV y δ := by
    ext p
    constructor
    · intro hp
      have hval : p 0 = z.val := hp
      let x : VF₁ := fun _ => z
      refine ⟨⟨z, hz, hval.symm⟩, x, ?_, ?_⟩
      · intro i
        rw [Subsingleton.elim i 0, Valuation.map_sub_swap]
        exact hyz
      · ext i
        rw [Subsingleton.elim i 0]
        exact hval.symm
    · rintro ⟨⟨b, hb, hbp⟩, x, hx, hxp⟩
      let b' : VF M := b
      have hxb : x 0 = b' := Subtype.ext ((congrFun hxp 0).trans hbp.symm)
      have hyb : Valued.v (y 0 - b') < Valued.v δ := by
        rw [Valuation.map_sub_swap, ← hxb]
        exact hx 0
      have hbz := oneVar_near_root_unique Z δ hsep hb hz hyb hyz
      exact (show p 0 = b'.val from hbp.symm).trans (congrArg Subtype.val hbz)
  change (T.C.base : Set M).Definable LRV {p : Fin 1 → M | p 0 ∈ ({z.val} : Set M)}
  rw [heq]
  exact hZ.inter hball

private theorem oneVar_tube_ball (G : Poly₁)
    (hfin : (oneVarRoots G).Finite)
    (hdef : (T.C.base : Set M).Definable₁ LRV (Subtype.val '' oneVarRoots G))
    (c δ : OneVarScale T) (hcd : Valued.v c.point ≤ Valued.v δ.point)
    (hsep : ∀ a ∈ oneVarRoots G, ∀ b ∈ oneVarRoots G,
      a ≠ b → Valued.v δ.point ≤ Valued.v (a - b))
    (y : VF₁) (hy : ∀ i, (y i).val ∈ (T.C.base : Set M))
    (z : VF M) (hz : z ∈ oneVarRoots G) (hzT : z.val ∈ (T.C.base : Set M))
    (hyz : Valued.v (y 0 - z) < Valued.v δ.point) :
    mulIFn T 1 (tubeIndicator G hfin hdef c) (indBall T y δ.point δ.ne hy δ.mem) =
      indBall T (fun _ => z) c.point c.ne (fun _ => hzT) c.mem := by
  refine ifn_ext fun x => ?_
  rw [valueKCC_mulIFn, valueKCC_tubeIndicator]
  have hxz : (∀ i : Fin 1, Valued.v (x i - z) < Valued.v c.point) ↔
      Valued.v (x 0 - z) < Valued.v c.point :=
    ⟨fun h => h 0, fun h i => by rwa [Subsingleton.elim i 0]⟩
  have hxy : (∀ i : Fin 1, Valued.v (x i - y i) < Valued.v δ.point) ↔
      Valued.v (x 0 - y 0) < Valued.v δ.point :=
    ⟨fun h => h 0, fun h i => by rwa [Subsingleton.elim i 0]⟩
  by_cases hx : Valued.v (x 0 - z) < Valued.v c.point
  · have hx' : Valued.v (x 0 - y 0) < Valued.v δ.point :=
      v_sub_lt_trans (hx.trans_le hcd) (by rwa [Valuation.map_sub_swap])
    rw [ite_eq_left (show x ∈ oneVarTube G c.point from ⟨z, hz, hx⟩),
      valueKCC_indBall_mem _ _ _ _ _ _ (hxy.mpr hx'),
      valueKCC_indBall_mem _ _ _ _ _ _ (hxz.mpr hx), mul_one]
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ (fun h => hx (hxz.mp h))]
    by_cases hxy' : Valued.v (x 0 - y 0) < Valued.v δ.point
    · have hnot : x ∉ oneVarTube G c.point := by
        rintro ⟨b, hb, hxb⟩
        have hyb : Valued.v (y 0 - b) < Valued.v δ.point :=
          v_sub_lt_trans (by rwa [Valuation.map_sub_swap]) (hxb.trans_le hcd)
        have hzb := oneVar_near_root_unique (oneVarRoots G) δ.point hsep hz hb hyz hyb
        exact hx (hzb ▸ hxb)
      rw [ite_eq_right hnot, zero_mul]
    · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ (fun h => hxy' (hxy.mp h)), mul_zero]

private theorem valueKCC_rootCorrection {G : Poly₁}
    (A : OneVarData T G) (h : OneVarScale T) (hl : Valued.v h.point ≤ Valued.v A.radius.point)
    (U : Set VF₁) (f : IFn T 1) (hf : ∀ x, valueKCC f x = if x ∈ U then 1 else 0)
    (hc : ConstAt h.point f) (x : VF₁) :
    valueKCC (mulIFn T 1 (tubeIndicator G A.finite A.definable A.radius)
      (oneVarAvg h A.radius (tubeIndicator G A.finite A.definable h) f)) x =
      if rootInTest G A.radius.point U x then 1 else 0 := by
  rw [valueKCC_mulIFn, valueKCC_tubeIndicator]
  by_cases hx : x ∈ oneVarTube G A.radius.point
  · rw [ite_eq_left hx, one_mul]
    obtain ⟨z, hz, hxz⟩ := hx
    have h₀ := base_subset_ext0 T x
    have hxb := coord_mem_ext0 (S := T) x
    have hsep : ∀ a ∈ oneVarRoots G, ∀ b ∈ oneVarRoots G,
        a ≠ b → Valued.v A.radius.point ≤ Valued.v (a - b) :=
      fun a ha b hb hab => (A.sep a ha b hb hab).le
    have hzb := oneVar_near_root_mem_base (oneVarRoots G) (A.definable.mono h₀)
      A.radius.point A.radius.ne (h₀ A.radius.mem) hsep x hxb z hz hxz
    have hball := oneVar_tube_ball G A.finite (A.definable.mono h₀) (h.bc h₀)
      (A.radius.bc h₀) hl hsep x hxb z hz hzb hxz
    rw [valueKCC_eq_valAt, oneVar_avg_bc, tubeIndicator_bc,
      oneVar_avg_val _ _ _ _ (hc.bc h₀) x (fun _ => z) hxb (fun _ => hzb) hball]
    by_cases hzU : (fun _ : Fin 1 => z) ∈ U
    · rw [ite_eq_left (show rootInTest G A.radius.point U x from ⟨z, hz, hxz, hzU⟩)]
      exact valAt_ifnBc_of_one h₀ (by rw [hf, ite_eq_left hzU]) _
    · have hn : ¬ rootInTest G A.radius.point U x := by
        rintro ⟨b, hb, hxb', hbU⟩
        have hzb' := oneVar_near_root_unique (oneVarRoots G) A.radius.point hsep hz hb hxz hxb'
        exact hzU (hzb' ▸ hbU)
      rw [ite_eq_right hn]
      exact valAt_ifnBc_of_zero h₀ (by rw [hf, ite_eq_right hzU]) _
  · rw [ite_eq_right hx, zero_mul, ite_eq_right (show ¬ rootInTest G A.radius.point U x from
      fun ⟨z, hz, hxz, _⟩ => hx ⟨z, hz, hxz⟩)]

end RootCorrection

section PiecesConstruction

variable {S T : Setting M}
variable {G : MvPolynomial (Fin 1) (VF M)}

private def cutoffPiece (A : OneVarData T G) (h E : OneVarScale T) : IFn T 1 :=
  let w := cutoffWeight G A.finite A.definable A.coeff A.radius h E
  let t := tubeIndicator G A.finite A.definable
  -- Distribute the mass of each coarse tube uniformly over its fine root ball.
  w - mulIFn T 1 (t h) (oneVarAvg h A.radius (t A.radius) w)

private theorem cutoffPiece_bc (A : OneVarData S G)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (h E : OneVarScale S) :
    ifnBc hST (cutoffPiece A h E) = cutoffPiece (A.bc hST) (h.bc hST) (E.bc hST) := by
  simp only [cutoffPiece, ifnBc_sub', ifnBc_mulIFn, oneVar_avg_bc, tubeIndicator_bc, cutoffWeight_bc]
  rfl

private def cutoffIntegrand (A : OneVarData T G) (h E : OneVarScale T) (f : IFn T 1) : IFn T 1 :=
  let w := cutoffWeight G A.finite A.definable A.coeff A.radius h E
  let t := tubeIndicator G A.finite A.definable
  mulIFn T 1 w (f - mulIFn T 1 (t A.radius) (oneVarAvg h A.radius (t h) f))

private theorem integral_cutoffPiece (A : OneVarData T G) (h E : OneVarScale T) (f : IFn T 1) :
    integralIFn T 1 (mulIFn T 1 f (cutoffPiece A h E)) =
      integralIFn T 1 (cutoffIntegrand A h E f) :=
  oneVar_pairing h A.radius _ _ _ f

private theorem cutoffIntegrand_value (A : OneVarData T G) (h E : OneVarScale T)
    (hl : Valued.v h.point ≤ Valued.v A.radius.point) (U : Set VF₁) (f : IFn T 1)
    (hf : ∀ x, valueKCC f x = if x ∈ U then 1 else 0) (hc : ConstAt h.point f)
    (hE : ∀ x ∈ U, InBox E.point x) (x : VF₁) :
    valueKCC (cutoffIntegrand A h E f) x =
      absPolyValue T G A.coeff {x | x ∉ oneVarTube G h.point} x *
        ((if x ∈ U then 1 else 0) - (if rootInTest G A.radius.point U x then 1 else 0)) := by
  rw [cutoffIntegrand, valueKCC_mulIFn, valueKCC_cutoffWeight, valueKCC_sub', hf,
    valueKCC_rootCorrection A h hl U f hf hc]
  by_cases hx : x ∈ U ∨ rootInTest G A.radius.point U x
  · have hs : InBox E.point x ∨ x ∈ oneVarTube G A.radius.point := by
      rcases hx with hx | ⟨z, hz, hxz, _⟩
      · exact Or.inl (hE x hx)
      · exact Or.inr ⟨z, hz, hxz⟩
    have hdom : x ∈ weightDomain G A.radius.point h.point E.point ↔
        x ∉ oneVarTube G h.point := ⟨fun hx => hx.2, fun hx => ⟨hs, hx⟩⟩
    by_cases hcut : x ∉ oneVarTube G h.point
    · rw [absPolyValue, absPolyValue, ite_eq_left (hdom.mpr hcut),
        ite_eq_left (show x ∈ {y | y ∉ oneVarTube G h.point} from hcut)]
    · rw [absPolyValue, absPolyValue, ite_eq_right (fun hm => hcut (hdom.mp hm)),
        ite_eq_right (show x ∉ {y | y ∉ oneVarTube G h.point} from hcut)]
  · rw [ite_eq_right (fun hxU => hx (Or.inl hxU)),
      ite_eq_right (fun hxr => hx (Or.inr hxr)), sub_self, mul_zero, mul_zero]

private theorem rootInTest_iff (A : OneVarData T G) (U : Set VF₁) (f : IFn T 1)
    (hf : ∀ x, valueKCC f x = if x ∈ U then 1 else 0) {r : VF M} (hc : ConstAt r f)
    {x : VF₁} {z : VF M} (hz : z ∈ oneVarRoots G)
    (hxδ : Valued.v (x 0 - z) < Valued.v A.radius.point) (hxr : Valued.v (x 0 - z) < Valued.v r) :
    rootInTest G A.radius.point U x ↔ x ∈ U := by
  have hnear : ∀ i : Fin 1, Valued.v (x i - z) < Valued.v r := fun i => by
    rwa [Subsingleton.elim i 0]
  constructor
  · rintro ⟨b, hb, hxb, hbU⟩
    have hzb := oneVar_near_root_unique (oneVarRoots G) A.radius.point
      (fun a ha b hb hab => (A.sep a ha b hb hab).le) hz hb hxδ hxb
    exact indicator_mem_of_const hf hc hbU (fun i => by rw [← hzb, Valuation.map_sub_swap]; exact hnear i)
  · intro hx
    exact ⟨z, hz, hxδ, indicator_mem_of_const hf hc hx hnear⟩

private theorem cutoffValue_congr (A : OneVarData T G) (h h' : VF M)
    (hδ : Valued.v h ≤ Valued.v A.radius.point)
    (h'δ : Valued.v h' ≤ Valued.v A.radius.point)
    (U : Set VF₁) (f : IFn T 1) (hf : ∀ x, valueKCC f x = if x ∈ U then 1 else 0)
    {r : VF M} (hc : ConstAt r f) (hr : Valued.v h ≤ Valued.v r)
    (hr' : Valued.v h' ≤ Valued.v r) (x : VF₁) :
    absPolyValue T G A.coeff {x | x ∉ oneVarTube G h} x *
        ((if x ∈ U then 1 else 0) - (if rootInTest G A.radius.point U x then 1 else 0)) =
      absPolyValue T G A.coeff {x | x ∉ oneVarTube G h'} x *
        ((if x ∈ U then 1 else 0) - (if rootInTest G A.radius.point U x then 1 else 0)) := by
  have cancel {q : VF M} (hqδ : Valued.v q ≤ Valued.v A.radius.point)
      (hqr : Valued.v q ≤ Valued.v r) (hx : x ∈ oneVarTube G q) :
      rootInTest G A.radius.point U x ↔ x ∈ U := by
    obtain ⟨z, hz, hxz⟩ := hx
    exact rootInTest_iff A U f hf hc hz (hxz.trans_le hqδ) (hxz.trans_le hqr)
  by_cases hx : x ∈ oneVarTube G h
  · rw [cancel hδ hr hx, sub_self, mul_zero, mul_zero]
  · by_cases hx' : x ∈ oneVarTube G h'
    · rw [cancel h'δ hr' hx', sub_self, mul_zero, mul_zero]
    · simp only [absPolyValue, Set.mem_ofPred_eq, hx, hx', not_false_eq_true, ite_true]

private theorem integral_cutoffPiece_congr (A : OneVarData T G) (h h' E E' : OneVarScale T)
    (hδ : Valued.v h.point ≤ Valued.v A.radius.point)
    (h'δ : Valued.v h'.point ≤ Valued.v A.radius.point)
    (U : Set VF₁) (f : IFn T 1) (hf : ∀ x, valueKCC f x = if x ∈ U then 1 else 0)
    {r : VF M} (hc : ConstAt r f) (hr : Valued.v h.point ≤ Valued.v r)
    (hr' : Valued.v h'.point ≤ Valued.v r)
    (hE : ∀ x ∈ U, InBox E.point x) (hE' : ∀ x ∈ U, InBox E'.point x) :
    integralIFn T 1 (mulIFn T 1 f (cutoffPiece A h E)) =
      integralIFn T 1 (mulIFn T 1 f (cutoffPiece A h' E')) := by
  rw [integral_cutoffPiece, integral_cutoffPiece]
  apply congrArg (integralIFn T 1)
  refine ifn_ext fun x => ?_
  rw [cutoffIntegrand_value A h E hδ U f hf (hc.mono hr) hE,
    cutoffIntegrand_value A h' E' h'δ U f hf (hc.mono hr') hE']
  exact cutoffValue_congr A h.point h'.point hδ h'δ U f hf hc hr hr' x

private theorem ball_subset_larger_box {a : VF₁} {c e E : VF M}
    (hcE : Valued.v c ≤ Valued.v E) (heE : Valued.v e ≤ Valued.v E) (ha : InBox e a) :
    ∀ x ∈ ballV a c, InBox E x := by
  intro x hx i
  calc
    Valued.v (x i) = Valued.v (x i - a i + a i) := congrArg _ (sub_add_cancel _ _).symm
    _ ≤ Valued.v E := Valuation.map_add_le _ ((hx i).le.trans hcE) ((ha i).trans heE)

private theorem valueKCC_indBall_ite (a : VF₁) (c : OneVarScale T)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (x : VF₁) :
    valueKCC (indBall T a c.point c.ne ha c.mem) x = if x ∈ ballV a c.point then 1 else 0 := by
  by_cases hx : x ∈ ballV a c.point
  · rw [ite_eq_left hx, valueKCC_indBall_mem _ _ _ _ _ _ hx]
  · rw [ite_eq_right hx, valueKCC_indBall_not_mem _ _ _ _ _ _ hx]

private theorem ball_cutoffPiece_congr (A : OneVarData T G) (c h h' E E' : OneVarScale T)
    (a : VF₁) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hδ : Valued.v h.point ≤ Valued.v A.radius.point)
    (h'δ : Valued.v h'.point ≤ Valued.v A.radius.point)
    (hc : Valued.v h.point ≤ Valued.v c.point)
    (hc' : Valued.v h'.point ≤ Valued.v c.point)
    (hE : ∀ x ∈ ballV a c.point, InBox E.point x)
    (hE' : ∀ x ∈ ballV a c.point, InBox E'.point x) :
    integralIFn T 1 (mulIFn T 1 (cutoffPiece A h E) (indBall T a c.point c.ne ha c.mem)) =
      integralIFn T 1 (mulIFn T 1 (cutoffPiece A h' E') (indBall T a c.point c.ne ha c.mem)) := by
  rw [mulIFn_comm (cutoffPiece A h E), mulIFn_comm (cutoffPiece A h' E')]
  exact integral_cutoffPiece_congr A h h' E E' hδ h'δ (ballV a c.point) _
    (valueKCC_indBall_ite a c ha) (constAt_indBall a c.point c.ne ha c.mem) hc hc' hE hE'

private def oneVarPiece (A : OneVarData S G) (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) :
    IFn (sce S c e) 1 :=
  let B := A.bc (base_subset_ext0 S (pt2 c e))
  let C : OneVarScale (sce S c e) := ⟨c, hc, c_mem_sce S c e⟩
  let E : OneVarScale (sce S c e) := ⟨e, he, e_mem_sce S c e⟩
  cutoffPiece B (B.radius.finer C) (C.larger E)

private theorem oneVarPiece_baseChange (A : OneVarData S G)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : OneVarScale T) :
    ifnBc (sce_le hST c.mem e.mem) (oneVarPiece A c.point e.point c.ne e.ne) =
      cutoffPiece (A.bc hST) ((A.bc hST).radius.finer c) (c.larger e) := by
  rw [oneVarPiece, cutoffPiece_bc]
  rfl

private def oneVarPieces (A : OneVarData S G) : Pieces S 1 where
  piece := oneVarPiece A
  cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T a ha hcc hae hae' := by
    let B := A.bc hST
    let C : OneVarScale T := ⟨c, hc, hcT⟩
    let C' : OneVarScale T := ⟨c', hc', hc'T⟩
    let E : OneVarScale T := ⟨e, he, heT⟩
    let E' : OneVarScale T := ⟨e', he', he'T⟩
    rw [oneVarPiece_baseChange A hST C' E', oneVarPiece_baseChange A hST C E]
    exact ball_cutoffPiece_congr B C (B.radius.finer C') (B.radius.finer C) (C'.larger E') (C.larger E)
      a ha (minPt_le_left _ _) (minPt_le_left _ _) ((minPt_le_right _ _).trans_eq hcc)
      (minPt_le_right _ _)
      (ball_subset_larger_box (hcc.symm.le.trans (le_maxPt_left _ _)) (le_maxPt_right _ _) hae')
      (ball_subset_larger_box (le_maxPt_left _ _) (le_maxPt_right _ _) hae)
  cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc hce hae := by
    let B := A.bc hST
    let C : OneVarScale T := ⟨c, hc, hcT⟩
    let C' : OneVarScale T := ⟨c', hc', hc'T⟩
    let E : OneVarScale T := ⟨e, he, heT⟩
    rw [oneVarPiece_baseChange A hST C' E, oneVarPiece_baseChange A hST C E]
    exact ball_cutoffPiece_congr B C (B.radius.finer C') (B.radius.finer C) (C'.larger E) (C.larger E)
      a ha (minPt_le_left _ _) (minPt_le_left _ _) ((minPt_le_right _ _).trans hcc)
      (minPt_le_right _ _)
      (ball_subset_larger_box (hce.trans (le_maxPt_right _ _)) (le_maxPt_right _ _) hae)
      (ball_subset_larger_box (le_maxPt_left _ _) (le_maxPt_right _ _) hae)
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    -- c₂ is the finest test radius in the multiplicative valuation order.
    let C₂ : OneVarScale S := ⟨c₂, hc₂, hc₂S⟩
    have hb : maxPt c₁ e ≠ 0 := by
      intro hz
      have hv := le_maxPt_right c₁ e
      rw [hz, map_zero] at hv
      exact (not_le_of_gt ((Valuation.pos_iff _).mpr he)) hv
    let E : OneVarScale S := ⟨maxPt c₁ e, hb, maxPt_mem hc₁S heS⟩
    refine ⟨cutoffPiece A (A.radius.finer C₂) E, ?_⟩
    intro T hST c hc hcT a ha h₂ h₁ hae
    let B := A.bc hST
    let C : OneVarScale T := ⟨c, hc, hcT⟩
    let eT : OneVarScale T := ⟨e, he, hST heS⟩
    rw [cutoffPiece_bc, oneVarPiece_baseChange A hST C eT]
    exact ball_cutoffPiece_congr B C ((A.radius.finer C₂).bc hST) (B.radius.finer C)
      (E.bc hST) (C.larger eT) a ha
      (minPt_le_left _ _) (minPt_le_left _ _) ((minPt_le_right _ _).trans h₂) (minPt_le_right _ _)
      (ball_subset_larger_box (h₁.trans (le_maxPt_left _ _)) (le_maxPt_right _ _) hae)
      (ball_subset_larger_box (le_maxPt_left _ _) (le_maxPt_right _ _) hae)

private theorem oneVarPiece_bc (A : OneVarData S G) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c e : OneVarScale T) :
    ifnBc (sce_le hST c.mem e.mem) ((oneVarPieces A).piece c.point e.point c.ne e.ne) =
      cutoffPiece (A.bc hST) ((A.bc hST).radius.finer c) (c.larger e) :=
  oneVarPiece_baseChange A hST c e

end PiecesConstruction

section Distribution

variable {S : Setting M}

/-- Question C, polynomials in one variable. The distribution of the
truncated absolute polynomial weight with its root corrections. -/
def oneVarDist (G : Poly₁) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (hG0 : G ≠ 0) : Dist S 1 :=
  (oneVarPieces (oneVarData S G hG hG0)).toDist

/-- Question C, polynomials in one variable. The VF code of the separating radius
used by `oneVarDist`. -/
def oneVarRadius (G : Poly₁) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (hG0 : G ≠ 0) : VF M :=
  (oneVarData S G hG hG0).radius.point

/-- The chosen radius is nonzero, belongs to the base, and separates the roots. -/
theorem oneVarRadius_spec (G : Poly₁) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (hG0 : G ≠ 0) :
    let δ := oneVarRadius G hG hG0
    δ ≠ 0 ∧ δ.val ∈ (S.C.base : Set M) ∧
      ∀ a ∈ oneVarRoots G, ∀ b ∈ oneVarRoots G, a ≠ b → Valued.v δ < Valued.v (a - b) :=
  let A := oneVarData S G hG hG0
  ⟨A.radius.ne, A.radius.mem, A.sep⟩

/-- Question C, polynomials in one variable. At every cutoff at least as fine
as the test ball and the separating radius, the ball value is the integral of the
truncated weight times the difference of the two indicators. -/
theorem oneVarDist_val (G : Poly₁) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (hG0 : G ≠ 0) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : VF₁) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (c e h : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (hae : InBox e a)
    (hhc : Valued.v h ≤ Valued.v c) (hhδ : Valued.v h ≤ Valued.v (oneVarRadius G hG hG0)) :
    ∃ F : IFn T 1,
      (oneVarDist G hG hG0).val T hST a ha c hc hcT e he heT = integralIFn T 1 F ∧
      ∀ x, valueKCC F x =
        absPolyValue T G (fun d => hST (hG d)) {x | x ∉ oneVarTube G h} x *
          ((if x ∈ ballV a c then 1 else 0) -
            (if rootInTest G (oneVarRadius G hG hG0) (ballV a c) x then 1 else 0)) := by
  let A := oneVarData S G hG hG0
  let B := A.bc hST
  let C : OneVarScale T := ⟨c, hc, hcT⟩
  let E : OneVarScale T := ⟨e, he, heT⟩
  let H := B.radius.finer C
  let f := indBall T a c hc ha hcT
  have hbox : ∀ x ∈ ballV a c, InBox (C.larger E).point x :=
    ball_subset_larger_box (le_maxPt_left _ _) (le_maxPt_right _ _) hae
  refine ⟨cutoffIntegrand B H (C.larger E) f, ?_, ?_⟩
  · change (oneVarPieces A).toDist.val T hST a ha c hc hcT e he heT = _
    rw [(oneVarPieces A).val_toDist T hST a ha c hc hcT e he heT hae, oneVarPiece_bc A hST C E]
    rw [mulIFn_comm]
    exact integral_cutoffPiece B H (C.larger E) f
  · intro x
    have hHδ : Valued.v H.point ≤ Valued.v B.radius.point := minPt_le_left _ _
    have hHc : Valued.v H.point ≤ Valued.v c := minPt_le_right _ _
    have hf := valueKCC_indBall_ite a C ha
    have hcf := constAt_indBall a c hc ha hcT
    rw [cutoffIntegrand_value B H (C.larger E) hHδ (ballV a c) f hf (hcf.mono hHc) hbox]
    exact cutoffValue_congr B H.point h hHδ hhδ (ballV a c) f hf hcf hHc hhc x

/-- Question C, polynomials in one variable. The ball value has the three
signed absolute polynomial formulas, according to root membership and radius. -/
theorem oneVarDist_val_cases
    (G : Poly₁) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) (hG0 : G ≠ 0)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : VF₁) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (hae : InBox e a) :
    let δ := oneVarRadius G hG hG0
    let B := ballV a c
    let p := absPolyValue T G (fun d => hST (hG d))
    ∃ F : IFn T 1,
      (oneVarDist G hG hG0).val T hST a ha c hc hcT e he heT = integralIFn T 1 F ∧
      ((∀ z ∈ oneVarRoots G, (fun _ : Fin 1 => z) ∉ B) →
        ∀ x, valueKCC F x = p B x) ∧
      (Valued.v δ ≤ Valued.v c → ∀ x, valueKCC F x = p (B \ oneVarTube G δ) x) ∧
      (Valued.v c ≤ Valued.v δ → ∀ z ∈ oneVarRoots G, (fun _ : Fin 1 => z) ∈ B →
        ∀ x, valueKCC F x = -p (ballV a δ \ B) x) := by
  dsimp only
  let δ := oneVarRadius G hG hG0
  let h := minPt δ c
  have hs := oneVarRadius_spec G hG hG0
  have hhc : Valued.v h ≤ Valued.v c := minPt_le_right _ _
  have hhδ : Valued.v h ≤ Valued.v δ := minPt_le_left _ _
  obtain ⟨F, hF, hv⟩ := oneVarDist_val G hG hG0 T hST a ha c e h hc he hcT heT hae hhc hhδ
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro hfree x
    rw [hv, ite_eq_right (show ¬ rootInTest G (oneVarRadius G hG hG0) (ballV a c) x from
      fun ⟨z, hz, _, hza⟩ => hfree z hz hza), sub_zero]
    by_cases hx : x ∈ ballV a c
    · have hx' : x ∉ oneVarTube G h := by
        rintro ⟨z, hz, hxz⟩
        exact hfree z hz (fun i => by
          rw [Subsingleton.elim i 0]
          exact v_sub_lt_trans (by rw [Valuation.map_sub_swap]; exact hxz.trans_le hhc) (hx 0))
      simp only [ite_eq_left hx, mul_one, absPolyValue, Set.mem_ofPred_eq, ite_eq_left hx']
    · simp only [ite_eq_right hx, mul_zero, absPolyValue]
  · intro hδc x
    have hr : rootInTest G (oneVarRadius G hG hG0) (ballV a c) x ↔
        x ∈ ballV a c ∧ x ∈ oneVarTube G (oneVarRadius G hG hG0) := by
      constructor
      · rintro ⟨z, hz, hxz, hza⟩
        refine ⟨fun i => ?_, z, hz, hxz⟩
        rw [Subsingleton.elim i 0]
        exact v_sub_lt_trans (hxz.trans_le hδc) (hza 0)
      · rintro ⟨hxa, z, hz, hxz⟩
        refine ⟨z, hz, hxz, fun i => ?_⟩
        rw [Subsingleton.elim i 0]
        exact v_sub_lt_trans (by rw [Valuation.map_sub_swap]; exact hxz.trans_le hδc) (hxa 0)
    rw [hv, hr]
    by_cases ht : x ∈ oneVarTube G (oneVarRadius G hG hG0)
    · by_cases hx : x ∈ ballV a c <;> simp [hx, ht, absPolyValue]
    · have ht' : x ∉ oneVarTube G h := fun hx => ht (tube_mono G hhδ hx)
      by_cases hx : x ∈ ballV a c <;> simp [hx, ht, ht', absPolyValue]
  · intro hcδ z hz hza x
    change valueKCC F x = -absPolyValue T G (fun d => hST (hG d)) (ballV a δ \ ballV a c) x
    have hsep : ∀ b ∈ oneVarRoots G, ∀ b' ∈ oneVarRoots G, b ≠ b' →
        Valued.v δ ≤ Valued.v (b - b') :=
      fun b hb b' hb' hne => (hs.2.2 b hb b' hb' hne).le
    have haz : Valued.v (a 0 - z) < Valued.v δ := by
      rw [Valuation.map_sub_swap]
      exact (hza 0).trans_le hcδ
    have hr : rootInTest G δ (ballV a c) x ↔ x ∈ ballV a δ := by
      constructor
      · rintro ⟨b, _, hxb, hba⟩ i
        rw [Subsingleton.elim i 0]
        exact v_sub_lt_trans hxb ((hba 0).trans_le hcδ)
      · intro hxa
        exact ⟨z, hz, v_sub_lt_trans (hxa 0) haz, hza⟩
    rw [hv, hr]
    by_cases hx : x ∈ ballV a c
    · have hδx : x ∈ ballV a δ := fun i => (hx i).trans_le hcδ
      simp [hx, hδx, absPolyValue]
    · by_cases hδx : x ∈ ballV a δ
      · have ht : x ∉ oneVarTube G h := by
          rintro ⟨b, hb, hxb⟩
          have hzb := oneVar_near_root_unique (oneVarRoots G) δ hsep hz hb haz
            (v_sub_lt_trans (by rw [Valuation.map_sub_swap]; exact hδx 0) (hxb.trans_le hhδ))
          exact hx (fun i => by
            rw [Subsingleton.elim i 0]
            exact v_sub_lt_trans ((hzb ▸ hxb).trans_le hhc) (hza 0))
        simp [hx, hδx, ht, absPolyValue]
      · simp [hx, hδx, absPolyValue]

/-- Question C, polynomials in one variable. On a bounded clopen set
disjoint from the roots, the distribution integrates the absolute polynomial. -/
theorem oneVarDist_agree (G : Poly₁) (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M))
    (hG0 : G ≠ 0) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (U : Set VF₁) (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUcl : IsClopen U) (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (hU0 : ∀ x ∈ U, MvPolynomial.eval x G ≠ 0) :
    (oneVarDist G hG hG0).funct T hST (clopenIndicator T U hU hUcl hUb) =
      integralIFn T 1 (absPolyIFn S T hST G hG U hU hUcl hUb hU0) := by
  let f := clopenIndicator T U hU hUcl hUb
  obtain ⟨d⟩ := exists_sdata f
  let A := oneVarData S G hG hG0
  let c : OneVarScale T := ⟨d.r, d.hr0, d.hr⟩
  let e : OneVarScale T := ⟨d.e₁, d.he₁0, d.he₁⟩
  let h := (A.bc hST).radius.finer c
  let E := c.larger e
  have hbc : ifnBc (sce_le hST d.hr d.he₁) ((oneVarPieces A).piece d.r d.e₁ d.hr0 d.he₁0) =
      cutoffPiece (A.bc hST) h E :=
    oneVarPiece_bc A hST c e
  change (oneVarPieces A).toDist.funct T hST f = _
  rw [(oneVarPieces A).funct_toDist T hST f d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁
    (Dist.suppIn_box d.supp) d.const, hbc]
  congr 1
  apply ifn_ext
  intro x
  rw [valueKCC_mulIFn, valueKCC_absPolyIFn]
  have hf : ∀ y, valueKCC f y = if y ∈ U then 1 else 0 := valueKCC_clopenIndicator _ _ _ _
  rw [hf]
  by_cases hx : x ∈ U
  · have hxbox : InBox E.point x := by
      have hxe : InBox d.e₁ x := by
        by_contra hnot
        have hv := Dist.suppIn_box d.supp x hnot
        rw [hf, ite_eq_left hx] at hv
        let := kcc_nontrivial (ext0 T x)
        exact one_ne_zero hv
      exact fun i => (hxe i).trans (le_maxPt_right _ _)
    have hxroot : x ∉ oneVarTube G h.point := by
      rintro ⟨z, hz, hxz⟩
      apply hU0 (fun _ => z) _ hz
      exact indicator_mem_of_const hf d.const hx fun i => by
        rw [Subsingleton.elim i 0]
        exact hxz.trans_le (minPt_le_right _ _)
    have hxweight : x ∈ weightDomain G (A.bc hST).radius.point h.point E.point :=
      ⟨Or.inl hxbox, hxroot⟩
    rw [ite_eq_left hx, one_mul, cutoffPiece, valueKCC_sub', valueKCC_mulIFn,
      valueKCC_tubeIndicator, ite_eq_right hxroot, zero_mul, sub_zero, valueKCC_cutoffWeight]
    simp only [absPolyValue, ite_eq_left hx, ite_eq_left hxweight]
  · rw [ite_eq_right hx, zero_mul, absPolyValue, ite_eq_right hx]

/-- Question C, polynomials in one variable. Any integrable function with
the prescribed absolute polynomial values has the integral given by the distribution
on the indicator of the set. -/
theorem oneVarDist_agree_of_values (G : Poly₁)
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) (hG0 : G ≠ 0)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (U : Set VF₁) (hU : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hUcl : IsClopen U) (hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (f : IFn T 1) (hf : ∀ x, valueKCC f x = absPolyValue T G (fun d => hST (hG d)) U x) :
    (oneVarDist G hG hG0).funct T hST (clopenIndicator T U hU hUcl hUb) = integralIFn T 1 f := by
  have hU0 := absPolyIFn_converse T G (fun d => hST (hG d)) hG0 hUcl.isOpen f hf
  rw [oneVarDist_agree G hG hG0 T hST U hU hUcl hUb hU0]
  congr 1
  exact ifn_ext fun x => (valueKCC_absPolyIFn S T hST G hG U hU hUcl hUb hU0 x).trans (hf x).symm

end Distribution

set_option pp.fullNames true

#print axioms oneVar_exists_radius
#print axioms oneVar_valuation_bound
#print axioms oneVarDist
#print axioms oneVarRadius
#print axioms oneVarRadius_spec
#print axioms oneVarDist_val
#print axioms oneVarDist_val_cases
#print axioms oneVarDist_agree
#print axioms oneVarDist_agree_of_values

end FourierSection5.Bdd
