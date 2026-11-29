import FourierSection2.Example218Volumes
import FourierSection2.ChangeOfVariables
import Section9.PolynomialDifferentiation

/-!
# Changes of variables by polynomial maps

A `GammaVFBijection` (upstream's input to the change of variables, `Fn.jacobian`) for a map
`x ↦ P(x)` given by polynomials with coefficients in `VF(S)`, on an open set
`X_I = {x : xᵢ ≠ 0 for i ∈ I}` that it maps bijectively onto itself (`polyBijection`). Its
Jacobian at `x` is the determinant of the matrix of formal partial derivatives
(`jacDensity_polyBijection`), by upstream `hasVFDerivativeAt_aeval` and the specification of
`pureJacobian`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### Raw `VF` sets -/

section RawSets

open SpecialTransformations.DefinableGeometry SpecialTransformations.Section4

omit hM in
/-- A raw `VF` set given by a definable condition on the codes. -/
def vfDefSetOfCode (S : Set M) {n : ℕ} (C : Set (Fin n → M)) (hC : S.Definable LRV C) :
    DefSet (rawVFSpace (M := M) n) S where
  carrier := {t | vfValues t ∈ C}
  definable := by
    change S.Definable LRV _
    convert ((rawVFSpace (M := M) n).domain_definable.mono (Set.empty_subset S)).inter hC using 1
    ext z
    constructor
    · rintro ⟨hz, hmem⟩
      refine ⟨hz, ?_⟩
      change vfValues ((rawVFSpace n).decode ⟨z, hz⟩) ∈ C at hmem
      rwa [vfValues_decode] at hmem
    · rintro ⟨hz, hmem⟩
      refine ⟨hz, ?_⟩
      change vfValues ((rawVFSpace n).decode ⟨z, hz⟩) ∈ C
      rwa [vfValues_decode]

omit hM in
theorem vfZero_coordinate_definable (S : Set M) {ι : Type} (i : ι) :
    S.Definable LRV {z : ι → M | z i = iVFZero} := by
  have hc : S.DefinableFun LRV (fun _ : ι → M => iVFZero) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfZero)).comp
      (show S.DefinableMap LRV (fun _ : ι → M => Fin.elim0) from fun j => j.elim0)
  exact (Set.DefinableFun.proj LRV).ofPred_eq hc

omit hM in
theorem nonzero_codes_definable (S : Set M) {n : ℕ} (I : Finset (Fin n)) :
    S.Definable LRV {z : Fin n → M | ∀ i ∈ I, z i ≠ iVFZero} := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I _ ih =>
    convert ((vfZero_coordinate_definable S j).compl).inter ih using 1
    ext z
    simp only [Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_compl_iff]

/-- `X_I = {x : xᵢ ≠ 0 for i ∈ I}` as a raw set. -/
def nzSet (S : Set M) {n : ℕ} (I : Finset (Fin n)) : DefSet (rawVFSpace (M := M) n) S :=
  vfDefSetOfCode S {z | ∀ i ∈ I, z i ≠ iVFZero} (nonzero_codes_definable S I)

theorem mem_nzSet (S : Set M) {n : ℕ} (I : Finset (Fin n)) (x : Fin n → VFType (M := M)) :
    x ∈ (nzSet S I).carrier ↔ ∀ i ∈ I, x i ≠ 0 := by
  show (∀ i ∈ I, (x i).val ≠ iVFZero) ↔ _
  refine forall₂_congr fun i _ => ?_
  constructor
  · intro h h0; exact h (by rw [h0]; rfl)
  · intro h h0; exact h (Subtype.ext h0)

end RawSets

/-! ### `Γ`-certificates through `x ↦ rv(x)` -/

section Gamma

open SpecialTransformations.Section5

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

/-- **`x ↦ (rv x₀, …, rv xₙ)`**, a real-definable map. -/
def rvPointMap (S : Set M) (n : ℕ) :
    Map (PresentedSet.univ (pointSpace (M := M) n 0) S) (PresentedSet.univ (pointSpace (M := M) 0 n) S) :=
  Map.ofCodes _
    (fun q => (Fin.elim0, fun i => CanonicalRV.encodedRv (q.1 i)))
    (fun z => Sum.elim Fin.elim0 (fun i => rvCode (z (.inl i))))
    (by
      intro i
      cases i with
      | inl i => exact i.elim0
      | inr i => exact rvCode_definable (α := Fin n ⊕ Fin 0) S (Sum.inl i))
    (by
      intro c
      refine ⟨fun i => i.elim0, fun i => ?_⟩
      have hv : iVF (c.val (.inl i)) := by
        simpa [Function.comp_def, sortEval, iVF] using c.property.1 i
      show iRV (rvCode (c.val (.inl i)))
      rw [rvCode_eq _ hv]
      exact (CanonicalRV.encodedRv (⟨c.val (.inl i), hv⟩ : VF (M := M))).property)
    (by
      intro c
      refine Prod.ext (funext fun i => i.elim0) ?_
      funext i
      apply Subtype.ext
      have hv : iVF (c.val (.inl i)) := by
        simpa [Function.comp_def, sortEval, iVF] using c.property.1 i
      show rvCode (c.val (.inl i)) = _
      exact rvCode_eq _ hv)

theorem rvPointMap_value (S : Set M) (n : ℕ) (q : PresentedSet.univ (pointSpace (M := M) n 0) S) :
    (rvPointMap S n q).val = (Fin.elim0, fun i => CanonicalRV.encodedRv (q.val.1 i)) := rfl

/-- The `RV` set `{t : tᵢ ≠ 0 for i ∈ I}`. -/
def rvNonzeroSet (S : Set M) {n : ℕ} (I : Finset (Fin n)) :
    SpecialTransformations.DefinableGeometry.DefSet (SpecialTransformations.Section4.rawRVSpace (M := M) n) S :=
  SpecialTransformations.Section4.rvDefSetOfCode S {z | ∀ i ∈ I, z i ≠ iRVZero} (by
    induction I using Finset.induction_on with
    | empty => simp
    | insert j I _ ih =>
      convert ((SpecialTransformations.Section4.rvZero_coordinate_definable S j).compl).inter ih using 1
      ext z
      simp only [Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_compl_iff])

/-- **`X_I` is `Γ`-definable** (indeed real-definable). -/
theorem nzSet_gamma (hc : CanonicalStructure.IsCanonical (M := M)) (B : Base (M := M)) (S0 : Set M)
    {n : ℕ} (I : Finset (Fin n)) :
    GammaSetDefinable B {p : Point (M := M) n 0 | p.1 ∈ (nzSet S0 I).carrier} := by
  have L := gammaLogicInput B
  have hN : GammaSetDefinable B {p : Point (M := M) 0 n |
      p.2 ∈ @SpecialTransformations.DefinableGeometry.DefSet.carrier LRV M
        (@CanonicalStructure.normalize M sM) _ B.real
        (@rvNonzeroSet M (@CanonicalStructure.normalize M sM) B.real n I)} := gamma_rv_set_of_real _
  have hC : GammaSetDefinable B {p : Point (M := M) 0 n | p.2 ∈ (rvNonzeroSet B.real I).carrier} := by
    convert hN using 1
    ext p
    change (∀ i ∈ I, (p.2 i).val ≠ @iRVZero M sM) ↔ (∀ i ∈ I, (p.2 i).val ≠ @iRVZero M
      (@CanonicalStructure.normalize M sM))
    rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical hc]
  have h := L.preimage_real (rvPointMap B.real n) hC
  convert h using 1
  ext p
  rw [Set.mem_ofPred_eq, mem_nzSet]
  constructor
  · intro hp
    refine ⟨⟨p, Set.mem_univ _⟩, rfl, ?_⟩
    rw [rvPointMap_value]
    intro i hi h0
    apply (RVOperations.rv_ne_zero (p.1 i)).mpr (hp i hi)
    apply Subtype.ext
    exact h0.trans RVOperations.zero_val.symm
  · rintro ⟨a, rfl, ha⟩
    rw [rvPointMap_value] at ha
    intro i hi
    have h1 := ha i hi
    intro h0
    apply h1
    show (CanonicalRV.encodedRv (a.val.1 i)).val = iRVZero
    rw [h0]
    exact (CanonicalRV.encodedRv_zero_iff _).mpr rfl

/-- **`(x, r) ↦ (P(x), r)`** for polynomials with coefficients in `S`, a real-definable map
(as upstream `mvPolynomialTupleMap`, keeping the `RV` labels). -/
def polyPointMap (S : Set M) {n a : ℕ} (P : Fin n → MvPolynomial (Fin n) (VF (M := M)))
    (hP : ∀ i d, ((P i).coeff d).val ∈ S) :
    Map (PresentedSet.univ (pointSpace (M := M) n a) S) (PresentedSet.univ (pointSpace (M := M) n a) S) :=
  Map.ofCodes _ (fun q => (fun i => MvPolynomial.eval (vfAt q) (P i), q.2))
    (fun z => Sum.elim (fun i => mvPolynomialCode (P i) z) (fun l => z (.inr l)))
    (by
      intro i
      cases i with
      | inl i => exact mvPolynomialCode_definable (P i) (hP i)
      | inr l => exact rawProj (α := Fin n ⊕ Fin a) S (Sum.inr l))
    (by
      intro c
      refine ⟨fun i => ?_, fun l => c.property.2 l⟩
      change iVF (mvPolynomialCode (P i) c.val)
      rw [mvPolynomialCode_eq (P i) c.val (vfAt (pDecode (pointSpace n a) c)) (fun _ => rfl)]
      exact (MvPolynomial.eval (vfAt (pDecode (pointSpace n a) c)) (P i)).property)
    (by
      intro c
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      exact mvPolynomialCode_eq (P i) c.val (vfAt (pDecode (pointSpace n a) c)) (fun _ => rfl))

theorem polyPointMap_value (S : Set M) {n a : ℕ} (P : Fin n → MvPolynomial (Fin n) (VF (M := M)))
    (hP : ∀ i d, ((P i).coeff d).val ∈ S) (q : PresentedSet.univ (pointSpace (M := M) n a) S) :
    (polyPointMap S P hP q).val = (fun i => MvPolynomial.eval (vfAt q.val) (P i), q.val.2) := rfl

end Gamma

namespace Setting

variable (S : Setting M)

/-- `X_I` as a `Γ`-`VF` set over `S`. -/
def nzVFSet {n : ℕ} (I : Finset (Fin (n+1))) : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n :=
  ⟨nzSet S.codes I, nzSet_gamma S.hc S.base S.codes I⟩

variable {n : ℕ} (I : Finset (Fin (n+1)))

/-- `X_I` as a native set over the code context. -/
def nzDefSet : SpecialTransformations.Section5.DefSet (M := M) S.codes (n+1) 0 :=
  SpecialTransformations.Section5.PresentedSet.mk
    {p : SpecialTransformations.Section5.Point (M := M) (n+1) 0 | p.1 ∈ (nzSet S.codes I).carrier}
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names (nzSet_gamma S.hc S.base S.codes I))
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

/-- **A polynomial self-map of `X_I`.** -/
structure PolyMap (S : Setting M) {n : ℕ} (I : Finset (Fin (n+1))) where
  P : Fin (n+1) → MvPolynomial (Fin (n+1)) (VFType (M := M))
  coeff : ∀ i d, ((P i).coeff d).val ∈ S.base.real
  maps : ∀ x : Fin (n+1) → VFType (M := M), (∀ i ∈ I, x i ≠ 0) →
    ∀ i ∈ I, MvPolynomial.eval x (P i) ≠ 0
  inj : ∀ x x' : Fin (n+1) → VFType (M := M), (∀ i ∈ I, x i ≠ 0) → (∀ i ∈ I, x' i ≠ 0) →
    (fun i => MvPolynomial.eval x (P i)) = (fun i => MvPolynomial.eval x' (P i)) → x = x'
  surj : ∀ y : Fin (n+1) → VFType (M := M), (∀ i ∈ I, y i ≠ 0) →
    ∃ x : Fin (n+1) → VFType (M := M), (∀ i ∈ I, x i ≠ 0) ∧ (fun i => MvPolynomial.eval x (P i)) = y

variable {S I}

/-- The evaluation `x ↦ P(x)`. -/
def PolyMap.eval (φ : S.PolyMap I) (x : Fin (n+1) → VFType (M := M)) : Fin (n+1) → VFType (M := M) :=
  fun i => MvPolynomial.eval x (φ.P i)

theorem PolyMap.coeff_codes (φ : S.PolyMap I) (i : Fin (n+1)) (d : Fin (n+1) →₀ ℕ) :
    ((φ.P i).coeff d).val ∈ S.codes :=
  gamma_named_code_context_base S.C S.Ξ S.hΞ (φ.coeff i d)

/-- The native map `X_I → X_I`. -/
def PolyMap.sec5 (φ : S.PolyMap I) :
    SpecialTransformations.Section5.Map (S.nzDefSet I) (S.nzDefSet I) :=
  @SpecialTransformations.DefinableGeometry.Map.corestrict LRV M (CanonicalStructure.normalize (M := M))
    _ _ _ _ _ _
    (@SpecialTransformations.DefinableGeometry.Map.restrict LRV M (CanonicalStructure.normalize (M := M))
      _ _ _ _ _ _ (polyPointMap S.codes φ.P φ.coeff_codes) (Set.subset_univ _)) (fun a => by
    show (fun i => MvPolynomial.eval (SpecialTransformations.Section5.vfAt a.val) (φ.P i)) ∈
      (nzSet S.codes I).carrier
    rw [mem_nzSet]
    have ha : a.val.1 ∈ (nzSet S.codes I).carrier := a.property
    rw [mem_nzSet] at ha
    exact φ.maps _ ha)

/-- **The raw map `X_I → X_I`.** -/
def PolyMap.raw (φ : S.PolyMap I) :
    SpecialTransformations.DefinableGeometry.Map (nzSet S.codes I) (nzSet S.codes I) :=
  ((SpecialTransformations.DefinableGeometry.Map.fst (SpecialTransformations.Section4.rawVFSpace (n+1))
    (SpecialTransformations.Section4.rawRVSpace 0) S.codes
    (SpecialTransformations.Section9.rawSpecialSet S.hc (S.nzDefSet I))).comp
      ((SpecialTransformations.Section9.rawSpecialMap S.hc φ.sec5).comp
        ((pureVFEmptyGraphMap (nzSet S.codes I)).corestrict (fun x => by
          show ((x.val, Fin.elim0) : (Fin (n+1) → VFType (M := M)) × (Fin 0 → CanonicalRV.RVSort M)) ∈
            {p : SpecialTransformations.Section5.Point (M := M) (n+1) 0 | p.1 ∈ (nzSet S.codes I).carrier}
          exact x.property)))).corestrict (fun x => by
    show (φ.sec5 _).val.1 ∈ (nzSet S.codes I).carrier
    exact (φ.sec5 _).property)

theorem PolyMap.raw_val (φ : S.PolyMap I) (x : nzSet (M := M) S.codes I) :
    (φ.raw x).val = φ.eval x.val := rfl

theorem PolyMap.raw_bijective (φ : S.PolyMap I) : Function.Bijective φ.raw := by
  constructor
  · intro x y h
    have hx := (mem_nzSet _ _ _).mp x.property
    have hy := (mem_nzSet _ _ _).mp y.property
    exact Subtype.ext (φ.inj _ _ hx hy (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx, hxy⟩ := φ.surj y.val ((mem_nzSet _ _ _).mp y.property)
    exact ⟨⟨x, (mem_nzSet _ _ _).mpr hx⟩, Subtype.ext hxy⟩

theorem PolyMap.raw_gamma (φ : S.PolyMap I) : PureVFMapGamma φ.raw S.base := by
  have L := SpecialTransformations.Section5.gammaLogicInput S.base
  have hg := gamma_global_map_graph (B := S.base) (polyPointMap S.base.real φ.P φ.coeff (a := 0))
  have hr := L.restrict_graph (nzSet_gamma S.hc S.base S.codes I) hg
  apply SpecialTransformations.Section5.GammaGraphDefinable.congr hr
  intro x y
  constructor
  · rintro ⟨hx, hxy⟩
    refine ⟨⟨x.1, hx⟩, rfl, ?_⟩
    rw [φ.raw_val]
    exact congrArg Prod.fst hxy
  · rintro ⟨u, hu, hv⟩
    refine ⟨?_, ?_⟩
    · show x.1 ∈ (nzSet S.codes I).carrier
      rw [← hu]; exact u.property
    · rw [polyPointMap_value]
      refine Prod.ext ?_ (funext fun i => i.elim0)
      show (fun i => MvPolynomial.eval x.1 (φ.P i)) = y.1
      rw [← hv, φ.raw_val, hu]
      rfl

/-- **The polynomial map as a `Γ`-`VF` bijection of `X_I`.** -/
def PolyMap.bij (φ : S.PolyMap I) : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ (S.nzVFSet I) (S.nzVFSet I) :=
  ⟨φ.raw, φ.raw_bijective, φ.raw_gamma⟩

/-- The matrix of formal partial derivatives of `P` at `x`. -/
def PolyMap.jacMatrix (φ : S.PolyMap I) (x : Fin (n+1) → VFType (M := M)) :
    Matrix (Fin (n+1)) (Fin (n+1)) (VFType (M := M)) :=
  Matrix.of fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (φ.P i))

/-- A radius of a ball around `a ∈ X_I` contained in `X_I`. -/
def nzRadius (J : Finset (Fin (n+1))) (a : Fin (n+1) → VFType (M := M)) : Values.Gamma (M := M) :=
  ∏ i ∈ J, max 1 (Example218.gammaOf (a i))

theorem le_nzRadius (J : Finset (Fin (n+1))) (a : Fin (n+1) → VFType (M := M)) (i : Fin (n+1))
    (hi : i ∈ J) : Example218.gammaOf (a i) ≤ nzRadius J a := by
  calc Example218.gammaOf (a i) ≤ max 1 (Example218.gammaOf (a i)) := le_max_right _ _
    _ ≤ nzRadius J a := by
      show _ ≤ ∏ j ∈ J, max 1 (Example218.gammaOf (a j))
      exact Finset.single_le_prod' (f := fun j => max 1 (Example218.gammaOf (a j)))
        (fun j _ => le_max_left _ _) hi

theorem vfBall_subset_nz (J : Finset (Fin (n+1))) (a : Fin (n+1) → VFType (M := M)) (ha : ∀ i ∈ J, a i ≠ 0)
    (x : Fin (n+1) → VFType (M := M)) (hx : x ∈ SpecialTransformations.Section9.vfBall a (nzRadius J a)) :
    ∀ i ∈ J, x i ≠ 0 := by
  intro i hi h0
  have h1 := hx i
  rw [h0, zero_sub, Example218.vfValue_neg] at h1
  have h2 := le_nzRadius J a i hi
  have h3 : (Example218.gammaOf (a i)).val ≤ (nzRadius J a).val := h2
  rw [Example218.gammaOf_val (ha i hi)] at h3
  exact absurd h1 (not_lt.mpr h3)

theorem PolyMap.hasDerivative (φ : S.PolyMap I)
    (p : ((nzSet S.codes I).prod (SpecialTransformations.DefinableGeometry.DefSet.univ
      (SpecialTransformations.Section4.rawRVSpace (M := M) 0) S.codes))) :
    SpecialTransformations.Section9.HasMixedVFDerivativeAt (pureVFMixedMap φ.raw) p
      (Matrix.toLin' (φ.jacMatrix p.val.1)) := by
  have hp : ∀ i ∈ I, p.val.1 i ≠ 0 := (mem_nzSet _ _ _).mp p.property.1
  refine ⟨fun x i => MvPolynomial.aeval x (φ.P i), ⟨nzRadius I p.val.1, fun x hx => ?_⟩, ?_⟩
  · have hxX : x ∈ (nzSet S.codes I).carrier := (mem_nzSet _ _ _).mpr (vfBall_subset_nz I _ hp x hx)
    refine ⟨⟨hxX, Set.mem_univ _⟩, ?_⟩
    refine Prod.ext ?_ (funext fun i => i.elim0)
    funext i
    show MvPolynomial.eval x (φ.P i) = MvPolynomial.aeval x (φ.P i)
    rfl
  · have h := SpecialTransformations.Section9.hasVFDerivativeAt_aeval φ.P p.val.1
    convert h using 2
    ext i j
    rfl

theorem krcExt_rv0' {T : Setting M} (h : S.Le T) (r : S.RVUnit) (r' : T.RVUnit) (hr : r'.val = r.val) :
    krcExt h (S.rv0 r) = T.rv0 r' := by
  rw [rv0, rv0, map_mul, krcExt_q, krcExt_krcOf, classExt_rvClass]
  congr 2
  let U₁ : GammaVolumeObjects T.base T.codes 0 :=
    ⟨(S.rescaleObj S.pointCoef r).val.extend h.codes,
      ((S.rescaleObj S.pointCoef r).property.extend h.codes).changeBase h.dom⟩
  show T.rvClass (T.toObj U₁) = _
  refine T.rvClass_eq_of_form U₁ (T.rescaleObj T.pointCoef r') rfl (fun u => ?_)
  change r'.val * 1 = r.val * 1
  rw [hr]

/-- **The Jacobian density of a polynomial bijection** at `y` is `rv` of the determinant of the
formal derivative at `φ⁻¹(y)`. -/
theorem PolyMap.jacDensity_eq (φ : S.PolyMap I) (y : (S.nzVFSet I).set)
    (h0 : (φ.jacMatrix (φ.bij.map.inverse φ.bij.bijective y).val).det ≠ 0) :
    S.jacDensity φ.bij y = CanonicalRV.encodedRv (φ.jacMatrix (φ.bij.map.inverse φ.bij.bijective y).val).det := by
  have h := jacobian_value_density_form_of_derivative (pureVFMixedMap φ.bij.map)
    (φ.bij.pureJacobian S.hc S.C S.Ξ S.hΞ) (φ.bij.pureJacobian_spec S.hc S.C S.Ξ S.hΞ)
    (pureVFEmptyGraphMap (S.nzVFSet I).set (φ.bij.map.inverse φ.bij.bijective y))
    (Matrix.toLin' (φ.jacMatrix (φ.bij.map.inverse φ.bij.bijective y).val))
    (φ.hasDerivative _) (by rw [LinearMap.toMatrix'_toLin']; exact h0)
  rw [LinearMap.toMatrix'_toLin'] at h
  exact h

end Setting

end FourierSection2
