import FourierSection3.Integrable

/-!
# Translations and reflections: change of variables with Jacobian `±1`

For a point `c` of `VFⁿ⁺¹` definable over the base, the maps `z ↦ z - c` (`r = false`) and
`z ↦ c - z` (`r = true`) are

* VF point maps (`affVFPointMap`), so functions pull back along them (`Fn.pull`, no Jacobian);
* Γ-definable bijections of `VFⁿ⁺¹` (`affBijection`), affine with linear part `±id`, so their
  Jacobian is `±1` (upstream `hasVFDerivativeAt_affine`, `pureJacobian_spec`).

A Jacobian factor `[r]₀` with `v(r) = 0` is `1` in `KRC` (`rv0_eq_one_of_vrv`: from
`𝐨_0 = [r]₀ 𝐨_0` and `𝐨_0 = 𝐪⁻¹`, Section 2). Hence the Jacobian transform of `f` along the
bijection is the pullback along its inverse, and **the integral is invariant**:
`∫ f(z - c) = ∫ f(z)` and `∫ f(c - z) = ∫ f(z)` (`integral_pull_aff`). This is the change of
variables for translations and reflections, used in Theorem 3.5 and Lemmas 3.14 and 3.15.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier
  PresentedSet pointSpace subCode subCode_eq subCode_definable rawProj RawFun)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### `[r]₀ = 1` when `v(r) = 0` -/

/-- **A degree-zero factor of value `0` is trivial in `KRC`.** -/
theorem rv0_eq_one_of_vrv (S : Setting M) (c : S.RVUnit)
    (h : Values.vrv c.val = (1 : Values.Gamma (M := M)).val) : S.rv0 c = 1 := by
  have h1 : (1 : Values.Gamma (M := M)) ∈ S.base.gamma := S.gamma_one_mem
  have hscale := S.oBall_scale c h1 h1 (by rw [h, Values.gamma_val_one, one_mul])
  have hunit := S.oBall_of_unit (RVUnit.one S) h1 (by
    show (1 : Values.Gamma (M := M)).val = Values.vrv (1 : CanonicalRV.RVSort M)
    rw [RVOperations.vrv_one, Values.gamma_val_one])
  rw [S.rv0_one', one_mul] at hunit
  rw [hunit] at hscale
  have hq : IsUnit S.qInv := Units.isUnit ((KRCRing.qUnit _ _ _)⁻¹)
  exact (IsUnit.mul_eq_right hq).mp hscale.symm

/-! ### The affine maps `z ↦ z - c`, `z ↦ c - z` -/

/-- `x - c` (`r = false`) or `c - x` (`r = true`). -/
def affScalar (r : Bool) (c x : VFType (M := M)) : VFType (M := M) := if r then c - x else x - c

theorem affScalar_false (c x : VFType (M := M)) : affScalar false c x = x - c := rfl
theorem affScalar_true (c x : VFType (M := M)) : affScalar true c x = c - x := rfl

/-- The codes of `affScalar r c x`. -/
def affCode (r : Bool) (c x : M) : M := if r then subCode c x else subCode x c

theorem affCode_eq (r : Bool) (c x : VFType (M := M)) :
    affCode r c.val x.val = (affScalar r c x).val := by
  cases r
  · exact subCode_eq x c
  · exact subCode_eq c x

theorem affCode_definable (Sx : Set M) {α : Type} (i : α) (c : M) (hc : c ∈ Sx) (r : Bool) :
    RawFun Sx α (fun z => affCode r c (z i)) := by
  have hsub := subCode_definable (M := M) Sx (0 : Fin 2) (1 : Fin 2)
  letI := CanonicalStructure.normalize (M := M)
  cases r
  · have hg : Sx.DefinableMap LRV (fun z : α → M => (![z i, c] : Fin 2 → M)) := by
      intro j
      fin_cases j
      · exact Set.DefinableFun.proj LRV
      · exact definableFun_const LRV _ hc
    exact Set.DefinableFun.comp hg hsub
  · have hg : Sx.DefinableMap LRV (fun z : α → M => (![c, z i] : Fin 2 → M)) := by
      intro j
      fin_cases j
      · exact definableFun_const LRV _ hc
      · exact Set.DefinableFun.proj LRV
    exact Set.DefinableFun.comp hg hsub

section PointMaps

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

variable {N a : ℕ}

/-- The codes of `(z, ρ) ↦ (affScalar r c z, ρ)`. -/
def affCodes (r : Bool) (c : Fin N → VFType (M := M)) (z : Fin N ⊕ Fin a → M) : Fin N ⊕ Fin a → M :=
  Sum.elim (fun i => affCode r (c i).val (z (.inl i))) (fun l => z (.inr l))

/-- **`(z, ρ) ↦ (z - c, ρ)` or `(c - z, ρ)`**, a map definable over any set containing `c`. -/
def affPointMap (r : Bool) (c : Fin N → VFType (M := M)) (Sx : Set M) (hc : ∀ i, (c i).val ∈ Sx) :
    Map (PresentedSet.univ (pointSpace (M := M) N a) Sx) (PresentedSet.univ (pointSpace (M := M) N a) Sx) :=
  Map.ofCodes _
    (fun q => (fun i => affScalar r (c i) (show VF (M := M) from q.1 i), q.2))
    (affCodes r c)
    (by
      intro i
      cases i with
      | inl i => exact affCode_definable Sx (Sum.inl i) (c i).val (hc i) r
      | inr i => exact rawProj (α := Fin N ⊕ Fin a) Sx (Sum.inr i))
    (by
      intro q
      refine ⟨fun i => ?_, fun i => q.property.2 i⟩
      simp only [affCodes, Sum.elim_inl, Function.comp_apply]
      let x : VF (M := M) := ⟨q.val (.inl i), by
        simpa [Function.comp_def, sortEval, iVF] using q.property.1 i⟩
      rw [show q.val (.inl i) = x.val from rfl, affCode_eq]
      exact (affScalar r (c i) x).property)
    (by
      intro q
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      exact affCode_eq r (c i) ⟨q.val (.inl i), q.property.1 i⟩)

theorem affPointMap_value (r : Bool) (c : Fin N → VFType (M := M)) (Sx : Set M) (hc : ∀ i, (c i).val ∈ Sx)
    (q : PresentedSet.univ (pointSpace (M := M) N a) Sx) :
    (affPointMap r c Sx hc q).val = (fun i => affScalar r (c i) (show VF (M := M) from q.val.1 i), q.val.2) :=
  rfl

end PointMaps

variable (S : Setting M) {n : ℕ}

theorem affScalar_mem {T : Setting M} (r : Bool) {c x : VFType (M := M)} (hc : c.val ∈ T.base.real)
    (hx : x.val ∈ T.base.real) : (affScalar r c x).val ∈ T.base.real := by
  cases r
  · exact sub_mem_base T hx hc
  · exact sub_mem_base T hc hx

/-- **`z ↦ z - c` or `z ↦ c - z` as a VF point map** (`c` definable over the base). -/
def affVFPointMap (r : Bool) (c : Fin (n+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ S.base.real) :
    S.VFPointMap n n where
  toFun z i := affScalar r (c i) (z i)
  map _ := affPointMap r c S.base.real hc
  map_val _ _ := rfl
  mem z i := affScalar_mem r ((S.le_extendVF z).real (hc i)) (S.extendVF_contains z i)

/-! ### The affine maps as Γ-definable bijections -/

open SpecialTransformations.Section4 (rawVFSpace vfValues vfValues_decode decode_vfValues vfValues_injective)

theorem affCode_definable_amb (hc : CanonicalStructure.IsCanonical (M := M)) (Sx : Set M) {α : Type}
    (i : α) (c : M) (hcS : c ∈ Sx) (r : Bool) :
    Sx.DefinableFun LRV (fun z : α → M => affCode r c (z i)) := by
  have h := affCode_definable Sx i c hcS r
  unfold RawFun at h
  rwa [SpecialTransformations.Section8.normalize_eq_of_isCanonical hc] at h

/-- `z ↦ z - c` or `z ↦ c - z` as a definable map of `VFⁿ⁺¹` over the code context. -/
def affVFMap (r : Bool) (c : Fin (n+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ S.codes) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := M) (n+1)) S.codes)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := M) (n+1)) S.codes) :=
  SpecialTransformations.DefinableGeometry.Map.ofCodes _
    (fun x i => affScalar r (c i) (x i))
    (fun z i => affCode r (c i).val (z i))
    (fun i => affCode_definable_amb S.hc S.codes i (c i).val (hc i) r)
    (by
      rintro ⟨_, x, rfl⟩
      exact ⟨fun i => affScalar r (c i) (x i), funext fun i => (affCode_eq r (c i) (x i)).symm⟩)
    (by
      rintro ⟨_, x, rfl⟩
      apply vfValues_injective
      rw [vfValues_decode]
      funext i
      change affCode r (c i).val (x i).val = (affScalar r (c i) _).val
      rw [decode_vfValues]
      exact affCode_eq r (c i) (x i))

theorem affVFMap_val (r : Bool) (c : Fin (n+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ S.codes) (x) :
    (affVFMap S r c hc x).val = fun i => affScalar r (c i) (x.val i) := rfl

/-- The parameters of the inverse map: `z ↦ z + c` is `z ↦ z - (-c)`; `z ↦ c - z` is an involution. -/
def invParam (r : Bool) (c : Fin (n+1) → VFType (M := M)) : Fin (n+1) → VFType (M := M) :=
  if r then c else -c

theorem affScalar_inv (r : Bool) (c x : VFType (M := M)) :
    affScalar r c (affScalar r (if r then c else -c) x) = x := by
  cases r
  · show (x - -c) - c = x
    rw [sub_neg_eq_add, add_sub_cancel_right]
  · show c - (c - x) = x
    rw [sub_sub_cancel]

theorem invParam_apply (r : Bool) (c : Fin (n+1) → VFType (M := M)) (i : Fin (n+1)) :
    invParam r c i = if r then c i else -c i := by
  cases r <;> rfl

theorem invParam_mem {T : Setting M} (r : Bool) (c : Fin (n+1) → VFType (M := M))
    (hc : ∀ i, (c i).val ∈ T.base.real) (i : Fin (n+1)) : (invParam r c i).val ∈ T.base.real := by
  rw [invParam_apply]
  cases r
  · exact neg_mem_base T (hc i)
  · exact hc i

theorem codes_of_real (c : Fin (n+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ S.base.real) :
    ∀ i, (c i).val ∈ S.codes :=
  fun i => gamma_named_code_context_base S.C S.Ξ S.hΞ (hc i)

/-- **`z ↦ z - c` or `z ↦ c - z` as a Γ-definable bijection of `VFⁿ⁺¹`.** -/
def affBijection (r : Bool) (c : Fin (n+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ S.base.real) :
    GammaFun.GammaVFBijection S.C S.Ξ S.hΞ (GammaFun.GammaVFSet.univ S.C S.Ξ S.hΞ n)
      (GammaFun.GammaVFSet.univ S.C S.Ξ S.hΞ n) where
  map := affVFMap S r c (codes_of_real S c hc)
  bijective := by
    constructor
    · intro x y h
      apply Subtype.ext
      have he := congrArg Subtype.val h
      funext i
      have hi := congrFun he i
      change affScalar r (c i) (x.val i) = affScalar r (c i) (y.val i) at hi
      cases r
      · exact sub_left_injective hi
      · exact sub_right_injective hi
    · intro y
      refine ⟨⟨fun i => affScalar r (invParam r c i) (y.val i), Set.mem_univ _⟩, Subtype.ext ?_⟩
      funext i
      change affScalar r (c i) (affScalar r (invParam r c i) (y.val i)) = y.val i
      rw [invParam_apply]
      exact affScalar_inv r (c i) (y.val i)
  gamma := by
    apply SpecialTransformations.Section5.GammaGraphDefinable.congr (gamma_global_map_graph (B := S.base)
      (affPointMap (a := 0) r c S.base.real hc))
    intro p q
    constructor
    · intro h
      refine ⟨⟨p.1, Set.mem_univ _⟩, rfl, ?_⟩
      exact congrArg Prod.fst h
    · rintro ⟨u, hu, hq⟩
      rw [affPointMap_value]
      refine Prod.ext ?_ (funext fun i => i.elim0)
      rw [← hq, affVFMap_val, hu]

/-! ### The Jacobian is `±1` -/

/-- The linear part `±id`. -/
def affLinear (r : Bool) : (Fin (n+1) → VFType (M := M)) →ₗ[VFType (M := M)] (Fin (n+1) → VFType (M := M)) :=
  if r then -LinearMap.id else LinearMap.id

/-- The constant part. -/
def affConst (r : Bool) (c : Fin (n+1) → VFType (M := M)) : Fin (n+1) → VFType (M := M) :=
  if r then c else -c

theorem affScalar_eq_affine (r : Bool) (c x : Fin (n+1) → VFType (M := M)) :
    (fun i => affScalar r (c i) (x i)) = affLinear r x + affConst r c := by
  funext i
  cases r
  · show x i - c i = (LinearMap.id x + -c) i
    simp [sub_eq_add_neg]
  · show c i - x i = ((-LinearMap.id) x + c) i
    simp [sub_eq_neg_add]

theorem affBijection_hasDeriv (r : Bool) (c : Fin (n+1) → VFType (M := M))
    (hc : ∀ i, (c i).val ∈ S.base.real) (p) :
    SpecialTransformations.Section9.HasMixedVFDerivativeAt
      (pureVFMixedMap (affBijection S r c hc).map) p (affLinear r) := by
  refine ⟨fun x => affLinear r x + affConst r c, ⟨1, fun x _ => ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, ?_⟩⟩,
    SpecialTransformations.Section9.hasVFDerivativeAt_affine _ _ _⟩
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  exact affScalar_eq_affine r c x

theorem affLinear_det_value (r : Bool) :
    Values.vrv (CanonicalRV.encodedRv (LinearMap.toMatrix' (affLinear (M := M) (n := n) r)).det) = 1 := by
  have hv : ∀ t : VFType (M := M), t = 1 ∨ t = -1 → Values.vrv (CanonicalRV.encodedRv t) = 1 := by
    rintro t (rfl | rfl)
    · exact Values.vf_value_one
    · exact (SpecialTransformations.Section9.vfValue_neg (1 : VFType (M := M))).trans Values.vf_value_one
  apply hv
  cases r
  · left
    show (LinearMap.toMatrix' (LinearMap.id : (Fin (n+1) → VFType (M := M)) →ₗ[VFType (M := M)] _)).det = 1
    rw [LinearMap.toMatrix'_id, Matrix.det_one]
  · show (LinearMap.toMatrix' (-LinearMap.id : (Fin (n+1) → VFType (M := M)) →ₗ[VFType (M := M)] _)).det = 1 ∨
      (LinearMap.toMatrix' (-LinearMap.id : (Fin (n+1) → VFType (M := M)) →ₗ[VFType (M := M)] _)).det = -1
    rw [map_neg, LinearMap.toMatrix'_id, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin]
    exact neg_one_pow_eq_or (VFType (M := M)) (n+1)

theorem affLinear_det_ne_zero (r : Bool) :
    (LinearMap.toMatrix' (affLinear (M := M) (n := n) r)).det ≠ 0 := by
  intro h
  have := affLinear_det_value (M := M) (n := n) r
  rw [h, RVOperations.rv_zero, RVOperations.vrv_zero] at this
  exact SpecialTransformations.Section9.finiteValue_ne_zero (1 : Values.Gamma (M := M)) this.symm

/-- **The Jacobian factor of an affine map is trivial**: `[c(y)⁻¹]₀ = 1`. -/
theorem rv0_jacUnit_aff (r : Bool) (c : Fin (n+1) → VFType (M := M))
    (hc : ∀ i, (c i).val ∈ S.base.real) (y) :
    (S.extendVF y.val).rv0 (S.jacUnit (affBijection S r c hc) y) = 1 := by
  apply rv0_eq_one_of_vrv
  have hd : Values.vrv (S.jacDensity (affBijection S r c hc) y) = 1 := by
    rw [jacDensity, jacobian_value_density_form_of_derivative _ _
      ((affBijection S r c hc).pureJacobian_spec S.hc S.C S.Ξ S.hΞ) _ (affLinear r)
      (affBijection_hasDeriv S r c hc _) (affLinear_det_ne_zero r)]
    exact affLinear_det_value r
  have hne : S.jacDensity (affBijection S r c hc) y ≠ 0 :=
    (jacobianValueDensityForm ((affBijection S r c hc).pureJacobian S.hc S.C S.Ξ S.hΞ)).nonzero _
  show Values.vrv (S.jacDensity (affBijection S r c hc) y)⁻¹ = (1 : Values.Gamma (M := M)).val
  have hm := RVOperations.vrv_mul (S.jacDensity (affBijection S r c hc) y)
    (S.jacDensity (affBijection S r c hc) y)⁻¹
  rw [mul_inv_cancel₀ hne, RVOperations.vrv_one, hd, one_mul] at hm
  rw [← hm, Values.gamma_val_one]

/-! ### Change of variables -/

theorem affBijection_inverse (r : Bool) (c : Fin (n+1) → VFType (M := M))
    (hc : ∀ i, (c i).val ∈ S.base.real) (y) :
    ((affBijection S r c hc).map.inverse (affBijection S r c hc).bijective y).val =
      fun i => affScalar r (invParam r c i) (y.val i) := by
  have h1 := SpecialTransformations.DefinableGeometry.Map.apply_inverse
    (affBijection S r c hc).map (affBijection S r c hc).bijective y
  have h2 : (affBijection S r c hc).map ⟨fun i => affScalar r (invParam r c i) (y.val i), Set.mem_univ _⟩ = y := by
    apply Subtype.ext
    funext i
    change affScalar r (c i) (affScalar r (invParam r c i) (y.val i)) = y.val i
    rw [invParam_apply]
    exact affScalar_inv r (c i) (y.val i)
  exact congrArg Subtype.val ((affBijection S r c hc).bijective.1 (h1.trans h2.symm))

/-- Values at equal points, base-changed to a common base, agree. -/
theorem krcExt_value_congr {T : Setting M} {k : ℕ} (f : S.Fn k) {z z' : Fin (k+1) → VFType (M := M)}
    (e : z = z') (h : (S.extendVF z).Le T) (h' : (S.extendVF z').Le T) :
    krcExt h (f.value z) = krcExt h' (f.value z') := by
  subst e; rfl

/-- **Pulling back along an affine map is its inverse's Jacobian transform.** -/
theorem pull_aff_eq_jacobian (r : Bool) (c : Fin (n+1) → VFType (M := M))
    (hc : ∀ i, (c i).val ∈ S.base.real) (f : S.Fn n) :
    f.pull (affVFPointMap S r (invParam r c) (invParam_mem r c hc)) =
      Fn.jacobian (affBijection S r c hc) f := by
  apply Fn.ext
  intro y
  have hy : y ∈ (GammaFun.GammaVFSet.univ S.C S.Ξ S.hΞ n).set.carrier := Set.mem_univ _
  have hinv := affBijection_inverse S r c hc ⟨y, hy⟩
  have h1 := rv0_jacUnit_aff S r c hc ⟨y, hy⟩
  calc (f.pull (affVFPointMap S r (invParam r c) (invParam_mem r c hc))).value y
      = krcExt ((affVFPointMap S r (invParam r c) (invParam_mem r c hc)).le y)
          (f.value ((affVFPointMap S r (invParam r c) (invParam_mem r c hc)).toFun y)) :=
        Fn.value_pull _ f y
    _ = krcExt (S.le_preimg (affBijection S r c hc) ⟨y, hy⟩)
          (f.value ((affBijection S r c hc).map.inverse (affBijection S r c hc).bijective ⟨y, hy⟩).val) :=
        krcExt_value_congr S f hinv.symm _ _
    _ = (S.extendVF y).rv0 (S.jacUnit (affBijection S r c hc) ⟨y, hy⟩) *
          krcExt (S.le_preimg (affBijection S r c hc) ⟨y, hy⟩)
            (f.value ((affBijection S r c hc).map.inverse (affBijection S r c hc).bijective ⟨y, hy⟩).val) :=
        (one_mul _).symm.trans (congrArg (· * _) h1.symm)
    _ = (Fn.jacobian (affBijection S r c hc) f).value y :=
        (Fn.value_jacobian_mem (affBijection S r c hc) f ⟨y, hy⟩).symm

/-- Pullbacks along point maps with the same underlying function agree. -/
theorem pull_congr {m k : ℕ} (θ θ' : S.VFPointMap m k) (h : ∀ z, θ.toFun z = θ'.toFun z) (f : S.Fn k) :
    f.pull θ = f.pull θ' :=
  Fn.ext fun z => (Fn.value_pull θ f z).trans
    ((krcExt_value_congr S f (h z) _ _).trans (Fn.value_pull θ' f z).symm)

/-- **Translation and reflection invariance of the integral** (for the maps `z ↦ z - c`,
`z ↦ c - z`, `c` definable): `∫ f(z - c) = ∫ f` and `∫ f(c - z) = ∫ f`. -/
theorem integral_pull_aff (r : Bool) (c : Fin (n+1) → VFType (M := M))
    (hc : ∀ i, (c i).val ∈ S.base.real) (f : S.Fn n) :
    (f.pull (affVFPointMap S r c hc)).integral = f.integral := by
  have hc' : ∀ i, (invParam r c i).val ∈ S.base.real := invParam_mem r c hc
  have hcc : ∀ i, invParam r (invParam r c) i = c i := by
    intro i
    rw [invParam_apply, invParam_apply]
    cases r
    · exact neg_neg _
    · rfl
  have h := pull_aff_eq_jacobian S r (invParam r c) hc' f
  have e := pull_congr S (affVFPointMap S r c hc)
    (affVFPointMap S r (invParam r (invParam r c)) (invParam_mem r _ hc'))
    (fun z => funext fun i => by
      show affScalar r (c i) (z i) = affScalar r (invParam r (invParam r c) i) (z i)
      rw [hcc i]) f
  rw [e, h, Fn.integral_jacobian _ f (Fn.mem_onSet_univ f)]

end FourierSection3
