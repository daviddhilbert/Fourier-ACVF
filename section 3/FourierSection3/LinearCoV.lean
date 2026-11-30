import FourierSection3.T35Main

/-!
# Linear changes of variables with determinant `±1`

A linear map `L` of `VFⁿ⁺¹` whose coordinates are terms (projections and differences, `VTm`), with an
inverse of the same kind and determinant `±1` (`LinTm`), is a `Γ`-definable bijection with trivial
Jacobian factor, so the integral is invariant under pulling back along it (`integral_pull_lin`).
This is the pattern of `AffineMaps` (translations) for linear maps; it is used for the change of
variables `(a, c, x) ↦ (a, x - a, a + c)` in Theorem 3.5.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier
  PresentedSet pointSpace rawProj RawFun)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {n : ℕ}

/-- **A linear change of variables given by terms**, with inverse and determinant `±1`. -/
structure LinTm (S : Setting M) (n : ℕ) where
  tm : Fin (n+1) → VTm M (n+1)
  tm' : Fin (n+1) → VTm M (n+1)
  base : ∀ i, (tm i).Base S.base.real
  base' : ∀ i, (tm' i).Base S.base.real
  L : (Fin (n+1) → VFType (M := M)) →ₗ[VFType (M := M)] (Fin (n+1) → VFType (M := M))
  eval : ∀ z i, (tm i).eval z = L z i
  inv : ∀ z i, (tm i).eval (fun j => (tm' j).eval z) = z i
  inv' : ∀ z i, (tm' i).eval (fun j => (tm j).eval z) = z i
  det : Values.vrv (CanonicalRV.encodedRv (LinearMap.toMatrix' L).det) = 1

variable {S}

open SpecialTransformations.Section4 (rawVFSpace vfValues vfValues_decode decode_vfValues vfValues_injective)

theorem tmCode_definable_amb (S : Setting M) (Sx : Set M) (t : VTm M (n+1)) (ht : t.Base Sx) :
    Sx.DefinableFun LRV (fun z : Fin (n+1) → M => t.code (a := 0) (Sum.elim z Fin.elim0)) := by
  have h := VTm.code_definable (a := 0) Sx t ht
  unfold RawFun at h
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical S.hc] at h
  have hg : Sx.DefinableMap LRV (fun z : Fin (n+1) → M => (Sum.elim z Fin.elim0 : Fin (n+1) ⊕ Fin 0 → M)) := by
    intro j
    cases j with
    | inl j => exact Set.DefinableFun.proj LRV
    | inr j => exact j.elim0
  exact Set.DefinableFun.comp hg h

theorem tm_code_eq (t : VTm M (n+1)) (x : Fin (n+1) → VFType (M := M)) :
    t.code (a := 0) (Sum.elim (fun i => (x i).val) Fin.elim0) = (t.eval x).val :=
  VTm.code_eval _ x (fun _ => rfl) t

/-- The term map as a definable map of `VFⁿ⁺¹` over the code context. -/
def linVFMap (tm : Fin (n+1) → VTm M (n+1)) (hb : ∀ i, (tm i).Base S.codes) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := M) (n+1)) S.codes)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := M) (n+1)) S.codes) :=
  SpecialTransformations.DefinableGeometry.Map.ofCodes _
    (fun x i => (tm i).eval x)
    (fun z i => (tm i).code (a := 0) (Sum.elim z Fin.elim0))
    (fun i => tmCode_definable_amb S S.codes (tm i) (hb i))
    (by
      rintro ⟨_, x, rfl⟩
      exact ⟨fun i => (tm i).eval x, funext fun i => (tm_code_eq (tm i) x).symm⟩)
    (by
      rintro ⟨_, x, rfl⟩
      apply vfValues_injective
      rw [vfValues_decode]
      funext i
      change (tm i).code (a := 0) (Sum.elim (fun j => (x j).val) Fin.elim0) = ((tm i).eval _).val
      rw [decode_vfValues]
      exact tm_code_eq (tm i) x)

theorem linVFMap_val (tm : Fin (n+1) → VTm M (n+1)) (hb : ∀ i, (tm i).Base S.codes) (x) :
    (linVFMap tm hb x).val = fun i => (tm i).eval x.val := rfl

theorem tmMap_value {a : ℕ} (tm : Fin (n+1) → VTm M (n+1)) (Sx : Set M) (hb : ∀ i, (tm i).Base Sx)
    (q : PresentedSet.univ (pointSpace (M := M) (n+1) a) Sx) :
    (tmMap tm Sx hb q).val =
      (fun i => (tm i).eval (fun j => (show SpecialTransformations.Section5.VF (M := M) from q.val.1 j)), q.val.2) :=
  rfl

theorem base_codes (Φ : LinTm S n) (i : Fin (n+1)) : (Φ.tm i).Base S.codes :=
  VTm.Base.mono (gamma_named_code_context_base S.C S.Ξ S.hΞ) (Φ.base i)

/-- **The linear map as a `Γ`-definable bijection of `VFⁿ⁺¹`.** -/
def linBijection (Φ : LinTm S n) :
    GammaFun.GammaVFBijection S.C S.Ξ S.hΞ (GammaFun.GammaVFSet.univ S.C S.Ξ S.hΞ n)
      (GammaFun.GammaVFSet.univ S.C S.Ξ S.hΞ n) where
  map := linVFMap Φ.tm (base_codes Φ)
  bijective := by
    constructor
    · intro x y h
      apply Subtype.ext
      have he := congrArg Subtype.val h
      funext i
      have hx := Φ.inv' x.val i
      have hy := Φ.inv' y.val i
      have hxy : (fun j => (Φ.tm j).eval x.val) = (fun j => (Φ.tm j).eval y.val) := he
      rw [← hx, ← hy, hxy]
    · intro y
      refine ⟨⟨fun i => (Φ.tm' i).eval y.val, Set.mem_univ _⟩, Subtype.ext ?_⟩
      funext i
      exact Φ.inv y.val i
  gamma := by
    apply SpecialTransformations.Section5.GammaGraphDefinable.congr (gamma_global_map_graph (B := S.base)
      (tmMap (a := 0) Φ.tm S.base.real Φ.base))
    intro p q
    constructor
    · intro h
      refine ⟨⟨p.1, Set.mem_univ _⟩, rfl, ?_⟩
      exact congrArg Prod.fst h
    · rintro ⟨u, hu, hq⟩
      rw [tmMap_value]
      refine Prod.ext ?_ (funext fun i => i.elim0)
      rw [← hq, linVFMap_val, hu]

theorem linBijection_hasDeriv (Φ : LinTm S n) (p) :
    SpecialTransformations.Section9.HasMixedVFDerivativeAt
      (pureVFMixedMap (linBijection Φ).map) p Φ.L := by
  refine ⟨fun x => Φ.L x + 0, ⟨1, fun x _ => ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, ?_⟩⟩,
    SpecialTransformations.Section9.hasVFDerivativeAt_affine _ _ _⟩
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  exact (funext fun i => Φ.eval x i : (fun i => (Φ.tm i).eval x) = Φ.L x).trans (add_zero _).symm

theorem linTm_det_ne_zero (Φ : LinTm S n) : (LinearMap.toMatrix' Φ.L).det ≠ 0 := by
  intro h
  have := Φ.det
  rw [h, RVOperations.rv_zero, RVOperations.vrv_zero] at this
  exact SpecialTransformations.Section9.finiteValue_ne_zero (1 : Values.Gamma (M := M)) this.symm

/-- **The Jacobian factor of the linear map is trivial.** -/
theorem rv0_jacUnit_lin (Φ : LinTm S n) (y) :
    (S.extendVF y.val).rv0 (S.jacUnit (linBijection Φ) y) = 1 := by
  apply rv0_eq_one_of_vrv
  have hd : Values.vrv (S.jacDensity (linBijection Φ) y) = 1 := by
    rw [jacDensity, jacobian_value_density_form_of_derivative _ _
      ((linBijection Φ).pureJacobian_spec S.hc S.C S.Ξ S.hΞ) _ Φ.L
      (linBijection_hasDeriv Φ _) (linTm_det_ne_zero Φ)]
    exact Φ.det
  have hne : S.jacDensity (linBijection Φ) y ≠ 0 :=
    (jacobianValueDensityForm ((linBijection Φ).pureJacobian S.hc S.C S.Ξ S.hΞ)).nonzero _
  show Values.vrv (S.jacDensity (linBijection Φ) y)⁻¹ = (1 : Values.Gamma (M := M)).val
  have hm := RVOperations.vrv_mul (S.jacDensity (linBijection Φ) y) (S.jacDensity (linBijection Φ) y)⁻¹
  rw [mul_inv_cancel₀ hne, RVOperations.vrv_one, hd, one_mul] at hm
  rw [← hm, Values.gamma_val_one]

theorem linBijection_inverse (Φ : LinTm S n) (y) :
    ((linBijection Φ).map.inverse (linBijection Φ).bijective y).val =
      fun i => (Φ.tm' i).eval y.val := by
  have h1 := SpecialTransformations.DefinableGeometry.Map.apply_inverse
    (linBijection Φ).map (linBijection Φ).bijective y
  have h2 : (linBijection Φ).map ⟨fun i => (Φ.tm' i).eval y.val, Set.mem_univ _⟩ = y := by
    apply Subtype.ext
    funext i
    exact Φ.inv y.val i
  exact congrArg Subtype.val ((linBijection Φ).bijective.1 (h1.trans h2.symm))

variable (S)

/-- The inverse map as a point map. -/
def LinTm.invPM (Φ : LinTm S n) : S.VFPointMap n n := tmPointMap S Φ.tm' Φ.base'

variable {S}

/-- **Pulling back along the inverse is the Jacobian transform.** -/
theorem pull_lin_eq_jacobian (Φ : LinTm S n) (f : S.Fn n) :
    f.pull (Φ.invPM S) = Fn.jacobian (linBijection Φ) f := by
  apply Fn.ext
  intro y
  have hy : y ∈ (GammaFun.GammaVFSet.univ S.C S.Ξ S.hΞ n).set.carrier := Set.mem_univ _
  have hinv := linBijection_inverse Φ ⟨y, hy⟩
  have h1 := rv0_jacUnit_lin Φ ⟨y, hy⟩
  calc (f.pull (Φ.invPM S)).value y
      = krcExt ((Φ.invPM S).le y) (f.value ((Φ.invPM S).toFun y)) := Fn.value_pull _ f y
    _ = krcExt (S.le_preimg (linBijection Φ) ⟨y, hy⟩)
          (f.value ((linBijection Φ).map.inverse (linBijection Φ).bijective ⟨y, hy⟩).val) :=
        krcExt_value_congr S f hinv.symm _ _
    _ = (S.extendVF y).rv0 (S.jacUnit (linBijection Φ) ⟨y, hy⟩) *
          krcExt (S.le_preimg (linBijection Φ) ⟨y, hy⟩)
            (f.value ((linBijection Φ).map.inverse (linBijection Φ).bijective ⟨y, hy⟩).val) :=
        (one_mul _).symm.trans (congrArg (· * _) h1.symm)
    _ = (Fn.jacobian (linBijection Φ) f).value y :=
        (Fn.value_jacobian_mem (linBijection Φ) f ⟨y, hy⟩).symm

/-- **Invariance of the integral under the linear change of variables**: `∫ f(L⁻¹ z) = ∫ f`. -/
theorem integral_pull_lin (Φ : LinTm S n) (f : S.Fn n) : (f.pull (Φ.invPM S)).integral = f.integral := by
  rw [pull_lin_eq_jacobian, Fn.integral_jacobian _ f (Fn.mem_onSet_univ f)]

end FourierSection3
