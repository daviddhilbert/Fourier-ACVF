import FourierSection3.KCCRing
import Integration7.PermutationRVJacobian

/-!
# Coordinate permutations preserve integrals

For a permutation `σ` of the coordinates of `VFⁿ⁺¹`, the bijection `x ↦ x ∘ σ`
(upstream `GammaFun.coordinatePermutation`) is linear with determinant `sign σ = ±1`, so its
Jacobian factor is trivial in `KRC` (`rv0_jacUnit_perm`), and pulling back along `y ↦ y ∘ σ⁻¹`
preserves integrals (`integral_pull_perm`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {n : ℕ}

/-- `z ↦ z ∘ σ` as a VF point map. -/
def permPointMap (σ : Fin (n+1) → Fin (n+1)) : S.VFPointMap n n where
  toFun z := z ∘ σ
  map _ := mixedCoordinatePointMap σ id S.base.real
  map_val _ _ := rfl
  mem z i := S.extendVF_contains z (σ i)

theorem perm_hasDeriv (σ : Equiv.Perm (Fin (n+1))) (p) :
    SpecialTransformations.Section9.HasMixedVFDerivativeAt
      (pureVFMixedMap (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ).map) p
      (coordinatePermutationLinear σ) := by
  refine ⟨fun x => coordinatePermutationLinear σ x + 0, ⟨1, fun x _ => ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, ?_⟩⟩,
    SpecialTransformations.Section9.hasVFDerivativeAt_affine _ _ _⟩
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  funext i
  simp [coordinatePermutationLinear]
  rfl

theorem perm_det_value (σ : Equiv.Perm (Fin (n+1))) :
    Values.vrv (CanonicalRV.encodedRv (LinearMap.toMatrix'
      (coordinatePermutationLinear (F := VFType (M := M)) σ)).det) = 1 := by
  rw [coordinatePermutationLinear_det]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]; simp only [Units.val_one, Int.cast_one]; exact Values.vf_value_one
  · rw [h]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact (SpecialTransformations.Section9.vfValue_neg (1 : VFType (M := M))).trans Values.vf_value_one

theorem perm_det_ne_zero (σ : Equiv.Perm (Fin (n+1))) :
    (LinearMap.toMatrix' (coordinatePermutationLinear (F := VFType (M := M)) σ)).det ≠ 0 := by
  intro h
  have := perm_det_value (M := M) σ
  rw [h, RVOperations.rv_zero, RVOperations.vrv_zero] at this
  exact SpecialTransformations.Section9.finiteValue_ne_zero (1 : Values.Gamma (M := M)) this.symm

/-- **The Jacobian factor of a coordinate permutation is trivial.** -/
theorem rv0_jacUnit_perm (σ : Equiv.Perm (Fin (n+1))) (y) :
    (S.extendVF y.val).rv0 (S.jacUnit (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ) y) = 1 := by
  apply rv0_eq_one_of_vrv
  have hd : Values.vrv (S.jacDensity (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ) y) = 1 := by
    rw [jacDensity, jacobian_value_density_form_of_derivative _ _
      ((GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ).pureJacobian_spec S.hc S.C S.Ξ S.hΞ) _
      (coordinatePermutationLinear σ) (perm_hasDeriv S σ _) (perm_det_ne_zero σ)]
    exact perm_det_value σ
  have hne : S.jacDensity (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ) y ≠ 0 :=
    (jacobianValueDensityForm ((GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ).pureJacobian
      S.hc S.C S.Ξ S.hΞ)).nonzero _
  show Values.vrv (S.jacDensity (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ) y)⁻¹ =
    (1 : Values.Gamma (M := M)).val
  have hm := RVOperations.vrv_mul (S.jacDensity (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ) y)
    (S.jacDensity (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ) y)⁻¹
  rw [mul_inv_cancel₀ hne, RVOperations.vrv_one, hd, one_mul] at hm
  rw [← hm, Values.gamma_val_one]

theorem perm_inverse (σ : Equiv.Perm (Fin (n+1))) (y) :
    ((GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm).map.inverse
      (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm).bijective y).val = y.val ∘ σ := by
  have h1 := SpecialTransformations.DefinableGeometry.Map.apply_inverse
    (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm).map
    (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm).bijective y
  have h2 : (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm).map ⟨y.val ∘ σ, Set.mem_univ _⟩ = y := by
    apply Subtype.ext
    funext i
    show y.val (σ (σ.symm i)) = y.val i
    rw [Equiv.apply_symm_apply]
  exact congrArg Subtype.val ((GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm).bijective.1
    (h1.trans h2.symm))

theorem pull_perm_eq_jacobian (σ : Equiv.Perm (Fin (n+1))) (f : S.Fn n) :
    f.pull (permPointMap S σ) = Fn.jacobian (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm) f := by
  apply Fn.ext
  intro y
  have hy : y ∈ (GammaFun.GammaVFSet.univ S.C S.Ξ S.hΞ n).set.carrier := Set.mem_univ _
  have hinv := perm_inverse S σ ⟨y, hy⟩
  have h1 := rv0_jacUnit_perm S σ.symm ⟨y, hy⟩
  calc (f.pull (permPointMap S σ)).value y
      = krcExt ((permPointMap S σ).le y) (f.value ((permPointMap S σ).toFun y)) := Fn.value_pull _ f y
    _ = krcExt (S.le_preimg (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm) ⟨y, hy⟩)
          (f.value ((GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm).map.inverse
            (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm).bijective ⟨y, hy⟩).val) :=
        krcExt_value_congr S f hinv.symm _ _
    _ = (S.extendVF y).rv0 (S.jacUnit (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm) ⟨y, hy⟩) *
          krcExt (S.le_preimg (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm) ⟨y, hy⟩)
            (f.value ((GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm).map.inverse
              (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ.symm).bijective ⟨y, hy⟩).val) :=
        (one_mul _).symm.trans (congrArg (· * _) h1.symm)
    _ = _ := (Fn.value_jacobian_mem _ f ⟨y, hy⟩).symm

/-- **Coordinate permutations preserve integrals**. -/
theorem integral_pull_perm (σ : Equiv.Perm (Fin (n+1))) (f : S.Fn n) :
    (f.pull (permPointMap S σ)).integral = f.integral := by
  rw [pull_perm_eq_jacobian, Fn.integral_jacobian _ f (Fn.mem_onSet_univ f)]

end FourierSection3
