import FourierSection2.Example218K2

/-!
# `𝐥 = 𝐪 - 𝐪⁻¹` in `KRC`

The change of variables `H(x, t, u) = (x, xt, u)` on `{x ≠ 0}`, Jacobian `x`, carries the
characteristic function of `𝒰 × 𝒪 × 𝒪` (form `1`) to `τ · 1_{K̂'}`, since `x𝒪 = 𝒪` for `x ∈ 𝒰`
(`jacobian_ballFn3`). Hence `vol(𝒰) 𝐪² = vol_τ(K̂') = 𝐥 𝐪²`, and since `𝐪` is a unit,

  `𝐥 = vol_τ(𝒰) = vol(𝒰) = 𝐪 - 𝐪⁻¹`   (`ell_eq`).

Convention 2.17 of the paper says that `vol(𝒰) = (𝐪² - 𝟏)/𝐪` "is different from" `vol_τ(𝒰) = 𝐥`.
The two classes are different objects of `µRV[1]`, but their images in `KRC` are equal. With
this, the identity `vol_τ(K) = (𝐪² + 1) vol_τ(I)` of Example 2.18 (`KRCRing.vol_K_local`, stated there
for local fields) holds in `KRC` itself (`integral_kKFn_eq_index`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open MvPolynomial
open FourierSection2.Example218 (val)

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M)

/-- The integer polynomials of `H(x, t, u) = (x, xt, u)`. -/
def hZ : Fin 3 → MvPolynomial (Fin 3) ℤ := ![X 0, X 0 * X 1, X 2]

theorem eval_hZ (x : Fin 3 → VFType (M := M)) :
    (fun i => MvPolynomial.eval x (zpoly (hZ i))) = ![x 0, x 0 * x 1, x 2] := by
  funext i; fin_cases i
  · show MvPolynomial.eval x (MvPolynomial.map _ (X 0)) = x 0
    rw [MvPolynomial.map_X, MvPolynomial.eval_X]
  · show MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (VFType (M := M)))
      ((X 0 * X 1 : MvPolynomial (Fin 3) ℤ))) = x 0 * x 1
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
  · show MvPolynomial.eval x (MvPolynomial.map _ (X 2)) = x 2
    rw [MvPolynomial.map_X, MvPolynomial.eval_X]

/-- **`H(x, t, u) = (x, xt, u)`** on `{x ≠ 0}`. -/
def polyH : S.PolyMap ({0} : Finset (Fin (2+1))) where
  P i := zpoly (hZ i)
  coeff i d := S.zpoly_coeff_mem _ d
  maps x hx i hi := by
    have h := congrFun (eval_hZ x) i
    rw [h]
    simp only [Finset.mem_singleton] at hi
    subst hi
    exact hx 0 (by simp)
  inj x x' hx hx' h := by
    rw [eval_hZ, eval_hZ] at h
    have h0 : x 0 = x' 0 := congrFun h 0
    have h1 : x 0 * x 1 = x' 0 * x' 1 := congrFun h 1
    have h2 : x 2 = x' 2 := congrFun h 2
    have hx0 := hx 0 (by simp)
    refine vec3_ext h0 ?_ h2
    rw [← h0] at h1
    exact mul_left_cancel₀ hx0 h1
  surj y hy := by
    have hy0 := hy 0 (by simp)
    refine ⟨![y 0, y 1 / y 0, y 2], ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      exact hy0
    · rw [eval_hZ]
      refine vec3_ext rfl ?_ rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      field_simp

theorem polyH_eval (x : Fin 3 → VFType (M := M)) : S.polyH.eval x = ![x 0, x 0 * x 1, x 2] :=
  eval_hZ x

/-- **The Jacobian of `H` is `x`.** -/
theorem polyH_det (x : Fin 3 → VFType (M := M)) : (S.polyH.jacMatrix x).det = x 0 := by
  rw [Matrix.det_fin_three]
  simp [PolyMap.jacMatrix, polyH, hZ, MvPolynomial.eval_map, MvPolynomial.pderiv_map,
    Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]

theorem polyH_inv (y : (S.nzVFSet ({0} : Finset (Fin (2+1)))).set) :
    (S.polyH.bij.map.inverse S.polyH.bij.bijective y).val = ![y.val 0, y.val 1 / y.val 0, y.val 2] := by
  set x := S.polyH.bij.map.inverse S.polyH.bij.bijective y with hxdef
  have hx : S.polyH.bij.map x = y := SpecialTransformations.DefinableGeometry.Map.apply_inverse _ _ y
  have he : S.polyH.eval x.val = y.val := (S.polyH.raw_val x).symm.trans (congrArg Subtype.val hx)
  rw [polyH_eval] at he
  have hxX := (S.mem_nzVFSet x.val).mp x.property
  have hx0 := hxX 0 (by simp)
  have h0 : x.val 0 = y.val 0 := congrFun he 0
  have h1 : x.val 0 * x.val 1 = y.val 1 := congrFun he 1
  have h2 : x.val 2 = y.val 2 := congrFun he 2
  refine vec3_ext h0 ?_ h2
  show x.val 1 = y.val 1 / y.val 0
  rw [← h0, ← h1]
  exact (mul_div_cancel_left₀ _ hx0).symm

theorem jacUnit_polyH (y : (S.nzVFSet ({0} : Finset (Fin (2+1)))).set) (h : y.val 0 ≠ 0) :
    S.jacUnit S.polyH.bij y = S.rvInvUnit y.val 0 h := by
  apply RVUnit.ext'
  show (S.jacDensity S.polyH.bij y)⁻¹ = (CanonicalRV.encodedRv (y.val 0))⁻¹
  rw [S.polyH.jacDensity_eq y (by rw [polyH_det, polyH_inv]; exact h), polyH_det, polyH_inv]
  rfl

/-! ### `1_{𝒰 × 𝒪 × 𝒪}` -/

/-- **`1_{𝒰 × 𝒪 × 𝒪}`** (form `1`). -/
def ballFn3 : S.Fn 2 :=
  (S.tri S.unitsD S.coneD S.coneD).fn + (S.tri S.unitsD S.unitsD S.coneD).fn +
    (S.tri S.unitsD S.coneD S.unitsD).fn + (S.tri S.unitsD S.unitsD S.unitsD).fn

/-- **`vol(𝒰 × 𝒪 × 𝒪) = (𝐪 - 𝐪⁻¹) 𝐪²`.** -/
theorem integral_ballFn3 : S.ballFn3.integral = (S.q - S.qInv) * S.q ^ 2 := by
  rw [ballFn3, Fn.integral_add, Fn.integral_add, Fn.integral_add, integral_tri, integral_tri, integral_tri,
    integral_tri, krcOf_coneD, krcOf_unitsD]
  ring

open Classical in
theorem unitsTri_value (V₂ V₃ : S.DegOne) (h2 : ∀ u h, V₂.ω.value ⟨u, h⟩ = 1)
    (h3 : ∀ u h, V₃.ω.value ⟨u, h⟩ = 1) (x : Fin (2+1) → VFType (M := M)) :
    (S.tri S.unitsD V₂ V₃).fn.value x =
      if val (x 0) = 1 ∧ ![CanonicalRV.encodedRv (x 1)] ∈ V₂.A.carrier ∧
        ![CanonicalRV.encodedRv (x 2)] ∈ V₃.A.carrier then 1 else 0 := by
  split_ifs with h
  · exact S.tri_value_one S.unitsD V₂ V₃ x (one_value_eq _) h2 h3
      (((S.tri S.unitsD V₂ V₃).mem_dom _).mpr ⟨(mem_unitsRV_rv _ _).mpr h.1, h.2.1, h.2.2⟩)
  · apply DegTriple.value_fn_not_mem
    rw [DegTriple.mem_dom]
    exact fun h' => h ⟨(mem_unitsRV_rv _ _).mp h'.1, h'.2.1, h'.2.2⟩

open Classical in
/-- The values of `1_{𝒰 × 𝒪 × 𝒪}`. -/
theorem ballFn3_value (x : Fin (2+1) → VFType (M := M)) :
    S.ballFn3.value x = if val (x 0) = 1 ∧ val (x 1) ≤ 1 ∧ val (x 2) ≤ 1 then 1 else 0 := by
  have e1 := S.unitsTri_value S.coneD S.coneD (one_value_eq _) (one_value_eq _) x
  have e2 := S.unitsTri_value S.unitsD S.coneD (one_value_eq _) (one_value_eq _) x
  have e3 := S.unitsTri_value S.coneD S.unitsD (one_value_eq _) (one_value_eq _) x
  have e4 := S.unitsTri_value S.unitsD S.unitsD (one_value_eq _) (one_value_eq _) x
  rw [ballFn3, Fn.value_add, Fn.value_add, Fn.value_add]
  simp only [e1, e2, e3, e4, mem_coneD_rv, mem_unitsD_rv]
  by_cases h0 : val (x 0) = 1
  · by_cases h12 : val (x 1) ≤ 1 ∧ val (x 2) ≤ 1
    · obtain ⟨h1, h2⟩ := h12
      rcases lt_or_eq_of_le h1 with h1 | h1 <;> rcases lt_or_eq_of_le h2 with h2 | h2
      · simp only [h0, h1, h2, ne_of_lt h1, ne_of_lt h2, le_of_lt h1, le_of_lt h2, and_self, and_false,
          false_and, if_true, if_false, add_zero]
      · simp only [h0, h1, h2, ne_of_lt h1, le_of_lt h1, le_refl, lt_self_iff_false, and_self, and_false,
          false_and, and_true, true_and, if_true, if_false, add_zero, zero_add]
      · simp only [h0, h1, h2, ne_of_lt h2, le_of_lt h2, le_refl, lt_self_iff_false, and_self, and_false,
          false_and, and_true, true_and, if_true, if_false, add_zero, zero_add]
      · simp only [h0, h1, h2, le_refl, lt_self_iff_false, and_self, and_false, false_and, if_true,
          if_false, zero_add]
    · have n1 : ¬ (val (x 0) = 1 ∧ val (x 1) < 1 ∧ val (x 2) < 1) := fun h => h12 ⟨h.2.1.le, h.2.2.le⟩
      have n2 : ¬ (val (x 0) = 1 ∧ val (x 1) = 1 ∧ val (x 2) < 1) := fun h => h12 ⟨h.2.1.le, h.2.2.le⟩
      have n3 : ¬ (val (x 0) = 1 ∧ val (x 1) < 1 ∧ val (x 2) = 1) := fun h => h12 ⟨h.2.1.le, h.2.2.le⟩
      have n4 : ¬ (val (x 0) = 1 ∧ val (x 1) = 1 ∧ val (x 2) = 1) := fun h => h12 ⟨h.2.1.le, h.2.2.le⟩
      have n5 : ¬ (val (x 0) = 1 ∧ val (x 1) ≤ 1 ∧ val (x 2) ≤ 1) := fun h => h12 h.2
      simp only [n1, n2, n3, n4, n5, if_false, add_zero]
  · simp only [h0, false_and, if_false, add_zero]

theorem ballFn3_onSet : S.ballFn3 ∈ Fn.onSet (S.nzVFSet ({0} : Finset (Fin (2+1)))).set.carrier := by
  intro x hx
  rw [ballFn3_value, if_neg]
  rintro ⟨h0, _, _⟩
  apply hx
  rw [mem_nzVFSet]
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  exact ne_zero_of_val_eq_one h0

set_option maxHeartbeats 2000000 in
/-- **`H^jcb 1_{𝒰 × 𝒪 × 𝒪} = τ 1_{K̂'}`.** -/
theorem jacobian_ballFn3 : Fn.jacobian S.polyH.bij S.ballFn3 = S.kPrimeFn := by
  apply Fn.ext
  intro y
  by_cases hy0 : y 0 = 0
  · have hyX : y ∉ (S.nzVFSet ({0} : Finset (Fin (2+1)))).set.carrier := by
      rw [mem_nzVFSet]; exact fun h => h 0 (by simp) hy0
    rw [Fn.value_jacobian_not_mem _ _ y hyX,
      S.kPrimeFn_value_not_mem y (fun h => ne_zero_of_val_eq_one h.1 hy0)]
  have hyX : y ∈ (S.nzVFSet ({0} : Finset (Fin (2+1)))).set.carrier := by
    rw [mem_nzVFSet]; intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi; exact hy0
  have hv := Fn.value_jacobian_mem S.polyH.bij S.ballFn3 ⟨y, hyX⟩
  have hJ := S.jacUnit_polyH ⟨y, hyX⟩ hy0
  set p := (S.polyH.bij.map.inverse S.polyH.bij.bijective ⟨y, hyX⟩).val with hpdef
  have e1 : (Fn.jacobian S.polyH.bij S.ballFn3).value y = (S.extendVF y).rv0 (S.rvInvUnit y 0 hy0) *
      krcExt (S.le_preimg S.polyH.bij ⟨y, hyX⟩) (S.ballFn3.value p) :=
    hv.trans (congrArg (fun r => (S.extendVF y).rv0 r *
      krcExt (S.le_preimg S.polyH.bij ⟨y, hyX⟩) (S.ballFn3.value p)) hJ)
  have e2 := congrArg (fun t => (S.extendVF y).rv0 (S.rvInvUnit y 0 hy0) *
      krcExt (S.le_preimg S.polyH.bij ⟨y, hyX⟩) t) (S.ballFn3_value p)
  refine e1.trans (e2.trans ?_)
  have hinv := S.polyH_inv ⟨y, hyX⟩
  have hp0 : p 0 = y 0 := congrFun hinv 0
  have hp1 : p 1 = y 1 / y 0 := congrFun hinv 1
  have hp2 : p 2 = y 2 := congrFun hinv 2
  by_cases hc : val (y 0) = 1 ∧ val (y 1) ≤ 1 ∧ val (y 2) ≤ 1
  · have hcp : val (p 0) = 1 ∧ val (p 1) ≤ 1 ∧ val (p 2) ≤ 1 := by
      refine ⟨by rw [hp0]; exact hc.1, by rw [hp1, map_div₀, hc.1, div_one]; exact hc.2.1,
        by rw [hp2]; exact hc.2.2⟩
    simp only [if_pos hcp, map_one, mul_one]
    exact (S.kPrimeFn_value_mem y hc).symm
  · have hcp : ¬ (val (p 0) = 1 ∧ val (p 1) ≤ 1 ∧ val (p 2) ≤ 1) := by
      rw [hp0, hp1, hp2]
      rintro ⟨h0, h1, h2⟩
      rw [map_div₀, h0, div_one] at h1
      exact hc ⟨h0, h1, h2⟩
    simp only [if_neg hcp, map_zero, mul_zero]
    exact (S.kPrimeFn_value_not_mem y hc).symm

/-- **`vol_τ(K̂') = vol(𝒰 × 𝒪 × 𝒪)`.** -/
theorem integral_kPrimeFn_eq_ball : S.kPrimeFn.integral = (S.q - S.qInv) * S.q ^ 2 := by
  rw [← jacobian_ballFn3, Fn.integral_jacobian _ _ S.ballFn3_onSet, integral_ballFn3]

/-- **`𝐥 = 𝐪 - 𝐪⁻¹` in `KRC`**: the `τ`-volume of `𝒰` equals its volume. -/
theorem ell_eq : S.ell = S.q - S.qInv := by
  have h := S.integral_kPrimeFn.symm.trans S.integral_kPrimeFn_eq_ball
  have hq := S.q_mul_qInv
  have h2 : S.ell * S.q ^ 2 * S.qInv ^ 2 = (S.q - S.qInv) * S.q ^ 2 * S.qInv ^ 2 := by rw [h]
  have e : S.q ^ 2 * S.qInv ^ 2 = 1 := by rw [← mul_pow, hq, one_pow]
  calc S.ell = S.ell * (S.q ^ 2 * S.qInv ^ 2) := by rw [e, mul_one]
    _ = (S.q - S.qInv) * (S.q ^ 2 * S.qInv ^ 2) := by rw [← mul_assoc, h2, mul_assoc]
    _ = S.q - S.qInv := by rw [e, mul_one]

/-- **`vol_τ(K) = (𝐪² + 1) vol_τ(I)`** in `KRC`: the index of `I` in `K` times the
volume of `I`. -/
theorem integral_kKFn_eq_index : S.kKFn.integral = (S.q ^ 2 + 1) * S.iwahoriFn.integral := by
  rw [integral_kKFn, integral_iwahoriFn, ← add_sub_assoc]
  exact KRCRing.vol_K_local S.q S.qInv S.ell S.ell_eq

end Setting

end FourierSection2
