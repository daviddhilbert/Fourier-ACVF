import FourierSection2.Library

/-!
# `KRC` is the zero ring

Let `τ(a) = rv(a)⁻¹` and `A = ∫_{𝔐∖0} τ` (the class of `(𝔐 ∖ 0, τ)`). On `VF³` (the third
coordinate is a dummy, ranging over `𝔐`) the function `F₀ = τ(x₀) · 1_{(𝔐∖0) × 𝔐 × 𝔐}` splits
along `v(x₁) > v(x₀)` and `v(x₀) ≥ v(x₁)`:

* on `{0 < v(x₀) < v(x₁)}` it is the Jacobian transform of `1_{(𝔐∖0) × 𝔐 × 𝔐}` (form `1`) along
  `H(x, t, w) = (x, xt, w)`, whose Jacobian is `x`;
* on `{v(x₀) ≥ v(x₁) > 0}` it is the Jacobian transform of `τ(u) · 1_{(𝒪∖0) × (𝔐∖0) × 𝔐}` along
  `U(u, d, w) = (ud, d, w)`, whose Jacobian is `d` (`zF0_eq`).

By the change of variables, Lemma A (points do not matter), and `𝒪 ∖ 0 = 𝒰 ⊔ (𝔐 ∖ 0)`:

  `A 𝐪⁻² = 𝐪⁻³ + (𝐥 + A) 𝐪⁻²`,

so `𝐪⁻³ + 𝐥 𝐪⁻² = 0`; with `𝐥 = 𝐪 - 𝐪⁻¹` (`ell_eq`) this is `𝐪⁻¹ = 0`, and `1 = 𝐪 𝐪⁻¹ = 0`
(`qInv_eq_zero`, `one_eq_zero`, `subsingleton_KRC`). The same holds over every setting.

In the paper's terms: the volume form `τ` is unbounded near `0`, and nothing in the definitions
of volume forms (any nonzero definable `RV`-valued map) excludes it.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open MvPolynomial
open FourierSection2.Example218 (val)

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem val_div_lt_one_iff {a b : VFType (M := M)} (hb : b ≠ 0) : val (a / b) < 1 ↔ val a < val b := by
  rw [map_div₀]
  exact div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb))

theorem val_div_le_one_iff {a b : VFType (M := M)} (hb : b ≠ 0) : val (a / b) ≤ 1 ↔ val a ≤ val b := by
  rw [map_div₀]
  exact div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb))

namespace Setting

variable (S : Setting M)

/-! ### The change of variables `U(u, d, w) = (ud, d, w)` -/

/-- The integer polynomials of `U(u, d, w) = (ud, d, w)`. -/
def uZ : Fin 3 → MvPolynomial (Fin 3) ℤ := ![X 0 * X 1, X 1, X 2]

theorem eval_uZ (x : Fin 3 → VFType (M := M)) :
    (fun i => MvPolynomial.eval x (zpoly (uZ i))) = ![x 0 * x 1, x 1, x 2] := by
  funext i; fin_cases i
  · show MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (VFType (M := M)))
      ((X 0 * X 1 : MvPolynomial (Fin 3) ℤ))) = x 0 * x 1
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
  · show MvPolynomial.eval x (MvPolynomial.map _ (X 1)) = x 1
    rw [MvPolynomial.map_X, MvPolynomial.eval_X]
  · show MvPolynomial.eval x (MvPolynomial.map _ (X 2)) = x 2
    rw [MvPolynomial.map_X, MvPolynomial.eval_X]

/-- **`U(u, d, w) = (ud, d, w)`** on `{d ≠ 0}`. -/
def polyU : S.PolyMap ({1} : Finset (Fin (2+1))) where
  P i := zpoly (uZ i)
  coeff i d := S.zpoly_coeff_mem _ d
  maps x hx i hi := by
    have h := congrFun (eval_uZ x) i
    rw [h]
    simp only [Finset.mem_singleton] at hi
    subst hi
    exact hx 1 (by simp)
  inj x x' hx hx' h := by
    rw [eval_uZ, eval_uZ] at h
    have h0 : x 0 * x 1 = x' 0 * x' 1 := congrFun h 0
    have h1 : x 1 = x' 1 := congrFun h 1
    have h2 : x 2 = x' 2 := congrFun h 2
    have hx1 := hx 1 (by simp)
    refine vec3_ext ?_ h1 h2
    rw [← h1] at h0
    exact mul_right_cancel₀ hx1 h0
  surj y hy := by
    have hy1 := hy 1 (by simp)
    refine ⟨![y 0 / y 1, y 1, y 2], ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      exact hy1
    · rw [eval_uZ]
      refine vec3_ext ?_ rfl rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      field_simp

theorem polyU_eval (x : Fin 3 → VFType (M := M)) : S.polyU.eval x = ![x 0 * x 1, x 1, x 2] :=
  eval_uZ x

/-- **The Jacobian of `U` is `d`.** -/
theorem polyU_det (x : Fin 3 → VFType (M := M)) : (S.polyU.jacMatrix x).det = x 1 := by
  rw [Matrix.det_fin_three]
  simp [PolyMap.jacMatrix, polyU, uZ, MvPolynomial.eval_map, MvPolynomial.pderiv_map,
    Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]

theorem polyU_inv (y : (S.nzVFSet ({1} : Finset (Fin (2+1)))).set) :
    (S.polyU.bij.map.inverse S.polyU.bij.bijective y).val = ![y.val 0 / y.val 1, y.val 1, y.val 2] := by
  set x := S.polyU.bij.map.inverse S.polyU.bij.bijective y with hxdef
  have hx : S.polyU.bij.map x = y := SpecialTransformations.DefinableGeometry.Map.apply_inverse _ _ y
  have he : S.polyU.eval x.val = y.val := (S.polyU.raw_val x).symm.trans (congrArg Subtype.val hx)
  rw [polyU_eval] at he
  have hxX := (S.mem_nzVFSet x.val).mp x.property
  have hx1 := hxX 1 (by simp)
  have h0 : x.val 0 * x.val 1 = y.val 0 := congrFun he 0
  have h1 : x.val 1 = y.val 1 := congrFun he 1
  have h2 : x.val 2 = y.val 2 := congrFun he 2
  refine vec3_ext ?_ h1 h2
  show x.val 0 = y.val 0 / y.val 1
  rw [← h1, ← h0]
  exact (mul_div_cancel_right₀ _ hx1).symm

theorem jacUnit_polyU (y : (S.nzVFSet ({1} : Finset (Fin (2+1)))).set) (h : y.val 1 ≠ 0) :
    S.jacUnit S.polyU.bij y = S.rvInvUnit y.val 1 h := by
  apply RVUnit.ext'
  show (S.jacDensity S.polyU.bij y)⁻¹ = (CanonicalRV.encodedRv (y.val 1))⁻¹
  rw [S.polyU.jacDensity_eq y (by rw [polyU_det, polyU_inv]; exact h), polyU_det, polyU_inv]
  rfl

/-! ### Values -/

theorem tri1_value (V₁ V₂ V₃ : S.DegOne) (h₁ : ∀ u h, V₁.ω.value ⟨u, h⟩ = 1)
    (h₂ : ∀ u h, V₂.ω.value ⟨u, h⟩ = 1) (h₃ : ∀ u h, V₃.ω.value ⟨u, h⟩ = 1) (x : Fin (2+1) → VFType (M := M)) :
    (S.tri V₁ V₂ V₃).fn.value x =
      if ![CanonicalRV.encodedRv (x 0)] ∈ V₁.A.carrier ∧ ![CanonicalRV.encodedRv (x 1)] ∈ V₂.A.carrier ∧
        ![CanonicalRV.encodedRv (x 2)] ∈ V₃.A.carrier then 1 else 0 := by
  split_ifs with h
  · exact S.tri_value_one V₁ V₂ V₃ x h₁ h₂ h₃ (((S.tri V₁ V₂ V₃).mem_dom _).mpr h)
  · apply DegTriple.value_fn_not_mem
    exact fun h' => h (((S.tri V₁ V₂ V₃).mem_dom _).mp h')

theorem mem_coneNzD_rv (a : VFType (M := M)) :
    ![CanonicalRV.encodedRv a] ∈ S.coneNzD.A.carrier ↔ val a < 1 ∧ a ≠ 0 := S.mem_coneNzSet_rv a

theorem rv0_haar (x : Fin (2+1) → VFType (M := M)) (h : x 0 ≠ 0) :
    (S.extendVF x).rv0 (S.haarForm.unitAt x) = (S.extendVF x).rv0 (S.rvInvUnit x 0 h) := by
  congr 1
  apply RVUnit.ext'
  show tauFun x = (CanonicalRV.encodedRv (x 0))⁻¹
  rw [tauFun, if_neg h]

/-- `F₀ = τ(x₀) · 1_{(𝔐∖0) × 𝔐 × 𝔐}`. -/
def zF0 : S.Fn 2 := Fn.withForm S.haarForm (S.tri S.coneNzD S.coneD S.coneD).fn

/-- `G = 1_{(𝔐∖0) × 𝔐 × 𝔐}`. -/
def zG : S.Fn 2 := (S.tri S.coneNzD S.coneD S.coneD).fn

/-- `K = τ(x₀) · 1_{(𝒪∖0) × (𝔐∖0) × 𝔐}`. -/
def zK : S.Fn 2 :=
  Fn.withForm S.haarForm ((S.tri S.unitsD S.coneNzD S.coneD).fn + (S.tri S.coneNzD S.coneNzD S.coneD).fn)

/-- `F₁ = H^jcb G`, the part of `F₀` on `{v(x₀) < v(x₁)}`. -/
def zF1 : S.Fn 2 := Fn.jacobian S.polyH.bij S.zG

/-- `F₂ = U^jcb K`, the part of `F₀` on `{v(x₀) ≥ v(x₁)}`. -/
def zF2 : S.Fn 2 := Fn.jacobian S.polyU.bij S.zK

theorem zG_value (x : Fin (2+1) → VFType (M := M)) :
    S.zG.value x = if (val (x 0) < 1 ∧ x 0 ≠ 0) ∧ val (x 1) < 1 ∧ val (x 2) < 1 then 1 else 0 := by
  rw [zG, tri1_value _ _ _ _ (one_value_eq _) (one_value_eq _) (one_value_eq _)]
  simp only [mem_coneNzD_rv, mem_coneD_rv]

theorem zF0_value (x : Fin (2+1) → VFType (M := M)) :
    S.zF0.value x = if h : (val (x 0) < 1 ∧ x 0 ≠ 0) ∧ val (x 1) < 1 ∧ val (x 2) < 1 then
      (S.extendVF x).rv0 (S.rvInvUnit x 0 h.1.2) else 0 := by
  rw [zF0, Fn.value_withForm]
  have hg := S.zG_value x
  rw [zG] at hg
  rw [hg]
  split_ifs with h
  · rw [mul_one, S.rv0_haar x h.1.2]
  · rw [mul_zero]

theorem zK_value (x : Fin (2+1) → VFType (M := M)) :
    S.zK.value x = (S.extendVF x).rv0 (S.haarForm.unitAt x) *
      if (val (x 0) ≤ 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1 then 1 else 0 := by
  rw [zK, Fn.value_withForm, Fn.value_add,
    tri1_value _ _ _ _ (one_value_eq _) (one_value_eq _) (one_value_eq _),
    tri1_value _ _ _ _ (one_value_eq _) (one_value_eq _) (one_value_eq _)]
  simp only [mem_coneNzD_rv, mem_coneD_rv, mem_unitsD_rv]
  congr 1
  by_cases hQ : (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1
  · rcases lt_trichotomy (val (x 0)) 1 with h | h | h
    · have hne : ¬ (val (x 0) = 1 ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1) := fun h' => ne_of_lt h h'.1
      by_cases hp : x 0 ≠ 0
      · have c2 : (val (x 0) < 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1 := ⟨⟨h, hp⟩, hQ⟩
        have c3 : (val (x 0) ≤ 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1 :=
          ⟨⟨le_of_lt h, hp⟩, hQ⟩
        simp only [if_neg hne, if_pos c2, if_pos c3, zero_add]
      · have c2 : ¬ ((val (x 0) < 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1) :=
          fun h' => hp h'.1.2
        have c3 : ¬ ((val (x 0) ≤ 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1) :=
          fun h' => hp h'.1.2
        simp only [if_neg hne, if_neg c2, if_neg c3, zero_add]
    · have c1 : val (x 0) = 1 ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1 := ⟨h, hQ⟩
      have c2 : ¬ ((val (x 0) < 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1) :=
        fun h' => ne_of_lt h'.1.1 h
      have c3 : (val (x 0) ≤ 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1 :=
        ⟨⟨le_of_eq h, ne_zero_of_val_eq_one h⟩, hQ⟩
      simp only [if_pos c1, if_neg c2, if_pos c3, add_zero]
    · have c1 : ¬ (val (x 0) = 1 ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1) := fun h' => ne_of_gt h h'.1
      have c2 : ¬ ((val (x 0) < 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1) :=
        fun h' => absurd h'.1.1 (not_lt.mpr (le_of_lt h))
      have c3 : ¬ ((val (x 0) ≤ 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1) :=
        fun h' => absurd h'.1.1 (not_le.mpr h)
      simp only [if_neg c1, if_neg c2, if_neg c3, add_zero]
  · have c1 : ¬ (val (x 0) = 1 ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1) := fun h' => hQ h'.2
    have c2 : ¬ ((val (x 0) < 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1) := fun h' => hQ h'.2
    have c3 : ¬ ((val (x 0) ≤ 1 ∧ x 0 ≠ 0) ∧ (val (x 1) < 1 ∧ x 1 ≠ 0) ∧ val (x 2) < 1) := fun h' => hQ h'.2
    simp only [if_neg c1, if_neg c2, if_neg c3, add_zero]

set_option maxHeartbeats 1600000 in
theorem zF1_value (y : Fin (2+1) → VFType (M := M)) :
    S.zF1.value y = if h : (val (y 0) < 1 ∧ y 0 ≠ 0) ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1 then
      (S.extendVF y).rv0 (S.rvInvUnit y 0 h.1.2) else 0 := by
  by_cases hy0 : y 0 = 0
  · have hyX : y ∉ (S.nzVFSet ({0} : Finset (Fin (2+1)))).set.carrier := by
      rw [mem_nzVFSet]; exact fun h => h 0 (by simp) hy0
    rw [zF1, Fn.value_jacobian_not_mem _ _ y hyX, dif_neg (fun h => h.1.2 hy0)]
  have hyX : y ∈ (S.nzVFSet ({0} : Finset (Fin (2+1)))).set.carrier := by
    rw [mem_nzVFSet]; intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi; exact hy0
  have hv := Fn.value_jacobian_mem S.polyH.bij S.zG ⟨y, hyX⟩
  have hJ := S.jacUnit_polyH ⟨y, hyX⟩ hy0
  have hinv := S.polyH_inv ⟨y, hyX⟩
  set p := (S.polyH.bij.map.inverse S.polyH.bij.bijective ⟨y, hyX⟩).val with hpdef
  have hp0 : p 0 = y 0 := congrFun hinv 0
  have hp1 : p 1 = y 1 / y 0 := congrFun hinv 1
  have hp2 : p 2 = y 2 := congrFun hinv 2
  have e1 : S.zF1.value y = (S.extendVF y).rv0 (S.rvInvUnit y 0 hy0) *
      krcExt (S.le_preimg S.polyH.bij ⟨y, hyX⟩) (S.zG.value p) :=
    hv.trans (congrArg (fun r => (S.extendVF y).rv0 r *
      krcExt (S.le_preimg S.polyH.bij ⟨y, hyX⟩) (S.zG.value p)) hJ)
  refine e1.trans ?_
  rw [S.zG_value p]
  by_cases hc : (val (y 0) < 1 ∧ y 0 ≠ 0) ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1
  · have hcp : (val (p 0) < 1 ∧ p 0 ≠ 0) ∧ val (p 1) < 1 ∧ val (p 2) < 1 := by
      rw [hp0, hp1, hp2]; exact hc
    simp only [if_pos hcp, map_one, mul_one, dif_pos hc]
  · have hcp : ¬ ((val (p 0) < 1 ∧ p 0 ≠ 0) ∧ val (p 1) < 1 ∧ val (p 2) < 1) := by
      rw [hp0, hp1, hp2]; exact hc
    simp only [if_neg hcp, map_zero, mul_zero, dif_neg hc]

/-- The unit `rv(y₀ / y₁)⁻¹ = rv(y₀)⁻¹ rv(y₁)` over `S⟨y⟩`. -/
def quotUnit (y : Fin (2+1) → VFType (M := M)) (h0 : y 0 ≠ 0) (h1 : y 1 ≠ 0) : (S.extendVF y).RVUnit :=
  (S.rvInvUnit y 0 h0).mul (S.rvInvUnit y 1 h1).inv

theorem encodedRv_div' (a b : VFType (M := M)) (hb : b ≠ 0) :
    CanonicalRV.encodedRv (a / b) = CanonicalRV.encodedRv a * (CanonicalRV.encodedRv b)⁻¹ := by
  have hb' : CanonicalRV.encodedRv b ≠ 0 := (RVOperations.rv_ne_zero b).mpr hb
  have h := encodedRv_mul' (a / b) b
  rw [div_mul_cancel₀ a hb] at h
  rw [h, mul_assoc, mul_inv_cancel₀ hb', mul_one]

set_option maxHeartbeats 1600000 in
theorem zF2_value (y : Fin (2+1) → VFType (M := M)) :
    S.zF2.value y = if h : y 1 ≠ 0 ∧ (val (y 0 / y 1) ≤ 1 ∧ y 0 / y 1 ≠ 0) ∧ val (y 1) < 1 ∧ val (y 2) < 1 then
      (S.extendVF y).rv0 (S.rvInvUnit y 0 (left_ne_zero_of_mul (by
        rw [div_eq_mul_inv] at h; exact h.2.1.2))) else 0 := by
  by_cases hy1 : y 1 = 0
  · have hyX : y ∉ (S.nzVFSet ({1} : Finset (Fin (2+1)))).set.carrier := by
      rw [mem_nzVFSet]; exact fun h => h 1 (by simp) hy1
    rw [zF2, Fn.value_jacobian_not_mem _ _ y hyX, dif_neg (fun h => h.1 hy1)]
  have hyX : y ∈ (S.nzVFSet ({1} : Finset (Fin (2+1)))).set.carrier := by
    rw [mem_nzVFSet]; intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi; exact hy1
  have hv := Fn.value_jacobian_mem S.polyU.bij S.zK ⟨y, hyX⟩
  have hJ := S.jacUnit_polyU ⟨y, hyX⟩ hy1
  have hinv := S.polyU_inv ⟨y, hyX⟩
  set p := (S.polyU.bij.map.inverse S.polyU.bij.bijective ⟨y, hyX⟩).val with hpdef
  have hp0 : p 0 = y 0 / y 1 := congrFun hinv 0
  have hp1 : p 1 = y 1 := congrFun hinv 1
  have hp2 : p 2 = y 2 := congrFun hinv 2
  have e1 : S.zF2.value y = (S.extendVF y).rv0 (S.rvInvUnit y 1 hy1) *
      krcExt (S.le_preimg S.polyU.bij ⟨y, hyX⟩) (S.zK.value p) :=
    hv.trans (congrArg (fun r => (S.extendVF y).rv0 r *
      krcExt (S.le_preimg S.polyU.bij ⟨y, hyX⟩) (S.zK.value p)) hJ)
  refine e1.trans ?_
  rw [S.zK_value p, map_mul]
  by_cases hc : (val (p 0) ≤ 1 ∧ p 0 ≠ 0) ∧ (val (p 1) < 1 ∧ p 1 ≠ 0) ∧ val (p 2) < 1
  · have hc' : y 1 ≠ 0 ∧ (val (y 0 / y 1) ≤ 1 ∧ y 0 / y 1 ≠ 0) ∧ val (y 1) < 1 ∧ val (y 2) < 1 := by
      rw [hp0, hp1, hp2] at hc
      exact ⟨hy1, hc.1, hc.2.1.1, hc.2.2⟩
    simp only [if_pos hc, map_one, mul_one, dif_pos hc']
    have hq0 : y 0 / y 1 ≠ 0 := hc'.2.1.2
    have hy0 : y 0 ≠ 0 := left_ne_zero_of_mul (by rw [div_eq_mul_inv] at hq0; exact hq0)
    have hp0' : p 0 ≠ 0 := by rw [hp0]; exact hq0
    have hr : (S.quotUnit y hy0 hy1).val = (S.haarForm.unitAt p).val := by
      show (CanonicalRV.encodedRv (y 0))⁻¹ * ((CanonicalRV.encodedRv (y 1))⁻¹)⁻¹ = tauFun p
      rw [tauFun, if_neg hp0', hp0, encodedRv_div' _ _ hy1, mul_inv, inv_inv]
    rw [krcExt_rv0' (S.le_preimg S.polyU.bij ⟨y, hyX⟩) _ (S.quotUnit y hy0 hy1) hr]
    refine (S.extendVF y).rv0_mul _ _ _ ?_
    show (CanonicalRV.encodedRv (y 0))⁻¹ =
      (CanonicalRV.encodedRv (y 1))⁻¹ * ((CanonicalRV.encodedRv (y 0))⁻¹ * ((CanonicalRV.encodedRv (y 1))⁻¹)⁻¹)
    have hb : CanonicalRV.encodedRv (y 1) ≠ 0 := (RVOperations.rv_ne_zero _).mpr hy1
    rw [inv_inv, mul_comm (CanonicalRV.encodedRv (y 0))⁻¹, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  · have hc' : ¬ (y 1 ≠ 0 ∧ (val (y 0 / y 1) ≤ 1 ∧ y 0 / y 1 ≠ 0) ∧ val (y 1) < 1 ∧ val (y 2) < 1) := by
      rintro ⟨_, h1, h2, h3⟩
      apply hc
      rw [hp0, hp1, hp2]
      exact ⟨h1, ⟨h2, hy1⟩, h3⟩
    simp only [if_neg hc, map_zero, mul_zero, dif_neg hc']

/-! ### The decomposition `F₀ = F₁ + F₂` -/

theorem zF0_eq : S.zF0 = S.zF1 + S.zF2 := by
  apply Fn.ext
  intro y
  rw [Fn.value_add, zF0_value, zF1_value, zF2_value]
  by_cases hR : (val (y 0) < 1 ∧ y 0 ≠ 0) ∧ val (y 1) < 1 ∧ val (y 2) < 1
  · rw [dif_pos hR]
    obtain ⟨⟨h0, hy0⟩, h1, h2⟩ := hR
    by_cases hA : y 1 = 0 ∨ val (y 1) < val (y 0)
    · have c1 : (val (y 0) < 1 ∧ y 0 ≠ 0) ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1 := by
        refine ⟨⟨h0, hy0⟩, ?_, h2⟩
        rcases hA with hA | hA
        · rw [hA, zero_div, map_zero]; exact zero_lt_one
        · exact (val_div_lt_one_iff hy0).mpr hA
      have c2 : ¬ (y 1 ≠ 0 ∧ (val (y 0 / y 1) ≤ 1 ∧ y 0 / y 1 ≠ 0) ∧ val (y 1) < 1 ∧ val (y 2) < 1) := by
        rintro ⟨hy1, ⟨hle, _⟩, _, _⟩
        rcases hA with hA | hA
        · exact hy1 hA
        · exact absurd ((val_div_le_one_iff hy1).mp hle) (not_le.mpr hA)
      rw [dif_pos c1, dif_neg c2, add_zero]
    · push_neg at hA
      obtain ⟨hy1, hA⟩ := hA
      have c1 : ¬ ((val (y 0) < 1 ∧ y 0 ≠ 0) ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1) := by
        rintro ⟨_, hlt, _⟩
        exact absurd ((val_div_lt_one_iff hy0).mp hlt) (not_lt.mpr hA)
      have c2 : y 1 ≠ 0 ∧ (val (y 0 / y 1) ≤ 1 ∧ y 0 / y 1 ≠ 0) ∧ val (y 1) < 1 ∧ val (y 2) < 1 :=
        ⟨hy1, ⟨(val_div_le_one_iff hy1).mpr hA, div_ne_zero hy0 hy1⟩, h1, h2⟩
      rw [dif_neg c1, dif_pos c2, zero_add]
  · rw [dif_neg hR]
    have c1 : ¬ ((val (y 0) < 1 ∧ y 0 ≠ 0) ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1) := by
      rintro ⟨⟨h0, hy0⟩, hlt, h2⟩
      exact hR ⟨⟨h0, hy0⟩, lt_trans ((val_div_lt_one_iff hy0).mp hlt) h0, h2⟩
    have c2 : ¬ (y 1 ≠ 0 ∧ (val (y 0 / y 1) ≤ 1 ∧ y 0 / y 1 ≠ 0) ∧ val (y 1) < 1 ∧ val (y 2) < 1) := by
      rintro ⟨hy1, ⟨hle, hq⟩, h1, h2⟩
      have hy0 : y 0 ≠ 0 := fun h => hq (by rw [h, zero_div])
      exact hR ⟨⟨lt_of_le_of_lt ((val_div_le_one_iff hy1).mp hle) h1, hy0⟩, h1, h2⟩
    rw [dif_neg c1, dif_neg c2, add_zero]

/-! ### The integrals -/

theorem ne_zero_of_generic {x : Fin (2+1) → VFType (M := M)}
    (hx : AlgebraicIndependent (vfParameterField S.base.real) x) (i : Fin (2+1)) : x i ≠ 0 :=
  hx.ne_zero i

theorem zG_onSet : S.zG ∈ Fn.onSet (S.nzVFSet ({0} : Finset (Fin (2+1)))).set.carrier := by
  intro x hx
  rw [zG_value, if_neg]
  rintro ⟨⟨_, h0⟩, _⟩
  apply hx
  rw [mem_nzVFSet]
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  exact h0

theorem zK_onSet : S.zK ∈ Fn.onSet (S.nzVFSet ({1} : Finset (Fin (2+1)))).set.carrier := by
  intro x hx
  rw [zK_value, if_neg, mul_zero]
  rintro ⟨_, ⟨_, h1⟩, _⟩
  apply hx
  rw [mem_nzVFSet]
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  exact h1

theorem integral_zG : S.zG.integral = S.qInv ^ 3 := by
  have h : S.zG.integral = (S.tri S.coneD S.coneD S.coneD).fn.integral := by
    refine S.integral_eq_of_generic_fn _ _ (fun x hx => ?_)
    rw [S.zG_value, tri1_value _ _ _ _ (one_value_eq _) (one_value_eq _) (one_value_eq _)]
    simp only [mem_coneD_rv, S.ne_zero_of_generic hx 0, ne_eq, not_false_eq_true, and_true]
  rw [h, integral_tri, krcOf_coneD]
  ring

theorem integral_zK : S.zK.integral = S.ell * S.qInv ^ 2 + S.zF0.integral := by
  rw [zK, Fn.withForm_add, Fn.integral_add]
  congr 1
  · have h : (Fn.withForm S.haarForm (S.tri S.unitsD S.coneNzD S.coneD).fn).integral =
        (S.tri S.tauD S.coneD S.coneD).fn.integral := by
      refine S.integral_eq_of_generic_fn _ _ (fun x hx => ?_)
      rw [Fn.value_withForm, tri1_value _ _ _ _ (one_value_eq _) (one_value_eq _) (one_value_eq _)]
      simp only [mem_coneNzD_rv, mem_coneD_rv, mem_unitsD_rv, S.ne_zero_of_generic hx 1, ne_eq,
        not_false_eq_true, and_true]
      by_cases h0 : val (x 0) = 1
      · rw [S.tauTri_value S.coneD S.coneD (one_value_eq _) (one_value_eq _) x h0]
        simp only [mem_coneD_rv, h0, true_and]
        split_ifs
        · rw [mul_one, S.rv0_haar x (ne_zero_of_val_eq_one h0)]
        · rw [mul_zero]
      · rw [S.tauTri_value_not_mem S.coneD S.coneD x h0]
        simp only [h0, false_and, if_false, mul_zero]
    rw [h, integral_tri, krcOf_tauD, krcOf_coneD]
    ring
  · refine S.integral_eq_of_generic_fn _ _ (fun x hx => ?_)
    rw [zF0, Fn.value_withForm, Fn.value_withForm,
      tri1_value _ _ _ _ (one_value_eq _) (one_value_eq _) (one_value_eq _),
      tri1_value _ _ _ _ (one_value_eq _) (one_value_eq _) (one_value_eq _)]
    simp only [mem_coneNzD_rv, mem_coneD_rv, S.ne_zero_of_generic hx 1, ne_eq, not_false_eq_true, and_true]

/-! ### `KRC = 0` -/

/-- **`A 𝐪⁻² = 𝐪⁻³ + (𝐥 + A) 𝐪⁻²`**, with `A 𝐪⁻² = ∫ F₀`. -/
theorem integral_zF0_eq : S.zF0.integral = S.qInv ^ 3 + (S.ell * S.qInv ^ 2 + S.zF0.integral) := by
  have h := congrArg Fn.integral S.zF0_eq
  rw [Fn.integral_add, zF1, zF2, Fn.integral_jacobian _ _ S.zG_onSet,
    Fn.integral_jacobian _ _ S.zK_onSet, integral_zG, integral_zK] at h
  exact h

/-- **`𝐪⁻¹ = 0` in `KRC`.** -/
theorem qInv_eq_zero : S.qInv = 0 := by
  have h := S.integral_zF0_eq
  have h0 : S.qInv ^ 3 + S.ell * S.qInv ^ 2 = 0 := by linear_combination -h
  rw [S.ell_eq] at h0
  have hq := S.q_mul_qInv
  calc S.qInv = S.qInv * (S.q * S.qInv) := by rw [hq, mul_one]
    _ = S.qInv ^ 3 + (S.q - S.qInv) * S.qInv ^ 2 := by ring
    _ = 0 := h0

/-- **`1 = 0` in `KRC`.** -/
theorem one_eq_zero : (1 : S.KRC) = 0 := by
  rw [← S.q_mul_qInv, S.qInv_eq_zero, mul_zero]

/-- **`KRC` is the zero ring.** -/
theorem subsingleton_KRC : Subsingleton S.KRC :=
  subsingleton_of_zero_eq_one S.one_eq_zero.symm

set_option maxHeartbeats 3200000 in
/-- `T₀ = N[ū⁻¹]` is the zero ring: `KRC` is free of rank `2` over it. -/
theorem t0_subsingleton :
    Subsingleton (KRCRing.T0 S.NormalizedRing (S.normalize S.o0) (S.normalize S.c0)) := by
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  haveI := hns
  haveI := S.subsingleton_KRC
  let pb := AdjoinRoot.powerBasis' (KRCRing.poly_monic S.NormalizedRing (S.normalize S.o0) (S.normalize S.c0))
  have hdim : 0 < pb.dim := by
    rw [AdjoinRoot.powerBasis'_dim, KRCRing.poly, Polynomial.natDegree_X_pow_sub_C]
    norm_num
  let i : Fin pb.dim := ⟨0, hdim⟩
  have h1 : pb.basis.repr (pb.basis i) i = 1 := by
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  have he : pb.basis i = 0 := Subsingleton.elim (α := S.KRC) _ _
  rw [he, map_zero, Finsupp.zero_apply] at h1
  exact zero_ne_one h1

/-- **`ū = (o₀ c₀)/[1]₁²` is nilpotent in the normalized ring.** -/
theorem u_isNilpotent : IsNilpotent (S.normalize S.o0 * S.normalize S.c0) := by
  have := S.t0_subsingleton
  have h : algebraMap S.NormalizedRing
      (KRCRing.T0 S.NormalizedRing (S.normalize S.o0) (S.normalize S.c0)) 1 = 0 := Subsingleton.elim _ _
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (KRCRing.u S.NormalizedRing (S.normalize S.o0) (S.normalize S.c0))) _ 1).mp h
  obtain ⟨n, rfl⟩ := hm
  refine ⟨n, ?_⟩
  simpa [KRCRing.u] using hm0

end Setting

end FourierSection2
