import FourierSection3.T35UnitLaw
import FourierSection3.Averaging

/-!
# `𝐨_γ 𝐜_{-γ} = 1`

For `γ, δ ∈ Γ(S)` with `γ + δ < 0`, on `VF²` with coordinates `(y, x)` (`y` integrated first), let
* `T = {v(x) > γ, v(y) > δ, v(yx) > 0}`,
* `A = {v(x) ≥ -δ, v(y) > δ} = 𝔠(0, -δ) × 𝔬(0, δ) ⊆ T`,
* `H = {v(x) > γ, v(y) > δ, v(yx - 1) > 0}`.

For each `x` the slice of `H` at `x` is the slice of `𝟙_T - 𝟙_A` translated by `x⁻¹`
(`fibre_hFn`; both vanish unless `γ < v(x) < -δ`, where they are `𝟙_{𝔬(x⁻¹, -v(x))}` and
`𝟙_{𝔬(0, -v(x))}`). By translation invariance in the slice and Fubini, `[H] = [T] - 𝐜_{-δ}𝐨_δ`
(`integral_hFn`). The sets `T` and `H` are symmetric under exchanging `(x, γ)` and `(y, δ)`
(`integral_tFn_swap`, `integral_hFn_swap`), so `𝐨_δ 𝐜_{-δ} = 𝐨_γ 𝐜_{-γ}` (`ballProduct_pair`).
With `δ = γ` (if `γ < 0`) or `δ = -2γ` (if `γ > 0`) and the pair `(0, δ)`, `𝐨_γ 𝐜_{-γ} = 𝐨_0 𝐜_0 = 1`
(`ballProductHyp`). Hence **Lemma 3.15** holds without hypothesis (`lemma_3_15'`).

This is the argument of the paper's corollary on dual volumes, with its change of variables
`(x, y) ↦ (x, y + x⁻¹)` replaced by a translation in each slice. In `Γ` (multiplicative
notation) `-γ` is `γ⁻¹` and `γ + δ < 0` is `γ * δ < 1`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "Γ∞" => Values.GammaTop (M := M)

/-! ### Valuations -/

theorem vval_ne_zero {x : VFType (M := M)} (hx : x ≠ 0) : vval x ≠ 0 := by
  intro h
  have := vval_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, vval_one, h, zero_mul] at this
  exact one_ne_zero this

theorem one_lt_vval_zero : (1 : Γ∞) < vval (0 : VFType (M := M)) :=
  lt_of_le_of_ne (le_vval_zero 1) (by rw [vval_zero]; exact one_ne_zero)

theorem lt_vval_zero {g : Γ∞} (hg : g ≠ 0) : g < vval (0 : VFType (M := M)) :=
  lt_of_le_of_ne (le_vval_zero g) (by rw [vval_zero]; exact hg)

theorem not_one_lt_vval_neg_one : ¬ (1 : Γ∞) < vval (-1 : VFType (M := M)) := by
  rw [vval_neg, vval_one]; exact lt_irrefl _

/-- If `v(u) > δ` and `v(x) ≥ -δ` then `v(ux) > 0`. -/
theorem one_lt_vval_mul {d : Γ∞} (hd : d ≠ 0) {u x : VFType (M := M)} (hu : d < vval u)
    (hx0 : x ≠ 0) (hx : d⁻¹ ≤ vval x) : (1 : Γ∞) < vval (u * x) := by
  rw [vval_mul]
  have h1 : d * vval x < vval u * vval x := mul_lt_mul_of_ne_zero hu (vval_ne_zero hx0)
  have h2 : d * d⁻¹ ≤ d * vval x := mul_le_mul_right hx d
  rw [mul_inv_cancel₀ hd] at h2
  exact lt_of_le_of_lt h2 h1

/-- `v(a) > 0` and `v(a - 1) > 0` are incompatible. -/
theorem not_one_lt_both {a : VFType (M := M)} (ha : (1 : Γ∞) < vval a) (ha' : (1 : Γ∞) < vval (a - 1)) : False := by
  have h := lt_vval_sub ha ha'
  rw [sub_sub_cancel, vval_one] at h
  exact lt_irrefl _ h

/-- If `v(ux - 1) > 0` and `v(x) < -δ` then `v(u) > δ`. -/
theorem lt_vval_of_one_lt_sub {d : Γ∞} (hd : d ≠ 0) {u x : VFType (M := M)} (_hx0 : x ≠ 0)
    (hx : vval x < d⁻¹) (h : (1 : Γ∞) < vval (u * x - 1)) : d < vval u := by
  have hge : (1 : Γ∞) ≤ vval (u * x) := by
    have := le_vval_add (le_of_lt h) (le_of_eq (vval_one (M := M)).symm)
    rwa [sub_add_cancel] at this
  by_contra hn
  push Not at hn
  have h1 : vval u * vval x ≤ d * vval x := mul_le_mul_left hn _
  have h2 : vval x * d < d⁻¹ * d := mul_lt_mul_of_ne_zero hx hd
  rw [inv_mul_cancel₀ hd, mul_comm] at h2
  rw [vval_mul] at hge
  exact absurd (lt_of_le_of_lt (hge.trans h1) h2) (lt_irrefl _)

/-- If `v(ux - 1) > 0` and `v(x) < -δ` then `v(u - x⁻¹) > δ`. -/
theorem lt_vval_sub_inv {d : Γ∞} (hd : d ≠ 0) {u x : VFType (M := M)} (hx0 : x ≠ 0)
    (hx : vval x < d⁻¹) (h : (1 : Γ∞) < vval (u * x - 1)) : d < vval (u - x⁻¹) := by
  have e : u - x⁻¹ = (u * x - 1) * x⁻¹ := by field_simp
  rw [e, vval_mul, vval_inv]
  have hxv := vval_ne_zero hx0
  have h1 : 1 * (vval x)⁻¹ < vval (u * x - 1) * (vval x)⁻¹ := mul_lt_mul_of_ne_zero h (inv_ne_zero hxv)
  rw [one_mul] at h1
  have h2 : vval x * (d * (vval x)⁻¹) < d⁻¹ * (d * (vval x)⁻¹) :=
    mul_lt_mul_of_ne_zero hx (mul_ne_zero hd (inv_ne_zero hxv))
  have eL : vval x * (d * (vval x)⁻¹) = d := by rw [mul_left_comm, mul_inv_cancel₀ hxv, mul_one]
  have eR : d⁻¹ * (d * (vval x)⁻¹) = (vval x)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [eL, eR] at h2
  exact lt_trans h2 h1

/-- **The identity of the slices**, as an identity of indicator values. With `g = γ`, `d = δ`,
`c = x⁻¹`: `𝟙_H(u, x) = 𝟙_T(u - c, x) - 𝟙_A(u - c, x)`. -/
theorem slice_ite {R : Type} [CommRing R] {g d : Γ∞} (hd : d ≠ 0) (hg : g ≠ 0) (hgd : g < d⁻¹)
    (x u : VFType (M := M)) :
    ((if g < vval x then (1 : R) else 0) * (if d < vval u then 1 else 0)) *
        (if (1 : Γ∞) < vval (u * x - 1) then 1 else 0) =
      ((if g < vval x then 1 else 0) * (if d < vval (u - x⁻¹) then 1 else 0)) *
          (if (1 : Γ∞) < vval ((u - x⁻¹) * x) then 1 else 0) -
        (if d⁻¹ ≤ vval x then 1 else 0) * (if d < vval (u - x⁻¹) then 1 else 0) := by
  by_cases hx0 : x = 0
  · subst hx0
    have e1 : u * 0 - 1 = (-1 : VFType (M := M)) := by ring
    have e2 : (u - (0 : VFType (M := M))⁻¹) * 0 = 0 := by ring
    have e3 : u - (0 : VFType (M := M))⁻¹ = u := by rw [inv_zero, sub_zero]
    rw [e1, e2, e3]
    simp only [if_neg not_one_lt_vval_neg_one, if_pos one_lt_vval_zero, if_pos (lt_vval_zero (M := M) hg),
      if_pos (le_vval_zero (M := M) d⁻¹)]
    ring
  · by_cases h1 : d⁻¹ ≤ vval x
    · have hgx : g < vval x := lt_of_lt_of_le hgd h1
      by_cases hu : d < vval u
      · have h' : ¬ (1 : Γ∞) < vval (u * x - 1) := fun h => not_one_lt_both (one_lt_vval_mul hd hu hx0 h1) h
        by_cases hw : d < vval (u - x⁻¹)
        · simp only [if_pos hgx, if_pos h1, if_pos hu, if_neg h', if_pos hw, if_pos (one_lt_vval_mul hd hw hx0 h1)]
          ring
        · simp only [if_pos hgx, if_pos h1, if_pos hu, if_neg h', if_neg hw]
          ring
      · by_cases hw : d < vval (u - x⁻¹)
        · simp only [if_pos hgx, if_pos h1, if_neg hu, if_pos hw, if_pos (one_lt_vval_mul hd hw hx0 h1)]
          ring
        · simp only [if_pos hgx, if_pos h1, if_neg hu, if_neg hw]
          ring
    · have h1' : vval x < d⁻¹ := lt_of_not_ge h1
      have e : (u - x⁻¹) * x = u * x - 1 := by field_simp
      rw [e]
      by_cases h2 : g < vval x
      · by_cases h3 : (1 : Γ∞) < vval (u * x - 1)
        · simp only [if_neg h1, if_pos h2, if_pos h3, if_pos (lt_vval_of_one_lt_sub hd hx0 h1' h3),
            if_pos (lt_vval_sub_inv hd hx0 h1' h3)]
          ring
        · simp only [if_neg h1, if_pos h2, if_neg h3]
          ring
      · simp only [if_neg h1, if_neg h2]
        ring

variable (S : Setting M)

/-! ### The functions -/

/-- `(y, x) ↦ y x`. -/
def prodPM : S.VFPointMap 1 0 :=
  S.ratVFPointMap (fun _ => MvPolynomial.map (Int.castRingHom (VFType (M := M)))
      (MvPolynomial.X (Fin.castAdd _ 0) * MvPolynomial.X (Fin.castAdd _ 1) : MvPolynomial (Fin ((1+1)+(1+1))) ℤ))
    (fun _ d => by rw [MvPolynomial.coeff_map]; exact S.intCast_mem_base _)

/-- `(y, x) ↦ y x - 1`. -/
def prod1PM : S.VFPointMap 1 0 :=
  S.ratVFPointMap (fun _ => MvPolynomial.map (Int.castRingHom (VFType (M := M)))
      (MvPolynomial.X (Fin.castAdd _ 0) * MvPolynomial.X (Fin.castAdd _ 1) - 1 : MvPolynomial (Fin ((1+1)+(1+1))) ℤ))
    (fun _ d => by rw [MvPolynomial.coeff_map]; exact S.intCast_mem_base _)

variable {S}

theorem prodPM_apply (z : Fin (1+1) → VFType (M := M)) : (prodPM S).toFun z 0 = z 0 * z 1 := by
  simp only [prodPM, ratVFPointMap_apply, MvPolynomial.eval_map, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, Fin.append_left]

theorem prod1PM_apply (z : Fin (1+1) → VFType (M := M)) : (prod1PM S).toFun z 0 = z 0 * z 1 - 1 := by
  simp only [prod1PM, ratVFPointMap_apply, MvPolynomial.eval_map, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_one, Fin.append_left]

variable (S)
variable {γ δ : Values.Gamma (M := M)}

/-- `𝟙_T(y, x) = 𝟙[v(x) > γ] 𝟙[v(y) > δ] 𝟙[v(yx) > 0]`. -/
def tFn (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma) : S.Fn 1 :=
  ((indicator S (ballVF S γ hγ)).pull (pr1PM S) * (indicator S (ballVF S δ hδ)).pull (pr0PM S)) *
    (indicator S (mmVF S)).pull (prodPM S)

/-- `𝟙_A(y, x) = 𝟙[v(x) ≥ -δ] 𝟙[v(y) > δ]`. -/
def aFn (hδ : δ ∈ S.base.gamma) : S.Fn 1 :=
  (closedBallInd S δ⁻¹ (S.gamma_inv_mem hδ)).pull (pr1PM S) * (indicator S (ballVF S δ hδ)).pull (pr0PM S)

/-- `𝟙_H(y, x) = 𝟙[v(x) > γ] 𝟙[v(y) > δ] 𝟙[v(yx - 1) > 0]`. -/
def hFn (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma) : S.Fn 1 :=
  ((indicator S (ballVF S γ hγ)).pull (pr1PM S) * (indicator S (ballVF S δ hδ)).pull (pr0PM S)) *
    (indicator S (mmVF S)).pull (prod1PM S)

variable {S}

theorem krcExt_pull_closedBall {T : Setting M} (hγ : γ ∈ S.base.gamma) (θ : S.VFPointMap 1 0)
    (z : Fin (1+1) → VFType (M := M)) (h : (S.extendVF z).Le T) :
    krcExt h (((closedBallInd S γ hγ).pull θ).value z) = if γ.val ≤ vval (θ.toFun z 0) then 1 else 0 :=
  (congrArg (krcExt h) (Fn.value_pull θ _ z)).trans ((krcExt_comp _ _ _).trans
    ((congrArg _ (closedBallInd_value (S := S) (γ := γ) (hγ := hγ) _)).trans (krcExt_ite_one _ _)))

theorem mem_ball_iff (hγ : γ ∈ S.base.gamma) (a : VFType (M := M)) :
    (fun _ : Fin (0+1) => a) ∈ (ballVF S γ hγ).carrier ↔ γ.val < vval a := Iff.rfl

theorem krcExt_tFn {T : Setting M} (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma)
    (z : Fin (1+1) → VFType (M := M)) (h : (S.extendVF z).Le T) :
    krcExt h ((tFn S hγ hδ).value z) =
      ((if γ.val < vval (z 1) then 1 else 0) * (if δ.val < vval (z 0) then 1 else 0)) *
        (if (1 : Γ∞) < vval (z 0 * z 1) then 1 else 0) := by
  have i1 := krcExt_pull_indicator (ballVF S γ hγ) (pr1PM S) z h
  have i2 := krcExt_pull_indicator (ballVF S δ hδ) (pr0PM S) z h
  have i3 := krcExt_pull_indicator (mmVF S) (prodPM S) z h
  rw [pr1PM_apply] at i1
  rw [pr0PM_apply] at i2
  replace i1 := i1.trans (if_congr (mem_ball_iff hγ (z 1)) rfl rfl)
  replace i2 := i2.trans (if_congr (mem_ball_iff hδ (z 0)) rfl rfl)
  have c3 : (prodPM S).toFun z ∈ (mmVF S).carrier ↔ (1 : Γ∞) < vval (z 0 * z 1) := by
    rw [mem_mmVF, prodPM_apply, mem_MMset_iff]
  refine (congrArg (krcExt h) ((Fn.value_mul _ _ z).trans (congrArg (· * _) (Fn.value_mul _ _ z)))).trans ?_
  refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) i1 i2)) ?_)
  exact i3.trans (if_congr c3 rfl rfl)

theorem krcExt_hFn {T : Setting M} (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma)
    (z : Fin (1+1) → VFType (M := M)) (h : (S.extendVF z).Le T) :
    krcExt h ((hFn S hγ hδ).value z) =
      ((if γ.val < vval (z 1) then 1 else 0) * (if δ.val < vval (z 0) then 1 else 0)) *
        (if (1 : Γ∞) < vval (z 0 * z 1 - 1) then 1 else 0) := by
  have i1 := krcExt_pull_indicator (ballVF S γ hγ) (pr1PM S) z h
  have i2 := krcExt_pull_indicator (ballVF S δ hδ) (pr0PM S) z h
  have i3 := krcExt_pull_indicator (mmVF S) (prod1PM S) z h
  rw [pr1PM_apply] at i1
  rw [pr0PM_apply] at i2
  replace i1 := i1.trans (if_congr (mem_ball_iff hγ (z 1)) rfl rfl)
  replace i2 := i2.trans (if_congr (mem_ball_iff hδ (z 0)) rfl rfl)
  have c3 : (prod1PM S).toFun z ∈ (mmVF S).carrier ↔ (1 : Γ∞) < vval (z 0 * z 1 - 1) := by
    rw [mem_mmVF, prod1PM_apply, mem_MMset_iff]
  refine (congrArg (krcExt h) ((Fn.value_mul _ _ z).trans (congrArg (· * _) (Fn.value_mul _ _ z)))).trans ?_
  refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) i1 i2)) ?_)
  exact i3.trans (if_congr c3 rfl rfl)

theorem krcExt_aFn {T : Setting M} (hδ : δ ∈ S.base.gamma)
    (z : Fin (1+1) → VFType (M := M)) (h : (S.extendVF z).Le T) :
    krcExt h ((aFn S hδ).value z) =
      (if (δ.val)⁻¹ ≤ vval (z 1) then 1 else 0) * (if δ.val < vval (z 0) then 1 else 0) := by
  have i1 := krcExt_pull_closedBall (S.gamma_inv_mem hδ) (pr1PM S) z h
  have i2 := krcExt_pull_indicator (ballVF S δ hδ) (pr0PM S) z h
  rw [pr1PM_apply] at i1
  rw [pr0PM_apply] at i2
  replace i1 := i1.trans (if_congr (Iff.rfl : (δ⁻¹).val ≤ vval (z 1) ↔ (δ.val)⁻¹ ≤ vval (z 1)) rfl rfl)
  replace i2 := i2.trans (if_congr (mem_ball_iff hδ (z 0)) rfl rfl)
  exact (congrArg (krcExt h) (Fn.value_mul _ _ z)).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) i1 i2))

/-! ### The slices -/

/-- **The slice of `H` at `x` is the slice of `T - A` translated by `x⁻¹`.** -/
theorem fibre_hFn (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma) (hγδ : γ < δ⁻¹)
    (x : Fin (0+1) → VFType (M := M)) :
    (hFn S hγ hδ).fibre x =
      ((tFn S hγ hδ - aFn S hδ).fibre x).pull
        (affVFPointMap (S.extendVF x) false (fun _ => (x 0)⁻¹)
          (fun _ => (S.extendVF x).vfInv_mem_base (S.extendVF_contains x 0))) := by
  apply Fn.ext
  intro y
  let S' := S.extendVF x
  let θ := affVFPointMap S' (n := 0) false (fun _ => (x 0)⁻¹) (fun _ => S'.vfInv_mem_base (S.extendVF_contains x 0))
  -- left side
  have L := (fibre_value_eq_krcExt (hFn S hγ hδ) x y).trans (krcExt_hFn hγ hδ _ _)
  -- right side
  have R1 := Fn.value_pull θ ((tFn S hγ hδ - aFn S hδ).fibre x) y
  have R2 := fibre_value_eq_krcExt (tFn S hγ hδ - aFn S hδ) x (θ.toFun y)
  have R3 := krcExt_comp (le_of_eq' (S.extendVF_cons x (θ.toFun y)).symm) (θ.le y)
    ((tFn S hγ hδ - aFn S hδ).value (Fin.cons (θ.toFun y 0) x))
  have R4 : krcExt (Le.trans' (le_of_eq' (S.extendVF_cons x (θ.toFun y)).symm) (θ.le y))
      ((tFn S hγ hδ - aFn S hδ).value (Fin.cons (θ.toFun y 0) x)) = _ :=
    (congrArg _ (value_sub' S _ _ _)).trans ((map_sub _ _ _).trans
      (congrArg₂ (· - ·) (krcExt_tFn hγ hδ _ _) (krcExt_aFn hδ _ _)))
  refine L.trans (Eq.trans ?_ (R1.trans ((congrArg _ R2).trans (R3.trans R4))).symm)
  have hd : δ.val ≠ 0 := fun h => δ.property (h.trans Values.infinity_eq_zero.symm)
  have hg : γ.val ≠ 0 := fun h => γ.property (h.trans Values.infinity_eq_zero.symm)
  exact slice_ite hd hg (show γ.val < (δ.val)⁻¹ from hγδ) (x 0) (y 0)

theorem headIntegral_hFn (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma) (hγδ : γ < δ⁻¹) :
    Fn.headIntegral (hFn S hγ hδ) = Fn.headIntegral (tFn S hγ hδ - aFn S hδ) := by
  apply Fn.ext
  intro x
  refine (Fn.value_headIntegral _ x).trans (Eq.trans ?_ (Fn.value_headIntegral _ x).symm)
  rw [fibre_hFn hγ hδ hγδ x]
  exact integral_pull_aff _ false _ _ _

/-- **`[H] = [T] - [A]`.** -/
theorem integral_hFn (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma) (hγδ : γ < δ⁻¹) :
    (hFn S hγ hδ).integral = (tFn S hγ hδ).integral - (aFn S hδ).integral := by
  rw [← Fn.integral_headIntegral, headIntegral_hFn hγ hδ hγδ, Fn.integral_headIntegral]
  have h := Fn.integral_add (tFn S hγ hδ - aFn S hδ) (aFn S hδ)
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-! ### The volume of `A` -/

theorem pr0PM_eq_sel : ∀ z, (pr0PM S).toFun z = (selPointMap S (headBlock 0 0)).toFun z := fun z => by
  rw [pr0PM_apply]; funext i; fin_cases i; rfl

theorem pr1PM_eq_sel : ∀ z, (pr1PM S).toFun z = (selPointMap S (tailBlock 0 0)).toFun z := fun z => by
  rw [pr1PM_apply]; funext i; fin_cases i; rfl

/-- **`[A] = 𝐨_δ 𝐜_{-δ}`.** -/
theorem integral_aFn (hδ : δ ∈ S.base.gamma) :
    (aFn S hδ).integral = S.oBall hδ * S.cBall (S.gamma_inv_mem hδ) := by
  unfold aFn
  rw [mul_comm, pull_congr S _ _ (pr0PM_eq_sel (S := S)), pull_congr S _ _ (pr1PM_eq_sel (S := S)),
    integral_prod_head1, integral_ball, integral_closedBall]

/-! ### Symmetry -/

theorem pull_swap_ind_pr1 (D : VFSet S 0) :
    ((indicator S D).pull (pr1PM S)).pull (permPointMap S (swap2 : Fin (1+1) → Fin (1+1))) =
      (indicator S D).pull (pr0PM S) :=
  pull_pull_eq _ _ _ _ (fun z => by rw [pr1PM_apply, pr0PM_apply]; rfl)

theorem pull_swap_ind_pr0 (D : VFSet S 0) :
    ((indicator S D).pull (pr0PM S)).pull (permPointMap S (swap2 : Fin (1+1) → Fin (1+1))) =
      (indicator S D).pull (pr1PM S) :=
  pull_pull_eq _ _ _ _ (fun z => by rw [pr1PM_apply, pr0PM_apply]; rfl)

theorem pull_swap_prod (D : VFSet S 0) :
    ((indicator S D).pull (prodPM S)).pull (permPointMap S (swap2 : Fin (1+1) → Fin (1+1))) =
      (indicator S D).pull (prodPM S) :=
  pull_pull_eq _ _ _ _ (fun z => by
    funext i; fin_cases i
    show (prodPM S).toFun (z ∘ (swap2 : Fin (1+1) → Fin (1+1))) 0 = (prodPM S).toFun z 0
    rw [prodPM_apply, prodPM_apply]; exact mul_comm _ _)

theorem pull_swap_prod1 (D : VFSet S 0) :
    ((indicator S D).pull (prod1PM S)).pull (permPointMap S (swap2 : Fin (1+1) → Fin (1+1))) =
      (indicator S D).pull (prod1PM S) :=
  pull_pull_eq _ _ _ _ (fun z => by
    funext i; fin_cases i
    show (prod1PM S).toFun (z ∘ (swap2 : Fin (1+1) → Fin (1+1))) 0 = (prod1PM S).toFun z 0
    rw [prod1PM_apply, prod1PM_apply]; exact congrArg (· - 1) (mul_comm _ _))

theorem integral_tFn_swap (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma) :
    (tFn S hγ hδ).integral = (tFn S hδ hγ).integral := by
  rw [← integral_pull_perm S swap2 (tFn S hγ hδ)]
  unfold tFn
  rw [Fn.pull_mul, Fn.pull_mul, pull_swap_ind_pr1, pull_swap_ind_pr0, pull_swap_prod, mul_comm
    ((indicator S (ballVF S γ hγ)).pull (pr0PM S))]

theorem integral_hFn_swap (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma) :
    (hFn S hγ hδ).integral = (hFn S hδ hγ).integral := by
  rw [← integral_pull_perm S swap2 (hFn S hγ hδ)]
  unfold hFn
  rw [Fn.pull_mul, Fn.pull_mul, pull_swap_ind_pr1, pull_swap_ind_pr0, pull_swap_prod1, mul_comm
    ((indicator S (ballVF S γ hγ)).pull (pr0PM S))]

/-! ### `𝐨_γ 𝐜_{-γ} = 1` -/

theorem lt_inv_of_mul_lt_one {γ δ : Values.Gamma (M := M)} (h : γ * δ < 1) : γ < δ⁻¹ := by
  have := mul_lt_mul_left h δ⁻¹
  rwa [mul_assoc, mul_inv_cancel, mul_one, one_mul] at this

/-- **`𝐨_δ 𝐜_{-δ} = 𝐨_γ 𝐜_{-γ}`** for `γ, δ ∈ Γ(S)` with `γ + δ < 0`. -/
theorem ballProduct_pair (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma) (hγδ : γ * δ < 1) :
    S.oBall hδ * S.cBall (S.gamma_inv_mem hδ) = S.oBall hγ * S.cBall (S.gamma_inv_mem hγ) := by
  have k1 := integral_hFn hγ hδ (lt_inv_of_mul_lt_one hγδ)
  have k2 := integral_hFn hδ hγ (lt_inv_of_mul_lt_one (by rwa [mul_comm] at hγδ))
  rw [integral_hFn_swap hγ hδ, integral_tFn_swap hγ hδ, k2] at k1
  rw [← integral_aFn hδ, ← integral_aFn hγ]
  exact (sub_right_inj.mp k1).symm

/-- **`𝐨_γ 𝐜_{-γ} = 1`** for every `γ ∈ Γ(T)`, over every setting `T`. -/
theorem ballProductHyp : BallProductHyp M := by
  intro T γ h1 h2
  have p1 : T.oBall T.gamma_one_mem * T.cBall (T.gamma_inv_mem T.gamma_one_mem) = 1 :=
    ballProduct_of_unit T (RVUnit.one T) T.gamma_one_mem _ (by
      show (1 : Values.Gamma (M := M)).val = Values.vrv (1 : CanonicalRV.RVSort M)
      rw [RVOperations.vrv_one, Values.gamma_val_one])
  rcases lt_trichotomy γ 1 with hlt | heq | hgt
  · have e := ballProduct_pair (S := T) T.gamma_one_mem h1 (by rwa [one_mul])
    exact e.trans p1
  · subst heq
    exact p1
  · have hd : γ⁻¹ * γ⁻¹ ∈ T.base.gamma := T.gamma_mul_mem h2 h2
    have hlt1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt hgt
    have e1 := ballProduct_pair (S := T) h1 hd (by
      rw [← mul_assoc, mul_inv_cancel, one_mul]; exact hlt1)
    have e2 := ballProduct_pair (S := T) T.gamma_one_mem hd (by
      rw [one_mul]; exact Left.mul_lt_one hlt1 hlt1)
    exact e1.symm.trans (e2.trans p1)

/-- **Lemma 3.15**, without hypothesis. -/
theorem lemma_3_15' {m : ℕ} (D : AvgData S m) (f : intRepSubmodule S m) :
    integralIfn (S := S) m (Submodule.Quotient.mk ⟨restrA S D.A f, restrA_mem D.A f.2⟩) =
      integralIfn (S := S) m (Submodule.Quotient.mk ⟨avgRep D f, avgRep_mem D f.2⟩) :=
  lemma_3_15 ballProductHyp D f

end FourierSection3
