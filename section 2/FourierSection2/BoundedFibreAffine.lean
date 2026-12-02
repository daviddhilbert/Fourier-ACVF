import FourierSection2.BoundedUnaryFun

/-!
# Fibrewise affine unary maps

A **fibrewise affine map** (`FibreAffine S n`) is `φ(x) = x[i := a(x̂) xᵢ + b(x̂)]` on a clopen definable set
`U ⊆ VFⁿ` that is saturated in the coordinate `i`, where `a`, `b` do not depend on `xᵢ`, are continuous
on `U`, have definable codes, are bounded on bounded subsets of `U`, `a ≠ 0` on `U` and `v(a)` is
locally constant on `U`. The coefficients `a`, `b` may be arbitrary (non-polynomial) definable
functions of the other coordinates, so `φ` is in general not affine.

`FibreAffine.toUnaryMap` makes it a `UnaryMap` (with inverse `y ↦ y[i := (yᵢ - b) / a]` and partial
derivative `a`), so the change of variables of `BoundedUnaryMaps` and `BoundedUnaryFun` applies, with
the `Γ`-valued Jacobian `v(a)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- **A fibrewise affine unary map** `x ↦ x[i := a(x̂) xᵢ + b(x̂)]` of a clopen set. -/
structure FibreAffine (S : Set M) (n : ℕ) where
  U : Set (Fin n → VF M)
  U_clopen : IsClopen U
  U_def : S.Definable LRV (vfValues '' U)
  coord : Fin n
  sat : ∀ (x : Fin n → VF M) (c : VF M), Function.update x coord c ∈ U ↔ x ∈ U
  a : (Fin n → VF M) → VF M
  b : (Fin n → VF M) → VF M
  a_indep : ∀ (x : Fin n → VF M) (c : VF M), a (Function.update x coord c) = a x
  b_indep : ∀ (x : Fin n → VF M) (c : VF M), b (Function.update x coord c) = b x
  acode : (Fin n → M) → M
  bcode : (Fin n → M) → M
  acode_def : S.DefinableFun LRV acode
  bcode_def : S.DefinableFun LRV bcode
  acode_eq : ∀ x : Fin n → VF M, acode (vfValues x) = (a x).val
  bcode_eq : ∀ x : Fin n → VF M, bcode (vfValues x) = (b x).val
  a_ne : ∀ x ∈ U, a x ≠ 0
  a_cont : ContinuousOn a U
  b_cont : ContinuousOn b U
  bdd : ∀ γ : Gamma M, ∃ δ : Gamma M, ∀ x ∈ U, (∀ j, γ.val ≤ vfValue (x j)) →
    δ.val ≤ vfValue (a x) ∧ δ.val ≤ vfValue (b x)
  a_loc : ∀ x ∈ U, ∃ ρ : Gamma M, ∀ y ∈ U, Congruent (fun _ => ρ) x y → vfValue (a y) = vfValue (a x)

namespace FibreAffine

variable {S : Set M} {n : ℕ} (φ : FibreAffine (M := M) (G := G) S n)

/-- The new coordinate. -/
def g (x : Fin n → VF M) : VF M := φ.a x * x φ.coord + φ.b x

/-- The new coordinate of the inverse. -/
def ginv (y : Fin n → VF M) : VF M := (y φ.coord - φ.b y) * (φ.a y)⁻¹

theorem add_single_eq_update (x : Fin n → VF M) (t : VF M) :
    x + Pi.single φ.coord t = Function.update x φ.coord (x φ.coord + t) := by
  funext j
  by_cases hj : j = φ.coord
  · subst hj
    simp
  · simp [hj]

theorem g_definable : S.DefinableFun LRV (fun z : Fin n → M => iVFAdd (iVFMul (φ.acode z) (z φ.coord)) (φ.bcode z)) :=
  scalarAddCode_definable (scalarMulCode_definable φ.acode_def (Set.DefinableFun.proj LRV)) φ.bcode_def

theorem ginv_definable :
    S.DefinableFun LRV (fun z : Fin n → M => iVFMul (iVFAdd (z φ.coord) (iVFNeg (φ.bcode z))) (invCode (φ.acode z))) := by
  have hinv : S.DefinableFun LRV (fun z : Fin n → M => invCode (φ.acode z)) :=
    (invCode_definableFun S (0 : Fin 1)).comp (g := fun z : Fin n → M => ![φ.acode z])
      (fun i => by fin_cases i; exact φ.acode_def)
  exact scalarMulCode_definable (scalarSubCode_definable (Set.DefinableFun.proj LRV) φ.bcode_def) hinv

/-- **The unary map of a fibrewise affine map.** -/
def toUnaryMap : UnaryMap (M := M) (G := G) S n where
  U := φ.U
  U_clopen := φ.U_clopen
  coord := φ.coord
  g := φ.g
  ginv := φ.ginv
  gcode z := iVFAdd (iVFMul (φ.acode z) (z φ.coord)) (φ.bcode z)
  gcode_def := φ.g_definable
  gcode_eq x := by
    show iVFAdd (iVFMul (φ.acode (vfValues x)) (x φ.coord).val) (φ.bcode (vfValues x)) = (φ.g x).val
    rw [φ.acode_eq, φ.bcode_eq]
    rfl
  ginvcode z := iVFMul (iVFAdd (z φ.coord) (iVFNeg (φ.bcode z))) (invCode (φ.acode z))
  ginvcode_def := φ.ginv_definable
  ginvcode_eq x := by
    show iVFMul (iVFAdd (x φ.coord).val (iVFNeg (φ.bcode (vfValues x)))) (invCode (φ.acode (vfValues x))) =
      (φ.ginv x).val
    rw [φ.acode_eq, φ.bcode_eq, invCode_vf]
    rfl
  U_def := φ.U_def
  maps_to x hx := (φ.sat x _).mpr hx
  inv_maps_to y hy := (φ.sat y _).mpr hy
  left_inv x hx := by
    have ha := φ.a_ne x hx
    simp only [ginv, g, φ.a_indep, φ.b_indep, Function.update_self]
    field_simp
    ring
  right_inv y hy := by
    have ha := φ.a_ne y hy
    simp only [ginv, g, φ.a_indep, φ.b_indep, Function.update_self]
    field_simp
    ring
  cont := (φ.a_cont.mul (continuous_apply φ.coord).continuousOn).add φ.b_cont
  cont_inv := ((continuous_apply φ.coord).continuousOn.sub φ.b_cont).mul (φ.a_cont.inv₀ φ.a_ne)
  bounded γ := by
    obtain ⟨δ, hδ⟩ := φ.bdd γ
    refine ⟨min (δ * γ) δ, fun x hx hxγ => ?_⟩
    obtain ⟨ha, hb⟩ := hδ x hx hxγ
    have h1 : (δ * γ).val ≤ vfValue (φ.a x * x φ.coord) := by
      rw [vfValue_mul_eq]
      exact mul_le_mul' ha (hxγ φ.coord)
    have hmin1 : (min (δ * γ) δ).val ≤ (δ * γ).val := min_le_left _ _
    have hmin2 : (min (δ * γ) δ).val ≤ δ.val := min_le_right _ _
    exact (le_min (hmin1.trans h1) (hmin2.trans hb)).trans (min_le_value_add _ _)
  d := φ.a
  dcode := φ.acode
  dcode_def := φ.acode_def
  dcode_eq := φ.acode_eq
  d_ne := φ.a_ne
  d_loc := φ.a_loc
  partial_deriv x hx := by
    intro ε
    refine ⟨1, fun t ht _ => ?_⟩
    have he : Function.update (x + Pi.single φ.coord t) φ.coord (φ.g (x + Pi.single φ.coord t)) φ.coord -
        Function.update x φ.coord (φ.g x) φ.coord - φ.a x * t = 0 := by
      simp only [Function.update_self, g]
      rw [φ.add_single_eq_update, φ.a_indep, φ.b_indep, Function.update_self]
      ring
    rw [he, map_zero]
    exact value_lt_infinity (mul_ne_zero (finiteValue_ne_zero ε)
      (fun he => ht ((vfValue_eq_zero_iff t).mp he)))

theorem toUnaryMap_U : φ.toUnaryMap.U = φ.U := rfl

theorem toUnaryMap_F (x : Fin n → VF M) :
    φ.toUnaryMap.F x = Function.update x φ.coord (φ.a x * x φ.coord + φ.b x) := rfl

theorem toUnaryMap_Finv (y : Fin n → VF M) :
    φ.toUnaryMap.Finv y = Function.update y φ.coord ((y φ.coord - φ.b y) * (φ.a y)⁻¹) := rfl

theorem toUnaryMap_d (x : Fin n → VF M) : φ.toUnaryMap.d x = φ.a x := rfl

end FibreAffine

end FourierSection2.Bounded
