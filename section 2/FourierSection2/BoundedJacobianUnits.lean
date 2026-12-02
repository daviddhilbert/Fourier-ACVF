import FourierSection2.BoundedJacobianMaps

/-!
# An instance: inversion on the unit group

**`Setting.unitInv`**: the inversion `x ↦ x⁻¹` of `𝒰 = {x : v(x) = 0} = GL₁(𝒪)` is a Jacobian map, with
`jac(y) = -y⁻²` (it is not affine). Hence, by `Setting.Fun.integral_cov`:

* **`Setting.Fun.integral_unitInv`**: `∫ f(x⁻¹) dx = ∫ f(x) dx` for every function `f` on `𝒰`
  (`Setting.Fun.unitInv_value`: the transformed function has the value `f(y⁻¹)` at `y ∈ 𝒰`, the Jacobian factor
  being `𝐣_0 = 1`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open scoped Matrix

namespace FourierSection2.Setting

open Bounded Bounded.Graph Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- The value of an expression at `y` is definable over `T ∪ {y}`. -/
theorem vexpr_def {n : ℕ} (T : Set M) (e : VExpr n) (y : Fin n → VF M) :
    (Bounded.adjoinPt T y).Definable₁ LRV {(e.eval y).val} := by
  have hF : (Bounded.adjoinPt T y).DefinableFun LRV (fun _ : Fin 1 → M => e.code (vfValues y)) :=
    (VExpr.code_definable _ e).comp (fun j => LRV.definableFun_const _ (Or.inr ⟨j, rfl⟩))
  have h := (Set.DefinableFun.proj LRV (A := Bounded.adjoinPt T y) (i := (0 : Fin 1))).ofPred_eq hF
  rw [VExpr.code_vfValues] at h
  exact h

theorem unit_inv_value {a : VF M} (ha : vfValue a = (1 : Gamma M).val) : vfValue a⁻¹ = (1 : Gamma M).val := by
  rw [vfValue_inv_eq (ne_zero_of_vfValue_le ha.le), ha, ← Values.gamma_val_inv, inv_one]

theorem value_one_of_close {a b : VF M} {δ : Gamma M} (hδ : (1 : Gamma M) ≤ δ) (ha : vfValue a = (1 : Gamma M).val)
    (hab : δ.val < vfValue (a - b)) : vfValue b = (1 : Gamma M).val := by
  have h1 : (1 : Gamma M).val < vfValue (a - b) := lt_of_le_of_lt (show (1 : Gamma M).val ≤ δ.val from hδ) hab
  rw [vfValue_eq_of_close (α := 1) ha.le h1, ha]

/-- `𝒰` is clopen. -/
theorem unit_clopen : IsClopen (Bounded.sphereSet (1 : Gamma M)) := by
  have key : ∀ a b : Fin 1 → VF M, Congruent (fun _ => (1 : Gamma M)) a b →
      a ∈ Bounded.sphereSet (1 : Gamma M) → b ∈ Bounded.sphereSet (1 : Gamma M) := by
    intro a b hab ha
    have ha' : vfValue (a 0) = (1 : Gamma M).val := ha
    show vfValue (b 0) = (1 : Gamma M).val
    rw [vfValue_eq_of_close (α := 1) ha'.le (hab 0), ha']
  have hinv : AlphaInvariant (fun _ => (1 : Gamma M)) (Bounded.sphereSet (1 : Gamma M)) :=
    fun a b hab => ⟨key a b hab, key b a hab.symm⟩
  exact hinv.isClopen modelValued_compatible

/-- The inversion on `𝒰`, as a continuous definable map. -/
def unitInvData (S : Setting M) : S.GraphData 1 where
  A := Bounded.sphereSet (1 : Gamma M)
  A_clopen := unit_clopen
  A_def := Bounded.sphereSet_definable (Bounded.gammaNamed_one S.hc _)
  φ := fun x _ => (x 0)⁻¹
  code := fun z _ => Bounded.invCode (z 0)
  code_def := fun _ => Bounded.invCode_definableFun _ (0 : Fin 1)
  code_eq := fun x => funext fun _ => Bounded.invCode_vf (x 0)
  cont := continuousOn_pi.mpr (fun _ => ((continuous_apply 0).continuousOn).inv₀
    (fun x hx => ne_zero_of_vfValue_le (show vfValue (x 0) ≤ (1 : Gamma M).val from (le_of_eq hx))))
  bd := 1
  bdd := fun x hx _ => (unit_inv_value (show vfValue (x 0) = (1 : Gamma M).val from hx)).ge

/-- **The inversion `x ↦ x⁻¹` of `𝒰` is a Jacobian map**, with `jac(y) = -y⁻²`. -/
def unitInv (S : Setting M) : S.JacobianMap 1 where
  toGraphData := S.unitInvData
  B := Bounded.sphereSet (1 : Gamma M)
  ψ := fun y _ => (y 0)⁻¹
  jac := fun y => Matrix.of fun _ _ => -((y 0)⁻¹ * (y 0)⁻¹)
  ψ_def := fun y _ _ => vexpr_def _ (VExpr.inv (VExpr.var 0)) y
  jac_def := fun y _ _ _ =>
    vexpr_def _ (VExpr.neg (VExpr.mul (VExpr.inv (VExpr.var 0)) (VExpr.inv (VExpr.var 0)))) y
  jac_det := fun y hy => by
    have hb0 : y 0 ≠ 0 := ne_zero_of_vfValue_le (show vfValue (y 0) ≤ (1 : Gamma M).val from le_of_eq hy)
    rw [Matrix.det_fin_one]
    exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hb0) (inv_ne_zero hb0))
  lam := 1
  jac_bdd := fun y hy _ _ => by
    have hinv := unit_inv_value (show vfValue (y 0) = (1 : Gamma M).val from hy)
    show (1 : Gamma M).val ≤ vfValue (-((y 0)⁻¹ * (y 0)⁻¹))
    rw [vfValue_neg', vfValue_mul_eq, hinv, Values.gamma_val_one, mul_one]
  rad := 1
  jacobian := by
    intro δ hδ x y
    have hδ' : (1 : Gamma M) ≤ δ := hδ
    constructor
    · rintro ⟨hx, hD⟩
      have ha : vfValue (x 0) = (1 : Gamma M).val := hx
      have ha0 : x 0 ≠ 0 := ne_zero_of_vfValue_le ha.le
      have hainv : vfValue (x 0)⁻¹ = (1 : Gamma M).val := unit_inv_value ha
      have hD0 : δ.val < vfValue (y 0 - (x 0)⁻¹) := hD 0
      have hb : vfValue (y 0) = (1 : Gamma M).val := value_one_of_close hδ' hainv (lt_vfValue_sub_comm hD0)
      have hb0 : y 0 ≠ 0 := ne_zero_of_vfValue_le hb.le
      refine ⟨hb, fun _ => -(y 0 * x 0 * (y 0 - (x 0)⁻¹)), fun _ => ?_, ?_⟩
      · rw [vfValue_neg', vfValue_mul_eq, vfValue_mul_eq, hb, ha, Values.gamma_val_one, one_mul, one_mul]
        exact hD0
      · funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        show x 0 = (y 0)⁻¹ + (Matrix.of (fun _ _ : Fin 1 => -((y 0)⁻¹ * (y 0)⁻¹)) *ᵥ
          fun _ => -(y 0 * x 0 * (y 0 - (x 0)⁻¹))) 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
        field_simp
        ring
    · rintro ⟨hy, u, hu, hxu⟩
      have hb : vfValue (y 0) = (1 : Gamma M).val := hy
      have hb0 : y 0 ≠ 0 := ne_zero_of_vfValue_le hb.le
      have hu0 : δ.val < vfValue (u 0) := hu 0
      have hx0 : x 0 = (y 0)⁻¹ * (y 0)⁻¹ * (y 0 - u 0) := by
        have h := congrFun hxu 0
        rw [h]
        show (y 0)⁻¹ + (Matrix.of (fun _ _ : Fin 1 => -((y 0)⁻¹ * (y 0)⁻¹)) *ᵥ u) 0 = _
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
        field_simp
        ring
      have hyu : vfValue (y 0 - u 0) = (1 : Gamma M).val := by
        have h1 : δ.val < vfValue (y 0 - (y 0 - u 0)) := by
          rw [sub_sub_cancel]
          exact hu0
        exact value_one_of_close hδ' hb h1
      have hyu0 : y 0 - u 0 ≠ 0 := ne_zero_of_vfValue_le hyu.le
      have hinv := unit_inv_value hb
      have ha : vfValue (x 0) = (1 : Gamma M).val := by
        rw [hx0, vfValue_mul_eq, vfValue_mul_eq, hinv, hyu, Values.gamma_val_one, one_mul, one_mul]
      refine ⟨ha, fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have e : y 0 - (x 0)⁻¹ = -(y 0 * u 0 * (y 0 - u 0)⁻¹) := by
        rw [hx0]
        field_simp
        ring
      show δ.val < vfValue (y 0 - (x 0)⁻¹)
      rw [e, vfValue_neg', vfValue_mul_eq, vfValue_mul_eq, hb, unit_inv_value hyu, Values.gamma_val_one, one_mul,
        mul_one]
      exact hu0

variable {S : Setting M} [S.FieldGenerated]

/-- **The measure of `𝒰` is invariant under inversion**: `∫ f(x⁻¹) dx = ∫ f(x) dx` for `f` on `𝒰`. -/
theorem Fun.integral_unitInv (f : S.Fun 1) (hf : Fun.InsideOn S (Bounded.sphereSet (1 : Gamma M)) f) :
    Fun.integral S (Fun.cov S.unitInv f) = Fun.integral S f :=
  Fun.integral_cov S.unitInv f hf

/-- The transformed function has the value `f(y⁻¹)` at `y ∈ 𝒰`. -/
theorem Fun.unitInv_value (f : S.Fun 1) {y : Fin 1 → VF M} (hy : y ∈ Bounded.sphereSet (1 : Gamma M)) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF y)
        (Fun.value S (Fun.cov S.unitInv f) y) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.unitInv.ψ_sub hy) (Fun.value S f (fun _ => (y 0)⁻¹)) := by
  have hinv := unit_inv_value (show vfValue (y 0) = (1 : Gamma M).val from hy)
  have hdet : vfValue (S.unitInv.jac y).det = (1 : Gamma M).val := by
    rw [Matrix.det_fin_one]
    show vfValue (-((y 0)⁻¹ * (y 0)⁻¹)) = (1 : Gamma M).val
    rw [vfValue_neg', vfValue_mul_eq, hinv, Values.gamma_val_one, mul_one]
  rw [Fun.cov_value S.unitInv f hy, (S.extendVF y).jac_eq_one _ _ _ hdet, one_mul]
  rfl

end FourierSection2.Setting
