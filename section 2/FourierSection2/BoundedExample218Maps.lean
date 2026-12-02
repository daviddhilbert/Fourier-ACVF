import FourierSection2.BoundedFibreAffine

/-!
# The non-affine changes of variables of Example 2.18

In the coordinates `(x, y, z)` of `Ĝ` (a matrix `[[x, y], [z, w]]` of `SL₂` with `x ≠ 0`, `w = (1 + yz)/x`):

* **the chart map of `K''`**, `(x, y, z) ↦ (x, y, (z + y⁻¹)/x)` (`kppAffine`, `kppMap`), whose inverse is
  `(x, y, t) ↦ (x, y, xt - y⁻¹)` and whose Jacobian is `x⁻¹`;
* **the change of chart** `(x, y, z) ↦ (x, y, w) = (x, y, (1 + yz)/x)` (`chartAffine`, `chartMap`),
  from the chart `(x, y, z)` to the chart `(x, y, w)` used for `K₂ = wI`, with Jacobian `y/x`.

Both are fibrewise affine in the last coordinate with non-polynomial coefficients. They are unary maps of
the clopen definable set `U_α = {v(x) ≤ α, v(y) ≤ α}` for every named `α` (`chartDomain`). Every object
over `U_α` is isomorphic to its transport (`UnaryMap.iso`), with the form divided by the valuation of the
Jacobian, and for functions on `U_α` over a setting, `∫ φ^jcb f = ∫ f` (`Setting.Fun.integral_kpp`,
`Setting.Fun.integral_chart`). Every bounded clopen subset of `{x ≠ 0, y ≠ 0}` lies in some `U_α`
(a proper invariant set at radius `α` that avoids `x = 0` has `v(x) ≤ α`).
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

/-! ### Valuations -/

theorem ne_zero_of_vfValue_le {a : VF M} {γ : Gamma M} (h : vfValue a ≤ γ.val) : a ≠ 0 := by
  rintro rfl
  have h0 : vfValue (0 : VF M) = Values.infinity := (vfValue_eq_infinity_iff 0).mpr rfl
  rw [h0] at h
  exact γ.property (le_antisymm (Values.le_infinity _) h)

theorem vfValue_inv_eq {a : VF M} (ha : a ≠ 0) : vfValue a⁻¹ = (vfValue a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (vfValue_inv_mul ha)

/-- The ultrametric step: a point closer to `a` than `v(a)` has the value of `a`. -/
theorem vfValue_eq_of_close {a b : VF M} {α : Gamma M} (ha : vfValue a ≤ α.val)
    (hab : α.val < vfValue (a - b)) : vfValue b = vfValue a := by
  have hlt : vfValue a < vfValue (a - b) := ha.trans_lt hab
  have h1 : vfValue a ≤ vfValue b := by
    have := min_le_value_of_sub a b
    rwa [min_eq_left hlt.le] at this
  refine le_antisymm ?_ h1
  by_contra hne
  have hba : vfValue a < vfValue b := lt_of_not_ge hne
  have h2 := min_le_value_add b (a - b)
  rw [add_sub_cancel] at h2
  exact absurd h2 (not_le.mpr (lt_min hba hlt))

/-- `v(a⁻¹) ≥ α⁻¹` when `v(a) ≤ α`. -/
theorem inv_le_vfValue_inv {a : VF M} {α : Gamma M} (ha : vfValue a ≤ α.val) :
    (α⁻¹).val ≤ vfValue a⁻¹ := by
  have ha0 := ne_zero_of_vfValue_le ha
  let w : Gamma M := finiteValue a ha0
  have hw : w ≤ α := ha
  have h := inv_le_inv_iff.mpr hw
  have e : (w⁻¹).val = vfValue a⁻¹ := by
    rw [vfValue_inv_eq ha0]
    rfl
  exact e ▸ h

/-! ### The domain `U_α` -/

/-- **`U_α = {(x, y, z) : v(x) ≤ α, v(y) ≤ α}`.** -/
def chartDomain (α : Gamma M) : Set (Fin 3 → VF M) :=
  {x | vfValue (x 0) ≤ α.val ∧ vfValue (x 1) ≤ α.val}

theorem chartDomain_invariant (α : Gamma M) : AlphaInvariant (fun _ : Fin 3 => α) (chartDomain α) := by
  have key : ∀ x y : Fin 3 → VF M, Congruent (fun _ => α) x y → x ∈ chartDomain α → y ∈ chartDomain α :=
    fun x y hxy hx => ⟨(vfValue_eq_of_close hx.1 (hxy 0)).symm ▸ hx.1,
      (vfValue_eq_of_close hx.2 (hxy 1)).symm ▸ hx.2⟩
  exact fun x y hxy => ⟨key x y hxy, key y x hxy.symm⟩

theorem chartDomain_clopen (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) (α : Gamma M) :
    IsClopen (chartDomain α) := (chartDomain_invariant α).isClopen hv

theorem chartDomain_sat (α : Gamma M) (x : Fin 3 → VF M) (c : VF M) :
    Function.update x 2 c ∈ chartDomain α ↔ x ∈ chartDomain α := by
  simp only [chartDomain, Set.mem_ofPred_eq, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)]

theorem chartDomain_definable {S : Set M} {α : Gamma M} (hα : GammaNamed S α) :
    S.Definable LRV (vfValues '' chartDomain α) := by
  have hD := openDiscSet_definable hα
  have h0 := hD.compl.preimage_comp (fun _ : Fin 1 => (0 : Fin 3))
  have h1 := hD.compl.preimage_comp (fun _ : Fin 1 => (1 : Fin 3))
  have hU := SpecialTransformations.Section8.vfRawUniverse_definable S 3
  convert (hU.inter h0).inter h1 using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨fun i => (x i).property, ?_⟩, ?_⟩
    · rintro ⟨a, ha, hae⟩
      have : a 0 = x 0 := Subtype.ext (congrFun hae 0)
      exact absurd hx.1 (not_le.mpr (this ▸ ha))
    · rintro ⟨a, ha, hae⟩
      have : a 0 = x 1 := Subtype.ext (congrFun hae 0)
      exact absurd hx.2 (not_le.mpr (this ▸ ha))
  · rintro ⟨⟨hVF, h0'⟩, h1'⟩
    let x : Fin 3 → VF M := fun i => ⟨z i, hVF i⟩
    refine ⟨x, ⟨?_, ?_⟩, rfl⟩
    · by_contra hlt
      exact h0' ⟨fun _ => x 0, lt_of_not_ge hlt, rfl⟩
    · by_contra hlt
      exact h1' ⟨fun _ => x 1, lt_of_not_ge hlt, rfl⟩

theorem chartDomain_ne0 {α : Gamma M} {x : Fin 3 → VF M} (hx : x ∈ chartDomain α) : x 0 ≠ 0 :=
  ne_zero_of_vfValue_le hx.1

theorem chartDomain_ne1 {α : Gamma M} {x : Fin 3 → VF M} (hx : x ∈ chartDomain α) : x 1 ≠ 0 :=
  ne_zero_of_vfValue_le hx.2

theorem chartDomain_loc0 {α : Gamma M} {x y : Fin 3 → VF M} (hx : x ∈ chartDomain α)
    (hxy : Congruent (fun _ => α) x y) : vfValue (y 0) = vfValue (x 0) :=
  vfValue_eq_of_close hx.1 (hxy 0)

theorem chartDomain_loc1 {α : Gamma M} {x y : Fin 3 → VF M} (hx : x ∈ chartDomain α)
    (hxy : Congruent (fun _ => α) x y) : vfValue (y 1) = vfValue (x 1) :=
  vfValue_eq_of_close hx.2 (hxy 1)

omit [M ⊨ Axioms.ACVF] in
theorem upd2_0 (x : Fin 3 → VF M) (c : VF M) : Function.update x 2 c 0 = x 0 :=
  Function.update_of_ne (by decide) _ _

omit [M ⊨ Axioms.ACVF] in
theorem upd2_1 (x : Fin 3 → VF M) (c : VF M) : Function.update x 2 c 1 = x 1 :=
  Function.update_of_ne (by decide) _ _

/-! ### The chart map of `K''` -/

variable {S : Set M} {α : Gamma M} (hα : GammaNamed S α)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- **The chart map of `K''`**, `(x, y, z) ↦ (x, y, (z + y⁻¹)/x) = (x, y, x⁻¹ z + y⁻¹x⁻¹)`, on `U_α`. -/
def kppAffine : FibreAffine (M := M) (G := G) S 3 where
  U := chartDomain α
  U_clopen := chartDomain_clopen hv α
  U_def := chartDomain_definable hα
  coord := 2
  sat := chartDomain_sat α
  a x := (x 0)⁻¹
  b x := (x 1)⁻¹ * (x 0)⁻¹
  a_indep x c := by simp only [upd2_0]
  b_indep x c := by simp only [upd2_0, upd2_1]
  acode z := invCode (z 0)
  bcode z := iVFMul (invCode (z 1)) (invCode (z 0))
  acode_def := invCode_definableFun S 0
  bcode_def := scalarMulCode_definable (invCode_definableFun S 1) (invCode_definableFun S 0)
  acode_eq x := invCode_vf (x 0)
  bcode_eq x := by
    show iVFMul (invCode (x 1).val) (invCode (x 0).val) = ((x 1)⁻¹ * (x 0)⁻¹).val
    rw [invCode_vf, invCode_vf]
    rfl
  a_ne x hx := inv_ne_zero (chartDomain_ne0 hx)
  a_cont := (continuous_apply 0).continuousOn.inv₀ (fun x hx => chartDomain_ne0 hx)
  b_cont := ((continuous_apply 1).continuousOn.inv₀ (fun x hx => chartDomain_ne1 hx)).mul
    ((continuous_apply 0).continuousOn.inv₀ (fun x hx => chartDomain_ne0 hx))
  bdd γ := by
    refine ⟨min (α⁻¹) (α⁻¹ * α⁻¹), fun x hx _ => ⟨?_, ?_⟩⟩
    · exact (show (min (α⁻¹) (α⁻¹ * α⁻¹)).val ≤ (α⁻¹).val from min_le_left _ _).trans
        (inv_le_vfValue_inv hx.1)
    · refine (show (min (α⁻¹) (α⁻¹ * α⁻¹)).val ≤ (α⁻¹ * α⁻¹).val from min_le_right _ _).trans ?_
      rw [vfValue_mul_eq]
      exact mul_le_mul' (inv_le_vfValue_inv hx.2) (inv_le_vfValue_inv hx.1)
  a_loc x hx := ⟨α, fun y hy hxy => by
    show vfValue (y 0)⁻¹ = vfValue (x 0)⁻¹
    rw [vfValue_inv_eq (chartDomain_ne0 hy), vfValue_inv_eq (chartDomain_ne0 hx), chartDomain_loc0 hx hxy]⟩

/-- The chart map of `K''` as a unary map of `U_α`. -/
def kppMap : UnaryMap (M := M) (G := G) S 3 := (kppAffine (G := G) hα hv).toUnaryMap

theorem kppMap_F (x : Fin 3 → VF M) :
    (kppMap (G := G) hα hv).F x = Function.update x 2 ((x 2 + (x 1)⁻¹) / x 0) := by
  rw [kppMap, FibreAffine.toUnaryMap_F]
  congr 1
  show (x 0)⁻¹ * x 2 + (x 1)⁻¹ * (x 0)⁻¹ = (x 2 + (x 1)⁻¹) / x 0
  ring

theorem kppMap_Finv (y : Fin 3 → VF M) (hy : y ∈ chartDomain α) :
    (kppMap (G := G) hα hv).Finv y = Function.update y 2 (y 0 * y 2 - (y 1)⁻¹) := by
  rw [kppMap, FibreAffine.toUnaryMap_Finv]
  congr 1
  have h0 := chartDomain_ne0 hy
  show (y 2 - (y 1)⁻¹ * (y 0)⁻¹) * ((y 0)⁻¹)⁻¹ = y 0 * y 2 - (y 1)⁻¹
  field_simp

/-- The Jacobian of the chart map of `K''` is `x⁻¹`. -/
theorem kppMap_d (x : Fin 3 → VF M) : (kppMap (G := G) hα hv).d x = (x 0)⁻¹ := rfl

/-! ### The change of chart `(x, y, z) ↦ (x, y, w)` -/

/-- **The change of chart** `(x, y, z) ↦ (x, y, (1 + yz)/x) = (x, y, (y/x) z + x⁻¹)`, on `U_α`. -/
def chartAffine : FibreAffine (M := M) (G := G) S 3 where
  U := chartDomain α
  U_clopen := chartDomain_clopen hv α
  U_def := chartDomain_definable hα
  coord := 2
  sat := chartDomain_sat α
  a x := x 1 * (x 0)⁻¹
  b x := (x 0)⁻¹
  a_indep x c := by simp only [upd2_0, upd2_1]
  b_indep x c := by simp only [upd2_0]
  acode z := iVFMul (z 1) (invCode (z 0))
  bcode z := invCode (z 0)
  acode_def := scalarMulCode_definable (Set.DefinableFun.proj LRV) (invCode_definableFun S 0)
  bcode_def := invCode_definableFun S 0
  acode_eq x := by
    show iVFMul (x 1).val (invCode (x 0).val) = (x 1 * (x 0)⁻¹).val
    rw [invCode_vf]
    rfl
  bcode_eq x := invCode_vf (x 0)
  a_ne x hx := mul_ne_zero (chartDomain_ne1 hx) (inv_ne_zero (chartDomain_ne0 hx))
  a_cont := (continuous_apply 1).continuousOn.mul
    ((continuous_apply 0).continuousOn.inv₀ (fun x hx => chartDomain_ne0 hx))
  b_cont := (continuous_apply 0).continuousOn.inv₀ (fun x hx => chartDomain_ne0 hx)
  bdd γ := by
    refine ⟨min (γ * α⁻¹) (α⁻¹), fun x hx hxγ => ⟨?_, ?_⟩⟩
    · refine (show (min (γ * α⁻¹) (α⁻¹)).val ≤ (γ * α⁻¹).val from min_le_left _ _).trans ?_
      rw [vfValue_mul_eq]
      exact mul_le_mul' (hxγ 1) (inv_le_vfValue_inv hx.1)
    · exact (show (min (γ * α⁻¹) (α⁻¹)).val ≤ (α⁻¹).val from min_le_right _ _).trans
        (inv_le_vfValue_inv hx.1)
  a_loc x hx := ⟨α, fun y hy hxy => by
    show vfValue (y 1 * (y 0)⁻¹) = vfValue (x 1 * (x 0)⁻¹)
    rw [vfValue_mul_eq, vfValue_mul_eq, vfValue_inv_eq (chartDomain_ne0 hy), vfValue_inv_eq (chartDomain_ne0 hx),
      chartDomain_loc0 hx hxy, chartDomain_loc1 hx hxy]⟩

/-- The change of chart as a unary map of `U_α`. -/
def chartMap : UnaryMap (M := M) (G := G) S 3 := (chartAffine (G := G) hα hv).toUnaryMap

theorem chartMap_F (x : Fin 3 → VF M) :
    (chartMap (G := G) hα hv).F x = Function.update x 2 ((1 + x 1 * x 2) / x 0) := by
  rw [chartMap, FibreAffine.toUnaryMap_F]
  congr 1
  show x 1 * (x 0)⁻¹ * x 2 + (x 0)⁻¹ = (1 + x 1 * x 2) / x 0
  ring

theorem chartMap_Finv (y : Fin 3 → VF M) (hy : y ∈ chartDomain α) :
    (chartMap (G := G) hα hv).Finv y = Function.update y 2 ((y 0 * y 2 - 1) / y 1) := by
  rw [chartMap, FibreAffine.toUnaryMap_Finv]
  congr 1
  have h0 := chartDomain_ne0 hy
  have h1 := chartDomain_ne1 hy
  show (y 2 - (y 0)⁻¹) * (y 1 * (y 0)⁻¹)⁻¹ = (y 0 * y 2 - 1) / y 1
  field_simp

/-- The Jacobian of the change of chart is `y/x`. -/
theorem chartMap_d (x : Fin 3 → VF M) : (chartMap (G := G) hα hv).d x = x 1 * (x 0)⁻¹ := rfl

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M} [S.FieldGenerated]

/-- **Change of variables along the chart map of `K''`**: for `α ∈ Γ(S)` and every function `f` on
`U_α = {v(x) ≤ α, v(y) ≤ α}`, `∫ φ^jcb f = ∫ f`, where `φ(x, y, z) = (x, y, (z + y⁻¹)/x)` and
`(φ^jcb f)(y) = 𝐣_{v(x)} f(φ⁻¹ y)` (`Fun.value_pushT`, Jacobian `x⁻¹`). -/
theorem Fun.integral_kpp (α : S.Gam) (f : S.Fun 3) (hf : Fun.InsideOn S (Bounded.chartDomain (α : Gamma M)) f) :
    Fun.integral S (Fun.pushT S (Bounded.kppMap (G := ModelValueGroup M) (S.named α) modelValued_compatible) f) =
      Fun.integral S f :=
  Fun.integral_pushT _ f hf

/-- **Change of variables along the change of chart** `(x, y, z) ↦ (x, y, (1 + yz)/x)`, Jacobian `y/x`. -/
theorem Fun.integral_chart (α : S.Gam) (f : S.Fun 3) (hf : Fun.InsideOn S (Bounded.chartDomain (α : Gamma M)) f) :
    Fun.integral S (Fun.pushT S (Bounded.chartMap (G := ModelValueGroup M) (S.named α) modelValued_compatible) f) =
      Fun.integral S f :=
  Fun.integral_pushT _ f hf

end FourierSection2.Setting
