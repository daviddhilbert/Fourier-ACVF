import FourierSection2.BoundedScalar

/-!
# Scalings in any number of variables

The transport by `x ↦ x[i := c xᵢ + d xⱼ]` (`unaryTransport`) is stated for `j ≠ i`; for `d = 0` it is
the scaling `xᵢ ↦ c xᵢ`, which is needed also when `n = 1`. This module repeats the construction with
the hypothesis `j ≠ i ∨ d = 0` in place of `j ≠ i`:

* `unaryLinG`, `unaryLinG_det`, `unaryChartG`, `unaryTargetG`, `unary_isoG`, `mem_unaryTargetG`,
  `cls_unaryTargetG`, `unaryTransportG`, `integral_unaryTransportG`;
* over the base of a setting, `Setting.Fun.unaryG` with `Setting.Fun.unaryG_value` and
  `Setting.Fun.integral_unaryG : ∫ f(φ⁻¹ y) dy = 𝐣_{v(c)} ∫ f`, and the scaling
  `Setting.Fun.scale i c f = (y ↦ f(y[i := c⁻¹ yᵢ]))`.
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
open DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### The linear map -/

section LinG

variable {n : ℕ} (i j : Fin n) (c d : VF M) (hij : j ≠ i ∨ d = 0) (hc0 : c ≠ 0)

include hij hc0 in
/-- The linear equivalence `x ↦ x[i := c xᵢ + d xⱼ]`, for `j ≠ i` or `d = 0`. -/
def unaryLinG : (Fin n → VF M) ≃ₗ[VF M] (Fin n → VF M) where
  toFun x := Function.update x i (unaryCoord i j c d x)
  invFun y := Function.update y i (c⁻¹ * (y i - d * y j))
  map_add' x y := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp only [Function.update_self, Pi.add_apply, unaryCoord]
      ring
    · simp only [Function.update_of_ne hl, Pi.add_apply]
  map_smul' a x := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp only [Function.update_self, Pi.smul_apply, unaryCoord, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Function.update_of_ne hl, Pi.smul_apply, RingHom.id_apply]
  left_inv x := by
    funext l
    by_cases hl : l = i
    · subst hl
      rcases hij with hij | rfl
      · simp only [Function.update_self, Function.update_of_ne hij, unaryCoord]
        field_simp
        ring
      · simp only [Function.update_self, unaryCoord, zero_mul, add_zero, sub_zero]
        exact inv_mul_cancel_left₀ hc0 _
    · simp only [Function.update_of_ne hl]
  right_inv y := by
    funext l
    by_cases hl : l = i
    · subst hl
      rcases hij with hij | rfl
      · simp only [Function.update_self, Function.update_of_ne hij, unaryCoord]
        field_simp
        ring
      · simp only [Function.update_self, unaryCoord, zero_mul, add_zero, sub_zero]
        exact mul_inv_cancel_left₀ hc0 _
    · simp only [Function.update_of_ne hl]

theorem unaryLinG_apply (x : Fin n → VF M) :
    unaryLinG i j c d hij hc0 x = Function.update x i (c * x i + d * x j) := rfl

/-- The determinant is `c`. -/
theorem unaryLinG_det :
    (LinearMap.toMatrix' (unaryLinG i j c d hij hc0).toLinearMap).det = c := by
  have hM : LinearMap.toMatrix' (unaryLinG i j c d hij hc0).toLinearMap =
      Matrix.updateRow (1 : Matrix (Fin n) (Fin n) (VF M)) i
        (c • (Pi.single i 1 : Fin n → VF M) + d • (Pi.single j 1 : Fin n → VF M)) := by
    ext a b
    rw [LinearMap.toMatrix'_apply]
    show Function.update (Pi.single b (1 : VF M) : Fin n → VF M) i
      (c * (Pi.single b (1 : VF M) : Fin n → VF M) i + d * (Pi.single b (1 : VF M) : Fin n → VF M) j) a = _
    by_cases ha : a = i
    · subst ha
      simp only [Function.update_self, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      congr 2
      · simp only [eq_comm]
      · simp only [eq_comm]
    · simp only [Function.update_of_ne ha, Matrix.updateRow_ne ha, Matrix.one_apply, Pi.single_apply]
  rw [hM, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
  have h1 : Matrix.updateRow (1 : Matrix (Fin n) (Fin n) (VF M)) i (Pi.single i 1) = 1 := by
    ext a b
    by_cases ha : a = i
    · subst ha
      simp only [Matrix.updateRow_self, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp only [Matrix.updateRow_ne ha]
  rw [h1, Matrix.det_one, mul_one]
  rcases hij with hij | rfl
  · have h2 : (Matrix.updateRow (1 : Matrix (Fin n) (Fin n) (VF M)) i (Pi.single j 1)).det = 0 := by
      apply Matrix.det_zero_of_row_eq hij.symm
      funext b
      simp only [Matrix.updateRow_self, Matrix.updateRow_ne hij, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h2, mul_zero, add_zero]
  · rw [zero_mul, add_zero]

end LinG

/-! ### The chart and the isomorphism -/

section ChartG

variable {n : ℕ} (i j : Fin n) (c d : VF M) (hij : j ≠ i ∨ d = 0) (hc0 : c ≠ 0)
variable {S : Set M} (A : VFObject (M := M) S n)
variable (hcS : c.val ∈ S) (hdS : d.val ∈ S)
variable (γ : Gamma M) (hγ : GammaNamed S γ) (hγc : vfValue c = γ.val)

include hij hc0 hγ hγc in
/-- **The affine chart** of `x ↦ x[i := c xᵢ + d xⱼ]` on `A`, for `j ≠ i` or `d = 0`. -/
def unaryChartG : AffineChart A (unaryImage i j c d A hcS hdS) where
  map := unaryMap i j c d A hcS hdS
  lin := unaryLinG i j c d hij hc0
  shift := 0
  map_val p := by
    rw [unaryMap_val, add_zero, unaryLinG_apply]
  surjective := map_toImage_surjective _
  bounded := unaryImage_bounded i j c d A hcS hdS
  coord := i
  unary x l hl := by
    rw [add_zero, unaryLinG_apply, Function.update_of_ne hl]
  jac := γ
  jac_named := hγ
  det := by rw [unaryLinG_det, hγc]

theorem unaryChartG_inv (y : Fin n → VF M) :
    (unaryChartG i j c d hij hc0 A hcS hdS γ hγ hγc).inv y =
      Function.update y i (c⁻¹ * (y i - d * y j)) := by
  show (unaryLinG i j c d hij hc0).symm (y - 0) = _
  rw [sub_zero]
  rfl

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

/-- The image of `A`, with the form of `A` divided by `v(c)`. -/
def unaryTargetG : VFObject (M := M) S n :=
  (unaryChartG i j c d hij hc0 A hcS hdS γ hγ hγc).target (G := G) h00 hc hκ hs hv hsmall hΓ

theorem unary_isoG :
    Isomorphic G A (unaryTargetG i j c d hij hc0 A hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ) :=
  (unaryChartG i j c d hij hc0 A hcS hdS γ hγ hγc).iso (G := G) h00 hc hκ hs hv hsmall hΓ

include hij hc0 hγ hγc in
theorem mem_unaryTargetG (y : Fin n → VF M) (t : Fin A.labels → RVInfinity M) :
    (y, t) ∈ (unaryImage i j c d A hcS hdS).carrier ↔
      (Function.update y i (c⁻¹ * (y i - d * y j)), t) ∈ A.carrier.carrier := by
  have h := (unaryChartG i j c d hij hc0 A hcS hdS γ hγ hγc).mem_target y t
  rwa [unaryChartG_inv] at h

theorem unaryTargetG_form' (y : Fin n → VF M) (t : Fin A.labels → RVInfinity M)
    (h : (y, t) ∈ (unaryImage i j c d A hcS hdS).carrier) :
    gammaMapValue (unaryTargetG i j c d hij hc0 A hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ).form ⟨(y, t), h⟩ =
      gammaMapValue A.form ⟨(Function.update y i (c⁻¹ * (y i - d * y j)), t),
        (mem_unaryTargetG i j c d hij hc0 A hcS hdS γ hγ hγc y t).mp h⟩ / γ := by
  have h1 := (unaryChartG i j c d hij hc0 A hcS hdS γ hγ hγc).target_form' (G := G) h00 hc hκ hs hv hsmall hΓ y t h
  refine h1.trans ?_
  congr 2
  exact Subtype.ext (Prod.ext (unaryChartG_inv i j c d hij hc0 A hcS hdS γ hγ hγc y) rfl)

theorem cls_unaryTargetG :
    cls hc (unaryTargetG i j c d hij hc0 A hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ) =
      (cls hc A : KD hc G S) :=
  (DiamondIntegral.Section7.DiamondRing.ringClass_iso G hc _
    (unary_isoG i j c d hij hc0 A hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ)).symm

end ChartG

/-! ### The transport -/

section TransportG

variable {S : Set M} {n : ℕ} (i j : Fin n) (c d : VF M) (hij : j ≠ i ∨ d = 0) (hc0 : c ≠ 0)

include hij in
theorem castAdd_neG (k : ℕ) : Fin.castAdd k j ≠ Fin.castAdd k i ∨ d = 0 :=
  hij.imp (fun h e => h (Fin.castAdd_injective n k e)) id

variable (hcS : c.val ∈ S) (hdS : d.val ∈ S) (hciS : (c⁻¹).val ∈ S)
variable (γ : Gamma M) (hγ : GammaNamed S γ) (hγc : vfValue c = γ.val)
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

/-- **The transport by the linear map `x ↦ x[i := c xᵢ + d xⱼ]`**, for `j ≠ i` or `d = 0`. -/
def unaryTransportG : Transport (M := M) S n where
  push k X := scaleObj hc hγ
    (unaryTargetG (Fin.castAdd k i) (Fin.castAdd k j) c d (castAdd_neG i j d hij k) hc0 X hcS hdS γ hγ hγc G
      h00 hc hκ hs hv hsmall hΓ)
  pt := unaryPt i j c d
  definable y b hb := by
    apply IntegrationInACVF.Section7.definable_singleton_mem_termClosure
    rcases hb with hbS | ⟨l, rfl⟩
    · exact Substructure.subset_closure (Or.inl hbS)
    · have hy : ∀ a : Fin n, (y a).val ∈ Substructure.closure LRV (adjoinPt S y) :=
        fun a => Substructure.subset_closure (Or.inr ⟨a, rfl⟩)
      have hS : ∀ {x : VF M}, x.val ∈ S → x.val ∈ Substructure.closure LRV (adjoinPt S y) :=
        fun hx => Substructure.subset_closure (Or.inl hx)
      by_cases hl : l = i
      · subst hl
        show ((unaryPt l j c d y) l).val ∈ _
        rw [unaryPt, Function.update_self]
        exact vf_mul_mem_closure (hS hciS) (vf_sub_mem_closure (hy l) (vf_mul_mem_closure (hS hdS) (hy j)))
      · show ((unaryPt i j c d y) l).val ∈ _
        rw [unaryPt, Function.update_of_ne hl]
        exact hy l
  fibre k X y := by
    have key : ∀ (q q' : Mixed M (n + k) X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
        q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
      rintro q q' hq hq' rfl
      rfl
    refine obj_ext rfl ?_ ?_
    · rintro ⟨z, t⟩
      show (Fin.append y z, t) ∈ (unaryImage (Fin.castAdd k i) (Fin.castAdd k j) c d X hcS hdS).carrier ↔
        (Fin.append (unaryPt i j c d y) z, t) ∈ X.carrier.carrier
      rw [mem_unaryTargetG (Fin.castAdd k i) (Fin.castAdd k j) c d (castAdd_neG i j d hij k) hc0 X hcS hdS γ hγ hγc,
        update_append]
    · rintro ⟨z, t⟩ hA hB
      have hA' : (Fin.append y z, t) ∈
          (unaryImage (Fin.castAdd k i) (Fin.castAdd k j) c d X hcS hdS).carrier := hA
      have hB' : (Fin.append (unaryPt i j c d y) z, t) ∈ X.carrier.carrier := hB
      show gammaMapValue (unaryTargetG (Fin.castAdd k i) (Fin.castAdd k j) c d (castAdd_neG i j d hij k) hc0 X
          hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ).form ⟨(Fin.append y z, t), hA'⟩ * γ =
        gammaMapValue X.form ⟨(Fin.append (unaryPt i j c d y) z, t), hB'⟩
      rw [unaryTargetG_form', div_mul_cancel]
      exact key _ _ _ _ (Prod.ext (update_append i j c d y z) rfl)

/-- **The integral of a transported term**: multiplied by `𝐣_{v(c)}`. -/
theorem integral_unaryTransportG (k : ℕ) (X : VFObject (M := M) S (n + k)) :
    Bounded.integral hc G (n := n) (k := k)
        ((unaryTransportG i j c d hij hc0 hcS hdS hciS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ).push k X) =
      toKRC hc G S (jD hc hγ G) * Bounded.integral hc G (n := n) (k := k) X := by
  show toKRC hc G S (cls hc (scaleObj hc hγ
      (unaryTargetG (Fin.castAdd k i) (Fin.castAdd k j) c d (castAdd_neG i j d hij k) hc0 X hcS hdS γ hγ hγc G
        h00 hc hκ hs hv hsmall hΓ))) = toKRC hc G S (jD hc hγ G) * toKRC hc G S (cls hc X)
  rw [cls_scaleObj, map_mul, cls_unaryTargetG, mul_comm]

end TransportG

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : Setting M) {n : ℕ}
variable (i j : Fin n) (c d : VF M) (hij : j ≠ i ∨ d = 0) (hc0 : c ≠ 0)
variable (hcS : c.val ∈ (S.C.base : Set M)) (hdS : d.val ∈ (S.C.base : Set M))

/-- The transport by `x ↦ x[i := c xᵢ + d xⱼ]`, for `j ≠ i` or `d = 0`, over the base of a setting. -/
def unaryTransportG : Bounded.Transport (M := M) (S.C.base : Set M) n :=
  Bounded.unaryTransportG i j c d hij hc0 hcS hdS (S.inv_mem_base hcS) (finiteValue c hc0)
    (S.value_named c hc0 hcS) rfl (ModelValueGroup M) S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible S.C.small S.nontrivialGamma

/-- **The function `y ↦ f(φ⁻¹ y)`** for `φ : x ↦ x[i := c xᵢ + d xⱼ]`, `j ≠ i` or `d = 0`. -/
def Fun.unaryG (f : S.Fun n) : S.Fun n :=
  Bounded.Fn.push S.hc (ModelValueGroup M) (S.unaryTransportG i j c d hij hc0 hcS hdS) f

/-- **The scaling** `y ↦ f(y[i := c⁻¹ yᵢ])`, the function `f ∘ φ⁻¹` for `φ : x ↦ x[i := c xᵢ]`. -/
def Fun.scale (i : Fin n) (c : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M)) (f : S.Fun n) : S.Fun n :=
  Fun.unaryG S i i c 0 (Or.inr rfl) hc0 hcS S.zero_mem_base f

variable {S}

theorem Fun.unaryG_value (f : S.Fun n) (y : Fin n → VF M) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        (Bounded.subset_pairBase_left (S.C.base : Set M) y (Bounded.unaryPt i j c d y))
        (Fun.value S (Fun.unaryG S i j c d hij hc0 hcS hdS f) y) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        (Bounded.subset_pairBase_right (S.C.base : Set M) y (Bounded.unaryPt i j c d y))
        (Fun.value S f (Bounded.unaryPt i j c d y)) :=
  Bounded.Fn.push_value S.hc (ModelValueGroup M) (S.unaryTransportG i j c d hij hc0 hcS hdS) f y

/-- **Change of variables for `x ↦ x[i := c xᵢ + d xⱼ]`**: `∫ f(φ⁻¹ y) dy = 𝐣_{v(c)} ∫ f`. -/
theorem Fun.integral_unaryG (f : S.Fun n) :
    Fun.integral S (Fun.unaryG S i j c d hij hc0 hcS hdS f) = S.jac c hc0 hcS * Fun.integral S f := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact Bounded.Rep.integral_push S.hc (ModelValueGroup M) (S.unaryTransportG i j c d hij hc0 hcS hdS)
    (S.jac c hc0 hcS)
    (fun k X => Bounded.integral_unaryTransportG i j c d hij hc0 hcS hdS (S.inv_mem_base hcS)
      (finiteValue c hc0) (S.value_named c hc0 hcS) rfl (ModelValueGroup M) S.C.model00 S.hc S.C.uncountable
      S.C.saturated modelValued_compatible S.C.small S.nontrivialGamma k X) R

/-- **Change of variables for a scaling**: `∫ f(y[i := c⁻¹ yᵢ]) dy = 𝐣_{v(c)} ∫ f`, in any number
of variables. -/
theorem Fun.integral_scale (i : Fin n) (c : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M)) (f : S.Fun n) :
    Fun.integral S (Fun.scale S i c hc0 hcS f) = S.jac c hc0 hcS * Fun.integral S f :=
  Fun.integral_unaryG i i c 0 (Or.inr rfl) hc0 hcS S.zero_mem_base f

end FourierSection2.Setting
