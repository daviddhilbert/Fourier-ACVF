import FourierSection2.BoundedLinear
import «section 6».ScalarCodeAlgebra
import «section 6».ContractedApertures
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Scalings and shears are morphisms of `μ_Γ VF^⋄`

For `c, d ∈ VF` with names in `S`, `c ≠ 0`, and coordinates `i ≠ j`, the linear map
`x ↦ x[i := c xᵢ + d xⱼ]` of `VFⁿ` is invertible, moves one coordinate, and has determinant `c`
(`unaryLin`, `unaryLin_det`). On an object `A` it gives an affine chart (`unaryChart`), so by
`AffineChart.iso` the object `A` is isomorphic to its image, whose form is the form of `A`
divided by `v(c)` (`unary_iso`). The case `d = 0` is the scaling `xᵢ ↦ c xᵢ`; the case `c = 1` is
the shear `xᵢ ↦ xᵢ + d xⱼ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {n : ℕ} (i j : Fin n) (hij : j ≠ i) (c d : VF M) (hc0 : c ≠ 0)

/-! ### The linear map -/

/-- The new `i`-th coordinate. -/
def unaryCoord (x : Fin n → VF M) : VF M := c * x i + d * x j

include hij hc0 in
/-- The linear equivalence `x ↦ x[i := c xᵢ + d xⱼ]`. -/
def unaryLin : (Fin n → VF M) ≃ₗ[VF M] (Fin n → VF M) where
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
      simp only [Function.update_self, Function.update_of_ne hij, unaryCoord]
      field_simp
      ring
    · simp only [Function.update_of_ne hl]
  right_inv y := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp only [Function.update_self, Function.update_of_ne hij, unaryCoord]
      field_simp
      ring
    · simp only [Function.update_of_ne hl]

theorem unaryLin_apply (x : Fin n → VF M) :
    unaryLin i j hij c d hc0 x = Function.update x i (c * x i + d * x j) := rfl

/-- The determinant is `c`. -/
theorem unaryLin_det :
    (LinearMap.toMatrix' (unaryLin i j hij c d hc0).toLinearMap).det = c := by
  have hM : LinearMap.toMatrix' (unaryLin i j hij c d hc0).toLinearMap =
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
  have h2 : (Matrix.updateRow (1 : Matrix (Fin n) (Fin n) (VF M)) i (Pi.single j 1)).det = 0 := by
    apply Matrix.det_zero_of_row_eq hij.symm
    funext b
    simp only [Matrix.updateRow_self, Matrix.updateRow_ne hij, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h1, h2, Matrix.det_one, mul_one, mul_zero, add_zero]

/-! ### The chart on an object -/

section Chart

variable {S : Set M} (A : VFObject (M := M) S n)
variable (hcS : c.val ∈ S) (hdS : d.val ∈ S)

/-- The real code of the new `i`-th coordinate. -/
def unaryCode {r : ℕ} (z : Fin n ⊕ Fin r → M) : M :=
  iVFAdd (iVFMul c.val (z (.inl i))) (iVFMul d.val (z (.inl j)))

/-- The real codes of `(x, t) ↦ (x[i := c xᵢ + d xⱼ], t)`. -/
def unaryCodes {r : ℕ} (z : Fin n ⊕ Fin r → M) : Fin n ⊕ Fin r → M :=
  Sum.elim (Function.update (z ∘ Sum.inl) i (unaryCode i j c d z)) (z ∘ Sum.inr)

include hcS hdS in
theorem unaryCodes_definable {r : ℕ} : S.DefinableMap LRV (unaryCodes (r := r) i j c d) := by
  rintro (l | l)
  · by_cases hl : l = i
    · have he : (fun z : Fin n ⊕ Fin r → M => unaryCodes i j c d z (.inl l)) =
          fun z => unaryCode i j c d z := by
        funext z
        simp [unaryCodes, hl]
      rw [he]
      exact scalarAddCode_definable
        (scalarMulCode_definable (LRV.definableFun_const _ hcS) (Set.DefinableFun.proj LRV))
        (scalarMulCode_definable (LRV.definableFun_const _ hdS) (Set.DefinableFun.proj LRV))
    · have he : (fun z : Fin n ⊕ Fin r → M => unaryCodes i j c d z (.inl l)) =
          fun z => z (.inl l) := by
        funext z
        simp [unaryCodes, hl]
      rw [he]
      exact Set.DefinableFun.proj LRV
  · exact Set.DefinableFun.proj LRV

theorem unaryCodes_mixedValues {r : ℕ} (p : Mixed M n r) :
    unaryCodes i j c d (mixedValues p) =
      mixedValues ((Function.update p.1 i (c * p.1 i + d * p.1 j), p.2) : Mixed M n r) := by
  funext l
  rcases l with l | l
  · by_cases hl : l = i
    · subst hl
      simp [unaryCodes, unaryCode, mixedValues, vfValues]
    · simp [unaryCodes, mixedValues, vfValues, hl]
  · rfl

/-- The definable map `(x, t) ↦ (x[i := c xᵢ + d xⱼ], t)` on `A`. -/
def unaryMapUniv : Map A.carrier (DefSet.univ (rawMixedSpace (M := M) n A.labels) S) :=
  Map.ofCodes _ (fun p : Mixed M n A.labels => (Function.update p.1 i (c * p.1 i + d * p.1 j), p.2))
    (unaryCodes i j c d) (unaryCodes_definable i j c d hcS hdS)
    (fun z => by
      have h := unaryCodes_mixedValues i j c d ((rawMixedSpace (M := M) n A.labels).decode z)
      rw [mixedValues_decode] at h
      rw [h]
      exact mixedValues_mem_domain _)
    (fun z => by
      apply mixedValues_injective
      rw [mixedValues_decode]
      have h := unaryCodes_mixedValues i j c d ((rawMixedSpace (M := M) n A.labels).decode z)
      rw [mixedValues_decode] at h
      exact h)

/-- The image of `A`. -/
def unaryImage : DefSet (rawMixedSpace (M := M) n A.labels) S := (unaryMapUniv i j c d A hcS hdS).image

/-- The map onto the image. -/
def unaryMap : Map A.carrier (unaryImage i j c d A hcS hdS) := (unaryMapUniv i j c d A hcS hdS).toImage

theorem unaryMap_val (p : A.carrier) :
    (unaryMap i j c d A hcS hdS p).val = (Function.update p.val.1 i (c * p.val.1 i + d * p.val.1 j), p.val.2) :=
  rfl

end Chart

/-! ### Scalings and shears are morphisms -/

section Morphism

variable {S : Set M} (A : VFObject (M := M) S n)
variable (hcS : c.val ∈ S) (hdS : d.val ∈ S)

/-- `v(x + y) ≥ min(v(x), v(y))`. -/
theorem min_le_value_add (x y : VF M) : min (vfValue x) (vfValue y) ≤ vfValue (x + y) := by
  have h := vfValue_min_le_sub x (-y)
  have hneg : vfValue (-y) = vfValue y := by
    have := vfValue_sub_comm (0 : VF M) y
    simpa using this
  rw [sub_neg_eq_add] at h
  change min (vfValue x) (vfValue (-y)) ≤ vfValue (x + y) at h
  rwa [hneg] at h

theorem unaryImage_bounded : VFBounded (unaryImage i j c d A hcS hdS).carrier := by
  obtain ⟨γ, hγ⟩ := A.proper.vfBounded
  obtain ⟨βc, -, hβc⟩ := exists_value_bound γ (fun _ : Fin 1 => c)
  obtain ⟨βd, -, hβd⟩ := exists_value_bound γ (fun _ : Fin 1 => d)
  refine ⟨min γ (min (βc * γ) (βd * γ)), ?_⟩
  rintro _ ⟨p, rfl⟩ l
  have hx : ∀ l, γ.val ≤ vfValue (p.val.1 l) := hγ p.val p.property
  have hmin1 : (min γ (min (βc * γ) (βd * γ))).val ≤ γ.val := min_le_left γ _
  have hmin2 : (min γ (min (βc * γ) (βd * γ))).val ≤ (βc * γ).val :=
    (min_le_right γ _).trans (min_le_left _ _)
  have hmin3 : (min γ (min (βc * γ) (βd * γ))).val ≤ (βd * γ).val :=
    (min_le_right γ _).trans (min_le_right _ _)
  show (min γ (min (βc * γ) (βd * γ))).val ≤
    vfValue (Function.update p.val.1 i (c * p.val.1 i + d * p.val.1 j) l)
  by_cases hl : l = i
  · subst hl
    rw [Function.update_self]
    have h1 : (βc * γ).val ≤ vfValue (c * p.val.1 l) := by
      rw [vfValue_mul_eq]
      exact mul_le_mul' (hβc 0) (hx l)
    have h2 : (βd * γ).val ≤ vfValue (d * p.val.1 j) := by
      rw [vfValue_mul_eq]
      exact mul_le_mul' (hβd 0) (hx j)
    exact (le_min (hmin2.trans h1) (hmin3.trans h2)).trans (min_le_value_add _ _)
  · rw [Function.update_of_ne hl]
    exact hmin1.trans (hx l)

variable (γ : Gamma M) (hγ : GammaNamed S γ) (hγc : vfValue c = γ.val)

include hij hc0 hγ hγc in
/-- **The affine chart** of `x ↦ x[i := c xᵢ + d xⱼ]` on `A`. -/
def unaryChart : AffineChart A (unaryImage i j c d A hcS hdS) where
  map := unaryMap i j c d A hcS hdS
  lin := unaryLin i j hij c d hc0
  shift := 0
  map_val p := by
    rw [unaryMap_val, add_zero, unaryLin_apply]
  surjective := map_toImage_surjective _
  bounded := unaryImage_bounded i j c d A hcS hdS
  coord := i
  unary x l hl := by
    rw [add_zero, unaryLin_apply, Function.update_of_ne hl]
  jac := γ
  jac_named := hγ
  det := by rw [unaryLin_det, hγc]

end Morphism

/-! ### The isomorphisms -/

section Iso

variable {S : Set M} (A : VFObject (M := M) S n)
variable (hcS : c.val ∈ S) (hdS : d.val ∈ S)
variable (γ : Gamma M) (hγ : GammaNamed S γ) (hγc : vfValue c = γ.val)
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

/-- The image of `A` under `x ↦ x[i := c xᵢ + d xⱼ]`, with the form of `A` divided by `v(c)`. -/
def unaryTarget : VFObject (M := M) S n :=
  (unaryChart i j hij c d hc0 A hcS hdS γ hγ hγc).target (G := G) h00 hc hκ hs hv hsmall hΓ

/-- **Scalings and shears are morphisms**: `A` is isomorphic to its image under
`x ↦ x[i := c xᵢ + d xⱼ]`, with the form divided by `v(c)`. -/
theorem unary_iso :
    Isomorphic G A (unaryTarget i j hij c d hc0 A hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ) :=
  (unaryChart i j hij c d hc0 A hcS hdS γ hγ hγc).iso (G := G) h00 hc hκ hs hv hsmall hΓ

include hij hc0 hγ hγc in
/-- The points of the image. -/
theorem mem_unaryTarget (y : Fin n → VF M) (t : Fin A.labels → RVInfinity M) :
    (y, t) ∈ (unaryImage i j c d A hcS hdS).carrier ↔
      (Function.update y i (c⁻¹ * (y i - d * y j)), t) ∈ A.carrier.carrier := by
  have h := (unaryChart i j hij c d hc0 A hcS hdS γ hγ hγc).mem_target y t
  have he : (unaryChart i j hij c d hc0 A hcS hdS γ hγ hγc).inv y =
      Function.update y i (c⁻¹ * (y i - d * y j)) := by
    show (unaryLin i j hij c d hc0).symm (y - 0) = _
    rw [sub_zero]
    rfl
  rwa [he] at h

/-- The form of the image at the image of a point. -/
theorem unaryTarget_form (p : A.carrier) :
    gammaMapValue (unaryTarget i j hij c d hc0 A hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ).form
        (unaryMap i j c d A hcS hdS p) = gammaMapValue A.form p / γ :=
  (unaryChart i j hij c d hc0 A hcS hdS γ hγ hγc).target_form (G := G) h00 hc hκ hs hv hsmall hΓ p

/-- **Invariance of the class** under scalings and shears (with the form divided by `v(c)`). -/
theorem cls_unaryTarget :
    cls hc (unaryTarget i j hij c d hc0 A hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ) =
      (cls hc A : KD hc G S) :=
  (DiamondIntegral.Section7.DiamondRing.ringClass_iso G hc _
    (unary_iso i j hij c d hc0 A hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ)).symm

end Iso

end FourierSection2.Bounded
