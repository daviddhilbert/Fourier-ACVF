import FourierSection2.BoundedTransport
import FourierSection2.BoundedPermutations

/-!
# Change of variables for functions: scalings and shears

* `scaleObj hγ A`: the object `A` with its form multiplied by a named `γ ∈ Γ`. Its class is
  `[A] 𝐣_γ`, where `𝐣_γ` (`jD`) is the class of the point with the form `γ` (`cls_scaleObj`).
* `unaryTransport`: the transport of terms by the linear map `x ↦ x[i := c xᵢ + d xⱼ]` of `VFⁿ`
  (a scaling for `d = 0`, a shear for `c = 1`), for `c, d, c⁻¹` in `S`, `c ≠ 0`. The transported
  term is the image with the form of the term (the form of the image, which is divided by `v(c)`,
  multiplied by `v(c)`). Its integral is the integral of the term times `𝐣_{v(c)}`
  (`integral_unaryTransport`).
* Over the base of a setting: `Setting.Fun.unary i j c d f`, the function
  `y ↦ f(y[i := c⁻¹ (yᵢ - d yⱼ)])`, with `Setting.Fun.unary_value` and
  **`Setting.Fun.integral_unary : ∫ f(φ⁻¹ y) dy = 𝐣_{v(c)} ∫ f`**, the change of variables for the
  linear map `φ` with determinant `c`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Multiplying the form by a constant -/

section Scale

variable {S : Set M} {n : ℕ} (hc : CanonicalStructure.IsCanonical (M := M))
variable {γ : Gamma M} (hγ : GammaNamed S γ)

/-- **The object `A` with the form multiplied by `γ`.** -/
def scaleObj (A : VFObject (M := M) S n) : VFObject (M := M) S n where
  labels := A.labels
  carrier := A.carrier
  form := gammaMapMul hc A.form (constantPresentedMap A.carrier γ (gamma_named_singleton γ hγ))
  proper := A.proper
  formCovariant t := by
    obtain ⟨α, hα, hcov⟩ := A.formCovariant t
    exact ⟨α, hα, fun x y hx hy hxy => congrArg (· * γ) (hcov x y hx hy hxy)⟩
  finiteRV := A.finiteRV

theorem scaleObj_form (A : VFObject (M := M) S n) (p : Mixed M n A.labels) (hp : p ∈ A.carrier.carrier) :
    gammaMapValue (scaleObj hc hγ A).form ⟨p, hp⟩ = gammaMapValue A.form ⟨p, hp⟩ * γ := rfl

/-- The point with the form `γ`. -/
def ptObj : VFObject (M := M) S 0 := scaleObj hc hγ (pointObject hc S)

/-- The product with the point of form `γ` multiplies the form by `γ`. -/
theorem product_ptObj (A : VFObject (M := M) S n) :
    VFObject.product hc A (ptObj hc hγ) = scaleObj hc hγ A := by
  refine obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
  · show p ∈ (mixedProductDomain A.carrier (pointObject hc S).carrier).carrier ↔ p ∈ A.carrier.carrier
    rw [mem_mixedProductDomain]
    exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩
  · refine (productForm_value hc A (ptObj hc hγ) p.1 p.2 hA).trans ?_
    exact congrArg (fun g : Gamma M => gammaMapValue A.form ⟨p, hB⟩ * g) (one_mul γ)

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- `𝐣_γ`: the class of the point with the form `γ`. -/
def jD : KD hc G S := cls hc (ptObj hc hγ)

/-- **The class of the object with the form multiplied by `γ`.** -/
theorem cls_scaleObj (A : VFObject (M := M) S n) :
    (cls hc (scaleObj hc hγ A) : KD hc G S) = cls hc A * jD hc hγ G := by
  rw [← product_ptObj]
  exact ringClass_product G hc _ _ _

end Scale

/-! ### The transport by a scaling or a shear -/

section Unary

variable {S : Set M} {n : ℕ} (i j : Fin n) (hij : j ≠ i) (c d : VF M) (hc0 : c ≠ 0)

/-- The inverse of `x ↦ x[i := c xᵢ + d xⱼ]`. -/
def unaryPt (y : Fin n → VF M) : Fin n → VF M := Function.update y i (c⁻¹ * (y i - d * y j))

include hij in
omit [M ⊨ Axioms.ACVF] in
theorem castAdd_ne (k : ℕ) : Fin.castAdd k j ≠ Fin.castAdd k i :=
  fun h => hij (Fin.castAdd_injective n k h)

theorem update_append {k : ℕ} (y : Fin n → VF M) (z : Fin k → VF M) :
    Function.update (Fin.append y z) (Fin.castAdd k i)
        (c⁻¹ * (Fin.append y z (Fin.castAdd k i) - d * Fin.append y z (Fin.castAdd k j))) =
      Fin.append (unaryPt i j c d y) z := by
  funext l
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · by_cases ha : a = i
    · subst ha
      rw [Function.update_self, Fin.append_left, Fin.append_left, Fin.append_left, unaryPt,
        Function.update_self]
    · rw [Function.update_of_ne (fun h => ha (Fin.castAdd_injective n k h)), Fin.append_left,
        Fin.append_left, unaryPt, Function.update_of_ne ha]
  · have hne : Fin.natAdd n b ≠ Fin.castAdd k i := by
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
      omega
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

theorem vf_mul_mem_closure {Y : Set M} {x v : VF M} (hx : x.val ∈ Substructure.closure LRV Y)
    (hv' : v.val ∈ Substructure.closure LRV Y) : (x * v).val ∈ Substructure.closure LRV Y :=
  (Substructure.closure LRV Y).fun_mem Fn.vfMul ![x.val, v.val] (by
    intro l
    fin_cases l
    · exact hx
    · exact hv')

variable (hcS : c.val ∈ S) (hdS : d.val ∈ S) (hciS : (c⁻¹).val ∈ S)
variable (γ : Gamma M) (hγ : GammaNamed S γ) (hγc : vfValue c = γ.val)
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

/-- **The transport by the linear map `x ↦ x[i := c xᵢ + d xⱼ]`.** -/
def unaryTransport : Transport (M := M) S n where
  push k X := scaleObj hc hγ
    (unaryTarget (Fin.castAdd k i) (Fin.castAdd k j) (castAdd_ne i j hij k) c d hc0 X hcS hdS γ hγ hγc G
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
      rw [mem_unaryTarget (Fin.castAdd k i) (Fin.castAdd k j) (castAdd_ne i j hij k) c d hc0 X hcS hdS γ hγ hγc,
        update_append]
    · rintro ⟨z, t⟩ hA hB
      have hA' : (Fin.append y z, t) ∈
          (unaryImage (Fin.castAdd k i) (Fin.castAdd k j) c d X hcS hdS).carrier := hA
      have hB' : (Fin.append (unaryPt i j c d y) z, t) ∈ X.carrier.carrier := hB
      show gammaMapValue (unaryTarget (Fin.castAdd k i) (Fin.castAdd k j) (castAdd_ne i j hij k) c d hc0 X
          hcS hdS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ).form ⟨(Fin.append y z, t), hA'⟩ * γ =
        gammaMapValue X.form ⟨(Fin.append (unaryPt i j c d y) z, t), hB'⟩
      rw [unaryTarget_form', div_mul_cancel]
      exact key _ _ _ _ (Prod.ext (update_append i j c d y z) rfl)

/-- **The integral of a transported term**: multiplied by `𝐣_{v(c)}`. -/
theorem integral_unaryTransport (k : ℕ) (X : VFObject (M := M) S (n + k)) :
    Bounded.integral hc G (n := n) (k := k)
        ((unaryTransport i j hij c d hc0 hcS hdS hciS γ hγ hγc G h00 hc hκ hs hv hsmall hΓ).push k X) =
      toKRC hc G S (jD hc hγ G) * Bounded.integral hc G (n := n) (k := k) X := by
  show toKRC hc G S (cls hc (scaleObj hc hγ
      (unaryTarget (Fin.castAdd k i) (Fin.castAdd k j) (castAdd_ne i j hij k) c d hc0 X hcS hdS γ hγ hγc G
        h00 hc hκ hs hv hsmall hΓ))) = toKRC hc G S (jD hc hγ G) * toKRC hc G S (cls hc X)
  rw [cls_scaleObj, map_mul, cls_unaryTarget, mul_comm]

end Unary

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : Setting M) {n : ℕ}

/-- The base of a setting is closed under inverses of points of `VF`. -/
theorem inv_mem_base {c : VF M} (hcS : c.val ∈ (S.C.base : Set M)) : (c⁻¹).val ∈ (S.C.base : Set M) :=
  S.hdcl c⁻¹ ((vfDefinableClosureField (S.C.base : Set M)).inv_mem
    (definableClosureAt_of_mem hcS c.property))

variable (i j : Fin n) (hij : j ≠ i) (c d : VF M) (hc0 : c ≠ 0)
variable (hcS : c.val ∈ (S.C.base : Set M)) (hdS : d.val ∈ (S.C.base : Set M))

include hcS in
/-- The value of a nonzero point of the base is named. -/
theorem value_named : Bounded.GammaNamed (S.C.base : Set M) (finiteValue c hc0) :=
  Bounded.finiteValue_named_of_mem' c hc0 hcS

/-- The transport by `x ↦ x[i := c xᵢ + d xⱼ]`, over the base of a setting. -/
def unaryTransport : Bounded.Transport (M := M) (S.C.base : Set M) n :=
  Bounded.unaryTransport i j hij c d hc0 hcS hdS (S.inv_mem_base hcS) (finiteValue c hc0)
    (S.value_named c hc0 hcS) rfl (ModelValueGroup M) S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible S.C.small S.nontrivialGamma

/-- `𝐣_{v(c)}`: the class in `KRC^⋄` of the point with the form `v(c)`. -/
def jac : Bounded.KRCD S.hc (ModelValueGroup M) (S.C.base : Set M) :=
  Bounded.toKRC S.hc (ModelValueGroup M) (S.C.base : Set M)
    (Bounded.jD S.hc (S.value_named c hc0 hcS) (ModelValueGroup M))

/-- **The function `y ↦ f(φ⁻¹ y)`** for the linear map `φ : x ↦ x[i := c xᵢ + d xⱼ]`. -/
def Fun.unary (f : S.Fun n) : S.Fun n :=
  Bounded.Fn.push S.hc (ModelValueGroup M) (S.unaryTransport i j hij c d hc0 hcS hdS) f

variable {S}

/-- **The value of `y ↦ f(φ⁻¹ y)` at `y`** is the value of `f` at `φ⁻¹ y`, over
`S ∪ {y} ∪ {φ⁻¹ y}`. -/
theorem Fun.unary_value (f : S.Fun n) (y : Fin n → VF M) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        (Bounded.subset_pairBase_left (S.C.base : Set M) y (Bounded.unaryPt i j c d y))
        (Fun.value S (Fun.unary S i j hij c d hc0 hcS hdS f) y) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        (Bounded.subset_pairBase_right (S.C.base : Set M) y (Bounded.unaryPt i j c d y))
        (Fun.value S f (Bounded.unaryPt i j c d y)) :=
  Bounded.Fn.push_value S.hc (ModelValueGroup M) (S.unaryTransport i j hij c d hc0 hcS hdS) f y

/-- **Change of variables for scalings and shears**: `∫ f(φ⁻¹ y) dy = 𝐣_{v(c)} ∫ f`, where `c` is
the determinant of `φ`. -/
theorem Fun.integral_unary (f : S.Fun n) :
    Fun.integral S (Fun.unary S i j hij c d hc0 hcS hdS f) = S.jac c hc0 hcS * Fun.integral S f := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact Bounded.Rep.integral_push S.hc (ModelValueGroup M) (S.unaryTransport i j hij c d hc0 hcS hdS)
    (S.jac c hc0 hcS)
    (fun k X => Bounded.integral_unaryTransport i j hij c d hc0 hcS hdS (S.inv_mem_base hcS)
      (finiteValue c hc0) (S.value_named c hc0 hcS) rfl (ModelValueGroup M) S.C.model00 S.hc S.C.uncountable
      S.C.saturated modelValued_compatible S.C.small S.nontrivialGamma k X) R

end FourierSection2.Setting
