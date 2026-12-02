import FourierSection2.BoundedSliceBase

/-!
# Functions as a module over `KRC^⋄`

* `mulObj X U`: for a representative `X` of degree `k` on `VFⁿ` and an object `U` of degree `d`, the
  product `X × U`, read as a representative of degree `k + d` on `VFⁿ`. Its value at `a` is the value
  of `X` times the class of `U`, and its integral is the integral of `X` times the class of `U`
  (`valueAt_mulObj`, `integral_mulObj`).
* Over the base of a setting, every element `c` of `KRC^⋄` acts on functions:
  `(c • f)(a) = c f(a)` (`Setting.Fun.smul_value`), and `∫ c • f = c ∫ f`
  (`Setting.Fun.integral_smul`). So `S.Fun n` is a `KRC^⋄`-module (`Setting.Fun.instModule`) and the
  integral is a homomorphism of `KRC^⋄`-modules (`Setting.Fun.integralLinear`): **Lemma A in the
  form of the paper.**
* Constant volume forms: for `γ ∈ Γ(S)`, `Setting.Fun.shiftForm γ f` adds `γ` to the forms of the
  representatives of `f` (`scaleObj`). It is multiplication by `[γ]_0 = 𝐣_γ`
  (`Setting.Fun.shiftForm_eq_smul`), so `∫ shiftForm γ f = 𝐣_γ ∫ f`
  (`Setting.Fun.integral_shiftForm`).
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
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Products of a representative with an object -/

section MulObj

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n k d : ℕ}

/-- **`X × U`**, read as a representative of degree `k + d` on `VFⁿ`. -/
def mulObj (X : VFObject (M := M) S (n + k)) (U : VFObject (M := M) S d) : VFObject (M := M) S (n + (k + d)) :=
  permObj (finCongr (Nat.add_assoc n k d)) (VFObject.product hc X U)

theorem cls_mulObj (X : VFObject (M := M) S (n + k)) (U : VFObject (M := M) S d) :
    (cls hc (mulObj hc X U) : KD hc G S) = cls hc X * cls hc U := by
  have h1 := permObj_finCongr (Nat.add_assoc n k d) (VFObject.product hc X U)
  show ringClass G hc (pointObject hc S) (mulObj hc X U) = _
  rw [mulObj, h1]
  exact (ringClass_cast G hc _ (Nat.add_assoc n k d) _).trans (ringClass_product G hc _ X U)

theorem integral_mulObj (X : VFObject (M := M) S (n + k)) (U : VFObject (M := M) S d) :
    integral hc G (n := n) (k := k + d) (mulObj hc X U) = integral hc G X * toKRC hc G S (cls hc U) := by
  show toKRC hc G S (cls hc (mulObj hc X U)) = toKRC hc G S (cls hc X) * toKRC hc G S (cls hc U)
  rw [cls_mulObj, map_mul]

theorem valueAt_mulObj (X : VFObject (M := M) S (n + k)) (U : VFObject (M := M) S d) (a : Fin n → VF M) :
    valueAt hc G (mulObj hc X U) a =
      valueAt hc G X a * baseChangeKRC hc G (subset_adjoinPt S a) (toKRC hc G S (cls hc U)) := by
  have e : fibreObject (mulObj hc X U) a = permObj (finCongr (rfl : k + d = k + d))
      (VFObject.product hc (fibreObject X a) (extObj (subset_adjoinPt S a) U)) :=
    fibreObject_product hc X U (Nat.add_assoc n k d) rfl a
  have e2 : (cls hc (fibreObject (mulObj hc X U) a) : KD hc G (adjoinPt S a)) =
      cls hc (fibreObject X a) * baseChange hc G (subset_adjoinPt S a) (cls hc U) := by
    show ringClass G hc (pointObject hc (adjoinPt S a)) (fibreObject (mulObj hc X U) a) = _
    rw [e, permObj_finCongr]
    refine (ringClass_cast G hc _ (rfl : k + d = k + d) _).trans ((ringClass_product G hc _ _ _).trans ?_)
    rw [baseChange_cls]
    rfl
  show toKRC hc G _ (cls hc (fibreObject (mulObj hc X U) a)) =
    toKRC hc G _ (cls hc (fibreObject X a)) * baseChangeKRC hc G (subset_adjoinPt S a) (toKRC hc G S (cls hc U))
  rw [e2, map_mul, baseChangeKRC_toKRC]

/-- The product of a term with `U`. -/
def HomRep.mulObj (U : VFObject (M := M) S d) (X : HomRep (M := M) S n) : HomRep (M := M) S n :=
  ⟨X.1 + d, Bounded.mulObj hc X.2 U⟩

/-- The product of a representative with `U`. -/
def Rep.mulObj (U : VFObject (M := M) S d) (R : Rep (M := M) S n) : Rep (M := M) S n :=
  ⟨R.pos.map (HomRep.mulObj hc U), R.neg.map (HomRep.mulObj hc U)⟩

/-- **The value of `R × U` at `a` is the value of `R` times the class of `U`.** -/
theorem Rep.value_mulObj (U : VFObject (M := M) S d) (R : Rep (M := M) S n) (a : Fin n → VF M) :
    (Rep.mulObj hc U R).value hc G a =
      R.value hc G a * baseChangeKRC hc G (subset_adjoinPt S a) (toKRC hc G S (cls hc U)) := by
  have e : ∀ L : List (HomRep (M := M) S n),
      ((L.map (HomRep.mulObj hc U)).map fun X => valueAt hc G X.2 a).sum =
        (L.map fun X => valueAt hc G X.2 a).sum *
          baseChangeKRC hc G (subset_adjoinPt S a) (toKRC hc G S (cls hc U)) := by
    intro L
    rw [← List.sum_map_mul_right, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => valueAt_mulObj hc G X.2 U a))
  show ((R.pos.map (HomRep.mulObj hc U)).map fun X => valueAt hc G X.2 a).sum -
      ((R.neg.map (HomRep.mulObj hc U)).map fun X => valueAt hc G X.2 a).sum = _
  rw [e, e, Rep.value, sub_mul]

/-- **The integral of `R × U` is the integral of `R` times the class of `U`.** -/
theorem Rep.integral_mulObj (U : VFObject (M := M) S d) (R : Rep (M := M) S n) :
    (Rep.mulObj hc U R).integral hc G = R.integral hc G * toKRC hc G S (cls hc U) := by
  have e : ∀ L : List (HomRep (M := M) S n),
      ((L.map (HomRep.mulObj hc U)).map fun X => Bounded.integral hc G X.2).sum =
        (L.map fun X => Bounded.integral hc G X.2).sum * toKRC hc G S (cls hc U) := by
    intro L
    rw [← List.sum_map_mul_right, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => Bounded.integral_mulObj hc G X.2 U))
  show ((R.pos.map (HomRep.mulObj hc U)).map fun X => Bounded.integral hc G X.2).sum -
      ((R.neg.map (HomRep.mulObj hc U)).map fun X => Bounded.integral hc G X.2).sum = _
  rw [e, e, Rep.integral, sub_mul]

end MulObj

/-! ### Adding a constant to the forms -/

section ShiftForm

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n k : ℕ} {γ : Gamma M} (hγ : GammaNamed S γ)

/-- The fibre of the object with the form multiplied by `γ`. -/
theorem fibreObject_scaleObj (X : VFObject (M := M) S (n + k)) (a : Fin n → VF M) :
    fibreObject (scaleObj hc hγ X) a =
      scaleObj hc (hγ.mono (subset_adjoinPt S a)) (fibreObject X a) :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem extObj_ptObj {T : Set M} (hST : S ⊆ T) :
    extObj hST (ptObj hc hγ) = ptObj hc (hγ.mono hST) :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

/-- **The value of the object with the form multiplied by `γ`** is the value times `𝐣_γ`. -/
theorem valueAt_scaleObj (X : VFObject (M := M) S (n + k)) (a : Fin n → VF M) :
    valueAt hc G (scaleObj hc hγ X) a =
      valueAt hc G X a * baseChangeKRC hc G (subset_adjoinPt S a) (toKRC hc G S (jD hc hγ G)) := by
  show toKRC hc G _ (cls hc (fibreObject (scaleObj hc hγ X) a)) =
    toKRC hc G _ (cls hc (fibreObject X a)) * baseChangeKRC hc G (subset_adjoinPt S a) (toKRC hc G S (jD hc hγ G))
  rw [fibreObject_scaleObj, cls_scaleObj, map_mul, baseChangeKRC_toKRC, jD, jD, baseChange_cls, extObj_ptObj]

/-- The term with the form multiplied by `γ`. -/
def HomRep.scale (X : HomRep (M := M) S n) : HomRep (M := M) S n := ⟨X.1, scaleObj hc hγ X.2⟩

/-- The representative with all its forms multiplied by `γ`. -/
def Rep.scale (R : Rep (M := M) S n) : Rep (M := M) S n :=
  ⟨R.pos.map (HomRep.scale hc hγ), R.neg.map (HomRep.scale hc hγ)⟩

theorem Rep.value_scale (R : Rep (M := M) S n) (a : Fin n → VF M) :
    (Rep.scale hc hγ R).value hc G a =
      R.value hc G a * baseChangeKRC hc G (subset_adjoinPt S a) (toKRC hc G S (jD hc hγ G)) := by
  have e : ∀ L : List (HomRep (M := M) S n),
      ((L.map (HomRep.scale hc hγ)).map fun X => valueAt hc G X.2 a).sum =
        (L.map fun X => valueAt hc G X.2 a).sum *
          baseChangeKRC hc G (subset_adjoinPt S a) (toKRC hc G S (jD hc hγ G)) := by
    intro L
    rw [← List.sum_map_mul_right, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => valueAt_scaleObj hc G hγ X.2 a))
  show ((R.pos.map (HomRep.scale hc hγ)).map fun X => valueAt hc G X.2 a).sum -
      ((R.neg.map (HomRep.scale hc hγ)).map fun X => valueAt hc G X.2 a).sum = _
  rw [e, e, Rep.value, sub_mul]

/-- Multiplying the forms of a representative by `γ` respects equivalence. -/
theorem Rep.scale_equivalent (R R' : Rep (M := M) S n) (h : R.Equivalent hc G R') :
    (Rep.scale hc hγ R).Equivalent hc G (Rep.scale hc hγ R') := fun a => by
  rw [Rep.value_scale, Rep.value_scale, h a]

end ShiftForm

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M} {n : ℕ}

/-! ### The action of `KRC^⋄` on functions -/

/-- For every `c ∈ KRC^⋄` and every function `f` there is a function with values `c f(a)` and
integral `c ∫ f`. -/
theorem Fun.exists_smul (c : S.KRCDiamond) (f : S.Fun n) :
    ∃ g : S.Fun n, (∀ a, Fun.value S g a =
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_adjoinPt (S.C.base : Set M) a) c *
          Fun.value S f a) ∧
      Fun.integral S g = c * Fun.integral S f := by
  obtain ⟨x, rfl⟩ := Bounded.dehom_surjective _ c
  revert f
  refine AddSubgroup.closure_induction
    (p := fun x _ => ∀ f : S.Fun n, ∃ g : S.Fun n, (∀ a, Fun.value S g a =
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_adjoinPt (S.C.base : Set M) a)
          (Bounded.toKRC S.hc (ModelValueGroup M) _ x) * Fun.value S f a) ∧
      Fun.integral S g = Bounded.toKRC S.hc (ModelValueGroup M) _ x * Fun.integral S f)
    ?_ ?_ ?_ ?_ (Bounded.mem_closure_classSet S.hc (ModelValueGroup M) x)
  · rintro _ ⟨d, U, rfl⟩ f
    induction f using Quotient.inductionOn with | _ R => ?_
    refine ⟨Quotient.mk _ (Bounded.Rep.mulObj S.hc U R), fun a => ?_, ?_⟩
    · show (Bounded.Rep.mulObj S.hc U R).value S.hc (ModelValueGroup M) a = _
      rw [Bounded.Rep.value_mulObj, mul_comm]
      rfl
    · show (Bounded.Rep.mulObj S.hc U R).integral S.hc (ModelValueGroup M) = _
      rw [Bounded.Rep.integral_mulObj, mul_comm]
      rfl
  · intro f
    refine ⟨0, fun a => ?_, ?_⟩
    · rw [Fun.value_zero, map_zero, map_zero, zero_mul]
    · rw [Fun.integral_zero, map_zero, zero_mul]
  · intro x y _ _ hx hy f
    obtain ⟨g₁, hv₁, hi₁⟩ := hx f
    obtain ⟨g₂, hv₂, hi₂⟩ := hy f
    refine ⟨g₁ + g₂, fun a => ?_, ?_⟩
    · rw [Fun.value_add, hv₁, hv₂, map_add, map_add, add_mul]
    · rw [Fun.integral_add, hi₁, hi₂, map_add, add_mul]
  · intro x _ hx f
    obtain ⟨g, hv, hi⟩ := hx f
    refine ⟨-g, fun a => ?_, ?_⟩
    · rw [Fun.value_neg, hv, map_neg, map_neg, neg_mul]
    · rw [Fun.integral_neg, hi, map_neg, neg_mul]

/-- **The action of `KRC^⋄` on functions.** -/
instance Fun.instSMul : SMul S.KRCDiamond (S.Fun n) := ⟨fun c f => Classical.choose (Fun.exists_smul c f)⟩

/-- **`(c • f)(a) = c f(a)`.** -/
theorem Fun.smul_value (c : S.KRCDiamond) (f : S.Fun n) (a : Fin n → VF M) :
    Fun.value S (c • f) a =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_adjoinPt (S.C.base : Set M) a) c *
        Fun.value S f a :=
  (Classical.choose_spec (Fun.exists_smul c f)).1 a

/-- **`∫ c • f = c ∫ f`.** -/
theorem Fun.integral_smul (c : S.KRCDiamond) (f : S.Fun n) :
    Fun.integral S (c • f) = c * Fun.integral S f :=
  (Classical.choose_spec (Fun.exists_smul c f)).2

/-- **The functions on `VFⁿ` form a `KRC^⋄`-module.** -/
instance Fun.instModule : Module S.KRCDiamond (S.Fun n) where
  one_smul f := Fun.ext fun a => by rw [Fun.smul_value, map_one, one_mul]
  mul_smul c c' f := Fun.ext fun a => by rw [Fun.smul_value, Fun.smul_value, Fun.smul_value, map_mul, mul_assoc]
  smul_zero c := Fun.ext fun a => by rw [Fun.smul_value, Fun.value_zero, mul_zero]
  smul_add c f g := Fun.ext fun a => by
    rw [Fun.smul_value, Fun.value_add, Fun.value_add, Fun.smul_value, Fun.smul_value, mul_add]
  add_smul c c' f := Fun.ext fun a => by
    rw [Fun.smul_value, Fun.value_add, Fun.smul_value, Fun.smul_value, map_add, add_mul]
  zero_smul f := Fun.ext fun a => by rw [Fun.smul_value, Fun.value_zero, map_zero, zero_mul]

/-- The action is compatible with the product of functions: `(c • f) g = c • (f g)`. -/
theorem Fun.smul_mul (c : S.KRCDiamond) (f g : S.Fun n) : (c • f) * g = c • (f * g) :=
  Fun.ext fun a => by rw [Fun.value_mul, Fun.smul_value, Fun.smul_value, Fun.value_mul, mul_assoc]

variable (S) in
/-- **Lemma A in the form of the paper**: the integral is a homomorphism of `KRC^⋄`-modules. -/
def Fun.integralLinear (n : ℕ) : S.Fun n →ₗ[S.KRCDiamond] S.KRCDiamond where
  toFun := Fun.integral S
  map_add' := Fun.integral_add
  map_smul' c f := by
    rw [Fun.integral_smul]
    rfl

theorem Fun.integralLinear_apply (f : S.Fun n) : Fun.integralLinear S n f = Fun.integral S f := rfl

/-! ### Constant volume forms -/

variable [S.FieldGenerated]

variable (S) in
/-- **Integration with respect to the constant form `γ ∈ Γ(S)`**: the forms of the representatives of
`f` are multiplied by `γ` (the paper's addition of `γ`, in the multiplicative notation of `Γ`). -/
def Fun.shiftForm (γ : S.Gam) (f : S.Fun n) : S.Fun n :=
  Quotient.map (Bounded.Rep.scale S.hc (S.named γ))
    (fun R R' h => Bounded.Rep.scale_equivalent S.hc (ModelValueGroup M) (S.named γ) R R' h) f

/-- **The constant form `γ` acts as multiplication by `[γ]_0 = 𝐣_γ`.** -/
theorem Fun.shiftForm_eq_smul (γ : S.Gam) (f : S.Fun n) : Fun.shiftForm S γ f = S.jj γ • f := by
  refine Fun.ext fun a => ?_
  rw [Fun.smul_value]
  induction f using Quotient.inductionOn with | _ R => ?_
  show (Bounded.Rep.scale S.hc (S.named γ) R).value S.hc (ModelValueGroup M) a = _
  rw [Bounded.Rep.value_scale, mul_comm]
  rfl

/-- **`∫ f` with respect to the constant form `γ` is `𝐣_γ ∫ f`.** -/
theorem Fun.integral_shiftForm (γ : S.Gam) (f : S.Fun n) :
    Fun.integral S (Fun.shiftForm S γ f) = S.jj γ * Fun.integral S f := by
  rw [Fun.shiftForm_eq_smul, Fun.integral_smul]

end FourierSection2.Setting
