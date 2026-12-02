import FourierSection2.BoundedLemmaAFull
import «section 6».TransportedFormsCov

/-!
# Products of functions: the fibre product of representatives

* `pullObj c A`: for a surjection `c` of the `VF`-coordinates, the object of the points `(x, t)`
  with `(x ∘ c, t) ∈ A`, with the pulled-back form.
* `fprod X Y`: the fibre product over `VFⁿ` of representatives `X` of degree `k` and `Y` of degree
  `l`; a representative of degree `k + l`. Its fibre at `a` is `X_a × Y_a`
  (`fibreObject_fprod`), so its value at `a` is the product of the values (`valueAt_fprod`).
* `Rep.mul`, `Fn.mul`: the product of representatives and of functions, with
  `Fn.value_mul : (f g)(a) = f(a) g(a)`.
* `Setting.Fun S n`: the functions on `VFⁿ` over the base of a setting, a commutative ring without
  unit under the pointwise operations (a function has bounded support, so the constant `1` is not
  one), with the additive integral `Setting.Fun.integral`.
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
open DiamondIntegral.Section6.TransportedForms
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Pulling back along a surjection of the coordinates -/

section Pull

variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {k n r : ℕ}

/-- The set `{(x, t) | (x ∘ c, t) ∈ X}`. -/
def pullSet (c : Fin k → Fin n) (X : DefSet (rawMixedSpace (M := M) k r) S) :
    DefSet (rawMixedSpace (M := M) n r) S where
  carrier := {p | ((p.1 ∘ c, p.2) : Mixed M k r) ∈ X.carrier}
  definable := by
    have h := (vfSelectMap c (DefSet.univ (rawMixedSpace (M := M) n r) S)).definable_preimage X.definable
    convert h using 1
    ext p
    constructor
    · intro hp
      exact ⟨⟨p, Set.mem_univ _⟩, rfl, hp⟩
    · rintro ⟨q, rfl, hq⟩
      exact hq

/-- The map `pullSet c X → X`, `(x, t) ↦ (x ∘ c, t)`. -/
def pullLift (c : Fin k → Fin n) (X : DefSet (rawMixedSpace (M := M) k r) S) : Map (pullSet c X) X :=
  ((vfSelectMap c (DefSet.univ (rawMixedSpace (M := M) n r) S)).comp
    (Map.inclusion (fun _ _ => Set.mem_univ _))).corestrict (fun q => q.property)

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hc hκ hs hv in
theorem pullSet_proper (c : Fin k → Fin n) (hsurj : Function.Surjective c)
    {X : DefSet (rawMixedSpace (M := M) k r) S} (hX : ProperInvariant S X.carrier) :
    ProperInvariant S (pullSet c X).carrier := by
  obtain ⟨γ, hγ⟩ := hX.vfBounded
  obtain ⟨δ, hδ⟩ := hX.rvBounded
  refine (lemma_6_5 h00 hc hκ hs hv _ (pullSet c X).definable ⟨γ, fun p hp l => ?_⟩
    ⟨δ, fun p hp l => hδ _ hp l⟩).mpr (fun t => ?_)
  · obtain ⟨j, rfl⟩ := hsurj l
    exact hγ _ hp j
  · have hcont : Continuous (fun x : Fin n → VF M => x ∘ c) :=
      continuous_pi (fun l => continuous_apply (c l))
    show IsClopen ((fun x : Fin n → VF M => x ∘ c) ⁻¹' vfFibre X.carrier t)
    exact (hX.clopen_fibres hv t).preimage hcont

/-- **The pulled-back object.** -/
def pullObj (c : Fin k → Fin n) (hsurj : Function.Surjective c) (A : VFObject (M := M) S k) :
    VFObject (M := M) S n where
  labels := A.labels
  carrier := pullSet c A.carrier
  form := A.form.comp (pullLift c A.carrier)
  proper := pullSet_proper h00 hc hκ hs hv c hsurj A.proper
  formCovariant := covariant_of_locallyConstant h00 hc hκ hs hv (pullSet c A.carrier)
    (pullSet_proper h00 hc hκ hs hv c hsurj A.proper) (A.form.comp (pullLift c A.carrier))
    (fun t x hx => by
      obtain ⟨α, -, hcov⟩ := A.formCovariant t
      obtain ⟨d, hd⟩ := (Set.finite_range α).bddAbove
      exact ⟨d, fun y hy hxy => hcov (x ∘ c) (y ∘ c) hx hy (fun l =>
        lt_of_le_of_lt (show (α l).val ≤ d.val from hd (Set.mem_range_self l)) (hxy (c l)))⟩)
  finiteRV y := A.finiteRV (y ∘ c)

theorem pullObj_form (c : Fin k → Fin n) (hsurj : Function.Surjective c) (A : VFObject (M := M) S k)
    (p : Mixed M n A.labels) (hp : p ∈ (pullObj h00 hc hκ hs hv c hsurj A).carrier.carrier) :
    gammaMapValue (pullObj h00 hc hκ hs hv c hsurj A).form ⟨p, hp⟩ =
      gammaMapValue A.form ⟨(p.1 ∘ c, p.2), hp⟩ := rfl

end Pull

/-! ### The fibre product of two representatives -/

section FProd

variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n k l : ℕ}

/-- `(a, y, y') ↦ ((a, y), (a, y'))` on the indices of the coordinates. -/
def fdiag (n k l : ℕ) : Fin ((n + k) + (n + l)) → Fin (n + (k + l)) :=
  Fin.addCases (Fin.addCases (fun i => Fin.castAdd (k + l) i) (fun j => Fin.natAdd n (Fin.castAdd l j)))
    (Fin.addCases (fun i => Fin.castAdd (k + l) i) (fun j => Fin.natAdd n (Fin.natAdd k j)))

theorem fdiag_surjective : Function.Surjective (fdiag n k l) := by
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · exact ⟨Fin.castAdd (n + l) (Fin.castAdd k a), by simp [fdiag]⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · exact ⟨Fin.castAdd (n + l) (Fin.natAdd n j), by simp [fdiag]⟩
    · exact ⟨Fin.natAdd (n + k) (Fin.natAdd n j), by simp [fdiag]⟩

omit [M ⊨ Axioms.ACVF] in
theorem fdiag_left (a : Fin n → VF M) (z : Fin (k + l) → VF M) :
    (Fin.append a z ∘ fdiag n k l) ∘ Fin.castAdd (n + l) = Fin.append a (z ∘ Fin.castAdd l) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [fdiag]

omit [M ⊨ Axioms.ACVF] in
theorem fdiag_right (a : Fin n → VF M) (z : Fin (k + l) → VF M) :
    (Fin.append a z ∘ fdiag n k l) ∘ Fin.natAdd (n + k) = Fin.append a (z ∘ Fin.natAdd k) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [fdiag]

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- **The fibre product** over `VFⁿ` of a representative of degree `k` and one of degree `l`:
the points `((a, y, y'), (t, t'))` with `((a, y), t) ∈ X` and `((a, y'), t') ∈ Y`, the form being
the product of the forms. -/
def fprod (X : VFObject (M := M) S (n + k)) (Y : VFObject (M := M) S (n + l)) :
    VFObject (M := M) S (n + (k + l)) :=
  pullObj h00 hc hκ hs hv (fdiag n k l) fdiag_surjective (VFObject.product hc X Y)

/-- **The fibre of the fibre product is the product of the fibres.** -/
theorem fibreObject_fprod (X : VFObject (M := M) S (n + k)) (Y : VFObject (M := M) S (n + l))
    (a : Fin n → VF M) :
    fibreObject (fprod h00 hc hκ hs hv X Y) a =
      VFObject.product hc (fibreObject X a) (fibreObject Y a) := by
  have keyX : ∀ (q q' : Mixed M (n + k) X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
      q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  have keyY : ∀ (q q' : Mixed M (n + l) Y.labels) (hq : q ∈ Y.carrier.carrier) (hq' : q' ∈ Y.carrier.carrier),
      q = q' → gammaMapValue Y.form ⟨q, hq⟩ = gammaMapValue Y.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  refine obj_ext rfl ?_ ?_
  · rintro ⟨z, t⟩
    show (Fin.append a z ∘ fdiag n k l, t) ∈ (mixedProductDomain X.carrier Y.carrier).carrier ↔
      (z, t) ∈ (mixedProductDomain (fibreObject X a).carrier (fibreObject Y a).carrier).carrier
    rw [mem_mixedProductDomain, mem_mixedProductDomain]
    show ((Fin.append a z ∘ fdiag n k l) ∘ Fin.castAdd (n + l), t ∘ Fin.castAdd Y.labels) ∈ X.carrier.carrier ∧
        ((Fin.append a z ∘ fdiag n k l) ∘ Fin.natAdd (n + k), t ∘ Fin.natAdd X.labels) ∈ Y.carrier.carrier ↔
      (Fin.append a (z ∘ Fin.castAdd l), t ∘ Fin.castAdd Y.labels) ∈ X.carrier.carrier ∧
        (Fin.append a (z ∘ Fin.natAdd k), t ∘ Fin.natAdd X.labels) ∈ Y.carrier.carrier
    rw [fdiag_left a z, fdiag_right a z]
  · rintro ⟨z, t⟩ hA hB
    have hA' : (Fin.append a z ∘ fdiag n k l, t) ∈ (mixedProductDomain X.carrier Y.carrier).carrier := hA
    have hB' : (z, t) ∈ (mixedProductDomain (fibreObject X a).carrier (fibreObject Y a).carrier).carrier := hB
    have e1 := productForm_value hc X Y (Fin.append a z ∘ fdiag n k l) t hA'
    have e2 := productForm_value hc (fibreObject X a) (fibreObject Y a) z t hB'
    refine e1.trans (Eq.trans ?_ e2.symm)
    congr 1
    · exact keyX _ _ _ _ (Prod.ext (fdiag_left a z) rfl)
    · exact keyY _ _ _ _ (Prod.ext (fdiag_right a z) rfl)

variable (G)

/-- **The value of the fibre product is the product of the values.** -/
theorem valueAt_fprod (X : VFObject (M := M) S (n + k)) (Y : VFObject (M := M) S (n + l))
    (a : Fin n → VF M) :
    valueAt hc G (fprod h00 hc hκ hs hv X Y) a = valueAt hc G X a * valueAt hc G Y a := by
  show toKRC hc G _ (cls hc (fibreObject (fprod h00 hc hκ hs hv X Y) a)) =
    toKRC hc G _ (cls hc (fibreObject X a)) * toKRC hc G _ (cls hc (fibreObject Y a))
  rw [fibreObject_fprod, ← map_mul]
  exact congrArg _ (ringClass_product G hc _ _ _)

end FProd

/-! ### Products of representatives and of functions -/

section Mul

variable {S : Set M} {n : ℕ}
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- The product of two homogeneous representatives. -/
def HomRep.mul (X Y : HomRep (M := M) S n) : HomRep (M := M) S n :=
  ⟨X.1 + Y.1, fprod h00 hc hκ hs hv X.2 Y.2⟩

/-- All products of a term of `L` with a term of `L'`. -/
def mulList (L L' : List (HomRep (M := M) S n)) : List (HomRep (M := M) S n) :=
  L.flatMap (fun X => L'.map (fun Y => HomRep.mul hc G h00 hκ hs hv X Y))

theorem sum_map_mul (X : HomRep (M := M) S n) (L' : List (HomRep (M := M) S n)) (a : Fin n → VF M) :
    ((L'.map (fun Y => HomRep.mul hc G h00 hκ hs hv X Y)).map fun Z => valueAt hc G Z.2 a).sum =
      valueAt hc G X.2 a * (L'.map fun Y => valueAt hc G Y.2 a).sum := by
  induction L' with
  | nil => simp
  | cons Y L' ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, mul_add]
    congr 1
    exact valueAt_fprod G h00 hc hκ hs hv X.2 Y.2 a

theorem sum_mulList (L L' : List (HomRep (M := M) S n)) (a : Fin n → VF M) :
    ((mulList hc G h00 hκ hs hv L L').map fun Z => valueAt hc G Z.2 a).sum =
      (L.map fun X => valueAt hc G X.2 a).sum * (L'.map fun Y => valueAt hc G Y.2 a).sum := by
  induction L with
  | nil => simp [mulList]
  | cons X L ih =>
    have e : mulList hc G h00 hκ hs hv (X :: L) L' =
        L'.map (fun Y => HomRep.mul hc G h00 hκ hs hv X Y) ++ mulList hc G h00 hκ hs hv L L' := by
      simp [mulList]
    rw [e, List.map_append, List.sum_append, sum_map_mul, ih, List.map_cons, List.sum_cons, add_mul]

/-- The product of two representatives. -/
def Rep.mul (R R' : Rep (M := M) S n) : Rep (M := M) S n :=
  ⟨mulList hc G h00 hκ hs hv R.pos R'.pos ++ mulList hc G h00 hκ hs hv R.neg R'.neg,
    mulList hc G h00 hκ hs hv R.pos R'.neg ++ mulList hc G h00 hκ hs hv R.neg R'.pos⟩

theorem Rep.value_mul (R R' : Rep (M := M) S n) (a : Fin n → VF M) :
    (Rep.mul hc G h00 hκ hs hv R R').value hc G a = R.value hc G a * R'.value hc G a := by
  show ((mulList hc G h00 hκ hs hv R.pos R'.pos ++ mulList hc G h00 hκ hs hv R.neg R'.neg).map
        fun Z => valueAt hc G Z.2 a).sum -
      ((mulList hc G h00 hκ hs hv R.pos R'.neg ++ mulList hc G h00 hκ hs hv R.neg R'.pos).map
        fun Z => valueAt hc G Z.2 a).sum =
    ((R.pos.map fun X => valueAt hc G X.2 a).sum - (R.neg.map fun X => valueAt hc G X.2 a).sum) *
      ((R'.pos.map fun X => valueAt hc G X.2 a).sum - (R'.neg.map fun X => valueAt hc G X.2 a).sum)
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, sum_mulList, sum_mulList,
    sum_mulList, sum_mulList]
  ring

/-- **The product of two functions.** -/
def Fn.mul (f g : Fn hc G S n) : Fn hc G S n :=
  Quotient.map₂ (Rep.mul hc G h00 hκ hs hv) (fun R₁ R₂ h R₁' R₂' h' a => by
    rw [Rep.value_mul, Rep.value_mul, h a, h' a]) f g

/-- **The value of a product is the product of the values.** -/
theorem Fn.value_mul (f g : Fn hc G S n) (a : Fin n → VF M) :
    Fn.value hc G (Fn.mul hc G h00 hκ hs hv f g) a = Fn.value hc G f a * Fn.value hc G g a := by
  induction f using Quotient.inductionOn with | _ R => ?_
  induction g using Quotient.inductionOn with | _ R' => ?_
  exact Rep.value_mul hc G h00 hκ hs hv R R' a

end Mul

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- **The functions on `VFⁿ` with values in `KRC^⋄`**, over the base of a setting: bounded, locally
constant families up to equality of values at every point. -/
def Fun (S : Setting M) (n : ℕ) : Type :=
  Bounded.Fn S.hc (ModelValueGroup M) (S.C.base : Set M) n

variable (S : Setting M) {n : ℕ}

instance : AddCommGroup (S.Fun n) :=
  inferInstanceAs (AddCommGroup (Bounded.Fn S.hc (ModelValueGroup M) (S.C.base : Set M) n))

/-- The value of a function at a point `a`, in `KRC^⋄` over `S⟨a⟩`. -/
def Fun.value (f : S.Fun n) (a : Fin n → VF M) :
    Bounded.KRCD S.hc (ModelValueGroup M) (Bounded.adjoinPt (S.C.base : Set M) a) :=
  Bounded.Fn.value S.hc (ModelValueGroup M) f a

instance : Mul (S.Fun n) :=
  ⟨Bounded.Fn.mul S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible⟩

variable {S}

/-- Two functions with the same value at every point are equal. -/
theorem Fun.ext {f g : S.Fun n} (h : ∀ a : Fin n → VF M, Fun.value S f a = Fun.value S g a) : f = g :=
  Bounded.Fn.ext S.hc (ModelValueGroup M) h

theorem Fun.value_add (f g : S.Fun n) (a : Fin n → VF M) :
    Fun.value S (f + g) a = Fun.value S f a + Fun.value S g a :=
  Bounded.Fn.value_add S.hc (ModelValueGroup M) f g a

theorem Fun.value_neg (f : S.Fun n) (a : Fin n → VF M) : Fun.value S (-f) a = -Fun.value S f a :=
  Bounded.Fn.value_neg S.hc (ModelValueGroup M) f a

theorem Fun.value_zero (a : Fin n → VF M) : Fun.value S (0 : S.Fun n) a = 0 :=
  Bounded.Fn.value_zero S.hc (ModelValueGroup M) a

theorem Fun.value_mul (f g : S.Fun n) (a : Fin n → VF M) :
    Fun.value S (f * g) a = Fun.value S f a * Fun.value S g a :=
  Bounded.Fn.value_mul S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
    modelValued_compatible f g a

/-- **The functions on `VFⁿ` form a commutative ring without unit** under the pointwise
operations. -/
instance : NonUnitalCommRing (S.Fun n) :=
  { (inferInstance : AddCommGroup (S.Fun n)) with
    left_distrib := fun f g h => Fun.ext fun a => by
      simp only [Fun.value_mul, Fun.value_add, mul_add]
    right_distrib := fun f g h => Fun.ext fun a => by
      simp only [Fun.value_mul, Fun.value_add, add_mul]
    zero_mul := fun f => Fun.ext fun a => by simp only [Fun.value_mul, Fun.value_zero, zero_mul]
    mul_zero := fun f => Fun.ext fun a => by simp only [Fun.value_mul, Fun.value_zero, mul_zero]
    mul_assoc := fun f g h => Fun.ext fun a => by simp only [Fun.value_mul, mul_assoc]
    mul_comm := fun f g => Fun.ext fun a => by simp only [Fun.value_mul, mul_comm] }

variable (S)

/-- **The integral** of a function on `VFⁿ`. -/
def Fun.integral (f : S.Fun n) : Bounded.KRCD S.hc (ModelValueGroup M) (S.C.base : Set M) :=
  S.fnIntegral n f

variable {S}

theorem Fun.integral_add (f g : S.Fun n) :
    Fun.integral S (f + g) = Fun.integral S f + Fun.integral S g := S.fnIntegral_add n f g

theorem Fun.integral_zero : Fun.integral S (0 : S.Fun n) = 0 := by
  have h := Fun.integral_add (S := S) (0 : S.Fun n) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem Fun.integral_neg (f : S.Fun n) : Fun.integral S (-f) = -Fun.integral S f := by
  have h := Fun.integral_add (S := S) f (-f)
  rw [add_neg_cancel, Fun.integral_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- The integral, as an additive map. -/
def Fun.integralHom (S : Setting M) (n : ℕ) :
    S.Fun n →+ Bounded.KRCD S.hc (ModelValueGroup M) (S.C.base : Set M) where
  toFun := Fun.integral S
  map_zero' := Fun.integral_zero
  map_add' := Fun.integral_add

end FourierSection2.Setting
