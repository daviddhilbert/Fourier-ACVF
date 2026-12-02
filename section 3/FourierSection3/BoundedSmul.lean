import FourierSection3.BoundedProd

/-!
# Section 3 over `KRC^⋄`: scalars and indicator functions

* `smulHom U X`: the term `X × U`, read as a term of degree `k + d` on `VFⁿ`; its value at `a` is the
  value of `X` times the class of `U` (`valueAt_smulObj`), its integral the integral of `X` times the
  class of `U`.
* `exists_smul`: for every `c ∈ KRC^⋄` and every function `f` there is a function with value
  `c f(a)` at every `a` and integral `c ∫ f`. Hence **`S.Fun n` is a `KRC^⋄`-module**
  (`instance : Module (KR S) (S.Fun n)`), with `smul_value` and `integral_smul`.
* `plainObj X`: the object of degree `n` given by a proper invariant definable `X ⊆ VFⁿ`, with no
  labels and form `0`; `indFun D`, the indicator function of such an object, with
  `indFun_value_mem`, `indFun_value_not_mem` and `indFun_integral : ∫ 𝟙_D = [D]`.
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
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

/-- `KRC^⋄` over the base of a setting. -/
abbrev KR (S : Setting M) : Type := Bounded.KRCD S.hc (ModelValueGroup M) (S.C.base : Set M)

/-- `KRC^⋄` over `S ∪ {a}`. -/
abbrev KRa (S : Setting M) {n : ℕ} (a : Fin n → VF M) : Type :=
  Bounded.KRCD S.hc (ModelValueGroup M) (Bounded.adjoinPt (S.C.base : Set M) a)

/-- A scalar of the base, moved to `S ∪ {a}`. -/
def toPt (S : Setting M) {n : ℕ} (a : Fin n → VF M) : KR S →+* KRa S a :=
  Bounded.baseChangeKRC S.hc G (Bounded.subset_adjoinPt (S.C.base : Set M) a)

section Smul

variable (S : Setting M) {n : ℕ}

/-- The term `X × U`, of degree `k + d`. -/
def smulHom {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d)
    (X : Bounded.HomRep (M := M) (S.C.base : Set M) n) : Bounded.HomRep (M := M) (S.C.base : Set M) n :=
  ⟨X.1 + d, Bounded.permObj (finCongr (Nat.add_assoc n X.1 d)) (VFObject.product S.hc X.2 U)⟩

theorem smulHom_value {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d)
    (X : Bounded.HomRep (M := M) (S.C.base : Set M) n) (a : Fin n → VF M) :
    Bounded.valueAt S.hc G (smulHom S U X).2 a =
      toPt S a (Bounded.toKRC S.hc G _ (Bounded.cls S.hc U)) * Bounded.valueAt S.hc G X.2 a := by
  have e : Bounded.fibreObject (smulHom S U X).2 a = Bounded.permObj (finCongr (rfl : X.1 + d = X.1 + d))
      (VFObject.product S.hc (Bounded.fibreObject X.2 a)
        (Bounded.extObj (Bounded.subset_adjoinPt (S.C.base : Set M) a) U)) :=
    Bounded.fibreObject_product S.hc X.2 U (Nat.add_assoc n X.1 d) rfl a
  show Bounded.toKRC S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject (smulHom S U X).2 a)) =
    Bounded.toKRC S.hc G _ (Bounded.baseChange S.hc G _ (Bounded.cls S.hc U)) *
      Bounded.toKRC S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject X.2 a))
  rw [← map_mul, e, Bounded.permObj_finCongr, Bounded.baseChange_cls, mul_comm]
  refine congrArg _ ?_
  show ringClass G S.hc _ _ = _
  exact (ringClass_cast G S.hc _ rfl _).trans (ringClass_product G S.hc _ _ _)

theorem smulHom_integral {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d)
    (X : Bounded.HomRep (M := M) (S.C.base : Set M) n) :
    Bounded.integral S.hc G (smulHom S U X).2 =
      Bounded.toKRC S.hc G _ (Bounded.cls S.hc U) * Bounded.integral S.hc G X.2 := by
  show Bounded.toKRC S.hc G _ (Bounded.cls S.hc (Bounded.permObj (finCongr (Nat.add_assoc n X.1 d))
      (VFObject.product S.hc X.2 U))) =
    Bounded.toKRC S.hc G _ (Bounded.cls S.hc U) * Bounded.toKRC S.hc G _ (Bounded.cls S.hc X.2)
  rw [← map_mul, Bounded.permObj_finCongr, mul_comm]
  refine congrArg _ ?_
  show ringClass G S.hc _ _ = _
  exact (ringClass_cast G S.hc _ _ _).trans (ringClass_product G S.hc _ _ _)

/-- The representative `R × U`. -/
def smulRep {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d)
    (R : Bounded.Rep (M := M) (S.C.base : Set M) n) : Bounded.Rep (M := M) (S.C.base : Set M) n :=
  ⟨R.pos.map (smulHom S U), R.neg.map (smulHom S U)⟩

theorem smulRep_value {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d)
    (R : Bounded.Rep (M := M) (S.C.base : Set M) n) (a : Fin n → VF M) :
    (smulRep S U R).value S.hc G a = toPt S a (Bounded.toKRC S.hc G _ (Bounded.cls S.hc U)) * R.value S.hc G a := by
  have e : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n),
      ((L.map (smulHom S U)).map fun X => Bounded.valueAt S.hc G X.2 a).sum =
        toPt S a (Bounded.toKRC S.hc G _ (Bounded.cls S.hc U)) * (L.map fun X => Bounded.valueAt S.hc G X.2 a).sum := by
    intro L
    rw [List.map_map, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun X _ => smulHom_value S U X a)
  show ((R.pos.map (smulHom S U)).map fun X => Bounded.valueAt S.hc G X.2 a).sum -
      ((R.neg.map (smulHom S U)).map fun X => Bounded.valueAt S.hc G X.2 a).sum = _
  rw [e, e, ← mul_sub]
  rfl

theorem smulRep_integral {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d)
    (R : Bounded.Rep (M := M) (S.C.base : Set M) n) :
    (smulRep S U R).integral S.hc G = Bounded.toKRC S.hc G _ (Bounded.cls S.hc U) * R.integral S.hc G := by
  have e : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n),
      ((L.map (smulHom S U)).map fun X => Bounded.integral S.hc G X.2).sum =
        Bounded.toKRC S.hc G _ (Bounded.cls S.hc U) * (L.map fun X => Bounded.integral S.hc G X.2).sum := by
    intro L
    rw [List.map_map, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun X _ => smulHom_integral S U X)
  show ((R.pos.map (smulHom S U)).map fun X => Bounded.integral S.hc G X.2).sum -
      ((R.neg.map (smulHom S U)).map fun X => Bounded.integral S.hc G X.2).sum = _
  rw [e, e, ← mul_sub]
  rfl

/-- Multiplication of a function by the class of an object. -/
def smulObjFun {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d) (f : S.Fun n) : S.Fun n :=
  Quotient.map (smulRep S U) (fun R R' h a => by
    show (smulRep S U R).value S.hc G a = (smulRep S U R').value S.hc G a
    rw [smulRep_value, smulRep_value, h a]) f

theorem smulObjFun_value {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d) (f : S.Fun n) (a : Fin n → VF M) :
    Setting.Fun.value S (smulObjFun S U f) a =
      toPt S a (Bounded.toKRC S.hc G _ (Bounded.cls S.hc U)) * Setting.Fun.value S f a := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact smulRep_value S U R a

theorem smulObjFun_integral {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d) (f : S.Fun n) :
    Setting.Fun.integral S (smulObjFun S U f) =
      Bounded.toKRC S.hc G _ (Bounded.cls S.hc U) * Setting.Fun.integral S f := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact smulRep_integral S U R

/-- **Scalar multiples exist**: for `c ∈ KRC^⋄` and a function `f` there is a function with value
`c f(a)` at every `a` and integral `c ∫ f`. -/
theorem exists_smul (c : KR S) (f : S.Fun n) :
    ∃ g : S.Fun n, (∀ a, Setting.Fun.value S g a = toPt S a c * Setting.Fun.value S f a) ∧
      Setting.Fun.integral S g = c * Setting.Fun.integral S f := by
  obtain ⟨x, rfl⟩ := Bounded.dehom_surjective _ c
  have hx := Bounded.mem_closure_classSet S.hc G x
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨d, U, rfl⟩ := hy
    exact ⟨smulObjFun S U f, fun a => smulObjFun_value S U f a, smulObjFun_integral S U f⟩
  | zero =>
    refine ⟨0, fun a => ?_, ?_⟩
    · rw [Setting.Fun.value_zero, map_zero, map_zero, zero_mul]
    · rw [Setting.Fun.integral_zero, map_zero, zero_mul]
  | add y z _ _ hy hz =>
    obtain ⟨g₁, h₁, i₁⟩ := hy
    obtain ⟨g₂, h₂, i₂⟩ := hz
    refine ⟨g₁ + g₂, fun a => ?_, ?_⟩
    · rw [Setting.Fun.value_add, h₁, h₂, map_add, map_add, add_mul]
    · rw [Setting.Fun.integral_add, i₁, i₂, map_add, add_mul]
  | neg y _ hy =>
    obtain ⟨g₁, h₁, i₁⟩ := hy
    refine ⟨-g₁, fun a => ?_, ?_⟩
    · rw [Setting.Fun.value_neg, h₁, map_neg, map_neg, neg_mul]
    · rw [Setting.Fun.integral_neg, i₁, map_neg, neg_mul]

/-- **Multiplication by a scalar.** -/
def smulFun (c : KR S) (f : S.Fun n) : S.Fun n := Classical.choose (exists_smul S c f)

instance : SMul (KR S) (S.Fun n) := ⟨smulFun S⟩

variable {S}

theorem smul_value (c : KR S) (f : S.Fun n) (a : Fin n → VF M) :
    Setting.Fun.value S (c • f) a = toPt S a c * Setting.Fun.value S f a :=
  (Classical.choose_spec (exists_smul S c f)).1 a

theorem integral_smul (c : KR S) (f : S.Fun n) :
    Setting.Fun.integral S (c • f) = c * Setting.Fun.integral S f :=
  (Classical.choose_spec (exists_smul S c f)).2

/-- **The functions on `VFⁿ` form a `KRC^⋄`-module.** -/
instance : Module (KR S) (S.Fun n) where
  one_smul f := Setting.Fun.ext fun a => by rw [smul_value, map_one, one_mul]
  mul_smul c d f := Setting.Fun.ext fun a => by rw [smul_value, smul_value, smul_value, map_mul, mul_assoc]
  smul_zero c := Setting.Fun.ext fun a => by rw [smul_value, Setting.Fun.value_zero, mul_zero]
  smul_add c f g := Setting.Fun.ext fun a => by
    rw [smul_value, Setting.Fun.value_add, Setting.Fun.value_add, smul_value, smul_value, mul_add]
  add_smul c d f := Setting.Fun.ext fun a => by
    rw [smul_value, Setting.Fun.value_add, smul_value, smul_value, map_add, add_mul]
  zero_smul f := Setting.Fun.ext fun a => by rw [smul_value, Setting.Fun.value_zero, map_zero, zero_mul]

theorem smul_mul (c : KR S) (f g : S.Fun n) : (c • f) * g = c • (f * g) :=
  Setting.Fun.ext fun a => by
    rw [Setting.Fun.value_mul, smul_value, smul_value, Setting.Fun.value_mul, mul_assoc]

theorem mul_smul_comm' (c : KR S) (f g : S.Fun n) : f * (c • g) = c • (f * g) :=
  Setting.Fun.ext fun a => by
    rw [Setting.Fun.value_mul, smul_value, smul_value, Setting.Fun.value_mul, mul_left_comm]

theorem toPt_append_left {m : ℕ} (c : KR S) (a : Fin n → VF M) (b : Fin m → VF M) :
    Bounded.baseChangeKRC S.hc G (adjoinPt_append_left a b) (toPt S a c) = toPt S (Fin.append a b) c :=
  baseChangeKRC_baseChangeKRC S.hc G _ _ c

theorem toPt_append_right {m : ℕ} (c : KR S) (a : Fin n → VF M) (b : Fin m → VF M) :
    Bounded.baseChangeKRC S.hc G (adjoinPt_append_right a b) (toPt S b c) = toPt S (Fin.append a b) c :=
  baseChangeKRC_baseChangeKRC S.hc G _ _ c

theorem prodFun_smul_left {m : ℕ} (c : KR S) (f : S.Fun n) (g : S.Fun m) :
    prodFun S (c • f) g = c • prodFun S f g :=
  Setting.Fun.ext fun p => by
    obtain ⟨a, b, rfl⟩ := exists_append p
    rw [smul_value, prodFun_value, prodFun_value, smul_value, map_mul, toPt_append_left, mul_assoc]

theorem prodFun_smul_right {m : ℕ} (c : KR S) (f : S.Fun n) (g : S.Fun m) :
    prodFun S f (c • g) = c • prodFun S f g :=
  Setting.Fun.ext fun p => by
    obtain ⟨a, b, rfl⟩ := exists_append p
    rw [smul_value, prodFun_value, prodFun_value, smul_value, map_mul, toPt_append_right, mul_left_comm]

end Smul

/-! ### Indicator functions -/

section Indicator

variable {S : Set M} {n : ℕ} (hc : CanonicalStructure.IsCanonical (M := M))

/-- The object of degree `n` given by a proper invariant definable set `X ⊆ VFⁿ`, with no labels and
form `0`. -/
def plainObj (X : DefSet (rawMixedSpace (M := M) n 0) S) (hP : ProperInvariant S X.carrier) :
    VFObject (M := M) S n where
  labels := 0
  carrier := X
  form := gammaOneMap hc X
  proper := hP
  formCovariant _ := ⟨fun _ => 1, fun _ => (gamma_one_named hc).mono Set.subset_union_left,
    fun _ _ _ _ _ => rfl⟩
  finiteRV _ := Set.toFinite _

/-- An object with no labels and form `0`. -/
structure IsPlain (D : VFObject (M := M) S n) : Prop where
  labels : D.labels = 0
  form : ∀ p hp, gammaMapValue D.form ⟨p, hp⟩ = 1

theorem plainObj_isPlain (X : DefSet (rawMixedSpace (M := M) n 0) S) (hP : ProperInvariant S X.carrier) :
    IsPlain (plainObj hc X hP) := ⟨rfl, fun _ _ => rfl⟩

/-- The point `a` lies in the object `D`. -/
def MemObj (D : VFObject (M := M) S n) (a : Fin n → VF M) : Prop := ∃ t, (a, t) ∈ D.carrier.carrier

theorem append_elim0 {α : Type*} (a : Fin n → α) (z : Fin 0 → α) : (Fin.append a z : Fin (n + 0) → α) = a := by
  funext i
  exact Fin.append_left a z i

/-- The fibre of a plain object at a point of the object is the unit point. -/
theorem fibreObject_plain_mem (D : VFObject (M := M) S (n + 0)) (hD : IsPlain D) (a : Fin n → VF M)
    (ha : MemObj D a) : Bounded.fibreObject D a = Bounded.pointObject hc (Bounded.adjoinPt S a) := by
  obtain ⟨t, ht⟩ := ha
  have hE : IsEmpty (Fin D.labels) := by rw [hD.labels]; infer_instance
  have hpt : ∀ p : Mixed M 0 D.labels, (Fin.append a p.1, p.2) ∈ D.carrier.carrier := by
    intro p
    have e1 : p.2 = t := funext fun i => (IsEmpty.false i).elim
    rw [append_elim0, e1]
    exact ht
  refine Bounded.obj_ext hD.labels (fun p => ⟨fun _ => Set.mem_univ _, fun _ => hpt p⟩) ?_
  intro p hA hB
  exact (hD.form _ hA).trans (gammaOneMap_value hc _ _).symm

/-- The fibre of an object at a point outside it is empty. -/
theorem fibreObject_not_mem (D : VFObject (M := M) S (n + 0)) (a : Fin n → VF M) (ha : ¬ MemObj D a) :
    (Bounded.fibreObject D a).carrier.carrier = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ha ⟨p.2, ?_⟩
  have h : (Fin.append a p.1, p.2) ∈ D.carrier.carrier := hp
  rwa [append_elim0] at h

variable (G' : Type) [LinearOrderedCommGroupWithZero G'] [Valued (VF M) G']

theorem valueAt_plain_mem (D : VFObject (M := M) S (n + 0)) (hD : IsPlain D) (a : Fin n → VF M)
    (ha : MemObj D a) : Bounded.valueAt hc G' (n := n) (k := 0) D a = 1 := by
  show Bounded.toKRC hc G' _ (Bounded.cls hc (Bounded.fibreObject D a)) = 1
  rw [fibreObject_plain_mem hc D hD a ha]
  rw [show (Bounded.cls hc (Bounded.pointObject hc (Bounded.adjoinPt S a)) : Bounded.KD hc G' _) = 1 from
    ringClass_one G' hc _, map_one]

theorem valueAt_not_mem (D : VFObject (M := M) S (n + 0)) (a : Fin n → VF M) (ha : ¬ MemObj D a) :
    Bounded.valueAt hc G' (n := n) (k := 0) D a = 0 := by
  show Bounded.toKRC hc G' _ (Bounded.cls hc (Bounded.fibreObject D a)) = 0
  rw [Bounded.cls_of_empty hc G' _ (fibreObject_not_mem D a ha), map_zero]

end Indicator

section IndicatorFun

variable (S : Setting M) {n : ℕ}

/-- **The indicator function** of an object of degree `n` (its value at `a` is the class of the
fibre, a finite set of points with forms). -/
def indFun (D : VFObject (M := M) (S.C.base : Set M) n) : S.Fun n :=
  Quotient.mk _ (⟨[⟨0, D⟩], []⟩ : Bounded.Rep (M := M) (S.C.base : Set M) n)

variable {S}

theorem indFun_value (D : VFObject (M := M) (S.C.base : Set M) n) (a : Fin n → VF M) :
    Setting.Fun.value S (indFun S D) a = Bounded.valueAt S.hc G (n := n) (k := 0) D a := by
  show Bounded.Rep.value S.hc G ⟨[⟨0, D⟩], []⟩ a = _
  simp [Bounded.Rep.value]

theorem indFun_value_mem (D : VFObject (M := M) (S.C.base : Set M) n) (hD : IsPlain D) (a : Fin n → VF M)
    (ha : MemObj D a) : Setting.Fun.value S (indFun S D) a = 1 := by
  rw [indFun_value]
  exact valueAt_plain_mem S.hc G D hD a ha

theorem indFun_value_not_mem (D : VFObject (M := M) (S.C.base : Set M) n) (a : Fin n → VF M)
    (ha : ¬ MemObj D a) : Setting.Fun.value S (indFun S D) a = 0 := by
  rw [indFun_value]
  exact valueAt_not_mem S.hc G D a ha

/-- **The integral of an indicator function is the class of the object.** -/
theorem indFun_integral (D : VFObject (M := M) (S.C.base : Set M) n) :
    Setting.Fun.integral S (indFun S D) = Bounded.toKRC S.hc G _ (Bounded.cls S.hc D) := by
  show Bounded.Rep.integral S.hc G ⟨[⟨0, D⟩], []⟩ = _
  simp [Bounded.Rep.integral, Bounded.integral]

end IndicatorFun

end FourierSection3.Bdd
