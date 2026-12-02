import FourierSection2.BoundedLibrary

/-!
# Section 3 over `KRC^⋄`: base changes of values and functions

Functions in the bounded setting (`Setting.Fun S n`, from Section 2) have values in the rings
`KRC^⋄` over the sets `S ∪ {a}` (`Bounded.adjoinPt`). This module collects the bookkeeping that
Section 3 needs on top of Section 2.

* `baseChange_baseChange`, `baseChangeKRC_baseChangeKRC`, `baseChangeKRC_refl`: base changes compose.
* `fibreObject_extObj`, `valueAt_extObj`, `integral_extObj`: fibres, values and integrals commute
  with the base change of objects.
* `Fn.bc`: the base change of a function along `S ⊆ T`, with `bcFn_value` and `Fn.integral_bc`;
  over settings, `Setting.Fun.bc`, `Fun.bc_value` and `Fun.integral_bc`.
* `extendVF_mono`: the bases `S⟨a⟩` grow with the tuple `a`.
* `pint_value_agree`: **if two points `a`, `a'` have the same values along every fibre, the partial
  integrals at `a` and `a'` agree**, over `S ∪ {a} ∪ {a'}`. This is the tool for all invariance
  statements of Section 3.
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
open DiamondIntegral.Section7.DiamondRing
open SpecialTransformations.Section3.GammaParameters
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Base changes compose -/

section BaseChange

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S T U : Set M}

theorem extObj_extObj (hST : S ⊆ T) (hTU : T ⊆ U) {n : ℕ} (A : VFObject (M := M) S n) :
    Bounded.extObj hTU (Bounded.extObj hST A) = Bounded.extObj (hST.trans hTU) A :=
  Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem extObj_refl {n : ℕ} (A : VFObject (M := M) S n) :
    Bounded.extObj (subset_refl S) A = A :=
  Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem baseChange_baseChange (hST : S ⊆ T) (hTU : T ⊆ U) (x : Bounded.KD hc G S) :
    Bounded.baseChange hc G hTU (Bounded.baseChange hc G hST x) =
      Bounded.baseChange hc G (hST.trans hTU) x := by
  have h : (Bounded.baseChange hc G hTU).comp (Bounded.baseChange hc G hST) =
      Bounded.baseChange hc G (hST.trans hTU) := by
    apply hom_ext
    intro k A
    show Bounded.baseChange hc G hTU (Bounded.baseChange hc G hST (Bounded.cls hc A)) =
      Bounded.baseChange hc G (hST.trans hTU) (Bounded.cls hc A)
    rw [Bounded.baseChange_cls, Bounded.baseChange_cls, Bounded.baseChange_cls, extObj_extObj]
  exact congrFun (congrArg DFunLike.coe h) x

theorem baseChange_refl (x : Bounded.KD hc G S) : Bounded.baseChange hc G (subset_refl S) x = x := by
  have h : Bounded.baseChange hc G (subset_refl S) = RingHom.id _ := by
    apply hom_ext
    intro k A
    show Bounded.baseChange hc G (subset_refl S) (Bounded.cls hc A) = Bounded.cls hc A
    rw [Bounded.baseChange_cls, extObj_refl]
  exact congrFun (congrArg DFunLike.coe h) x

theorem baseChangeKRC_baseChangeKRC (hST : S ⊆ T) (hTU : T ⊆ U) (x : Bounded.KRCD hc G S) :
    Bounded.baseChangeKRC hc G hTU (Bounded.baseChangeKRC hc G hST x) =
      Bounded.baseChangeKRC hc G (hST.trans hTU) x := by
  obtain ⟨y, rfl⟩ := Bounded.dehom_surjective _ x
  show Bounded.toKRC hc G U (Bounded.baseChange hc G hTU (Bounded.baseChange hc G hST y)) =
    Bounded.toKRC hc G U (Bounded.baseChange hc G (hST.trans hTU) y)
  rw [baseChange_baseChange]

theorem baseChangeKRC_refl (x : Bounded.KRCD hc G S) :
    Bounded.baseChangeKRC hc G (subset_refl S) x = x := by
  obtain ⟨y, rfl⟩ := Bounded.dehom_surjective _ x
  show Bounded.toKRC hc G S (Bounded.baseChange hc G (subset_refl S) y) = Bounded.toKRC hc G S y
  rw [baseChange_refl]

/-- Two base changes along different proofs of the same inclusion agree. -/
theorem baseChangeKRC_congr (h h' : S ⊆ T) (x : Bounded.KRCD hc G S) :
    Bounded.baseChangeKRC hc G h x = Bounded.baseChangeKRC hc G h' x := rfl

/-- Equalities after base change pass to larger bases. -/
theorem baseChangeKRC_eq_of_eq {S₁ S₂ : Set M} (h₁ : S₁ ⊆ T) (h₂ : S₂ ⊆ T) (hTU : T ⊆ U)
    {x : Bounded.KRCD hc G S₁} {y : Bounded.KRCD hc G S₂}
    (h : Bounded.baseChangeKRC hc G h₁ x = Bounded.baseChangeKRC hc G h₂ y) :
    Bounded.baseChangeKRC hc G (h₁.trans hTU) x = Bounded.baseChangeKRC hc G (h₂.trans hTU) y := by
  rw [← baseChangeKRC_baseChangeKRC hc G h₁ hTU, ← baseChangeKRC_baseChangeKRC hc G h₂ hTU, h]

/-- An equality after base change to `U` descends to `T ⊆ U` when every element of `U` is
definable over `T`. -/
theorem baseChangeKRC_eq_of_definable {S₁ S₂ : Set M} (h₁ : S₁ ⊆ T) (h₂ : S₂ ⊆ T) (hTU : T ⊆ U)
    (hP : ∀ b ∈ U, T.Definable₁ LRV {b})
    {x : Bounded.KRCD hc G S₁} {y : Bounded.KRCD hc G S₂}
    (h : Bounded.baseChangeKRC hc G (h₁.trans hTU) x = Bounded.baseChangeKRC hc G (h₂.trans hTU) y) :
    Bounded.baseChangeKRC hc G h₁ x = Bounded.baseChangeKRC hc G h₂ y := by
  apply Bounded.baseChangeKRC_injective_of_definable hP G hc hTU
  rw [baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC, h]

end BaseChange

/-! ### Fibres, values and integrals under base change -/

section Values

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S T : Set M}

theorem adjoinPt_mono (hST : S ⊆ T) {n : ℕ} (a : Fin n → VF M) : Bounded.adjoinPt S a ⊆ Bounded.adjoinPt T a :=
  Set.union_subset_union_left _ hST

theorem fibreObject_extObj (hST : S ⊆ T) {n k : ℕ} (X : VFObject (M := M) S (n + k)) (a : Fin n → VF M) :
    Bounded.fibreObject (Bounded.extObj hST X) a =
      Bounded.extObj (adjoinPt_mono hST a) (Bounded.fibreObject X a) :=
  Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem valueAt_extObj (hST : S ⊆ T) {n k : ℕ} (X : VFObject (M := M) S (n + k)) (a : Fin n → VF M) :
    Bounded.valueAt hc G (Bounded.extObj hST X) a =
      Bounded.baseChangeKRC hc G (adjoinPt_mono hST a) (Bounded.valueAt hc G X a) := by
  show Bounded.toKRC hc G _ (Bounded.cls hc (Bounded.fibreObject (Bounded.extObj hST X) a)) =
    Bounded.toKRC hc G _ (Bounded.baseChange hc G (adjoinPt_mono hST a)
      (Bounded.cls hc (Bounded.fibreObject X a)))
  rw [Bounded.baseChange_cls, fibreObject_extObj]

theorem integral_extObj (hST : S ⊆ T) {n k : ℕ} (X : VFObject (M := M) S (n + k)) :
    Bounded.integral hc G (n := n) (k := k) (Bounded.extObj hST X) =
      Bounded.baseChangeKRC hc G hST (Bounded.integral hc G (n := n) (k := k) X) := by
  show Bounded.toKRC hc G _ (Bounded.cls hc (Bounded.extObj hST X)) =
    Bounded.toKRC hc G _ (Bounded.baseChange hc G hST (Bounded.cls hc X))
  rw [Bounded.baseChange_cls]

variable {n : ℕ}

/-- The base change of a term. -/
def bcHom (hST : S ⊆ T) (X : Bounded.HomRep (M := M) S n) : Bounded.HomRep (M := M) T n :=
  ⟨X.1, Bounded.extObj hST X.2⟩

/-- The base change of a representative. -/
def bcRep (hST : S ⊆ T) (R : Bounded.Rep (M := M) S n) : Bounded.Rep (M := M) T n :=
  ⟨R.pos.map (bcHom hST), R.neg.map (bcHom hST)⟩

theorem bcRep_value (hST : S ⊆ T) (R : Bounded.Rep (M := M) S n) (a : Fin n → VF M) :
    (bcRep hST R).value hc G a = Bounded.baseChangeKRC hc G (adjoinPt_mono hST a) (R.value hc G a) := by
  have e : ∀ L : List (Bounded.HomRep (M := M) S n),
      ((L.map (bcHom hST)).map fun X => Bounded.valueAt hc G X.2 a).sum =
        Bounded.baseChangeKRC hc G (adjoinPt_mono hST a) (L.map fun X => Bounded.valueAt hc G X.2 a).sum := by
    intro L
    rw [map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => valueAt_extObj hc G hST X.2 a))
  show ((R.pos.map (bcHom hST)).map fun X => Bounded.valueAt hc G X.2 a).sum -
      ((R.neg.map (bcHom hST)).map fun X => Bounded.valueAt hc G X.2 a).sum = _
  rw [e, e, ← map_sub]
  rfl

theorem bcRep_integral (hST : S ⊆ T) (R : Bounded.Rep (M := M) S n) :
    (bcRep hST R).integral hc G = Bounded.baseChangeKRC hc G hST (R.integral hc G) := by
  have e : ∀ L : List (Bounded.HomRep (M := M) S n),
      ((L.map (bcHom hST)).map fun X => Bounded.integral hc G X.2).sum =
        Bounded.baseChangeKRC hc G hST (L.map fun X => Bounded.integral hc G X.2).sum := by
    intro L
    rw [map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => integral_extObj hc G hST X.2))
  show ((R.pos.map (bcHom hST)).map fun X => Bounded.integral hc G X.2).sum -
      ((R.neg.map (bcHom hST)).map fun X => Bounded.integral hc G X.2).sum = _
  rw [e, e, ← map_sub]
  rfl

/-- **The base change of a function** along `S ⊆ T`. -/
def bcFn (hST : S ⊆ T) (f : Bounded.Fn hc G S n) : Bounded.Fn hc G T n :=
  Quotient.map (bcRep hST) (fun R R' h a => by
    show (bcRep hST R).value hc G a = (bcRep hST R').value hc G a
    rw [bcRep_value, bcRep_value, h a]) f

theorem bcFn_value (hST : S ⊆ T) (f : Bounded.Fn hc G S n) (a : Fin n → VF M) :
    Bounded.Fn.value hc G (bcFn hc G hST f) a =
      Bounded.baseChangeKRC hc G (adjoinPt_mono hST a) (Bounded.Fn.value hc G f a) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact bcRep_value hc G hST R a

theorem bcFn_add (hST : S ⊆ T) (f g : Bounded.Fn hc G S n) : bcFn hc G hST (f + g) = bcFn hc G hST f + bcFn hc G hST g :=
  Bounded.Fn.ext hc G fun a => by
    rw [bcFn_value, Bounded.Fn.value_add, Bounded.Fn.value_add, bcFn_value, bcFn_value, map_add]

end Values

/-! ### Over settings -/

section Settings

variable (S T : Setting M) {n m : ℕ}

local notation "G" => ModelValueGroup M

/-- **The base change of a function** from a setting `S` to a setting `T` with a larger base. -/
def funBc (hST : (S.C.base : Set M) ⊆ T.C.base) (f : S.Fun n) : T.Fun n :=
  bcFn S.hc G hST f

variable {S T}

theorem funBc_value (hST : (S.C.base : Set M) ⊆ T.C.base) (f : S.Fun n) (a : Fin n → VF M) :
    Setting.Fun.value T (funBc S T hST f) a =
      Bounded.baseChangeKRC S.hc G (adjoinPt_mono hST a) (Setting.Fun.value S f a) :=
  bcFn_value S.hc G hST f a

theorem funBc_integral (hST : (S.C.base : Set M) ⊆ T.C.base) (f : S.Fun n) :
    Setting.Fun.integral T (funBc S T hST f) =
      Bounded.baseChangeKRC S.hc G hST (Setting.Fun.integral S f) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact bcRep_integral S.hc G hST R

theorem funBc_add (hST : (S.C.base : Set M) ⊆ T.C.base) (f g : S.Fun n) :
    funBc S T hST (f + g) = funBc S T hST f + funBc S T hST g :=
  bcFn_add S.hc G hST f g

/-! ### Monotonicity of the bases `S⟨a⟩` -/

variable (S)

theorem extendVF_base_eq {p : ℕ} (a : Fin p → VF M) :
    ((S.extendVF a).C.base : Set M) = (S.extendedBase (Set.range fun j => (a j).val) ∅).real := rfl

/-- The bases `S⟨a⟩` grow with the set of coordinates of `a`. -/
theorem extendVF_mono {p q : ℕ} (a : Fin p → VF M) (b : Fin q → VF M)
    (h : ∀ j, ∃ i, a j = b i) :
    ((S.extendVF a).C.base : Set M) ⊆ ((S.extendVF b).C.base : Set M) := by
  rw [extendVF_base_eq, extendVF_base_eq]
  refine (closureBase_mono (M := M)
    (B := ⟨S.base.real ∪ Set.range (fun j => (a j).val), S.base.gamma ∪ ∅⟩)
    (C := ⟨S.base.real ∪ Set.range (fun j => (b j).val), S.base.gamma ∪ ∅⟩) ?_ (fun _ h => h)).1
  rintro x (hx | ⟨j, rfl⟩)
  · exact Or.inl hx
  · obtain ⟨i, hi⟩ := h j
    exact Or.inr ⟨i, by simp [hi]⟩

theorem extendVF_mono_left {p q : ℕ} (a : Fin p → VF M) (b : Fin q → VF M) :
    ((S.extendVF a).C.base : Set M) ⊆ ((S.extendVF (Fin.append a b)).C.base : Set M) :=
  (extendVF_mono S) a _ (fun j => ⟨Fin.castAdd q j, by rw [Fin.append_left]⟩)

theorem extendVF_mono_right {p q : ℕ} (a : Fin p → VF M) (b : Fin q → VF M) :
    ((S.extendVF b).C.base : Set M) ⊆ ((S.extendVF (Fin.append a b)).C.base : Set M) :=
  (extendVF_mono S) b _ (fun j => ⟨Fin.natAdd p j, by rw [Fin.append_right]⟩)

/-- The base `S ∪ {a} ∪ {b}`, for tuples of any lengths. -/
def jointBase {p q : ℕ} (a : Fin p → VF M) (b : Fin q → VF M) : Set M :=
  Bounded.adjoinPt (S.C.base : Set M) a ∪ Bounded.adjoinPt (S.C.base : Set M) b

theorem jointBase_left {p q : ℕ} (a : Fin p → VF M) (b : Fin q → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) a ⊆ (jointBase S) a b := Set.subset_union_left

theorem jointBase_right {p q : ℕ} (a : Fin p → VF M) (b : Fin q → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) b ⊆ (jointBase S) a b := Set.subset_union_right

theorem adjoinPt_append {p q : ℕ} (a : Fin p → VF M) (b : Fin q → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) (Fin.append a b) = (jointBase S) a b := by
  ext x
  constructor
  · rintro (hx | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩)
      · exact Or.inr (Or.inr ⟨j, by simp [vfValues, Fin.append_right]⟩)
  · rintro ((hx | ⟨j, rfl⟩) | (hx | ⟨j, rfl⟩))
    · exact Or.inl hx
    · exact Or.inr ⟨Fin.castAdd q j, by simp [vfValues, Fin.append_left]⟩
    · exact Or.inl hx
    · exact Or.inr ⟨Fin.natAdd p j, by simp [vfValues, Fin.append_right]⟩

/-- The joint base lies in the base of the reduced setting at `(a, b)`. -/
theorem jointBase_subset {p q : ℕ} (a : Fin p → VF M) (b : Fin q → VF M) :
    (jointBase S) a b ⊆ ((S.reduce.extendVF (Fin.append a b)).C.base : Set M) := by
  rw [← adjoinPt_append]
  exact S.reduce.adjoinPt_subset_extendVF (Fin.append a b)

/-- Every element of the base of the reduced setting at `(a, b)` is definable over the joint base. -/
theorem jointBase_definable {p q : ℕ} (a : Fin p → VF M) (b : Fin q → VF M) :
    ∀ c ∈ ((S.reduce.extendVF (Fin.append a b)).C.base : Set M), ((jointBase S) a b).Definable₁ LRV {c} := by
  intro c hc
  have h := S.extendVF_definable (Fin.append a b) c hc
  rwa [adjoinPt_append] at h

/-! ### Partial integrals at two points -/

/-- **Partial integrals at two points.** If `F` has the same values at `(a, y)` and `(a', y)` for every
`y` (over `S ∪ {a, y} ∪ {a', y}`), then the partial integral of `F` has the same value at `a` and at
`a'`, over `S ∪ {a} ∪ {a'}`. -/
theorem pint_value_agree (F : S.Fun (n + m)) (a a' : Fin n → VF M)
    (h : ∀ y : Fin m → VF M,
      Bounded.baseChangeKRC S.hc G ((jointBase_left S) (Fin.append a y) (Fin.append a' y))
          (Setting.Fun.value S F (Fin.append a y)) =
        Bounded.baseChangeKRC S.hc G ((jointBase_right S) (Fin.append a y) (Fin.append a' y))
          (Setting.Fun.value S F (Fin.append a' y))) :
    Bounded.baseChangeKRC S.hc G ((jointBase_left S) a a') (Setting.Fun.value S (Setting.Fun.pint S F) a) =
      Bounded.baseChangeKRC S.hc G ((jointBase_right S) a a')
        (Setting.Fun.value S (Setting.Fun.pint S F) a') := by
  set S₀ := S.reduce with hS₀
  set T₀ := S₀.extendVF (Fin.append a a') with hT₀
  have hTa : ((S₀.extendVF a).C.base : Set M) ⊆ (T₀.C.base : Set M) := (extendVF_mono_left S₀) a a'
  have hTa' : ((S₀.extendVF a').C.base : Set M) ⊆ (T₀.C.base : Set M) := (extendVF_mono_right S₀) a a'
  -- the two slices, moved to the base of `S⟨a, a'⟩`, are equal
  have hsl : funBc (S₀.extendVF a) T₀ hTa (Setting.Fun.slice S₀ a F) =
      funBc (S₀.extendVF a') T₀ hTa' (Setting.Fun.slice S₀ a' F) := by
    refine Setting.Fun.ext fun y => ?_
    rw [funBc_value, funBc_value, Setting.Fun.slice_value, Setting.Fun.slice_value,
      baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
    have hj : (jointBase S) (Fin.append a y) (Fin.append a' y) ⊆ Bounded.adjoinPt (T₀.C.base : Set M) y := by
      rintro x ((hx | ⟨i, rfl⟩) | (hx | ⟨i, rfl⟩))
      · exact Or.inl (((jointBase_subset S) a a') (Or.inl (Or.inl hx)))
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · refine Or.inl (((jointBase_subset S) a a') (Or.inl (Or.inr ⟨j, ?_⟩)))
          simp [vfValues, Fin.append_left]
        · exact Or.inr ⟨j, by simp [vfValues, Fin.append_right]⟩
      · exact Or.inl (((jointBase_subset S) a a') (Or.inl (Or.inl hx)))
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · refine Or.inl (((jointBase_subset S) a a') (Or.inr (Or.inr ⟨j, ?_⟩)))
          simp [vfValues, Fin.append_left]
        · exact Or.inr ⟨j, by simp [vfValues, Fin.append_right]⟩
    have h' := baseChangeKRC_eq_of_eq S.hc G _ _ hj (h y)
    exact h'
  -- the two partial integrals, moved to the base of `S⟨a, a'⟩`
  have ea := congrArg (Bounded.baseChangeKRC S.hc G hTa) (Setting.Fun.pint_value (S := S₀) a F)
  have ea' := congrArg (Bounded.baseChangeKRC S.hc G hTa') (Setting.Fun.pint_value (S := S₀) a' F)
  rw [← funBc_integral, baseChangeKRC_baseChangeKRC] at ea ea'
  rw [hsl] at ea
  have key := ea.trans ea'.symm
  refine baseChangeKRC_eq_of_definable S.hc G ((jointBase_left S) a a') ((jointBase_right S) a a')
    ((jointBase_subset S) a a') ((jointBase_definable S) a a') ?_
  exact key

end Settings

end FourierSection3.Bdd
