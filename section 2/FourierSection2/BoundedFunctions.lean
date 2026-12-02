import FourierSection2.BoundedRing

/-!
# Bounded families, their values and their integrals (part 3)

Integrals exist only for families whose union is an object of `μ_Γ VF^⋄`:
functions with bounded support, locally constant at a radius that is definable uniformly.

A **homogeneous representative of degree `k` on `VFⁿ`** is an object `X` of `μ_Γ VF^⋄[n + k]`
over `S` (`HomRep`); it is a representative on `A ⊆ VFⁿ` when the first `n` coordinates of its
points lie in `A`. For a point `a ∈ VFⁿ`, the fibre `X_a = {(y, t) | ((a, y), t) ∈ X}`, with the
restricted form, is an object of `μ_Γ VF^⋄[k]` over the set of parameters `S ∪ {a₁, …, aₙ}`
(`adjoinPt`; the base of the setting `S⟨a⟩` is its definable closure) (`fibreObject`). The
**value** of `X` at `a` is the class of `X_a` in `KRC^⋄_a` (`valueAt`); the **integral** of `X` is
the class of `X` in `KRC^⋄` (`integral`), the form of `VFⁿ` being `0`. A **representative** is a
finite formal sum with signs (`Rep`), and `Fn` is the set of representatives up to equality of
values at every point (`Rep.Equivalent`).

Proved here, for representatives:

* `integral_iso`: change of variables for the morphisms of `μ_Γ VF^⋄`;
* `valueAt_eq_integral_fibre`, `integral_assoc`: the Fubini identities. The partial integral of
  `X` over the last `m` of `n + m` variables is `X` itself, read as a representative of degree
  `m + k` on `VFⁿ`: its value at `a` is the integral of the fibre `X_a`, and its integral is the
  integral of `X`;
* `Fn.value`: the value of a class is well defined.

**Lemma A** (`LemmaA`): equivalent representatives have the same integral. Here it is a statement,
and `Fn.integral` takes it as an explicit hypothesis. It is proved for the base of every setting in
`BoundedLemmaAFull` (`Setting.lemmaA`), which gives `Setting.fnIntegral` without a hypothesis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The set of parameters `S ∪ {a₁, …, aₙ}`; the base of the setting `S⟨a⟩` is its definable closure. -/
def adjoinPt (S : Set M) {n : ℕ} (a : Fin n → VF M) : Set M := S ∪ Set.range (vfValues a)

theorem subset_adjoinPt (S : Set M) {n : ℕ} (a : Fin n → VF M) : S ⊆ adjoinPt S a :=
  Set.subset_union_left

/-! ### Fibres of an object over a `VF`-point -/

section Fibre

variable {S : Set M} {n k r : ℕ}

/-- The real codes of `(y, t) ↦ ((a, y), t)`. -/
def appendCodes (a : Fin n → VF M) (z : Fin k ⊕ Fin r → M) : Fin (n + k) ⊕ Fin r → M :=
  Sum.elim (Fin.append (vfValues a) (z ∘ Sum.inl)) (z ∘ Sum.inr)

omit [M ⊨ Axioms.ACVF] in
theorem appendCodes_definable (a : Fin n → VF M) :
    (adjoinPt S a).DefinableMap LRV (appendCodes (k := k) (r := r) a) := by
  rintro (i | i)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have he : (fun z : Fin k ⊕ Fin r → M => appendCodes a z (.inl (Fin.castAdd k j))) =
          fun _ => (a j).val := by
        funext z
        simp [appendCodes, vfValues]
      rw [he]
      exact LRV.definableFun_const _ (Or.inr ⟨j, rfl⟩)
    · have he : (fun z : Fin k ⊕ Fin r → M => appendCodes a z (.inl (Fin.natAdd n j))) =
          fun z => z (.inl j) := by
        funext z
        simp [appendCodes]
      rw [he]
      exact Set.DefinableFun.proj LRV
  · exact Set.DefinableFun.proj LRV

omit [M ⊨ Axioms.ACVF] in
theorem appendCodes_mixedValues (a : Fin n → VF M) (p : Mixed M k r) :
    appendCodes a (mixedValues p) = mixedValues ((Fin.append a p.1, p.2) : Mixed M (n + k) r) := by
  funext i
  rcases i with i | i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [appendCodes, mixedValues, vfValues]
    · simp [appendCodes, mixedValues, vfValues]
  · rfl

omit [M ⊨ Axioms.ACVF] in
theorem appendCodes_decode (a : Fin n → VF M) (c : (rawMixedSpace (M := M) k r).domain) :
    appendCodes a c.val = mixedValues
      ((Fin.append a ((rawMixedSpace (M := M) k r).decode c).1,
        ((rawMixedSpace (M := M) k r).decode c).2) : Mixed M (n + k) r) := by
  rw [← appendCodes_mixedValues, mixedValues_decode]

/-- The definable map `(y, t) ↦ ((a, y), t)` over `S⟨a⟩`. -/
def appendMap (a : Fin n → VF M) :
    Map (DefSet.univ (rawMixedSpace (M := M) k r) (adjoinPt S a))
      (DefSet.univ (rawMixedSpace (M := M) (n + k) r) (adjoinPt S a)) :=
  Map.ofCodes _ (fun p : Mixed M k r => ((Fin.append a p.1, p.2) : Mixed M (n + k) r))
    (appendCodes a) (appendCodes_definable a)
    (fun c => (appendCodes_decode a c) ▸ mixedValues_mem_domain _)
    (fun c => mixedValues_injective ((mixedValues_decode _).trans (appendCodes_decode a c)))

/-- The fibre `X_a = {(y, t) | ((a, y), t) ∈ X}`, over `S⟨a⟩`. -/
def fibreSet (X : DefSet (rawMixedSpace (M := M) (n + k) r) S) (a : Fin n → VF M) :
    DefSet (rawMixedSpace (M := M) k r) (adjoinPt S a) where
  carrier := {p | ((Fin.append a p.1, p.2) : Mixed M (n + k) r) ∈ X.carrier}
  definable := by
    have h := (appendMap (k := k) (r := r) a).definable_preimage
      (X.definable.mono _ (subset_adjoinPt S a))
    convert h using 1
    ext p
    constructor
    · intro hp
      exact ⟨⟨p, Set.mem_univ _⟩, rfl, hp⟩
    · rintro ⟨q, rfl, hq⟩
      exact hq

/-- The point of `X` over a point of the fibre, as a definable map over `S⟨a⟩`. -/
def fibreLift (X : DefSet (rawMixedSpace (M := M) (n + k) r) S) (a : Fin n → VF M) :
    Map (fibreSet X a) (extendDefSetBase (subset_adjoinPt S a) X) :=
  ((appendMap (k := k) (r := r) a).comp (Map.inclusion (fun _ _ => Set.mem_univ _))).corestrict
    (fun q => q.property)

theorem congruent_append {α : Fin (n + k) → Gamma M} (a : Fin n → VF M) {x y : Fin k → VF M}
    (h : Congruent (α ∘ Fin.natAdd n) x y) :
    Congruent α (Fin.append a x) (Fin.append a y) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using
      DiamondIntegral.Section6.Congruent.refl α (Fin.append a x) (Fin.castAdd k j)
  · simpa only [Fin.append_right, Function.comp_apply] using h j

theorem fibre_proper {X : DefSet (rawMixedSpace (M := M) (n + k) r) S}
    (hX : ProperInvariant S X.carrier) (a : Fin n → VF M) :
    ProperInvariant (adjoinPt S a) (fibreSet X a).carrier := by
  obtain ⟨γ, hγ⟩ := hX.vfBounded
  obtain ⟨δ, hδ⟩ := hX.rvBounded
  refine ⟨(fibreSet X a).definable, ⟨γ, fun p hp i => ?_⟩, ⟨δ, fun p hp i => hδ _ hp i⟩, fun t => ?_⟩
  · have h := hγ _ hp (Fin.natAdd n i)
    simpa only [Fin.append_right] using h
  · obtain ⟨α, hα, hinv⟩ := hX.radii t
    refine ⟨α ∘ Fin.natAdd n, fun i => (hα (Fin.natAdd n i)).mono
      (Set.union_subset_union_left _ (subset_adjoinPt S a)), fun x y hxy => ?_⟩
    exact hinv _ _ (congruent_append a hxy)

/-- **The fibre object** `X_a ∈ μ_Γ VF^⋄[k]` over `S⟨a⟩`, with the restricted form. -/
def fibreObject (X : VFObject (M := M) S (n + k)) (a : Fin n → VF M) :
    VFObject (M := M) (adjoinPt S a) k where
  labels := X.labels
  carrier := fibreSet X.carrier a
  form := (extendMapBase (subset_adjoinPt S a) X.form).comp (fibreLift X.carrier a)
  proper := fibre_proper X.proper a
  formCovariant t := by
    obtain ⟨α, hα, hcov⟩ := X.formCovariant t
    exact ⟨α ∘ Fin.natAdd n, fun i => (hα (Fin.natAdd n i)).mono
      (Set.union_subset_union_left _ (subset_adjoinPt S a)),
      fun x y hx hy hxy => hcov _ _ hx hy (congruent_append a hxy)⟩
  finiteRV y := X.finiteRV (Fin.append a y)

end Fibre

/-! ### Values and integrals of representatives -/

section Values

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n k : ℕ}

/-- **The value** of the representative `X` at `a`: the class of `X_a` in `KRC^⋄_a`. -/
def valueAt (X : VFObject (M := M) S (n + k)) (a : Fin n → VF M) : KRCD hc G (adjoinPt S a) :=
  toKRC hc G _ (cls hc (fibreObject X a))

/-- **The integral** of the representative `X`: the class of `X` in `KRC^⋄`. -/
def integral (X : VFObject (M := M) S (n + k)) : KRCD hc G S := toKRC hc G S (cls hc X)

/-- **Change of variables** for the morphisms of `μ_Γ VF^⋄`: isomorphic representatives have the
same integral. -/
theorem integral_iso {X Y : VFObject (M := M) S (n + k)} (h : Isomorphic G X Y) :
    integral hc G X = integral hc G Y := by
  rw [integral, integral, cls, cls, ringClass_iso G hc _ h]

end Values

/-! ### The Fubini identities for a representative -/

section Fubini

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n m k : ℕ}

/-- **Fubini, pointwise.** The value at `a ∈ VFⁿ` of `X`, read as a representative of degree
`m + k` on `VFⁿ`, is the integral over `VFᵐ` of the fibre `X_a`, a representative of degree `k`
over `S⟨a⟩`. -/
theorem valueAt_eq_integral_fibre (X : VFObject (M := M) S (n + (m + k))) (a : Fin n → VF M) :
    valueAt hc G (k := m + k) X a = integral hc G (n := m) (k := k) (fibreObject X a) := rfl

/-- **Fubini, total.** The integral of `X` as a representative of degree `k` on `VFⁿ⁺ᵐ` is its
integral as a representative of degree `m + k` on `VFⁿ`. -/
theorem integral_assoc (X : VFObject (M := M) S (n + m + k)) :
    integral hc G (n := n) (k := m + k) (Nat.add_assoc n m k ▸ X) =
      integral hc G (n := n + m) (k := k) X := by
  rw [integral, integral, cls, cls, ringClass_cast]

end Fubini

/-! ### Representatives and functions -/

section Representatives

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- A homogeneous representative on `VFⁿ` over `S`: a degree `k` and an object of
`μ_Γ VF^⋄[n + k]`. -/
abbrev HomRep (S : Set M) (n : ℕ) := Σ k, VFObject (M := M) S (n + k)

/-- A representative: a finite formal sum of homogeneous representatives with signs. -/
structure Rep (S : Set M) (n : ℕ) where
  pos : List (HomRep (M := M) S n)
  neg : List (HomRep (M := M) S n)

variable {S : Set M} {n : ℕ}

/-- The value of a representative at a point. -/
def Rep.value (R : Rep (M := M) S n) (a : Fin n → VF M) : KRCD hc G (adjoinPt S a) :=
  (R.pos.map fun X => valueAt hc G X.2 a).sum - (R.neg.map fun X => valueAt hc G X.2 a).sum

/-- The integral of a representative. -/
def Rep.integral (R : Rep (M := M) S n) : KRCD hc G S :=
  (R.pos.map fun X => Bounded.integral hc G X.2).sum - (R.neg.map fun X => Bounded.integral hc G X.2).sum

/-- Two representatives are equivalent when they have the same value at every point. -/
def Rep.Equivalent (R R' : Rep (M := M) S n) : Prop := ∀ a, R.value hc G a = R'.value hc G a

theorem Rep.equivalent_equivalence : Equivalence (Rep.Equivalent hc G (S := S) (n := n)) :=
  ⟨fun _ _ => rfl, fun h a => (h a).symm, fun h h' a => (h a).trans (h' a)⟩

/-- The setoid of pointwise equality of values. -/
def repSetoid (S : Set M) (n : ℕ) : Setoid (Rep (M := M) S n) :=
  ⟨Rep.Equivalent hc G, Rep.equivalent_equivalence hc G⟩

/-- **`fn(VFⁿ, KRC^⋄)`** for bounded, locally constant families: representatives up to equality
of values. -/
def Fn (S : Set M) (n : ℕ) : Type := Quotient (repSetoid hc G S n)

/-- The value of a function at a point, in `KRC^⋄_a`. -/
def Fn.value (f : Fn hc G S n) (a : Fin n → VF M) : KRCD hc G (adjoinPt S a) :=
  Quotient.liftOn f (fun R => R.value hc G a) (fun _ _ h => h a)

@[simp] theorem Fn.value_mk (R : Rep (M := M) S n) (a : Fin n → VF M) :
    Fn.value hc G (Quotient.mk (repSetoid hc G S n) R) a = R.value hc G a := rfl

theorem Fn.ext {f g : Fn hc G S n} (h : ∀ a, Fn.value hc G f a = Fn.value hc G g a) : f = g := by
  induction f using Quotient.inductionOn with | _ R => ?_
  induction g using Quotient.inductionOn with | _ R' => ?_
  exact Quotient.sound h

/-- **Lemma A** for bounded, locally constant families: equivalent representatives have the same
integral. This is the statement; it is proved for the base of every setting as `Setting.lemmaA`
(module `BoundedLemmaAFull`). -/
def LemmaA (S : Set M) (n : ℕ) : Prop :=
  ∀ R R' : Rep (M := M) S n, R.Equivalent hc G R' → R.integral hc G = R'.integral hc G

/-- The integral of a function, given Lemma A (see `Setting.fnIntegral` for the base of a setting). -/
def Fn.integral (hA : LemmaA hc G S n) (f : Fn hc G S n) : KRCD hc G S :=
  Quotient.liftOn f (fun R => R.integral hc G) (fun R R' h => hA R R' h)

end Representatives

/-! ### The additive group of functions -/

section Additive

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n : ℕ}

/-- The sum of two representatives. -/
def Rep.add (R R' : Rep (M := M) S n) : Rep (M := M) S n := ⟨R.pos ++ R'.pos, R.neg ++ R'.neg⟩

/-- The opposite of a representative. -/
def Rep.opp (R : Rep (M := M) S n) : Rep (M := M) S n := ⟨R.neg, R.pos⟩

/-- The zero representative. -/
def Rep.zero : Rep (M := M) S n := ⟨[], []⟩

theorem Rep.value_add (R R' : Rep (M := M) S n) (a : Fin n → VF M) :
    (R.add R').value hc G a = R.value hc G a + R'.value hc G a := by
  simp only [Rep.value, Rep.add, List.map_append, List.sum_append]
  abel

theorem Rep.value_neg (R : Rep (M := M) S n) (a : Fin n → VF M) :
    R.opp.value hc G a = -R.value hc G a := by
  simp only [Rep.value, Rep.opp, neg_sub]

theorem Rep.value_zero (a : Fin n → VF M) : (Rep.zero (M := M) (S := S) (n := n)).value hc G a = 0 := by
  simp only [Rep.value, Rep.zero, List.map_nil, List.sum_nil, sub_self]

theorem Rep.integral_add (R R' : Rep (M := M) S n) :
    (R.add R').integral hc G = R.integral hc G + R'.integral hc G := by
  simp only [Rep.integral, Rep.add, List.map_append, List.sum_append]
  abel

theorem Rep.integral_neg (R : Rep (M := M) S n) : R.opp.integral hc G = -R.integral hc G := by
  simp only [Rep.integral, Rep.opp, neg_sub]

instance : Add (Fn hc G S n) :=
  ⟨Quotient.map₂ Rep.add (fun R₁ R₂ h R₁' R₂' h' a => by
    rw [Rep.value_add, Rep.value_add, h a, h' a])⟩

instance : Neg (Fn hc G S n) :=
  ⟨Quotient.map Rep.opp (fun R R' h a => by rw [Rep.value_neg, Rep.value_neg, h a])⟩

instance : Zero (Fn hc G S n) := ⟨Quotient.mk _ Rep.zero⟩

theorem Fn.value_add (f g : Fn hc G S n) (a : Fin n → VF M) :
    Fn.value hc G (f + g) a = Fn.value hc G f a + Fn.value hc G g a := by
  induction f using Quotient.inductionOn with | _ R => ?_
  induction g using Quotient.inductionOn with | _ R' => ?_
  exact Rep.value_add hc G R R' a

theorem Fn.value_neg (f : Fn hc G S n) (a : Fin n → VF M) :
    Fn.value hc G (-f) a = -Fn.value hc G f a := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact Rep.value_neg hc G R a

theorem Fn.value_zero (a : Fin n → VF M) : Fn.value hc G (0 : Fn hc G S n) a = 0 :=
  Rep.value_zero hc G a

/-- **`fn` is an abelian group** under the pointwise operations. -/
instance : AddCommGroup (Fn hc G S n) :=
  { AddGroup.ofLeftAxioms
      (fun f g h => Fn.ext hc G fun a => by simp only [Fn.value_add, add_assoc])
      (fun f => Fn.ext hc G fun a => by simp only [Fn.value_add, Fn.value_zero, zero_add])
      (fun f => Fn.ext hc G fun a => by
        simp only [Fn.value_add, Fn.value_neg, Fn.value_zero, neg_add_cancel]) with
    add_comm := fun f g => Fn.ext hc G fun a => by simp only [Fn.value_add, add_comm] }

/-- Assuming Lemma A, the integral is additive. -/
theorem Fn.integral_add (hA : LemmaA hc G S n) (f g : Fn hc G S n) :
    Fn.integral hc G hA (f + g) = Fn.integral hc G hA f + Fn.integral hc G hA g := by
  induction f using Quotient.inductionOn with | _ R => ?_
  induction g using Quotient.inductionOn with | _ R' => ?_
  exact Rep.integral_add hc G R R'

end Additive

end FourierSection2.Bounded
