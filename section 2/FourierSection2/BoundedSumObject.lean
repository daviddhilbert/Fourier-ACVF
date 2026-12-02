import FourierSection2.BoundedTaggedUnion
import FourierSection2.BoundedFunctions
import FourierSection2.BoundedPermutations
import «section 7».LiftProducts

/-!
# The sum of two objects of `μ_Γ VF^⋄[n]` (Lemma A, general representatives)

`sumObj A B`: the tagged union of `A` and `B` on the labels. Its labels are those of `A`, those of
`B` and one tag; a point of `A` gets the constant `rv 1` in the labels of `B` and in the tag, a
point of `B` gets `rv 1` in the labels of `A` and `rv (-1)` in the tag. The `VF`-coordinates are
not changed.

* `cls_sumObj : [sumObj A B] = [A] + [B]` in the graded ring.
* `fibreObject_sumObj`: the fibre of the sum is the sum of the fibres.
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
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondGroupoid
open DiamondIntegral.Section7.LiftProducts

namespace FourierSection2.Bounded

namespace SumObj

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Set M} {n r R : ℕ}
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-! ### Relabelling a set in `VFⁿ × RVʳ` -/

section Lab

variable (ι : Fin R → Option (Fin r)) (c : Fin R → RVInfinity M)

/-- The new labels, on codes. -/
def labCodes (z : Fin n ⊕ Fin r → M) : Fin n ⊕ Fin R → M :=
  Sum.elim (fun i => z (.inl i)) (fun j => (ι j).elim (c j).val (fun i => z (.inr i)))

omit hM in
theorem labCodes_definable (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin n ⊕ Fin r → M => (c j).val)) :
    S.DefinableMap LRV (labCodes (n := n) ι c) := by
  rintro (i | j)
  · exact Set.DefinableFun.proj LRV
  · rcases hj : ι j with _ | i
    · have he : (fun z : Fin n ⊕ Fin r → M => labCodes ι c z (.inr j)) = fun _ => (c j).val := by
        funext z
        simp [labCodes, hj]
      rw [he]
      exact hcS j
    · have he : (fun z : Fin n ⊕ Fin r → M => labCodes ι c z (.inr j)) = fun z => z (.inr i) := by
        funext z
        simp [labCodes, hj]
      rw [he]
      exact Set.DefinableFun.proj LRV

omit hM in
theorem labCodes_mixedValues (p : Mixed M n r) :
    labCodes ι c (mixedValues p) = mixedValues ((p.1, labFun ι c p.2) : Mixed M n R) := by
  funext i
  rcases i with i | j
  · rfl
  · show (ι j).elim (c j).val (fun i => (p.2 i).val) = ((ι j).elim (c j) p.2).val
    rcases ι j with _ | i <;> rfl

omit hM in
theorem labCodes_decode (cd : (rawMixedSpace (M := M) n r).domain) :
    labCodes ι c cd.val = mixedValues
      ((((rawMixedSpace (M := M) n r).decode cd).1, labFun ι c ((rawMixedSpace (M := M) n r).decode cd).2) :
        Mixed M n R) := by
  rw [← labCodes_mixedValues, mixedValues_decode]

/-- The relabelling map. -/
def labMap (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin n ⊕ Fin r → M => (c j).val)) :
    Map (DefSet.univ (rawMixedSpace (M := M) n r) S) (DefSet.univ (rawMixedSpace (M := M) n R) S) :=
  Map.ofCodes _ (fun p : Mixed M n r => ((p.1, labFun ι c p.2) : Mixed M n R))
    (labCodes ι c) (labCodes_definable ι c hcS)
    (fun cd => (labCodes_decode ι c cd) ▸ mixedValues_mem_domain _)
    (fun cd => mixedValues_injective ((mixedValues_decode _).trans (labCodes_decode ι c cd)))

/-- The relabelled set. -/
def relabelSet (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin n ⊕ Fin r → M => (c j).val))
    (A : DefSet (rawMixedSpace (M := M) n r) S) : DefSet (rawMixedSpace (M := M) n R) S :=
  ((labMap ι c hcS).comp (Map.inclusion (fun _ _ => Set.mem_univ _ : A.carrier ⊆ Set.univ))).image

theorem mem_relabelSet (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin n ⊕ Fin r → M => (c j).val))
    (A : DefSet (rawMixedSpace (M := M) n r) S) (q : Mixed M n R) :
    q ∈ (relabelSet ι c hcS A).carrier ↔ ∃ p ∈ A.carrier, ((p.1, labFun ι c p.2) : Mixed M n R) = q := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.val, p.property, hp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

variable (κ : Fin r → Fin R) (hκ : ∀ i, ι (κ i) = some i)

include hκ in
theorem mem_relabelSet_iff (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin n ⊕ Fin r → M => (c j).val))
    (A : DefSet (rawMixedSpace (M := M) n r) S) (a : Fin n → VF M) (v : Fin R → RVInfinity M) :
    (a, v) ∈ (relabelSet ι c hcS A).carrier ↔ (a, v ∘ κ) ∈ A.carrier ∧ v = labFun ι c (v ∘ κ) := by
  rw [mem_relabelSet]
  constructor
  · rintro ⟨p, hp, he⟩
    have h1 : p.1 = a := congrArg Prod.fst he
    have h2 : labFun ι c p.2 = v := congrArg Prod.snd he
    have h3 : v ∘ κ = p.2 := by rw [← h2, labFun_comp ι c κ hκ]
    refine ⟨?_, ?_⟩
    · rw [h3, ← h1]
      exact hp
    · rw [h3, h2]
  · rintro ⟨hA, hv⟩
    exact ⟨(a, v ∘ κ), hA, Prod.ext rfl hv.symm⟩

variable (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin n ⊕ Fin r → M => (c j).val))
variable (A : DefSet (rawMixedSpace (M := M) n r) S)

/-- The form on the relabelled set. -/
def relabelForm (ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) S)) :
    Map (relabelSet ι c hcS A) (DefSet.univ (rawGammaPresentation (M := M)) S) :=
  ω.comp ((relabelMap (relabelSet ι c hcS A) id κ).corestrict
    (fun q => ((mem_relabelSet_iff ι c κ hκ hcS A q.val.1 q.val.2).mp q.property).1))

theorem relabelForm_val (ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) S)) (a : Fin n → VF M)
    (v : Fin R → RVInfinity M) (h : (a, v) ∈ (relabelSet ι c hcS A).carrier) :
    gammaMapValue (relabelForm ι c κ hκ hcS A ω) ⟨(a, v), h⟩ =
      gammaMapValue ω ⟨(a, v ∘ κ), ((mem_relabelSet_iff ι c κ hκ hcS A a v).mp h).1⟩ := rfl

include hκ in
/-- A label fibre of the relabelled set is a label fibre of the set, or empty. -/
theorem relabelSet_fibre (t : Fin R → RVInfinity M) :
    vfFibre (relabelSet ι c hcS A).carrier t = vfFibre A.carrier (t ∘ κ) ∨
      vfFibre (relabelSet ι c hcS A).carrier t = ∅ := by
  by_cases ht : t = labFun ι c (t ∘ κ)
  · left
    ext a
    exact (mem_relabelSet_iff ι c κ hκ hcS A a t).trans (and_iff_left ht)
  · right
    ext a
    exact ⟨fun ha => False.elim (ht ((mem_relabelSet_iff ι c κ hκ hcS A a t).mp ha).2), False.elim⟩

include hκ in
theorem relabelSet_vfBounded (hA : VFBounded A.carrier) : VFBounded (relabelSet ι c hcS A).carrier := by
  obtain ⟨γ, hγ⟩ := hA
  exact ⟨γ, fun p hp i => hγ _ ((mem_relabelSet_iff ι c κ hκ hcS A p.1 p.2).mp hp).1 i⟩

include hκ in
theorem relabelSet_rvBounded (hcb : ∀ j, Values.vrv (c j) = (1 : Gamma M).val)
    (hA : RVSupportDoublyBounded A.carrier) : RVSupportDoublyBounded (relabelSet ι c hcS A).carrier := by
  obtain ⟨γ, hγ⟩ := hA
  have e1 : (max γ 1)⁻¹ ≤ γ⁻¹ := inv_le_inv_iff.mpr (le_max_left _ _)
  have e2 : (max γ 1)⁻¹ ≤ (1 : Gamma M) := by
    have := inv_le_inv_iff.mpr (le_max_right γ (1 : Gamma M))
    rwa [inv_one] at this
  refine ⟨max γ 1, fun p hq j => ?_⟩
  obtain ⟨hA, hlab⟩ := (mem_relabelSet_iff ι c κ hκ hcS A p.1 p.2).mp hq
  have hq2 : p.2 j = (ι j).elim (c j) (p.2 ∘ κ) := congrFun hlab j
  rcases hj : ι j with _ | i
  · rw [hq2, hj]
    show ((max γ 1)⁻¹).val ≤ Values.vrv (c j) ∧ Values.vrv (c j) ≤ (max γ 1).val
    rw [hcb j]
    exact ⟨e2, le_max_right γ (1 : Gamma M)⟩
  · rw [hq2, hj]
    have h := hγ _ hA i
    exact ⟨(show ((max γ 1)⁻¹).val ≤ (γ⁻¹).val from e1).trans h.1,
      h.2.trans (show γ.val ≤ (max γ 1).val from le_max_left _ _)⟩

end Lab

/-! ### The index maps of the tagged union -/

section Tags

variable (r₁ r₂ : ℕ)

/-- The labels of the first summand inside the labels of the sum. -/
def ι₁ : Fin (r₁ + r₂ + 1) → Option (Fin r₁) :=
  Fin.addCases (Fin.addCases (fun i => some i) (fun _ => none)) (fun _ => none)

/-- The labels of the second summand inside the labels of the sum. -/
def ι₂ : Fin (r₁ + r₂ + 1) → Option (Fin r₂) :=
  Fin.addCases (Fin.addCases (fun _ => none) (fun i => some i)) (fun _ => none)

/-- The constants on the side of the first summand: all `rv 1`. -/
def c₁ : Fin (r₁ + r₂ + 1) → RVInfinity M := fun _ => branchTag false

/-- The constants on the side of the second summand: `rv 1`, and the tag `rv (-1)`. -/
def c₂ : Fin (r₁ + r₂ + 1) → RVInfinity M :=
  Fin.addCases (fun _ => branchTag false) (fun _ => branchTag true)

def κ₁ (i : Fin r₁) : Fin (r₁ + r₂ + 1) := Fin.castAdd 1 (Fin.castAdd r₂ i)

def κ₂ (i : Fin r₂) : Fin (r₁ + r₂ + 1) := Fin.castAdd 1 (Fin.natAdd r₁ i)

/-- The tag. -/
def tag : Fin (r₁ + r₂ + 1) := Fin.natAdd (r₁ + r₂) 0

theorem ι₁_κ (i : Fin r₁) : ι₁ r₁ r₂ (κ₁ r₁ r₂ i) = some i := by
  simp [ι₁, κ₁, Fin.addCases_left]

theorem ι₂_κ (i : Fin r₂) : ι₂ r₁ r₂ (κ₂ r₁ r₂ i) = some i := by
  simp [ι₂, κ₂, Fin.addCases_left, Fin.addCases_right]

theorem ι₁_tag : ι₁ r₁ r₂ (tag r₁ r₂) = none := by
  simp [ι₁, tag, Fin.addCases_right]

theorem ι₂_tag : ι₂ r₁ r₂ (tag r₁ r₂) = none := by
  simp [ι₂, tag, Fin.addCases_right]

theorem c₂_tag : c₂ (M := M) r₁ r₂ (tag r₁ r₂) = branchTag true := by
  simp [c₂, tag, Fin.addCases_right]

theorem c₂_value (j : Fin (r₁ + r₂ + 1)) : Values.vrv (c₂ (M := M) r₁ r₂ j) = (1 : Gamma M).val := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [c₂, Fin.addCases_left]
    exact branchTag_value false
  · simp only [c₂, Fin.addCases_right]
    exact branchTag_value true

theorem c₂_definable (S : Set M) (n : ℕ) (j : Fin (r₁ + r₂ + 1)) :
    S.DefinableFun LRV (fun _ : Fin n ⊕ Fin r₂ → M => (c₂ (M := M) r₁ r₂ j).val) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [c₂, Fin.addCases_left]
    exact branchTag_definable _ false
  · simp only [c₂, Fin.addCases_right]
    exact branchTag_definable _ true

end Tags

/-! ### Unions of proper invariant sets -/

section Union

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hc hκ hs hv in
theorem union_proper {A B : Set (Mixed M n r)} (hA : ProperInvariant S A) (hB : ProperInvariant S B) :
    ProperInvariant S (A ∪ B) := by
  obtain ⟨γ₁, h₁⟩ := hA.vfBounded
  obtain ⟨γ₂, h₂⟩ := hB.vfBounded
  obtain ⟨δ₁, d₁⟩ := hA.rvBounded
  obtain ⟨δ₂, d₂⟩ := hB.rvBounded
  have e1 : (max δ₁ δ₂)⁻¹ ≤ δ₁⁻¹ := inv_le_inv_iff.mpr (le_max_left _ _)
  have e2 : (max δ₁ δ₂)⁻¹ ≤ δ₂⁻¹ := inv_le_inv_iff.mpr (le_max_right _ _)
  refine (lemma_6_5 h00 hc hκ hs hv (A ∪ B) (Space.Definable.union _ hA.definable hB.definable)
    ⟨min γ₁ γ₂, ?_⟩ ⟨max δ₁ δ₂, ?_⟩).mpr (fun t => ?_)
  · rintro p (hp | hp) i
    · exact (show (min γ₁ γ₂).val ≤ γ₁.val from min_le_left _ _).trans (h₁ p hp i)
    · exact (show (min γ₁ γ₂).val ≤ γ₂.val from min_le_right _ _).trans (h₂ p hp i)
  · rintro p (hp | hp) i
    · exact ⟨(show ((max δ₁ δ₂)⁻¹).val ≤ (δ₁⁻¹).val from e1).trans (d₁ p hp i).1,
        (d₁ p hp i).2.trans (show δ₁.val ≤ (max δ₁ δ₂).val from le_max_left _ _)⟩
    · exact ⟨(show ((max δ₁ δ₂)⁻¹).val ≤ (δ₂⁻¹).val from e2).trans (d₂ p hp i).1,
        (d₂ p hp i).2.trans (show δ₂.val ≤ (max δ₁ δ₂).val from le_max_right _ _)⟩
  · have he : vfFibre (A ∪ B) t = vfFibre A t ∪ vfFibre B t := rfl
    rw [he]
    exact (hA.clopen_fibres hv t).union (hB.clopen_fibres hv t)

include h00 hc hκ hs hv in
theorem relabelSet_proper (ι : Fin R → Option (Fin r)) (c : Fin R → RVInfinity M) (κ' : Fin r → Fin R)
    (hκ' : ∀ i, ι (κ' i) = some i)
    (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin n ⊕ Fin r → M => (c j).val))
    (hcb : ∀ j, Values.vrv (c j) = (1 : Gamma M).val)
    (A : DefSet (rawMixedSpace (M := M) n r) S) (hA : ProperInvariant S A.carrier) :
    ProperInvariant S (relabelSet ι c hcS A).carrier := by
  refine (lemma_6_5 h00 hc hκ hs hv _ (relabelSet ι c hcS A).definable
    (relabelSet_vfBounded ι c κ' hκ' hcS A hA.vfBounded)
    (relabelSet_rvBounded ι c κ' hκ' hcS A hcb hA.rvBounded)).mpr (fun t => ?_)
  rcases relabelSet_fibre ι c κ' hκ' hcS A t with h | h
  · rw [h]
    exact hA.clopen_fibres hv _
  · rw [h]
    exact isClopen_empty

end Union

/-! ### The sum of two objects -/

section Sum

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (A B : VFObject (M := M) S n)

/-- The copy of `A` in the sum. -/
def leftSet : DefSet (rawMixedSpace (M := M) n (A.labels + B.labels + 1)) S :=
  relabelSet (ι₁ A.labels B.labels) (c₁ A.labels B.labels) (fun _ => branchTag_definable _ false) A.carrier

/-- The copy of `B` in the sum. -/
def rightSet : DefSet (rawMixedSpace (M := M) n (A.labels + B.labels + 1)) S :=
  relabelSet (ι₂ A.labels B.labels) (c₂ A.labels B.labels) (c₂_definable A.labels B.labels S n) B.carrier

theorem mem_leftSet (a : Fin n → VF M) (v : Fin (A.labels + B.labels + 1) → RVInfinity M) :
    (a, v) ∈ (leftSet A B).carrier ↔ (a, v ∘ κ₁ A.labels B.labels) ∈ A.carrier.carrier ∧
      v = labFun (ι₁ A.labels B.labels) (c₁ A.labels B.labels) (v ∘ κ₁ A.labels B.labels) :=
  mem_relabelSet_iff _ _ _ (ι₁_κ A.labels B.labels) _ A.carrier a v

theorem mem_rightSet (a : Fin n → VF M) (v : Fin (A.labels + B.labels + 1) → RVInfinity M) :
    (a, v) ∈ (rightSet A B).carrier ↔ (a, v ∘ κ₂ A.labels B.labels) ∈ B.carrier.carrier ∧
      v = labFun (ι₂ A.labels B.labels) (c₂ A.labels B.labels) (v ∘ κ₂ A.labels B.labels) :=
  mem_relabelSet_iff _ _ _ (ι₂_κ A.labels B.labels) _ B.carrier a v

theorem left_tag (a : Fin n → VF M) (v : Fin (A.labels + B.labels + 1) → RVInfinity M)
    (h : (a, v) ∈ (leftSet A B).carrier) : v (tag A.labels B.labels) = branchTag false := by
  have e := congrFun ((mem_leftSet A B a v).mp h).2 (tag A.labels B.labels)
  rw [e]
  show ((ι₁ A.labels B.labels (tag A.labels B.labels)).elim (c₁ A.labels B.labels (tag A.labels B.labels))
    (v ∘ κ₁ A.labels B.labels)) = _
  rw [ι₁_tag]
  rfl

theorem right_tag (a : Fin n → VF M) (v : Fin (A.labels + B.labels + 1) → RVInfinity M)
    (h : (a, v) ∈ (rightSet A B).carrier) : v (tag A.labels B.labels) = branchTag true := by
  have e := congrFun ((mem_rightSet A B a v).mp h).2 (tag A.labels B.labels)
  rw [e]
  show ((ι₂ A.labels B.labels (tag A.labels B.labels)).elim (c₂ A.labels B.labels (tag A.labels B.labels))
    (v ∘ κ₂ A.labels B.labels)) = _
  rw [ι₂_tag, ← c₂_tag (M := M) A.labels B.labels]
  rfl

include h00 in
/-- A label tuple of the copy of `A` is not a label tuple of the copy of `B`. -/
theorem tags_disjoint (a b : Fin n → VF M) (v : Fin (A.labels + B.labels + 1) → RVInfinity M)
    (h₁ : (a, v) ∈ (leftSet A B).carrier) : (b, v) ∉ (rightSet A B).carrier := by
  intro h₂
  have e := (left_tag A B a v h₁).symm.trans (right_tag A B b v h₂)
  cases branchTag_injective h00 e

include h00 in
theorem sets_disjoint (q : Mixed M n (A.labels + B.labels + 1)) (h₁ : q ∈ (leftSet A B).carrier) :
    q ∉ (rightSet A B).carrier := tags_disjoint h00 A B q.1 q.1 q.2 h₁

include h00 hc hκ hs hv in
theorem left_proper : ProperInvariant S (leftSet A B).carrier :=
  relabelSet_proper h00 hc hκ hs hv _ _ _ (ι₁_κ A.labels B.labels) _ (fun _ => branchTag_value false)
    A.carrier A.proper

include h00 hc hκ hs hv in
theorem right_proper : ProperInvariant S (rightSet A B).carrier :=
  relabelSet_proper h00 hc hκ hs hv _ _ _ (ι₂_κ A.labels B.labels) _ (c₂_value A.labels B.labels)
    B.carrier B.proper

/-- The form on the copy of `A`. -/
def leftForm : Map (leftSet A B) (DefSet.univ (rawGammaPresentation (M := M)) S) :=
  relabelForm _ _ _ (ι₁_κ A.labels B.labels) _ A.carrier A.form

/-- The form on the copy of `B`. -/
def rightForm : Map (rightSet A B) (DefSet.univ (rawGammaPresentation (M := M)) S) :=
  relabelForm _ _ _ (ι₂_κ A.labels B.labels) _ B.carrier B.form

theorem namedRadii_comp {m : ℕ} {r' : ℕ} (t : Fin R → RVInfinity M) (e : Fin r' → Fin R) {α : Fin m → Gamma M}
    (h : NamedRadii S (t ∘ e) α) : NamedRadii S t α := by
  intro i
  refine (h i).mono (Set.union_subset_union_right _ ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨e j, rfl⟩

/-- **The sum of two objects**: the tagged union on the labels. -/
def sumObj : VFObject (M := M) S n where
  labels := A.labels + B.labels + 1
  carrier := unionSet (leftSet A B) (rightSet A B)
  form := glueMap (leftForm A B) (rightForm A B) (sets_disjoint h00 A B)
  proper := union_proper h00 hc hκ hs hv (left_proper h00 hc hκ hs hv A B) (right_proper h00 hc hκ hs hv A B)
  formCovariant t := by
    obtain ⟨α₁, hα₁, cov₁⟩ := A.formCovariant (t ∘ κ₁ A.labels B.labels)
    obtain ⟨α₂, hα₂, cov₂⟩ := B.formCovariant (t ∘ κ₂ A.labels B.labels)
    refine ⟨fun i => max (α₁ i) (α₂ i), (namedRadii_comp t _ hα₁).max (namedRadii_comp t _ hα₂),
      fun x y hx hy hxy => ?_⟩
    have hxy₁ : Congruent α₁ x y := fun i =>
      lt_of_le_of_lt (show (α₁ i).val ≤ (max (α₁ i) (α₂ i)).val from le_max_left _ _) (hxy i)
    have hxy₂ : Congruent α₂ x y := fun i =>
      lt_of_le_of_lt (show (α₂ i).val ≤ (max (α₁ i) (α₂ i)).val from le_max_right _ _) (hxy i)
    rcases hx with hxL | hxR
    · have hyL : (y, t) ∈ (leftSet A B).carrier :=
        hy.resolve_right (tags_disjoint h00 A B x y t hxL)
      have ex := congrArg Subtype.val (glueMap_left (leftForm A B) (rightForm A B) (sets_disjoint h00 A B) (x, t) hxL)
      have ey := congrArg Subtype.val (glueMap_left (leftForm A B) (rightForm A B) (sets_disjoint h00 A B) (y, t) hyL)
      exact ex.trans ((cov₁ x y ((mem_leftSet A B x t).mp hxL).1 ((mem_leftSet A B y t).mp hyL).1 hxy₁).trans
        ey.symm)
    · have hyR : (y, t) ∈ (rightSet A B).carrier :=
        hy.resolve_left (fun hyL => tags_disjoint h00 A B y x t hyL hxR)
      have ex := congrArg Subtype.val (glueMap_right (leftForm A B) (rightForm A B) (sets_disjoint h00 A B) (x, t) hxR)
      have ey := congrArg Subtype.val (glueMap_right (leftForm A B) (rightForm A B) (sets_disjoint h00 A B) (y, t) hyR)
      exact ex.trans ((cov₂ x y ((mem_rightSet A B x t).mp hxR).1 ((mem_rightSet A B y t).mp hyR).1 hxy₂).trans
        ey.symm)
  finiteRV x := (((A.finiteRV x).image (labFun (ι₁ A.labels B.labels) (c₁ A.labels B.labels))).union
      ((B.finiteRV x).image (labFun (ι₂ A.labels B.labels) (c₂ A.labels B.labels)))).subset (by
    rintro v (hv' | hv')
    · exact Or.inl ⟨_, ((mem_leftSet A B x v).mp hv').1, ((mem_leftSet A B x v).mp hv').2.symm⟩
    · exact Or.inr ⟨_, ((mem_rightSet A B x v).mp hv').1, ((mem_rightSet A B x v).mp hv').2.symm⟩)

end Sum

/-! ### The summands inside the sum -/

section Iso

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ) (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include h00 hc hκ hs hv hsmall hΓ in
/-- A map `(x, t) ↦ (x, t ∘ e)` between two objects that is a bijection and respects the forms is
an isomorphism. (Diamond's `relabel_isomorphic` is the case of a bijection `e` of the labels.) -/
theorem relabel_iso_of_bijective (A B : VFObject (M := M) S n) (e : Fin B.labels → Fin A.labels)
    (hmemB : ∀ p ∈ A.carrier.carrier, (p.1, p.2 ∘ e) ∈ B.carrier.carrier)
    (hbij : Function.Bijective (relabelHom A B e hmemB))
    (hform : ∀ (x : Fin n → VF M) (t : Fin A.labels → RVInfinity M)
      (hA : (x, t) ∈ A.carrier.carrier) (hB : (x, t ∘ e) ∈ B.carrier.carrier),
      gammaMapValue A.form ⟨(x, t), hA⟩ = gammaMapValue B.form ⟨(x, t ∘ e), hB⟩) :
    Isomorphic G A B := by
  let f : Map A.carrier B.carrier := relabelHom A B e hmemB
  have hcont : ContinuousOnGraphFibres (G := G) f := relabel_continuous A B e hmemB
  have hcov : ProperCovariant f :=
    properCovariant_of_clopen_ranges h00 hc hκ hs hv f A.proper B.proper hcont
      (fun u v => (relabel_source_clopen hv A B e hmemB u v).isOpen)
      (fun u v => (relabel_range_eq_source A B e hmemB u v).symm ▸ relabel_source_clopen hv A B e hmemB u v)
  have homeo : ProperCovariantHomeomorphism (G := G) f :=
    properHomeomorphism_of_properCovariant h00 hc
      DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ f hcov hbij hcont
  have hunary : n = 0 ∨ ∃ i : Fin n, VFUnaryRelativeAt f i := by
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr ⟨⟨0, Nat.pos_of_ne_zero hn⟩,
        (vfRelativelyUnary_self _ _).mp (relabel_relativelyUnary A B e hmemB _)⟩
  obtain ⟨K, _⟩ := morphism_of_step h00 hc hs hsmall f homeo hunary (fun p _ => by
      have hchart : IsVFChartAt f p id := by
        obtain ⟨ρ, hρ⟩ := identity_vfChart A.proper p
        refine ⟨ρ, fun x hx => ?_⟩
        obtain ⟨hxA, _⟩ := hρ x hx
        exact ⟨hxA, rfl⟩
      obtain ⟨L, hL, hdet⟩ := hasUnitJacobianAt_id p.val.1
      refine ⟨L, ⟨id, hchart, (hasDerivativeAt_iff_companion _ _ _).mp hL⟩, ?_⟩
      rw [hdet]
      have hfp : gammaMapValue A.form p = gammaMapValue B.form (f p) :=
        hform p.val.1 p.val.2 p.property (f p).property
      change vfValue 1 = (gammaMapValue A.form p / gammaMapValue B.form (f p)).val
      rw [hfp, div_self']
      change Values.vfValueHom 1 = Values.gammaValHom 1
      rw [map_one, map_one])
  exact ⟨K⟩

variable (A B : VFObject (M := M) S n)

include hsmall hΓ in
/-- The copy of `A` in the sum is isomorphic to `A`. -/
theorem left_iso : Isomorphic G
    (restrictObject (sumObj h00 hc hκ hs hv A B) (leftSet A B) (fun _ h => Or.inl h)
      (left_proper h00 hc hκ hs hv A B)) A := by
  refine relabel_iso_of_bijective h00 hc hκ hs hv hsmall hΓ _ A (κ₁ A.labels B.labels)
    (fun p hp => ((mem_leftSet A B p.1 p.2).mp hp).1) ⟨?_, ?_⟩ (fun x t hA hB => ?_)
  · intro p q hpq
    have h : ((p.val.1, p.val.2 ∘ κ₁ A.labels B.labels) : Mixed M n A.labels) =
        (q.val.1, q.val.2 ∘ κ₁ A.labels B.labels) := congrArg Subtype.val hpq
    have h1 : p.val.1 = q.val.1 := (Prod.mk.inj h).1
    have h2 : p.val.2 ∘ κ₁ A.labels B.labels = q.val.2 ∘ κ₁ A.labels B.labels := (Prod.mk.inj h).2
    have ep := ((mem_leftSet A B p.val.1 p.val.2).mp p.property).2
    have eq := ((mem_leftSet A B q.val.1 q.val.2).mp q.property).2
    exact Subtype.ext (Prod.ext h1 (ep.trans ((congrArg (labFun _ _) h2).trans eq.symm)))
  · intro q
    have hq : ((q.val.1, labFun (ι₁ A.labels B.labels) (c₁ A.labels B.labels) q.val.2) :
        Mixed M n (A.labels + B.labels + 1)) ∈ (leftSet A B).carrier :=
      (mem_relabelSet _ _ _ A.carrier _).mpr ⟨q.val, q.property, rfl⟩
    refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
    show ((q.val.1, labFun (ι₁ A.labels B.labels) (c₁ A.labels B.labels) q.val.2 ∘ κ₁ A.labels B.labels) :
      Mixed M n A.labels) = q.val
    rw [labFun_comp _ _ _ (ι₁_κ A.labels B.labels)]
    rfl
  · exact congrArg Subtype.val
      (glueMap_left (leftForm A B) (rightForm A B) (sets_disjoint h00 A B) (x, t) hA)

include hsmall hΓ in
/-- The complement of the copy of `A` in the sum is isomorphic to `B`. -/
theorem right_iso : Isomorphic G
    (complObject (sumObj h00 hc hκ hs hv A B) (leftSet A B) (left_proper h00 hc hκ hs hv A B)) B := by
  have hR : ∀ p : Mixed M n (A.labels + B.labels + 1),
      p ∈ (complObject (sumObj h00 hc hκ hs hv A B) (leftSet A B)
        (left_proper h00 hc hκ hs hv A B)).carrier.carrier → p ∈ (rightSet A B).carrier :=
    fun p hp => hp.1.resolve_left hp.2
  refine relabel_iso_of_bijective h00 hc hκ hs hv hsmall hΓ _ B (κ₂ A.labels B.labels)
    (fun p hp => ((mem_rightSet A B p.1 p.2).mp (hR p hp)).1) ⟨?_, ?_⟩ (fun x t hA hB => ?_)
  · intro p q hpq
    have h : ((p.val.1, p.val.2 ∘ κ₂ A.labels B.labels) : Mixed M n B.labels) =
        (q.val.1, q.val.2 ∘ κ₂ A.labels B.labels) := congrArg Subtype.val hpq
    have h1 : p.val.1 = q.val.1 := (Prod.mk.inj h).1
    have h2 : p.val.2 ∘ κ₂ A.labels B.labels = q.val.2 ∘ κ₂ A.labels B.labels := (Prod.mk.inj h).2
    have ep := ((mem_rightSet A B p.val.1 p.val.2).mp (hR _ p.property)).2
    have eq := ((mem_rightSet A B q.val.1 q.val.2).mp (hR _ q.property)).2
    exact Subtype.ext (Prod.ext h1 (ep.trans ((congrArg (labFun _ _) h2).trans eq.symm)))
  · intro q
    have hq : ((q.val.1, labFun (ι₂ A.labels B.labels) (c₂ A.labels B.labels) q.val.2) :
        Mixed M n (A.labels + B.labels + 1)) ∈ (rightSet A B).carrier :=
      (mem_relabelSet _ _ _ B.carrier _).mpr ⟨q.val, q.property, rfl⟩
    refine ⟨⟨_, ⟨Or.inr hq, fun hL => sets_disjoint h00 A B _ hL hq⟩⟩, Subtype.ext ?_⟩
    show ((q.val.1, labFun (ι₂ A.labels B.labels) (c₂ A.labels B.labels) q.val.2 ∘ κ₂ A.labels B.labels) :
      Mixed M n B.labels) = q.val
    rw [labFun_comp _ _ _ (ι₂_κ A.labels B.labels)]
    rfl
  · exact congrArg Subtype.val
      (glueMap_right (leftForm A B) (rightForm A B) (sets_disjoint h00 A B) (x, t) (hR _ hA))

variable (G)

include hsmall hΓ in
/-- **The class of the sum is the sum of the classes.** -/
theorem cls_sumObj :
    (cls hc (sumObj h00 hc hκ hs hv A B) : KD hc G S) = cls hc A + cls hc B := by
  have h := DiamondIntegral.Section7.DiamondRing.ringClass_scissor G hc (pointObject hc S)
    (sumObj h00 hc hκ hs hv A B) (leftSet A B) (fun _ h => Or.inl h) (left_proper h00 hc hκ hs hv A B)
  rw [DiamondIntegral.Section7.DiamondRing.ringClass_iso G hc _ (left_iso h00 hc hκ hs hv hsmall hΓ A B),
    DiamondIntegral.Section7.DiamondRing.ringClass_iso G hc _ (right_iso h00 hc hκ hs hv hsmall hΓ A B)] at h
  exact h.symm

end Iso

/-! ### Fibres of the sum -/

section Fibre

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable {m k : ℕ} (X Y : VFObject (M := M) S (m + k)) (a : Fin m → VF M)

/-- **The fibre of the sum is the sum of the fibres.** -/
theorem fibreObject_sumObj :
    fibreObject (sumObj h00 hc hκ hs hv X Y) a =
      sumObj h00 hc hκ hs hv (fibreObject X a) (fibreObject Y a) := by
  have hL : ∀ (y : Fin k → VF M) (t : Fin (X.labels + Y.labels + 1) → RVInfinity M),
      ((Fin.append a y, t) : Mixed M (m + k) (X.labels + Y.labels + 1)) ∈ (leftSet X Y).carrier ↔
        (y, t) ∈ (leftSet (fibreObject X a) (fibreObject Y a)).carrier := fun y t =>
    (mem_leftSet X Y (Fin.append a y) t).trans (mem_leftSet (fibreObject X a) (fibreObject Y a) y t).symm
  have hR : ∀ (y : Fin k → VF M) (t : Fin (X.labels + Y.labels + 1) → RVInfinity M),
      ((Fin.append a y, t) : Mixed M (m + k) (X.labels + Y.labels + 1)) ∈ (rightSet X Y).carrier ↔
        (y, t) ∈ (rightSet (fibreObject X a) (fibreObject Y a)).carrier := fun y t =>
    (mem_rightSet X Y (Fin.append a y) t).trans (mem_rightSet (fibreObject X a) (fibreObject Y a) y t).symm
  refine obj_ext rfl ?_ ?_
  · rintro ⟨y, t⟩
    exact or_congr (hL y t) (hR y t)
  · rintro ⟨y, t⟩ hA hB
    have hA' : ((Fin.append a y, t) : Mixed M (m + k) (X.labels + Y.labels + 1)) ∈ (leftSet X Y).carrier ∨
        ((Fin.append a y, t) : Mixed M (m + k) (X.labels + Y.labels + 1)) ∈ (rightSet X Y).carrier := hA
    show gammaMapValue (sumObj h00 hc hκ hs hv X Y).form ⟨(Fin.append a y, t), hA'⟩ =
      gammaMapValue (sumObj h00 hc hκ hs hv (fibreObject X a) (fibreObject Y a)).form ⟨(y, t), hB⟩
    rcases hA' with h | h
    · exact (congrArg Subtype.val (glueMap_left (leftForm X Y) (rightForm X Y) (sets_disjoint h00 X Y) _ h)).trans
        (congrArg Subtype.val (glueMap_left (leftForm (fibreObject X a) (fibreObject Y a))
          (rightForm (fibreObject X a) (fibreObject Y a))
          (sets_disjoint h00 (fibreObject X a) (fibreObject Y a)) _ ((hL y t).mp h))).symm
    · exact (congrArg Subtype.val (glueMap_right (leftForm X Y) (rightForm X Y) (sets_disjoint h00 X Y) _ h)).trans
        (congrArg Subtype.val (glueMap_right (leftForm (fibreObject X a) (fibreObject Y a))
          (rightForm (fibreObject X a) (fibreObject Y a))
          (sets_disjoint h00 (fibreObject X a) (fibreObject Y a)) _ ((hR y t).mp h))).symm

end Fibre

end SumObj

end FourierSection2.Bounded
