import FourierSection2.BoundedPermutations
import «section 7».DiamondProducts

/-!
# The product on the Grothendieck groups of `μ_Γ VF^⋄[k]`

`KGroup S G hc k` is the Grothendieck group of `μ_Γ VF^⋄[k]` (diamond). Here the product of
objects is shown to induce a biadditive map

`mulK : KGroup k →+ KGroup l →+ KGroup (k + l)`, `mulK [A] [B] = [A × B]`.

The ingredients are: products of isomorphic objects are isomorphic (diamond); the product with a
restriction or a complement is the restriction or the complement in the product
(`product_restrict_left`, …); an object with empty carrier has class `0` in the group
(`groupClass_eq_zero_of_empty`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : Set M} {k l : ℕ}
variable (hc : CanonicalStructure.IsCanonical (M := M))

/-! ### Products with restrictions -/

theorem product_restrict_left (U : VFObject (M := M) S k)
    (X : DefSet (rawMixedSpace (M := M) k U.labels) S) (hX : X.carrier ⊆ U.carrier.carrier)
    (hP : ProperInvariant S X.carrier) (B : VFObject (M := M) S l) :
    VFObject.product hc (restrictObject U X hX hP) B =
      restrictObject (VFObject.product hc U B) (mixedProductDomain X B.carrier)
        (fun p hp => (mem_mixedProductDomain U.carrier B.carrier p).mpr
          ⟨hX ((mem_mixedProductDomain X B.carrier p).mp hp).1,
            ((mem_mixedProductDomain X B.carrier p).mp hp).2⟩)
        (product_proper X B.carrier hP B.proper) := by
  refine obj_ext rfl (fun _ => Iff.rfl) (fun p hA hB => ?_)
  exact (productForm_value hc (restrictObject U X hX hP) B p.1 p.2 hA).trans
    (productForm_value hc U B p.1 p.2 _).symm

theorem product_restrict_right (A : VFObject (M := M) S k) (U : VFObject (M := M) S l)
    (X : DefSet (rawMixedSpace (M := M) l U.labels) S) (hX : X.carrier ⊆ U.carrier.carrier)
    (hP : ProperInvariant S X.carrier) :
    VFObject.product hc A (restrictObject U X hX hP) =
      restrictObject (VFObject.product hc A U) (mixedProductDomain A.carrier X)
        (fun p hp => (mem_mixedProductDomain A.carrier U.carrier p).mpr
          ⟨((mem_mixedProductDomain A.carrier X p).mp hp).1,
            hX ((mem_mixedProductDomain A.carrier X p).mp hp).2⟩)
        (product_proper A.carrier X A.proper hP) := by
  refine obj_ext rfl (fun _ => Iff.rfl) (fun p hA hB => ?_)
  exact (productForm_value hc A (restrictObject U X hX hP) p.1 p.2 hA).trans
    (productForm_value hc A U p.1 p.2 _).symm

theorem product_compl_left (U : VFObject (M := M) S k)
    (X : DefSet (rawMixedSpace (M := M) k U.labels) S) (hX : X.carrier ⊆ U.carrier.carrier)
    (hP : ProperInvariant S X.carrier) (B : VFObject (M := M) S l) :
    VFObject.product hc (complObject U X hP) B =
      complObject (VFObject.product hc U B) (mixedProductDomain X B.carrier)
        (product_proper X B.carrier hP B.proper) := by
  refine obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
  · show p ∈ (mixedProductDomain (U.carrier.sdiff X) B.carrier).carrier ↔
      p ∈ (mixedProductDomain U.carrier B.carrier).carrier ∧ p ∉ (mixedProductDomain X B.carrier).carrier
    rw [mem_mixedProductDomain, mem_mixedProductDomain, mem_mixedProductDomain]
    constructor
    · rintro ⟨⟨hU, hnX⟩, hB⟩
      exact ⟨⟨hU, hB⟩, fun h => hnX h.1⟩
    · rintro ⟨⟨hU, hB⟩, hn⟩
      exact ⟨⟨hU, fun h => hn ⟨h, hB⟩⟩, hB⟩
  · exact (productForm_value hc (complObject U X hP) B p.1 p.2 hA).trans
      (productForm_value hc U B p.1 p.2 _).symm

theorem product_compl_right (A : VFObject (M := M) S k) (U : VFObject (M := M) S l)
    (X : DefSet (rawMixedSpace (M := M) l U.labels) S) (hX : X.carrier ⊆ U.carrier.carrier)
    (hP : ProperInvariant S X.carrier) :
    VFObject.product hc A (complObject U X hP) =
      complObject (VFObject.product hc A U) (mixedProductDomain A.carrier X)
        (product_proper A.carrier X A.proper hP) := by
  refine obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
  · show p ∈ (mixedProductDomain A.carrier (U.carrier.sdiff X)).carrier ↔
      p ∈ (mixedProductDomain A.carrier U.carrier).carrier ∧ p ∉ (mixedProductDomain A.carrier X).carrier
    rw [mem_mixedProductDomain, mem_mixedProductDomain, mem_mixedProductDomain]
    constructor
    · rintro ⟨hA', hU, hnX⟩
      exact ⟨⟨hA', hU⟩, fun h => hnX h.2⟩
    · rintro ⟨⟨hA', hU⟩, hn⟩
      exact ⟨hA', hU, fun h => hn ⟨hA', h⟩⟩
  · exact (productForm_value hc A (complObject U X hP) p.1 p.2 hA).trans
      (productForm_value hc A U p.1 p.2 _).symm

/-! ### The class in the Grothendieck group -/

section Group

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- The class of an object in the Grothendieck group `K μ_Γ VF^⋄[k]`. -/
def gcl (A : VFObject (M := M) S k) : KGroup S G hc k :=
  DiamondIntegral.Section3.groupClass (presentation (S := S) G hc k) A

theorem gcl_iso {A B : VFObject (M := M) S k} (h : Isomorphic G A B) : gcl hc G A = gcl hc G B :=
  DiamondIntegral.Section3.groupClass_iso (presentation (S := S) G hc k) h

theorem gcl_scissor (U : VFObject (M := M) S k) (X : DefSet (rawMixedSpace (M := M) k U.labels) S)
    (hX : X.carrier ⊆ U.carrier.carrier) (hP : ProperInvariant S X.carrier) :
    gcl hc G (restrictObject U X hX hP) + gcl hc G (complObject U X hP) = gcl hc G U := by
  have h := congrArg Algebra.GrothendieckAddGroup.of (vfClass_scissor (G := G) hc U X hX hP)
  rwa [map_add] at h

/-- **An object with empty carrier has class `0`** in the Grothendieck group. -/
theorem gcl_eq_zero_of_empty (A : VFObject (M := M) S k) (hA : A.carrier.carrier = ∅) :
    gcl hc G A = 0 := by
  have h1 : restrictObject A A.carrier subset_rfl A.proper = A :=
    obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)
  have h2 : complObject A A.carrier A.proper = A := by
    refine obj_ext rfl (fun p => ?_) (fun p hp _ => ?_)
    · show p ∈ A.carrier.carrier ∧ p ∉ A.carrier.carrier ↔ p ∈ A.carrier.carrier
      rw [hA]
      exact ⟨fun h => h.1, fun h => h.elim⟩
    · exact (hp.2 hp.1).elim
  have h := gcl_scissor hc G A A.carrier subset_rfl A.proper
  rw [h1, h2] at h
  exact left_eq_add.mp h.symm |> fun h' => h'

theorem product_empty_left (B : VFObject (M := M) S l) :
    (VFObject.product hc (emptyObject (S := S) hc k) B).carrier.carrier = ∅ := by
  ext p
  constructor
  · intro hp
    exact ((mem_mixedProductDomain _ B.carrier p).mp hp).1
  · intro hp
    exact hp.elim

theorem product_empty_right (A : VFObject (M := M) S k) :
    (VFObject.product hc A (emptyObject (S := S) hc l)).carrier.carrier = ∅ := by
  ext p
  constructor
  · intro hp
    exact ((mem_mixedProductDomain A.carrier _ p).mp hp).2
  · intro hp
    exact hp.elim

/-- Two additive maps out of the Grothendieck group that agree on classes are equal. -/
theorem kgroup_hom_ext {X : Type*} [AddCommGroup X] {F F' : KGroup S G hc k →+ X}
    (h : ∀ A : VFObject (M := M) S k, F (gcl hc G A) = F' (gcl hc G A)) : F = F' := by
  have hF := (DiamondIntegral.Section3.groupUniversalEquiv (presentation (S := S) G hc k)).apply_symm_apply F
  have hF' := (DiamondIntegral.Section3.groupUniversalEquiv (presentation (S := S) G hc k)).apply_symm_apply F'
  rw [← hF, ← hF']
  congr 1
  refine SpecialTransformations.Section4.PositiveAdditiveGrothendieck.Invariant.ext _ (fun A => ?_)
  have e1 := DiamondIntegral.Section3.groupUniversalEquiv_class (presentation (S := S) G hc k)
    ((DiamondIntegral.Section3.groupUniversalEquiv (presentation (S := S) G hc k)).symm F) A
  have e2 := DiamondIntegral.Section3.groupUniversalEquiv_class (presentation (S := S) G hc k)
    ((DiamondIntegral.Section3.groupUniversalEquiv (presentation (S := S) G hc k)).symm F') A
  rw [hF] at e1
  rw [hF'] at e2
  exact e1.symm.trans ((h A).trans e2)

end Group

/-! ### The product -/

section Mul

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)

include h00 hκ hs hv hsmall in
/-- The product with a fixed object on the right, as an invariant in the left factor. -/
def mulLeftInv (B : VFObject (M := M) S l) :
    SpecialTransformations.Section4.PositiveAdditiveGrothendieck.Invariant (presentation (S := S) G hc k)
      (A := KGroup S G hc (k + l)) where
  toFun A := gcl hc G (VFObject.product hc A B)
  iso h := gcl_iso hc G (h.elim fun F =>
    DiamondIntegral.Section7.DiamondProducts.isomorphic_product_left hc h00 hκ.le hs hsmall hv F B)
  empty := gcl_eq_zero_of_empty hc G _ (product_empty_left hc B)
  scissor := by
    rintro a b c d ⟨U, X, hX, hP, rfl, rfl, rfl, rfl⟩
    rw [product_restrict_left, product_compl_left hc c X hX hP B, gcl_scissor,
      gcl_eq_zero_of_empty hc G _ (product_empty_left hc B), add_zero]

/-- The product with a fixed object on the right, on the Grothendieck group. -/
def mulLeft (B : VFObject (M := M) S l) : KGroup S G hc k →+ KGroup S G hc (k + l) :=
  DiamondIntegral.Section3.groupUniversalEquiv (presentation (S := S) G hc k)
    (mulLeftInv hc G h00 hκ hs hv hsmall B)

theorem mulLeft_gcl (A : VFObject (M := M) S k) (B : VFObject (M := M) S l) :
    mulLeft hc G h00 hκ hs hv hsmall B (gcl hc G A) = gcl hc G (VFObject.product hc A B) :=
  DiamondIntegral.Section3.groupUniversalEquiv_class _ _ A

/-- The product, as an invariant in the right factor. -/
def mulInv : SpecialTransformations.Section4.PositiveAdditiveGrothendieck.Invariant (presentation (S := S) G hc l)
    (A := KGroup S G hc k →+ KGroup S G hc (k + l)) where
  toFun B := mulLeft hc G h00 hκ hs hv hsmall B
  iso h := kgroup_hom_ext hc G (fun A => by
    rw [mulLeft_gcl, mulLeft_gcl]
    exact gcl_iso hc G (h.elim fun F =>
      DiamondIntegral.Section7.DiamondProducts.isomorphic_product_right hc h00 hκ.le hs hsmall hv A F))
  empty := kgroup_hom_ext hc G (fun A => by
    rw [mulLeft_gcl, AddMonoidHom.zero_apply]
    exact gcl_eq_zero_of_empty hc G _ (product_empty_right hc A))
  scissor := by
    rintro a b c d ⟨U, X, hX, hP, rfl, rfl, rfl, rfl⟩
    refine kgroup_hom_ext hc G (fun A => ?_)
    simp only [AddMonoidHom.add_apply, mulLeft_gcl]
    rw [product_restrict_right, product_compl_right hc A c X hX hP, gcl_scissor,
      gcl_eq_zero_of_empty hc G _ (product_empty_right hc A), add_zero]

/-- **The product on the Grothendieck groups**: `mulK [A] [B] = [A × B]`. -/
def mulK : KGroup S G hc k →+ KGroup S G hc l →+ KGroup S G hc (k + l) :=
  (DiamondIntegral.Section3.groupUniversalEquiv (presentation (S := S) G hc l)
    (mulInv (k := k) hc G h00 hκ hs hv hsmall)).flip

theorem mulK_gcl (A : VFObject (M := M) S k) (B : VFObject (M := M) S l) :
    mulK hc G h00 hκ hs hv hsmall (gcl hc G A) (gcl hc G B) = gcl hc G (VFObject.product hc A B) := by
  show DiamondIntegral.Section3.groupUniversalEquiv (presentation (S := S) G hc l)
    (mulInv (k := k) hc G h00 hκ hs hv hsmall) (gcl hc G B) (gcl hc G A) = _
  have h := DiamondIntegral.Section3.groupUniversalEquiv_class (presentation (S := S) G hc l)
    (mulInv (k := k) hc G h00 hκ hs hv hsmall) B
  rw [gcl, h]
  exact mulLeft_gcl hc G h00 hκ hs hv hsmall A B

end Mul

end FourierSection2.Bounded
