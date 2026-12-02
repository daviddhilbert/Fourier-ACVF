import FourierSection2.BoundedPermutations
import FourierSection2.BoundedSlices
import FourierSection2.BoundedFunctions

/-!
# Slices of objects of `μ_Γ VF^⋄` at the first coordinate (Lemma A, links)

* `sliceVF Z a`: for an object `Z` of degree `j + 1` over `S` and a point `a` named over `S' ⊇ S`,
  the object `{(y, t) | ((a, y), t) ∈ Z}` of degree `j` over `S'`.
* `sliceVF_product`: for `X` of degree `1 + k` and `U` of degree `m`, the slice at `a` of the
  product `X × U`, read in degree `j + 1`, is the product of the fibre `X_a` with `U`, read in
  degree `j`. This is where the two conventions for the first coordinate meet (`1 + k` for fibres
  of representatives, `j + 1` for slices).
* `cls_sliceVF_product`: in `K μ_Γ VF^⋄[*]` over `S'`, the class of that slice is `[X_a] [U]`.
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
open DiamondIntegral.Section6.DiamondProduct DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S S' : Set M} {j : ℕ}

/-- **The slice of an object at the first coordinate.** -/
def sliceVF (Z : VFObject (M := M) S (j + 1)) (a : VF M) (hS : S ⊆ S') (ha : a.val ∈ S') :
    VFObject (M := M) S' j where
  labels := Z.labels
  carrier := sliceFirst Z.carrier a hS ha
  form := sliceFirstForm Z.carrier Z.form a hS ha
  proper := sliceFirst_proper Z.proper a hS ha
  formCovariant t := by
    obtain ⟨α, hα, hcov⟩ := Z.formCovariant t
    exact ⟨fun i => α i.succ, fun i => (hα i.succ).mono (Set.union_subset_union hS subset_rfl),
      fun x y hx hy hxy => hcov _ _ hx hy (congruent_consPt a hxy)⟩
  finiteRV y := Z.finiteRV (consPt a y)

omit [M ⊨ Axioms.ACVF] in
theorem consPt_of_val_zero (a : VF M) (x : Fin j → VF M) (i : Fin (j + 1)) (h : i.val = 0) :
    consPt a x i = a := by
  have : i = 0 := Fin.ext h
  rw [this]
  rfl

omit [M ⊨ Axioms.ACVF] in
theorem consPt_of_val_succ (a : VF M) (x : Fin j → VF M) (i : Fin (j + 1)) (i' : Fin j) (h : i.val = i'.val + 1) :
    consPt a x i = x i' := by
  have : i = i'.succ := Fin.ext (by simp [h])
  rw [this]
  rfl

section Product

variable (hc : CanonicalStructure.IsCanonical (M := M)) {k m : ℕ}

theorem slice_point_left (a' : Fin 1 → VF M) (x : Fin j → VF M) (h : (1 + k) + m = j + 1) (h' : k + m = j) :
    (consPt (a' 0) x ∘ finCongr h) ∘ Fin.castAdd m =
      Fin.append a' ((x ∘ finCongr h') ∘ Fin.castAdd m) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [Fin.append_left]
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    exact consPt_of_val_zero _ _ _ (by simp)
  · rw [Fin.append_right]
    exact consPt_of_val_succ _ _ _ _ (by simp; omega)

theorem slice_point_right (a' : Fin 1 → VF M) (x : Fin j → VF M) (h : (1 + k) + m = j + 1) (h' : k + m = j) :
    (consPt (a' 0) x ∘ finCongr h) ∘ Fin.natAdd (1 + k) = (x ∘ finCongr h') ∘ Fin.natAdd k := by
  funext l
  exact consPt_of_val_succ _ _ _ _ (by simp; omega)

/-- **The slice of a product is the product of the fibre.** -/
theorem sliceVF_product (X : VFObject (M := M) S (1 + k)) (U : VFObject (M := M) S m)
    (h : (1 + k) + m = j + 1) (h' : k + m = j) (a' : Fin 1 → VF M) (hS : adjoinPt S a' ⊆ S') :
    sliceVF (permObj (finCongr h) (VFObject.product hc X U)) (a' 0) ((subset_adjoinPt S a').trans hS)
        (hS (Or.inr ⟨0, rfl⟩)) =
      permObj (finCongr h') (VFObject.product hc (extObj hS (fibreObject X a'))
        (extObj ((subset_adjoinPt S a').trans hS) U)) := by
  have key : ∀ (q q' : Mixed M (1 + k) X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
      q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  have keyU : ∀ (q q' : Mixed M m U.labels) (hq : q ∈ U.carrier.carrier) (hq' : q' ∈ U.carrier.carrier),
      q = q' → gammaMapValue U.form ⟨q, hq⟩ = gammaMapValue U.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  refine obj_ext rfl ?_ ?_
  · rintro ⟨x, t⟩
    show (consPt (a' 0) x ∘ finCongr h, t) ∈ (mixedProductDomain X.carrier U.carrier).carrier ↔
      (x ∘ finCongr h', t) ∈ (mixedProductDomain (extObj hS (fibreObject X a')).carrier
        (extObj ((subset_adjoinPt S a').trans hS) U).carrier).carrier
    rw [mem_mixedProductDomain, mem_mixedProductDomain]
    show ((consPt (a' 0) x ∘ finCongr h) ∘ Fin.castAdd m, t ∘ Fin.castAdd U.labels) ∈ X.carrier.carrier ∧
        ((consPt (a' 0) x ∘ finCongr h) ∘ Fin.natAdd (1 + k), t ∘ Fin.natAdd X.labels) ∈ U.carrier.carrier ↔
      (Fin.append a' ((x ∘ finCongr h') ∘ Fin.castAdd m), t ∘ Fin.castAdd U.labels) ∈ X.carrier.carrier ∧
        ((x ∘ finCongr h') ∘ Fin.natAdd k, t ∘ Fin.natAdd X.labels) ∈ U.carrier.carrier
    rw [slice_point_left a' x h h', slice_point_right a' x h h']
  · rintro ⟨x, t⟩ hA hB
    have hA' : (consPt (a' 0) x ∘ finCongr h, t) ∈ (mixedProductDomain X.carrier U.carrier).carrier := hA
    have hB' : (x ∘ finCongr h', t) ∈ (mixedProductDomain (extObj hS (fibreObject X a')).carrier
        (extObj ((subset_adjoinPt S a').trans hS) U).carrier).carrier := hB
    have e1 := productForm_value hc X U (consPt (a' 0) x ∘ finCongr h) t hA'
    have e2 := productForm_value hc (extObj hS (fibreObject X a')) (extObj ((subset_adjoinPt S a').trans hS) U)
      (x ∘ finCongr h') t hB'
    refine e1.trans (Eq.trans ?_ e2.symm)
    congr 1
    · exact key _ _ _ _ (Prod.ext (slice_point_left a' x h h') rfl)
    · exact keyU _ _ _ _ (Prod.ext (slice_point_right a' x h h') rfl)

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- **The class of the slice of a product.** -/
theorem cls_sliceVF_product (X : VFObject (M := M) S (1 + k)) (U : VFObject (M := M) S m)
    (h : (1 + k) + m = j + 1) (h' : k + m = j) (a' : Fin 1 → VF M) (hS : adjoinPt S a' ⊆ S') :
    (cls hc (sliceVF (permObj (finCongr h) (VFObject.product hc X U)) (a' 0) ((subset_adjoinPt S a').trans hS)
        (hS (Or.inr ⟨0, rfl⟩))) : KD hc G S') =
      cls hc (extObj hS (fibreObject X a')) * cls hc (extObj ((subset_adjoinPt S a').trans hS) U) := by
  rw [sliceVF_product hc X U h h' a' hS, permObj_finCongr, cls, ringClass_cast, ringClass_product]
  rfl

end Product

end FourierSection2.Bounded
