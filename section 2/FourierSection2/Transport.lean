import FourierSection2.RowValues
import FourierSection2.LemmaAAlgebra
import Integration7.GammaFunAddition
import Integration7.GammaFunPositiveActions
import Integration7.GammaFunPositiveLinearity
import Integration7.GammaFunIntegralAddHoms
import Integration7.GammaVolumeRestrictionIdentities

/-!
# Transport of row classes to `S⟨x⟩`

The class of the row of a representative at `x` lives upstream in the classes of the row
context, over the Γ-base `⟨C.base ∪ x, Ξ⟩`. `liftClass` sends these classes to `𝐊₊ RV` over
`S⟨x⟩`, so that `rowValue F x = liftClass (rowClass F x)`. The transport is additive, and the
row of a left product `U · F` goes to `[U] · rowValue F x`, with the coefficient `U` transported
from `S` to `S⟨x⟩`. Together with upstream row lemmas this gives the values of sums and
coefficient products of representatives.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M) {n : ℕ} (x : Fin (n+1) → VFType (M := M))

theorem rowBase_dominated :
    GammaBaseDominated (S.rowBase x) (S.extendVF x).base :=
  GammaBaseDominated.of_subset (S.rowBase_real_subset x) (S.rowBase_gamma_subset x)

/-- An object of the row context at `x`, as an object of `µRV[k+1]` over `S⟨x⟩`. -/
def liftObj {k : ℕ} (U : GammaVolumeObjects (S.rowBase x) ((S.rowContext x).base : Set M) k) :
    (S.extendVF x).RVObjects (k+1) :=
  ⟨U.val.extend (S.rowContext_subset x),
    (HK.RVVolumeObject.Gamma.positive_iff _).mpr
      ((U.property.extend (S.rowContext_subset x)).changeBase (S.rowBase_dominated x))⟩

theorem liftObj_class_eq {k : ℕ}
    {U V : GammaVolumeObjects (S.rowBase x) ((S.rowContext x).base : Set M) k}
    (h : GammaVolumeBlowupEquivalent (S.rowBase x) ((S.rowContext x).base : Set M) k U V) :
    (S.extendVF x).rvClass (S.liftObj x U) = (S.extendVF x).rvClass (S.liftObj x V) :=
  (gammaVolumeBlowupClass_eq_iff S.hc (gammaNamedCodeContext (S.extendVF x).C (S.extendVF x).Ξ
    (S.extendVF x).hΞ) _).mpr ((h.extend (S.rowContext_subset x)).changeBase (S.rowBase_dominated x))

/-- Row-context classes to `𝐊₊ RV_{k+1}` over `S⟨x⟩`. -/
def rowLift {k : ℕ} :
    GammaVolumeBlowupClasses S.hc (S.rowContext x) (S.rowBase x) k → (S.extendVF x).RVClasses (k+1) :=
  Quotient.lift (fun U => (S.extendVF x).rvClass (S.liftObj x U))
    (fun _ _ h => S.liftObj_class_eq x h)

theorem rowLift_class {k : ℕ} (U : GammaVolumeObjects (S.rowBase x) ((S.rowContext x).base : Set M) k) :
    S.rowLift x (gammaVolumeBlowupClass S.hc (S.rowContext x) (S.rowBase x) U) =
      (S.extendVF x).rvClass (S.liftObj x U) := rfl

theorem rowValue_eq_rowLift {k : ℕ} (F : S.Rep n k) :
    S.rowValue F x = S.rowLift x (F.rowClass S.hc S.C S.Ξ S.hΞ x) := rfl

/-- The code context of `S⟨x⟩`. -/
abbrev extCodeContext : BaseContext M :=
  gammaNamedCodeContext (S.extendVF x).C (S.extendVF x).Ξ (S.extendVF x).hΞ

/-- **The transport is additive.** -/
theorem rowLift_add {k : ℕ} (a b : GammaVolumeBlowupClasses S.hc (S.rowContext x) (S.rowBase x) k) :
    S.rowLift x (a + b) = S.rowLift x a + S.rowLift x b := by
  induction a using Quotient.inductionOn with
  | h U =>
    induction b using Quotient.inductionOn with
    | h V =>
      change (S.extendVF x).rvClass (S.liftObj x (U.coprod V)) =
        gammaVolumeBlowupClass S.hc (S.extCodeContext x) (S.extendVF x).base
          (GammaVolumeObjects.coprod
            ⟨(S.liftObj x U).val, (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.liftObj x U).property⟩
            ⟨(S.liftObj x V).val, (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.liftObj x V).property⟩)
      let e := RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext x)
        (U := (S.liftObj x (U.coprod V)).val)
        (V := ((S.liftObj x U).val).coprod (S.liftObj x V).val)
        (rvFiniteIsoOfAmbient (rvIsoOfVolumePreservingBijection (Map.id _) Function.bijective_id
          (fun _ => rfl))) (fun _ => rfl) (fun _ => rfl)
      exact gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base e
        (gamma_volume_iso_of_label_identity S.hc e
          ((HK.RVVolumeObject.Gamma.positive_iff _).mp (S.liftObj x (U.coprod V)).property) rfl
          (fun _ => rfl))

/-- The value of a sum of representatives is the sum of the values. -/
theorem rowValue_add {k : ℕ} (F H : S.Rep n k) :
    S.rowValue (F.add S.C S.Ξ S.hΞ H) x = S.rowValue F x + S.rowValue H x := by
  rw [rowValue_eq_rowLift, rowValue_eq_rowLift, rowValue_eq_rowLift,
    GammaFun.presentation_add_row_class, rowLift_add]

/-- A coefficient over `S`, transported to an object of `µRV[p+1]` over `S⟨x⟩`. -/
def coefObj {p : ℕ} (V : GammaVolumeObjects S.base S.codes p) : (S.extendVF x).RVObjects (p+1) :=
  ⟨V.val.extend (S.codes_subset_extend _ _ _ _ _),
    (HK.RVVolumeObject.Gamma.positive_iff _).mpr
      ((V.property.extend _).changeBase
        (GammaBaseDominated.of_subset (S.base_le_extendVF x).1 (S.base_le_extendVF x).2))⟩

/-- **The value of a left product.** `rowValue (V · F) x = [V] · rowValue F x` in `𝐊₊ RV` over
`S⟨x⟩`, with `V` transported to `S⟨x⟩`. -/
theorem rowValue_leftProduct {p k : ℕ} (V : GammaVolumeObjects S.base S.codes p) (F : S.Rep n k) :
    DirectSum.of (S.extendVF x).RVClasses (((p+1)+k)+1)
        (S.rowValue (F.leftProduct S.hc S.C S.Ξ S.hΞ V) x) =
      DirectSum.of (S.extendVF x).RVClasses (p+1) ((S.extendVF x).rvClass (S.coefObj x V)) *
        DirectSum.of (S.extendVF x).RVClasses (k+1) (S.rowValue F x) := by
  have h1 := NormalizedCommutativity.of_mul_of_class (S.extendVF x).hc (S.extendVF x).C
    (S.extendVF x).Ξ (S.extendVF x).hΞ (S.coefObj x V) (S.rowObject F x)
  change _ = DirectSum.of (S.extendVF x).RVClasses (p+1) ((S.extendVF x).rvClass (S.coefObj x V)) *
    DirectSum.of (S.extendVF x).RVClasses (k+1) ((S.extendVF x).rvClass (S.rowObject F x))
  rw [h1]
  congr 1
  rw [rowValue_eq_rowLift, GammaFun.presentation_left_product_row_class, rowLift_class]
  let A := S.liftObj x ((GammaFun.rowCoefficient S.C S.Ξ S.hΞ V x).prod S.hc
    ⟨F.family.rowInContext x, F.gamma.row S.hc x⟩)
  let e := RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext x)
    (U := A.val) (V := ((S.coefObj x V).product S.hc (S.rowObject F x)).val)
    (rvFiniteIsoOfAmbient (rvIsoOfVolumePreservingBijection (Map.id _) Function.bijective_id
      (fun _ => rfl))) (fun _ => rfl) (fun _ => rfl)
  exact gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base e
    (gamma_volume_iso_of_label_identity S.hc e
      ((HK.RVVolumeObject.Gamma.positive_iff _).mp A.property) rfl (fun _ => rfl))

end Setting

end FourierSection2
