import Integration7.VolumeRelabeling
import Integration7.CoordinateRVJacobian

/-!
# Label-scaling isomorphisms of degree-one RV volume objects

If a bijection of the domains of two degree-one objects multiplies the label by a constant
`d ≠ 0`, `t ↦ t d`, and the forms satisfy `ω = σ ∘ F · d`, then it is an isomorphism of
`µRV[1]` (`RVVolumeIso.of_scaled_label`): its `Γ`-Jacobian is `vrv(d)` and its RV Jacobian is
`d`, because the normalized correspondence of a scaling is the diagonal
(`rvJacobian_of_scaled_label`, adapted from upstream `rvJacobian_eq_one_of_diagonal`).
Upstream builds only label-preserving isomorphisms directly; this is the morphism of
`µRV[1]` behind `x ↦ a x` on balls and annuli (`𝐨_{γ+η} = [rv(a)]₀ 𝐨_γ`).
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

open FirstOrder FirstOrder.Language CategoryTheory MvPolynomial
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section4.ResiduePurity SpecialTransformations.Section7
open SpecialTransformations.Section9 SpecialTransformations.DefinableGeometry
open IntegrationInACVF.Section7

namespace FourierSection2.LabelScaling

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Set M} {k : ℕ}
local notation "RV" => CanonicalRV.RVSort M
local notation "K" => ModelResidue M

theorem rvWeight_mul_const {n : ℕ} (t : Fin n → RV) (d : RV) (hd : d ≠ 0) :
    rvWeight (fun i => t i * d) = rvWeight t := by
  rw [rvWeight_eq_card, rvWeight_eq_card]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h h0
    apply h
    have : t i = 0 := Subtype.ext (h0.trans RVOperations.zero_val.symm)
    rw [this, zero_mul, RVOperations.zero_val]
  · intro h h0
    have : t i * d = 0 := Subtype.ext (h0.trans RVOperations.zero_val.symm)
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h (by rw [h1, RVOperations.zero_val])
    · exact hd h1

/-- A morphism of RV objects that multiplies the labels by a constant. -/
def rvHomOfScaling {U V : RVObject (M := M) S k} (F : Map U.domain V.domain) (d : RV) (hd : d ≠ 0)
    (hvol : ∀ u, V.value (F u) = fun i => U.value u i * d) : RVHom U V where
  map := F
  volumetric u := by rw [hvol u, rvWeight_mul_const _ _ hd]
  finite_volume_images t := by
    apply (Set.finite_singleton (fun i => t i * d)).subset
    rintro s ⟨a, ha, hs⟩
    rw [Set.mem_singleton_iff, ← hs, hvol a, ha]

/-- An isomorphism of RV objects that multiplies the labels by a constant. -/
def rvIsoOfScaling {U V : RVObject (M := M) S k} (F : Map U.domain V.domain) (hF : Function.Bijective F)
    (d : RV) (hd : d ≠ 0) (hvol : ∀ u, V.value (F u) = fun i => U.value u i * d) : U ≅ V where
  hom := rvHomOfScaling F d hd hvol
  inv := rvHomOfScaling (F.inverse hF) d⁻¹ (inv_ne_zero hd) (by
    intro v
    have h := hvol (F.inverse hF v)
    rw [Map.apply_inverse] at h
    funext i
    rw [h, mul_assoc, mul_inv_cancel₀ hd, mul_one])
  hom_inv_id := by apply RVHom.ext; apply Map.ext; intro u; exact Map.inverse_apply F hF u
  inv_hom_id := by apply RVHom.ext; apply Map.ext; intro v; exact Map.apply_inverse F hF v

/-- **The RV Jacobian of a label scaling is the scalar.** -/
theorem rvJacobian_of_scaled_label (C : Set (Fin (1 + 1) → RV)) (d : RV) (hd : d ≠ 0)
    (hC : ∀ z ∈ C, z (productRight 1 1 0) = z (productLeft 1 1 0) * d)
    (t : Fin 1 → RV) (ht : ∀ i, t i ≠ 0) (ω : RV)
    (h : IsRVJacobianAt C t (fun i => t i * d) ω) : ω = d := by
  obtain ⟨_, _, _, L, hL, _, hω⟩ := h
  have hnorm : ∀ z ∈ normalizedCorrespondence C t (fun i => t i * d),
      z (productLeft 1 1 0) = z (productRight 1 1 0) := by
    intro z hz
    apply residueRV_injective
    have h := hC _ hz.1
    simp only [residueScale, productTuple_left, productTuple_right] at h
    apply mul_left_cancel₀ (mul_ne_zero (ht 0) hd)
    calc t 0 * d * residueRV (z (productLeft 1 1 0))
        = t 0 * residueRV (z (productLeft 1 1 0)) * d := by rw [mul_assoc, mul_comm d, ← mul_assoc]
      _ = t 0 * d * residueRV (z (productRight 1 1 0)) := h.symm
  have he : L = LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have htan := (hL x (L x)).mpr rfl
    have hh := polynomialTangent_coordinate_eq (normalizedCorrespondence C t (fun i => t i * d))
      (fun _ => 1) (productTuple x (L x)) htan (productLeft 1 1 0) (productRight 1 1 0)
      (fun z hz => hnorm z hz)
    simpa only [productTuple_left, productTuple_right, LinearMap.id_apply] using hh.symm
  subst L
  have hp : (∏ i, t i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ht i)
  rw [hω]
  simp only [Fin.prod_univ_one, LinearMap.toMatrix'_id, Matrix.det_one]
  rw [residueRV_one, mul_one, mul_comm, mul_div_assoc, div_self (ht 0), mul_one]

/-- **Label-scaling isomorphisms of degree-one RV volume objects.** -/
def RVVolumeIso.of_scaled_label (hc : CanonicalStructure.IsCanonical (M := M)) (C : BaseContext M)
    {U V : PositiveRVVolumeObject (M := M) (C.base : Set M) 0}
    (e : U.underlying ≅ V.underlying) (d : RV) (hd : d ≠ 0)
    (hcoord : ∀ u, V.underlying.obj.value (finiteIsoMap e u) = fun i => U.underlying.obj.value u i * d)
    (hφ : ∀ u, U.form.value u = V.form.value (finiteIsoMap e u) * d) : RVVolumeIso U V where
  iso := rvFiniteEssentialIso e
  gamma u := by
    have hc' : V.essential.obj.value (finiteIsoMap (rvFiniteEssentialIso e) u) =
        fun i => U.essential.obj.value u i * d :=
      hcoord ⟨u.val, rvEssentialLabels_subset U.underlying.obj u.property⟩
    have hφ' : U.essentialForm.value u =
        V.essentialForm.value (finiteIsoMap (rvFiniteEssentialIso e) u) * d :=
      hφ ⟨u.val, rvEssentialLabels_subset U.underlying.obj u.property⟩
    have hJ : (rvGammaJacobian (U.essential.obj.value u)
        (V.essential.obj.value (finiteIsoMap (rvFiniteEssentialIso e) u))
        (U.essential_nonzero u) (V.essential_nonzero (finiteIsoMap (rvFiniteEssentialIso e) u))).val =
        Values.vrv d := by
      simp only [rvGammaJacobian, rvVolumeGamma, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
        div_eq_mul_inv, Values.gamma_val_mul, Values.gamma_val_inv]
      change Values.vrv (V.essential.obj.value (finiteIsoMap (rvFiniteEssentialIso e) u) 0) *
          (Values.vrv (U.essential.obj.value u 0))⁻¹ = Values.vrv d
      rw [hc', RVOperations.vrv_mul, mul_comm, ← mul_assoc, inv_mul_cancel₀, one_mul]
      intro h0
      exact U.essential_nonzero u 0 ((Values.vrv_eq_infinity_iff _).mp (h0.trans Values.infinity_eq_zero.symm))
    rw [hJ, hφ', RVOperations.vrv_mul]
  rv := by
    obtain ⟨ω, D, hD, hdim, hω⟩ := exists_definable_generic_RVJacobian hc C (Nat.zero_lt_succ 0)
      (rvFiniteEssentialIso e) U.essential_nonzero V.essential_nonzero
    refine ⟨D, hD, hdim, ?_⟩
    intro u hu
    have hj := hω u hu
    let R := (volumeCorrespondence (finiteIsoMap (rvFiniteEssentialIso e))).carrier
    change IsRVJacobianAt R (U.essential.obj.value u)
      (V.essential.obj.value (finiteIsoMap (rvFiniteEssentialIso e) u)) ((ω u).val 0) at hj
    have hc' : ∀ v : U.essential.obj.domain,
        V.essential.obj.value (finiteIsoMap (rvFiniteEssentialIso e) v) =
          fun i => U.essential.obj.value v i * d :=
      fun v => hcoord ⟨v.val, rvEssentialLabels_subset U.underlying.obj v.property⟩
    have hscale : ∀ z ∈ R, z (productRight 1 1 0) = z (productLeft 1 1 0) * d := by
      rintro z ⟨v, rfl⟩
      change productTuple (U.essential.obj.value v) (V.essential.obj.value (finiteIsoMap _ v))
        (productRight 1 1 0) =
        productTuple (U.essential.obj.value v) (V.essential.obj.value (finiteIsoMap _ v))
          (productLeft 1 1 0) * d
      rw [productTuple_left, productTuple_right, hc' v]
    rw [hc' u] at hj
    have h1 := rvJacobian_of_scaled_label R d hd hscale (U.essential.obj.value u)
      (fun i => (fun h => U.essential_nonzero u i (h ▸ RVOperations.zero_val))) ((ω u).val 0) hj
    have hratio : volumeRatio U V (rvFiniteEssentialIso e) u = d := by
      have hφ' : U.essentialForm.value u =
          V.essentialForm.value (finiteIsoMap (rvFiniteEssentialIso e) u) * d :=
        hφ ⟨u.val, rvEssentialLabels_subset U.underlying.obj u.property⟩
      rw [volumeRatio, hφ', mul_comm, mul_div_assoc,
        div_self (V.essentialForm_nonzero (finiteIsoMap (rvFiniteEssentialIso e) u)), mul_one]
    rw [hratio, hc' u]
    rw [h1] at hj
    exact hj

end FourierSection2.LabelScaling
