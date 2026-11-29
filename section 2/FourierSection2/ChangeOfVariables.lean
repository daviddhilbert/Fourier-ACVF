import FourierSection2.Forms
import Integration7.GammaFunJacobianAE
import Integration7.GammaFunJacobianLinearity
import Integration7.SelectedVolumeBaseRestrictions

/-!
# Change of variables on `fn(VFⁿ⁺¹, KRC)`

For a Γ-definable bijection `φ : X → Y` the transform `φ^jcb` transports a representative
along `φ` and divides its form by the Jacobian. Upstream (`Presentation.jacobian`) chooses the
Jacobian per representative; to act on functions the transform must depend only on the base
point, so here it uses the Jacobian value map of `φ` itself (`φ.pureJacobian`) through
upstream `Presentation.jacobianWith` (`jacPure`). Its fibre over `y = φ(x)` is the fibre of
the representative over `x` with the form multiplied by the constant `c(y)⁻¹`
(`jacPure_row_iso`, adapted from upstream `jacobianRowIso`), where `c(y)` is the Jacobian
density at `x`; `x` and `c(y)` lie in `dcl(S, y)` (upstream `inverse_point_gamma`,
`inverse_density_gamma`). So `φ^jcb F (y) = [c(y)⁻¹]₀ · F(x)` with `F(x)` base-changed from
`S⟨x⟩ ≤ S⟨y⟩` (`krcValue_jacPure`), and `0` outside `Y`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (rawVFSpace rawRVSpace rawMixedSpace vfValues)
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M) {n k : ℕ}

/-! ### Settings ordered by definable points -/

/-- If the coordinates of `x` lie in `S⟨y⟩`, then `S⟨x⟩ ≤ S⟨y⟩`. -/
theorem le_extendVF_of_mem {p q : ℕ} (x : Fin p → VFType (M := M)) (y : Fin q → VFType (M := M))
    (hx : ∀ i, (x i).val ∈ (S.extendVF y).base.real) : (S.extendVF x).Le (S.extendVF y) := by
  have hmono := closureBase_mono (B := ⟨S.base.real ∪ Set.range (fun j => (x j).val), S.base.gamma ∪ ∅⟩)
    (C := (S.extendVF y).base)
    (Set.union_subset (S.base_le_extendVF y).1 (by rintro z ⟨i, rfl⟩; exact hx i))
    (Set.union_subset (S.base_le_extendVF y).2 (Set.empty_subset _))
  have hreal : (S.extendVF x).base.real ⊆ (S.extendVF y).base.real := by
    have h := hmono.1
    rw [show (S.extendVF y).base = closureBase (S.extendVF y).base from
      (S.extendVF y).closureBase_base.symm, closureBase_idempotent] at h
    exact fun z hz => (S.extendVF y).closureBase_base ▸ h hz
  have hgamma : (S.extendVF x).base.gamma ⊆ (S.extendVF y).base.gamma := by
    have h := hmono.2
    rw [show (S.extendVF y).base = closureBase (S.extendVF y).base from
      (S.extendVF y).closureBase_base.symm, closureBase_idempotent] at h
    exact fun z hz => (S.extendVF y).closureBase_base ▸ h hz
  refine ⟨hreal, hgamma, ?_⟩
  have hsub : ((S.extendVF x).C.base : Set M) ∪ commonRealNames (S.extendVF x).base ⊆ (S.extendVF y).codes := by
    have hbig := gamma_names_containing_volume_context_contains (S.extendVF y).C (S.extendVF y).base
      (Set.Subset.refl _) (S.extendVF y).hΞ
    intro z hz
    apply hbig
    rcases hz with hz | hz | ⟨δ, hδ, rfl⟩
    · exact Or.inl (hreal hz)
    · exact Or.inl (hreal hz)
    · exact Or.inr (Or.inr ⟨δ, hgamma hδ, rfl⟩)
  intro z hz
  exact (Substructure.closure_le (L := LRV)).mpr hsub hz

/-- An element definable over `⟨C.base ∪ y, Ξ⟩` lies in `S⟨y⟩`. -/
theorem mem_extendVF_of_definable {q : ℕ} (y : Fin q → VFType (M := M)) {σ : SortTag} {b : M}
    (h : DefinableClosureAtBase (rowGammaBase S.base y) σ b) : b ∈ (S.extendVF y).base.real := by
  have hmem : b ∈ (closureBase (rowGammaBase S.base y)).real := ⟨σ, h⟩
  have hmono := closureBase_mono (B := rowGammaBase S.base y)
    (C := ⟨S.base.real ∪ Set.range (fun j => (y j).val), S.base.gamma ∪ ∅⟩)
    (Set.Subset.refl _) Set.subset_union_left
  exact hmono.1 hmem

/-! ### The canonical Jacobian transform of a representative -/

variable {X Y : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n}

/-- The Jacobian value of `φ` at the base point of `u`. -/
def pureJ (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (F : S.Rep n k) (hF : F.SupportedIn S.C S.Ξ S.hΞ X) :
    Map F.family.domain (DefSet.univ (rawVFSpace (M := M) 1) S.codes) :=
  (φ.pureJacobian S.hc S.C S.Ξ S.hΞ).comp
    ((pureVFEmptyGraphMap X.set).comp (mixedVFBaseSourceProjection F.family.domain hF))

theorem pureJ_apply (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (F : S.Rep n k)
    (hF : F.SupportedIn S.C S.Ξ S.hΞ X) (u : F.family.domain) :
    S.pureJ φ F hF u = φ.pureJacobian S.hc S.C S.Ξ S.hΞ (pureVFEmptyGraphMap X.set ⟨u.val.1, hF u⟩) := rfl

theorem pureJ_gamma (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (F : S.Rep n k)
    (hF : F.SupportedIn S.C S.Ξ S.hΞ X) :
    GammaGraphDefinable S.base (fun (p : Point (M := M) (n+1) F.arity) (z : Point (M := M) 1 0) =>
      ∃ u : F.family.domain, u.val = p ∧ (S.pureJ φ F hF u).val = z.1) := by
  let L := gammaLogicInput S.base
  have hJX := φ.pureJacobian_gamma S.hc S.C S.Ξ S.hΞ
  have hJX' := hJX.preimage_maps
    (mixedCoordinatePointMap (id : Fin (n+1) → Fin (n+1)) (Fin.elim0 : Fin 0 → Fin F.arity) S.base.real)
    (mixedCoordinatePointMap (id : Fin 1 → Fin 1) (id : Fin 0 → Fin 0) S.base.real)
  have hR := L.restrict_graph F.gamma.domain hJX'
  apply SpecialTransformations.Section5.GammaGraphDefinable.congr hR
  intro p z
  constructor
  · rintro ⟨hp, v, hv, hvz⟩
    let u : F.family.domain := ⟨p, hp⟩
    refine ⟨u, rfl, ?_⟩
    have hv' : v = pureVFEmptyGraphMap X.set ⟨u.val.1, hF u⟩ := by
      apply Subtype.ext
      rw [hv, pure_vf_empty_graph_map_value, mixedCoordinatePointMap_value]
      exact Prod.ext rfl (funext fun i => i.elim0)
    rw [pureJ_apply, ← hv']
    rw [hvz, mixedCoordinatePointMap_value]
    rfl
  · rintro ⟨u, rfl, hu⟩
    refine ⟨u.property, pureVFEmptyGraphMap X.set ⟨u.val.1, hF u⟩, ?_, ?_⟩
    · rw [pure_vf_empty_graph_map_value, mixedCoordinatePointMap_value]
      exact Prod.ext rfl (funext fun i => i.elim0)
    · rw [mixedCoordinatePointMap_value, ← pureJ_apply]
      exact hu

/-- **`φ^jcb F`** with the Jacobian of `φ` at the base point. -/
def jacPure (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (F : S.Rep n k)
    (hF : F.SupportedIn S.C S.Ξ S.hΞ X) : S.Rep n k :=
  F.jacobianWith S.hc S.C S.Ξ S.hΞ φ hF (S.pureJ φ F hF) (S.pureJ_gamma φ F hF)

variable (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (F : S.Rep n k) (hF : F.SupportedIn S.C S.Ξ S.hΞ X)

/-- The Jacobian density `c(y)` of `φ` at `φ⁻¹(y)`. -/
def jacDensity (y : Y.set) : CanonicalRV.RVSort M :=
  (jacobianValueDensityForm (φ.pureJacobian S.hc S.C S.Ξ S.hΞ)).value
    (pureVFEmptyGraphMap X.set (φ.map.inverse φ.bijective y))

theorem preimg_mem (y : Y.set) (i : Fin (n+1)) :
    ((φ.map.inverse φ.bijective y).val i).val ∈ (S.extendVF y.val).base.real :=
  S.mem_extendVF_of_definable y.val
    (definableClosure_of_gamma_vf_point (φ.inverse_point_gamma S.C S.Ξ S.hΞ y) i)

theorem jacDensity_mem (y : Y.set) : (S.jacDensity φ y).val ∈ (S.extendVF y.val).base.real :=
  S.mem_extendVF_of_definable y.val
    (definableClosure_of_gamma_rv_point (φ.inverse_density_gamma S.hc S.C S.Ξ S.hΞ y))

/-- `S⟨φ⁻¹(y)⟩ ≤ S⟨y⟩`. -/
theorem le_preimg (y : Y.set) : (S.extendVF (φ.map.inverse φ.bijective y).val).Le (S.extendVF y.val) :=
  S.le_extendVF_of_mem _ _ (S.preimg_mem φ y)

/-- `c(y)⁻¹ ∈ RV(S⟨y⟩)^×`. -/
def jacUnit (y : Y.set) : (S.extendVF y.val).RVUnit :=
  ⟨(S.jacDensity φ y)⁻¹, (S.extendVF y.val).base_inv_mem (S.jacDensity_mem φ y),
    inv_ne_zero ((jacobianValueDensityForm (φ.pureJacobian S.hc S.C S.Ξ S.hΞ)).nonzero _)⟩

theorem rowContext_preimg_subset (y : Y.set) :
    ((S.rowContext (φ.map.inverse φ.bijective y).val).base : Set M) ⊆ (S.extendVF y.val).codes :=
  (S.rowContext_subset _).trans (S.le_preimg φ y).codes

theorem rowBase_preimg_dominated (y : Y.set) :
    GammaBaseDominated (S.rowBase (φ.map.inverse φ.bijective y).val) (S.extendVF y.val).base :=
  GammaBaseDominated.of_subset ((S.rowBase_real_subset _).trans (S.le_preimg φ y).real)
    ((S.rowBase_gamma_subset _).trans (S.le_preimg φ y).gamma)

/-- The fibre of `F` over `φ⁻¹(y)`, as an object over `S⟨y⟩`. -/
def preimgRow (y : Y.set) : GammaVolumeObjects (S.extendVF y.val).base (S.extendVF y.val).codes k :=
  ⟨(F.family.rowInContext (φ.map.inverse φ.bijective y).val).extend (S.rowContext_preimg_subset φ y),
    ((F.gamma.row S.hc _).extend _).changeBase (S.rowBase_preimg_dominated φ y)⟩

/-- **The fibre of `φ^jcb F` over `y` is the fibre of `F` over `φ⁻¹(y)`, with its form
multiplied by `c(y)⁻¹`.** -/
def jacPureRowIso (y : Y.set) :
    RVVolumeIso ((S.extendVF y.val).rescaleObj (S.preimgRow φ F y) (S.jacUnit φ y)).val
      (((S.jacPure φ F hF).family.rowInContext y.val).extend (S.rowContext_subset y.val)) := by
  let x := φ.map.inverse φ.bijective y
  let U := ((S.extendVF y.val).rescaleObj (S.preimgRow φ F y) (S.jacUnit φ y)).val
  let V := ((S.jacPure φ F hF).family.rowInContext y.val).extend (S.rowContext_subset y.val)
  have hUV : U.underlying.obj.domain.carrier = V.underlying.obj.domain.carrier := by
    ext r
    exact (F.family.pushforwardBase_fibre φ.map φ.bijective hF y r).symm
  let e : U.underlying ≅ V.underlying := SpecialTransformations.Section4.rvFiniteIsoOfAmbient
    (U := U.underlying) (V := V.underlying) (SpecialTransformations.Section4.rvIsoOfCarrierEq
      U.underlying.obj.domain V.underlying.obj.domain U.underlying.obj.volume V.underlying.obj.volume
      hUV (fun _ => rfl))
  apply RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext y.val) e (fun _ => rfl)
  intro r
  let p : F.family.domain := ⟨(x.val, r.val), r.property⟩
  have hq : (mixedVFBaseMap φ.map F.family.domain hF).toImage p =
      (⟨(y.val, r.val), hUV.le r.property⟩ : (S.jacPure φ F hF).family.domain) := by
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (Map.apply_inverse φ.map φ.bijective y)) rfl
  have hconst : (jacobianValueDensityForm (S.pureJ φ F hF)).value p = S.jacDensity φ y :=
    jacobian_value_density_congr _ _ p _ rfl
  have h := jacobian_transported_form_value (mixedVFBaseMap φ.map F.family.domain hF).toImage
    (mixed_vf_base_map_to_image_bijective φ.map φ.bijective.1 F.family.domain hF)
    (S.pureJ φ F hF) F.family.form p
  rw [hq, hconst, div_eq_mul_inv, mul_comm] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **The value of `φ^jcb F` at `y ∈ Y`**: `[c(y)⁻¹]₀ · F(φ⁻¹(y))`, with `F(φ⁻¹(y))` base-changed
to `S⟨y⟩`. -/
theorem krcValue_jacPure (y : Y.set) :
    S.krcValue (S.jacPure φ F hF) y.val =
      (S.extendVF y.val).rv0 (S.jacUnit φ y) *
        krcExt (S.le_preimg φ y) (S.krcValue F (φ.map.inverse φ.bijective y).val) := by
  let S' := S.extendVF y.val
  let W := S.preimgRow φ F y
  have hU := (S'.rescaleObj W (S.jacUnit φ y)).property
  have hiso := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext y.val) S'.base
    (U := S'.rescaleObj W (S.jacUnit φ y))
    (V := ⟨_, (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (S.jacPure φ F hF) y.val).property⟩)
    (S.jacPureRowIso φ F hF y)
    (gamma_volume_iso_of_label_identity S.hc (S.jacPureRowIso φ F hF y) hU rfl (fun _ => rfl))
  have h1 : S.krcValue (S.jacPure φ F hF) y.val = S'.krcOf (k+1) (S'.rvClass (S'.toObj (S'.rescaleObj W (S.jacUnit φ y)))) :=
    congrArg (S'.krcOf (k+1)) hiso.symm
  rw [h1, S'.krcOf_rescale, krcValue, rowValue, krcExt_krcOf, classExt_rvClass]
  congr 2

/-- **`φ^jcb F` vanishes outside `Y`.** -/
theorem krcValue_jacPure_outside (y : Fin (n+1) → VFType (M := M)) (hy : y ∉ Y.set.carrier) :
    S.krcValue (S.jacPure φ F hF) y = 0 := by
  have hE := selected_jacobian_row_empty_outside S.codeContext F.family φ.map φ.bijective hF y hy
  have h0 : S.rowValue (S.jacPure φ F hF) y = 0 := by
    rw [HK.gammaNamedRV_zero_eq]
    let Cy := S.extCodeContext y
    have hU : (S.rowObject (S.jacPure φ F hF) y).val.underlying.obj.domain.carrier = ∅ := hE
    have hV : (HK.gammaEmpty (S.extendVF y).C (S.extendVF y).Ξ (S.extendVF y).hΞ (k+1)).val.underlying.obj.domain.carrier = ∅ := rfl
    refine gammaVolumeBlowupClass_iso S.hc Cy (S.extendVF y).base
      (U := ⟨_, (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (S.jacPure φ F hF) y).property⟩)
      (V := ⟨_, (HK.RVVolumeObject.Gamma.positive_iff _).mp
        (HK.gammaEmpty (S.extendVF y).C (S.extendVF y).Ξ (S.extendVF y).hΞ (k+1)).property⟩)
      (RVVolumeIso.of_empty S.hc Cy _ _ hU hV) ?_
    apply SpecialTransformations.Section5.GammaGraphDefinable.congr
      (FiniteRV.gamma_empty_graph (B := (S.extendVF y).base) _ _)
    intro p q
    constructor
    · exact False.elim
    · rintro ⟨u, _, _⟩
      exact (hU.le (SpecialTransformations.Section9.rvEssentialLabels_subset _ u.property)).elim
  rw [krcValue, h0, krcOf, map_zero, map_zero, KRCRing.ofDegree_zero]

/-! ### The integral of `φ^jcb F` -/

set_option maxHeartbeats 1000000 in
/-- Off the Jacobian discrepancy locus, `jacPure` and upstream's `jacobian` have the same fibre
class. -/
theorem rowValue_jacobian_eq (y : Y.set)
    (hgood : ∀ u : F.family.domain, (F.jacobianValue S.hc S.C S.Ξ S.hΞ φ hF u).val 0 ≠
        (φ.pureJacobian S.hc S.C S.Ξ S.hΞ (pureVFEmptyGraphMap X.set ⟨u.val.1, hF u⟩)).val 0 →
          u.val.1 ≠ (φ.map.inverse φ.bijective y).val) :
    S.rowValue (F.jacobian S.hc S.C S.Ξ S.hΞ φ hF) y.val = S.rowValue (S.jacPure φ F hF) y.val := by
  let S' := S.extendVF y.val
  let W := S.preimgRow φ F y
  have hU := (S'.rescaleObj W (S.jacUnit φ y)).property
  have hconst : ∀ u : F.family.domain, u.val.1 = (φ.map.inverse φ.bijective y).val →
      (jacobianValueDensityForm (F.jacobianValue S.hc S.C S.Ξ S.hΞ φ hF)).value u = S.jacDensity φ y := by
    intro u hu
    have hux : (⟨u.val.1, hF u⟩ : X.set) = φ.map.inverse φ.bijective y := Subtype.ext hu
    apply jacobian_value_density_congr
    rw [← hux]
    by_contra hne
    exact hgood u hne hu
  let e1 := GammaFun.jacobianRowIso S.hc S.C S.Ξ S.hΞ F φ hF y (S.extCodeContext y.val)
    (S.rowContext_preimg_subset φ y) (S.rowContext_subset y.val) (S.jacDensity φ y)
    (S.jacUnit φ y).mem_codes (S.jacUnit φ y).ne_zero hconst
  have h1 := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext y.val) S'.base
    (U := S'.rescaleObj W (S.jacUnit φ y))
    (V := ⟨_, (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (F.jacobian S.hc S.C S.Ξ S.hΞ φ hF) y.val).property⟩)
    e1 (gamma_volume_iso_of_label_identity S.hc e1 hU rfl (fun _ => rfl))
  have h2 := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext y.val) S'.base
    (U := S'.rescaleObj W (S.jacUnit φ y))
    (V := ⟨_, (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (S.jacPure φ F hF) y.val).property⟩)
    (S.jacPureRowIso φ F hF y)
    (gamma_volume_iso_of_label_identity S.hc (S.jacPureRowIso φ F hF y) hU rfl (fun _ => rfl))
  exact h1.symm.trans h2

theorem jacobian_ae_jacPure :
    GammaFun.AEEquivalent S.hc S.C S.Ξ S.hΞ (F.jacobian S.hc S.C S.Ξ S.hΞ φ hF) (S.jacPure φ F hF) := by
  obtain ⟨E', hE', hgood⟩ := GammaFun.jacobian_ae_exceptional S.hc S.C S.Ξ S.hΞ F F φ hF hF
    (GammaFun.GammaVFSet.empty S.C S.Ξ S.hΞ n) (GammaFun.gamma_vf_set_empty_small S.C S.Ξ S.hΞ n)
  refine ⟨E', hE', fun y hy => ?_⟩
  by_cases hyY : y ∈ Y.set.carrier
  · obtain ⟨_, hgF, _⟩ := hgood ⟨y, hyY⟩ hy
    have h := S.rowsEquivalent_of_rowValue_eq _ _ y (S.rowValue_jacobian_eq φ F hF ⟨y, hyY⟩ hgF)
    exact (gammaVolumeBlowupClass_eq_iff S.hc _ _).mpr h
  · let Cy := vfParameterVolumeContext S.codeContext y
    let By := rowGammaBase S.base y
    have hF0 := selected_jacobian_row_empty_outside S.codeContext F.family φ.map φ.bijective hF y hyY
    apply (gammaVolumeBlowupClass_eq_iff S.hc Cy By).mpr
    refine GammaVolumeBlowupEquivalent.of_iso Cy By (RVVolumeIso.of_empty S.hc Cy _ _ hF0 hF0) ?_
    apply SpecialTransformations.Section5.GammaGraphDefinable.congr (FiniteRV.gamma_empty_graph (B := By) _ _)
    intro p q
    constructor
    · exact False.elim
    · rintro ⟨u, _, _⟩
      exact (hF0.le (SpecialTransformations.Section9.rvEssentialLabels_subset _ u.property)).elim

/-- **Change of variables for the canonical transform:** `∫ φ^jcb F = ∫ F`. -/
theorem integralKRC_jacPure : S.integralKRC (S.jacPure φ F hF) = S.integralKRC F := by
  have h : (S.jacPure φ F hF).integral S.hc S.C S.Ξ S.hΞ S.generated =
      F.integral S.hc S.C S.Ξ S.hΞ S.generated :=
    (GammaFun.presentation_integral_ae S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 _ _
      (S.jacobian_ae_jacPure φ F hF)).symm.trans
      (GammaFun.presentation_jacobian_integral S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 F φ hF)
  rw [integralKRC, integralKRC, GammaFun.presentation_appended_eq_of_integral S.hc S.C S.Ξ S.hΞ
    S.generated S.γ S.hγ S.hγ1 _ _ h]

/-! ### Restriction to `X` -/

omit φ hF in
/-- The part of a representative over `X`. -/
abbrev overX (X : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n) (F : S.Rep n k) : S.Rep n k :=
  F.overBase S.C S.Ξ S.hΞ X

omit φ hF in
theorem overX_supported (X : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n) (F : S.Rep n k) :
    (S.overX X F).SupportedIn S.C S.Ξ S.hΞ X :=
  selected_volume_family_on_base_supported F.family X.set

omit φ hF in
theorem krcValue_overX_mem (X : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n) (F : S.Rep n k)
    (x : Fin (n+1) → VFType (M := M)) (hx : x ∈ X.set.carrier) :
    S.krcValue (S.overX X F) x = S.krcValue F x := by
  let e := (selectedVolumeOnBaseRowIso S.hc F.family X.set x hx).extend (S.rowContext_subset x)
  have hU := (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (S.overX X F) x).property
  have h := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
    (U := ⟨_, hU⟩) (V := ⟨_, (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject F x).property⟩) e
    (gamma_volume_iso_of_label_identity S.hc e hU rfl (fun _ => rfl))
  exact congrArg ((S.extendVF x).krcOf (k+1)) h

omit φ hF in
theorem krcValue_overX_not_mem (X : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n) (F : S.Rep n k)
    (x : Fin (n+1) → VFType (M := M)) (hx : x ∉ X.set.carrier) :
    S.krcValue (S.overX X F) x = 0 := by
  have hU : (S.rowObject (S.overX X F) x).val.underlying.obj.domain.carrier = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro r hr
    exact hx ((selected_volume_family_on_base_mem F.family X.set (x, r)).mp hr).2
  have h0 : S.rowValue (S.overX X F) x = 0 := by
    rw [HK.gammaNamedRV_zero_eq]
    let Cx := S.extCodeContext x
    have hV : (HK.gammaEmpty (S.extendVF x).C (S.extendVF x).Ξ (S.extendVF x).hΞ (k+1)).val.underlying.obj.domain.carrier = ∅ := rfl
    refine gammaVolumeBlowupClass_iso S.hc Cx (S.extendVF x).base
      (U := ⟨_, (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (S.overX X F) x).property⟩)
      (V := ⟨_, (HK.RVVolumeObject.Gamma.positive_iff _).mp
        (HK.gammaEmpty (S.extendVF x).C (S.extendVF x).Ξ (S.extendVF x).hΞ (k+1)).property⟩)
      (RVVolumeIso.of_empty S.hc Cx _ _ hU hV) ?_
    apply SpecialTransformations.Section5.GammaGraphDefinable.congr
      (FiniteRV.gamma_empty_graph (B := (S.extendVF x).base) _ _)
    intro p q
    constructor
    · exact False.elim
    · rintro ⟨u, _, _⟩
      exact (hU.le (SpecialTransformations.Section9.rvEssentialLabels_subset _ u.property)).elim
  rw [krcValue, h0, krcOf, map_zero, map_zero, KRCRing.ofDegree_zero]

/-! ### `φ^jcb` on functions -/

omit F hF in
/-- `φ^jcb` of a homogeneous term: its part over `X`, transformed. -/
def jacAny (F : S.AnyRep n) : S.AnyRep n :=
  ⟨F.1, S.jacPure φ (S.overX X F.2) (S.overX_supported X F.2)⟩

omit F hF in
/-- The part over `X` of a homogeneous term. -/
def overAny (F : S.AnyRep n) : S.AnyRep n := ⟨F.1, S.overX X F.2⟩

omit F hF in
theorem krcValue_jacAny_mem (F : S.AnyRep n) (y : Y.set) :
    S.krcValue (S.jacAny φ F).2 y.val = (S.extendVF y.val).rv0 (S.jacUnit φ y) *
      krcExt (S.le_preimg φ y) (S.krcValue F.2 (φ.map.inverse φ.bijective y).val) := by
  have h := S.krcValue_jacPure φ (S.overX X F.2) (S.overX_supported X F.2) y
  rw [S.krcValue_overX_mem X F.2 _ (φ.map.inverse φ.bijective y).property] at h
  exact h

omit F hF in
theorem krcValue_jacAny_not_mem (F : S.AnyRep n) (y : Fin (n+1) → VFType (M := M))
    (hy : y ∉ Y.set.carrier) : S.krcValue (S.jacAny φ F).2 y = 0 :=
  S.krcValue_jacPure_outside φ _ _ y hy

omit F hF in
theorem integralKRC_jacAny (F : S.AnyRep n) :
    S.integralKRC (S.jacAny φ F).2 = S.integralKRC (S.overAny (X := X) F).2 :=
  S.integralKRC_jacPure φ _ _

namespace FRep

variable {S}

omit F hF in
/-- `φ^jcb` of a representative. -/
def jacobian (P : S.FRep n) : S.FRep n := ⟨P.pos.map (S.jacAny φ), P.neg.map (S.jacAny φ)⟩

omit φ F hF in
/-- The part over `X` of a representative. -/
def overX (X : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n) (P : S.FRep n) : S.FRep n :=
  ⟨P.pos.map (S.overAny (X := X)), P.neg.map (S.overAny (X := X))⟩

omit F hF in
theorem value_jacobian_mem (P : S.FRep n) (y : Y.set) :
    (P.jacobian φ).value y.val = (S.extendVF y.val).rv0 (S.jacUnit φ y) *
      krcExt (S.le_preimg φ y) (P.value (φ.map.inverse φ.bijective y).val) := by
  simp only [value, jacobian, listValue, List.map_map, Function.comp_def, S.krcValue_jacAny_mem φ,
    map_sub, map_list_sum, List.sum_map_mul_left, mul_sub]

omit F hF in
theorem value_jacobian_not_mem (P : S.FRep n) (y : Fin (n+1) → VFType (M := M)) (hy : y ∉ Y.set.carrier) :
    (P.jacobian φ).value y = 0 := by
  simp only [value, jacobian, listValue, List.map_map, Function.comp_def, S.krcValue_jacAny_not_mem φ _ y hy,
    List.map_const', List.sum_replicate, smul_zero, sub_self]

omit F hF in
theorem integral_jacobian (P : S.FRep n) : (P.jacobian φ).integral = (P.overX X).integral := by
  simp only [integral, jacobian, overX, listIntegral, List.map_map, Function.comp_def, S.integralKRC_jacAny φ]

omit φ F hF in
theorem value_overX (X : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n) (P : S.FRep n) (x : Fin (n+1) → VFType (M := M))
    (hx : x ∈ X.set.carrier) : (P.overX X).value x = P.value x := by
  simp only [value, overX, listValue, List.map_map, Function.comp_def, overAny, S.krcValue_overX_mem X _ x hx]

omit φ F hF in
theorem value_overX_not_mem (X : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n) (P : S.FRep n)
    (x : Fin (n+1) → VFType (M := M)) (hx : x ∉ X.set.carrier) : (P.overX X).value x = 0 := by
  simp only [value, overX, listValue, List.map_map, Function.comp_def, overAny, S.krcValue_overX_not_mem X _ x hx,
    List.map_const', List.sum_replicate, smul_zero, sub_self]

end FRep

namespace Fn

variable {S}

omit F hF in
/-- **`φ^jcb` on `fn(VFⁿ⁺¹, KRC)`**: transport along `φ`, the form divided by the
Jacobian of `φ`. -/
def jacobian (f : S.Fn n) : S.Fn n :=
  Quotient.map (FRep.jacobian φ) (fun P Q (h : ∀ z, P.value z = Q.value z) y => by
    by_cases hy : y ∈ Y.set.carrier
    · have h1 := FRep.value_jacobian_mem φ P ⟨y, hy⟩
      have h2 := FRep.value_jacobian_mem φ Q ⟨y, hy⟩
      exact h1.trans ((congrArg (fun t => (S.extendVF y).rv0 (S.jacUnit φ ⟨y, hy⟩) *
        krcExt (S.le_preimg φ ⟨y, hy⟩) t) (h _)).trans h2.symm)
    · exact (FRep.value_jacobian_not_mem φ P y hy).trans (FRep.value_jacobian_not_mem φ Q y hy).symm) f

omit F hF in
/-- **`(φ^jcb f)(y) = [c(y)⁻¹]₀ · f(φ⁻¹(y))`** for `y ∈ Y`, with `c(y)` the Jacobian density of
`φ` at `φ⁻¹(y)`. -/
theorem value_jacobian_mem (f : S.Fn n) (y : Y.set) :
    (jacobian φ f).value y.val = (S.extendVF y.val).rv0 (S.jacUnit φ y) *
      krcExt (S.le_preimg φ y) (f.value (φ.map.inverse φ.bijective y).val) := by
  induction f using Quotient.inductionOn with
  | h P => exact FRep.value_jacobian_mem φ P y

omit F hF in
theorem value_jacobian_not_mem (f : S.Fn n) (y : Fin (n+1) → VFType (M := M)) (hy : y ∉ Y.set.carrier) :
    (jacobian φ f).value y = 0 := by
  induction f using Quotient.inductionOn with
  | h P => exact FRep.value_jacobian_not_mem φ P y hy

omit F hF in
/-- **Change of variables**: for `f` supported in `X`, `∫_X f = ∫_Y φ^jcb(f)`. -/
theorem integral_jacobian (f : S.Fn n) (hf : f ∈ onSet X.set.carrier) :
    (jacobian φ f).integral = f.integral := by
  induction f using Quotient.inductionOn with
  | h P =>
    change (P.jacobian φ).integral = P.integral
    rw [FRep.integral_jacobian]
    apply S.lemmaA_general
    intro x _
    by_cases hx : x ∈ X.set.carrier
    · exact FRep.value_overX X P x hx
    · rw [FRep.value_overX_not_mem X P x hx]
      exact (hf x hx).symm

end Fn

end Setting

end FourierSection2
