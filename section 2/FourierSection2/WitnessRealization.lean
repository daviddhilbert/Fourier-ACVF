import FourierSection2.SchemaPresentations
import FourierSection2.Transport
import Integration7.GammaCoefficientNativeObjects
import Integration7.GammaVolumeObjectGraphPromotion
import Integration7.RVCoordinateDensityPresentations
import Integration7.GammaRVMapInverseGraphs
import Integration7.NativeVolumeDomains
import Integration7.VolumeFamilyHeadIntegrals

/-!
# Every class over `S⟨x⟩` is the value at `x` of a representative over `S` (for Lemma A)

An object `W` of `µRV[d+1]` over `S⟨x⟩` is Γ-definable over `⟨C.base ∪ x, Ξ⟩`. Promotion
(`gamma_volume_object_promotion_from_graphs`) gives a schema `σ` over the base, valid at `x`,
whose row at `x` is `W`; the representative `schemaRep σ` then has the class of `W` as its
value at `x` (`witness_realized`). The comparison goes through the coordinate-density form of
`W` (`rvCoordinateDensityNativeObject`): both it and the fibre of `schemaRep σ` at `x` consist
of the points `(t, r, w)` with `r` in `W`, `t` its label and `w` its density.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier VF RV)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

open SchemaPresentation

/-- **The domain of the coordinate-density form.** -/
theorem mem_coordinateDensity_domain (hc : CanonicalStructure.IsCanonical (M := M))
    (C : BaseContext M) {k : ℕ} (U : PositiveRVVolumeObject (M := M) (C.base : Set M) k)
    (q : Fin ((k+1)+(U.underlying.obj.arity+1)) → CanonicalRV.RVSort M) :
    q ∈ (rvCoordinateDensityNativeObject hc C U).underlying.obj.domain.carrier ↔
      ∃ u : U.underlying.obj.domain,
        q = rvAppend (U.underlying.obj.value u) (rvAppend u.val (U.form.map u).val) := by
  rw [show q ∈ (rvCoordinateDensityNativeObject hc C U).underlying.obj.domain.carrier ↔
      (Fin.elim0, q) ∈ carrier (rvCoordinateDensityNativeDomain hc C U) from
    mem_rawVolumeContractionLabels hc _ q]
  change (Fin.elim0 ∈ Set.univ ∧ q ∈ (rvCoordinateDensityPresentation C U).underlying.obj.domain.carrier) ↔ _
  simp only [Set.mem_univ, true_and]
  have key : ∀ u : U.underlying.obj.domain,
      ((IntegrationInACVF.Section6.canonicalRVKeyMap U.densityGraph.underlying.obj) ((appendRVVolumeDensity U).toImage u)).val =
        rvAppend (U.underlying.obj.value u) (rvAppend u.val (U.form.map u).val) := by
    intro u
    have hp : rvVolumeDensityProjection U ((appendRVVolumeDensity U).toImage u) = u :=
      Map.inverse_apply _ _ u
    show rvAppend (U.underlying.obj.volume (rvVolumeDensityProjection U
      ((appendRVVolumeDensity U).toImage u))).val ((appendRVVolumeDensity U) u).val = _
    rw [hp]
    rfl
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ := v.property
    refine ⟨u, ?_⟩
    have hvu : v = (appendRVVolumeDensity U).toImage u := Subtype.ext hu.symm
    subst hvu
    exact hv.symm.trans (key u)
  · rintro ⟨u, rfl⟩
    exact ⟨(appendRVVolumeDensity U).toImage u, key u⟩

omit [M ⊨ Axioms.ACVF] in
/-- An augmented tuple is the concatenation of its blocks. -/
theorem blocks_append {a k : ℕ} (q : Fin ((k+1)+(a+1)) → CanonicalRV.RVSort M) :
    q = rvAppend (q ∘ jT a k) (rvAppend (q ∘ jR a k) (q ∘ jW a k)) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · simp [rvAppend, jT, Fin.append_left]
  · refine Fin.addCases (fun j' => ?_) (fun j'' => ?_) j
    · simp [rvAppend, jR, Fin.append_left, Fin.append_right]
    · have hj : j'' = 0 := Subsingleton.elim _ _
      subst hj
      simp [rvAppend, jW, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem append_blocks {a k : ℕ} (t : Fin (k+1) → CanonicalRV.RVSort M) (r : Fin a → CanonicalRV.RVSort M)
    (w : Fin 1 → CanonicalRV.RVSort M) :
    rvAppend t (rvAppend r w) ∘ jT a k = t ∧ rvAppend t (rvAppend r w) ∘ jR a k = r ∧
      rvAppend t (rvAppend r w) ∘ jW a k = w := by
  refine ⟨?_, ?_, ?_⟩
  · funext l; simp [rvAppend, jT, Fin.append_left]
  · funext j; simp [rvAppend, jR, Fin.append_left, Fin.append_right]
  · funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp [rvAppend, jW, Fin.append_right]

namespace Setting

variable (S : Setting M)

/-- **Every class over `S⟨x⟩` is the value at `x` of a representative over `S`.** -/
theorem witness_realized {n d : ℕ} (x : Fin (n+1) → VFType (M := M))
    (W : (S.extendVF x).RVObjects (d+1)) :
    ∃ (a : ℕ) (σ : GammaRVVolumeSchema S.base (n+1) a d (fun _ => .vf)),
      σ.valid (vfValues x) ∧ (S.extendVF x).rvClass W = S.rowValue (S.schemaRep σ) x := by
  let U := W.val
  have hU : VolumeObjectGamma U (S.extendVF x).base := (HK.RVVolumeObject.Gamma.positive_iff _).mp W.property
  -- reduce the Γ-base from `S⟨x⟩` to `⟨C.base ∪ x, Ξ⟩`
  let B₀ : Base (M := M) := ⟨S.base.real ∪ Set.range (fun j => (x j).val), S.base.gamma ∪ ∅⟩
  have hred : GammaDefinableBaseReduction (S.extendVF x).base B₀ := closureBaseReduction B₀
  have hU0 : VolumeObjectGamma U (S.rowBase x) :=
    (hred.volumeObject hU).changeBase (GammaBaseDominated.of_subset (Set.Subset.refl _) (by simp [B₀]))
  -- promote `W` to a schema over the base
  obtain ⟨σ, hσ, hrow⟩ := gamma_volume_object_promotion_from_graphs (B := S.base)
    (sp := fun _ => .vf) S.hc (S.extCodeContext x) S.C.uncountable.le S.C.saturated S.C.small S.hΞ
    (vfValues x) (fun i => (x i).property) U hU0.coordinates.domain hU0.coordinates hU0.density
  refine ⟨_, σ, hσ, ?_⟩
  -- the coordinate-density form of `W` and the fibre of `schemaRep σ` have the same points
  let W0 := rvCoordinateDensityNativeObject S.hc (S.extCodeContext x) U
  have hW0 : VolumeObjectGamma W0 (S.extendVF x).base := hU.rvCoordinateDensityNative S.hc _
  let Z := (S.rowObject (S.schemaRep σ) x).val
  have hVW : W0.underlying.obj.domain.carrier = Z.underlying.obj.domain.carrier := by
    ext q
    rw [mem_coordinateDensity_domain]
    change _ ↔ (x, q) ∈ carrierSet σ
    rw [mem_carrierSet]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨h1, h2, h3⟩ := append_blocks (U.underlying.obj.value u) u.val (U.form.map u).val
      refine ⟨hσ, ?_, ?_⟩
      · rw [h1, h2]; exact (hrow.volume_iff _ _).mpr ⟨u, rfl, rfl⟩
      · rw [h2, h3]; exact (hrow.density_iff _ _).mpr ⟨u, rfl, rfl⟩
    · rintro ⟨_, hv, hd⟩
      obtain ⟨u, hu, hut⟩ := (hrow.volume_iff _ _).mp hv
      obtain ⟨u', hu', huw⟩ := (hrow.density_iff _ _).mp hd
      have huu : u' = u := Subtype.ext (hu'.trans hu.symm)
      subst huu
      refine ⟨u', ?_⟩
      rw [blocks_append q, ← hut, ← hu, ← huw]
  let e2 : RVVolumeIso W0 Z := RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext x)
    (rvFiniteIsoOfAmbient (U := W0.underlying) (V := Z.underlying)
      (rvIsoOfCarrierEq W0.underlying.obj.domain Z.underlying.obj.domain
        W0.underlying.obj.volume Z.underlying.obj.volume hVW (fun _ => rfl)))
    (fun _ => rfl) (fun _ => rfl)
  have h1 := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
    (U := ⟨U, hU⟩) (V := ⟨W0, hW0⟩) _ (rv_coordinate_density_native_iso_gamma S.hc _ hU)
  have h2 := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
    (U := ⟨W0, hW0⟩)
    (V := ⟨Z, (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (S.schemaRep σ) x).property⟩)
    e2 (gamma_volume_iso_of_label_identity S.hc e2 hW0 rfl (fun _ => rfl))
  exact h1.trans h2

end Setting

end FourierSection2
