import FourierSection3.ConvBounded
import Integration7.GammaFunAppendedFullLifts
import Integration7.GammaFunIntegrationFormula

/-!
# Volumes of spheres and closed balls: `∫ 𝟙_{v = γ} = 𝐚_γ`, `∫ 𝟙_{𝔠(0,γ)} = 𝐜_γ`

The same computation as `BallVolumes.lean`, with the sphere `v⁻¹(γ) = {x : v(x) = γ}` and Section 2's
annulus object (`annulusSet`, `annulusCoef`, `aBall`) in place of the open ball: the full lift of
`𝟙_{v⁻¹(γ)}` is Γ-isomorphic to the lift of `(point) × (sphere_γ)`, so `∫ 𝟙_{v⁻¹(γ)} = 𝐚_γ`
(`integral_sphere`); with `𝔠(0, γ) = 𝔬(0, γ) ⊔ v⁻¹(γ)`, `∫ 𝟙_{𝔠(0,γ)} = 𝐨_γ + 𝐚_γ = 𝐜_γ`
(`integral_closedBall`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) in
/-- The sphere `v⁻¹(γ) = {x : v(x) = γ}` as a definable subset of `VF`. -/
def sphereVF (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) : VFSet S 0 where
  carrier := {x | vval (x 0) = γ.val}
  gamma := by
    have hC := gamma_sphereRV (B := S.base) γ hγ (S0 := S.codes) (gammaRep γ) (S.gammaRep_mem hγ)
      (gammaRep_vrv γ)
    have h := (SpecialTransformations.Section5.gammaLogicInput S.base).preimage_real (rvPointMap S.base.real) hC
    convert h using 1
    ext p
    constructor
    · intro hp
      refine ⟨⟨p, Set.mem_univ _⟩, rfl, ?_⟩
      rw [rvPointMap_value]
      show iLe (CanonicalRV.encodedRv (p.1 0)).val (gammaRep γ).val ∧ iLe (gammaRep γ).val (CanonicalRV.encodedRv (p.1 0)).val
      rw [← Values.vrv_le_iff, ← Values.vrv_le_iff, gammaRep_vrv]
      exact ⟨le_of_eq hp, ge_of_eq hp⟩
    · rintro ⟨q, rfl, hq⟩
      rw [rvPointMap_value] at hq
      change iLe (CanonicalRV.encodedRv (q.val.1 0)).val (gammaRep γ).val ∧
        iLe (gammaRep γ).val (CanonicalRV.encodedRv (q.val.1 0)).val at hq
      rw [← Values.vrv_le_iff, ← Values.vrv_le_iff, gammaRep_vrv] at hq
      exact le_antisymm hq.1 hq.2

variable (S : Setting M) (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma)

/-- The full lift of the indicator representative of the ball. -/
abbrev sphereLift : PositiveVFVolumeObject (M := M) S.codes (appendVolumeDegree (0+1) 0) :=
  (indRep S (sphereVF S γ hγ)).family.appendedFullLift

theorem appended_perm_castAdd_sph :
    (appendedToOriginalVolumePermutation (0+1) 0) (Fin.castAdd (0+1) (0 : Fin (0+1))) = 1 := by decide
theorem appended_perm_natAdd_sph :
    (appendedToOriginalVolumePermutation (0+1) 0) (Fin.natAdd (0+1) (0 : Fin (0+1))) = 0 := by decide
theorem appended_perm_one'_sph : (appendedToOriginalVolumePermutation 1 0) 1 = 0 := by decide
theorem appended_perm_zero'_sph : (appendedToOriginalVolumePermutation 1 0) 0 = 1 := by decide

theorem fin1_eq_zero_sph (i : Fin (0+1)) : i = 0 := Fin.ext (by have := i.isLt; omega)

/-- **The full lift of `𝟙_{𝔬(0,γ)}`.** -/
theorem mem_sphereLift (z : Fin 2 → VFType (M := M)) (r : Fin 1 → CanonicalRV.RVSort M) :
    (z, r) ∈ (sphereLift S γ hγ).domain.carrier ↔
      (r 0 = 1 ∧ vval (z 1) = γ.val) ∧ CanonicalRV.encodedRv (z 0) = r 0 := by
  show (z, r) ∈ (indRep S (sphereVF S γ hγ)).family.appendedFullLift.domain.carrier ↔ _
  delta SelectedVFVolumeFamily.appendedFullLift
  unfold PositiveVFVolumeObject.permuteVF
  dsimp only
  rw [mem_mixed_vf_permutation_domain]
  unfold PositiveVFVolumeObject.reindexDegree
  dsimp only
  unfold SelectedVFVolumeFamily.fullLift
  dsimp only
  rw [mem_selected_rv_vf_tail_lift]
  have hdom : ∀ q, q ∈ (indRep S (sphereVF S γ hγ)).family.domain.carrier ↔ q ∈ indCarrier S (sphereVF S γ hγ) :=
    fun q => Iff.rfl
  have hsel : ∀ i, (indRep S (sphereVF S γ hγ)).family.selected i = i := fun _ => rfl
  rw [hdom]
  have hx : ∀ i : Fin (0+1), (z ∘ ⇑(appendedToOriginalVolumePermutation (0+1) 0).symm.symm) (Fin.castAdd (0+1) i) = z 1 := by
    intro i; rw [fin1_eq_zero_sph i, Equiv.symm_symm, Function.comp_apply, appended_perm_castAdd_sph]
  have hy : ∀ i : Fin (0+1), (z ∘ ⇑(appendedToOriginalVolumePermutation (0+1) 0).symm.symm) (Fin.natAdd (0+1) i) = z 0 := by
    intro i; rw [fin1_eq_zero_sph i, Equiv.symm_symm, Function.comp_apply, appended_perm_natAdd_sph]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := S.unitCarrier_one (n := 0) (_, r) h1
      exact congrFun this 0
    · have e : (fun i : Fin (0+1) => (z ∘ ⇑(appendedToOriginalVolumePermutation (0+1) 0).symm.symm)
          (Fin.castAdd (0+1) i)) 0 = z 1 := hx 0
      rw [← e]; exact h2
    · have := congrFun h3 0
      exact (congrArg CanonicalRV.encodedRv (hy 0).symm).trans this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (r 0).val = iRVOne
      rw [h1]; exact RVOperations.one_val
    · exact (congrArg vval (hx 0)).trans h2
    · funext i
      rw [fin1_eq_zero_sph i]
      exact (congrArg CanonicalRV.encodedRv (hy 0)).trans h3

/-! ### The lift of `point × cone_γ` -/

/-- `W = (point) × (cone_γ)`: labels `s ∈ cone_γ`, value `(1, s)`, form `1`. -/
abbrev sphereW : S.RVObjects ((0+1)+(0+1)) := (S.toObj S.pointCoef).product S.hc (S.toObj (S.annulusCoef hγ))

theorem sphereW_domain : (sphereW S γ hγ).val.underlying.obj.domain =
    SpecialTransformations.Section4.rvProductDomain
      (SpecialTransformations.DefinableGeometry.DefSet.univ (SpecialTransformations.Section4.rawRVSpace (M := M) 0) S.codes)
      (S.annulusSet hγ) := rfl

theorem sphereW_value (u) : (sphereW S γ hγ).val.underlying.obj.value u =
    SpecialTransformations.Section4.rvAppend (fun _ => 1)
      ((SpecialTransformations.Section4.rvUnpack _ _ u).val.2) := rfl

theorem mem_annulusSet_iff (t : CanonicalRV.RVSort M) :
    (fun _ : Fin 1 => t) ∈ (S.annulusSet hγ).carrier ↔ Values.vrv t = γ.val := by
  show iLe t.val (gammaRep γ).val ∧ iLe (gammaRep γ).val t.val ↔ _
  rw [← Values.vrv_le_iff, ← Values.vrv_le_iff, gammaRep_vrv]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

theorem mem_liftW_of_sph (z : Fin 2 → VFType (M := M)) (h0 : CanonicalRV.encodedRv (z 0) = 1)
    (h1 : vval (z 1) = γ.val) :
    (z, fun _ : Fin (0+1) => CanonicalRV.encodedRv (z 1)) ∈ (rvVolumeLift (sphereW S γ hγ).val).domain.carrier := by
  let a : SpecialTransformations.DefinableGeometry.DefSet.univ
      (SpecialTransformations.Section4.rawRVSpace (M := M) 0) S.codes := ⟨Fin.elim0, Set.mem_univ _⟩
  let b : S.annulusSet hγ := ⟨fun _ => CanonicalRV.encodedRv (z 1), (mem_annulusSet_iff S γ hγ _).mpr h1⟩
  refine ⟨SpecialTransformations.Section4.rvPackPair _ _ a b, ?_, ?_⟩
  · funext i
    rw [fin1_eq_zero_sph i]
    show Fin.append (Fin.elim0 : Fin 0 → CanonicalRV.RVSort M) (fun _ : Fin 1 => CanonicalRV.encodedRv (z 1))
      (Fin.natAdd 0 0) = CanonicalRV.encodedRv (z 1)
    rw [Fin.append_right]
  · rw [sphereW_value, SpecialTransformations.Section4.rvUnpack_pair]
    funext i
    match i with
    | ⟨0, _⟩ => exact h0.symm
    | ⟨1, _⟩ => rfl

theorem of_mem_liftW_sph (z : Fin 2 → VFType (M := M)) (s : Fin (0+1) → CanonicalRV.RVSort M)
    (h : (z, s) ∈ (rvVolumeLift (sphereW S γ hγ).val).domain.carrier) :
    (CanonicalRV.encodedRv (z 0) = 1 ∧ vval (z 1) = γ.val) ∧ s = fun _ => CanonicalRV.encodedRv (z 1) := by
  obtain ⟨u, hu, hv⟩ := h
  obtain ⟨a, b, rfl⟩ := SpecialTransformations.Section4.exists_rvPackPair _ _ u
  rw [sphereW_value, SpecialTransformations.Section4.rvUnpack_pair] at hv
  have hv0 := congrFun hv 0
  have hv1 := congrFun hv 1
  have hb : b.val = fun _ => CanonicalRV.encodedRv (z 1) := by
    funext i; rw [fin1_eq_zero_sph i]; exact hv1
  have hs : s = b.val := by
    refine hu.symm.trans ?_
    funext i
    rw [fin1_eq_zero_sph i]
    show Fin.append (show Fin 0 → CanonicalRV.RVSort M from a.val) (show Fin 1 → CanonicalRV.RVSort M from b.val)
      (Fin.natAdd 0 (0 : Fin 1)) = (show Fin 1 → CanonicalRV.RVSort M from b.val) 0
    rw [Fin.append_right]
  refine ⟨⟨hv0.symm, ?_⟩, hs.trans hb⟩
  have := b.property
  rw [hb] at this
  exact (mem_annulusSet_iff S γ hγ _).mp this

/-! ### The relabelling `(z; r) ↦ (z; rv(z_j))` -/

section Relabel

open SpecialTransformations.Section4 (rawMixedSpace mixedValues mixedValues_decode mixedValues_injective
  mixedValues_mem_domain)
open SpecialTransformations.DefinableGeometry (Map DefSet)

variable {S0 : Set M} {n : ℕ}

/-- `(z; r) ↦ (z; rv(z_j))` on `VFⁿ × RV¹`, a definable map. -/
def relabelMap_sph (j : Fin n) (A : DefSet (rawMixedSpace (M := M) n 1) S0) :
    Map A (DefSet.univ (rawMixedSpace (M := M) n 1) S0) := by
  let P := rawMixedSpace (M := M) n 1
  let Q := rawMixedSpace (M := M) n 1
  let F (z : P.Index → M) : Q.Index → M :=
    Sum.elim (fun i => z (.inl i)) (fun _ => iRv (z (.inl j)))
  have hcode (c : P.domain) :
      mixedValues ((P.decode c).1, fun _ : Fin 1 => CanonicalRV.encodedRv ((P.decode c).1 j)) = F c.val := by
    have hc := mixedValues_decode c
    funext i
    cases i with
    | inl i => exact congrFun hc (.inl i)
    | inr _ => exact congrArg iRv (congrFun hc (.inl j))
  have hdom (c : P.domain) : F c.val ∈ Q.domain := by
    rw [← hcode c]
    exact mixedValues_mem_domain _
  refine Map.ofCodes A (fun a => (a.1, fun _ => CanonicalRV.encodedRv (a.1 j))) F ?_ hdom ?_
  · intro i
    cases i with
    | inl i => exact Set.DefinableFun.proj LRV
    | inr _ =>
      exact (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
        (show S0.DefinableMap LRV (fun z : Fin n ⊕ Fin 1 → M => ![z (.inl j)]) from
          by intro k; fin_cases k; exact Set.DefinableFun.proj LRV)
  · intro c
    apply mixedValues_injective
    exact (mixedValues_decode ⟨F c.val, hdom c⟩).trans (hcode c).symm

theorem relabelMap_val_sph (j : Fin n) (A : DefSet (rawMixedSpace (M := M) n 1) S0) (a : A) :
    (relabelMap_sph j A a).val = (a.val.1, fun _ => CanonicalRV.encodedRv (a.val.1 j)) := rfl

end Relabel

/-- **The relabelling map from the full lift of `𝟙_{𝔬(0,γ)}` onto the lift of `W`.** -/
def sphereLiftMap : SpecialTransformations.DefinableGeometry.Map (sphereLift S γ hγ).domain
    (rvVolumeLift (sphereW S γ hγ).val).domain :=
  (relabelMap_sph 1 (sphereLift S γ hγ).domain).corestrict (fun p => by
    have hp := (mem_sphereLift S γ hγ p.val.1 p.val.2).mp p.property
    rw [relabelMap_val_sph]
    exact mem_liftW_of_sph S γ hγ p.val.1 (hp.2.trans hp.1.1) hp.1.2)

theorem sphereLiftMap_val (p) : (sphereLiftMap S γ hγ p).val =
    (p.val.1, fun _ => CanonicalRV.encodedRv (p.val.1 1)) := rfl

theorem sphereLiftMap_bijective : Function.Bijective (sphereLiftMap S γ hγ) := by
  constructor
  · intro p q h
    have h1 := congrArg (fun t => t.val.1) h
    simp only [sphereLiftMap_val] at h1
    have hp := (mem_sphereLift S γ hγ p.val.1 p.val.2).mp p.property
    have hq := (mem_sphereLift S γ hγ q.val.1 q.val.2).mp q.property
    apply Subtype.ext
    refine Prod.ext h1 ?_
    funext i
    rw [fin1_eq_zero_sph i, hp.1.1, hq.1.1]
  · intro q
    have hq := of_mem_liftW_sph S γ hγ q.val.1 q.val.2 q.property
    have hmem : (q.val.1, fun _ : Fin 1 => (1 : CanonicalRV.RVSort M)) ∈ (sphereLift S γ hγ).domain.carrier :=
      (mem_sphereLift S γ hγ _ _).mpr ⟨⟨rfl, hq.1.2⟩, hq.1.1⟩
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    rw [sphereLiftMap_val]
    exact Prod.ext rfl hq.2.symm

theorem sphereLift_form (p : (sphereLift S γ hγ).domain) :
    (sphereLift S γ hγ).form.value p = (show Fin 1 → CanonicalRV.RVSort M from p.val.2) 0 := by
  show (indRep S (sphereVF S γ hγ)).family.appendedFullLift.form.value p = _
  delta SelectedVFVolumeFamily.appendedFullLift
  rw [PositiveVFVolumeObject.permuteVF_density]
  rfl

theorem liftW_form_sph (q : (rvVolumeLift (sphereW S γ hγ).val).domain) :
    (rvVolumeLift (sphereW S γ hγ).val).form.value q = 1 * 1 := rfl

/-- **The full lift of `𝟙_{𝔬(0,γ)}` is isomorphic to the lift of `W`.** -/
def sphereLiftIso : VFVolumeIso (sphereLift S γ hγ) (rvVolumeLift (sphereW S γ hγ).val) :=
  VFVolumeIso.of_bijection (VFVolumeBijection.of_preserving_vf_and_density S.hc S.codeContext
    (sphereLiftMap S γ hγ) (sphereLiftMap_bijective S γ hγ) (fun _ => rfl) (fun p => by
      rw [sphereLift_form, liftW_form_sph, one_mul]
      exact ((mem_sphereLift S γ hγ p.val.1 p.val.2).mp p.property).1.1))

section PointMap

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

/-- `(z; r) ↦ (z; rv(z₁))` on `VF² × RV`, a real-definable point map. -/
def relabelPointMap_sph (Sx : Set M) :
    Map (PresentedSet.univ (pointSpace (M := M) 2 1) Sx) (PresentedSet.univ (pointSpace (M := M) 2 1) Sx) :=
  Map.ofCodes _
    (fun q => (q.1, fun _ => CanonicalRV.encodedRv (show VF (M := M) from q.1 1)))
    (fun z => Sum.elim (fun i => z (.inl i)) (fun _ => rvCode (z (.inl 1))))
    (by
      intro i
      cases i with
      | inl i => exact rawProj (α := Fin 2 ⊕ Fin 1) Sx (Sum.inl i)
      | inr _ => exact rvCode_definable (α := Fin 2 ⊕ Fin 1) Sx (Sum.inl 1))
    (by
      intro q
      refine ⟨fun i => q.property.1 i, fun i => ?_⟩
      simp only [Sum.elim_inr, Function.comp_apply]
      rw [rvCode_eq _ (by simpa [Function.comp_def, sortEval, iVF] using q.property.1 1)]
      exact rv_mem inferInstance (by simpa [Function.comp_def, sortEval, iVF] using q.property.1 1))
    (by
      intro q
      refine Prod.ext rfl ?_
      funext i
      apply Subtype.ext
      exact rvCode_eq _ (q.property.1 1))

theorem relabelPointMap_value_sph (Sx : Set M) (q : PresentedSet.univ (pointSpace (M := M) 2 1) Sx) :
    (relabelPointMap_sph Sx q).val = (q.val.1, fun _ => CanonicalRV.encodedRv (show VF (M := M) from q.val.1 1)) := rfl

end PointMap

theorem sphereLiftIso_gamma : (sphereLiftIso S γ hγ).GammaDefinable S.base := by
  have hU := GammaFun.presentation_appended_full_lift_gamma S.hc S.C S.Ξ S.hΞ (indRep S (sphereVF S γ hγ))
  have hW := rv_volume_lift_gamma S.hc S.codeContext (gamma_named_code_context_base S.C S.Ξ S.hΞ)
    ((HK.RVVolumeObject.Gamma.positive_iff _).mp (sphereW S γ hγ).property)
  refine ⟨hU.domain, hW.domain, ?_⟩
  have hg := (SpecialTransformations.Section5.gammaLogicInput S.base).restrict_graph hU.domain
    (gamma_global_map_graph (B := S.base) (relabelPointMap_sph S.base.real))
  apply SpecialTransformations.Section5.GammaGraphDefinable.congr hg
  intro p q
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨⟨p, hp⟩, rfl, ?_⟩
    rw [← hq, relabelPointMap_value_sph]
    rfl
  · rintro ⟨u, rfl, hq⟩
    refine ⟨u.property, ?_⟩
    rw [← hq, relabelPointMap_value_sph]
    rfl

end FourierSection3

/-! ### The integral -/

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma)

theorem appendedIntegral_sphere :
    (indRep S (sphereVF S γ hγ)).appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated =
      S.rvClass (sphereW S γ hγ) := by
  let F := indRep S (sphereVF S γ hγ)
  let U := F.family.appendedFullLift
  have hU : VFVolumeObjectGamma U S.base := GammaFun.presentation_appended_full_lift_gamma S.hc S.C S.Ξ S.hΞ F
  have hsmall := (Cardinal.mk_le_mk_of_subset (gamma_named_code_context_base S.C S.Ξ S.hΞ)).trans_lt
    S.codeContext.small
  obtain ⟨E, hE, -⟩ := generated_base_standard_contraction_exists (B := S.base) S.codeContext.saturated
    S.codeContext.model00 hsmall S.generated (gamma_named_code_context_base S.C S.Ξ S.hΞ)
    (nativeMixedVolumeDomain S.hc U.densityGraph.domain) hU.densityGraph (Equiv.refl _)
  have h1 := GammaFun.presentation_appended_full_lift S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 F
    (F.contraction S.hc S.C S.Ξ S.hΞ S.generated) (F.contraction_gamma S.hc S.C S.Ξ S.hΞ S.generated) E hE
  obtain ⟨P, ⟨e, he⟩, h2⟩ := GammaNamed.gamma_lift_contraction_comparison S.hc S.codeContext S.base
    (gamma_named_code_context_base S.C S.Ξ S.hΞ) S.hΞ S.generated (gamma_named_code_context_names S.C S.Ξ S.hΞ)
    (fun x hx => gamma_named_code_context_generic S.C S.Ξ S.hΞ S.hc x hx) S.γ S.hγ S.hγ1 U hU E hE
  have h12 := h1.trans S.hc (h2.symm S.hc)
  -- the appended integral is the class of `P`
  have hP : F.appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated =
      gammaVolumeBlowupClass S.hc S.codeContext S.base P :=
    (gammaVolumeBlowupClass_eq_iff S.hc S.codeContext S.base).mpr
      (h12.descend S.hc S.codeContext (gamma_named_code_context_names S.C S.Ξ S.hΞ))
  -- `𝕃 P ≅ 𝕃 W`
  let Pobj : S.RVObjects ((0+1)+(0+1)) := ⟨P.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr P.property⟩
  have hlift : S.liftClass Pobj = S.liftClass (sphereW S γ hγ) := by
    apply (gammaVFVolumeClass_eq_iff S.hc S.codeContext S.base).mpr
    exact ⟨(e.symm S.hc S.codeContext).trans S.hc S.codeContext (sphereLiftIso S γ hγ),
      (he.symm S.hc S.codeContext).trans S.hc S.codeContext (sphereLiftIso_gamma S γ hγ)⟩
  have hcls := (S.theorem_2_13_lift Pobj (sphereW S γ hγ)).mpr hlift
  rw [hP]
  exact hcls

/-- **The integral of the indicator representative of `𝔬(0, γ)` is `𝐪⁻¹ 𝐨_γ`.** -/
theorem integralKRC_indRep_sphere :
    S.integralKRC (indRep S (sphereVF S γ hγ)) = S.qInv * S.aBall hγ := by
  rw [integralKRC, appendedIntegral_sphere]
  show S.krcOf ((0+1)+(0+1)) (S.rvClass ((S.toObj S.pointCoef).product S.hc (S.toObj (S.annulusCoef hγ)))) = _
  have e := HK.gammaNamedRVMul_class S.hc S.C S.Ξ S.hΞ (S.toObj S.pointCoef) (S.toObj (S.annulusCoef hγ))
  calc S.krcOf ((0+1)+(0+1)) (S.rvClass ((S.toObj S.pointCoef).product S.hc (S.toObj (S.annulusCoef hγ))))
      = S.krcOf ((0+1)+(0+1)) (GradedMonoid.GMul.mul (S.rvClass (S.toObj S.pointCoef))
          (S.rvClass (S.toObj (S.annulusCoef hγ)))) := congrArg _ e.symm
    _ = S.krcOf (0+1) (S.rvClass (S.toObj S.pointCoef)) * S.krcOf (0+1) (S.rvClass (S.toObj (S.annulusCoef hγ))) :=
        (S.krcOf_mul _ _).symm
    _ = S.qInv * S.aBall hγ := by rw [krcOf_point]; rfl

/-- **`∫ 𝟙_{𝔬(0,γ)} = 𝐨_γ`** for `γ ∈ Γ(S)` (Notation 2.15, Convention 2.17). -/
theorem integral_sphere : (indicator S (sphereVF S γ hγ)).integral = S.aBall hγ := by
  rw [indicator, Fn.integral_smul, Fn.integral_ofRep, integralKRC_indRep_sphere, ← mul_assoc, S.q_mul_qInv,
    one_mul]

/-- **`𝟙_{𝔠(0,γ)}`** on `VF`: `𝟙_{𝔬(0,γ)} + 𝟙_{v⁻¹(γ)}`. -/
def closedBallInd : S.Fn 0 := indicator S (ballVF S γ hγ) + indicator S (sphereVF S γ hγ)

theorem closedBallInd_value (x : Fin (0+1) → VFType (M := M)) :
    (closedBallInd S γ hγ).value x = if γ.val ≤ vval (x 0) then 1 else 0 := by
  have hv := Fn.value_add (indicator S (ballVF S γ hγ)) (indicator S (sphereVF S γ hγ)) x
  refine hv.trans ?_
  by_cases h1 : γ.val < vval (x 0)
  · have h2 : ¬ vval (x 0) = γ.val := ne_of_gt h1
    have e : (if γ.val ≤ vval (x 0) then (1 : (S.extendVF x).KRC) else 0) = 1 := if_pos (le_of_lt h1)
    rw [e]
    exact (congrArg₂ (· + ·) (value_indicator_mem S (ballVF S γ hγ) x h1)
      (value_indicator_not_mem S (sphereVF S γ hγ) x h2)).trans (add_zero _)
  · by_cases h2 : vval (x 0) = γ.val
    · have e : (if γ.val ≤ vval (x 0) then (1 : (S.extendVF x).KRC) else 0) = 1 := if_pos (le_of_eq h2.symm)
      rw [e]
      exact (congrArg₂ (· + ·) (value_indicator_not_mem S (ballVF S γ hγ) x h1)
        (value_indicator_mem S (sphereVF S γ hγ) x h2)).trans (zero_add _)
    · have h3 : ¬ γ.val ≤ vval (x 0) := fun h3 => h2 (le_antisymm (not_lt.mp h1) h3)
      have e : (if γ.val ≤ vval (x 0) then (1 : (S.extendVF x).KRC) else 0) = 0 := if_neg h3
      rw [e]
      exact (congrArg₂ (· + ·) (value_indicator_not_mem S (ballVF S γ hγ) x h1)
        (value_indicator_not_mem S (sphereVF S γ hγ) x h2)).trans (add_zero _)

/-- **`∫ 𝟙_{𝔠(0,γ)} = 𝐜_γ`.** -/
theorem integral_closedBall : (closedBallInd S γ hγ).integral = S.cBall hγ := by
  rw [closedBallInd, Fn.integral_add, integral_ball, integral_sphere]
  rfl

end FourierSection3
