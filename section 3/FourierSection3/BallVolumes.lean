import FourierSection3.Permutations
import Integration7.GammaFunAppendedFullLifts
import Integration7.GammaFunIntegrationFormula

/-!
# Volumes of balls: `∫ 𝟙_{𝔬(0,γ)} = 𝐨_γ` (Notation 2.15, Convention 2.17)

Section 2 proves the volumes of `𝔐`, `𝔒`, `𝒰` only on classes. Here the integral of the indicator
function of the ball `𝔬(0, γ) = {x : v(x) > γ}`, `γ ∈ Γ(S)`, is computed:

1. the appended full lift of the indicator representative is
   `U = {(z₀, z₁; r) : r = 1, v(z₁) > γ, rv(z₀) = r}` (`mem_ballLift`);
2. relabelling `r ↦ rv(z₁)` is a Γ-definable VF volume isomorphism from `U` onto the lift of the
   RV object `W = (point) × (cone_γ)` (`ballLiftIso`);
3. upstream's comparison of a full lift with its contractions (`presentation_appended_full_lift`,
   `gamma_lift_contraction_comparison`) and Theorem 2.13 (`theorem_2_13_lift`) identify the
   integral with the class of `W`, i.e. `[pt][cone_γ] = 𝐪⁻¹ 𝐨_γ`;
4. with the normalization `𝟙 = 𝐪 · indRep`, `∫ 𝟙_{𝔬(0,γ)} = 𝐨_γ` (`integral_ball`), and
   `vol(𝔐) = 𝐨₀ = 𝐪⁻¹` (`integral_mm`).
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

variable (S : Setting M) (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma)

/-- The full lift of the indicator representative of the ball. -/
abbrev ballLift : PositiveVFVolumeObject (M := M) S.codes (appendVolumeDegree (0+1) 0) :=
  (indRep S (ballVF S γ hγ)).family.appendedFullLift

theorem appended_perm_castAdd :
    (appendedToOriginalVolumePermutation (0+1) 0) (Fin.castAdd (0+1) (0 : Fin (0+1))) = 1 := by decide
theorem appended_perm_natAdd :
    (appendedToOriginalVolumePermutation (0+1) 0) (Fin.natAdd (0+1) (0 : Fin (0+1))) = 0 := by decide
theorem appended_perm_one' : (appendedToOriginalVolumePermutation 1 0) 1 = 0 := by decide
theorem appended_perm_zero' : (appendedToOriginalVolumePermutation 1 0) 0 = 1 := by decide

theorem fin1_eq_zero (i : Fin (0+1)) : i = 0 := Fin.ext (by have := i.isLt; omega)

/-- **The full lift of `𝟙_{𝔬(0,γ)}`.** -/
theorem mem_ballLift (z : Fin 2 → VFType (M := M)) (r : Fin 1 → CanonicalRV.RVSort M) :
    (z, r) ∈ (ballLift S γ hγ).domain.carrier ↔
      (r 0 = 1 ∧ γ.val < vval (z 1)) ∧ CanonicalRV.encodedRv (z 0) = r 0 := by
  show (z, r) ∈ (indRep S (ballVF S γ hγ)).family.appendedFullLift.domain.carrier ↔ _
  delta SelectedVFVolumeFamily.appendedFullLift
  unfold PositiveVFVolumeObject.permuteVF
  dsimp only
  rw [mem_mixed_vf_permutation_domain]
  unfold PositiveVFVolumeObject.reindexDegree
  dsimp only
  unfold SelectedVFVolumeFamily.fullLift
  dsimp only
  rw [mem_selected_rv_vf_tail_lift]
  have hdom : ∀ q, q ∈ (indRep S (ballVF S γ hγ)).family.domain.carrier ↔ q ∈ indCarrier S (ballVF S γ hγ) :=
    fun q => Iff.rfl
  have hsel : ∀ i, (indRep S (ballVF S γ hγ)).family.selected i = i := fun _ => rfl
  rw [hdom]
  have hx : ∀ i : Fin (0+1), (z ∘ ⇑(appendedToOriginalVolumePermutation (0+1) 0).symm.symm) (Fin.castAdd (0+1) i) = z 1 := by
    intro i; rw [fin1_eq_zero i, Equiv.symm_symm, Function.comp_apply, appended_perm_castAdd]
  have hy : ∀ i : Fin (0+1), (z ∘ ⇑(appendedToOriginalVolumePermutation (0+1) 0).symm.symm) (Fin.natAdd (0+1) i) = z 0 := by
    intro i; rw [fin1_eq_zero i, Equiv.symm_symm, Function.comp_apply, appended_perm_natAdd]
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
    · exact lt_of_lt_of_eq h2 (congrArg vval (hx 0).symm)
    · funext i
      rw [fin1_eq_zero i]
      exact (congrArg CanonicalRV.encodedRv (hy 0)).trans h3

/-! ### The lift of `point × cone_γ` -/

/-- `W = (point) × (cone_γ)`: labels `s ∈ cone_γ`, value `(1, s)`, form `1`. -/
abbrev ballW : S.RVObjects ((0+1)+(0+1)) := (S.toObj S.pointCoef).product S.hc (S.toObj (S.ballCoef hγ))

theorem ballW_domain : (ballW S γ hγ).val.underlying.obj.domain =
    SpecialTransformations.Section4.rvProductDomain
      (SpecialTransformations.DefinableGeometry.DefSet.univ (SpecialTransformations.Section4.rawRVSpace (M := M) 0) S.codes)
      (S.ballSet hγ) := rfl

theorem ballW_value (u) : (ballW S γ hγ).val.underlying.obj.value u =
    SpecialTransformations.Section4.rvAppend (fun _ => 1)
      ((SpecialTransformations.Section4.rvUnpack _ _ u).val.2) := rfl

theorem mem_ballSet_iff (t : CanonicalRV.RVSort M) :
    (fun _ : Fin 1 => t) ∈ (S.ballSet hγ).carrier ↔ γ.val < Values.vrv t := by
  show ¬ iLe t.val (gammaRep γ).val ↔ _
  rw [← Values.vrv_le_iff, gammaRep_vrv, not_le]

theorem mem_liftW_of (z : Fin 2 → VFType (M := M)) (h0 : CanonicalRV.encodedRv (z 0) = 1)
    (h1 : γ.val < vval (z 1)) :
    (z, fun _ : Fin (0+1) => CanonicalRV.encodedRv (z 1)) ∈ (rvVolumeLift (ballW S γ hγ).val).domain.carrier := by
  let a : SpecialTransformations.DefinableGeometry.DefSet.univ
      (SpecialTransformations.Section4.rawRVSpace (M := M) 0) S.codes := ⟨Fin.elim0, Set.mem_univ _⟩
  let b : S.ballSet hγ := ⟨fun _ => CanonicalRV.encodedRv (z 1), (mem_ballSet_iff S γ hγ _).mpr h1⟩
  refine ⟨SpecialTransformations.Section4.rvPackPair _ _ a b, ?_, ?_⟩
  · funext i
    rw [fin1_eq_zero i]
    show Fin.append (Fin.elim0 : Fin 0 → CanonicalRV.RVSort M) (fun _ : Fin 1 => CanonicalRV.encodedRv (z 1))
      (Fin.natAdd 0 0) = CanonicalRV.encodedRv (z 1)
    rw [Fin.append_right]
  · rw [ballW_value, SpecialTransformations.Section4.rvUnpack_pair]
    funext i
    match i with
    | ⟨0, _⟩ => exact h0.symm
    | ⟨1, _⟩ => rfl

theorem of_mem_liftW (z : Fin 2 → VFType (M := M)) (s : Fin (0+1) → CanonicalRV.RVSort M)
    (h : (z, s) ∈ (rvVolumeLift (ballW S γ hγ).val).domain.carrier) :
    (CanonicalRV.encodedRv (z 0) = 1 ∧ γ.val < vval (z 1)) ∧ s = fun _ => CanonicalRV.encodedRv (z 1) := by
  obtain ⟨u, hu, hv⟩ := h
  obtain ⟨a, b, rfl⟩ := SpecialTransformations.Section4.exists_rvPackPair _ _ u
  rw [ballW_value, SpecialTransformations.Section4.rvUnpack_pair] at hv
  have hv0 := congrFun hv 0
  have hv1 := congrFun hv 1
  have hb : b.val = fun _ => CanonicalRV.encodedRv (z 1) := by
    funext i; rw [fin1_eq_zero i]; exact hv1
  have hs : s = b.val := by
    refine hu.symm.trans ?_
    funext i
    rw [fin1_eq_zero i]
    show Fin.append (show Fin 0 → CanonicalRV.RVSort M from a.val) (show Fin 1 → CanonicalRV.RVSort M from b.val)
      (Fin.natAdd 0 (0 : Fin 1)) = (show Fin 1 → CanonicalRV.RVSort M from b.val) 0
    rw [Fin.append_right]
  refine ⟨⟨hv0.symm, ?_⟩, hs.trans hb⟩
  have := b.property
  rw [hb] at this
  exact (mem_ballSet_iff S γ hγ _).mp this

/-! ### The relabelling `(z; r) ↦ (z; rv(z_j))` -/

section Relabel

open SpecialTransformations.Section4 (rawMixedSpace mixedValues mixedValues_decode mixedValues_injective
  mixedValues_mem_domain)
open SpecialTransformations.DefinableGeometry (Map DefSet)

variable {S0 : Set M} {n : ℕ}

/-- `(z; r) ↦ (z; rv(z_j))` on `VFⁿ × RV¹`, a definable map. -/
def relabelMap (j : Fin n) (A : DefSet (rawMixedSpace (M := M) n 1) S0) :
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

theorem relabelMap_val (j : Fin n) (A : DefSet (rawMixedSpace (M := M) n 1) S0) (a : A) :
    (relabelMap j A a).val = (a.val.1, fun _ => CanonicalRV.encodedRv (a.val.1 j)) := rfl

end Relabel

/-- **The relabelling map from the full lift of `𝟙_{𝔬(0,γ)}` onto the lift of `W`.** -/
def ballLiftMap : SpecialTransformations.DefinableGeometry.Map (ballLift S γ hγ).domain
    (rvVolumeLift (ballW S γ hγ).val).domain :=
  (relabelMap 1 (ballLift S γ hγ).domain).corestrict (fun p => by
    have hp := (mem_ballLift S γ hγ p.val.1 p.val.2).mp p.property
    rw [relabelMap_val]
    exact mem_liftW_of S γ hγ p.val.1 (hp.2.trans hp.1.1) hp.1.2)

theorem ballLiftMap_val (p) : (ballLiftMap S γ hγ p).val =
    (p.val.1, fun _ => CanonicalRV.encodedRv (p.val.1 1)) := rfl

theorem ballLiftMap_bijective : Function.Bijective (ballLiftMap S γ hγ) := by
  constructor
  · intro p q h
    have h1 := congrArg (fun t => t.val.1) h
    simp only [ballLiftMap_val] at h1
    have hp := (mem_ballLift S γ hγ p.val.1 p.val.2).mp p.property
    have hq := (mem_ballLift S γ hγ q.val.1 q.val.2).mp q.property
    apply Subtype.ext
    refine Prod.ext h1 ?_
    funext i
    rw [fin1_eq_zero i, hp.1.1, hq.1.1]
  · intro q
    have hq := of_mem_liftW S γ hγ q.val.1 q.val.2 q.property
    have hmem : (q.val.1, fun _ : Fin 1 => (1 : CanonicalRV.RVSort M)) ∈ (ballLift S γ hγ).domain.carrier :=
      (mem_ballLift S γ hγ _ _).mpr ⟨⟨rfl, hq.1.2⟩, hq.1.1⟩
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    rw [ballLiftMap_val]
    exact Prod.ext rfl hq.2.symm

theorem ballLift_form (p : (ballLift S γ hγ).domain) :
    (ballLift S γ hγ).form.value p = (show Fin 1 → CanonicalRV.RVSort M from p.val.2) 0 := by
  show (indRep S (ballVF S γ hγ)).family.appendedFullLift.form.value p = _
  delta SelectedVFVolumeFamily.appendedFullLift
  rw [PositiveVFVolumeObject.permuteVF_density]
  rfl

theorem liftW_form (q : (rvVolumeLift (ballW S γ hγ).val).domain) :
    (rvVolumeLift (ballW S γ hγ).val).form.value q = 1 * 1 := rfl

/-- **The full lift of `𝟙_{𝔬(0,γ)}` is isomorphic to the lift of `W`.** -/
def ballLiftIso : VFVolumeIso (ballLift S γ hγ) (rvVolumeLift (ballW S γ hγ).val) :=
  VFVolumeIso.of_bijection (VFVolumeBijection.of_preserving_vf_and_density S.hc S.codeContext
    (ballLiftMap S γ hγ) (ballLiftMap_bijective S γ hγ) (fun _ => rfl) (fun p => by
      rw [ballLift_form, liftW_form, one_mul]
      exact ((mem_ballLift S γ hγ p.val.1 p.val.2).mp p.property).1.1))

section PointMap

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

/-- `(z; r) ↦ (z; rv(z₁))` on `VF² × RV`, a real-definable point map. -/
def relabelPointMap (Sx : Set M) :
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

theorem relabelPointMap_value (Sx : Set M) (q : PresentedSet.univ (pointSpace (M := M) 2 1) Sx) :
    (relabelPointMap Sx q).val = (q.val.1, fun _ => CanonicalRV.encodedRv (show VF (M := M) from q.val.1 1)) := rfl

end PointMap

theorem ballLiftIso_gamma : (ballLiftIso S γ hγ).GammaDefinable S.base := by
  have hU := GammaFun.presentation_appended_full_lift_gamma S.hc S.C S.Ξ S.hΞ (indRep S (ballVF S γ hγ))
  have hW := rv_volume_lift_gamma S.hc S.codeContext (gamma_named_code_context_base S.C S.Ξ S.hΞ)
    ((HK.RVVolumeObject.Gamma.positive_iff _).mp (ballW S γ hγ).property)
  refine ⟨hU.domain, hW.domain, ?_⟩
  have hg := (SpecialTransformations.Section5.gammaLogicInput S.base).restrict_graph hU.domain
    (gamma_global_map_graph (B := S.base) (relabelPointMap S.base.real))
  apply SpecialTransformations.Section5.GammaGraphDefinable.congr hg
  intro p q
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨⟨p, hp⟩, rfl, ?_⟩
    rw [← hq, relabelPointMap_value]
    rfl
  · rintro ⟨u, rfl, hq⟩
    refine ⟨u.property, ?_⟩
    rw [← hq, relabelPointMap_value]
    rfl

end FourierSection3

/-! ### The integral -/

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma)

theorem appendedIntegral_ball :
    (indRep S (ballVF S γ hγ)).appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated =
      S.rvClass (ballW S γ hγ) := by
  let F := indRep S (ballVF S γ hγ)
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
  have hlift : S.liftClass Pobj = S.liftClass (ballW S γ hγ) := by
    apply (gammaVFVolumeClass_eq_iff S.hc S.codeContext S.base).mpr
    exact ⟨(e.symm S.hc S.codeContext).trans S.hc S.codeContext (ballLiftIso S γ hγ),
      (he.symm S.hc S.codeContext).trans S.hc S.codeContext (ballLiftIso_gamma S γ hγ)⟩
  have hcls := (S.theorem_2_13_lift Pobj (ballW S γ hγ)).mpr hlift
  rw [hP]
  exact hcls

/-- **The integral of the indicator representative of `𝔬(0, γ)` is `𝐪⁻¹ 𝐨_γ`.** -/
theorem integralKRC_indRep_ball :
    S.integralKRC (indRep S (ballVF S γ hγ)) = S.qInv * S.oBall hγ := by
  rw [integralKRC, appendedIntegral_ball]
  show S.krcOf ((0+1)+(0+1)) (S.rvClass ((S.toObj S.pointCoef).product S.hc (S.toObj (S.ballCoef hγ)))) = _
  have e := HK.gammaNamedRVMul_class S.hc S.C S.Ξ S.hΞ (S.toObj S.pointCoef) (S.toObj (S.ballCoef hγ))
  calc S.krcOf ((0+1)+(0+1)) (S.rvClass ((S.toObj S.pointCoef).product S.hc (S.toObj (S.ballCoef hγ))))
      = S.krcOf ((0+1)+(0+1)) (GradedMonoid.GMul.mul (S.rvClass (S.toObj S.pointCoef))
          (S.rvClass (S.toObj (S.ballCoef hγ)))) := congrArg _ e.symm
    _ = S.krcOf (0+1) (S.rvClass (S.toObj S.pointCoef)) * S.krcOf (0+1) (S.rvClass (S.toObj (S.ballCoef hγ))) :=
        (S.krcOf_mul _ _).symm
    _ = S.qInv * S.oBall hγ := by rw [krcOf_point]; rfl

/-- **`∫ 𝟙_{𝔬(0,γ)} = 𝐨_γ`** for `γ ∈ Γ(S)` (Notation 2.15, Convention 2.17). -/
theorem integral_ball : (indicator S (ballVF S γ hγ)).integral = S.oBall hγ := by
  rw [indicator, Fn.integral_smul, Fn.integral_ofRep, integralKRC_indRep_ball, ← mul_assoc, S.q_mul_qInv,
    one_mul]

/-- **`vol(𝔐) = 𝐨₀ = 𝐪⁻¹`.** -/
theorem integral_mm : (indicator S (mmVF S)).integral = S.qInv := by
  have h := integral_ball S 1 S.gamma_one_mem
  rw [S.oBall_of_unit (RVUnit.one S) S.gamma_one_mem (by
    show (1 : Values.Gamma (M := M)).val = Values.vrv (1 : CanonicalRV.RVSort M)
    rw [RVOperations.vrv_one, Values.gamma_val_one]), S.rv0_one', one_mul] at h
  exact h

end FourierSection3
