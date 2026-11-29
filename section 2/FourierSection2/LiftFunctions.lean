import FourierSection2.Supports
import Integration7.GammaCoefficientLiftIsos
import Integration7.GammaFunJacobianCoefficients

/-!
# Integrals of indicators of lifts (base case for the volumes of Example 2.18)

The integral of a representative is defined through upstream's appended integrals (standard
contractions of its density graph). To compute a concrete integral, the comparison of
`presentation_left_product_appended_integral` is reused: if the appended full lift of a
presentation `F` is `Γ`-isomorphic to the lift of a `Γ`-object `U`, then `∫ F = [U]`
(`appendedIntegral_eq_of_lift_iso`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open SpecialTransformations.Section4 (rvProductDomain mem_rvProductDomain rvAppend tupleRV rvUnpack)

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M)

set_option maxHeartbeats 3200000 in
/-- **The integral of a presentation whose appended full lift is a lift.** -/
theorem appendedIntegral_eq_of_lift_iso {n k : ℕ} (F : S.Rep n k)
    (U : GammaVolumeObjects S.base S.codes (appendVolumeDegree (n+1) k))
    (e : VFVolumeIso F.family.appendedFullLift (rvVolumeLift U.val)) (he : e.GammaDefinable S.base) :
    F.appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated =
      gammaVolumeBlowupClass S.hc S.codeContext S.base U := by
  have hBC := gamma_named_code_context_base S.C S.Ξ S.hΞ
  have hreal := GammaFun.small_gamma_named_real S.C S.Ξ S.hΞ
  have hNames := gamma_named_code_context_names S.C S.Ξ S.hΞ
  have hGeneric : ∀ {p : ℕ} (x : Fin p → SpecialTransformations.Section5.VF (M := M)),
      AlgebraicIndependent (vfParameterField S.base.real) x →
        AlgebraicIndependent (vfParameterField (S.codeContext.base : Set M)) x :=
    fun x hx => gamma_named_code_context_generic S.C S.Ξ S.hΞ S.hc x hx
  let TF := F.contraction S.hc S.C S.Ξ S.hΞ S.generated
  have hTF := F.contraction_gamma S.hc S.C S.Ξ S.hΞ S.generated
  let LF := F.family.appendedFullLift
  have hLF := GammaFun.presentation_appended_full_lift_gamma S.hc S.C S.Ξ S.hΞ F
  have hLU := rv_volume_lift_gamma S.hc S.codeContext hBC U.property
  obtain ⟨EF, hEF, _, _, _⟩ := generated_base_standard_contraction_exists (B := S.base)
    S.codeContext.saturated S.codeContext.model00 hreal S.generated hBC
    (nativeMixedVolumeDomain S.hc LF.densityGraph.domain) hLF.densityGraph (Equiv.refl _)
  obtain ⟨EU, hEU, _, _, _⟩ := generated_base_standard_contraction_exists (B := S.base)
    S.codeContext.saturated S.codeContext.model00 hreal S.generated hBC
    (nativeMixedVolumeDomain S.hc (rvVolumeLift U.val).densityGraph.domain) hLU.densityGraph
    (Equiv.refl _)
  have c1 := GammaFun.presentation_appended_full_lift S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
    F TF hTF EF hEF
  have c2 := GammaNamed.gamma_vf_iso_contraction_comparison S.hc S.codeContext S.base hBC S.hΞ
    S.generated hNames hGeneric S.γ S.hγ S.hγ1 LF (rvVolumeLift U.val) hLF hLU e he EF EU hEF hEU
  have c5 := GammaNamed.gamma_lift_standard_contraction S.hc S.codeContext S.base hBC S.hΞ
    S.generated hNames hGeneric S.γ S.hγ S.hγ1 U EU hEU
  have hAll := (c1.trans S.hc c2).trans S.hc c5
  exact (gammaVolumeBlowupClass_eq_iff S.hc S.codeContext S.base).mpr (hAll.descend S.hc S.codeContext hNames)

/-! ### Degree-one objects `(A, id, ω)` and the indicators of their lifts -/

/-- **A degree-one object `(A, id, ω)`** of `µRV[1]`, `A ⊆ RV`, over the code context and `Γ`
over `S`. Its lift is `𝕃A = rv⁻¹(A) ⊆ VF` with the form `ω ∘ rv`. -/
structure DegOne (S : Setting M) where
  A : SpecialTransformations.DefinableGeometry.DefSet (SpecialTransformations.Section4.rawRVSpace (M := M) 1) S.codes
  ω : VolumeForm A
  gamma : VolumeObjectGamma (⟨idRVObject A, ω⟩ : PositiveRVVolumeObject (M := M) S.codes 0) S.base

variable {S}

/-- The object `(A, id, ω)` as a `Γ`-object. -/
def DegOne.obj (V : S.DegOne) : GammaVolumeObjects S.base S.codes 0 := ⟨⟨idRVObject V.A, V.ω⟩, V.gamma⟩

/-- The lift `(𝕃A, ω ∘ rv)`. -/
def DegOne.lift (V : S.DegOne) : PositiveVFVolumeObject (M := M) S.codes 0 := rvVolumeLift V.obj.val

theorem DegOne.lift_gamma (V : S.DegOne) : VFVolumeObjectGamma V.lift S.base :=
  rv_volume_lift_gamma S.hc S.codeContext (gamma_named_code_context_base S.C S.Ξ S.hΞ) V.gamma

/-- The native set `{(x, (t, s, r)) : t = rv x ∈ A, s = ω(t), r = 1}`: the density graph of the
lift, with a coordinate `r = 1` to be lifted. -/
def DegOne.carrier (V : S.DegOne) : Set (SpecialTransformations.Section5.Point (M := M) 1 3) :=
  {q | (q.1 ∘ id, q.2 ∘ ![0, 1]) ∈ (volumeDensityGraph V.lift.form).carrier ∧
    (q.1 ∘ Fin.elim0, q.2 ∘ ![2]) ∈
      {p : SpecialTransformations.Section5.Point (M := M) 0 1 | p.2 ∈ (oneRV (M := M) S.codes).carrier}}

theorem DegOne.carrier_gamma (V : S.DegOne) :
    SpecialTransformations.Section5.GammaSetDefinable S.base V.carrier :=
  (SpecialTransformations.Section5.gammaLogicInput S.base).inter
    (gamma_mixed_coordinate_preimage V.lift_gamma.densityGraph id ![0, 1])
    (gamma_mixed_coordinate_preimage (gamma_oneRV (S := S.codes) S.hc) Fin.elim0 ![2])

/-- The native set over the code context. -/
def DegOne.defSet (V : S.DegOne) : SpecialTransformations.Section5.DefSet (M := M) S.codes 1 3 :=
  SpecialTransformations.Section5.PresentedSet.mk V.carrier
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names V.carrier_gamma)
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

theorem DegOne.mem_carrier (V : S.DegOne) (q : SpecialTransformations.Section5.Point (M := M) 1 3) :
    q ∈ V.carrier ↔ (∃ u : V.lift.domain, u.val = (q.1, ![q.2 0]) ∧ V.lift.form.value u = q.2 1) ∧
      (q.2 2).val = iRVOne := by
  unfold DegOne.carrier
  rw [Set.mem_ofPred_eq, mem_volume_density_graph]
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨u, hu, hω⟩
    refine ⟨u, ?_, hω⟩
    rw [hu]
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i; rfl
  · rintro ⟨u, hu, hω⟩
    refine ⟨u, ?_, hω⟩
    rw [hu]
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i; rfl

theorem DegOne.mem_lift (V : S.DegOne) (p : (Fin 1 → VFType (M := M)) × (Fin 1 → CanonicalRV.RVSort M)) :
    p ∈ V.lift.domain.carrier ↔ p.2 ∈ V.A.carrier ∧ p.2 = SpecialTransformations.Section4.tupleRV p.1 := by
  constructor
  · rintro ⟨u, hu, hv⟩
    refine ⟨hu ▸ u.property, ?_⟩
    rw [← hu]
    exact hv
  · rintro ⟨hA, hv⟩
    exact ⟨⟨p.2, hA⟩, rfl, hv⟩

theorem DegOne.label_unique (V : S.DegOne) {x : Fin 1 → VFType (M := M)}
    {r r' : Fin 3 → CanonicalRV.RVSort M} (h : (x, r) ∈ V.carrier) (h' : (x, r') ∈ V.carrier) :
    r = r' := by
  obtain ⟨⟨u, hu, hω⟩, h2⟩ := (V.mem_carrier _).mp h
  obtain ⟨⟨u', hu', hω'⟩, h2'⟩ := (V.mem_carrier _).mp h'
  have hl := ((V.mem_lift u.val).mp u.property).2
  have hl' := ((V.mem_lift u'.val).mp u'.property).2
  rw [hu] at hl
  rw [hu'] at hl'
  have h0 : r 0 = r' 0 := congrFun (hl.trans hl'.symm) 0
  have huu : u = u' := by
    apply Subtype.ext
    rw [hu, hu']
    dsimp only
    rw [h0]
  have h1 : r 1 = r' 1 := hω.symm.trans (huu ▸ hω')
  have h2e : r 2 = r' 2 := Subtype.ext (h2.trans h2'.symm)
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2e

theorem DegOne.finite (V : S.DegOne) (x : Fin 1 → VFType (M := M)) (t : Fin 1 → CanonicalRV.RVSort M) :
    {r : Fin 3 → CanonicalRV.RVSort M |
      (x, r) ∈ SpecialTransformations.Section5.carrier V.defSet ∧ r ∘ ![2] = t}.Finite :=
  Set.Subsingleton.finite (fun _ hr _ hr' => V.label_unique hr.1 hr'.1)

theorem DegOne.label_ne_zero (V : S.DegOne) :
    ∀ q ∈ SpecialTransformations.Section5.carrier V.defSet, (q.2 1).val ≠ iRVZero := by
  intro q hq h
  obtain ⟨⟨u, _, hω⟩, _⟩ := (V.mem_carrier q).mp hq
  apply V.lift.form.nonzero u
  apply Subtype.ext
  show (V.lift.form.value u).val = (0 : CanonicalRV.RVSort M).val
  rw [hω]
  exact h.trans RVOperations.zero_val.symm

/-- **The representative of `1_{𝕃A} · ω ∘ rv`**: the native presentation on `V.carrier`, the
coordinate `r = 1` lifted and `s = ω(t)` as the form. -/
def DegOne.rep (V : S.DegOne) : S.Rep 0 0 :=
  GammaFun.Presentation.ofNative S.hc S.C S.Ξ S.hΞ V.defSet V.carrier_gamma ![2] V.finite 1 V.label_ne_zero

theorem DegOne.mem_appendedFullLift (V : S.DegOne) (w : Fin 2 → VFType (M := M))
    (r : Fin 3 → CanonicalRV.RVSort M) :
    (w, r) ∈ V.rep.family.appendedFullLift.domain.carrier ↔
      (![w 1], r) ∈ V.carrier ∧ SpecialTransformations.Section4.tupleRV ![w 0] = r ∘ ![2] := by
  show (w, r) ∈ (mixedVFPermutationDomain _ _).carrier ↔ _
  rw [mem_mixed_vf_permutation_domain]
  show (w ∘ appendedToOriginalVolumePermutation 1 0, r) ∈
      (selectedRVVFTailLift V.rep.family.domain V.rep.family.selected).carrier ↔ _
  rw [mem_selected_rv_vf_tail_lift]
  have e0 : appendedToOriginalVolumePermutation 1 0 0 = 1 := by decide
  have e1 : appendedToOriginalVolumePermutation 1 0 1 = 0 := by decide
  have hx : (w ∘ appendedToOriginalVolumePermutation 1 0) ∘ Fin.castAdd 1 = ![w 1] := by
    funext i; fin_cases i; show w (appendedToOriginalVolumePermutation 1 0 0) = w 1; rw [e0]
  have hy : (w ∘ appendedToOriginalVolumePermutation 1 0) ∘ Fin.natAdd 1 = ![w 0] := by
    funext i; fin_cases i; show w (appendedToOriginalVolumePermutation 1 0 1) = w 0; rw [e1]
  rw [hx, hy]
  exact Iff.rfl

omit [M ⊨ Axioms.ACVF] in
theorem rvUnpack_val' {n m : ℕ} {S0 : Set M}
    {A : SpecialTransformations.DefinableGeometry.DefSet (SpecialTransformations.Section4.rawRVSpace (M := M) n) S0}
    {B : SpecialTransformations.DefinableGeometry.DefSet (SpecialTransformations.Section4.rawRVSpace (M := M) m) S0}
    (u : rvProductDomain A B) :
    (rvUnpack A B u).val = (fun i => u.val (Fin.castAdd m i), fun j => u.val (Fin.natAdd n j)) := by
  obtain ⟨p, hp⟩ := u.property
  have hu : u = (SpecialTransformations.Section4.rvPack A B).toImage p := Subtype.ext hp.symm
  rw [hu, SpecialTransformations.Section4.rvUnpack_pack]
  change p.val = (fun i => (SpecialTransformations.Section4.rvPack A B p).val (Fin.castAdd m i),
    fun j => (SpecialTransformations.Section4.rvPack A B p).val (Fin.natAdd n j))
  apply Prod.ext
  · funext i; exact (Fin.append_left _ _ i).symm
  · funext j; exact (Fin.append_right _ _ j).symm

/-- The object `pt ⊗ (A, id, ω) = ({1} × A, id, ω)` of degree `2`. -/
def DegOne.target (V : S.DegOne) : GammaVolumeObjects S.base S.codes ((0+1)+0) :=
  S.pointCoef.prod S.hc V.obj

theorem DegOne.mem_target (V : S.DegOne) (v : Fin (0 + 1) → CanonicalRV.RVSort M) :
    v ∈ (V.target.val.underlying.obj.domain).carrier ↔ v ∈ V.A.carrier := by
  show v ∈ (rvProductDomain _ V.A).carrier ↔ _
  rw [mem_rvProductDomain]
  constructor
  · rintro ⟨a, _, b, hb, he⟩
    have : b = v := by
      rw [← he]; funext i; fin_cases i; rfl
    exact this ▸ hb
  · intro hv
    refine ⟨Fin.elim0, Set.mem_univ _, v, hv, ?_⟩
    funext i; fin_cases i; rfl

theorem DegOne.target_value (V : S.DegOne) (u : V.target.val.underlying.obj.domain) :
    V.target.val.underlying.obj.value u = ![1, u.val (0 : Fin (0+1))] := by
  show (SpecialTransformations.Section4.rvProductObject _ _).value u = _
  rw [SpecialTransformations.Section4.rvProductObject_value]
  funext i; fin_cases i
  · rfl
  · show rvAppend _ _ (Fin.natAdd 1 (0 : Fin 1)) = u.val (0 : Fin (0+1))
    rw [rvAppend, Fin.append_right]
    show (rvUnpack _ _ u).val.2 (0 : Fin 1) = _
    rw [rvUnpack_val']
    rfl

theorem DegOne.target_density (V : S.DegOne) (u : V.target.val.underlying.obj.domain)
    (hu : (fun _ : Fin 1 => u.val (0 : Fin (0+1))) ∈ V.A.carrier) :
    V.target.val.form.value u = V.ω.value ⟨_, hu⟩ := by
  show ((S.pointCoef.val.form.prod V.ω).pullback (rvUnpack _ _)).value u = _
  rw [VolumeForm.pullback_value, VolumeForm.prod_value]
  show (VolumeForm.one _).value _ * _ = _
  rw [VolumeForm.one_value, one_mul]
  congr 1
  apply Subtype.ext
  show (rvUnpack _ _ u).val.2 = _
  rw [rvUnpack_val']
  funext i; fin_cases i; rfl

/-- The unpacked membership in the native set. -/
theorem DegOne.mem_carrier' (V : S.DegOne) (x : Fin 1 → VFType (M := M)) (r : Fin 3 → CanonicalRV.RVSort M) :
    (x, r) ∈ V.carrier ↔ ∃ h : ![r 0] ∈ V.A.carrier,
      r 0 = CanonicalRV.encodedRv (x 0) ∧ r 1 = V.ω.value ⟨_, h⟩ ∧ r 2 = 1 := by
  rw [V.mem_carrier]
  constructor
  · rintro ⟨⟨u, hu, hω⟩, h2⟩
    have hl := (V.mem_lift u.val).mp u.property
    rw [hu] at hl
    refine ⟨hl.1, congrFun hl.2 0, ?_, Subtype.ext (h2.trans RVOperations.one_val.symm)⟩
    calc r 1 = V.lift.form.value u := hω.symm
      _ = V.ω.value ((SpecialTransformations.Section9.liftLabelMap V.obj.val.underlying.obj).toFun u) :=
          rvVolumeLift_density _ _
      _ = _ := by
          congr 1
          apply Subtype.ext
          exact congrArg Prod.snd hu
  · rintro ⟨hA, h0, h1, h2⟩
    have hmem : ((x, ![r 0]) : (Fin 1 → VFType (M := M)) × (Fin 1 → CanonicalRV.RVSort M)) ∈
        V.lift.domain.carrier := by
      rw [V.mem_lift]
      refine ⟨hA, funext fun i => ?_⟩
      fin_cases i; exact h0
    refine ⟨⟨⟨_, hmem⟩, rfl, ?_⟩, ?_⟩
    · show (rvVolumeLift V.obj.val).form.value _ = r 1
      rw [rvVolumeLift_density, h1]
      rfl
    · show (r 2).val = iRVOne
      rw [h2]; exact RVOperations.one_val

theorem DegOne.mem_targetLift (V : S.DegOne) (w : Fin 2 → VFType (M := M))
    (v : Fin (0 + 1) → CanonicalRV.RVSort M) :
    (w, v) ∈ (rvVolumeLift V.target.val).domain.carrier ↔
      v ∈ V.A.carrier ∧ CanonicalRV.encodedRv (w 0) = 1 ∧ CanonicalRV.encodedRv (w 1) = v 0 := by
  constructor
  · rintro ⟨u, hu, hv⟩
    have huv : u.val = v := hu
    rw [V.target_value] at hv
    refine ⟨(V.mem_target v).mp (huv ▸ u.property), (congrFun hv 0).symm, ?_⟩
    have h1 := (congrFun hv 1).symm
    rw [← huv]
    exact h1
  · rintro ⟨hA, h0, h1⟩
    refine ⟨⟨v, (V.mem_target v).mpr hA⟩, rfl, ?_⟩
    rw [V.target_value]
    funext i; fin_cases i
    · exact h0.symm
    · exact h1.symm

theorem DegOne.mem_appended' (V : S.DegOne) (w : Fin 2 → VFType (M := M)) (r : Fin 3 → CanonicalRV.RVSort M) :
    (w, r) ∈ V.rep.family.appendedFullLift.domain.carrier ↔ ∃ h : ![r 0] ∈ V.A.carrier,
      r 0 = CanonicalRV.encodedRv (w 1) ∧ r 1 = V.ω.value ⟨_, h⟩ ∧ r 2 = 1 ∧
        CanonicalRV.encodedRv (w 0) = 1 := by
  rw [V.mem_appendedFullLift, V.mem_carrier']
  constructor
  · rintro ⟨⟨hA, h0, h1, h2⟩, ht⟩
    refine ⟨hA, h0, h1, h2, ?_⟩
    rw [← h2]
    exact congrFun ht 0
  · rintro ⟨hA, h0, h1, h2, h3⟩
    refine ⟨⟨hA, h0, h1, h2⟩, funext fun i => ?_⟩
    fin_cases i
    exact h3.trans h2.symm

/-- **The comparison map** from the appended full lift of `V.rep` to the lift of `pt ⊗ V`:
`(w, (t, s, r)) ↦ (w, (t))`, the identity on `VF`. -/
def DegOne.cmp (V : S.DegOne) :
    SpecialTransformations.DefinableGeometry.Map V.rep.family.appendedFullLift.domain
      (rvVolumeLift V.target.val).domain :=
  mixedRVSelectMap _ _ ![(0 : Fin 3)] (fun q hq => by
    obtain ⟨w, r⟩ := q
    change Fin 2 → VFType (M := M) at w
    change Fin 3 → CanonicalRV.RVSort M at r
    obtain ⟨hA, h0, _, _, h3⟩ := (V.mem_appended' w r).mp hq
    refine (V.mem_targetLift w (r ∘ ![0])).mpr ⟨?_, h3, h0.symm⟩
    have he : r ∘ ![0] = ![r 0] := by funext i; fin_cases i; rfl
    rw [he]
    exact hA)

theorem DegOne.cmp_val (V : S.DegOne) (q : V.rep.family.appendedFullLift.domain) :
    (V.cmp q).val = (q.val.1, q.val.2 ∘ ![(0 : Fin 3)]) := rfl

theorem DegOne.cmp_bijective (V : S.DegOne) : Function.Bijective V.cmp := by
  constructor
  · intro q q' he
    have he' := congrArg Subtype.val he
    rw [V.cmp_val, V.cmp_val] at he'
    have h1 : q.val.1 = q'.val.1 := (Prod.mk.inj he').1
    obtain ⟨⟨w, r⟩, hq⟩ := q
    obtain ⟨⟨w', r'⟩, hq'⟩ := q'
    change Fin 2 → VFType (M := M) at w w'
    change Fin 3 → CanonicalRV.RVSort M at r r'
    change w = w' at h1
    subst h1
    have hc := ((V.mem_appendedFullLift w r).mp hq).1
    have hc' := ((V.mem_appendedFullLift w r').mp hq').1
    have hr := V.label_unique hc hc'
    subst hr
    rfl
  · rintro ⟨⟨w, v⟩, hp⟩
    change Fin 2 → VFType (M := M) at w
    change Fin (0+1) → CanonicalRV.RVSort M at v
    obtain ⟨hA, h0, h1⟩ := (V.mem_targetLift w v).mp hp
    have hA' : ![v 0] ∈ V.A.carrier := by
      have he : ![v 0] = v := by funext i; fin_cases i; rfl
      rw [he]; exact hA
    let r : Fin 3 → CanonicalRV.RVSort M := ![v 0, V.ω.value ⟨_, hA'⟩, 1]
    have hr : (w, r) ∈ V.rep.family.appendedFullLift.domain.carrier :=
      (V.mem_appended' w r).mpr ⟨hA', h1.symm, rfl, rfl, h0⟩
    refine ⟨⟨(w, r), hr⟩, Subtype.ext ?_⟩
    rw [V.cmp_val]
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i; rfl

theorem DegOne.cmp_density (V : S.DegOne) (q : V.rep.family.appendedFullLift.domain) :
    V.rep.family.appendedFullLift.form.value q = (rvVolumeLift V.target.val).form.value (V.cmp q) := by
  obtain ⟨⟨w, r⟩, hq⟩ := q
  change Fin 2 → VFType (M := M) at w
  change Fin 3 → CanonicalRV.RVSort M at r
  obtain ⟨hA, h0, h1, h2, h3⟩ := (V.mem_appended' w r).mp hq
  have hl : V.rep.family.appendedFullLift.form.value ⟨(w, r), hq⟩ = r 1 := by
    refine (PositiveVFVolumeObject.permuteVF_density
      (V.rep.family.fullLift.reindexDegree (appended_family_lift_degree_eq (0+1) 0))
      (appendedToOriginalVolumePermutation (0+1) 0).symm ⟨(w, r), hq⟩).trans ?_
    show V.rep.family.fullLift.form.value _ = r 1
    rw [SelectedVFVolumeFamily.fullLift_density]
    show (nativeCoordinateVolumeFamily S.hc V.defSet ![2] V.finite 1 V.label_ne_zero).form.value _ = r 1
    rw [native_coordinate_volume_family_density]
    rfl
  rw [hl, rvVolumeLift_density]
  have hu : (fun _ : Fin 1 => ((SpecialTransformations.Section9.liftLabelMap
      V.target.val.underlying.obj).toFun (V.cmp ⟨(w, r), hq⟩)).val (0 : Fin (0+1))) ∈ V.A.carrier := by
    have he : (fun _ : Fin 1 => ((SpecialTransformations.Section9.liftLabelMap
        V.target.val.underlying.obj).toFun (V.cmp ⟨(w, r), hq⟩)).val (0 : Fin (0+1))) = ![r 0] := by
      funext i; fin_cases i; rfl
    rw [he]; exact hA
  rw [V.target_density _ hu, h1]
  congr 1
  apply Subtype.ext
  funext i; fin_cases i; rfl

/-- **The appended full lift of `V.rep` is the lift of `pt ⊗ V`.** -/
def DegOne.iso (V : S.DegOne) : VFVolumeIso V.rep.family.appendedFullLift (rvVolumeLift V.target.val) :=
  VFVolumeIso.of_bijection (VFVolumeBijection.of_preserving_vf_and_density S.hc S.codeContext
    V.cmp V.cmp_bijective (fun _ => rfl) V.cmp_density)

theorem DegOne.iso_gamma (V : S.DegOne) : V.iso.GammaDefinable S.base :=
  ⟨(GammaFun.presentation_appended_full_lift_gamma S.hc S.C S.Ξ S.hΞ V.rep).domain,
    (rv_volume_lift_gamma S.hc S.codeContext (gamma_named_code_context_base S.C S.Ξ S.hΞ)
      V.target.property).domain,
    vf_rv_coordinate_map_gamma V.cmp ![(0 : Fin 3)] (fun _ => rfl)
      (GammaFun.presentation_appended_full_lift_gamma S.hc S.C S.Ξ S.hΞ V.rep).domain⟩

/-- **`∫ V.rep = 𝐪⁻¹ · [(A, id, ω)]`.** -/
theorem DegOne.integralKRC_rep (V : S.DegOne) :
    S.integralKRC V.rep = S.qInv * S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base V.obj) := by
  rw [integralKRC, S.appendedIntegral_eq_of_lift_iso V.rep V.target V.iso V.iso_gamma]
  rw [← krcOf_point]
  exact S.krcOf_prod S.pointCoef V.obj

/-- **The indicator of `𝕃A` weighted by `ω ∘ rv`**, `q • V.rep`, as an element of `fn(VF, KRC)`. -/
def DegOne.fn (V : S.DegOne) : S.Fn 0 := S.q • Fn.ofRep V.rep

/-- **`∫ 1_{𝕃A} (ω ∘ rv) = [(A, id, ω)]`** in `KRC`. -/
theorem DegOne.integral_fn (V : S.DegOne) :
    V.fn.integral = S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base V.obj) := by
  rw [DegOne.fn, Fn.integral_smul, Fn.integral_ofRep, V.integralKRC_rep, ← mul_assoc, S.q_mul_qInv, one_mul]

/-! ### Values -/

section Values

variable (V : S.DegOne) (x : Fin (0+1) → VFType (M := M))

/-- The map from the row of `V.rep` at `x` to the point `RV⁰`. -/
def DegOne.rowMap : SpecialTransformations.DefinableGeometry.Map
    (S.rowObject V.rep x).val.underlying.obj.domain
    (degreeOnePointVolumeObject (S.extendVF x).codes).underlying.obj.domain :=
  (rvCoordinateSelectMap (S.extendVF x).codes (Fin.elim0 : Fin 0 → Fin 3)).restrict (Set.subset_univ _)

variable {x}

theorem DegOne.rowMap_bijective (hA : ![CanonicalRV.encodedRv (x 0)] ∈ V.A.carrier) :
    Function.Bijective (V.rowMap x) := by
  constructor
  · intro u v _
    exact Subtype.ext (V.label_unique (r := u.val) (r' := v.val) u.property v.property)
  · intro w
    let r : Fin 3 → CanonicalRV.RVSort M := ![CanonicalRV.encodedRv (x 0), V.ω.value ⟨_, hA⟩, 1]
    have hmem : (x, r) ∈ V.carrier := (V.mem_carrier' x r).mpr ⟨hA, rfl, rfl, rfl⟩
    exact ⟨⟨r, hmem⟩, Subtype.ext (funext fun i => i.elim0)⟩

theorem DegOne.row_value (u : (S.rowObject V.rep x).val.underlying.obj.domain) :
    (degreeOnePointVolumeObject (S.extendVF x).codes).underlying.obj.value (V.rowMap x u) =
      (S.rowObject V.rep x).val.underlying.obj.value u := by
  rw [degree_one_point_volume_coordinates]
  obtain ⟨_, _, _, h2⟩ := (V.mem_carrier' x u.val).mp u.property
  funext i
  fin_cases i
  exact h2.symm

theorem DegOne.row_density (r : (S.extendVF x).RVUnit) (hA : ![CanonicalRV.encodedRv (x 0)] ∈ V.A.carrier)
    (hr : r.val = V.ω.value ⟨_, hA⟩) (u : (S.rowObject V.rep x).val.underlying.obj.domain) :
    ((S.extendVF x).rescaleObj (S.extendVF x).pointCoef r).val.form.value (V.rowMap x u) =
      (S.rowObject V.rep x).val.form.value u := by
  obtain ⟨hA', h0, h1, _⟩ := (V.mem_carrier' x u.val).mp u.property
  change r.val * 1 = u.val (1 : Fin 3)
  rw [mul_one, hr, h1]
  congr 1
  apply Subtype.ext
  funext i; fin_cases i; exact h0.symm

/-- The row of `V.rep` at `x ∈ 𝕃A` is the point with the form `ω(rv x)`. -/
def DegOne.rowIso (r : (S.extendVF x).RVUnit) (hA : ![CanonicalRV.encodedRv (x 0)] ∈ V.A.carrier)
    (hr : r.val = V.ω.value ⟨_, hA⟩) :
    RVVolumeIso (S.rowObject V.rep x).val ((S.extendVF x).rescaleObj (S.extendVF x).pointCoef r).val :=
  RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext x)
    (SpecialTransformations.Section4.rvFiniteIsoOfAmbient
      (SpecialTransformations.Section4.rvIsoOfVolumePreservingBijection (V.rowMap x) (V.rowMap_bijective hA)
      (fun u => V.row_value u)))
    (fun u => V.row_value u) (fun u => V.row_density r hA hr u)

theorem DegOne.krcValue_rep_mem (r : (S.extendVF x).RVUnit) (hA : ![CanonicalRV.encodedRv (x 0)] ∈ V.A.carrier)
    (hr : r.val = V.ω.value ⟨_, hA⟩) :
    S.krcValue V.rep x = (S.extendVF x).rv0 r * (S.extendVF x).qInv := by
  have hR : VolumeObjectGamma (S.rowObject V.rep x).val (S.extendVF x).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject V.rep x).property
  have hcl : S.rowValue V.rep x =
      (S.extendVF x).rvClass ((S.extendVF x).toObj ((S.extendVF x).rescaleObj (S.extendVF x).pointCoef r)) :=
    gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
      (U := ⟨_, hR⟩) (V := (S.extendVF x).rescaleObj (S.extendVF x).pointCoef r) (V.rowIso r hA hr)
      (gamma_volume_iso_of_full_map (V.rowIso r hA hr) (V.rowMap x)
        (gamma_essential_volume_domain _ hR.coordinates)
        (gamma_rv_coordinate_map S.hc (V.rowMap x) (Fin.elim0 : Fin 0 → Fin 3) hR.coordinates.domain
          (fun w => funext fun i => i.elim0))
        (fun u => funext fun i => i.elim0))
  rw [krcValue, hcl, Setting.rv0, mul_assoc, (S.extendVF x).q_mul_qInv, mul_one]

theorem DegOne.krcValue_rep_not_mem (hA : ![CanonicalRV.encodedRv (x 0)] ∉ V.A.carrier) :
    S.krcValue V.rep x = 0 := by
  have hE : (S.rowObject V.rep x).val.underlying.obj.domain.carrier = ∅ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    obtain ⟨hA', h0, _, _⟩ := (V.mem_carrier' x u).mp hu
    apply hA
    have he : ![CanonicalRV.encodedRv (x 0)] = ![u (0 : Fin 3)] := by
      funext i; fin_cases i; exact h0.symm
    rw [he]; exact hA'
  have hcl : S.rowValue V.rep x = 0 := by
    apply (gammaVolumeBlowupClass_eq_iff S.hc _ _).mpr
    refine GammaVolumeBlowupEquivalent.of_iso _ _ (RVVolumeIso.of_empty S.hc _ _ _ hE rfl) ?_
    apply SpecialTransformations.Section5.GammaGraphDefinable.congr
      (FiniteRV.gamma_empty_graph (B := (S.extendVF x).base) _ _)
    intro p q
    constructor
    · exact False.elim
    · rintro ⟨u, _, _⟩
      have hu := SpecialTransformations.Section9.rvEssentialLabels_subset _ u.property
      rw [hE] at hu
      exact hu.elim
  rw [krcValue, hcl, krcOf, map_zero, map_zero, KRCRing.ofDegree_zero]

/-- **The value of `1_{𝕃A} (ω ∘ rv)` at `x ∈ 𝕃A` is `[ω(rv x)]₀`.** -/
theorem DegOne.value_fn_mem (r : (S.extendVF x).RVUnit) (hA : ![CanonicalRV.encodedRv (x 0)] ∈ V.A.carrier)
    (hr : r.val = V.ω.value ⟨_, hA⟩) : V.fn.value x = (S.extendVF x).rv0 r := by
  rw [DegOne.fn, Fn.value_smul, Fn.value_ofRep, V.krcValue_rep_mem r hA hr, toPoint, krcExt_q]
  rw [mul_comm, mul_assoc, mul_comm (S.extendVF x).qInv, (S.extendVF x).q_mul_qInv, mul_one]

/-- **The value of `1_{𝕃A} (ω ∘ rv)` outside `𝕃A` is `0`.** -/
theorem DegOne.value_fn_not_mem (hA : ![CanonicalRV.encodedRv (x 0)] ∉ V.A.carrier) : V.fn.value x = 0 := by
  rw [DegOne.fn, Fn.value_smul, Fn.value_ofRep, V.krcValue_rep_not_mem hA, mul_zero]

end Values

end Setting

end FourierSection2
