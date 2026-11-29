import FourierSection2.LiftFunctions

/-!
# Indicators of product lifts in three variables

For degree-one objects `V₁, V₂, V₃` (`LiftFunctions.lean`), the triple product
`V₁ ⊗ V₂ ⊗ V₃` has the lift `𝕃A₁ × 𝕃A₂ × 𝕃A₃ ⊆ VF³` with the form
`ω₁(rv x₀) ω₂(rv x₁) ω₃(rv x₂)`. As in one variable, its weighted indicator `T.fn ∈ fn(VF³, KRC)`
has the integral `[V₁] [V₂] [V₃]` (`DegTriple.integral_fn`) and the values `[ω₁ ω₂ ω₃ (rv x)]₀`
on the lift and `0` elsewhere.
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

variable {S : Setting M}

/-- **A triple product of degree-one objects.** -/
structure DegTriple (S : Setting M) where
  V₁ : S.DegOne
  V₂ : S.DegOne
  V₃ : S.DegOne

/-- `V₁ ⊗ V₂ ⊗ V₃` as a `Γ`-object of degree `2`. -/
def DegTriple.obj (T : S.DegTriple) : GammaVolumeObjects S.base S.codes 2 :=
  (T.V₁.obj.prod S.hc T.V₂.obj).prod S.hc T.V₃.obj

theorem DegTriple.mem_dom (T : S.DegTriple) (u : Fin 3 → CanonicalRV.RVSort M) :
    u ∈ T.obj.val.underlying.obj.domain.carrier ↔
      ![u 0] ∈ T.V₁.A.carrier ∧ ![u 1] ∈ T.V₂.A.carrier ∧ ![u 2] ∈ T.V₃.A.carrier := by
  show u ∈ (rvProductDomain (rvProductDomain T.V₁.A T.V₂.A) T.V₃.A).carrier ↔ _
  rw [mem_rvProductDomain]
  constructor
  · rintro ⟨a, ha, c, hc, he⟩
    rw [mem_rvProductDomain] at ha
    obtain ⟨a₁, h₁, a₂, h₂, ha⟩ := ha
    subst ha
    subst he
    refine ⟨?_, ?_, ?_⟩
    · have : ![rvAppend (rvAppend a₁ a₂) c 0] = a₁ := by funext i; fin_cases i; rfl
      rw [this]; exact h₁
    · have : ![rvAppend (rvAppend a₁ a₂) c 1] = a₂ := by funext i; fin_cases i; rfl
      rw [this]; exact h₂
    · have : ![rvAppend (rvAppend a₁ a₂) c 2] = c := by funext i; fin_cases i; rfl
      rw [this]; exact hc
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨![u 0, u 1], ?_, ![u 2], h₃, ?_⟩
    · rw [mem_rvProductDomain]
      exact ⟨![u 0], h₁, ![u 1], h₂, by funext i; fin_cases i <;> rfl⟩
    · funext i; fin_cases i <;> rfl

theorem DegOne.pair_value (V W : S.DegOne) (w : (V.obj.prod S.hc W.obj).val.underlying.obj.domain) :
    (V.obj.prod S.hc W.obj).val.underlying.obj.value w = (w.val : Fin 2 → CanonicalRV.RVSort M) := by
  show (SpecialTransformations.Section4.rvProductObject _ _).value w = _
  rw [SpecialTransformations.Section4.rvProductObject_value]
  funext i
  fin_cases i
  · show rvAppend _ _ (Fin.castAdd 1 (0 : Fin 1)) = _
    rw [rvAppend, Fin.append_left]
    show (rvUnpack _ _ w).val.1 (0 : Fin 1) = _
    rw [rvUnpack_val']
    rfl
  · show rvAppend _ _ (Fin.natAdd 1 (0 : Fin 1)) = _
    rw [rvAppend, Fin.append_right]
    show (rvUnpack _ _ w).val.2 (0 : Fin 1) = _
    rw [rvUnpack_val']
    rfl

theorem DegTriple.value (T : S.DegTriple) (u : T.obj.val.underlying.obj.domain) :
    T.obj.val.underlying.obj.value u = (u.val : Fin 3 → CanonicalRV.RVSort M) := by
  show (SpecialTransformations.Section4.rvProductObject _ _).value u = _
  rw [SpecialTransformations.Section4.rvProductObject_value, DegOne.pair_value]
  have hu := rvUnpack_val' u
  funext i
  fin_cases i
  · show rvAppend _ _ (Fin.castAdd 1 (0 : Fin 2)) = _
    rw [rvAppend, Fin.append_left]
    exact congrFun (congrArg Prod.fst hu) (0 : Fin 2)
  · show rvAppend _ _ (Fin.castAdd 1 (1 : Fin 2)) = _
    rw [rvAppend, Fin.append_left]
    exact congrFun (congrArg Prod.fst hu) (1 : Fin 2)
  · show rvAppend _ _ (Fin.natAdd 2 (0 : Fin 1)) = _
    rw [rvAppend, Fin.append_right]
    exact congrFun (congrArg Prod.snd hu) (0 : Fin 1)

theorem DegTriple.form_value (T : S.DegTriple) (u : T.obj.val.underlying.obj.domain)
    (h₁ : ![u.val (0 : Fin 3)] ∈ T.V₁.A.carrier)
    (h₂ : ![u.val (1 : Fin 3)] ∈ T.V₂.A.carrier)
    (h₃ : ![u.val (2 : Fin 3)] ∈ T.V₃.A.carrier) :
    T.obj.val.form.value u =
      T.V₁.ω.value ⟨_, h₁⟩ * T.V₂.ω.value ⟨_, h₂⟩ * T.V₃.ω.value ⟨_, h₃⟩ := by
  have hu := rvUnpack_val' u
  show (((T.V₁.obj.prod S.hc T.V₂.obj).val.form.prod T.V₃.ω).pullback (rvUnpack _ _)).value u = _
  rw [VolumeForm.pullback_value, VolumeForm.prod_value]
  congr 1
  · show (((T.V₁.ω).prod T.V₂.ω).pullback (rvUnpack _ _)).value _ = _
    rw [VolumeForm.pullback_value, VolumeForm.prod_value]
    have hw := rvUnpack_val' (⟨(rvUnpack _ _ u).val.1, (rvUnpack _ _ u).property.1⟩ :
      rvProductDomain T.V₁.A T.V₂.A)
    congr 1
    · congr 1
      apply Subtype.ext
      funext i; fin_cases i
      exact (congrFun (congrArg Prod.fst hw) (0 : Fin 1)).trans
        (congrFun (congrArg Prod.fst hu) (0 : Fin 2))
    · congr 1
      apply Subtype.ext
      funext i; fin_cases i
      exact (congrFun (congrArg Prod.snd hw) (0 : Fin 1)).trans
        (congrFun (congrArg Prod.fst hu) (1 : Fin 2))
  · congr 1
    apply Subtype.ext
    funext i; fin_cases i
    exact congrFun (congrArg Prod.snd hu) (0 : Fin 1)

/-- The lift `𝕃A₁ × 𝕃A₂ × 𝕃A₃` with its form. -/
def DegTriple.lift (T : S.DegTriple) : PositiveVFVolumeObject (M := M) S.codes 2 := rvVolumeLift T.obj.val

theorem DegTriple.lift_gamma (T : S.DegTriple) : VFVolumeObjectGamma T.lift S.base :=
  rv_volume_lift_gamma S.hc S.codeContext (gamma_named_code_context_base S.C S.Ξ S.hΞ) T.obj.property

/-- The native set `{(x, (t, s, r)) : t = rv x ∈ A₁ × A₂ × A₃, s = ω(t), r = 1}`. -/
def DegTriple.carrier (T : S.DegTriple) : Set (SpecialTransformations.Section5.Point (M := M) 3 5) :=
  {q | (q.1 ∘ id, q.2 ∘ ![0, 1, 2, 3]) ∈ (volumeDensityGraph T.lift.form).carrier ∧
    (q.1 ∘ Fin.elim0, q.2 ∘ ![4]) ∈
      {p : SpecialTransformations.Section5.Point (M := M) 0 1 | p.2 ∈ (oneRV (M := M) S.codes).carrier}}

theorem DegTriple.carrier_gamma (T : S.DegTriple) :
    SpecialTransformations.Section5.GammaSetDefinable S.base T.carrier :=
  (SpecialTransformations.Section5.gammaLogicInput S.base).inter
    (gamma_mixed_coordinate_preimage T.lift_gamma.densityGraph id ![0, 1, 2, 3])
    (gamma_mixed_coordinate_preimage (gamma_oneRV (S := S.codes) S.hc) Fin.elim0 ![4])

def DegTriple.defSet (T : S.DegTriple) : SpecialTransformations.Section5.DefSet (M := M) S.codes 3 5 :=
  SpecialTransformations.Section5.PresentedSet.mk T.carrier
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names T.carrier_gamma)
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

theorem DegTriple.mem_lift (T : S.DegTriple)
    (p : (Fin 3 → VFType (M := M)) × (Fin 3 → CanonicalRV.RVSort M)) :
    p ∈ T.lift.domain.carrier ↔ p.2 ∈ T.obj.val.underlying.obj.domain.carrier ∧ p.2 = tupleRV p.1 := by
  constructor
  · rintro ⟨u, hu, hv⟩
    refine ⟨hu ▸ u.property, ?_⟩
    rw [← hu, ← T.value u]
    exact hv
  · rintro ⟨hA, hv⟩
    exact ⟨⟨p.2, hA⟩, rfl, (T.value _).trans hv⟩

theorem DegTriple.mem_carrier (T : S.DegTriple) (x : Fin 3 → VFType (M := M))
    (r : Fin 5 → CanonicalRV.RVSort M) :
    (x, r) ∈ T.carrier ↔ ∃ h : ![r 0, r 1, r 2] ∈ T.obj.val.underlying.obj.domain.carrier,
      ![r 0, r 1, r 2] = tupleRV x ∧ r 3 = T.obj.val.form.value ⟨_, h⟩ ∧ r 4 = 1 := by
  unfold DegTriple.carrier
  rw [Set.mem_ofPred_eq, mem_volume_density_graph]
  constructor
  · rintro ⟨⟨u, hu, hω⟩, h2⟩
    have hu' : u.val = (x, ![r 0, r 1, r 2]) := by
      rw [hu]; refine Prod.ext rfl (funext fun i => ?_); fin_cases i <;> rfl
    have hl := (T.mem_lift u.val).mp u.property
    rw [hu'] at hl
    refine ⟨hl.1, hl.2, ?_, Subtype.ext (h2.trans RVOperations.one_val.symm)⟩
    calc r 3 = T.lift.form.value u := hω.symm
      _ = T.obj.val.form.value ((SpecialTransformations.Section9.liftLabelMap
            T.obj.val.underlying.obj).toFun u) := rvVolumeLift_density _ _
      _ = _ := by
          congr 1
          apply Subtype.ext
          exact congrArg Prod.snd hu'
  · rintro ⟨hA, h0, h1, h2⟩
    have hmem : ((x, ![r 0, r 1, r 2]) : (Fin 3 → VFType (M := M)) × (Fin 3 → CanonicalRV.RVSort M)) ∈
        T.lift.domain.carrier := (T.mem_lift _).mpr ⟨hA, h0⟩
    refine ⟨⟨⟨_, hmem⟩, ?_, ?_⟩, ?_⟩
    · show ((x, ![r 0, r 1, r 2]) : (Fin 3 → VFType (M := M)) × (Fin 3 → CanonicalRV.RVSort M)) =
        (x, (r ∘ ![0, 1, 2, 3]) ∘ Fin.castAdd 1)
      refine Prod.ext rfl (funext fun i => ?_); fin_cases i <;> rfl
    · show (rvVolumeLift T.obj.val).form.value _ = r 3
      rw [rvVolumeLift_density, h1]
      rfl
    · show (r 4).val = iRVOne
      rw [h2]; exact RVOperations.one_val

theorem DegTriple.label_unique (T : S.DegTriple) {x : Fin 3 → VFType (M := M)}
    {r r' : Fin 5 → CanonicalRV.RVSort M} (h : (x, r) ∈ T.carrier) (h' : (x, r') ∈ T.carrier) :
    r = r' := by
  obtain ⟨hA, h0, h1, h2⟩ := (T.mem_carrier x r).mp h
  obtain ⟨hA', h0', h1', h2'⟩ := (T.mem_carrier x r').mp h'
  have he : ![r 0, r 1, r 2] = ![r' 0, r' 1, r' 2] := h0.trans h0'.symm
  have e0 : r 0 = r' 0 := congrFun he 0
  have e1 : r 1 = r' 1 := congrFun he 1
  have e2 : r 2 = r' 2 := congrFun he 2
  have e3 : r 3 = r' 3 := by
    rw [h1, h1']
    congr 1
    exact Subtype.ext he
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact h2.trans h2'.symm

theorem DegTriple.finite (T : S.DegTriple) (x : Fin 3 → VFType (M := M)) (t : Fin 1 → CanonicalRV.RVSort M) :
    {r : Fin 5 → CanonicalRV.RVSort M |
      (x, r) ∈ SpecialTransformations.Section5.carrier T.defSet ∧ r ∘ ![4] = t}.Finite :=
  Set.Subsingleton.finite (fun _ hr _ hr' => T.label_unique hr.1 hr'.1)

theorem DegTriple.label_ne_zero (T : S.DegTriple) :
    ∀ q ∈ SpecialTransformations.Section5.carrier T.defSet, (q.2 3).val ≠ iRVZero := by
  intro q hq h
  obtain ⟨hA, _, h1, _⟩ := (T.mem_carrier q.1 q.2).mp hq
  apply T.obj.val.form.nonzero ⟨_, hA⟩
  apply Subtype.ext
  show (T.obj.val.form.value ⟨_, hA⟩).val = (0 : CanonicalRV.RVSort M).val
  rw [← h1]
  exact h.trans RVOperations.zero_val.symm

/-- **The representative of the weighted indicator of the product lift.** -/
def DegTriple.rep (T : S.DegTriple) : S.Rep 2 0 :=
  GammaFun.Presentation.ofNative S.hc S.C S.Ξ S.hΞ T.defSet T.carrier_gamma ![4] T.finite 3 T.label_ne_zero

theorem DegTriple.mem_appendedFullLift (T : S.DegTriple) (w : Fin 4 → VFType (M := M))
    (r : Fin 5 → CanonicalRV.RVSort M) :
    (w, r) ∈ T.rep.family.appendedFullLift.domain.carrier ↔
      (![w 1, w 2, w 3], r) ∈ T.carrier ∧ tupleRV ![w 0] = r ∘ ![4] := by
  show (w, r) ∈ (mixedVFPermutationDomain _ _).carrier ↔ _
  rw [mem_mixed_vf_permutation_domain]
  show (w ∘ appendedToOriginalVolumePermutation 3 0, r) ∈
      (selectedRVVFTailLift T.rep.family.domain T.rep.family.selected).carrier ↔ _
  rw [mem_selected_rv_vf_tail_lift]
  have e0 : appendedToOriginalVolumePermutation 3 0 0 = 1 := by decide
  have e1 : appendedToOriginalVolumePermutation 3 0 1 = 2 := by decide
  have e2 : appendedToOriginalVolumePermutation 3 0 2 = 3 := by decide
  have e3 : appendedToOriginalVolumePermutation 3 0 3 = 0 := by decide
  have hx : (w ∘ appendedToOriginalVolumePermutation 3 0) ∘ Fin.castAdd 1 = ![w 1, w 2, w 3] := by
    funext i; fin_cases i
    · show w (appendedToOriginalVolumePermutation 3 0 0) = w 1; rw [e0]
    · show w (appendedToOriginalVolumePermutation 3 0 1) = w 2; rw [e1]
    · show w (appendedToOriginalVolumePermutation 3 0 2) = w 3; rw [e2]
  have hy : (w ∘ appendedToOriginalVolumePermutation 3 0) ∘ Fin.natAdd 3 = ![w 0] := by
    funext i; fin_cases i; show w (appendedToOriginalVolumePermutation 3 0 3) = w 0; rw [e3]
  rw [hx, hy]
  exact Iff.rfl

theorem DegTriple.mem_appended' (T : S.DegTriple) (w : Fin 4 → VFType (M := M))
    (r : Fin 5 → CanonicalRV.RVSort M) :
    (w, r) ∈ T.rep.family.appendedFullLift.domain.carrier ↔
      ∃ h : ![r 0, r 1, r 2] ∈ T.obj.val.underlying.obj.domain.carrier,
        ![r 0, r 1, r 2] = tupleRV ![w 1, w 2, w 3] ∧ r 3 = T.obj.val.form.value ⟨_, h⟩ ∧ r 4 = 1 ∧
          CanonicalRV.encodedRv (w 0) = 1 := by
  rw [T.mem_appendedFullLift, T.mem_carrier]
  constructor
  · rintro ⟨⟨hA, h0, h1, h2⟩, ht⟩
    exact ⟨hA, h0, h1, h2, (congrFun ht 0).trans h2⟩
  · rintro ⟨hA, h0, h1, h2, h3⟩
    exact ⟨⟨hA, h0, h1, h2⟩, funext fun i => by fin_cases i; exact h3.trans h2.symm⟩

/-- `pt ⊗ V₁ ⊗ V₂ ⊗ V₃`. -/
def DegTriple.target (T : S.DegTriple) : GammaVolumeObjects S.base S.codes ((0+1)+2) :=
  S.pointCoef.prod S.hc T.obj

theorem DegTriple.mem_target (T : S.DegTriple) (v : Fin (0 + 3) → CanonicalRV.RVSort M) :
    v ∈ (T.target.val.underlying.obj.domain).carrier ↔ v ∈ T.obj.val.underlying.obj.domain.carrier := by
  show v ∈ (rvProductDomain _ _).carrier ↔ _
  rw [mem_rvProductDomain]
  constructor
  · rintro ⟨a, _, b, hb, he⟩
    have : b = v := by rw [← he]; funext i; fin_cases i <;> rfl
    exact this ▸ hb
  · intro hv
    exact ⟨Fin.elim0, Set.mem_univ _, v, hv, by funext i; fin_cases i <;> rfl⟩

theorem DegTriple.target_value (T : S.DegTriple) (u : T.target.val.underlying.obj.domain) :
    T.target.val.underlying.obj.value u = ![1, u.val (0 : Fin 3), u.val (1 : Fin 3), u.val (2 : Fin 3)] := by
  show (SpecialTransformations.Section4.rvProductObject _ _).value u = _
  rw [SpecialTransformations.Section4.rvProductObject_value, T.value]
  have hu := rvUnpack_val' u
  funext i; fin_cases i
  · rfl
  · show rvAppend _ _ (Fin.natAdd 1 (0 : Fin 3)) = _
    rw [rvAppend, Fin.append_right]
    exact congrFun (congrArg Prod.snd hu) (0 : Fin 3)
  · show rvAppend _ _ (Fin.natAdd 1 (1 : Fin 3)) = _
    rw [rvAppend, Fin.append_right]
    exact congrFun (congrArg Prod.snd hu) (1 : Fin 3)
  · show rvAppend _ _ (Fin.natAdd 1 (2 : Fin 3)) = _
    rw [rvAppend, Fin.append_right]
    exact congrFun (congrArg Prod.snd hu) (2 : Fin 3)

theorem DegTriple.target_density (T : S.DegTriple) (u : T.target.val.underlying.obj.domain)
    (hu : (fun i : Fin 3 => u.val i) ∈ T.obj.val.underlying.obj.domain.carrier) :
    T.target.val.form.value u = T.obj.val.form.value ⟨_, hu⟩ := by
  show ((S.pointCoef.val.form.prod T.obj.val.form).pullback (rvUnpack _ _)).value u = _
  rw [VolumeForm.pullback_value, VolumeForm.prod_value]
  show (VolumeForm.one _).value _ * _ = _
  rw [VolumeForm.one_value, one_mul]
  congr 1
  apply Subtype.ext
  show (rvUnpack _ _ u).val.2 = _
  rw [rvUnpack_val']
  funext i; fin_cases i <;> rfl

theorem DegTriple.mem_targetLift (T : S.DegTriple) (w : Fin 4 → VFType (M := M))
    (v : Fin (0 + 3) → CanonicalRV.RVSort M) :
    (w, v) ∈ (rvVolumeLift T.target.val).domain.carrier ↔
      v ∈ T.obj.val.underlying.obj.domain.carrier ∧ CanonicalRV.encodedRv (w 0) = 1 ∧
        v = tupleRV ![w 1, w 2, w 3] := by
  constructor
  · rintro ⟨u, hu, hv⟩
    have huv : u.val = v := hu
    rw [T.target_value] at hv
    refine ⟨(T.mem_target v).mp (huv ▸ u.property), (congrFun hv 0).symm, ?_⟩
    rw [← huv]
    funext i; fin_cases i
    · exact congrFun hv 1
    · exact congrFun hv 2
    · exact congrFun hv 3
  · rintro ⟨hA, h0, h1⟩
    refine ⟨⟨v, (T.mem_target v).mpr hA⟩, rfl, ?_⟩
    rw [T.target_value]
    funext i; fin_cases i
    · exact h0.symm
    · exact congrFun h1 0
    · exact congrFun h1 1
    · exact congrFun h1 2

/-- The comparison map `(w, (t, s, r)) ↦ (w, t)`. -/
def DegTriple.cmp (T : S.DegTriple) :
    SpecialTransformations.DefinableGeometry.Map T.rep.family.appendedFullLift.domain
      (rvVolumeLift T.target.val).domain :=
  mixedRVSelectMap _ _ ![(0 : Fin 5), (1 : Fin 5), (2 : Fin 5)] (fun q hq => by
    obtain ⟨w, r⟩ := q
    change Fin 4 → VFType (M := M) at w
    change Fin 5 → CanonicalRV.RVSort M at r
    obtain ⟨hA, h0, _, _, h3⟩ := (T.mem_appended' w r).mp hq
    have he : r ∘ ![(0 : Fin 5), (1 : Fin 5), (2 : Fin 5)] = ![r 0, r 1, r 2] := by funext i; fin_cases i <;> rfl
    refine (T.mem_targetLift w _).mpr ⟨?_, h3, ?_⟩
    · rw [he]; exact hA
    · rw [he]; exact h0)

theorem DegTriple.cmp_val (T : S.DegTriple) (q : T.rep.family.appendedFullLift.domain) :
    (T.cmp q).val = (q.val.1, q.val.2 ∘ ![(0 : Fin 5), (1 : Fin 5), (2 : Fin 5)]) := rfl

theorem DegTriple.cmp_bijective (T : S.DegTriple) : Function.Bijective T.cmp := by
  constructor
  · intro q q' he
    have he' := congrArg Subtype.val he
    rw [T.cmp_val, T.cmp_val] at he'
    have h1 : q.val.1 = q'.val.1 := (Prod.mk.inj he').1
    obtain ⟨⟨w, r⟩, hq⟩ := q
    obtain ⟨⟨w', r'⟩, hq'⟩ := q'
    change Fin 4 → VFType (M := M) at w w'
    change Fin 5 → CanonicalRV.RVSort M at r r'
    change w = w' at h1
    subst h1
    have hc := ((T.mem_appendedFullLift w r).mp hq).1
    have hc' := ((T.mem_appendedFullLift w r').mp hq').1
    have hr := T.label_unique hc hc'
    subst hr
    rfl
  · rintro ⟨⟨w, v⟩, hp⟩
    change Fin 4 → VFType (M := M) at w
    change Fin (0 + 3) → CanonicalRV.RVSort M at v
    obtain ⟨hA, h0, h1⟩ := (T.mem_targetLift w v).mp hp
    have hA' : ![v 0, v 1, v 2] ∈ T.obj.val.underlying.obj.domain.carrier := by
      have he : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
      rw [he]; exact hA
    let r : Fin 5 → CanonicalRV.RVSort M := ![v 0, v 1, v 2, T.obj.val.form.value ⟨_, hA'⟩, 1]
    have hr : (w, r) ∈ T.rep.family.appendedFullLift.domain.carrier := by
      refine (T.mem_appended' w r).mpr ⟨hA', ?_, rfl, rfl, h0⟩
      have he : ![r 0, r 1, r 2] = v := by funext i; fin_cases i <;> rfl
      rw [he]; exact h1
    refine ⟨⟨(w, r), hr⟩, Subtype.ext ?_⟩
    rw [T.cmp_val]
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> rfl

theorem DegTriple.cmp_density (T : S.DegTriple) (q : T.rep.family.appendedFullLift.domain) :
    T.rep.family.appendedFullLift.form.value q = (rvVolumeLift T.target.val).form.value (T.cmp q) := by
  obtain ⟨⟨w, r⟩, hq⟩ := q
  change Fin 4 → VFType (M := M) at w
  change Fin 5 → CanonicalRV.RVSort M at r
  obtain ⟨hA, h0, h1, h2, h3⟩ := (T.mem_appended' w r).mp hq
  have hl : T.rep.family.appendedFullLift.form.value ⟨(w, r), hq⟩ = r 3 := by
    refine (PositiveVFVolumeObject.permuteVF_density
      (T.rep.family.fullLift.reindexDegree (appended_family_lift_degree_eq (2+1) 0))
      (appendedToOriginalVolumePermutation (2+1) 0).symm ⟨(w, r), hq⟩).trans ?_
    show T.rep.family.fullLift.form.value _ = r 3
    rw [SelectedVFVolumeFamily.fullLift_density]
    show (nativeCoordinateVolumeFamily S.hc T.defSet ![4] T.finite 3 T.label_ne_zero).form.value _ = r 3
    rw [native_coordinate_volume_family_density]
    rfl
  rw [hl, rvVolumeLift_density]
  have hu : (fun i : Fin 3 => ((SpecialTransformations.Section9.liftLabelMap
      T.target.val.underlying.obj).toFun (T.cmp ⟨(w, r), hq⟩)).val i) ∈
        T.obj.val.underlying.obj.domain.carrier := by
    have he : (fun i : Fin 3 => ((SpecialTransformations.Section9.liftLabelMap
        T.target.val.underlying.obj).toFun (T.cmp ⟨(w, r), hq⟩)).val i) = ![r 0, r 1, r 2] := by
      funext i; fin_cases i <;> rfl
    rw [he]; exact hA
  rw [T.target_density _ hu, h1]
  congr 1
  apply Subtype.ext
  funext i; fin_cases i <;> rfl

/-- **The appended full lift of `T.rep` is the lift of `pt ⊗ V₁ ⊗ V₂ ⊗ V₃`.** -/
def DegTriple.iso (T : S.DegTriple) : VFVolumeIso T.rep.family.appendedFullLift (rvVolumeLift T.target.val) :=
  VFVolumeIso.of_bijection (VFVolumeBijection.of_preserving_vf_and_density S.hc S.codeContext
    T.cmp T.cmp_bijective (fun _ => rfl) T.cmp_density)

theorem DegTriple.iso_gamma (T : S.DegTriple) : T.iso.GammaDefinable S.base :=
  ⟨(GammaFun.presentation_appended_full_lift_gamma S.hc S.C S.Ξ S.hΞ T.rep).domain,
    (rv_volume_lift_gamma S.hc S.codeContext (gamma_named_code_context_base S.C S.Ξ S.hΞ)
      T.target.property).domain,
    vf_rv_coordinate_map_gamma T.cmp ![(0 : Fin 5), (1 : Fin 5), (2 : Fin 5)] (fun _ => rfl)
      (GammaFun.presentation_appended_full_lift_gamma S.hc S.C S.Ξ S.hΞ T.rep).domain⟩

theorem DegTriple.integralKRC_rep (T : S.DegTriple) :
    S.integralKRC T.rep = S.qInv * S.krcOf 3 (gammaVolumeBlowupClass S.hc S.codeContext S.base T.obj) := by
  rw [integralKRC, S.appendedIntegral_eq_of_lift_iso T.rep T.target T.iso T.iso_gamma]
  rw [← krcOf_point]
  exact S.krcOf_prod S.pointCoef T.obj

/-- **The weighted indicator of the product lift** in `fn(VF³, KRC)`. -/
def DegTriple.fn (T : S.DegTriple) : S.Fn 2 := S.q • Fn.ofRep T.rep

/-- **`∫ 1_{𝕃A₁×𝕃A₂×𝕃A₃} ω = [V₁][V₂][V₃]`.** -/
theorem DegTriple.integral_fn (T : S.DegTriple) :
    T.fn.integral = S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base T.V₁.obj) *
      S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base T.V₂.obj) *
        S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base T.V₃.obj) := by
  rw [DegTriple.fn, Fn.integral_smul, Fn.integral_ofRep, T.integralKRC_rep, ← mul_assoc, S.q_mul_qInv,
    one_mul]
  exact (S.krcOf_prod (T.V₁.obj.prod S.hc T.V₂.obj) T.V₃.obj).trans
    (congrArg (· * _) (S.krcOf_prod T.V₁.obj T.V₂.obj))

/-! ### Values -/

section Values

variable (T : S.DegTriple) (x : Fin (2+1) → VFType (M := M))

def DegTriple.rowMap : SpecialTransformations.DefinableGeometry.Map
    (S.rowObject T.rep x).val.underlying.obj.domain
    (degreeOnePointVolumeObject (S.extendVF x).codes).underlying.obj.domain :=
  (rvCoordinateSelectMap (S.extendVF x).codes (Fin.elim0 : Fin 0 → Fin 5)).restrict (Set.subset_univ _)

variable {x}

theorem DegTriple.rowMap_bijective (hA : tupleRV x ∈ T.obj.val.underlying.obj.domain.carrier) :
    Function.Bijective (T.rowMap x) := by
  constructor
  · intro u v _
    exact Subtype.ext (T.label_unique (r := u.val) (r' := v.val) u.property v.property)
  · intro w
    have hA' : ![tupleRV x 0, tupleRV x 1, tupleRV x 2] ∈ T.obj.val.underlying.obj.domain.carrier := by
      have he : ![tupleRV x 0, tupleRV x 1, tupleRV x 2] = tupleRV x := by funext i; fin_cases i <;> rfl
      rw [he]; exact hA
    let r : Fin 5 → CanonicalRV.RVSort M :=
      ![tupleRV x 0, tupleRV x 1, tupleRV x 2, T.obj.val.form.value ⟨_, hA'⟩, 1]
    have hmem : (x, r) ∈ T.carrier :=
      (T.mem_carrier x r).mpr ⟨hA', by funext i; fin_cases i <;> rfl, rfl, rfl⟩
    exact ⟨⟨r, hmem⟩, Subtype.ext (funext fun i => i.elim0)⟩

theorem DegTriple.row_value (u : (S.rowObject T.rep x).val.underlying.obj.domain) :
    (degreeOnePointVolumeObject (S.extendVF x).codes).underlying.obj.value (T.rowMap x u) =
      (S.rowObject T.rep x).val.underlying.obj.value u := by
  rw [degree_one_point_volume_coordinates]
  obtain ⟨_, _, _, h2⟩ := (T.mem_carrier x u.val).mp u.property
  funext i
  fin_cases i
  exact h2.symm

theorem DegTriple.row_density (r : (S.extendVF x).RVUnit)
    (hA : tupleRV x ∈ T.obj.val.underlying.obj.domain.carrier)
    (hr : r.val = T.obj.val.form.value ⟨_, hA⟩) (u : (S.rowObject T.rep x).val.underlying.obj.domain) :
    ((S.extendVF x).rescaleObj (S.extendVF x).pointCoef r).val.form.value (T.rowMap x u) =
      (S.rowObject T.rep x).val.form.value u := by
  obtain ⟨hA', h0, h1, _⟩ := (T.mem_carrier x u.val).mp u.property
  change r.val * 1 = u.val (3 : Fin 5)
  rw [mul_one, hr, h1]
  congr 1
  exact Subtype.ext h0.symm

def DegTriple.rowIso (r : (S.extendVF x).RVUnit)
    (hA : tupleRV x ∈ T.obj.val.underlying.obj.domain.carrier)
    (hr : r.val = T.obj.val.form.value ⟨_, hA⟩) :
    RVVolumeIso (S.rowObject T.rep x).val ((S.extendVF x).rescaleObj (S.extendVF x).pointCoef r).val :=
  RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext x)
    (SpecialTransformations.Section4.rvFiniteIsoOfAmbient
      (SpecialTransformations.Section4.rvIsoOfVolumePreservingBijection (T.rowMap x) (T.rowMap_bijective hA)
      (fun u => T.row_value u)))
    (fun u => T.row_value u) (fun u => T.row_density r hA hr u)

theorem DegTriple.krcValue_rep_mem (r : (S.extendVF x).RVUnit)
    (hA : tupleRV x ∈ T.obj.val.underlying.obj.domain.carrier)
    (hr : r.val = T.obj.val.form.value ⟨_, hA⟩) :
    S.krcValue T.rep x = (S.extendVF x).rv0 r * (S.extendVF x).qInv := by
  have hR : VolumeObjectGamma (S.rowObject T.rep x).val (S.extendVF x).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject T.rep x).property
  have hcl : S.rowValue T.rep x =
      (S.extendVF x).rvClass ((S.extendVF x).toObj ((S.extendVF x).rescaleObj (S.extendVF x).pointCoef r)) :=
    gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
      (U := ⟨_, hR⟩) (V := (S.extendVF x).rescaleObj (S.extendVF x).pointCoef r) (T.rowIso r hA hr)
      (gamma_volume_iso_of_full_map (T.rowIso r hA hr) (T.rowMap x)
        (gamma_essential_volume_domain _ hR.coordinates)
        (gamma_rv_coordinate_map S.hc (T.rowMap x) (Fin.elim0 : Fin 0 → Fin 5) hR.coordinates.domain
          (fun w => funext fun i => i.elim0))
        (fun u => funext fun i => i.elim0))
  rw [krcValue, hcl, Setting.rv0, mul_assoc, (S.extendVF x).q_mul_qInv, mul_one]

theorem DegTriple.krcValue_rep_not_mem (hA : tupleRV x ∉ T.obj.val.underlying.obj.domain.carrier) :
    S.krcValue T.rep x = 0 := by
  have hE : (S.rowObject T.rep x).val.underlying.obj.domain.carrier = ∅ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    obtain ⟨hA', h0, _, _⟩ := (T.mem_carrier x u).mp hu
    exact hA (h0 ▸ hA')
  have hcl : S.rowValue T.rep x = 0 := by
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

/-- **The value on the lift is `[ω₁ ω₂ ω₃(rv x)]₀`.** -/
theorem DegTriple.value_fn_mem (r : (S.extendVF x).RVUnit)
    (hA : tupleRV x ∈ T.obj.val.underlying.obj.domain.carrier)
    (hr : r.val = T.obj.val.form.value ⟨_, hA⟩) : T.fn.value x = (S.extendVF x).rv0 r := by
  rw [DegTriple.fn, Fn.value_smul, Fn.value_ofRep, T.krcValue_rep_mem r hA hr, toPoint, krcExt_q]
  rw [mul_comm, mul_assoc, mul_comm (S.extendVF x).qInv, (S.extendVF x).q_mul_qInv, mul_one]

/-- **The value outside the lift is `0`.** -/
theorem DegTriple.value_fn_not_mem (hA : tupleRV x ∉ T.obj.val.underlying.obj.domain.carrier) :
    T.fn.value x = 0 := by
  rw [DegTriple.fn, Fn.value_smul, Fn.value_ofRep, T.krcValue_rep_not_mem hA, mul_zero]

end Values

end Setting

end FourierSection2
