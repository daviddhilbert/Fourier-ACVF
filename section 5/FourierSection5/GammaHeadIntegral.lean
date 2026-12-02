import FourierSection2.GammaLibrary
import FourierSection3.Library

/-!
# Head integrals with `Γ`-parameters

Integration of the first `VF`-coordinate of functions on `VFⁿ⁺² × Γˡ` (Section 2's `GFun`), with
Fubini: `(gHeadI F).fibre γ = Fn.headIntegral (F.fibre γ)` (`fibre_gHeadI`) and
`(gHeadI F)(x, γ) = ∫ F(-, x, γ)` over `S⟨γ⟩⟨x⟩` (`value_gHeadI`).

Construction. For a homogeneous representative `F` on `VFˡ × VFⁿ⁺²`, invariant in the block `c`
under `v(c) = v(c')`:

* `fibRel F`: the relation `(p, t) ↦ p` lies in the density-graph domain of the fibre of `F` over
  `vrv(t)`, for codes `t ∈ RVˡ`; it is `Γ`-definable over `S` (`gamma_fibRel`) and at a code of `γ` it
  is membership in that domain (`fibRel_iff`).
* `uprep F`: one head preparation over `S` of the whole space, uniform in the codes (upstream
  `relative_prepare_gamma_relation`); `fibPrep F γ`: its restriction to the domain of the fibre over
  `γ` (`restrictPrep`), a head preparation over `S⟨γ⟩`.
* `headFib F γ`: the head integral of the fibre over `γ` along `fibPrep F γ` (`headIntegralWith`), with
  `krcValue_headIntegralWith` (the pointwise Fubini of Section 2 along any preparation).
* `headCarrier F`: the glued carrier `{(c, x, s) : (x, s) = headKey (V p), p in the domain over v(c)}`,
  `Γ`-definable over `S` and invariant in the block; `gHead F` the representative on `VFⁿ⁺¹ × Γˡ`
  (Section 2's `GRep.ofNative`). Its fibre over `γ` is `headFib F γ` (`fibreNative_headCarrier`), so
  `krcValue_fibreRep_gHead`.

No gluing by compactness is needed: the preparation is uniform in the parameter.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier)
open FourierSection2 FourierSection2.Setting

namespace FourierSection5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (T : Setting M) {n k : ℕ}

/-- The head integral of a representative along a given `Γ`-definable head preparation. -/
def headIntegralWith (F : T.Rep (n+1) k)
    (P : HeadPreparation (nativeMixedVolumeDomain T.hc F.family.densityGraph.domain))
    (hPt : GammaSetDefinable T.base (carrier P.target)) : T.Rep n (k+1) where
  arity := 1 + P.arity
  family := F.family.headIntegral T.hc T.Ξ P
  gamma := GammaFun.head_integral_family_gamma T.hc T.C T.Ξ T.hΞ F.family P hPt

/-- **Fubini, pointwise, along any head preparation.** -/
theorem krcValue_headIntegralWith (F : T.Rep (n+1) k)
    (P : HeadPreparation (nativeMixedVolumeDomain T.hc F.family.densityGraph.domain))
    (hP : GammaGraphDefinable T.base (SpecialTransformations.Section5.pointMapGraph P.map))
    (hPt : GammaSetDefinable T.base (carrier P.target)) (x : Fin (n+1) → VFType (M := M)) :
    T.krcValue (headIntegralWith T F P hPt) x = (T.extendVF x).integralKRC (T.fibreRep F x) := by
  have hD := T.rowContext_subset x
  let R := headFibreStandardContraction T.hc T.codeContext (T.extCodeContext x) F.family P x hD
  have hR : GammaProgramDefinable (T.extendVF x).base R.program :=
    gammaProgram_changeBase (T.rowBase_dominated x) _
      (gamma_head_fibre_standard_contraction T.hc T.codeContext (T.extCodeContext x) F.family P hP hPt x hD)
  rw [krcValue, integralKRC]
  congr 1
  rw [GammaFun.presentation_appended_integral_eq (T.extendVF x).hc (T.extendVF x).C (T.extendVF x).Ξ
    (T.extendVF x).hΞ (T.extendVF x).generated (T.extendVF x).γ (T.extendVF x).hγ (T.extendVF x).hγ1
    (T.fibreRep F x) R hR]
  have hRow : VolumeObjectGamma ((((headIntegralWith T F P hPt).family).rowInContext x).extend hD) (T.extendVF x).base :=
    ((headIntegralWith T F P hPt).gamma.row T.hc x |>.extend hD).changeBase (T.rowBase_dominated x)
  exact gammaVolumeBlowupClass_iso T.hc (T.extCodeContext x) (T.extendVF x).base
    (headFibreIntegralVolumeIso T.hc T.codeContext (T.extCodeContext x) (T.extendVF x).Ξ F.family P x hD)
    (gamma_volume_iso_of_label_identity T.hc _ hRow rfl (fun _ => rfl))

section Restrict

open SpecialTransformations.Section5 in
/-- **The restriction of a head preparation of the whole space** to a definable set `A` on which
it is uniform. -/
def restrictPrep {P : Base (M := M)} {S0 : Set M} {m : ℕ} (hPS : P.real ⊆ S0)
    (V : HeadPreparation (PresentedSet.univ (pointSpace (M := M) (n+1) m) P.real))
    (hVb : SpecialRelativeBoundary V.map 0 none (some false))
    (A : SpecialTransformations.Section5.DefSet (M := M) S0 (n+1) m)
    (hU : ∀ b c : V.target, SameRV b.val c.val → TailEq b.val c.val →
      ((V.inverseMap b).val ∈ carrier A ↔ (V.inverseMap c).val ∈ carrier A)) : HeadPreparation A :=
  ⟨V.arity, restrictPointImage (extendPointMap V.map hPS) A (Set.subset_univ _),
    restrictPointMap (extendPointMap V.map hPS) A (Set.subset_univ _),
    specialRelativeBoundary_forget (specialRelativeBoundary_restrict _ A _
      (specialRelativeBoundary_extendBase V.map hPS hVb)),
    restrictPointImage_headSaturated (extendPointMap V.map hPS)
      (show Function.Bijective (extendPointMap V.map hPS) from V.bijective) V.saturated A (Set.subset_univ _)
      (fun b c he ht => hU ⟨b.val, b.property⟩ ⟨c.val, c.property⟩ he ht)⟩

open SpecialTransformations.Section5 in
theorem mem_restrictPrep_target {P : Base (M := M)} {S0 : Set M} {m : ℕ} (hPS : P.real ⊆ S0)
    (V : HeadPreparation (PresentedSet.univ (pointSpace (M := M) (n+1) m) P.real))
    (hVb : SpecialRelativeBoundary V.map 0 none (some false))
    (A : SpecialTransformations.Section5.DefSet (M := M) S0 (n+1) m)
    (hU : ∀ b c : V.target, SameRV b.val c.val → TailEq b.val c.val →
      ((V.inverseMap b).val ∈ carrier A ↔ (V.inverseMap c).val ∈ carrier A)) (q : Point (M := M) (n+1) V.arity) :
    q ∈ carrier (restrictPrep hPS V hVb A hU).target ↔
      ∃ p, p ∈ carrier A ∧ (V.map ⟨p, Set.mem_univ _⟩).val = q := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, a.property, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

open SpecialTransformations.Section5 in
/-- The graph of `V` is `Γ`-definable over any base containing its real parameters. -/
theorem gamma_graph_prep {P Q : Base (M := M)} {m : ℕ} (hPQ : P.real ⊆ Q.real)
    (V : HeadPreparation (PresentedSet.univ (pointSpace (M := M) (n+1) m) P.real)) :
    GammaGraphDefinable Q (fun p q => (V.map ⟨p, Set.mem_univ _⟩).val = q) :=
  GammaGraphDefinable.congr ((gammaLogicInput Q).real_map_graph (extendPointMap V.map hPQ))
    (fun p q => ⟨fun ⟨a, ha, hq⟩ => by subst ha; exact hq, fun h => ⟨⟨p, Set.mem_univ _⟩, rfl, h⟩⟩)

open SpecialTransformations.Section5 in
theorem restrictPrep_graph {P Q : Base (M := M)} {S0 : Set M} {m : ℕ} (hPS : P.real ⊆ S0) (hPQ : P.real ⊆ Q.real)
    (V : HeadPreparation (PresentedSet.univ (pointSpace (M := M) (n+1) m) P.real))
    (hVb : SpecialRelativeBoundary V.map 0 none (some false))
    (A : SpecialTransformations.Section5.DefSet (M := M) S0 (n+1) m) (hA : GammaSetDefinable Q (carrier A))
    (hU : ∀ b c : V.target, SameRV b.val c.val → TailEq b.val c.val →
      ((V.inverseMap b).val ∈ carrier A ↔ (V.inverseMap c).val ∈ carrier A)) :
    GammaGraphDefinable Q (pointMapGraph (restrictPrep hPS V hVb A hU).map) := by
  apply GammaGraphDefinable.congr ((gammaLogicInput Q).restrict_graph hA (gamma_graph_prep hPQ V))
  intro p q
  constructor
  · rintro ⟨hp, hq⟩
    exact ⟨⟨p, hp⟩, rfl, hq⟩
  · rintro ⟨a, rfl, hq⟩
    exact ⟨a.property, hq⟩

open SpecialTransformations.Section5 in
theorem restrictPrep_target {P Q : Base (M := M)} {S0 : Set M} {m : ℕ} (hPS : P.real ⊆ S0) (hPQ : P.real ⊆ Q.real)
    (V : HeadPreparation (PresentedSet.univ (pointSpace (M := M) (n+1) m) P.real))
    (hVb : SpecialRelativeBoundary V.map 0 none (some false))
    (A : SpecialTransformations.Section5.DefSet (M := M) S0 (n+1) m) (hA : GammaSetDefinable Q (carrier A))
    (hU : ∀ b c : V.target, SameRV b.val c.val → TailEq b.val c.val →
      ((V.inverseMap b).val ∈ carrier A ↔ (V.inverseMap c).val ∈ carrier A)) :
    GammaSetDefinable Q (carrier (restrictPrep hPS V hVb A hU).target) := by
  have h := (gammaLogicInput Q).image_graph ((gammaLogicInput Q).restrict_graph hA (gamma_graph_prep hPQ V))
  have e : carrier (restrictPrep hPS V hVb A hU).target =
      {q | ∃ p, p ∈ carrier A ∧ (V.map ⟨p, Set.mem_univ _⟩).val = q} :=
    Set.ext (mem_restrictPrep_target hPS V hVb A hU)
  rw [e]
  exact h

end Restrict

/-! ### The uniform relation of the fibre domains -/

section Uniform



variable {B : Base (M := M)}

/-- `{q : q.2 j = q.2 j'}` is `Γ`-definable. -/
theorem gamma_rv_coords_eq {N m : ℕ} (j j' : Fin m) :
    GammaSetDefinable B {q : Point (M := M) N m | q.2 j = q.2 j'} := by
  have h0 := SpecialTransformations.Section9.GammaLift.gamma_coordinate_graph (B := B) (n := N) (m := m)
    (Fin.elim0 : Fin 0 → Fin N) (fun _ : Fin 1 => j)
  have h1 := h0.preimage_maps (SpecialTransformations.Section5.Map.id
      (SpecialTransformations.Section5.PresentedSet.univ (SpecialTransformations.Section5.pointSpace (M := M) N m) B.real))
    (SpecialTransformations.Section9.GammaLift.pointCoordinateMap (Fin.elim0 : Fin 0 → Fin N) (fun _ : Fin 1 => j') B.real)
  convert h1.diagonal using 1
  ext q
  constructor
  · intro h
    change ((q.1 ∘ Fin.elim0, q.2 ∘ fun _ => j') : Point (M := M) 0 1) = (q.1 ∘ Fin.elim0, q.2 ∘ fun _ => j)
    exact Prod.ext rfl (funext fun _ => h.symm)
  · intro h
    have h2 := congrArg (fun z : Point (M := M) 0 1 => z.2 0) h
    exact h2.symm

variable {S : Setting M} {n l k : ℕ}

/-- **The uniform relation**: `(p, t) ↦ p` lies in the density-graph domain of the fibre at `vrv(t)`. -/
def fibRel (F : S.Rep (l + (n+1)) k) (p : Point (M := M) (n+1+1) (F.arity+1+1)) (z : Point (M := M) 0 l) : Prop :=
  (∃ c : Fin l → VFType (M := M), (∀ i, SpecialTransformations.Section5.rv (c i) = z.2 i) ∧
    ((gcat c p.1, p.2 ∘ Fin.castAdd 1) : Point (M := M) (l + (n+1) + 1) (F.arity + 1)) ∈ S.gDens F) ∧
  p.2 (Fin.last _) = p.2 (Fin.castAdd 1 (Fin.last _))

theorem gamma_fibRel (F : S.Rep (l + (n+1)) k) : GammaGraphDefinable S.base (fibRel F) := by
  let L := gammaLogicInput S.base
  let a := F.arity
  let W : Set (Point (M := M) (l + (n+1+1)) (l + (a+1+1))) :=
    {w | (∀ i : Fin l, w.2 (Fin.castAdd (a+1+1) i) = SpecialTransformations.Section5.rv (w.1 (Fin.castAdd (n+1+1) i))) ∧
      ((w.1, w.2 ∘ Fin.natAdd l ∘ Fin.castAdd 1) : Point (M := M) (l + (n+1) + 1) (a + 1)) ∈ S.gDens F ∧
      w.2 (Fin.natAdd l (Fin.last (a+1))) = w.2 (Fin.natAdd l (Fin.castAdd 1 (Fin.last a)))}
  have hW : GammaSetDefinable S.base W :=
    L.inter gamma_rv_block (L.inter (gamma_mixed_coordinate_preimage F.gamma.densityGraph
      (id : Fin (l + (n+1) + 1) → Fin (l + (n+1+1))) (Fin.natAdd l ∘ Fin.castAdd 1)) (gamma_rv_coords_eq _ _))
  have t₁ := L.swap_graph (L.restrict_graph hW (SpecialTransformations.Section9.GammaLift.gamma_coordinate_graph (B := S.base)
    (n := l + (n+1+1)) (m := l + (a+1+1)) (Fin.natAdd l : Fin (n+1+1) → Fin (l + (n+1+1)))
    (Fin.natAdd l : Fin (a+1+1) → Fin (l + (a+1+1)))))
  have t₂ := SpecialTransformations.Section9.GammaLift.gamma_coordinate_graph (B := S.base)
    (n := l + (n+1+1)) (m := l + (a+1+1)) (Fin.elim0 : Fin 0 → Fin (l + (n+1+1))) (Fin.castAdd (a+1+1) : Fin l → Fin (l + (a+1+1)))
  apply GammaGraphDefinable.congr (L.comp_graph t₁ t₂)
  intro p z
  constructor
  · rintro ⟨w, ⟨⟨hrv, hD, hlast⟩, hp⟩, hz⟩
    subst hp hz
    refine ⟨⟨w.1 ∘ Fin.castAdd (n+1+1), fun i => (hrv i).symm, ?_⟩, hlast⟩
    have he : gcat (w.1 ∘ Fin.castAdd (n+1+1)) (w.1 ∘ Fin.natAdd l) = w.1 := Fin.append_castAdd_natAdd
    change ((gcat (w.1 ∘ Fin.castAdd (n+1+1)) (w.1 ∘ Fin.natAdd l), w.2 ∘ Fin.natAdd l ∘ Fin.castAdd 1) :
      Point (M := M) (l + (n+1) + 1) (a + 1)) ∈ S.gDens F
    rw [he]
    exact hD
  · rintro ⟨⟨c, hc, hD⟩, hlast⟩
    refine ⟨(gcat c p.1, Fin.append z.2 p.2), ⟨⟨fun i => ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · change Fin.append z.2 p.2 (Fin.castAdd (a+1+1) i) = SpecialTransformations.Section5.rv (gcat c p.1 (Fin.castAdd (n+1+1) i))
      rw [Fin.append_left, gcat_left]
      exact (hc i).symm
    · have he : Fin.append z.2 p.2 ∘ Fin.natAdd l ∘ Fin.castAdd 1 = p.2 ∘ Fin.castAdd 1 :=
        funext fun j => Fin.append_right z.2 p.2 _
      change ((gcat c p.1, Fin.append z.2 p.2 ∘ Fin.natAdd l ∘ Fin.castAdd 1) :
        Point (M := M) (l + (n+1) + 1) (a + 1)) ∈ S.gDens F
      rw [he]
      exact hD
    · change Fin.append z.2 p.2 (Fin.natAdd l (Fin.last (a+1))) = Fin.append z.2 p.2 (Fin.natAdd l (Fin.castAdd 1 (Fin.last a)))
      rw [Fin.append_right, Fin.append_right]
      exact hlast
    · exact Prod.ext (funext fun j => (gcat_right c p.1 j).symm) (funext fun j => (Fin.append_right z.2 p.2 j).symm)
    · exact Prod.ext (funext fun j => j.elim0) (funext fun j => (Fin.append_left z.2 p.2 j).symm)

/-- **At a code `t` of `γ`, the uniform relation is membership in the density-graph domain of the
fibre over `γ`.** -/
theorem fibRel_iff (F : S.GRep (n+1) l k) {γ : Fin l → Values.Gamma (M := M)} {z : Point (M := M) 0 l}
    (hz : ∀ i, Values.vrv (z.2 i) = (γ i).val) (p : Point (M := M) (n+1+1) (F.rep.arity+1+1)) :
    fibRel F.rep p z ↔
      p ∈ carrier (nativeMixedVolumeDomain (S.extendGamma γ).hc (F.fibreRep γ).family.densityGraph.domain) := by
  rw [nativeMixedVolumeDomain_carrier]
  change _ ↔ ((p.1, p.2) : Point (M := M) (n+1+1) (F.rep.arity+1+1)) ∈
    (volumeDensityGraph (F.fibreRep γ).family.form).carrier
  rw [mem_densGraph_iff]
  constructor
  · rintro ⟨⟨c, hc, hD⟩, hlast⟩
    have hcγ : GHasVal c γ := fun i => by
      change Values.vrv (CanonicalRV.encodedRv (c i)) = (γ i).val
      rw [← hz i, ← hc i]
      rfl
    exact ⟨⟨c, hcγ, hD⟩, hlast⟩
  · rintro ⟨⟨c, hcγ, hD⟩, hlast⟩
    choose c' hc' using fun i => CanonicalRV.encodedRv_surjective (M := M) (z.2 i)
    have hgv : ∀ i, gv (c i) = gv (c' i) := fun i => by
      rw [hcγ i]
      change (γ i).val = Values.vrv (CanonicalRV.encodedRv (c' i))
      rw [hc' i, hz i]
    exact ⟨⟨c', fun i => hc' i, (F.inv c c' hgv p.1 _).mp hD⟩, hlast⟩

open SpecialTransformations.Section5 (PresentedSet pointSpace SameRV TailEq) in
/-- **One head preparation over `S`, uniform in the codes of `γ`.** -/
theorem exists_uniform_prep (F : S.Rep (l + (n+1)) k) :
    ∃ V : HeadPreparation (PresentedSet.univ (pointSpace (M := M) (n+1+1) (F.arity+1+1)) S.base.real),
      SpecialRelativeBoundary V.map 0 none (some false) ∧
      ∀ b c : V.target, SameRV b.val c.val → TailEq b.val c.val → ∀ z,
        fibRel F (V.inverseMap b).val z ↔ fibRel F (V.inverseMap c).val z := by
  obtain ⟨V, hVb, _, hU⟩ := relative_prepare_gamma_relation S.codeContext.saturated S.codeContext.model00 S.base
    ((Cardinal.mk_le_mk_of_subset (gamma_named_code_context_base S.C S.Ξ S.hΞ)).trans_lt S.codeContext.small)
    (generatedBaseVFField S.generated) (fibRel F) (gamma_fibRel F)
  exact ⟨V, hVb, hU⟩

open SpecialTransformations.Section5 (PresentedSet pointSpace) in
/-- The uniform head preparation. -/
def uprep (F : S.Rep (l + (n+1)) k) :
    HeadPreparation (PresentedSet.univ (pointSpace (M := M) (n+1+1) (F.arity+1+1)) S.base.real) :=
  Classical.choose (exists_uniform_prep F)

theorem uprep_boundary (F : S.Rep (l + (n+1)) k) : SpecialRelativeBoundary (uprep F).map 0 none (some false) :=
  (Classical.choose_spec (exists_uniform_prep F)).1

open SpecialTransformations.Section5 (SameRV TailEq) in
theorem uprep_uniform (F : S.Rep (l + (n+1)) k) (b c : (uprep F).target) (he : SameRV b.val c.val)
    (ht : TailEq b.val c.val) (z : Point (M := M) 0 l) :
    fibRel F ((uprep F).inverseMap b).val z ↔ fibRel F ((uprep F).inverseMap c).val z :=
  (Classical.choose_spec (exists_uniform_prep F)).2 b c he ht z

/-- A code of `γ`. -/
def gcode (γ : Fin l → Values.Gamma (M := M)) : Point (M := M) 0 l :=
  (Fin.elim0, fun i => CanonicalRV.encodedRv ((exists_hasVal γ).choose i))

theorem gcode_vrv (γ : Fin l → Values.Gamma (M := M)) (i : Fin l) : Values.vrv ((gcode γ).2 i) = (γ i).val :=
  (exists_hasVal γ).choose_spec i

theorem real_sub_codes (γ : Fin l → Values.Gamma (M := M)) : S.base.real ⊆ (S.extendGamma γ).codes :=
  (S.le_extendGamma γ).real.trans (gamma_named_code_context_base _ _ _)

open SpecialTransformations.Section5 (SameRV TailEq) in
theorem uprep_uniform_fib (F : S.GRep (n+1) l k) (γ : Fin l → Values.Gamma (M := M)) (b c : (uprep F.rep).target)
    (he : SameRV b.val c.val) (ht : TailEq b.val c.val) :
    ((uprep F.rep).inverseMap b).val ∈
        carrier (nativeMixedVolumeDomain (S.extendGamma γ).hc (F.fibreRep γ).family.densityGraph.domain) ↔
      ((uprep F.rep).inverseMap c).val ∈
        carrier (nativeMixedVolumeDomain (S.extendGamma γ).hc (F.fibreRep γ).family.densityGraph.domain) := by
  rw [← fibRel_iff F (gcode_vrv γ), ← fibRel_iff F (gcode_vrv γ)]
  exact uprep_uniform F.rep b c he ht (gcode γ)

/-- **The head preparation of the fibre over `γ`**: the restriction of the uniform one. -/
def fibPrep (F : S.GRep (n+1) l k) (γ : Fin l → Values.Gamma (M := M)) :
    HeadPreparation (nativeMixedVolumeDomain (S.extendGamma γ).hc (F.fibreRep γ).family.densityGraph.domain) :=
  restrictPrep (real_sub_codes γ) (uprep F.rep) (uprep_boundary F.rep) _ (uprep_uniform_fib F γ)

theorem fibPrep_target (F : S.GRep (n+1) l k) (γ : Fin l → Values.Gamma (M := M)) :
    GammaSetDefinable (S.extendGamma γ).base (carrier (fibPrep F γ).target) :=
  restrictPrep_target (real_sub_codes γ) (S.le_extendGamma γ).real (uprep F.rep) (uprep_boundary F.rep) _
    (F.fibreRep γ).gamma.densityGraph (uprep_uniform_fib F γ)

theorem fibPrep_graph (F : S.GRep (n+1) l k) (γ : Fin l → Values.Gamma (M := M)) :
    GammaGraphDefinable (S.extendGamma γ).base
      (SpecialTransformations.Section5.pointMapGraph (fibPrep F γ).map) :=
  restrictPrep_graph (real_sub_codes γ) (S.le_extendGamma γ).real (uprep F.rep) (uprep_boundary F.rep) _
    (F.fibreRep γ).gamma.densityGraph (uprep_uniform_fib F γ)

/-- **The head integral of the fibre over `γ`**, along `fibPrep`. -/
def headFib (F : S.GRep (n+1) l k) (γ : Fin l → Values.Gamma (M := M)) : (S.extendGamma γ).Rep n (k+1) :=
  headIntegralWith (S.extendGamma γ) (F.fibreRep γ) (fibPrep F γ) (fibPrep_target F γ)

theorem krcValue_headFib (F : S.GRep (n+1) l k) (γ : Fin l → Values.Gamma (M := M)) (x : Fin (n+1) → VFType (M := M)) :
    (S.extendGamma γ).krcValue (headFib F γ) x =
      ((S.extendGamma γ).extendVF x).integralKRC ((S.extendGamma γ).fibreRep (F.fibreRep γ) x) :=
  krcValue_headIntegralWith _ _ _ (fibPrep_graph F γ) (fibPrep_target F γ) x

/-- The `RV`-code of the block `c` of `q = (c, x, r)`, as a `Γ`-graph. -/
theorem gamma_code_graph {B : Base (M := M)} {N m : ℕ} :
    GammaGraphDefinable B (fun (q : Point (M := M) (l + N) m) (z : Point (M := M) 0 l) =>
      z = (Fin.elim0, fun i => SpecialTransformations.Section5.rv (q.1 (Fin.castAdd N i)))) := by
  let L := gammaLogicInput B
  let E : Set (Point (M := M) (l + N) (l + m)) := {u | ∀ i : Fin l,
    u.2 (Fin.castAdd m i) = SpecialTransformations.Section5.rv (u.1 (Fin.castAdd N i))}
  have hE : GammaSetDefinable B E := gamma_rv_block
  have t₁ := L.swap_graph (L.restrict_graph hE (SpecialTransformations.Section9.GammaLift.gamma_coordinate_graph (B := B)
    (n := l + N) (m := l + m) (id : Fin (l + N) → Fin (l + N)) (Fin.natAdd l : Fin m → Fin (l + m))))
  have t₂ := SpecialTransformations.Section9.GammaLift.gamma_coordinate_graph (B := B)
    (n := l + N) (m := l + m) (Fin.elim0 : Fin 0 → Fin (l + N)) (Fin.castAdd m : Fin l → Fin (l + m))
  apply GammaGraphDefinable.congr (L.comp_graph t₁ t₂)
  intro q z
  constructor
  · rintro ⟨u, ⟨hu, hq⟩, hz⟩
    subst hq hz
    refine Prod.ext (funext fun j => j.elim0) (funext fun i => hu i)
  · rintro rfl
    refine ⟨(q.1, Fin.append (fun i => SpecialTransformations.Section5.rv (q.1 (Fin.castAdd N i))) q.2),
      ⟨fun i => Fin.append_left (fun i => SpecialTransformations.Section5.rv (q.1 (Fin.castAdd N i))) q.2 i, ?_⟩, ?_⟩
    · exact Prod.ext rfl (funext fun j =>
        (Fin.append_right (fun i => SpecialTransformations.Section5.rv (q.1 (Fin.castAdd N i))) q.2 j).symm)
    · exact Prod.ext (funext fun j => j.elim0) (funext fun i =>
        (Fin.append_left (fun i => SpecialTransformations.Section5.rv (q.1 (Fin.castAdd N i))) q.2 i).symm)

/-- `fibRel` depends on the code only through its valuation. -/
theorem fibRel_congr (F : S.GRep (n+1) l k) {z z' : Point (M := M) 0 l}
    (hz : ∀ i, Values.vrv (z.2 i) = Values.vrv (z'.2 i)) (p : Point (M := M) (n+1+1) (F.rep.arity+1+1)) :
    fibRel F.rep p z → fibRel F.rep p z' := by
  rintro ⟨⟨c, hc, hD⟩, hlast⟩
  choose c' hc' using fun i => CanonicalRV.encodedRv_surjective (M := M) (z'.2 i)
  have hgv : ∀ i, gv (c i) = gv (c' i) := fun i => by
    change Values.vrv (CanonicalRV.encodedRv (c i)) = Values.vrv (CanonicalRV.encodedRv (c' i))
    rw [hc' i]
    exact (congrArg Values.vrv (hc i)).trans (hz i)
  exact ⟨⟨c', fun i => hc' i, (F.inv c c' hgv p.1 _).mp hD⟩, hlast⟩

/-- **The carrier of the head integral on `VFⁿ⁺¹ × Γˡ`**: `(c, x, s)` with `c` nonzero and
`(x, s) = headKey (V p)` for some `p` in the density-graph domain of the fibre over `v(c)`. -/
def headCarrier (F : S.GRep (n+1) l k) : Set (Point (M := M) (l + n + 1) (1 + (uprep F.rep).arity)) :=
  {q | (∀ i : Fin l, q.1 (Fin.castAdd (n+1) i) ≠ 0) ∧ ∃ p, fibRel F.rep p
      (Fin.elim0, fun i => SpecialTransformations.Section5.rv (q.1 (Fin.castAdd (n+1) i))) ∧
    SpecialTransformations.Section5.headKey ((uprep F.rep).map ⟨p, Set.mem_univ _⟩).val = (q.1 ∘ Fin.natAdd l, q.2)}

theorem gamma_headCarrier (F : S.GRep (n+1) l k) : GammaSetDefinable S.base (headCarrier F) := by
  let L := gammaLogicInput S.base
  let V := uprep F.rep
  have hnz : GammaSetDefinable S.base {q : Point (M := M) (l + n + 1) (1 + V.arity) |
      ∀ i : Fin l, q.1 (Fin.castAdd (n+1) i) ≠ 0} :=
    gamma_forall_fin_point l _ (fun i => gamma_coord_ne_zero S.hc (Fin.castAdd (n+1) i))
  -- `(q, p) ↦ fibRel p (code q)`
  have Φ₁ := L.comp_graph (gamma_code_graph (B := S.base) (l := l) (N := n+1) (m := 1 + V.arity))
    (L.swap_graph (gamma_fibRel F.rep))
  -- `(p, q) ↦ headKey (V p) = (q.1 ∘ natAdd l, q.2)`
  have hkey : GammaGraphDefinable S.base (fun (b : Point (M := M) (n+1+1) V.arity) (y : Point (M := M) (n+1) (1 + V.arity)) =>
      SpecialTransformations.Section5.headKey b = y) := by
    apply GammaGraphDefinable.congr (SpecialTransformations.Section9.GammaLift.gamma_global_map_graph
      (SpecialTransformations.Section5.headKeyMap (SpecialTransformations.Section5.PresentedSet.univ
        (SpecialTransformations.Section5.pointSpace (M := M) (n+1+1) V.arity) S.base.real)))
    intro b y
    rw [SpecialTransformations.Section5.headKeyMap_apply]
  have Φ₂ := L.comp_graph (L.comp_graph (gamma_graph_prep (Set.Subset.refl _) V) hkey)
    (L.swap_graph (SpecialTransformations.Section9.GammaLift.gamma_coordinate_graph (B := S.base)
      (n := l + (n+1)) (m := 1 + V.arity) (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) (id : Fin (1 + V.arity) → Fin (1 + V.arity))))
  have Φ := GammaGraphDefinable.inter Φ₁ (L.swap_graph Φ₂)
  have h := L.inter hnz (L.image_graph (L.swap_graph Φ))
  convert h using 1
  ext q
  constructor
  · rintro ⟨hq, p, hp, hk⟩
    exact ⟨hq, p, ⟨_, rfl, hp⟩, _, ⟨_, rfl, hk⟩, Prod.ext rfl rfl⟩
  · rintro ⟨hq, p, ⟨z, hz, hp⟩, y, ⟨b, hb, hk⟩, hy⟩
    subst hz hb
    refine ⟨hq, p, hp, hk.trans ?_⟩
    rw [hy]
    rfl

theorem headCarrier_blockInv (F : S.GRep (n+1) l k) : BlockInv (l := l) (n := n) (headCarrier F) := by
  intro c c' hcc x s
  have key : ∀ c c' : Fin l → VFType (M := M), (∀ i, gv (c i) = gv (c' i)) →
      ((gcat c x, s) : Point (M := M) (l + n + 1) _) ∈ headCarrier F →
        ((gcat c' x, s) : Point (M := M) (l + n + 1) _) ∈ headCarrier F := by
    rintro c c' hcc ⟨hnz, p, hp, hk⟩
    refine ⟨fun i => ?_, p, fibRel_congr F (fun i => ?_) p hp, ?_⟩
    · exact fun h0 => gv_eq_imp_ne_zero (hcc i) (fun h1 => hnz i ((gcat_left c x i).trans h1))
        ((gcat_left c' x i).symm.trans h0)
    · change gv ((gcat c x) (Fin.castAdd (n+1) i)) = gv ((gcat c' x) (Fin.castAdd (n+1) i))
      rw [gcat_left, gcat_left]; exact hcc i
    · rw [hk]
      exact Prod.ext (funext fun j => (gcat_right c x j).trans (gcat_right c' x j).symm) rfl
  exact ⟨key c c' hcc, key c' c (fun i => (hcc i).symm)⟩

theorem headCarrier_supp (F : S.GRep (n+1) l k) (y : Fin (l + n + 1) → VFType (M := M))
    (r : Fin (1 + (uprep F.rep).arity) → CanonicalRV.RVSort M)
    (h : ((y, r) : Point (M := M) (l + n + 1) _) ∈ headCarrier F) (i : Fin l) : y (Fin.castAdd (n+1) i) ≠ 0 :=
  h.1 i

/-- **The fibre over `γ` of the glued carrier is the contracted set of the fibre's preparation.** -/
theorem blockFibre_headCarrier (F : S.GRep (n+1) l k) (γ : Fin l → Values.Gamma (M := M)) :
    blockFibre (headCarrier F) γ = carrier (fibPrep F γ).contractedSet := by
  ext q
  rw [HeadPreparation.contractedSet, SpecialTransformations.Section5.headImage_carrier]
  constructor
  · rintro ⟨c, hc, hnz, p, hp, hk⟩
    have hp' : fibRel F.rep p (gcode γ) := fibRel_congr F (fun i => by
      rw [gcode_vrv]
      change gv ((gcat c q.1) (Fin.castAdd (n+1) i)) = _
      rw [gcat_left]; exact hc i) p hp
    refine ⟨((uprep F.rep).map ⟨p, Set.mem_univ _⟩).val,
      (mem_restrictPrep_target _ _ _ _ _ _).mpr ⟨p, (fibRel_iff F (gcode_vrv γ) p).mp hp', rfl⟩, ?_⟩
    rw [hk]
    exact Prod.ext (funext fun j => gcat_right c q.1 j) rfl
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨p, hpA, rfl⟩ := (mem_restrictPrep_target _ _ _ _ _ _).mp hb
    obtain ⟨c, hc⟩ := exists_hasVal γ
    refine ⟨c, hc, fun i => ?_, p, fibRel_congr F (fun i => ?_) p ((fibRel_iff F (gcode_vrv γ) p).mpr hpA), ?_⟩
    · exact fun h0 => FourierSection2.ne_zero_of_hasVal hc i ((gcat_left c _ i).symm.trans h0)
    · rw [gcode_vrv]
      change (γ i).val = gv ((gcat c _) (Fin.castAdd (n+1) i))
      rw [gcat_left]; exact (hc i).symm
    · exact Prod.ext (funext fun j => (gcat_right c _ j).symm) rfl

/-- The selected coordinates of the head integral (those of the head-integral family of each fibre). -/
def ρK (F : S.GRep (n+1) l k) : Fin (k+1+1) → Fin (1 + (uprep F.rep).arity) :=
  headAppendVolumeIndex (uprep F.rep) (Fin.castAdd 1 ∘ Fin.castAdd 1 ∘ F.rep.family.selected)

/-- The density coordinate of the head integral. -/
def δK (F : S.GRep (n+1) l k) : Fin (1 + (uprep F.rep).arity) :=
  Fin.natAdd 1 (suffixIndex (specialRelative_rvArity_le (uprep F.rep).special) (Fin.last (F.rep.arity + 1)))

/-- `v(c)` for a block without zero coordinates. -/
def blockGamma (c : Fin l → VFType (M := M)) (hc : ∀ i, c i ≠ 0) : Fin l → Values.Gamma (M := M) :=
  fun i => gvGamma (c i) (fun h => hc i ((CanonicalRV.encodedRv_zero_iff (c i)).mp h))

theorem hasVal_blockGamma (c : Fin l → VFType (M := M)) (hc : ∀ i, c i ≠ 0) : GHasVal c (blockGamma c hc) :=
  fun _ => rfl

theorem mem_headCarrier_iff (F : S.GRep (n+1) l k) {c : Fin l → VFType (M := M)} {γ : Fin l → Values.Gamma (M := M)}
    (hc : GHasVal c γ) (x : Fin (n+1) → VFType (M := M)) (r : Fin (1 + (uprep F.rep).arity) → CanonicalRV.RVSort M) :
    ((gcat c x, r) : Point (M := M) (l + n + 1) _) ∈ headCarrier F ↔
      ((x, r) : Point (M := M) (n+1) _) ∈ carrier (fibPrep F γ).contractedSet := by
  rw [← blockFibre_headCarrier F γ]
  exact (mem_blockFibre_iff (headCarrier_blockInv F) hc x r).symm

theorem headCarrier_finite (F : S.GRep (n+1) l k) (y : Fin (l + n + 1) → VFType (M := M))
    (t : Fin (k+1+1) → CanonicalRV.RVSort M) :
    {r : Fin (1 + (uprep F.rep).arity) → CanonicalRV.RVSort M |
      ((y, r) : Point (M := M) (l + n + 1) _) ∈ headCarrier F ∧ r ∘ ρK F = t}.Finite := by
  by_cases h : ∀ i : Fin l, y (Fin.castAdd (n+1) i) ≠ 0
  · let c : Fin l → VFType (M := M) := fun i => y (Fin.castAdd (n+1) i)
    let x : Fin (n+1) → VFType (M := M) := fun j => y (Fin.natAdd l j)
    have hy : gcat c x = y := Fin.append_castAdd_natAdd
    have hfin := (headFib F (blockGamma c h)).family.finite_selected x t
    refine hfin.subset fun r hr => ⟨?_, hr.2⟩
    have hr1 := hr.1
    rw [← hy] at hr1
    exact (mem_headCarrier_iff F (hasVal_blockGamma c h) x r).mp hr1
  · exact Set.finite_empty.subset fun r hr => absurd hr.1.1 h

theorem headCarrier_density (F : S.GRep (n+1) l k) :
    ∀ q ∈ headCarrier F, (q.2 (δK F)).val ≠ iRVZero := by
  rintro ⟨y, r⟩ hq
  let c : Fin l → VFType (M := M) := fun i => y (Fin.castAdd (n+1) i)
  let x : Fin (n+1) → VFType (M := M) := fun j => y (Fin.natAdd l j)
  have hy : gcat c x = y := Fin.append_castAdd_natAdd
  have hc := hasVal_blockGamma c hq.1
  have hq' := hq
  rw [← hy] at hq'
  have hmem := (mem_headCarrier_iff F hc x r).mp hq'
  exact head_retained_density_nonzero (fibPrep F (blockGamma c hq.1)) (Fin.last _)
    (fun p hp => (F.fibreRep (blockGamma c hq.1)).family.densityGraph_label_nonzero p hp) (x, r) hmem

/-- **The head integral on `VFⁿ⁺¹ × Γˡ`** of a homogeneous representative on `VFⁿ⁺² × Γˡ`. -/
def gHead (F : S.GRep (n+1) l k) : S.GRep n l (k+1) :=
  GRep.ofNative (headCarrier F) (gamma_headCarrier F) (ρK F) (headCarrier_finite F) (δK F) (headCarrier_density F)
    (headCarrier_blockInv F) (headCarrier_supp F)

theorem fibreNative_headCarrier (F : S.GRep (n+1) l k) (γ : Fin l → Values.Gamma (M := M)) :
    fibreNative (headCarrier F) (gamma_headCarrier F) (ρK F) (headCarrier_finite F) (δK F) (headCarrier_density F)
      (headCarrier_blockInv F) γ = headFib F γ := by
  have e : (SpecialTransformations.Section5.PresentedSet.mk (blockFibre (headCarrier F) γ)
      (SpecialTransformations.Section5.SetDefinable.mono _ (gamma_native_set_common_names (S.blockFibre_gamma (gamma_headCarrier F) γ))
        (gamma_named_code_context_names (S.extendGamma γ).C (S.extendGamma γ).Ξ (S.extendGamma γ).hΞ)) :
      SpecialTransformations.Section5.DefSet (M := M) (S.extendGamma γ).codes (n+1) (1 + (uprep F.rep).arity)) =
      (fibPrep F γ).contractedSet :=
    SpecialTransformations.Section5.PresentedSet.eq_of_carrier_eq (blockFibre_headCarrier F γ)
  exact (GammaFun.presentation_of_native_congr _ _ _ _ e (S.blockFibre_gamma (gamma_headCarrier F) γ)
    (gamma_headImage _ (fibPrep_target F γ)) _ _ _ _ _ _).trans rfl

/-- **Fubini with `Γ`-parameters, pointwise**: the value at `(x, γ)` of the head integral is the
integral over `S⟨γ⟩⟨x⟩` of the fibre at `x` of the fibre over `γ`. -/
theorem krcValue_fibreRep_gHead (F : S.GRep (n+1) l k) (γ : Fin l → Values.Gamma (M := M))
    (x : Fin (n+1) → VFType (M := M)) :
    (S.extendGamma γ).krcValue ((gHead F).fibreRep γ) x =
      ((S.extendGamma γ).extendVF x).integralKRC ((S.extendGamma γ).fibreRep (F.fibreRep γ) x) :=
  (GRep.krcValue_fibreRep_ofNative _ _ _ _ _ _ _ _ γ x).trans
    ((congrArg (fun R => (S.extendGamma γ).krcValue R x) (fibreNative_headCarrier F γ)).trans (krcValue_headFib F γ x))

end Uniform

/-! ### Head integrals of functions on `VFⁿ⁺² × Γˡ` -/

section GFunHead

variable {S : Setting M} {n l : ℕ}

/-- The head integral of a representative on `VFⁿ⁺² × Γˡ`, term by term. -/
def gHeadRep (P : S.GFRep (n+1) l) : S.GFRep n l :=
  ⟨P.pos.map (fun F => ⟨F.1 + 1, gHead F.2⟩), P.neg.map (fun F => ⟨F.1 + 1, gHead F.2⟩)⟩

theorem value_gHeadRep (P : S.GFRep (n+1) l) (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    (gHeadRep P).value x γ = (FRep.headIntegral (P.fibre γ)).value x := by
  simp only [GFRep.value, listGValue, FRep.value, FRep.headIntegral, GFRep.fibre, listValue, gHeadRep, List.map_map,
    Function.comp_def, krcValue_fibreRep_gHead, krcValue_headIntegral]

/-- **The head integral `F ↦ ((x, γ) ↦ ∫ F(-, x, γ))` on `fn(VFⁿ⁺² × Γˡ, KRC)`.** -/
def gHeadI (F : S.GFun (n+1) l) : S.GFun n l :=
  Quotient.map gHeadRep (fun P Q (h : ∀ y δ, P.value y δ = Q.value y δ) x γ => by
    show (gHeadRep P).value x γ = (gHeadRep Q).value x γ
    rw [value_gHeadRep, value_gHeadRep]
    have e : (⟦P.fibre γ⟧ : (S.extendGamma γ).Fn (n+1)) = ⟦Q.fibre γ⟧ :=
      Quotient.sound (fun y => by
        show (P.fibre γ).value y = (Q.fibre γ).value y
        rw [GFRep.value_fibre, GFRep.value_fibre]; exact h y γ)
    exact congrArg (fun f : (S.extendGamma γ).Fn (n+1) => (Fn.headIntegral f).value x) e) F

/-- **Fubini with `Γ`-parameters**: the fibre over `γ` of the head integral is the head integral of the
fibre over `γ`. -/
theorem fibre_gHeadI (F : S.GFun (n+1) l) (γ : Fin l → Values.Gamma (M := M)) :
    (gHeadI F).fibre γ = Fn.headIntegral (F.fibre γ) := by
  induction F using Quotient.inductionOn with
  | h P =>
    apply Fn.ext
    intro x
    exact (GFun.value_fibre _ γ x).trans (value_gHeadRep P x γ)

/-- **Fubini with `Γ`-parameters, pointwise**: `(∫ F)(x, γ) = ∫ F(-, x, γ)` over `S⟨γ⟩⟨x⟩`. -/
theorem value_gHeadI (F : S.GFun (n+1) l) (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    (gHeadI F).value x γ = ((F.fibre γ).fibre x).integral := by
  rw [← GFun.value_fibre, fibre_gHeadI, Fn.value_headIntegral]

theorem gHeadI_add (F G : S.GFun (n+1) l) : gHeadI (F + G) = gHeadI F + gHeadI G := by
  apply GFun.ext
  intro x γ
  rw [GFun.value_add, ← GFun.value_fibre, ← GFun.value_fibre, ← GFun.value_fibre, fibre_gHeadI, fibre_gHeadI,
    fibre_gHeadI, GFun.fibre_add, ← Fn.value_add]
  congr 1
  exact Fn.headIntegral_add _ _

end GFunHead

end FourierSection5
