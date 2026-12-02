import «section 7».Lemma714Descent
import «section 7».Lemma714PromoteMoves
import «section 7».Lemma714FibreId

/-!
# A valid witness schema gives the relation at the point

Forey–Yin's Lemma 7.14, as formalized in `diamond_integral`, turns the relation `μIsp^db` between
two rows at a point `z` into a witness schema that is valid at `z` (`promoteWitness`), and turns a
witness schema that is valid at all keys of an `RV`-indexed family into the relation between the
indexed objects (`muIsp_ind`). This file gives the converse of the promotion at a single point,
for parameters of any sorts:

`muIsp_at`: if a witness schema for `X₀`, `Y₀` is valid at `z`, then the rows of `X₀` and `Y₀` at
`z` are `μIsp^db`-related over `B ∪ z`; `ispRel_extObj` is the same over a larger base.

The proofs follow the indexed versions (`Lemma714Indexed`, `Lemma714Descent`) and the canonical
maps of promoted data (`Lemma714PromoteMoves`), for the chart `W.toChart z` in place of the indexed
chart.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters

namespace FourierSection2.Realize
open DiamondIntegral.Section4 DiamondIntegral.Section7 DiamondIntegral.Section7.Lemma714Schema
open RVMeasuredCharts FiniteTupleBlocks AnnularBlowup BlowupChart RelativeAnnularGenerators BlowupRelation
open IntegrationInACVF.Section6 IntegrationInACVF.Section6.Iteration
open DiamondIntegral.Section7.BoundedClasses DiamondIntegral.Section7.BlowupCongruence
open RVChartDisjointUnion RVChartRestrictions

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {B : Base (M := M)} {p : ℕ} {sp : Fin p → SortTag} {z : Fin p → M}

/-! ### Restrictions and pieces -/

section Pieces
variable {d : ℕ} {X : ChartSchema B sp d} (hX : X.Valid z)

/-- The row at `z` of a piece. -/
def rowPiece (z : Fin p → M) {a : ℕ} (P : Set (Fin (p + a) → M)) : Set (Fin a → M) := {u | Fin.append z u ∈ P}

theorem rowPiece_definable {a : ℕ} {P : Set (Fin (p + a) → M)}
    (hP : DefinableOverBase B (Fin.append sp (rvs a)) P) :
    DefinableOverBase (baseAt B z) (rvs a) (rowPiece z P) :=
  gamma_tuple_parameter_specialize sp (rvs a) z hP

/-- The chart of a restriction is the corresponding piece of the chart, by the identity map. -/
def restrictIso {P : Set (Fin (p + X.arity) → M)}
    (hP : DefinableOverBase B (Fin.append sp (rvs X.arity)) P) :
    Iso ((X.restrict P hP).toChart z hX.restrict)
      (inside (ofChart (X.toChart z hX)) (rowPiece z P) (rowPiece_definable hP)).toChart :=
  isoOfMap _ _ (fun u => u)
    (RVCoordinateMaps.coordinate_graph_definable (baseAt B z) _ ((X.restrict P hP).row_definable z)
      (id : Fin X.arity → Fin X.arity))
    (by
      change Set.BijOn (fun u => u) ((X.restrict P hP).row z) (X.row z ∩ rowPiece z P)
      exact Set.bijOn_id _)
    (by
      intro u hu
      change (X.restrict P hP).weightAt z u = X.weightAt z u
      exact ChartSchema.restrict_weightAt hX hu)

/-- The chart of a complementary restriction is the complementary piece of the chart. -/
def restrictComplIso {P : Set (Fin (p + X.arity) → M)}
    (hP : DefinableOverBase B (Fin.append sp (rvs X.arity)) P) :
    Iso ((X.restrict (compl _ P) hP.compl).toChart z hX.restrict)
      (outside (ofChart (X.toChart z hX)) (rowPiece z P) (rowPiece_definable hP)).toChart :=
  isoOfMap _ _ (fun u => u)
    (RVCoordinateMaps.coordinate_graph_definable (baseAt B z) _ ((X.restrict (compl _ P) hP.compl).row_definable z)
      (id : Fin X.arity → Fin X.arity))
    (by
      change Set.BijOn (fun u => u) ((X.restrict (compl _ P) hP.compl).row z) (X.row z \ rowPiece z P)
      rw [restrict_compl_row_eq X hP (rowPiece z P) (fun u => Iff.rfl)]
      exact Set.bijOn_id _)
    (by
      intro u hu
      change (X.restrict (compl _ P) hP.compl).weightAt z u = X.weightAt z u
      exact ChartSchema.restrict_weightAt hX hu)

/-- A definable piece splits the class of a row into the classes of the restrictions. -/
theorem cls_toObj_split {P : Set (Fin (p + X.arity) → M)}
    (hP : DefinableOverBase B (Fin.append sp (rvs X.arity)) P) :
    cls (X.toObj z hX) = cls ((X.restrict P hP).toObj z hX.restrict) +
      cls ((X.restrict (compl _ P) hP.compl).toObj z hX.restrict) := by
  rw [cls_partition (X.toObj z hX) (rowPiece z P) (rowPiece_definable hP)]
  congr 1
  · exact (cls_eq_of_iso (restrictIso hX hP)).symm
  · exact (cls_eq_of_iso (restrictComplIso hX hP)).symm

/-- Iterated restrictions with the same row have the same class. -/
theorem cls_toObj_restrict2 {P P' P'' : Set (Fin (p + X.arity) → M)}
    (hP : DefinableOverBase B (Fin.append sp (rvs X.arity)) P)
    (hP' : DefinableOverBase B (Fin.append sp (rvs X.arity)) P')
    (hP'' : DefinableOverBase B (Fin.append sp (rvs X.arity)) P'')
    (h : ∀ u ∈ X.row z, (Fin.append z u ∈ P ∧ Fin.append z u ∈ P') ↔ Fin.append z u ∈ P'') :
    cls (((X.restrict P hP).restrict P' hP').toObj z hX.restrict.restrict) =
      cls ((X.restrict P'' hP'').toObj z hX.restrict) := by
  have hdom : ((X.restrict P hP).restrict P' hP').row z = (X.restrict P'' hP'').row z := by
    ext u
    constructor
    · rintro ⟨⟨hu, h1⟩, h2⟩
      exact ⟨hu, (h u hu).mp ⟨h1, h2⟩⟩
    · rintro ⟨hu, h3⟩
      obtain ⟨h1, h2⟩ := (h u hu).mpr h3
      exact ⟨⟨hu, h1⟩, h2⟩
  apply cls_eq_of_iso
  refine isoOfMap _ _ (fun u => u)
    (RVCoordinateMaps.coordinate_graph_definable (baseAt B z) _
      (((X.restrict P hP).restrict P' hP').row_definable z) (id : Fin X.arity → Fin X.arity))
    (by
      change Set.BijOn (fun u => u) (((X.restrict P hP).restrict P' hP').row z) ((X.restrict P'' hP'').row z)
      rw [hdom]
      exact Set.bijOn_id _) ?_
  intro u hu
  have hu1 : u ∈ ((X.restrict P hP).restrict P' hP').row z := hu
  have hu2 : u ∈ (X.restrict P hP).row z := hu1.1
  have hu3 : u ∈ (X.restrict P'' hP'').row z := hdom ▸ hu1
  change ((X.restrict P hP).restrict P' hP').weightAt z u = (X.restrict P'' hP'').weightAt z u
  rw [ChartSchema.restrict_weightAt (hX.restrict (P := P) (hP := hP)) hu1,
    ChartSchema.restrict_weightAt hX hu2, ChartSchema.restrict_weightAt hX hu3]

theorem cls_toObj_iso {Y : ChartSchema B sp d} (hY : Y.Valid z) (Φ : IsoSchema X Y) (hΦ : Φ.Valid z) :
    cls (X.toObj z hX) = cls (Y.toObj z hY) :=
  cls_eq_of_iso (IsoSchema.toIso hX hY hΦ)

end Pieces

/-! ### The endpoint and the shell of a valid datum schema -/

section Datum
variable {k : ℕ} {D : DatumSchema B sp k} (hD : D.Valid z)

/-- **The endpoint at `z`**: the Section 4 endpoint of the datum at `z` is the row of the endpoint
schema, by `(u, τ(u)) ↦ u`. -/
def endIso :
    Iso (endpointChart (D.toDatum hD).chart (D.toDatum hD).coordinate (D.toDatum hD).finite (D.toDatum hD).aperture)
      (D.endSchema.toChart z hD.endSchema) :=
  isoOfMap _ _ (fun w => w ∘ headIndex 1 D.chart.arity)
    (RVCoordinateMaps.coordinate_graph_definable (baseAt B z) _
      (endpointChart (D.toDatum hD).chart (D.toDatum hD).coordinate (D.toDatum hD).finite
        (D.toDatum hD).aperture).domain_definable
      (headIndex 1 D.chart.arity : Fin D.chart.arity → Fin (1 + D.chart.arity)))
    (by
      change Set.BijOn _ _ (D.chart.row z)
      refine ⟨fun w hw => hw.1, fun w hw w' hw' he => ?_, fun u hu => ?_⟩
      · rw [graph_canonical (D.toDatum hD).chart (D.toDatum hD).aperture hw,
          graph_canonical (D.toDatum hD).chart (D.toDatum hD).aperture hw']
        have he' : w ∘ headIndex 1 (D.toDatum hD).chart.arity = w' ∘ headIndex 1 (D.toDatum hD).chart.arity := he
        rw [he']
      · refine ⟨join 1 D.chart.arity u ![D.apAt z u], ⟨?_, ?_⟩, join_comp_head _ _⟩
        · show join 1 D.chart.arity u ![D.apAt z u] ∘ headIndex 1 D.chart.arity ∈ D.chart.row z
          rw [join_comp_head]; exact hu
        · show ![D.apAt z (join 1 D.chart.arity u ![D.apAt z u] ∘ headIndex 1 D.chart.arity)] =
            join 1 D.chart.arity u ![D.apAt z u] ∘ tailIndex 1 D.chart.arity
          rw [join_comp_head, join_comp_tail])
    (by
      intro w hw
      have hu : w ∘ headIndex 1 D.chart.arity ∈ D.chart.row z := hw.1
      show D.chart.volAt z (w ∘ headIndex 1 D.chart.arity) * ∏ l, codeValue (blownCoordinate (D.toDatum hD).chart
        D.coordinate (w ∘ headIndex 1 D.chart.arity) (w (aIdx (D.toDatum hD).chart)) l) =
          D.endSchema.weightAt z (w ∘ headIndex 1 D.chart.arity)
      unfold ChartSchema.weightAt
      rw [DatumSchema.endSchema_volAt, DatumSchema.endSchema_coordAt hD hu,
        graph_aperture (D.toDatum hD).chart (D.toDatum hD).aperture hw]
      rfl)

theorem shell_mapsTo_at {w : Fin (1 + (1 + D.chart.arity)) → M}
    (hw : w ∈ (shellChart (D.toDatum hD).chart (D.toDatum hD).coordinate (D.toDatum hD).finite
      (D.toDatum hD).aperture).domain) :
    Fin.append (w ∘ xIdx (D.toDatum hD).chart) (fun _ : Fin 1 => w (sIdx (D.toDatum hD).chart)) ∈
      D.shellSchema.row z := by
  obtain ⟨hu, hs0, h1, hle⟩ := shell_points (D.toDatum hD).chart (D.toDatum hD).aperture hw
  change Fin.append z _ ∈ D.shellDom
  rw [DatumSchema.mem_shellDom]
  exact ⟨hu, hs0, h1, D.apAt z (w ∘ xIdx (D.toDatum hD).chart), DatumSchema.apRow_apAt hD hu, hle⟩

/-- **The shell at `z`**: the Section 4 shell of the datum at `z` is the row of the shell schema,
by `w ↦ (u, s)`. -/
def shellIso :
    Iso (shellChart (D.toDatum hD).chart (D.toDatum hD).coordinate (D.toDatum hD).finite (D.toDatum hD).aperture)
      (D.shellSchema.toChart z hD.shellSchema) :=
  isoOfMap _ _ (fun w => w ∘ shellIdx (D.toDatum hD).chart)
    (RVCoordinateMaps.coordinate_graph_definable (baseAt B z) _
      (shellChart (D.toDatum hD).chart (D.toDatum hD).coordinate (D.toDatum hD).finite
        (D.toDatum hD).aperture).domain_definable (shellIdx (D.toDatum hD).chart))
    (by
      change Set.BijOn _ _ (D.shellSchema.row z)
      refine ⟨fun w hw => ?_, fun w hw w' hw' he => ?_, fun us hus => ?_⟩
      · show w ∘ shellIdx (D.toDatum hD).chart ∈ _
        rw [comp_shellIdx]
        exact shell_mapsTo_at hD hw
      · have he' : w ∘ shellIdx (D.toDatum hD).chart = w' ∘ shellIdx (D.toDatum hD).chart := he
        rw [comp_shellIdx, comp_shellIdx] at he'
        have hx : w ∘ xIdx (D.toDatum hD).chart = w' ∘ xIdx (D.toDatum hD).chart := by
          funext i
          have := congrFun he' (Fin.castAdd 1 i)
          simpa using this
        have hsv : w (sIdx (D.toDatum hD).chart) = w' (sIdx (D.toDatum hD).chart) := by
          have := congrFun he' (Fin.natAdd (D.toDatum hD).chart.arity 0)
          simpa using this
        rw [shell_canonical (D.toDatum hD).chart (D.toDatum hD).aperture hw,
          shell_canonical (D.toDatum hD).chart (D.toDatum hD).aperture hw', hx, hsv]
      · have hus' : Fin.append z us ∈ D.shellDom := hus
        rw [DatumSchema.append_decomp_one us] at hus'
        obtain ⟨hu, hs0, h1, t, ht, hle⟩ := (D.mem_shellDom z _ _).mp hus'
        have hu' : (fun i => us (Fin.castAdd 1 i)) ∈ D.chart.row z := hu
        obtain ⟨-, rfl⟩ := (DatumSchema.apRow_iff hD _ t).mp ht
        let x := join 1 D.chart.arity (fun i => us (Fin.castAdd 1 i))
          ![D.apAt z (fun i => us (Fin.castAdd 1 i))]
        have hx : x ∈ (graphChart (D.toDatum hD).chart (D.toDatum hD).aperture).domain := by
          refine ⟨?_, ?_⟩
          · show x ∘ headIndex 1 D.chart.arity ∈ D.chart.row z
            rw [join_comp_head]; exact hu'
          · show ![D.apAt z (x ∘ headIndex 1 D.chart.arity)] = x ∘ tailIndex 1 D.chart.arity
            rw [join_comp_head, join_comp_tail]
        refine ⟨join 1 (1 + D.chart.arity) x ![us (Fin.natAdd D.chart.arity 0)], ?_, ?_⟩
        · apply (VariableApertureRayCancellation.annularChart_join_iff
            (graphChart (D.toDatum hD).chart (D.toDatum hD).aperture) (aIdx (D.toDatum hD).chart)
            (graph_aperture_nonzero (D.toDatum hD).chart (D.toDatum hD).aperture) x _).mpr
          refine ⟨hx, fun l => by fin_cases l; exact hs0, ?_, ?_⟩
          · show 1 < codeValue (us (Fin.natAdd D.chart.arity 0))
            exact h1
          · rw [graph_aperture (D.toDatum hD).chart (D.toDatum hD).aperture hx]
            show codeValue (us (Fin.natAdd D.chart.arity 0)) ≤ codeValue (D.apAt z (x ∘ headIndex 1 D.chart.arity))
            rw [join_comp_head]
            exact hle
        · have e := comp_shellIdx (D.toDatum hD).chart
            (join 1 (1 + D.chart.arity) x ![us (Fin.natAdd D.chart.arity 0)])
          have h1' : join 1 (1 + D.chart.arity) x ![us (Fin.natAdd D.chart.arity 0)] ∘ xIdx (D.toDatum hD).chart =
              fun i => us (Fin.castAdd 1 i) := by
            show (join 1 (1 + D.chart.arity) x ![us (Fin.natAdd D.chart.arity 0)] ∘ headIndex 1 (1 + D.chart.arity)) ∘
              headIndex 1 D.chart.arity = _
            rw [join_comp_head]
            exact join_comp_head _ _
          have h2' : join 1 (1 + D.chart.arity) x ![us (Fin.natAdd D.chart.arity 0)] (sIdx (D.toDatum hD).chart) =
              us (Fin.natAdd D.chart.arity 0) :=
            congrFun (join_comp_tail x ![us (Fin.natAdd D.chart.arity 0)]) 0
          rw [h1', h2'] at e
          exact e.trans (DatumSchema.append_decomp_one (n := D.chart.arity) us).symm)
    (by
      intro w hw
      obtain ⟨hu, -, -, -⟩ := shell_points (D.toDatum hD).chart (D.toDatum hD).aperture hw
      have hus := shell_mapsTo_at hD hw
      show D.chart.volAt z (w ∘ xIdx (D.toDatum hD).chart) * ∏ l, codeValue (blownCoordinate (D.toDatum hD).chart
        D.coordinate (w ∘ xIdx (D.toDatum hD).chart) (w (sIdx (D.toDatum hD).chart)) l) = _
      show _ = D.shellSchema.weightAt z (w ∘ shellIdx (D.toDatum hD).chart)
      rw [comp_shellIdx]
      unfold ChartSchema.weightAt
      rw [DatumSchema.shellSchema_volAt hD hus, DatumSchema.shellSchema_coordAt hD hus]
      rfl)

theorem cls_toDatum_annular :
    cls (D.toDatum hD).annularObject =
      cls (D.shellSchema.toObj z hD.shellSchema) + cls (D.endSchema.toObj z hD.endSchema) := by
  refine (cls_coprod _ _).trans ?_
  congr 1
  · exact cls_eq_of_iso (shellIso hD)
  · exact cls_eq_of_iso (endIso hD)

end Datum

/-! ### Moves, chains and witnesses -/

section Moves
variable {k : ℕ}

/-- **A move schema valid at `z` is a single-datum blowup over `B ∪ z`.** -/
theorem step1_at {X : ChartSchema B sp (1 + k)} (hX : X.Valid z) (μ : MoveSchema X) (hμ : μ.Valid z) :
    Lemma714Witness.Step1 (cls (X.toObj z hX)) (cls (μ.result.toObj z hμ.result)) := by
  have hres := hμ.result
  refine ⟨μ.datum.toDatum hμ.datum, cls (μ.rest.toObj z hμ.rest), ?_, ?_⟩
  · rw [cls_toObj_split hX μ.piece_definable, cls_toObj_iso _ hμ.rest μ.isoRest hμ.isoRest,
      cls_toObj_iso _ hμ.datum.chart μ.isoSrc hμ.isoSrc]
    rfl
  · have e3 := cls_toObj_restrict2 hres μ.q₁_definable.compl μ.q₂_definable
      (μ.q₂_definable.sdiff μ.q₁_definable)
      (fun u hu => by
        constructor
        · rintro ⟨⟨-, h1⟩, h2⟩
          exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩
          exact ⟨⟨μ.result.domain_definable.proper _ hu, h1⟩, h2⟩)
    have e4 := cls_toObj_restrict2 hres μ.q₁_definable.compl μ.q₂_definable.compl
      (μ.q₁_definable.union μ.q₂_definable).compl
      (fun u _ => by
        simp only [Set.mem_sdiff, Set.mem_union, not_or]
        tauto)
    rw [cls_toObj_split hres μ.q₁_definable,
      cls_toObj_split (hres.restrict (hP := μ.q₁_definable.compl)) μ.q₂_definable, e3,
      cls_toObj_iso _ hμ.rest μ.isoRest' hμ.isoRest',
      cls_toObj_iso _ hμ.datum.shellSchema μ.isoShell hμ.isoShell,
      cls_toDatum_annular hμ.datum]
    congr 2
    exact e4.trans (cls_toObj_iso _ hμ.datum.endSchema μ.isoEnd hμ.isoEnd)

/-- **A chain schema valid at `z` is a chain of single-datum blowups.** -/
theorem steps1_at : {X : ChartSchema B sp (1 + k)} → {m : ℕ} → (c : ChainSchema X m) →
    (hX : X.Valid z) → (hc : c.Valid z) →
    Steps (Lemma714Witness.Step1 (B := baseAt B z) (k := k)) m (cls (X.toObj z hX))
      (cls (c.last.toObj z (ChainSchema.Valid.last hX c hc)))
  | _, _, .nil _, _, _ => .refl _
  | _, _, .cons μ tail, hX, hc => .cons (step1_at hX μ hc.1) (steps1_at tail hc.1.result hc.2)

/-- **A witness schema valid at `z` gives `μIsp^db` over `B ∪ z`.** -/
theorem muIsp_at {X₀ Y₀ : ChartSchema B sp (1 + k)} (W : WitnessSchema X₀ Y₀) (hW : W.Valid z) :
    MuIsp (cls (X₀.toObj z hW.source)) (cls (Y₀.toObj z hW.target)) := by
  rw [Lemma714Witness.muIsp_iff_common_step1]
  have h1 := steps1_at W.left hW.source hW.left
  have h2 := steps1_at W.right hW.target hW.right
  refine ⟨_, _, W.rightLength, h1, ?_⟩
  rw [cls_toObj_iso _ _ W.final hW.final]
  exact h2

end Moves

/-! ### The same over a larger base -/

section Ext
variable {C : Base (M := M)} (hr : (baseAt B z).real ⊆ C.real) (hg : (baseAt B z).gamma ⊆ C.gamma) {k : ℕ}

/-- **A witness schema valid at `z` gives `μIsp^db` between the rows at `z`, over any base that
contains `B ∪ z`.** -/
theorem ispRel_extObj {X₀ Y₀ : ChartSchema B sp (1 + k)} (W : WitnessSchema X₀ Y₀) (hW : W.Valid z)
    (hX : X₀.Valid z) (hY : Y₀.Valid z) :
    FiberwiseInput.IspRel (cls (extObj hr hg X₀ hX)) (cls (extObj hr hg Y₀ hY)) := by
  have h := muIsp_at W hW
  have h' : FiberwiseInput.IspRel (cls (X₀.toObj z hW.source)) (cls (Y₀.toObj z hW.target)) :=
    (FiberwiseInput.ispRel_iff rfl _ _).mpr h
  exact Lemma714Reduce.ispRel_ext (BaseExtension.Transfer.ofSubset hr hg) h'

end Ext

end FourierSection2.Realize
