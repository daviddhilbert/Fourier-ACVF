import Integration7.GammaFunGenericRows

/-!
# Row schemata and common schemata of representatives (for Lemma A)

Two lemmas extracted from the proof of upstream `presentation_ae_of_generic_rows`:

* `common_of_rowsEquivalent`: if the rows of two presentations are equivalent at `x`, some
  common volume schema of their row schemata is valid at `x`;
* `rowsEquivalent_of_common`: conversely, a common schema valid at `x` makes the rows
  equivalent at `x`.

The row schemata (`rowSchema`) and their uniform bounds depend only on the presentation.
Validity of a common schema is a definable condition on `x`, which is what compactness needs.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section9
open SpecialTransformations.Section4 (vfValues)
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier VF RV pointMapGraph headImage)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open IntegrationInACVF.Section7.GammaFun

namespace FourierSection2.RowSchemas

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {n k : ℕ}
variable (hc : CanonicalStructure.IsCanonical (M := M)) (C : BaseContext M)
variable (Ξ : Set (Values.Gamma (M := M))) (hΞ : Cardinal.mk Ξ < C.κ)

set_option quotPrecheck false
local notation "𝔅" => gammaNamedBase C Ξ
local notation "𝔇" => gammaNamedCodeContext C Ξ hΞ
local notation "𝔖" => ((gammaNamedCodeContext C Ξ hΞ).base : Set M)

/-- The unbounded row schema of a presentation (its density graph rows). -/
def rowSchema0 (F : Presentation C Ξ hΞ n k) :=
  gammaSelectedVolumeSchema (nativeMixedVolumeDomain hc F.family.densityGraph.domain)
    (F.gamma.native_domain hc) F.family.densityGraph.selected (Fin.last F.arity)

theorem rowSchema_bound_exists (F : Presentation C Ξ hΞ n k) :
    ∃ N : ℕ, ∀ x : Fin (n+1) → VF (M := M),
      ((rowSchema0 hc C Ξ hΞ F).withBound N).valid (fun j => (x j).val) :=
  selected_volume_schema_uniform_bound (𝔇).uncountable.le (𝔇).saturated
    (small_gamma_named_real C Ξ hΞ) hΞ
    (nativeMixedVolumeDomain hc F.family.densityGraph.domain) (F.gamma.native_domain hc)
    F.family.densityGraph.selected (Fin.last F.arity)
    (fun q hq => F.family.densityGraph_label_nonzero q hq) F.family.densityGraph.finite_selected

/-- The bounded row schema of a presentation, valid at every point. -/
def rowSchema (F : Presentation C Ξ hΞ n k) :=
  (rowSchema0 hc C Ξ hΞ F).withBound (Classical.choose (rowSchema_bound_exists hc C Ξ hΞ F))

theorem rowSchema_valid (F : Presentation C Ξ hΞ n k) (x : Fin (n+1) → VF (M := M)) :
    (rowSchema hc C Ξ hΞ F).valid (fun j => (x j).val) :=
  Classical.choose_spec (rowSchema_bound_exists hc C Ξ hΞ F) x

theorem rowSchema_rows (F : Presentation C Ξ hΞ n k) (x : Fin (n+1) → VF (M := M)) :
    RVVolumeSchemaRow (F.family.densityGraph.rowInContext x) (rowSchema hc C Ξ hΞ F) (vfValues x) :=
  (F.family.densityGraph_schema_rows_of hc (F.gamma.native_domain hc) x).congr
    (GammaRVVolumeSchema.sameRow_symm ((rowSchema0 hc C Ξ hΞ F).withBound_sameRow _ _
      (fun j => (x j).property)))

/-- **Equivalent rows have a valid common schema.** -/
theorem common_of_rowsEquivalent (F H : Presentation C Ξ hΞ n k) (x : Fin (n+1) → VF (M := M))
    (h : GammaRowsEquivalent hc 𝔇 𝔅 F.gamma H.gamma x) :
    ∃ W : GammaVolumeCommonSchema (rowSchema hc C Ξ hΞ F) (rowSchema hc C Ξ hΞ H), W.valid (vfValues x) := by
  apply gamma_volume_formula_witness_from_geometry hc (𝔇).uncountable.le (𝔇).saturated (𝔇).model00
    (small_gamma_named_real C Ξ hΞ) hΞ _ _ _ (rowSchema_valid hc C Ξ hΞ F x) (rowSchema_valid hc C Ξ hΞ H x)
  apply GammaRVVolumeSchema.commonByGammaGeometry_transport_rows
    (F := rowSchema0 hc C Ξ hΞ F) (G := rowSchema0 hc C Ξ hΞ H)
    (F' := rowSchema hc C Ξ hΞ F) (G' := rowSchema hc C Ξ hΞ H)
    (z := fun j => (x j).val) (t := fun j => (x j).val) rfl
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  exact gamma_rows_schema_common hc 𝔇 𝔅 F.gamma H.gamma x h

/-- **A valid common schema makes the rows equivalent.** -/
theorem rowsEquivalent_of_common (F H : Presentation C Ξ hΞ n k) (x : Fin (n+1) → VF (M := M))
    (W : GammaVolumeCommonSchema (rowSchema hc C Ξ hΞ F) (rowSchema hc C Ξ hΞ H))
    (hW : W.valid (vfValues x)) :
    GammaRowsEquivalent hc 𝔇 𝔅 F.gamma H.gamma x := by
  let Cx := vfParameterVolumeContext 𝔇 x
  obtain ⟨D,hDE,hCommon⟩ := GammaVolumeCommonSchema.realizeOnGamma hc Cx W (vfValues x) hW
    (rowSchema_rows hc C Ξ hΞ F x) (rowSchema_rows hc C Ξ hΞ H x)
    (F.gamma.densityGraph_row hc x) (H.gamma.densityGraph_row hc x)
    ((gamma_named_code_context_base C Ξ hΞ).trans (fun y hy => vfParameterVolumeContext_contains 𝔇 x (Or.inl hy)))
    (fun y hy => vfParameterVolumeContext_contains 𝔇 x (Or.inr hy))
  have h1 := GammaVolumeBlowupEquivalent.of_iso D (rowGammaBase 𝔅 x)
    (U := ⟨(F.family.rowInContext x).extend hDE,(F.gamma.row hc x).extend hDE⟩)
    (V := ⟨(F.family.densityGraph.rowInContext x).extend hDE,(F.gamma.densityGraph_row hc x).extend hDE⟩)
    ((F.family.densityGraphRowIso hc x).extend hDE) ((F.gamma.densityGraphRowIso hc x).extend hDE)
  have h2 := GammaVolumeBlowupEquivalent.of_iso D (rowGammaBase 𝔅 x)
    (U := ⟨(H.family.densityGraph.rowInContext x).extend hDE,(H.gamma.densityGraph_row hc x).extend hDE⟩)
    (V := ⟨(H.family.rowInContext x).extend hDE,(H.gamma.row hc x).extend hDE⟩)
    (((H.family.densityGraphRowIso hc x).symm hc Cx).extend hDE)
    (((H.gamma.densityGraphRowIso hc x).symm hc Cx _).extend hDE)
  exact (show CommonContextVolumeEquivalent (rowGammaBase 𝔅 x) Cx ⟨_,F.gamma.row hc x⟩ ⟨_,H.gamma.row hc x⟩
    from ⟨D,hDE,(h1.trans hc D _ hCommon).trans hc D _ h2⟩).descend hc Cx
      (row_context_names 𝔇 𝔅 (gamma_named_code_context_names C Ξ hΞ) x)

end FourierSection2.RowSchemas
