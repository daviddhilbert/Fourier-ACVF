import FourierSection2.BoundedTaggedUnion
import FourierSection2.BoundedRealize
import «section 7».Lemma714Cover

/-!
# A finite cover by cancelling families

Let `X`, `Y` be families of `RV`-objects over `VF`, of degree `1 + j`, definable over `T`. Suppose
that for every point `a` there is a `T`-definable family `U` whose fibre at `a` cancels: the classes
`[X_a] + [U_a]` and `[Y_a] + [U_a]` are `μIsp^db`-related over `T⟨a⟩`. Then finitely many families
`U_i` and `T`-definable sets `E_i` covering `VF` do the same at every point of `E_i`
(`exists_cancel_cover`).

Proof. For a family `U` and a witness schema `W` for the chart schemata of `X ⊔ U` and `Y ⊔ U`, the
set of points where `W` is valid is `T`-definable, and at its points the relation holds
(`Realize.ispRel_extObj`). At every point some pair `(U, W)` is valid (`promoteWitness`). By
compactness (`gamma_finite_witnesses`) finitely many pairs suffice.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.Lemma714Schema DiamondIntegral.Section7.RealBase
open IntegrationInACVF.Section6

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable {T : LRV.Substructure M} (hsmall : Cardinal.mk (T : Set M) < κ) {k : ℕ}

namespace Fam

include hc hκ hs hsmall in
theorem exists_bound (Z : Fam (M := M) T k) :
    ∃ N : ℕ, ∀ (a : Fin 1 → VF M) (y : Fin k → M), (∀ j, sortEval SortTag.rv (y j)) →
      {u : Fin Z.r → M | Fin.append (Fin.append (vfValues a) u) y ∈ famCoord Z.A Z.π}.ncard ≤ N :=
  exists_fam_bound hc Z.A Z.ω Z.π hκ.le hs hsmall Z.fin

/-- A bound for the fibres of the head-start labels. -/
def bound (Z : Fam (M := M) T k) : ℕ := Classical.choose (Z.exists_bound hc hκ hs hsmall)

/-- The chart schema of the family. -/
def schema (Z : Fam (M := M) T k) : ChartSchema (BT T) (vfs 1) k :=
  famSchema hc Z.A Z.ω Z.π (Z.bound hc hκ hs hsmall)

theorem schema_valid (Z : Fam (M := M) T k) (a : Fin 1 → VF M) :
    (Z.schema hc hκ hs hsmall).Valid (vfValues a) :=
  famSchema_valid hc Z.A Z.ω Z.π _ a (Z.fin a) Z.nz
    (fun y hy => Classical.choose_spec (Z.exists_bound hc hκ hs hsmall) a y hy) (Z.fibre_bounded a)

/-- The fibre class is the class of the row of the chart schema. -/
theorem fibreCls_eq (Z : Fam (M := M) T k) (a : Fin 1 → VF M) :
    Z.fibreCls hc a = BoundedClasses.cls (Lemma714Schema.extObj (C := BT (adjoin T a)) (baseAt_adjoin_real a)
      (baseAt_adjoin_gamma a) (Z.schema hc hκ hs hsmall) (Z.schema_valid hc hκ hs hsmall a)) :=
  cls_fibre_eq hc Z.A Z.ω Z.π _ a (Z.fin a) Z.nz _ (Z.fibre_bounded a)

end Fam

include hc h00 hκ hs hsmall in
/-- **A finite cover by cancelling families.** -/
theorem exists_cancel_cover {j : ℕ} (X Y : Fam (M := M) T (1 + j))
    (h : ∀ a : Fin 1 → VF M, ∃ U : Fam (M := M) T (1 + j),
      IspRel (X.fibreCls hc a + U.fibreCls hc a) (Y.fibreCls hc a + U.fibreCls hc a)) :
    ∃ (n : ℕ) (U : Fin n → Fam (M := M) T (1 + j)) (E : Fin n → Set (Fin 1 → VF M)),
      (∀ i, (T : Set M).Definable LRV (vfValues '' E i)) ∧ (∀ a, ∃ i, a ∈ E i) ∧
      ∀ i, ∀ a ∈ E i, IspRel (X.fibreCls hc a + (U i).fibreCls hc a) (Y.fibreCls hc a + (U i).fibreCls hc a) := by
  let SX : Fam (M := M) T (1 + j) → ChartSchema (BT T) (vfs 1) (1 + j) :=
    fun U => (X.tunion U h00).schema hc hκ hs hsmall
  let SY : Fam (M := M) T (1 + j) → ChartSchema (BT T) (vfs 1) (1 + j) :=
    fun U => (Y.tunion U h00).schema hc hκ hs hsmall
  let I := Σ U : Fam (M := M) T (1 + j), WitnessSchema (SX U) (SY U)
  have hgamma : Cardinal.mk ((BT T).gamma) < κ := by
    change Cardinal.mk (∅ : Set (Values.Gamma (M := M))) < κ
    rw [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos hκ.le
  have hrel : ∀ (U : Fam (M := M) T (1 + j)) (a : Fin 1 → VF M),
      IspRel (X.fibreCls hc a + U.fibreCls hc a) (Y.fibreCls hc a + U.fibreCls hc a) ↔
        IspRel (BoundedClasses.cls (Lemma714Schema.extObj (C := BT (adjoin T a)) (baseAt_adjoin_real a) (baseAt_adjoin_gamma a)
            (SX U) ((X.tunion U h00).schema_valid hc hκ hs hsmall a)))
          (BoundedClasses.cls (Lemma714Schema.extObj (C := BT (adjoin T a)) (baseAt_adjoin_real a) (baseAt_adjoin_gamma a)
            (SY U) ((Y.tunion U h00).schema_valid hc hκ hs hsmall a))) := by
    intro U a
    rw [← Fam.fibreCls_tunion X U h00 hc a, ← Fam.fibreCls_tunion Y U h00 hc a,
      Fam.fibreCls_eq hc hκ hs hsmall (X.tunion U h00) a, Fam.fibreCls_eq hc hκ hs hsmall (Y.tunion U h00) a]
  obtain ⟨J, hJ⟩ := gamma_finite_witnesses hκ.le hs hsmall hgamma (vfs 1) (sortedUniverse (vfs 1))
    (real_definableOverBase (BT T) (vfs 1) _ (sortedUniverse_definable (T : Set M) (vfs 1)))
    (fun i : I => {z | i.2.Valid z}) (fun i => i.2.valid_definable) (by
      intro z hz
      let a : Fin 1 → VF M := fun i => ⟨z i, hz i⟩
      have hza : vfValues a = z := rfl
      obtain ⟨U, hU⟩ := h a
      obtain ⟨W, hW⟩ := promoteWitness (baseAt_adjoin_real a) (baseAt_adjoin_gamma a)
        (show ∀ i, sortEval (vfs 1 i) (vfValues a i) from fun i => (a i).property)
        (promotable_adjoin hc T a) hκ.le hs (small_baseAt_real hκ hsmall a) (small_baseAt_gamma hκ _ _)
        ((X.tunion U h00).schema_valid hc hκ hs hsmall a) ((Y.tunion U h00).schema_valid hc hκ hs hsmall a)
        ((hrel U a).mp hU)
      exact ⟨⟨U, W⟩, hW⟩)
  let e := J.equivFin
  refine ⟨J.card, fun i => (e.symm i).val.1, fun i => {a | (e.symm i).val.2.Valid (vfValues a)}, ?_, ?_, ?_⟩
  · intro i
    have hd := ((real_base_iff hc).mp (e.symm i).val.2.valid_definable).1
    convert hd using 1
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hz
      have hsort := (show (e.symm i).val.2.Valid z from hz).source.sorted
      exact ⟨fun l => ⟨z l, hsort l⟩, hz, rfl⟩
  · intro a
    obtain ⟨i, hi, hv⟩ := hJ (vfValues a) (fun l => (a l).property)
    exact ⟨e ⟨i, hi⟩, by
      show (e.symm (e ⟨i, hi⟩)).val.2.Valid (vfValues a)
      rw [Equiv.symm_apply_apply]
      exact hv⟩
  · intro i a ha
    exact (hrel _ a).mpr (FourierSection2.Realize.ispRel_extObj (baseAt_adjoin_real a) (baseAt_adjoin_gamma a)
      (e.symm i).val.2 ha _ _)

end FourierSection2.Bounded
