import FourierSection2.BoundedCancelRel

/-!
# Finitely many levels suffice (Lemma A, the uniform `N`)

* `SliceCancel X₁ X₂ a`: the hypothesis of `cancel_rel` at the point `a`: the contraction classes
  over `T⟨a⟩` of the slices of `X₁` and `X₂` at `a` are `μIsp^db`-related after adding one class.
* `relContr_pair`: there are head-start families `Y₁`, `Y₂` in one variable such that
  `SliceCancel X₁ X₂ a` holds iff the fibre classes of `Y₁`, `Y₂` at `a` are related after adding
  one class.
* `exists_cancel_cover_indexed`, `exists_finite_levels`: if at every point `SliceCancel` holds for
  some member of a family of pairs, then finitely many members suffice (compactness; the sets
  where a given cancelling family and witness schema are valid are definable).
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
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.Lemma714Reduce
open DiamondIntegral.Section7.FibreObjects DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.Lemma714Schema DiamondIntegral.Section7.RealBase
open IntegrationInACVF.Section6

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable {T : LRV.Substructure M} (sp : Supp (G := G) T κ)

/-- The hypothesis of `cancel_rel` at a point. -/
def SliceCancel {p k : ℕ} (X₁ X₂ : HS (G := G) T (p + 1) k) (a : Fin 1 → VF M) : Prop :=
  ∃ (w : Cls (BT (adjoin T a)) (p + 1 + k))
    (F₁ : NormalizedMeasuredContraction (G := G)
      (sliceFirst X₁.A (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0))
      (sliceFirstForm X₁.A X₁.ω (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0)) 1)
    (F₂ : NormalizedMeasuredContraction (G := G)
      (sliceFirst X₂.A (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0))
      (sliceFirstForm X₂.A X₂.ω (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0)) 1),
    IspRel (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a).hsmall (sp.adjoin hc hκ a).hΓ F₁ X₁.π
          (fun y t => X₁.fin (consPt (a 0) y) t) + w)
      (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a).hsmall (sp.adjoin hc hκ a).hΓ F₂ X₂.π
          (fun y t => X₂.fin (consPt (a 0) y) t) + w)

theorem castCls_symm_cancel {B : GammaParameters.Base (M := M)} {m m' : ℕ} (h : m = m') (x : Cls B m) :
    castCls h.symm (castCls h x) = x := by
  subst h
  rfl

include hv in
/-- **The slice hypothesis is a fibre hypothesis** for the contracted families. -/
theorem relContr_pair
    (hdcl : ∀ x : VF M, x ∈ vfDefinableClosureField (T : Set M) → x.val ∈ (T : Set M))
    {p k : ℕ} (X₁ X₂ : HS (G := G) T (p + 1) k) :
    ∃ Y₁ Y₂ : HS (G := G) T 0 (1 + (p + k)), ∀ a : Fin 1 → VF M,
      SliceCancel hc h00 hκ hs hv sp X₁ X₂ a ↔
        ∃ w' : Cls (BT (adjoin T a)) (1 + (p + k)), IspRel (Y₁.fibreCls hc a + w') (Y₂.fibreCls hc a + w') := by
  obtain ⟨k₁, hk₁, Y₁, -, -, -, hf₁⟩ := exists_relContr_all hc h00 hκ hs hv sp hdcl X₁
  obtain ⟨k₂, hk₂, Y₂, -, -, -, hf₂⟩ := exists_relContr_all hc h00 hκ hs hv sp hdcl X₂
  have e1 : k₁ = 1 + (p + k) := by omega
  subst e1
  have e2 : k₂ = 1 + (p + k) := by omega
  subst e2
  refine ⟨Y₁, Y₂, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨w, F₁, F₂, hw⟩
    refine ⟨castCls hk₁ w, ?_⟩
    have h1 := hf₁ a F₁
    have h2 := hf₂ a F₂
    have h3 := (ispRel_castCls hk₁ _ _).mpr hw
    rw [castCls_add, castCls_add] at h3
    exact Corollary715.ispRel_trans (ispRel_add_pos h1 (Corollary715.ispRel_refl _))
      (Corollary715.ispRel_trans h3 (ispRel_add_pos (Corollary715.ispRel_symm h2) (Corollary715.ispRel_refl _)))
  · rintro ⟨w', hw'⟩
    obtain ⟨F₁⟩ := exists_nmc hc h00 hκ hs hv (sp.adjoin hc hκ a) _
      (sliceFirst_proper X₁.proper (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0)) _
      (sliceFirst_levels X₁.ω X₁.levels (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0))
    obtain ⟨F₂⟩ := exists_nmc hc h00 hκ hs hv (sp.adjoin hc hκ a) _
      (sliceFirst_proper X₂.proper (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0)) _
      (sliceFirst_levels X₂.ω X₂.levels (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0))
    refine ⟨castCls hk₁.symm w', F₁, F₂, ?_⟩
    have h1 := hf₁ a F₁
    have h2 := hf₂ a F₂
    have h3 : IspRel (castCls hk₁ (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a).hsmall (sp.adjoin hc hκ a).hΓ F₁ X₁.π
          (fun y t => X₁.fin (consPt (a 0) y) t)) + w')
        (castCls hk₁ (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a).hsmall (sp.adjoin hc hκ a).hΓ F₂ X₂.π
          (fun y t => X₂.fin (consPt (a 0) y) t)) + w') :=
      Corollary715.ispRel_trans (ispRel_add_pos (Corollary715.ispRel_symm h1) (Corollary715.ispRel_refl _))
        (Corollary715.ispRel_trans hw' (ispRel_add_pos h2 (Corollary715.ispRel_refl _)))
    have h4 := (ispRel_castCls hk₁.symm _ _).mpr h3
    rw [castCls_add, castCls_add, castCls_symm_cancel, castCls_symm_cancel] at h4
    exact h4

include hc h00 hκ hs in
/-- **A finite cover by cancelling families, over an index.** -/
theorem exists_cancel_cover_indexed {ι : Type} (j : ι → ℕ) (X Y : ∀ i, Fam (M := M) T (1 + j i))
    (hsmall : Cardinal.mk (T : Set M) < κ)
    (h : ∀ a : Fin 1 → VF M, ∃ i, ∃ U : Fam (M := M) T (1 + j i),
      IspRel ((X i).fibreCls hc a + U.fibreCls hc a) ((Y i).fibreCls hc a + U.fibreCls hc a)) :
    ∃ J : Finset ι, ∀ a : Fin 1 → VF M, ∃ i ∈ J, ∃ U : Fam (M := M) T (1 + j i),
      IspRel ((X i).fibreCls hc a + U.fibreCls hc a) ((Y i).fibreCls hc a + U.fibreCls hc a) := by
  let SX : ∀ i, Fam (M := M) T (1 + j i) → ChartSchema (BT T) (vfs 1) (1 + j i) :=
    fun i U => ((X i).tunion U h00).schema hc hκ hs hsmall
  let SY : ∀ i, Fam (M := M) T (1 + j i) → ChartSchema (BT T) (vfs 1) (1 + j i) :=
    fun i U => ((Y i).tunion U h00).schema hc hκ hs hsmall
  let I := Σ i, Σ U : Fam (M := M) T (1 + j i), WitnessSchema (SX i U) (SY i U)
  have hgamma : Cardinal.mk ((BT T).gamma) < κ := by
    change Cardinal.mk (∅ : Set (Values.Gamma (M := M))) < κ
    rw [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos hκ.le
  have hrel : ∀ (i : ι) (U : Fam (M := M) T (1 + j i)) (a : Fin 1 → VF M),
      IspRel ((X i).fibreCls hc a + U.fibreCls hc a) ((Y i).fibreCls hc a + U.fibreCls hc a) ↔
        IspRel (BoundedClasses.cls (Lemma714Schema.extObj (C := BT (adjoin T a)) (baseAt_adjoin_real a)
            (baseAt_adjoin_gamma a) (SX i U) (((X i).tunion U h00).schema_valid hc hκ hs hsmall a)))
          (BoundedClasses.cls (Lemma714Schema.extObj (C := BT (adjoin T a)) (baseAt_adjoin_real a)
            (baseAt_adjoin_gamma a) (SY i U) (((Y i).tunion U h00).schema_valid hc hκ hs hsmall a))) := by
    intro i U a
    rw [← Fam.fibreCls_tunion (X i) U h00 hc a, ← Fam.fibreCls_tunion (Y i) U h00 hc a,
      Fam.fibreCls_eq hc hκ hs hsmall ((X i).tunion U h00) a, Fam.fibreCls_eq hc hκ hs hsmall ((Y i).tunion U h00) a]
  obtain ⟨J, hJ⟩ := gamma_finite_witnesses hκ.le hs hsmall hgamma (vfs 1) (sortedUniverse (vfs 1))
    (real_definableOverBase (BT T) (vfs 1) _ (sortedUniverse_definable (T : Set M) (vfs 1)))
    (fun x : I => {z | x.2.2.Valid z}) (fun x => x.2.2.valid_definable) (by
      intro z hz
      let a : Fin 1 → VF M := fun l => ⟨z l, hz l⟩
      obtain ⟨i, U, hU⟩ := h a
      obtain ⟨W, hW⟩ := promoteWitness (baseAt_adjoin_real a) (baseAt_adjoin_gamma a)
        (show ∀ l, sortEval (vfs 1 l) (vfValues a l) from fun l => (a l).property)
        (promotable_adjoin hc T a) hκ.le hs (small_baseAt_real hκ hsmall a) (small_baseAt_gamma hκ _ _)
        (((X i).tunion U h00).schema_valid hc hκ hs hsmall a) (((Y i).tunion U h00).schema_valid hc hκ hs hsmall a)
        ((hrel i U a).mp hU)
      exact ⟨⟨i, U, W⟩, hW⟩)
  refine ⟨J.image Sigma.fst, fun a => ?_⟩
  obtain ⟨x, hx, hvx⟩ := hJ (vfValues a) (fun l => (a l).property)
  refine ⟨x.1, Finset.mem_image_of_mem _ hx, x.2.1, ?_⟩
  exact (hrel x.1 x.2.1 a).mpr (FourierSection2.Realize.ispRel_extObj (baseAt_adjoin_real a) (baseAt_adjoin_gamma a)
    x.2.2 hvx _ _)

include hv in
/-- **Finitely many levels suffice.** -/
theorem exists_finite_levels
    (hdcl : ∀ x : VF M, x ∈ vfDefinableClosureField (T : Set M) → x.val ∈ (T : Set M))
    {ι : Type} (p k : ι → ℕ) (X₁ X₂ : ∀ i, HS (G := G) T (p i + 1) (k i))
    (h : ∀ a : Fin 1 → VF M, ∃ i, SliceCancel hc h00 hκ hs hv sp (X₁ i) (X₂ i) a) :
    ∃ J : Finset ι, ∀ a : Fin 1 → VF M, ∃ i ∈ J, SliceCancel hc h00 hκ hs hv sp (X₁ i) (X₂ i) a := by
  choose Y₁ Y₂ hY using fun i => relContr_pair hc h00 hκ hs hv sp hdcl (X₁ i) (X₂ i)
  obtain ⟨J, hJ⟩ := exists_cancel_cover_indexed hc h00 hκ hs (fun i => p i + k i)
    (fun i => (Y₁ i).toFam) (fun i => (Y₂ i).toFam) sp.hsmall (fun a => by
      obtain ⟨i, hi⟩ := h a
      obtain ⟨w', hw'⟩ := (hY i a).mp hi
      obtain ⟨U, rfl⟩ := exists_fam_of_class hc h00 hκ hs sp.hsmall sp.hΓ a w'
      exact ⟨i, U, hw'⟩)
  refine ⟨J, fun a => ?_⟩
  obtain ⟨i, hi, U, hU⟩ := hJ a
  exact ⟨i, hi, (hY i a).mpr ⟨U.fibreCls hc a, hU⟩⟩

include hv in
/-- **Cancellation relative to the first coordinate, with levels.** Let `(X₁ N, X₂ N)` be a
sequence of pairs of head-start families over `T`. If the slice hypothesis is monotone in `N` and
holds at every point for some `N`, then for one `N` the head-start classes of `X₁ N` and `X₂ N`
are `μIsp^db`-related over `T` after adding one class. -/
theorem cancel_rel_levels
    (hdcl : ∀ x : VF M, x ∈ vfDefinableClosureField (T : Set M) → x.val ∈ (T : Set M))
    (hpt : ∀ γ : Gamma M, GammaNamed (T : Set M) γ →
      ∃ (e : VF M) (_ : e ≠ 0), e.val ∈ (T : Set M) ∧ γ.val < vfValue e)
    (p k : ℕ → ℕ) (X₁ X₂ : ∀ N, HS (G := G) T (p N + 1) (k N))
    (hmono : ∀ (a : Fin 1 → VF M) (N N' : ℕ), N ≤ N' → SliceCancel hc h00 hκ hs hv sp (X₁ N) (X₂ N) a →
      SliceCancel hc h00 hκ hs hv sp (X₁ N') (X₂ N') a)
    (h : ∀ a : Fin 1 → VF M, ∃ N, SliceCancel hc h00 hκ hs hv sp (X₁ N) (X₂ N) a) :
    ∃ (N : ℕ) (W : Cls (BT T) (p N + 1 + 1 + k N)),
      IspRel ((X₁ N).cls hc h00 hκ hs sp + W) ((X₂ N).cls hc h00 hκ hs sp + W) := by
  obtain ⟨J, hJ⟩ := exists_finite_levels hc h00 hκ hs hv sp hdcl p k X₁ X₂ h
  refine ⟨J.sup id, cancel_rel hc h00 hκ hs hv sp hdcl hpt (X₁ (J.sup id)) (X₂ (J.sup id)) (fun a => ?_)⟩
  obtain ⟨N, hN, hNa⟩ := hJ a
  exact hmono a N (J.sup id) (Finset.le_sup (f := id) hN) hNa

end FourierSection2.Bounded
