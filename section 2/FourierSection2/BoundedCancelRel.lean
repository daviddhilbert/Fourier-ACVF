import FourierSection2.BoundedOfSchema
import FourierSection2.BoundedRelContrAll
import «section 7».Lemma714AllDim

/-!
# Cancellation relative to the first coordinate (Lemma A, abstract core)

`cancel_rel`: let `X₁`, `X₂` be head-start families over `T` in `p + 2` variables of `VF`, with the
same head start. Suppose that for every point `a` of the first coordinate the contraction classes
over `T⟨a⟩` of the slices of `X₁` and `X₂` at `a` are `μIsp^db`-related after adding one class.
Then the head-start classes of `X₁` and `X₂` over `T` are `μIsp^db`-related after adding one class.

Hypotheses on `T`: support data, closed under definable `VF`-points, and points of value above any
named value.

Proof. Contract the last `p + 1` coordinates (`exists_relContr_all`); the fibres of the two
resulting families in one variable are related to the contraction classes of the slices. Apply
`cancel_fibrewise_cls`, and compare the classes (`HS.cls_ispRel_nmc`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.Lemma714Reduce
open DiamondIntegral.Section7.FibreObjects DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.FirstStage DiamondIntegral.Section7.Corollary715Fibres
open DiamondIntegral.Section7.FibreComparison DiamondIntegral.Section7.FibreRestriction
open DiamondIntegral.Section7.Lemma714Frozen DiamondIntegral.Section7.Lemma714Head
open DiamondIntegral.Section7.StageBaseChange DiamondIntegral.Section7.BlowupCongruence

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

theorem castCls_add {B : GammaParameters.Base (M := M)} {m m' : ℕ} (h : m = m') (x y : Cls B m) :
    castCls h (x + y) = castCls h x + castCls h y := by
  subst h
  rfl

variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable {T : LRV.Substructure M} (sp : Supp (G := G) T κ)

include hv in
/-- The head-start class of a head-start family in one variable is `μIsp^db`-related to the class
of any normalized measured contraction of its underlying set. -/
theorem HS.cls_ispRel_nmc {k : ℕ} (Y : HS (G := G) T 0 k)
    (F : NormalizedMeasuredContraction (G := G) Y.A Y.ω 1) :
    IspRel (Y.cls hc h00 hκ hs sp) (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ F Y.π Y.fin) := by
  have e := cls_prepContrOf F h00 hc hκ hs hv sp.hsmall sp.hΓ Y.proper Y.π Y.fin
  have hNZR : ∀ q ∈ (reindexedVFSet Y.A (1 : Equiv.Perm (Fin (0 + 1)))).carrier, ∀ i,
      (q.2 (Y.π i)).val ≠ iRVZero := fun q hq i => Y.nz _ ((mem_reindexedVFSet Y.A 1 q).mp hq) i
  have h := lemma714P_all 0 hc h00 hκ hs hv T sp.V sp.hV sp.hVT sp.hTV sp.hnt sp.hsmall sp.hΓ Y.A
    (reindexedVFSet Y.A 1) Y.ω (ωr Y.A Y.ω 1) Y.proper (reindexedVFSet_properInvariant Y.A 1 Y.proper)
    (fun x => exists_congr fun u => (mem_reindexed_one Y.A x u).symm) Y.π Y.π Y.fin (hFinR Y.π Y.fin) Y.nz hNZR
    (fun x _ => ⟨fibre_doublyBounded _ Y.proper _ _ _ _ _,
      fibre_doublyBounded _ (reindexedVFSet_properInvariant Y.A 1 Y.proper) _ _ _ _ _, by
        rw [cls_fibre_same hc Y.A (reindexedVFSet Y.A 1) Y.ω (ωr Y.A Y.ω 1) x Y.π (Y.fin x) Y.nz
          (hFinR Y.π Y.fin x) hNZR (fun u => (mem_reindexed_one Y.A x u).symm)
          (fun u h₁ h₂ => (ωr_one Y.A Y.ω x u h₂).symm)]
        exact Corollary715.ispRel_refl _⟩)
    Y.D (prepContrOf F h00 hc hκ hs hv sp.hsmall sp.hΓ Y.proper)
  show IspRel (Y.D.cls hc h00 hκ hs sp.hsmall Y.π Y.fin) (BoundedClasses.cls _)
  rw [← e]
  exact h

include hv in
/-- **Cancellation relative to the first coordinate.** -/
theorem cancel_rel
    (hdcl : ∀ x : VF M, x ∈ vfDefinableClosureField (T : Set M) → x.val ∈ (T : Set M))
    (hpt : ∀ γ : Gamma M, GammaNamed (T : Set M) γ →
      ∃ (e : VF M) (_ : e ≠ 0), e.val ∈ (T : Set M) ∧ γ.val < vfValue e)
    {p k : ℕ} (X₁ X₂ : HS (G := G) T (p + 1) k)
    (h : ∀ a : Fin 1 → VF M, ∃ (w : Cls (BT (adjoin T a)) (p + 1 + k))
      (F₁ : NormalizedMeasuredContraction (G := G)
        (sliceFirst X₁.A (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0))
        (sliceFirstForm X₁.A X₁.ω (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0)) 1)
      (F₂ : NormalizedMeasuredContraction (G := G)
        (sliceFirst X₂.A (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0))
        (sliceFirstForm X₂.A X₂.ω (a 0) (subset_adjoin a) (coordinate_mem_adjoin a 0)) 1),
      IspRel (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a).hsmall (sp.adjoin hc hκ a).hΓ F₁ X₁.π
            (fun y t => X₁.fin (consPt (a 0) y) t) + w)
        (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a).hsmall (sp.adjoin hc hκ a).hΓ F₂ X₂.π
            (fun y t => X₂.fin (consPt (a 0) y) t) + w)) :
    ∃ W : Cls (BT T) (p + 1 + 1 + k),
      IspRel (X₁.cls hc h00 hκ hs sp + W) (X₂.cls hc h00 hκ hs sp + W) := by
  obtain ⟨k₁, hk₁, Y₁, hc₁, -, -, hf₁⟩ := exists_relContr_all hc h00 hκ hs hv sp hdcl X₁
  obtain ⟨k₂, hk₂, Y₂, hc₂, -, -, hf₂⟩ := exists_relContr_all hc h00 hκ hs hv sp hdcl X₂
  have e1 : k₁ = 1 + (p + k) := by omega
  subst e1
  have e2 : k₂ = 1 + (p + k) := by omega
  subst e2
  have hfib : ∀ a : Fin 1 → VF M, ∃ w' : Cls (BT (adjoin T a)) (1 + (p + k)),
      IspRel (Y₁.fibreCls hc a + w') (Y₂.fibreCls hc a + w') := by
    intro a
    obtain ⟨w, F₁, F₂, hw⟩ := h a
    refine ⟨castCls hk₁ w, ?_⟩
    have h1 := hf₁ a F₁
    have h2 := hf₂ a F₂
    have h3 := (ispRel_castCls hk₁ _ _).mpr hw
    rw [castCls_add, castCls_add] at h3
    exact Corollary715.ispRel_trans (ispRel_add_pos h1 (Corollary715.ispRel_refl _))
      (Corollary715.ispRel_trans h3 (ispRel_add_pos (Corollary715.ispRel_symm h2) (Corollary715.ispRel_refl _)))
  obtain ⟨Wc, hWc⟩ := cancel_fibrewise_cls hc h00 hκ hs hv sp Y₁ Y₂ hfib hpt
  obtain ⟨FY₁⟩ := exists_nmc hc h00 hκ hs hv sp Y₁.A Y₁.proper Y₁.ω Y₁.levels
  obtain ⟨FY₂⟩ := exists_nmc hc h00 hκ hs hv sp Y₂.A Y₂.proper Y₂.ω Y₂.levels
  have g1 := HS.cls_ispRel_nmc hc h00 hκ hs hv sp Y₁ FY₁
  have g2 := HS.cls_ispRel_nmc hc h00 hκ hs hv sp Y₂ FY₂
  have hYY : IspRel (Y₁.cls hc h00 hκ hs sp + Wc) (Y₂.cls hc h00 hκ hs sp + Wc) :=
    Corollary715.ispRel_trans (ispRel_add_pos (j := 1 + (p + k)) g1 (Corollary715.ispRel_refl Wc))
      (Corollary715.ispRel_trans (hWc FY₁ FY₂)
        (ispRel_add_pos (j := 1 + (p + k)) (Corollary715.ispRel_symm g2) (Corollary715.ispRel_refl Wc)))
  refine ⟨castCls (by omega) Wc, ?_⟩
  rw [hc₁, hc₂, ← castCls_add, ← castCls_add]
  exact (ispRel_castCls _ _ _).mpr hYY

end FourierSection2.Bounded
