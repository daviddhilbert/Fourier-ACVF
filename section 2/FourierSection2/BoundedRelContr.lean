import FourierSection2.BoundedClassTools
import FourierSection2.BoundedSlices
import «section 7».Lemma714AllDim
import «section 7».Lemma714Final
import «section 7».Proposition724
import «section 6».UniformMixedRadius

/-!
# Contraction relative to the first coordinate, part 1: the chain of first-stage sets

A *head-start family* over a substructure `T` (`HS T p k`) is a proper invariant definable set
`A ⊆ VF^{p+1} × RVʳ` with a `Γ`-form with open level sets, `k` head-start labels and prepared
contraction data in the sense of the formalization of Forey and Yin's Lemma 7.14.

* `HS.next`: the pulled-back first-stage set, in one `VF`-coordinate less and with one more
  head-start label. `HS.cls_next`: the head-start class is unchanged.
* `HS.fibreCls`: the class of the `RV`-fibre at a point, over `T⟨c⟩`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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
open DiamondIntegral.Section7.FibreComparison

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- The support data of a base: the hypotheses on the base of Lemma 7.14 of Forey and Yin. -/
structure Supp (T : LRV.Substructure M) (κ : Cardinal) where
  V : Set M
  hV : ∀ x ∈ V, iVF x
  hVT : V ⊆ (T : Set M)
  hTV : (T : Set M) ⊆ algebraicClosureSet V
  hnt : ∃ x : vfAlgebraicClosureField V, x ≠ 0 ∧ Valued.v x.val ≠ 1
  hsmall : Cardinal.mk (T : Set M) < κ
  hΓ : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M)

variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable {T : LRV.Substructure M}

include hc hκ in
/-- Support data pass to `T⟨b⟩`. -/
def Supp.adjoin (sp : Supp (G := G) T κ) {m : ℕ} (b : Fin m → VF M) : Supp (G := G) (adjoin T b) κ where
  V := sp.V ∪ Set.range (vfValues b)
  hV := support_names sp.V sp.hV b
  hVT := support_subset sp.V sp.hVT b
  hTV := adjoin_subset_acl hc sp.V sp.hTV b
  hnt := acl_field_mono sp.V b sp.hnt
  hsmall := adjoin_small hκ sp.hsmall b
  hΓ := adjoin_gamma sp.hΓ b

/-- **A head-start family** over `T`, in `p + 1` coordinates of `VF`, with `k` head-start labels. -/
structure HS (T : LRV.Substructure M) (p k : ℕ) where
  r : ℕ
  A : DefSet (rawMixedSpace (M := M) (p + 1) r) (T : Set M)
  ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M))
  π : Fin k → Fin r
  proper : ProperInvariant (T : Set M) A.carrier
  fin : ∀ (a : Fin (p + 1) → VF M) (t : Fin k → RVInfinity M),
    {u : Fin r → RVInfinity M | (a, u) ∈ A.carrier ∧ u ∘ π = t}.Finite
  nz : ∀ q ∈ A.carrier, ∀ i, (q.2 (π i)).val ≠ iRVZero
  levels : ∀ (u : Fin r → RVInfinity M) (γ : Gamma M),
    IsOpen {a : Fin (p + 1) → VF M | (a, u) ∈ A.carrier ∧ gammaFormExtension ω (a, u) = γ}
  D : PrepContr (G := G) A ω

variable (sp : Supp (G := G) T κ)

include h00 hc hκ hs hv sp in
/-- The level sets of the form of a pulled-back first-stage set are open. -/
theorem pull_levels {m r : ℕ} {A : DefSet (rawMixedSpace (M := M) (m + 1 + 1) r) (T : Set M)}
    {ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M))} (D : PrepContr (G := G) A ω)
    (u : Fin D.st.arity → RVInfinity M) (γ : Gamma M) :
    IsOpen {a : Fin (m + 1) → VF M | (a, u) ∈ D.pullSet'.carrier ∧ gammaFormExtension D.ω₁ (a, u) = γ} := by
  obtain ⟨δ, -, -, hU⟩ := pull_uniform D h00 hc hκ hs hv sp.hsmall sp.hΓ
  have hinv : AlphaInvariant (fun _ => δ)
      {a : Fin (m + 1) → VF M | (a, u) ∈ D.pullSet'.carrier ∧ gammaFormExtension D.ω₁ (a, u) = γ} := by
    have key : ∀ a b : Fin (m + 1) → VF M, Congruent (fun _ => δ) a b →
        ((a, u) ∈ D.pullSet'.carrier ∧ gammaFormExtension D.ω₁ (a, u) = γ) →
        ((b, u) ∈ D.pullSet'.carrier ∧ gammaFormExtension D.ω₁ (b, u) = γ) := by
      rintro a b hab ⟨ha, hγ⟩
      obtain ⟨hb, hω⟩ := hU a b hab u ha
      refine ⟨hb, ?_⟩
      rw [← hγ, gammaFormExtension, gammaFormExtension, dif_pos hb, dif_pos ha]
      exact congrArg Subtype.val hω
    exact fun a b hab => ⟨key a b hab, key b a hab.symm⟩
  exact hinv.isOpen hv

namespace HS

variable {p k : ℕ}

include h00 hc hκ hs hv sp in
/-- **The pulled-back first-stage set.** -/
def next (X : HS (G := G) T (p + 1) k) : HS (G := G) T p (k + 1) where
  r := X.D.st.arity
  A := X.D.pullSet'
  ω := X.D.ω₁
  π := restLabelsOrdered X.D.C (X.D.oldIndex ∘ X.π)
  proper := X.D.pullSet'_proper X.proper.vfBounded
  fin := X.D.pull_fin h00 hc hκ hs sp.hsmall X.π X.fin
  nz := X.D.pull_nonzero X.π X.nz
  levels := pull_levels hc h00 hκ hs hv sp X.D
  D := X.D.rest h00 hc hκ hs hv sp.hsmall sp.hΓ X.proper.vfBounded

include sp in
/-- The head-start class of a head-start family. -/
def cls (X : HS (G := G) T p k) : Cls (BT T) (p + 1 + k) :=
  X.D.cls hc h00 hκ hs sp.hsmall X.π X.fin

theorem cls_next (X : HS (G := G) T (p + 1) k) :
    X.cls hc h00 hκ hs sp =
      castCls (by omega) ((X.next hc h00 hκ hs hv sp).cls hc h00 hκ hs sp) :=
  X.D.cls_rest h00 hc hκ hs hv sp.hsmall sp.hΓ X.proper.vfBounded X.π X.fin

/-- The class of the fibre at a point `c`, over `T⟨c⟩`. -/
def fibreCls (X : HS (G := G) T p k) (c : Fin (p + 1) → VF M) : Cls (BT (adjoin T c)) k :=
  BoundedClasses.cls (objOf hc (adjoin T c) (FibreObjects.fibreObject T X.A X.ω c X.π (X.fin c) X.nz)
    (fibre_doublyBounded X.A X.proper X.ω c X.π (X.fin c) X.nz))

end HS

end FourierSection2.Bounded
