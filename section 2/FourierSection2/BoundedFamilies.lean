import FourierSection2.BoundedRelContrAll

/-!
# Families of `RV`-objects over `VF`

* `Map.glue`: two definable maps on disjoint definable sets glue to a definable map on the union.
* `Fam T k`: a definable family `A ⊆ VF × RVʳ` over `T` with a `Γ`-form and `k` head-start labels, with
  finite fibres over the head-start labels and doubly bounded labels (no contraction data, no invariance).
* `Fam.fibreCls`: the class of the fibre at a point `a`, in `K₊ μ_Γ RV^db[k]` over `T⟨a⟩`.
* `Fam.dunion`: the union of two families with the same labels and disjoint carriers;
  `Fam.fibreCls_dunion`: the fibre class of the union is the sum of the fibre classes.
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
open DiamondIntegral.Section7.RestrictContractions

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### Gluing definable maps -/

section Glue

omit hM

variable {P Q : Space LRV M} {S : Set M}

/-- The union of two definable sets. -/
def unionSet (A₁ A₂ : DefSet P S) : DefSet P S :=
  ⟨A₁.carrier ∪ A₂.carrier, Space.Definable.union P A₁.definable A₂.definable⟩

/-- Two definable maps on disjoint definable sets, glued. -/
def glueMap {A₁ A₂ : DefSet P S} {B : DefSet Q S} (f₁ : Map A₁ B) (f₂ : Map A₂ B)
    (hdisj : ∀ x, x ∈ A₁.carrier → x ∉ A₂.carrier) : Map (unionSet A₁ A₂) B where
  toFun p := if h : p.val ∈ A₁.carrier then f₁ ⟨p.val, h⟩ else f₂ ⟨p.val, p.property.resolve_left h⟩
  graph_definable := by
    refine Space.RelationDefinable.congr P Q
      (Space.RelationDefinable.union P Q f₁.graph_definable f₂.graph_definable) (fun x y => ?_)
    constructor
    · rintro (⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩)
      · exact ⟨⟨a.val, Or.inl a.property⟩, rfl, by rw [dif_pos a.property]; exact ha⟩
      · exact ⟨⟨a.val, Or.inr a.property⟩, rfl, by
          rw [dif_neg (fun h => hdisj _ h a.property)]; exact ha⟩
    · rintro ⟨a, rfl, ha⟩
      by_cases h : a.val ∈ A₁.carrier
      · rw [dif_pos h] at ha
        exact Or.inl ⟨⟨a.val, h⟩, rfl, ha⟩
      · rw [dif_neg h] at ha
        exact Or.inr ⟨⟨a.val, a.property.resolve_left h⟩, rfl, ha⟩

theorem glueMap_left {A₁ A₂ : DefSet P S} {B : DefSet Q S} (f₁ : Map A₁ B) (f₂ : Map A₂ B)
    (hdisj : ∀ x, x ∈ A₁.carrier → x ∉ A₂.carrier) (x : P.Carrier) (h : x ∈ A₁.carrier) :
    glueMap f₁ f₂ hdisj ⟨x, Or.inl h⟩ = f₁ ⟨x, h⟩ := dif_pos h

theorem glueMap_right {A₁ A₂ : DefSet P S} {B : DefSet Q S} (f₁ : Map A₁ B) (f₂ : Map A₂ B)
    (hdisj : ∀ x, x ∈ A₁.carrier → x ∉ A₂.carrier) (x : P.Carrier) (h : x ∈ A₂.carrier) :
    glueMap f₁ f₂ hdisj ⟨x, Or.inr h⟩ = f₂ ⟨x, h⟩ := dif_neg (fun h' => hdisj x h' h)

end Glue

/-! ### Families -/

/-- **A family of `RV`-objects over `VF`**, with a form and `k` head-start labels. -/
structure Fam (T : LRV.Substructure M) (k : ℕ) where
  r : ℕ
  A : DefSet (rawMixedSpace (M := M) 1 r) (T : Set M)
  ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M))
  π : Fin k → Fin r
  fin : ∀ (a : Fin 1 → VF M) (t : Fin k → RVInfinity M),
    {u : Fin r → RVInfinity M | (a, u) ∈ A.carrier ∧ u ∘ π = t}.Finite
  nz : ∀ q ∈ A.carrier, ∀ i, (q.2 (π i)).val ≠ iRVZero
  rvb : ∀ a : Fin 1 → VF M, ∃ γ : Gamma M, ∀ u : Fin r → RVInfinity M, (a, u) ∈ A.carrier → ∀ i,
    (γ⁻¹).val ≤ Values.vrv (u i) ∧ Values.vrv (u i) ≤ γ.val

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable {T : LRV.Substructure M} {k : ℕ}

namespace Fam

theorem fibre_bounded (X : Fam (M := M) T k) (a : Fin 1 → VF M) :
    (FibreObjects.fibreObject T X.A X.ω a X.π (X.fin a) X.nz).doublyBounded := by
  obtain ⟨γ, hγ⟩ := X.rvb a
  refine ⟨⟨γ, fun u hu i => hγ u ((mem_fibreDomain X.A a u).mp hu) i⟩, ⟨γ, ?_⟩⟩
  rintro _ ⟨u, rfl⟩ i
  exact hγ u.val ((mem_fibreDomain X.A a u.val).mp u.property) (X.π i)

/-- The class of the fibre at `a`, over `T⟨a⟩`. -/
def fibreCls (X : Fam (M := M) T k) (a : Fin 1 → VF M) : Cls (BT (adjoin T a)) k :=
  BoundedClasses.cls (objOf hc (adjoin T a) (FibreObjects.fibreObject T X.A X.ω a X.π (X.fin a) X.nz)
    (X.fibre_bounded a))

end Fam

namespace Fam

/-- A second family with the labels of `X`. -/
def sameLabels (X : Fam (M := M) T k) (A₂ : DefSet (rawMixedSpace (M := M) 1 X.r) (T : Set M))
    (ω₂ : Map A₂ (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M)))
    (fin₂ : ∀ (a : Fin 1 → VF M) (t : Fin k → RVInfinity M),
      {u : Fin X.r → RVInfinity M | (a, u) ∈ A₂.carrier ∧ u ∘ X.π = t}.Finite)
    (nz₂ : ∀ q ∈ A₂.carrier, ∀ i, (q.2 (X.π i)).val ≠ iRVZero) (rvb₂ : ∀ a : Fin 1 → VF M, ∃ γ : Gamma M, ∀ u : Fin X.r → RVInfinity M, (a, u) ∈ A₂.carrier → ∀ i,
      (γ⁻¹).val ≤ Values.vrv (u i) ∧ Values.vrv (u i) ≤ γ.val) :
    Fam (M := M) T k := ⟨X.r, A₂, ω₂, X.π, fin₂, nz₂, rvb₂⟩

/-- **The union of two families with the same labels and disjoint carriers.** -/
def dunion (X : Fam (M := M) T k) (A₂ : DefSet (rawMixedSpace (M := M) 1 X.r) (T : Set M))
    (ω₂ : Map A₂ (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M)))
    (fin₂ : ∀ (a : Fin 1 → VF M) (t : Fin k → RVInfinity M),
      {u : Fin X.r → RVInfinity M | (a, u) ∈ A₂.carrier ∧ u ∘ X.π = t}.Finite)
    (nz₂ : ∀ q ∈ A₂.carrier, ∀ i, (q.2 (X.π i)).val ≠ iRVZero) (rvb₂ : ∀ a : Fin 1 → VF M, ∃ γ : Gamma M, ∀ u : Fin X.r → RVInfinity M, (a, u) ∈ A₂.carrier → ∀ i,
      (γ⁻¹).val ≤ Values.vrv (u i) ∧ Values.vrv (u i) ≤ γ.val)
    (hdisj : ∀ x, x ∈ X.A.carrier → x ∉ A₂.carrier) : Fam (M := M) T k where
  r := X.r
  A := unionSet X.A A₂
  ω := glueMap X.ω ω₂ hdisj
  π := X.π
  fin := fun a t => ((X.fin a t).union (fin₂ a t)).subset (by
    rintro u ⟨hu | hu, ht⟩
    · exact Or.inl ⟨hu, ht⟩
    · exact Or.inr ⟨hu, ht⟩)
  nz := by
    rintro q (hq | hq) i
    · exact X.nz q hq i
    · exact nz₂ q hq i
  rvb := by
    intro a
    obtain ⟨γ₁, h₁⟩ := X.rvb a
    obtain ⟨γ₂, h₂⟩ := rvb₂ a
    have e1 : (max γ₁ γ₂)⁻¹ ≤ γ₁⁻¹ := inv_le_inv_iff.mpr (le_max_left _ _)
    have e2 : (max γ₁ γ₂)⁻¹ ≤ γ₂⁻¹ := inv_le_inv_iff.mpr (le_max_right _ _)
    refine ⟨max γ₁ γ₂, ?_⟩
    rintro u (hq | hq) i
    · exact ⟨(show ((max γ₁ γ₂)⁻¹).val ≤ (γ₁⁻¹).val from e1).trans (h₁ u hq i).1,
        (h₁ u hq i).2.trans (show γ₁.val ≤ (max γ₁ γ₂).val from le_max_left _ _)⟩
    · exact ⟨(show ((max γ₁ γ₂)⁻¹).val ≤ (γ₂⁻¹).val from e2).trans (h₂ u hq i).1,
        (h₂ u hq i).2.trans (show γ₂.val ≤ (max γ₁ γ₂).val from le_max_right _ _)⟩

/-- **The fibre class of a disjoint union is the sum of the fibre classes.** -/
theorem fibreCls_dunion (X : Fam (M := M) T k) (A₂ : DefSet (rawMixedSpace (M := M) 1 X.r) (T : Set M))
    (ω₂ : Map A₂ (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M)))
    (fin₂ : ∀ (a : Fin 1 → VF M) (t : Fin k → RVInfinity M),
      {u : Fin X.r → RVInfinity M | (a, u) ∈ A₂.carrier ∧ u ∘ X.π = t}.Finite)
    (nz₂ : ∀ q ∈ A₂.carrier, ∀ i, (q.2 (X.π i)).val ≠ iRVZero) (rvb₂ : ∀ a : Fin 1 → VF M, ∃ γ : Gamma M, ∀ u : Fin X.r → RVInfinity M, (a, u) ∈ A₂.carrier → ∀ i,
      (γ⁻¹).val ≤ Values.vrv (u i) ∧ Values.vrv (u i) ≤ γ.val)
    (hdisj : ∀ x, x ∈ X.A.carrier → x ∉ A₂.carrier) (a : Fin 1 → VF M) :
    (X.dunion A₂ ω₂ fin₂ nz₂ rvb₂ hdisj).fibreCls hc a =
      X.fibreCls hc a + (X.sameLabels A₂ ω₂ fin₂ nz₂ rvb₂).fibreCls hc a := by
  set W := X.dunion A₂ ω₂ fin₂ nz₂ rvb₂ hdisj with hW
  set X₂ := X.sameLabels A₂ ω₂ fin₂ nz₂ rvb₂ with hX₂
  let OW := FibreObjects.fibreObject T W.A W.ω a W.π (W.fin a) W.nz
  let O₁ := FibreObjects.fibreObject T X.A X.ω a X.π (X.fin a) X.nz
  let O₂ := FibreObjects.fibreObject T X₂.A X₂.ω a X₂.π (X₂.fin a) X₂.nz
  have hD : O₁.object.domain.carrier ⊆ OW.object.domain.carrier := fun u hu =>
    (mem_fibreDomain W.A a u).mpr (Or.inl ((mem_fibreDomain X.A a u).mp hu))
  have hsub : (DiamondIntegral.Section6.DiamondLiftHomomorphism.restrictCompl OW O₁.object.domain).object.domain.carrier ⊆ O₂.object.domain.carrier := by
    rintro u ⟨hu, hnu⟩
    rcases (mem_fibreDomain W.A a u).mp hu with h | h
    · exact (hnu ((mem_fibreDomain X.A a u).mpr h)).elim
    · exact (mem_fibreDomain A₂ a u).mpr h
  refine cls_split hc OW O₁ O₂ (W.fibre_bounded a) (X.fibre_bounded a) (X₂.fibre_bounded a) O₁.object.domain hD
    (isoOfValues (Map.id _) Function.bijective_id (fun u => rfl) (fun u => ?_))
    (isoOfValues (Map.inclusion hsub) ⟨fun x y h => by have h' := congrArg Subtype.val h; exact Subtype.ext h',
      fun v => ⟨⟨v.val, (mem_fibreDomain W.A a v.val).mpr (Or.inr ((mem_fibreDomain A₂ a v.val).mp v.property)),
        fun hv => hdisj _ ((mem_fibreDomain X.A a v.val).mp hv) ((mem_fibreDomain A₂ a v.val).mp v.property)⟩, rfl⟩⟩
      (fun u => rfl) (fun u => ?_))
  · have h1 : (a, u.val) ∈ X.A.carrier := (mem_fibreDomain X.A a u.val).mp u.property
    have e1 := fibreForm_apply W.A W.ω a u.val (Or.inl h1)
    have e2 := fibreForm_apply X.A X.ω a u.val h1
    exact e1.trans ((congrArg Subtype.val (glueMap_left X.ω ω₂ hdisj (a, u.val) h1)).trans e2.symm)
  · have h2 : (a, u.val) ∈ A₂.carrier := (mem_fibreDomain A₂ a u.val).mp (hsub u.property)
    have e1 := fibreForm_apply W.A W.ω a u.val (Or.inr h2)
    have e2 := fibreForm_apply A₂ ω₂ a u.val h2
    exact e1.trans ((congrArg Subtype.val (glueMap_right X.ω ω₂ hdisj (a, u.val) h2)).trans e2.symm)

end Fam

variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- The family underlying a head-start family in one variable. -/
def HS.toFam (X : HS (G := G) T 0 k) : Fam (M := M) T k where
  r := X.r
  A := X.A
  ω := X.ω
  π := X.π
  fin := X.fin
  nz := X.nz
  rvb := fun a => by
    obtain ⟨γ, hγ⟩ := X.proper.rvBounded
    exact ⟨γ, fun u hu i => hγ (a, u) hu i⟩

theorem HS.toFam_fibreCls (X : HS (G := G) T 0 k) (a : Fin 1 → VF M) :
    X.toFam.fibreCls hc a = X.fibreCls hc a := rfl

end FourierSection2.Bounded
