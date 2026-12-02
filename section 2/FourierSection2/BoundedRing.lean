import «section 7».DiamondRing
import «section 6».AttainableRadii
import «section 6».LocallyConstantGammaBounds
import «section 6».DefinableParameterDescent
import «section 7».StageBaseChange
import FourierSection2.BoundedAlgebra

/-!
# The bounded coefficient ring `KRC^⋄`

In this formalization the coefficient ring is built from the
bounded, locally constant objects of Forey and Yin, *Bounded integral and motivic Milnor fiber*,
formalized in the pinned `diamond_integral`:

* `K = K μ_Γ VF^⋄[*]` is `DiamondIntegral.Section7.DiamondRing.Ring`, the ring presented by the
  objects of `μVF^◇[k]` (`DiamondCategory.VFObject`: proper invariant sets with a `Γ`-valued form,
  constant on the polydiscs of one radius) for all `k`, with the morphisms of
  `DiamondCategory.Morphism` (compositions of relatively unary proper covariant homeomorphisms
  satisfying the measure identity; they are bijections).
* The unit is the point with form `0` (`pointObject`).
* `𝐨_γ`, `𝐜_γ`, `𝐚_γ` are the classes of `𝔬(0, γ)`, `𝔠(0, γ)` and `v⁻¹(γ)` with form `0`
  (`oD`, `cD`, `aD`). A radius `γ` must be named over the base (`GammaNamed`), since objects are
  definable over the base.
* `KRC^⋄` is the zeroth graded piece of `K[√u⁻¹]`, `u = 𝐜₀ 𝐨₀`. Since `√u` is a homogeneous unit
  of degree `1`, this piece is `K ⧸ (u - 1)` (`BoundedAlgebra`), and this is the definition used:
  `KRCD = Dehom u`. The element `x √u⁻ᵏ` (with `x` the class of an object of degree `k`) is the
  class of `x`. In particular `𝐪 = 𝐜₀ √u⁻¹` and `𝐪⁻¹ = 𝐨₀ √u⁻¹` are the classes of `𝐜₀`, `𝐨₀`,
  and `𝐥` is the class of `𝐚₀` (with `τ = -v`, `𝐚₀^τ = 𝐚₀`).
* `baseChange`: for parameter sets `S ⊆ T`, an object or a morphism over `S` is one over `T`.

The base of diamond's objects is a set `S` of real parameters (`VF` and `RV` elements). A
`Γ`-name of a `Setting` that is not named by its real elements cannot be a parameter of an object.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- A value `γ ∈ Γ` named over a set of real parameters: its pullback to `RV` is definable. -/
def GammaNamed (S : Set M) (γ : Gamma M) : Prop :=
  S.Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}}

theorem GammaNamed.mono {S T : Set M} {γ : Gamma M} (h : GammaNamed S γ) (hST : S ⊆ T) :
    GammaNamed T γ := Set.Definable.mono h hST

include hc in
theorem gammaNamed_one (S : Set M) : GammaNamed S (1 : Gamma M) := gamma_one_named hc

/-! ### The unit object -/

theorem point_proper (S : Set M) : ProperInvariant S (Set.univ : Set (Mixed M 0 0)) :=
  ⟨(rawMixedSpace (M := M) 0 0).definable_univ S, ⟨1, fun _ _ i => i.elim0⟩,
    ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun _ _ _ => Iff.rfl⟩⟩

/-- **The unit object**: the point, with form `0`. -/
def pointObject (S : Set M) : VFObject (M := M) S 0 where
  labels := 0
  carrier := DefSet.univ (rawMixedSpace (M := M) 0 0) S
  form := gammaOneMap hc _
  proper := point_proper S
  formCovariant _ := ⟨fun i => i.elim0, fun i => i.elim0, fun _ _ _ _ _ => rfl⟩
  finiteRV _ := Set.toFinite _

/-! ### Equality of objects -/

/-- Two objects with the same labels, carrier and form are equal. -/
theorem obj_ext {S : Set M} {n : ℕ} {A B : VFObject (M := M) S n} (hl : A.labels = B.labels)
    (hcar : ∀ p : Mixed M n A.labels,
      p ∈ A.carrier.carrier ↔ (p.1, p.2 ∘ Fin.cast hl.symm) ∈ B.carrier.carrier)
    (hform : ∀ (p : Mixed M n A.labels) (hA : p ∈ A.carrier.carrier)
      (hB : (p.1, p.2 ∘ Fin.cast hl.symm) ∈ B.carrier.carrier),
      gammaMapValue A.form ⟨p, hA⟩ = gammaMapValue B.form ⟨(p.1, p.2 ∘ Fin.cast hl.symm), hB⟩) :
    A = B := by
  obtain ⟨la, ⟨ca, da⟩, fa, pa, cova, fina⟩ := A
  obtain ⟨lb, ⟨cb, db⟩, fb, pb, covb, finb⟩ := B
  change la = lb at hl
  subst hl
  have hc' : ca = cb := Set.ext fun p => hcar p
  subst hc'
  have hf : fa = fb := by
    apply Map.ext
    intro a
    apply Subtype.ext
    exact hform a.val a.property a.property
  subst hf
  rfl

/-! ### Base change -/

section BaseChange

variable {S T : Set M} (hST : S ⊆ T)

/-- **Base change of an object** along `S ⊆ T`: the same set and form, over `T`. -/
def extObj {n : ℕ} (A : VFObject (M := M) S n) : VFObject (M := M) T n where
  labels := A.labels
  carrier := extendDefSetBase hST A.carrier
  form := extendMapBase hST A.form
  proper := A.proper.base_mono hST
  formCovariant t := by
    obtain ⟨α, hα, hcov⟩ := A.formCovariant t
    exact ⟨α, fun i => (hα i).mono (Set.union_subset_union hST subset_rfl), hcov⟩
  finiteRV := A.finiteRV

@[simp] theorem extObj_labels {n : ℕ} (A : VFObject (M := M) S n) :
    (extObj hST A).labels = A.labels := rfl

@[simp] theorem extObj_carrier {n : ℕ} (A : VFObject (M := M) S n) :
    (extObj hST A).carrier.carrier = A.carrier.carrier := rfl

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

omit [M ⊨ Axioms.ACVF] [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] in
theorem vfUnaryRelativeAt_extend {n r s : ℕ} {A : DefSet (rawMixedSpace (M := M) n r) S}
    {B : DefSet (rawMixedSpace (M := M) n s) S} {f : Map A B} {i : Fin n}
    (h : VFUnaryRelativeAt f i) : VFUnaryRelativeAt (extendMapBase hST f) i := h

/-- A step of `μVF^◇[n]` over `S` is one over `T`. -/
theorem isStep_ext {n : ℕ} {A B : VFObject (M := M) S n} {f : Map A.carrier B.carrier}
    (h : IsStep G A B f) : IsStep G ((extObj hST A)) ((extObj hST B)) (extendMapBase hST f) := by
  obtain ⟨homeo, unary, bad, hsub, hsmall, hmeas⟩ := h
  refine ⟨DiamondIntegral.Section7.StageBaseChange.home_extend hST homeo, ?_,
    extendDefSetBase hST bad, hsub,
    DiamondIntegral.Section7.StageBaseChange.vfDim_extend_lt_or_empty hST bad hsmall,
    fun p hp => hmeas p hp⟩
  rcases unary with h0 | ⟨i, hi⟩
  · exact Or.inl h0
  · exact Or.inr ⟨i, vfUnaryRelativeAt_extend hST hi⟩

theorem factorization_ext {n : ℕ} {A B : VFObject (M := M) S n} {f : Map A.carrier B.carrier}
    (h : ObjectFactorization G A B f) :
    ObjectFactorization G ((extObj hST A)) ((extObj hST B)) (extendMapBase hST f) := by
  induction h with
  | id A => exact ObjectFactorization.id _
  | step h => exact ObjectFactorization.step (isStep_ext hST G h)
  | comp _ _ ihf ihg => exact ObjectFactorization.comp ihf ihg

/-- **Base change of a morphism.** -/
def extMorphism {n : ℕ} {A B : VFObject (M := M) S n} (F : Morphism G A B) :
    Morphism G ((extObj hST A)) ((extObj hST B)) where
  map := extendMapBase hST F.map
  bijective := F.bijective
  chain := factorization_ext hST G F.chain
  bad := extendDefSetBase hST F.bad
  bad_subset := F.bad_subset
  bad_small := DiamondIntegral.Section7.StageBaseChange.vfDim_extend_lt_or_empty hST F.bad F.bad_small
  measure := F.measure

theorem isomorphic_ext {n : ℕ} {A B : VFObject (M := M) S n} (h : Isomorphic G A B) :
    Isomorphic G ((extObj hST A)) ((extObj hST B)) := h.elim fun F => ⟨extMorphism hST G F⟩

theorem extend_product {n m : ℕ} (A : VFObject (M := M) S n) (B : VFObject (M := M) S m) :
    (extObj hST (VFObject.product hc A B)) = VFObject.product hc ((extObj hST A)) ((extObj hST B)) := by
  refine obj_ext rfl (fun _ => Iff.rfl) (fun p hA hB => ?_)
  exact (productForm_value hc A B p.1 p.2 hA).trans (productForm_value hc ((extObj hST A)) ((extObj hST B))
    p.1 p.2 hB).symm

theorem extend_empty (n : ℕ) : (extObj hST (emptyObject (S := S) hc n)) = emptyObject (S := T) hc n :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ hA _ => False.elim hA)

theorem extend_point : (extObj hST (pointObject hc S)) = pointObject hc T :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem extend_restrict {n : ℕ} (U : VFObject (M := M) S n) (X : DefSet (rawMixedSpace (M := M) n U.labels) S)
    (hX : X.carrier ⊆ U.carrier.carrier) (hP : ProperInvariant S X.carrier) :
    (extObj hST (restrictObject U X hX hP)) =
      restrictObject ((extObj hST U)) (extendDefSetBase hST X) hX (hP.base_mono hST) :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem extend_compl {n : ℕ} (U : VFObject (M := M) S n) (X : DefSet (rawMixedSpace (M := M) n U.labels) S)
    (hP : ProperInvariant S X.carrier) :
    (extObj hST (complObject U X hP)) = complObject ((extObj hST U)) (extendDefSetBase hST X) (hP.base_mono hST) :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

end BaseChange

/-! ### Discs and spheres -/

section Discs

variable {S : Set M}

omit [M ⊨ Axioms.ACVF] in
/-- A set of `VF`-tuples with no `RV`-coordinates is definable in the mixed space when its
underlying set of tuples of `M` is. -/
theorem mixed_vf_definable {n : ℕ} {X : Set (Fin n → VF M)} (h : S.Definable LRV (vfValues '' X)) :
    (rawMixedSpace (M := M) n 0).Definable S {p | p.1 ∈ X} := by
  have h' := h.preimage_comp (Sum.inl : Fin n → Fin n ⊕ Fin 0)
  have he : (rawMixedSpace (M := M) n 0).preimage {p | p.1 ∈ X} =
      (fun g : Fin n ⊕ Fin 0 → M => g ∘ Sum.inl) ⁻¹' (vfValues '' X) := by
    ext z
    constructor
    · rintro ⟨hz, hp⟩
      refine ⟨((rawMixedSpace (M := M) n 0).decode ⟨z, hz⟩).1, hp, ?_⟩
      have he := mixedValues_decode (M := M) ⟨z, hz⟩
      funext i
      exact congrFun he (Sum.inl i)
    · rintro ⟨x, hx, hxz⟩
      let p : (rawMixedSpace (M := M) n 0).Carrier := (x, Fin.elim0)
      have hpz : mixedValues p = z := by
        funext i
        cases i with
        | inl i => exact congrFun hxz i
        | inr i => exact i.elim0
      subst hpz
      exact ⟨mixedValues_mem_domain p, by rw [decode_mixedValues]; exact hx⟩
  change S.Definable LRV ((rawMixedSpace (M := M) n 0).preimage _)
  rw [he]
  exact h'

/-- `v⁻¹(γ)`, as a set of `1`-tuples. -/
def sphereSet (γ : Gamma M) : Set (Fin 1 → VF M) := {a | vfValue (a 0) = γ.val}

/-- The open disc `𝔬(0, γ) = {x : v(x) > γ}`. -/
def openDiscSet (γ : Gamma M) : Set (Fin 1 → VF M) := {a | γ.val < vfValue (a 0)}

/-- The closed disc `𝔠(0, γ) = {x : v(x) ≥ γ}`. -/
def closedDiscSet (γ : Gamma M) : Set (Fin 1 → VF M) := {a | γ.val ≤ vfValue (a 0)}


theorem openDiscSet_definable {γ : Gamma M} (hγ : GammaNamed S γ) :
    S.Definable LRV (vfValues '' openDiscSet γ) := by
  have hr : S.DefinableFun LRV (fun z : Fin 1 ⊕ Fin 1 → M => iRv (z (.inl 0))) :=
    rv_scalarCode_definable (Set.DefinableFun.proj LRV)
  have hcmp := (rvCode_compare_definable hr
    (show S.DefinableFun LRV (fun z : Fin 1 ⊕ Fin 1 → M => z (.inr 0)) from
      Set.DefinableFun.proj LRV)).compl
  have h := ((SpecialTransformations.Section8.vfRawUniverse_definable S 1).preimage_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)).inter
    ((Set.Definable.preimage_comp (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1) hγ).inter hcmp)
  convert h.exists_of_finite using 1
  ext z
  constructor
  · rintro ⟨a, haγ, rfl⟩
    obtain ⟨t, ht, htγ⟩ := GammaParameters.EndpointLogic.codeValue_surjective γ
    have htval : Values.vrv (⟨t, ht.1⟩ : RVInfinity M) = γ.val := by
      rw [← htγ, GammaParameters.codeValue, dite_eq_left ht]
      rfl
    refine ⟨fun _ => t, fun i => (a i).property, ?_, ?_⟩
    · exact (GammaParameters.gammaPullback_mem_codeValue_iff _ _ ht).mpr htγ
    · change ¬ iLe (rv M (a 0)).val t
      rw [← Values.vrv_le_iff (rv M (a 0)) (⟨t, ht.1⟩ : RVInfinity M), htval, not_le]
      exact haγ
  · rintro ⟨t, hVF, hγt, hcmp⟩
    let a : Fin 1 → VF M := fun i => ⟨z i, hVF i⟩
    let ht : GammaParameters.NonzeroRV (t 0) := ⟨hγt.1, hγt.2.1⟩
    have htγ : GammaParameters.codeValue (t 0) = γ :=
      (GammaParameters.gammaPullback_mem_codeValue_iff _ _ ht).mp hγt
    have htval : Values.vrv (⟨t 0, ht.1⟩ : RVInfinity M) = γ.val := by
      rw [← htγ, GammaParameters.codeValue, dite_eq_left ht]
      rfl
    refine ⟨a, ?_, rfl⟩
    change ¬ iLe (rv M (a 0)).val (t 0) at hcmp
    rw [← Values.vrv_le_iff (rv M (a 0)) (⟨t 0, ht.1⟩ : RVInfinity M), htval, not_le] at hcmp
    exact hcmp

theorem closedDiscSet_definable {γ : Gamma M} (hγ : GammaNamed S γ) :
    S.Definable LRV (vfValues '' closedDiscSet γ) := by
  have hr : S.DefinableFun LRV (fun z : Fin 1 ⊕ Fin 1 → M => iRv (z (.inl 0))) :=
    rv_scalarCode_definable (Set.DefinableFun.proj LRV)
  have hcmp := rvCode_compare_definable
    (show S.DefinableFun LRV (fun z : Fin 1 ⊕ Fin 1 → M => z (.inr 0)) from
      Set.DefinableFun.proj LRV) hr
  have h := ((SpecialTransformations.Section8.vfRawUniverse_definable S 1).preimage_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)).inter
    ((Set.Definable.preimage_comp (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1) hγ).inter hcmp)
  convert h.exists_of_finite using 1
  ext z
  constructor
  · rintro ⟨a, haγ, rfl⟩
    obtain ⟨t, ht, htγ⟩ := GammaParameters.EndpointLogic.codeValue_surjective γ
    have htval : Values.vrv (⟨t, ht.1⟩ : RVInfinity M) = γ.val := by
      rw [← htγ, GammaParameters.codeValue, dite_eq_left ht]
      rfl
    refine ⟨fun _ => t, fun i => (a i).property, ?_, ?_⟩
    · exact (GammaParameters.gammaPullback_mem_codeValue_iff _ _ ht).mpr htγ
    · change iLe t (rv M (a 0)).val
      rw [← Values.vrv_le_iff (⟨t, ht.1⟩ : RVInfinity M) (rv M (a 0)), htval]
      exact haγ
  · rintro ⟨t, hVF, hγt, hcmp⟩
    let a : Fin 1 → VF M := fun i => ⟨z i, hVF i⟩
    let ht : GammaParameters.NonzeroRV (t 0) := ⟨hγt.1, hγt.2.1⟩
    have htγ : GammaParameters.codeValue (t 0) = γ :=
      (GammaParameters.gammaPullback_mem_codeValue_iff _ _ ht).mp hγt
    have htval : Values.vrv (⟨t 0, ht.1⟩ : RVInfinity M) = γ.val := by
      rw [← htγ, GammaParameters.codeValue, dite_eq_left ht]
      rfl
    refine ⟨a, ?_, rfl⟩
    change iLe (t 0) (rv M (a 0)).val at hcmp
    rw [← Values.vrv_le_iff (⟨t 0, ht.1⟩ : RVInfinity M) (rv M (a 0)), htval] at hcmp
    exact hcmp

theorem sphereSet_eq (γ : Gamma M) : sphereSet γ = closedDiscSet γ \ openDiscSet γ := by
  ext a
  simp only [sphereSet, closedDiscSet, openDiscSet, Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
  constructor
  · intro h; exact ⟨h.symm.le, h.le⟩
  · intro h; exact le_antisymm h.2 h.1

theorem sphereSet_definable {γ : Gamma M} (hγ : GammaNamed S γ) :
    S.Definable LRV (vfValues '' sphereSet γ) := by
  rw [sphereSet_eq, Set.image_sdiff vfValues_injective]
  exact (closedDiscSet_definable hγ).sdiff (openDiscSet_definable hγ)

/-- The ultrametric inequality in the form used for invariance: `v(b) ≥ min(v(a), v(a - b))`. -/
theorem min_le_value_of_sub (a b : VF M) : min (vfValue a) (vfValue (a - b)) ≤ vfValue b := by
  have h := vfValue_min_le_sub a (a - b)
  rwa [sub_sub_cancel] at h

theorem openDisc_invariant (γ : Gamma M) :
    AlphaInvariant (fun _ : Fin 1 => γ) (openDiscSet γ) := by
  have key : ∀ a b : Fin 1 → VF M, Congruent (fun _ => γ) a b → a ∈ openDiscSet γ → b ∈ openDiscSet γ :=
    fun a b hab ha => (lt_min ha (hab 0)).trans_le (min_le_value_of_sub (a 0) (b 0))
  exact fun a b hab => ⟨key a b hab, key b a hab.symm⟩

theorem closedDisc_invariant (γ : Gamma M) :
    AlphaInvariant (fun _ : Fin 1 => γ) (closedDiscSet γ) := by
  have key : ∀ a b : Fin 1 → VF M, Congruent (fun _ => γ) a b → a ∈ closedDiscSet γ →
      b ∈ closedDiscSet γ :=
    fun a b hab ha => (le_min ha (hab 0).le).trans (min_le_value_of_sub (a 0) (b 0))
  exact fun a b hab => ⟨key a b hab, key b a hab.symm⟩

theorem sphere_invariant (γ : Gamma M) :
    AlphaInvariant (fun _ : Fin 1 => γ) (sphereSet γ) := by
  intro a b hab
  rw [sphereSet_eq]
  exact and_congr (closedDisc_invariant γ a b hab) (not_congr (openDisc_invariant γ a b hab))

/-- A set of `1`-tuples, bounded below by `γ` and invariant at radius `γ`, is proper invariant. -/
theorem disc_proper {γ : Gamma M} (hγ : GammaNamed S γ) {X : Set (Fin 1 → VF M)}
    (hX : S.Definable LRV (vfValues '' X)) (hb : ∀ a ∈ X, γ.val ≤ vfValue (a 0))
    (hinv : AlphaInvariant (fun _ : Fin 1 => γ) X) :
    ProperInvariant S {p : Mixed M 1 0 | p.1 ∈ X} :=
  ⟨mixed_vf_definable hX, ⟨γ, fun p hp i => by rw [Subsingleton.elim i 0]; exact hb p.1 hp⟩,
    ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨fun _ => γ, fun _ => hγ.mono Set.subset_union_left, fun a b hab => hinv a b hab⟩⟩

/-- An object of degree `1` with no labels and form `0`. -/
def formZeroObject (X : DefSet (rawMixedSpace (M := M) 1 0) S) (hP : ProperInvariant S X.carrier) :
    VFObject (M := M) S 1 where
  labels := 0
  carrier := X
  form := gammaOneMap hc X
  proper := hP
  formCovariant _ := ⟨fun _ => 1, fun _ => (gamma_one_named hc).mono Set.subset_union_left,
    fun _ _ _ _ _ => rfl⟩
  finiteRV _ := Set.toFinite _

variable {γ : Gamma M} (hγ : GammaNamed S γ)

/-- `𝔬(0, γ)` as a definable set. -/
def openDiscDefSet : DefSet (rawMixedSpace (M := M) 1 0) S :=
  ⟨{p | p.1 ∈ openDiscSet γ}, mixed_vf_definable (openDiscSet_definable hγ)⟩

/-- `𝔠(0, γ)` as a definable set. -/
def closedDiscDefSet : DefSet (rawMixedSpace (M := M) 1 0) S :=
  ⟨{p | p.1 ∈ closedDiscSet γ}, mixed_vf_definable (closedDiscSet_definable hγ)⟩

/-- `v⁻¹(γ)` as a definable set. -/
def sphereDefSet : DefSet (rawMixedSpace (M := M) 1 0) S :=
  ⟨{p | p.1 ∈ sphereSet γ}, mixed_vf_definable (sphereSet_definable hγ)⟩

theorem openDisc_proper : ProperInvariant S (openDiscDefSet hγ).carrier :=
  disc_proper hγ (openDiscSet_definable hγ) (fun _ h => h.le) (openDisc_invariant γ)

theorem closedDisc_proper : ProperInvariant S (closedDiscDefSet hγ).carrier :=
  disc_proper hγ (closedDiscSet_definable hγ) (fun _ h => h) (closedDisc_invariant γ)

theorem sphere_proper : ProperInvariant S (sphereDefSet hγ).carrier :=
  disc_proper hγ (sphereSet_definable hγ) (fun _ h => h.symm.le) (sphere_invariant γ)

/-- **`(𝔬(0, γ), 0)`.** -/
def openDiscObject : VFObject (M := M) S 1 := formZeroObject hc (openDiscDefSet hγ) (openDisc_proper hγ)

/-- **`(𝔠(0, γ), 0)`.** -/
def closedDiscObject : VFObject (M := M) S 1 :=
  formZeroObject hc (closedDiscDefSet hγ) (closedDisc_proper hγ)

/-- **`(v⁻¹(γ), 0)`.** -/
def sphereObject : VFObject (M := M) S 1 := formZeroObject hc (sphereDefSet hγ) (sphere_proper hγ)

theorem openDisc_subset_closedDisc :
    (openDiscDefSet hγ).carrier ⊆ (closedDiscObject hc hγ).carrier.carrier :=
  fun p (h : γ.val < vfValue (p.1 0)) => show γ.val ≤ vfValue (p.1 0) from h.le

/-- The closed disc is cut into the open disc and the sphere. -/
theorem restrict_closedDisc :
    restrictObject (closedDiscObject hc hγ) (openDiscDefSet hγ) (openDisc_subset_closedDisc hc hγ)
      (openDisc_proper hγ) = openDiscObject hc hγ :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem compl_closedDisc :
    complObject (closedDiscObject hc hγ) (openDiscDefSet hγ) (openDisc_proper hγ) = sphereObject hc hγ := by
  refine obj_ext rfl (fun p => ?_) (fun _ _ _ => rfl)
  show p.1 ∈ closedDiscSet γ ∧ ¬ p.1 ∈ openDiscSet γ ↔ p.1 ∈ sphereSet γ
  rw [sphereSet_eq]
  rfl

end Discs

/-- Base change keeps the disc objects. -/
theorem extend_openDisc {S T : Set M} (hST : S ⊆ T) {γ : Gamma M} (hγ : GammaNamed S γ) :
    (extObj hST (openDiscObject hc hγ)) = openDiscObject hc (hγ.mono hST) :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem extend_closedDisc {S T : Set M} (hST : S ⊆ T) {γ : Gamma M} (hγ : GammaNamed S γ) :
    (extObj hST (closedDiscObject hc hγ)) = closedDiscObject hc (hγ.mono hST) :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem extend_sphere {S T : Set M} (hST : S ⊆ T) {γ : Gamma M} (hγ : GammaNamed S γ) :
    (extObj hST (sphereObject hc hγ)) = sphereObject hc (hγ.mono hST) :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

/-! ### The ring `K μ_Γ VF^⋄[*]` and `KRC^⋄` -/

section Ring

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] (S : Set M)

/-- **`K μ_Γ VF^⋄[*]`** over the parameters `S` (diamond's ring presentation, unit the point). -/
abbrev KD := DiamondIntegral.Section7.DiamondRing.Ring G hc (pointObject hc S)

variable {G S}

/-- The class of an object. -/
def cls {n : ℕ} (A : VFObject (M := M) S n) : KD hc G S := ringClass G hc (pointObject hc S) A

variable (G) {γ : Gamma M}

/-- `𝐨_γ`, the class of `(𝔬(0, γ), 0)`. -/
def oD (hγ : GammaNamed S γ) : KD hc G S := cls hc (openDiscObject hc hγ)

/-- `𝐜_γ`, the class of `(𝔠(0, γ), 0)`. -/
def cD (hγ : GammaNamed S γ) : KD hc G S := cls hc (closedDiscObject hc hγ)

/-- `𝐚_γ`, the class of `(v⁻¹(γ), 0)`. -/
def aD (hγ : GammaNamed S γ) : KD hc G S := cls hc (sphereObject hc hγ)

/-- **`𝐜_γ = 𝐨_γ + 𝐚_γ`.** -/
theorem cD_eq (hγ : GammaNamed S γ) : cD hc G hγ = oD hc G hγ + aD hc G hγ := by
  have h := ringClass_scissor G hc (pointObject hc S) (closedDiscObject hc hγ) (openDiscDefSet hγ)
    (openDisc_subset_closedDisc hc hγ) (openDisc_proper hγ)
  rw [restrict_closedDisc, compl_closedDisc] at h
  exact h.symm

variable (S)

/-- `𝐨₀`. -/
def o0 : KD hc G S := oD hc G (gammaNamed_one hc S)
/-- `𝐜₀`. -/
def c0 : KD hc G S := cD hc G (gammaNamed_one hc S)
/-- `𝐚₀`. -/
def a0 : KD hc G S := aD hc G (gammaNamed_one hc S)
/-- `u = 𝐜₀ 𝐨₀`. -/
def uD : KD hc G S := c0 hc G S * o0 hc G S

theorem c0_eq : c0 hc G S = o0 hc G S + a0 hc G S := cD_eq hc G _

/-- **`KRC^⋄`**: the zeroth graded piece of `K μ_Γ VF^⋄[*][√u⁻¹]`, that is, `K μ_Γ VF^⋄[*] ⧸ (u - 1)`. -/
abbrev KRCD := Dehom (uD hc G S)

/-- The map `K μ_Γ VF^⋄[*] → KRC^⋄`: an object of degree `k` goes to its class times `√u⁻ᵏ`. -/
def toKRC : KD hc G S →+* KRCD hc G S := dehom _

/-- `𝐪 = 𝐜₀ √u⁻¹`. -/
def qD : KRCD hc G S := toKRC hc G S (c0 hc G S)
/-- `𝐪⁻¹ = 𝐨₀ √u⁻¹`. -/
def qInvD : KRCD hc G S := toKRC hc G S (o0 hc G S)
/-- `𝐥`, the image of `𝐚₀` (`𝐚₀^τ = 𝐚₀` since `τ = -v` vanishes on `v⁻¹(0)`). -/
def ellD : KRCD hc G S := toKRC hc G S (a0 hc G S)

theorem qD_mul_qInvD : qD hc G S * qInvD hc G S = 1 := by
  rw [qD, qInvD, ← map_mul]
  exact dehom_u _

/-- **`𝐥 = 𝐪 - 𝐪⁻¹`.** -/
theorem ellD_eq : ellD hc G S = qD hc G S - qInvD hc G S := by
  rw [ellD, qD, qInvD, c0_eq, map_add, add_sub_cancel_left]

end Ring

/-! ### Base change of the ring -/

section RingBaseChange

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] {S T : Set M} (hST : S ⊆ T)

/-- Base change as an invariant of the presentation. -/
def baseChangeInvariant : RingInvariant G hc (pointObject hc S) (KD hc G T) where
  value _ A := cls hc ((extObj hST A))
  unit := by
    show cls hc ((extObj hST (pointObject hc S))) = 1
    rw [extend_point]
    exact ringClass_one G hc _
  product _ _ A B := by
    show cls hc ((extObj hST (VFObject.product hc A B))) = _
    rw [extend_product hc hST]
    exact ringClass_product G hc _ _ _
  iso _ A B h := ringClass_iso G hc _ (isomorphic_ext hST G h)
  empty k := by
    show cls hc ((extObj hST (emptyObject (S := S) hc k))) = 0
    rw [extend_empty hc hST]
    exact ringClass_empty G hc _ k
  scissor k U X hX hP := by
    show cls hc ((extObj hST (restrictObject U X hX hP))) + cls hc ((extObj hST (complObject U X hP))) = _
    rw [extend_restrict hST, extend_compl hST]
    exact ringClass_scissor G hc _ _ _ _ _

/-- **Base change** `K μ_Γ VF^⋄[*](S) → K μ_Γ VF^⋄[*](T)` for `S ⊆ T`. -/
def baseChange : KD hc G S →+* KD hc G T :=
  DiamondIntegral.Section7.DiamondRing.lift (baseChangeInvariant hc G hST)

theorem baseChange_cls {n : ℕ} (A : VFObject (M := M) S n) :
    baseChange hc G hST (cls hc A) = cls hc ((extObj hST A)) :=
  lift_ringClass _ A

variable {γ : Gamma M}

theorem baseChange_oD (hγ : GammaNamed S γ) : baseChange hc G hST (oD hc G hγ) = oD hc G (hγ.mono hST) := by
  rw [oD, baseChange_cls, extend_openDisc]; rfl

theorem baseChange_cD (hγ : GammaNamed S γ) : baseChange hc G hST (cD hc G hγ) = cD hc G (hγ.mono hST) := by
  rw [cD, baseChange_cls, extend_closedDisc]; rfl

theorem baseChange_aD (hγ : GammaNamed S γ) : baseChange hc G hST (aD hc G hγ) = aD hc G (hγ.mono hST) := by
  rw [aD, baseChange_cls, extend_sphere]; rfl

theorem baseChange_uD : baseChange hc G hST (uD hc G S) = uD hc G T := by
  rw [uD, map_mul, c0, o0, baseChange_cD, baseChange_oD]; rfl

/-- **Base change of `KRC^⋄`.** -/
def baseChangeKRC : KRCD hc G S →+* KRCD hc G T :=
  Dehom.lift _ ((toKRC hc G T).comp (baseChange hc G hST)) (by
    rw [RingHom.comp_apply, baseChange_uD]; exact dehom_u _)

theorem baseChangeKRC_toKRC (x : KD hc G S) :
    baseChangeKRC hc G hST (toKRC hc G S x) = toKRC hc G T (baseChange hc G hST x) := rfl

end RingBaseChange

end FourierSection2.Bounded
