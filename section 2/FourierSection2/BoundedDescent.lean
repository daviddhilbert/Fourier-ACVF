import FourierSection2.BoundedRing

/-!
# Descent of objects and classes to a base with the same definable closure

Let `S`, `T` be sets of parameters such that every element of `T` is definable over `S`. A set or
a map definable over `T` is definable over `S`, so an object of `μ_Γ VF^⋄` over `T` is one over
`S` (`descObj`), and a morphism over `T` is one over `S` (`descMorphism`). This gives a ring
homomorphism `descend : K μ_Γ VF^⋄[*](T) → K μ_Γ VF^⋄[*](S)` and `descendKRC` on `KRC^⋄`.

If moreover `S ⊆ T`, then `descend` is a retraction of the base change
(`descend_baseChange`, `descendKRC_baseChangeKRC`), so **the base change from `S` to `T` is
injective** (`baseChange_injective_of_definable`, `baseChangeKRC_injective_of_definable`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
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

section Descent

variable {S T : Set M} (hP : ∀ b ∈ T, S.Definable₁ LRV {b})

omit [M ⊨ Axioms.ACVF] in
/-- An element of a set of parameters is definable over it. -/
theorem definable₁_of_mem {A : Set M} {b : M} (hb : b ∈ A) : A.Definable₁ LRV {b} :=
  show A.Definable LRV {z : Fin 1 → M | z 0 = b} from
    (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ hb)

include hP in
omit [M ⊨ Axioms.ACVF] in
/-- The hypothesis passes to the bases with further parameters. -/
theorem params_union (R : Set M) : ∀ b ∈ T ∪ R, (S ∪ R).Definable₁ LRV {b} := by
  rintro b (hb | hb)
  · exact (hP b hb).mono Set.subset_union_left
  · exact definable₁_of_mem (Or.inr hb)

/-- A definable set over `T`, over `S`. -/
def descDefSet {P : Space LRV M} (A : DefSet P T) : DefSet P S :=
  ⟨A.carrier, definable_finite_index_parameter_descent _ A.definable hP⟩

/-- A definable map over `T`, over `S`. -/
def descMap {P Q : Space LRV M} {A : DefSet P T} {B : DefSet Q T} (f : Map A B) :
    Map (descDefSet hP A) (descDefSet hP B) :=
  ⟨f, definable_finite_index_parameter_descent _ f.graph_definable hP⟩

include hP in
theorem namedRadii_desc {n r : ℕ} {t : Fin r → RVInfinity M} {α : Fin n → Gamma M}
    (h : NamedRadii T t α) : NamedRadii S t α :=
  fun i => definable_finite_index_parameter_descent _ (h i) (params_union hP _)

include hP in
theorem properInvariant_desc {n r : ℕ} {A : Set (Mixed M n r)} (hA : ProperInvariant T A) :
    ProperInvariant S A := by
  refine ⟨?_, hA.vfBounded, hA.rvBounded, fun u => ?_⟩
  · have hd : T.Definable LRV ((rawMixedSpace n r).preimage A) := hA.definable
    exact definable_finite_index_parameter_descent _ hd hP
  · obtain ⟨α, hα, hInv⟩ := hA.radii u
    exact ⟨α, namedRadii_desc hP hα, hInv⟩

/-- **Descent of an object**: the same set and form, over `S`. -/
def descObj {n : ℕ} (A : VFObject (M := M) T n) : VFObject (M := M) S n where
  labels := A.labels
  carrier := descDefSet hP A.carrier
  form := descMap hP A.form
  proper := properInvariant_desc hP A.proper
  formCovariant t := by
    obtain ⟨α, hα, hcov⟩ := A.formCovariant t
    exact ⟨α, namedRadii_desc hP hα, hcov⟩
  finiteRV := A.finiteRV

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

section Maps

variable {n m r s : ℕ} {A : DefSet (rawMixedSpace (M := M) n r) T} {B : DefSet (rawMixedSpace (M := M) m s) T}

include hP in
theorem properCovariant_desc {f : Map A B} (h : ProperCovariant f) : ProperCovariant (descMap hP f) := by
  refine ⟨h.sourceVFBounded, h.imageVFBounded, h.sourceRVBounded, h.imageRVBounded, fun u v => ?_⟩
  obtain ⟨α, β, hα, hβ, hαi, hβi, hcov⟩ := h.radii u v
  have hP' : ∀ b ∈ graphFibreBase T u v, (graphFibreBase S u v).Definable₁ LRV {b} :=
    params_union (params_union hP _) _
  exact ⟨α, β, fun i => definable_finite_index_parameter_descent _ (hα i) hP',
    fun i => definable_finite_index_parameter_descent _ (hβ i) hP', hαi, hβi, hcov⟩

include hP in
theorem home_desc {f : Map A B} (h : ProperCovariantHomeomorphism (G := G) f) :
    ProperCovariantHomeomorphism (G := G) (descMap hP f) where
  bijective := h.bijective
  covariant := properCovariant_desc hP h.covariant
  continuous := h.continuous
  inverseCovariant := properCovariant_desc hP h.inverseCovariant
  inverseContinuous := h.inverseContinuous

end Maps

include hP in
theorem vfDim_desc_lt_or_empty {n r d : ℕ} (E : DefSet (rawMixedSpace (M := M) n r) T)
    (h : vfDim (rawRVSpace (M := M) 1) E < d ∨ E.carrier = ∅) :
    vfDim (rawRVSpace (M := M) 1) (descDefSet hP E) < d ∨ (descDefSet hP E).carrier = ∅ := by
  refine h.imp (fun hlt => lt_of_le_of_lt ?_ hlt) id
  refine (vfDim_le_iff _ _ _).mpr ?_
  obtain ⟨k', hk', i, f, hf⟩ := (vfDim_le_iff (rawRVSpace (M := M) 1) E _).mp le_rfl
  exact ⟨k', hk', i, (descMap hP f).toUniv, fun b => hf b⟩

theorem isStep_desc {n : ℕ} {A B : VFObject (M := M) T n} {f : Map A.carrier B.carrier}
    (h : IsStep G A B f) : IsStep G (descObj hP A) (descObj hP B) (descMap hP f) := by
  obtain ⟨homeo, unary, bad, hsub, hsmall, hmeas⟩ := h
  refine ⟨home_desc hP G homeo, ?_, descDefSet hP bad, hsub, vfDim_desc_lt_or_empty hP bad hsmall,
    fun p hp => hmeas p hp⟩
  rcases unary with h0 | ⟨i, hi⟩
  · exact Or.inl h0
  · exact Or.inr ⟨i, hi⟩

theorem factorization_desc {n : ℕ} {A B : VFObject (M := M) T n} {f : Map A.carrier B.carrier}
    (h : ObjectFactorization G A B f) :
    ObjectFactorization G (descObj hP A) (descObj hP B) (descMap hP f) := by
  induction h with
  | id A => exact ObjectFactorization.id _
  | step h => exact ObjectFactorization.step (isStep_desc hP G h)
  | comp _ _ ihf ihg => exact ObjectFactorization.comp ihf ihg

/-- **Descent of a morphism.** -/
def descMorphism {n : ℕ} {A B : VFObject (M := M) T n} (F : Morphism G A B) :
    Morphism G (descObj hP A) (descObj hP B) where
  map := descMap hP F.map
  bijective := F.bijective
  chain := factorization_desc hP G F.chain
  bad := descDefSet hP F.bad
  bad_subset := F.bad_subset
  bad_small := vfDim_desc_lt_or_empty hP F.bad F.bad_small
  measure := F.measure

theorem isomorphic_desc {n : ℕ} {A B : VFObject (M := M) T n} (h : Isomorphic G A B) :
    Isomorphic G (descObj hP A) (descObj hP B) := h.elim fun F => ⟨descMorphism hP G F⟩

variable (hc : CanonicalStructure.IsCanonical (M := M))

theorem desc_product {n m : ℕ} (A : VFObject (M := M) T n) (B : VFObject (M := M) T m) :
    descObj hP (VFObject.product hc A B) = VFObject.product hc (descObj hP A) (descObj hP B) := by
  refine obj_ext rfl (fun _ => Iff.rfl) (fun p hA hB => ?_)
  exact (productForm_value hc A B p.1 p.2 hA).trans
    (productForm_value hc (descObj hP A) (descObj hP B) p.1 p.2 hB).symm

theorem desc_empty (n : ℕ) : descObj hP (emptyObject (S := T) hc n) = emptyObject (S := S) hc n :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ hA _ => False.elim hA)

theorem desc_point : descObj hP (pointObject hc T) = pointObject hc S :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem desc_restrict {n : ℕ} (U : VFObject (M := M) T n) (X : DefSet (rawMixedSpace (M := M) n U.labels) T)
    (hX : X.carrier ⊆ U.carrier.carrier) (hPX : ProperInvariant T X.carrier) :
    descObj hP (restrictObject U X hX hPX) =
      restrictObject (descObj hP U) (descDefSet hP X) hX (properInvariant_desc hP hPX) :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem desc_compl {n : ℕ} (U : VFObject (M := M) T n) (X : DefSet (rawMixedSpace (M := M) n U.labels) T)
    (hPX : ProperInvariant T X.carrier) :
    descObj hP (complObject U X hPX) =
      complObject (descObj hP U) (descDefSet hP X) (properInvariant_desc hP hPX) :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

/-- Descent as an invariant of the presentation. -/
def descInvariant : RingInvariant G hc (pointObject hc T) (KD hc G S) where
  value _ A := cls hc (descObj hP A)
  unit := by
    show cls hc (descObj hP (pointObject hc T)) = 1
    rw [desc_point]
    exact ringClass_one G hc _
  product _ _ A B := by
    show cls hc (descObj hP (VFObject.product hc A B)) = _
    rw [desc_product hP hc]
    exact ringClass_product G hc _ _ _
  iso _ A B h := ringClass_iso G hc _ (isomorphic_desc hP G h)
  empty k := by
    show cls hc (descObj hP (emptyObject (S := T) hc k)) = 0
    rw [desc_empty hP hc]
    exact ringClass_empty G hc _ k
  scissor k U X hX hPX := by
    show cls hc (descObj hP (restrictObject U X hX hPX)) + cls hc (descObj hP (complObject U X hPX)) = _
    rw [desc_restrict hP, desc_compl hP]
    exact ringClass_scissor G hc _ _ _ _ _

/-- **Descent** `K μ_Γ VF^⋄[*](T) → K μ_Γ VF^⋄[*](S)`, when every element of `T` is definable
over `S`. -/
def descend : KD hc G T →+* KD hc G S :=
  DiamondIntegral.Section7.DiamondRing.lift (descInvariant hP G hc)

theorem descend_cls {n : ℕ} (A : VFObject (M := M) T n) :
    descend hP G hc (cls hc A) = cls hc (descObj hP A) :=
  lift_ringClass _ A

variable (hST : S ⊆ T)

theorem desc_ext {n : ℕ} (A : VFObject (M := M) S n) : descObj hP (extObj hST A) = A :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

/-- **Descent is a retraction of the base change.** -/
theorem descend_baseChange (x : KD hc G S) : descend hP G hc (baseChange hc G hST x) = x := by
  have h : (descend hP G hc).comp (baseChange hc G hST) = RingHom.id _ := by
    apply hom_ext
    intro k A
    show descend hP G hc (baseChange hc G hST (cls hc A)) = cls hc A
    rw [baseChange_cls, descend_cls, desc_ext]
  exact congrFun (congrArg DFunLike.coe h) x

include hP in
/-- **The base change to a base with the same definable closure is injective.** -/
theorem baseChange_injective_of_definable : Function.Injective (baseChange hc G hST) :=
  Function.LeftInverse.injective (descend_baseChange hP G hc hST)

include hST in
theorem descend_uD : descend hP G hc (uD hc G T) = uD hc G S := by
  rw [← baseChange_uD hc G hST, descend_baseChange]

/-- Descent on `KRC^⋄`. -/
def descendKRC : KRCD hc G T →+* KRCD hc G S :=
  Dehom.lift _ ((toKRC hc G S).comp (descend hP G hc)) (by
    rw [RingHom.comp_apply, descend_uD hP G hc hST]; exact dehom_u _)

theorem descendKRC_baseChangeKRC (x : KRCD hc G S) :
    descendKRC hP G hc hST (baseChangeKRC hc G hST x) = x := by
  obtain ⟨y, rfl⟩ := dehom_surjective _ x
  show toKRC hc G S (descend hP G hc (baseChange hc G hST y)) = toKRC hc G S y
  rw [descend_baseChange]

include hP in
/-- **The base change of `KRC^⋄` to a base with the same definable closure is injective.** -/
theorem baseChangeKRC_injective_of_definable : Function.Injective (baseChangeKRC hc G hST) :=
  Function.LeftInverse.injective (descendKRC_baseChangeKRC hP G hc hST)

end Descent

end FourierSection2.Bounded
