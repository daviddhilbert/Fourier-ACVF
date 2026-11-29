import IntegrationSection6.VFParameterCoefficientBases
import IntegrationSection6.SmallGammaDefinableClosure
import Integration7.GammaNamedCodeContexts

/-!
# The setting of the paper

The paper works in a sufficiently saturated model `𝔊` of `ACVF(0, 0)` in the language
`L_RV`, over a small substructure `S` that is `(VF, Γ)`-generated and whose value group
`Γ(S)` is nontrivial. For `a` in `VF` and `Γ` the base `S⟨a⟩` satisfies the same
hypotheses (Convention 2.7).

This file packages these hypotheses in the form in which the Gamma-named results of the
pinned `integration_in_acvf` are stated (`Integration7.GammaNamedSection7Results`):

* `M` is a one-sorted encoding of `L_RV` with the corrected language of the pinned
  `special_transformations` (the RV inversion is a symbol; see its `LANGUAGE-ERRATA.md`), with its
  canonical totalization `hc`;
* `C : BaseContext M` records `ACVF(0,0)`, the cardinal `κ`, saturation and strong
  homogeneity, the small real base `C.base` and two base elements with distinct values;
* `Ξ` is the set of `Γ`-points of the base, small;
* the base `S = ⟨C.base, Ξ⟩` is `(VF, Γ)`-generated (`VFGammaGeneratedBase`);
* `γ ∈ Ξ` with `1 < γ` names a nontrivial value of the base (Mathlib's multiplicative
  order reverses the paper's additive order, so this is a value `≠ 0`).

`Setting.extendVF` and `Setting.extendGamma` are the bases `S⟨a⟩` of Convention 2.7, for a
tuple `a` of elements of `VF` and of `Γ`, respectively: the definable closure of `S` and `a`.
They are again settings, so every construction of the paper can be carried out over `S⟨a⟩`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5
open IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- **The standing hypotheses of the paper.** The base `S` is
`gammaNamedBase C Ξ = ⟨C.base, Ξ⟩`. -/
structure Setting (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] where
  /-- The canonical totalization of the one-sorted encoding of `L_RV`. -/
  hc : CanonicalStructure.IsCanonical (M := M)
  /-- The saturated model of `ACVF(0,0)` and the small real base. -/
  C : BaseContext M
  /-- The `Γ`-points of the base. -/
  Ξ : Set (Values.Gamma (M := M))
  hΞ : Cardinal.mk Ξ < C.κ
  /-- The base `S = ⟨C.base, Ξ⟩` is `(VF, Γ)`-generated. -/
  generated : VFGammaGeneratedBase (gammaNamedBase C Ξ)
  /-- A named nontrivial value of the base. -/
  γ : Values.Gamma (M := M)
  hγ : γ ∈ Ξ
  hγ1 : 1 < γ

namespace Setting

/-- The base `S` of the setting, as a pair of real elements and `Γ`-points. -/
abbrev base (S : Setting M) : Base (M := M) := gammaNamedBase S.C S.Ξ

theorem base_real (S : Setting M) : S.base.real = (S.C.base : Set M) := rfl

theorem base_gamma (S : Setting M) : S.base.gamma = S.Ξ := rfl

/-- The base is equal to its definable closure (Convention 2.7: substructures are
definably closed). -/
theorem closureBase_base (S : Setting M) : closureBase S.base = S.base := by
  obtain ⟨A, G, _, _, _, hgen⟩ := S.generated
  show closureBase (gammaNamedBase S.C S.Ξ) = gammaNamedBase S.C S.Ξ
  rw [← hgen, closureBase_idempotent]

/-- The value group of the base is nontrivial: `Γ(S)` contains a value `γ ≠ 0`. -/
theorem gamma_nontrivial (S : Setting M) : ∃ δ ∈ S.base.gamma, δ ≠ 1 :=
  ⟨S.γ, S.hγ, ne_of_gt S.hγ1⟩

/-! ### The real part of a definable closure is a substructure -/

/-- The real part of the definable closure of a base is closed under the function
symbols of `L_RV`. For a correctly sorted application this is
`definableClosureAtBase_function_symbol`; an ill-sorted application has the value `0` of
the result sort under the canonical totalization, and that value is `∅`-definable. -/
theorem closureBase_real_fun_mem (hc : CanonicalStructure.IsCanonical (M := M))
    (B : Base (M := M)) {k : ℕ} (f : Fn k) (xs : Fin k → M)
    (hxs : ∀ i, xs i ∈ (closureBase B).real) :
    Structure.funMap (L := LRV) f xs ∈ (closureBase B).real := by
  by_cases hs : ∀ i, sortEval (Fn.argSort f i) (xs i)
  · refine ⟨Fn.resSort f, definableClosureAtBase_function_symbol B f xs hs (fun i => ?_)⟩
    obtain ⟨σ, hσ⟩ := hxs i
    have he : σ = Fn.argSort f i :=
      CanonicalStructure.sort_unique hM (hσ.proper (xs i) (Set.mem_singleton _)) (hs i)
    exact he ▸ hσ
  · rw [hc.1 f xs hs]
    cases h : Fn.resSort f with
    | vf =>
      exact ⟨Fn.resSort (Fn.vfZero : Fn 0), definableClosureAtBase_function_symbol B Fn.vfZero
        (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)⟩
    | rv =>
      exact ⟨Fn.resSort (Fn.rvZero : Fn 0), definableClosureAtBase_function_symbol B Fn.rvZero
        (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)⟩

/-- The real part of the definable closure of a base, as an `L_RV`-substructure. -/
def closureBaseSubstructure (hc : CanonicalStructure.IsCanonical (M := M))
    (B : Base (M := M)) : LRV.Substructure M where
  carrier := (closureBase B).real
  fun_mem := fun f xs hxs => closureBase_real_fun_mem hc B f xs hxs

/-! ### The bases `S⟨a⟩` -/

/-- The base generated by `S` and a set `X` of real elements and a set `D` of `Γ`-points. -/
abbrev extendedBase (S : Setting M) (X : Set M) (D : Set (Values.Gamma (M := M))) :
    Base (M := M) :=
  closureBase ⟨S.base.real ∪ X, S.base.gamma ∪ D⟩

theorem base_le_extendedBase (S : Setting M) (X : Set M) (D : Set (Values.Gamma (M := M))) :
    S.base.real ⊆ (S.extendedBase X D).real ∧ S.base.gamma ⊆ (S.extendedBase X D).gamma :=
  ⟨fun _ h => (subset_closureBase _).1 (Or.inl h), fun _ h => (subset_closureBase _).2 (Or.inl h)⟩

theorem extendedBase_contains (S : Setting M) (X : Set M) (D : Set (Values.Gamma (M := M))) :
    X ⊆ (S.extendedBase X D).real ∧ D ⊆ (S.extendedBase X D).gamma :=
  ⟨fun _ h => (subset_closureBase _).1 (Or.inr h), fun _ h => (subset_closureBase _).2 (Or.inr h)⟩

/-- Adding VF points and `Γ`-points to a `(VF, Γ)`-generated base and closing gives a
`(VF, Γ)`-generated base. -/
theorem extendedBase_generated (S : Setting M) (X : Set M) (hX : ∀ x ∈ X, iVF x)
    (D : Set (Values.Gamma (M := M))) : VFGammaGeneratedBase (S.extendedBase X D) := by
  obtain ⟨A, G, hAB, hGB, hA, hgen⟩ := S.generated
  let E : Base (M := M) := ⟨A ∪ X, G ∪ D⟩
  let F : Base (M := M) := ⟨S.base.real ∪ X, S.base.gamma ∪ D⟩
  have hBE := closureBase_mono (B := (⟨A, G⟩ : Base (M := M))) (C := E)
    Set.subset_union_left Set.subset_union_left
  rw [hgen] at hBE
  have hFEreal : F.real ⊆ (closureBase E).real := by
    rintro x (hx | hx)
    · exact hBE.1 hx
    · exact (subset_closureBase E).1 (Or.inr hx)
  have hFEgamma : F.gamma ⊆ (closureBase E).gamma := by
    rintro x (hx | hx)
    · exact hBE.2 hx
    · exact (subset_closureBase E).2 (Or.inr hx)
  have hback := closureBase_mono hFEreal hFEgamma
  rw [closureBase_idempotent] at hback
  have hforward := closureBase_mono (B := E) (C := F)
    (Set.union_subset (hAB.trans Set.subset_union_left) Set.subset_union_right)
    (Set.union_subset (hGB.trans Set.subset_union_left) Set.subset_union_right)
  have he : closureBase E = closureBase F :=
    gammaBase_eq_of_components (Set.Subset.antisymm hforward.1 hback.1)
      (Set.Subset.antisymm hforward.2 hback.2)
  refine ⟨A ∪ X, G ∪ D, ?_, ?_, ?_, he⟩
  · exact (Set.union_subset (hAB.trans Set.subset_union_left) Set.subset_union_right).trans
      (subset_closureBase F).1
  · exact (Set.union_subset (hGB.trans Set.subset_union_left) Set.subset_union_right).trans
      (subset_closureBase F).2
  · rintro x (hx | hx)
    · exact hA x hx
    · exact hX x hx

/-- **The base `S⟨X, D⟩` as a setting**, for small sets `X` of VF points and `D` of
`Γ`-points. The model, its saturation and homogeneity, and `κ` are those of `S`. -/
def extend (S : Setting M) (X : Set M) (hX : ∀ x ∈ X, iVF x) (hXs : Cardinal.mk X < S.C.κ)
    (D : Set (Values.Gamma (M := M))) (hDs : Cardinal.mk D < S.C.κ) : Setting M where
  hc := S.hc
  C :=
    { model00 := S.C.model00
      κ := S.C.κ
      uncountable := S.C.uncountable
      saturated := S.C.saturated
      homogeneous := S.C.homogeneous
      base := closureBaseSubstructure S.hc ⟨S.base.real ∪ X, S.base.gamma ∪ D⟩
      small := closureBase_real_small S.C.uncountable _
        ((Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt S.C.uncountable.le S.C.small hXs))
        ((Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt S.C.uncountable.le S.hΞ hDs))
      nontrivial_values := by
        obtain ⟨a, b, ha, hb, ha0, hb0, hab⟩ := S.C.nontrivial_values
        exact ⟨⟨a.val, (S.base_le_extendedBase X D).1 a.property⟩,
          ⟨b.val, (S.base_le_extendedBase X D).1 b.property⟩, ha, hb, ha0, hb0, hab⟩ }
  Ξ := (S.extendedBase X D).gamma
  hΞ := closureBase_gamma_small S.C.uncountable _
    ((Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt S.C.uncountable.le S.C.small hXs))
    ((Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt S.C.uncountable.le S.hΞ hDs))
  generated := S.extendedBase_generated X hX D
  γ := S.γ
  hγ := (S.base_le_extendedBase X D).2 S.hγ
  hγ1 := S.hγ1

theorem extend_base (S : Setting M) (X : Set M) (hX : ∀ x ∈ X, iVF x)
    (hXs : Cardinal.mk X < S.C.κ) (D : Set (Values.Gamma (M := M)))
    (hDs : Cardinal.mk D < S.C.κ) :
    (S.extend X hX hXs D hDs).base = S.extendedBase X D := rfl

theorem finite_small (S : Setting M) {α : Type} [Finite α] {β : Type} (f : α → β) :
    Cardinal.mk (Set.range f) < S.C.κ :=
  (Cardinal.lt_aleph0_of_finite _).trans S.C.uncountable

/-- **`S⟨a⟩` for a tuple `a` of elements of `VF`** (Convention 2.7). -/
def extendVF (S : Setting M) {p : ℕ} (a : Fin p → VF (M := M)) : Setting M :=
  S.extend (Set.range fun j => (a j).val) (by rintro z ⟨j, rfl⟩; exact (a j).property)
    (S.finite_small _) ∅ (by simpa using Cardinal.aleph0_pos.trans S.C.uncountable)

/-- **`S⟨δ⟩` for a tuple `δ` of elements of `Γ`** (Convention 2.7). -/
def extendGamma (S : Setting M) {p : ℕ} (δ : Fin p → Values.Gamma (M := M)) : Setting M :=
  S.extend ∅ (by simp) (by simpa using Cardinal.aleph0_pos.trans S.C.uncountable) (Set.range δ) (S.finite_small _)

/-- `S⟨a⟩` agrees with the coefficient base `dcl(S, a)` used in `integration_in_acvf`. -/
theorem extendVF_base (S : Setting M) {p : ℕ} (a : Fin p → VF (M := M)) :
    (S.extendVF a).base = vfParameterCoefficientBase S.base a := by
  change closureBase _ = closureBase _
  simp

theorem base_le_extendVF (S : Setting M) {p : ℕ} (a : Fin p → VF (M := M)) :
    S.base.real ⊆ (S.extendVF a).base.real ∧ S.base.gamma ⊆ (S.extendVF a).base.gamma :=
  S.base_le_extendedBase _ _

theorem extendVF_contains (S : Setting M) {p : ℕ} (a : Fin p → VF (M := M)) (j : Fin p) :
    (a j).val ∈ (S.extendVF a).base.real :=
  (S.extendedBase_contains _ _).1 ⟨j, rfl⟩

theorem extendGamma_contains (S : Setting M) {p : ℕ} (δ : Fin p → Values.Gamma (M := M))
    (j : Fin p) : δ j ∈ (S.extendGamma δ).base.gamma :=
  (S.extendedBase_contains _ _).2 ⟨j, rfl⟩

end Setting

end FourierSection2
