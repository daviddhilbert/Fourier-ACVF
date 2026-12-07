import FourierSection5.PropertyFAgreement
import FourierSection5.BoundedGenericDefs
import FourierSection2.BoundedRegularize
import Section3.TupleCompactness

/-!
# Section 5 over `KRC^⋄`: property (F)

Saturation gives a finite definable cover of the pairs of representatives that must agree at a
zero. Quantifying over those pairs gives a definable locus on which the function vanishes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section8
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd.PropertyFProof

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem ooPairs_definable (S : Setting M) :
    (Base S).Definable LRV (vfValues '' {p : Pt M 2 | p 0 - p 1 ∈ ooSet}) := by
  let idx : Fin 1 ⊕ Fin 1 → Fin 2 := Sum.elim (fun _ => 1) (fun _ => 0)
  let D := Bounded.closedDiscSet (1 : Gamma M)
  have hD : (Base S).Definable LRV (vfValues '' D) :=
    Bounded.closedDiscSet_definable (Bounded.gammaNamed_one S.hc (Base S))
  have h := (vfRawUniverse_definable (Base S) 2).inter
    ((hD.preimage_map (Bounded.subCodes_definable (Base S))).preimage_comp idx)
  have hsub (p : Pt M 2) : Bounded.subCodes (vfValues p ∘ idx) =
      vfValues (fun _ : Fin 1 => p 0 - p 1) := rfl
  convert h using 1
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun i => (p i).property, ?_⟩
    change Bounded.subCodes (vfValues p ∘ idx) ∈ vfValues '' D
    rw [hsub]
    exact Set.mem_image_of_mem _ hp
  · rintro ⟨hz, hd⟩
    let p : Pt M 2 := fun i => ⟨z i, hz i⟩
    change Bounded.subCodes (vfValues p ∘ idx) ∈ vfValues '' D at hd
    rw [hsub] at hd
    obtain ⟨q, hq, he⟩ := hd
    have hq' := vfValues_injective he
    subst q
    exact ⟨p, hq, rfl⟩

theorem forall_append_on_locus (S : Setting M) {n m : ℕ}
    (D : Set (Pt M m)) (hD : (Base S).Definable LRV (vfValues '' D))
    (P : Pt M (n + m) → Prop) (hP : ∀ w, P w → OnLocus S w P)
    (x : Pt M n) (hx : ∀ z ∈ D, P (Fin.append x z)) :
    OnLocus S x (fun y => ∀ z ∈ D, P (Fin.append y z)) := by
  let A := Bounded.adjoinPt (Base S) x
  let fibre : Set (Fin (n + m) → M) :=
    {w | (∀ i : Fin n, w (Fin.castAdd m i) = (x i).val) ∧ w ∘ Fin.natAdd n ∈ vfValues '' D}
  have hA : Base S ⊆ A := Set.subset_union_left
  have hfibre : A.Definable LRV fibre := by
    apply Set.Definable.inter _ ((hD.mono hA).preimage_comp (Fin.natAdd n))
    change A.Definable LRV {w : Fin (n + m) → M | ∀ i : Fin n, w (Fin.castAdd m i) = (x i).val}
    rw [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite (fun i => (Set.DefinableFun.proj LRV).ofPred_eq
      (LRV.definableFun_const _ (Or.inr (Set.mem_range_self i) : (x i).val ∈ A)))
  let cover : Set (Set (Fin (n + m) → M)) :=
    {c | ∃ V : Set (Pt M (n + m)), (Base S).Definable LRV (vfValues '' V) ∧
      (∀ w ∈ V, P w) ∧ c = vfValues '' V}
  have hcover : ∀ c ∈ cover, (Base S).Definable LRV c := by
    rintro c ⟨V, hV, _, rfl⟩
    exact hV
  have happend (y : Pt M n) (z : Pt M m) :
      vfValues (Fin.append y z) = Fin.append (vfValues y) (vfValues z) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [vfValues, Fin.append_left, Fin.append_right]
  have hmem (z : Pt M m) (hz : z ∈ D) : vfValues (Fin.append x z) ∈ fibre := by
    rw [happend]
    exact ⟨fun i => Fin.append_left _ _ i, ⟨z, hz, funext (fun i => (Fin.append_right _ _ i).symm)⟩⟩
  have hcov : ∀ w ∈ fibre, ∃ c ∈ cover, w ∈ c := by
    rintro w ⟨hhead, z, hz, htail⟩
    have hw : vfValues (Fin.append x z) = w := by
      rw [happend]
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact (hhead j).symm
      · rw [Fin.append_right]
        exact congrFun htail j
    obtain ⟨V, hV, hpoint, hVP⟩ := hP _ (hx z hz)
    exact ⟨vfValues '' V, ⟨V, hV, hVP, rfl⟩, ⟨_, hpoint, hw⟩⟩
  obtain ⟨C₀, hfin, hsub, hcov₀⟩ := S.C.saturated.definable_finite_subcover_tuple A
    (Bounded.adjoinPt_small x S.C.uncountable S.C.small) fibre hfibre cover
    (fun c hc => (hcover c hc).mono hA) hcov
  let C : Set (Fin (n + m) → M) := ⋃ c : C₀, c.val
  let : Finite C₀ := hfin.to_subtype
  have hC : (Base S).Definable LRV C := Set.definable_iUnion_of_finite (fun c : C₀ => hcover _ (hsub c.property))
  let idx : Fin (n + m) → Fin n ⊕ Fin m := Fin.addCases Sum.inl Sum.inr
  let Q := ((fun w : Fin n ⊕ Fin m → M => w ∘ Sum.inr) ⁻¹' (vfValues '' D))ᶜ ∪
    ((fun w : Fin n ⊕ Fin m → M => w ∘ idx) ⁻¹' C)
  have hQ : (Base S).Definable LRV Q := (hD.preimage_comp Sum.inr).compl.union (hC.preimage_comp idx)
  let B := forallRawParameterLocus Q
  have hB : (Base S).Definable LRV B := forallRawParameterLocus_definable Q hQ
  have hB_at (y : Pt M n) : vfValues y ∈ B ↔ ∀ z ∈ D, vfValues (Fin.append y z) ∈ C := by
    have hrow (u : Fin n → M) (v : Fin m → M) : Sum.elim u v ∘ idx = Fin.append u v := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [idx, Function.comp_apply, Fin.addCases_left, Fin.addCases_right,
          Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right]
    change (∀ v : Fin m → M, v ∉ vfValues '' D ∨ Sum.elim (vfValues y) v ∘ idx ∈ C) ↔ _
    simp only [hrow, happend]
    constructor
    · intro h z hz
      exact (h (vfValues z)).resolve_left (not_not.mpr (Set.mem_image_of_mem _ hz))
    · intro h v
      by_cases hv : v ∈ vfValues '' D
      · obtain ⟨z, hz, rfl⟩ := hv
        exact Or.inr (h z hz)
      · exact Or.inl hv
  refine ⟨{y | vfValues y ∈ B}, ?_, (hB_at _).mpr (fun z hz => ?_), ?_⟩
  · change (Base S).Definable LRV (vfValues '' (vfValues ⁻¹' B))
    rw [Set.image_preimage_eq_inter_range, ← Set.image_univ]
    exact hB.inter (univ_definable (Base S) n)
  · obtain ⟨c, hc, hpoint⟩ := hcov₀ _ (hmem z hz)
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hpoint⟩
  · intro y hy z hz
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp ((hB_at y).mp hy z hz)
    obtain ⟨V, _, hVP, he⟩ := hsub c.property
    rw [he] at hc
    obtain ⟨w, hw, hw'⟩ := hc
    simpa only [vfValues_injective hw'] using hVP w hw

end FourierSection5.Bdd.PropertyFProof

namespace FourierSection5.Bdd

open PropertyFProof

/-- The zero set of an integrable function is a union of sets definable over its setting. -/
theorem propertyF_holds {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] : PropertyF M := by
  intro U n f x hx
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective (irepO U n) f
  let D : Set (Pt M 2) := {p | p 0 - p 1 ∈ ooSet}
  have h := (valueKCC_mk_eq_zero_iff F x).mp hx
  obtain ⟨V, hV, hxV, hzero⟩ := forall_append_on_locus U D (ooPairs_definable U)
    (AgreeAt F.1) (agreeAt_on_locus F.1) x h
  exact ⟨V, hV, hxV, fun y hy => (valueKCC_mk_eq_zero_iff F y).mpr (hzero y hy)⟩

end FourierSection5.Bdd
