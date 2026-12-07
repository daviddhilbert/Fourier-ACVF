import FourierSection5.QuestionCUniform
import Section4.FullDimension
import Section8.UniformBalls
import «section 6».RVCoordinateBundles

/-! Definability of the parameters at which a fibre has smaller VF dimension. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open SpecialTransformations.Section8 (rawOpenBall rawOpenBall_self mem_rawOpenBall_iff
  vfRawUniverse vfRawUniverse_definable)

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {l k r : ℕ}

omit [M ⊨ Axioms.ACVF] in
private theorem rawBallAt_definable (A : Set M) {ι : Type} (c d x : ι) :
    A.Definable LRV {z : ι → M | z x ∈ rawOpenBall (z c) (z d)} := by
  let i : Fin 3 → ι := ![c, d, x]
  convert (OpenBallCodes.membership_raw_definable A).preimage_comp i using 1
  ext z
  have hinit : Fin.init (z ∘ i) = ![z c, z d] := by
    funext j
    fin_cases j <;> rfl
  change z x ∈ rawOpenBall (z c) (z d) ↔ (z ∘ i) (Fin.last 2) ∈
    OpenBallCodes.rawBall (Fin.init (z ∘ i))
  rw [hinit]
  rfl

private theorem fibre_polydisc_definable (S : Setting M)
    (B : DefSet (rawMixedSpace (M := M) (l + k) r) (S.C.base : Set M)) :
    (S.C.base : Set M).Definable LRV (vfValues '' {a : Fin l → VF M |
      ∃ t : Fin r → RVInfinity M,
        ∃ D : ValuedPolydisc (Valued.v : Valuation (VF M) (ModelValueGroup M)) k,
          ∀ x ∈ D.carrier, (x, t) ∈ (Bounded.fibreSet B a).carrier}) := by
  let A : Set M := S.C.base
  let I := (Fin k ⊕ Fin k) ⊕ Fin r
  let Outer := Fin l ⊕ I
  let centre (i : Fin k) : Outer := .inr (.inl (.inl i))
  let radius (i : Fin k) : Outer := .inr (.inl (.inr i))
  let label (j : Fin r) : Outer := .inr (.inr j)
  let coord : Fin (l + k) ⊕ Fin r → Outer ⊕ Fin k :=
    Sum.elim (Fin.addCases (fun i => .inl (.inl i)) Sum.inr) (fun j => .inl (label j))
  have hLabels : A.Definable LRV {w : Outer → M | w ∘ label ∈ (rawRVSpace r).domain} :=
    ((rawRVSpace (M := M) r).domain_definable.mono (Set.empty_subset A)).preimage_comp label
  have hValid : A.Definable LRV {w : Outer → M |
      ∀ i, w (centre i) ∈ rawOpenBall (w (centre i)) (w (radius i))} := by
    convert Set.definable_iInter_of_finite (fun i : Fin k =>
      rawBallAt_definable A (centre i) (radius i) (centre i)) using 1
    ext w
    simp
  have hBall : A.Definable LRV {w : Outer ⊕ Fin k → M |
      ∀ i, w (.inr i) ∈ rawOpenBall (w (.inl (centre i))) (w (.inl (radius i)))} := by
    convert Set.definable_iInter_of_finite (fun i : Fin k =>
      rawBallAt_definable A (Sum.inl (centre i)) (Sum.inl (radius i)) (Sum.inr i)) using 1
    ext w
    simp
  have hInside := (hBall.compl.union (B.definable.preimage_comp coord)).forall_of_finite
  change A.Definable LRV _
  convert (vfRawUniverse_definable A l).inter
    ((hLabels.inter hValid).inter hInside).exists_of_finite using 1
  ext v
  have hcoord (a : Fin l → VF M) (w : I → M) (x : Fin k → VF M)
      (t : Fin r → RVInfinity M) (ht : ∀ j, (t j).val = w (.inr j)) :
      Sum.elim (Sum.elim (vfValues a) w) (vfValues x) ∘ coord =
        mixedValues ((Fin.append a x, t) : Mixed M (l + k) r) := by
    funext i
    cases i with
    | inl i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [coord, mixedValues, vfValues]
      · simp [coord, mixedValues, vfValues]
    | inr i => exact (ht i).symm
  constructor
  · rintro ⟨a, ⟨t, D, hD⟩, rfl⟩
    let w : I → M := Sum.elim (Sum.elim (vfValues D.centre) (vfValues D.step)) (rvValues t)
    let u := Sum.elim (vfValues a) w
    refine ⟨fun i => (a i).property, w, ⟨⟨⟨t, rfl⟩, ?_⟩, ?_⟩⟩
    · intro i
      exact rawOpenBall_self Valued.v modelValued_compatible (D.centre i).property (D.step i).property
        (fun h => D.step_ne_zero i (Subtype.ext h))
    · intro raw
      by_cases hraw : ∀ i, raw i ∈ rawOpenBall (u (centre i)) (u (radius i))
      · refine Or.inr ?_
        let x : Fin k → VF M := fun i => ⟨raw i, (hraw i).2.1⟩
        have hx : x ∈ D.carrier := fun i =>
          (mem_rawOpenBall_iff Valued.v modelValued_compatible _ _ _ (D.step_ne_zero i)).mp (hraw i)
        change Sum.elim (Sum.elim (vfValues a) w) (vfValues x) ∘ coord ∈
          (rawMixedSpace (M := M) (l + k) r).preimage B.carrier
        rw [hcoord a w x t (fun _ => rfl)]
        exact (mixedValues_mem_preimage_iff B _).mpr (hD x hx)
      · exact Or.inl hraw
  · rintro ⟨hv, w, ⟨⟨⟨t, ht⟩, hvalid⟩, hinside⟩⟩
    let a : Fin l → VF M := fun i => ⟨v i, hv i⟩
    let u := Sum.elim v w
    let c : Fin k → VF M := fun i => ⟨u (centre i), (hvalid i).1.1 0⟩
    let d : Fin k → VF M := fun i => ⟨u (radius i), (hvalid i).1.1 1⟩
    have hd (i : Fin k) : d i ≠ 0 := fun h => (hvalid i).1.2 (congrArg Subtype.val h)
    refine ⟨a, ⟨t, ⟨c, d, hd⟩, ?_⟩, rfl⟩
    intro x hx
    have hball : ∀ i, (x i).val ∈ rawOpenBall (u (centre i)) (u (radius i)) := fun i =>
      (mem_rawOpenBall_iff Valued.v modelValued_compatible _ _ _ (hd i)).mpr (hx i)
    have hmem := (hinside (vfValues x)).resolve_left (fun hn => hn hball)
    change Sum.elim (Sum.elim (vfValues a) w) (vfValues x) ∘ coord ∈
      (rawMixedSpace (M := M) (l + k) r).preimage B.carrier at hmem
    rw [hcoord a w x t (fun j => congrFun ht j)] at hmem
    exact (mixedValues_mem_preimage_iff B _).mp hmem

private theorem small_iff_no_polydisc (S : Setting M) {A : Set M} (hA : Cardinal.mk A < S.C.κ)
    (B : DefSet (rawMixedSpace (M := M) k r) A) :
    (vfDim (rawRVSpace (M := M) 1) B < k ∨ B.carrier = ∅) ↔
      ¬ ∃ t : Fin r → RVInfinity M,
        ∃ D : ValuedPolydisc (Valued.v : Valuation (VF M) (ModelValueGroup M)) k,
          ∀ x ∈ D.carrier, (x, t) ∈ B.carrier := by
  by_cases hn : B.carrier.Nonempty
  · rw [or_iff_left hn.ne_empty, ← lemma_4_6 S.hc S.C.saturated hA _ (rawRVSpace_rvCoded 1)
      modelValued_compatible _ hn]
    exact ⟨Nat.ne_of_lt, fun h => lt_of_le_of_ne (vfDim_le_arity _ _) h⟩
  · have hE := Set.not_nonempty_iff_eq_empty.mp hn
    simp only [hE, Set.mem_empty_iff_false, or_true, true_iff]
    rintro ⟨t, D, hD⟩
    apply hD D.centre
    intro i
    rw [sub_self, map_zero]
    exact pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr (D.step_ne_zero i))

/-- The parameters at which the fibre can be an exceptional set of a measured step form a
definable set. In degree zero this is the locus of empty fibres. -/
theorem fibre_small_definable (S : Setting M)
    (B : DefSet (rawMixedSpace (M := M) (l + k) r) (S.C.base : Set M)) :
    (S.C.base : Set M).Definable LRV (vfValues '' {a : Fin l → VF M |
      vfDim (rawRVSpace (M := M) 1) (Bounded.fibreSet B a) < k ∨
        (Bounded.fibreSet B a).carrier = ∅}) := by
  convert (vfRawUniverse_definable (S.C.base : Set M) l).inter
    (fibre_polydisc_definable S B).compl using 1
  have hIff (a : Fin l → VF M) :=
    small_iff_no_polydisc S (Bounded.adjoinPt_small a S.C.uncountable S.C.small) (Bounded.fibreSet B a)
  ext v
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i => (a i).property, ?_⟩
    rintro ⟨b, hb, he⟩
    exact (hIff a).mp ha (vfValues_injective he ▸ hb)
  · rintro ⟨hv, h⟩
    let a : Fin l → VF M := fun i => ⟨v i, hv i⟩
    exact ⟨a, (hIff a).mpr (fun ha => h ⟨a, ha, rfl⟩), rfl⟩

/-- The small-fibre locus is definable for a family given by raw tuple codes, with dimensions
computed over the parameter settings. -/
theorem fibre_small_raw_definable (S : Setting M) (R : Set (Fin l ⊕ (Fin k ⊕ Fin r) → M))
    (hR : (S.C.base : Set M).Definable LRV R)
    (B : ∀ a : Fin l → VF M, DefSet (rawMixedSpace (M := M) k r) ((ext0 S a).C.base : Set M))
    (hB : ∀ a (p : Mixed M k r),
      p ∈ (B a).carrier ↔ Sum.elim (vfValues a) (mixedValues p) ∈ R) :
    (S.C.base : Set M).Definable LRV (vfValues '' {a : Fin l → VF M |
      vfDim (rawRVSpace (M := M) 1) (B a) < k ∨ (B a).carrier = ∅}) := by
  let join : Fin l ⊕ (Fin k ⊕ Fin r) → Fin (l + k) ⊕ Fin r :=
    Sum.elim (Sum.inl ∘ Fin.castAdd k) (Sum.elim (Sum.inl ∘ Fin.natAdd l) Sum.inr)
  let D : DefSet (rawMixedSpace (M := M) (l + k) r) (S.C.base : Set M) :=
    ⟨{p | mixedValues p ∘ join ∈ R},
      mixedValues_preimage_definable _ (hR.preimage_comp join)⟩
  have he (a : Fin l → VF M) : (Bounded.fibreSet D a).carrier = (B a).carrier := by
    ext p
    have hc : mixedValues ((Fin.append a p.1, p.2) : Mixed M (l + k) r) ∘ join =
        Sum.elim (vfValues a) (mixedValues p) := by
      funext i
      rcases i with i | (i | i) <;> simp [join, mixedValues, vfValues]
    change mixedValues ((Fin.append a p.1, p.2) : Mixed M (l + k) r) ∘ join ∈ R ↔ _
    rw [hc]
    exact (hB a p).symm
  convert fibre_small_definable S D using 2
  ext a
  change (vfDim (rawRVSpace (M := M) 1) (B a) < k ∨ (B a).carrier = ∅) ↔
    (vfDim (rawRVSpace (M := M) 1) (Bounded.fibreSet D a) < k ∨ (Bounded.fibreSet D a).carrier = ∅)
  rw [small_iff_no_polydisc S (show Cardinal.mk ((ext0 S a).C.base : Set M) < S.C.κ from
        (ext0 S a).C.small) (B a),
    small_iff_no_polydisc S (Bounded.adjoinPt_small a S.C.uncountable S.C.small) (Bounded.fibreSet D a), he a]

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.fibre_small_definable
#print axioms FourierSection5.Bdd.fibre_small_raw_definable
