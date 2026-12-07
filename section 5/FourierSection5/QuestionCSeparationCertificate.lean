import FourierSection5.QuestionCSeparationProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Filter Topology FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section8
open SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4 RVMeasuredCharts
open DiamondIntegral.Section7

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The generator of the degree-one residue point. -/
abbrev annularPointGenerator (B : Base (M := M)) : RVBoundedRing.Generator B :=
  ⟨1, RVBoundedCharts.ofRES (RESFibreObjects.point B)⟩

/-- The generator of the degree-one residue torus. -/
abbrev annularTorusGenerator (B : Base (M := M)) : RVBoundedRing.Generator B :=
  ⟨1, RVBoundedCharts.ofRES (RESFibreObjects.torus B)⟩

/-- The generator of a degree-zero point with the given named weight. -/
abbrev annularWeightGenerator (B : Base (M := M)) {γ : Values.Gamma (M := M)}
    (hγ : GammaDefinableClosureAtBase B γ) : RVBoundedRing.Generator B :=
  ⟨0, RVBoundedCharts.ofRES (weightedRESUnit B γ hγ)⟩

/-- Restriction of the free chart ring to the indicated set of generators. -/
abbrev annularChartRestriction {B : Base (M := M)} (S : Finset (RVBoundedRing.Generator B)) :
    AnnularFreeRing B →+* FreeCommRing S :=
  @FreeCommRing.restriction (RVBoundedRing.Generator B)
    (↑S : Set (RVBoundedRing.Generator B)) (Classical.decPred _)

/-- A collision witnessed by a polynomial identity in finitely many bounded chart generators. -/
structure AnnularCollisionCertificate (B : Base (M := M)) (N : ℕ) where
  leftWeight : Values.Gamma (M := M)
  rightWeight : Values.Gamma (M := M)
  leftNamed : GammaDefinableClosureAtBase B leftWeight
  rightNamed : GammaDefinableClosureAtBase B rightWeight
  distinct : leftWeight ≠ rightWeight
  generators : Finset (RVBoundedRing.Generator B)
  point_mem : annularPointGenerator B ∈ generators
  torus_mem : annularTorusGenerator B ∈ generators
  left_mem : annularWeightGenerator B leftNamed ∈ generators
  right_mem : annularWeightGenerator B rightNamed ∈ generators
  relations : Finset (AnnularRelationIndex B)
  relations_supported : ∀ i : relations,
    FreeCommRing.IsSupported (annularRelation B i.val) ↑generators
  coefficient : relations → FreeCommRing generators
  identity :
    ∑ i : relations, coefficient i * annularChartRestriction generators (annularRelation B i.val) =
      ((FreeCommRing.of ⟨_, point_mem⟩ + FreeCommRing.of ⟨_, torus_mem⟩) *
        FreeCommRing.of ⟨_, point_mem⟩) ^ N * FreeCommRing.of ⟨_, left_mem⟩ -
      ((FreeCommRing.of ⟨_, point_mem⟩ + FreeCommRing.of ⟨_, torus_mem⟩) *
        FreeCommRing.of ⟨_, point_mem⟩) ^ N * FreeCommRing.of ⟨_, right_mem⟩

/-- A collision in the relative annular quotient gives a polynomial certificate supported on
finitely many bounded charts and finitely many defining relations. -/
theorem annular_certificate_of_bad {B : Base (M := M)} {N : ℕ} (h : Bad B N) :
    Nonempty (AnnularCollisionCertificate B N) := by
  obtain ⟨γ, δ, hγ, hδ, hne, c, hc⟩ := (annular_bad_iff_finite_relations B N).mp h
  choose s hs using fun i : c.support => FreeCommRing.exists_finset_support (annularRelation B i.val)
  let S := {annularPointGenerator B, annularTorusGenerator B,
    annularWeightGenerator B hγ, annularWeightGenerator B hδ} ∪ Finset.univ.biUnion s
  have hp : annularPointGenerator B ∈ S := Finset.mem_union_left _ (by simp)
  have ht : annularTorusGenerator B ∈ S := Finset.mem_union_left _ (by simp)
  have hl : annularWeightGenerator B hγ ∈ S := Finset.mem_union_left _ (by simp)
  have hr : annularWeightGenerator B hδ ∈ S := Finset.mem_union_left _ (by simp)
  have hs' (i : c.support) : FreeCommRing.IsSupported (annularRelation B i.val) (S : Set _) :=
    FreeCommRing.isSupported_upwards (hs i) fun _ hx => Finset.mem_union_right _ <|
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  let restrict := annularChartRestriction S
  have restrict_of (x : S) : restrict (FreeCommRing.of x.val) = FreeCommRing.of x := by
    have hx : x.val ∈ (↑S : Set (RVBoundedRing.Generator B)) := x.property
    have h := @FreeCommRing.restriction_of _ (↑S : Set (RVBoundedRing.Generator B))
      (Classical.decPred _) x.val
    rw [dite_eq_left hx] at h
    exact h
  refine ⟨⟨γ, δ, hγ, hδ, hne, S, hp, ht, hl, hr, c.support, hs',
    fun i => restrict (c i.val), ?_⟩⟩
  have hsum : c.sum (fun i a => a * annularRelation B i) =
      ∑ i : c.support, c i.val * annularRelation B i.val := by
    rw [Finsupp.sum, ← Finset.sum_attach]
    rfl
  rw [hsum] at hc
  have hrestricted := congrArg restrict hc
  change restrict (∑ i : c.support, c i.val * annularRelation B i.val) =
    restrict (((FreeCommRing.of (annularPointGenerator B) + FreeCommRing.of (annularTorusGenerator B)) *
      FreeCommRing.of (annularPointGenerator B)) ^ N * FreeCommRing.of (annularWeightGenerator B hγ) -
      ((FreeCommRing.of (annularPointGenerator B) + FreeCommRing.of (annularTorusGenerator B)) *
        FreeCommRing.of (annularPointGenerator B)) ^ N * FreeCommRing.of (annularWeightGenerator B hδ))
    at hrestricted
  simpa only [map_sum, map_sub, map_mul, map_add, map_pow,
    restrict_of ⟨_, hp⟩, restrict_of ⟨_, ht⟩, restrict_of ⟨_, hl⟩, restrict_of ⟨_, hr⟩]
    using hrestricted

variable {M' : Type} [LRV.Structure M'] [M' ⊨ Axioms.ACVF]

namespace AnnularCollisionCertificate

/-- An evaluation of the finite chart generators that kills all the listed relations and
preserves the indicated residue classes gives a collision in the target quotient. -/
theorem bad_of_evaluation {B : Base (M := M)} {N : ℕ} (c : AnnularCollisionCertificate B N)
    (B' : Base (M := M')) {γ δ : Values.Gamma (M := M')}
    (hγ : GammaDefinableClosureAtBase B' γ) (hδ : GammaDefinableClosureAtBase B' δ)
    (hne : γ ≠ δ) (f : c.generators → RelativeAnnularQuotient.Ring B')
    (hpoint : f ⟨_, c.point_mem⟩ = annularFreeQuotient B' (FreeCommRing.of (annularPointGenerator B')))
    (htorus : f ⟨_, c.torus_mem⟩ = annularFreeQuotient B' (FreeCommRing.of (annularTorusGenerator B')))
    (hleft : f ⟨_, c.left_mem⟩ = annularWeight B' hγ)
    (hright : f ⟨_, c.right_mem⟩ = annularWeight B' hδ)
    (hrelations : ∀ i : c.relations, FreeCommRing.lift f
      (annularChartRestriction c.generators (annularRelation B i.val)) = 0) : Bad B' N := by
  have he := congrArg (FreeCommRing.lift f) c.identity
  simp only [map_sum, map_mul, map_pow, map_add, map_sub, FreeCommRing.lift_of,
    hrelations, mul_zero, Finset.sum_const_zero, hpoint, htorus, hleft, hright] at he
  have hU : (annularFreeQuotient B' (FreeCommRing.of (annularPointGenerator B')) +
      annularFreeQuotient B' (FreeCommRing.of (annularTorusGenerator B'))) *
      annularFreeQuotient B' (FreeCommRing.of (annularPointGenerator B')) = annularU B' := by
    rw [← map_add, ← map_mul]
    rfl
  rw [hU] at he
  exact ⟨γ, δ, hγ, hδ, hne, sub_eq_zero.mp he.symm⟩

set_option backward.isDefEq.respectTransparency true in
/-- A polynomial certificate gives a collision over its own base. -/
theorem bad {B : Base (M := M)} {N : ℕ} (c : AnnularCollisionCertificate B N) : Bad B N := by
  let f (x : c.generators) := annularFreeQuotient B (FreeCommRing.of x.val)
  refine c.bad_of_evaluation B c.leftNamed c.rightNamed c.distinct f rfl rfl rfl rfl ?_
  have hf : FreeCommRing.lift f =
      (annularFreeQuotient B).comp (FreeCommRing.map (fun x : c.generators => x.val)) := by
    apply FreeCommRing.hom_ext
    intro i
    simp [f]
  intro i
  rw [hf, RingHom.comp_apply]
  have hmap := @FreeCommRing.map_subtype_val_restriction _ (annularRelation B i.val)
    (↑c.generators : Set (RVBoundedRing.Generator B)) (Classical.decPred _) (c.relations_supported i)
  change FreeCommRing.map (fun x : c.generators => x.val)
    (annularChartRestriction c.generators (annularRelation B i.val)) = annularRelation B i.val at hmap
  rw [hmap]
  have hzero := (annular_eq_iff_finite_relations B (annularRelation B i.val) 0).mpr
    ⟨Finsupp.single i.val 1, by simp [Finsupp.sum_single_index]⟩
  simpa only [map_zero] using hzero

end AnnularCollisionCertificate

/-- Annular collisions are equivalent to polynomial certificates on finite sets of chart generators. -/
theorem annular_bad_iff_finite_chart_certificate (B : Base (M := M)) (N : ℕ) :
    Bad B N ↔ Nonempty (AnnularCollisionCertificate B N) :=
  ⟨annular_certificate_of_bad, fun ⟨c⟩ => c.bad⟩

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.annular_certificate_of_bad
#print axioms FourierSection5.Bdd.AnnularCollisionCertificate.bad_of_evaluation
#print axioms FourierSection5.Bdd.annular_bad_iff_finite_chart_certificate
