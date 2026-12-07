import FourierSection5.QuestionCU1Chart
import «section 6».MixedUniversalParameterLoci
import «section 6».BinaryGraphParameterLoci
import «section 6».MixedSetParameterTemplates
import Section4.FunctionalRelations

/-!
# Graphs of measured steps in families

A relation with fixed source and target label arities is the graph of a
bijection on a definable parameter locus. Nonactive coordinates stay fixed
on a further definable locus.
-/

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

namespace FourierSection5.Bdd.U1Step

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S T : Set M} {ι I J : Type} [Finite ι] [Finite I] [Finite J]

/-- Specialize the leading block in a finite tuple relation. -/
def row (R : Set (ι ⊕ I → M)) (a : ι → M) : Set (I → M) :=
  {z | Sum.elim a z ∈ R}

omit [M ⊨ Axioms.ACVF] in
theorem row_definable {R : Set (ι ⊕ I → M)} (hR : S.Definable LRV R) (a : ι → M) :
    (S ∪ Set.range a).Definable LRV (row R a) := by
  let f (x : I → M) : ι ⊕ I → M := Sum.elim a x
  have hf : (S ∪ Set.range a).DefinableMap LRV f := by
    rintro (i | j)
    · exact LRV.definableFun_const _ (Or.inr (Set.mem_range_self i))
    · exact Set.DefinableFun.proj LRV
  exact (hR.mono Set.subset_union_left).preimage_map hf

/-- The projection to the parameter and input blocks. -/
def inputProjection (R : Set (ι ⊕ (I ⊕ J) → M)) : Set (ι ⊕ I → M) :=
  (fun z => z ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) '' R

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] [Finite ι] [Finite I] [Finite J] in
theorem inputProjection_at (R : Set (ι ⊕ (I ⊕ J) → M)) (a : ι → M) (x : I → M) :
    Sum.elim a x ∈ inputProjection R ↔ ∃ y : J → M, Sum.elim a (Sum.elim x y) ∈ R := by
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨z ∘ Sum.inr ∘ Sum.inr, ?_⟩
    convert hz using 1
    funext i
    rcases i with i | i | i
    · exact (congrFun he (.inl i)).symm
    · exact (congrFun he (.inr i)).symm
    · rfl
  · rintro ⟨y, hy⟩
    refine ⟨_, hy, ?_⟩
    funext i
    cases i <;> rfl

private def flip (R : Set (ι ⊕ (I ⊕ J) → M)) : Set (ι ⊕ (J ⊕ I) → M) :=
  (fun z => z ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.swap)) ⁻¹' R

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] [Finite ι] [Finite I] [Finite J] in
private theorem flip_at (R : Set (ι ⊕ (I ⊕ J) → M)) (a : ι → M) (x : I → M) (y : J → M) :
    Sum.elim a (Sum.elim y x) ∈ flip R ↔ Sum.elim a (Sum.elim x y) ∈ R := by
  have e : Sum.elim a (Sum.elim y x) ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.swap) =
      Sum.elim a (Sum.elim x y) := by
    funext i
    rcases i with i | i | i <;> rfl
  exact Iff.of_eq (congrArg (fun z => z ∈ R) e)

private def uniqueness (R : Set (ι ⊕ (I ⊕ J) → M)) : Set (ι → M) :=
  binaryGraphConditionLocus R {z |
    (fun i : I => z (.inr (.inl (.inl i)))) = (fun i => z (.inr (.inr (.inl i)))) →
    (fun j : J => z (.inr (.inl (.inr j)))) = (fun j => z (.inr (.inr (.inr j))))}

private theorem uniqueness_definable {R : Set (ι ⊕ (I ⊕ J) → M)} (hR : S.Definable LRV R) :
    S.Definable LRV (uniqueness R) := by
  unfold uniqueness
  apply binaryGraphConditionLocus_definable _ _ hR
  let Z := ι ⊕ ((I ⊕ J) ⊕ (I ⊕ J))
  have hEq (α : Type) [Finite α] (f g : α → Z) :
      S.Definable LRV {w : Z → M | w ∘ f = w ∘ g} := by
    have hEach (i : α) : S.Definable LRV {w : Z → M | w (f i) = w (g i)} :=
      (Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV)
    convert Set.definable_iInter_of_finite hEach using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff, Function.comp_apply]
  exact (hEq I (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inr (.inl i)))).himp
    (hEq J (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr (.inr i))))

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] [Finite ι] [Finite I] [Finite J] in
private theorem uniqueness_at (R : Set (ι ⊕ (I ⊕ J) → M)) (a : ι → M) :
    a ∈ uniqueness R ↔ ∀ x y z, Sum.elim a (Sum.elim x y) ∈ R →
      Sum.elim a (Sum.elim x z) ∈ R → y = z := by
  constructor
  · intro h x y z hy hz
    exact h (Sum.elim x y) (Sum.elim x z) hy hz rfl
  · intro h u v hu hv he
    change u ∘ Sum.inr = v ∘ Sum.inr
    apply h (u ∘ Sum.inl) _ _ ((Sum.elim_comp_inl_inr u).symm ▸ hu)
    change u ∘ Sum.inl = v ∘ Sum.inl at he
    rw [he, Sum.elim_comp_inl_inr]
    exact hv

/-- Parameter rows on which a relation gives a bijection between the
prescribed source and target sets. -/
def bijectionLocus (R : Set (ι ⊕ (I ⊕ J) → M))
    (A : Set (ι ⊕ I → M)) (B : Set (ι ⊕ J → M)) : Set (ι → M) :=
  (rawRowEqualParameterLocus (inputProjection R) A ∩
    rawRowEqualParameterLocus (inputProjection (flip R)) B) ∩
      (uniqueness R ∩ uniqueness (flip R))

/-- Bijection tests on finite tuples are definable. -/
theorem bijectionLocus_definable {R : Set (ι ⊕ (I ⊕ J) → M)}
    {A : Set (ι ⊕ I → M)} {B : Set (ι ⊕ J → M)}
    (hR : S.Definable LRV R) (hA : S.Definable LRV A) (hB : S.Definable LRV B) :
    S.Definable LRV (bijectionLocus R A B) := by
  have hFlip : S.Definable LRV (flip R) := hR.preimage_comp _
  exact ((rawRowEqualParameterLocus_definable _ _ (hR.image_comp _) hA).inter
    (rawRowEqualParameterLocus_definable _ _ (hFlip.image_comp _) hB)).inter
      ((uniqueness_definable hR).inter (uniqueness_definable hFlip))

/-- The two projections and the two uniqueness conditions characterize
the rows of the bijection locus. -/
theorem bijectionLocus_at (R : Set (ι ⊕ (I ⊕ J) → M))
    (A : Set (ι ⊕ I → M)) (B : Set (ι ⊕ J → M)) (a : ι → M) :
    a ∈ bijectionLocus R A B ↔
      (∀ x, Sum.elim a x ∈ A ↔ ∃ y, Sum.elim a (Sum.elim x y) ∈ R) ∧
      (∀ y, Sum.elim a y ∈ B ↔ ∃ x, Sum.elim a (Sum.elim x y) ∈ R) ∧
      (∀ x y z, Sum.elim a (Sum.elim x y) ∈ R → Sum.elim a (Sum.elim x z) ∈ R → y = z) ∧
      (∀ x y z, Sum.elim a (Sum.elim x z) ∈ R → Sum.elim a (Sum.elim y z) ∈ R → x = y) := by
  change (_ ∧ _) ∧ (_ ∧ _) ↔ _
  rw [rawRowEqualParameterLocus_at, rawRowEqualParameterLocus_at,
    uniqueness_at, uniqueness_at]
  simp only [Set.ext_iff, Set.mem_ofPred_eq, inputProjection_at, flip_at]
  constructor
  · rintro ⟨⟨hA, hB⟩, hU, hV⟩
    exact ⟨fun x => (hA x).symm, fun y => (hB y).symm, hU, fun x y z => hV z x y⟩
  · rintro ⟨hA, hB, hU, hV⟩
    exact ⟨⟨fun x => (hA x).symm, fun y => (hB y).symm⟩, hU, fun z x y => hV x y z⟩

variable {n r s l : ℕ}

local notation "P" => rawMixedSpace (M := M) n r
local notation "Q" => rawMixedSpace (M := M) n s

/-- A mixed graph between specialized carriers, when certified as a
bijection, realizes a bijective definable map on that row. -/
theorem exists_map_of_bijectionLocus
    {R : Set (Fin l ⊕ ((Fin n ⊕ Fin r) ⊕ (Fin n ⊕ Fin s)) → M)}
    {A : Set (Fin l ⊕ (Fin n ⊕ Fin r) → M)} {B : Set (Fin l ⊕ (Fin n ⊕ Fin s) → M)}
    {X : DefSet P T} {Y : DefSet Q T} (a : Fin l → M)
    (hR : T.Definable LRV (row R a)) (hA : row A a = (P).preimage X.carrier)
    (hB : row B a = (Q).preimage Y.carrier) (h : a ∈ bijectionLocus R A B) :
    ∃ f : Map X Y, Function.Bijective f ∧ rawMixedMapGraph f = row R a := by
  obtain ⟨hProjA, hProjB, hUnique, hInjective⟩ := (bijectionLocus_at R A B a).mp h
  have hx (z : Fin n ⊕ Fin r → M) :
      Sum.elim a z ∈ A ↔ z ∈ (P).preimage X.carrier :=
    Set.ext_iff.mp hA z
  have hy (z : Fin n ⊕ Fin s → M) :
      Sum.elim a z ∈ B ↔ z ∈ (Q).preimage Y.carrier :=
    Set.ext_iff.mp hB z
  have hsort {z : Fin n ⊕ Fin r → M} {w : Fin n ⊕ Fin s → M}
      (hzw : Sum.elim a (Sum.elim z w) ∈ R) :
      z ∈ (P).preimage X.carrier ∧ w ∈ (Q).preimage Y.carrier :=
    ⟨(hx z).mp ((hProjA z).mpr ⟨w, hzw⟩), (hy w).mp ((hProjB w).mpr ⟨z, hzw⟩)⟩
  let L (x : Mixed M n r) (y : Mixed M n s) : Prop :=
    Sum.elim a (Sum.elim (mixedValues x) (mixedValues y)) ∈ R
  have hRelation : (P).relation Q L = row R a := by
    ext z
    constructor
    · rintro ⟨hx, hy, hz⟩
      change Sum.elim a (Sum.elim (mixedValues ((P).decode ⟨_,hx⟩))
        (mixedValues ((Q).decode ⟨_,hy⟩))) ∈ R at hz
      rwa [mixedValues_decode, mixedValues_decode, Sum.elim_comp_inl_inr] at hz
    · intro hz
      change Sum.elim a z ∈ R at hz
      have hzw : Sum.elim a (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) ∈ R := by
        simpa only [Sum.elim_comp_inl_inr] using hz
      obtain ⟨⟨hx, -⟩, ⟨hy, -⟩⟩ := hsort hzw
      refine ⟨hx, hy, ?_⟩
      change Sum.elim a (Sum.elim (mixedValues ((P).decode ⟨_,hx⟩))
        (mixedValues ((Q).decode ⟨_,hy⟩))) ∈ R
      rwa [mixedValues_decode, mixedValues_decode]
  have hL : (P).RelationDefinable Q T L := by
    change T.Definable LRV ((P).relation Q L)
    rw [hRelation]
    exact hR
  have hdom (x y) (hxy : L x y) : x ∈ X.carrier ∧ y ∈ Y.carrier := by
    have hs := hsort hxy
    have hx' := ((P).preimage_decode _ ⟨_,mixedValues_mem_domain x⟩).mp hs.1
    have hy' := ((Q).preimage_decode _ ⟨_,mixedValues_mem_domain y⟩).mp hs.2
    exact ⟨by simpa only [decode_mixedValues] using hx', by simpa only [decode_mixedValues] using hy'⟩
  have htotal (x : X) : ∃ y, L x.val y := by
    have hX : mixedValues x.val ∈ (P).preimage X.carrier :=
      ((P).preimage_decode _ ⟨_,mixedValues_mem_domain x.val⟩).mpr (by
        rw [decode_mixedValues]
        exact x.property)
    obtain ⟨w, hw⟩ := (hProjA _).mp ((hx _).mpr hX)
    let y := (Q).decode ⟨w,(hsort hw).2.1⟩
    refine ⟨y, ?_⟩
    change Sum.elim a (Sum.elim (mixedValues x.val) (mixedValues y)) ∈ R
    rwa [mixedValues_decode]
  have huniq (x y z) (hxy : L x y) (hxz : L x z) : y = z :=
    mixedValues_injective (hUnique _ _ _ hxy hxz)
  let f : Map X Y := Map.ofFunctionalRelation hL hdom htotal huniq
  have hAt (x : X) : L x.val (f x).val :=
    Map.ofFunctionalRelation_graph hL hdom htotal huniq x
  have hf (x : X) (y : Y) (hw : L x.val y.val) : f x = y :=
    Subtype.ext (huniq _ _ _ (hAt x) hw)
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply mixedValues_injective
    exact hInjective _ _ _ (hAt x) (hxy ▸ hAt y)
  · intro y
    have hY : mixedValues y.val ∈ (Q).preimage Y.carrier :=
      ((Q).preimage_decode _ ⟨_,mixedValues_mem_domain y.val⟩).mpr (by
        rw [decode_mixedValues]
        exact y.property)
    obtain ⟨w, hw⟩ := (hProjB _).mp ((hy _).mpr hY)
    obtain ⟨hx, hx'⟩ := (hsort hw).1
    let x : X := ⟨(P).decode ⟨w,hx⟩,hx'⟩
    refine ⟨x, hf x y ?_⟩
    change Sum.elim a (Sum.elim (mixedValues x.val) (mixedValues y.val)) ∈ R
    rwa [mixedValues_decode]
  · ext z
    rw [rawMixedMapGraph_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact hAt x
    · intro hz
      change Sum.elim a z ∈ R at hz
      have hzw : Sum.elim a (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) ∈ R := by
        simpa only [Sum.elim_comp_inl_inr] using hz
      obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hsort hzw
      let x : X := ⟨(P).decode ⟨_,hx⟩,hx'⟩
      let y : Y := ⟨(Q).decode ⟨_,hy⟩,hy'⟩
      have hxy : L x.val y.val := by
        change Sum.elim a (Sum.elim (mixedValues x.val) (mixedValues y.val)) ∈ R
        rwa [mixedValues_decode, mixedValues_decode]
      refine ⟨x, ?_⟩
      rw [hf x y hxy]
      rw [mixedValues_decode, mixedValues_decode, Sum.elim_comp_inl_inr]



/-- The graph of a bijective definable map is accepted by the raw
bijection test for its source and target carriers. -/
theorem mem_bijectionLocus_of_map
    {R : Set (Fin l ⊕ ((Fin n ⊕ Fin r) ⊕ (Fin n ⊕ Fin s)) → M)}
    {A : Set (Fin l ⊕ (Fin n ⊕ Fin r) → M)} {B : Set (Fin l ⊕ (Fin n ⊕ Fin s) → M)}
    {X : DefSet P T} {Y : DefSet Q T} (a : Fin l → M) (f : Map X Y)
    (hR : row R a = rawMixedMapGraph f) (hA : row A a = (P).preimage X.carrier)
    (hB : row B a = (Q).preimage Y.carrier) (hf : Function.Bijective f) :
    a ∈ bijectionLocus R A B := by
  apply (bijectionLocus_at R A B a).mpr
  have hEdge (x : Fin n ⊕ Fin r → M) (y : Fin n ⊕ Fin s → M) :
      Sum.elim a (Sum.elim x y) ∈ R ↔
        ∃ p : X, mixedValues p.val = x ∧ mixedValues (f p).val = y := by
    change Sum.elim x y ∈ row R a ↔ _
    rw [hR, rawMixedMapGraph_iff]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, funext fun i => congrFun hp (.inl i), funext fun i => congrFun hp (.inr i)⟩
    · rintro ⟨p, rfl, rfl⟩
      exact ⟨p, rfl⟩
  have hx (z : Fin n ⊕ Fin r → M) :
      Sum.elim a z ∈ A ↔ z ∈ (P).preimage X.carrier :=
    Set.ext_iff.mp hA z
  have hy (z : Fin n ⊕ Fin s → M) :
      Sum.elim a z ∈ B ↔ z ∈ (Q).preimage Y.carrier :=
    Set.ext_iff.mp hB z
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [hx]
    constructor
    · rintro ⟨hSort, hX⟩
      let p : X := ⟨(P).decode ⟨x,hSort⟩, hX⟩
      exact ⟨mixedValues (f p).val, (hEdge _ _).mpr ⟨p, mixedValues_decode _, rfl⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨p, rfl, -⟩ := (hEdge _ _).mp hy
      apply ((P).preimage_decode _ ⟨_,mixedValues_mem_domain p.val⟩).mpr
      simpa only [decode_mixedValues] using p.property
  · intro y
    rw [hy]
    constructor
    · rintro ⟨hSort, hY⟩
      let q : Y := ⟨(Q).decode ⟨y,hSort⟩, hY⟩
      obtain ⟨p, hp⟩ := hf.surjective q
      refine ⟨mixedValues p.val, (hEdge _ _).mpr ⟨p, rfl, ?_⟩⟩
      rw [hp]
      exact mixedValues_decode _
    · rintro ⟨x, hx⟩
      obtain ⟨p, -, rfl⟩ := (hEdge _ _).mp hx
      apply ((Q).preimage_decode _ ⟨_,mixedValues_mem_domain (f p).val⟩).mpr
      simpa only [decode_mixedValues] using (f p).property
  · intro x y z hy hz
    obtain ⟨p, hp, rfl⟩ := (hEdge _ _).mp hy
    obtain ⟨q, hq, rfl⟩ := (hEdge _ _).mp hz
    have he : p = q := Subtype.ext (mixedValues_injective (hp.trans hq.symm))
    rw [he]
  · intro x y z hx hy
    obtain ⟨p, rfl, hp⟩ := (hEdge _ _).mp hx
    obtain ⟨q, rfl, hq⟩ := (hEdge _ _).mp hy
    have he : p = q := hf.injective (Subtype.ext (mixedValues_injective (hp.trans hq.symm)))
    rw [he]

variable {l k r s : ℕ}

/-- A raw relation over the parameter setting is the row of a relation
definable over the original setting. -/
theorem exists_promoted_relation (S : Setting M) (a : Fin l → VF M)
    (D : Set (I → M)) (hD : ((ext0 S a).C.base : Set M).Definable LRV D) :
    ∃ R : Set (Fin l ⊕ I → M), (S.C.base : Set M).Definable LRV R ∧
      row R (vfValues a) = D := by
  have hd := definable_finite_index_parameter_descent D hD (ext0_definable S a)
  obtain ⟨R, hR, he⟩ := SpecialTransformations.ModelTheory.promote_definable_tuple_fibre
    LRV (S.C.base : Set M) (vfValues a) D hd
  refine ⟨{z | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ R}, hR, ?_⟩
  ext z
  exact Set.ext_iff.mp he z

private def splitIndex (l k r : ℕ) : Fin (l + k) ⊕ Fin r → Fin l ⊕ (Fin k ⊕ Fin r) :=
  Sum.elim (Fin.addCases Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)

omit [M ⊨ Axioms.ACVF] in
private theorem appendCodes_eq_comp (a : Fin l → VF M) (z : Fin k ⊕ Fin r → M) :
    Bounded.appendCodes a z = Sum.elim (vfValues a) z ∘ splitIndex l k r := by
  funext i
  rcases i with i | i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [splitIndex, Bounded.appendCodes]
  · rfl

/-- The raw carrier of each fibre, displayed as a definable relation
with the parameter as its first block. -/
def carrierFamily (X : DefSet (rawMixedSpace (M := M) (l + k) r) S) :
    Set (Fin l ⊕ (Fin k ⊕ Fin r) → M) :=
  (fun z => z ∘ splitIndex l k r) ⁻¹' (rawMixedSpace (M := M) (l + k) r).preimage X.carrier

omit [M ⊨ Axioms.ACVF] in
theorem carrierFamily_definable (X : DefSet (rawMixedSpace (M := M) (l + k) r) S) :
    S.Definable LRV (carrierFamily X) :=
  X.definable.preimage_comp _

theorem carrierFamily_at (X : DefSet (rawMixedSpace (M := M) (l + k) r) S) (a : Fin l → VF M) :
    row (carrierFamily X) (vfValues a) =
      (rawMixedSpace (M := M) k r).preimage (Bounded.fibreSet X a).carrier := by
  ext z
  change Sum.elim (vfValues a) z ∘ splitIndex l k r ∈
    (rawMixedSpace (M := M) (l + k) r).preimage X.carrier ↔ _
  rw [← appendCodes_eq_comp]
  let Source := rawMixedSpace (M := M) k r
  let Target := rawMixedSpace (M := M) (l + k) r
  by_cases hz : z ∈ Source.domain
  · let p := Source.decode ⟨z,hz⟩
    let q : Mixed M (l + k) r := (Fin.append a p.1, p.2)
    have he : Bounded.appendCodes a z = mixedValues q := Bounded.appendCodes_decode a ⟨z,hz⟩
    rw [he, Target.preimage_decode _ ⟨_,mixedValues_mem_domain q⟩, Source.preimage_decode _ ⟨z,hz⟩,
      decode_mixedValues]
    rfl
  · constructor
    · intro hc
      have hs : Bounded.appendCodes a z ∈ Target.domain := hc.1
      have hq := mixedValues_decode (M := M) (n := l + k) (r := r) ⟨_,hs⟩
      let p := Target.decode ⟨_,hs⟩
      let q : Mixed M k r := (p.1 ∘ Fin.natAdd l, p.2)
      have he : mixedValues q = z := by
        funext i
        rcases i with i | i
        · have h := congrFun hq (.inl (Fin.natAdd l i))
          simpa [q, p, Bounded.appendCodes, mixedValues, vfValues] using h
        · exact congrFun hq (.inr i)
      exact (hz (he ▸ mixedValues_mem_domain q)).elim
    · exact fun h => (hz h.1).elim

/-- A fixed ambient definable set with parameter coordinates specializes
to a definable set over the parameter setting. -/
def mixedTemplateAt (S : Setting M)
    (D : MixedSetParameterTemplate (M := M) (S.C.base : Set M) l k r) (a : Fin l → VF M) :
    DefSet (rawMixedSpace (M := M) k r) ((ext0 S a).C.base : Set M) :=
  extendDefSetBase (adjoinPt_subset_ext0 S a) (D.fibre (vfValues a))

theorem mixedTemplateAt_row (S : Setting M)
    (D : MixedSetParameterTemplate (M := M) (S.C.base : Set M) l k r) (a : Fin l → VF M) :
    row D.typedGraph (vfValues a) =
      (rawMixedSpace (M := M) k r).preimage (mixedTemplateAt S D a).carrier :=
  (D.fibre_code (vfValues a)).symm

theorem exists_promoted_mixedTemplate (S : Setting M) (a : Fin l → VF M)
    (B : DefSet (rawMixedSpace (M := M) k r) ((ext0 S a).C.base : Set M)) :
    ∃ D : MixedSetParameterTemplate (M := M) (S.C.base : Set M) l k r,
      mixedTemplateAt S D a = B := by
  let B' := Bounded.descDefSet (ext0_definable S a) B
  obtain ⟨D, hD, -⟩ := exists_promoted_mixed_set_template (vfValues a) B'
  exact ⟨D, (congrArg (extendDefSetBase (adjoinPt_subset_ext0 S a)) hD).trans
    (defSet_eq_of_carrier_eq rfl)⟩

/-- The graph relation is restricted to moves of one VF coordinate. -/
def unaryLocus (R : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ (Fin k ⊕ Fin s)) → M))
    (i : Fin k) : Set (Fin l → M) :=
  rawRowSubsetParameterLocus R {z |
    ∀ j : Fin k, j ≠ i → z (.inr (.inl (.inl j))) = z (.inr (.inr (.inl j)))}

theorem unaryLocus_definable {R : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ (Fin k ⊕ Fin s)) → M)}
    (hR : S.Definable LRV R) (i : Fin k) : S.Definable LRV (unaryLocus R i) := by
  apply rawRowSubsetParameterLocus_definable _ _ hR
  let Z := Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ (Fin k ⊕ Fin s))
  have hEq (j : {j : Fin k // j ≠ i}) : S.Definable LRV {z : Z → M |
      z (.inr (.inl (.inl j.val))) = z (.inr (.inr (.inl j.val)))} :=
    (Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV)
  convert Set.definable_iInter_of_finite hEq using 1
  ext z
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
  rfl

theorem unaryLocus_at (R : Set (Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ (Fin k ⊕ Fin s)) → M))
    (a : Fin l → M) {X : DefSet (rawMixedSpace (M := M) k r) T}
    {Y : DefSet (rawMixedSpace (M := M) k s) T}
    (f : Map X Y) (h : row R a = rawMixedMapGraph f) (i : Fin k) :
    a ∈ unaryLocus R i ↔ VFUnaryRelativeAt f i := by
  rw [unaryLocus, rawRowSubsetParameterLocus_at]
  constructor
  · intro hL p j hj
    have hr : Sum.elim a (Sum.elim (mixedValues p.val) (mixedValues (f p).val)) ∈ R :=
      (Set.ext_iff.mp h _).mpr ((rawMixedMapGraph_iff f _).mpr ⟨p,rfl⟩)
    have hEq := hL _ hr j hj
    exact Subtype.ext hEq.symm
  · intro hU z hz
    obtain ⟨p, rfl⟩ := (rawMixedMapGraph_iff f _).mp ((Set.ext_iff.mp h _).mp hz)
    intro j hj
    exact congrArg Subtype.val (hU p j hj).symm

end FourierSection5.Bdd.U1Step

#print axioms FourierSection5.Bdd.U1Step.bijectionLocus_definable
#print axioms FourierSection5.Bdd.U1Step.bijectionLocus_at
#print axioms FourierSection5.Bdd.U1Step.exists_map_of_bijectionLocus
#print axioms FourierSection5.Bdd.U1Step.exists_promoted_relation
#print axioms FourierSection5.Bdd.U1Step.carrierFamily_definable
#print axioms FourierSection5.Bdd.U1Step.carrierFamily_at
#print axioms FourierSection5.Bdd.U1Step.exists_promoted_mixedTemplate
#print axioms FourierSection5.Bdd.U1Step.unaryLocus_definable
#print axioms FourierSection5.Bdd.U1Step.unaryLocus_at
#print axioms FourierSection5.Bdd.U1Step.mem_bijectionLocus_of_map
