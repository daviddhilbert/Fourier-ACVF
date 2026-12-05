import FourierSection5.QuestionCCoeffDefs
import FourierSection5.QuestionCClosedTube
import Section8.ContinuityFamilies
import «section 6».FiniteDefinableChoicePartitions

/-!
# Definable tubes for polynomial families

The tube conditions define a locus in parameter space for each candidate domain and graph.
Finite subcovers of these loci give a single definable tube for the whole family.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open scoped BigOperators

namespace FourierSection5.Bdd

open Filter Topology SpecialTransformations.Section8

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k n : ℕ}

private def coeffRawSmall (n : ℕ) : Set (Fin n ⊕ Fin n → M) :=
  {z | ∀ i, ¬ iLe (iRv (iVFAdd (z (.inl i)) (iVFNeg (z (.inr i))))) (iRv (1 : VF M).val)}

private theorem coeffRawSmall_definable (S : Setting M) (n : ℕ) :
    (S.C.base : Set M).Definable LRV (coeffRawSmall n) := by
  have hone : (S.C.base : Set M).DefinableFun LRV (fun _ : Fin n ⊕ Fin n → M => (1 : VF M).val) :=
    LRV.definableFun_const _ S.one_mem_base
  have hdiff (i : Fin n) : (S.C.base : Set M).DefinableFun LRV
      (fun z : Fin n ⊕ Fin n → M => iVFAdd (z (.inl i)) (iVFNeg (z (.inr i)))) :=
    scalarSubCode_definable (Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV)
  unfold coeffRawSmall
  rw [Set.ofPred_forall]
  exact Set.definable_iInter_of_finite
    (fun i => (rvCode_compare_definable (rv_scalarCode_definable (hdiff i))
      (rv_scalarCode_definable hone)).compl)

private theorem coeffRawSmall_iff (x y : Fin n → VF M) :
    Sum.elim (vfValues x) (vfValues y) ∈ coeffRawSmall n ↔
      ∀ i, Valued.v (x i - y i) < 1 := by
  change (∀ i, ¬ iLe (iRv (x i - y i).val) (iRv (1 : VF M).val)) ↔ _
  simp only [← v_lt_iff_not_iLe]
  rw [map_one]

/-- The parameters where the given domain and graph satisfy the tube conditions. -/
private def coeffGood (W : Set (Fin k ⊕ Fin n → M))
    (Γ : Set (Fin k ⊕ (Fin n ⊕ Fin n) → M))
    (Z : Set (Fin k ⊕ Fin n → M)) : Set (Fin k → M) :=
  {a | a ∈ vfRawUniverse k ∧
    (∀ x, Sum.elim a x ∈ W ↔ ∃ y, Sum.elim a (Sum.elim x y) ∈ Γ) ∧
    (∀ x y z, Sum.elim a (Sum.elim x y) ∈ Γ → Sum.elim a (Sum.elim x z) ∈ Γ → y = z) ∧
    (∀ x, Sum.elim a x ∈ vfRawClosureFamily W → Sum.elim a x ∈ W) ∧
    (∀ x, Sum.elim a x ∈ vfRawClosureFamily
      ({w | w ∘ Sum.inr ∈ vfRawUniverse n} \ W) → Sum.elim a x ∉ W) ∧
    (∀ x, Sum.elim a x ∈ W → Sum.elim a x ∈ continuousInputsFamily Γ) ∧
    (∀ x, Sum.elim a x ∈ Z → Sum.elim a (Sum.elim x x) ∈ Γ) ∧
    (∀ x y, Sum.elim a (Sum.elim x y) ∈ Γ →
      Sum.elim a y ∈ Z ∧ Sum.elim x y ∈ coeffRawSmall n)}

private theorem coeffGood_definable (S : Setting M)
    {W Z : Set (Fin k ⊕ Fin n → M)} {Γ : Set (Fin k ⊕ (Fin n ⊕ Fin n) → M)}
    (hW : (S.C.base : Set M).Definable LRV W)
    (hΓ : (S.C.base : Set M).Definable LRV Γ)
    (hZ : (S.C.base : Set M).Definable LRV Z) :
    (S.C.base : Set M).Definable LRV (coeffGood W Γ Z) := by
  let A : Set M := S.C.base
  let X := Fin k ⊕ Fin n
  let Y := X ⊕ Fin n
  let D := Y ⊕ Fin n
  let first : Fin k → Y := Sum.inl ∘ Sum.inl
  let input : Fin n → Y := Sum.inl ∘ Sum.inr
  let output : Fin n → Y := Sum.inr
  let pair : Fin k ⊕ (Fin n ⊕ Fin n) → Y := Sum.elim first (Sum.elim input output)
  let secondPair : Fin k ⊕ (Fin n ⊕ Fin n) → D :=
    Sum.elim (Sum.inl ∘ first) (Sum.elim (Sum.inl ∘ input) Sum.inr)
  let toOutput : X → Y := Sum.elim first output
  let diagonal : Fin k ⊕ (Fin n ⊕ Fin n) → X :=
    Sum.elim Sum.inl (Sum.elim Sum.inr Sum.inr)
  have hPair := hΓ.preimage_comp pair
  have hDom := hPair.exists_of_finite
  have hDomain := ((hW.himp hDom).inter (hDom.himp hW)).forall_of_finite
  have hEq : A.Definable LRV {z : D → M | (fun i => z (.inl (.inr i))) = fun i => z (.inr i)} := by
    have hi (i : Fin n) : A.Definable LRV {z : D → M | z (.inl (.inr i)) = z (.inr i)} :=
      (Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV)
    simp only [funext_iff, Set.ofPred_forall]
    exact Set.definable_iInter_of_finite hi
  have hUnique :=
    ((((hPair.preimage_comp (Sum.inl : Y → D)).inter (hΓ.preimage_comp secondPair)).himp
      hEq).forall_of_finite.forall_of_finite).forall_of_finite
  have hClosed := ((vfRawClosureFamily_definable hW).himp hW).forall_of_finite
  have hComplement := ((vfRawUniverse_definable A n).preimage_comp (Sum.inr : Fin n → X)).sdiff hW
  have hOpen := ((vfRawClosureFamily_definable hComplement).himp hW.compl).forall_of_finite
  have hCont := (hW.himp (continuousInputsFamily_definable hΓ)).forall_of_finite
  have hFix := (hZ.himp (hΓ.preimage_comp diagonal)).forall_of_finite
  have hNear := (hPair.himp ((hZ.preimage_comp toOutput).inter
    ((coeffRawSmall_definable S n).preimage_comp (Sum.elim input output)))).forall_of_finite.forall_of_finite
  convert (vfRawUniverse_definable A k).inter
    (hDomain.inter (hUnique.inter (hClosed.inter (hOpen.inter (hCont.inter (hFix.inter hNear)))))) using 1
  ext a
  have hp (x y : Fin n → M) : Sum.elim (Sum.elim a x) y ∘ pair =
      Sum.elim a (Sum.elim x y) := by
    funext i
    rcases i with i | i | i <;> rfl
  have hp₂ (x y z : Fin n → M) : Sum.elim (Sum.elim (Sum.elim a x) y) z ∘ secondPair =
      Sum.elim a (Sum.elim x z) := by
    funext i
    rcases i with i | i | i <;> rfl
  have hdiag (x : Fin n → M) : Sum.elim a x ∘ diagonal = Sum.elim a (Sum.elim x x) := by
    funext i
    rcases i with i | i | i <;> rfl
  have hOut (x y : Fin n → M) : Sum.elim (Sum.elim a x) y ∘ toOutput = Sum.elim a y := by
    funext i
    cases i <;> rfl
  have hsmall (x y : Fin n → M) : Sum.elim (Sum.elim a x) y ∘ Sum.elim input output = Sum.elim x y := by
    funext i
    cases i <;> rfl
  simp only [coeffGood, Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))))
  · apply forall_congr'
    intro x
    rw [Set.mem_himp_iff, Set.mem_himp_iff]
    change (_ ↔ _) ↔
      (Sum.elim a x ∈ W → (∃ y, Sum.elim (Sum.elim a x) y ∘ pair ∈ Γ)) ∧
      ((∃ y, Sum.elim (Sum.elim a x) y ∘ pair ∈ Γ) → Sum.elim a x ∈ W)
    simp only [hp, iff_iff_implies_and_implies]
  · change _ ↔
      ∀ x y z : Fin n → M, Sum.elim (Sum.elim (Sum.elim a x) y) z ∈
        (((fun w => w ∘ Sum.inl) ⁻¹' ((fun w => w ∘ pair) ⁻¹' Γ)) ∩
          ((fun w => w ∘ secondPair) ⁻¹' Γ)) ⇨
            {w | (fun i => w (.inl (.inr i))) = fun i => w (.inr i)}
    simp only [Set.mem_himp_iff, Set.mem_inter_iff, Set.mem_preimage,
      Sum.elim_comp_inl, hp, hp₂, and_imp]
    rfl
  · exact forall_congr' fun _ => Set.mem_himp_iff.symm
  · apply forall_congr'
    intro x
    rw [Set.mem_himp_iff, Set.mem_compl_iff]
    rfl
  · exact forall_congr' fun _ => Set.mem_himp_iff.symm
  · apply forall_congr'
    intro x
    rw [Set.mem_himp_iff]
    change _ ↔ (Sum.elim a x ∈ Z → Sum.elim a x ∘ diagonal ∈ Γ)
    rw [hdiag]
  · change _ ↔ ∀ x y : Fin n → M, Sum.elim (Sum.elim a x) y ∈
      ((fun w => w ∘ pair) ⁻¹' Γ) ⇨
        (((fun w => w ∘ toOutput) ⁻¹' Z) ∩ ((fun w => w ∘ Sum.elim input output) ⁻¹' coeffRawSmall n))
    simp only [Set.mem_himp_iff, Set.mem_inter_iff, Set.mem_preimage, hp, hOut, hsmall]

/-- The VF points of a candidate domain over a parameter tuple. -/
private def coeffRawFibre (W : Set (Fin k ⊕ Fin n → M)) (c : Fin k → VF M) : Set (Fin n → VF M) :=
  {x | Sum.elim (vfValues c) (vfValues x) ∈ W}

/-- The domain and graph restrict to a continuous clopen tube over the parameter tuple. -/
private structure CoeffTubeOn (W : Set (Fin k ⊕ Fin n → M)) (Γ : Set (Fin k ⊕ (Fin n ⊕ Fin n) → M))
    (G : (Fin k → VF M) → MvPolynomial (Fin n) (VF M)) (c : Fin k → VF M)
    (r : (Fin n → VF M) → (Fin n → VF M)) : Prop where
  graph : {w | Sum.elim (vfValues c) w ∈ Γ} =
    vfCorrespondenceGraph (coeffRawFibre W c) (fun x => {r x})
  clopen : IsClopen (coeffRawFibre W c)
  cont : ContinuousOn r (coeffRawFibre W c)
  fixes : ∀ x, MvPolynomial.eval x (G c) = 0 → x ∈ coeffRawFibre W c ∧ r x = x
  lands : ∀ x ∈ coeffRawFibre W c, MvPolynomial.eval (r x) (G c) = 0
  small : ∀ x ∈ coeffRawFibre W c, ∀ i, Valued.v (x i - r x i) < 1

omit [M ⊨ Axioms.ACVF] in
private theorem coeffGraph_mem_iff {l : ℕ} {W : Set (Fin n → VF M)}
    {r : (Fin n → VF M) → Fin l → VF M} (x : Fin n → VF M) (y : Fin l → VF M) :
    Sum.elim (vfValues x) (vfValues y) ∈ vfCorrespondenceGraph W (fun z => {r z}) ↔
      x ∈ W ∧ y = r x := by
  constructor
  · rintro ⟨x', hx, y', hy, he⟩
    have ex : x' = x := vfValues_injective (funext fun i => congrFun he (.inl i))
    have ey : y' = y := vfValues_injective (funext fun i => congrFun he (.inr i))
    simpa only [ex, ey, Set.mem_singleton_iff] using And.intro hx hy
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, Set.mem_singleton_iff.mpr hy, rfl⟩

omit [M ⊨ Axioms.ACVF] in
private theorem coeffTubeOn_graph_iff {W : Set (Fin k ⊕ Fin n → M)}
    {Γ : Set (Fin k ⊕ (Fin n ⊕ Fin n) → M)} {c : Fin k → VF M}
    {r : (Fin n → VF M) → (Fin n → VF M)}
    (hΓ : ∀ w ∈ Γ, ∀ i, iVF (w i)) :
    ({w | Sum.elim (vfValues c) w ∈ Γ} =
      vfCorrespondenceGraph (coeffRawFibre W c) (fun x => {r x})) ↔
    ∀ x y, Sum.elim (vfValues c) (Sum.elim (vfValues x) (vfValues y)) ∈ Γ ↔
      x ∈ coeffRawFibre W c ∧ y = r x := by
  constructor
  · intro h x y
    exact (Set.ext_iff.mp h _).trans (coeffGraph_mem_iff x y)
  · intro h
    ext w
    constructor
    · intro hw
      have hs := hΓ _ hw
      let x : Fin n → VF M := fun i => ⟨w (.inl i), hs (.inr (.inl i))⟩
      let y : Fin n → VF M := fun i => ⟨w (.inr i), hs (.inr (.inr i))⟩
      have he : Sum.elim (vfValues x) (vfValues y) = w := by
        funext i
        cases i <;> rfl
      rw [← he] at hw ⊢
      exact (coeffGraph_mem_iff x y).mpr ((h x y).mp hw)
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact (h x y).mpr ⟨hx, hy⟩

private theorem coeff_mem_continuousInputs_iff {m : ℕ}
    (D : Set (Fin n → VF M)) (f : (Fin n → VF M) → (Fin m → VF M))
    (a : Fin n → VF M) (ha : a ∈ D) :
    vfValues a ∈ continuousInputs (vfCorrespondenceGraph D (fun x => {f x})) ↔
      ContinuousWithinAt f D a := by
  let G := vfCorrespondenceGraph D (fun x => {f x})
  let z := Sum.elim (vfValues a) (vfValues (f a))
  have hstay (r s : VF M) :
      Sum.elim (Sum.elim z ![s.val]) ![r.val] ∈ stayInBall G ↔
        ∀ b ∈ D, vfValues b ∈ uniformBall (vfValues a) r.val →
          vfValues (f b) ∈ uniformBall (vfValues (f a)) s.val := by
    constructor
    · intro h b hb hb'
      by_contra hn
      exact h ⟨Sum.elim (vfValues b) (vfValues (f b)),
        ⟨b, hb, f b, rfl, rfl⟩, hb', hn⟩
    · intro h
      rintro ⟨w, ⟨b, hb, y, rfl, rfl⟩, hb', hn⟩
      exact hn (h b hb hb')
  change vfValues a ∈ continuousInputs G ↔ _
  constructor
  · rintro ⟨w, ⟨⟨b, hb, y, rfl, rfl⟩, hz⟩, he⟩
    have hba : b = a := vfValues_injective he
    subst b
    intro U hU
    obtain ⟨s, hs, hsub⟩ :=
      exists_uniformBall_subset_of_mem_nhds modelValued_compatible (f a) hU
    obtain ⟨r, hr, hr₀, h⟩ := hz s.val s.property (fun he => hs (Subtype.ext he))
    let r' : VF M := ⟨r, hr⟩
    have hr' : r' ≠ 0 := fun he => hr₀ (congrArg Subtype.val he)
    change f ⁻¹' U ∈ 𝓝[D] a
    exact Filter.mem_of_superset
      (inter_mem_nhdsWithin D (uniformBall_mem_nhds modelValued_compatible a r' hr'))
      (fun x hx => show f x ∈ U from hsub ((hstay r' s).mp h x hx.1 hx.2))
  · intro hf
    refine ⟨z, ⟨⟨a, ha, f a, rfl, rfl⟩, ?_⟩, rfl⟩
    intro s hs hs₀
    let s' : VF M := ⟨s, hs⟩
    have hs' : s' ≠ 0 := fun he => hs₀ (congrArg Subtype.val he)
    have hpre : f ⁻¹' {y | vfValues y ∈ uniformBall (vfValues (f a)) s'.val} ∈ 𝓝[D] a :=
      hf (uniformBall_mem_nhds modelValued_compatible (f a) s' hs')
    obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    obtain ⟨r, hr, hrU⟩ := exists_uniformBall_subset_of_mem_nhds modelValued_compatible a hU
    exact ⟨r.val, r.property, fun he => hr (Subtype.ext he),
      (hstay r s').mpr (fun b hb hb' => hsub ⟨hrU hb', hb⟩)⟩

private theorem coeffClosureFamily_iff (W : Set (Fin k ⊕ Fin n → M)) (c : Fin k → VF M) :
    (∀ x, Sum.elim (vfValues c) x ∈ vfRawClosureFamily W →
      Sum.elim (vfValues c) x ∈ W) ↔ IsClosed (coeffRawFibre W c) := by
  rw [← closure_subset_iff_isClosed]
  have hclosure (x : Fin n → VF M) : Sum.elim (vfValues c) (vfValues x) ∈ vfRawClosureFamily W ↔
      x ∈ closure (coeffRawFibre W c) :=
    mem_vfRawClosure_iff modelValued_compatible {z | Sum.elim (vfValues c) z ∈ W} x
  constructor
  · intro h x hx
    exact h (vfValues x) ((hclosure x).mpr hx)
  · intro h x hx
    have hxvf : x ∈ vfRawUniverse n := hx.1
    let y : Fin n → VF M := fun i => ⟨x i, hxvf i⟩
    exact h ((hclosure y).mp hx)

private theorem coeffOpenFamily_iff (W : Set (Fin k ⊕ Fin n → M)) (c : Fin k → VF M) :
    (∀ x, Sum.elim (vfValues c) x ∈ vfRawClosureFamily
      ({w | w ∘ Sum.inr ∈ vfRawUniverse n} \ W) →
      Sum.elim (vfValues c) x ∉ W) ↔ IsOpen (coeffRawFibre W c) := by
  let C : Set (Fin k ⊕ Fin n → M) := {w | w ∘ Sum.inr ∈ vfRawUniverse n} \ W
  have he : coeffRawFibre C c = (coeffRawFibre W c)ᶜ := by
    ext x
    change ((∀ i, iVF (x i).val) ∧ Sum.elim (vfValues c) (vfValues x) ∉ W) ↔ _
    exact and_iff_right (fun i => (x i).property)
  rw [← isClosed_compl_iff, ← he, ← coeffClosureFamily_iff]
  constructor
  · intro h x hx
    exact ⟨hx.1, h x hx⟩
  · intro h x hx
    exact (h x hx).2

private theorem coeffGood_iff
    {W Z : Set (Fin k ⊕ Fin n → M)} {Γ : Set (Fin k ⊕ (Fin n ⊕ Fin n) → M)}
    {G : (Fin k → VF M) → MvPolynomial (Fin n) (VF M)} {c : Fin k → VF M}
    (hWsort : ∀ w ∈ W, ∀ i, iVF (w i)) (hΓsort : ∀ w ∈ Γ, ∀ i, iVF (w i))
    (hZsort : ∀ w ∈ Z, ∀ i, iVF (w i))
    (hZ : ∀ x : Fin n → VF M,
      Sum.elim (vfValues c) (vfValues x) ∈ Z ↔ MvPolynomial.eval x (G c) = 0) :
    vfValues c ∈ coeffGood W Γ Z ↔ ∃ r, CoeffTubeOn W Γ G c r := by
  let a := vfValues c
  have hC (r : (Fin n → VF M) → Fin n → VF M)
      (hgraph : {w | Sum.elim a w ∈ Γ} =
        vfCorrespondenceGraph (coeffRawFibre W c) (fun x => {r x}))
      (x : Fin n → VF M) (hx : x ∈ coeffRawFibre W c) :
      Sum.elim a (vfValues x) ∈ continuousInputsFamily Γ ↔
        ContinuousWithinAt r (coeffRawFibre W c) x := by
    change vfValues x ∈ continuousInputs {w | Sum.elim a w ∈ Γ} ↔ _
    rw [hgraph]
    exact coeff_mem_continuousInputs_iff _ r x hx
  constructor
  · rintro ⟨_, hd, hu, hclosed, hopen, hcont, hfix, hnear⟩
    have hex (x : Fin n → VF M) (hx : x ∈ coeffRawFibre W c) :
        ∃ y : Fin n → VF M, Sum.elim a (Sum.elim (vfValues x) (vfValues y)) ∈ Γ := by
      obtain ⟨y, hy⟩ := (hd (vfValues x)).mp hx
      exact ⟨fun i => ⟨y i, hΓsort _ hy (.inr (.inr i))⟩, hy⟩
    let r (x : Fin n → VF M) : Fin n → VF M :=
      if hx : x ∈ coeffRawFibre W c then Classical.choose (hex x hx) else 0
    have hr (x : Fin n → VF M) (hx : x ∈ coeffRawFibre W c) :
        Sum.elim a (Sum.elim (vfValues x) (vfValues (r x))) ∈ Γ := by
      simpa only [r, dite_eq_left hx] using (Classical.choose_spec (hex x hx))
    have hGraphVF (x y : Fin n → VF M) :
        Sum.elim a (Sum.elim (vfValues x) (vfValues y)) ∈ Γ ↔
          x ∈ coeffRawFibre W c ∧ y = r x := by
      constructor
      · intro hy
        have hx : x ∈ coeffRawFibre W c := (hd (vfValues x)).mpr ⟨vfValues y, hy⟩
        exact ⟨hx, vfValues_injective (hu (vfValues x) (vfValues y) (vfValues (r x)) hy (hr x hx))⟩
      · rintro ⟨hx, rfl⟩
        exact hr x hx
    have hGraph := (coeffTubeOn_graph_iff (W := W) (c := c) hΓsort).mpr hGraphVF
    refine ⟨r, ⟨hGraph, ⟨(coeffClosureFamily_iff W c).mp hclosed, (coeffOpenFamily_iff W c).mp hopen⟩,
      fun x hx => (hC r hGraph x hx).mp (hcont (vfValues x) hx), ?_, ?_, ?_⟩⟩
    · intro x hx
      obtain ⟨hW, hrx⟩ := (hGraphVF x x).mp (hfix (vfValues x) ((hZ x).mpr hx))
      exact ⟨hW, hrx.symm⟩
    · intro x hx
      exact (hZ (r x)).mp (hnear (vfValues x) (vfValues (r x)) (hr x hx)).1
    · intro x hx
      exact (coeffRawSmall_iff x (r x)).mp (hnear (vfValues x) (vfValues (r x)) (hr x hx)).2
  · rintro ⟨r, hr⟩
    have hGraphRaw (x y : Fin n → M) :
        Sum.elim a (Sum.elim x y) ∈ Γ ↔
          ∃ v ∈ coeffRawFibre W c, vfValues v = x ∧ vfValues (r v) = y := by
      change Sum.elim x y ∈ {w | Sum.elim (vfValues c) w ∈ Γ} ↔ _
      rw [hr.graph]
      constructor
      · rintro ⟨v, hv, t, rfl, he⟩
        exact ⟨v, hv, funext (fun i => congrFun he (.inl i)),
          funext (fun i => congrFun he (.inr i))⟩
      · rintro ⟨v, hv, rfl, rfl⟩
        exact ⟨v, hv, r v, rfl, rfl⟩
    refine ⟨fun i => (c i).property, ?_, ?_, (coeffClosureFamily_iff W c).mpr hr.clopen.1,
      (coeffOpenFamily_iff W c).mpr hr.clopen.2, ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        let v : Fin n → VF M := fun i => ⟨x i, hWsort _ hx (.inr i)⟩
        exact ⟨vfValues (r v), (hGraphRaw _ _).mpr ⟨v, hx, rfl, rfl⟩⟩
      · rintro ⟨y, hy⟩
        obtain ⟨v, hv, he, _⟩ := (hGraphRaw x y).mp hy
        exact he ▸ hv
    · intro x y z hy hz
      obtain ⟨v, _, he, rfl⟩ := (hGraphRaw x y).mp hy
      obtain ⟨u, _, he', rfl⟩ := (hGraphRaw x z).mp hz
      rw [vfValues_injective (he.trans he'.symm)]
    · intro x hx
      let v : Fin n → VF M := fun i => ⟨x i, hWsort _ hx (.inr i)⟩
      have hv : v ∈ coeffRawFibre W c := hx
      exact (hC r hr.graph v hv).mpr (hr.cont v hv)
    · intro x hx
      let v : Fin n → VF M := fun i => ⟨x i, hZsort _ hx (.inr i)⟩
      obtain ⟨hv, he⟩ := hr.fixes v ((hZ v).mp hx)
      exact (hGraphRaw x x).mpr ⟨v, hv, rfl, congrArg vfValues he⟩
    · intro x y hxy
      obtain ⟨v, hv, rfl, rfl⟩ := (hGraphRaw x y).mp hxy
      exact ⟨(hZ (r v)).mpr (hr.lands v hv), (coeffRawSmall_iff v (r v)).mpr (hr.small v hv)⟩

private def coeffRawVF {ι : Type} : Set (ι → M) :=
  {z | ∀ i, iVF (z i)}

omit [M ⊨ Axioms.ACVF] in
private theorem coeffRawVF_definable (S : Set M) {ι : Type} [Finite ι] :
    S.Definable LRV (coeffRawVF (M := M) (ι := ι)) := by
  have h (i : ι) : S.Definable LRV {z : ι → M | iVF (z i)} := by
    have hh := (SpecialTransformations.Section8.vfRawUniverse_definable S 1).preimage_comp
      (fun _ : Fin 1 => i)
    convert hh using 1
    ext z
    change iVF (z i) ↔ ∀ j : Fin 1, iVF (z i)
    simp
  convert Set.definable_iInter_of_finite h using 1
  ext z
  simp [coeffRawVF]

/-- A definable VF set over the setting expanded by a tuple is a fibre of a set
defined over the original setting. -/
private theorem coeffPromote (S : Setting M) (c : Fin k → VF M) {ι : Type} [Finite ι]
    (A : Set (ι → M)) (hA : ((ext0 S c).C.base : Set M).Definable LRV A)
    (hsort : ∀ z ∈ A, ∀ i, iVF (z i)) :
    ∃ R : Set (Fin k ⊕ ι → M), (S.C.base : Set M).Definable LRV R ∧
      (∀ z ∈ R, ∀ i, iVF (z i)) ∧ {z | Sum.elim (vfValues c) z ∈ R} = A := by
  have hA' := definable_finite_index_parameter_descent _ hA (ext0_definable S c)
  obtain ⟨Q, hQ, hSection⟩ :=
    SpecialTransformations.ModelTheory.promote_definable_tuple_fibre LRV (S.C.base : Set M)
      (vfValues c) A hA'
  let R : Set (Fin k ⊕ ι → M) := {z | (z ∘ Sum.inl, z ∘ Sum.inr) ∈ Q}
  refine ⟨R ∩ coeffRawVF, hQ.inter (coeffRawVF_definable _), fun _ hz => hz.2, ?_⟩
  ext z
  change (Sum.elim (vfValues c) z ∈ R ∧ ∀ i, iVF (Sum.elim (vfValues c) z i)) ↔ z ∈ A
  have hmem : Sum.elim (vfValues c) z ∈ R ↔ z ∈ A := by
    simpa [R] using Set.ext_iff.mp hSection z
  constructor
  · exact fun hz => hmem.mp hz.1
  · intro hz
    refine ⟨hmem.mpr hz, ?_⟩
    rintro (i | i)
    · exact (c i).property
    · exact hsort z hz i

private theorem coeffZeroTube (S : Setting M) :
    Nonempty (PolyTube S (0 : MvPolynomial (Fin n) (VF M))) := by
  have hEq (i : Fin n) : (S.C.base : Set M).Definable LRV
      {z : Fin n ⊕ Fin n → M | z (.inl i) = z (.inr i)} :=
    (Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV)
  have hd : (S.C.base : Set M).Definable LRV (vfCorrespondenceGraph Set.univ
      (fun x : Fin n → VF M => {x})) := by
    convert (coeffRawVF_definable (S.C.base : Set M)).inter
      (Set.definable_iInter_of_finite hEq) using 1
    ext z
    simp only [Set.mem_inter_iff, coeffRawVF, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨x, -, y, hy, rfl⟩
      subst y
      exact ⟨fun i => by cases i <;> exact Subtype.property _, fun _ => rfl⟩
    · rintro ⟨hz, he⟩
      let x : Fin n → VF M := fun i => ⟨z (.inl i), hz (.inl i)⟩
      refine ⟨x, Set.mem_univ _, x, Set.mem_singleton _, ?_⟩
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact he i
  exact ⟨⟨Set.univ, id, vf_univ_definable _, hd, isClopen_univ, continuous_id.continuousOn,
    fun x _ => ⟨Set.mem_univ _, rfl⟩, fun _ _ => map_zero _, fun x _ i => by simp⟩⟩

private structure CoeffTubeCandidate (S : Setting M) (k n : ℕ) where
  W : Set (Fin k ⊕ Fin n → M)
  Γ : Set (Fin k ⊕ (Fin n ⊕ Fin n) → M)
  W_def : (S.C.base : Set M).Definable LRV W
  Γ_def : (S.C.base : Set M).Definable LRV Γ
  W_sort : ∀ z ∈ W, ∀ i, iVF (z i)
  Γ_sort : ∀ z ∈ Γ, ∀ i, iVF (z i)

private theorem coeffTubeCandidate_exists (S : Setting M)
    (G : (Fin k → VF M) → MvPolynomial (Fin n) (VF M))
    (hG : ∀ c, OverBase (ext0 S c) (G c)) (c : Fin k → VF M) :
    ∃ T : CoeffTubeCandidate S k n, ∃ r, CoeffTubeOn T.W T.Γ G c r := by
  have hTube : Nonempty (PolyTube (ext0 S c) (G c)) := by
    by_cases hz : G c = 0
    · rw [hz]
      exact coeffZeroTube _
    · exact exists_polyTube _ _ (hG c) hz
  obtain ⟨P⟩ := hTube
  obtain ⟨W, hW, hWs, hWf⟩ := coeffPromote S c _ P.W_def (by
    rintro _ ⟨x, _, rfl⟩ i
    exact (x i).property)
  obtain ⟨Γ, hΓ, hΓs, hΓf⟩ := coeffPromote S c _ P.graph_def (by
    rintro _ ⟨x, _, y, _, rfl⟩ (i | i)
    · exact (x i).property
    · exact (y i).property)
  have hfibre : coeffRawFibre W c = P.W := by
    ext x
    exact (Set.ext_iff.mp hWf (vfValues x)).trans vfValues_injective.mem_set_image
  refine ⟨⟨W, Γ, hW, hΓ, hWs, hΓs⟩, P.r, ?_⟩
  exact ⟨by rw [hfibre]; exact hΓf, hfibre.symm ▸ P.clopen, hfibre.symm ▸ P.cont,
    fun x hx => ⟨hfibre.symm ▸ (P.fixes x hx).1, (P.fixes x hx).2⟩,
    fun x hx => P.lands x (hfibre ▸ hx), fun x hx => P.small x (hfibre ▸ hx)⟩

private theorem coeffTubeFiniteCover (S : Setting M)
    (G : (Fin k → VF M) → MvPolynomial (Fin n) (VF M))
    (hG : ∀ c, OverBase (ext0 S c) (G c)) (Z : Set (Fin k ⊕ Fin n → M))
    (hZd : (S.C.base : Set M).Definable LRV Z) (hZs : ∀ z ∈ Z, ∀ i, iVF (z i))
    (hZe : ∀ c x, Sum.elim (vfValues c) (vfValues x) ∈ Z ↔ MvPolynomial.eval x (G c) = 0) :
    ∃ N : ℕ, ∃ T : Fin N → CoeffTubeCandidate S k n,
      ∀ c, ∃ i, vfValues c ∈ coeffGood (T i).W (T i).Γ Z := by
  let good (T : CoeffTubeCandidate S k n) := coeffGood T.W T.Γ Z
  have hgdef (T : CoeffTubeCandidate S k n) : (S.C.base : Set M).Definable LRV (good T) :=
    coeffGood_definable S T.W_def T.Γ_def hZd
  have hcov (z : Fin k → M) (hz : z ∈ vfValues '' (Set.univ : Set (Fin k → VF M))) :
      ∃ U ∈ Set.range good, z ∈ U := by
    obtain ⟨c, _, rfl⟩ := hz
    obtain ⟨T, r, hr⟩ := coeffTubeCandidate_exists S G hG c
    exact ⟨good T, ⟨T, rfl⟩, (coeffGood_iff T.W_sort T.Γ_sort hZs (hZe c)).mpr ⟨r, hr⟩⟩
  obtain ⟨D, hD, hsub, hcover⟩ :=
    definable_finite_subcover_index S.C.saturated (S.C.base : Set M) S.C.small _
      (vf_univ_definable _) (Set.range good) (by rintro _ ⟨T, rfl⟩; exact hgdef T) hcov
  let := hD.fintype
  let e := Fintype.equivFin D
  have hlift (d : D) : ∃ T : CoeffTubeCandidate S k n, good T = d.val := hsub d.property
  choose lift hlift using hlift
  refine ⟨Fintype.card D, fun i => lift (e.symm i), ?_⟩
  intro c
  obtain ⟨U, hU, hc⟩ := hcover (vfValues c) ⟨c, Set.mem_univ _, rfl⟩
  refine ⟨e ⟨U, hU⟩, ?_⟩
  change vfValues c ∈ good (lift (e.symm (e ⟨U, hU⟩)))
  simpa only [Equiv.symm_apply_apply, hlift] using hc

private theorem coeffJointOfCover (S : Setting M)
    (G : (Fin k → VF M) → MvPolynomial (Fin n) (VF M))
    (Z : Set (Fin k ⊕ Fin n → M)) (hZs : ∀ z ∈ Z, ∀ i, iVF (z i))
    (hZe : ∀ c x, Sum.elim (vfValues c) (vfValues x) ∈ Z ↔ MvPolynomial.eval x (G c) = 0)
    {N : ℕ} (T : Fin N → CoeffTubeCandidate S k n)
    (hcover : ∀ c, ∃ i, vfValues c ∈ coeffGood (T i).W (T i).Γ Z)
    (hZd : (S.C.base : Set M).Definable LRV Z) :
    Nonempty (JointTube S G) := by
  let B (i : Fin N) := coeffGood (T i).W (T i).Γ Z
  let U := vfValues '' (Set.univ : Set (Fin k → VF M))
  have hB (i : Fin N) : (S.C.base : Set M).Definable LRV (B i) :=
    coeffGood_definable S (T i).W_def (T i).Γ_def hZd
  have hcov (z : Fin k → M) (hz : z ∈ U) : ∃ i, z ∈ B i := by
    obtain ⟨c, _, rfl⟩ := hz
    exact hcover c
  obtain ⟨first, hfirst, hsub, hpartition, hdisjoint⟩ :=
    exists_disjoint_definable_finite_choice U (vf_univ_definable _) B hB hcov
  have hmem (c : Fin k → VF M) : ∃ i, vfValues c ∈ first i :=
    hpartition _ ⟨c, Set.mem_univ _, rfl⟩
  choose pick hpick using hmem
  have hcell (c : Fin k → VF M) (i : Fin N) : vfValues c ∈ first i ↔ i = pick c :=
    ⟨fun h => hdisjoint i (pick c) _ h (hpick c), fun h => h ▸ hpick c⟩
  obtain ⟨r, hr⟩ : ∃ r : (Fin k → VF M) → (Fin n → VF M) → Fin n → VF M,
      ∀ c, CoeffTubeOn (T (pick c)).W (T (pick c)).Γ G c (r c) := by
    exact Classical.axiomOfChoice fun c =>
      (coeffGood_iff (T (pick c)).W_sort (T (pick c)).Γ_sort hZs (hZe c)).mp ((hsub _ (hpick c)).2)
  let D : Set (Fin k ⊕ Fin n → M) :=
    ⋃ i, (T i).W ∩ (fun z => z ∘ Sum.inl) ⁻¹' first i
  let H : Set (Fin k ⊕ (Fin n ⊕ Fin n) → M) :=
    ⋃ i, (T i).Γ ∩ (fun z => z ∘ Sum.inl) ⁻¹' first i
  have hD := Set.definable_iUnion_of_finite (fun i => (T i).W_def.inter ((hfirst i).preimage_comp Sum.inl))
  have hH := Set.definable_iUnion_of_finite (fun i => (T i).Γ_def.inter ((hfirst i).preimage_comp Sum.inl))
  have hDs : ∀ z ∈ D, ∀ i, iVF (z i) := by
    intro z hz
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion.mp hz
    exact (T i).W_sort z hi
  have hHs : ∀ z ∈ H, ∀ i, iVF (z i) := by
    intro z hz
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion.mp hz
    exact (T i).Γ_sort z hi
  have hDf (c : Fin k → VF M) (z : Fin n → M) :
      Sum.elim (vfValues c) z ∈ D ↔ Sum.elim (vfValues c) z ∈ (T (pick c)).W := by
    simp only [D, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Sum.elim_comp_inl, hcell,
      and_comm, exists_eq_left]
  have hHf (c : Fin k → VF M) (z : Fin n ⊕ Fin n → M) :
      Sum.elim (vfValues c) z ∈ H ↔ Sum.elim (vfValues c) z ∈ (T (pick c)).Γ := by
    simp only [H, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Sum.elim_comp_inl, hcell,
      and_comm, exists_eq_left]
  let e : Fin k ⊕ Fin n ≃ Fin (k + n) := finSumFinEquiv
  let eΓ : (Fin k ⊕ (Fin n ⊕ Fin n)) ≃ (Fin (k + n) ⊕ Fin n) :=
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr e (Equiv.refl _))
  have he (c : Fin k → VF M) (x : Fin n → VF M) :
      vfValues (Fin.append c x) ∘ e = Sum.elim (vfValues c) (vfValues x) := by
    funext i
    rcases i with i | i
    · exact congrArg Subtype.val (Fin.append_left c x i)
    · exact congrArg Subtype.val (Fin.append_right c x i)
  let W : Set (Fin (k + n) → VF M) := {p | vfValues p ∘ e ∈ D}
  let R (p : Fin (k + n) → VF M) := r (p ∘ Fin.castAdd n) (p ∘ Fin.natAdd k)
  have hR (c : Fin k → VF M) (x : Fin n → VF M) : R (Fin.append c x) = r c x := by
    simp [R, Function.comp_def, Fin.append_left, Fin.append_right]
  have hW (c : Fin k → VF M) : coeffFibre W c = coeffRawFibre (T (pick c)).W c := by
    ext x
    change vfValues (Fin.append c x) ∘ e ∈ D ↔ _
    rw [he]
    exact hDf c _
  have hWdef : (S.C.base : Set M).Definable LRV (vfValues '' W) := by
    convert hD.preimage_comp e using 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hz
      have hs (i : Fin (k + n)) : iVF (z i) := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hDs _ hz (e.symm i)
      exact ⟨fun i => ⟨z i, hs i⟩, hz, rfl⟩
  have hpair (p : Fin (k + n) → VF M) (y : Fin n → VF M) :
      Sum.elim (vfValues p) (vfValues y) ∘ eΓ ∈ H ↔ p ∈ W ∧ y = R p := by
    let c := p ∘ Fin.castAdd n
    let x := p ∘ Fin.natAdd k
    have hp : Fin.append c x = p := Fin.append_castAdd_natAdd
    have he' : Sum.elim (vfValues p) (vfValues y) ∘ eΓ =
        Sum.elim (vfValues c) (Sum.elim (vfValues x) (vfValues y)) := by
      rw [← hp]
      funext i
      rcases i with i | (i | i)
      · exact congrArg Subtype.val (Fin.append_left c x i)
      · exact congrArg Subtype.val (Fin.append_right c x i)
      · rfl
    rw [he', hHf c]
    change (Sum.elim (vfValues x) (vfValues y) ∈
      {w | Sum.elim (vfValues c) w ∈ (T (pick c)).Γ}) ↔ _
    rw [(hr c).graph, coeffGraph_mem_iff]
    rw [← hW c]
    change (Fin.append c x ∈ W ∧ y = r c x) ↔ _
    rw [hp]
  have hGraph : (S.C.base : Set M).Definable LRV (vfCorrespondenceGraph W (fun p => {R p})) := by
    convert hH.preimage_comp eΓ using 1
    ext z
    constructor
    · rintro ⟨p, hp, y, hy, rfl⟩
      exact (hpair p y).mpr ⟨hp, Set.mem_singleton_iff.mp hy⟩
    · intro hz
      have hs (i : Fin (k + n) ⊕ Fin n) : iVF (z i) := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hHs _ hz (eΓ.symm i)
      let p : Fin (k + n) → VF M := fun i => ⟨z (.inl i), hs (.inl i)⟩
      let y : Fin n → VF M := fun i => ⟨z (.inr i), hs (.inr i)⟩
      have hzy : Sum.elim (vfValues p) (vfValues y) = z := by
        funext i
        cases i <;> rfl
      rw [← hzy] at hz
      obtain ⟨hp, hy⟩ := (hpair p y).mp hz
      exact ⟨p, hp, y, Set.mem_singleton_iff.mpr hy, hzy⟩
  refine ⟨⟨W, R, hWdef, hGraph, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c
    rw [hW c]
    exact (hr c).clopen
  · intro c
    simpa only [hW c, hR c] using (hr c).cont
  · intro c x hx
    rw [hR c]
    exact ⟨(Set.ext_iff.mp (hW c) x).mpr ((hr c).fixes x hx).1, ((hr c).fixes x hx).2⟩
  · intro c x hx
    rw [hR c]
    exact (hr c).lands x ((Set.ext_iff.mp (hW c) x).mp hx)
  · intro c x hx
    rw [hR c]
    exact (hr c).small x ((Set.ext_iff.mp (hW c) x).mp hx)

/-- A polynomial family with a definable joint zero set admits a definable tube retraction
whose domain is clopen and whose retraction is continuous on each parameter fibre. -/
theorem exists_jointTube (S : Setting M) (G : (Fin k → VF M) → MvPolynomial (Fin n) (VF M))
    (hG : ∀ c, OverBase (ext0 S c) (G c))
    (hZ : (S.C.base : Set M).Definable LRV
      (vfValues '' {p : Fin (k + n) → VF M |
        MvPolynomial.eval (fun i => p (Fin.natAdd k i)) (G (fun i => p (Fin.castAdd n i))) = 0})) :
    Nonempty (JointTube S G) := by
  let A : Set (Fin (k + n) → VF M) :=
    {p | MvPolynomial.eval (fun i => p (Fin.natAdd k i)) (G (fun i => p (Fin.castAdd n i))) = 0}
  let e : Fin k ⊕ Fin n ≃ Fin (k + n) := finSumFinEquiv
  let Z := (fun z : Fin k ⊕ Fin n → M => z ∘ e.symm) ⁻¹' (vfValues '' A)
  have hZd : (S.C.base : Set M).Definable LRV Z := hZ.preimage_comp e.symm
  have hZs (z : Fin k ⊕ Fin n → M) (hz : z ∈ Z) : ∀ i, iVF (z i) := by
    obtain ⟨p, _, hp⟩ : z ∘ e.symm ∈ vfValues '' A := hz
    intro i
    have hi := congrFun hp (e i)
    rw [Function.comp_apply, e.symm_apply_apply] at hi
    rw [← hi]
    exact (p (e i)).property
  have hZe (c : Fin k → VF M) (x : Fin n → VF M) :
      Sum.elim (vfValues c) (vfValues x) ∈ Z ↔ MvPolynomial.eval x (G c) = 0 := by
    have he : Sum.elim (vfValues c) (vfValues x) ∘ e.symm = vfValues (Fin.append c x) := by
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases i with i | i
      · exact (congrArg Subtype.val (Fin.append_left c x i)).symm
      · exact (congrArg Subtype.val (Fin.append_right c x i)).symm
    change Sum.elim (vfValues c) (vfValues x) ∘ e.symm ∈ vfValues '' A ↔ _
    rw [he, vfValues_injective.mem_set_image]
    simp [A, Fin.append_left, Fin.append_right]
  obtain ⟨N, T, hcover⟩ := coeffTubeFiniteCover S G hG Z hZd hZs hZe
  exact coeffJointOfCover S G Z hZs hZe T hcover hZd

variable {l : ℕ}

private theorem coeffPoly_zero_definable_comp (S : Setting M) (m : Fin k → (Fin n →₀ ℕ))
    (σ : Fin k → Fin l) :
    (S.C.base : Set M).Definable LRV
      (vfValues '' {p : Fin (l + n) → VF M |
        MvPolynomial.eval (fun i => p (Fin.natAdd l i))
          (coeffPoly m (fun i => p (Fin.castAdd n (σ i)))) = 0}) := by
  let P : MvPolynomial (Fin (l + n)) S.fieldBase.field :=
    ∑ i, MvPolynomial.X (Fin.castAdd n (σ i)) *
      MvPolynomial.rename (Fin.natAdd l) (MvPolynomial.monomial (m i) 1)
  have heval (p : Fin (l + n) → VF M) :
      MvPolynomial.eval₂Hom S.fieldBase.field.subtype p P =
        MvPolynomial.eval (fun i => p (Fin.natAdd l i))
          (coeffPoly m (fun i => p (Fin.castAdd n (σ i)))) := by
    simp [P, coeffPoly, MvPolynomial.eval₂Hom,
      MvPolynomial.eval₂_rename, MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial,
      Function.comp_def]
  simpa only [heval] using basePolynomial_zero_definable S P

/-- The zero set of the template family is definable over the base. -/
theorem coeffPoly_zero_definable (S : Setting M) (m : Fin k → (Fin n →₀ ℕ)) :
    (S.C.base : Set M).Definable LRV
      (vfValues '' {p : Fin (k + n) → VF M |
        MvPolynomial.eval (fun i => p (Fin.natAdd k i))
          (coeffPoly m (fun i => p (Fin.castAdd n i))) = 0}) := by
  simpa only [id_eq] using coeffPoly_zero_definable_comp S m (id : Fin k → Fin k)

/-- The polynomial family on a fixed monomial template admits a definable tube. -/
theorem exists_coeffJointTube (S : Setting M) (m : Fin k → (Fin n →₀ ℕ)) :
    Nonempty (JointTube S (coeffPoly m)) :=
  exists_jointTube S (coeffPoly m) (coeffPoly_over S m) (coeffPoly_zero_definable S m)

/-- The reindexed template family under a coordinate map admits a definable tube. -/
theorem exists_jointTube_comp (S : Setting M) (m : Fin k → (Fin n →₀ ℕ)) (σ : Fin k → Fin l) :
    Nonempty (JointTube S (fun p : Fin l → VF M => coeffPoly m (p ∘ σ))) := by
  refine exists_jointTube S _ (fun p d => ?_) (coeffPoly_zero_definable_comp S m σ)
  exact reduce_extendVF_le S (ext0 S p) (p ∘ σ) (base_subset_ext0 S p)
    (fun i => coord_mem_ext0 (S := S) p (σ i)) (coeffPoly_over S m (p ∘ σ) d)

end FourierSection5.Bdd

set_option pp.fullNames true
#print axioms FourierSection5.Bdd.exists_jointTube
#print axioms FourierSection5.Bdd.coeffPoly_zero_definable
#print axioms FourierSection5.Bdd.exists_coeffJointTube
#print axioms FourierSection5.Bdd.exists_jointTube_comp
