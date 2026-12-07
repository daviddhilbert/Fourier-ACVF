import FourierSection5.QuestionCUniform
import «section 6».ProperGraphChartContinuity
import «section 7».LiftClasses
import Section8.ContinuityFamilies

/-! Definable tests for the geometry of a parametrized map between bounded objects. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Classical FirstOrder FirstOrder.Language Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open SpecialTransformations.Section8 SpecialTransformations.Milestone0.Transfer

namespace FourierSection5.Bdd.U1GraphGeometry

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {l n r s : ℕ}

private abbrev Parameters (l r s : ℕ) := Fin l ⊕ (Fin r ⊕ Fin s)

private def withLabels
    (R : Set (Fin l ⊕ ((Fin n ⊕ Fin r) ⊕ (Fin n ⊕ Fin s)) → M)) :
    Set (Parameters l r s ⊕ (Fin n ⊕ Fin n) → M) :=
  (fun z => z ∘ fun
    | .inl i => .inl (.inl i)
    | .inr (.inl (.inl i)) => .inr (.inl i)
    | .inr (.inl (.inr i)) => .inl (.inr (.inl i))
    | .inr (.inr (.inl i)) => .inr (.inr i)
    | .inr (.inr (.inr i)) => .inl (.inr (.inr i))) ⁻¹' R

private def inputs {ι : Type} (R : Set (ι ⊕ (Fin n ⊕ Fin n) → M)) :
    Set (ι ⊕ Fin n → M) :=
  {z | ∃ y : Fin n → M, Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) y) ∈ R}

private def swapped {ι : Type} (R : Set (ι ⊕ (Fin n ⊕ Fin n) → M)) :
    Set (ι ⊕ (Fin n ⊕ Fin n) → M) :=
  (fun z => z ∘ Sum.map id Sum.swap) ⁻¹' R

omit [M ⊨ Axioms.ACVF] in
private theorem inputs_definable {ι : Type} [Finite ι] {A : Set M}
    {R : Set (ι ⊕ (Fin n ⊕ Fin n) → M)} (hR : A.Definable LRV R) :
    A.Definable LRV (inputs R) := by
  let e : ι ⊕ (Fin n ⊕ Fin n) → (ι ⊕ Fin n) ⊕ Fin n :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)
  convert (hR.preimage_comp e).exists_of_finite using 1
  ext z
  apply exists_congr
  intro y
  have he : Sum.elim z y ∘ e = Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) y) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  change _ ↔ Sum.elim z y ∘ e ∈ R
  rw [he]

private def failingOpen {ι : Type} (D : Set (ι ⊕ Fin n → M)) : Set (ι ⊕ Fin n → M) :=
  D ∩ vfRawClosureFamily ({z | z ∘ Sum.inr ∈ vfRawUniverse n} \ D)

omit [M ⊨ Axioms.ACVF] in
private theorem failingOpen_definable {ι : Type} {A : Set M} {D : Set (ι ⊕ Fin n → M)}
    (hD : A.Definable LRV D) : A.Definable LRV (failingOpen D) :=
  hD.inter (vfRawClosureFamily_definable ((vfRawUniverse_definable A n).preimage_comp Sum.inr |>.sdiff hD))

private def extendGraph {ι : Type} (R : Set (ι ⊕ (Fin n ⊕ Fin n) → M)) :
    Set (ι ⊕ (Fin n ⊕ Fin n) → M) :=
  R ∪ {z | Sum.elim (z ∘ Sum.inl) (z ∘ (Sum.inr ∘ Sum.inl)) ∉ inputs R ∧
    z ∘ (Sum.inr ∘ Sum.inl) ∈ vfRawUniverse n ∧ ∀ i : Fin n, z (.inr (.inr i)) = iVFZero}

omit [M ⊨ Axioms.ACVF] in
private theorem extendGraph_definable {ι : Type} [Finite ι] {A : Set M}
    {R : Set (ι ⊕ (Fin n ⊕ Fin n) → M)} (hR : A.Definable LRV R) :
    A.Definable LRV (extendGraph R) := by
  let e : ι ⊕ Fin n → ι ⊕ (Fin n ⊕ Fin n) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let t : LRV.Term (ι ⊕ (Fin n ⊕ Fin n)) := Term.func Fn.vfZero Fin.elim0
  have hfun : (fun v : (ι ⊕ (Fin n ⊕ Fin n)) → M => t.realize v) = fun _ => iVFZero := by
    funext v
    change Structure.funMap (L := LRV) Fn.vfZero (fun i => (Fin.elim0 i : LRV.Term _).realize v) = _
    unfold iVFZero
    congr 1
    funext i
    exact i.elim0
  have hzero : A.DefinableFun LRV (fun _ : (ι ⊕ (Fin n ⊕ Fin n) → M) => iVFZero) := by
    rw [← hfun]
    exact Set.DefinableFun.of_empty t.definableFun_realize
  refine hR.union (((inputs_definable hR).preimage_comp e).compl.inter
    (((vfRawUniverse_definable A n).preimage_comp (Sum.inr ∘ Sum.inl)).inter ?_))
  have hd := Set.definable_iInter_of_finite
    (fun i : Fin n => (Set.DefinableFun.proj LRV (i := .inr (.inr i))).ofPred_eq hzero)
  convert hd using 1
  exact Set.ofPred_forall (fun (i : Fin n) (z : ι ⊕ (Fin n ⊕ Fin n) → M) =>
    z (.inr (.inr i)) = iVFZero)

private def failures {ι : Type} (R : Set (ι ⊕ (Fin n ⊕ Fin n) → M)) :
    Set (ι ⊕ Fin n → M) :=
  (failingOpen (inputs R) ∪ failingOpen (inputs (swapped R))) ∪
    (inputs R \ continuousInputsFamily (extendGraph R))

omit [M ⊨ Axioms.ACVF] in
private theorem failures_definable {ι : Type} [Finite ι] {A : Set M}
    {R : Set (ι ⊕ (Fin n ⊕ Fin n) → M)} (hR : A.Definable LRV R) :
    A.Definable LRV (failures R) :=
  ((failingOpen_definable (inputs_definable hR)).union
    (failingOpen_definable (inputs_definable (hR.preimage_comp (Sum.map id Sum.swap))))).union
      ((inputs_definable hR).sdiff (continuousInputsFamily_definable (extendGraph_definable hR)))

/-- No fixed-label fibre of the graph fails source openness, range openness or continuity. -/
def graphGeometryLocus
    (R : Set (Fin l ⊕ ((Fin n ⊕ Fin r) ⊕ (Fin n ⊕ Fin s)) → M)) :
    Set (Fin l → M) :=
  ((fun z : Parameters l r s ⊕ Fin n → M => z ∘ (Sum.inl ∘ Sum.inl)) ''
    failures (withLabels R))ᶜ

omit [M ⊨ Axioms.ACVF] in
theorem graphGeometryLocus_definable {A : Set M}
    {R : Set (Fin l ⊕ ((Fin n ⊕ Fin r) ⊕ (Fin n ⊕ Fin s)) → M)}
    (hR : A.Definable LRV R) : A.Definable LRV (graphGeometryLocus R) :=
  ((failures_definable (hR.preimage_comp _)).image_comp _).compl

private theorem failingOpen_at {ι : Type} (D : Set (ι ⊕ Fin n → M)) (q : ι → M)
    (x : Fin n → VF M) :
    Sum.elim q (vfValues x) ∈ failingOpen D ↔
      x ∈ {y | Sum.elim q (vfValues y) ∈ D} ∧
      x ∈ closure ({y : Fin n → VF M | Sum.elim q (vfValues y) ∈ D}ᶜ) := by
  change (_ ∧ vfValues x ∈ vfRawClosure {w | Sum.elim q w ∈
    {z | z ∘ Sum.inr ∈ vfRawUniverse n} \ D}) ↔ _
  rw [mem_vfRawClosure_iff modelValued_compatible]
  have he : {y : Fin n → VF M | vfValues y ∈
      {w | Sum.elim q w ∈ {z | z ∘ Sum.inr ∈ vfRawUniverse n} \ D}} =
      {y : Fin n → VF M | Sum.elim q (vfValues y) ∈ D}ᶜ := by
    ext y
    exact and_iff_right (fun i => (y i).property)
  rw [he]
  rfl

variable {T : Setting M}
variable {R : Set (Fin l ⊕ ((Fin n ⊕ Fin r) ⊕ (Fin n ⊕ Fin s)) → M)}

private theorem row_raw {A : DefSet (rawMixedSpace (M := M) n r) (T.C.base : Set M)}
    {B : DefSet (rawMixedSpace (M := M) n s) (T.C.base : Set M)}
    {a : Fin l → M} {f : Map A B}
    (hR : {z | Sum.elim a z ∈ R} = rawMixedMapGraph f)
    (u : Fin r → M) (v : Fin s → M) (x y : Fin n → M) :
    Sum.elim (Sum.elim a (Sum.elim u v)) (Sum.elim x y) ∈ withLabels R ↔
      Sum.elim (Sum.elim x u) (Sum.elim y v) ∈ rawMixedMapGraph f := by
  rw [← hR]
  have he : Sum.elim (Sum.elim a (Sum.elim u v)) (Sum.elim x y) ∘
      (fun
        | .inl i => .inl (.inl i)
        | .inr (.inl (.inl i)) => .inr (.inl i)
        | .inr (.inl (.inr i)) => .inl (.inr (.inl i))
        | .inr (.inr (.inl i)) => .inr (.inr i)
        | .inr (.inr (.inr i)) => .inl (.inr (.inr i))) =
      Sum.elim a (Sum.elim (Sum.elim x u) (Sum.elim y v)) := by
    funext i
    rcases i with i | ((i | i) | (i | i)) <;> rfl
  change _ ∈ _ ↔ Sum.elim a (Sum.elim (Sum.elim x u) (Sum.elim y v)) ∈ R
  rw [← he]
  rfl

private theorem row_typed {A : DefSet (rawMixedSpace (M := M) n r) (T.C.base : Set M)}
    {B : DefSet (rawMixedSpace (M := M) n s) (T.C.base : Set M)}
    {a : Fin l → M} {f : Map A B}
    (hR : {z | Sum.elim a z ∈ R} = rawMixedMapGraph f)
    (u : Fin r → RVInfinity M) (v : Fin s → RVInfinity M) (w : Fin n ⊕ Fin n → M) :
    Sum.elim (Sum.elim a (Sum.elim (rvValues u) (rvValues v))) w ∈ withLabels R ↔
      ∃ x y, graphFibre f u v x y ∧ Sum.elim (vfValues x) (vfValues y) = w := by
  have he := row_raw hR (rvValues u) (rvValues v) (w ∘ Sum.inl) (w ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at he
  refine he.trans ⟨?_, ?_⟩
  · intro hw
    obtain ⟨p, hp⟩ := (rawMixedMapGraph_iff f _).mp hw
    have hu : p.val.2 = u := rvValues_injective
      (funext (fun i => congrFun hp (.inl (.inr i))))
    have hv : (f p).val.2 = v := rvValues_injective
      (funext (fun i => congrFun hp (.inr (.inr i))))
    refine ⟨p.val.1, (f p).val.1, ⟨p, Prod.ext rfl hu, Prod.ext rfl hv⟩, ?_⟩
    funext i
    rcases i with i | i
    · exact congrFun hp (.inl (.inl i))
    · exact congrFun hp (.inr (.inl i))
  · rintro ⟨x, y, hxy, rfl⟩
    exact (rawMixedMapGraph_at f (x, u) (y, v)).mpr hxy

omit [M ⊨ Axioms.ACVF] in
private theorem inputs_at {ι : Type} {G : Set (ι ⊕ (Fin n ⊕ Fin n) → M)}
    {q : ι → M} {H : (Fin n → VF M) → (Fin n → VF M) → Prop}
    (hG : ∀ w, Sum.elim q w ∈ G ↔
      ∃ x y, H x y ∧ Sum.elim (vfValues x) (vfValues y) = w)
    (x : Fin n → VF M) :
    Sum.elim q (vfValues x) ∈ inputs G ↔ ∃ y, H x y := by
  change (∃ y, Sum.elim q (Sum.elim (vfValues x) y) ∈ G) ↔ _
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x',y',h,he⟩ := (hG _).mp hy
    have hx : x' = x := vfValues_injective (funext (fun i => congrFun he (.inl i)))
    exact ⟨y', hx ▸ h⟩
  · rintro ⟨y, hy⟩
    exact ⟨vfValues y, (hG _).mpr ⟨x, y, hy, rfl⟩⟩

omit [M ⊨ Axioms.ACVF] in
private theorem swap_at {ι : Type} {G : Set (ι ⊕ (Fin n ⊕ Fin n) → M)}
    {q : ι → M} {H : (Fin n → VF M) → (Fin n → VF M) → Prop}
    (hG : ∀ w, Sum.elim q w ∈ G ↔
      ∃ x y, H x y ∧ Sum.elim (vfValues x) (vfValues y) = w) (w : Fin n ⊕ Fin n → M) :
    Sum.elim q w ∈ swapped G ↔ ∃ y x, H x y ∧ Sum.elim (vfValues y) (vfValues x) = w := by
  have he : Sum.elim q w ∘ Sum.map id Sum.swap = Sum.elim q (w ∘ Sum.swap) := by
    funext i
    cases i <;> rfl
  change Sum.elim q w ∘ Sum.map id Sum.swap ∈ G ↔ _
  rw [he, hG]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hxy, h⟩
    refine ⟨y, x, hxy, funext fun i => ?_⟩
    cases i with
    | inl i => exact congrFun h (.inr i)
    | inr i => exact congrFun h (.inl i)
  · rintro ⟨y, x, hxy, h⟩
    refine ⟨x, y, hxy, funext fun i => ?_⟩
    cases i with
    | inl i => exact congrFun h (.inr i)
    | inr i => exact congrFun h (.inl i)

private theorem extendGraph_at {ι : Type} {G : Set (ι ⊕ (Fin n ⊕ Fin n) → M)}
    {q : ι → M} {H : (Fin n → VF M) → (Fin n → VF M) → Prop}
    (hG : ∀ w, Sum.elim q w ∈ G ↔
      ∃ x y, H x y ∧ Sum.elim (vfValues x) (vfValues y) = w)
    (f : (Fin n → VF M) → (Fin n → VF M))
    (hfun : ∀ x y, H x y ↔ (∃ y', H x y') ∧ f x = y)
    (hzero : ∀ x, (¬ ∃ y, H x y) → f x = 0) :
    {w | Sum.elim q w ∈ extendGraph G} = vfGraph f := by
  ext w
  change (Sum.elim q w ∈ G ∨
    (Sum.elim q (w ∘ Sum.inl) ∉ inputs G ∧ w ∘ Sum.inl ∈ vfRawUniverse n ∧
      ∀ i, w (.inr i) = iVFZero)) ↔
    ∃ x, Sum.elim (vfValues x) (vfValues (f x)) = w
  rw [hG]
  constructor
  · rintro (⟨x, y, hxy, rfl⟩ | ⟨hn, hs, hz⟩)
    · exact ⟨x, by rw [(hfun x y).mp hxy |>.2]⟩
    · let x : Fin n → VF M := fun i => ⟨w (.inl i), hs i⟩
      have hn' : ¬ ∃ y, H x y := fun hy => hn ((inputs_at hG x).mpr hy)
      refine ⟨x, ?_⟩
      rw [hzero x hn']
      funext i
      rcases i with i | i
      · rfl
      · exact (hz i).symm
  · rintro ⟨x, rfl⟩
    by_cases hx : ∃ y, H x y
    · exact Or.inl ⟨x, f x, (hfun x (f x)).mpr ⟨hx, rfl⟩, rfl⟩
    · exact Or.inr ⟨(inputs_at hG x).not.mpr hx, fun i => (x i).property,
        fun i => by rw [hzero x hx]; rfl⟩


private theorem failures_at {A : DefSet (rawMixedSpace (M := M) n r) (T.C.base : Set M)}
    {B : DefSet (rawMixedSpace (M := M) n s) (T.C.base : Set M)}
    {a : Fin l → M} {f : Map A B}
    (hR : {z | Sum.elim a z ∈ R} = rawMixedMapGraph f)
    (u : Fin r → RVInfinity M) (v : Fin s → RVInfinity M) (x : Fin n → VF M) :
    Sum.elim (Sum.elim a (Sum.elim (rvValues u) (rvValues v))) (vfValues x) ∈ failures (withLabels R) ↔
      ((x ∈ graphFibreSource f u v ∧ x ∈ closure (graphFibreSource f u v)ᶜ) ∨
        (x ∈ graphFibreRange f u v ∧ x ∈ closure (graphFibreRange f u v)ᶜ)) ∨
        (x ∈ graphFibreSource f u v ∧ ¬ ContinuousAt (graphFibreMap f u v) x) := by
  let q := Sum.elim a (Sum.elim (rvValues u) (rvValues v))
  let G := withLabels R
  have hG := row_typed hR u v
  have hs : {y : Fin n → VF M | Sum.elim q (vfValues y) ∈ inputs G} = graphFibreSource f u v :=
    Set.ext (inputs_at hG)
  have hr : {y : Fin n → VF M | Sum.elim q (vfValues y) ∈ inputs (swapped G)} = graphFibreRange f u v :=
    Set.ext (inputs_at (swap_at hG))
  have hcont : Sum.elim q (vfValues x) ∈ continuousInputsFamily (extendGraph G) ↔
      ContinuousAt (graphFibreMap f u v) x := by
    change vfValues x ∈ continuousInputs {w | Sum.elim q w ∈ extendGraph G} ↔ _
    rw [extendGraph_at hG (graphFibreMap f u v) ?_ ?_]
    · exact mem_continuousInputs_iff modelValued_compatible _ _
    · intro x y
      constructor
      · intro hxy
        exact ⟨⟨y, hxy⟩, graphFibre_functional f u v (graphFibreMap_graph f u v ⟨y, hxy⟩) hxy⟩
      · rintro ⟨hx, rfl⟩
        exact graphFibreMap_graph f u v hx
    · intro x hx
      exact dite_eq_right hx
  change ((Sum.elim q (vfValues x) ∈ failingOpen (inputs G) ∨
    Sum.elim q (vfValues x) ∈ failingOpen (inputs (swapped G))) ∨
    (Sum.elim q (vfValues x) ∈ inputs G ∧
      Sum.elim q (vfValues x) ∉ continuousInputsFamily (extendGraph G))) ↔ _
  rw [failingOpen_at, failingOpen_at, hs, hr, inputs_at hG, hcont]
  rfl

private theorem parameterOfFailure {A : DefSet (rawMixedSpace (M := M) n r) (T.C.base : Set M)}
    {B : DefSet (rawMixedSpace (M := M) n s) (T.C.base : Set M)}
    {a : Fin l → M} {f : Map A B}
    (hR : {z | Sum.elim a z ∈ R} = rawMixedMapGraph f)
    (z : Parameters l r s ⊕ Fin n → M) (hz : z ∈ failures (withLabels R))
    (ha : z ∘ (Sum.inl ∘ Sum.inl) = a) :
    ∃ (u : Fin r → RVInfinity M) (v : Fin s → RVInfinity M) (x : Fin n → VF M),
      z = Sum.elim (Sum.elim a (Sum.elim (rvValues u) (rvValues v))) (vfValues x) := by
  let u : Fin r → M := fun i => z (.inl (.inr (.inl i)))
  let v : Fin s → M := fun i => z (.inl (.inr (.inr i)))
  let x : Fin n → M := z ∘ Sum.inr
  let q := Sum.elim a (Sum.elim u v)
  have hq : z ∘ Sum.inl = q := by
    funext i
    rcases i with i | (i | i)
    · exact congrFun ha i
    · rfl
    · rfl
  have rawSorted (x y : Fin n → M) (h : Sum.elim q (Sum.elim x y) ∈ withLabels R) :
      (∀ i, iRV (u i)) ∧ (∀ i, iRV (v i)) ∧ (∀ i, iVF (x i)) ∧ (∀ i, iVF (y i)) := by
    obtain ⟨p, hp⟩ := (rawMixedMapGraph_iff f _).mp ((row_raw hR u v x y).mp h)
    have hu (i) : (p.val.2 i).val = u i := congrFun hp (.inl (.inr i))
    have hv (i) : ((f p).val.2 i).val = v i := congrFun hp (.inr (.inr i))
    have hx (i) : (p.val.1 i).val = x i := congrFun hp (.inl (.inl i))
    have hy (i) : ((f p).val.1 i).val = y i := congrFun hp (.inr (.inl i))
    exact ⟨fun i => hu i ▸ (p.val.2 i).property, fun i => hv i ▸ ((f p).val.2 i).property,
      fun i => hx i ▸ (p.val.1 i).property, fun i => hy i ▸ ((f p).val.1 i).property⟩
  have hSorted : (∀ i, iRV (u i)) ∧ (∀ i, iRV (v i)) ∧ (∀ i, iVF (x i)) := by
    have hIn : z ∈ inputs (withLabels R) ∨ z ∈ inputs (swapped (withLabels R)) := by
      rcases hz with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
    rcases hIn with ⟨y, hy⟩ | ⟨y, hy⟩
    · change Sum.elim (z ∘ Sum.inl) (Sum.elim x y) ∈ withLabels R at hy
      rw [hq] at hy
      exact ⟨(rawSorted x y hy).1, (rawSorted x y hy).2.1, (rawSorted x y hy).2.2.1⟩
    · change Sum.elim (z ∘ Sum.inl) (Sum.elim x y) ∈ swapped (withLabels R) at hy
      rw [hq] at hy
      have he : Sum.elim q (Sum.elim x y) ∘ Sum.map id Sum.swap =
          Sum.elim q (Sum.elim y x) := by
        funext i
        rcases i with i | (i | i) <;> rfl
      change Sum.elim q (Sum.elim x y) ∘ Sum.map id Sum.swap ∈ withLabels R at hy
      rw [he] at hy
      exact ⟨(rawSorted y x hy).1, (rawSorted y x hy).2.1, (rawSorted y x hy).2.2.2⟩
  refine ⟨fun i => ⟨u i, hSorted.1 i⟩, fun i => ⟨v i, hSorted.2.1 i⟩,
    fun i => ⟨x i, hSorted.2.2 i⟩, ?_⟩
  funext i
  cases i with
  | inl i => exact congrFun hq i
  | inr i => rfl

/-- For a bijection between proper invariant carriers, the raw tests are equivalent
to proper covariance and continuity of the map and its inverse. -/
theorem graphGeometryLocus_at (T : Setting M)
    {A : DefSet (rawMixedSpace (M := M) n r) (T.C.base : Set M)}
    {B : DefSet (rawMixedSpace (M := M) n s) (T.C.base : Set M)}
    (a : Fin l → M) (f : Map A B)
    (hR : {z | Sum.elim a z ∈ R} = rawMixedMapGraph f)
    (hf : Function.Bijective f)
    (hA : ProperInvariant (T.C.base : Set M) A.carrier)
    (hB : ProperInvariant (T.C.base : Set M) B.carrier) :
    a ∈ graphGeometryLocus R ↔ ProperCovariantHomeomorphism (G := ModelValueGroup M) f := by
  have noFailure :
      a ∈ graphGeometryLocus R ↔
        ∀ (u : Fin r → RVInfinity M) (v : Fin s → RVInfinity M) (x : Fin n → VF M),
          Sum.elim (Sum.elim a (Sum.elim (rvValues u) (rvValues v))) (vfValues x) ∉
            failures (withLabels R) := by
    constructor
    · intro h u v x hBad
      exact h ⟨_, hBad, rfl⟩
    · intro h hBad
      obtain ⟨z, hz, ha⟩ := hBad
      obtain ⟨u, v, x, rfl⟩ := parameterOfFailure hR z hz ha
      exact h u v x hz
  rw [noFailure]
  constructor
  · intro h
    have hOpen (u : Fin r → RVInfinity M) (v : Fin s → RVInfinity M) :
        IsOpen (graphFibreSource f u v) ∧ IsOpen (graphFibreRange f u v) := by
      constructor
      · apply interior_eq_iff_isOpen.mp
        refine Set.Subset.antisymm interior_subset (fun x hx => ?_)
        by_contra hn
        exact h u v x ((failures_at hR u v x).mpr (Or.inl (Or.inl ⟨hx, by rwa [closure_compl]⟩)))
      · apply interior_eq_iff_isOpen.mp
        refine Set.Subset.antisymm interior_subset (fun x hx => ?_)
        by_contra hn
        exact h u v x ((failures_at hR u v x).mpr (Or.inl (Or.inr ⟨hx, by rwa [closure_compl]⟩)))
    have hcont : ContinuousOnGraphFibres (G := ModelValueGroup M) f := by
      intro u v x hx
      apply ContinuousAt.continuousWithinAt
      by_contra hn
      exact h u v x ((failures_at hR u v x).mpr (Or.inr ⟨hx, hn⟩))
    have hc := (lemma_6_7 T.C.model00 T.hc T.C.uncountable T.C.saturated
      modelValued_compatible f hf.2 hA hB hcont (fun u v => (hOpen u v).1)).2 hf.1
      (fun u v => (hOpen u v).2)
    exact properHomeomorphism_of_properCovariant T.C.model00 T.hc DiamondIntegral.Section7.LiftClasses.lin T.C.uncountable
      T.C.saturated modelValued_compatible T.C.small T.nontrivialGamma f hc hf hcont
  · intro h u v x hBad
    obtain ⟨α, β, _, _, hs, hr, _⟩ := h.covariant.radii u v
    have hS := (hs.isClopen (G := ModelValueGroup M) modelValued_compatible).isOpen
    have hR' := (hr.isClopen (G := ModelValueGroup M) modelValued_compatible).isOpen
    have hC := (h.graphFibreMap_continuous modelValued_compatible u v).continuousAt (x := x)
    rcases (failures_at hR u v x).mp hBad with (⟨hx, hclose⟩ | ⟨hx, hclose⟩) | ⟨_, hn⟩
    · rw [closure_compl, hS.interior_eq] at hclose
      exact hclose hx
    · rw [closure_compl, hR'.interior_eq] at hclose
      exact hclose hx
    · exact hn hC

end FourierSection5.Bdd.U1GraphGeometry

#print axioms FourierSection5.Bdd.U1GraphGeometry.graphGeometryLocus_definable
#print axioms FourierSection5.Bdd.U1GraphGeometry.graphGeometryLocus_at
