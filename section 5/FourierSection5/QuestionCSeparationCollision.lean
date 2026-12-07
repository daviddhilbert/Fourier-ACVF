import FourierSection5.QuestionCSeparationCertificate
import FourierSection5.QuestionCSeparationWeights
import FourierSection5.QuestionCSeparationInactive

/-! First-order descriptions of the bounded measured charts in a collision. -/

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
open DiamondIntegral.Section4 DiamondIntegral.Section4.FiniteTupleBlocks
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section7

namespace FourierSection5.Bdd

private def collisionNonzeroRV {I : Type} (i : I) : LRV.Formula I :=
  Relations.formula₁ (L := LRV) Rel.memRV (.var i) ⊓ ((Term.var i).equal (Term.func Fn.rvZero Fin.elim0)).not

private theorem collisionNonzeroRV_realize {M I : Type} [LRV.Structure M] (p : I → M) (i : I) :
    (collisionNonzeroRV i).Realize p ↔ NonzeroRV (p i) := by
  have hz : (Term.func Fn.rvZero Fin.elim0 : LRV.Term I).realize p = iRVZero := by
    rw [Term.realize_func]
    exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)
  simp only [collisionNonzeroRV, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, hz, NonzeroRV, iRV]

private def collisionRVLe {I : Type} (i j : I) : LRV.Formula I :=
  Relations.formula₂ (L := LRV) Rel.rvLe (.var i) (.var j)

private theorem collisionRVLe_realize {M I : Type} [LRV.Structure M] (p : I → M) (i j : I) :
    (collisionRVLe i j).Realize p ↔ iLe (p i) (p j) := by
  simp only [collisionRVLe, Formula.realize_rel₂, Term.realize_var, iLe]

private def collisionSameValue {I : Type} (i j : I) : LRV.Formula I :=
  collisionRVLe i j ⊓ collisionRVLe j i

private theorem collisionSameValue_realize {M I : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (p : I → M) (i j : I) (hi : NonzeroRV (p i)) (hj : NonzeroRV (p j)) :
    (collisionSameValue i j).Realize p ↔ codeValue (p i) = codeValue (p j) := by
  simp only [collisionSameValue, Formula.realize_inf, collisionRVLe_realize,
    original_le_codeValue_iff _ _ hi hj, original_le_codeValue_iff _ _ hj hi, le_antisymm_iff]

/-- Formulas for the domain, coordinate graph, and RV pullback of the volume graph of a chart. -/
structure SeparationChartFormula (I : Type) (m k : ℕ) where
  domain : LRV.Formula (I ⊕ Fin m)
  coordinate : LRV.Formula (I ⊕ (Fin m ⊕ Fin k))
  volume : LRV.Formula (I ⊕ (Fin m ⊕ Unit))
  fibreBound : ℕ

namespace SeparationChartFormula

variable {I : Type} {m k : ℕ} (C : SeparationChartFormula I m k)

private def volumeCondition : LRV.Formula I :=
  let dom := C.domain.relabel (Sum.map id (Sum.inl : Fin m → Fin m ⊕ (Unit ⊕ Unit)))
  let v₁ := C.volume.relabel (Sum.map id (Sum.map id (Sum.inl : Unit → Unit ⊕ Unit)))
  let v₂ := C.volume.relabel (Sum.map id (Sum.map id (Sum.inr : Unit → Unit ⊕ Unit)))
  let t := Sum.inr (Sum.inr (Sum.inl ()))
  let s := Sum.inr (Sum.inr (Sum.inr ()))
  let fibre := (v₁.imp
    (dom ⊓ collisionNonzeroRV t ⊓
      v₂.iff (collisionNonzeroRV s ⊓ collisionSameValue s t))).iAlls _
  let total := (C.domain.imp
    ((C.volume.relabel (Equiv.sumAssoc I (Fin m) Unit).symm).iExs Unit)).iAlls (Fin m)
  total ⊓ fibre

private def boundCondition : LRV.Formula I :=
  let dom := C.domain.relabel (fun i => match i with
    | .inl j => .inl (.inl j)
    | .inr j => .inr j)
  let b (j : Fin 2) : (I ⊕ Fin 2) ⊕ Fin m := .inl (.inr j)
  let coord := Formula.iInf fun j : Fin m =>
    (collisionNonzeroRV (.inr j)).imp
      (collisionRVLe (b 0) (.inr j) ⊓ collisionRVLe (.inr j) (b 1))
  let proper := Formula.iInf fun j : Fin 2 => collisionNonzeroRV (.inr j : I ⊕ Fin 2)
  (proper ⊓ (dom.imp coord).iAlls (Fin m)).iExs (Fin 2)

/-- A first-order assertion that the three formulas define a bounded measured chart. -/
def valid : LRV.Formula I :=
  separationChartCoordinateFormula C.fibreBound C.domain C.coordinate ⊓
    C.volumeCondition ⊓ C.boundCondition

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem volumeCondition_realize (p : I → M) :
    C.volumeCondition.Realize p ↔
      let D (x : Fin m → M) := C.domain.Realize (Sum.elim p x)
      let V (x : Fin m → M) (t : M) := C.volume.Realize (Sum.elim p (Sum.elim x (fun _ => t)))
      (∀ x, D x → ∃ t, V x t) ∧
      (∀ x t, V x t → D x ∧ NonzeroRV t ∧
        ∀ s, V x s ↔ NonzeroRV s ∧ codeValue s = codeValue t) := by
  simp only [volumeCondition, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_relabel, Formula.realize_iff, collisionNonzeroRV_realize,
    Sum.elim_inr]
  have htotal (x : Fin m → M) (y : Unit → M) :
      Sum.elim (Sum.elim p x) y ∘ (Equiv.sumAssoc I (Fin m) Unit).symm =
        Sum.elim p (Sum.elim x (fun _ => y ())) := by
    funext j
    rcases j with j | (j | ⟨⟩) <;> rfl
  have hdom (z : Fin m ⊕ (Unit ⊕ Unit) → M) :
      Sum.elim p z ∘ Sum.map id Sum.inl = Sum.elim p (z ∘ Sum.inl) := by
    funext j
    cases j <;> rfl
  have hleft (z : Fin m ⊕ (Unit ⊕ Unit) → M) :
      Sum.elim p z ∘ Sum.map id (Sum.map id (Sum.inl : Unit → Unit ⊕ Unit)) =
        Sum.elim p (Sum.elim (z ∘ Sum.inl) (fun _ => z (.inr (.inl ())))) := by
    funext j
    rcases j with j | (j | ⟨⟩) <;> rfl
  have hright (z : Fin m ⊕ (Unit ⊕ Unit) → M) :
      Sum.elim p z ∘ Sum.map id (Sum.map id (Sum.inr : Unit → Unit ⊕ Unit)) =
        Sum.elim p (Sum.elim (z ∘ Sum.inl) (fun _ => z (.inr (.inr ())))) := by
    funext j
    rcases j with j | (j | ⟨⟩) <;> rfl
  simp only [htotal, hdom, hleft, hright, and_assoc]
  constructor
  · rintro ⟨ht, hf⟩
    refine ⟨fun x hx => ?_, fun x t hxt => ?_⟩
    · obtain ⟨y, hy⟩ := ht x hx
      exact ⟨y (), hy⟩
    · have h (s : M) := hf (Sum.elim x (Sum.elim (fun _ => t) (fun _ => s))) hxt
      exact ⟨(h t).1, (h t).2.1, fun s => (h s).2.2.trans
        (and_congr_right fun hs => collisionSameValue_realize _ _ _ hs (h s).2.1)⟩
  · rintro ⟨ht, hf⟩
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · obtain ⟨t, ht⟩ := ht x hx
      exact ⟨fun _ => t, ht⟩
    · obtain ⟨hd, ht, he⟩ := hf _ _ hz
      exact ⟨hd, ht, (he _).trans
        (and_congr_right fun hs => (collisionSameValue_realize (Sum.elim p z) (.inr (.inr (.inr ())))
          (.inr (.inr (.inl ()))) hs ht).symm)⟩

private theorem boundCondition_realize (p : I → M) :
    C.boundCondition.Realize p ↔
      ∃ lo hi : Values.Gamma (M := M), ∀ x, C.domain.Realize (Sum.elim p x) →
        ∀ j, NonzeroRV (x j) → lo ≤ codeValue (x j) ∧ codeValue (x j) ≤ hi := by
  simp only [boundCondition, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel, collisionNonzeroRV_realize,
    collisionRVLe_realize, Sum.elim_inl, Sum.elim_inr]
  have he (a : Fin 2 → M) (x : Fin m → M) :
      (Sum.elim (Sum.elim p a) x ∘ fun i : I ⊕ Fin m =>
        match i with | .inl j => .inl (.inl j) | .inr j => .inr j) = Sum.elim p x := by
    funext j
    cases j <;> rfl
  simp only [he]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨codeValue (a 0), codeValue (a 1), fun x hx j hj =>
      ⟨(original_le_codeValue_iff _ _ (ha 0) hj).mp (h x hx j hj).1,
        (original_le_codeValue_iff _ _ hj (ha 1)).mp (h x hx j hj).2⟩⟩
  · rintro ⟨lo, hi, h⟩
    obtain ⟨a, ha, hva⟩ := EndpointLogic.codeValue_surjective lo
    obtain ⟨b, hb, hvb⟩ := EndpointLogic.codeValue_surjective hi
    refine ⟨![a,b], ?_, fun x hx j hj => ?_⟩
    · intro i
      fin_cases i
      · exact ha
      · exact hb
    · change iLe a (x j) ∧ iLe (x j) b
      rw [original_le_codeValue_iff _ _ ha hj, original_le_codeValue_iff _ _ hj hb, hva, hvb]
      exact h x hx j hj

/-- The formulas describe the domain and both graphs of a given bounded measured chart. -/
def Describes {B : Base (M := M)} (A : RVBoundedCharts.BoundedChart B k)
    (F : SeparationChartFormula I A.arity k) (p : I → M) : Prop :=
  (∀ x, F.domain.Realize (Sum.elim p x) ↔ x ∈ A.domain) ∧
  (∀ x y, F.coordinate.Realize (Sum.elim p (Sum.elim x y)) ↔ x ∈ A.domain ∧ A.coordinate x = y) ∧
  (∀ x t, F.volume.Realize (Sum.elim p (Sum.elim x (fun _ => t))) ↔
    x ∈ A.domain ∧ NonzeroRV t ∧ codeValue t = A.volume x)

/-- The domain of the chart is empty. -/
def emptyFormula : LRV.Formula I :=
  (C.domain.iExs (Fin m)).not

/-- The emptiness formula detects the empty chart relation. -/
theorem emptyFormula_realize {B : Base (M := M)} (A : RVBoundedCharts.BoundedChart B k)
    (F : SeparationChartFormula I A.arity k) (p : I → M) (h : Describes A F p) :
    F.emptyFormula.Realize p ↔ A.domain = ∅ := by
  simp only [emptyFormula, Formula.realize_not, Formula.realize_iExs, h.1, not_exists,
    Set.eq_empty_iff_forall_notMem]

private theorem valid_of_describes {B : Base (M := M)} (A : RVBoundedCharts.BoundedChart B k)
    (F : SeparationChartFormula I A.arity k) (p : I → M) (h : Describes A F p)
    (hb : ∀ y, {x | x ∈ A.domain ∧ A.coordinate x = y}.ncard ≤ F.fibreBound) :
    F.valid.Realize p := by
  obtain ⟨hd, hg, hv⟩ := h
  simp only [valid, Formula.realize_inf, separationChartCoordinateFormula_realize,
    volumeCondition_realize, boundCondition_realize, hd, hg, hv]
  refine ⟨⟨⟨A.domain_definable.proper, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rintro x y ⟨hx, rfl⟩
    exact ⟨hx, A.coordinate_proper x hx⟩
  · exact fun x hx => ⟨A.coordinate x, ⟨hx, rfl⟩, fun _ h => h.2.symm⟩
  · exact fun y => ⟨A.finite_fibres y, hb y⟩
  · refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨t, ht, hvt⟩ := EndpointLogic.codeValue_surjective (A.volume x)
      exact ⟨t, hx, ht, hvt⟩
    · rintro x t ⟨hx, ht, he⟩
      exact ⟨hx, ht, fun s => by simp only [hx, true_and, he]⟩
  · obtain ⟨β, hβ⟩ := A.domain_bounded
    exact ⟨β⁻¹, β, hβ⟩

omit [M ⊨ Axioms.ACVF] in
private theorem realization_definable {J : Type} {B : Set M} (p : I → M) (hp : ∀ i, p i ∈ B)
    (F : LRV.Formula (I ⊕ J)) : B.Definable LRV {x | F.Realize (Sum.elim p x)} := by
  refine Set.definable_iff_exists_formula_sum.mpr
    ⟨F.relabel (Sum.map (fun i => (⟨p i, hp i⟩ : B)) id), ?_⟩
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel]
  have he : Sum.elim Subtype.val x ∘ Sum.map (fun i => (⟨p i, hp i⟩ : B)) id =
      Sum.elim p x := by
    funext j
    cases j <;> rfl
  rw [he]

private theorem join_satisfies {X : Type} (Q : X → Prop) (k : ℕ) :
    ∀ (m : ℕ) (x : Fin m → X) (y : Fin k → X),
      (∀ i, Q (x i)) → (∀ j, Q (y j)) → ∀ t, Q (join k m x y t)
  | 0, _, _, _, hy, t => hy t
  | m + 1, x, y, hx, hy, t =>
    Fin.cases (motive := fun t => Q (join k (m + 1) x y t)) (hx 0)
      (fun i => join_satisfies Q k m (Fin.tail x) y (fun j => hx j.succ) hy i) t

/-- Decode a valid chart description over any base containing the parameter tuple. -/
theorem reconstruct (hc : CanonicalStructure.IsCanonical (M := M))
    (B : Base (M := M)) (p : I → M) (hp : ∀ i, p i ∈ B.real) (h : C.valid.Realize p) :
    ∃ A : RVBoundedCharts.BoundedChart B k, ∃ e : m = A.arity, Describes A (e ▸ C) p := by
  simp only [valid, Formula.realize_inf] at h
  obtain ⟨⟨hg, hv⟩, hb⟩ := h
  obtain ⟨f, hf, hs, hproper, hfinite⟩ :=
    separation_reconstruct_coordinate C.fibreBound C.domain C.coordinate p hg
  obtain ⟨ht, hv⟩ := (C.volumeCondition_realize p).mp hv
  obtain ⟨lo, hi, hb⟩ := (C.boundCondition_realize p).mp hb
  let D : Set (Fin m → M) := {x | C.domain.Realize (Sum.elim p x)}
  let v (x : Fin m → M) : Values.Gamma (M := M) :=
    if hx : x ∈ D then codeValue ((ht x hx).choose) else 1
  have hvol (x : Fin m → M) (s : M) :
      C.volume.Realize (Sum.elim p (Sum.elim x (fun _ => s))) ↔
        x ∈ D ∧ NonzeroRV s ∧ codeValue s = v x := by
    by_cases hx : x ∈ D
    · have ht' := hv x ((ht x hx).choose) (ht x hx).choose_spec
      simpa only [v, dite_eq_left hx, hx, true_and] using ht'.2.2 s
    · exact ⟨fun hs => False.elim (hx (hv x s hs).1), fun hs => False.elim (hx hs.1)⟩
  have hgraph : B.real.Definable LRV (RVMeasuredCharts.graphOn D f) := by
    let G := C.coordinate.relabel (Sum.map id
      (Sum.elim (headIndex k m) (tailIndex k m)))
    convert realization_definable p hp G using 1
    ext w
    rw [Set.mem_ofPred_eq, Formula.realize_relabel]
    have he : Sum.elim p w ∘ Sum.map id (Sum.elim (headIndex k m) (tailIndex k m)) =
        Sum.elim p (Sum.elim (w ∘ headIndex k m) (w ∘ tailIndex k m)) := by
      funext j
      rcases j with j | (j | j) <;> rfl
    rw [he, hf]
    rfl
  have hvg : B.real.Definable LRV
      {w : Fin (m + 1) → M | Fin.tail w ∈ D ∧ NonzeroRV (w 0) ∧ codeValue (w 0) = v (Fin.tail w)} := by
    let V := C.volume.relabel (Sum.map id (Sum.elim Fin.succ (fun _ : Unit => (0 : Fin (m + 1)))))
    convert realization_definable p hp V using 1
    ext w
    change _ ↔ V.Realize (Sum.elim p w)
    simp only [V, Formula.realize_relabel]
    have he : Sum.elim p w ∘ Sum.map id (Sum.elim Fin.succ (fun _ : Unit => (0 : Fin (m + 1)))) =
        Sum.elim p (Sum.elim (Fin.tail w) (fun _ => w 0)) := by
      funext j
      rcases j with j | (j | j) <;> rfl
    rw [he, hvol]
    rfl
  let A : RVBoundedCharts.BoundedChart B k :=
    { arity := m
      domain := D
      domain_definable := real_definableOverBase B _ _
        (raw_definableOver_sorted hc B.real _ _ (realization_definable p hp C.domain) hs)
      coordinate := f
      coordinate_definable := real_definableOverBase B _ _
        (raw_definableOver_sorted hc B.real _ _ hgraph (by
          rintro w ⟨hw, he⟩ j
          change iRV (w j)
          have hright (i : Fin k) : iRV ((w ∘ tailIndex k m) i) := by
            rw [← he]
            exact (hproper _ hw i).1
          have hj := join_satisfies iRV k m _ _ (hs _ hw) hright j
          rwa [join_reconstruct] at hj))
      coordinate_proper := hproper
      finite_fibres := fun y => (hfinite y).1
      volume := v
      volume_definable := real_definableOverBase B _ _
        (raw_definableOver_sorted hc B.real _ _ hvg (by
          rintro w ⟨hw, ht, _⟩ j
          exact Fin.cases ht.1 (fun i => hs _ hw i) j))
      domain_bounded := by
        refine ⟨max hi lo⁻¹, fun x hx j hj => ?_⟩
        obtain ⟨hl, hu⟩ := hb x hx j hj
        have hlow : (max hi lo⁻¹)⁻¹ ≤ lo := by
          simpa only [inv_inv] using inv_le_inv_iff.mpr (le_max_right hi lo⁻¹)
        exact ⟨hlow.trans hl, hu.trans (le_max_left hi lo⁻¹)⟩ }
  exact ⟨A, rfl, fun _ => Iff.rfl, hf, hvol⟩

/-- Two bounded charts described by the same formulas have the same annular class. -/
theorem class_eq_of_describes {B : Base (M := M)} (A A' : RVBoundedCharts.BoundedChart B k)
    (e : A.arity = A'.arity) (C : SeparationChartFormula I A.arity k) (p : I → M)
    (hA : Describes A C p) (hA' : Describes A' (e ▸ C) p) :
    annularFreeQuotient B (RVBoundedRing.symbol A) =
      annularFreeQuotient B (RVBoundedRing.symbol A') := by
  rcases A with ⟨⟨a, D, hD, f, hf, hfp, hfin, v, hv⟩, hbound⟩
  rcases A' with ⟨⟨a', D', hD', f', hf', hfp', hfin', v', hv'⟩, hbound'⟩
  change a = a' at e
  subst a'
  let A : RVBoundedCharts.BoundedChart B k := ⟨⟨a, D, hD, f, hf, hfp, hfin, v, hv⟩, hbound⟩
  let A' : RVBoundedCharts.BoundedChart B k := ⟨⟨a, D', hD', f', hf', hfp', hfin', v', hv'⟩, hbound'⟩
  change Describes A C p at hA
  change Describes A' C p at hA'
  have he : D = D' := Set.ext fun x => (hA.1 x).symm.trans (hA'.1 x)
  have coordinate_eq (x : D) : f x.val = f' x.val :=
    ((hA'.2.1 x.val (f x.val)).mp ((hA.2.1 x.val (f x.val)).mpr ⟨x.property, rfl⟩)).2.symm
  have volume_eq (x : D) : v x.val = v' x.val := by
    obtain ⟨t, ht, he⟩ := EndpointLogic.codeValue_surjective (v x.val)
    exact he.symm.trans
      ((hA'.2.2 x.val t).mp ((hA.2.2 x.val t).mpr ⟨x.property, ht, he⟩)).2.2
  have hbij : Set.BijOn id D D' := by
    rw [← he]
    exact Set.bijOn_id D
  let F := RVUnderlyingIsomorphisms.ofMap A.toChart A'.toChart id
    (RVSharpCharts.identity_graph_definable B D hD) hbij
  let iso : RVMeasuredCharts.Iso A.toChart A'.toChart :=
    ⟨F.equiv, F.graph_definable, fun x => by
      change v x.val * ∏ i, codeValue (f x.val i) = v' x.val * ∏ i, codeValue (f' x.val i)
      rw [coordinate_eq x, volume_eq x]⟩
  exact congrArg (RelativeAnnularQuotient.quotient B) (RVBoundedRing.objectClass_iso iso)

omit [M ⊨ Axioms.ACVF] in
private theorem extractFormula {E : Finset M} {J : Type} {A : Set (J → M)}
    (h : (E : Set M).Definable LRV A) :
    ∃ F : LRV.Formula (Fin E.card ⊕ J),
      ∀ x, F.Realize (Sum.elim (fun i => ((E.equivFin).symm i).val) x) ↔ x ∈ A := by
  obtain ⟨F, hF⟩ := Set.definable_iff_exists_formula_sum.mp h
  refine ⟨F.relabel (Sum.map E.equivFin id), fun x => ?_⟩
  rw [Formula.realize_relabel, hF]
  have he : Sum.elim (fun i => ((E.equivFin).symm i).val) x ∘ Sum.map E.equivFin id =
      Sum.elim Subtype.val x := by
    funext j
    cases j <;> simp
  rw [he]
  rfl

private theorem join_comp_for_collision {X Y : Type} (k m : ℕ) (f : X → Y)
    (x : Fin m → X) (y : Fin k → X) :
    f ∘ join k m x y = join k m (f ∘ x) (f ∘ y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (Fin.tail x)) j

/-- Extract a single finite parameter tuple for the domain, coordinate graph, and volume
graph of a bounded chart over a setting base. -/
theorem ofChart (T : Setting M) (A : RVBoundedCharts.BoundedChart (LiftClasses.BT T.C.base) k) :
    ∃ (n : ℕ) (C : SeparationChartFormula (Fin n) A.arity k) (p : Fin n → M),
      (∀ i, p i ∈ qcBase T) ∧ Describes A C p ∧ C.valid.Realize p := by
  obtain ⟨N, hN⟩ := separation_chart_fibre_bound T A
  have hD := ((base_empty_iff _ _ _).mp A.domain_definable).raw_definable
  have hG := ((base_empty_iff _ _ _).mp A.coordinate_definable).raw_definable
  have hV := ((base_empty_iff _ _ _).mp A.volume_definable).raw_definable
  obtain ⟨D, hDbase, hd⟩ := Set.definable_iff_finitely_definable.mp hD
  obtain ⟨G, hGbase, hg⟩ := Set.definable_iff_finitely_definable.mp hG
  obtain ⟨V, hVbase, hv⟩ := Set.definable_iff_finitely_definable.mp hV
  let E := D ∪ G ∪ V
  have hE : (E : Set M) ⊆ qcBase T := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_union.mp ha).elim (fun h => hDbase h) (fun h => hGbase h)
    · exact hVbase ha
  have hDE : (D : Set M) ⊆ E :=
    fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hGE : (G : Set M) ⊆ E :=
    fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hVE : (V : Set M) ⊆ E := fun _ h => Finset.mem_union_right _ h
  obtain ⟨φ, hφ⟩ := extractFormula (hd.mono hDE)
  obtain ⟨ψ, hψ⟩ := extractFormula (hg.mono hGE)
  obtain ⟨ω, hω⟩ := extractFormula (hv.mono hVE)
  let p (i : Fin E.card) : M := ((E.equivFin).symm i).val
  let F : SeparationChartFormula (Fin E.card) A.arity k :=
    ⟨φ, ψ.relabel (Sum.map id (join k A.arity Sum.inl Sum.inr)),
      ω.relabel (Sum.map id (Fin.cons (.inr ()) Sum.inl)), N⟩
  have hF : Describes A F p := by
    refine ⟨hφ, fun x y => ?_, fun x t => ?_⟩
    · rw [show F.coordinate = ψ.relabel (Sum.map id (join k A.arity Sum.inl Sum.inr)) from rfl,
        Formula.realize_relabel]
      have he : Sum.elim p (Sum.elim x y) ∘ Sum.map id (join k A.arity Sum.inl Sum.inr) =
          Sum.elim p (join k A.arity x y) := by
        funext j
        cases j with
        | inl j => rfl
        | inr j =>
            exact congrFun (join_comp_for_collision k A.arity (Sum.elim x y) Sum.inl Sum.inr) j
      rw [he, hψ]
      change (join k A.arity x y ∘ headIndex k A.arity ∈ A.domain ∧
        A.coordinate (join k A.arity x y ∘ headIndex k A.arity) =
          join k A.arity x y ∘ tailIndex k A.arity) ↔ _
      rw [show join k A.arity x y ∘ headIndex k A.arity = x from funext (join_head _ _ _ _),
        show join k A.arity x y ∘ tailIndex k A.arity = y from funext (join_tail _ _ _ _)]
    · rw [show F.volume = ω.relabel (Sum.map id (Fin.cons (.inr ()) Sum.inl)) from rfl,
        Formula.realize_relabel]
      have he : Sum.elim p (Sum.elim x (fun _ => t)) ∘ Sum.map id (Fin.cons (.inr ()) Sum.inl) =
          Sum.elim p (Fin.cons t x) := by
        funext j
        rcases j with j | j
        · rfl
        · exact Fin.cases rfl (fun _ => rfl) j
      rw [he, hω]
      let w : Fin (A.arity + 1) → M := Fin.cons t x
      change (Fin.tail w ∈ A.domain ∧ NonzeroRV (w 0) ∧ codeValue (w 0) = A.volume (Fin.tail w)) ↔ _
      simp only [w, Fin.tail_cons, Fin.cons_zero]
  exact ⟨_, F, p, fun i => hE ((E.equivFin).symm i).property, hF, valid_of_describes A F p hF hN⟩

end SeparationChartFormula


section Transfer

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem realize_finite_over_laurent {I : Type} [Fintype I]
    (P : PuiseuxAmbient) (T : Setting M) (F : LRV.Formula I) (p : I → M) (hp : F.Realize p) :
    ∃ q : I → P.N, (∀ i, q i ∈ P.G.real) ∧ F.Realize q := by
  let e := Fintype.equivFin I
  have h : (F.relabel e).Realize (p ∘ e.symm) := by
    simpa only [Formula.realize_relabel, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hp
  obtain ⟨q, hq, h⟩ := realize_over_puiseux_base_of_acvf T.hc T.C.model00 P (F.relabel e) ⟨_, h⟩
  exact ⟨q ∘ e, fun i => hq (e i), Formula.realize_relabel.mp h⟩

private theorem reconstruct_annular_with_description {I J : Type} {m k : ℕ}
    (P : PuiseuxAmbient) (C : SeparationChartFormula I m (1 + k))
    (D : LRV.Formula ((I ⊕ J) ⊕ Fin m)) (G : LRV.Formula ((I ⊕ J) ⊕ (Fin m ⊕ Fin (1 + k))))
    (F : LRV.Formula ((I ⊕ J) ⊕ (Fin m ⊕ Fin 1))) (q : I ⊕ J → P.N)
    (hD : ∀ x, D.Realize (Sum.elim q x) ↔ C.domain.Realize (Sum.elim (q ∘ Sum.inl) x))
    (hG : ∀ x y, G.Realize (Sum.elim q (Sum.elim x y)) ↔
      C.coordinate.Realize (Sum.elim (q ∘ Sum.inl) (Sum.elim x y)))
    (hq : ∀ i, q i ∈ P.G.real) (hc : C.valid.Realize (q ∘ Sum.inl))
    (N : ℕ) (j : Fin (1 + k)) (h : (separationAnnularDataFormula N j D G F).Realize q) :
    ∃ a : RelativeAnnularGenerators.AnnularDatum (puiseuxLaurentBase P) k,
      a.coordinate = j ∧ ∃ e : m = a.chart.arity,
        SeparationChartFormula.Describes a.source (e ▸ C) (q ∘ Sum.inl) ∧
        ∀ x t, (e ▸ F).Realize (Sum.elim q (Sum.elim x t)) ↔
          x ∈ a.chart.domain ∧ a.aperture.aperture x = t 0 := by
  obtain ⟨A, e, hA⟩ := C.reconstruct P.hc (puiseuxLaurentBase P) _ (fun i => hq (.inl i)) hc
  subst m
  have hd := hA.1
  have hg := hA.2.1
  rw [separationAnnularDataFormula, Formula.realize_inf] at h
  obtain ⟨τ, hτ⟩ := separation_reconstruct_aperture_of_formula P.hc A.toChart D F q hq
    (fun x => (hD x).trans (hd x)) h.2
  let a : RelativeAnnularGenerators.AnnularDatum (puiseuxLaurentBase P) k :=
    ⟨A.toChart, j, separation_reconstruct_inactive_finite A.toChart j N G q
      (fun x y => (hG x y).trans (hg x y)) h.1, τ, A.domain_bounded⟩
  exact ⟨a, rfl, rfl, hA, hτ⟩

/-- The source chart and aperture of one annular datum have a joint description
that gives an admissible datum over the Laurent base. -/
theorem separation_transfer_annular_datum (P : PuiseuxAmbient) (T : Setting M) {k : ℕ}
    (A : RelativeAnnularGenerators.AnnularDatum (LiftClasses.BT T.C.base) k) :
    ∃ (n m : ℕ) (C : SeparationChartFormula (Fin n) A.chart.arity (1 + k))
      (F : LRV.Formula ((Fin n ⊕ Fin m) ⊕ (Fin A.chart.arity ⊕ Fin 1)))
      (p : Fin n ⊕ Fin m → M) (q : Fin n ⊕ Fin m → P.N),
      (∀ i, p i ∈ qcBase T) ∧ (∀ i, q i ∈ P.G.real) ∧
      SeparationChartFormula.Describes A.source C (p ∘ Sum.inl) ∧
      (∀ x t, F.Realize (Sum.elim p (Sum.elim x t)) ↔
        x ∈ A.chart.domain ∧ A.aperture.aperture x = t 0) ∧
      ∃ a : RelativeAnnularGenerators.AnnularDatum (puiseuxLaurentBase P) k,
        a.coordinate = A.coordinate ∧ ∃ e : A.chart.arity = a.chart.arity,
          SeparationChartFormula.Describes a.source (e ▸ C) (q ∘ Sum.inl) ∧
          ∀ x t, (e ▸ F).Realize (Sum.elim q (Sum.elim x t)) ↔
            x ∈ a.chart.domain ∧ a.aperture.aperture x = t 0 := by
  obtain ⟨n, C, u, hu, hC, hval⟩ := SeparationChartFormula.ofChart T A.source
  obtain ⟨m, aperture, v, hv, hap⟩ := separation_aperture_formula_of_aperture A.chart A.aperture
  let p := Sum.elim u v
  let D := C.domain.relabel (Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin m) id)
  let G := C.coordinate.relabel (Sum.map (Sum.inl : Fin n → Fin n ⊕ Fin m) id)
  let F := aperture.relabel (Sum.map (Sum.inr : Fin m → Fin n ⊕ Fin m) id)
  have hleft {X Y : Type} (w : Fin n ⊕ Fin m → X) (x : Y → X) :
      Sum.elim w x ∘ Sum.map Sum.inl id = Sum.elim (w ∘ Sum.inl) x := by
    funext i
    cases i <;> rfl
  have hright {X Y : Type} (w : Fin n ⊕ Fin m → X) (x : Y → X) :
      Sum.elim w x ∘ Sum.map Sum.inr id = Sum.elim (w ∘ Sum.inr) x := by
    funext i
    cases i <;> rfl
  have hD {X : Type} [LRV.Structure X] (w : Fin n ⊕ Fin m → X) (x : Fin A.chart.arity → X) :
      D.Realize (Sum.elim w x) ↔ C.domain.Realize (Sum.elim (w ∘ Sum.inl) x) := by
    simp only [D, Formula.realize_relabel, hleft]
  have hG {X : Type} [LRV.Structure X] (w : Fin n ⊕ Fin m → X)
      (x : Fin A.chart.arity → X) (y : Fin (1 + k) → X) :
      G.Realize (Sum.elim w (Sum.elim x y)) ↔
        C.coordinate.Realize (Sum.elim (w ∘ Sum.inl) (Sum.elim x y)) := by
    simp only [G, Formula.realize_relabel, hleft]
  have hF (x : Fin A.chart.arity → M) (t : Fin 1 → M) :
      F.Realize (Sum.elim p (Sum.elim x t)) ↔ x ∈ A.chart.domain ∧ A.aperture.aperture x = t 0 := by
    simpa only [F, Formula.realize_relabel, hright, p, Sum.elim_comp_inr] using hap x t
  obtain ⟨N, hN⟩ := separation_encode_annular_data T A D G F p
    (fun x => (hD p x).trans (hC.1 x)) (fun x y => (hG p x y).trans (hC.2.1 x y)) hF
  let valid := (C.valid.relabel Sum.inl) ⊓ separationAnnularDataFormula N A.coordinate D G F
  obtain ⟨q, hq, hqv⟩ := realize_finite_over_laurent P T valid p
    (by simpa only [valid, Formula.realize_inf, Formula.realize_relabel, p, Sum.elim_comp_inl]
      using And.intro hval hN)
  simp only [valid, Formula.realize_inf, Formula.realize_relabel] at hqv
  refine ⟨n, m, C, F, p, q, ?_, hq, ?_, hF, ?_⟩
  · rintro (i | i)
    · exact hu i
    · exact hv i
  · simpa only [p, Sum.elim_comp_inl] using hC
  · exact reconstruct_annular_with_description P C D G F q (hD q) (hG q) hq hqv.1 N A.coordinate hqv.2

end Transfer

section Collision

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {B : Base (M := M)} {N : ℕ}

/-- Formulas for the charts and weight fibres of one finite collision certificate, with
their parameter variables mapped into a common finite tuple. -/
structure SeparationCollisionFormulas (c : AnnularCollisionCertificate B N) where
  parameterCount : ℕ
  weightParameterCount : ℕ
  weightVariables : Fin weightParameterCount → Fin parameterCount
  leftWeight : LRV.Formula (Fin weightParameterCount ⊕ Fin 1)
  rightWeight : LRV.Formula (Fin weightParameterCount ⊕ Fin 1)
  chartParameterCount : c.generators → ℕ
  chartVariables : ∀ j, Fin (chartParameterCount j) → Fin parameterCount
  chart : ∀ j : c.generators, SeparationChartFormula (Fin (chartParameterCount j)) j.val.2.arity j.val.1

namespace SeparationCollisionFormulas

variable {c : AnnularCollisionCertificate B N} (F : SeparationCollisionFormulas c)

/-- The weights are distinct and all charts in the finite list are bounded measured charts. -/
def valid : LRV.Formula (Fin F.parameterCount) :=
  (separationNamedWeightsFormula F.leftWeight F.rightWeight).relabel F.weightVariables ⊓
    Formula.iInf (fun j => (F.chart j).valid.relabel (F.chartVariables j))

/-- The formulas recover the source charts and the full RV fibres of both source weights. -/
def Describes (p : Fin F.parameterCount → M) : Prop :=
  (∀ y : Fin 1 → M, F.leftWeight.Realize (Sum.elim (p ∘ F.weightVariables) y) ↔
    y 0 ∈ Values.gammaPullback {c.leftWeight}) ∧
  (∀ y : Fin 1 → M, F.rightWeight.Realize (Sum.elim (p ∘ F.weightVariables) y) ↔
    y 0 ∈ Values.gammaPullback {c.rightWeight}) ∧
  ∀ j : c.generators, SeparationChartFormula.Describes j.val.2 (F.chart j) (p ∘ F.chartVariables j)

/-- Extract the chart and weight formulas for a finite collision certificate over a setting. -/
theorem ofCertificate (T : Setting M) (c : AnnularCollisionCertificate (LiftClasses.BT T.C.base) N) :
    ∃ (F : SeparationCollisionFormulas c) (p : Fin F.parameterCount → M),
      (∀ i, p i ∈ qcBase T) ∧ F.Describes p ∧ F.valid.Realize p := by
  obtain ⟨n, D, E, a, ha, hD, hE, hweights⟩ :=
    separation_encode_named_weights (qcBase T) c.leftNamed c.rightNamed c.distinct
  choose sizes charts tuples hbase hdesc hvalid using
    fun j : c.generators => SeparationChartFormula.ofChart T j.val.2
  let I := Fin n ⊕ (Σ j : c.generators, Fin (sizes j))
  let e := Fintype.equivFin I
  let p₀ : I → M := Sum.elim a (fun j => tuples j.1 j.2)
  let F : SeparationCollisionFormulas c :=
    { parameterCount := Fintype.card I
      weightParameterCount := n
      weightVariables := e ∘ Sum.inl
      leftWeight := D
      rightWeight := E
      chartParameterCount := sizes
      chartVariables := fun j i => e (.inr ⟨j, i⟩)
      chart := charts }
  let p : Fin F.parameterCount → M := p₀ ∘ e.symm
  have hwparam : p ∘ F.weightVariables = a := by
    funext i
    simp [p, F, p₀]
  have hcparam (j : c.generators) : p ∘ F.chartVariables j = tuples j := by
    funext i
    simp [p, F, p₀]
  refine ⟨F, p, ?_, ?_, ?_⟩
  · intro i
    change p₀ (e.symm i) ∈ qcBase T
    rcases e.symm i with j | ⟨j, l⟩
    · exact ha j
    · exact hbase j l
  · exact ⟨by simpa only [hwparam] using hD, by simpa only [hwparam] using hE,
      fun j => by simpa only [hcparam] using hdesc j⟩
  · simp only [valid, Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel, hwparam, hcparam]
    exact ⟨hweights, hvalid⟩

/-- Realize the chart and weight description together with an additional formula. Both
the original tuple and the additional parameters lie in the Laurent base. -/
theorem transfer (P : PuiseuxAmbient) (T : Setting M) (p : Fin F.parameterCount → M)
    (h : F.valid.Realize p) {m : ℕ} (guard : LRV.Formula (Fin F.parameterCount ⊕ Fin m))
    (a : Fin m → M) (hg : guard.Realize (Sum.elim p a)) :
    ∃ (q : Fin F.parameterCount → P.N) (b : Fin m → P.N),
      (∀ i, q i ∈ P.G.real) ∧ (∀ i, b i ∈ P.G.real) ∧
      F.valid.Realize q ∧ guard.Realize (Sum.elim q b) := by
  let ψ := (F.valid.relabel Sum.inl) ⊓ guard
  obtain ⟨t, ht, hψ⟩ := realize_finite_over_laurent P T ψ (Sum.elim p a)
    (by simpa only [ψ, Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_inl] using And.intro h hg)
  let q := t ∘ Sum.inl
  let b := t ∘ Sum.inr
  have he : Sum.elim q b = t := by
    funext i
    cases i <;> rfl
  simp only [ψ, Formula.realize_relabel, Formula.realize_inf] at hψ
  exact ⟨q, b, fun i => ht _, fun i => ht _, hψ.1, by rw [he]; exact hψ.2⟩

variable (P : PuiseuxAmbient) (q : Fin F.parameterCount → P.N)

/-- The bounded charts and the named weight fibres defined by a Laurent tuple. -/
structure Realization where
  chart : ∀ j : c.generators, RVBoundedCharts.BoundedChart (puiseuxLaurentBase P) j.val.1
  arity_eq : ∀ j : c.generators, j.val.2.arity = (chart j).arity
  chart_described : ∀ j, SeparationChartFormula.Describes (chart j)
    (arity_eq j ▸ F.chart j) (q ∘ F.chartVariables j)
  leftValue : Values.Gamma (M := P.N)
  rightValue : Values.Gamma (M := P.N)
  distinct : leftValue ≠ rightValue
  leftNamed : GammaDefinableClosureAtBase (puiseuxLaurentBase P) leftValue
  rightNamed : GammaDefinableClosureAtBase (puiseuxLaurentBase P) rightValue
  leftFibre : ∀ y : Fin 1 → P.N, F.leftWeight.Realize (Sum.elim (q ∘ F.weightVariables) y) ↔
    y 0 ∈ Values.gammaPullback {leftValue}
  rightFibre : ∀ y : Fin 1 → P.N, F.rightWeight.Realize (Sum.elim (q ∘ F.weightVariables) y) ↔
    y 0 ∈ Values.gammaPullback {rightValue}

/-- A Laurent realization produces all the bounded charts and the distinct named
weights described by the formulas. -/
theorem reconstruct (hq : ∀ i, q i ∈ P.G.real) (h : F.valid.Realize q) :
    Nonempty (F.Realization P q) := by
  simp only [valid, Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel] at h
  choose charts sizes descriptions using fun j =>
    (F.chart j).reconstruct P.hc (puiseuxLaurentBase P) (q ∘ F.chartVariables j)
      (fun i => hq (F.chartVariables j i)) (h.2 j)
  obtain ⟨γ, δ, hne, hγ, hδ, hleft, hright⟩ :=
    separation_reconstruct_named_weights (puiseuxLaurentBase P) P.hc F.leftWeight F.rightWeight
      (q ∘ F.weightVariables) (fun i => hq (F.weightVariables i)) h.1
  exact ⟨⟨charts, sizes, descriptions, γ, δ, hne, hγ, hδ, hleft, hright⟩⟩

variable {F P q}

/-- The annular quotient classes of the realized charts. -/
def Realization.chartClass (R : F.Realization P q) (j : c.generators) :
    RelativeAnnularQuotient.Ring (puiseuxLaurentBase P) :=
  annularFreeQuotient (puiseuxLaurentBase P) (RVBoundedRing.symbol (R.chart j))

/-- A realized empty chart kills its empty-chart relation in the finite polynomial. -/
theorem Realization.eval_empty_relation (R : F.Realization P q) (j : c.generators)
    (h : (F.chart j).emptyFormula.Realize (q ∘ F.chartVariables j)) :
    FreeCommRing.lift R.chartClass (annularChartRestriction c.generators (FreeCommRing.of j.val)) = 0 := by
  have hrestrict := @FreeCommRing.restriction_of _ (↑c.generators : Set (RVBoundedRing.Generator B))
    (Classical.decPred _) j.val
  have hj : j.val ∈ (↑c.generators : Set (RVBoundedRing.Generator B)) := j.property
  rw [dite_eq_left hj] at hrestrict
  change annularChartRestriction c.generators (FreeCommRing.of j.val) = FreeCommRing.of j at hrestrict
  rw [hrestrict, FreeCommRing.lift_of]
  have hF : ((R.arity_eq j) ▸ F.chart j).emptyFormula.Realize (q ∘ F.chartVariables j) := by
    have he {m m' : ℕ} (e : m = m') (C : SeparationChartFormula (Fin (F.chartParameterCount j)) m j.val.1) :
        (e ▸ C).emptyFormula = C.emptyFormula := by
      subst m'
      rfl
    rwa [he]
  have hempty := (SeparationChartFormula.emptyFormula_realize (R.chart j) _ _
    (R.chart_described j)).mp hF
  change RelativeAnnularQuotient.quotient (puiseuxLaurentBase P) (RVBoundedRing.objectClass (R.chart j)) = 0
  rw [RVBoundedRing.objectClass_empty _ hempty, map_zero]

/-- The distinguished classes have the prescribed values and every relation in the
certificate vanishes when evaluated at the realized charts. -/
structure Realization.RespectsRelations (R : F.Realization P q) : Prop where
  point : R.chartClass ⟨_, c.point_mem⟩ =
    annularFreeQuotient (puiseuxLaurentBase P) (FreeCommRing.of (annularPointGenerator (puiseuxLaurentBase P)))
  torus : R.chartClass ⟨_, c.torus_mem⟩ =
    annularFreeQuotient (puiseuxLaurentBase P) (FreeCommRing.of (annularTorusGenerator (puiseuxLaurentBase P)))
  left : R.chartClass ⟨_, c.left_mem⟩ = annularWeight (puiseuxLaurentBase P) R.leftNamed
  right : R.chartClass ⟨_, c.right_mem⟩ = annularWeight (puiseuxLaurentBase P) R.rightNamed
  relations : ∀ i : c.relations,
    FreeCommRing.lift R.chartClass (annularChartRestriction c.generators (annularRelation B i.val)) = 0

/-- A realization that respects the relations gives a collision over the Laurent base. -/
theorem Realization.bad (R : F.Realization P q) (h : R.RespectsRelations) :
    Bad (puiseuxLaurentBase P) N :=
  c.bad_of_evaluation (puiseuxLaurentBase P) R.leftNamed R.rightNamed R.distinct
    R.chartClass h.point h.torus h.left h.right h.relations

end SeparationCollisionFormulas

/-- Partial transfer of a collision. A single Laurent-base tuple interprets the
bounded charts and the two distinct named weight fibres in a finite certificate. -/
theorem puiseux_collision_data_of_collision (P : PuiseuxAmbient) (T : Setting M) (N : ℕ)
    (h : Bad (LiftClasses.BT T.C.base) N) :
    ∃ (c : AnnularCollisionCertificate (LiftClasses.BT T.C.base) N)
      (F : SeparationCollisionFormulas c) (p : Fin F.parameterCount → M)
      (q : Fin F.parameterCount → P.N),
      (∀ i, p i ∈ qcBase T) ∧ F.Describes p ∧
      (∀ i, q i ∈ P.G.real) ∧ F.valid.Realize q := by
  obtain ⟨c⟩ := annular_certificate_of_bad h
  obtain ⟨F, p, hp, hd, hv⟩ := SeparationCollisionFormulas.ofCertificate T c
  obtain ⟨q, hq, hv⟩ := realize_over_puiseux_base_of_acvf T.hc T.C.model00 P F.valid ⟨p, hv⟩
  exact ⟨c, F, p, q, hp, hd, hq, hv⟩

/-- Conditional transfer. It suffices to add one first-order formula asserting
compatibility with the polynomial certificate to the chart and weight description. -/
theorem puiseux_collision_of_collision_of_relation_guard
    (P : PuiseuxAmbient) (T : Setting M) (N : ℕ)
    (hencode : ∀ (c : AnnularCollisionCertificate (LiftClasses.BT T.C.base) N)
      (F : SeparationCollisionFormulas c) (p : Fin F.parameterCount → M),
      (∀ i, p i ∈ qcBase T) → F.Describes p → F.valid.Realize p →
      ∃ (m : ℕ) (guard : LRV.Formula (Fin F.parameterCount ⊕ Fin m)) (a : Fin m → M),
        (∀ i, a i ∈ qcBase T) ∧ guard.Realize (Sum.elim p a) ∧
        ∀ (q : Fin F.parameterCount → P.N) (b : Fin m → P.N),
          (∀ i, q i ∈ P.G.real) → (∀ i, b i ∈ P.G.real) →
          F.valid.Realize q → guard.Realize (Sum.elim q b) →
          ∃ R : F.Realization P q, R.RespectsRelations)
    (h : Bad (LiftClasses.BT T.C.base) N) :
    Bad (puiseuxLaurentBase P) N := by
  obtain ⟨c⟩ := annular_certificate_of_bad h
  obtain ⟨F, p, hp, hd, hv⟩ := SeparationCollisionFormulas.ofCertificate T c
  obtain ⟨m, guard, a, _, hg, hdecode⟩ := hencode c F p hp hd hv
  obtain ⟨q, b, hq, hb, hF, hG⟩ := F.transfer P T p hv guard a hg
  obtain ⟨R, hR⟩ := hdecode q b hq hb hF hG
  exact R.bad hR

end Collision

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.SeparationChartFormula.valid
#print axioms FourierSection5.Bdd.SeparationChartFormula.reconstruct
#print axioms FourierSection5.Bdd.SeparationChartFormula.ofChart
#print axioms FourierSection5.Bdd.SeparationChartFormula.class_eq_of_describes
#print axioms FourierSection5.Bdd.separation_transfer_annular_datum
#print axioms FourierSection5.Bdd.SeparationCollisionFormulas.ofCertificate
#print axioms FourierSection5.Bdd.SeparationCollisionFormulas.transfer
#print axioms FourierSection5.Bdd.SeparationCollisionFormulas.reconstruct
#print axioms FourierSection5.Bdd.puiseux_collision_data_of_collision
#print axioms FourierSection5.Bdd.SeparationCollisionFormulas.Realization.eval_empty_relation
#print axioms FourierSection5.Bdd.SeparationCollisionFormulas.Realization.bad
#print axioms FourierSection5.Bdd.puiseux_collision_of_collision_of_relation_guard
