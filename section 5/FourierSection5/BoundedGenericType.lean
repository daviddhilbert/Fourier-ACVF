import FourierSection5.BoundedEscape
import FourierSection5.BoundedGenericDefs
import FourierSection5.BoundedLemma56Cases
import Section3.BallInitial
import Section3.RVUnaryLift

/-!
# The generic type near zero

We realize the type over each setting, identify its definable fibres, and use it to transfer
the escape property to every generic point under property (F).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M]

/-- Saturation realizes a finitely satisfiable family of sets definable over a small base. -/
private theorem realize_definable_family {κ : Cardinal} (hs : Saturated M κ) (P : Set M)
    (hP : Cardinal.mk P < κ) {n : ℕ} {ι : Type} (D : ι → Set (Fin n → M))
    (hD : ∀ i, P.Definable LRV (D i)) (hfinite : ∀ J : Finset ι, ∃ x, ∀ i ∈ J, x ∈ D i) :
    ∃ x, ∀ i, x ∈ D i := by
  by_contra h
  obtain ⟨J, hJ⟩ := Escape.type_cover hs P hP D hD (fun i : Empty => i.elim) (fun i => i.elim) (by
    intro x hx
    exact (h ⟨x, hx⟩).elim)
  obtain ⟨x, hx⟩ := hfinite J
  obtain ⟨i, _⟩ := hJ x hx
  exact i.elim

variable [M ⊨ Axioms.ACVF]

theorem genericOver_of_base_values (T : Setting M) {t : VF M} (ht : t ≠ 0)
    (h : ∀ u : VF M, u ≠ 0 → u.val ∈ (T.C.base : Set M) → Valued.v t < Valued.v u) :
    GenericOver T t := by
  refine ⟨ht, fun γ hγ => ?_⟩
  obtain ⟨u, hu, huT, _, hγu⟩ := T.exists_point_above γ hγ
  exact hγu.trans ((vlt_iff u t).mpr (h u hu huT))

theorem GenericOver.lt_valuation {T : Setting M} {t u : VF M} (ht : GenericOver T t)
    (hu : u ≠ 0) (huT : u.val ∈ (T.C.base : Set M)) : Valued.v t < Valued.v u :=
  (vlt_iff u t).mp (ht.2 (finiteValue u hu) (T.finiteValue_named_of_mem u hu huT))

theorem exists_genericOver (T : Setting M) : ∃ t : VF M, GenericOver T t := by
  let I := {u : VF M // u ≠ 0 ∧ u.val ∈ (T.C.base : Set M)}
  let D : I → Set (Fin 1 → M) := fun u =>
    vfValues '' ballV (fun _ : Fin 1 => (0 : VF M)) u.1 ∩ {x | x 0 ≠ (0 : VF M).val}
  have hD (u : I) : (T.C.base : Set M).Definable LRV (D u) := by
    apply Set.Definable.inter
    · rw [ballV_eq _ u.2.1]
      exact vfBall_definable _ (fun _ => T.zero_mem_base) (T.finiteValue_named_of_mem _ u.2.1 u.2.2)
    · exact (Bounded.definable₁_of_mem T.zero_mem_base).compl
  have hfinite (J : Finset I) : ∃ x, ∀ u ∈ J, x ∈ D u := by
    obtain ⟨a, ha, _, _, hlt⟩ := Nested.exists_pt_below T 1 (Bounded.gammaNamed_one T.hc _)
      (J.image Subtype.val) (by
        intro u hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        exact i.2)
    refine ⟨vfValues (fun _ => a), fun u hu => ⟨⟨fun _ => a, fun _ => ?_, rfl⟩, ?_⟩⟩
    · rw [sub_zero]
      exact hlt u.1 (Finset.mem_image_of_mem _ hu)
    · exact fun h => ha (Subtype.ext h)
  obtain ⟨x, hx⟩ := realize_definable_family T.C.saturated (T.C.base : Set M) T.C.small D hD hfinite
  obtain ⟨⟨a, _, rfl⟩, ha⟩ := hx ⟨1, one_ne_zero, T.one_mem_base⟩
  refine ⟨a 0, genericOver_of_base_values T (fun h => ha (congrArg Subtype.val h)) ?_⟩
  intro u hu huT
  obtain ⟨⟨b, hb, hab⟩, _⟩ := hx ⟨u, hu, huT⟩
  obtain rfl := vfValues_injective hab
  simpa only [sub_zero] using hb 0

theorem GenericOver.mono {T U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) {t : VF M}
    (ht : GenericOver U t) : GenericOver T t :=
  ⟨ht.1, fun γ hγ => ht.2 γ (hγ.mono h)⟩

private theorem ball_punctured_constancy {B : Set M} (hB : IsBall B) :
    ∃ ρ : VF M, ρ ≠ 0 ∧ ∃ p : Prop,
      ∀ s : VF M, s ≠ 0 → Valued.v s < Valued.v ρ → (s.val ∈ B ↔ p) := by
  by_cases hex : ∃ x : VF M, x ≠ 0 ∧ x.val ∈ B
  · obtain ⟨x, hx0, hx⟩ := hex
    by_cases hz : (0 : VF M).val ∈ B
    · refine ⟨x, hx0, True, fun s _ hs => iff_true_intro ?_⟩
      exact ball_zero_downward Valued.v modelValued_compatible B hB hz hx hs.le
    · obtain ⟨r, -, hr⟩ := ball_avoiding_zero_rv Valued.v modelValued_compatible B hB hz
      refine ⟨x, hx0, False, fun s _ hs => iff_false_intro ?_⟩
      intro hsB
      have he : rv M s = rv M x := Subtype.ext ((hr s hsB).trans (hr x hx).symm)
      exact (ne_of_lt ((vlt_iff x s).mpr hs)) (congrArg Values.vrv he.symm)
  · exact ⟨1, one_ne_zero, False, fun s hs _ => iff_false_intro fun h => hex ⟨s, hs, h⟩⟩

private theorem boolComb_punctured_constancy {A : Set M} (hA : IsBoolComb {B | IsBall B} A) :
    ∃ ρ : VF M, ρ ≠ 0 ∧ ∃ p : Prop,
      ∀ s : VF M, s ≠ 0 → Valued.v s < Valued.v ρ → (s.val ∈ A ↔ p) := by
  induction hA with
  | basic h => exact ball_punctured_constancy h
  | univ => exact ⟨1, one_ne_zero, True, fun _ _ _ => Iff.rfl⟩
  | compl _ ih =>
    obtain ⟨ρ, hρ, p, h⟩ := ih
    exact ⟨ρ, hρ, ¬p, fun s hs hlt => not_congr (h s hs hlt)⟩
  | union _ _ ih₁ ih₂ =>
    obtain ⟨ρ₁, hρ₁, p₁, h₁⟩ := ih₁
    obtain ⟨ρ₂, hρ₂, p₂, h₂⟩ := ih₂
    rcases le_total (Valued.v ρ₁) (Valued.v ρ₂) with hρ | hρ
    · exact ⟨ρ₁, hρ₁, p₁ ∨ p₂, fun s hs hlt =>
        or_congr (h₁ s hs hlt) (h₂ s hs (hlt.trans_le hρ))⟩
    · exact ⟨ρ₂, hρ₂, p₁ ∨ p₂, fun s hs hlt =>
        or_congr (h₁ s hs (hlt.trans_le hρ)) (h₂ s hs hlt)⟩

private theorem unary_punctured_constancy (T : Setting M) {V : Set (Fin 1 → VF M)}
    (hV : (T.C.base : Set M).Definable LRV (vfValues '' V)) :
    ∃ ρ : VF M, ρ ≠ 0 ∧ ∃ p : Prop,
      ∀ s : VF M, s ≠ 0 → Valued.v s < Valued.v ρ → ((fun _ => s) ∈ V ↔ p) := by
  let A : Set M := {u | (fun _ : Fin 1 => u) ∈ vfValues '' V}
  have hA : DefinableAt (T.C.base : Set M) .vf A := by
    apply (definableAt_iff_normalized_raw _ _ _).mpr
    constructor
    · rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical T.hc]
      change (T.C.base : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ A}
      convert hV using 1
      ext z
      change ((fun _ : Fin 1 => z 0) ∈ vfValues '' V ↔ z ∈ vfValues '' V)
      rw [show (fun _ : Fin 1 => z 0) = z from
        funext fun i => congrArg z (Subsingleton.elim 0 i)]
    · intro u hu
      obtain ⟨x, -, hx⟩ := hu
      exact (congrFun hx 0) ▸ (x 0).property
  obtain ⟨ρ, hρ, p, hp⟩ := boolComb_punctured_constancy hA.isBoolComb_balls
  refine ⟨ρ, hρ, p, fun s hs hlt => ?_⟩
  have he : s.val ∈ A ↔ (fun _ : Fin 1 => s) ∈ V :=
    ⟨fun ⟨x, hx, hxe⟩ => vfValues_injective hxe ▸ hx, fun hx => ⟨fun _ => s, hx, rfl⟩⟩
  exact he.symm.trans (hp s hs hlt)

private theorem genericOver_mem_of_punctured (T : Setting M) {V : Set (Fin 1 → VF M)}
    (hV : (T.C.base : Set M).Definable LRV (vfValues '' V)) {t : VF M}
    (ht : GenericOver T t) {ρ : VF M} (hρ : ρ ≠ 0)
    (h : ∀ s : VF M, s ≠ 0 → Valued.v s < Valued.v ρ → (fun _ => s) ∈ V) :
    (fun _ => t) ∈ V := by
  by_contra htV
  let N : Set (Fin 1 → VF M) := {x | x ≠ 0}
  let A := N \ V
  have htA : (fun _ : Fin 1 => t) ∈ A :=
    ⟨fun e => ht.1 (congrFun e 0), htV⟩
  have hA : (T.C.base : Set M).Definable LRV (vfValues '' A) := by
    rw [show A = N \ V from rfl, Set.image_sdiff vfValues_injective]
    exact (nonzeroSet_definable _ T.zero_mem_base).inter hV.compl
  have hgraph : (T.C.base : Set M).Definable LRV (vfGammaGraph A vminG) := by
    rw [FourierSection4.Bdd.vfGammaGraph_restrict N A Set.sdiff_subset vminG, vminGraph_eq]
    exact (vminRaw_definable _ T.zero_mem_base).inter (hA.preimage_comp Sum.inl)
  have hval (x : Fin 1 → VF M) (hx : x ∈ A) : (vminG x).val = vfValue (x 0) := by
    have hx0 : x 0 ≠ 0 := fun e => hx.1 (funext fun i => by rw [Subsingleton.elim i 0]; exact e)
    rw [vminG_eq hx0 (fun i => by rw [Subsingleton.elim i 0]), finiteValue_val]
  -- The punctured ball bounds the values of nonzero points outside V.
  have hbdd : BddAbove (vminG '' A) := by
    refine ⟨finiteValue ρ hρ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change (vminG x).val ≤ (finiteValue ρ hρ).val
    rw [hval x hx, finiteValue_val, vle_iff]
    apply le_of_not_gt
    intro hlt
    apply hx.2
    have he : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
    rw [← he]
    exact h _ (fun e => hx.1 (by rw [← he, e]; rfl)) hlt
  obtain ⟨β, hβ, hb⟩ := exists_named_bound T.C.model00 T.hc hgraph ⟨_, htA⟩ hbdd
  have hle : (vminG (fun _ : Fin 1 => t)).val ≤ β.val := hb _ htA
  rw [hval _ htA] at hle
  exact (not_le_of_gt (ht.2 β hβ)) hle

/-- A definable unary set contains a generic point exactly when it contains a punctured neighbourhood of zero. -/
theorem genericOver_mem_iff_punctured (T : Setting M) {V : Set (Fin 1 → VF M)}
    (hV : (T.C.base : Set M).Definable LRV (vfValues '' V)) {t : VF M} (ht : GenericOver T t) :
    (fun _ => t) ∈ V ↔ ∃ ρ : VF M, ρ ≠ 0 ∧ ∀ s : VF M, s ≠ 0 → Valued.v s < Valued.v ρ →
      (fun _ => s) ∈ V := by
  constructor
  · intro htV
    obtain ⟨ρ, hρ, p, hp⟩ := unary_punctured_constancy T hV
    refine ⟨ρ, hρ, fun s hs hlt => (hp s hs hlt).mpr ?_⟩
    by_contra hnp
    have hVc : (T.C.base : Set M).Definable LRV (vfValues '' Vᶜ) := by
      rw [show Vᶜ = Set.univ \ V from by ext z; simp, Set.image_sdiff vfValues_injective, vfValues_image_univ']
      exact (SpecialTransformations.Section8.vfRawUniverse_definable _ 1).inter hV.compl
    exact (genericOver_mem_of_punctured T hVc ht hρ
      (fun x hx hxρ hxV => hnp ((hp x hx hxρ).mp hxV))) htV
  · rintro ⟨ρ, hρ, h⟩
    exact genericOver_mem_of_punctured T hV ht hρ h

theorem genericOver_mem_iff (T : Setting M) {V : Set (Fin 1 → VF M)}
    (hV : (T.C.base : Set M).Definable LRV (vfValues '' V)) {t t' : VF M}
    (ht : GenericOver T t) (ht' : GenericOver T t') : (fun _ => t) ∈ V ↔ (fun _ => t') ∈ V :=
  (genericOver_mem_iff_punctured T hV ht).trans (genericOver_mem_iff_punctured T hV ht').symm

omit [M ⊨ Axioms.ACVF] in
private theorem vfValues_snoc {m : ℕ} (z : Fin m → VF M) (t : VF M) :
    vfValues (Fin.snoc (α := fun _ => VF M) z t) = Fin.snoc (α := fun _ => M) (vfValues z) t.val :=
  Fin.comp_snoc Subtype.val z t

private theorem definable_nonzeroVF_coord (S : Setting M) {ι : Type} (i : ι) :
    (S.C.base : Set M).Definable LRV {x : ι → M | iVF (x i) ∧ x i ≠ (0 : VF M).val} := by
  have hs : (S.C.base : Set M).Definable LRV {x : Fin 1 → M | iVF (x 0)} := by
    simpa only [SpecialTransformations.Section8.vfRawUniverse, Fin.forall_fin_one] using
      SpecialTransformations.Section8.vfRawUniverse_definable (S.C.base : Set M) 1
  exact (hs.preimage_comp (fun _ => i)).inter
    ((Set.DefinableFun.proj LRV (i := i)).ofPred_eq_const S.zero_mem_base).compl

theorem genericFibre_definable (S : Setting M) {m : ℕ} {Ψ : Set (Fin (m + 1) → VF M)}
    (hΨ : (S.C.base : Set M).Definable LRV (vfValues '' Ψ)) :
    (S.C.base : Set M).Definable LRV (vfValues '' genericFibre Ψ) := by
  let α := Fin m ⊕ Fin 1
  let radius : α := Sum.inr 0
  let iρ : α ⊕ Fin 1 := Sum.inl radius
  let is : α ⊕ Fin 1 := Sum.inr 0
  let π : Fin (m + 1) → α ⊕ Fin 1 := Fin.lastCases is (fun i => Sum.inl (Sum.inl i))
  let Bad : Set ((α ⊕ Fin 1) → M) :=
    {q | (iVF (q is) ∧ q is ≠ (0 : VF M).val) ∧
      (¬ iLe (iRv (q is)) (iRv (q iρ))) ∧ q ∘ π ∉ vfValues '' Ψ}
  have hlt : (S.C.base : Set M).Definable LRV
      {q : α ⊕ Fin 1 → M | ¬ iLe (iRv (q is)) (iRv (q iρ))} :=
    (DiamondIntegral.Section6.rvCode_compare_definable
      (DiamondIntegral.Section6.rv_scalarCode_definable (Set.DefinableFun.proj LRV (i := is)))
      (DiamondIntegral.Section6.rv_scalarCode_definable (Set.DefinableFun.proj LRV (i := iρ)))).compl
  have hBad : (S.C.base : Set M).Definable LRV Bad :=
    (definable_nonzeroVF_coord S is).inter (hlt.inter (hΨ.preimage_comp π).compl)
  -- A radius works when no point in its punctured ball witnesses failure.
  have hGood := (definable_nonzeroVF_coord S radius).inter hBad.exists_of_finite.compl
  have hSet := (SpecialTransformations.Section8.vfRawUniverse_definable (S.C.base : Set M) m).inter
    hGood.exists_of_finite
  convert hSet using 1
  ext x
  change (x ∈ vfValues '' genericFibre Ψ) ↔ (∀ i, iVF (x i)) ∧ ∃ r : Fin 1 → M,
    (iVF (r 0) ∧ r 0 ≠ (0 : VF M).val) ∧
      ¬ ∃ s : Fin 1 → M, Sum.elim (Sum.elim x r) s ∈ Bad
  have hπ (z : Fin m → VF M) (r : Fin 1 → M) (s : VF M) :
      Sum.elim (Sum.elim (vfValues z) r) (fun _ => s.val) ∘ π =
        vfValues (Fin.snoc (α := fun _ => VF M) z s) := by
    rw [vfValues_snoc]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [π, is]
  constructor
  · rintro ⟨z, ⟨ρ, hρ, hball⟩, rfl⟩
    refine ⟨fun i => (z i).property, fun _ => ρ.val, ⟨ρ.property, fun h => hρ (Subtype.ext h)⟩, ?_⟩
    rintro ⟨s, ⟨hs, hs0⟩, hlt, hnot⟩
    let u : VF M := ⟨s 0, hs⟩
    have he : s = fun _ => u.val := funext fun i => Fin.eq_zero i ▸ rfl
    change Sum.elim (Sum.elim (vfValues z) (fun _ => ρ.val)) s ∘ π ∉ vfValues '' Ψ at hnot
    rw [he, hπ] at hnot
    exact hnot ((vfValues_injective.mem_set_image).mpr
      (hball u (fun h => hs0 (congrArg Subtype.val h)) ((v_lt_iff_not_iLe u ρ).mpr hlt)))
  · rintro ⟨hx, r, ⟨hr, hr0⟩, hgood⟩
    let z : Fin m → VF M := fun i => ⟨x i, hx i⟩
    let ρ : VF M := ⟨r 0, hr⟩
    refine ⟨z, ⟨ρ, fun h => hr0 (congrArg Subtype.val h), fun s hs hlt => ?_⟩, rfl⟩
    by_contra hnot
    apply hgood
    refine ⟨fun _ => s.val, ⟨s.property, fun h => hs (Subtype.ext h)⟩,
      (v_lt_iff_not_iLe s ρ).mp hlt, ?_⟩
    change Sum.elim (Sum.elim (vfValues z) r) (fun _ => s.val) ∘ π ∉ vfValues '' Ψ
    rw [hπ, vfValues_injective.mem_set_image]
    exact hnot

private theorem snoc_fibre_definable (S : Setting M) {m : ℕ} {Ψ : Set (Fin (m + 1) → VF M)}
    (hΨ : (S.C.base : Set M).Definable LRV (vfValues '' Ψ)) (z : Fin m → VF M) :
    ((ext0 S z).C.base : Set M).Definable LRV
      (vfValues '' {s : Fin 1 → VF M | Fin.snoc (α := fun _ => VF M) z (s 0) ∈ Ψ}) := by
  let A : Set M := (ext0 S z).C.base
  let F (x : Fin 1 → M) : Fin (m + 1) → M := Fin.snoc (α := fun _ => M) (vfValues z) (x 0)
  have hF : A.DefinableMap LRV F := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [F, Fin.snoc_last] using (Set.DefinableFun.proj LRV (A := A) (i := (0 : Fin 1)))
    · simpa only [A, F, Fin.snoc_castSucc, vfValues] using
        (LRV.definableFun_const (Fin 1) (coord_mem_ext0 (S := S) z j))
  have h := (vf_univ_definable (n := 1) A).inter ((hΨ.mono (base_subset_ext0 S z)).preimage_map hF)
  convert h using 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, Set.mem_univ _, rfl⟩, ⟨Fin.snoc (α := fun _ => VF M) z (s 0), hs, vfValues_snoc z (s 0)⟩⟩
  · rintro ⟨⟨s, -, rfl⟩, hs⟩
    refine ⟨s, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← vfValues_injective.mem_set_image]
    simpa only [Set.mem_preimage, F, vfValues_snoc, vfValues] using hs

theorem snoc_mem_iff_genericFibre (S : Setting M) {m : ℕ} {Ψ : Set (Fin (m + 1) → VF M)}
    (hΨ : (S.C.base : Set M).Definable LRV (vfValues '' Ψ)) (z : Fin m → VF M) {t : VF M}
    (ht : GenericOver (ext0 S z) t) :
    (Fin.snoc (α := fun _ => VF M) z t) ∈ Ψ ↔ z ∈ genericFibre Ψ :=
  genericOver_mem_iff_punctured (ext0 S z) (snoc_fibre_definable S hΨ z) ht

theorem exists_descent (S : Setting M) {m k : ℕ} (a : Fin k → VF M) {V : Set (Fin m → VF M)}
    (hV : ((ext0 S a).C.base : Set M).Definable LRV (vfValues '' V)) :
    ∃ Ψ : Set (Fin (m + k) → VF M), (S.C.base : Set M).Definable LRV (vfValues '' Ψ) ∧
      ∀ z : Fin m → VF M, z ∈ V ↔ Fin.append z a ∈ Ψ := by
  let A : Set M := S.C.base
  let P : Set M := Bounded.adjoinPt A a
  have hP : P.Definable LRV (vfValues '' V) :=
    DiamondIntegral.Section6.definable_finite_index_parameter_descent _ hV (ext0_definable S a)
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hP
  have hcoord (u : P) (hu : u.val ∉ A) : ∃ i, vfValues a i = u.val :=
    (show u.val ∈ A ∨ u.val ∈ Set.range (vfValues a) from u.property).resolve_left hu
  let f : P ⊕ Fin m → A ⊕ Fin (m + k) := Sum.elim
    (fun u => if hu : u.val ∈ A then Sum.inl ⟨u.val, hu⟩
      else Sum.inr (Fin.natAdd m (Classical.choose (hcoord u hu))))
    (fun i => Sum.inr (Fin.castAdd k i))
  let D : Set (Fin (m + k) → M) := {q | (φ.relabel f).Realize (Sum.elim Subtype.val q)}
  let Ψ : Set (Fin (m + k) → VF M) := {z | vfValues z ∈ D}
  have hD : A.Definable LRV D := Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel f, rfl⟩
  refine ⟨Ψ, ?_, fun z => ?_⟩
  · convert (vf_univ_definable (n := m + k) A).inter hD using 1
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, Set.mem_univ _, rfl⟩, hz⟩
    · rintro ⟨⟨z, -, rfl⟩, hz⟩
      exact ⟨z, hz, rfl⟩
  · change z ∈ V ↔ (φ.relabel f).Realize (Sum.elim Subtype.val (vfValues (Fin.append z a)))
    rw [Formula.realize_relabel]
    have he : Sum.elim (Subtype.val : A → M) (vfValues (Fin.append z a)) ∘ f =
        Sum.elim (Subtype.val : P → M) (vfValues z) := by
      funext i
      rcases i with u | i
      · by_cases hu : u.val ∈ A
        · simp [f, hu]
        · simpa [f, hu, vfValues, Fin.append_right] using Classical.choose_spec (hcoord u hu)
      · simp [f, vfValues, Fin.append_left]
    rw [he]
    have h := congrArg (fun W : Set (Fin m → M) => vfValues z ∈ W) hφ
    simpa only [vfValues_injective.mem_set_image, Set.mem_ofPred_eq] using Iff.of_eq h

private theorem realize_snoc_type (S : Setting M) {m : ℕ} (z : Fin m → VF M)
    {t t' : VF M} (ht : GenericOver S t) (ht' : GenericOver S t') :
    ∃ x : Fin m → M, ∀ Λ : Set (Fin (m + 1) → M), (S.C.base : Set M).Definable LRV Λ →
      (Fin.snoc x t.val ∈ Λ ↔ Fin.snoc (vfValues z) t'.val ∈ Λ) := by
  let P := insert t.val (S.C.base : Set M)
  let I := {Λ : Set (Fin (m + 1) → M) // (S.C.base : Set M).Definable LRV Λ ∧
    Fin.snoc (vfValues z) t'.val ∈ Λ}
  let D : I → Set (Fin m → M) := fun i => (fun x => Fin.snoc x t.val) ⁻¹' i.val
  have hmap : P.DefinableMap LRV (fun x : Fin m → M => Fin.snoc x t.val) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using
        LRV.definableFun_const (Fin m) (Set.mem_insert t.val (S.C.base : Set M))
    · simpa only [Fin.snoc_castSucc] using (Set.DefinableFun.proj LRV (A := P) (i := j))
  have hD (i : I) : P.Definable LRV (D i) :=
    (i.2.1.mono (Set.subset_insert _ _)).preimage_map hmap
  have hfin (J : Finset I) : ∃ x, ∀ i ∈ J, x ∈ D i := by
    let A : Set (Fin (m + 1) → M) := ⋂ i ∈ J, i.1
    have hA : (S.C.base : Set M).Definable LRV A :=
      Set.definable_biInter_finset (fun i : I => i.2.1) J
    let π (x : Fin (m + 1) → M) : Fin 1 → M := fun _ => x (Fin.last m)
    let V : Set (Fin 1 → VF M) := {s | vfValues s ∈ π '' A}
    have hV : (S.C.base : Set M).Definable LRV (vfValues '' V) := by
      have hEq : vfValues '' V = π '' A ∩ {x : Fin 1 → M | iVF (x 0)} := by
        ext x
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨hv, (v 0).property⟩
        · rintro ⟨hx, hxVF⟩
          let v : Fin 1 → VF M := fun i => ⟨x i, by rwa [Subsingleton.elim i 0]⟩
          exact ⟨v, hx, rfl⟩
      rw [hEq]
      exact (hA.image_comp (fun _ : Fin 1 => Fin.last m)).inter
        (definableAt_sort (S.C.base : Set M) .vf).raw_definable
    have ht'V : (fun _ => t') ∈ V := by
      refine ⟨Fin.snoc (vfValues z) t'.val, Set.mem_iInter₂.mpr (fun i _ => i.2.2), ?_⟩
      funext i
      simp [π, vfValues]
    obtain ⟨y, hy, hyt⟩ := (genericOver_mem_iff S hV ht ht').mpr ht'V
    have hyLast : y (Fin.last m) = t.val := congrFun hyt 0
    have hySnoc : Fin.snoc (Fin.init y) t.val = y := by
      rw [← hyLast, Fin.snoc_init_self]
    refine ⟨Fin.init y, fun i hi => ?_⟩
    change Fin.snoc (Fin.init y) t.val ∈ i.1
    rw [hySnoc]
    exact Set.mem_iInter₂.mp hy i hi
  obtain ⟨x, hx⟩ := realize_definable_family S.C.saturated P
    (small_insert S.C.uncountable.le (S.C.base : Set M) S.C.small t.val) D hD hfin
  refine ⟨x, fun Λ hΛ => ⟨?_, fun h => hx ⟨Λ, hΛ, h⟩⟩⟩
  intro h
  by_contra! h'
  exact hx ⟨Λᶜ, hΛ.compl, h'⟩ h

private theorem exists_snoc_descent (S : Setting M) {m : ℕ} (a : Fin m → VF M)
    {V : Set (Fin 1 → VF M)}
    (hV : ((ext0 S a).C.base : Set M).Definable LRV (vfValues '' V)) :
    ∃ W : Set (Fin (m + 1) → VF M), (S.C.base : Set M).Definable LRV (vfValues '' W) ∧
      ∀ s : VF M, (fun _ => s) ∈ V ↔ Fin.snoc a s ∈ W := by
  obtain ⟨Ω, hΩ, hmem⟩ := exists_descent S a hV
  let σ : Fin (1 + m) ≃ Fin (m + 1) := finAddFlip
  let W : Set (Fin (m + 1) → VF M) := (fun x => x ∘ σ.symm) '' Ω
  have hW : (S.C.base : Set M).Definable LRV (vfValues '' W) := by
    have hraw : vfValues '' W = (fun x => x ∘ σ.symm) '' (vfValues '' Ω) := by
      rw [Set.image_image, Set.image_image]
      rfl
    rw [hraw]
    exact hΩ.image_comp_equiv σ.symm
  refine ⟨W, hW, fun s => (hmem (fun _ => s)).trans ?_⟩
  have e : Fin.snoc (α := fun _ => VF M) a s ∘ σ = Fin.append (fun _ : Fin 1 => s) a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Subsingleton.elim j 0]
      simp [σ, show Fin.natAdd m (0 : Fin 1) = Fin.last m by rfl]
    · simp [σ, show Fin.castAdd 1 j = j.castSucc by rfl]
  rw [← e]
  constructor
  · intro h
    exact ⟨_, h, funext fun i => by simp [Function.comp_def]⟩
  · rintro ⟨x, hx, h⟩
    have he : Fin.snoc (α := fun _ => VF M) a s ∘ σ = x := by
      rw [← h]
      funext i
      simp [Function.comp_def]
    rwa [he]

theorem exists_sameType_realization (S : Setting M) {m : ℕ} {Ψ : Set (Fin (m + 1) → VF M)}
    (hΨ : (S.C.base : Set M).Definable LRV (vfValues '' Ψ)) {z' : Fin m → VF M} (hz' : z' ∈ genericFibre Ψ)
    {t : VF M} (ht : GenericOver S t) :
    ∃ z'' : Fin m → VF M, SameType S z'' z' ∧ GenericOver (ext0 S z'') t ∧
      (Fin.snoc (α := fun _ => VF M) z'' t) ∈ Ψ := by
  obtain ⟨t', ht'⟩ := exists_genericOver (ext0 S z')
  obtain ⟨x, hx⟩ := realize_snoc_type S z' ht (ht'.mono (base_subset_ext0 S z'))
  have hb' := (snoc_mem_iff_genericFibre S hΨ z' ht').mpr hz'
  have hmem' : Fin.snoc (vfValues z') t'.val ∈ vfValues '' Ψ :=
    ⟨Fin.snoc z' t', hb', vfValues_snoc z' t'⟩
  obtain ⟨p, hp, hraw⟩ := (hx _ hΨ).mpr hmem'
  let z'' : Fin m → VF M := Fin.init p
  have hcode : vfValues z'' = x := by
    funext j
    change vfValues p j.castSucc = x j
    simpa only [Fin.snoc_castSucc] using congrFun hraw j.castSucc
  have hpair (Λ : Set (Fin (m + 1) → VF M))
      (hΛ : (S.C.base : Set M).Definable LRV (vfValues '' Λ)) :
      Fin.snoc z'' t ∈ Λ ↔ Fin.snoc z' t' ∈ Λ := by
    have h := hx _ hΛ
    rw [← hcode, ← vfValues_snoc z'' t, ← vfValues_snoc z' t'] at h
    simpa only [Set.mem_image, vfValues_injective.eq_iff, exists_eq_right] using h
  have hsame : SameType S z'' z' := by
    intro Θ hΘ
    have h := hx _ (hΘ.preimage_comp (Fin.castSucc (n := m)))
    simp only [Set.mem_preimage, Fin.snoc_comp_castSucc, ← hcode, Set.mem_image,
      vfValues_injective.eq_iff, exists_eq_right] at h
    exact h
  refine ⟨z'', hsame, genericOver_of_base_values (ext0 S z'') ht.1 ?_, (hpair Ψ hΨ).mpr hb'⟩
  intro u hu huBase
  let V := ballV (fun _ : Fin 1 => (0 : VF M)) u
  have hV : ((ext0 S z'').C.base : Set M).Definable LRV (vfValues '' V) := by
    change ((ext0 S z'').C.base : Set M).Definable LRV (vfValues '' ballV (fun _ => (0 : VF M)) u)
    rw [ballV_eq _ hu]
    exact vfBall_definable _ (fun _ => (ext0 S z'').zero_mem_base)
      ((ext0 S z'').finiteValue_named_of_mem u hu huBase)
  -- The descended ball has a generic fibre at z'' and therefore at z'.
  obtain ⟨W, hW, hWV⟩ := exists_snoc_descent S z'' hV
  have hgen : z'' ∈ genericFibre W := by
    refine ⟨u, hu, fun s _ hs => (hWV s).mp (fun _ => ?_)⟩
    simpa only [sub_zero] using hs
  have hgen' := (hsame _ (genericFibre_definable S hW)).mp hgen
  have htW := (hpair W hW).mpr ((snoc_mem_iff_genericFibre S hW z' ht').mpr hgen')
  have htV := (hWV t).mpr htW
  simpa only [sub_zero] using htV 0

theorem genericInjective_of_propertyF (hF : PropertyF M) : GenericInjective M := by
  intro T t ht u hu
  by_contra hu0
  let f : IFn T 1 := u • indBall T (fun _ => 0) 1 one_ne_zero (fun _ => T.zero_mem_base) T.one_mem_base
  have hf (s : VF M) (hs : GenericOver T s) :
      valueKCC f (fun _ => s) = kccBc (base_subset_ext0 T (fun _ : Fin 1 => s)) u := by
    have hs1 : Valued.v s < Valued.v (1 : VF M) := hs.lt_valuation one_ne_zero T.one_mem_base
    have hball : ∀ i : Fin 1, Valued.v ((fun _ : Fin 1 => s) i - (0 : VF M)) < Valued.v (1 : VF M) :=
      fun _ => by simpa only [sub_zero] using hs1
    dsimp only [f]
    rw [valueKCC_kccSmul, valueKCC_indBall_mem _ _ _ _ _ _ hball, mul_one]
  obtain ⟨V, hV, htV, hzero⟩ := hF T 1 f (fun _ => t) ((hf t ht).trans hu)
  obtain ⟨ε, hε0, hεT, hε⟩ := Escape.kccEscape T u hu0
  have hεg : GenericOver T ε := ⟨hε0, hεT⟩
  exact hε ((hf ε hεg).symm.trans (hzero _ ((genericOver_mem_iff T hV ht hεg).mp htV)))

#print axioms exists_genericOver
#print axioms GenericOver.mono
#print axioms genericOver_mem_iff
#print axioms genericFibre_definable
#print axioms snoc_mem_iff_genericFibre
#print axioms exists_descent
#print axioms exists_sameType_realization
#print axioms genericInjective_of_propertyF

end FourierSection5.Bdd
