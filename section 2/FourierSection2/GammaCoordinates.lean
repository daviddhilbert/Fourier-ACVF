import FourierSection2.Library

/-!
# Functions with `Γ`-coordinates: the valuation condition and the bases

Functions on `VFⁿ⁺¹ × Γˡ` (revised Section 2: `fn(A, KRC)` for `A ⊆ VFⁿ × Γˡ`) are coded by
their pullback along the valuation in the `Γ`-block: a point `γ ∈ Γˡ` is `v(c)` for a block
`c ∈ VFˡ`. This file collects what the construction needs about the condition `v(c) = γ`
(`GHasVal`):

* it is `Γ`-definable over any base containing `γ` (`gamma_hasVal`);
* `v(c) ∈ Γ(S⟨c⟩)` (`Setting.gammaOf_mem`), and more generally the value of a definable
  `Γ`-valued function at `x` lies in `Γ(S⟨x⟩)`;
* comparisons of the bases `S⟨γ⟩⟨x⟩`, `S⟨x⟩` and `S⟨c, x⟩` (`Setting.le_of_base_subset`,
  `Setting.extendGamma_extendVF_le`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier
  gammaPointCode gammaPointSort)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- The valuation `v(x) = vrv(rv(x)) ∈ Γ ∪ {∞}` of an element of `VF`. -/
abbrev gv (x : VFType (M := M)) : Values.GammaTop (M := M) := Values.vrv (CanonicalRV.encodedRv x)

/-- **`v(c) = γ`** for a block `c ∈ VFˡ` and `γ ∈ Γˡ` (it forces `c i ≠ 0`). -/
def GHasVal {l : ℕ} (c : Fin l → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) : Prop :=
  ∀ i, gv (c i) = (γ i).val

theorem gv_eq_of_hasVal {l : ℕ} {c c' : Fin l → VFType (M := M)} {γ : Fin l → Values.Gamma (M := M)}
    (h : GHasVal c γ) (h' : GHasVal c' γ) (i : Fin l) : gv (c i) = gv (c' i) :=
  (h i).trans (h' i).symm

theorem hasVal_of_gv_eq {l : ℕ} {c c' : Fin l → VFType (M := M)} {γ : Fin l → Values.Gamma (M := M)}
    (h : GHasVal c γ) (he : ∀ i, gv (c i) = gv (c' i)) : GHasVal c' γ :=
  fun i => (he i).symm.trans (h i)

/-- Every `γ ∈ Γˡ` is the value of a block in `VFˡ`. -/
theorem exists_hasVal {l : ℕ} (γ : Fin l → Values.Gamma (M := M)) :
    ∃ c : Fin l → VFType (M := M), GHasVal c γ := by
  choose c hc using fun i => CanonicalRV.encodedRv_surjective (M := M) (Setting.gammaRep (γ i))
  exact ⟨c, fun i => by rw [gv, hc i]; exact Setting.gammaRep_vrv (γ i)⟩

/-! ### `Γ`-definability of `v(c) = γ` -/

section Definability

variable {B : Base (M := M)}

theorem gamma_vrv_eq (γ : Values.Gamma (M := M)) (hγ : γ ∈ B.gamma) :
    GammaSetDefinable B {p : Point (M := M) 0 1 | Values.vrv (p.2 0) = γ.val} := by
  refine gamma_rv_set_of_base _ (gamma_name_definable B γ hγ) (fun x hx => hx.1) _ (fun p => ?_)
  constructor
  · intro h
    exact ⟨(p.2 0).property, val_ne_zero_of_vrv h, Set.mem_singleton_iff.mpr (Subtype.ext h)⟩
  · intro hp
    obtain ⟨hu', hvu⟩ := vrv_eq_of_mem_gammaPullback hp
    exact hvu

theorem gamma_gv_eq (γ : Values.Gamma (M := M)) (hγ : γ ∈ B.gamma) :
    GammaSetDefinable B {z : Point (M := M) 1 0 | gv (z.1 0) = γ.val} := by
  have h := (gammaLogicInput B).image_graph ((gammaLogicInput B).restrict_graph (gamma_vrv_eq γ hγ)
    ((gammaLogicInput B).swap_graph (SpecialTransformations.Section9.GammaLift.gamma_scalar_rv_graph (B := B))))
  convert h using 1
  ext z
  constructor
  · intro hz
    exact ⟨(Fin.elim0, fun _ => SpecialTransformations.Section5.rv (z.1 0)), hz, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem gamma_coord_gv_eq {N m : ℕ} (j : Fin N) (γ : Values.Gamma (M := M)) (hγ : γ ∈ B.gamma) :
    GammaSetDefinable B {q : Point (M := M) N m | gv (q.1 j) = γ.val} :=
  gamma_mixed_coordinate_preimage (gamma_gv_eq γ hγ) (fun _ : Fin 1 => j) (Fin.elim0 : Fin 0 → Fin m)

theorem gamma_univ_point {N m : ℕ} : GammaSetDefinable B (Set.univ : Set (Point (M := M) N m)) :=
  (gammaLogicInput B).real_set _ (SpecialTransformations.Section5.setDefinable
    (SpecialTransformations.Section5.PresentedSet.univ (SpecialTransformations.Section5.pointSpace (M := M) N m)
      B.real))

theorem gamma_forall_fin_point {N m : ℕ} : ∀ (l : ℕ) (A : Fin l → Set (Point (M := M) N m)),
    (∀ i, GammaSetDefinable B (A i)) → GammaSetDefinable B {q | ∀ i, q ∈ A i}
  | 0, A, _ => by
    convert (gamma_univ_point (B := B) (N := N) (m := m)) using 1
    ext q
    exact ⟨fun _ => trivial, fun _ i => i.elim0⟩
  | l+1, A, h => by
    have h1 := gamma_forall_fin_point l (fun i => A i.succ) (fun i => h i.succ)
    convert (gammaLogicInput B).inter (h 0) h1 using 1
    ext q
    exact ⟨fun hq => ⟨hq 0, fun i => hq i.succ⟩,
      fun hq i => Fin.cases hq.1 (fun j => hq.2 j) i⟩

/-- **`v(c) = γ` is `Γ`-definable** over any base containing `γ`, for `c` a block of
coordinates selected by `σ`. -/
theorem gamma_hasVal {l N m : ℕ} (σ : Fin l → Fin N) (γ : Fin l → Values.Gamma (M := M))
    (hγ : ∀ i, γ i ∈ B.gamma) :
    GammaSetDefinable B {q : Point (M := M) N m | GHasVal (q.1 ∘ σ) γ} :=
  gamma_forall_fin_point l (fun i => {q : Point (M := M) N m | gv (q.1 (σ i)) = (γ i).val})
    (fun i => gamma_coord_gv_eq (σ i) (γ i) (hγ i))

end Definability

/-! ### Comparisons of bases -/

theorem commonRealNames_mono' {B B' : Base (M := M)} (hr : B.real ⊆ B'.real) (hg : B.gamma ⊆ B'.gamma) :
    commonRealNames B ⊆ commonRealNames B' := by
  rintro y (hy | ⟨δ, hδ, rfl⟩)
  · exact Or.inl (hr hy)
  · exact Or.inr ⟨δ, hg hδ, rfl⟩

/-- `closureBase ⟨A, G ∪ D⟩ = closureBase ⟨A, G⟩` when `D ⊆ Γ(closureBase ⟨A, G⟩)`. -/
theorem closureBase_absorb_gamma (A : Set M) (G D : Set (Values.Gamma (M := M)))
    (hD : D ⊆ (closureBase (⟨A, G⟩ : Base (M := M))).gamma) :
    closureBase (⟨A, G ∪ D⟩ : Base (M := M)) = closureBase (⟨A, G⟩ : Base (M := M)) := by
  have h1 := closureBase_mono (B := (⟨A, G ∪ D⟩ : Base (M := M))) (C := closureBase ⟨A, G⟩)
    (subset_closureBase (⟨A, G⟩ : Base (M := M))).1 (Set.union_subset (subset_closureBase (⟨A, G⟩ : Base (M := M))).2 hD)
  rw [closureBase_idempotent] at h1
  have h2 := closureBase_mono (B := (⟨A, G⟩ : Base (M := M))) (C := ⟨A, G ∪ D⟩)
    (Set.Subset.refl _) Set.subset_union_left
  exact gammaBase_eq_of_components (Set.Subset.antisymm h1.1 h2.1) (Set.Subset.antisymm h1.2 h2.2)

namespace Setting

/-- The code context is monotone in the base. -/
theorem codes_subset_of_base {S T : Setting M} (hr : S.base.real ⊆ T.base.real)
    (hg : S.base.gamma ⊆ T.base.gamma) : S.codes ⊆ T.codes := by
  have h : (S.C.base : Set M) ∪ commonRealNames S.base ⊆ (T.C.base : Set M) ∪ commonRealNames T.base :=
    Set.union_subset_union hr (commonRealNames_mono' hr hg)
  exact Substructure.closure_mono h

/-- `S ≤ T` from the inclusion of the bases. -/
theorem le_of_base_subset {S T : Setting M} (hr : S.base.real ⊆ T.base.real)
    (hg : S.base.gamma ⊆ T.base.gamma) : S.Le T :=
  ⟨hr, hg, codes_subset_of_base hr hg⟩

/-- **`rv(x) ∈ RV(T)` for `x ∈ VF(T)`**. -/
theorem rv_mem_base (T : Setting M) {x : VFType (M := M)} (hx : x.val ∈ T.base.real) :
    (CanonicalRV.encodedRv x).val ∈ T.base.real := by
  have hcl : (closureBase T.base).real = T.base.real := by rw [T.closureBase_base]
  rw [← hcl] at hx ⊢
  obtain ⟨σ, hσ⟩ := hx
  have he : σ = .vf :=
    CanonicalStructure.sort_unique hM (hσ.proper x.val (Set.mem_singleton _)) x.property
  subst he
  exact ⟨.rv, definableClosureAtBase_function_symbol T.base Fn.rvMap ![x.val]
    (fun i => by fin_cases i; exact x.property) (fun i => by fin_cases i; exact hσ)⟩

/-- A `Γ`-definable set of `RV`-points gives a definable set of raw values. -/
theorem definableAtBase_of_gamma_rv {B : Base (M := M)} (X : Set M) (hXrv : ∀ x ∈ X, iRV x)
    (A : Set (Point (M := M) 0 1)) (hA : ∀ p : Point (M := M) 0 1, p ∈ A ↔ (p.2 0).val ∈ X)
    (h : GammaSetDefinable B A) : DefinableAtBase B .rv X := by
  have hset : gammaPointCode '' A = {z : Fin (0+1) → M | z 0 ∈ X} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hA p).mp hp
    · intro hz
      refine ⟨(Fin.elim0, fun _ => ⟨z 0, hXrv _ hz⟩), (hA _).mpr hz, ?_⟩
      funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      rfl
  have h' : DefinableOverBase B (gammaPointSort 0 1) (gammaPointCode '' A) := h
  rw [gammaPointSort_zero_one, hset] at h'
  exact h'

/-- **`Γ`-values of `RV(T)` lie in `Γ(T)`.** -/
theorem gammaOf_mem (T : Setting M) (r : CanonicalRV.RVSort M) (hr : r.val ∈ T.base.real)
    (hr0 : r.val ≠ iRVZero) : Values.gammaOf r hr0 ∈ T.base.gamma := by
  have hN : GammaSetDefinable T.base {p : Point (M := M) 0 1 |
      p.2 ∈ @SpecialTransformations.DefinableGeometry.DefSet.carrier LRV M
        (@CanonicalStructure.normalize M _) _ T.base.real
        (@sphereRV M (@CanonicalStructure.normalize M _) T.base.real r.val hr)} := gamma_rv_set_of_real _
  have hA : GammaSetDefinable T.base {p : Point (M := M) 0 1 | Values.vrv (p.2 0) = Values.vrv r} := by
    convert hN using 1
    ext p
    change Values.vrv (p.2 0) = Values.vrv r ↔
      (@iLe M (@CanonicalStructure.normalize M _) (p.2 0).val r.val ∧
        @iLe M (@CanonicalStructure.normalize M _) r.val (p.2 0).val)
    rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical T.hc]
    constructor
    · intro h
      exact ⟨(Values.vrv_le_iff _ _).mp h.le, (Values.vrv_le_iff _ _).mp h.ge⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm ((Values.vrv_le_iff _ _).mpr h1) ((Values.vrv_le_iff _ _).mpr h2)
  refine (T.mem_gamma_iff _).mpr (definableAtBase_of_gamma_rv _ (fun x hx => hx.1) _ (fun p => ?_) hA)
  constructor
  · intro h
    exact ⟨(p.2 0).property, val_ne_zero_of_vrv (γ := Values.gammaOf r hr0) h,
      Set.mem_singleton_iff.mpr (Subtype.ext h)⟩
  · intro hp
    obtain ⟨hu', hvu⟩ := vrv_eq_of_mem_gammaPullback hp
    exact hvu

/-- The value `v(x) ∈ Γ` of a nonzero `x`. -/
def gvGamma (x : VFType (M := M)) (hx : (CanonicalRV.encodedRv x).val ≠ iRVZero) : Values.Gamma (M := M) :=
  Values.gammaOf (CanonicalRV.encodedRv x) hx

/-- **`v(x) ∈ Γ(T)` for `x ∈ VF(T)`.** -/
theorem gv_mem_base (T : Setting M) {x : VFType (M := M)} (hx : x.val ∈ T.base.real)
    {γ : Values.Gamma (M := M)} (hγ : gv x = γ.val) : γ ∈ T.base.gamma := by
  have hr0 : (CanonicalRV.encodedRv x).val ≠ iRVZero := val_ne_zero_of_vrv hγ
  have h := T.gammaOf_mem (CanonicalRV.encodedRv x) (T.rv_mem_base hx) hr0
  have he : Values.gammaOf (CanonicalRV.encodedRv x) hr0 = γ := Subtype.ext hγ
  rwa [he] at h

/-! ### The bases `S⟨γ⟩⟨x⟩` -/

variable (S : Setting M)

theorem extendGamma_extendVF_base {l p : ℕ} (γ : Fin l → Values.Gamma (M := M)) (x : Fin p → VFType (M := M)) :
    ((S.extendGamma γ).extendVF x).base =
      closureBase ⟨S.base.real ∪ Set.range (fun j => (x j).val), S.base.gamma ∪ Set.range γ⟩ := by
  have h := closureBase_extend_extend S.base.real ∅ (Set.range fun j => (x j).val) S.base.gamma
    (Set.range γ) ∅
  refine h.trans ?_
  rw [Set.empty_union, Set.union_empty]

/-- A closed base contains the closure of any base below it. -/
theorem closureBase_subset_of (T : Setting M) {B0 : Base (M := M)} (hr : B0.real ⊆ T.base.real)
    (hg : B0.gamma ⊆ T.base.gamma) :
    (closureBase B0).real ⊆ T.base.real ∧ (closureBase B0).gamma ⊆ T.base.gamma := by
  have h := closureBase_mono (B := B0) (C := T.base) hr hg
  rw [T.closureBase_base] at h
  exact h

/-- **`S⟨γ⟩⟨x⟩ ≤ T`** when `T` contains `S`, `γ` and `x`. -/
theorem extendGamma_extendVF_le {l p : ℕ} (γ : Fin l → Values.Gamma (M := M)) (x : Fin p → VFType (M := M))
    {T : Setting M} (h : S.Le T) (hγ : ∀ i, γ i ∈ T.base.gamma) (hx : ∀ j, (x j).val ∈ T.base.real) :
    ((S.extendGamma γ).extendVF x).Le T := by
  have hc := T.closureBase_subset_of (B0 := ⟨S.base.real ∪ Set.range (fun j => (x j).val),
      S.base.gamma ∪ Set.range γ⟩)
    (Set.union_subset h.real (by rintro _ ⟨j, rfl⟩; exact hx j))
    (Set.union_subset h.gamma (by rintro _ ⟨i, rfl⟩; exact hγ i))
  rw [← extendGamma_extendVF_base] at hc
  exact le_of_base_subset hc.1 hc.2

/-- `S⟨x⟩ ≤ S⟨γ⟩⟨x⟩`. -/
theorem extendVF_le_extendGamma_extendVF {l p : ℕ} (γ : Fin l → Values.Gamma (M := M))
    (x : Fin p → VFType (M := M)) : (S.extendVF x).Le ((S.extendGamma γ).extendVF x) := by
  have h := closureBase_mono (B := ⟨S.base.real ∪ Set.range (fun j => (x j).val), S.base.gamma ∪ ∅⟩)
    (C := ⟨S.base.real ∪ Set.range (fun j => (x j).val), S.base.gamma ∪ Set.range γ⟩)
    (Set.Subset.refl _) (Set.union_subset_union_right _ (Set.empty_subset _))
  rw [← extendGamma_extendVF_base] at h
  exact le_of_base_subset h.1 h.2

/-- `S⟨γ⟩ ≤ S⟨γ⟩⟨x⟩`, named for use with `krcExt`. -/
theorem extendGamma_le_extendVF {l p : ℕ} (γ : Fin l → Values.Gamma (M := M)) (x : Fin p → VFType (M := M)) :
    (S.extendGamma γ).Le ((S.extendGamma γ).extendVF x) :=
  (S.extendGamma γ).le_extendVF x

/-- **`S⟨γ⟩ ≤ T`** when `T` contains `S` and `γ`. -/
theorem extendGamma_le {l : ℕ} (γ : Fin l → Values.Gamma (M := M)) {T : Setting M} (h : S.Le T)
    (hγ : ∀ i, γ i ∈ T.base.gamma) : (S.extendGamma γ).Le T := by
  have hc := T.closureBase_subset_of (B0 := ⟨S.base.real ∪ ∅, S.base.gamma ∪ Set.range γ⟩)
    (Set.union_subset h.real (Set.empty_subset _))
    (Set.union_subset h.gamma (by rintro _ ⟨i, rfl⟩; exact hγ i))
  exact le_of_base_subset hc.1 hc.2

/-- **`S⟨γ⟩⟨x⟩ = S⟨x⟩`** when `γ ∈ Γ(S⟨x⟩)`. -/
theorem extendGamma_extendVF_eq {l p : ℕ} (γ : Fin l → Values.Gamma (M := M)) (x : Fin p → VFType (M := M))
    (hγ : ∀ i, γ i ∈ (S.extendVF x).base.gamma) : (S.extendGamma γ).extendVF x = S.extendVF x := by
  have hB : closureBase (⟨(S.extendGamma γ).base.real ∪ Set.range (fun j => (x j).val),
      (S.extendGamma γ).base.gamma ∪ ∅⟩ : Base (M := M)) =
      closureBase ⟨S.base.real ∪ Set.range (fun j => (x j).val), S.base.gamma ∪ ∅⟩ := by
    refine (extendGamma_extendVF_base S γ x).trans ?_
    have ha := closureBase_absorb_gamma (S.base.real ∪ Set.range (fun j => (x j).val))
      (S.base.gamma ∪ ∅) (Set.range γ) (by rintro _ ⟨i, rfl⟩; exact hγ i)
    simp only [Set.union_empty] at ha ⊢
    exact ha
  exact eq_of_C (baseContext_eq rfl (closureBaseSubstructure_congr S.hc hB))
    (congrArg Base.gamma hB) rfl

/-- **`S⟨γ⟩⟨x⟩ ≤ S⟨c, x⟩`** for `v(c) = γ`. -/
theorem extendGamma_extendVF_le_append {l p : ℕ} {γ : Fin l → Values.Gamma (M := M)}
    {c : Fin l → VFType (M := M)} (hc : GHasVal c γ) (x : Fin p → VFType (M := M)) :
    ((S.extendGamma γ).extendVF x).Le (S.extendVF (Fin.append c x)) := by
  refine S.extendGamma_extendVF_le γ x (S.le_extendVF _) (fun i => ?_) (fun j => ?_)
  · have hci : (c i).val ∈ (S.extendVF (Fin.append c x)).base.real := by
      have := S.extendVF_contains (Fin.append c x) (Fin.castAdd p i)
      rwa [Fin.append_left] at this
    exact (S.extendVF (Fin.append c x)).gv_mem_base hci (hc i)
  · have := S.extendVF_contains (Fin.append c x) (Fin.natAdd l j)
    rwa [Fin.append_right] at this

end Setting

end FourierSection2
