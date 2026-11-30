import FourierSection3.Uniformize
import FourierSection3.Recenter
import FourierSection3.BaseChangeFn

/-!
# Equality of codes is first-order

* `forall_block`: universal quantification of a block of correctly sorted coordinates preserves
  definability over a base.
* `eqVF_definable`: the diagonal of `VF²`.
* `codeEqSet F`: the pairs `(x, y)` of points of `VFⁿ⁺¹` at which a term `F` has the same code; it is
  definable over `S` (`codeEqSet_definable`, `mem_codeEqSet`).
* Codes under pullback (`code_gPullRep_eq_iff`, `code_pullRep_eq_iff`): the codes of `θ^* F` at `x`
  and `y` coincide iff the codes of `F` at `θ x` and `θ y` coincide; base change does not change the
  code (`code_extRep`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Universal quantification of a block -/

/-- **Universal quantification of a block of coordinates.** -/
theorem forall_block {B : Base (M := M)} {p q : ℕ} {sp : Fin p → SortTag} {sq : Fin q → SortTag}
    {Φ : Set (Fin (p+q) → M)} (hΦ : DefinableOverBase B (Fin.append sp sq) Φ) :
    DefinableOverBase B sp {a | a ∈ sortedUniverse sp ∧ ∀ y, y ∈ sortedUniverse sq → Fin.append a y ∈ Φ} := by
  have hU := real_definableOverBase B (Fin.append sp sq) _ (sortedUniverse_definable B.real (Fin.append sp sq))
  have h := ((hU.sdiff hΦ).image_real (Fin.castAdd q)).compl
  have hs : Fin.append sp sq ∘ Fin.castAdd q = sp := by
    funext i; simp only [Function.comp_apply, Fin.append_left]
  rw [hs] at h
  convert h using 1
  ext a
  constructor
  · rintro ⟨ha, hall⟩
    refine ⟨ha, ?_⟩
    rintro ⟨w, ⟨hw, hwΦ⟩, hwa⟩
    apply hwΦ
    have hy : w ∘ Fin.natAdd p ∈ sortedUniverse sq := fun j => by
      have := hw (Fin.natAdd p j); simp only [Fin.append_right] at this; exact this
    have := hall _ hy
    rw [← hwa] at this
    have he : Fin.append (w ∘ Fin.castAdd q) (w ∘ Fin.natAdd p) = w := Fin.append_castAdd_natAdd
    rwa [he] at this
  · rintro ⟨ha, hn⟩
    refine ⟨ha, fun y hy => ?_⟩
    by_contra hyΦ
    apply hn
    refine ⟨Fin.append a y, ⟨fun k => ?_, hyΦ⟩, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.append_left]; exact ha i
      · simp only [Fin.append_right]; exact hy j
    · funext i; simp only [Function.comp_apply, Fin.append_left]

/-! ### The diagonal -/

theorem eqRaw_definable_aux {N : Type} (L : FirstOrder.Language) [L.Structure N] (Sx : Set N) :
    Sx.Definable L {z : Fin 2 → N | z 0 = z 1} := by
  refine ⟨(Term.var 0).equal (Term.var 1), ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_var]

theorem eqRaw_definable (Sx : Set M) :
    @Set.Definable M Sx LRV (CanonicalStructure.normalize (M := M)) (Fin 2) {z | z 0 = z 1} :=
  @eqRaw_definable_aux M LRV (CanonicalStructure.normalize (M := M)) Sx

/-- The diagonal of `VF²` is definable over any base. -/
theorem eqVF_definable (B : Base (M := M)) :
    DefinableOverBase B (fun _ : Fin 2 => SortTag.vf) {z | z 0 = z 1 ∧ z ∈ sortedUniverse fun _ => .vf} := by
  apply real_definableOverBase
  apply (definableOver_iff_normalized_raw B.real _ _).mpr
  have hU := ((definableOver_iff_normalized_raw B.real _ _).mp
    (sortedUniverse_definable B.real (fun _ : Fin 2 => SortTag.vf))).1
  exact ⟨@Set.Definable.inter M B.real LRV (CanonicalStructure.normalize (M := M)) (Fin 2) _ _
    (eqRaw_definable B.real) hU, fun z hz => hz.2⟩

/-! ### Differences in `𝔐` -/

/-- The raw `𝔐`. -/
def mmRaw : Set M := Subtype.val '' (MMset : Set (VFType (M := M)))

theorem subCode_mem_mmRaw (x y : VFType (M := M)) :
    SpecialTransformations.Section5.subCode x.val y.val ∈ mmRaw ↔ x - y ∈ MMset := by
  rw [SpecialTransformations.Section5.subCode_eq]
  constructor
  · rintro ⟨u, hu, hue⟩
    have : u = x - y := Subtype.ext hue
    rw [← this]; exact hu
  · intro h; exact ⟨_, h, rfl⟩

/-- `{z | zᵢ - zⱼ ∈ 𝔐}` is definable over `S`. -/
theorem subMM_definable (S : Setting M) {n : ℕ} (sn : Fin n → SortTag) (i j : Fin n) :
    DefinableOverBase S.base sn {z | ![SpecialTransformations.Section5.subCode (z i) (z j)] ∈
      {y : Fin 1 → M | y 0 ∈ mmRaw} ∧ z ∈ sortedUniverse sn} :=
  DefinableOverBase.preimage_real_map (mm_definableAtBase S) sn
    (fun z => ![SpecialTransformations.Section5.subCode (z i) (z j)])
    (fun k => by fin_cases k; exact SpecialTransformations.Section5.subCode_definable S.base.real i j)

/-! ### The locus of equal codes -/

variable (S : Setting M) {n k : ℕ}

/-- The code graph as a set of tuples `(x, r)` in the coordinates `Fin ((n+1) + (a+1))`. -/
def codeTuples (F : S.Rep n k) : Set (Fin ((n+1) + (F.arity + 1)) → M) :=
  {z | z ∘ (finSumFinEquiv : Fin (n+1) ⊕ Fin (F.arity + 1) ≃ Fin ((n+1) + (F.arity + 1))) ∈ codeGraph S F}

theorem tupleSort_eq_append (a b : ℕ) :
    SpecialTransformations.Section8.MixedLocal.tupleSort a b =
      Fin.append (fun _ : Fin a => SortTag.vf) (fun _ : Fin b => SortTag.rv) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [SpecialTransformations.Section8.MixedLocal.tupleSort]
  · simp [SpecialTransformations.Section8.MixedLocal.tupleSort]

theorem codeTuples_definable (F : S.Rep n k) :
    DefinableOverBase S.base (Fin.append (fun _ : Fin (n+1) => SortTag.vf) (fun _ : Fin (F.arity + 1) => SortTag.rv))
      (codeTuples S F) := by
  rw [← tupleSort_eq_append]
  exact codeGraph_definable S F

theorem mem_codeTuples (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M))
    (r : Fin (F.arity + 1) → CanonicalRV.RVSort M) :
    Fin.append (vfValues x) (rvValues r) ∈ codeTuples S F ↔ r ∈ code S F x := by
  rw [← rvFibre_codeGraph]
  show Fin.append (vfValues x) (rvValues r) ∘ finSumFinEquiv ∈ codeGraph S F ↔
    Sum.elim (vfValues x) (rvValues r) ∈ codeGraph S F
  have he : Fin.append (vfValues x) (rvValues r) ∘ finSumFinEquiv = Sum.elim (vfValues x) (rvValues r) := by
    funext i
    cases i with
    | inl j => simp only [Function.comp_apply, finSumFinEquiv_apply_left, Fin.append_left, Sum.elim_inl]
    | inr j => simp only [Function.comp_apply, finSumFinEquiv_apply_right, Fin.append_right, Sum.elim_inr]
  rw [he]

/-- The tuples of `codeTuples` are correctly sorted. -/
theorem codeTuples_sorted (F : S.Rep n k) {z : Fin ((n+1) + (F.arity + 1)) → M} (hz : z ∈ codeTuples S F) :
    (∀ i, iVF (z (Fin.castAdd _ i))) ∧ ∀ j, iRV (z (Fin.natAdd _ j)) := by
  have h := (codeTuples_definable S F).proper z hz
  exact ⟨fun i => by have := h (Fin.castAdd _ i); simp only [Fin.append_left] at this; exact this,
    fun j => by have := h (Fin.natAdd _ j); simp only [Fin.append_right] at this; exact this⟩

/-- **The pairs of points with equal codes.** -/
def codeEqSet (F : S.Rep n k) : Set (Fin ((n+1) + (n+1)) → M) :=
  {w | w ∈ sortedUniverse (fun _ => .vf) ∧ ∀ r : Fin (F.arity + 1) → M,
    r ∈ sortedUniverse (fun _ => .rv) →
      (Fin.append (w ∘ Fin.castAdd (n+1)) r ∈ codeTuples S F ↔ Fin.append (w ∘ Fin.natAdd (n+1)) r ∈ codeTuples S F)}

theorem codeEqSet_definable (F : S.Rep n k) :
    DefinableOverBase S.base (fun _ => .vf) (codeEqSet S F) := by
  let K := F.arity + 1
  let sB : Fin (((n+1) + (n+1)) + K) → SortTag :=
    Fin.append (fun _ : Fin ((n+1) + (n+1)) => SortTag.vf) (fun _ : Fin K => SortTag.rv)
  let π₁ : Fin ((n+1) + K) → Fin (((n+1) + (n+1)) + K) :=
    Fin.addCases (fun i => Fin.castAdd K (Fin.castAdd (n+1) i)) (fun j => Fin.natAdd _ j)
  let π₂ : Fin ((n+1) + K) → Fin (((n+1) + (n+1)) + K) :=
    Fin.addCases (fun i => Fin.castAdd K (Fin.natAdd (n+1) i)) (fun j => Fin.natAdd _ j)
  have hX := (codeTuples_definable S F).preimage_real sB π₁
  have hY := (codeTuples_definable S F).preimage_real sB π₂
  have hU := real_definableOverBase S.base sB _ (sortedUniverse_definable S.base.real sB)
  have hΦ := hU.sdiff ((hX.sdiff hY).union (hY.sdiff hX))
  have h := forall_block hΦ
  convert h using 1
  ext w
  have hc1 : ∀ r : Fin K → M, Fin.append w r ∘ π₁ = Fin.append (w ∘ Fin.castAdd (n+1)) r := fun r => by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [π₁, Function.comp_apply, Fin.addCases_left, Fin.append_left]
    · simp only [π₁, Function.comp_apply, Fin.addCases_right, Fin.append_right]
  have hc2 : ∀ r : Fin K → M, Fin.append w r ∘ π₂ = Fin.append (w ∘ Fin.natAdd (n+1)) r := fun r => by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [π₂, Function.comp_apply, Fin.addCases_left, Fin.append_left]
    · simp only [π₂, Function.comp_apply, Fin.addCases_right, Fin.append_right]
  constructor
  · rintro ⟨hw, hall⟩
    refine ⟨hw, fun r hr => ?_⟩
    have hs : Fin.append w r ∈ sortedUniverse sB := fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [sB, Fin.append_left]; exact hw i
      · simp only [sB, Fin.append_right]; exact hr j
    refine ⟨hs, ?_⟩
    have hiff := hall r hr
    rintro (⟨⟨h1, -⟩, h2⟩ | ⟨⟨h1, -⟩, h2⟩)
    · rw [hc1] at h1
      exact h2 ⟨by rw [hc2]; exact hiff.mp h1, hs⟩
    · rw [hc2] at h1
      exact h2 ⟨by rw [hc1]; exact hiff.mpr h1, hs⟩
  · rintro ⟨hw, hall⟩
    refine ⟨hw, fun r hr => ?_⟩
    obtain ⟨hs, hn⟩ := hall r hr
    constructor
    · intro h1
      by_contra h2
      exact hn (Or.inl ⟨⟨by rw [hc1]; exact h1, hs⟩, fun h => h2 (by rw [← hc2]; exact h.1)⟩)
    · intro h1
      by_contra h2
      exact hn (Or.inr ⟨⟨by rw [hc2]; exact h1, hs⟩, fun h => h2 (by rw [← hc1]; exact h.1)⟩)

theorem mem_codeEqSet (F : S.Rep n k) (x y : Fin (n+1) → VFType (M := M)) :
    Fin.append (vfValues x) (vfValues y) ∈ codeEqSet S F ↔ code S F x = code S F y := by
  have h1 : Fin.append (vfValues x) (vfValues y) ∘ Fin.castAdd (n+1) = vfValues x := by
    funext i; simp only [Function.comp_apply, Fin.append_left]
  have h2 : Fin.append (vfValues x) (vfValues y) ∘ Fin.natAdd (n+1) = vfValues y := by
    funext i; simp only [Function.comp_apply, Fin.append_right]
  simp only [codeEqSet, Set.mem_ofPred_eq, h1, h2]
  constructor
  · rintro ⟨-, hall⟩
    ext r
    have := hall (rvValues r) (fun j => (r j).property)
    rwa [mem_codeTuples, mem_codeTuples] at this
  · intro he
    refine ⟨fun k => ?_, fun r hr => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.append_left]; exact (x i).property
      · simp only [Fin.append_right]; exact (y j).property
    · let r' : Fin (F.arity + 1) → CanonicalRV.RVSort M := fun j => ⟨r j, hr j⟩
      have hr' : rvValues r' = r := rfl
      rw [← hr', mem_codeTuples, mem_codeTuples, he]

/-! ### Codes under pullback and base change -/

variable {S}

/-- Codes are determined by the fibre of the domain and the volume form. -/
theorem code_eq_of_fibre (F : S.Rep n k) (x y : Fin (n+1) → VFType (M := M))
    (hdom : ∀ r, (x, r) ∈ F.family.domain.carrier ↔ (y, r) ∈ F.family.domain.carrier)
    (hω : ∀ r (h : (x, r) ∈ F.family.domain.carrier) (h' : (y, r) ∈ F.family.domain.carrier),
      F.family.form.value ⟨(x, r), h⟩ = F.family.form.value ⟨(y, r), h'⟩) :
    code S F x = code S F y := by
  have key : ∀ x y : Fin (n+1) → VFType (M := M),
      (∀ r, (x, r) ∈ F.family.domain.carrier → (y, r) ∈ F.family.domain.carrier) →
      (∀ r (h : (x, r) ∈ F.family.domain.carrier) (h' : (y, r) ∈ F.family.domain.carrier),
        F.family.form.value ⟨(x, r), h⟩ = F.family.form.value ⟨(y, r), h'⟩) →
      code S F x ⊆ code S F y := by
    intro x y hd hv r' hr'
    obtain ⟨r, hr, rfl⟩ := dom_of_densGraph F x r' hr'
    have h' := hd r hr
    have hv' := hv r hr h'
    show (y, _) ∈ densGraph S F
    rw [hv']
    exact densGraph_of_dom F y r h'
  exact Set.Subset.antisymm (key x y (fun r => (hdom r).mp) hω)
    (key y x (fun r => (hdom r).mpr) (fun r h h' => (hω r h' h).symm))

/-- **Codes of a pullback along a `GPointMap`.** -/
theorem code_gPullRep_eq_iff (θ : GPointMap S m n) (F : S.Rep n k) (x y : Fin (m+1) → VFType (M := M)) :
    code S (gPullRep S θ F) x = code S (gPullRep S θ F) y ↔ code S F (θ.toFun x) = code S F (θ.toFun y) := by
  constructor
  · intro h
    obtain ⟨hdom, -⟩ := fibre_of_code_eq' (gPullRep S θ F) x y h
    ext r
    exact hdom r
  · intro h
    exact code_eq_of_fibre (gPullRep S θ F) x y (fun r => Set.ext_iff.mp h r) (fun r _ _ => rfl)

/-- **Codes of a pullback along a VF point map.** -/
theorem code_pullRep_eq_iff (θ : S.VFPointMap m n) (F : S.Rep n k) (x y : Fin (m+1) → VFType (M := M)) :
    code S (S.pullRep θ F) x = code S (S.pullRep θ F) y ↔ code S F (θ.toFun x) = code S F (θ.toFun y) := by
  constructor
  · intro h
    obtain ⟨hdom, -⟩ := fibre_of_code_eq' (S.pullRep θ F) x y h
    ext r
    exact hdom r
  · intro h
    exact code_eq_of_fibre (S.pullRep θ F) x y (fun r => Set.ext_iff.mp h r) (fun r _ _ => rfl)

/-- **Base change does not change the code.** -/
theorem code_extRep {T : Setting M} (h : S.Le T) (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    code T (extRep h F) x = code S F x := rfl

end FourierSection3
