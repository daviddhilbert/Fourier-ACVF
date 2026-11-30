import FourierSection3.Codes
import FourierSection3.ValueWitness
import IntegrationSection6.GammaTuplePromotion
import IntegrationSection6.GammaWitnessUniformity

/-!
# Uniformity in definable families of parameters

Three tools for passing from statements over the bases `S⟨c⟩` to statements in families definable
over `S`:

* **Fibres** (`fibreAt_definable`): the fibre `{y | (c, y) ∈ Y}` of a set `Y` definable over `S`
  at a tuple `c` of real elements is definable over `⟨S ∪ c⟩`.
* **Promotion** (`exists_family_of_extend`): conversely, a set definable over `S⟨c⟩` is the fibre at
  `c` of a set definable over `S` (integration-in-ACVF's `gamma_tuple_parameter_promotion`, after
  removing the definable closure with `DefinableOverBase.closureBase_iff`).
* **Gluing by compactness** (`uniformize`): let `Good c W` be a property of a set `W` depending on a
  parameter `c` in a set `C` definable over `S`, such that for every family `Y` definable over `S`
  the set of `c ∈ C` with `Good c (Y_c)` is definable over `S`. If for every `c ∈ C` some set
  definable over `⟨S ∪ c⟩` is good, then a single family `Y` definable over `S` has a good fibre at
  every `c ∈ C`. Each `c` has a good family `Y^c` (promotion); the sets of `c'` at which `Y^c` is good
  cover `C`, finitely many of them suffice (`gamma_finite_witnesses`, saturation), and the families
  are glued with priority to the first one that is good.

This is the compactness over formulas used for the definable radius of constancy (Definition 4.5)
and for Lemma B: the property "the fibre is good" must be first-order, which is the hypothesis
`hgood`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Fibres at real parameters -/

/-- The fibre of `Y ⊆ M^{p+q}` at `c ∈ M^p`. -/
def fibreAt {p q : ℕ} (Y : Set (Fin (p+q) → M)) (c : Fin p → M) : Set (Fin q → M) :=
  {y | Fin.append c y ∈ Y}

/-- An element of the real part of a base, of the right sort, is definable over it. -/
theorem definableClosure_of_mem_real (B : Base (M := M)) {σ : SortTag} {b : M} (hb : b ∈ B.real)
    (hσ : sortEval σ b) : DefinableClosureAtBase B σ b := by
  obtain ⟨τ, hτ⟩ := (subset_closureBase B).1 hb
  have hs : τ = σ := CanonicalStructure.sort_unique (inferInstance : M ⊨ Axioms.ACVF)
    (hτ.proper _ (Set.mem_singleton _)) hσ
  subst hs
  exact hτ

/-- **The fibre of a definable set at real parameters is definable over the base with the
parameters added.** -/
theorem fibreAt_definable {B : Base (M := M)} {p q : ℕ} {sp : Fin p → SortTag} {sq : Fin q → SortTag}
    {Y : Set (Fin (p+q) → M)} (hY : DefinableOverBase B (Fin.append sp sq) Y)
    (c : Fin p → M) (hc : ∀ i, sortEval (sp i) (c i)) :
    DefinableOverBase ⟨B.real ∪ Set.range c, B.gamma⟩ sq (fibreAt Y c) := by
  let B' : Base (M := M) := ⟨B.real ∪ Set.range c, B.gamma⟩
  have hsing : DefinableOverBase B' sp {c} :=
    tuple_singleton_definable_base B' sp c (fun i => definableClosure_of_mem_real B'
      (Or.inr ⟨i, rfl⟩) (hc i))
  have hT := hsing.preimage_real (Fin.append sp sq) (Fin.castAdd q)
  have hY' := hY.mono (C := B') Set.subset_union_left (subset_refl _)
  have hImg := (hY'.inter hT).image_real (Fin.natAdd p)
  have hs : (Fin.append sp sq) ∘ Fin.natAdd p = sq := by
    funext j; simp only [Function.comp_apply, Fin.append_right]
  rw [hs] at hImg
  convert hImg using 1
  ext y
  constructor
  · intro hy
    refine ⟨Fin.append c y, ⟨hy, ?_, hY.proper _ hy⟩, ?_⟩
    · show Fin.append c y ∘ Fin.castAdd q ∈ ({c} : Set (Fin p → M))
      rw [Set.mem_singleton_iff]
      funext i; simp only [Function.comp_apply, Fin.append_left]
    · funext j; simp only [Function.comp_apply, Fin.append_right]
  · rintro ⟨w, ⟨hwY, hwc, -⟩, rfl⟩
    have hc' : w ∘ Fin.castAdd q = c := Set.mem_singleton_iff.mp hwc
    show Fin.append c (w ∘ Fin.natAdd p) ∈ Y
    have hw : Fin.append c (w ∘ Fin.natAdd p) = w := by
      rw [← hc']
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left, Function.comp_apply]
      · simp only [Fin.append_right, Function.comp_apply]
    rw [hw]; exact hwY

/-! ### Promotion -/

/-- **A set definable over `S⟨c⟩` (the definable closure of `S ∪ c`) is the fibre at `c` of a set
definable over `S`.** -/
theorem exists_family_of_closure (B : Base (M := M)) {p q : ℕ} (sp : Fin p → SortTag)
    (sq : Fin q → SortTag) (c : Fin p → M) (hc : ∀ i, sortEval (sp i) (c i)) (W : Set (Fin q → M))
    (hW : DefinableOverBase ⟨B.real ∪ Set.range c, B.gamma⟩ sq W) :
    ∃ Y : Set (Fin (p+q) → M), DefinableOverBase B (Fin.append sp sq) Y ∧ fibreAt Y c = W := by
  obtain ⟨P, hP, hPc⟩ := gamma_tuple_parameter_promotion B sp sq c hc W hW
  refine ⟨{z | ((fun i => z (Fin.castAdd q i)), fun j => z (Fin.natAdd p j)) ∈ P}, hP, ?_⟩
  rw [← hPc]
  ext y
  show ((fun i => Fin.append c y (Fin.castAdd q i)), fun j => Fin.append c y (Fin.natAdd p j)) ∈ P ↔
    (c, y) ∈ P
  simp only [Fin.append_left, Fin.append_right]

/-- The base `S⟨x⟩` is the definable closure of `S ∪ x`. -/
theorem extendVF_base_eq (S : Setting M) {p : ℕ} (x : Fin p → VFType (M := M)) :
    (S.extendVF x).base = closureBase ⟨S.base.real ∪ Set.range (fun j => (x j).val), S.base.gamma⟩ := by
  show closureBase ⟨S.base.real ∪ _, S.base.gamma ∪ ∅⟩ = _
  rw [Set.union_empty]

/-- **Definability over `S⟨x⟩` is definability over `⟨S ∪ x⟩`.** -/
theorem definable_extendVF_iff (S : Setting M) {p q : ℕ} (x : Fin p → VFType (M := M))
    (sq : Fin q → SortTag) (W : Set (Fin q → M)) :
    DefinableOverBase (S.extendVF x).base sq W ↔
      DefinableOverBase ⟨S.base.real ∪ Set.range (vfValues x), S.base.gamma⟩ sq W := by
  rw [extendVF_base_eq]
  exact DefinableOverBase.closureBase_iff _ sq W

/-- **A set definable over `S⟨x⟩` is the fibre at `x` of a set definable over `S`.** -/
theorem exists_family_of_extend (S : Setting M) {p q : ℕ} (x : Fin p → VFType (M := M))
    (sq : Fin q → SortTag) (W : Set (Fin q → M)) (hW : DefinableOverBase (S.extendVF x).base sq W) :
    ∃ Y : Set (Fin (p+q) → M), DefinableOverBase S.base (Fin.append (fun _ => .vf) sq) Y ∧
      fibreAt Y (vfValues x) = W :=
  exists_family_of_closure S.base (fun _ => .vf) sq (vfValues x) (fun i => (x i).property) W
    ((definable_extendVF_iff S x sq W).mp hW)

/-- The fibre at `x` of a set definable over `S` is definable over `S⟨x⟩`. -/
theorem fibreAt_definable_extend (S : Setting M) {p q : ℕ} {sq : Fin q → SortTag}
    {Y : Set (Fin (p+q) → M)} (hY : DefinableOverBase S.base (Fin.append (fun _ => .vf) sq) Y)
    (x : Fin p → VFType (M := M)) : DefinableOverBase (S.extendVF x).base sq (fibreAt Y (vfValues x)) :=
  (definable_extendVF_iff S x sq _).mpr (fibreAt_definable hY (vfValues x) (fun i => (x i).property))

/-! ### Gluing by compactness -/

/-- The family glued from a list of families with priority: at `c`, the fibre of the first family
in the list whose index set contains `c`. -/
def glued {p q : ℕ} (V : List (Set (Fin p → M))) (Y : List (Set (Fin (p+q) → M))) (hl : V.length = Y.length) :
    Set (Fin (p+q) → M) :=
  ⋃ j : Fin V.length, {w | w ∘ Fin.castAdd q ∈ V.get j ∧
    (∀ j' : Fin V.length, j' < j → w ∘ Fin.castAdd q ∉ V.get j') ∧ w ∈ Y.get (j.cast hl)}

theorem glued_definable (B : Base (M := M)) {p q : ℕ} {sq : Fin q → SortTag}
    (V : List (Set (Fin p → M))) (Y : List (Set (Fin (p+q) → M))) (hl : V.length = Y.length)
    (hV : ∀ A ∈ V, DefinableOverBase B (fun _ => .vf) A)
    (hY : ∀ A ∈ Y, DefinableOverBase B (Fin.append (fun _ => .vf) sq) A) :
    DefinableOverBase B (Fin.append (fun _ => .vf) sq) (glued V Y hl) := by
  let s : Fin (p+q) → SortTag := Fin.append (fun _ => .vf) sq
  have hs : s ∘ Fin.castAdd q = fun _ => .vf := by
    funext i; simp only [s, Function.comp_apply, Fin.append_left]
  let Fj : Fin V.length → Set (Fin (p+q) → M) := fun j => {w | w ∘ Fin.castAdd q ∈ V.get j ∧
    (∀ j' : Fin V.length, j' < j → w ∘ Fin.castAdd q ∉ V.get j') ∧ w ∈ Y.get (j.cast hl)}
  have heq : glued V Y hl = ⋃ j ∈ (Finset.univ : Finset (Fin V.length)), Fj j := by
    ext w; simp only [glued, Fj, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  rw [heq]
  apply DefinableOverBase.finite_iUnion Finset.univ
  intro j _
  have h1 := (hV _ (List.get_mem V j)).preimage_real s (Fin.castAdd q)
  have h2 := DefinableOverBase.finite_iInter (B := B) (sn := s)
    (Finset.univ.filter (fun j' : Fin V.length => j' < j))
    (fun j' => {z | z ∘ Fin.castAdd q ∈ sortedUniverse (fun _ => .vf) \ V.get j' ∧ z ∈ sortedUniverse s})
    (fun j' _ => (hV _ (List.get_mem V j')).compl.preimage_real s (Fin.castAdd q))
  have h3 := hY _ (List.get_mem Y (j.cast hl))
  convert (h1.inter h2).inter h3 using 1
  ext w
  constructor
  · rintro ⟨hwV, hwn, hwY⟩
    have hws : w ∈ sortedUniverse s := (hY _ (List.get_mem Y (j.cast hl))).proper w hwY
    refine ⟨⟨⟨hwV, hws⟩, hws, fun j' hj' => ?_⟩, hwY⟩
    have hj'' : j' < j := (Finset.mem_filter.mp hj').2
    refine ⟨⟨fun i => ?_, hwn j' hj''⟩, hws⟩
    have := hws (Fin.castAdd q i)
    simp only [s, Fin.append_left] at this
    exact this
  · rintro ⟨⟨⟨hwV, -⟩, -, hwn⟩, hwY⟩
    exact ⟨hwV, fun j' hj' => (hwn j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)).1.2, hwY⟩

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem fibreAt_glued {p q : ℕ} (V : List (Set (Fin p → M))) (Y : List (Set (Fin (p+q) → M)))
    (hl : V.length = Y.length) (c : Fin p → M) (j : Fin V.length) (hj : c ∈ V.get j)
    (hmin : ∀ j' : Fin V.length, j' < j → c ∉ V.get j') :
    fibreAt (glued V Y hl) c = fibreAt (Y.get (j.cast hl)) c := by
  have hcast : ∀ y : Fin q → M, Fin.append c y ∘ Fin.castAdd q = c := fun y => by
    funext i; simp only [Function.comp_apply, Fin.append_left]
  ext y
  constructor
  · intro hy
    obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hy
    obtain ⟨h1, h2, h3⟩ := hj₁
    rw [hcast] at h1 h2
    have he : j₁ = j := by
      rcases lt_trichotomy j₁ j with hlt | heq | hgt
      · exact absurd h1 (hmin j₁ hlt)
      · exact heq
      · exact absurd hj (h2 j hgt)
    subst he
    exact h3
  · intro hy
    refine Set.mem_iUnion.mpr ⟨j, ?_, ?_, hy⟩
    · rw [hcast]; exact hj
    · intro j' hj'
      rw [hcast]; exact hmin j' hj'

variable (S : Setting M)

/-- **Gluing by compactness.** If at every parameter `c ∈ C` some set definable over `S⟨c⟩` has the
property `Good c`, and "the fibre at `c` is good" is a first-order condition on `c` for every family
definable over `S`, then one family definable over `S` has a good fibre at every `c ∈ C`. -/
theorem uniformize {p q : ℕ} (sq : Fin q → SortTag) (C : Set (Fin p → M))
    (hC : DefinableOverBase S.base (fun _ => .vf) C)
    (Good : (Fin p → M) → Set (Fin q → M) → Prop)
    (hgood : ∀ Y : Set (Fin (p+q) → M), DefinableOverBase S.base (Fin.append (fun _ => .vf) sq) Y →
      DefinableOverBase S.base (fun _ => .vf) {c | c ∈ C ∧ Good c (fibreAt Y c)})
    (hex : ∀ x : Fin p → VFType (M := M), vfValues x ∈ C →
      ∃ W, DefinableOverBase (S.extendVF x).base sq W ∧ Good (vfValues x) W) :
    ∃ Y : Set (Fin (p+q) → M), DefinableOverBase S.base (Fin.append (fun _ => .vf) sq) Y ∧
      ∀ c ∈ C, Good c (fibreAt Y c) := by
  -- for each point of `C`, a family that is good at it
  let I := {c : Fin p → M // c ∈ C}
  have hCvf : ∀ c ∈ C, ∀ i, iVF (c i) := fun c hc i => hC.proper c hc i
  let pt : I → Fin p → VFType (M := M) := fun c i => ⟨c.1 i, hCvf c.1 c.2 i⟩
  have hpt : ∀ c : I, vfValues (pt c) = c.1 := fun _ => rfl
  have hfam : ∀ c : I, ∃ Y : Set (Fin (p+q) → M),
      DefinableOverBase S.base (Fin.append (fun _ => .vf) sq) Y ∧ Good c.1 (fibreAt Y c.1) := by
    intro c
    obtain ⟨W, hW, hG⟩ := hex (pt c) (by rw [hpt]; exact c.2)
    obtain ⟨Y, hY, hYc⟩ := exists_family_of_extend S (pt c) sq W hW
    refine ⟨Y, hY, ?_⟩
    rw [← hpt c, hYc]; exact hG
  choose Yf hYf hGf using hfam
  let valid : I → Set (Fin p → M) := fun c => {c' | c' ∈ C ∧ Good c' (fibreAt (Yf c) c')}
  have hvalid : ∀ c, DefinableOverBase S.base (fun _ => .vf) (valid c) := fun c => hgood _ (hYf c)
  have hcover : ∀ c ∈ C, ∃ i, c ∈ valid i := fun c hc => ⟨⟨c, hc⟩, hc, hGf ⟨c, hc⟩⟩
  obtain ⟨J, hJ⟩ := gamma_finite_witnesses S.C.uncountable.le S.C.saturated S.C.small S.hΞ
    (fun _ => .vf) C hC valid hvalid hcover
  -- glue along a list of the finitely many indices
  let l := J.toList
  let V := l.map valid
  let Ys := l.map Yf
  have hl : V.length = Ys.length := by simp only [V, Ys, List.length_map]
  refine ⟨glued V Ys hl, glued_definable S.base V Ys hl ?_ ?_, fun c hc => ?_⟩
  · intro A hA
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
    exact hvalid i
  · intro A hA
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
    exact hYf i
  · -- the first index whose valid set contains `c`
    have hex' : ∃ j : ℕ, ∃ hj : j < V.length, c ∈ V.get ⟨j, hj⟩ := by
      obtain ⟨i, hi, hci⟩ := hJ c hc
      have himem : i ∈ l := Finset.mem_toList.mpr hi
      obtain ⟨j, hj⟩ := List.get_of_mem himem
      refine ⟨j.val, by simp only [V, List.length_map]; exact j.isLt, ?_⟩
      simp only [V, List.get_eq_getElem, List.getElem_map]
      have : l[j.val] = i := by rw [← hj]; rfl
      rw [this]; exact hci
    obtain ⟨j₀, hj₀def⟩ : ∃ j₀, j₀ = Nat.find hex' := ⟨_, rfl⟩
    obtain ⟨hj₀, hcj₀⟩ : ∃ hj : j₀ < V.length, c ∈ V.get ⟨j₀, hj⟩ := hj₀def ▸ Nat.find_spec hex'
    have hmin : ∀ j' : Fin V.length, j' < ⟨j₀, hj₀⟩ → c ∉ V.get j' := by
      intro j' hj' hcj'
      exact Nat.find_min hex' (show j'.val < Nat.find hex' from hj₀def ▸ hj') ⟨j'.isLt, hcj'⟩
    rw [fibreAt_glued V Ys hl c ⟨j₀, hj₀⟩ hcj₀ hmin]
    have hj₀l : j₀ < l.length := by simpa only [V, List.length_map] using hj₀
    have hcj₀' : c ∈ valid (l.get ⟨j₀, hj₀l⟩) := by
      simpa only [V, List.get_eq_getElem, List.getElem_map] using hcj₀
    have hY : Ys.get (Fin.cast hl ⟨j₀, hj₀⟩) = Yf (l.get ⟨j₀, hj₀l⟩) := by
      simp only [Ys, List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    rw [hY]
    exact hcj₀'.2

end FourierSection3
