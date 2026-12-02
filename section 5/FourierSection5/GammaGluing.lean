import FourierSection3.Library

/-!
# Gluing by compactness with `Γ`-parameters, invariant under the choice of codes

A `Γ`-point `γ` is carried by a code `t ∈ RV` with `vrv(t) = γ` (special_transformations' `Code`, `values`). A
set definable over a base with the name `γ` is the fibre at `γ` of a `Relation`: a set of pairs (codes, point)
definable over the real base and invariant under codes with the same values (`Relation.invariant`).

* `relFamily Q`: from a relation in `k + l` code variables, the relation in `k` code variables whose fibre is
  the family `t ↦ Q.fibre (δ, values t)` of points `(t, b)` (`fibreAt_relFamily`).
* `exists_gamma_family`: **a set definable over `S` with the names `values t₀` is the fibre at `t₀` of a family
  definable over `S` whose fibres depend on the code `t` only through `values t`.**
* `uniformizeGamma`: gluing by compactness (as Section 3's `uniformizeMixed`) with witnesses definable over the
  base with the names `values t`, and a property `Good` invariant under codes with the same values: the glued
  family is good at every code and its fibres depend on the codes only through their values.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open FourierSection2 FourierSection2.Setting
open FourierSection3
open IntegrationInACVF.Section6

namespace FourierSection5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### The family of fibres of a relation -/

/-- The index map `(u, t) ⊕ b ↦ u ⊕ (t, b)`. -/
def famIdx (k l q : ℕ) : Fin (k + l) ⊕ Fin q → Fin k ⊕ Fin (l + q) :=
  Sum.elim (Fin.addCases (fun j => Sum.inl j) (fun i => Sum.inr (Fin.castAdd q i))) (fun j => Sum.inr (Fin.natAdd l j))

/-- **`(u, (t, b)) ∈ relFamily Q` iff `u`, `t` are codes and `((u, t), b) ∈ Q`.** -/
def relFamily {S : Set M} {k l q : ℕ} {sq : Fin q → SortTag} (Q : Relation S (k + l) q sq) :
    Relation S k (l + q) (Fin.append (fun _ : Fin l => SortTag.rv) sq) where
  carrier := {p | Proper p.1 ∧ Proper (fun i => p.2 (Fin.castAdd q i)) ∧
    (Fin.append p.1 (fun i => p.2 (Fin.castAdd q i)), fun j => p.2 (Fin.natAdd l j)) ∈ Q.carrier}
  definable := by
    have hset : {z : Fin k ⊕ Fin (l + q) → M | (z ∘ Sum.inl, z ∘ Sum.inr) ∈
        {p : (Fin k → M) × (Fin (l + q) → M) | Proper p.1 ∧ Proper (fun i => p.2 (Fin.castAdd q i)) ∧
          (Fin.append p.1 (fun i => p.2 (Fin.castAdd q i)), fun j => p.2 (Fin.natAdd l j)) ∈ Q.carrier}} =
        ((fun g : Fin k ⊕ Fin (l + q) → M => g ∘ Sum.inl) ⁻¹' {a | Proper a} ∩
          (fun g : Fin k ⊕ Fin (l + q) → M => g ∘ (fun i => Sum.inr (Fin.castAdd q i))) ⁻¹' {a | Proper a}) ∩
        (fun g : Fin k ⊕ Fin (l + q) → M => g ∘ famIdx k l q) ⁻¹'
          {w : Fin (k + l) ⊕ Fin q → M | (w ∘ Sum.inl, w ∘ Sum.inr) ∈ Q.carrier} := by
      ext z
      have e1 : (z ∘ famIdx k l q) ∘ Sum.inl = Fin.append (z ∘ Sum.inl) (fun i => (z ∘ Sum.inr) (Fin.castAdd q i)) := by
        funext j
        refine Fin.addCases (fun j => ?_) (fun i => ?_) j
        · simp only [Function.comp_apply, famIdx, Sum.elim_inl, Fin.addCases_left, Fin.append_left]
        · simp only [Function.comp_apply, famIdx, Sum.elim_inl, Fin.addCases_right, Fin.append_right]
      have e2 : (z ∘ famIdx k l q) ∘ Sum.inr = fun j => (z ∘ Sum.inr) (Fin.natAdd l j) := by
        funext j; simp only [Function.comp_apply, famIdx, Sum.elim_inr]
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, e1, e2]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
    have hp1 := @Set.Definable.preimage_comp M S LRV (CanonicalStructure.normalize (M := M))
      (Fin k) (Fin k ⊕ Fin (l + q)) Sum.inl _ (proper_normalized_definable S)
    have hp2 := @Set.Definable.preimage_comp M S LRV (CanonicalStructure.normalize (M := M))
      (Fin l) (Fin k ⊕ Fin (l + q)) (fun i => Sum.inr (Fin.castAdd q i)) _ (proper_normalized_definable S)
    have hq := @Set.Definable.preimage_comp M S LRV (CanonicalStructure.normalize (M := M))
      (Fin (k + l) ⊕ Fin q) (Fin k ⊕ Fin (l + q)) (famIdx k l q) _ Q.definable
    rw [hset]
    let N := CanonicalStructure.normalize (M := M)
    letI := N
    exact (hp1.inter hp2).inter hq
  proper := fun p hp => ⟨hp.1, fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact (hp.2.1 i).1
    · rw [Fin.append_right]; exact (Q.proper _ hp.2.2).2 j⟩
  invariant := by
    intro t u htu b
    by_cases hb : Proper (fun i => b (Fin.castAdd q i))
    · let c : Fin l → Code (M := M) := fun i => ⟨⟨b (Fin.castAdd q i), (hb i).1⟩, (hb i).2⟩
      have hrc : ∀ v : Fin k → Code (M := M),
          Fin.append (rawTuple v) (fun i => b (Fin.castAdd q i)) = rawTuple (Fin.append v c) := fun v => by
        funext j
        refine Fin.addCases (fun j => ?_) (fun i => ?_) j
        · simp only [Fin.append_left, rawTuple]
        · simp only [Fin.append_right, rawTuple]; rfl
      have hv : values (Fin.append t c) = values (Fin.append u c) := by
        funext j
        refine Fin.addCases (fun j => ?_) (fun i => ?_) j
        · simp only [values, Fin.append_left]; exact congrFun htu j
        · simp only [values, Fin.append_right]
      show (Proper (rawTuple t) ∧ Proper (fun i => b (Fin.castAdd q i)) ∧
          (Fin.append (rawTuple t) (fun i => b (Fin.castAdd q i)), fun j => b (Fin.natAdd l j)) ∈ Q.carrier) ↔
        (Proper (rawTuple u) ∧ Proper (fun i => b (Fin.castAdd q i)) ∧
          (Fin.append (rawTuple u) (fun i => b (Fin.castAdd q i)), fun j => b (Fin.natAdd l j)) ∈ Q.carrier)
      rw [hrc t, hrc u]
      simp only [rawTuple_proper, true_and, hb]
      exact Q.invariant _ _ hv _
    · exact ⟨fun h => absurd h.2.1 hb, fun h => absurd h.2.1 hb⟩

/-- **The fibre of the family at the codes `c` is `Q.fibre (δ, values c)`.** -/
theorem fibreAt_relFamily {S : Set M} {k l q : ℕ} {sq : Fin q → SortTag} (Q : Relation S (k + l) q sq)
    (δ : Fin k → Values.Gamma (M := M)) (c : Fin l → Code (M := M)) :
    fibreAt ((relFamily Q).fibre δ) (rawTuple c) = Q.fibre (Fin.append δ (values c)) := by
  ext y
  have hrc : Fin.append (rawTuple (representatives δ)) (rawTuple c) = rawTuple (Fin.append (representatives δ) c) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp only [Fin.append_left, rawTuple]
    · simp only [Fin.append_right, rawTuple]
  have hv : values (Fin.append (representatives δ) c) = Fin.append δ (values c) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp only [values, Fin.append_left]; exact congrFun (representatives_values δ) j
    · simp only [values, Fin.append_right]
  have e1 : (fun i => (Fin.append (rawTuple c) y : Fin (l + q) → M) (Fin.castAdd q i)) = rawTuple c := by
    funext i; simp only [Fin.append_left]
  have e2 : (fun j => (Fin.append (rawTuple c) y : Fin (l + q) → M) (Fin.natAdd l j)) = y := by
    funext j; simp only [Fin.append_right]
  show (rawTuple (representatives δ), Fin.append (rawTuple c) y) ∈ (relFamily Q).carrier ↔ _
  show (Proper (rawTuple (representatives δ)) ∧ Proper (fun i => (Fin.append (rawTuple c) y : Fin (l + q) → M)
      (Fin.castAdd q i)) ∧ _) ↔ _
  rw [e1, e2, hrc, Q.mem_fibre_iff (Fin.append (representatives δ) c) _ hv y]
  simp only [rawTuple_proper, true_and]

/-! ### Families invariant under the codes -/

/-- **A set definable over `S` with the names `values t₀` is the fibre at `t₀` of a family definable over `S`
whose fibres depend on the codes only through their values.** -/
theorem exists_gamma_family (S : Setting M) {l q : ℕ} (sq : Fin q → SortTag) (t₀ : Fin l → Code (M := M))
    (W : Set (Fin q → M)) (hW : DefinableOverBase ⟨S.base.real, S.base.gamma ∪ Set.range (values t₀)⟩ sq W) :
    ∃ Y : Set (Fin (l + q) → M), DefinableOverBase S.base (Fin.append (fun _ : Fin l => SortTag.rv) sq) Y ∧
      fibreAt Y (rawTuple t₀) = W ∧
      ∀ t t' : Fin l → Code (M := M), values t = values t' → fibreAt Y (rawTuple t) = fibreAt Y (rawTuple t') := by
  obtain ⟨k, γ, hγ, R, hR⟩ := hW
  have hch : ∀ j, γ j ∉ S.base.gamma → ∃ i, values t₀ i = γ j := fun j hj => by
    rcases hγ j with h | ⟨i, hi⟩
    · exact absurd h hj
    · exact ⟨i, hi⟩
  let π : Fin k → Fin (k + l) := fun j =>
    if h : γ j ∈ S.base.gamma then Fin.castAdd l j else Fin.natAdd k (Classical.choose (hch j h))
  let δ : Fin k → Values.Gamma (M := M) := fun j => if γ j ∈ S.base.gamma then γ j else 1
  have hδ : ∀ j, δ j ∈ S.base.gamma := fun j => by
    by_cases h : γ j ∈ S.base.gamma
    · simp only [δ, if_pos h]; exact h
    · simp only [δ, if_neg h]; exact S.gamma_one_mem
  have hπ : (Fin.append δ (values t₀)) ∘ π = γ := by
    funext j
    by_cases h : γ j ∈ S.base.gamma
    · simp only [Function.comp_apply, π, dif_pos h, Fin.append_left, δ, if_pos h]
    · simp only [Function.comp_apply, π, dif_neg h, Fin.append_right]
      exact Classical.choose_spec (hch j h)
  obtain ⟨Q, hQ⟩ := DefinableWith.reparam ⟨R, hR⟩ π hπ
  refine ⟨(relFamily Q).fibre δ, ⟨k, δ, hδ, relFamily Q, rfl⟩, ?_, fun t t' htt' => ?_⟩
  · rw [fibreAt_relFamily, hQ]
  · rw [fibreAt_relFamily, fibreAt_relFamily, htt']

/-! ### Gluing -/

theorem fibreAt_glued_congr {p q : ℕ} (V : List (Set (Fin p → M))) (Y : List (Set (Fin (p+q) → M)))
    (hl : V.length = Y.length) (c c' : Fin p → M) (hV : ∀ j : Fin V.length, c ∈ V.get j ↔ c' ∈ V.get j)
    (hY : ∀ j : Fin Y.length, fibreAt (Y.get j) c = fibreAt (Y.get j) c') :
    fibreAt (glued V Y hl) c = fibreAt (glued V Y hl) c' := by
  have hcast : ∀ (x : Fin p → M) (y : Fin q → M), Fin.append x y ∘ Fin.castAdd q = x := fun x y => by
    funext i; simp only [Function.comp_apply, Fin.append_left]
  have key : ∀ (x : Fin p → M) (y : Fin q → M), y ∈ fibreAt (glued V Y hl) x ↔
      ∃ j : Fin V.length, x ∈ V.get j ∧ (∀ j' : Fin V.length, j' < j → x ∉ V.get j') ∧
        y ∈ fibreAt (Y.get (j.cast hl)) x := fun x y => by
    show Fin.append x y ∈ glued V Y hl ↔ _
    simp only [glued, Set.mem_iUnion, Set.mem_setOf_eq, hcast]
    rfl
  ext y
  rw [key, key]
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j, (hV j).mp h1, fun j' hj' h => h2 j' hj' ((hV j').mpr h), by rw [← hY]; exact h3⟩
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j, (hV j).mpr h1, fun j' hj' h => h2 j' hj' ((hV j').mp h), by rw [hY]; exact h3⟩

/-- The codes of a proper tuple. -/
def toCodes {l : ℕ} (c : Fin l → M) (hc : Proper c) : Fin l → Code (M := M) :=
  fun i => ⟨⟨c i, (hc i).1⟩, (hc i).2⟩

theorem rawTuple_toCodes {l : ℕ} (c : Fin l → M) (hc : Proper c) : rawTuple (toCodes c hc) = c := rfl

/-- **Gluing by compactness with `Γ`-parameters**, with witnesses definable over the base with the names of the
values of the codes, and a code-invariant `Good`: the glued family is good at every code of `C` and its fibres
depend on the codes only through their values. -/
theorem uniformizeGamma (S : Setting M) {l q : ℕ} (sq : Fin q → SortTag)
    (C : Set (Fin l → M)) (hC : DefinableOverBase S.base (fun _ => SortTag.rv) C) (hCp : ∀ c ∈ C, Proper c)
    (hCinv : ∀ t t' : Fin l → Code (M := M), values t = values t' → (rawTuple t ∈ C ↔ rawTuple t' ∈ C))
    (Good : (Fin l → M) → Set (Fin q → M) → Prop)
    (hGinv : ∀ t t' : Fin l → Code (M := M), values t = values t' → ∀ W, Good (rawTuple t) W ↔ Good (rawTuple t') W)
    (hgood : ∀ Y : Set (Fin (l+q) → M), DefinableOverBase S.base (Fin.append (fun _ : Fin l => SortTag.rv) sq) Y →
      DefinableOverBase S.base (fun _ => SortTag.rv) {c | c ∈ C ∧ Good c (fibreAt Y c)})
    (hex : ∀ t : Fin l → Code (M := M), rawTuple t ∈ C → ∃ W,
      DefinableOverBase ⟨S.base.real, S.base.gamma ∪ Set.range (values t)⟩ sq W ∧ Good (rawTuple t) W) :
    ∃ Y : Set (Fin (l+q) → M), DefinableOverBase S.base (Fin.append (fun _ : Fin l => SortTag.rv) sq) Y ∧
      (∀ c ∈ C, Good c (fibreAt Y c)) ∧
      ∀ t t' : Fin l → Code (M := M), rawTuple t ∈ C → values t = values t' →
        fibreAt Y (rawTuple t) = fibreAt Y (rawTuple t') := by
  let I := {c : Fin l → M // c ∈ C}
  have hfam : ∀ c : I, ∃ Y : Set (Fin (l+q) → M),
      DefinableOverBase S.base (Fin.append (fun _ : Fin l => SortTag.rv) sq) Y ∧ Good c.1 (fibreAt Y c.1) ∧
      ∀ t t' : Fin l → Code (M := M), values t = values t' → fibreAt Y (rawTuple t) = fibreAt Y (rawTuple t') := by
    intro c
    obtain ⟨W, hW, hG⟩ := hex (toCodes c.1 (hCp c.1 c.2)) c.2
    obtain ⟨Y, hY, hYc, hinv⟩ := exists_gamma_family S sq _ W hW
    exact ⟨Y, hY, by rw [← rawTuple_toCodes c.1 (hCp c.1 c.2), hYc]; exact hG, hinv⟩
  choose Yf hYf hGf hIf using hfam
  let valid : I → Set (Fin l → M) := fun c => {c' | c' ∈ C ∧ Good c' (fibreAt (Yf c) c')}
  have hvalid : ∀ c, DefinableOverBase S.base (fun _ => SortTag.rv) (valid c) := fun c => hgood _ (hYf c)
  have hcover : ∀ c ∈ C, ∃ i, c ∈ valid i := fun c hc => ⟨⟨c, hc⟩, hc, hGf ⟨c, hc⟩⟩
  obtain ⟨J, hJ⟩ := gamma_finite_witnesses S.C.uncountable.le S.C.saturated S.C.small S.hΞ
    (fun _ => SortTag.rv) C hC valid hvalid hcover
  let L := J.toList
  let V := L.map valid
  let Ys := L.map Yf
  have hl : V.length = Ys.length := by simp only [V, Ys, List.length_map]
  have hvinv : ∀ (i : I) (t t' : Fin l → Code (M := M)), values t = values t' →
      (rawTuple t ∈ valid i ↔ rawTuple t' ∈ valid i) := fun i t t' h => by
    show (rawTuple t ∈ C ∧ Good (rawTuple t) (fibreAt (Yf i) (rawTuple t))) ↔
      (rawTuple t' ∈ C ∧ Good (rawTuple t') (fibreAt (Yf i) (rawTuple t')))
    rw [hCinv t t' h, hIf i t t' h, hGinv t t' h]
  refine ⟨glued V Ys hl, glued_definable_gen S.base V Ys hl ?_ ?_, fun c hc => ?_, fun t t' _ htt' => ?_⟩
  · intro A hA
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
    exact hvalid i
  · intro A hA
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
    exact hYf i
  · have hex' : ∃ j : ℕ, ∃ hj : j < V.length, c ∈ V.get ⟨j, hj⟩ := by
      obtain ⟨i, hi, hci⟩ := hJ c hc
      have himem : i ∈ L := Finset.mem_toList.mpr hi
      obtain ⟨j, hj⟩ := List.get_of_mem himem
      refine ⟨j.val, by simp only [V, List.length_map]; exact j.isLt, ?_⟩
      simp only [V, List.get_eq_getElem, List.getElem_map]
      have : L[j.val] = i := by rw [← hj]; rfl
      rw [this]; exact hci
    obtain ⟨j₀, hj₀def⟩ : ∃ j₀, j₀ = Nat.find hex' := ⟨_, rfl⟩
    obtain ⟨hj₀, hcj₀⟩ : ∃ hj : j₀ < V.length, c ∈ V.get ⟨j₀, hj⟩ := hj₀def ▸ Nat.find_spec hex'
    have hmin : ∀ j' : Fin V.length, j' < ⟨j₀, hj₀⟩ → c ∉ V.get j' := by
      intro j' hj' hcj'
      exact Nat.find_min hex' (show j'.val < Nat.find hex' from hj₀def ▸ hj') ⟨j'.isLt, hcj'⟩
    rw [fibreAt_glued V Ys hl c ⟨j₀, hj₀⟩ hcj₀ hmin]
    have hj₀l : j₀ < L.length := by simpa only [V, List.length_map] using hj₀
    have hcj₀' : c ∈ valid (L.get ⟨j₀, hj₀l⟩) := by
      simpa only [V, List.get_eq_getElem, List.getElem_map] using hcj₀
    have hY : Ys.get (Fin.cast hl ⟨j₀, hj₀⟩) = Yf (L.get ⟨j₀, hj₀l⟩) := by
      simp only [Ys, List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    rw [hY]
    exact hcj₀'.2
  · refine fibreAt_glued_congr V Ys hl _ _ (fun j => ?_) (fun j => ?_)
    · have hjl : j.val < L.length := by simpa only [V, List.length_map] using j.isLt
      have e : V.get j = valid (L.get ⟨j.val, hjl⟩) := by
        simp only [V, List.get_eq_getElem, List.getElem_map]
      rw [e]
      exact hvinv _ t t' htt'
    · have hjl : j.val < L.length := by simpa only [Ys, List.length_map] using j.isLt
      have e : Ys.get j = Yf (L.get ⟨j.val, hjl⟩) := by
        simp only [Ys, List.get_eq_getElem, List.getElem_map]
      rw [e]
      exact hIf _ t t' htt'

end FourierSection5
