import FourierSection3.LastBoundBase

/-!
# Gluing by compactness over parameters with `RV` coordinates

`uniformize` (in `Uniformize`) glues objects chosen over the bases `S⟨c⟩` for parameters `c` in `VF`.
For functions with `Γ`-parameters, a value `γ ∈ Γ` is carried by a code `t ∈ RV` with `vrv(t) = γ`, so
the parameters are tuples of mixed sorts.

* `uniformizeMixed`: the same gluing for parameters `c` of any sorts `sp`, with the objects definable
  over `S` together with the coordinates of `c`.
* `gammaClosure_cval`: the value `vrv(t)` of a code `t` of the base is a `Γ`-point definable over the
  base; hence (`definable_of_gamma_codes`) a set definable over the base with the names `vrv(tᵢ)`
  added is definable over the base when the codes `tᵢ` are in it. With
  `DefinableOverBase.closureBase_iff` this turns definability over `S⟨a, γ⟩` into definability over
  `S` together with `(a, t)`, the form `uniformizeMixed` asks for.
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

/-! ### Gluing -/

theorem glued_definable_gen (B : Base (M := M)) {p q : ℕ} {sp : Fin p → SortTag} {sq : Fin q → SortTag}
    (V : List (Set (Fin p → M))) (Y : List (Set (Fin (p+q) → M))) (hl : V.length = Y.length)
    (hV : ∀ A ∈ V, DefinableOverBase B sp A)
    (hY : ∀ A ∈ Y, DefinableOverBase B (Fin.append sp sq) A) :
    DefinableOverBase B (Fin.append sp sq) (glued V Y hl) := by
  let s : Fin (p+q) → SortTag := Fin.append sp sq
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
    (fun j' => {z | z ∘ Fin.castAdd q ∈ sortedUniverse sp \ V.get j' ∧ z ∈ sortedUniverse s})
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

variable (S : Setting M)

/-- **Gluing by compactness, for parameters of any sorts.** -/
theorem uniformizeMixed {p q : ℕ} (sp : Fin p → SortTag) (sq : Fin q → SortTag) (C : Set (Fin p → M))
    (hC : DefinableOverBase S.base sp C)
    (Good : (Fin p → M) → Set (Fin q → M) → Prop)
    (hgood : ∀ Y : Set (Fin (p+q) → M), DefinableOverBase S.base (Fin.append sp sq) Y →
      DefinableOverBase S.base sp {c | c ∈ C ∧ Good c (fibreAt Y c)})
    (hex : ∀ c ∈ C, ∃ W, DefinableOverBase ⟨S.base.real ∪ Set.range c, S.base.gamma⟩ sq W ∧ Good c W) :
    ∃ Y : Set (Fin (p+q) → M), DefinableOverBase S.base (Fin.append sp sq) Y ∧
      ∀ c ∈ C, Good c (fibreAt Y c) := by
  let I := {c : Fin p → M // c ∈ C}
  have hfam : ∀ c : I, ∃ Y : Set (Fin (p+q) → M),
      DefinableOverBase S.base (Fin.append sp sq) Y ∧ Good c.1 (fibreAt Y c.1) := by
    intro c
    obtain ⟨W, hW, hG⟩ := hex c.1 c.2
    obtain ⟨Y, hY, hYc⟩ := exists_family_of_closure S.base sp sq c.1 (fun i => hC.proper c.1 c.2 i) W hW
    exact ⟨Y, hY, hYc ▸ hG⟩
  choose Yf hYf hGf using hfam
  let valid : I → Set (Fin p → M) := fun c => {c' | c' ∈ C ∧ Good c' (fibreAt (Yf c) c')}
  have hvalid : ∀ c, DefinableOverBase S.base sp (valid c) := fun c => hgood _ (hYf c)
  have hcover : ∀ c ∈ C, ∃ i, c ∈ valid i := fun c hc => ⟨⟨c, hc⟩, hc, hGf ⟨c, hc⟩⟩
  obtain ⟨J, hJ⟩ := gamma_finite_witnesses S.C.uncountable.le S.C.saturated S.C.small S.hΞ
    sp C hC valid hvalid hcover
  let l := J.toList
  let V := l.map valid
  let Ys := l.map Yf
  have hl : V.length = Ys.length := by simp only [V, Ys, List.length_map]
  refine ⟨glued V Ys hl, glued_definable_gen S.base V Ys hl ?_ ?_, fun c hc => ?_⟩
  · intro A hA
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
    exact hvalid i
  · intro A hA
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
    exact hYf i
  · have hex' : ∃ j : ℕ, ∃ hj : j < V.length, c ∈ V.get ⟨j, hj⟩ := by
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

/-! ### The value of a code is a definable `Γ`-point -/

/-- The pairs of nonzero codes with the same value. -/
theorem samePair_definable (B : Base (M := M)) :
    DefinableOverBase B (fun _ : Fin 2 => SortTag.rv)
      {z : Fin 2 → M | (∀ i, NonzeroRV (z i)) ∧ iLe (z 0) (z 1) ∧ iLe (z 1) (z 0)} := by
  have hLe := lePair_definable B
  have hLe' := hLe.preimage_real (fun _ : Fin 2 => SortTag.rv) ![1, 0]
  have hNZ : DefinableAtBase B .rv {x | NonzeroRV x} :=
    real_definableAtBase B .rv _ (nonzero_rv_sorted_definable B.real)
  have h0 := DefinableOverBase.preimage_real hNZ (fun _ : Fin 2 => SortTag.rv) (fun _ : Fin 1 => (0 : Fin 2))
  have h1 := DefinableOverBase.preimage_real hNZ (fun _ : Fin 2 => SortTag.rv) (fun _ : Fin 1 => (1 : Fin 2))
  convert ((hLe.inter hLe').inter h0).inter h1 using 1
  ext z
  constructor
  · rintro ⟨hnz, h01, h10⟩
    have hs : z ∈ sortedUniverse (fun _ : Fin 2 => SortTag.rv) := fun i => (hnz i).1
    refine ⟨⟨⟨⟨fun i => (hnz i).1, h01⟩, ⟨⟨fun i => ?_, h10⟩, hs⟩⟩, ⟨hnz 0, hs⟩⟩, ⟨hnz 1, hs⟩⟩
    fin_cases i
    · exact (hnz 1).1
    · exact (hnz 0).1
  · rintro ⟨⟨⟨⟨-, h01⟩, ⟨⟨-, h10⟩, -⟩⟩, ⟨hz0, -⟩⟩, ⟨hz1, -⟩⟩
    refine ⟨fun i => ?_, h01, h10⟩
    fin_cases i
    · exact hz0
    · exact hz1

/-- **The value of a nonzero code of the base is a `Γ`-point definable over the base.** -/
theorem gammaClosure_cval (B : Base (M := M)) (t : M) (ht : NonzeroRV t) (htB : t ∈ B.real) :
    GammaDefinableClosureAtBase B (cval t ht) := by
  have hP := samePair_definable B
  have hP' : DefinableOverBase B (Fin.append (fun _ : Fin 1 => SortTag.rv) (fun _ : Fin 1 => SortTag.rv))
      {z : Fin (1+1) → M | (∀ i, NonzeroRV (z i)) ∧ iLe (z 0) (z 1) ∧ iLe (z 1) (z 0)} := by
    have hs : Fin.append (fun _ : Fin 1 => SortTag.rv) (fun _ : Fin 1 => SortTag.rv) = fun _ => SortTag.rv := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left, Fin.append_right]
    rw [hs]; exact hP
  have hfib := fibreAt_definable hP' ![t] (fun i => by fin_cases i; exact ht.1)
  have hreal : B.real ∪ Set.range ![t] = B.real := Set.union_eq_left.mpr (by
    rintro _ ⟨i, rfl⟩; fin_cases i; exact htB)
  have hbase : (⟨B.real ∪ Set.range ![t], B.gamma⟩ : Base (M := M)) = B := by rw [hreal]
  rw [hbase] at hfib
  change DefinableOverBase B (fun _ : Fin 1 => SortTag.rv) {z | z 0 ∈ Values.gammaPullback {cval t ht}}
  convert hfib using 1
  ext z
  have h1 : (Fin.append ![t] z : Fin (1+1) → M) 0 = t := by
    show Fin.append ![t] z (Fin.castAdd 1 0) = t; rw [Fin.append_left]; rfl
  have h2 : (Fin.append ![t] z : Fin (1+1) → M) 1 = z 0 := by
    show Fin.append ![t] z (Fin.natAdd 1 0) = z 0; rw [Fin.append_right]
  show z 0 ∈ Values.gammaPullback {cval t ht} ↔ (Fin.append ![t] z : Fin (1+1) → M) ∈
    {z : Fin (1+1) → M | (∀ i, NonzeroRV (z i)) ∧ iLe (z 0) (z 1) ∧ iLe (z 1) (z 0)}
  simp only [Set.mem_ofPred_eq, h1, h2]
  constructor
  · rintro ⟨hRV, h0, hv⟩
    have hz : NonzeroRV (z 0) := ⟨hRV, h0⟩
    have he : cval (z 0) hz = cval t ht := Set.mem_singleton_iff.mp hv
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · show NonzeroRV ((Fin.append ![t] z : Fin (1+1) → M) 0); rw [h1]; exact ht
      · show NonzeroRV ((Fin.append ![t] z : Fin (1+1) → M) 1); rw [h2]; exact hz
    · exact (cval_le_iff t (z 0) ht hz).mp he.symm.le
    · exact (cval_le_iff (z 0) t hz ht).mp he.le
  · rintro ⟨hnz, h01, h10⟩
    have hz : NonzeroRV (z 0) := by have := hnz 1; rwa [h2] at this
    refine ⟨hz.1, hz.2, Set.mem_singleton_iff.mpr ?_⟩
    exact le_antisymm ((cval_le_iff (z 0) t hz ht).mpr h10) ((cval_le_iff t (z 0) ht hz).mpr h01)

/-- **Names of values of codes can be removed** when the codes are in the base. -/
theorem definable_of_gamma_codes (B : Base (M := M)) {l q : ℕ} (sq : Fin q → SortTag)
    (t : Fin l → M) (ht : ∀ i, NonzeroRV (t i)) (htB : ∀ i, t i ∈ B.real) (W : Set (Fin q → M))
    (hW : DefinableOverBase ⟨B.real, B.gamma ∪ Set.range (fun i => cval (t i) (ht i))⟩ sq W) :
    DefinableOverBase B sq W := by
  apply hW.eliminate_definable_params
  · intro c hc
    obtain ⟨σ, hσ⟩ := (subset_closureBase B).1 hc
    exact ⟨σ, hσ⟩
  · rintro γ (hγ | ⟨i, rfl⟩)
    · exact gamma_name_definable B γ hγ
    · exact gammaClosure_cval B (t i) (ht i) (htB i)

end FourierSection3
