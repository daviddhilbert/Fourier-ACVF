import FourierSection3.ExceptionalCosets

/-!
# Lemma 3.4: `fn^b(Ω) = fn^b(Ω)_fin + fn^b(VF/𝒪)`

`fn^b(Ω)_fin` is the set of functions in `fn^b(Ω)` whose support is contained in a finite union
of cosets of `𝒪` that is definable over `S` (`fnbOmegaFin`). The union of cosets need not be
a union of definable cosets: it is a set definable over `S` that is a union of finitely many
cosets of `𝒪`.

**Lemma 3.4** (`lemma_3_4`). Every `f ∈ fn^b(Ω)` is `f' + f''` with `f' ∈ fn^b(Ω)_fin` and
`f'' ∈ fn^b(VF/𝒪)`.

Proof (with the representative of Lemma 3.3 replaced by the fibre codes of the terms of a
representative). Write `f` as the class of a formal sum of representatives `F`. By Lemma 3.18 of
*Special transformations* the fibre code of each `F` is constant on all but finitely many cosets of
`𝒪` (`exceptional_finite`); let `D` be the union of the exceptional cosets of all the terms, a
set definable over `S` (`excListVF`). Put `f' = f · 𝟙_D` and `f'' = f - f'`. Off `D` the fibres of
every term are constant on cosets of `𝒪`, so the values of `f` are (`krcExt_eq_of_code`); on `D`,
`f''` vanishes. So `f''` is `𝒪`-invariant, and its support is contained in that of `f`.

The `𝔐`-invariance of `f` is used only to place `f'` in `fn^b(Ω)`; in particular Lemma 3.3 is not
needed for this proof.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-! ### `fn^b(Ω)_fin` -/

/-- `f` vanishes off a set definable over `S` that is a finite union of cosets of `𝒪`. -/
def FinCosetSupported (f : S.Fn 0) : Prop :=
  ∃ D : VFSet S 0,
    (∃ Fs : Finset (VFType (M := M)), ∀ x, x ∈ D.carrier ↔ ∃ c ∈ Fs, x 0 - c ∈ OOset) ∧
    ∀ x, x ∉ D.carrier → f.value x = 0

/-- **`fn^b(Ω)_fin`**: the functions in `fn^b(Ω)` supported in a finite definable union of
cosets of `𝒪`. -/
def fnbOmegaFin : Set (S.Fn 0) := {f | f ∈ fnbOmega S ∧ FinCosetSupported S f}

/-! ### The exceptional set of a formal sum -/

/-- The union of the exceptional sets of a list of representatives. -/
def excListCarrier (L : List (S.AnyRep 0)) : Set (Fin (0+1) → VFType (M := M)) :=
  {x | ∃ F ∈ L, x ∈ excCarrier S F.2}

theorem excListCarrier_gamma : ∀ L : List (S.AnyRep 0),
    GammaSetDefinable S.base {p : Point (M := M) (0+1) 0 | p.1 ∈ excListCarrier S L}
  | [] => by
    have h := (gammaLogicInput S.base).sdiff (ooVF S).gamma (ooVF S).gamma
    convert h using 1
    ext p
    constructor
    · rintro ⟨F, hF, -⟩
      exact absurd hF (List.not_mem_nil)
    · rintro ⟨h1, h2⟩
      exact absurd h1 h2
  | F :: L => by
    have h := (gammaLogicInput S.base).union (excCarrier_gamma S F.2) (excListCarrier_gamma L)
    convert h using 1
    ext p
    constructor
    · rintro ⟨G, hG, hx⟩
      rcases List.mem_cons.mp hG with rfl | hG
      · exact Or.inl hx
      · exact Or.inr ⟨G, hG, hx⟩
    · rintro (hx | ⟨G, hG, hx⟩)
      · exact ⟨F, List.mem_cons.mpr (Or.inl rfl), hx⟩
      · exact ⟨G, List.mem_cons.mpr (Or.inr hG), hx⟩

/-- The exceptional set of a list of representatives, as a set definable over `S`. -/
def excListVF (L : List (S.AnyRep 0)) : VFSet S 0 := ⟨excListCarrier S L, excListCarrier_gamma S L⟩

theorem excList_closed (L : List (S.AnyRep 0)) {x x' : Fin (0+1) → VFType (M := M)}
    (hx : x ∈ excListCarrier S L) (hd : x 0 - x' 0 ∈ OOset) : x' ∈ excListCarrier S L :=
  let ⟨F, hF, h⟩ := hx
  ⟨F, hF, excCarrier_closed F.2 h hd⟩

theorem excList_finite : ∀ L : List (S.AnyRep 0), ∃ Fs : Finset (VFType (M := M)),
    ∀ x, x ∈ excListCarrier S L ↔ ∃ c ∈ Fs, x 0 - c ∈ OOset
  | [] => ⟨∅, fun x => ⟨fun ⟨_, hF, _⟩ => absurd hF (List.not_mem_nil),
      fun ⟨c, hc, _⟩ => by simp at hc⟩⟩
  | F :: L => by
    classical
    obtain ⟨A, hA⟩ := excCarrier_finite S F.2
    obtain ⟨B, hB⟩ := excList_finite L
    refine ⟨A ∪ B, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨G, hG, hx⟩
      rcases List.mem_cons.mp hG with rfl | hG
      · obtain ⟨c, hc, hxc⟩ := (hA x).mp hx
        exact ⟨c, Finset.mem_union_left _ hc, hxc⟩
      · obtain ⟨c, hc, hxc⟩ := (hB x).mp ⟨G, hG, hx⟩
        exact ⟨c, Finset.mem_union_right _ hc, hxc⟩
    · rintro ⟨c, hc, hxc⟩
      rcases Finset.mem_union.mp hc with hc | hc
      · exact ⟨F, List.mem_cons.mpr (Or.inl rfl), (hA x).mpr ⟨c, hc, hxc⟩⟩
      · obtain ⟨G, hG, hx⟩ := (hB x).mpr ⟨c, hc, hxc⟩
        exact ⟨G, List.mem_cons.mpr (Or.inr hG), hx⟩

/-! ### Lemma 3.4 -/

/-- Off the exceptional set of a list of terms, the value of their sum is invariant under
translation by `𝒪`. -/
theorem listValue_invariant (L : List (S.AnyRep 0)) {x x' : Fin (0+1) → VFType (M := M)}
    (hx : x ∉ excListCarrier S L) (hd : x 0 - x' 0 ∈ OOset) {T : Setting M}
    (h : (S.extendVF x).Le T) (h' : (S.extendVF x').Le T) :
    krcExt h (S.listValue L x) = krcExt h' (S.listValue L x') := by
  show krcExt h (L.map fun F => S.krcValue F.2 x).sum = krcExt h' (L.map fun F => S.krcValue F.2 x').sum
  refine (map_list_sum (krcExt h) _).trans (Eq.trans ?_ (map_list_sum (krcExt h') _).symm)
  rw [List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun F hF => ?_)
  have hxF : x ∉ excCarrier S F.2 := fun hxF => hx ⟨F, hF, hxF⟩
  exact krcExt_eq_of_code S F.2 x x' (code_eq_of_not_exc F.2 hxF (x' 0) hd) h h'

/-- **Lemma 3.4, explicit form**: for a representative `P` of `f`, `f · 𝟙_D ∈ fn^b(Ω)_fin` and
`f - f · 𝟙_D ∈ fn^b(VF/𝒪)`, where `D` is the union of the exceptional cosets of the terms of `P`. -/
theorem lemma_3_4_rep (f : S.Fn 0) (hf : f ∈ fnbOmega S) (P : S.FRep 0) (hP : (⟦P⟧ : S.Fn 0) = f) :
    restrictFn S (excListVF S (P.pos ++ P.neg)) f ∈ fnbOmegaFin S ∧
      f - restrictFn S (excListVF S (P.pos ++ P.neg)) f ∈ fnbVFO S := by
  let L := P.pos ++ P.neg
  let D := excListVF S L
  let f' := restrictFn S D f
  let f'' := f - f'
  have hval : ∀ x, f.value x = P.value x := fun x => by rw [← hP]; rfl
  have hv1 : ∀ x, x ∈ D.carrier → f''.value x = 0 := fun x hx => by
    show (f - f').value x = 0
    rw [sub_eq_add_neg, Fn.value_add, Fn.value_neg, value_restrictFn_mem S D x f hx, add_neg_cancel]
  have hv2 : ∀ x, x ∉ D.carrier → f''.value x = f.value x := fun x hx => by
    show (f - f').value x = f.value x
    rw [sub_eq_add_neg, Fn.value_add, Fn.value_neg, value_restrictFn_not_mem S D x f hx, neg_zero,
      add_zero]
  -- `f''` is `𝒪`-invariant
  have hinv : IsInvariant S OOset f'' := by
    intro x x' e he _ hlast h h'
    have hlast' : x' 0 = x 0 - e := hlast
    have hd : x 0 - x' 0 ∈ OOset := by rw [hlast', sub_sub_cancel]; exact he
    by_cases hxD : x ∈ D.carrier
    · have hx'D : x' ∈ D.carrier := excList_closed S L hxD hd
      calc krcExt h (f''.value x) = krcExt h 0 := congrArg (krcExt h) (hv1 x hxD)
        _ = 0 := (krcExt h).map_zero
        _ = krcExt h' 0 := (krcExt h').map_zero.symm
        _ = krcExt h' (f''.value x') := congrArg (krcExt h') (hv1 x' hx'D).symm
    · have hx'D : x' ∉ D.carrier := fun hx' => hxD (excList_closed S L hx' (oo_sub_comm hd))
      have hpos : x ∉ excListCarrier S P.pos := fun ⟨F, hF, hxF⟩ =>
        hxD ⟨F, List.mem_append.mpr (Or.inl hF), hxF⟩
      have hneg : x ∉ excListCarrier S P.neg := fun ⟨F, hF, hxF⟩ =>
        hxD ⟨F, List.mem_append.mpr (Or.inr hF), hxF⟩
      calc krcExt h (f''.value x) = krcExt h (S.listValue P.pos x - S.listValue P.neg x) :=
            congrArg (krcExt h) ((hv2 x hxD).trans (hval x))
        _ = krcExt h (S.listValue P.pos x) - krcExt h (S.listValue P.neg x) := (krcExt h).map_sub _ _
        _ = krcExt h' (S.listValue P.pos x') - krcExt h' (S.listValue P.neg x') :=
            congrArg₂ (· - ·) (listValue_invariant S P.pos hpos hd h h')
              (listValue_invariant S P.neg hneg hd h h')
        _ = krcExt h' (S.listValue P.pos x' - S.listValue P.neg x') := ((krcExt h').map_sub _ _).symm
        _ = krcExt h' (f''.value x') := congrArg (krcExt h') ((hv2 x' hx'D).trans (hval x')).symm
  -- `f''` has bounded support
  have hbdd : f''.HasBoundedSupport := by
    obtain ⟨β, hβ⟩ := hf.2
    refine ⟨β, fun x hx => hβ x ?_⟩
    have hx' : f''.value x ≠ 0 := hx
    by_cases hxD : x ∈ D.carrier
    · exact absurd (hv1 x hxD) hx'
    · show f.value x ≠ 0
      rw [← hv2 x hxD]; exact hx'
  have hf'' : f'' ∈ fnbVFO S := ⟨hinv, hbdd⟩
  have hf'eq : f' = f - f'' := by show f' = f - (f - f'); abel
  refine ⟨⟨?_, ?_⟩, hf''⟩
  · show f' ∈ fnbOmega S
    rw [hf'eq]
    exact (fnbOmega S).sub_mem hf (fnbVFO_le_fnbOmega S hf'')
  · exact ⟨D, excList_finite S L, fun x hx => value_restrictFn_not_mem S D x f hx⟩

/-- **Lemma 3.4**. Every `f ∈ fn^b(Ω)` is the sum of a function in `fn^b(Ω)_fin` and a
function in `fn^b(VF/𝒪)`. -/
theorem lemma_3_4 (f : S.Fn 0) (hf : f ∈ fnbOmega S) :
    ∃ f' f'' : S.Fn 0, f' ∈ fnbOmegaFin S ∧ f'' ∈ fnbVFO S ∧ f = f' + f'' := by
  obtain ⟨P, hP⟩ := Quotient.exists_rep f
  obtain ⟨h1, h2⟩ := lemma_3_4_rep S f hf P hP
  exact ⟨_, _, h1, h2, by abel⟩

end FourierSection3
