import FourierSection3.UniformLemma33Inv
import FourierSection3.GammaCosetUnion

/-!
# One finite family of cosets for all `c`

Let `E ⊆ VF^l × VF^{m+1} × VF` be definable over `S`, with points `(c, a, d)`. Suppose that at each
`(c, a)` the fibre of `E` is an `𝒪`-invariant finite union of cosets of `𝒪`, and that it depends
on `c` only through `rv(c)`.

**Theorem** (`cosets_uniform_in_c`). For each `a` there is one finite set `Fs` of points of `VF` with
`E_{(c, a)} ⊆ Fs + 𝒪` for **every** `c`.

The proof replaces `c` by `t = rv(c) ∈ RV^l` (`exSet`, the image of `E` under `(c, a, d) ↦ (a, rv(c), d)`)
and applies `finite_cosets_over_rv`.

**Corollary** (`exists_ooDecomposition_codes_inv_uniform`). The representative of
`exists_ooDecomposition_codes_inv` has, at each `a`, codes that vanish at `(c, a, d)` for every `c`
as soon as `d` lies outside `Fs + 𝒪` for one finite set `Fs` depending only on `a`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open SpecialTransformations.Section5 (RawFun rawProj rvCode rvCode_eq rvCode_definable)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {l m : ℕ}

/-! ### Coordinates `(a, t, d, c)` -/

variable (l m)

/-- The sorts of `(a, t, d)`, `t ∈ RV^l`. -/
abbrev sortAT : Fin ((m+1) + l + 1) → SortTag :=
  Fin.append (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin l => SortTag.rv)) (fun _ : Fin 1 => SortTag.vf)

/-- The sorts of `(a, t, d, c)`. -/
abbrev sortATC : Fin (((m+1) + l + 1) + l) → SortTag :=
  Fin.append (sortAT l m) (fun _ : Fin l => SortTag.vf)

variable {l m}

def kA (j : Fin (m+1)) : Fin (((m+1) + l + 1) + l) := Fin.castAdd l (Fin.castAdd 1 (Fin.castAdd l j))
def kT (i : Fin l) : Fin (((m+1) + l + 1) + l) := Fin.castAdd l (Fin.castAdd 1 (Fin.natAdd (m+1) i))
def kD : Fin (((m+1) + l + 1) + l) := Fin.castAdd l (Fin.natAdd ((m+1) + l) (0 : Fin 1))
def kC (i : Fin l) : Fin (((m+1) + l + 1) + l) := Fin.natAdd ((m+1) + l + 1) i

variable (l m)

/-- `(a, t, d, c) ↦ (c, a, d)`. -/
def idxE : Fin (l + m + 1 + 1) → Fin (((m+1) + l + 1) + l) :=
  Fin.lastCases kD (Fin.addCases (m := l) (n := m+1) (fun i => kC i) (fun j => kA j))

variable {l m}

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_idxE (v : Fin (((m+1) + l + 1) + l) → M) :
    v ∘ idxE l m = Fin.snoc (Fin.append (m := l) (n := m+1) (fun i => v (kC i)) (fun j => v (kA j))) (v kD) := by
  funext p
  refine Fin.lastCases ?_ (fun p' => ?_) p
  · simp only [Function.comp_apply, idxE, Fin.lastCases_last, Fin.snoc_last]
  · simp only [Function.comp_apply, idxE, Fin.lastCases_castSucc, Fin.snoc_castSucc]
    refine Fin.addCases (m := l) (n := m+1) (fun i => ?_) (fun j => ?_) p'
    · simp only [Fin.addCases_left, Fin.append_left]
    · simp only [Fin.addCases_right, Fin.append_right]

/-- The tuples `(a, t, d, c)` with `t = rv(c)` and `(c, a, d) ∈ E`. -/
def zSet (E : Set (Fin (l + m + 1 + 1) → M)) : Set (Fin (((m+1) + l + 1) + l) → M) :=
  {v | v ∘ idxE l m ∈ E ∧ v ∈ sortedUniverse (sortATC l m)} ∩
    {v | v ∈ sortedUniverse (sortATC l m) ∧ ∀ i ∈ (Finset.univ : Finset (Fin l)),
      v ∈ {v | ![v (kT i), rvCode (v (kC i))] ∈ {z : Fin 2 → M | z 0 = z 1 ∧ z ∈ sortedUniverse fun _ => .rv} ∧
        v ∈ sortedUniverse (sortATC l m)}}

/-- The image of `E` under `(c, a, d) ↦ (a, rv(c), d)`. -/
def exSet (E : Set (Fin (l + m + 1 + 1) → M)) : Set (Fin ((m+1) + l + 1) → M) :=
  (fun v => v ∘ Fin.castAdd l) '' zSet E

variable {S}

theorem exSet_definable {E : Set (Fin (l + m + 1 + 1) → M)} (hE : DefinableOverBase S.base (fun _ => .vf) E) :
    DefinableOverBase S.base (sortAT l m) (exSet E) := by
  have h1 : DefinableOverBase S.base (sortATC l m) {v | v ∘ idxE l m ∈ E ∧ v ∈ sortedUniverse (sortATC l m)} :=
    hE.preimage_real _ _
  have h2 := DefinableOverBase.finite_iInter (B := S.base) (sn := sortATC l m) Finset.univ
    (fun i : Fin l => {v | ![v (kT i), rvCode (v (kC i))] ∈
        {z : Fin 2 → M | z 0 = z 1 ∧ z ∈ sortedUniverse fun _ => .rv} ∧ v ∈ sortedUniverse (sortATC l m)})
    (fun i _ => DefinableOverBase.preimage_real_map (eqRV_definable S.base) _ _ (fun j => by
      fin_cases j
      · exact rawProj S.base.real _
      · exact rvCode_definable S.base.real _))
  have h := (h1.inter h2).image_real (Fin.castAdd l)
  have hs : sortATC l m ∘ Fin.castAdd l = sortAT l m := by
    funext i; simp only [sortATC, Function.comp_apply, Fin.append_left]
  rw [hs] at h
  exact h

/-- **Membership in the image.** -/
theorem mem_exSet (E : Set (Fin (l + m + 1 + 1) → M)) (a : Fin (m+1) → VFType (M := M)) (t : Fin l → M)
    (d : VFType (M := M)) :
    (Fin.append (Fin.append (vfValues a) t) ![d.val] : Fin ((m+1) + l + 1) → M) ∈ exSet E ↔
      ∃ c : Fin l → VFType (M := M), (∀ i, rvRaw (c i) = t i) ∧ Fin.snoc (vfValues (cat c a)) d.val ∈ E := by
  constructor
  · rintro ⟨v, ⟨⟨hE, hs⟩, ⟨-, heq⟩⟩, hvz⟩
    have hvz' : ∀ q, v (Fin.castAdd l q) = Fin.append (Fin.append (vfValues a) t) ![d.val] q :=
      fun q => congrFun hvz q
    have hvA : ∀ j, v (kA j) = (a j).val := fun j => by
      have := hvz' (Fin.castAdd 1 (Fin.castAdd l j)); simp only [Fin.append_left] at this; exact this
    have hvT : ∀ i, v (kT i) = t i := fun i => by
      have := hvz' (Fin.castAdd 1 (Fin.natAdd (m+1) i))
      simp only [Fin.append_left, Fin.append_right] at this; exact this
    have hvD : v kD = d.val := by
      have := hvz' (Fin.natAdd ((m+1) + l) (0 : Fin 1)); simp only [Fin.append_right] at this; exact this
    have hvC : ∀ i, iVF (v (kC i)) := fun i => by
      have := hs (kC i); simp only [sortATC, kC, Fin.append_right] at this; exact this
    let c : Fin l → VFType (M := M) := fun i => ⟨v (kC i), hvC i⟩
    refine ⟨c, fun i => ?_, ?_⟩
    · have := (heq i (Finset.mem_univ _)).1.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [← hvT i, this, rvCode_eq _ (hvC i)]
      rfl
    · rw [comp_idxE] at hE
      have he : Fin.snoc (Fin.append (m := l) (n := m+1) (fun i => v (kC i)) (fun j => v (kA j))) (v kD) =
          (Fin.snoc (vfValues (cat c a)) d.val : Fin (l + m + 1 + 1) → M) := by
        rw [vfValues_cat, hvD]
        congr 1
        funext p
        refine Fin.addCases (m := l) (n := m+1) (fun i => ?_) (fun j => ?_) p
        · simp only [Fin.append_left, vfValues]; rfl
        · simp only [Fin.append_right, vfValues, hvA]
      rw [he] at hE
      exact hE
  · rintro ⟨c, hct, hE⟩
    let v : Fin (((m+1) + l + 1) + l) → M := Fin.append (Fin.append (Fin.append (vfValues a) t) ![d.val]) (vfValues c)
    have hvA : ∀ j, v (kA j) = (a j).val := fun j => by simp only [v, kA, Fin.append_left]; rfl
    have hvT : ∀ i, v (kT i) = t i := fun i => by simp only [v, kT, Fin.append_left, Fin.append_right]
    have hvD : v kD = d.val := by simp only [v, kD, Fin.append_left, Fin.append_right]; rfl
    have hvC : ∀ i, v (kC i) = (c i).val := fun i => by simp only [v, kC, Fin.append_right]; rfl
    have hs : v ∈ sortedUniverse (sortATC l m) := fun p => by
      refine Fin.addCases (fun p' => ?_) (fun i => ?_) p
      · refine Fin.addCases (fun p'' => ?_) (fun q => ?_) p'
        · refine Fin.addCases (fun j => ?_) (fun i => ?_) p''
          · simp only [sortATC, sortAT, Fin.append_left]
            rw [show v (Fin.castAdd l (Fin.castAdd 1 (Fin.castAdd l j))) = (a j).val from hvA j]
            exact (a j).property
          · simp only [sortATC, sortAT, Fin.append_left, Fin.append_right]
            rw [show v (Fin.castAdd l (Fin.castAdd 1 (Fin.natAdd (m+1) i))) = t i from hvT i, ← hct i]
            exact (CanonicalRV.encodedRv (c i)).property
        · simp only [sortATC, sortAT, Fin.append_left, Fin.append_right]
          have hq : q = 0 := Subsingleton.elim _ _
          subst hq
          rw [show v (Fin.castAdd l (Fin.natAdd ((m+1) + l) (0 : Fin 1))) = d.val from hvD]
          exact d.property
      · simp only [sortATC, Fin.append_right]
        rw [show v (Fin.natAdd ((m+1) + l + 1) i) = (c i).val from hvC i]
        exact (c i).property
    refine ⟨v, ⟨⟨?_, hs⟩, ⟨hs, fun i _ => ⟨⟨?_, fun j => ?_⟩, hs⟩⟩⟩, ?_⟩
    · rw [comp_idxE]
      have he : Fin.snoc (Fin.append (m := l) (n := m+1) (fun i => v (kC i)) (fun j => v (kA j))) (v kD) =
          (Fin.snoc (vfValues (cat c a)) d.val : Fin (l + m + 1 + 1) → M) := by
        rw [vfValues_cat, hvD]
        congr 1
        funext p
        refine Fin.addCases (m := l) (n := m+1) (fun i => ?_) (fun j => ?_) p
        · simp only [Fin.append_left, vfValues, hvC]
        · simp only [Fin.append_right, vfValues, hvA]
      rw [he]
      exact hE
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hvT, hvC, rvCode_eq _ (c i).property, ← hct i]
      rfl
    · fin_cases j
      · show iRV (v (kT i))
        rw [hvT, ← hct i]; exact (CanonicalRV.encodedRv (c i)).property
      · show iRV (rvCode (v (kC i)))
        rw [hvC, rvCode_eq _ (c i).property]; exact (CanonicalRV.encodedRv (c i)).property
    · funext q; simp only [Function.comp_apply, v, Fin.append_left]

/-! ### The theorem -/

variable (S)

/-- **One finite family of cosets of `𝒪` for all `c`.** -/
theorem cosets_uniform_in_c (E : Set (Fin (l + m + 1 + 1) → M)) (hE : DefinableOverBase S.base (fun _ => .vf) E)
    (hO : ∀ (x : Fin (l + m + 1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ OOset →
      (Fin.snoc (vfValues x) d.val ∈ E ↔ Fin.snoc (vfValues x) d'.val ∈ E))
    (hfin : ∀ x : Fin (l + m + 1) → VFType (M := M), ∃ Fs : Finset (VFType (M := M)), ∀ d : VFType (M := M),
      Fin.snoc (vfValues x) d.val ∈ E → ∃ c ∈ Fs, d - c ∈ OOset)
    (hrv : ∀ (c c' : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)),
      (∀ i, rvRaw (c i) = rvRaw (c' i)) →
      (Fin.snoc (vfValues (cat c a)) d.val ∈ E ↔ Fin.snoc (vfValues (cat c' a)) d.val ∈ E)) :
    ∀ a : Fin (m+1) → VFType (M := M), ∃ Fs : Finset (VFType (M := M)),
      ∀ (c : Fin l → VFType (M := M)) (d : VFType (M := M)),
        Fin.snoc (vfValues (cat c a)) d.val ∈ E → ∃ x ∈ Fs, d - x ∈ OOset := by
  have key := finite_cosets_over_rv S (p := m+1) (l := l) (exSet E) (exSet_definable hE)
    (fun a t _ d d' hdd' => by
      rw [mem_exSet, mem_exSet]
      constructor
      · rintro ⟨c, hct, hc⟩; exact ⟨c, hct, (hO (cat c a) d d' hdd').mp hc⟩
      · rintro ⟨c, hct, hc⟩; exact ⟨c, hct, (hO (cat c a) d d' hdd').mpr hc⟩)
    (fun a t _ => by
      by_cases h : ∃ c₀ : Fin l → VFType (M := M), ∀ i, rvRaw (c₀ i) = t i
      · obtain ⟨c₀, hc₀⟩ := h
        obtain ⟨Fs, hFs⟩ := hfin (cat c₀ a)
        refine ⟨Fs, fun d hd => ?_⟩
        obtain ⟨c, hct, hc⟩ := (mem_exSet E a t d).mp hd
        exact hFs d ((hrv c c₀ a d (fun i => (hct i).trans (hc₀ i).symm)).mp hc)
      · refine ⟨∅, fun d hd => ?_⟩
        obtain ⟨c, hct, -⟩ := (mem_exSet E a t d).mp hd
        exact absurd ⟨c, hct⟩ h)
  intro a
  obtain ⟨Fs, hFs⟩ := key a
  refine ⟨Fs, fun c d hcd => ?_⟩
  exact hFs (fun i => rvRaw (c i)) (fun i => (CanonicalRV.encodedRv (c i)).property) d
    ((mem_exSet E a _ d).mpr ⟨c, fun _ => rfl, hcd⟩)

/-- **The decomposition of Lemma 3.4 with codes, `rv`-invariant, with one finite family of cosets
of `𝒪` at each `a` for all `c`.** The codes vanish at `(c, a, d)` whenever `d ∉ Fs(a) + 𝒪`. -/
theorem exists_ooDecomposition_codes_inv_uniform (F : S.Fn (l + m + 1)) (hF : F ∈ intRepSubmodule S (l + m))
    (Q : S.FRep (l + m + 1)) (hQ : (⟦Q⟧ : S.Fn (l + m + 1)) = F) (hinv : RvInv S Q) :
    ∃ (P : S.FRep (l + m + 1)) (δ : Values.Gamma (M := M)), δ ∈ S.base.gamma ∧
      (⟦P⟧ : S.Fn (l + m + 1)) ∈ intRepSubmodule S (l + m) ∧
      LastInv S OOset ((⟦P⟧ : S.Fn (l + m + 1)) - F) ∧
      LastBound δ (⟦P⟧ : S.Fn (l + m + 1)) ∧
      (∀ (x : Fin (l + m + 1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
        CodesEq S P (Fin.snoc x d) (Fin.snoc x d')) ∧
      RvInv S P ∧
      (∀ a : Fin (m+1) → VFType (M := M), ∃ Fs : Finset (VFType (M := M)),
        ∀ (c : Fin l → VFType (M := M)) (d : VFType (M := M)), (∀ x ∈ Fs, d - x ∉ OOset) →
          ∀ G ∈ P.pos ++ P.neg, code S G.2 (Fin.snoc (cat c a) d) = ∅) := by
  obtain ⟨P, E, δ, hE, hδ, h1, h2, h3, h4, hO, hfin, hcodes, hinvP, hrv⟩ :=
    exists_ooDecomposition_codes_inv S F hF Q hQ hinv
  refine ⟨P, δ, hδ, h1, h2, h3, h4, hinvP, fun a => ?_⟩
  obtain ⟨Fs, hFs⟩ := cosets_uniform_in_c S E hE hO hfin hrv a
  refine ⟨Fs, fun c d hd G hG => hcodes _ ?_ G hG⟩
  rw [vfValues_snoc]
  intro hmem
  obtain ⟨x, hx, hdx⟩ := hFs c d hmem
  exact hd x hx hdx

end FourierSection3
