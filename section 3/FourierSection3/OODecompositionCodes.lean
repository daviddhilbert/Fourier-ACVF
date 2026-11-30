import FourierSection3.Restriction

/-!
# The decomposition of Lemma 3.4 with codes

**Theorem** (`exists_ooDecomposition_codes`; the normalization in the proof of Lemma B, at the level
of codes). Every integrable representative `F` on `VF^{m+1} × VF` has, in its class in `ifn`, a
representative `P` such that

* `⟦P⟧` is integrable and `⟦P⟧ - F` is `𝒪`-invariant in the last coordinate (same class in `ifn`);
* `⟦P⟧` vanishes at the points whose last coordinate has value `≤ δ`, with `δ ∈ Γ(S)`;
* the codes of `P` at `(a, d)` and `(a, d')` coincide whenever `d - d' ∈ 𝔐`;
* the codes of `P` are **empty** off a set `E` definable over `S`, invariant under translation of the
  last coordinate by `𝒪`, which at every `a` is a finite union of cosets of `𝒪`.

`P` is the restriction (`resFRep`) to the `𝒪`-exceptional set of a representative with codes constant
on the cosets of `𝔐` (`exists_mm_codes`, `ooDecomposition_of_rep`). The parameter `a` is any tuple of
`VF` coordinates, so `Γ`-parameters represented by `VF` coordinates (for instance `γ = v(c)`) are
covered.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues)
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {m : ℕ}

/-- **The decomposition with codes, for a given representative** with codes constant on the cosets of
`𝔐`: its restriction to its `𝒪`-exceptional set. -/
theorem ooDecomposition_codes_of_rep (F : S.Fn (m+1)) (hF : F ∈ intRepSubmodule S m) (Q : S.FRep (m+1))
    (hQ : (⟦Q⟧ : S.Fn (m+1)) = F)
    (hcodes : ∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
      CodesEq S Q (Fin.snoc a d) (Fin.snoc a d')) :
    ∃ δ : Values.Gamma (M := M), δ ∈ S.base.gamma ∧
      (⟦resFRep S (rawVFSet S (ooBadSet S (Q.pos ++ Q.neg)) (ooBadSet_definable S _)) Q⟧ : S.Fn (m+1)) ∈
        intRepSubmodule S m ∧
      LastInv S OOset ((⟦resFRep S (rawVFSet S (ooBadSet S (Q.pos ++ Q.neg)) (ooBadSet_definable S _)) Q⟧ :
        S.Fn (m+1)) - F) ∧
      LastBound δ (⟦resFRep S (rawVFSet S (ooBadSet S (Q.pos ++ Q.neg)) (ooBadSet_definable S _)) Q⟧ : S.Fn (m+1)) ∧
      (∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
        CodesEq S (resFRep S (rawVFSet S (ooBadSet S (Q.pos ++ Q.neg)) (ooBadSet_definable S _)) Q)
          (Fin.snoc a d) (Fin.snoc a d')) ∧
      (∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ OOset →
        (Fin.snoc (vfValues a) d.val ∈ ooBadSet S (Q.pos ++ Q.neg) ↔
          Fin.snoc (vfValues a) d'.val ∈ ooBadSet S (Q.pos ++ Q.neg))) ∧
      (∀ a : Fin (m+1) → VFType (M := M), ∃ Fs : Finset (VFType (M := M)), ∀ d : VFType (M := M),
        Fin.snoc (vfValues a) d.val ∈ ooBadSet S (Q.pos ++ Q.neg) → ∃ c ∈ Fs, d - c ∈ OOset) ∧
      (∀ x : Fin (m+1+1) → VFType (M := M), vfValues x ∉ ooBadSet S (Q.pos ++ Q.neg) →
        ∀ G ∈ (resFRep S (rawVFSet S (ooBadSet S (Q.pos ++ Q.neg)) (ooBadSet_definable S _)) Q).pos ++
          (resFRep S (rawVFSet S (ooBadSet S (Q.pos ++ Q.neg)) (ooBadSet_definable S _)) Q).neg,
          code S G.2 x = ∅) := by
  let E := ooBadSet S (Q.pos ++ Q.neg)
  let hE := ooBadSet_definable S (Q.pos ++ Q.neg)
  let D := rawVFSet S E hE
  obtain ⟨hinv, hfin, hmem, hinvar⟩ := ooDecomposition_of_rep S F hF Q hQ hcodes
  have hmk : (⟦resFRep S D Q⟧ : S.Fn (m+1)) = restrictFn S D F := by
    rw [mk_resFRep, hQ]
  have hmem' : (⟦resFRep S D Q⟧ : S.Fn (m+1)) ∈ intRepSubmodule S m := hmk ▸ hmem
  obtain ⟨δ, hδ, hb⟩ := exists_lastBound_base_of_mem hmem'
  refine ⟨δ, hδ, hmem', hmk ▸ hinvar, hb, fun a d d' hdd' => ?_, hinv, hfin, ?_⟩
  · apply codesEq_resFRep Q
    · show vfValues (Fin.snoc a d) ∈ E ↔ vfValues (Fin.snoc a d') ∈ E
      rw [vfValues_snoc, vfValues_snoc]
      exact hinv a d d' (MMset_subset_OOset hdd')
    · intro _
      exact hcodes a d d' hdd'
  · intro x hx
    exact code_resFRep_not_mem Q (show x ∉ D.carrier from hx)

/-- **The decomposition of Lemma 3.4 uniformly in the parameter, with codes.** -/
theorem exists_ooDecomposition_codes (F : S.Fn (m+1)) (hF : F ∈ intRepSubmodule S m) :
    ∃ (P : S.FRep (m+1)) (E : Set (Fin (m+1+1) → M)) (δ : Values.Gamma (M := M)),
      DefinableOverBase S.base (fun _ => .vf) E ∧ δ ∈ S.base.gamma ∧
      (⟦P⟧ : S.Fn (m+1)) ∈ intRepSubmodule S m ∧
      LastInv S OOset ((⟦P⟧ : S.Fn (m+1)) - F) ∧
      LastBound δ (⟦P⟧ : S.Fn (m+1)) ∧
      (∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
        CodesEq S P (Fin.snoc a d) (Fin.snoc a d')) ∧
      (∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ OOset →
        (Fin.snoc (vfValues a) d.val ∈ E ↔ Fin.snoc (vfValues a) d'.val ∈ E)) ∧
      (∀ a : Fin (m+1) → VFType (M := M), ∃ Fs : Finset (VFType (M := M)), ∀ d : VFType (M := M),
        Fin.snoc (vfValues a) d.val ∈ E → ∃ c ∈ Fs, d - c ∈ OOset) ∧
      (∀ x : Fin (m+1+1) → VFType (M := M), vfValues x ∉ E →
        ∀ G ∈ P.pos ++ P.neg, code S G.2 x = ∅) := by
  obtain ⟨Q, hQ, hcodes⟩ := exists_mm_codes S F hF.1
  obtain ⟨δ, hδ, h1, h2, h3, h4, h5, h6, h7⟩ := ooDecomposition_codes_of_rep S F hF Q hQ hcodes
  exact ⟨_, _, δ, ooBadSet_definable S _, hδ, h1, h2, h3, h4, h5, h6, h7⟩

end FourierSection3
