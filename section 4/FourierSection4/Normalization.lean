import FourierSection4.LemmaBGammaFn

/-!
# The normalization in the proof of Lemma B, without integrability

A function `f ∈ fn(VF^{m+1} × Γ^l, KCC)` is represented on `VF^l × VF^{m+1} × VF` (points `(c, a, d)`,
`γ = v(c)`) by `F : S.Fn (l+m+1)`, `𝔐`-invariant in `d`, with a representative `Q` whose codes depend on `c`
only through `rv(c)` (`RvInv`). No bound of the supports is assumed: the functions of the paper have
bounded supports at each point, not uniformly, and the normalization does not use them.

**Theorem** (`exists_normalized`). There is a representative `P` such that
* `⟦P⟧ - F` is `𝒪`-invariant in `d` (`P` represents the same `KCC`-valued function);
* (H1) the codes of `P` are constant on the cosets of `𝔐` in `d`;
* (H2) the codes of `P` depend on `c` only through `rv(c)`;
* (H3) at every `a`, the codes of `P` at `(c, a, d)` are empty for `v(d) < β(a)`, for every `c`.

This is the first step of the proof of Lemma B: Lemmas 3.3 and 3.4 uniformly in the parameters (Section 3's
`exists_mm_codes_inv`, the restriction `resFRep` to the `𝒪`-exceptional set, `cosets_uniform_in_c`). Section 3
states the decomposition for integrable representatives (`exists_ooDecomposition_codes_inv_uniform`); the
integrability is used there only for the conclusions on supports, which are not needed here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

/-- **Removing an `𝒪`-invariant part.** The restriction of the function represented by `P` to the
`𝒪`-exceptional set of `P` differs from it by a function that is `𝒪`-invariant in the last coordinate. -/
theorem lastInv_restrict_ooBad {n : ℕ} (P : S.FRep (n+1)) :
    LastInv S OOset (restrictFn S (rawVFSet S (ooBadSet S (P.pos ++ P.neg)) (ooBadSet_definable S _))
      (⟦P⟧ : S.Fn (n+1)) - (⟦P⟧ : S.Fn (n+1))) := by
  let F : S.Fn (n+1) := ⟦P⟧
  let L := P.pos ++ P.neg
  let E := ooBadSet S L
  let hE := ooBadSet_definable S L
  let D := rawVFSet S E hE
  have hinv : ∀ (a : Fin (n+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ OOset →
      (Fin.snoc (vfValues a) d.val ∈ E ↔ Fin.snoc (vfValues a) d'.val ∈ E) := fun a d d' h =>
    ⟨ooBadSet_coset L a d d' h, ooBadSet_coset L a d' d (by have := ooSub.neg_mem h; rwa [neg_sub] at this)⟩
  have hmemD : ∀ x : Fin (n+1+1) → VFType (M := M),
      x ∈ D.carrier ↔ Fin.snoc (vfValues fun i => x i.castSucc) (x (Fin.last _)).val ∈ E := fun x => by
    show vfValues x ∈ E ↔ _
    rw [← vfValues_snoc, snoc_init_last]
  have hDshift : ∀ (x x' : Fin (n+1+1) → VFType (M := M)) (e : VFType (M := M)), e ∈ OOset →
      (∀ i : Fin (n+1), x' i.castSucc = x i.castSucc) → x' (Fin.last _) = x (Fin.last _) - e →
      (x ∈ D.carrier ↔ x' ∈ D.carrier) := by
    intro x x' e he hin hlast
    rw [hmemD, hmemD, hlast,
      show (fun i : Fin (n+1) => x' i.castSucc) = fun i : Fin (n+1) => x i.castSucc from funext hin]
    apply hinv
    rw [sub_sub_cancel]; exact he
  intro x x' e he hin hlast h h'
  have hD := hDshift x x' e he hin hlast
  by_cases hx : x ∈ D.carrier
  · have e1 : (restrictFn S D F - F).value x = 0 :=
      (value_sub' S _ _ x).trans (by rw [value_restrictFn_mem S D x F hx, sub_self])
    have e2 : (restrictFn S D F - F).value x' = 0 :=
      (value_sub' S _ _ x').trans (by rw [value_restrictFn_mem S D x' F (hD.mp hx), sub_self])
    exact (congrArg (krcExt h) e1).trans ((RingHom.map_zero _).trans
      ((RingHom.map_zero _).symm.trans (congrArg (krcExt h') e2.symm)))
  · have hx'D : x' ∉ D.carrier := fun h => hx (hD.mpr h)
    have e1 : (restrictFn S D F - F).value x = -F.value x :=
      (value_sub' S _ _ x).trans (by rw [value_restrictFn_not_mem S D x F hx, zero_sub])
    have e2 : (restrictFn S D F - F).value x' = -F.value x' :=
      (value_sub' S _ _ x').trans (by rw [value_restrictFn_not_mem S D x' F hx'D, zero_sub])
    have hx' : ¬ Fin.snoc (vfValues fun i => x i.castSucc) (x (Fin.last _)).val ∈ E := (hmemD x).not.mp hx
    have hc : CodesEq S P x x' := by
      intro G hG
      by_contra hne
      apply hx'
      apply (mem_ooBadSet L _ _).mpr
      refine ⟨x (Fin.last _) - e, by rw [sub_sub_cancel]; exact he, G, hG, ?_⟩
      rw [snoc_init_last, ← snoc_eq_of_lastInv e hin hlast]
      exact hne
    have key : krcExt h (F.value x) = krcExt h' (F.value x') := krcExt_value_eq_of_codesEq P x x' hc h h'
    exact (congrArg (krcExt h) e1).trans ((map_neg _ _).trans ((congrArg Neg.neg key).trans
      ((map_neg _ _).symm.trans (congrArg (krcExt h') e2.symm))))

variable {l m : ℕ}

/-- **The normalization of the proof of Lemma B**, for a function `𝔐`-invariant in `d` with a
representative whose codes depend on the `Γ`-coordinates only through `rv`. -/
theorem exists_normalized (F : S.Fn (l+m+1)) (hF : LastInv S MMset F) (Q : S.FRep (l+m+1))
    (hQ : (⟦Q⟧ : S.Fn (l+m+1)) = F) (hinv : RvInv S Q) :
    ∃ P : S.FRep (l+m+1), LastInv S OOset ((⟦P⟧ : S.Fn (l+m+1)) - F) ∧
      CodesMM S P ∧ CodesRV S P ∧ CodesSupp S P := by
  obtain ⟨P₀, hP₀, hcodes, hinv₀⟩ := exists_mm_codes_inv S F hF Q hQ hinv
  let E := ooBadSet S (P₀.pos ++ P₀.neg)
  let hE := ooBadSet_definable S (P₀.pos ++ P₀.neg)
  let D := rawVFSet S E hE
  have hO : ∀ (x : Fin (l+m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ OOset →
      (Fin.snoc (vfValues x) d.val ∈ E ↔ Fin.snoc (vfValues x) d'.val ∈ E) := fun a d d' h =>
    ⟨ooBadSet_coset _ a d d' h, ooBadSet_coset _ a d' d (by have := ooSub.neg_mem h; rwa [neg_sub] at this)⟩
  have hEinv : ∀ (c c' : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)),
      (∀ i, rvRaw (c i) = rvRaw (c' i)) →
      (Fin.snoc (vfValues (cat c a)) d.val ∈ E ↔ Fin.snoc (vfValues (cat c' a)) d.val ∈ E) := by
    have one : ∀ (c c' : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)),
        (∀ i, rvRaw (c i) = rvRaw (c' i)) →
        Fin.snoc (vfValues (cat c a)) d.val ∈ E → Fin.snoc (vfValues (cat c' a)) d.val ∈ E := by
      intro c c' a d hcc hE'
      obtain ⟨d', hdd', G, hG, hne⟩ := (mem_ooBadSet _ (cat c a) d).mp hE'
      refine (mem_ooBadSet _ (cat c' a) d).mpr ⟨d', hdd', G, hG, fun he => hne ?_⟩
      rw [hinv₀ c c' a d hcc G hG, hinv₀ c c' a d' hcc G hG]
      exact he
    intro c c' a d hcc
    exact ⟨one c c' a d hcc, one c' c a d (fun i => (hcc i).symm)⟩
  refine ⟨resFRep S D P₀, ?_, codesMM_of ?_, codesRV_of_rvInv ?_, codesSupp_of_finset ?_⟩
  · have h := lastInv_restrict_ooBad P₀
    rw [hP₀] at h
    rw [mk_resFRep, hP₀]
    exact h
  · intro x d d' hdd'
    apply codesEq_resFRep P₀
    · show vfValues (Fin.snoc x d) ∈ E ↔ vfValues (Fin.snoc x d') ∈ E
      rw [vfValues_snoc, vfValues_snoc]
      exact hO x d d' (MMset_subset_OOset hdd')
    · intro _
      exact hcodes x d d' hdd'
  · intro c c' a d hcc
    apply codesEq_resFRep P₀
    · show vfValues (Fin.snoc (cat c a) d) ∈ E ↔ vfValues (Fin.snoc (cat c' a) d) ∈ E
      rw [vfValues_snoc, vfValues_snoc]
      exact hEinv c c' a d hcc
    · intro _
      exact hinv₀ c c' a d hcc
  · intro a
    obtain ⟨Fs, hFs⟩ := cosets_uniform_in_c S E hE hO (fun x => ooBadSet_finite _ x) hEinv a
    refine ⟨Fs, fun c d hd G hG => code_resFRep_not_mem P₀ (D := D) ?_ G hG⟩
    show vfValues (Fin.snoc (cat c a) d) ∉ E
    rw [vfValues_snoc]
    intro hmem
    obtain ⟨x, hx, hdx⟩ := hFs c d hmem
    exact hd x hx hdx

end FourierSection4
