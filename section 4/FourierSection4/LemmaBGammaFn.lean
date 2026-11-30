import FourierSection4.LemmaBGamma
import FourierSection3.UniformCosetBound

/-!
# Lemma B with `Γ`-parameters for integrable functions

`lemmaB_gamma_fn`: let `F : S.Fn (l+m+1)` be an integrable representative on `VF^l × VF^{m+1} × VF`
(points `(c, a, d)`, `γ = v(c)`), with a representative `Q` whose codes depend on `c` only through `rv(c)`
(Section 3's `RvInv`, e.g. the pull-back along `v` of a representative with genuine `Γ`-coordinates). At every
`a` generic over `S` there is `ρ` such that `f(a', c) = f(a'', c)` in `KCC_{a', a'', c}` for all
`a', a'' ∈ 𝔬(a, ρ)` and all `c`.

Proof: Section 3's `exists_ooDecomposition_codes_inv_uniform` gives a representative `P` of `f` (up to an
`𝒪`-invariant function) with (H1), (H2) and a finite set of `𝒪`-cosets, uniform in `c`, outside which its codes
vanish, hence (H3) (`codesSupp_of_finset`); then `lemmaB_gamma`, and constancy passes from `P` to `F`
(`pairConst_of_lastInv_sub`).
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

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {l m : ℕ}

theorem codesRV_of_rvInv {P : S.FRep (l+m+1)} (h : RvInv S P) : CodesRV S P := by
  intro c c' z hcc
  have e : ∀ c₀ : Fin l → VFType (M := M),
      (Fin.snoc (cat c₀ (Fin.init z)) (z (Fin.last _)) : Fin (l+m+1+1) → VFType (M := M)) = gpt c₀ z := fun c₀ => by
    have := snoc_append_eq c₀ (Fin.init z) (z (Fin.last _))
    rw [Fin.snoc_init_self] at this
    exact this
  have := h c c' (Fin.init z) (z (Fin.last _)) (fun i => congrArg Subtype.val (hcc i))
  rwa [e, e] at this

theorem codesMM_of {P : S.FRep (l+m+1)}
    (h : ∀ (x : Fin (l+m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
      CodesEq S P (Fin.snoc x d) (Fin.snoc x d')) : CodesMM S P := by
  intro c a d d' hd
  have := h (gx c a) d d' hd
  rwa [snoc_append_eq, snoc_append_eq] at this

/-- A value below `0` and below the values of finitely many points. -/
theorem exists_gamma_below (Fs : Finset (VFType (M := M))) :
    ∃ β : Values.Gamma (M := M), β ≤ 1 ∧ ∀ x ∈ Fs, β.val ≤ vval x := by
  induction Fs using Finset.induction_on with
  | empty => exact ⟨1, le_refl _, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x s _ ih =>
    obtain ⟨β, hβ1, hβ⟩ := ih
    by_cases hx : vval x = Values.infinity
    · refine ⟨β, hβ1, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [hx]; exact Values.le_infinity _
      · exact hβ y hy
    · let g : Values.Gamma (M := M) := ⟨vval x, hx⟩
      refine ⟨min β g, (min_le_left _ _).trans hβ1, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (show (min β g).val ≤ g.val from min_le_right β g)
      · exact (show (min β g).val ≤ β.val from min_le_left β g).trans (hβ y hy)

theorem codesSupp_of_finset {P : S.FRep (l+m+1)}
    (h : ∀ a : Fin (m+1) → VFType (M := M), ∃ Fs : Finset (VFType (M := M)),
      ∀ (c : Fin l → VFType (M := M)) (d : VFType (M := M)), (∀ x ∈ Fs, d - x ∉ OOset) →
        ∀ G ∈ P.pos ++ P.neg, code S G.2 (Fin.snoc (cat c a) d) = ∅) : CodesSupp S P := by
  intro a
  obtain ⟨Fs, hFs⟩ := h a
  obtain ⟨β, hβ1, hβ⟩ := exists_gamma_below Fs
  refine ⟨β, fun c d hd G hG => ?_⟩
  rw [← snoc_append_eq]
  refine hFs c d (fun x hx hdx => ?_) G hG
  have h1 : β.val ≤ vval (d - x) := (show β.val ≤ (1 : Values.Gamma (M := M)).val from hβ1).trans
    ((mem_OOset_iff _).mp hdx)
  have he : d = (d - x) + x := by ring
  have : β.val ≤ vval d := by rw [he]; exact le_vval_add h1 (hβ x hx)
  exact absurd hd (not_lt.mpr this)

/-- `𝒪`-invariance in the last coordinate, read in any base containing both points. -/
theorem lastInv_transfer {n : ℕ} {O : S.Fn n} (h : LastInv S OOset O) (p p' : Fin (n+1) → VFType (M := M))
    (e : VFType (M := M)) (he : e ∈ OOset) (hin : ∀ j : Fin n, p' j.castSucc = p j.castSucc)
    (hl : p' (Fin.last n) = p (Fin.last n) - e) {T : Setting M} (g : (S.extendVF p).Le T)
    (g' : (S.extendVF p').Le T) : krcExt g (O.value p) = krcExt g' (O.value p') := by
  have hS : (S.extendVF p).Le (S.extendVF (Fin.snoc p e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem' (S := S) p e)
  have hS' : (S.extendVF p').Le (S.extendVF (Fin.snoc p e)) := S.le_extendVF_of_mem _ _ (fun j => by
    cases j using Fin.lastCases with
    | last => rw [hl]; exact sub_mem_base _ (snoc_left_mem' (S := S) p e _) (snoc_right_mem' (S := S) p e)
    | cast j => rw [hin j]; exact snoc_left_mem' (S := S) p e _)
  have hpT : ∀ j, (p j).val ∈ T.base.real := fun j => g.real (S.extendVF_contains p j)
  have heT : e.val ∈ T.base.real := by
    have h1 := hpT (Fin.last n)
    have h2 : (p' (Fin.last n)).val ∈ T.base.real := g'.real (S.extendVF_contains p' _)
    have := sub_mem_base T h1 h2
    rwa [hl, sub_sub_cancel] at this
  have U : (S.extendVF (Fin.snoc p e)).Le T :=
    le_extendVF_of_le (FourierSection3.Le.trans' (S.le_extendVF p) g) _ (fun j => by
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact heT
      | cast j => rw [Fin.snoc_castSucc]; exact hpT j)
  have := congrArg (krcExt U) (h p p' e he hin hl hS hS')
  rwa [krcExt_comp, krcExt_comp] at this

set_option maxHeartbeats 800000 in
/-- **Constancy passes to a function differing by an `𝒪`-invariant one.** -/
theorem pairConst_of_lastInv_sub {n : ℕ} {F G : S.Fn (n+1)} {X : Set (Fin (n+1) → VFType (M := M))}
    (hG : PairConst S G X) (h : LastInv S OOset (G - F)) : PairConst S F X := by
  intro x hx x' hx' d e he T h₁ h₂ h₃ h₄
  have key := hG x hx x' hx' d e he T h₁ h₂ h₃ h₄
  have hO : ∀ (y : Fin (n+1) → VFType (M := M)) (g₁ : (S.extendVF (Fin.snoc y d)).Le T)
      (g₃ : (S.extendVF (Fin.snoc y (d - e))).Le T),
      krcExt g₁ ((G - F).value (Fin.snoc y d)) = krcExt g₃ ((G - F).value (Fin.snoc y (d - e))) :=
    fun y g₁ g₃ => lastInv_transfer h _ _ e he (fun j => by simp) (by simp) g₁ g₃
  have eF : ∀ (q : Fin (n+1+1) → VFType (M := M)) (g : (S.extendVF q).Le T),
      krcExt g (F.value q) = krcExt g (G.value q) - krcExt g ((G - F).value q) := fun q g => by
    rw [value_sub', map_sub]; ring
  linear_combination eF _ h₁ - eF _ h₂ - eF _ h₃ + eF _ h₄ + key - hO x h₁ h₃ + hO x' h₂ h₄

/-- **Lemma B with `Γ`-parameters** for an integrable function with a representative whose codes depend on the
`Γ`-coordinates only through `rv`: at every `a` generic over `S` there is `ρ` such that `f(-, c)` is constant
on `𝔬(a, ρ)` for every `c` (every `γ = v(c) ∈ Γ^l`). -/
theorem lemmaB_gamma_fn (F : S.Fn (l+m+1)) (hF : F ∈ intRepSubmodule S (l+m)) (Q : S.FRep (l+m+1))
    (hQ : (⟦Q⟧ : S.Fn (l+m+1)) = F) (hinv : RvInv S Q)
    (a : Fin (m+1) → VFType (M := M)) (ha : AlgebraicIndependent (vfParameterField S.base.real) a) :
    ∃ ρ : Values.Gamma (M := M), ∀ c : Fin l → VFType (M := M),
      PairConst S F {x | ∃ a' ∈ Disc a ρ (vfUniv m), x = gx c a'} := by
  obtain ⟨P, -, -, -, hO, -, hmm, hrv, hfs⟩ := exists_ooDecomposition_codes_inv_uniform S F hF Q hQ hinv
  obtain ⟨ρ, hρ⟩ := lemmaB_gamma P (codesMM_of hmm) (codesRV_of_rvInv hrv) (codesSupp_of_finset hfs) a ha
  exact ⟨ρ, fun c => pairConst_of_lastInv_sub (hρ c) hO⟩

/-- **Lemma B with `Γ`-parameters on an open set** (`A ⊆ VF^{m+1}` open): at every generic `a ∈ A` there is a
polydisc `𝔬(a, ρ) ⊆ A` on which `f(-, c)` is constant for every `c`. -/
theorem lemmaB_gamma_fn_open (F : S.Fn (l+m+1)) (hF : F ∈ intRepSubmodule S (l+m)) (Q : S.FRep (l+m+1))
    (hQ : (⟦Q⟧ : S.Fn (l+m+1)) = F) (hinv : RvInv S Q)
    (A : Set (Fin (m+1) → VFType (M := M))) (hA : ∀ a ∈ A, ∃ ρ : Values.Gamma (M := M), Disc a ρ (vfUniv m) ⊆ A)
    (a : Fin (m+1) → VFType (M := M)) (haA : a ∈ A) (ha : AlgebraicIndependent (vfParameterField S.base.real) a) :
    ∃ ρ : Values.Gamma (M := M), Disc a ρ (vfUniv m) ⊆ A ∧ ∀ c : Fin l → VFType (M := M),
      PairConst S F {x | ∃ a' ∈ Disc a ρ (vfUniv m), x = gx c a'} := by
  obtain ⟨ρ₀, hρ₀⟩ := hA a haA
  obtain ⟨ρ₁, h⟩ := lemmaB_gamma_fn F hF Q hQ hinv a ha
  refine ⟨max ρ₀ ρ₁, (Disc.anti (le_max_left _ _)).trans hρ₀, fun c => (h c).mono ?_⟩
  rintro x ⟨a', ha', rfl⟩
  exact ⟨a', Disc.anti (le_max_right _ _) ha', rfl⟩

end FourierSection4
