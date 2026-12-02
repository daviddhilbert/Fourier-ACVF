import FourierSection5.BoundedEscape

/-!
# Section 5 over `KRC^⋄`: Lemmas 5.2 and 5.13 in the paper's wording (draft for `BoundedPaper`)

Statements in the wording of the paper, with the encodings inside two definitions:

* `Dist.AgreeNear 𝔡₁ 𝔡₂ a γ`: `𝔡₁(b, δ) = 𝔡₂(b, δ)` for every `b ∈ 𝔬(a, γ)` and every `δ ≥ γ`;
* `Dist.VanishesNear 𝔡 a γ`: `𝔡(b, δ) = 0` for every `b ∈ 𝔬(a, γ)` and every `δ ≥ γ` (Definition 5.11: `𝔡` vanishes at
  `a` with the radius `γ`).

Equalities of values are meant, as in the paper's convention, over every setting containing `S` and the points that
occur (`b` and a name of `δ`). The radius `γ_a` attached to a point `a` lies in `Γ(S⟨a⟩)` (`(ext0 S a).Gam`, the radii
definable over the field part of `S⟨a⟩`).

* **`Dist.lemma_5_2'`** (Lemma 5.2): if for every `a ∈ VFⁿ` there is `γ_a ∈ Γ(S⟨a⟩)` with `𝔡₁` and `𝔡₂` agreeing near
  `a` with the radius `γ_a`, then `𝔡₁ = 𝔡₂`.
* **`Dist.lemma_5_2_ball'`** (Lemma 5.2 on a polydisc).
* **`Dist.lemma_5_13_ii`** (Lemma 5.13, second assertion): `𝔡` has no essential point if and only if `𝔡 = 0`.
* **`Dist.supportIn_of_not_essential`**: if no point outside `𝔠(0, γ)`, `γ ∈ Γ(S)`, is an essential point, then
  `𝔠(0, γ)` contains the support of `𝔡` (Definition 5.11).
* `Dist.lemma_5_2_countable'`: the countable-cofinality case, by the nested sequence alone.

No hypothesis on the base is needed for Lemmas 5.2 and 5.13; the support statement uses the standing hypothesis
`[S.FieldGenerated]` of `BoundedPaper`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {n : ℕ}

/-- **`𝔡₁` and `𝔡₂` agree near `a` with the radius `γ`**: `𝔡₁(b, δ) = 𝔡₂(b, δ)` for every `b ∈ 𝔬(a, γ)` and every
`δ ≥ γ`, over every setting `T ⊇ S` containing `b` over which `δ` is definable. -/
def Dist.AgreeNear (D₁ D₂ : Dist S n) (a : Fin n → VF M) (γ : Gamma M) : Prop :=
  ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)), b ∈ vfBall a γ →
    ∀ (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ), γ ≤ δ →
      D₁.ball T hST b hb δ hδ = D₂.ball T hST b hb δ hδ

/-- **`𝔡` vanishes near `a` with the radius `γ`** (Definition 5.11): `𝔡(b, δ) = 0` for every `b ∈ 𝔬(a, γ)` and every
`δ ≥ γ`, over every setting `T ⊇ S` containing `b` over which `δ` is definable. -/
def Dist.VanishesNear (D : Dist S n) (a : Fin n → VF M) (γ : Gamma M) : Prop :=
  ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)), b ∈ vfBall a γ →
    ∀ (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ), γ ≤ δ → D.ball T hST b hb δ hδ = 0

theorem Dist.agreeNear_zero_iff (D : Dist S n) (a : Fin n → VF M) (γ : Gamma M) :
    D.AgreeNear (regDist 0) a γ ↔ D.VanishesNear a γ := by
  unfold Dist.AgreeNear Dist.VanishesNear
  refine forall_congr' fun T => forall_congr' fun hST => forall_congr' fun b => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun δ => forall_congr' fun hδ => forall_congr' fun _ => ?_
  rw [Dist.ball_regDist_zero]

/-- A box `|·| ≤ |e|`, `e` a point of `T`, containing `x` and at least as large as `|c|`. -/
theorem exists_box_pt (T : Setting M) : ∀ {n : ℕ} (x : Fin n → VF M), (∀ i, (x i).val ∈ (T.C.base : Set M)) →
    ∀ (c : VF M), c ≠ 0 → c.val ∈ (T.C.base : Set M) →
    ∃ e : VF M, e ≠ 0 ∧ e.val ∈ (T.C.base : Set M) ∧ InBox e x ∧ Valued.v c ≤ Valued.v e := by
  intro n
  induction n with
  | zero => exact fun x _ c hc hcT => ⟨c, hc, hcT, fun i => i.elim0, le_rfl⟩
  | succ n ih =>
    intro x hx c hc hcT
    obtain ⟨e, he, heT, hxe, hce⟩ := ih (Fin.tail x) (fun i => hx i.succ) c hc hcT
    by_cases h0 : x 0 = 0
    · refine ⟨e, he, heT, fun i => Fin.cases ?_ (fun j => hxe j) i, hce⟩
      show Valued.v (x 0) ≤ Valued.v e
      rw [h0, map_zero]
      exact zero_le
    · refine ⟨maxPt e (x 0), maxPt_ne_zero he h0, maxPt_mem heT (hx 0), fun i => Fin.cases ?_ (fun j => ?_) i,
        hce.trans (le_maxPt_left _ _)⟩
      · exact le_maxPt_right _ _
      · exact (hxe j).trans (le_maxPt_left _ _)

namespace Dist

/-- **Lemma 5.2.** Let `𝔡₁`, `𝔡₂` be two distributions. Suppose that for every `a ∈ VFⁿ` there is a `γ_a ∈ Γ(S⟨a⟩)`
such that `𝔡₁(b, γ) = 𝔡₂(b, γ)` for every `γ ≥ γ_a` and every `b ∈ 𝔬(a, γ_a)`. Then `𝔡₁ = 𝔡₂`. -/
theorem lemma_5_2' {D₁ D₂ : Dist S n} (h : ∀ a : Fin n → VF M, ∃ γ : (ext0 S a).Gam, D₁.AgreeNear D₂ a γ) :
    D₁ = D₂ :=
  lemma_5_2_paper fun a => by
    obtain ⟨γ, hγ⟩ := h a
    exact ⟨γ, (ext0 S a).named γ, hγ⟩

/-- **Lemma 5.2 on a polydisc.** If for every `a ∈ 𝔬(x, v(c))` there is a `γ_a ∈ Γ(S⟨a⟩)` such that `𝔡₁` and `𝔡₂`
agree near `a` with the radius `γ_a`, then `𝔡₁(x, v(c)) = 𝔡₂(x, v(c))`. -/
theorem lemma_5_2_ball' {D₁ D₂ : Dist S n} (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M))
    (h : ∀ a ∈ vfBall x (finiteValue c hc), ∃ γ : (ext0 S a).Gam, D₁.AgreeNear D₂ a γ) :
    D₁.ball T hST x hx (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT) =
      D₂.ball T hST x hx (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT) := by
  obtain ⟨e, he, heT, hxe, hce⟩ := exists_box_pt T x hx c hc hcT
  rw [D₁.ball_eq_val T hST x hx c hc hcT e he heT hxe hce, D₂.ball_eq_val T hST x hx c hc hcT e he heT hxe hce]
  refine val_eq_of_ball_paper T hST x hx c hc hcT e he heT hxe hce fun a ha => ?_
  obtain ⟨γ, hγ⟩ := h a ((mem_vfBall_iff hc x a).mpr ha)
  exact ⟨γ, (ext0 S a).named γ, hγ⟩

/-- **Lemma 5.13, second assertion.** A distribution `𝔡` has no essential point, that is, for every `a ∈ VFⁿ` there is
a `γ_a ∈ Γ(S⟨a⟩)` such that `𝔡` vanishes near `a` with the radius `γ_a`, if and only if `𝔡 = 0`. -/
theorem lemma_5_13_ii (D : Dist S n) :
    (∀ a : Fin n → VF M, ∃ γ : (ext0 S a).Gam, D.VanishesNear a γ) ↔ D = regDist 0 := by
  constructor
  · intro h
    exact lemma_5_2' fun a => by
      obtain ⟨γ, hγ⟩ := h a
      exact ⟨γ, (D.agreeNear_zero_iff a γ).mpr hγ⟩
  · rintro rfl a
    exact ⟨1, fun T hST b hb _ δ hδ _ => Dist.ball_regDist_zero T hST b hb δ hδ⟩

/-- **The essential points bound the support** (Definition 5.11, Lemma 5.13): if no point outside `𝔠(0, γ)`,
`γ ∈ Γ(S)`, is an essential point of `𝔡` (each has a vanishing radius in `Γ(S⟨a⟩)`), then `𝔠(0, γ)` contains the support
of `𝔡`, that is, `𝔡(f) = 0` for every `f ∈ 𝒮_n` vanishing on `𝔠(0, γ)`. -/
theorem supportIn_of_not_essential [S.FieldGenerated] {D : Dist S n} (γ : S.Gam)
    (h : ∀ a : Fin n → VF M, a ∉ cBall0 (γ : Gamma M) → ∃ γa : (ext0 S a).Gam, D.VanishesNear a γa) :
    D.SupportIn γ :=
  supportIn_of_vanish_paper γ fun a ha => by
    obtain ⟨γa, hγa⟩ := h a ha
    exact ⟨γa, (ext0 S a).named γa, hγa⟩

/-- **Lemma 5.2 when `Γ(S)` has a countable cofinal sequence**, by the nested sequence of balls alone (without the
escape property of `KCC^⋄`). -/
theorem lemma_5_2_countable' [S.FieldGenerated] {D₁ D₂ : Dist S n}
    (hcof : ∃ β : ℕ → S.Gam, ∀ γ : S.Gam, ∃ k, γ ≤ β k)
    (h : ∀ a : Fin n → VF M, ∃ γ : (ext0 S a).Gam, D₁.AgreeNear D₂ a γ) : D₁ = D₂ :=
  lemma_5_2_countable hcof fun a => by
    obtain ⟨γ, hγ⟩ := h a
    exact ⟨γ, (ext0 S a).named γ, hγ⟩

end Dist

end FourierSection5.Bdd
