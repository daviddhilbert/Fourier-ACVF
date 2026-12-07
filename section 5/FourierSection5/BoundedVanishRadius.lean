import FourierSection5.BoundedPaperUniq
import FourierSection4.BoundedLemmaB

/-!
# Section 5 over `KRC^⋄`: the vanishing radius `ι_𝔡` on an open definable set; support and essential points

A point `a` is not an essential point of `𝔡` if `𝔡` vanishes near `a` with a radius `γ_a ∈ Γ(S⟨a⟩)`
(Definition 5.11, `Dist.VanishesNear`).

* **`Dist.vanishesNear_of_ball`**: if no point of `𝔬(a, γ)` is an essential point, then `𝔡` vanishes near `a` with
  the radius `γ`, for every `γ ∈ Γ`. This is Lemma 5.2 on the polydiscs inside `𝔬(a, γ)`; no definability of the set
  of the radii at which `𝔡` vanishes is used.
* **`Dist.exists_iota`** (the function `ι_𝔡` of Remark 5.12 on an open set): let `A'` be open and definable over a
  setting `T` (any parameters), with no essential point of `𝔡` in `A'`. Then there is an `𝔬`-partition `p` of `A'`,
  with a graph definable over `T`, such that `𝔬(a, p(a)) ⊆ A'` and `𝔡` vanishes near `a` with the radius `p(a)`,
  for every `a ∈ A'`. `p(a)` is the least radius `γ`, above a fixed radius definable over `T`, with `𝔬(a, γ) ⊆ A'`
  (Lemma B on an open set).
* **`Dist.exists_iota_bounded`**: if moreover `A ⊆ A'` is definable over `T`, closed and bounded, then `p` is
  bounded above on `A` by a radius definable over `T` (Lemma 6.5).
* **`Dist.exists_uniform_radius`**: so `𝔡` vanishes near every point of `A` with one radius definable over `T`.
* **`Dist.exists_vanishesNear_of_supportIn`**, **`Dist.supportIn_iff_not_essential`**: for `γ ∈ Γ(S)`,
  `supp 𝔡 ⊆ 𝔠(0, γ)` (as a statement on the functional) if and only if no point outside `𝔠(0, γ)` is an essential
  point. The implication from left to right holds for every `γ ∈ Γ`.
* `Dist.exists_iota'`, `Dist.exists_iota_bounded'`, `Dist.exists_uniform_radius'`: the same statements with
  `γ_a ∈ Γ(S⟨a⟩)` as an element of `(ext0 S a).Gam`.
* `Dist.hasBoundedSupport_of_supportIn`: `supp 𝔡 ⊆ 𝔠(0, γ₀)` gives bounded support if some `γ ∈ Γ(S)` is `≤ γ₀`.

The two remaining cases are proved in `BoundedRemark512`, from property (F): every definable set of inessential
points lies in an open definable set of inessential points (`Dist.exists_iota_definable`), and
`supp 𝔡 ⊆ 𝔠(0, γ₀)` gives bounded support for every `γ₀ ∈ Γ`, also below every element of `Γ(S)`
(`Dist.hasBoundedSupport_of_inessential_outside_cBall`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {n : ℕ}

/-- A polydisc of radius `δ ≥ γ` around a point of `𝔬(a, γ)` lies in `𝔬(a, γ)`. -/
theorem vfBall_trans {a b x : Fin n → VF M} {γ δ : Gamma M} (hb : b ∈ vfBall a γ) (hγδ : γ ≤ δ)
    (hx : x ∈ vfBall b δ) : x ∈ vfBall a γ := by
  have hx' : x ∈ vfBall b γ := vfBall_anti hγδ hx
  obtain ⟨g, hg, rfl⟩ := exists_rep γ
  rw [mem_vfBall_iff hg] at hb hx' ⊢
  intro i
  have e1 : x i - a i = (x i - b i) + (b i - a i) := by ring
  rw [e1]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hx' i) (hb i))

/-- The graph of the restriction of `p` from `A'` to a subset `A`. -/
theorem vfGammaGraph_restrict_of_subset {A A' : Set (Fin n → VF M)} (hAA' : A ⊆ A')
    (p : (Fin n → VF M) → Gamma M) :
    vfGammaGraph A p = vfGammaGraph A' p ∩ {z | z ∘ Sum.inl ∈ vfValues '' A} := by
  ext z
  constructor
  · rintro ⟨hnz, x, hx, hxz, hv⟩
    exact ⟨⟨hnz, x, hAA' hx, hxz, hv⟩, x, hx, hxz⟩
  · rintro ⟨⟨hnz, x, -, hxz, hv⟩, x', hx', hx'z⟩
    have hxx : x' = x := vfValues_injective (hx'z.trans hxz.symm)
    exact ⟨hnz, x, hxx ▸ hx', hxz, hv⟩

namespace Dist

/-- **A ball value at a radius in `Γ` vanishes if the values at the finer radii of points vanish on the ball.** -/
theorem ball_eq_zero_of_val (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (δ : Gamma M)
    (hδ : Bounded.GammaNamed (T.C.base : Set M) δ)
    (h : ∀ (T' : Setting M) (hST' : (S.C.base : Set M) ⊆ T'.C.base) (x : Fin n → VF M)
      (hx : ∀ i, (x i).val ∈ (T'.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T'.C.base : Set M))
      (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T'.C.base : Set M)), InBox e x → Valued.v c ≤ Valued.v e →
        x ∈ vfBall b δ → δ.val ≤ vfValue c → D.val T' hST' x hx c hc hcT e he heT = 0) :
    D.ball T hST b hb δ hδ = 0 := by
  obtain ⟨ρ, hρ, hρT, -, hδρ⟩ := T.exists_point_above δ hδ
  unfold Dist.ball
  obtain ⟨sd⟩ := exists_sdata (gball b hb δ hδ)
  set r := minPt sd.r ρ with hr
  have hr0 : r ≠ 0 := minPt_ne_zero sd.hr0 hρ
  have hrT : r.val ∈ (T.C.base : Set M) := minPt_mem sd.hr hρT
  have hδr : δ.val ≤ vfValue r := hδρ.le.trans ((vle_iff ρ r).mpr (minPt_le_right _ _))
  obtain ⟨e, he, heT, h1, h2⟩ := exists_big sd.e₁ r sd.he₁0 hr0 sd.he₁ hrT
  rw [D.funct_eq T hST _ r e hr0 he hrT heT
    (fun x hx => Dist.suppIn_box sd.supp x (fun h' => hx (fun i => (h' i).trans h1)))
    (sd.const.mono (minPt_le_left _ _))]
  unfold Dist.phi
  have hz : mulIFn T n (gball b hb δ hδ) (ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he)) = 0 := by
    refine ifn_ext fun x => ?_
    rw [valueKCC_mulIFn, valueKCC_zero']
    by_cases hxb : x ∈ vfBall b δ
    · by_cases hxe : InBox e x
      · have h₀ := base_subset_ext0 T x
        have hx := coord_mem_ext0 (S := T) x
        have hv := h _ (hST.trans h₀) x hx r hr0 (h₀ hrT) e he (h₀ heT) hxe h2 hxb hδr
        rw [valueKCC_eq_valAt (ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he)) x, ifnBc_ifnBc]
        rw [show valAt (ifnBc ((sce_le hST hrT heT).trans h₀) (D.fam r e hr0 he)) x hx =
          D.val _ (hST.trans h₀) x hx r hr0 (h₀ hrT) e he (h₀ heT) from rfl, hv, mul_zero]
      · rw [valueKCC_ifnBc, D.vanish r e hr0 he x hxe, map_zero, mul_zero]
    · rw [valueKCC_gball_not_mem _ _ _ _ _ hxb, zero_mul]
  rw [hz, map_zero, mul_zero]

/-- A vanishing radius can be replaced by a larger one. -/
theorem VanishesNear.mono {D : Dist S n} {a : Fin n → VF M} {γ γ' : Gamma M} (h : D.VanishesNear a γ)
    (hγ : γ ≤ γ') : D.VanishesNear a γ' :=
  fun T hST b hb hbB δ hδ hδ' => h T hST b hb (vfBall_anti hγ hbB) δ hδ (hγ.trans hδ')

/-- **Vanishing on a polydisc without essential points.** If every point `a'` of `𝔬(a, γ)` has a radius
`γ_{a'} ∈ Γ(S⟨a'⟩)` such that `𝔡` vanishes near `a'` with the radius `γ_{a'}`, then `𝔡` vanishes near `a` with the
radius `γ`: `𝔡(b, δ) = 0` for every `b ∈ 𝔬(a, γ)` and every `δ ≥ γ`. -/
theorem vanishesNear_of_ball {D : Dist S n} (a : Fin n → VF M) (γ : Gamma M)
    (h : ∀ a' ∈ vfBall a γ, ∃ γ' : Gamma M, Bounded.GammaNamed ((ext0 S a').C.base : Set M) γ' ∧
      D.VanishesNear a' γ') : D.VanishesNear a γ := by
  intro T hST b hb hbB δ hδ hγδ
  refine D.ball_eq_zero_of_val T hST b hb δ hδ fun T' hST' x hx c hc hcT e he heT hxe hce hxb hδc => ?_
  refine val_eq_zero_of_ball_paper T' hST' x hx c hc hcT e he heT hxe hce fun a' ha' => ?_
  have h1 : a' ∈ vfBall x (finiteValue c hc) := (mem_vfBall_iff hc x a').mpr ha'
  have h2 : a' ∈ vfBall b δ := vfBall_trans hxb (show δ.val ≤ (finiteValue c hc).val by rwa [finiteValue_val]) h1
  obtain ⟨γ', hγ', hv⟩ := h a' (vfBall_trans hbB hγδ h2)
  exact ⟨γ', hγ', hv⟩

/-- **The function `ι_𝔡` on an open definable set** (Remark 5.12). Let `A'` be open and definable over a setting `T`,
and suppose that no point of `A'` is an essential point of `𝔡`. Then there is an `𝔬`-partition `p` of `A'` whose
graph is definable over `T`, with `𝔬(a, p(a)) ⊆ A'`, such that `𝔡` vanishes near every `a ∈ A'` with the radius
`p(a)`. -/
theorem exists_iota {D : Dist S n} (T : Setting M) (A' : Set (Fin n → VF M))
    (hA' : (T.C.base : Set M).Definable LRV (vfValues '' A')) (hopen : IsOpen A')
    (h : ∀ a ∈ A', ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ p : (Fin n → VF M) → Gamma M,
      (T.C.base : Set M).Definable LRV (vfGammaGraph A' p) ∧ IsOpenDiscPartition A' p ∧
      (∀ a ∈ A', vfBall a (p a) ⊆ A') ∧ ∀ a ∈ A', D.VanishesNear a (p a) := by
  obtain ⟨p, hp1, hp2, hp3, -⟩ := lemmaB_open (S := T) (l := 0) (0 : T.Fun (1 + (0 + n))) A' hA' hopen
  exact ⟨p, hp1, hp2, hp3, fun a ha => vanishesNear_of_ball a (p a) fun a' ha' => h a' (hp3 a ha ha')⟩

/-- **`ι_𝔡` is bounded on a closed and bounded set** (Remark 5.12, by Lemma 6.5). Let `A ⊆ A'` be definable over
`T`, with `A'` open and without essential points of `𝔡`, and `A` closed and bounded. Then the `𝔬`-partition `p` of
`exists_iota` is bounded above on `A` by a radius definable over `T`. -/
theorem exists_iota_bounded {D : Dist S n} (T : Setting M) (A A' : Set (Fin n → VF M)) (hAA' : A ⊆ A')
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A))
    (hA' : (T.C.base : Set M).Definable LRV (vfValues '' A')) (hopen : IsOpen A') (hcl : IsClosed A)
    (hbd : ∃ γ : Gamma M, ∀ x ∈ A, ∀ i, γ.val ≤ vfValue (x i))
    (h : ∀ a ∈ A', ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ p : (Fin n → VF M) → Gamma M,
      (T.C.base : Set M).Definable LRV (vfGammaGraph A' p) ∧ IsOpenDiscPartition A' p ∧
      (∀ a ∈ A', vfBall a (p a) ⊆ A') ∧ (∀ a ∈ A', D.VanishesNear a (p a)) ∧
      ∃ β : Gamma M, Bounded.GammaNamed (T.C.base : Set M) β ∧ ∀ a ∈ A, p a ≤ β := by
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := exists_iota (D := D) T A' hA' hopen h
  refine ⟨p, hp1, hp2, hp3, hp4, ?_⟩
  by_cases hne : A.Nonempty
  · have hdefA : (T.C.base : Set M).Definable LRV (vfGammaGraph A p) := by
      rw [vfGammaGraph_restrict_of_subset hAA']
      exact hp1.inter (hA.preimage_comp Sum.inl)
    have hpartA : IsOpenDiscPartition A p := fun a ha x hx hxa => hp2 a (hAA' ha) x (hAA' hx) hxa
    have hbdd := (lemma_2_53_vf T.C.model00 T.hc T.C.uncountable T.C.saturated modelValued_compatible A hA hcl hbd
      p hpartA hdefA).2
    exact exists_named_bound T.C.model00 T.hc hdefA hne hbdd
  · exact ⟨1, Bounded.gammaNamed_one T.hc _, fun a ha => absurd ⟨a, ha⟩ hne⟩

/-- **A uniform vanishing radius on a closed and bounded set** inside an open definable set without essential points:
`𝔡` vanishes near every point of `A` with one radius `β` definable over `T`. -/
theorem exists_uniform_radius {D : Dist S n} (T : Setting M) (A A' : Set (Fin n → VF M)) (hAA' : A ⊆ A')
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A))
    (hA' : (T.C.base : Set M).Definable LRV (vfValues '' A')) (hopen : IsOpen A') (hcl : IsClosed A)
    (hbd : ∃ γ : Gamma M, ∀ x ∈ A, ∀ i, γ.val ≤ vfValue (x i))
    (h : ∀ a ∈ A', ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ β : Gamma M, Bounded.GammaNamed (T.C.base : Set M) β ∧ ∀ a ∈ A, D.VanishesNear a β := by
  obtain ⟨p, -, -, -, hp4, β, hβ, hpβ⟩ := exists_iota_bounded (D := D) T A A' hAA' hA hA' hopen hcl hbd h
  exact ⟨β, hβ, fun a ha => (hp4 a (hAA' ha)).mono (hpβ a ha)⟩

/-- **Points outside the support are not essential**: if `supp 𝔡 ⊆ 𝔠(0, γ₀)`, `γ₀ ∈ Γ`, and `a ∉ 𝔠(0, γ₀)`, then `𝔡`
vanishes near `a` with the radius `v(aᵢ)`, for a coordinate `aᵢ` with `v(aᵢ) < γ₀`; this radius is definable over
`S⟨a⟩`. -/
theorem exists_vanishesNear_of_supportIn {D : Dist S n} {γ₀ : Gamma M} (hD : D.SupportIn γ₀) (a : Fin n → VF M)
    (ha : a ∉ cBall0 γ₀) :
    ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ := by
  obtain ⟨g, hg, rfl⟩ := exists_rep γ₀
  rw [mem_cBall0_finiteValue_iff] at ha
  unfold InBox at ha
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  have hai : a i ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hi
    exact not_lt_zero hi
  refine ⟨finiteValue (a i) hai, (ext0 S a).finiteValue_named_of_mem (a i) hai (coord_mem_ext0 (S := S) a i), ?_⟩
  intro T hST b hb hbB δ hδ hγδ
  refine Dist.ball_eq_zero_of_supportIn hD T hST b hb δ hδ (Set.disjoint_left.mpr fun x hx hxc => ?_)
  have hxa := vfBall_trans hbB hγδ hx
  rw [mem_vfBall_iff hai] at hxa
  rw [mem_cBall0_finiteValue_iff] at hxc
  have h2 : Valued.v (a i) ≤ max (Valued.v (x i)) (Valued.v (x i - a i)) := by
    have e1 : a i = x i - (x i - a i) := by ring
    conv_lhs => rw [e1]
    exact Valuation.map_sub _ _ _
  exact absurd h2 (not_le.mpr (max_lt (lt_of_le_of_lt (hxc i) hi) (hxa i)))

/-- **Support and essential points** (Definition 5.11, Lemma 5.13): for `γ ∈ Γ(S)`, `𝔠(0, γ)` contains the support of
`𝔡` if and only if no point outside `𝔠(0, γ)` is an essential point of `𝔡`. -/
theorem supportIn_iff_not_essential [S.FieldGenerated] (D : Dist S n) (γ : S.Gam) :
    D.SupportIn γ ↔
      ∀ a : Fin n → VF M, a ∉ cBall0 (γ : Gamma M) → ∃ γa : (ext0 S a).Gam, D.VanishesNear a γa := by
  constructor
  · intro hD a ha
    obtain ⟨γa, hγa, hv⟩ := exists_vanishesNear_of_supportIn hD a ha
    exact ⟨⟨γa, (ext0 S a).gam_of_named hγa⟩, hv⟩
  · exact supportIn_of_not_essential γ

/-- **Bounded support from a bound in `Γ`** (the case of Remark 5.12 where some radius of `Γ(S)` lies below the
bound): if `supp 𝔡 ⊆ 𝔠(0, γ₀)` and `γ ≤ γ₀` for some `γ ∈ Γ(S)`, then `𝔡` has bounded support. -/
theorem hasBoundedSupport_of_supportIn {D : Dist S n} {γ₀ : Gamma M} (hD : D.SupportIn γ₀) (γ : S.Gam)
    (hγ : (γ : Gamma M) ≤ γ₀) : D.HasBoundedSupport :=
  ⟨γ, hD.mono hγ⟩

/-! ### The same statements with `γ_a ∈ Γ(S⟨a⟩)` -/

/-- **The function `ι_𝔡` on an open definable set**, with the hypothesis in the wording of Definition 5.11: every
`a ∈ A'` has a radius `γ_a ∈ Γ(S⟨a⟩)` such that `𝔡` vanishes near `a` with the radius `γ_a`. -/
theorem exists_iota' {D : Dist S n} (T : Setting M) (A' : Set (Fin n → VF M))
    (hA' : (T.C.base : Set M).Definable LRV (vfValues '' A')) (hopen : IsOpen A')
    (h : ∀ a ∈ A', ∃ γ : (ext0 S a).Gam, D.VanishesNear a γ) :
    ∃ p : (Fin n → VF M) → Gamma M,
      (T.C.base : Set M).Definable LRV (vfGammaGraph A' p) ∧ IsOpenDiscPartition A' p ∧
      (∀ a ∈ A', vfBall a (p a) ⊆ A') ∧ ∀ a ∈ A', D.VanishesNear a (p a) :=
  exists_iota T A' hA' hopen fun a ha => by
    obtain ⟨γ, hγ⟩ := h a ha
    exact ⟨γ, (ext0 S a).named γ, hγ⟩

/-- **`ι_𝔡` is bounded on a closed and bounded set**, with the hypothesis in the wording of Definition 5.11. -/
theorem exists_iota_bounded' {D : Dist S n} (T : Setting M) (A A' : Set (Fin n → VF M)) (hAA' : A ⊆ A')
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A))
    (hA' : (T.C.base : Set M).Definable LRV (vfValues '' A')) (hopen : IsOpen A') (hcl : IsClosed A)
    (hbd : ∃ γ : Gamma M, ∀ x ∈ A, ∀ i, γ.val ≤ vfValue (x i))
    (h : ∀ a ∈ A', ∃ γ : (ext0 S a).Gam, D.VanishesNear a γ) :
    ∃ p : (Fin n → VF M) → Gamma M,
      (T.C.base : Set M).Definable LRV (vfGammaGraph A' p) ∧ IsOpenDiscPartition A' p ∧
      (∀ a ∈ A', vfBall a (p a) ⊆ A') ∧ (∀ a ∈ A', D.VanishesNear a (p a)) ∧
      ∃ β : Gamma M, Bounded.GammaNamed (T.C.base : Set M) β ∧ ∀ a ∈ A, p a ≤ β :=
  exists_iota_bounded T A A' hAA' hA hA' hopen hcl hbd fun a ha => by
    obtain ⟨γ, hγ⟩ := h a ha
    exact ⟨γ, (ext0 S a).named γ, hγ⟩

/-- **A uniform vanishing radius in `Γ(T)`** on a closed and bounded set inside an open definable set without
essential points, over a field-generated `T`. -/
theorem exists_uniform_radius' {D : Dist S n} (T : Setting M) [T.FieldGenerated] (A A' : Set (Fin n → VF M))
    (hAA' : A ⊆ A') (hA : (T.C.base : Set M).Definable LRV (vfValues '' A))
    (hA' : (T.C.base : Set M).Definable LRV (vfValues '' A')) (hopen : IsOpen A') (hcl : IsClosed A)
    (hbd : ∃ γ : Gamma M, ∀ x ∈ A, ∀ i, γ.val ≤ vfValue (x i))
    (h : ∀ a ∈ A', ∃ γ : (ext0 S a).Gam, D.VanishesNear a γ) :
    ∃ β : T.Gam, ∀ a ∈ A, D.VanishesNear a β := by
  obtain ⟨β, hβ, hv⟩ := exists_uniform_radius (D := D) T A A' hAA' hA hA' hopen hcl hbd fun a ha => by
    obtain ⟨γ, hγ⟩ := h a ha
    exact ⟨γ, (ext0 S a).named γ, hγ⟩
  exact ⟨⟨β, T.gam_of_named hβ⟩, hv⟩

end Dist

end FourierSection5.Bdd
