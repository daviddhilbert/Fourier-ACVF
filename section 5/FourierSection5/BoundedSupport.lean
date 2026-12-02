import FourierSection5.BoundedTensorDist

/-!
# Section 5 over `KRC^⋄`: support in a box (Definition 5.11, Lemma 5.13)

The paper's support (essential points) is not definable in general; bounded support is taken in the sense of
Definition 5.11 of the bounded setting (support in a box). Here **`D.VanishOff γ`** says `supp 𝔡 ⊆ 𝔠(0, v(γ))`: `𝔡'(f) = 0` for every `f` vanishing on the box
`|x| ≤ |γ|`. **Lemma 5.13** (bounded form, `Dist.val_eq_zero_of_vanishOff`): a ball missing the box has value `0`;
conversely the vanishing of those ball values at radii `≤ |γ|` gives the support (`Dist.vanishOff_of_val`).
Examples: `δ₀` (`dirac_vanishOff`), regular distributions (`regDist_vanishOff`), products (`prodDist_vanishOff`),
and `supp (𝔡₁ ⊗ 𝔡₂) ⊆ 𝔠(0, γ)` (`tensorDist_vanishOff`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

/-! ### Definition 5.11 in the bounded setting: support in a box -/

section Support

variable {S : Setting M} {n : ℕ}

/-- **`supp 𝔡 ⊆ 𝔠(0, v(γ))`**: `𝔡'(f) = 0` for every `f` vanishing on the box `|x| ≤ |γ|`, over every `T ⊇ S`. -/
def Dist.VanishOff (D : Dist S n) (γ : VF M) : Prop :=
  ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n),
    (∀ x, InBox γ x → valueKCC f x = 0) → D.funct T hST f = 0

/-- A ball `𝔬(a, v(c))` misses the box `|x| ≤ |γ|`. -/
def OffBox (γ c : VF M) (a : Fin n → VF M) : Prop :=
  ∃ j, Valued.v γ < Valued.v (a j) ∧ Valued.v c ≤ Valued.v (a j)

theorem not_inBox_of_offBox {γ c : VF M} {a x : Fin n → VF M} (h : OffBox γ c a)
    (hx : ∀ i, Valued.v (x i - a i) < Valued.v c) : ¬ InBox γ x := by
  obtain ⟨j, h1, h2⟩ := h
  intro hb
  have hxj : Valued.v (x j) = Valued.v (a j) :=
    Valuation.map_eq_of_sub_lt _ (lt_of_lt_of_le (hx j) h2)
  exact absurd (hb j) (by rw [hxj]; exact not_le.mpr h1)

/-- **Lemma 5.13 (bounded form)**: a ball missing the box has value `0`. -/
theorem Dist.val_eq_zero_of_vanishOff {D : Dist S n} {γ : VF M} (hD : D.VanishOff γ) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M)
    (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (hae : InBox e a) (hce : Valued.v c ≤ Valued.v e) (hoff : OffBox γ c a) :
    D.val T hST a ha c hc hcT e he heT = 0 := by
  rw [← D.funct_indBall T hST a ha c hc hcT e he heT hae hce]
  refine hD T hST _ (fun x hx => valueKCC_indBall_not_mem _ _ _ _ _ _ (fun h => not_inBox_of_offBox hoff h hx))

theorem offBox_of_not_inBox {γ r : VF M} {x : Fin n → VF M} (hx : ¬ InBox γ x) (hr : Valued.v r ≤ Valued.v γ) :
    OffBox γ r x := by
  have : ∃ j, ¬ Valued.v (x j) ≤ Valued.v γ := by
    by_contra h; push Not at h; exact hx h
  obtain ⟨j, hj⟩ := this
  push Not at hj
  exact ⟨j, hj, hr.trans hj.le⟩

/-- **Support in a box from the ball values** at radii `≤ |γ|`. -/
theorem Dist.vanishOff_of_val {D : Dist S n} {γ : VF M} (hγ : γ ≠ 0) (hγS : γ.val ∈ (S.C.base : Set M))
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
      (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
      (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)), InBox e a → Valued.v c ≤ Valued.v e →
        Valued.v c ≤ Valued.v γ → OffBox γ c a → D.val T hST a ha c hc hcT e he heT = 0) :
    D.VanishOff γ := by
  intro T hST f hf
  obtain ⟨sd⟩ := exists_sdata f
  set r := minPt sd.r γ with hr
  have hr0 : r ≠ 0 := minPt_ne_zero sd.hr0 hγ
  have hrT : r.val ∈ (T.C.base : Set M) := minPt_mem sd.hr (hST hγS)
  obtain ⟨e, he, heT, h1, h2⟩ := exists_big sd.e₁ r sd.he₁0 hr0 sd.he₁ hrT
  rw [D.funct_eq T hST f r e hr0 he hrT heT (fun x hx => Dist.suppIn_box sd.supp x (fun h' => hx (fun i => (h' i).trans h1)))
    (sd.const.mono (minPt_le_left _ _))]
  unfold Dist.phi
  have hz : mulIFn T n f (ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he)) = 0 := by
    refine ifn_ext fun x => ?_
    rw [valueKCC_mulIFn, valueKCC_zero']
    by_cases hxb : InBox γ x
    · rw [hf x hxb, zero_mul]
    · by_cases hxe : InBox e x
      · have h₀ := base_subset_ext0 T x
        have hx := coord_mem_ext0 (S := T) x
        have hv := h _ (hST.trans h₀) x hx r hr0 (h₀ hrT) e he (h₀ heT) hxe h2 (minPt_le_right _ _)
          (offBox_of_not_inBox hxb (minPt_le_right _ _))
        rw [valueKCC_eq_valAt (ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he)) x, ifnBc_ifnBc]
        rw [show valAt (ifnBc ((sce_le hST hrT heT).trans h₀) (D.fam r e hr0 he)) x hx =
          D.val _ (hST.trans h₀) x hx r hr0 (h₀ hrT) e he (h₀ heT) from rfl, hv, mul_zero]
      · rw [valueKCC_ifnBc, D.vanish r e hr0 he x hxe, map_zero, mul_zero]
  rw [hz, map_zero, mul_zero]

/-- The Dirac distribution at `0` is supported in every box. -/
theorem dirac_vanishOff (γ : VF M) : (dirac (S := S) (0 : Fin n → VF M) (fun _ => S.zero_mem_base)).VanishOff γ := by
  intro T hST f hf
  rw [funct_dirac, valAt, hf 0 (fun i => by simp), map_zero]

/-- A product `h 𝔡` is supported where `𝔡` is. -/
theorem prodDist_vanishOff {D : Dist S n} {γ : VF M} (hD : D.VanishOff γ) (h : IFn S n) : (prodDist D h).VanishOff γ := by
  intro T hST f hf
  rw [funct_prodDist]
  exact hD T hST _ (fun x hx => by rw [valueKCC_mulIFn, hf x hx, zero_mul])

/-- A regular distribution is supported in the box of its function. -/
theorem regDist_vanishOff (g : IFn S n) : (regDist g).VanishOff (sdOf g).e₁ := by
  intro T hST f hf
  rw [funct_regDist]
  have hz : mulIFn T n f (ifnBc hST g) = 0 := ifn_ext fun x => by
    rw [valueKCC_mulIFn, valueKCC_zero']
    by_cases hx : InBox (sdOf g).e₁ x
    · rw [hf x hx, zero_mul]
    · rw [valueKCC_ifnBc, sd_supp_box g x hx, map_zero, mul_zero]
  rw [hz, map_zero]

theorem offBox_append {γ c : VF M} {n₁ n₂ : ℕ} {a₁ : Fin n₁ → VF M} {a₂ : Fin n₂ → VF M}
    (h : OffBox γ c (Fin.append a₁ a₂)) : OffBox γ c a₁ ∨ OffBox γ c a₂ := by
  obtain ⟨k, h1, h2⟩ := h
  refine Fin.addCases (fun i h1 h2 => ?_) (fun j h1 h2 => ?_) k h1 h2
  · rw [Fin.append_left] at h1 h2; exact Or.inl ⟨i, h1, h2⟩
  · rw [Fin.append_right] at h1 h2; exact Or.inr ⟨j, h1, h2⟩

/-- **`supp (𝔡₁ ⊗ 𝔡₂) ⊆ 𝔠(0, γ)`** if both are supported in `𝔠(0, γ)` (Definition 5.16, bounded form). -/
theorem tensorDist_vanishOff {n₁ n₂ : ℕ} {D₁ : Dist S n₁} {D₂ : Dist S n₂} {γ : VF M} (hγ : γ ≠ 0)
    (hγS : γ.val ∈ (S.C.base : Set M)) (h₁ : D₁.VanishOff γ) (h₂ : D₂.VanishOff γ) :
    (tensorDist D₁ D₂).VanishOff γ := by
  refine Dist.vanishOff_of_val hγ hγS fun T hST a ha c hc hcT e he heT hae hce _ hoff => ?_
  obtain ⟨a₁, a₂, rfl⟩ : ∃ x y, Fin.append x y = a := ⟨_, _, append_split a⟩
  have hb := (inBox_append_iff e a₁ a₂).mp hae
  rw [show ha = append_mem_base (append_mem_left ha) (append_mem_right ha) from rfl,
    val_tensorDist _ _ T hST a₁ a₂ (append_mem_left ha) (append_mem_right ha) c hc hcT e he heT hb.1 hb.2]
  rcases offBox_append hoff with h | h
  · rw [Dist.val_eq_zero_of_vanishOff h₁ T hST a₁ _ c hc hcT e he heT hb.1 hce h, zero_mul]
  · rw [Dist.val_eq_zero_of_vanishOff h₂ T hST a₂ _ c hc hcT e he heT hb.2 hce h, mul_zero]

end Support

end FourierSection5.Bdd
