import FourierSection3.BoundedT35Section

/-!
# Section 3 over `KRC^⋄`: Theorem 3.5, the product

The product of `fn(K × Ω)` is the normalized convolution `p ⋆ p' = 𝐪² (p * p')` on `VF²` (`starK`).

* `starK_mem`: `fn(K)[Ω]` is closed under `⋆` (vanishing unless `s ∈ 𝒪`, `𝔐`-invariance in `t` and in `s`,
  and `t`-supports add: the sum of two definable finite unions of cosets of `𝔐` is one, with definability
  from `MinkowskiHyp`).
* `rhoIntegrand_convN`: the integrand of `ρ`, `p ↦ ((d, y) ↦ p(y, d - y))`, commutes with the convolution on
  `VF²`. In each slice this is the unimodular substitution `(v₁, v₂) ↦ (v₂, v₁ - v₂)`, which is the
  integrand of `ρ` itself (`integral_rhoIntegrand`: it preserves integrals).
* **`rhoFun_starK`: `ρ(p ⋆ p') = ρ(p) ⋆ ρ(p')`**, from the commutation and `leb_convN`.
* **`theorem_3_5_mul`**: the isomorphism `theorem_3_5` is multiplicative for the product induced by `⋆`, and
  `ker_absorb`: `fn¹(K)[Ω] + 𝒜` absorbs `⋆`, so the product is well defined on the quotient. Together with
  `theorem_3_5` this is Theorem 3.5 as a ring isomorphism.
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
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section T35Ring

theorem finiteValue_one' (h : (1 : VF M) ≠ 0) : finiteValue (1 : VF M) h = 1 := by
  refine Subtype.ext ?_
  show Values.vfValueHom (1 : VF M) = Values.gammaValHom 1
  rw [map_one, map_one]

/-- **`𝐣_{v(1)} = 1`.** -/
theorem jac_one (T : Setting M) : T.jac 1 one_ne_zero T.one_mem_base = 1 := by
  show Bounded.toKRC T.hc G _ (Bounded.cls T.hc (Bounded.ptObj T.hc _)) = 1
  rw [ptObj_of_eq_one T.hc _ (finiteValue_one' _)]
  rw [show (Bounded.cls T.hc (Bounded.pointObject T.hc (T.C.base : Set M)) : Bounded.KD T.hc G _) = 1 from
    ringClass_one G T.hc _, map_one]

/-- **The integrand of `ρ` preserves integrals**: `∫ p(y, d - y) d(d, y) = ∫ p`. -/
theorem integral_rhoIntegrand (T : Setting M) (F : T.Fun (1 + 1)) :
    Setting.Fun.integral T (rhoIntegrand T F) = Setting.Fun.integral T F := by
  rw [rhoIntegrand, shearFun, Setting.Fun.integral_unary, jac_one, one_mul, permFun_integral]

/-- Transitivity, when the middle parameters are in the term closure of the first ones. -/
theorem Agr.trans_cl {hc : CanonicalStructure.IsCanonical (M := M)} {A B C : Set M}
    {x : Bounded.KRCD hc G A} {y : Bounded.KRCD hc G B} {z : Bounded.KRCD hc G C}
    (h₁ : Agr hc x y) (h₂ : Agr hc y z) (hB : B ⊆ cl A) : Agr hc x z :=
  h₁.trans h₂ (fun b hb => (definable_of_closure (hB hb)).mono Set.subset_union_left)

variable {S : Setting M}

/-! ### The commutation -/

/-- **The integrand of `ρ` commutes with the convolution on `VF²`.** -/
theorem rhoIntegrand_convN (p p' : S.Fun (1 + 1)) :
    rhoIntegrand S (convN S p p') = convN S (rhoIntegrand S p) (rhoIntegrand S p') := by
  refine Setting.Fun.ext fun q => ?_
  obtain ⟨d, y, rfl⟩ := exists_append q
  refine Agr.eq ?_
  set w : Fin (1 + 1) → VF M := pt2 y (d - y) with hw
  set T₁ := ext0 S w with hT₁
  set T₂ := ext0 S (pt2 d y) with hT₂
  have hdT : (d 0).val ∈ (T₂.C.base : Set M) := (pt2_mem_ext0 d y).1
  have hyT : (y 0).val ∈ (T₂.C.base : Set M) := (pt2_mem_ext0 d y).2
  have hwT : ∀ i, (w i).val ∈ (T₂.C.base : Set M) := pt2_mem_base hyT (sub_mem_ext0 d y)
  have h12 : (T₁.C.base : Set M) ⊆ (T₂.C.base : Set M) := extendVF_mono_mem S.reduce w (pt2 d y) hwT
  set Q := shearN S (prodFun S p' p) with hQ
  set Q' := shearN S (prodFun S (rhoIntegrand S p') (rhoIntegrand S p)) with hQ'
  have hsl : Setting.Fun.slice (n := 1 + 1) (m := 1 + 1) S.reduce (pt2 d y) Q' =
      rhoIntegrand T₂ (funBc T₁ T₂ h12 (Setting.Fun.slice (n := 1 + 1) (m := 1 + 1) S.reduce w Q)) := by
    refine slice_eq_of_agr _ _ _ (fun v => ?_)
    obtain ⟨v₁, v₂, rfl⟩ := exists_append v
    set C := Bounded.adjoinPt (T₂.C.base : Set M) (pt2 v₁ v₂) with hC
    have hBY : (T₂.C.base : Set M) ⊆ cl C := fun b hb => subset_cl C (Or.inl hb)
    have hB : (S.C.base : Set M) ⊆ cl C := (base_subset_ext0 S _).trans hBY
    have hd : (d 0).val ∈ cl C := hBY hdT
    have hy : (y 0).val ∈ cl C := hBY hyT
    have hv₁ : (v₁ 0).val ∈ cl C := subset_cl C (mem_adjoinPt_pt2_left v₁ v₂)
    have hv₂ : (v₂ 0).val ∈ cl C := subset_cl C (mem_adjoinPt_pt2_right v₁ v₂)
    have hw' : ∀ i, (w i).val ∈ cl C := fun i => hBY (hwT i)
    have s1 : ((d - v₁) 0).val ∈ cl C := vf_sub_mem_closure' hd hv₁
    have s2 : ((y - v₂) 0).val ∈ cl C := vf_sub_mem_closure' hy hv₂
    have s3 : ((v₁ - v₂) 0).val ∈ cl C := vf_sub_mem_closure' hv₁ hv₂
    have s4 : (((d - v₁) - (y - v₂)) 0).val ∈ cl C := vf_sub_mem_closure' s1 s2
    -- the chain of values, from the slice of `Q'` back to the slice of `Q`
    have c0 := rhoIntegrand_value (S := T₂)
      (funBc T₁ T₂ h12 (Setting.Fun.slice (n := 1 + 1) (m := 1 + 1) S.reduce w Q)) v₁ v₂
    have c1 : Agr S.hc (Setting.Fun.value T₂
        (funBc T₁ T₂ h12 (Setting.Fun.slice (n := 1 + 1) (m := 1 + 1) S.reduce w Q)) (pt2 v₂ (v₁ - v₂)))
        (Setting.Fun.value T₁ (Setting.Fun.slice (n := 1 + 1) (m := 1 + 1) S.reduce w Q) (pt2 v₂ (v₁ - v₂))) := by
      rw [funBc_value]; exact Agr.bc _ _
    have c2 := slice_agr (n := 1 + 1) (m := 1 + 1) Q w (pt2 v₂ (v₁ - v₂))
    have c3 := convN_integrand p p' w (pt2 v₂ (v₁ - v₂))
    have hsub2 : w - pt2 v₂ (v₁ - v₂) = pt2 (y - v₂) ((d - v₁) - (y - v₂)) := by
      rw [hw, pt2, pt2, append_sub_append]
      congr 1
      funext i
      simp only [Pi.sub_apply]
      ring
    rw [hsub2] at c3
    have e2 := (rhoIntegrand_value p' (d - v₁) (y - v₂)).mono
      (adjoinPt_append_left (S := (S.C.base : Set M)) (pt2 (d - v₁) (y - v₂)) (pt2 v₁ v₂))
      (adjoinPt_append_left (S := (S.C.base : Set M)) (pt2 (y - v₂) ((d - v₁) - (y - v₂))) (pt2 v₂ (v₁ - v₂)))
    have e3 := (rhoIntegrand_value p v₁ v₂).mono
      (adjoinPt_append_right (S := (S.C.base : Set M)) (pt2 (d - v₁) (y - v₂)) (pt2 v₁ v₂))
      (adjoinPt_append_right (S := (S.C.base : Set M)) (pt2 (y - v₂) ((d - v₁) - (y - v₂))) (pt2 v₂ (v₁ - v₂)))
    have c4 := (e2.mul e3).symm
    have c5 := convN_integrand (rhoIntegrand S p) (rhoIntegrand S p') (pt2 d y) (pt2 v₁ v₂)
    have hsub : pt2 d y - pt2 v₁ v₂ = pt2 (d - v₁) (y - v₂) := append_sub_append d v₁ y v₂
    rw [hsub] at c5
    have hB1 : Bounded.adjoinPt (T₂.C.base : Set M) (pt2 v₂ (v₁ - v₂)) ⊆ cl C :=
      adjoinPt_sub_cl hBY _ (pt2_closure hv₂ s3)
    have hB2 : Bounded.adjoinPt (T₁.C.base : Set M) (pt2 v₂ (v₁ - v₂)) ⊆ cl C :=
      adjoinPt_sub_cl (h12.trans hBY) _ (pt2_closure hv₂ s3)
    have hB3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append w (pt2 v₂ (v₁ - v₂))) ⊆ cl C :=
      adjoinPt_sub_cl hB _ (append_closure hw' (pt2_closure hv₂ s3))
    have hB4 : Bounded.adjoinPt (S.C.base : Set M)
        (Fin.append (pt2 (y - v₂) ((d - v₁) - (y - v₂))) (pt2 v₂ (v₁ - v₂))) ⊆ cl C :=
      adjoinPt_sub_cl hB _ (append_closure (pt2_closure s2 s4) (pt2_closure hv₂ s3))
    have hB5 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (pt2 (d - v₁) (y - v₂)) (pt2 v₁ v₂)) ⊆ cl C :=
      adjoinPt_sub_cl hB _ (append_closure (pt2_closure s1 s2) (pt2_closure hv₁ hv₂))
    exact (((((c0.trans_cl c1 hB1).trans_cl c2 hB2).trans_cl c3 hB3).trans_cl c4 hB4).trans_cl
      c5.symm hB5).symm
  have h0 := rhoIntegrand_value (convN S p p') d y
  have h1 := pint_agr_slice (n := 1 + 1) (m := 1 + 1) Q w
  have h2 : Agr S.hc (Setting.Fun.integral T₁ (Setting.Fun.slice (n := 1 + 1) (m := 1 + 1) S.reduce w Q))
      (Setting.Fun.integral T₂ (Setting.Fun.slice (n := 1 + 1) (m := 1 + 1) S.reduce (pt2 d y) Q')) := by
    rw [hsl, integral_rhoIntegrand, funBc_integral]
    exact (Agr.bc _ _).symm
  have h3 := (pint_agr_slice (n := 1 + 1) (m := 1 + 1) Q' (pt2 d y)).symm
  exact ((h0.trans h1 (rho_params d y Set.subset_union_left)).trans h2
    (fun b hb => Bounded.definable₁_of_mem (Or.inr (h12 hb)))).trans h3
    (fun b hb => (ext0_definable S _ b hb).mono Set.subset_union_left)

/-! ### Multiplicativity -/

variable (S) in
/-- **The normalized convolution on `VF²`**: `p ⋆ p' = 𝐪² (p * p')`. -/
def starK (p p' : S.Fun (1 + 1)) : S.Fun (1 + 1) := (qS S * qS S) • convN S p p'

/-- **`ρ(p ⋆ p') = ρ(p) ⋆ ρ(p')`.** -/
theorem rhoFun_starK (p p' : S.Fun (1 + 1)) :
    rhoFun S (starK S p p') = starFun S (rhoFun S p) (rhoFun S p') := by
  rw [starK, rhoFun_smul]
  show (qS S * qS S) • (qS S • leb (rhoIntegrand S (convN S p p'))) =
    starFun S (qS S • leb (rhoIntegrand S p)) (qS S • leb (rhoIntegrand S p'))
  rw [rhoIntegrand_convN, leb_convN, starFun, convFun_smul_left, convFun_smul_right]
  simp only [smul_smul]
  congr 1
  ring

/-! ### Closure of `fn(K)[Ω]` under `⋆` -/

theorem value_pint_zero_gen {n m : ℕ} {F : S.Fun (n + m)} {d : Fin n → VF M}
    (h : ∀ y : Fin m → VF M, Setting.Fun.value S F (Fin.append d y) = 0) :
    Setting.Fun.value S (Setting.Fun.pint S (n := n) (m := m) F) d = 0 := by
  have hsl : Setting.Fun.slice (n := n) (m := m) S.reduce d F = 0 :=
    slice_eq_of_agr _ _ _ (fun y => by rw [h y, Setting.Fun.value_zero]; exact Agr.zero)
  have h1 := pint_value_agr (n := n) (m := m) F d 0 (by rw [hsl, Setting.Fun.integral_zero]; exact Agr.refl _)
  exact Agr.eq_of_def h1 Agr.zero (ext0_definable S _)

/-- The integrand of a convolution vanishes where one of the factors does. -/
theorem convN_integrand_zero {m : ℕ} (f g : S.Fun m) (w v : Fin m → VF M)
    (h : Setting.Fun.value S g (w - v) = 0 ∨ Setting.Fun.value S f v = 0) :
    Setting.Fun.value S (shearN S (prodFun S g f)) (Fin.append w v) = 0 := by
  have h1 := convN_integrand f g w v
  have h0 : Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (w - v) v) (Setting.Fun.value S g (w - v)) *
      Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (w - v) v) (Setting.Fun.value S f v) = 0 := by
    rcases h with h | h
    · rw [h, map_zero, zero_mul]
    · rw [h, map_zero, mul_zero]
  rw [h0] at h1
  exact Agr.eq_of_def h1 Agr.zero (shearN_params w v subset_rfl)

/-- `⋆` keeps functions vanishing unless `s ∈ 𝒪`. -/
theorem convN_kSupp {p q : S.Fun (1 + 1)} (hp : KSupp p) (hq : KSupp q) : KSupp (convN S p q) := by
  intro t s hs
  refine value_pint_zero_gen (fun v => ?_)
  obtain ⟨v₁, v₂, rfl⟩ := exists_append v
  refine convN_integrand_zero p q _ _ ?_
  by_cases hv : v₂ 0 ∈ ooSet
  · left
    have e : pt2 t s - Fin.append v₁ v₂ = pt2 (t - v₁) (s - v₂) := append_sub_append t v₁ s v₂
    rw [e]
    refine hq _ _ (fun h => hs ?_)
    have := sub_mem_ooSet h (neg_mem_ooSet hv)
    simpa using this
  · exact Or.inr (hp v₁ v₂ hv)

/-- **Invariance in the second coordinate** passes from the second factor to the convolution. -/
theorem convN_secondInv {W : Set (VF M)} (F G' : S.Fun (1 + 1)) (hG : SecondInv W G') :
    SecondInv W (convN S F G') := by
  intro t s s' hss
  refine pint_value_agree S _ (pt2 t s) (pt2 t s') (fun v => ?_)
  obtain ⟨v₁, v₂, rfl⟩ := exists_append v
  have h1 := convN_integrand F G' (pt2 t s) (Fin.append v₁ v₂)
  have h2 := convN_integrand F G' (pt2 t s') (Fin.append v₁ v₂)
  have hg : Agr S.hc (Setting.Fun.value S G' (pt2 t s - Fin.append v₁ v₂))
      (Setting.Fun.value S G' (pt2 t s' - Fin.append v₁ v₂)) := by
    rw [pt2, pt2, append_sub_append, append_sub_append]
    exact hG (t - v₁) (s - v₂) (s' - v₂) (by simpa using hss)
  have hmid := (hg.mono (adjoinPt_append_left _ _) (adjoinPt_append_left _ _)).mul
    ((Agr.refl (Setting.Fun.value S F (Fin.append v₁ v₂))).mono (adjoinPt_append_right _ _)
      (adjoinPt_append_right _ _))
  have h3 := h1.trans hmid (shearN_params _ _ Set.subset_union_left)
  exact h3.trans h2.symm (shearN_params _ _ Set.subset_union_right)

/-- `⋆` adds `t`-supports. -/
theorem convN_tSupp {E E' : Set (VF M)} {p q : S.Fun (1 + 1)} (hp : TSupp E p) (hq : TSupp E' q) :
    TSupp {x | ∃ y ∈ E, x - y ∈ E'} (convN S p q) := by
  intro t s ht
  refine value_pint_zero_gen (fun v => ?_)
  obtain ⟨v₁, v₂, rfl⟩ := exists_append v
  refine convN_integrand_zero p q _ _ ?_
  by_cases hv : v₁ 0 ∈ E
  · left
    have e : pt2 t s - Fin.append v₁ v₂ = pt2 (t - v₁) (s - v₂) := append_sub_append t v₁ s v₂
    rw [e]
    exact hq _ _ (fun h => ht ⟨v₁ 0, hv, h⟩)
  · exact Or.inr (hp v₁ v₂ hv)

theorem finMCosets_sum {E E' : Set (VF M)} (hE : FinMCosets E) (hE' : FinMCosets E') :
    FinMCosets {x | ∃ y ∈ E, x - y ∈ E'} := by
  obtain ⟨Fs, hFs⟩ := hE
  obtain ⟨Fs', hFs'⟩ := hE'
  refine ⟨Finset.image (fun c : VF M × VF M => c.1 + c.2) (Fs ×ˢ Fs'), fun x => ?_⟩
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨c, hc, hyc⟩ := (hFs y).mp hy
    obtain ⟨c', hc', hxyc⟩ := (hFs' (x - y)).mp hxy
    refine ⟨c + c', Finset.mem_image.mpr ⟨(c, c'), Finset.mem_product.mpr ⟨hc, hc'⟩, rfl⟩, ?_⟩
    have := add_mem_mmSet hyc hxyc
    have e : y - c + (x - y - c') = x - (c + c') := by ring
    rwa [e] at this
  · rintro ⟨e, he, hxe⟩
    obtain ⟨⟨c, c'⟩, hcc, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hc, hc'⟩ := Finset.mem_product.mp hcc
    refine ⟨c, (hFs c).mpr ⟨c, hc, by rw [sub_self]; exact zero_mem_mmSet⟩, (hFs' (x - c)).mpr ⟨c', hc', ?_⟩⟩
    have e : x - c - c' = x - (c + c') := by ring
    rw [e]; exact hxe

theorem KSupp.smul (c : KR S) {p : S.Fun (1 + 1)} (hp : KSupp p) : KSupp (c • p) := fun t s hs => by
  rw [smul_value, hp t s hs, mul_zero]

theorem TSupp.smul {E : Set (VF M)} (c : KR S) {p : S.Fun (1 + 1)} (hp : TSupp E p) : TSupp E (c • p) :=
  fun t s ht => by rw [smul_value, hp t s ht, mul_zero]

/-- **`fn(K)[Ω]` is closed under `⋆`.** -/
theorem starK_mem (hMk : MinkowskiHyp S) {p q : S.Fun (1 + 1)} (hp : p ∈ fnKOfin S) (hq : q ∈ fnKOfin S) :
    starK S p q ∈ fnKOfin S := by
  obtain ⟨⟨hpK, hp1, hp2⟩, E, hE, hEd, hpE⟩ := hp
  obtain ⟨⟨hqK, hq1, hq2⟩, E', hE', hE'd, hqE⟩ := hq
  exact ⟨⟨(convN_kSupp hpK hqK).smul _, (convN_firstInv p q hq1).smul _, (convN_secondInv p q hq2).smul _⟩,
    {x | ∃ y ∈ E, x - y ∈ E'}, finMCosets_sum hE hE', hMk E E' hEd hE'd, (convN_tSupp hpE hqE).smul _⟩

variable (S) in
/-- **The product of `fn(K)[Ω]`.** -/
def starKfin (hMk : MinkowskiHyp S) (p q : fnKOfin S) : fnKOfin S := ⟨starK S p.1 q.1, starK_mem hMk p.2 q.2⟩

theorem starKfin_comm (hMk : MinkowskiHyp S) (p q : fnKOfin S) : starKfin S hMk p q = starKfin S hMk q p :=
  Subtype.ext (by show starK S p.1 q.1 = starK S q.1 p.1; rw [starK, starK, convN_comm])

/-- **`ρ : fn(K)[Ω] → fn^b(Ω)` is multiplicative.** -/
theorem rhoLin_starKfin (hMk : MinkowskiHyp S) (p q : fnKOfin S) :
    rhoLin S (starKfin S hMk p q) = rhoLin S p * rhoLin S q :=
  Subtype.ext (rhoFun_starK p.1 q.1)

/-- **`σ ∘ ρ : fn(K)[Ω] → KCC^⋄` is multiplicative.** -/
theorem rhoKCC_starKfin (hMk : MinkowskiHyp S) (p q : fnKOfin S) :
    rhoKCC S (starKfin S hMk p q) = rhoKCC S p * rhoKCC S q := by
  rw [rhoKCC_apply, rhoKCC_apply, rhoKCC_apply, rhoLin_starKfin, map_mul]

/-- **`fn¹(K)[Ω] + 𝒜` absorbs `⋆`**, so `⋆` is well defined on the quotient. -/
theorem ker_absorb (hC : CentresHyp S) (hMk : MinkowskiHyp S) {p : fnKOfin S}
    (hp : p ∈ fn1 S ⊔ LinearMap.ker (rhoLin S)) (q : fnKOfin S) :
    starKfin S hMk p q ∈ fn1 S ⊔ LinearMap.ker (rhoLin S) := by
  rw [← ker_rhoKCC hC hMk] at hp ⊢
  rw [LinearMap.mem_ker] at hp ⊢
  rw [rhoKCC_starKfin, hp, zero_mul]

/-- **Theorem 3.5, the product**: the isomorphism `theorem_3_5` carries the product induced by `⋆` to the
product of `KCC^⋄`. -/
theorem theorem_3_5_mul (hC : CentresHyp S) (hMk : MinkowskiHyp S) (p q : fnKOfin S) :
    theorem_3_5 S hC hMk (Submodule.Quotient.mk (starKfin S hMk p q)) =
      theorem_3_5 S hC hMk (Submodule.Quotient.mk p) * theorem_3_5 S hC hMk (Submodule.Quotient.mk q) := by
  rw [theorem_3_5_mk, theorem_3_5_mk, theorem_3_5_mk, rhoKCC_starKfin]

end T35Ring

end FourierSection3.Bdd
