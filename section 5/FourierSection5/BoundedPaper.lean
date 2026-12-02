import FourierSection5.BoundedAlmostInt
import FourierSection3.BoundedCharacterNGNm

/-!
# Section 5 over `KRC^⋄`: the statements in the paper's wording

Where it is used, the hypothesis is that the base `S` is field-generated (`[S.FieldGenerated]`; the statements below that
carry it say so), and
`Γ(S) = S.Gam` is the group of the radii definable over its field part. Radii are elements of `Γ`, written additively in
the docstrings: `𝔬(a, γ) = vfBall a γ = {x : v(xᵢ - aᵢ) > γ}`, `𝔠(0, γ) = cBall0 γ = {x : v(xᵢ) ≥ γ}`. The encodings
(points standing for radii, boxes) are inside the definitions.

* `gball`: the indicator `𝟙_{𝔬(a, γ)}` for `γ ∈ Γ` definable over the base (Section 3's polydisc functions with named
  radii); `gball_eq_indBall` at radii that are values of points.
* **`Dist.ball`**: the value `𝔡(a, γ) = 𝔡'(𝟙_{𝔬(a, γ)})` (Definitions 5.1, 5.5) for `a` a point of `T ⊇ S` and `γ` a
  radius definable over `T`; `ball_eq_val`: at a radius `v(c)`, the value of the family `𝔡_{c,e}`.
* **Definition 5.11** (bounded support): `Dist.SupportIn D γ` (`supp 𝔡 ⊆ 𝔠(0, γ)`), `Dist.HasBoundedSupport`
  (`supp 𝔡 ⊆ 𝔠(0, γ)` for some `γ ∈ Γ(S)`), `hasBoundedSupport_iff` (support in a box `|x| ≤ |e|`, `e` a base point).
* Lemma 5.2 with a uniform radius `γ ∈ Γ(S)` (`Dist.lemma_5_2_uniform`); **Lemma 5.13**, third assertion ("Moreover"),
  `Dist.lemma_5_13` (`supp 𝔡 ⊆ 𝔠(0, γ)` iff `𝔡(a, δ) = 0` on the balls missing `𝔠(0, γ)`). Lemma 5.2 and the first and
  second assertions of Lemma 5.13, with the radius a definable `𝔬`-partition, are in `BoundedPartition`
  (`Dist.val_eq_zero_of_ball_partition`, `Dist.lemma_5_13_essential`). With the variable-partition
  density of Corollary 5.4 (radii values of points): `VPart.val_eq_of_partition`, `VPart.val_eq_zero_of_partition`.
* Ball values: `ball_regDist`, `AlmostInt.ball_dist`, `ball_fourierDist` (Definition 5.9), `ball_prodDist`
  (Definition 5.15), `ball_tensorDist` (Definition 5.16), `ball_dirac`; supports: `dirac_supportIn`,
  `prodDist_supportIn`, `regDist_hasBoundedSupport`, `tensorDist_supportIn`.
* **Lemma 5.14** `Dist.lemma_5_14`: if `𝔡` has bounded support then `𝔡̂ = 𝔡_h` for a locally constant `h ∈ ifn^a_n`.
* **Definition 5.17** `Dist.conv` (`conv_eq`: computed in any box containing `supp 𝔡₁`).
* **Theorem 5.19** `Dist.theorem_5_19`: `𝓕(𝔡₁ * 𝔡₂) = 𝔡̂₁ 𝔡̂₂`.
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

/-! ### Balls with a radius in `Γ` -/

section GammaBall

variable {T : Setting M} {n : ℕ}

/-- A point of value `γ` (not necessarily in the base). -/
def gPt (γ : Gamma M) : VF M := (exists_rep γ).choose

theorem gPt_ne (γ : Gamma M) : gPt γ ≠ 0 := (exists_rep γ).choose_spec.choose

theorem finiteValue_gPt (γ : Gamma M) : finiteValue (gPt γ) (gPt_ne γ) = γ := (exists_rep γ).choose_spec.choose_spec

/-- The data of the open polydisc `𝔬(a, γ)`. -/
def gballData (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (γ : Gamma M)
    (hγ : Bounded.GammaNamed (T.C.base : Set M) γ) : CharDataGNm T n where
  a := a
  b := fun _ => 0
  e := fun _ => gPt γ
  he := fun _ => gPt_ne γ
  ha := ha
  hb := fun _ => T.zero_mem_base
  heT := fun _ => by rw [finiteValue_gPt]; exact hγ
  oc := fun _ => false

/-- **The indicator function `𝟙_{𝔬(a, γ)}`** in `ifn(VFⁿ)`, for `a` in the base and `γ ∈ Γ` definable over the base. -/
def gball (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (γ : Gamma M)
    (hγ : Bounded.GammaNamed (T.C.base : Set M) γ) : IFn T n :=
  charNGIFnNm (gballData a ha γ hγ) 0 T.zero_mem_base

theorem lt_gPt_iff (γ : Gamma M) (y : VF M) : Valued.v y < Valued.v (gPt γ) ↔ γ.val < vfValue y := by
  rw [← vlt_iff, ← finiteValue_val (gPt γ) (gPt_ne γ), finiteValue_gPt]

theorem charCond_gball (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (γ : Gamma M)
    (hγ : Bounded.GammaNamed (T.C.base : Set M) γ) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    charCondGNm (gballData a ha γ hγ) 0 d x ↔ d 0 ∈ mmSet ∧ x ∈ vfBall a γ := by
  have h : (∀ i, Valued.v (x i - a i) < Valued.v (gPt γ)) ↔ x ∈ vfBall a γ :=
    forall_congr' fun i => lt_gPt_iff γ _
  rw [← h]
  simp [charCondGNm, gballData, inD]

/-- `𝟙_{𝔬(a, γ)}(x) = 1` for `x ∈ 𝔬(a, γ)`. -/
theorem valueKCC_gball_mem (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (γ : Gamma M)
    (hγ : Bounded.GammaNamed (T.C.base : Set M) γ) (x : Fin n → VF M) (hx : x ∈ vfBall a γ) :
    valueKCC (gball a ha γ hγ) x = 1 := by
  rw [gball, charNGIFnNm, valueKCC_mk]
  have hsl : lastSlice T (charNGNm T n (gballData a ha γ hγ) 0 T.zero_mem_base) x = mmFun (ext0 T x) :=
    lastSlice_eq_of_agr _ x _ (fun d => by
      rw [charN_valueGNm]
      by_cases hd : d 0 ∈ mmSet
      · rw [if_pos ((charCond_gball a ha γ hγ d x).mpr ⟨hd, hx⟩), mmFun_value_mem _ hd]; exact Agr.one
      · rw [if_neg (fun h => hd ((charCond_gball a ha γ hγ d x).mp h).1), mmFun_value_not_mem _ hd]
        exact Agr.zero)
  unfold kccAt
  convert map_one (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
  exact Subtype.ext hsl

/-- `𝟙_{𝔬(a, γ)}(x) = 0` for `x ∉ 𝔬(a, γ)`. -/
theorem valueKCC_gball_not_mem (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (γ : Gamma M)
    (hγ : Bounded.GammaNamed (T.C.base : Set M) γ) (x : Fin n → VF M) (hx : x ∉ vfBall a γ) :
    valueKCC (gball a ha γ hγ) x = 0 := by
  rw [gball, charNGIFnNm, valueKCC_mk]
  have hsl : lastSlice T (charNGNm T n (gballData a ha γ hγ) 0 T.zero_mem_base) x = 0 :=
    lastSlice_zero_of_value (fun d => by
      rw [charN_valueGNm, if_neg (fun h => hx ((charCond_gball a ha γ hγ d x).mp h).2)])
  unfold kccAt
  convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
  exact Subtype.ext hsl

/-- **`𝟙_{𝔬(a, v(c))}` for a radius that is the value of a point of the base.** -/
theorem gball_eq_indBall (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hγ : Bounded.GammaNamed (T.C.base : Set M) (finiteValue c hc)) :
    gball a ha (finiteValue c hc) hγ = indBall T a c hc ha hcT := by
  refine ifn_ext fun x => ?_
  by_cases hx : ∀ i, Valued.v (x i - a i) < Valued.v c
  · rw [valueKCC_indBall_mem _ _ _ _ _ _ hx, valueKCC_gball_mem _ _ _ _ _ ((mem_vfBall_iff hc a x).mpr hx)]
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hx,
      valueKCC_gball_not_mem _ _ _ _ _ (fun h => hx ((mem_vfBall_iff hc a x).mp h))]

end GammaBall

/-! ### Supports with radii in `Γ(S)` -/

section GammaSupport

variable {S : Setting M} {n : ℕ}

/-- **`supp 𝔡 ⊆ 𝔠(0, γ)`** (Definition 5.11), for `γ ∈ Γ`: `𝔡'(f) = 0` for every `f` (over any `T ⊇ S`) that
vanishes on `𝔠(0, γ) = {x : v(xᵢ) ≥ γ}`. -/
def Dist.SupportIn (D : Dist S n) (γ : Gamma M) : Prop :=
  ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n),
    (∀ x ∈ cBall0 γ, valueKCC f x = 0) → D.funct T hST f = 0

/-- **Bounded support** (Definition 5.11 in the bounded setting): `supp 𝔡 ⊆ 𝔠(0, γ)` for some `γ ∈ Γ(S)`. -/
def Dist.HasBoundedSupport (D : Dist S n) : Prop := ∃ γ : S.Gam, D.SupportIn (γ : Gamma M)

theorem mem_cBall0_finiteValue_iff (e : VF M) (he : e ≠ 0) (x : Fin n → VF M) :
    x ∈ cBall0 (finiteValue e he) ↔ InBox e x := by
  show (∀ i, (finiteValue e he).val ≤ vfValue (x i)) ↔ ∀ i, Valued.v (x i) ≤ Valued.v e
  exact forall_congr' fun i => by rw [finiteValue_val]; exact vle_iff e (x i)

theorem Dist.supportIn_iff_vanishOff (D : Dist S n) (e : VF M) (he : e ≠ 0) :
    D.SupportIn (finiteValue e he) ↔ D.VanishOff e := by
  unfold Dist.SupportIn Dist.VanishOff
  simp only [mem_cBall0_finiteValue_iff]

theorem Dist.SupportIn.mono {D : Dist S n} {γ γ' : Gamma M} (h : D.SupportIn γ') (hγ : γ.val ≤ γ'.val) :
    D.SupportIn γ :=
  fun T hST f hf => h T hST f (fun x hx => hf x (fun i => hγ.trans (hx i)))

/-- With a field-generated base, bounded support is support in a box `|x| ≤ |e|`, `e` a point of the base. -/
theorem Dist.hasBoundedSupport_iff [S.FieldGenerated] (D : Dist S n) :
    D.HasBoundedSupport ↔ ∃ e : VF M, e ≠ 0 ∧ e.val ∈ (S.C.base : Set M) ∧ D.VanishOff e := by
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨e, he, heS, hle⟩ := S.exists_point_le γ
    exact ⟨e, he, heS, (D.supportIn_iff_vanishOff e he).mp (hγ.mono (by rw [finiteValue_val]; exact hle))⟩
  · rintro ⟨e, he, heS, hV⟩
    exact ⟨S.valueOf e he heS, (D.supportIn_iff_vanishOff e he).mpr hV⟩

theorem disjoint_ball_cBall0 {γ : Gamma M} {r : VF M} (hr : r ≠ 0) (hrγ : γ.val ≤ vfValue r) {x : Fin n → VF M}
    (hx : x ∉ cBall0 γ) : Disjoint (vfBall x (finiteValue r hr)) (cBall0 γ) := by
  obtain ⟨g, hg, rfl⟩ := exists_rep γ
  rw [finiteValue_val, vle_iff] at hrγ
  rw [mem_cBall0_finiteValue_iff] at hx
  rw [Set.disjoint_left]
  intro y hy hyc
  rw [mem_vfBall_iff] at hy
  rw [mem_cBall0_finiteValue_iff] at hyc
  exact hx fun i => by
    have e1 : x i = y i - (y i - x i) := by ring
    rw [e1]
    exact (Valuation.map_sub _ _ _).trans (max_le (hyc i) ((hy i).le.trans hrγ))

/-- A ball missing the support has value `0`. -/
theorem Dist.val_eq_zero_of_supportIn {D : Dist S n} {γ : Gamma M} (hD : D.SupportIn γ) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M)
    (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (hae : InBox e a) (hce : Valued.v c ≤ Valued.v e) (hmiss : Disjoint (vfBall a (finiteValue c hc)) (cBall0 γ)) :
    D.val T hST a ha c hc hcT e he heT = 0 := by
  rw [← D.funct_indBall T hST a ha c hc hcT e he heT hae hce]
  exact hD T hST _ (fun x hx => valueKCC_indBall_not_mem _ _ _ _ _ _
    (fun h => Set.disjoint_left.mp hmiss ((mem_vfBall_iff hc a x).mpr h) hx))

/-- Support in `𝔠(0, γ)` from the ball values. -/
theorem Dist.supportIn_of_val [S.FieldGenerated] {D : Dist S n} (γ : S.Gam)
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
      (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
      (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)), InBox e a → Valued.v c ≤ Valued.v e →
        Disjoint (vfBall a (finiteValue c hc)) (cBall0 (γ : Gamma M)) → D.val T hST a ha c hc hcT e he heT = 0) :
    D.SupportIn γ := by
  obtain ⟨ρ, hρ, hρS, hγρ⟩ := S.exists_point_ge γ
  intro T hST f hf
  obtain ⟨sd⟩ := exists_sdata f
  set r := minPt sd.r ρ with hr
  have hr0 : r ≠ 0 := minPt_ne_zero sd.hr0 hρ
  have hrT : r.val ∈ (T.C.base : Set M) := minPt_mem sd.hr (hST hρS)
  have hγr : (γ : Gamma M).val ≤ vfValue r := hγρ.trans ((vle_iff ρ r).mpr (minPt_le_right _ _))
  obtain ⟨e, he, heT, h1, h2⟩ := exists_big sd.e₁ r sd.he₁0 hr0 sd.he₁ hrT
  rw [D.funct_eq T hST f r e hr0 he hrT heT (fun x hx => Dist.suppIn_box sd.supp x (fun h' => hx (fun i => (h' i).trans h1)))
    (sd.const.mono (minPt_le_left _ _))]
  unfold Dist.phi
  have hz : mulIFn T n f (ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he)) = 0 := by
    refine ifn_ext fun x => ?_
    rw [valueKCC_mulIFn, valueKCC_zero']
    by_cases hxb : x ∈ cBall0 (γ : Gamma M)
    · rw [hf x hxb, zero_mul]
    · by_cases hxe : InBox e x
      · have h₀ := base_subset_ext0 T x
        have hx := coord_mem_ext0 (S := T) x
        have hv := h _ (hST.trans h₀) x hx r hr0 (h₀ hrT) e he (h₀ heT) hxe h2 (disjoint_ball_cBall0 hr0 hγr hxb)
        rw [valueKCC_eq_valAt (ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he)) x, ifnBc_ifnBc]
        rw [show valAt (ifnBc ((sce_le hST hrT heT).trans h₀) (D.fam r e hr0 he)) x hx =
          D.val _ (hST.trans h₀) x hx r hr0 (h₀ hrT) e he (h₀ heT) from rfl, hv, mul_zero]
      · rw [valueKCC_ifnBc, D.vanish r e hr0 he x hxe, map_zero, mul_zero]
  rw [hz, map_zero, mul_zero]

end GammaSupport

/-! ### Ball values with a radius in `Γ` -/

section BallValues

variable {S : Setting M} {n : ℕ}

/-- **`𝔡(a, γ)`** (Definition 5.1) at a point `a` of `T ⊇ S` and a radius `γ ∈ Γ` definable over `T`: the value
`𝔡'(𝟙_{𝔬(a, γ)})` (Definition 5.5). -/
def Dist.ball (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (γ : Gamma M) (hγ : Bounded.GammaNamed (T.C.base : Set M) γ) : KCC T :=
  D.funct T hST (gball a ha γ hγ)

/-- At a radius `v(c)`, `c` a point of `T`, `𝔡(a, v(c))` is the value of the family `𝔡_{c,e}` at `a`. -/
theorem Dist.ball_eq_val (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M)
    (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) (hce : Valued.v c ≤ Valued.v e)
    (hγ : Bounded.GammaNamed (T.C.base : Set M) (finiteValue c hc)) :
    D.ball T hST a ha (finiteValue c hc) hγ = D.val T hST a ha c hc hcT e he heT := by
  rw [Dist.ball, gball_eq_indBall a ha c hc hcT hγ, D.funct_indBall T hST a ha c hc hcT e he heT hae hce]

theorem Dist.ball_eq_zero_of_supportIn {D : Dist S n} {γ : Gamma M} (hD : D.SupportIn γ) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (δ : Gamma M)
    (hδ : Bounded.GammaNamed (T.C.base : Set M) δ) (hmiss : Disjoint (vfBall a δ) (cBall0 γ)) :
    D.ball T hST a ha δ hδ = 0 :=
  hD T hST _ (fun _x hx => valueKCC_gball_not_mem _ _ _ _ _ (fun h => Set.disjoint_left.mp hmiss h hx))

theorem mem_vfBall_append {n₁ n₂ : ℕ} (a₁ x : Fin n₁ → VF M) (a₂ y : Fin n₂ → VF M) (δ : Gamma M) :
    Fin.append x y ∈ vfBall (Fin.append a₁ a₂) δ ↔ x ∈ vfBall a₁ δ ∧ y ∈ vfBall a₂ δ := by
  show (∀ i, δ.val < Values.vfValueHom (Fin.append x y i - Fin.append a₁ a₂ i)) ↔
    (∀ i, δ.val < Values.vfValueHom (x i - a₁ i)) ∧ ∀ i, δ.val < Values.vfValueHom (y i - a₂ i)
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]

theorem gball_append {T : Setting M} {n₁ n₂ : ℕ} (a₁ : Fin n₁ → VF M) (a₂ : Fin n₂ → VF M)
    (ha₁ : ∀ i, (a₁ i).val ∈ (T.C.base : Set M)) (ha₂ : ∀ i, (a₂ i).val ∈ (T.C.base : Set M)) (δ : Gamma M)
    (hδ : Bounded.GammaNamed (T.C.base : Set M) δ) :
    gball (Fin.append a₁ a₂) (append_mem_base ha₁ ha₂) δ hδ = tensorIFn T n₁ n₂ (gball a₁ ha₁ δ hδ) (gball a₂ ha₂ δ hδ) := by
  refine ifn_ext fun z => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  rw [valueKCC_tensorIFn]
  by_cases hx : x ∈ vfBall a₁ δ
  · by_cases hy : y ∈ vfBall a₂ δ
    · rw [valueKCC_gball_mem _ _ _ _ _ ((mem_vfBall_append a₁ x a₂ y δ).mpr ⟨hx, hy⟩), valueKCC_gball_mem _ _ _ _ _ hx,
        valueKCC_gball_mem _ _ _ _ _ hy, map_one, map_one, one_mul]
    · rw [valueKCC_gball_not_mem _ _ _ _ _ (fun h => hy ((mem_vfBall_append a₁ x a₂ y δ).mp h).2),
        valueKCC_gball_not_mem _ _ _ _ _ hy, map_zero, mul_zero]
  · rw [valueKCC_gball_not_mem _ _ _ _ _ (fun h => hx ((mem_vfBall_append a₁ x a₂ y δ).mp h).1),
      valueKCC_gball_not_mem _ _ _ _ _ hx, map_zero, zero_mul]

end BallValues

/-! ### Lemmas 5.2 and 5.13 for a definable radius function -/

section PartitionForms

variable {S T : Setting M} {n : ℕ}

theorem Dist.ball_congr_radius (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) {γ γ' : Gamma M} (h : γ = γ')
    (hγ : Bounded.GammaNamed (T.C.base : Set M) γ) (hγ' : Bounded.GammaNamed (T.C.base : Set M) γ') :
    D.ball T hST a ha γ hγ = D.ball T hST a ha γ' hγ' := by
  subst h; rfl

/-- The radius `p(x)` of a variable partition is definable over `T⟨x⟩`. -/
theorem VPart.named_p (V : VPart T n) {x : Fin n → VF M} (hxB : x ∈ ballV V.a V.c) :
    Bounded.GammaNamed ((ext0 T x).C.base : Set M) (V.p x) := by
  rw [← V.hrad x hxB]
  exact (ext0 T x).finiteValue_named_of_mem (V.rad x) (V.hrad0 x) (V.hradT x)

theorem VPart.ball_p (V : VPart T n) (D : Dist S n) (hST : (S.C.base : Set M) ⊆ T.C.base) {x : Fin n → VF M}
    (hxB : x ∈ ballV V.a V.c) :
    D.ball (ext0 T x) (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 (S := T) x) (V.p x) (V.named_p hxB) =
      D.val (ext0 T x) (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 (S := T) x) (V.rad x) (V.hrad0 x)
        (V.rad_mem (base_subset_ext0 T x) x (coord_mem_ext0 (S := T) x)) V.E V.hE (base_subset_ext0 T x V.hET) := by
  rw [D.ball_congr_radius _ _ x _ (V.hrad x hxB).symm _
    ((ext0 T x).finiteValue_named_of_mem (V.rad x) (V.hrad0 x) (V.rad_mem (base_subset_ext0 T x) x (coord_mem_ext0 (S := T) x)))]
  exact D.ball_eq_val _ _ x _ _ _ _ _ _ _ (V.inBox_of_ball hxB) ((V.hin x hxB).trans V.hcE) _

/-- **Lemma 5.2 for a definable radius function**: if `𝔡₁(x, p(x)) = 𝔡₂(x, p(x))` for every `x ∈ 𝔬(a, v(c))`, with
`p` a definable `𝔬`-partition of `𝔬(a, v(c))`, then `𝔡₁(a, v(c)) = 𝔡₂(a, v(c))`. -/
theorem VPart.val_eq_of_partition (V : VPart T n) {D₁ D₂ : Dist S n} (hST : (S.C.base : Set M) ⊆ T.C.base)
    (h : ∀ x (hxB : x ∈ ballV V.a V.c),
      D₁.ball (ext0 T x) (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 (S := T) x) (V.p x) (V.named_p hxB) =
        D₂.ball (ext0 T x) (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 (S := T) x) (V.p x) (V.named_p hxB)) :
    D₁.val T hST V.a V.ha V.c V.hc V.hcT V.E V.hE V.hET = D₂.val T hST V.a V.ha V.c V.hc V.hcT V.E V.hE V.hET := by
  rw [← V.cor_5_4 D₁ hST, ← V.cor_5_4 D₂ hST]
  congr 1
  refine ifn_ext_valAt fun x => ?_
  have h₀ := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  by_cases hxB : x ∈ ballV V.a V.c
  · rw [V.valAt_G D₁ hST h₀ x hx hxB, V.valAt_G D₂ hST h₀ x hx hxB, ← V.ball_p D₁ hST hxB, ← V.ball_p D₂ hST hxB,
      h x hxB]
  · rw [← V.dens_supp D₁ hST, ← V.dens_supp D₂ hST, ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn,
      ifnBc_indBall, valAt_indBall_not_mem _ _ _ _ _ _ _ hxB, zero_mul, zero_mul]

/-- **Lemma 5.13 for a definable radius function**: if `𝔡(x, p(x)) = 0` for every `x ∈ 𝔬(a, v(c))`, with `p` a
definable `𝔬`-partition of `𝔬(a, v(c))`, then `𝔡(a, v(c)) = 0`. -/
theorem VPart.val_eq_zero_of_partition (V : VPart T n) {D : Dist S n} (hST : (S.C.base : Set M) ⊆ T.C.base)
    (h : ∀ x (hxB : x ∈ ballV V.a V.c),
      D.ball (ext0 T x) (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 (S := T) x) (V.p x) (V.named_p hxB) = 0) :
    D.val T hST V.a V.ha V.c V.hc V.hcT V.E V.hE V.hET = 0 := by
  rw [← V.cor_5_4 D hST]
  have hz : V.dens D hST = 0 := by
    refine ifn_ext_valAt fun x => ?_
    have h₀ := base_subset_ext0 T x
    have hx := coord_mem_ext0 (S := T) x
    rw [valAt_zero_bc]
    by_cases hxB : x ∈ ballV V.a V.c
    · rw [V.valAt_G D hST h₀ x hx hxB, ← V.ball_p D hST hxB, h x hxB, mul_zero]
    · rw [← V.dens_supp D hST, ifnBc_mulIFn, valAt_mulIFn, ifnBc_indBall, valAt_indBall_not_mem _ _ _ _ _ _ _ hxB,
        zero_mul]
  rw [hz, map_zero]

end PartitionForms

/-! ### Ball values of the basic distributions -/

section BasicBalls

variable {S : Setting M} {n : ℕ}

/-- **`𝔡_g(a, δ) = ∫_{𝔬(a, δ)} g`** for the regular distribution of `g ∈ ifn(VFⁿ)`. -/
theorem Dist.ball_regDist (g : IFn S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ) :
    (regDist g).ball T hST a ha δ hδ = integralIFn T n (mulIFn T n (ifnBc hST g) (gball a ha δ hδ)) := by
  rw [Dist.ball, funct_regDist, mulIFn_comm]

/-- **`𝔡_h(a, δ) = ∫_{𝔬(a, δ)} h`** for `h ∈ ifn^a_n`, computed on any box `|x| ≤ |E|` containing the ball. -/
theorem AlmostInt.ball_dist (h : AlmostInt S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (δ : Gamma M)
    (hδ : Bounded.GammaNamed (T.C.base : Set M) δ) (E : VF M) (hE : E ≠ 0) (hET : E.val ∈ (T.C.base : Set M))
    (hae : InBox E a) (hEδ : vfValue E ≤ δ.val) :
    h.dist.ball T hST a ha δ hδ = integralIFn T n (mulIFn T n (h.on T hST E hE hET) (gball a ha δ hδ)) := by
  have hs : ∀ x, ¬ InBox E x → valueKCC (gball a ha δ hδ) x = 0 := fun x hx =>
    valueKCC_gball_not_mem _ _ _ _ _ (fun hb => AlmostInt.ballInBox hae le_rfl x hx
      (fun i => (vlt_iff E _).mp (lt_of_le_of_lt hEδ (hb i))))
  rw [Dist.ball, h.funct_dist T hST _ E hE hET hs, mulIFn_comm]

/-- **`𝔡̂(a, δ) = 𝔡'(𝟙̂_{𝔬(a, δ)})`** (Definition 5.9). -/
theorem Dist.ball_fourierDist (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (δ : Gamma M)
    (hδ : Bounded.GammaNamed (T.C.base : Set M) δ) :
    (fourierDist D).ball T hST a ha δ hδ = D.funct T hST (fourierIFn T n (gball a ha δ hδ)) := by
  rw [Dist.ball, funct_fourierDist]

/-- **`(h 𝔡)(a, δ) = 𝔡'(h 𝟙_{𝔬(a, δ)})`** for `h ∈ ifn(VFⁿ)` (Definition 5.15). -/
theorem Dist.ball_prodDist (D : Dist S n) (h : IFn S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (δ : Gamma M)
    (hδ : Bounded.GammaNamed (T.C.base : Set M) δ) :
    (prodDist D h).ball T hST a ha δ hδ = D.funct T hST (mulIFn T n (gball a ha δ hδ) (ifnBc hST h)) := by
  rw [Dist.ball, funct_prodDist]

/-- **`(𝔡₁ ⊗ 𝔡₂)((a₁, a₂), δ) = 𝔡₁(a₁, δ) 𝔡₂(a₂, δ)`** (Definition 5.16). -/
theorem Dist.ball_tensorDist {n₁ n₂ : ℕ} (D₁ : Dist S n₁) (D₂ : Dist S n₂) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (a₁ : Fin n₁ → VF M) (a₂ : Fin n₂ → VF M)
    (ha₁ : ∀ i, (a₁ i).val ∈ (T.C.base : Set M)) (ha₂ : ∀ i, (a₂ i).val ∈ (T.C.base : Set M)) (δ : Gamma M)
    (hδ : Bounded.GammaNamed (T.C.base : Set M) δ) :
    (tensorDist D₁ D₂).ball T hST (Fin.append a₁ a₂) (append_mem_base ha₁ ha₂) δ hδ =
      D₁.ball T hST a₁ ha₁ δ hδ * D₂.ball T hST a₂ ha₂ δ hδ := by
  rw [Dist.ball, gball_append, funct_tensorDist]
  rfl

/-- **`δ_{a₀}(a, δ) = 𝟙_{𝔬(a, δ)}(a₀)`.** -/
theorem Dist.ball_dirac (a₀ : Fin n → VF M) (ha₀ : ∀ i, (a₀ i).val ∈ (S.C.base : Set M)) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (δ : Gamma M)
    (hδ : Bounded.GammaNamed (T.C.base : Set M) δ) :
    (dirac a₀ ha₀).ball T hST a ha δ hδ = if a₀ ∈ vfBall a δ then 1 else 0 := by
  rw [Dist.ball, funct_dirac, valAt]
  split_ifs with h
  · rw [valueKCC_gball_mem _ _ _ _ _ h, map_one]
  · rw [valueKCC_gball_not_mem _ _ _ _ _ h, map_zero]

/-- `supp δ₀ ⊆ 𝔠(0, γ)` for every `γ`. -/
theorem Dist.dirac_supportIn (γ : Gamma M) :
    (dirac (S := S) (0 : Fin n → VF M) (fun _ => S.zero_mem_base)).SupportIn γ := by
  obtain ⟨e, he, rfl⟩ := exists_rep γ
  exact (Dist.supportIn_iff_vanishOff _ e he).mpr (dirac_vanishOff e)

/-- `supp (h 𝔡) ⊆ supp 𝔡`. -/
theorem Dist.prodDist_supportIn {D : Dist S n} {γ : Gamma M} (hD : D.SupportIn γ) (h : IFn S n) :
    (prodDist D h).SupportIn γ := by
  intro T hST f hf
  rw [funct_prodDist]
  exact hD T hST _ (fun x hx => by rw [valueKCC_mulIFn, hf x hx, zero_mul])

/-- A regular distribution has bounded support. -/
theorem Dist.regDist_hasBoundedSupport [S.FieldGenerated] (g : IFn S n) : (regDist g).HasBoundedSupport :=
  (Dist.hasBoundedSupport_iff _).mpr ⟨(sdOf g).e₁, (sdOf g).he₁0, (sdOf g).he₁, regDist_vanishOff g⟩

theorem mem_cBall0_append {n₁ n₂ : ℕ} (x : Fin n₁ → VF M) (y : Fin n₂ → VF M) (γ : Gamma M) :
    Fin.append x y ∈ cBall0 γ ↔ x ∈ cBall0 γ ∧ y ∈ cBall0 γ := by
  show (∀ i, γ.val ≤ vfValue (Fin.append x y i)) ↔ (∀ i, γ.val ≤ vfValue (x i)) ∧ ∀ i, γ.val ≤ vfValue (y i)
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]

end BasicBalls

namespace Dist

variable {S : Setting M} [S.FieldGenerated] {n : ℕ}

/-- **Lemma 5.2 with a uniform radius**: two distributions with the same values `𝔡(a, δ)` at all radii `δ ≥ γ`, for
one `γ ∈ Γ(S)`, are equal. (Lemma 5.2 with a definable radius function is `Dist.lemma_5_2`, in `BoundedPartition`.) -/
theorem lemma_5_2_uniform {D₁ D₂ : Dist S n} (γ : S.Gam)
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
      (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ),
        (γ : Gamma M).val ≤ δ.val → D₁.ball T hST a ha δ hδ = D₂.ball T hST a ha δ hδ) : D₁ = D₂ := by
  obtain ⟨c₀, hc₀, hc₀S, hγc₀⟩ := S.exists_point_ge γ
  refine Dist.eq_of_small_radii c₀ hc₀ hc₀S fun T hST a ha c hc hcT e he heT hae hcc hce => ?_
  have hδ := T.finiteValue_named_of_mem c hc hcT
  rw [← D₁.ball_eq_val T hST a ha c hc hcT e he heT hae hce hδ, ← D₂.ball_eq_val T hST a ha c hc hcT e he heT hae hce hδ]
  exact h T hST a ha _ hδ (by rw [finiteValue_val]; exact hγc₀.trans ((vle_iff c₀ c).mpr hcc))

/-- **Lemma 5.13**: `supp 𝔡 ⊆ 𝔠(0, γ)` iff `𝔡(a, δ) = 0` for every ball `𝔬(a, δ)` that misses `𝔠(0, γ)`. -/
theorem lemma_5_13 (D : Dist S n) (γ : S.Gam) :
    D.SupportIn γ ↔ ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
      (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ),
        Disjoint (vfBall a δ) (cBall0 (γ : Gamma M)) → D.ball T hST a ha δ hδ = 0 := by
  refine ⟨fun hD T hST a ha δ hδ hmiss => Dist.ball_eq_zero_of_supportIn hD T hST a ha δ hδ hmiss,
    fun h => Dist.supportIn_of_val γ fun T hST a ha c hc hcT e he heT hae hce hmiss => ?_⟩
  rw [← D.ball_eq_val T hST a ha c hc hcT e he heT hae hce (T.finiteValue_named_of_mem c hc hcT)]
  exact h T hST a ha _ _ hmiss


/-- `supp (𝔡₁ ⊗ 𝔡₂) ⊆ 𝔠(0, γ)` if `supp 𝔡₁, supp 𝔡₂ ⊆ 𝔠(0, γ)` (Definition 5.16). -/
theorem tensorDist_supportIn {n₁ n₂ : ℕ} {D₁ : Dist S n₁} {D₂ : Dist S n₂} (γ : S.Gam) (h₁ : D₁.SupportIn γ)
    (h₂ : D₂.SupportIn γ) : (tensorDist D₁ D₂).SupportIn γ := by
  refine (lemma_5_13 _ γ).mpr fun T hST a ha δ hδ hmiss => ?_
  obtain ⟨a₁, a₂, rfl⟩ : ∃ x y, Fin.append x y = a := ⟨_, _, append_split a⟩
  rw [show ha = append_mem_base (append_mem_left ha) (append_mem_right ha) from rfl,
    Dist.ball_tensorDist D₁ D₂ T hST a₁ a₂ (append_mem_left ha) (append_mem_right ha) δ hδ]
  by_cases hm₁ : Disjoint (vfBall a₁ δ) (cBall0 (γ : Gamma M))
  · rw [Dist.ball_eq_zero_of_supportIn h₁ T hST a₁ _ δ hδ hm₁, zero_mul]
  · by_cases hm₂ : Disjoint (vfBall a₂ δ) (cBall0 (γ : Gamma M))
    · rw [Dist.ball_eq_zero_of_supportIn h₂ T hST a₂ _ δ hδ hm₂, mul_zero]
    · exfalso
      obtain ⟨x, hx1, hx2⟩ := Set.not_disjoint_iff.mp hm₁
      obtain ⟨y, hy1, hy2⟩ := Set.not_disjoint_iff.mp hm₂
      exact Set.disjoint_left.mp hmiss ((mem_vfBall_append a₁ x a₂ y δ).mpr ⟨hx1, hy1⟩)
        ((mem_cBall0_append x y _).mpr ⟨hx2, hy2⟩)

/-- **Lemma 5.14**: if `𝔡` has bounded support then `𝔡̂ = 𝔡_h` for a locally constant `h ∈ ifn^a_n`. -/
theorem lemma_5_14 (D : Dist S n) (hD : D.HasBoundedSupport) : (fourierDist D).IsFn := by
  obtain ⟨γ, hγ, hγS, hV⟩ := D.hasBoundedSupport_iff.mp hD
  exact ⟨fourierA D hγ hγS hV, fourierDist_eq_fourierA D hγ hγS hV⟩

/-- **Definition 5.17**: the convolution `𝔡₁ * 𝔡₂` when `𝔡₁` has bounded support. -/
noncomputable def conv (D₁ D₂ : Dist S n) (hD : D₁.HasBoundedSupport) : Dist S n :=
  convDist D₁ D₂ (D₁.hasBoundedSupport_iff.mp hD).choose_spec.1 (D₁.hasBoundedSupport_iff.mp hD).choose_spec.2.1
    (D₁.hasBoundedSupport_iff.mp hD).choose_spec.2.2

/-- `𝔡₁ * 𝔡₂` is computed in any box containing `supp 𝔡₁`. -/
theorem conv_eq (D₁ D₂ : Dist S n) (hD : D₁.HasBoundedSupport) {γ : VF M} (hγ : γ ≠ 0)
    (hγS : γ.val ∈ (S.C.base : Set M)) (hV : D₁.VanishOff γ) : conv D₁ D₂ hD = convDist D₁ D₂ hγ hγS hV :=
  convDist_congr D₁ D₂ _ _ _ _ _ _

/-- **Theorem 5.19**: if `𝔡₁` has bounded support, `𝓕(𝔡₁ * 𝔡₂) = 𝔡̂₁ 𝔡̂₂`. The product is defined since `𝔡̂₁ = 𝔡_h` with
`h ∈ ifn^a_n` (Lemma 5.14). -/
theorem theorem_5_19 (D₁ D₂ : Dist S n) (hD : D₁.HasBoundedSupport) :
    fourierDist (conv D₁ D₂ hD) = (fourierDist D₁).mul (fourierDist D₂) (lemma_5_14 D₁ hD) := by
  obtain ⟨γ, hγ, hγS, hV⟩ := D₁.hasBoundedSupport_iff.mp hD
  rw [conv_eq D₁ D₂ hD hγ hγS hV, Dist.mul_eq _ _ (fourierA D₁ hγ hγS hV) (fourierDist_eq_fourierA D₁ hγ hγS hV)]
  refine Dist.ext_funct fun T hST f => ?_
  obtain ⟨sd⟩ := exists_sdata f
  have hs := Dist.suppIn_box sd.supp
  rw [funct_fourierDist, AlmostInt.funct_prod _ _ T hST f sd.e₁ sd.he₁0 sd.he₁ hs, fourierA_on, funct_fourierDist]
  have h := conv_lrHT D₁ hγ hγS D₂ hV T hST sd.e₁ sd.he₁0 sd.he₁ f
  rw [mulIFn_cBox_of_supp f sd.e₁ sd.he₁0 sd.he₁ hs] at h
  exact h

end Dist

end FourierSection5.Bdd
