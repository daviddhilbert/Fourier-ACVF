import FourierSection5.BoundedLemma56Cases

/-!
# Section 5 over `KRC^⋄`: statements of the paper's text that close the gaps found by the audit

* `Dist.funct_smul`, `Dist.functL`: the functional `𝔡'` is `KCC`-linear (Definition 5.5).
* `regDist_eq_ofIFn`: the regular distribution of `g ∈ 𝒮_n` is that of `g` as an almost integrable function.
* `Dist.lemma_5_13_essential_iff`: the second assertion of Lemma 5.13 in both directions.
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

section Linear

variable {T : Setting M} {n : ℕ}

theorem ConstAt.kccSmul {r : VF M} {f : IFn T n} (hf : ConstAt r f) (c : KCC T) : ConstAt r (c • f) :=
  fun U hTU x x' hx hx' hxx => by
    rw [ifnBc_kccSmul, valAt_kccSmul, valAt_kccSmul, hf U hTU x x' hx hx' hxx]

end Linear

/-- **The functional is `KCC`-linear** (Definition 5.5: `𝔡'` is a linear functional). -/
theorem Dist.funct_smul {S : Setting M} {n : ℕ} (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c : KCC T) (f : IFn T n) : D.funct T hST (c • f) = c * D.funct T hST f := by
  obtain ⟨sf⟩ := exists_sdata f
  have hs := Dist.suppIn_box sf.supp
  rw [D.funct_eq T hST (c • f) sf.r sf.e₁ sf.hr0 sf.he₁0 sf.hr sf.he₁
      (fun x hx => by rw [valueKCC_kccSmul, hs x hx, mul_zero]) (sf.const.kccSmul c),
    D.funct_eq T hST f sf.r sf.e₁ sf.hr0 sf.he₁0 sf.hr sf.he₁ hs sf.const]
  unfold Dist.phi
  rw [mulIFn_kccSmul_left, integralIFn_smul]
  ring

/-- **The functional `𝔡'` over `T` as a `KCC_T`-linear map** `𝒮_n(T) → KCC_T`. -/
def Dist.functL {S : Setting M} {n : ℕ} (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) :
    IFn T n →ₗ[KCC T] KCC T where
  toFun := D.funct T hST
  map_add' := D.funct_add T hST
  map_smul' c f := by rw [D.funct_smul]; rfl

/-- **`𝔡_g = 𝔡_{g}` as an almost integrable function**: the regular distribution of `g ∈ 𝒮_n` (`regDist`) is the
regular distribution of `g` seen in `ifn^a_n` (`AlmostInt.ofIFn`). -/
theorem regDist_eq_ofIFn {S : Setting M} {n : ℕ} (g : IFn S n) : regDist g = (AlmostInt.ofIFn g).dist := by
  refine Dist.ext_val fun T hST a ha c hc hcT e he heT hae hce => ?_
  rw [val_regDist g T hST a ha c hc hcT e he heT hae, AlmostInt.val_dist _ T hST a ha c hc hcT e he heT hae]
  congr 1
  show _ = mulIFn T n (ifnBc _ (mulIFn _ n (ifnBc (base_subset_ext0 S _) g) (cBox _ _ _ (e_mem_sbox S _))))
    (indBall T a c hc ha hcT)
  rw [ifnBc_mulIFn, ifnBc_ifnBc, ifnBc_cBox, mulIFn_comm (ifnBc _ g), mulIFn_assoc, mulIFn_comm (cBox _ _ _ _),
    mulIFn_indBall_cBox a c _ hc _ ha hcT _ (fun i => (hae i).trans (le_maxPt_right c e)) (le_maxPt_left c e),
    mulIFn_comm]

/-- **Lemma 5.13, second assertion, both directions**: `𝔡` has no essential point, the vanishing radius being a
definable `𝔬`-partition of `VFⁿ`, if and only if `𝔡 = 0`. -/
theorem Dist.lemma_5_13_essential_iff {S : Setting M} {n : ℕ} (D : Dist S n) :
    (∃ p : (Fin n → VF M) → Gamma M, (S.C.base : Set M).Definable LRV (vfGammaGraph Set.univ p) ∧
      IsOpenDiscPartition Set.univ p ∧
      ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (x : Fin n → VF M)
        (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ),
          p x ≤ δ → D.ball T hST x hx δ hδ = 0) ↔ D = regDist 0 := by
  constructor
  · rintro ⟨p, hdef, hpart, h⟩
    exact Dist.lemma_5_13_essential p hdef hpart h
  · rintro rfl
    obtain ⟨u, hu0, huS, -⟩ := S.exists_point_pos
    exact ⟨fun _ => finiteValue u hu0, constGraph_definable (S.finiteValue_named_of_mem u hu0 huS),
      fun _ _ _ _ _ => rfl, fun T hST x hx δ hδ _ => Dist.ball_regDist_zero T hST x hx δ hδ⟩

/-! ### Lemma 5.6 on a closed bounded definable set -/

/-- **Lemma 6.5 on a closed bounded set inside `V`**: the `𝔬`-partition of the stabilization data is bounded above on
every closed bounded subset `A ⊆ V` definable over `T`, by the value of a point of `T` finer than the box. -/
theorem Dist.Stab.exists_bound {S : Setting M} {n : ℕ} {D : Dist S n} (K : D.Stab) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (A : Set (Fin n → VF M))
    (hAdef : (T.C.base : Set M).Definable LRV (vfValues '' A)) (hAcl : IsClosed A) (hAV : A ⊆ K.V)
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hAe : ∀ x ∈ A, InBox e x) :
    ∃ c : VF M, c ≠ 0 ∧ c.val ∈ (T.C.base : Set M) ∧ Valued.v c ≤ Valued.v e ∧
      ∀ x ∈ A, (K.p x).val ≤ vfValue c := by
  have hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph A K.p) := by
    rw [vfGammaGraph_restrict]
    have h1 : (T.C.base : Set M).Definable LRV (vfGammaGraph Set.univ K.p ∩ {z | z ∘ Sum.inl ∈ vfValues '' K.V}) := by
      rw [← vfGammaGraph_restrict]; exact K.p_def.mono hST
    have h2 := h1.inter (hAdef.preimage_comp Sum.inl)
    convert h2 using 1
    ext z
    constructor
    · rintro ⟨hz, hzA⟩
      refine ⟨⟨hz, ?_⟩, hzA⟩
      obtain ⟨x, hx, hxz⟩ := hzA
      exact ⟨x, hAV hx, hxz⟩
    · rintro ⟨⟨hz, -⟩, hzA⟩
      exact ⟨hz, hzA⟩
  have hpart : IsOpenDiscPartition A K.p := fun a ha x hx hxa => K.p_part a (hAV ha) x (hAV hx) hxa
  rcases A.eq_empty_or_nonempty with hA0 | hne
  · exact ⟨e, he, heT, le_rfl, fun x hx => by rw [hA0] at hx; exact hx.elim⟩
  have hbdd := (lemma_2_53_vf T.C.model00 T.hc T.C.uncountable T.C.saturated modelValued_compatible A hAdef hAcl
    ⟨finiteValue e he, fun x hx i => by rw [finiteValue_val, vle_iff]; exact hAe x hx i⟩ K.p hpart hdef).2
  obtain ⟨β, hβ, hpβ⟩ := exists_named_bound T.C.model00 T.hc hdef hne hbdd
  obtain ⟨r, hr0, hrT, -, hlt⟩ := T.exists_point_above β hβ
  refine ⟨minPt r e, minPt_ne_zero hr0 he, minPt_mem hrT heT, minPt_le_right r e, fun x hx => ?_⟩
  have h1 : (K.p x).val ≤ β.val := hpβ x hx
  have h2 : vfValue r ≤ vfValue (minPt r e) := (vle_iff _ _).mpr (minPt_le_left r e)
  exact h1.trans (hlt.le.trans h2)

/-- **Lemma 5.6 on a closed bounded definable set** (in particular on a bounded clopen definable `U ⊆ V`): for a
closed subset `A ⊆ V` definable over `T` and contained in the box `|x| ≤ |e|`, there is a radius `v(c)`, `c` a point of
`T`, such that the density `f = 𝐨_{v(c)}^{-n} 𝔡(·, v(c))` (on `A` it is the function `f(x) = 𝐨_γ^{-n} 𝔡(x, γ)`,
`γ ≥ p(x)`, of `Dist.Stab.density_eq`) satisfies `𝔡'(φ) = ∫ φ f` for every `φ ∈ 𝒮_n(T)` that vanishes outside `A`;
for `φ = 𝟙_U` this is `𝔡(𝟙_U) = ∫_U f`. -/
theorem Dist.Stab.lemma_5_6_closed {S : Setting M} {n : ℕ} {D : Dist S n} (K : D.Stab) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (A : Set (Fin n → VF M))
    (hAdef : (T.C.base : Set M).Definable LRV (vfValues '' A)) (hAcl : IsClosed A) (hAV : A ⊆ K.V)
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hAe : ∀ x ∈ A, InBox e x) :
    ∃ (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)), Valued.v c ≤ Valued.v e ∧
      (∀ x ∈ A, (K.p x).val ≤ vfValue c) ∧
      ∀ φ : IFn T n, (∀ x, valueKCC φ x ≠ 0 → x ∈ A) →
        D.funct T hST φ = integralIFn T n (mulIFn T n φ
          (toKCC T (cPow T n c hc hcT) • ifnBc (sce_le hST hcT heT) (D.fam c e hc he))) := by
  obtain ⟨c, hc, hcT, hce, hpc⟩ := K.exists_bound T hST A hAdef hAcl hAV e he heT hAe
  refine ⟨c, hc, hcT, hce, hpc, fun φ hφ => K.lemma_5_6 T hST φ c hc hcT e he heT hce (fun x hx => ?_)
    (fun x hx => ⟨hAV (hφ x hx), hpc x (hφ x hx)⟩)⟩
  by_contra h
  exact hx (hAe x (hφ x h))

/-! ### Essential points (Definition 5.11) -/

section Essential

variable {S : Setting M} {n : ℕ}

/-- **`𝔡` vanishes at `a` relative to a base `T ⊇ S`** (a variant of Definition 5.11; `a` need not be a point of `T`):
there is a radius `γ` definable over `T` such that `𝔡(a', γ') = 0` for every `a' ∈ 𝔬(a, γ)` and every `γ' ≥ γ` (over
every base `T' ⊇ T` containing `a'` and `γ'`). The paper's notion is `Dist.VanishesNear`, with `γ` definable over
`S⟨a⟩` and the equalities over every base containing `S`; no lemma relates the two. -/
def Dist.VanishesAt (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M) : Prop :=
  ∃ γ : Gamma M, Bounded.GammaNamed (T.C.base : Set M) γ ∧
    ∀ (T' : Setting M) (hTT' : (T.C.base : Set M) ⊆ T'.C.base) (a' : Fin n → VF M)
      (ha' : ∀ i, (a' i).val ∈ (T'.C.base : Set M)) (δ : Gamma M) (hδ : Bounded.GammaNamed (T'.C.base : Set M) δ),
        a' ∈ vfBall a γ → γ ≤ δ → D.ball T' (hST.trans hTT') a' ha' δ hδ = 0

/-- **An essential point** of `𝔡` (Definition 5.11): a point at which `𝔡` does not vanish. -/
def Dist.IsEssential (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M) : Prop :=
  ¬ D.VanishesAt T hST a

/-- **The consequence stated in Definition 5.11**: if `𝔡(a', γ') = 0` for all `a' ∈ 𝔬(a, γ)` and `γ' ≥ γ`, then
`𝔡(f) = 0` for every `f ∈ 𝒮_n(T)` with `supp f ⊆ 𝔬(a, γ)`. -/
theorem Dist.funct_eq_zero_of_vanish (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (γ : Gamma M) (hγ : Bounded.GammaNamed (T.C.base : Set M) γ)
    (hV : ∀ (T' : Setting M) (hTT' : (T.C.base : Set M) ⊆ T'.C.base) (a' : Fin n → VF M)
      (ha' : ∀ i, (a' i).val ∈ (T'.C.base : Set M)) (δ : Gamma M) (hδ : Bounded.GammaNamed (T'.C.base : Set M) δ),
        a' ∈ vfBall a γ → γ ≤ δ → D.ball T' (hST.trans hTT') a' ha' δ hδ = 0)
    (f : IFn T n) (hf : ∀ x, valueKCC f x ≠ 0 → x ∈ vfBall a γ) : D.funct T hST f = 0 := by
  obtain ⟨sf⟩ := exists_sdata f
  obtain ⟨r₀, hr₀, hr₀T, -, hγr₀⟩ := T.exists_point_above γ hγ
  set r := minPt sf.r r₀ with hr
  have hr0 : r ≠ 0 := minPt_ne_zero sf.hr0 hr₀
  have hrT : r.val ∈ (T.C.base : Set M) := minPt_mem sf.hr hr₀T
  set e := maxPt sf.e₁ r with he
  have he0 : e ≠ 0 := maxPt_ne_zero sf.he₁0 hr0
  have heT : e.val ∈ (T.C.base : Set M) := maxPt_mem sf.he₁ hrT
  have hs : ∀ x, ¬ InBox e x → valueKCC f x = 0 := fun x hx =>
    Dist.suppIn_box sf.supp x (fun h => hx fun i => (h i).trans (le_maxPt_left _ _))
  rw [D.funct_eq T hST f r e hr0 he0 hrT heT hs (sf.const.mono (minPt_le_left _ _))]
  unfold Dist.phi
  have hz : mulIFn T n f (ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he0)) = 0 := by
    refine ifn_ext fun x => ?_
    rw [valueKCC_mulIFn, valueKCC_zero']
    by_cases hfx : valueKCC f x = 0
    · rw [hfx, zero_mul]
    have hxB := hf x hfx
    have hxe : InBox e x := by_contra fun h => hfx (hs x h)
    have h₀ := base_subset_ext0 T x
    have hx := coord_mem_ext0 (S := T) x
    have hST' : (S.C.base : Set M) ⊆ (ext0 T x).C.base := hST.trans h₀
    have hval : valueKCC (ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he0)) x =
        D.val (ext0 T x) hST' x hx r hr0 (h₀ hrT) e he0 (h₀ heT) := by
      rw [valueKCC_eq_valAt, ifnBc_ifnBc]; rfl
    have hδ := (ext0 T x).finiteValue_named_of_mem r hr0 (h₀ hrT)
    rw [hval, ← D.ball_eq_val (ext0 T x) hST' x hx r hr0 (h₀ hrT) e he0 (h₀ heT) hxe (le_maxPt_right _ _) hδ,
      hV (ext0 T x) h₀ x hx _ hδ hxB ?_, mul_zero]
    show γ.val ≤ (finiteValue r hr0).val
    rw [finiteValue_val]
    exact hγr₀.le.trans ((vle_iff _ _).mpr (minPt_le_right _ _))
  rw [hz, map_zero, mul_zero]

/-- **The inclusion of supports in Definition 5.16**: if `𝔡₁` vanishes at `a₁` then `𝔡₁ ⊗ 𝔡₂` vanishes at
`(a₁, a₂)`; so `supp(𝔡₁ ⊗ 𝔡₂) ⊆ supp 𝔡₁ × supp 𝔡₂` (with `tensor_vanishesAt_right`). -/
theorem Dist.tensor_vanishesAt_left {n₁ n₂ : ℕ} (D₁ : Dist S n₁) (D₂ : Dist S n₂) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (a₁ : Fin n₁ → VF M) (a₂ : Fin n₂ → VF M)
    (h : D₁.VanishesAt T hST a₁) : (tensorDist D₁ D₂).VanishesAt T hST (Fin.append a₁ a₂) := by
  obtain ⟨γ, hγ, hV⟩ := h
  refine ⟨γ, hγ, fun T' hTT' a' ha' δ hδ hmem hle => ?_⟩
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = a' := ⟨_, _, append_split a'⟩
  rw [show ha' = append_mem_base (append_mem_left ha') (append_mem_right ha') from rfl,
    Dist.ball_tensorDist D₁ D₂ T' _ x y (append_mem_left ha') (append_mem_right ha') δ hδ,
    hV T' hTT' x _ δ hδ ((mem_vfBall_append a₁ x a₂ y γ).mp hmem).1 hle, zero_mul]

theorem Dist.tensor_vanishesAt_right {n₁ n₂ : ℕ} (D₁ : Dist S n₁) (D₂ : Dist S n₂) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (a₁ : Fin n₁ → VF M) (a₂ : Fin n₂ → VF M)
    (h : D₂.VanishesAt T hST a₂) : (tensorDist D₁ D₂).VanishesAt T hST (Fin.append a₁ a₂) := by
  obtain ⟨γ, hγ, hV⟩ := h
  refine ⟨γ, hγ, fun T' hTT' a' ha' δ hδ hmem hle => ?_⟩
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = a' := ⟨_, _, append_split a'⟩
  rw [show ha' = append_mem_base (append_mem_left ha') (append_mem_right ha') from rfl,
    Dist.ball_tensorDist D₁ D₂ T' _ x y (append_mem_left ha') (append_mem_right ha') δ hδ,
    hV T' hTT' y _ δ hδ ((mem_vfBall_append a₁ x a₂ y γ).mp hmem).2 hle, mul_zero]

/-- **`supp(𝔡₁ ⊗ 𝔡₂) ⊆ supp 𝔡₁ × supp 𝔡₂`** (Definition 5.16): an essential point of `𝔡₁ ⊗ 𝔡₂` has essential
components. -/
theorem Dist.isEssential_tensor {n₁ n₂ : ℕ} (D₁ : Dist S n₁) (D₂ : Dist S n₂) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (a₁ : Fin n₁ → VF M) (a₂ : Fin n₂ → VF M)
    (h : (tensorDist D₁ D₂).IsEssential T hST (Fin.append a₁ a₂)) :
    D₁.IsEssential T hST a₁ ∧ D₂.IsEssential T hST a₂ :=
  ⟨fun h₁ => h (D₁.tensor_vanishesAt_left D₂ T hST a₁ a₂ h₁),
    fun h₂ => h (D₁.tensor_vanishesAt_right D₂ T hST a₁ a₂ h₂)⟩

end Essential

/-- **The radius of constancy of `h` in Lemma 5.14** (`ι_h(a) = β_a` in the proof): for `𝔡` supported in the box
`|x| ≤ |γ|`, the function `h` with `𝔡̂ = 𝔡_h` is constant on every polydisc `𝔬(b, -v(γ))`, that is, `h(b) = h(b')`
whenever `v(bᵢ - b'ᵢ) > -v(γ)` for all `i`; since `β_b ≥ -v(γ)`, it is constant on `𝔬(b, β_b)`. -/
theorem fourierA_const {S : Setting M} {n : ℕ} (D : Dist S n) {γ : VF M} (hγ : γ ≠ 0)
    (hγS : γ.val ∈ (S.C.base : Set M)) (hD : D.VanishOff γ) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (E : VF M) (hE : E ≠ 0) (hET : E.val ∈ (T.C.base : Set M)) (b b' : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (hb' : ∀ i, (b' i).val ∈ (T.C.base : Set M))
    (hbE : InBox E b) (hb'E : InBox E b') (hbb : ∀ i, Valued.v (b i - b' i) * Valued.v γ < 1) :
    valAt ((fourierA D hγ hγS hD).on T hST E hE hET) b hb =
      valAt ((fourierA D hγ hγS hD).on T hST E hE hET) b' hb' := by
  rw [fourierA_on, lrHT, valAt_mulIFn, valAt_mulIFn, valAt_cBox_mem _ _ _ _ _ hbE, valAt_cBox_mem _ _ _ _ _ hb'E,
    one_mul, one_mul, valAt_fourier_lrFunT D hγ hγS hD T hST E hE hET b hb hbE,
    valAt_fourier_lrFunT D hγ hγS hD T hST E hE hET b' hb' hb'E,
    twistIFn_eq_of_supp _ γ (fun x hx => valueKCC_cBox_not_mem _ _ _ _ hx) b b' hb hb' hbb]

/-! ### The second display of Definition 5.15 -/

section ProdDisplay

variable {T : Setting M} {n : ℕ}

theorem reflIFn_indBall_zero (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) :
    reflIFn T n (indBall T 0 r hr (fun _ => T.zero_mem_base) hrT) = indBall T 0 r hr (fun _ => T.zero_mem_base) hrT := by
  rw [reflIFn_indBall]
  congr 1
  exact neg_zero

/-- **The averaging formula against a function constant at radius `|r|`**: `∫ k g = 𝐜ⁿ_{-v(r)} ∫ k (g * 𝟙_{𝔬(0, v(r))})`,
that is, `∫ k(x) g(x) dx = 𝐨^{-n}_{v(r)} ∫ k(x) ∫_{𝔬(x, v(r))} g`. -/
theorem integral_mul_averaging (k g : IFn T n) (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (hk : ConstAt r k) :
    integralIFn T n (mulIFn T n k g) = toKCC T (cPow T n r hr hrT) *
      integralIFn T n (mulIFn T n k (convIFn T n g (indBall T 0 r hr (fun _ => T.zero_mem_base) hrT))) := by
  rw [integral_mul_conv, reflIFn_indBall_zero, convIFn_indBall_of_constAt k r hr hrT hk, mulIFn_kccSmul_left,
    integralIFn_smul, ← mul_assoc, ← map_mul, mul_comm (cPow T n r hr hrT), oPow'_mul_cPow, map_one, one_mul]

end ProdDisplay

/-- The member `𝔡_{r,e}` of a distribution is constant at radius `|r|` when `|r| ≤ |e|`. -/
theorem Dist.constAt_fam {S : Setting M} {n : ℕ} (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (r e : VF M) (hr : r ≠ 0) (he : e ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (hre : Valued.v r ≤ Valued.v e) : ConstAt r (ifnBc (sce_le hST hrT heT) (D.fam r e hr he)) := by
  intro U hTU x x' hx hx' hxx
  have key : ∀ y y' : Fin n → VF M, (∀ i, Valued.v (y i - y' i) < Valued.v r) → InBox e y → InBox e y' :=
    fun y y' hyy hy i => by
      have e1 : y' i = y i - (y i - y' i) := by ring
      rw [e1]; exact (Valuation.map_sub _ _ _).trans (max_le (hy i) ((hyy i).le.trans hre))
  rw [ifnBc_ifnBc]
  by_cases hxe : InBox e x
  · exact D.inv U (hST.trans hTU) r e hr he (hTU hrT) (hTU heT) x x' hx hx' hxe (key x x' hxx hxe) hxx
  · have hx'e : ¬ InBox e x' := fun h => hxe (key x' x (fun i => by rw [Valuation.map_sub_swap]; exact hxx i) h)
    rw [valAt, valAt, valueKCC_ifnBc, valueKCC_ifnBc, D.vanish r e hr he x hxe, D.vanish r e hr he x' hx'e, map_zero,
      map_zero, map_zero, map_zero]

/-- **The second display of Definition 5.15**: for `f` supported in the box `|x| ≤ |e|`, constant at radius `β = v(r)`
with `f h` also constant at radius `β`, and `|r| ≤ |e| ≤ |E|`,
`(h 𝔡)(f) = ∫ 𝐨^{-2n}_β f(x) 𝔡(x, β) ∫_{𝔬(x, β)} h`, the inner integral being `(h_E * 𝟙_{𝔬(0, β)})(x)`. -/
theorem AlmostInt.funct_prod_averaged {S : Setting M} {n : ℕ} (h : AlmostInt S n) (D : Dist S n) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) (r e E : VF M) (hr : r ≠ 0) (he : e ≠ 0) (hE : E ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M))
    (hs : ∀ x, ¬ InBox e x → valueKCC f x = 0) (hre : Valued.v r ≤ Valued.v e) (heE : Valued.v e ≤ Valued.v E)
    (hcf : ConstAt r f) (hcfh : ConstAt r (mulIFn T n f (h.on T hST E hE hET))) :
    (h.prod D).funct T hST f = toKCC T (cPow T n r hr hrT) * toKCC T (cPow T n r hr hrT) *
      integralIFn T n (mulIFn T n (mulIFn T n f (ifnBc (sce_le hST hrT heT) (D.fam r e hr he)))
        (convIFn T n (h.on T hST E hE hET) (indBall T 0 r hr (fun _ => T.zero_mem_base) hrT))) := by
  have hsE : ∀ x, ¬ InBox E x → valueKCC f x = 0 := fun x hx => hs x (fun h' => hx fun i => (h' i).trans heE)
  rw [h.funct_prod D T hST f E hE hET hsE, D.funct_eq T hST _ r e hr he hrT heT
      (fun x hx => by rw [valueKCC_mulIFn, hs x hx, zero_mul]) hcfh]
  unfold Dist.phi
  rw [mulIFn_assoc, mulIFn_comm (h.on T hST E hE hET), ← mulIFn_assoc,
    integral_mul_averaging _ _ r hr hrT (hcf.mul (D.constAt_fam T hST r e hr he hrT heT hre)), mul_assoc]

/-! ### The second sentence of Corollary 5.4 -/

section AlmostDensity

variable {S : Setting M} {n : ℕ}

theorem v_lt_mul_inv {e u : VF M} (he : e ≠ 0) (hu : u ≠ 0) (hu1 : Valued.v u < 1) :
    Valued.v e < Valued.v (e * u⁻¹) := by
  have hpos : 0 < Valued.v e := (Valuation.pos_iff _).mpr he
  have hupos : 0 < Valued.v u := (Valuation.pos_iff _).mpr hu
  rw [map_mul, map_inv₀]
  have h1 : 1 < (Valued.v u)⁻¹ := one_lt_inv₀ hupos |>.mpr hu1
  calc Valued.v e = Valued.v e * 1 := (mul_one _).symm
    _ < Valued.v e * (Valued.v u)⁻¹ := mul_lt_mul_of_pos_left h1 hpos

/-- An `𝔬`-partition `p` of `VFⁿ` with `p(0) ≥ v(c)` satisfies `p ≥ v(c)` on `𝔬(0, v(c))`: otherwise `𝔬(x, p(x))`
contains `0`. -/
theorem partition_ge_on_ball {p : (Fin n → VF M) → Gamma M} (hpart : IsOpenDiscPartition Set.univ p)
    (rad : (Fin n → VF M) → VF M) (hrad0 : ∀ x, rad x ≠ 0) (hrad : ∀ x, finiteValue (rad x) (hrad0 x) = p x)
    {c : VF M} (hc0 : Valued.v (rad 0) ≤ Valued.v c) {x : Fin n → VF M} (hx : x ∈ ballV 0 c) :
    Valued.v (rad x) ≤ Valued.v c := by
  by_contra hlt
  push Not at hlt
  have h0 : (0 : Fin n → VF M) ∈ vfBall x (p x) := by
    rw [← hrad x, mem_vfBall_fv]
    intro i
    rw [Valuation.map_sub_swap]
    exact lt_trans (by simpa using hx i) hlt
  have hp := hpart x (Set.mem_univ _) 0 (Set.mem_univ _) h0
  rw [← hrad 0, ← hrad x] at hp
  have := (finiteValue_eq_iff _ _ _ _).mp hp
  exact absurd (this ▸ hc0) (not_le.mpr hlt)

end AlmostDensity

/-! ### The density of a global `𝔬`-partition is almost integrable (Corollary 5.4, second sentence) -/

section GlobalDensity

variable {S : Setting M} {n : ℕ} (D : Dist S n) (p : (Fin n → VF M) → Gamma M)
  (hdef : (S.C.base : Set M).Definable LRV (vfGammaGraph Set.univ p)) (hpart : IsOpenDiscPartition Set.univ p)
  (rad : (Fin n → VF M) → VF M) (hrad0 : ∀ x, rad x ≠ 0) (hradS : ∀ x, (rad x).val ∈ ((ext0 S x).C.base : Set M))
  (hrad : ∀ x, finiteValue (rad x) (hrad0 x) = p x)

/-- The fixed point `u` of the base with `|u| < 1`. -/
def uPt (S : Setting M) : VF M := (S.exists_point_pos).choose

theorem uPt_ne (S : Setting M) : uPt S ≠ 0 := (S.exists_point_pos).choose_spec.1
theorem uPt_mem (S : Setting M) : (uPt S).val ∈ (S.C.base : Set M) := (S.exists_point_pos).choose_spec.2.1
theorem uPt_lt (S : Setting M) : Valued.v (uPt S) < 1 := (S.exists_point_pos).choose_spec.2.2

/-- The radius point `c'_e = max(ρ(0), e u⁻¹)` of the polydisc `𝔬(0, v(c'_e)) ⊇ 𝔠(0, v(e))`. -/
def cPt (e : VF M) : VF M := maxPt (rad 0) (e * (uPt S)⁻¹)

include hradS in
theorem rad_mem_of {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) : (rad x).val ∈ (T.C.base : Set M) :=
  reduce_extendVF_le S T x hST hx (hradS x)

include hrad0 in
theorem cPt_ne (e : VF M) (he : e ≠ 0) : cPt (S := S) rad e ≠ 0 :=
  maxPt_ne_zero (hrad0 0) (mul_ne_zero he (inv_ne_zero (uPt_ne S)))

include hradS in
theorem cPt_mem {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (e : VF M) (heT : e.val ∈ (T.C.base : Set M)) :
    (cPt (S := S) rad e).val ∈ (T.C.base : Set M) :=
  maxPt_mem (rad_mem_of rad hradS hST 0 (fun _ => T.zero_mem_base))
    (FourierSection2.Bounded.vf_mul_mem heT (base_inv (hST (uPt_mem S))))

theorem mem_ballV_cPt (e : VF M) (he : e ≠ 0) {x : Fin n → VF M} (hx : InBox e x) : x ∈ ballV 0 (cPt (S := S) rad e) :=
  fun i => by
    simp only [Pi.zero_apply, sub_zero]
    exact lt_of_le_of_lt (hx i) (lt_of_lt_of_le (v_lt_mul_inv he (uPt_ne S) (uPt_lt S)) (le_maxPt_right _ _))

theorem inBox_cPt (e : VF M) {x : Fin n → VF M} (hx : x ∈ ballV 0 (cPt (S := S) rad e)) : InBox (cPt (S := S) rad e) x :=
  fun i => by simpa using (hx i).le

include hdef hpart hrad hradS in
/-- The data of Corollary 5.4 on the polydisc `𝔬(0, v(c'_e))`, over a base `T` containing `e`. -/
def gVPart (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) : VPart T n :=
  have hc := cPt_ne rad hrad0 e he
  have hcT := cPt_mem rad hradS hST e heT
  VPart.ofPartition T 0 (fun _ => T.zero_mem_base) (cPt rad e) hc hcT (cPt rad e) hc hcT
    (fun i => by simp) le_rfl p
    (graph_restrict_definable (hdef.mono hST)
      (by rw [ballV_eq 0 hc]; exact vfBall_definable 0 (fun _ => T.zero_mem_base) (T.finiteValue_named_of_mem _ hc hcT)))
    (fun a _ x _ h => hpart a (Set.mem_univ _) x (Set.mem_univ _) h) rad hrad0
    (fun x => rad_mem_of rad hradS (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 (S := T) x))
    (fun x _ => hrad x)
    (fun x hx => partition_ge_on_ball hpart rad hrad0 hrad (le_maxPt_left _ _) hx)

include hdef hpart hrad hradS in
/-- The piece of the density on the box `𝔠(0, v(e))`: the density of Corollary 5.4 on `𝔬(0, v(c'_e))`, cut to the box. -/
def gPiece (e : VF M) (he : e ≠ 0) : IFn (sbox S e) n :=
  mulIFn _ n ((gVPart p hdef hpart rad hrad0 hradS hrad (sbox S e) (base_subset_ext0 S _) e he (e_mem_sbox S e)).dens D
    (base_subset_ext0 S _)) (cBox _ e he (e_mem_sbox S e))

theorem valAt_gPiece (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hxe : InBox e x) :
    valAt (ifnBc (sbox_le hST heT) (gPiece D p hdef hpart rad hrad0 hradS hrad e he)) x hx =
      toKCC T (cPow T n (rad x) (hrad0 x) (rad_mem_of rad hradS hST x hx)) *
        D.val T hST x hx (rad x) (hrad0 x) (rad_mem_of rad hradS hST x hx) (cPt rad e) (cPt_ne rad hrad0 e he)
          (cPt_mem rad hradS hST e heT) := by
  rw [gPiece, ifnBc_mulIFn, valAt_mulIFn, ifnBc_cBox, valAt_cBox_mem _ _ _ _ _ hxe, mul_one]
  exact VPart.valAt_G _ D (base_subset_ext0 S _) (sbox_le hST heT) x hx (mem_ballV_cPt rad e he hxe)

/-- **Corollary 5.4, second sentence**: for a definable `𝔬`-partition `p` of `VFⁿ` whose values are values of points
`ρ(x)` of `S⟨x⟩`, the function `b ↦ 𝐨^{-n}_{p(b)} 𝔡(b, p(b))` is almost integrable (`densA`, values `valAt_densA`). -/
def densA : AlmostInt S n where
  piece := gPiece D p hdef hpart rad hrad0 hradS hrad
  vanish e he x hx := by rw [gPiece, valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, mul_zero]
  compat T hST e e' he he' heT he'T x hx hb hb' := by
    rw [valAt_gPiece D p hdef hpart rad hrad0 hradS hrad T hST e he heT x hx hb,
      valAt_gPiece D p hdef hpart rad hrad0 hradS hrad T hST e' he' he'T x hx hb']
    congr 1
    exact D.val_indep T hST x hx _ _ _ _ _ _ rfl _ _ _ _ _ _ (inBox_cPt rad e (mem_ballV_cPt rad e he hb))
      (inBox_cPt rad e' (mem_ballV_cPt rad e' he' hb'))

/-- **The values of the density**: `densA(x) = 𝐨^{-n}_{p(x)} 𝔡(x, p(x))`, read in any box containing `x`. -/
theorem valAt_densA (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (E : VF M) (hE : E ≠ 0)
    (hET : E.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hxE : InBox E x) :
    valAt ((densA D p hdef hpart rad hrad0 hradS hrad).on T hST E hE hET) x hx =
      toKCC T (cPow T n (rad x) (hrad0 x) (rad_mem_of rad hradS hST x hx)) *
        D.val T hST x hx (rad x) (hrad0 x) (rad_mem_of rad hradS hST x hx) E hE hET := by
  show valAt (ifnBc (sbox_le hST hET) (gPiece D p hdef hpart rad hrad0 hradS hrad E hE)) x hx = _
  rw [valAt_gPiece D p hdef hpart rad hrad0 hradS hrad T hST E hE hET x hx hxE]
  congr 1
  exact D.val_indep T hST x hx _ _ _ _ _ _ rfl _ _ _ _ _ _ (inBox_cPt rad E (mem_ballV_cPt rad E hE hxE)) hxE

end GlobalDensity

end FourierSection5.Bdd
