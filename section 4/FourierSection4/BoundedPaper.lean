import FourierSection4.BoundedKCCLinear
import FourierSection2.BoundedFieldGenerated

/-!
# Section 4 over `KRC^⋄`: the statements in the paper's wording

`Γ(S) = S.Gam` is the group of the radii definable over the field part of the base. The main theorems hold for every
setting; only Definition 4.5 with Lemma 4.8 (`iota_f`) and Lemma 4.9 (`lemma_4_9_gamma`, `lemma_4_9_form`) here, and
`prop_4_10_first_step` in `BoundedClosures`, assume a field-generated base (`[S.FieldGenerated]`), which the paper takes
as its standing hypothesis. Radii are elements of `Γ`, written
additively in the docstrings: `𝔬(a, γ) = vfBall a γ = {x : v(xᵢ - aᵢ) > γ}`, `𝔠(0, γ) = {x : v(xᵢ) ≥ γ}`.
The encodings (points standing for radii, the `d`-coordinate of representatives) are inside the definitions.

* **Definition 4.7**: `schwartzSpace` (support in a polydisc `𝔬(0, α)` and constancy on the polydiscs of radius
  `β`, `α, β ∈ Γ(S)`); `schwartzSpace_eq_univ`: in the bounded setting `𝒮_n = ifn(VFⁿ)`.
* **Theorem 4.6** `fourier_inversion_formula`, **Proposition 4.10** `fourier_mem_schwartz`,
  `fourier_vanishes_outside`, `fourier_constant_on_balls`, **Corollary 4.11** `fourierAutomorphism`,
  **Proposition 4.4** `convolution_formula`, **Corollary 4.12** `fourier_mul`, **Theorem 4.13**
  `plancherel_formula`.
* **Definition 4.5 and Lemma 4.8**: `iota_f`.
* **Lemma B** (Section 6): `GammaFamily` (a function on `VF^m × Γ^l`: a representative in which a point `c` with
  `v(c) = γ` stands for `γ`), `lemmaB`.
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
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

/-! ### Radii in `Γ` -/

section GammaRadii

variable {n : ℕ}

/-- Every `γ ∈ Γ` is the value of a point of `VF` (not necessarily of the base). -/
theorem exists_rep (γ : Gamma M) : ∃ e : VF M, ∃ he : e ≠ 0, finiteValue e he = γ := by
  obtain ⟨g, hg, hgv⟩ := SpecialTransformations.Section8.gamma_has_vf_representative γ
  exact ⟨g, hg, Subtype.ext hgv⟩

theorem finiteValue_inv' (e : VF M) (he : e ≠ 0) : finiteValue e⁻¹ (inv_ne_zero he) = (finiteValue e he)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Subtype.ext ?_)
  show Values.vfValueHom e⁻¹ * Values.vfValueHom e = Values.gammaValHom 1
  rw [← map_mul, inv_mul_cancel₀ he, map_one, map_one]

theorem mem_vfBall_iff {e : VF M} (he : e ≠ 0) (x y : Fin n → VF M) :
    y ∈ vfBall x (finiteValue e he) ↔ ∀ i, Valued.v (y i - x i) < Valued.v e :=
  forall_congr' fun i => vlt_iff e (y i - x i)

theorem mem_vfBall_zero_iff {e : VF M} (he : e ≠ 0) (x : Fin n → VF M) :
    x ∈ vfBall 0 (finiteValue e he) ↔ ∀ i, Valued.v (x i) < Valued.v e := by
  rw [mem_vfBall_iff]; simp only [Pi.zero_apply, sub_zero]

/-- The closed polydisc `𝔠(0, γ) = {x : v(xᵢ) ≥ γ}`. -/
def cBall0 (γ : Gamma M) : Set (Fin n → VF M) := {x | ∀ i, γ.val ≤ vfValue (x i)}

variable {S : Setting M}

/-- **`F` vanishes outside `𝔬(0, α)`.** -/
def VanishOutside (α : Gamma M) (F : S.Fun (1 + n)) : Prop :=
  ∀ (d : Fin 1 → VF M) (x : Fin n → VF M), x ∉ vfBall 0 α → Setting.Fun.value S F (Fin.append d x) = 0

/-- **`F` is constant on the polydiscs of radius `β`.** -/
def ConstOnBalls (β : Gamma M) (F : S.Fun (1 + n)) : Prop :=
  ∀ (d : Fin 1 → VF M) (x x' : Fin n → VF M), x' ∈ vfBall x β →
    Agr S.hc (Setting.Fun.value S F (Fin.append d x)) (Setting.Fun.value S F (Fin.append d x'))

theorem VanishOutside.xsupp {e : VF M} {he : e ≠ 0} {F : S.Fun (1 + n)} (h : VanishOutside (finiteValue e he) F) :
    XSupp e F :=
  fun d x hx => h d x (fun hmem => hx ((mem_vfBall_zero_iff he x).mp hmem))

theorem ConstOnBalls.xconst {e : VF M} {he : e ≠ 0} {F : S.Fun (1 + n)} (h : ConstOnBalls (finiteValue e he) F) :
    XConst e F :=
  fun d x x' hxx => h d x x' ((mem_vfBall_iff he x x').mpr fun i => by
    rw [Valuation.map_sub_swap]; exact hxx i)

/-- Radii in `Γ` give radius data (with points of `VF` of these values). -/
theorem exists_radiusData (F : S.Fun (1 + n)) (α β : Gamma M) (hs : VanishOutside α F) (hc : ConstOnBalls β F) :
    ∃ D : RadiusData F, finiteValue D.e₁ D.he₁0 = α ∧ finiteValue D.r D.hr0 = β := by
  obtain ⟨e, he, rfl⟩ := exists_rep α
  obtain ⟨r, hr, rfl⟩ := exists_rep β
  exact ⟨⟨e, r, he, hr, hs.xsupp, hc.xconst⟩, rfl, rfl⟩

end GammaRadii

/-! ### Definition 4.7: the Schwartz space -/

section Schwartz

variable (S : Setting M) (n : ℕ)

/-- **Definition 4.7 (Schwartz space)**: the functions of `ifn(VFⁿ)` with a representative that vanishes outside
a polydisc `𝔬(0, α)` and is constant on the polydiscs of radius `β`, for some `α, β ∈ Γ(S)`. -/
def schwartzSpace : Set (IFn S n) :=
  {f | ∃ F : IRep S n, Submodule.Quotient.mk F = f ∧
    ∃ α β : S.Gam, VanishOutside (α : Gamma M) F.1 ∧ ConstOnBalls (β : Gamma M) F.1}

/-- **In the bounded setting every integrable function is a Schwartz function**: `𝒮_n = ifn(VFⁿ)`. -/
theorem schwartzSpace_eq_univ : schwartzSpace S n = Set.univ := by
  refine Set.eq_univ_of_forall fun f => ?_
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  obtain ⟨D⟩ := exists_fourierData F.1
  obtain ⟨δ, hδn, -, hδ⟩ := irep_uniform_radius F.1
  refine ⟨F, rfl, S.valueOf D.e₁ D.he₁0 D.he₁, ⟨δ, S.gam_of_named hδn⟩, ?_, ?_⟩
  · intro d x hx
    exact D.supp d x (fun h => hx ((mem_vfBall_zero_iff D.he₁0 x).mpr h))
  · intro d x x' hx'
    exact (hδ d x' x (fun i => hx' i)).symm

variable {S n}

theorem mem_schwartzSpace (f : IFn S n) : f ∈ schwartzSpace S n := by
  rw [schwartzSpace_eq_univ]; trivial

end Schwartz

/-! ### The main theorems -/

section Main

variable {S : Setting M} {n : ℕ}

/-- **Theorem 4.6 (Fourier inversion formula)**: for `f ∈ 𝒮_n`, `𝓕𝓕f(-a) = f(a)` for every `a ∈ VFⁿ`,
that is, `𝓕𝓕f = f̌` with `f̌(a) = f(-a)`. -/
theorem fourier_inversion_formula (f : IFn S n) :
    fourierIFn S n (fourierIFn S n f) = reflIFn S n f :=
  fourier_inversion f

/-- **Proposition 4.10**: `𝒮_n` is closed under the Fourier transform. -/
theorem fourier_mem_schwartz (f : IFn S n) :
    fourierIFn S n f ∈ schwartzSpace S n :=
  mem_schwartzSpace _

/-- **Proposition 4.10, bounded support**: if `f` is constant on the polydiscs of radius `β`, then `f̂` vanishes
outside `𝔠(0, -β)`: `f̂(b) = 0` (in `KCC^⋄(S⟨b⟩)`) for every `b ∉ 𝔠(0, -β)`. -/
theorem fourier_vanishes_outside (F : IRep S n) (β : Gamma M) (hc : ConstOnBalls β F.1) (b : Fin n → VF M)
    (hb : b ∉ cBall0 β⁻¹) : valueKCC (fourierIFn S n (Submodule.Quotient.mk F)) b = 0 := by
  obtain ⟨r, hr, rfl⟩ := exists_rep β
  rw [valueKCC_fourierIFn, ifnBc_mk]
  have hb' : ∃ i, vfValue (b i) < (finiteValue r⁻¹ (inv_ne_zero hr)).val := by
    by_contra h
    push Not at h
    exact hb (fun i => by rw [← finiteValue_inv']; exact h i)
  obtain ⟨i₀, hi₀⟩ := hb'
  refine fourierAt_eq_zero (ext0 S b) (coord_mem_ext0 (S := S) b) (irepBc (base_subset_ext0 S b) F)
    (hc.xconst.funBc (base_subset_ext0 S b)) i₀ ?_
  have h := (vlt_iff (b i₀) r⁻¹).mp hi₀
  rw [map_inv₀] at h
  have hr' : 0 < Valued.v r := v_pos hr
  calc (1 : G) = (Valued.v r)⁻¹ * Valued.v r := (inv_mul_cancel₀ hr'.ne').symm
    _ < Valued.v (b i₀) * Valued.v r := mul_lt_mul_of_pos_right h hr'

/-- **Proposition 4.10, constancy**: if `f` vanishes outside `𝔬(0, α)`, then `f̂` is constant on the polydiscs of
radius `-α`: `f̂(b) = f̂(b')` for points `b, b'` of the base with `b' ∈ 𝔬(b, -α)`. -/
theorem fourier_constant_on_balls (F : IRep S n) (α : Gamma M) (hs : VanishOutside α F.1) {b b' : Fin n → VF M}
    (hb : ∀ i, (b i).val ∈ (S.C.base : Set M)) (hb' : ∀ i, (b' i).val ∈ (S.C.base : Set M))
    (hbb : b' ∈ vfBall b α⁻¹) :
    fourierAt S b hb (Submodule.Quotient.mk F) = fourierAt S b' hb' (Submodule.Quotient.mk F) := by
  obtain ⟨e, he, rfl⟩ := exists_rep α
  refine fourierAt_eq_of_close S hb hb' (fun i => ?_) F hs.xsupp
  have hbi := hbb i
  rw [← finiteValue_inv' e he] at hbi
  have h := (vlt_iff e⁻¹ (b' i - b i)).mp hbi
  rw [map_inv₀, Valuation.map_sub_swap] at h
  have he' : 0 < Valued.v e := v_pos he
  calc Valued.v (b i - b' i) * Valued.v e ≤ (Valued.v e)⁻¹ * Valued.v e :=
        mul_le_mul_of_nonneg_right h.le zero_le'
    _ = 1 := inv_mul_cancel₀ he'.ne'

variable (S n)

/-- **Corollary 4.11**: the restriction of `𝓕` to `𝒮_n` is a `KCC^⋄`-module automorphism. -/
def fourierAutomorphism : IFn S n ≃ₗ[KCC S] IFn S n := fourierEquiv S n

variable {S n}

/-- **Proposition 4.4 (convolution formula)**: `𝓕(f * g) = 𝓕(f) 𝓕(g)`. -/
theorem convolution_formula (f g : IFn S n) :
    fourierIFn S n (convIFn S n f g) = mulIFn S n (fourierIFn S n f) (fourierIFn S n g) :=
  fourierIFn_convIFn f g

/-- **Corollary 4.12**: for `f, g ∈ 𝒮_n`, `𝓕(f g) = 𝓕(f) * 𝓕(g)`. -/
theorem fourier_mul (f g : IFn S n) :
    fourierIFn S n (mulIFn S n f g) = convIFn S n (fourierIFn S n f) (fourierIFn S n g) :=
  fourierIFn_mulIFn f g

/-- **Theorem 4.13 (Plancherel formula)**: `∫ f g = ∫ f̂ (ǧ)^`. (The hypothesis `f, f̂, g ∈ ifn^b` holds for all
`f, g`.) -/
theorem plancherel_formula (f g : IFn S n) :
    integralIFn S n (mulIFn S n f g) =
      integralIFn S n (mulIFn S n (fourierIFn S n f) (fourierIFn S n (reflIFn S n g))) :=
  plancherel f g

/-- **The classical form of the Plancherel formula**: `∫ 𝓕(f) g = ∫ f 𝓕(g)`. -/
theorem plancherel_formula_classical (f g : IFn S n) :
    integralIFn S n (mulIFn S n (fourierIFn S n f) g) = integralIFn S n (mulIFn S n f (fourierIFn S n g)) :=
  plancherel_classical f g

end Main

/-! ### Definition 4.5 and Lemma 4.8 -/

/-- The inner value of `ι`: `max{v(e₁), v(r), 0}` (additively), i.e. the value of the point of least absolute value
among `e₁, r, 1`. -/
theorem gIn_eq_max {S : Setting M} {n : ℕ} {F : S.Fun (1 + n)} (D : RadiusData F) :
    D.gIn = max (finiteValue D.e₁ D.he₁0) (max (finiteValue D.r D.hr0) 1) := by
  have h1 : finiteValue D.e₁ D.he₁0 ≤ D.gIn :=
    (finiteValue_le_iff _ _ _ _).mpr (by rw [v_pIn]; exact iotaIn_le_e D)
  have h2 : finiteValue D.r D.hr0 ≤ D.gIn :=
    (finiteValue_le_iff _ _ _ _).mpr (by rw [v_pIn]; exact iotaIn_le_r D)
  have h3 : (1 : Gamma M) ≤ D.gIn := by
    rw [← finiteValue_one' one_ne_zero]
    exact (finiteValue_le_iff _ _ _ _).mpr (by rw [v_pIn, map_one]; exact iotaIn_le_one D)
  refine le_antisymm ?_ (max_le h1 (max_le h2 h3))
  have hv : Valued.v D.pIn = D.iotaIn := v_pIn D
  unfold RadiusData.iotaIn at hv
  rcases min_choice (Valued.v D.r) (min (Valued.v D.e₁) 1) with hr | hr
  · rw [hr] at hv
    have : D.gIn = finiteValue D.r D.hr0 := (finiteValue_eq_iff _ _ _ _).mpr hv
    rw [this]; exact le_max_of_le_right (le_max_left _ _)
  · rw [hr] at hv
    rcases min_choice (Valued.v D.e₁) 1 with he | he
    · rw [he] at hv
      have : D.gIn = finiteValue D.e₁ D.he₁0 := (finiteValue_eq_iff _ _ _ _).mpr hv
      rw [this]; exact le_max_left _ _
    · rw [he] at hv
      have : D.gIn = finiteValue (1 : VF M) one_ne_zero := (finiteValue_eq_iff _ _ _ _).mpr (by rw [hv, map_one])
      rw [this, finiteValue_one']; exact le_max_of_le_right (le_max_right _ _)

section Iota

variable {S : Setting M} [S.FieldGenerated] {n : ℕ}

/-- **Definition 4.5 and Lemma 4.8.** Let `F` vanish outside `𝔬(0, α)` and be constant on the polydiscs of radius
`β`, `α, β ∈ Γ(S)`. There is a function `ι_f : VFⁿ → Γ`, **definable over `S`**, which is an `𝔬`-partition of
`VFⁿ`, such that `F` is constant on `𝔬(a, ι_f(a))`, `ι_f(a) ≥ μ(a) = min {v(a₁), …, v(aₙ), 0}`, and
`ι_f(a) = max {α, β, 0}` for `a ∈ 𝔬(0, α)` and `ι_f(a) = v(a) = minᵢ v(aᵢ)` for `a ∉ 𝔬(0, α)`; and (**Lemma 4.8**) `ι_f(VFⁿ)` is bounded above by an element
of `Γ(S)`. -/
theorem iota_f (F : S.Fun (1 + n)) (α β : S.Gam) (hs : VanishOutside (α : Gamma M) F)
    (hc : ConstOnBalls (β : Gamma M) F) :
    ∃ ι : (Fin n → VF M) → Gamma M,
      (S.C.base : Set M).Definable LRV (vfGammaGraph Set.univ ι) ∧
      IsOpenDiscPartition Set.univ ι ∧
      (∀ (a : Fin n → VF M) (d : Fin 1 → VF M) (x x' : Fin n → VF M), x ∈ vfBall a (ι a) → x' ∈ vfBall a (ι a) →
        Agr S.hc (Setting.Fun.value S F (Fin.append d x)) (Setting.Fun.value S F (Fin.append d x'))) ∧
      (∀ a : Fin n → VF M, 1 ≤ ι a ∨ ∃ i, ∃ h : a i ≠ 0, finiteValue (a i) h ≤ ι a) ∧
      (∀ a ∈ vfBall (0 : Fin n → VF M) (α : Gamma M), ι a = max (α : Gamma M) (max (β : Gamma M) 1)) ∧
      (∀ a : Fin n → VF M, a ∉ vfBall 0 (α : Gamma M) →
        ∃ j, ∃ h : a j ≠ 0, ι a = finiteValue (a j) h ∧ ∀ i, (ι a).val ≤ vfValue (a i)) ∧
      ∃ γ : S.Gam, ∀ a, ι a ≤ (γ : Gamma M) := by
  obtain ⟨D, hDα, hDβ⟩ := exists_radiusData F (α : Gamma M) (β : Gamma M) hs hc
  have hα : Bounded.GammaNamed (S.C.base : Set M) (finiteValue D.e₁ D.he₁0) := by rw [hDα]; exact S.named α
  have hβ : Bounded.GammaNamed (S.C.base : Set M) (finiteValue D.r D.hr0) := by rw [hDβ]; exact S.named β
  have h1 : Bounded.GammaNamed (S.C.base : Set M) 1 := Bounded.gammaNamed_one S.hc _
  refine ⟨D.iotaG, iotaGraph_definable D hα hβ h1, iotaG_partition D, fun a d x x' hx hx' => iotaG_const D a x x' hx hx' d,
    fun a => ?_, fun a ha => ?_, fun a ha => ?_, ⟨⟨D.gIn, S.gam_of_named (gIn_named D hα hβ h1)⟩, fun a => lemma_4_8_gamma D a⟩⟩
  · have hle := iota_le_mu D a
    by_cases h : vmax a ≤ 1
    · left
      rw [max_eq_right h] at hle
      have h1' : finiteValue (1 : VF M) one_ne_zero ≤ D.iotaG a := by
        rw [RadiusData.iotaG, finiteValue_le_iff, v_iotaPt, map_one]; exact hle
      rwa [finiteValue_one'] at h1'
    · right
      push Not at h
      rw [max_eq_left h.le] at hle
      have hne : ∃ i, 1 < Valued.v (a i) := by
        by_contra hn
        push Not at hn
        exact absurd (Finset.sup_le (fun i _ => hn i) : vmax a ≤ 1) (not_le.mpr h)
      obtain ⟨i₁, -⟩ := hne
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ (fun i => Valued.v (a i))
      have hj' : vmax a = Valued.v (a j) := hj
      have hj0 : a j ≠ 0 := by
        intro h0; rw [hj', h0, map_zero] at h; exact absurd h (not_lt.mpr zero_le')
      refine ⟨j, hj0, ?_⟩
      rw [RadiusData.iotaG, finiteValue_le_iff, v_iotaPt, ← hj']; exact hle
  · have hin : ∀ i, Valued.v (a i) < Valued.v D.e₁ := by
      rw [← hDα] at ha; exact (mem_vfBall_zero_iff D.he₁0 a).mp ha
    have hιg : D.iotaG a = D.gIn :=
      (finiteValue_eq_iff _ _ _ _).mpr (by rw [v_iotaPt, v_pIn, RadiusData.iota, if_pos hin])
    rw [hιg, gIn_eq_max, hDα, hDβ]
  · have hout : ¬ ∀ i, Valued.v (a i) < Valued.v D.e₁ := fun h =>
      ha (by rw [← hDα]; exact (mem_vfBall_zero_iff D.he₁0 a).mpr h)
    obtain ⟨j, hj, hej⟩ := exists_vmax_attained hout
    have hj0 : a j ≠ 0 := by
      intro h0; rw [h0, map_zero] at hj; rw [← hj] at hej
      exact absurd hej (not_le.mpr (v_pos D.he₁0))
    have hιj : D.iotaG a = finiteValue (a j) hj0 :=
      (finiteValue_eq_iff _ _ _ _).mpr (by rw [v_iotaPt, iota_outside D a hout, hj])
    refine ⟨j, hj0, hιj, fun i => ?_⟩
    rw [hιj]
    exact (vle_iff (a j) (a i)).mpr (by rw [hj]; exact le_vmax a i)

end Iota

/-! ### Lemma 4.9 -/

section Lemma49

variable {S : Setting M} [S.FieldGenerated] {n : ℕ}

/-- **Lemma 4.9**: for `γ ∈ Γ(S)`, integrating against the constant `Γ`-valued form `γ` multiplies by `𝐣_γⁿ`
(`S.jj γ`, the class of the point with the form `γ`): `∫_{(VFⁿ, γ)} f = 𝐣_γⁿ ∫ f`. For `γ = v(a)`, `a` a point of
the base, `𝐣_{v(a)} = 𝐦_{v(a)}` is the Jacobian factor of the scaling by `a` (`lemma_4_9_point`). -/
theorem lemma_4_9_gamma (γ : S.Gam) (f : IFn S n) :
    integralIFn S n ((S.jj γ : KR S) ^ n • f) = (S.jj γ : KR S) ^ n • integralIFn S n f :=
  map_smul _ _ _

variable (S n) in
/-- **The integral with respect to the constant `Γ`-valued form `γ`** on `VFⁿ`: by the convention on volume forms,
the form multiplies the integrand by `𝐦_γⁿ` (`𝐦_γ = S.jj γ`), and the integral is then taken. -/
def integralForm (γ : S.Gam) : IFn S n →ₗ[KR S] KCC S :=
  (integralIFn S n).comp (((S.jj γ : KR S) ^ n) • LinearMap.id)

/-- **Lemma 4.9**: `∫_{(VFⁿ, γ)} f = 𝐦_γⁿ ∫ f`. It holds by the definition of `integralForm` and the
`KRC^⋄`-linearity of the integral. -/
theorem lemma_4_9_form (γ : S.Gam) (f : IFn S n) :
    integralForm S n γ f = (S.jj γ : KR S) ^ n • integralIFn S n f := by
  show integralIFn S n ((S.jj γ : KR S) ^ n • f) = _
  exact map_smul _ _ _

theorem lemma_4_9_point (a : VF M) (ha : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) :
    S.jac a ha haS = S.jj (S.valueOf a ha haS) :=
  S.jac_eq a ha haS

end Lemma49

/-! ### Lemma B -/

section LemmaB

/-- **A function on `VF^m × Γ^l`**, given by a representative `F(d, c, a)` in which a point `c ∈ (VFˣ)^l` stands
for `γ = v(c)`: the values depend on `c` only through `v(c)`. -/
structure GammaFamily (S : Setting M) (l m : ℕ) where
  rep : S.Fun (1 + (l + m))
  onlyValue : ∀ (d : Fin 1 → VF M) (c c' : Fin l → VF M) (a : Fin m → VF M), (∀ i, c i ≠ 0) →
    (∀ i, Valued.v (c i) = Valued.v (c' i)) →
    Agr S.hc (Setting.Fun.value S rep (Fin.append d (Fin.append c a)))
      (Setting.Fun.value S rep (Fin.append d (Fin.append c' a)))

variable {S : Setting M} {l m : ℕ}

/-- A point of `VF^l` standing for `γ ∈ Γ^l`. -/
def gammaPoint (γ : Fin l → Gamma M) : Fin l → VF M := fun i => (exists_rep (γ i)).choose

theorem gammaPoint_spec (γ : Fin l → Gamma M) (i : Fin l) :
    ∃ h : gammaPoint γ i ≠ 0, finiteValue (gammaPoint γ i) h = γ i :=
  (exists_rep (γ i)).choose_spec

/-- **The value `f(a, γ)`** (at the `d`-coordinate `d`). -/
def GammaFamily.value (f : GammaFamily S l m) (d : Fin 1 → VF M) (γ : Fin l → Gamma M) (a : Fin m → VF M) :=
  Setting.Fun.value S f.rep (Fin.append d (Fin.append (gammaPoint γ) a))

/-- The coding is sound: any point `c` with `v(c) = γ` gives the value `f(a, γ)`. -/
theorem GammaFamily.value_agr (f : GammaFamily S l m) (d : Fin 1 → VF M) (γ : Fin l → Gamma M)
    (c : Fin l → VF M) (hc : ∀ i, ∃ h : c i ≠ 0, finiteValue (c i) h = γ i) (a : Fin m → VF M) :
    Agr S.hc (Setting.Fun.value S f.rep (Fin.append d (Fin.append c a))) (f.value d γ a) :=
  f.onlyValue d c (gammaPoint γ) a (fun i => (hc i).1) (fun i => by
    obtain ⟨h1, e1⟩ := hc i
    obtain ⟨h2, e2⟩ := gammaPoint_spec γ i
    exact (finiteValue_eq_iff _ _ h1 h2).mp (e1.trans e2.symm))

/-- **Lemma B.** Let `A ⊆ VF^m` be open and definable over `S`, and let `f` be a function on `A × Γ^l`. Then there
are a definable `A' ⊆ A` with `A ∖ A' = ∅` (so `dim_VF (A ∖ A') < m`) and a definable `𝔬`-partition `p` of `A'`
such that, for every `a ∈ A'`, `𝔬(a, p(a)) ⊆ A'` and, for every `γ ∈ Γ^l`, `f(·, γ)` is constant on
`𝔬(a, p(a))`. -/
theorem lemmaB (f : GammaFamily S l m) (A : Set (Fin m → VF M))
    (hA : (S.C.base : Set M).Definable LRV (vfValues '' A)) (hopen : IsOpen A) :
    ∃ A' ⊆ A, (S.C.base : Set M).Definable LRV (vfValues '' A') ∧ A \ A' = ∅ ∧
      ∃ p : (Fin m → VF M) → Gamma M,
        (S.C.base : Set M).Definable LRV (vfGammaGraph A' p) ∧ IsOpenDiscPartition A' p ∧
        (∀ a ∈ A', vfBall a (p a) ⊆ A') ∧
        ∀ a ∈ A', ∀ (γ : Fin l → Gamma M) (d : Fin 1 → VF M) (x x' : Fin m → VF M),
          x ∈ vfBall a (p a) → x' ∈ vfBall a (p a) → Agr S.hc (f.value d γ x) (f.value d γ x') := by
  obtain ⟨p, hgr, hpart, hball, hconst⟩ := lemmaB_open f.rep A hA hopen
  exact ⟨A, subset_rfl, hA, Set.diff_self, p, hgr, hpart, hball,
    fun a ha γ d x x' hx hx' => hconst a ha d (gammaPoint γ) x x' hx hx'⟩

end LemmaB

end FourierSection4.Bdd
