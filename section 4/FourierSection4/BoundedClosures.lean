import FourierSection4.BoundedPaper

/-!
# Section 4 over `KRC^⋄`: Γ-parameters, base change and Proposition 4.10

* **The coding of `Γ`-parameters is narrow** (`GammaFamily.value_const_large`, `GammaFamily.value_zero_small`):
  `f(a, γ)` does not depend on `γ` once every `γᵢ > δ`, and vanishes once some `γᵢ ≤ η`, for `δ, η ∈ Γ(S)`.
* **Base change of the transform** (`funBc_twist`, `kccBc_fourierAt`, `ifnBc_ifnBc`), and **Proposition 4.10,
  constancy, at every pair of points** (`fourier_constant_on_balls_all`): `f̂(b) = f̂(b')` in `KCC_{b, b'}` for
  `b' ∈ 𝔬(b, -α)`, with `f̂(b)`, `f̂(b')` the values of `𝓕f` (computed over `S⟨b⟩`, `S⟨b'⟩`).
* **The radius `h(a)` of the paragraph before Definition 4.5** (`exists_radius_on`): for any `A ⊆ VFⁿ` and a
  representative `F`, one `β ∈ Γ(S)` (definable over `S`, hence over `S⟨a⟩`) makes `F` constant on every
  `𝔬(a, β) ∩ A`.
* **Theorem 4.6 at every point** (`fourier_inversion_pointwise`); the paper's "for almost all `a`" holds with the
  exceptional set empty.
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

/-! ### The coding of `Γ`-parameters -/

section Narrow

variable {S : Setting M} {l m : ℕ}

theorem finiteValue_lt_iff (x w : VF M) (hx : x ≠ 0) (hw : w ≠ 0) :
    finiteValue x hx < finiteValue w hw ↔ Valued.v w < Valued.v x := by
  rw [lt_iff_not_ge, finiteValue_le_iff, not_le]

/-- **For large `γ` the values do not depend on `γ`.** -/
theorem GammaFamily.value_const_large (f : GammaFamily S l m) :
    ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧
      ∀ (d : Fin 1 → VF M) (γ γ' : Fin l → Gamma M) (a : Fin m → VF M), (∀ i, δ < γ i) → (∀ i, δ < γ' i) →
        Agr S.hc (f.value d γ a) (f.value d γ' a) := by
  obtain ⟨δ, hδn, -, hδ⟩ := exists_uniform_radius f.rep
  refine ⟨δ, hδn, fun d γ γ' a hγ hγ' => hδ _ _ (fun k => ?_)⟩
  obtain ⟨e, he, rfl⟩ := exists_rep δ
  have hlt : ∀ z : VF M, Valued.v z < Valued.v e → (finiteValue e he).val < vfValue z :=
    fun z hz => (vlt_iff e z).mpr hz
  have hsmall : ∀ (γ₀ : Fin l → Gamma M), (∀ i, finiteValue e he < γ₀ i) →
      ∀ i, Valued.v (gammaPoint γ₀ i) < Valued.v e := fun γ₀ h i => by
    obtain ⟨h0, hv⟩ := gammaPoint_spec γ₀ i
    exact (finiteValue_lt_iff e _ he h0).mp (hv ▸ h i)
  refine Fin.addCases (fun j => ?_) (fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j) k
  · simp only [Fin.append_left, sub_self]; exact hlt 0 (by rw [map_zero]; exact v_pos he)
  · simp only [Fin.append_left, Fin.append_right]
    refine hlt _ ((Valuation.map_sub _ _ _).trans_lt (max_lt (hsmall γ hγ i) (hsmall γ' hγ' i)))
  · simp only [Fin.append_right, sub_self]; exact hlt 0 (by rw [map_zero]; exact v_pos he)

/-- **For small `γ` the values vanish.** -/
theorem GammaFamily.value_zero_small (f : GammaFamily S l m) :
    ∃ η : Gamma M, Bounded.GammaNamed (S.C.base : Set M) η ∧
      ∀ (d : Fin 1 → VF M) (γ : Fin l → Gamma M) (a : Fin m → VF M), (∃ i, γ i ≤ η) → f.value d γ a = 0 := by
  obtain ⟨e, he, heS, hz⟩ := exists_support_radius f.rep
  refine ⟨finiteValue e he, S.value_named e he heS, fun d γ a ⟨i, hi⟩ => hz _ ⟨Fin.natAdd 1 (Fin.castAdd m i), ?_⟩⟩
  obtain ⟨h0, hv⟩ := gammaPoint_spec γ i
  rw [Fin.append_right, Fin.append_left]
  exact (finiteValue_le_iff _ _ h0 he).mp (hv ▸ hi)

end Narrow

/-! ### Base change of the transform; Proposition 4.10 at every pair of points -/

section BaseChange

variable {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {n : ℕ}

include hST in
theorem funBc_twist (b : Fin n → VF M) (hbS : ∀ i, (b i).val ∈ (S.C.base : Set M))
    (hbT : ∀ i, (b i).val ∈ (T.C.base : Set M)) (F : S.Fun (1 + n)) :
    funBc S T hST (twist S b hbS F) = twist T b hbT (funBc S T hST F) := by
  refine Setting.Fun.ext fun p => Agr.eq ?_
  obtain ⟨d, x, rfl⟩ := exists_append p
  rw [funBc_value]
  have e1 := twist_value b hbS F d x
  have e2 := twist_value b hbT (funBc S T hST F) d x
  rw [funBc_value] at e2
  set Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x) with hY
  have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hS0 : (S.C.base : Set M) ⊆ cl Y := hST.trans hBY
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => by
    have := subset_cl Y (coord_mem_adjoinPt (S := (T.C.base : Set M)) (Fin.append d x) (Fin.castAdd n i))
    rwa [Fin.append_left] at this
  have hx : ∀ i, (x i).val ∈ cl Y := fun i => by
    have := subset_cl Y (coord_mem_adjoinPt (S := (T.C.base : Set M)) (Fin.append d x) (Fin.natAdd 1 i))
    rwa [Fin.append_right] at this
  have hw : (d 0 - ∑ i, b i * x i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
    (vf_sum_mem_closure Finset.univ _ (hS0 S.zero_mem_base) (fun i _ => Bounded.vf_mul_mem_closure (hS0 (hbS i)) (hx i)))
  have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x) ⊆ cl Y := adjoinPt_sub_cl hS0 _ (append_closure hd hx)
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst (d 0 - ∑ i, b i * x i)) x) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure (fin1_closure hw) hx)
  have hP3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x) ⊆ cl Y := subset_cl Y
  have hP4 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (cst (d 0 - ∑ i, b i * x i)) x) ⊆ cl Y :=
    adjoinPt_sub_cl hBY _ (append_closure (fin1_closure hw) hx)
  refine agr_via Y hP3 hP3 (fun c hc => Or.inl hc) ?_
  rw [baseChangeKRC_baseChangeKRC, e1.bc_eq hP1 hP2, e2.bc_eq hP3 hP4, baseChangeKRC_baseChangeKRC]

include hST in
/-- **Base change of the transform at a point of the base.** -/
theorem kccBc_fourierAt (b : Fin n → VF M) (hbS : ∀ i, (b i).val ∈ (S.C.base : Set M))
    (hbT : ∀ i, (b i).val ∈ (T.C.base : Set M)) (f : IFn S n) :
    kccBc hST (fourierAt S b hbS f) = fourierAt T b hbT (ifnBc hST f) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [fourierAt_mk, ifnBc_mk, fourierAt_mk, kccBc_mk]
  congr 1
  refine Subtype.ext ?_
  show funBc S T hST (Setting.Fun.pint S (n := 1) (m := n) (twist S b hbS F.1)) =
    Setting.Fun.pint T (n := 1) (m := n) (twist T b hbT (funBc S T hST F.1))
  rw [funBc_pint, funBc_twist]

theorem ifnBc_ifnBc {U : Setting M} (h₂ : (T.C.base : Set M) ⊆ U.C.base) (f : IFn S n) :
    ifnBc h₂ (ifnBc hST f) = ifnBc (hST.trans h₂) f := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [ifnBc_mk, ifnBc_mk, ifnBc_mk]
  refine congrArg _ (Subtype.ext ?_)
  show funBc T U h₂ (funBc S T hST F.1) = funBc S U (hST.trans h₂) F.1
  refine Setting.Fun.ext fun a => ?_
  rw [funBc_value, funBc_value, funBc_value, baseChangeKRC_baseChangeKRC]

end BaseChange

section Prop410All

variable {S : Setting M} {n : ℕ}

theorem VanishOutside.funBc {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {α : Gamma M} {F : S.Fun (1 + n)}
    (h : VanishOutside α F) : VanishOutside (S := T) α (funBc S T hST F) := fun d x hx => by
  rw [funBc_value, h d x hx, map_zero]

/-- **Proposition 4.10, constancy, at every pair of points**: if `f` has a representative vanishing outside
`𝔬(0, α)`, then `f̂(b) = f̂(b')` in `KCC_{b, b'}` for all `b, b' ∈ VFⁿ` with `b' ∈ 𝔬(b, -α)`. -/
theorem fourier_constant_on_balls_all (F : IRep S n) (α : Gamma M) (hs : VanishOutside α F.1)
    (b b' : Fin n → VF M) (hbb : b' ∈ vfBall b α⁻¹) :
    kccBc (ext0_le_left b b') (valueKCC (fourierIFn S n (Submodule.Quotient.mk F)) b) =
      kccBc (ext0_le_right b b') (valueKCC (fourierIFn S n (Submodule.Quotient.mk F)) b') := by
  set T := ext0 S (Fin.append b b') with hT
  have hz := coord_mem_ext0 (S := S) (Fin.append b b')
  have hbT : ∀ i, (b i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_left] using hz (Fin.castAdd n i)
  have hb'T : ∀ i, (b' i).val ∈ (T.C.base : Set M) := fun i => by
    simpa only [Fin.append_right] using hz (Fin.natAdd n i)
  rw [valueKCC_fourierIFn, valueKCC_fourierIFn, kccBc_fourierAt _ b _ hbT, kccBc_fourierAt _ b' _ hb'T, ifnBc_ifnBc,
    ifnBc_ifnBc, ifnBc_mk]
  exact fourier_constant_on_balls (irepBc _ F) α (hs.funBc _) hbT hb'T hbb

end Prop410All

/-! ### Proposition 4.10, constancy, with support in a closed polydisc -/

section Closed

variable {S : Setting M} {n : ℕ}

theorem v_sum_mul_lt_one' {e : VF M} {b b' x : Fin n → VF M} (hbb : ∀ i, Valued.v (b i - b' i) * Valued.v e < 1)
    (hx : ∀ i, Valued.v (x i) ≤ Valued.v e) : Valued.v (∑ i, b i * x i - ∑ i, b' i * x i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero (fun i _ => ?_)
  rw [← sub_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hx i) zero_le') (hbb i)

/-- `F` vanishes outside the closed polydisc `|xᵢ| ≤ |e|`. -/
def XSuppC (e : VF M) (F : S.Fun (1 + n)) : Prop :=
  ∀ (d : Fin 1 → VF M) (x : Fin n → VF M), ¬ (∀ i, Valued.v (x i) ≤ Valued.v e) →
    Setting.Fun.value S F (Fin.append d x) = 0

theorem twist_eq_of_close_closed {e : VF M} {b b' : Fin n → VF M} (hb : ∀ i, (b i).val ∈ (S.C.base : Set M))
    (hb' : ∀ i, (b' i).val ∈ (S.C.base : Set M)) (hbb : ∀ i, Valued.v (b i - b' i) * Valued.v e < 1)
    (F : S.Fun (1 + n)) (hF : FirstInv S mmSet F) (hsupp : XSuppC e F) :
    twist S b hb F = twist S b' hb' F := by
  refine Setting.Fun.ext fun p => Agr.eq ?_
  obtain ⟨d, x, rfl⟩ := exists_append p
  have e1 := twist_value b hb F d x
  have e2 := twist_value b' hb' F d x
  have hmid : Agr S.hc (Setting.Fun.value S F (Fin.append (cst (d 0 - ∑ i, b i * x i)) x))
      (Setting.Fun.value S F (Fin.append (cst (d 0 - ∑ i, b' i * x i)) x)) := by
    by_cases hx : ∀ i, Valued.v (x i) ≤ Valued.v e
    · refine hF _ _ x ?_
      show d 0 - ∑ i, b i * x i - (d 0 - ∑ i, b' i * x i) ∈ mmSet
      rw [mmSet_iff_v, show d 0 - ∑ i, b i * x i - (d 0 - ∑ i, b' i * x i) =
        -(∑ i, b i * x i - ∑ i, b' i * x i) by ring, Valuation.map_neg]
      exact v_sum_mul_lt_one' hbb hx
    · rw [hsupp _ x hx, hsupp _ x hx]
      exact Agr.zero
  exact (e1.trans hmid (fun c hc => (twist_params b hb d x c hc).mono Set.subset_union_left)).trans e2.symm
    (fun c hc => (twist_params b' hb' d x c hc).mono Set.subset_union_right)

/-- **`F` vanishes outside `𝔠(0, α)`.** -/
def VanishOutsideC (α : Gamma M) (F : S.Fun (1 + n)) : Prop :=
  ∀ (d : Fin 1 → VF M) (x : Fin n → VF M), x ∉ cBall0 α → Setting.Fun.value S F (Fin.append d x) = 0

theorem VanishOutsideC.funBc {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {α : Gamma M} {F : S.Fun (1 + n)}
    (h : VanishOutsideC α F) : VanishOutsideC (S := T) α (funBc S T hST F) := fun d x hx => by
  rw [funBc_value, h d x hx, map_zero]

/-- **Proposition 4.10, constancy, at points of the base, with closed support**: if `f` has a representative vanishing
outside `𝔠(0, α)`, then `f̂(b) = f̂(b')` for `b' ∈ 𝔬(b, -α)`. -/
theorem fourier_constant_on_balls_closed (F : IRep S n) (α : Gamma M) (hs : VanishOutsideC α F.1)
    {b b' : Fin n → VF M} (hb : ∀ i, (b i).val ∈ (S.C.base : Set M)) (hb' : ∀ i, (b' i).val ∈ (S.C.base : Set M))
    (hbb : b' ∈ vfBall b α⁻¹) :
    fourierAt S b hb (Submodule.Quotient.mk F) = fourierAt S b' hb' (Submodule.Quotient.mk F) := by
  obtain ⟨e, he, rfl⟩ := exists_rep α
  rw [fourierAt_mk, fourierAt_mk]
  congr 2
  refine congrArg leb (twist_eq_of_close_closed hb hb' (fun i => ?_) F.1 F.2 (fun d x hx => hs d x (fun hmem => hx fun i =>
    (vle_iff e (x i)).mp (hmem i))))
  have hbi := hbb i
  rw [← finiteValue_inv' e he] at hbi
  have h := (vlt_iff e⁻¹ (b' i - b i)).mp hbi
  rw [map_inv₀, Valuation.map_sub_swap] at h
  have he' : 0 < Valued.v e := v_pos he
  calc Valued.v (b i - b' i) * Valued.v e < (Valued.v e)⁻¹ * Valued.v e := mul_lt_mul_of_pos_right h he'
    _ = 1 := inv_mul_cancel₀ he'.ne'

/-- **Proposition 4.10, constancy, at every pair of points, with closed support**: if `f` has a representative vanishing
outside `𝔠(0, α)`, then `f̂(b) = f̂(b')` in `KCC_{b, b'}` for all `b, b' ∈ VFⁿ` with `b' ∈ 𝔬(b, -α)`. -/
theorem fourier_constant_on_balls_closed_all (F : IRep S n) (α : Gamma M) (hs : VanishOutsideC α F.1)
    (b b' : Fin n → VF M) (hbb : b' ∈ vfBall b α⁻¹) :
    kccBc (ext0_le_left b b') (valueKCC (fourierIFn S n (Submodule.Quotient.mk F)) b) =
      kccBc (ext0_le_right b b') (valueKCC (fourierIFn S n (Submodule.Quotient.mk F)) b') := by
  set T := ext0 S (Fin.append b b') with hT
  have hz := coord_mem_ext0 (S := S) (Fin.append b b')
  have hbT : ∀ i, (b i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_left] using hz (Fin.castAdd n i)
  have hb'T : ∀ i, (b' i).val ∈ (T.C.base : Set M) := fun i => by
    simpa only [Fin.append_right] using hz (Fin.natAdd n i)
  rw [valueKCC_fourierIFn, valueKCC_fourierIFn, kccBc_fourierAt _ b _ hbT, kccBc_fourierAt _ b' _ hb'T, ifnBc_ifnBc,
    ifnBc_ifnBc, ifnBc_mk]
  exact fourier_constant_on_balls_closed (irepBc _ F) α (hs.funBc _) hbT hb'T hbb

end Closed

/-! ### The radius `h(a)`; inversion at every point -/

section Misc

variable {S : Setting M} {n : ℕ}

/-- **The radius of local constancy of the paragraph before Definition 4.5**: for every `A ⊆ VFⁿ` and every
representative `F`, there is a `β ∈ Γ(S)` such that `F` is constant on `𝔬(a, β) ∩ A` for every `a ∈ A`. So `h(a) = β`
is definable over `S`, hence over `S⟨a⟩`. -/
theorem exists_radius_on (F : S.Fun (1 + n)) (A : Set (Fin n → VF M)) :
    ∃ β : S.Gam, ∀ a ∈ A, ∀ (d : Fin 1 → VF M) (x x' : Fin n → VF M),
      x ∈ vfBall a (β : Gamma M) ∩ A → x' ∈ vfBall a (β : Gamma M) ∩ A →
      Agr S.hc (Setting.Fun.value S F (Fin.append d x)) (Setting.Fun.value S F (Fin.append d x')) := by
  obtain ⟨δ, hδn, -, hδ⟩ := irep_uniform_radius F
  refine ⟨⟨δ, S.gam_of_named hδn⟩, fun a _ d x x' hx hx' => ?_⟩
  have h := mem_vfBall_of_common_center hx.1 hx'.1
  exact (hδ d x' x (fun i => h i)).symm

/-- **Theorem 4.6 at every point**: `𝓕𝓕f` and `f̌` have the same value at every `a ∈ VFⁿ`. The paper's
"for almost all `a`" holds with an empty exceptional set. -/
theorem fourier_inversion_pointwise (f : IFn S n) (a : Fin n → VF M) :
    valueKCC (fourierIFn S n (fourierIFn S n f)) a = valueKCC (reflIFn S n f) a := by
  rw [fourier_inversion]

/-- **Proposition 4.10, first step**: let `F` vanish outside `𝔬(0, α)` and be constant on the polydiscs of radius `β`,
`α, β ∈ Γ(S)`. There is a `γ ∈ Γ(S)` such that `f̂(b) = 0` for every `b ∉ 𝔠(0, -γ)`. In the proof `γ` bounds `ι_f`
(Lemma 4.8); the `ι` of the statement is not tied to `f` (any constant bounded by `γ` satisfies it). -/
theorem prop_4_10_first_step [S.FieldGenerated] (F : IRep S n) (α β : S.Gam)
    (hs : VanishOutside (α : Gamma M) F.1) (hc : ConstOnBalls (β : Gamma M) F.1) :
    ∃ γ : S.Gam, ∃ ι : (Fin n → VF M) → Gamma M, (∀ a, ι a ≤ (γ : Gamma M)) ∧
      ∀ b : Fin n → VF M, b ∉ cBall0 (γ : Gamma M)⁻¹ →
        valueKCC (fourierIFn S n (Submodule.Quotient.mk F)) b = 0 := by
  obtain ⟨ι, -, -, hconst, -, -, -, γ, hγ⟩ := iota_f F.1 α β hs hc
  refine ⟨γ, ι, hγ, fun b hb => fourier_vanishes_outside F (γ : Gamma M) (fun d x x' hx' => ?_) b hb⟩
  exact hconst x d x x' (mem_vfBall_self x (ι x)) (vfBall_anti (hγ x) hx')

end Misc

end FourierSection4.Bdd
