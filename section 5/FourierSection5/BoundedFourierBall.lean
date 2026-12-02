import FourierSection5.BoundedBC

/-!
# Section 5 over `KRC^⋄`: Fourier transforms of ball indicators; values of convolutions

* `valueKCC_twistIFn`: `(f exp_b)(x) = e_{χ_b(x)} f(x)`; `ifnBc_twistIFn`, `fourierAt_bc`, `twistIFn_mulIFn`.
* `valAt_reflIFn`: `f(-·)(x) = f(-x)`; `reflIFn_indBall`: `𝟙_{𝔬(a,v(e))}(-·) = 𝟙_{𝔬(-a,v(e))}`.
* `twistIFn_indBall`, `fourierAt_indBall_in/_out`: **`𝟙̂_{𝔬(a, v(e))}(b) = 𝐨_{v(e)}ⁿ exp(a·b)`** when `v(bᵢ) ≥ -v(e)`
  for all `i`, and `0` otherwise (Lemma 3.14).
* `valAt_eq_fourierAt`: a value at a point of the base is a Fourier transform (Theorem 4.6).
* **`valAt_convIFn_indBall`**: `(g * 𝟙_{𝔬(0, v(r))})(a) = ∫_{𝔬(a, v(r))} g` (through Plancherel, Theorem 4.13).
* `averaging_ball`: Lemma 3.15 with the ball `𝟙_{𝔬(0, v(r))}`; `cPow`, `oPow'_mul_cPow`.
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

/-- `𝐨_{v(e)}ⁿ` as a product over the coordinates. -/
abbrev oPow' (T : Setting M) (n : ℕ) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) : KR T :=
  ∏ _i : Fin n, volG false T e he heT

section Twist

variable {T : Setting M} {n : ℕ}

/-- **`(f exp_b)(x) = e_{χ_b(x)} f(x)`** for classes. -/
theorem valueKCC_twistIFn (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (f : IFn T n)
    (x : Fin n → VF M) :
    valueKCC (twistIFn T b hb f) x = kccExp (ext0 T x) (∑ i, b i * x i) (chi_mem_ext0 b hb x) * valueKCC f x := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [twistIFn_mk, valueKCC_mk, valueKCC_mk, kccAt, kccAt, kccExp, ← RingHom.map_mul]
  congr 1
  exact Subtype.ext (lastSlice_twist b hb F.1 F.2 x)

theorem funBc_ecFun {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    funBc T U h (ecFun T c hc) = ecFun U c (h hc) := by
  refine Setting.Fun.ext fun a => ?_
  rw [funBc_value]
  by_cases ha : a 0 - c ∈ mmSet
  · rw [ecFun_value_mem c hc a ha, ecFun_value_mem c (h hc) a ha, map_one]
  · rw [ecFun_value_not_mem c hc a ha, ecFun_value_not_mem c (h hc) a ha, map_zero]

theorem kccBc_kccExp {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    kccBc h (kccExp T c hc) = kccExp U c (h hc) := by
  rw [kccExp, kccBc_mk, kccExp]
  congr 1

theorem ifnBc_twistIFn {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (f : IFn T n) :
    ifnBc h (twistIFn T b hb f) = twistIFn U b (fun i => h (hb i)) (ifnBc h f) :=
  ifn_ext fun x => by
    rw [valueKCC_ifnBc, valueKCC_twistIFn, valueKCC_twistIFn, RingHom.map_mul, kccBc_kccExp, valueKCC_ifnBc]

theorem fourierAt_bc {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (f : IFn T n) :
    kccBc h (fourierAt T b hb f) = fourierAt U b (fun i => h (hb i)) (ifnBc h f) := by
  show kccBc h (integralIFn T n (twistIFn T b hb f)) = integralIFn U n (twistIFn U b _ (ifnBc h f))
  rw [← integralIFn_ifnBc, ifnBc_twistIFn]

/-- **`(f g) exp_b = f (g exp_b)`.** -/
theorem twistIFn_mulIFn (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (f g : IFn T n) :
    twistIFn T b hb (mulIFn T n f g) = mulIFn T n f (twistIFn T b hb g) :=
  ifn_ext fun x => by rw [valueKCC_twistIFn, valueKCC_mulIFn, valueKCC_mulIFn, valueKCC_twistIFn, mul_left_comm]

end Twist

/-! ### Reflection -/

section Refl

variable {T : Setting M} {n : ℕ}

theorem neg_mem_base' {x : Fin n → VF M} (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    ∀ i, ((-x) i).val ∈ (T.C.base : Set M) := fun i => neg_mem_base (hx i)

/-- **`f(-·)(x) = f(-x)`** at points of the base. -/
theorem valAt_reflIFn (f : IFn T n) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    valAt (reflIFn T n f) x hx = valAt f (-x) (neg_mem_base' hx) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [reflIFn_mk, valAt, valAt, valueKCC_mk, valueKCC_mk, kccAt, kccAt, kccBc_mk, kccBc_mk]
  congr 1
  refine Subtype.ext (Setting.Fun.ext fun d => Agr.eq ?_)
  show Agr T.hc (Setting.Fun.value T (funBc (ext0 T x) T _ (lastSlice T (negX T F.1) x)) d)
    (Setting.Fun.value T (funBc (ext0 T (-x)) T _ (lastSlice T F.1 (-x))) d)
  rw [funBc_value, funBc_value]
  have e1 := lastSlice_value (negX T F.1) x d
  have e2 := negX_value F.1 d x
  have e3 := lastSlice_value F.1 (-x) d
  have hxl : ((ext0 T x).C.base : Set M) ⊆ T.C.base := ext0_le_self x hx
  have hxl' : ((ext0 T (-x)).C.base : Set M) ⊆ T.C.base := ext0_le_self (-x) (neg_mem_base' hx)
  refine ((((Agr.bc _ _).trans_sub e1 ?_).trans_sub e2 ?_).trans_sub e3.symm ?_).trans_sub (Agr.bc _ _).symm ?_
  · rintro b (hb | hb)
    · exact Or.inl (Or.inl (hxl hb))
    · exact Or.inl (Or.inr hb)
  · rintro b (hb | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hb)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩)
      · exact Or.inl (Or.inl (by simpa [vfValues, Fin.append_right] using hx j))
  · rintro b (hb | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hb)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩)
      · exact Or.inl (Or.inl (by simpa [vfValues, Fin.append_right] using neg_mem_base' hx j))
  · rintro b (hb | hb)
    · exact Or.inl (Or.inl (hxl' hb))
    · exact Or.inl (Or.inr hb)

theorem v_neg_sub_eq (x a : VF M) : Valued.v (-x - a) = Valued.v (x - -a) := by
  rw [show -x - a = -(x - -a) by ring, Valuation.map_neg]

/-- **`𝟙_{𝔬(a, v(e))}(-·) = 𝟙_{𝔬(-a, v(e))}`.** -/
theorem reflIFn_indBall (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) :
    reflIFn T n (indBall T a e he ha heT) = indBall T (-a) e he (neg_mem_base' ha) heT := by
  refine ifn_ext fun x => ?_
  have key : ∀ d : Fin 1 → VF M, Agr T.hc (Setting.Fun.value T (negX T (charNG T n (ballData T a e he ha heT) 0
      T.zero_mem_base)) (Fin.append d x)) (if d 0 ∈ mmSet ∧ ∀ i, Valued.v (x i - (-a) i) < Valued.v e then
        (1 : Bounded.KRCD T.hc G (Bounded.adjoinPt (T.C.base : Set M) (Fin.append d (-x)))) else 0) := by
    intro d
    have e2 := negX_value (charNG T n (ballData T a e he ha heT) 0 T.zero_mem_base) d x
    rw [charN_valueG] at e2
    refine e2.trans (Agr.of_eq (if_congr ((charCond_ball a e he ha heT d (-x)).trans ?_) rfl rfl))
      (fun c hc => Bounded.definable₁_of_mem (Or.inr hc))
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    rw [Pi.neg_apply, Pi.neg_apply, v_neg_sub_eq]
  rw [indBall, charNGIFn, reflIFn_mk, valueKCC_mk]
  by_cases hx : ∀ i, Valued.v (x i - (-a) i) < Valued.v e
  · rw [valueKCC_indBall_mem _ _ _ _ _ _ hx]
    have hsl : lastSlice T (negX T (charNG T n (ballData T a e he ha heT) 0 T.zero_mem_base)) x = mmFun (ext0 T x) :=
      lastSlice_eq_of_agr _ x _ (fun d => by
        refine (key d).trans ?_ (fun c hc => (negX_params d x c hc).mono Set.subset_union_left)
        by_cases hd : d 0 ∈ mmSet
        · rw [if_pos ⟨hd, hx⟩, mmFun_value_mem _ hd]; exact Agr.one
        · rw [if_neg (fun h => hd h.1), mmFun_value_not_mem _ hd]; exact Agr.zero)
    unfold kccAt
    convert map_one (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
    exact Subtype.ext hsl
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hx]
    have hsl : lastSlice T (negX T (charNG T n (ballData T a e he ha heT) 0 T.zero_mem_base)) x = 0 :=
      lastSlice_eq_of_agr _ x _ (fun d => by
        refine (key d).trans ?_ (fun c hc => (negX_params d x c hc).mono Set.subset_union_left)
        rw [if_neg (fun h => hx h.2), Setting.Fun.value_zero]; exact Agr.zero)
    unfold kccAt
    convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
    exact Subtype.ext hsl

end Refl

/-! ### Fourier transforms of ball indicators -/

section BallFourier

variable {T : Setting M} {n : ℕ}

/-- The data of `exp(χ_b) 𝟙_{𝔬(a, v(e))}`. -/
def freqData (a b : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) : CharDataG T n where
  a := a
  b := b
  e := fun _ => e
  he := fun _ => he
  ha := ha
  hb := hb
  heT := fun _ => heT
  oc := fun _ => false

/-- **`𝟙_{𝔬(a, v(e))} exp_b`** is Section 3's character integrand with frequency `b`. -/
theorem twistIFn_indBall (a b : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) :
    twistIFn T b hb (indBall T a e he ha heT) = charNGIFn (freqData a b e he ha hb heT) 0 T.zero_mem_base := by
  refine ifn_ext fun x => ?_
  rw [valueKCC_twistIFn, charNGIFn, valueKCC_mk]
  by_cases hx : ∀ i, Valued.v (x i - a i) < Valued.v e
  · rw [valueKCC_indBall_mem _ _ _ _ _ _ hx, mul_one, kccExp]
    unfold kccAt
    congr 1
    refine Subtype.ext (lastSlice_eq_of_agr _ x _ (fun d => ?_)).symm
    rw [charN_valueG]
    by_cases hd : d 0 - ∑ i, b i * x i ∈ mmSet
    · rw [if_pos ⟨by simpa [freqData] using hd, fun i => by simpa [freqData, inD] using hx i⟩,
        ecFun_value_mem _ _ d hd]; exact Agr.one
    · rw [if_neg (fun h => hd (by simpa [freqData] using h.1)), ecFun_value_not_mem _ _ d hd]; exact Agr.zero
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hx, mul_zero]
    unfold kccAt
    symm
    convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
    exact Subtype.ext (lastSlice_zero_of_value (fun d => by
      rw [charN_valueG, if_neg (fun h => hx (fun i => by simpa [freqData, inD] using h.2 i))]))

/-- The volume `𝐨_{v(e)}ⁿ` of `𝔬(a, v(e))`. -/
theorem oProdG_freqData (a b : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) :
    oProdG (freqData a b e he ha hb heT) = oPow' T n e he heT := rfl

/-- **The transform of `𝟙_{𝔬(a, v(e))}` at a point `b` of the base** (Lemma 3.14): `𝐨_{v(e)}ⁿ exp(a·b)` if
`v(bᵢ) ≥ -v(e)` for all `i`, `0` otherwise. -/
theorem fourierAt_indBall_in (a b : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (hin : ∀ i, b i * e ∈ ooSet) :
    fourierAt T b hb (indBall T a e he ha heT) =
      toKCC T (oPow' T n e he heT) * kccExp T (0 + ∑ i, a i * b i) (sumAB_memG (freqData a b e he ha hb heT) 0 T.zero_mem_base) := by
  show integralIFn T n (twistIFn T b hb (indBall T a e he ha heT)) = _
  rw [twistIFn_indBall, lemma_3_14G_N_inside_KCC _ _ _ hin]
  rfl

theorem fourierAt_indBall_out (a b : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (hout : ¬ ∀ i, b i * e ∈ ooSet) : fourierAt T b hb (indBall T a e he ha heT) = 0 := by
  show integralIFn T n (twistIFn T b hb (indBall T a e he ha heT)) = _
  rw [twistIFn_indBall, lemma_3_14G_N_outside_KCC _ _ _ (by push Not at hout; exact hout)]

/-- **A value at a point of the base is a Fourier transform at `-a`** (Theorem 4.6). -/
theorem valAt_eq_fourierAt (h : IFn T n) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) :
    valAt h a ha = fourierAt T (-a) (neg_mem_base' ha) (fourierIFn T n h) := by
  have e0 : reflIFn T n (fourierIFn T n (fourierIFn T n h)) = h := by rw [fourier_inversion, reflIFn_reflIFn]
  conv_lhs => rw [← e0]
  rw [valAt_reflIFn, valAt, valueKCC_fourierIFn, fourierAt_bc, ifnBc_ifnBc, ifnBc_refl]

/-- **`exp_{-a} 𝟙̂_{𝔬(0, v(r))} = 𝟙̂_{𝔬(-a, v(r))}`.** -/
theorem twistIFn_fourier_box (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) :
    twistIFn T (-a) (neg_mem_base' ha) (fourierIFn T n (indBall T 0 r hr (fun _ => T.zero_mem_base) hrT)) =
      fourierIFn T n (indBall T (-a) r hr (neg_mem_base' ha) hrT) := by
  refine ifn_ext fun b => ?_
  rw [valueKCC_twistIFn, valueKCC_fourierIFn, valueKCC_fourierIFn, ifnBc_indBall, ifnBc_indBall]
  by_cases hin : ∀ i, b i * r ∈ ooSet
  · rw [fourierAt_indBall_in _ _ _ _ _ _ _ hin, fourierAt_indBall_in _ _ _ _ _ _ _ hin]
    have h0 : (0 : VF M) + ∑ i, (0 : Fin n → VF M) i * b i = 0 := by simp
    have h1 : (0 : VF M) + ∑ i, (-a) i * b i = ∑ i, (-a) i * b i := zero_add _
    rw [kccExp_congr _ h0, kccExp_zero, mul_one, kccExp_congr _ h1, mul_comm]
  · rw [fourierAt_indBall_out _ _ _ _ _ _ _ hin, fourierAt_indBall_out _ _ _ _ _ _ _ hin, mul_zero]

/-- **The value at `a` of `g * 𝟙_{𝔬(0, v(r))}` is `∫_{𝔬(a, v(r))} g`.** -/
theorem valAt_convIFn_indBall (g : IFn T n) (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) :
    valAt (convIFn T n g (indBall T 0 r hr (fun _ => T.zero_mem_base) hrT)) a ha =
      integralIFn T n (mulIFn T n g (indBall T a r hr ha hrT)) := by
  rw [valAt_eq_fourierAt, fourierIFn_convIFn, plancherel g, reflIFn_indBall]
  unfold fourierAt
  rw [LinearMap.comp_apply, twistIFn_mulIFn, twistIFn_fourier_box a ha]

/-- `𝐜_{-v(r)}ⁿ`, the inverse of `𝐨_{v(r)}ⁿ`. -/
abbrev cPow (T : Setting M) (n : ℕ) (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) : KR T :=
  cProd T (fun _ : Fin n => r) (fun _ => hr) (fun _ => hrT)

theorem oPow'_mul_cPow (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) :
    oPow' T n r hr hrT * cPow T n r hr hrT = 1 :=
  oProd_mul_cProd (fun _ : Fin n => r) (fun _ => hr) (fun _ => hrT)

theorem integral_indBall' (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) :
    integralIFn T n (indBall T a e he ha heT) = toKCC T (oPow' T n e he heT) :=
  integral_indBall T a e he ha heT

/-- **Lemma 3.15 with balls**: `∫ f = 𝐜_{-v(r)}ⁿ ∫ (f * 𝟙_{𝔬(0, v(r))})`. -/
theorem averaging_ball (f : IFn T n) (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) :
    integralIFn T n f = toKCC T (cPow T n r hr hrT) *
      integralIFn T n (convIFn T n f (indBall T 0 r hr (fun _ => T.zero_mem_base) hrT)) := by
  rw [integralIFn_convIFn, integral_indBall', mul_left_comm, ← map_mul, mul_comm (cPow T n r hr hrT),
    oPow'_mul_cPow, map_one, mul_one]

end BallFourier

end FourierSection5.Bdd
