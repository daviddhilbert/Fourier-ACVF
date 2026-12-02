import FourierSection5.BoundedSupport

/-!
# Section 5 over `KRC^⋄`: translations, convolution values, and helpers

Values of translates `f(· - w)(x) = f(x - w)` over every larger base (`valAt_translateIFn`); base change of
translations, twists and reflections; `(f(· - w)) exp_b = e_{χ_b(w)} (f exp_b)(· - w)`; **`(f(· - w))^ = f̂ exp_w`**
(`fourierIFn_translateIFn`); translation commutes with convolution; **the value of a convolution**
`(g * h)(a) = ∫ g(-y) h(y + a) dy` (`valAt_convIFn`); balls are translates of balls at `0`.
Helpers: `∫ f = f̂(0)`, `(f(-·))^ = f̂(-·)`, `∫ f(-x) dx = ∫ f`, constancy of sums, reflections, translates,
convolutions with balls and of closed boxes; the functional `𝔡'` is additive (`Dist.funct_add`), and for `𝔡`
supported in a box, `𝔡'(f)` depends only on `f` on the box (`Dist.funct_eq_of_vanishOff`).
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

section Translations

variable {T : Setting M} {n : ℕ}

theorem sub_mem_base_vec {U : Setting M} {x w : Fin n → VF M} (hx : ∀ i, (x i).val ∈ (U.C.base : Set M))
    (hw : ∀ i, (w i).val ∈ (U.C.base : Set M)) : ∀ i, ((x - w) i).val ∈ (U.C.base : Set M) :=
  fun i => sub_mem_base' (hx i) (hw i)

/-- **The values of a translate**: `f(· - w)(x) = f(x - w)`, over every larger base containing `x`. -/
theorem valAt_translateIFn {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (w : Fin n → VF M)
    (hw : ∀ j, (w j).val ∈ (T.C.base : Set M)) (f : IFn T n) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc h (translateIFn T n w hw f)) x hx =
      valAt (ifnBc h f) (x - w) (sub_mem_base_vec hx (fun i => h (hw i))) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  have hxw := sub_mem_base_vec hx (fun i => h (hw i))
  show valAt (Submodule.Quotient.mk (irepBc h ⟨translateX T w hw F.1, firstInv_translateX w hw F.2⟩)) x hx =
    valAt (Submodule.Quotient.mk (irepBc h F)) (x - w) hxw
  rw [valAt, valAt, valueKCC_mk, valueKCC_mk]
  unfold kccAt
  rw [kccBc_mk, kccBc_mk]
  congr 1
  refine Subtype.ext (Setting.Fun.ext fun d => ?_)
  show Setting.Fun.value U (funBc _ U _ (lastSlice U (funBc T U h (translateX T w hw F.1)) x)) d =
    Setting.Fun.value U (funBc _ U _ (lastSlice U (funBc T U h F.1) (x - w))) d
  rw [funBc_value, funBc_value]
  have e1 := lastSlice_value (funBc T U h (translateX T w hw F.1)) x d
  have e2 := translateX_value w hw F.1 d x
  have e3 := lastSlice_value (funBc T U h F.1) (x - w) d
  set Y := Bounded.adjoinPt (U.C.base : Set M) d with hY
  have hBY : (U.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt (S := (U.C.base : Set M)) d i)
  have hxY : ∀ i, (x i).val ∈ cl Y := fun i => hBY (hx i)
  have hxwY : ∀ i, ((x - w) i).val ∈ cl Y := fun i => hBY (hxw i)
  have hP1 : Bounded.adjoinPt ((ext0 U x).C.base : Set M) d ⊆ cl Y :=
    fun c hc => subset_cl Y (adjoinPt_mono (ext0_le_self x hx) d hc)
  have hP2 : Bounded.adjoinPt (U.C.base : Set M) (Fin.append d x) ⊆ cl Y :=
    adjoinPt_sub_cl hBY _ (append_closure hd hxY)
  have hP3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x) ⊆ cl Y :=
    adjoinPt_sub_cl (h.trans hBY) _ (append_closure hd hxY)
  have hP4 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d (x - w)) ⊆ cl Y :=
    adjoinPt_sub_cl (h.trans hBY) _ (append_closure hd hxwY)
  have hP5 : Bounded.adjoinPt (U.C.base : Set M) (Fin.append d (x - w)) ⊆ cl Y :=
    adjoinPt_sub_cl hBY _ (append_closure hd hxwY)
  have hP6 : Bounded.adjoinPt ((ext0 U (x - w)).C.base : Set M) d ⊆ cl Y :=
    fun c hc => subset_cl Y (adjoinPt_mono (ext0_le_self (x - w) hxw) d hc)
  have hagr : Agr U.hc (Setting.Fun.value _ (lastSlice U (funBc T U h (translateX T w hw F.1)) x) d)
      (Setting.Fun.value _ (lastSlice U (funBc T U h F.1) (x - w)) d) := by
    refine agr_via Y hP1 hP6 (fun c hc => Or.inl (adjoinPt_mono (base_subset_ext0 U x) d hc)) ?_
    rw [e1.bc_eq hP1 hP2, funBc_value, baseChangeKRC_baseChangeKRC, e2.bc_eq hP3 hP4, e3.bc_eq hP6 hP5, funBc_value,
      baseChangeKRC_baseChangeKRC]
  exact hagr.bc_eq _ _

theorem valAt_translateIFn' (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (T.C.base : Set M)) (f : IFn T n)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    valAt (translateIFn T n w hw f) x hx = valAt f (x - w) (sub_mem_base_vec hx hw) := by
  have h := valAt_translateIFn (subset_refl _) w hw f x hx
  rwa [ifnBc_refl, ifnBc_refl] at h

theorem ifnBc_translateIFn {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (w : Fin n → VF M)
    (hw : ∀ j, (w j).val ∈ (T.C.base : Set M)) (f : IFn T n) :
    ifnBc h (translateIFn T n w hw f) = translateIFn U n w (fun j => h (hw j)) (ifnBc h f) := by
  refine ifn_ext_valAt fun x => ?_
  have h' := base_subset_ext0 U x
  have hx := coord_mem_ext0 (S := U) x
  rw [ifnBc_ifnBc, valAt_translateIFn (h.trans h') w hw f x hx, valAt_translateIFn h' w _ (ifnBc h f) x hx,
    ifnBc_ifnBc]

theorem dot_mem_ext0' {U : Setting M} {b x : Fin n → VF M} (hb : ∀ i, (b i).val ∈ (U.C.base : Set M))
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) : (∑ i, b i * x i).val ∈ (U.C.base : Set M) :=
  base_closed (vf_sum_mem_closure Finset.univ (fun i => b i * x i) (mem_closure_of_mem U.zero_mem_base)
    (fun i _ => Bounded.vf_mul_mem_closure (mem_closure_of_mem (hb i)) (mem_closure_of_mem (hx i))))

theorem valAt_twistIFn {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (f : IFn T n) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc h (twistIFn T b hb f)) x hx =
      kccExp U (∑ i, b i * x i) (dot_mem_ext0' (fun i => h (hb i)) hx) * valAt (ifnBc h f) x hx := by
  rw [valAt, valAt, valueKCC_ifnBc, valueKCC_ifnBc, valueKCC_twistIFn, map_mul, map_mul, kccBc_kccExp, kccBc_kccExp]

theorem kccExp_dot_split {U : Setting M} (b x w : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (U.C.base : Set M))
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hw : ∀ i, (w i).val ∈ (U.C.base : Set M)) :
    kccExp U (∑ i, b i * x i) (dot_mem_ext0' hb hx) =
      kccExp U (∑ i, b i * w i) (dot_mem_ext0' hb hw) *
        kccExp U (∑ i, b i * (x - w) i) (dot_mem_ext0' hb (sub_mem_base_vec hx hw)) := by
  have e : ∑ i, b i * x i = (∑ i, b i * w i) + ∑ i, b i * (x - w) i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  rw [kccExp_congr _ e, kccExp_add]

/-- **`(f(· - w)) exp_b = e_{χ_b(w)} (f exp_b)(· - w)`.** -/
theorem twistIFn_translateIFn (b w : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M))
    (hw : ∀ i, (w i).val ∈ (T.C.base : Set M)) (g : IFn T n) :
    twistIFn T b hb (translateIFn T n w hw g) =
      kccExp T (∑ i, b i * w i) (dot_mem_ext0' hb hw) • translateIFn T n w hw (twistIFn T b hb g) := by
  refine ifn_ext_valAt fun x => ?_
  have h' := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  rw [valAt_twistIFn h' b hb _ x hx, valAt_translateIFn h' w hw g x hx, ifnBc_kccSmul, valAt_kccSmul,
    valAt_translateIFn h' w hw _ x hx, valAt_twistIFn h' b hb g (x - w), kccBc_kccExp,
    kccExp_dot_split b x w (fun i => h' (hb i)) hx (fun i => h' (hw i)), mul_assoc]

/-- **The Fourier transform of a translate**: `(f(· - w))^ = f̂ exp_w`. -/
theorem fourierIFn_translateIFn (w : Fin n → VF M) (hw : ∀ i, (w i).val ∈ (T.C.base : Set M)) (f : IFn T n) :
    fourierIFn T n (translateIFn T n w hw f) = twistIFn T w hw (fourierIFn T n f) := by
  refine ifn_ext fun b => ?_
  set U := ext0 T b with hU
  have hb := coord_mem_ext0 (S := T) b
  have h := base_subset_ext0 T b
  rw [valueKCC_fourierIFn, valueKCC_twistIFn, valueKCC_fourierIFn, ifnBc_translateIFn]
  show integralIFn U n (twistIFn U b hb (translateIFn U n w _ (ifnBc h f))) =
    _ * integralIFn U n (twistIFn U b hb (ifnBc h f))
  rw [twistIFn_translateIFn, integralIFn_smul, integralIFn_translate]
  congr 1
  refine kccExp_congr _ (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- **Translation commutes with convolution**: `f(· - w) * g = (f * g)(· - w)`. -/
theorem convIFn_translateIFn (w : Fin n → VF M) (hw : ∀ i, (w i).val ∈ (T.C.base : Set M)) (f g : IFn T n) :
    convIFn T n (translateIFn T n w hw f) g = translateIFn T n w hw (convIFn T n f g) := by
  refine fourierIFn_bijective.1 ?_
  rw [fourierIFn_convIFn, fourierIFn_translateIFn, fourierIFn_translateIFn, fourierIFn_convIFn, mulIFn_comm,
    ← twistIFn_mulIFn, mulIFn_comm]

/-- **The value of a convolution**: `(g * h)(a) = ∫ g(-y) h(y + a) dy`. -/
theorem valAt_convIFn (g h : IFn T n) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) :
    valAt (convIFn T n g h) a ha =
      integralIFn T n (mulIFn T n (reflIFn T n g) (translateIFn T n (-a) (neg_mem_base' ha) h)) := by
  rw [valAt_eq_fourierAt, fourierIFn_convIFn, fourierAt, LinearMap.comp_apply]
  rw [twistIFn_mulIFn, ← fourierIFn_translateIFn, integral_mul_fourier, fourier_inversion]

/-- **A ball is a translate of the ball at `0`.** -/
theorem translateIFn_indBall (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) :
    translateIFn T n a ha (indBall T 0 c hc (fun _ => T.zero_mem_base) hcT) = indBall T a c hc ha hcT := by
  refine ifn_ext_valAt fun x => ?_
  have h' := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  rw [valAt_translateIFn h' a ha _ x hx, ifnBc_indBall, ifnBc_indBall]
  by_cases hxa : ∀ i, Valued.v (x i - a i) < Valued.v c
  · rw [valAt_indBall_mem _ _ _ _ _ _ _ (fun i => by simpa using hxa i), valAt_indBall_mem _ _ _ _ _ _ _ hxa]
  · rw [valAt_indBall_not_mem _ _ _ _ _ _ _ (fun h => hxa (fun i => by simpa using h i)),
      valAt_indBall_not_mem _ _ _ _ _ _ _ hxa]

end Translations

section ConvHelpers

variable {T : Setting M} {n : ℕ}

theorem twistIFn_zero (f : IFn T n) : twistIFn T 0 (fun _ => T.zero_mem_base) f = f :=
  ifn_ext fun x => by
    rw [valueKCC_twistIFn]
    have h0 : ∑ i, (0 : Fin n → VF M) i * x i = 0 := by simp
    rw [kccExp_congr _ h0, kccExp_zero, one_mul]

/-- **`∫ f = f̂(0)`.** -/
theorem integralIFn_eq_valAt_fourier (f : IFn T n) :
    integralIFn T n f = valAt (fourierIFn T n f) 0 (fun _ => T.zero_mem_base) := by
  rw [valAt_fourierIFn, fourierAt, LinearMap.comp_apply, twistIFn_zero]

theorem fourierIFn_reflIFn (f : IFn T n) : fourierIFn T n (reflIFn T n f) = reflIFn T n (fourierIFn T n f) := by
  rw [← fourier_inversion f, fourier_inversion (fourierIFn T n f)]

theorem ifnBc_reflIFn {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (f : IFn T n) :
    ifnBc h (reflIFn T n f) = reflIFn U n (ifnBc h f) := by
  rw [← fourier_inversion f, ifnBc_fourierIFn, ifnBc_fourierIFn, fourier_inversion]

/-- **`∫ f(-x) dx = ∫ f`.** -/
theorem integralIFn_reflIFn (f : IFn T n) : integralIFn T n (reflIFn T n f) = integralIFn T n f := by
  rw [integralIFn_eq_valAt_fourier, integralIFn_eq_valAt_fourier, fourierIFn_reflIFn, valAt_reflIFn]
  congr 1
  exact neg_zero

theorem integral_refl_mul (u v : IFn T n) :
    integralIFn T n (mulIFn T n (reflIFn T n u) v) = integralIFn T n (mulIFn T n u (reflIFn T n v)) := by
  rw [← integralIFn_reflIFn (mulIFn T n u (reflIFn T n v)), reflIFn_mulIFn, reflIFn_reflIFn]

theorem valAt_congr_pt (f : IFn T n) {p q : Fin n → VF M} (hpq : p = q) (hp : ∀ i, (p i).val ∈ (T.C.base : Set M))
    (hq : ∀ i, (q i).val ∈ (T.C.base : Set M)) : valAt f p hp = valAt f q hq := by
  subst hpq; rfl

theorem ifnBc_add' {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (f g : IFn T n) :
    ifnBc h (f + g) = ifnBc h f + ifnBc h g :=
  ifn_ext fun x => by
    rw [valueKCC_add, valueKCC_ifnBc, valueKCC_ifnBc, valueKCC_ifnBc, valueKCC_add, RingHom.map_add]

theorem ConstAt.add {r : VF M} {f g : IFn T n} (hf : ConstAt r f) (hg : ConstAt r g) : ConstAt r (f + g) :=
  fun U hTU x x' hx hx' hxx => by
    rw [ifnBc_add', valAt_add, valAt_add, hf U hTU x x' hx hx' hxx, hg U hTU x x' hx hx' hxx]

theorem ConstAt.refl {r : VF M} {f : IFn T n} (hf : ConstAt r f) : ConstAt r (reflIFn T n f) :=
  fun U hTU x x' hx hx' hxx => by
    rw [ifnBc_reflIFn, valAt_reflIFn, valAt_reflIFn]
    exact hf U hTU (-x) (-x') _ _ (fun i => by
      rw [Pi.neg_apply, Pi.neg_apply, show -x i - -x' i = -(x i - x' i) by ring, Valuation.map_neg]; exact hxx i)

theorem ConstAt.translate {r : VF M} {f : IFn T n} (w : Fin n → VF M) (hw : ∀ i, (w i).val ∈ (T.C.base : Set M))
    (hf : ConstAt r f) : ConstAt r (translateIFn T n w hw f) :=
  fun U hTU x x' hx hx' hxx => by
    rw [valAt_translateIFn hTU w hw f x hx, valAt_translateIFn hTU w hw f x' hx']
    exact hf U hTU _ _ _ _ (fun i => by
      rw [Pi.sub_apply, Pi.sub_apply, show x i - w i - (x' i - w i) = x i - x' i by ring]; exact hxx i)

theorem constAt_conv_indBall (g : IFn T n) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) :
    ConstAt c (convIFn T n g (indBall T 0 c hc (fun _ => T.zero_mem_base) hcT)) :=
  fun U hTU x x' hx hx' hxx => by
    rw [ifnBc_convIFn, ifnBc_indBall, valAt_convIFn_indBall, valAt_convIFn_indBall,
      indBall_congr x x' c c hc hc hx hx' _ _ rfl hxx]

theorem constAt_cBox (e r : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hre : Valued.v r ≤ Valued.v e) :
    ConstAt r (cBox (n := n) T e he heT) :=
  fun U hTU x x' hx hx' hxx => by
    rw [ifnBc_cBox]
    have key : ∀ y y' : Fin n → VF M, (∀ i, Valued.v (y i - y' i) < Valued.v r) → InBox e y → InBox e y' :=
      fun y y' hyy hy i => by
        have e1 : y' i = y i - (y i - y' i) := by ring
        rw [e1]; exact (Valuation.map_sub _ _ _).trans (max_le (hy i) ((hyy i).le.trans hre))
    by_cases hb : InBox e x
    · rw [valAt_cBox_mem _ _ _ _ _ hb, valAt_cBox_mem _ _ _ _ _ (key x x' hxx hb)]
    · have hb' : ¬ InBox e x' := fun h => hb (key x' x (fun i => by rw [Valuation.map_sub_swap]; exact hxx i) h)
      rw [valAt, valAt, valueKCC_cBox_not_mem _ _ _ _ hb, valueKCC_cBox_not_mem _ _ _ _ hb', map_zero, map_zero]

end ConvHelpers

/-- **The functional is additive.** -/
theorem Dist.funct_add {S : Setting M} {n : ℕ} (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (f g : IFn T n) : D.funct T hST (f + g) = D.funct T hST f + D.funct T hST g := by
  obtain ⟨sf⟩ := exists_sdata f
  obtain ⟨sg⟩ := exists_sdata g
  set r := minPt sf.r sg.r
  set e := maxPt sf.e₁ sg.e₁
  have hr0 : r ≠ 0 := minPt_ne_zero sf.hr0 sg.hr0
  have he0 : e ≠ 0 := maxPt_ne_zero sf.he₁0 sg.he₁0
  have hrT : r.val ∈ (T.C.base : Set M) := minPt_mem sf.hr sg.hr
  have heT : e.val ∈ (T.C.base : Set M) := maxPt_mem sf.he₁ sg.he₁
  have hsf : ∀ x, ¬ InBox e x → valueKCC f x = 0 := fun x hx =>
    Dist.suppIn_box sf.supp x (fun h => hx (fun i => (h i).trans (le_maxPt_left _ _)))
  have hsg : ∀ x, ¬ InBox e x → valueKCC g x = 0 := fun x hx =>
    Dist.suppIn_box sg.supp x (fun h => hx (fun i => (h i).trans (le_maxPt_right _ _)))
  have hcf : ConstAt r f := sf.const.mono (minPt_le_left _ _)
  have hcg : ConstAt r g := sg.const.mono (minPt_le_right _ _)
  rw [D.funct_eq T hST (f + g) r e hr0 he0 hrT heT (fun x hx => by rw [valueKCC_add, hsf x hx, hsg x hx, add_zero])
      (hcf.add hcg), D.funct_eq T hST f r e hr0 he0 hrT heT hsf hcf, D.funct_eq T hST g r e hr0 he0 hrT heT hsg hcg]
  unfold Dist.phi
  rw [mulIFn_add_left, map_add, mul_add]

theorem Dist.funct_neg {S : Setting M} {n : ℕ} (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (f : IFn T n) : D.funct T hST (-f) = -D.funct T hST f := by
  have h := D.funct_add T hST f (-f)
  rw [add_neg_cancel] at h
  have h0 : D.funct T hST 0 = 0 := by
    have h' := D.funct_add T hST 0 0
    rw [add_zero] at h'
    exact left_eq_add.mp h'
  rw [h0] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem Dist.funct_eq_of_vanishOff {S : Setting M} {n : ℕ} {D : Dist S n} {γ : VF M} (hD : D.VanishOff γ)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f g : IFn T n)
    (h : ∀ x, InBox γ x → valueKCC f x = valueKCC g x) : D.funct T hST f = D.funct T hST g := by
  have h1 := hD T hST (f - g) (fun x hx => by rw [sub_eq_add_neg, valueKCC_add, h x hx, ← valueKCC_add, add_neg_cancel,
    valueKCC_zero'])
  rw [sub_eq_add_neg, D.funct_add, D.funct_neg] at h1
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h1)

end FourierSection5.Bdd
