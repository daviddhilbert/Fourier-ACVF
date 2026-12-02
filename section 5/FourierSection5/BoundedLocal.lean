import FourierSection5.BoundedConvDist

/-!
# Section 5 over `KRC^⋄`: Lemma 5.14 and Theorem 5.19 in local form

With `h` required to be integrable (`h ∈ ifn`), Lemma 5.14 fails over `KRC^⋄` (`fourier_dirac_not_regular`); with
`h ∈ ifn^a_n`, as in the paper, it is `Dist.lemma_5_14`. Local form, proved here:
for `𝔡` supported in `|x| ≤ |γ|` and every box `U = {|b| ≤ |ε|}` (`ε` a point of the base), **`𝟙_U 𝔡̂ = 𝔡_{h_U}`**
with `h_U = 𝟙_U ĝ ∈ ifn`, `g = 𝐜_{-v(r)}ⁿ 𝟙_{|x| ≤ |γ|} 𝔡_{r,γ}`, `|r| = min(|ε|⁻¹, |γ|)`, so `h_U(b) = 𝔡'(exp_b 𝟙_{|x| ≤ |γ|})`
(`fourierDist_local_regular`, `valAt_fourier_lrFun`). **Theorem 5.19, local form** (`fourier_convDist_local`):
`𝟙_U 𝓕(𝔡₁ * 𝔡₂) = h_U 𝔡̂₂`.

Tools: twists of functions supported in a box are constant in the frequency (`twistIFn_eq_of_supp`,
`constAt_fourier_of_supp`), `f̂` is `KCC^⋄`-linear, `k̂` vanishes off `|b| ≤ |r|⁻¹` for `k` constant at radius `|r|`
(`supp_fourier_of_constAt`, from the averaging identity and `𝟙̂_{𝔬(0, v(r))}`), constancy of twists.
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

section LocalRegular

variable {T : Setting M} {n : ℕ}

/-- `k exp_b = k exp_{b'}` for `k` supported in `|x| ≤ |ε|` and `|b - b'| |ε| < 1`. -/
theorem twistIFn_eq_of_supp (k : IFn T n) (ε : VF M) (hk : ∀ x, ¬ InBox ε x → valueKCC k x = 0) (b b' : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (hb' : ∀ i, (b' i).val ∈ (T.C.base : Set M))
    (hbb : ∀ i, Valued.v (b i - b' i) * Valued.v ε < 1) : twistIFn T b hb k = twistIFn T b' hb' k := by
  refine ifn_ext fun x => ?_
  rw [valueKCC_twistIFn, valueKCC_twistIFn]
  by_cases hx : InBox ε x
  · congr 1
    refine kccExp_eq_of_sub_mem _ _ ((mem_mmSet_iff_v _).mpr ?_)
    have e1 : ∑ i, b i * x i - ∑ i, b' i * x i = ∑ i, (b i - b' i) * x i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    refine Valuation.map_sum_lt _ one_ne_zero (fun i _ => ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hx i) zero_le) (hbb i)
  · rw [hk x hx, mul_zero, mul_zero]

/-- **`k̂` is constant at radius `|r|`** for `k` supported in `|x| ≤ |ε|` and `|r ε| ≤ 1`. -/
theorem constAt_fourier_of_supp (k : IFn T n) (ε r : VF M) (hε : ε ≠ 0) (hk : ∀ x, ¬ InBox ε x → valueKCC k x = 0)
    (hrε : Valued.v r * Valued.v ε ≤ 1) : ConstAt r (fourierIFn T n k) := by
  intro U hTU x x' hx hx' hxx
  have hpos : 0 < Valued.v ε := (Valuation.pos_iff _).mpr hε
  rw [ifnBc_fourierIFn, valAt_fourierIFn, valAt_fourierIFn, fourierAt, fourierAt, LinearMap.comp_apply,
    LinearMap.comp_apply, twistIFn_eq_of_supp _ ε (supp_bc hTU hk) x x' hx hx' (fun i => lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (hxx i) hpos) hrε)]

theorem twistIFn_kccSmul (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (c : KCC T) (k : IFn T n) :
    twistIFn T b hb (c • k) = c • twistIFn T b hb k :=
  ifn_ext fun x => by
    rw [valueKCC_twistIFn, valueKCC_kccSmul, valueKCC_kccSmul, valueKCC_twistIFn, mul_left_comm]

/-- **The Fourier transform is `KCC^⋄`-linear.** -/
theorem fourierIFn_kccSmul (c : KCC T) (k : IFn T n) : fourierIFn T n (c • k) = c • fourierIFn T n k :=
  ifn_ext fun b => by
    rw [valueKCC_fourierIFn, valueKCC_kccSmul, valueKCC_fourierIFn, ifnBc_kccSmul, fourierAt, LinearMap.comp_apply,
      twistIFn_kccSmul, integralIFn_smul]
    rfl

/-- **`k̂` vanishes off `|b| ≤ |r|⁻¹`** for `k` constant at radius `|r|`. -/
theorem supp_fourier_of_constAt (k : IFn T n) (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (hk : ConstAt r k) (b : Fin n → VF M) (hb : ¬ InBox r⁻¹ b) : valueKCC (fourierIFn T n k) b = 0 := by
  have e : valueKCC (fourierIFn T n (convIFn T n k (indBall T 0 r hr (fun _ => T.zero_mem_base) hrT))) b =
      valueKCC (fourierIFn T n (toKCC T (oPow' T n r hr hrT) • k)) b := by
    rw [convIFn_indBall_of_constAt k r hr hrT hk]
  rw [fourierIFn_convIFn, fourierIFn_kccSmul, valueKCC_mulIFn, valueKCC_kccSmul,
    supp_fourier_indBall 0 r hr _ hrT b hb, mul_zero, kccBc_toKCC] at e
  have hu : toKCC (ext0 T b) (Bounded.baseChangeKRC T.hc G (base_subset_ext0 T b) (oPow' T n r hr hrT)) *
      toKCC (ext0 T b) (Bounded.baseChangeKRC T.hc G (base_subset_ext0 T b) (cPow T n r hr hrT)) = 1 := by
    rw [← map_mul, ← map_mul, oPow'_mul_cPow, map_one, map_one]
  calc valueKCC (fourierIFn T n k) b
      = (toKCC (ext0 T b) (Bounded.baseChangeKRC T.hc G (base_subset_ext0 T b) (cPow T n r hr hrT)) *
          toKCC (ext0 T b) (Bounded.baseChangeKRC T.hc G (base_subset_ext0 T b) (oPow' T n r hr hrT))) *
          valueKCC (fourierIFn T n k) b := by rw [mul_comm (toKCC _ _), hu, one_mul]
    _ = 0 := by rw [mul_assoc, ← e, mul_zero]

/-- The radius `|r| = min(|ε|⁻¹, |γ|)`. -/
abbrev lrRad (ε γ : VF M) : VF M := minPt ε⁻¹ γ

theorem lrRad_mul_le (ε γ : VF M) (hε : ε ≠ 0) : Valued.v (lrRad ε γ) * Valued.v ε ≤ 1 :=
  (mul_le_mul_of_nonneg_right (minPt_le_left _ _) zero_le).trans (v_inv_mul_le_one hε le_rfl)

theorem mulIFn_rot (A B C : IFn T n) : mulIFn T n (mulIFn T n A B) C = mulIFn T n B (mulIFn T n C A) := by
  rw [mulIFn_comm A B, mulIFn_assoc, mulIFn_comm A C]

variable {S : Setting M} (D : Dist S n) {γ : VF M} (hγ : γ ≠ 0) (hγS : γ.val ∈ (S.C.base : Set M))
  (ε : VF M) (hε : ε ≠ 0) (hεS : ε.val ∈ (S.C.base : Set M))

/-- `g = 𝐜_{-v(r)}ⁿ 𝟙_{|x| ≤ |γ|} 𝔡_{r,γ}` over `S`. -/
def lrFun : IFn S n :=
  toKCC S (cPow S n (lrRad ε γ) (minPt_ne_zero (inv_ne_zero hε) hγ) (minPt_mem (base_inv hεS) hγS)) •
    mulIFn S n (cBox S γ hγ hγS) (ifnBc (ext0_le_self (pt2 (lrRad ε γ) γ)
      (fun j => by fin_cases j; exacts [minPt_mem (base_inv hεS) hγS, hγS]))
      (D.fam (lrRad ε γ) γ (minPt_ne_zero (inv_ne_zero hε) hγ) hγ))

/-- **The function of the local form of Lemma 5.14**: `h_U = 𝟙_{|b| ≤ |ε|} ĝ`, `h_U(b) = 𝔡'(exp_b 𝟙_{|x| ≤ |γ|})`. -/
def lrH : IFn S n := mulIFn S n (cBox S ε hε hεS) (fourierIFn S n (lrFun D hγ hγS ε hε hεS))

/-- **Lemma 5.14, local form** (with `h` required to be integrable the global form fails, see
`fourier_dirac_not_regular`; with `h ∈ ifn^a_n` it is `Dist.lemma_5_14`): if `supp 𝔡 ⊆ 𝔠(0, v(γ))`, then for every box `U = {|b| ≤ |ε|}` with `ε` a point of the base,
`𝟙_U 𝔡̂ = 𝔡_{h_U}` with `h_U ∈ ifn(VFⁿ)`. -/
theorem fourierDist_local_regular (hD : D.VanishOff γ) :
    prodDist (fourierDist D) (cBox S ε hε hεS) = regDist (lrH D hγ hγS ε hε hεS) := by
  refine Dist.ext_funct fun T hST f => ?_
  have hr : lrRad ε γ ≠ 0 := minPt_ne_zero (inv_ne_zero hε) hγ
  have hrT : (lrRad ε γ).val ∈ (T.C.base : Set M) := hST (minPt_mem (base_inv hεS) hγS)
  set φ := fourierIFn T n (mulIFn T n f (cBox T ε hε (hST hεS))) with hφ
  have hsupp : ∀ x, ¬ InBox ε x → valueKCC (mulIFn T n f (cBox T ε hε (hST hεS))) x = 0 := fun x hx => by
    rw [valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, mul_zero]
  have hcφ : ConstAt (lrRad ε γ) φ := constAt_fourier_of_supp _ ε _ hε hsupp (lrRad_mul_le ε γ hε)
  rw [funct_prodDist, ifnBc_cBox, funct_fourierDist, funct_regDist, lrH, lrFun, ifnBc_mulIFn, ifnBc_cBox,
    ifnBc_fourierIFn, ← mulIFn_assoc, integral_mul_fourier, ← hφ, ifnBc_kccSmul, ifnBc_mulIFn, ifnBc_cBox, ifnBc_ifnBc,
    kccBc_cPow, mulIFn_comm φ, mulIFn_kccSmul_left, integralIFn_smul, mulIFn_rot]
  rw [integral_piece_funct D T hST (lrRad ε γ) γ hr hγ hrT (hST hγS) _
    (hcφ.mul (constAt_cBox γ _ hγ (hST hγS) (minPt_le_right _ _))) (minPt_le_right _ _)]
  refine (D.funct_eq_of_vanishOff hD T hST _ _ (fun x hx => ?_))
  rw [valueKCC_mulIFn, valueKCC_mulIFn, valueKCC_cBox_mem _ _ _ _ hx, mul_one, mul_one]

end LocalRegular

/-! ### Theorem 5.19, local form -/

section Thm519

variable {T : Setting M} {n : ℕ}

theorem ConstAt.twist {r : VF M} {k : IFn T n} (hk : ConstAt r k) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (hrb : ∀ i, Valued.v r * Valued.v (b i) ≤ 1) :
    ConstAt r (twistIFn T b hb k) := by
  intro U hTU x x' hx hx' hxx
  rw [valAt_twistIFn hTU b hb k x hx, valAt_twistIFn hTU b hb k x' hx', hk U hTU x x' hx hx' hxx]
  congr 1
  refine kccExp_eq_of_sub_mem _ _ ((mem_mmSet_iff_v _).mpr ?_)
  have e1 : ∑ i, b i * x i - ∑ i, b i * x' i = ∑ i, b i * (x i - x' i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  exact Valuation.map_sum_lt _ one_ne_zero (fun i _ => v_mul_sub_lt (hrb i) (hxx i))

theorem twistIFn_of_vanish (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (G' : IFn T n) (E : VF M)
    (hE : E ≠ 0) (hET : E.val ∈ (T.C.base : Set M)) (hG : ∀ x, ¬ InBox E x → valueKCC G' x = 0) :
    twistIFn T b hb G' = mulIFn T n G' (twistIFn T b hb (cBox T E hE hET)) := by
  rw [← twistIFn_mulIFn]
  congr 1
  rw [mulIFn_cBox_of_supp G' E hE hET hG]

variable {S : Setting M} (D : Dist S n) {γ : VF M} (hγ : γ ≠ 0) (hγS : γ.val ∈ (S.C.base : Set M))

/-- **`(𝐜_{-v(ρ)}ⁿ 𝔡_{ρ,E})^(b) = 𝔡'(exp_b 𝟙_{|x| ≤ |γ|})`** for `𝔡` supported in `|x| ≤ |γ|` and admissible `ρ`, `E`. -/
theorem valAt_fourier_piece (hD : D.VanishOff γ) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (ρ E : VF M)
    (hρ : ρ ≠ 0) (hE : E ≠ 0) (hρT : ρ.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M))
    (hγE : Valued.v γ ≤ Valued.v E) (hρE : Valued.v ρ ≤ Valued.v E) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (hρb : ∀ i, Valued.v ρ * Valued.v (b i) ≤ 1) :
    valAt (fourierIFn T n (toKCC T (cPow T n ρ hρ hρT) • ifnBc (sce_le hST hρT hET) (D.fam ρ E hρ hE))) b hb =
      D.funct T hST (twistIFn T b hb (cBox T γ hγ (hST hγS))) := by
  rw [valAt_fourierIFn, fourierAt, LinearMap.comp_apply, twistIFn_kccSmul, integralIFn_smul,
    twistIFn_of_vanish b hb _ E hE hET (supp_bc _ (D.vanish ρ E hρ hE)),
    integral_piece_funct D T hST ρ E hρ hE hρT hET _ (((constAt_cBox E ρ hE hET hρE)).twist b hb hρb) hρE]
  refine D.funct_eq_of_vanishOff hD T hST _ _ (fun x hx => ?_)
  rw [valueKCC_mulIFn, valueKCC_twistIFn, valueKCC_twistIFn, valueKCC_cBox_mem _ _ _ _ (fun i => (hx i).trans hγE),
    valueKCC_cBox_mem _ _ _ _ hx, mul_one]

theorem valAt_fourier_lrFun (hD : D.VanishOff γ) (ε : VF M) (hε : ε ≠ 0) (hεS : ε.val ∈ (S.C.base : Set M))
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M))
    (hbε : InBox ε b) :
    valAt (fourierIFn T n (ifnBc hST (lrFun D hγ hγS ε hε hεS))) b hb =
      D.funct T hST (twistIFn T b hb (cBox T γ hγ (hST hγS))) := by
  have hr : lrRad ε γ ≠ 0 := minPt_ne_zero (inv_ne_zero hε) hγ
  have hrT : (lrRad ε γ).val ∈ (T.C.base : Set M) := hST (minPt_mem (base_inv hεS) hγS)
  have hrb : ∀ i, Valued.v (lrRad ε γ) * Valued.v (b i) ≤ 1 := fun i =>
    (mul_le_mul_of_nonneg_left (hbε i) zero_le).trans (lrRad_mul_le ε γ hε)
  rw [lrFun, ifnBc_kccSmul, ifnBc_mulIFn, ifnBc_cBox, ifnBc_ifnBc, kccBc_cPow, mulIFn_comm,
    mulIFn_cBox_of_supp _ γ hγ (hST hγS) (supp_bc _ (D.vanish _ _ hr hγ))]
  exact valAt_fourier_piece D hγ hγS hD T hST _ γ hr hγ hrT (hST hγS) le_rfl (minPt_le_right _ _) b hb hrb

theorem supp_lrFun (ε : VF M) (hε : ε ≠ 0) (hεS : ε.val ∈ (S.C.base : Set M)) :
    ∀ x, ¬ InBox γ x → valueKCC (lrFun D hγ hγS ε hε hεS) x = 0 := fun x hx => by
  rw [lrFun, valueKCC_kccSmul, valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, zero_mul, mul_zero]

/-- **Theorem 5.19, local form** (with the local form of Lemma 5.14):
for `𝔡₁` supported in `|x| ≤ |γ|` and every box `U = {|b| ≤ |ε|}`, `𝟙_U 𝓕(𝔡₁ * 𝔡₂) = h_U 𝔡̂₂`, where `𝟙_U 𝔡̂₁ = 𝔡_{h_U}`
(`fourierDist_local_regular`). -/
theorem fourier_convDist_local (D₂ : Dist S n) (hD : D.VanishOff γ) (ε : VF M) (hε : ε ≠ 0)
    (hεS : ε.val ∈ (S.C.base : Set M)) :
    prodDist (fourierDist (convDist D D₂ hγ hγS hD)) (cBox S ε hε hεS) =
      prodDist (fourierDist D₂) (lrH D hγ hγS ε hε hεS) := by
  refine Dist.ext_funct fun T hST f => ?_
  obtain ⟨sd⟩ := exists_sdata f
  have hεT := hST hεS
  have hγT := hST hγS
  set ρ := lrRad ε γ with hρdef
  have hρ : ρ ≠ 0 := minPt_ne_zero (inv_ne_zero hε) hγ
  have hρT : ρ.val ∈ (T.C.base : Set M) := hST (minPt_mem (base_inv hεS) hγS)
  set rs := minPt (minPt sd.r ε) γ⁻¹ with hrsdef
  have hrs : rs ≠ 0 := minPt_ne_zero (minPt_ne_zero sd.hr0 hε) (inv_ne_zero hγ)
  have hrsT : rs.val ∈ (T.C.base : Set M) := minPt_mem (minPt_mem sd.hr hεT) (base_inv hγT)
  have hrs1 : Valued.v rs ≤ Valued.v sd.r := (minPt_le_left _ _).trans (minPt_le_left _ _)
  have hrs2 : Valued.v rs ≤ Valued.v ε := (minPt_le_left _ _).trans (minPt_le_right _ _)
  have hrs3 : Valued.v rs ≤ Valued.v γ⁻¹ := minPt_le_right _ _
  set e := rs⁻¹ with hedef
  have he : e ≠ 0 := inv_ne_zero hrs
  have heT : e.val ∈ (T.C.base : Set M) := base_inv hrsT
  set k := mulIFn T n f (cBox T ε hε hεT) with hkdef
  set g := ifnBc hST (lrFun D hγ hγS ε hε hεS) with hgdef
  set H := mulIFn T n (cBox T ε hε hεT) (fourierIFn T n g) with hHdef
  set k₂ := mulIFn T n f H with hk₂def
  have hk_supp : ∀ x, ¬ InBox ε x → valueKCC k x = 0 := fun x hx => by
    rw [hkdef, valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, mul_zero]
  have hk₂_supp : ∀ x, ¬ InBox ε x → valueKCC k₂ x = 0 := fun x hx => by
    rw [hk₂def, hHdef, valueKCC_mulIFn, valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, zero_mul, mul_zero]
  have hFg : ConstAt γ⁻¹ (fourierIFn T n g) :=
    constAt_fourier_of_supp g γ γ⁻¹ hγ (supp_bc hST (supp_lrFun D hγ hγS ε hε hεS)) (v_inv_mul_le_one hγ le_rfl)
  have hk_const : ConstAt rs k := (sd.const.mono hrs1).mul (constAt_cBox ε rs hε hεT hrs2)
  have hk₂_const : ConstAt rs k₂ :=
    (sd.const.mono hrs1).mul ((constAt_cBox ε rs hε hεT hrs2).mul (hFg.mono hrs3))
  have hFk_const : ConstAt ρ (fourierIFn T n k) := constAt_fourier_of_supp k ε ρ hε hk_supp (lrRad_mul_le ε γ hε)
  have hFk₂_const : ConstAt ρ (fourierIFn T n k₂) :=
    constAt_fourier_of_supp k₂ ε ρ hε hk₂_supp (lrRad_mul_le ε γ hε)
  have hFk_supp := supp_fourier_of_constAt k rs hrs hrsT hk_const
  have hFk₂_supp := supp_fourier_of_constAt k₂ rs hrs hrsT hk₂_const
  have hE₁T : (maxPt ρ γ).val ∈ (T.C.base : Set M) := maxPt_mem hρT hγT
  have hE₁ : maxPt ρ γ ≠ 0 := maxPt_ne_zero hρ hγ
  have hE₂T : (bigBox ρ e γ).val ∈ (T.C.base : Set M) := maxPt_mem (maxPt_mem hρT heT) hγT
  have hE₂ : bigBox ρ e γ ≠ 0 := maxPt_ne_zero (maxPt_ne_zero hρ he) hγ
  set G₁ := toKCC T (cPow T n ρ hρ hρT) • ifnBc (sce_le hST hρT hE₁T) (D.fam ρ (maxPt ρ γ) hρ hE₁) with hG₁def
  set G₂ := toKCC T (cPow T n ρ hρ hρT) • ifnBc (sce_le hST hρT hE₂T) (D₂.fam ρ (bigBox ρ e γ) hρ hE₂) with hG₂def
  -- the local function: `𝟙_U Ĝ₁ = 𝟙_U ĝ`
  have hL5 : mulIFn T n (cBox T ε hε hεT) (fourierIFn T n G₁) = H := by
    refine ifn_ext_valAt fun x => ?_
    have h₀ := base_subset_ext0 T x
    have hx := coord_mem_ext0 (S := T) x
    rw [hHdef, ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_cBox]
    by_cases hxε : InBox ε x
    · congr 1
      rw [ifnBc_fourierIFn, ifnBc_fourierIFn, hG₁def, hgdef, ifnBc_kccSmul, ifnBc_ifnBc, kccBc_cPow, ifnBc_ifnBc,
        valAt_fourier_piece D hγ hγS hD _ (hST.trans h₀) ρ (maxPt ρ γ) hρ hE₁ (h₀ hρT) (h₀ hE₁T) (le_maxPt_right ρ γ)
          (le_maxPt_left ρ γ) x hx (fun i => (mul_le_mul_of_nonneg_left (hxε i) zero_le).trans (lrRad_mul_le ε γ hε)),
        valAt_fourier_lrFun D hγ hγS hD ε hε hεS _ (hST.trans h₀) x hx hxε]
    · rw [show valAt (cBox (ext0 T x) ε hε (h₀ hεT)) x hx = 0 by
        rw [valAt, valueKCC_cBox_not_mem _ _ _ _ hxε, map_zero], zero_mul, zero_mul]
  have hH : ifnBc hST (lrH D hγ hγS ε hε hεS) = H := by
    rw [lrH, ifnBc_mulIFn, ifnBc_cBox, ifnBc_fourierIFn]
  rw [funct_prodDist, ifnBc_cBox, funct_fourierDist, funct_prodDist, funct_fourierDist, ← hkdef, hH, ← hk₂def]
  rw [convDist, Pieces.funct_toDist _ T hST _ ρ e hρ he hρT heT hFk_supp hFk_const]
  show integralIFn T n (mulIFn T n _ (ifnBc _ (convPiece D D₂ hγ hγS ρ e hρ he))) = _
  rw [ifnBc_convPiece D D₂ hγ hγS T hST ρ e hρ he hρT heT, ← hG₁def, ← hG₂def, mulIFn_comm, integral_mul_fourier,
    fourierIFn_convIFn]
  have hre : mulIFn T n (mulIFn T n (fourierIFn T n G₁) (fourierIFn T n G₂)) k =
      mulIFn T n (fourierIFn T n G₂) (mulIFn T n f (mulIFn T n (cBox T ε hε hεT) (fourierIFn T n G₁))) :=
    ifn_ext fun x => by simp only [hkdef, valueKCC_mulIFn]; ring
  rw [hre, hL5, ← hk₂def, ← integral_mul_fourier, hG₂def, mulIFn_kccSmul_left, integralIFn_smul,
    integral_piece_funct D₂ T hST ρ _ hρ hE₂ hρT hE₂T _ hFk₂_const (le_bigBox_c ρ e γ),
    mulIFn_cBox_of_supp _ _ hE₂ hE₂T (fun x hx => hFk₂_supp x (fun h => hx (fun i => (h i).trans (le_bigBox_e ρ e γ))))]

end Thm519

end FourierSection5.Bdd
