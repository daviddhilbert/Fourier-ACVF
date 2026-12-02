import FourierSection5.BoundedPieces

/-!
# Section 5 over `KRC^⋄`: the Fourier transform of a distribution

Tools: base change commutes with `f ↦ f̂` (`ifnBc_fourierIFn`); the multiplication formula `∫ k f̂ = ∫ k̂ f`
(`integral_mul_fourier`, from Plancherel and Fourier inversion); `𝟙̂_{𝔬(a, v(c))}` vanishes off `|b| ≤ |c|⁻¹` and is
constant at every radius `|r|` with `|r c| ≤ 1`, `|r aᵢ| ≤ 1` (`supp_fourier_indBall`, `constAt_fourier_indBall`);
for `f` with a representative supported in `|x| < |e|` and constant at radius `|r|`, `f̂` is constant at radius
`|e|⁻¹` and vanishes off `|b| ≤ |r|⁻¹` (`constAt_fourier_mk`, `supp_fourier_mk`, Proposition 4.10).

**Lemma 5.8** (`fourierDist`): the pieces `G_{c,e} = 𝐜_{-v(r)}ⁿ (𝔡_{r, c⁻¹})^` with `|r| = min(|c|⁻¹, |e|⁻¹)` define a
distribution `𝔡̂` with `𝔡̂(a, v(c)) = 𝔡'(𝟙̂_{𝔬(a, v(c))})` (`val_fourierDist`). **Theorem 5.10**
(`funct_fourierDist`): `𝔡̂'(f) = 𝔡'(f̂)` for every `f`. The transform of a regular distribution is regular:
`(𝔡_g)^ = 𝔡_ĝ` (`fourierDist_regDist`).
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

section FourierTools

variable {T : Setting M} {n : ℕ}

theorem ifnBc_fourierIFn {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (f : IFn T n) :
    ifnBc h (fourierIFn T n f) = fourierIFn U n (ifnBc h f) :=
  ifn_ext fun x => by
    rw [valueKCC_ifnBc, valueKCC_fourierIFn, valueKCC_fourierIFn, fourierAt_bc, ifnBc_ifnBc, ifnBc_ifnBc]

theorem valAt_fourierIFn (f : IFn T n) (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) :
    valAt (fourierIFn T n f) b hb = fourierAt T b hb f := by
  rw [valAt, valueKCC_fourierIFn, fourierAt_bc, ifnBc_ifnBc]
  exact congrArg _ (ifnBc_refl f)

/-- **The multiplication formula** `∫ k f̂ = ∫ k̂ f`. -/
theorem integral_mul_fourier (k h : IFn T n) :
    integralIFn T n (mulIFn T n k (fourierIFn T n h)) = integralIFn T n (mulIFn T n (fourierIFn T n k) h) := by
  have key : fourierIFn T n (reflIFn T n (fourierIFn T n h)) = h := by
    rw [← fourier_inversion (fourierIFn T n h), fourier_inversion, fourier_inversion, reflIFn_reflIFn]
  rw [plancherel k (fourierIFn T n h), key]

theorem kccBc_cPow {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) :
    kccBc h (toKCC T (cPow T n r hr hrT)) = toKCC U (cPow U n r hr (h hrT)) := by
  rw [kccBc_toKCC, cPow, cProd, map_prod]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cD]

theorem sub_mem_base' {c d : VF M} (hc : c.val ∈ (T.C.base : Set M)) (hd : d.val ∈ (T.C.base : Set M)) :
    (c - d).val ∈ (T.C.base : Set M) := by
  have := ec_add_mem T c (-d) hc (neg_mem_base hd)
  rwa [← sub_eq_add_neg] at this

theorem kccExp_eq_of_sub_mem {c d : VF M} (hc : c.val ∈ (T.C.base : Set M)) (hd : d.val ∈ (T.C.base : Set M))
    (h : c - d ∈ mmSet) : kccExp T c hc = kccExp T d hd := by
  have e : c = d + (c - d) := by ring
  rw [kccExp_congr hc e, kccExp_add d (c - d) hd (sub_mem_base' hc hd), kccExp_of_mem _ h, mul_one]

theorem v_mul_sub_lt {r a : VF M} {b b' : VF M} (hra : Valued.v r * Valued.v a ≤ 1)
    (hbb : Valued.v (b - b') < Valued.v r) : Valued.v (a * (b - b')) < 1 := by
  rw [map_mul]
  by_cases ha : a = 0
  · rw [ha, map_zero, zero_mul]; exact zero_lt_one
  · have hpos : 0 < Valued.v a := (Valuation.pos_iff _).mpr ha
    calc Valued.v a * Valued.v (b - b') < Valued.v a * Valued.v r := mul_lt_mul_of_pos_left hbb hpos
      _ = Valued.v r * Valued.v a := mul_comm _ _
      _ ≤ 1 := hra

/-- **`𝟙̂_{𝔬(a, v(c))}` is constant at radius `|r|`** for `|r c| ≤ 1` and `|r aᵢ| ≤ 1`. -/
theorem fourierAt_indBall_close (a b b' : Fin n → VF M) (c r : VF M) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M))
    (hb' : ∀ i, (b' i).val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M))
    (hrc : Valued.v r * Valued.v c ≤ 1) (hra : ∀ i, Valued.v r * Valued.v (a i) ≤ 1)
    (hbb : ∀ i, Valued.v (b i - b' i) < Valued.v r) :
    fourierAt T b hb (indBall T a c hc ha hcT) = fourierAt T b' hb' (indBall T a c hc ha hcT) := by
  have hsmall : ∀ i, Valued.v ((b i - b' i) * c) < 1 := fun i => by
    rw [mul_comm]; exact v_mul_sub_lt hrc (hbb i)
  have hin_iff : (∀ i, b i * c ∈ ooSet) ↔ (∀ i, b' i * c ∈ ooSet) := by
    constructor
    · intro h i
      have e1 : b' i * c = b i * c - (b i - b' i) * c := by ring
      rw [mem_ooSet_iff_v, e1]
      exact (Valuation.map_sub _ _ _).trans (max_le ((mem_ooSet_iff_v _).mp (h i)) (hsmall i).le)
    · intro h i
      have e1 : b i * c = b' i * c + (b i - b' i) * c := by ring
      rw [mem_ooSet_iff_v, e1]
      exact Valuation.map_add_le _ ((mem_ooSet_iff_v _).mp (h i)) (hsmall i).le
  by_cases hin : ∀ i, b i * c ∈ ooSet
  · rw [fourierAt_indBall_in _ _ _ _ _ _ _ hin, fourierAt_indBall_in _ _ _ _ _ _ _ (hin_iff.mp hin)]
    congr 1
    refine kccExp_eq_of_sub_mem _ _ ((mem_mmSet_iff_v _).mpr ?_)
    have e1 : (0 + ∑ i, a i * b i) - (0 + ∑ i, a i * b' i) = ∑ i, a i * (b i - b' i) := by
      rw [zero_add, zero_add, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    exact Valuation.map_sum_lt _ one_ne_zero (fun i _ => v_mul_sub_lt (hra i) (hbb i))
  · rw [fourierAt_indBall_out _ _ _ _ _ _ _ hin, fourierAt_indBall_out _ _ _ _ _ _ _ (fun h => hin (hin_iff.mpr h))]

theorem constAt_fourier_indBall (a : Fin n → VF M) (c r : VF M) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M))
    (hrc : Valued.v r * Valued.v c ≤ 1) (hra : ∀ i, Valued.v r * Valued.v (a i) ≤ 1) :
    ConstAt r (fourierIFn T n (indBall T a c hc ha hcT)) := by
  intro U hTU x x' hx hx' hxx
  rw [ifnBc_fourierIFn, valAt_fourierIFn, valAt_fourierIFn, ifnBc_indBall]
  exact fourierAt_indBall_close a x x' c r hc _ hx hx' _ hrc hra hxx

theorem inBox_inv_iff (c : VF M) (hc : c ≠ 0) (b : Fin n → VF M) :
    InBox c⁻¹ b ↔ ∀ i, b i * c ∈ ooSet := by
  have hpos : 0 < Valued.v c := (Valuation.pos_iff _).mpr hc
  refine forall_congr' fun i => ?_
  rw [mem_ooSet_iff_v, map_mul, map_inv₀, ← mul_le_mul_iff_of_pos_right hpos, inv_mul_cancel₀ hpos.ne']

theorem supp_fourier_indBall (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M)) (b : Fin n → VF M)
    (hb : ¬ InBox c⁻¹ b) : valueKCC (fourierIFn T n (indBall T a c hc ha hcT)) b = 0 := by
  rw [valueKCC_fourierIFn, ifnBc_indBall]
  exact fourierAt_indBall_out _ _ _ _ _ _ _ (fun h => hb ((inBox_inv_iff c hc b).mpr h))

/-- **`f̂` is constant at radius `|r|`** if `f` has a representative supported in `|x| < |e|` and `|r e| ≤ 1`. -/
theorem constAt_fourier_mk (F : IRep T n) {e r : VF M} (hsupp : XSupp e F.1) (hre : Valued.v r * Valued.v e ≤ 1) :
    ConstAt r (fourierIFn T n (Submodule.Quotient.mk F)) := by
  intro U hTU x x' hx hx' hxx
  rw [ifnBc_fourierIFn, valAt_fourierIFn, valAt_fourierIFn, ifnBc_mk]
  refine fourierAt_eq_of_close U hx hx' (fun i => ?_) (irepBc hTU F) (XSupp.funBc' hTU hsupp)
  exact (mul_le_mul_of_nonneg_right (hxx i).le zero_le).trans hre

/-- **`f̂` vanishes off `|b| ≤ |r|⁻¹`** if `f` has a representative constant at radius `|r|`. -/
theorem supp_fourier_mk (F : IRep T n) {r : VF M} (hr : r ≠ 0) (hconst : XConst r F.1) (b : Fin n → VF M)
    (hb : ¬ InBox r⁻¹ b) : valueKCC (fourierIFn T n (Submodule.Quotient.mk F)) b = 0 := by
  rw [valueKCC_fourierIFn, ifnBc_mk]
  have hb' : ∃ i, ¬ Valued.v (b i) ≤ Valued.v r⁻¹ := by
    by_contra h; push Not at h; exact hb h
  obtain ⟨i₀, hi₀⟩ := hb'
  push Not at hi₀
  have hpos : 0 < Valued.v r := (Valuation.pos_iff _).mpr hr
  refine fourierAt_eq_zero (ext0 T b) _ (irepBc (base_subset_ext0 T b) F) (XConst.funBc _ hconst) i₀ ?_
  rw [map_inv₀] at hi₀
  calc (1 : _) = (Valued.v r)⁻¹ * Valued.v r := (inv_mul_cancel₀ hpos.ne').symm
    _ < Valued.v (b i₀) * Valued.v r := mul_lt_mul_of_pos_right hi₀ hpos

end FourierTools

section FourierDist

theorem v_inv_le_inv {x y : VF M} (hx : x ≠ 0) (hxy : Valued.v x ≤ Valued.v y) : Valued.v y⁻¹ ≤ Valued.v x⁻¹ := by
  rw [map_inv₀, map_inv₀]; exact inv_anti₀ ((Valuation.pos_iff _).mpr hx) hxy

theorem v_inv_mul_le_one {x y : VF M} (hy : y ≠ 0) (h : Valued.v x ≤ Valued.v y) : Valued.v y⁻¹ * Valued.v x ≤ 1 := by
  rw [map_inv₀]
  calc (Valued.v y)⁻¹ * Valued.v x ≤ (Valued.v y)⁻¹ * Valued.v y := mul_le_mul_of_nonneg_left h zero_le
    _ = 1 := inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hy)

/-- The radius of the pieces of `𝔡̂`: `|r(c, e)| = min(|c|⁻¹, |e|⁻¹)`. -/
def fr (c e : VF M) : VF M := minPt c⁻¹ e⁻¹

theorem fr_ne_zero {c e : VF M} (hc : c ≠ 0) (he : e ≠ 0) : fr c e ≠ 0 :=
  minPt_ne_zero (inv_ne_zero hc) (inv_ne_zero he)

theorem fr_le_c (c e : VF M) : Valued.v (fr c e) ≤ Valued.v c⁻¹ := minPt_le_left _ _

theorem fr_le_e (c e : VF M) : Valued.v (fr c e) ≤ Valued.v e⁻¹ := minPt_le_right _ _

theorem fr_mem {T : Setting M} {c e : VF M} (hc : c.val ∈ (T.C.base : Set M)) (he : e.val ∈ (T.C.base : Set M)) :
    (fr c e).val ∈ (T.C.base : Set M) := minPt_mem (base_inv hc) (base_inv he)

theorem fr_mul_le {c e x : VF M} (he : e ≠ 0) (h : Valued.v x ≤ Valued.v e) :
    Valued.v (fr c e) * Valued.v x ≤ 1 :=
  (mul_le_mul_of_nonneg_right (fr_le_e c e) zero_le).trans (v_inv_mul_le_one he h)

theorem fr_mul_le_c {c e x : VF M} (hc : c ≠ 0) (h : Valued.v x ≤ Valued.v c) : Valued.v (fr c e) * Valued.v x ≤ 1 :=
  (mul_le_mul_of_nonneg_right (fr_le_c c e) zero_le).trans (v_inv_mul_le_one hc h)

variable {S : Setting M} {n : ℕ} (D : Dist S n)

/-- `𝐜_{-v(r)}ⁿ (𝔡_{r, c⁻¹})^` over `S⟨c, e⟩`, with `r = r(c, e)`: the pieces of `𝔡̂`. -/
def fourierPiece (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) : IFn (sce S c e) n :=
  toKCC _ (cPow _ n (fr c e) (fr_ne_zero hc he) (fr_mem (c_mem_sce S c e) (e_mem_sce S c e))) •
    fourierIFn _ n (ifnBc (sce_le (base_subset_ext0 S (pt2 c e)) (fr_mem (c_mem_sce S c e) (e_mem_sce S c e))
      (base_inv (c_mem_sce S c e))) (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc)))

/-- **The key identity**: `𝐜_{-v(r)}ⁿ ∫ (𝔡_{r,E})^ 𝟙_{𝔬(a, v(c))} = 𝔡'(𝟙̂_{𝔬(a, v(c))})` when the radius and the box
are admissible for `𝟙̂_{𝔬(a, v(c))}`. -/
theorem integral_fourier_ball (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (r E : VF M) (hr : r ≠ 0)
    (hE : E ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (hsupp : Valued.v c⁻¹ ≤ Valued.v E) (hrc : Valued.v r * Valued.v c ≤ 1)
    (hra : ∀ i, Valued.v r * Valued.v (a i) ≤ 1) :
    toKCC T (cPow T n r hr hrT) * integralIFn T n (mulIFn T n (fourierIFn T n (ifnBc (sce_le hST hrT hET)
      (D.fam r E hr hE))) (indBall T a c hc ha hcT)) = D.funct T hST (fourierIFn T n (indBall T a c hc ha hcT)) := by
  rw [mulIFn_comm, integral_mul_fourier, D.funct_eq T hST _ r E hr hE hrT hET
    (fun b hb => supp_fourier_indBall a c hc ha hcT b (fun h => hb (fun i => (h i).trans hsupp)))
    (constAt_fourier_indBall a c r hc ha hcT hrc hra)]
  rfl

theorem integral_fourierPiece (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : VF M) (hc : c ≠ 0)
    (he : e ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (k : IFn T n) :
    integralIFn T n (mulIFn T n (ifnBc (sce_le hST hcT heT) (fourierPiece D c e hc he)) k) =
      toKCC T (cPow T n (fr c e) (fr_ne_zero hc he) (fr_mem hcT heT)) * integralIFn T n (mulIFn T n
        (fourierIFn T n (ifnBc (sce_le hST (fr_mem hcT heT) (base_inv hcT))
          (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc)))) k) := by
  rw [fourierPiece, ifnBc_kccSmul, ifnBc_fourierIFn, ifnBc_ifnBc, mulIFn_kccSmul_left, integralIFn_smul, kccBc_cPow]

theorem integral_fourierPiece_ball (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : VF M) (hc : c ≠ 0)
    (he : e ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c₀ : VF M) (hc₀ : c₀ ≠ 0) (hc₀T : c₀.val ∈ (T.C.base : Set M))
    (h1 : Valued.v c₀⁻¹ ≤ Valued.v c⁻¹) (h2 : Valued.v (fr c e) * Valued.v c₀ ≤ 1) (hbox : InBox e a) :
    integralIFn T n (mulIFn T n (ifnBc (sce_le hST hcT heT) (fourierPiece D c e hc he)) (indBall T a c₀ hc₀ ha hc₀T)) =
      D.funct T hST (fourierIFn T n (indBall T a c₀ hc₀ ha hc₀T)) := by
  rw [integral_fourierPiece D T hST c e hc he hcT heT]
  exact integral_fourier_ball D T hST _ _ _ _ (fr_mem hcT heT) (base_inv hcT) a ha c₀ hc₀ hc₀T h1 h2 (fun i => fr_mul_le he (hbox i))

/-- **The pieces of the Fourier transform of a distribution.** -/
def fourierPieces : Pieces S n where
  piece := fourierPiece D
  cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T a ha hv hb hb' := by
    rw [integral_fourierPiece_ball D T hST c' e' hc' he' hc'T he'T a ha c hc hcT (by rw [map_inv₀, map_inv₀, hv])
        (fr_mul_le_c hc' hv.symm.le) hb',
      integral_fourierPiece_ball D T hST c e hc he hcT heT a ha c hc hcT le_rfl (fr_mul_le_c hc le_rfl) hb]
  cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc hce hbox := by
    rw [integral_fourierPiece_ball D T hST c' e hc' he hc'T heT a ha c hc hcT (v_inv_le_inv hc' hcc)
        (fr_mul_le he hce) hbox,
      integral_fourierPiece_ball D T hST c e hc he hcT heT a ha c hc hcT le_rfl (fr_mul_le_c hc le_rfl) hbox]
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    by_cases hc₁ : c₁ = 0
    · refine ⟨0, fun T hST c hc hcT a ha h₂ h₁ _ => ?_⟩
      exfalso
      rw [hc₁, map_zero] at h₁
      exact (Valuation.ne_zero_iff _).mpr hc₂ (le_antisymm (h₂.trans h₁) zero_le)
    have hr₀S : (fr c₁ e).val ∈ (S.C.base : Set M) := fr_mem hc₁S heS
    have hE₀S : (c₂⁻¹).val ∈ (S.C.base : Set M) := base_inv hc₂S
    have hdown : ((sce S (fr c₁ e) c₂⁻¹).C.base : Set M) ⊆ S.C.base :=
      ext0_le_self (pt2 (fr c₁ e) c₂⁻¹) (fun j => by fin_cases j <;> assumption)
    refine ⟨toKCC S (cPow S n (fr c₁ e) (fr_ne_zero hc₁ he) hr₀S) • fourierIFn S n (ifnBc hdown
      (D.fam (fr c₁ e) c₂⁻¹ (fr_ne_zero hc₁ he) (inv_ne_zero hc₂))), fun T hST c hc hcT a ha h₂ h₁ hbox => ?_⟩
    rw [integral_fourierPiece_ball D T hST c e hc he hcT (hST heS) a ha c hc hcT le_rfl (fr_mul_le_c hc le_rfl) hbox,
      ifnBc_kccSmul, ifnBc_fourierIFn, ifnBc_ifnBc, mulIFn_kccSmul_left, integralIFn_smul, kccBc_cPow]
    exact integral_fourier_ball D T hST _ _ _ _ (hST hr₀S) (hST hE₀S) a ha c hc hcT (v_inv_le_inv hc₂ h₂)
      ((mul_le_mul_of_nonneg_right (fr_le_c c₁ e) zero_le).trans (v_inv_mul_le_one hc₁ h₁)) (fun i => fr_mul_le he (hbox i))

/-- **The Fourier transform of a distribution** (Lemma 5.8 in the bounded setting). -/
def fourierDist : Dist S n := (fourierPieces D).toDist

/-- **`𝔡̂'(f) = 𝔡'(f̂)`** for every `f ∈ 𝒮_n` over every `T ⊇ S`. -/
theorem funct_fourierDist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) :
    (fourierDist D).funct T hST f = D.funct T hST (fourierIFn T n f) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  obtain ⟨FD⟩ := exists_fourierData F.1
  have hs := Dist.suppIn_box (suppIn_mk (F := F) FD.supp)
  have hcf := constAt_mk (F := F) FD.const
  rw [fourierDist, Pieces.funct_toDist _ T hST _ FD.r FD.e₁ FD.hr0 FD.he₁0 FD.hr FD.he₁ hs hcf]
  show integralIFn T n (mulIFn T n _ (ifnBc _ (fourierPiece D FD.r FD.e₁ FD.hr0 FD.he₁0))) = _
  rw [mulIFn_comm, integral_fourierPiece D T hST FD.r FD.e₁ FD.hr0 FD.he₁0 FD.hr FD.he₁, mulIFn_comm, integral_mul_fourier,
    D.funct_eq T hST _ (fr FD.r FD.e₁) FD.r⁻¹ (fr_ne_zero FD.hr0 FD.he₁0) (inv_ne_zero FD.hr0) (fr_mem FD.hr FD.he₁) (base_inv FD.hr)
      (supp_fourier_mk F FD.hr0 FD.const) (constAt_fourier_mk F FD.supp (fr_mul_le FD.he₁0 le_rfl))]
  rfl

/-- **`𝔡̂(a, v(c)) = 𝔡'(𝟙̂_{𝔬(a, v(c))})`.** -/
theorem val_fourierDist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) :
    (fourierDist D).val T hST a ha c hc hcT e he heT = D.funct T hST (fourierIFn T n (indBall T a c hc ha hcT)) := by
  rw [fourierDist, Pieces.val_toDist _ T hST a ha c hc hcT e he heT hae]
  exact integral_fourierPiece_ball D T hST c e hc he hcT heT a ha c hc hcT le_rfl (fr_mul_le_c hc le_rfl) hae

/-- **The Fourier transform of a regular distribution is regular**: `(𝔡_g)^ = 𝔡_ĝ`. -/
theorem fourierDist_regDist (g : IFn S n) : fourierDist (regDist g) = regDist (fourierIFn S n g) := by
  refine Dist.ext_funct fun T hST f => ?_
  rw [funct_fourierDist, funct_regDist, funct_regDist, ifnBc_fourierIFn, integral_mul_fourier]

end FourierDist

end FourierSection5.Bdd
