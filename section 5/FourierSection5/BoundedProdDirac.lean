import FourierSection5.BoundedFourierDist

/-!
# Section 5 over `KRC^⋄`: products with functions, the Dirac distribution, and Lemma 5.14

**Definition 5.15** (`prodDist D h`, for `h ∈ ifn(VFⁿ)`): the pieces `𝐜_{-v(r)}ⁿ h 𝔡_{r, e_h}` (`|r| = min(|c|, |r_h|)`,
with radii `r_h`, `e_h` of constancy and support of `h`); `(h 𝔡)'(f) = 𝔡'(f h)` (`funct_prodDist`).

**The Dirac distribution** `δ_{a₀}` (`dirac`, pieces `𝐜_{-v(c)}ⁿ 𝟙_{𝔬(a₀, v(c))}`): `δ_{a₀}'(f) = f(a₀)` (`funct_dirac`),
and `δ̂₀(a, v(c)) = 𝐨_{v(c)}ⁿ` (`val_fourier_dirac_zero`).

**Lemma 5.14 with `h ∈ ifn(VFⁿ)` fails** (`fourier_dirac_not_regular`, `n ≥ 1`; with `h ∈ ifn^a_n`, as in the paper, it
is `Dist.lemma_5_14`): `δ₀` has support `{0}` but `δ̂₀` is not `𝔡_h` for any `h ∈ ifn(VFⁿ)`: every such `h` has bounded support, while `δ̂₀(a, v(c)) = 𝐨_{v(c)}ⁿ` is a unit of the
nonzero ring `KCC^⋄` (`kcc_nontrivial`, from Section 3's `kccExp_eq_iff`) for every `a`.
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

section ConstTools

variable {T : Setting M} {n : ℕ}

theorem ConstAt.mono {r r' : VF M} {f : IFn T n} (h : ConstAt r f) (hrr : Valued.v r' ≤ Valued.v r) : ConstAt r' f :=
  fun U hTU x x' hx hx' hxx => h U hTU x x' hx hx' (fun i => lt_of_lt_of_le (hxx i) hrr)

theorem ConstAt.mul {r : VF M} {f g : IFn T n} (hf : ConstAt r f) (hg : ConstAt r g) : ConstAt r (mulIFn T n f g) :=
  fun U hTU x x' hx hx' hxx => by
    rw [ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, hf U hTU x x' hx hx' hxx, hg U hTU x x' hx hx' hxx]

theorem ConstAt.bc {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) {r : VF M} {f : IFn T n} (hf : ConstAt r f) :
    ConstAt r (ifnBc h f) :=
  fun V hUV x x' hx hx' hxx => by
    show valAt (ifnBc hUV (ifnBc h f)) x hx = valAt (ifnBc hUV (ifnBc h f)) x' hx'
    rw [ifnBc_ifnBc]; exact hf V (h.trans hUV) x x' hx hx' hxx

theorem supp_bc {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) {e : VF M} {f : IFn T n}
    (hf : ∀ x, ¬ InBox e x → valueKCC f x = 0) : ∀ x, ¬ InBox e x → valueKCC (ifnBc h f) x = 0 :=
  fun x hx => by rw [valueKCC_ifnBc, hf x hx, map_zero]

theorem supp_mul_left {e : VF M} {f : IFn T n} (g : IFn T n) (hf : ∀ x, ¬ InBox e x → valueKCC f x = 0) :
    ∀ x, ¬ InBox e x → valueKCC (mulIFn T n f g) x = 0 :=
  fun x hx => by rw [valueKCC_mulIFn, hf x hx, zero_mul]

/-- **A function constant at radius `|r|` times `𝟙_{𝔬(x, v(r))}`** is `f(x) 𝟙_{𝔬(x, v(r))}`. -/
theorem mulIFn_indBall_of_constAt (f : IFn T n) (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hc : ConstAt r f) :
    mulIFn T n f (indBall T x r hr hx hrT) = valAt f x hx • indBall T x r hr hx hrT := by
  refine ifn_ext_valAt fun y => ?_
  have h' := base_subset_ext0 T y
  have hy := coord_mem_ext0 (S := T) y
  rw [ifnBc_mulIFn, valAt_mulIFn, ifnBc_kccSmul, valAt_kccSmul, ifnBc_indBall]
  by_cases hyx : ∀ i, Valued.v (y i - x i) < Valued.v r
  · rw [valAt_indBall_mem _ _ _ _ _ _ _ hyx, mul_one, mul_one, hc (ext0 T y) h' y x hy (fun i => h' (hx i)) hyx]
    exact valAt_ifnBc h' f x hx
  · rw [valAt_indBall_not_mem _ _ _ _ _ _ _ hyx, mul_zero, mul_zero]

theorem kcc_nontrivial (T : Setting M) : Nontrivial (KCC T) := by
  refine ⟨⟨kccExp T 0 T.zero_mem_base, kccExp T 1 T.one_mem_base, fun h => ?_⟩⟩
  have h' := (kccExp_eq_iff T.zero_mem_base T.one_mem_base).mp h
  rw [mem_mmSet_iff_v, zero_sub, Valuation.map_neg, map_one] at h'
  exact lt_irrefl _ h'

theorem toKCC_oPow'_ne_zero (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) :
    toKCC T (oPow' T n r hr hrT) ≠ 0 := by
  have := kcc_nontrivial T
  intro h0
  have h1 : toKCC T (oPow' T n r hr hrT) * toKCC T (cPow T n r hr hrT) = 1 := by
    rw [← map_mul, oPow'_mul_cPow, map_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

end ConstTools

/-! ### Definition 5.15: the product `h 𝔡` -/

section Product

variable {S : Setting M} {n : ℕ} (D : Dist S n) (h : IFn S n)

/-- Chosen radii of support and constancy of `h`. -/
noncomputable def sdOf : SData h := Classical.choice (exists_sdata h)

theorem sd_supp_box : ∀ x, ¬ InBox (sdOf h).e₁ x → valueKCC h x = 0 := Dist.suppIn_box (sdOf h).supp

/-- **The key identity for products**: `𝐜_{-v(r)}ⁿ ∫ h 𝔡_{r, e_h} k = 𝔡'(h k)` for `k` constant at `|r| ≤ |r_h|`. -/
theorem integral_hD (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) (hrh : Valued.v r ≤ Valued.v (sdOf h).r) (k : IFn T n) (hk : ConstAt r k) :
    toKCC T (cPow T n r hr hrT) * integralIFn T n (mulIFn T n (mulIFn T n (ifnBc hST h)
      (ifnBc (sce_le hST hrT (hST (sdOf h).he₁)) (D.fam r (sdOf h).e₁ hr (sdOf h).he₁0))) k) =
      D.funct T hST (mulIFn T n (ifnBc hST h) k) := by
  rw [D.funct_eq T hST _ r (sdOf h).e₁ hr (sdOf h).he₁0 hrT (hST (sdOf h).he₁)
    (supp_mul_left k (supp_bc hST (sd_supp_box h))) ((((sdOf h).const.bc hST).mono hrh).mul hk)]
  unfold Dist.phi
  rw [mulIFn_assoc, mulIFn_comm (ifnBc _ (D.fam r _ hr _)) k, ← mulIFn_assoc]

/-- The pieces of `h 𝔡`: `𝐜_{-v(r)}ⁿ h 𝔡_{r, e_h}` with `|r| = min(|c|, |r_h|)`. -/
def prodPiece (c e : VF M) (hc : c ≠ 0) (_he : e ≠ 0) : IFn (sce S c e) n :=
  toKCC _ (cPow _ n (minPt c (sdOf h).r) (minPt_ne_zero hc (sdOf h).hr0)
    (minPt_mem (c_mem_sce S c e) (base_subset_ext0 S _ (sdOf h).hr))) •
  mulIFn _ n (ifnBc (base_subset_ext0 S (pt2 c e)) h)
    (ifnBc (sce_le (base_subset_ext0 S (pt2 c e)) (minPt_mem (c_mem_sce S c e) (base_subset_ext0 S _ (sdOf h).hr))
      (base_subset_ext0 S _ (sdOf h).he₁))
      (D.fam (minPt c (sdOf h).r) (sdOf h).e₁ (minPt_ne_zero hc (sdOf h).hr0) (sdOf h).he₁0))

theorem integral_prodPiece (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : VF M) (hc : c ≠ 0)
    (he : e ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (k : IFn T n)
    (hk : ConstAt (minPt c (sdOf h).r) k) :
    integralIFn T n (mulIFn T n (ifnBc (sce_le hST hcT heT) (prodPiece D h c e hc he)) k) =
      D.funct T hST (mulIFn T n (ifnBc hST h) k) := by
  rw [prodPiece, ifnBc_kccSmul, ifnBc_mulIFn, ifnBc_ifnBc, ifnBc_ifnBc, mulIFn_kccSmul_left, integralIFn_smul,
    kccBc_cPow]
  exact integral_hD D h T hST _ _ (minPt_mem hcT (hST (sdOf h).hr)) (minPt_le_right _ _) k hk

/-- **The pieces of the product `h 𝔡`.** -/
def prodPieces : Pieces S n where
  piece := prodPiece D h
  cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T a ha hv _ _ := by
    rw [integral_prodPiece D h T hST c' e' hc' he' hc'T he'T _
        ((constAt_indBall a c hc ha hcT).mono ((minPt_le_left _ _).trans hv.le)),
      integral_prodPiece D h T hST c e hc he hcT heT _ ((constAt_indBall a c hc ha hcT).mono (minPt_le_left _ _))]
  cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc _ _ := by
    rw [integral_prodPiece D h T hST c' e hc' he hc'T heT _
        ((constAt_indBall a c hc ha hcT).mono ((minPt_le_left _ _).trans hcc)),
      integral_prodPiece D h T hST c e hc he hcT heT _ ((constAt_indBall a c hc ha hcT).mono (minPt_le_left _ _))]
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    have hr₀S : (minPt c₂ (sdOf h).r).val ∈ (S.C.base : Set M) := minPt_mem hc₂S (sdOf h).hr
    have hdown : ((sce S (minPt c₂ (sdOf h).r) (sdOf h).e₁).C.base : Set M) ⊆ S.C.base :=
      ext0_le_self (pt2 (minPt c₂ (sdOf h).r) (sdOf h).e₁) (fun j => by fin_cases j; exacts [hr₀S, (sdOf h).he₁])
    refine ⟨toKCC S (cPow S n (minPt c₂ (sdOf h).r) (minPt_ne_zero hc₂ (sdOf h).hr0) hr₀S) •
      mulIFn S n h (ifnBc hdown (D.fam (minPt c₂ (sdOf h).r) (sdOf h).e₁ (minPt_ne_zero hc₂ (sdOf h).hr0)
        (sdOf h).he₁0)), fun T hST c hc hcT a ha h₂ h₁ hbox => ?_⟩
    rw [integral_prodPiece D h T hST c e hc he hcT (hST heS) _ ((constAt_indBall a c hc ha hcT).mono (minPt_le_left _ _)),
      ifnBc_kccSmul, ifnBc_mulIFn, ifnBc_ifnBc, mulIFn_kccSmul_left, integralIFn_smul, kccBc_cPow]
    exact integral_hD D h T hST _ _ (hST hr₀S) (minPt_le_right _ _) _
      ((constAt_indBall a c hc ha hcT).mono ((minPt_le_left _ _).trans h₂))

/-- **Definition 5.15: the product `h 𝔡`** of a distribution with `h ∈ ifn(VFⁿ)`. -/
def prodDist : Dist S n := (prodPieces D h).toDist

/-- **`(h 𝔡)'(f) = 𝔡'(f h)`.** -/
theorem funct_prodDist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) :
    (prodDist D h).funct T hST f = D.funct T hST (mulIFn T n f (ifnBc hST h)) := by
  obtain ⟨sd⟩ := exists_sdata f
  rw [prodDist, Pieces.funct_toDist _ T hST f sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁ (Dist.suppIn_box sd.supp) sd.const]
  show integralIFn T n (mulIFn T n f (ifnBc _ (prodPiece D h sd.r sd.e₁ sd.hr0 sd.he₁0))) = _
  rw [mulIFn_comm, integral_prodPiece D h T hST sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁ f (sd.const.mono (minPt_le_left _ _)),
    mulIFn_comm]

/-- The product with a regular distribution: `𝔡 𝔡_h = h 𝔡`. -/
theorem prodDist_regDist_funct (g : IFn S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) :
    (prodDist (regDist g) h).funct T hST f = integralIFn T n (mulIFn T n (mulIFn T n f (ifnBc hST h)) (ifnBc hST g)) := by
  rw [funct_prodDist, funct_regDist]

end Product

/-! ### The Dirac distribution -/

section Dirac

variable {S : Setting M} {n : ℕ} (a₀ : Fin n → VF M) (ha₀ : ∀ i, (a₀ i).val ∈ (S.C.base : Set M))

/-- The pieces of `δ_{a₀}`: `𝐜_{-v(c)}ⁿ 𝟙_{𝔬(a₀, v(c))}`. -/
def diracPiece (c e : VF M) (hc : c ≠ 0) (_he : e ≠ 0) : IFn (sce S c e) n :=
  toKCC _ (cPow _ n c hc (c_mem_sce S c e)) •
    indBall _ a₀ c hc (fun i => base_subset_ext0 S _ (ha₀ i)) (c_mem_sce S c e)

theorem integral_dirac_ball (T : Setting M) (c' c : VF M) (hc' : c' ≠ 0) (hc : c ≠ 0)
    (hc'T : c'.val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M)) (ha₀T : ∀ i, (a₀ i).val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hcc : Valued.v c' ≤ Valued.v c) :
    toKCC T (cPow T n c' hc' hc'T) * integralIFn T n (mulIFn T n (indBall T a₀ c' hc' ha₀T hc'T)
      (indBall T a c hc ha hcT)) = if ∀ i, Valued.v (a₀ i - a i) < Valued.v c then 1 else 0 := by
  rw [mulIFn_comm]
  by_cases hin : ∀ i, Valued.v (a₀ i - a i) < Valued.v c
  · rw [if_pos hin, mulIFn_indBall_in _ _ _ _ _ _ _ _ _ _ hcc hin, integral_indBall', ← map_mul, mul_comm,
      oPow'_mul_cPow, map_one]
  · rw [if_neg hin, mulIFn_indBall_out _ _ _ _ _ _ _ _ _ _ hcc hin, map_zero, mul_zero]

theorem integral_diracPiece (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c' e' : VF M) (hc' : c' ≠ 0)
    (he' : e' ≠ 0) (hc'T : c'.val ∈ (T.C.base : Set M)) (he'T : e'.val ∈ (T.C.base : Set M)) (k : IFn T n) :
    integralIFn T n (mulIFn T n (ifnBc (sce_le hST hc'T he'T) (diracPiece a₀ ha₀ c' e' hc' he')) k) =
      toKCC T (cPow T n c' hc' hc'T) * integralIFn T n (mulIFn T n (indBall T a₀ c' hc' (fun i => hST (ha₀ i)) hc'T) k) := by
  rw [diracPiece, ifnBc_kccSmul, ifnBc_indBall, mulIFn_kccSmul_left, integralIFn_smul, kccBc_cPow]

/-- **The pieces of the Dirac distribution.** -/
def diracPieces : Pieces S n where
  piece := diracPiece a₀ ha₀
  cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T a ha hv _ _ := by
    rw [integral_diracPiece a₀ ha₀ T hST c' e' hc' he' hc'T he'T, integral_diracPiece a₀ ha₀ T hST c e hc he hcT heT,
      integral_dirac_ball a₀ T c' c hc' hc hc'T hcT _ a ha hv.le,
      integral_dirac_ball a₀ T c c hc hc hcT hcT _ a ha le_rfl]
  cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc _ _ := by
    rw [integral_diracPiece a₀ ha₀ T hST c' e hc' he hc'T heT, integral_diracPiece a₀ ha₀ T hST c e hc he hcT heT,
      integral_dirac_ball a₀ T c' c hc' hc hc'T hcT _ a ha hcc,
      integral_dirac_ball a₀ T c c hc hc hcT hcT _ a ha le_rfl]
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    refine ⟨toKCC S (cPow S n c₂ hc₂ hc₂S) • indBall S a₀ c₂ hc₂ ha₀ hc₂S, fun T hST c hc hcT a ha h₂ _ _ => ?_⟩
    rw [integral_diracPiece a₀ ha₀ T hST c e hc he hcT (hST heS), ifnBc_kccSmul, ifnBc_indBall, mulIFn_kccSmul_left, integralIFn_smul, kccBc_cPow,
      integral_dirac_ball a₀ T c₂ c hc₂ hc _ hcT _ a ha h₂, integral_dirac_ball a₀ T c c hc hc hcT hcT _ a ha le_rfl]

/-- **The Dirac distribution `δ_{a₀}`** at a point of the base. -/
def dirac : Dist S n := (diracPieces a₀ ha₀).toDist

/-- **`δ_{a₀}'(f) = f(a₀)`.** -/
theorem funct_dirac (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) :
    (dirac a₀ ha₀).funct T hST f = valAt f a₀ (fun i => hST (ha₀ i)) := by
  obtain ⟨sd⟩ := exists_sdata f
  rw [dirac, Pieces.funct_toDist _ T hST f sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁ (Dist.suppIn_box sd.supp) sd.const]
  show integralIFn T n (mulIFn T n f (ifnBc _ (diracPiece a₀ ha₀ sd.r sd.e₁ sd.hr0 sd.he₁0))) = _
  rw [mulIFn_comm, integral_diracPiece a₀ ha₀ T hST sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁, mulIFn_comm,
    mulIFn_indBall_of_constAt f sd.r sd.hr0 sd.hr a₀ _ sd.const,
    integralIFn_smul, integral_indBall', ← mul_assoc, mul_comm (toKCC T _) (valAt f a₀ _), mul_assoc, ← map_mul,
    mul_comm (cPow T n sd.r sd.hr0 sd.hr), oPow'_mul_cPow, map_one, mul_one]

/-- **`δ̂_{a₀}(a, v(c)) = 𝐨_{v(c)}ⁿ`** when `a₀ = 0`: the Fourier transform of `δ₀` is `𝔡'` of the constant `1`. -/
theorem val_fourier_dirac_zero (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) :
    (fourierDist (dirac (0 : Fin n → VF M) (fun _ => S.zero_mem_base))).val T hST a ha c hc hcT e he heT =
      toKCC T (oPow' T n c hc hcT) := by
  rw [val_fourierDist _ T hST a ha c hc hcT e he heT hae, funct_dirac, valAt_fourierIFn,
    fourierAt_indBall_in _ _ _ _ _ _ _ (fun i => by
      show (0 : VF M) * c ∈ ooSet
      rw [zero_mul]; exact zero_mem_ooSet)]
  have h0 : (0 : VF M) + ∑ i, a i * (0 : Fin n → VF M) i = 0 := by simp
  rw [kccExp_congr _ h0, kccExp_zero, mul_one]

/-- **Lemma 5.14 fails for integrable `h`** (for `n ≥ 1`; with `h ∈ ifn^a_n` it is `Dist.lemma_5_14`): `δ₀` has support `{0}`, but `δ̂₀` is not the regular distribution of
any `h ∈ ifn(VFⁿ)`, since every such `h` has bounded support while `δ̂₀(a, v(c)) = 𝐨_{v(c)}ⁿ ≠ 0` for all `a`. -/
theorem fourier_dirac_not_regular (hn : 0 < n) (h : IFn S n) :
    fourierDist (dirac (0 : Fin n → VF M) (fun _ => S.zero_mem_base)) ≠ regDist h := by
  intro heq
  set sd := sdOf h
  set e₁ := sd.e₁
  have hval := val_fourier_dirac_zero (n := n) (S := S) S subset_rfl (fun _ => e₁) (fun _ => sd.he₁) e₁ sd.he₁0 sd.he₁
    e₁ sd.he₁0 sd.he₁ (fun _ => le_rfl)
  rw [heq, val_regDist h _ _ _ _ _ _ _ _ _ _ (fun _ => le_rfl)] at hval
  have hz : mulIFn S n (ifnBc subset_rfl h) (indBall S (fun _ => e₁) e₁ sd.he₁0 (fun _ => sd.he₁) sd.he₁) = 0 := by
    refine ifn_ext fun x => ?_
    rw [valueKCC_mulIFn, valueKCC_zero']
    by_cases hx : ∀ i, Valued.v (x i - e₁) < Valued.v e₁
    · have hxv : Valued.v (x ⟨0, hn⟩) = Valued.v e₁ := Valuation.map_eq_of_sub_lt _ (hx _)
      rw [valueKCC_ifnBc, sd.supp x (fun h' => by have := h' ⟨0, hn⟩; rw [hxv] at this; exact lt_irrefl _ this),
        map_zero, zero_mul]
    · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hx, mul_zero]
  rw [hz, map_zero] at hval
  exact toKCC_oPow'_ne_zero e₁ sd.he₁0 sd.he₁ hval.symm

end Dirac

end FourierSection5.Bdd
