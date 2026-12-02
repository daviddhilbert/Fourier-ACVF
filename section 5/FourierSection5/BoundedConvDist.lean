import FourierSection5.BoundedTranslate

/-!
# Section 5 over `KRC^⋄`: convolution of distributions (Definition 5.17, Lemma 5.18)

For `𝔡₁` supported in the box `|x| ≤ |γ|` (`Dist.VanishOff`, `γ` a point of the base) and any `𝔡₂`, the pieces
`(𝐜_{-v(c)}ⁿ 𝔡₁_{c, max(c,γ)}) * (𝐜_{-v(c)}ⁿ 𝔡₂_{c, max(c,e,γ)})` (convolution of integrable functions over `S⟨c, e⟩`)
define the distribution **`convDist`** (Lemma 5.18 is its construction). Its ball values are the classical
`(𝔡₁ * 𝔡₂)(a, v(c)) = 𝔡₁'(x ↦ 𝔡₂(a - x, v(c)) 𝟙_{|x| ≤ |γ|})` (`val_convDist`; the kernel `kerConv` and its values
`valAt_kerConv_in/_out`). The ball integral of a piece is computed with the value of a convolution, the adjunction
for reflections, the support of `𝔡₁` and the coherence of `𝔡₂` (`integral_conv_pieces`). Check: `δ₀ * 𝔡 = 𝔡`
(`dirac_convDist`).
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

/-! ### Definition 5.17: convolution with a distribution supported in a box -/

theorem maxPt_le {x y z : VF M} (hx : Valued.v x ≤ Valued.v z) (hy : Valued.v y ≤ Valued.v z) :
    Valued.v (maxPt x y) ≤ Valued.v z := by
  unfold maxPt; split_ifs <;> assumption

section Kernel

variable {S : Setting M} {n : ℕ} (D₂ : Dist S n)

/-- The kernel `x ↦ 𝔡₂(a - x, v(c₀)) 𝟙_{|x| ≤ |γ|}`, computed from the piece `𝐜_{-v(c')}ⁿ 𝔡₂_{c', E}`. -/
def kerConv (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c' E : VF M) (hc' : c' ≠ 0) (hE : E ≠ 0)
    (hc'T : c'.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c₀ : VF M) (hc₀ : c₀ ≠ 0) (hc₀T : c₀.val ∈ (T.C.base : Set M))
    (γ : VF M) (hγ : γ ≠ 0) (hγT : γ.val ∈ (T.C.base : Set M)) : IFn T n :=
  mulIFn T n (reflIFn T n (translateIFn T n (-a) (neg_mem_base' ha) (convIFn T n
    (toKCC T (cPow T n c' hc' hc'T) • ifnBc (sce_le hST hc'T hET) (D₂.fam c' E hc' hE))
    (indBall T 0 c₀ hc₀ (fun _ => T.zero_mem_base) hc₀T)))) (cBox T γ hγ hγT)

theorem ifnBc_kerConv (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) {U : Setting M}
    (h : (T.C.base : Set M) ⊆ U.C.base) (c' E : VF M) (hc' : c' ≠ 0) (hE : E ≠ 0)
    (hc'T : c'.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c₀ : VF M) (hc₀ : c₀ ≠ 0) (hc₀T : c₀.val ∈ (T.C.base : Set M))
    (γ : VF M) (hγ : γ ≠ 0) (hγT : γ.val ∈ (T.C.base : Set M)) :
    ifnBc h (kerConv D₂ T hST c' E hc' hE hc'T hET a ha c₀ hc₀ hc₀T γ hγ hγT) =
      kerConv D₂ U (hST.trans h) c' E hc' hE (h hc'T) (h hET) a (fun i => h (ha i)) c₀ hc₀ (h hc₀T) γ hγ (h hγT) := by
  rw [kerConv, kerConv, ifnBc_mulIFn, ifnBc_reflIFn, ifnBc_translateIFn, ifnBc_convIFn, ifnBc_kccSmul, ifnBc_ifnBc,
    kccBc_cPow, ifnBc_indBall, ifnBc_cBox]

theorem valAt_kerConv_in (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c' E : VF M) (hc' : c' ≠ 0)
    (hE : E ≠ 0) (hc'T : c'.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c₀ : VF M) (hc₀ : c₀ ≠ 0) (hc₀T : c₀.val ∈ (T.C.base : Set M))
    (γ : VF M) (hγ : γ ≠ 0) (hγT : γ.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hxγ : InBox γ x) (h1 : Valued.v c' ≤ Valued.v c₀)
    (h2 : Valued.v c₀ ≤ Valued.v E) (h3 : InBox E (a - x)) :
    valAt (kerConv D₂ T hST c' E hc' hE hc'T hET a ha c₀ hc₀ hc₀T γ hγ hγT) x hx =
      D₂.val T hST (a - x) (sub_mem_base_vec ha hx) c₀ hc₀ hc₀T E hE hET := by
  rw [kerConv, valAt_mulIFn, valAt_cBox_mem _ _ _ _ _ hxγ, mul_one, valAt_reflIFn, valAt_translateIFn',
    valAt_congr_pt _ (show -x - -a = a - x by ring) _ (sub_mem_base_vec ha hx), valAt_convIFn_indBall,
    mulIFn_kccSmul_left, integralIFn_smul]
  exact integral_distPiece D₂ T hST c' E hc' hE hc'T hET (a - x) _ c₀ hc₀ hc₀T h1 h2 h3

theorem valAt_kerConv_out (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c' E : VF M) (hc' : c' ≠ 0)
    (hE : E ≠ 0) (hc'T : c'.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c₀ : VF M) (hc₀ : c₀ ≠ 0) (hc₀T : c₀.val ∈ (T.C.base : Set M))
    (γ : VF M) (hγ : γ ≠ 0) (hγT : γ.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hxγ : ¬ InBox γ x) :
    valAt (kerConv D₂ T hST c' E hc' hE hc'T hET a ha c₀ hc₀ hc₀T γ hγ hγT) x hx = 0 := by
  rw [kerConv, valAt_mulIFn]
  rw [show valAt (cBox T γ hγ hγT) x hx = 0 by rw [valAt, valueKCC_cBox_not_mem _ _ _ _ hxγ, map_zero], mul_zero]

theorem inBox_sub {E : VF M} {a x : Fin n → VF M} (ha : InBox E a) (hx : InBox E x) : InBox E (a - x) :=
  fun i => (Valuation.map_sub _ _ _).trans (max_le (ha i) (hx i))

/-- **The kernel does not depend on the piece** used to compute it. -/
theorem kerConv_congr (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c₁' E₁ c₂' E₂ : VF M) (hc₁' : c₁' ≠ 0)
    (hE₁ : E₁ ≠ 0) (hc₂' : c₂' ≠ 0) (hE₂ : E₂ ≠ 0) (hc₁'T : c₁'.val ∈ (T.C.base : Set M))
    (hE₁T : E₁.val ∈ (T.C.base : Set M)) (hc₂'T : c₂'.val ∈ (T.C.base : Set M)) (hE₂T : E₂.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c₀ : VF M) (hc₀ : c₀ ≠ 0)
    (hc₀T : c₀.val ∈ (T.C.base : Set M)) (γ : VF M) (hγ : γ ≠ 0) (hγT : γ.val ∈ (T.C.base : Set M))
    (h1 : Valued.v c₁' ≤ Valued.v c₀) (h2 : Valued.v c₀ ≤ Valued.v E₁) (h3 : InBox E₁ a) (h4 : Valued.v γ ≤ Valued.v E₁)
    (h1' : Valued.v c₂' ≤ Valued.v c₀) (h2' : Valued.v c₀ ≤ Valued.v E₂) (h3' : InBox E₂ a)
    (h4' : Valued.v γ ≤ Valued.v E₂) :
    kerConv D₂ T hST c₁' E₁ hc₁' hE₁ hc₁'T hE₁T a ha c₀ hc₀ hc₀T γ hγ hγT =
      kerConv D₂ T hST c₂' E₂ hc₂' hE₂ hc₂'T hE₂T a ha c₀ hc₀ hc₀T γ hγ hγT := by
  refine ifn_ext_valAt fun x => ?_
  have h₀ := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  rw [ifnBc_kerConv, ifnBc_kerConv]
  by_cases hxγ : InBox γ x
  · rw [valAt_kerConv_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hxγ h1 h2
        (inBox_sub h3 (fun i => (hxγ i).trans h4)),
      valAt_kerConv_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hxγ h1' h2'
        (inBox_sub h3' (fun i => (hxγ i).trans h4'))]
    exact D₂.val_indep _ _ _ _ c₀ c₀ hc₀ hc₀ _ _ rfl _ _ hE₁ hE₂ _ _ (inBox_sub h3 (fun i => (hxγ i).trans h4))
      (inBox_sub h3' (fun i => (hxγ i).trans h4'))
  · rw [valAt_kerConv_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hxγ,
      valAt_kerConv_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hxγ]

end Kernel

section ConvDist

theorem mul_cBox_swap {T : Setting M} {n : ℕ} (F₁ φ : IFn T n) (E : VF M) (hE : E ≠ 0) (hET : E.val ∈ (T.C.base : Set M))
    (hF : ∀ x, ¬ InBox E x → valueKCC F₁ x = 0) :
    mulIFn T n F₁ φ = mulIFn T n (mulIFn T n φ (cBox T E hE hET)) F₁ :=
  ifn_ext fun x => by
    rw [valueKCC_mulIFn, valueKCC_mulIFn, valueKCC_mulIFn]
    by_cases hx : InBox E x
    · rw [valueKCC_cBox_mem _ _ _ _ hx, mul_one, mul_comm]
    · rw [hF x hx, zero_mul, mul_zero]

/-- `𝐜_{-v(r)}ⁿ ∫ 𝔡_{r,E} φ = 𝔡'(φ 𝟙_{|x| ≤ |E|})` for `φ` constant at radius `|r| ≤ |E|`. -/
theorem integral_piece_funct {S : Setting M} {n : ℕ} (D : Dist S n) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (r E : VF M) (hr : r ≠ 0) (hE : E ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (hET : E.val ∈ (T.C.base : Set M)) (φ : IFn T n) (hφ : ConstAt r φ) (hrE : Valued.v r ≤ Valued.v E) :
    toKCC T (cPow T n r hr hrT) * integralIFn T n (mulIFn T n (ifnBc (sce_le hST hrT hET) (D.fam r E hr hE)) φ) =
      D.funct T hST (mulIFn T n φ (cBox T E hE hET)) := by
  rw [mul_cBox_swap _ φ E hE hET (supp_bc _ (D.vanish r E hr hE)),
    D.funct_eq T hST _ r E hr hE hrT hET (fun x hx => by rw [valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, mul_zero])
      (hφ.mul (constAt_cBox E r hE hET hrE))]
  rfl

variable {S : Setting M} {n : ℕ} (D₁ D₂ : Dist S n) {γ : VF M} (hγ : γ ≠ 0) (hγS : γ.val ∈ (S.C.base : Set M))

/-- **The ball integral of the convolution pieces**: `𝔡₁'(x ↦ 𝔡₂(a - x, v(c₀)) 𝟙_{|x| ≤ |γ|})`. -/
theorem integral_conv_pieces (hD₁ : D₁.VanishOff γ) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c' E₁ E₂ : VF M) (hc' : c' ≠ 0) (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0) (hc'T : c'.val ∈ (T.C.base : Set M))
    (hE₁T : E₁.val ∈ (T.C.base : Set M)) (hE₂T : E₂.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c₀ : VF M) (hc₀ : c₀ ≠ 0) (hc₀T : c₀.val ∈ (T.C.base : Set M))
    (h1 : Valued.v c' ≤ Valued.v c₀) (h3 : Valued.v γ ≤ Valued.v E₁) (h4 : Valued.v c' ≤ Valued.v E₁) :
    integralIFn T n (mulIFn T n (convIFn T n
        (toKCC T (cPow T n c' hc' hc'T) • ifnBc (sce_le hST hc'T hE₁T) (D₁.fam c' E₁ hc' hE₁))
        (toKCC T (cPow T n c' hc' hc'T) • ifnBc (sce_le hST hc'T hE₂T) (D₂.fam c' E₂ hc' hE₂)))
      (indBall T a c₀ hc₀ ha hc₀T)) =
      D₁.funct T hST (kerConv D₂ T hST c' E₂ hc' hE₂ hc'T hE₂T a ha c₀ hc₀ hc₀T γ hγ (hST hγS)) := by
  rw [← valAt_convIFn_indBall, convIFn_assoc, valAt_convIFn, integral_refl_mul, mulIFn_kccSmul_left, integralIFn_smul,
    integral_piece_funct D₁ T hST c' E₁ hc' hE₁ hc'T hE₁T _
      (((constAt_conv_indBall _ c₀ hc₀ hc₀T).translate (-a) (neg_mem_base' ha)).refl.mono h1) h4]
  refine D₁.funct_eq_of_vanishOff hD₁ T hST _ _ (fun x hx => ?_)
  rw [kerConv, valueKCC_mulIFn, valueKCC_mulIFn, valueKCC_cBox_mem _ _ _ _ (fun i => (hx i).trans h3),
    valueKCC_cBox_mem _ _ _ _ hx]

/-- `E₂(c, e) = max(c, e, γ)`. -/
abbrev bigBox (c e γ : VF M) : VF M := maxPt (maxPt c e) γ

/-- The pieces of `𝔡₁ * 𝔡₂`: `(𝐜_{-v(c)}ⁿ 𝔡₁_{c, max(c,γ)}) * (𝐜_{-v(c)}ⁿ 𝔡₂_{c, max(c,e,γ)})` over `S⟨c, e⟩`. -/
def convPiece (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) : IFn (sce S c e) n :=
  convIFn _ n
    (toKCC _ (cPow _ n c hc (c_mem_sce S c e)) • ifnBc (sce_le (base_subset_ext0 S (pt2 c e)) (c_mem_sce S c e)
      (maxPt_mem (c_mem_sce S c e) (base_subset_ext0 S _ hγS))) (D₁.fam c (maxPt c γ) hc (maxPt_ne_zero hc hγ)))
    (toKCC _ (cPow _ n c hc (c_mem_sce S c e)) • ifnBc (sce_le (base_subset_ext0 S (pt2 c e)) (c_mem_sce S c e)
      (maxPt_mem (maxPt_mem (c_mem_sce S c e) (e_mem_sce S c e)) (base_subset_ext0 S _ hγS)))
      (D₂.fam c (bigBox c e γ) hc (maxPt_ne_zero (maxPt_ne_zero hc he) hγ)))

theorem ifnBc_convPiece (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) :
    ifnBc (sce_le hST hcT heT) (convPiece D₁ D₂ hγ hγS c e hc he) = convIFn T n
      (toKCC T (cPow T n c hc hcT) • ifnBc (sce_le hST hcT (maxPt_mem hcT (hST hγS)))
        (D₁.fam c (maxPt c γ) hc (maxPt_ne_zero hc hγ)))
      (toKCC T (cPow T n c hc hcT) • ifnBc (sce_le hST hcT (maxPt_mem (maxPt_mem hcT heT) (hST hγS)))
        (D₂.fam c (bigBox c e γ) hc (maxPt_ne_zero (maxPt_ne_zero hc he) hγ))) := by
  rw [convPiece, ifnBc_convIFn, ifnBc_kccSmul, ifnBc_kccSmul, ifnBc_ifnBc, ifnBc_ifnBc, kccBc_cPow]

theorem integral_convPiece (hD₁ : D₁.VanishOff γ) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c₀ : VF M) (hc₀ : c₀ ≠ 0)
    (hc₀T : c₀.val ∈ (T.C.base : Set M)) (h1 : Valued.v c ≤ Valued.v c₀) :
    integralIFn T n (mulIFn T n (ifnBc (sce_le hST hcT heT) (convPiece D₁ D₂ hγ hγS c e hc he))
      (indBall T a c₀ hc₀ ha hc₀T)) =
      D₁.funct T hST (kerConv D₂ T hST c (bigBox c e γ) hc (maxPt_ne_zero (maxPt_ne_zero hc he) hγ) hcT
        (maxPt_mem (maxPt_mem hcT heT) (hST hγS)) a ha c₀ hc₀ hc₀T γ hγ (hST hγS)) := by
  rw [ifnBc_convPiece D₁ D₂ hγ hγS T hST c e hc he hcT heT]
  exact integral_conv_pieces D₁ D₂ hγ hγS hD₁ T hST c _ _ hc (maxPt_ne_zero hc hγ)
    (maxPt_ne_zero (maxPt_ne_zero hc he) hγ) hcT (maxPt_mem hcT (hST hγS)) (maxPt_mem (maxPt_mem hcT heT) (hST hγS))
    a ha c₀ hc₀ hc₀T h1
    (le_maxPt_right c γ) (le_maxPt_left c γ)

theorem le_bigBox_c (c e γ : VF M) : Valued.v c ≤ Valued.v (bigBox c e γ) :=
  (le_maxPt_left c e).trans (le_maxPt_left _ γ)

theorem le_bigBox_e (c e γ : VF M) : Valued.v e ≤ Valued.v (bigBox c e γ) :=
  (le_maxPt_right c e).trans (le_maxPt_left _ γ)

theorem le_bigBox_γ (c e γ : VF M) : Valued.v γ ≤ Valued.v (bigBox c e γ) := le_maxPt_right _ γ

/-- **The pieces of the convolution** `𝔡₁ * 𝔡₂`, for `𝔡₁` supported in the box `|x| ≤ |γ|`. -/
def convPieces (hD₁ : D₁.VanishOff γ) : Pieces S n where
  piece := convPiece D₁ D₂ hγ hγS
  cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T a ha hv hb hb' := by
    rw [integral_convPiece D₁ D₂ hγ hγS hD₁ T hST c' e' hc' he' hc'T he'T a ha c hc hcT hv.le,
      integral_convPiece D₁ D₂ hγ hγS hD₁ T hST c e hc he hcT heT a ha c hc hcT le_rfl,
      kerConv_congr D₂ T hST c' _ c _ hc' _ hc _ hc'T _ hcT _ a ha c hc hcT γ hγ (hST hγS) hv.le
        (hv.symm.le.trans (le_bigBox_c c' e' γ)) (fun i => (hb' i).trans (le_bigBox_e c' e' γ)) (le_bigBox_γ c' e' γ)
        le_rfl (le_bigBox_c c e γ) (fun i => (hb i).trans (le_bigBox_e c e γ)) (le_bigBox_γ c e γ)]
  cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc hce hbox := by
    rw [integral_convPiece D₁ D₂ hγ hγS hD₁ T hST c' e hc' he hc'T heT a ha c hc hcT hcc,
      integral_convPiece D₁ D₂ hγ hγS hD₁ T hST c e hc he hcT heT a ha c hc hcT le_rfl,
      kerConv_congr D₂ T hST c' _ c _ hc' _ hc _ hc'T _ hcT _ a ha c hc hcT γ hγ (hST hγS) hcc
        (hce.trans (le_bigBox_e c' e γ)) (fun i => (hbox i).trans (le_bigBox_e c' e γ)) (le_bigBox_γ c' e γ)
        le_rfl (le_bigBox_c c e γ) (fun i => (hbox i).trans (le_bigBox_e c e γ)) (le_bigBox_γ c e γ)]
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    by_cases hc₁ : c₁ = 0
    · refine ⟨0, fun T hST c hc hcT a ha h₂ h₁ _ => ?_⟩
      exfalso
      rw [hc₁, map_zero] at h₁
      exact (Valuation.ne_zero_iff _).mpr hc₂ (le_antisymm (h₂.trans h₁) zero_le)
    have hE₁S : (maxPt c₂ γ).val ∈ (S.C.base : Set M) := maxPt_mem hc₂S hγS
    have hE₂S : (bigBox c₁ e γ).val ∈ (S.C.base : Set M) := maxPt_mem (maxPt_mem hc₁S heS) hγS
    have hE₁ : maxPt c₂ γ ≠ 0 := maxPt_ne_zero hc₂ hγ
    have hE₂ : bigBox c₁ e γ ≠ 0 := maxPt_ne_zero (maxPt_ne_zero hc₁ he) hγ
    have hd₁ : ((sce S c₂ (maxPt c₂ γ)).C.base : Set M) ⊆ S.C.base :=
      ext0_le_self (pt2 c₂ (maxPt c₂ γ)) (fun j => by fin_cases j; exacts [hc₂S, hE₁S])
    have hd₂ : ((sce S c₂ (bigBox c₁ e γ)).C.base : Set M) ⊆ S.C.base :=
      ext0_le_self (pt2 c₂ (bigBox c₁ e γ)) (fun j => by fin_cases j; exacts [hc₂S, hE₂S])
    refine ⟨convIFn S n (toKCC S (cPow S n c₂ hc₂ hc₂S) • ifnBc hd₁ (D₁.fam c₂ (maxPt c₂ γ) hc₂ hE₁))
      (toKCC S (cPow S n c₂ hc₂ hc₂S) • ifnBc hd₂ (D₂.fam c₂ (bigBox c₁ e γ) hc₂ hE₂)),
      fun T hST c hc hcT a ha h₂ h₁ hbox => ?_⟩
    rw [integral_convPiece D₁ D₂ hγ hγS hD₁ T hST c e hc he hcT (hST heS) a ha c hc hcT le_rfl,
      ifnBc_convIFn, ifnBc_kccSmul, ifnBc_kccSmul, ifnBc_ifnBc, ifnBc_ifnBc, kccBc_cPow]
    rw [integral_conv_pieces D₁ D₂ hγ hγS hD₁ T hST c₂ (maxPt c₂ γ) (bigBox c₁ e γ) hc₂ hE₁ hE₂ (hST hc₂S) (hST hE₁S)
      (hST hE₂S) a ha c hc hcT h₂ (le_maxPt_right c₂ γ) (le_maxPt_left c₂ γ)]
    rw [kerConv_congr D₂ T hST c₂ _ c _ hc₂ _ hc _ (hST hc₂S) _ hcT _ a ha c hc hcT γ hγ (hST hγS) h₂
      (h₁.trans (le_bigBox_c c₁ e γ)) (fun i => (hbox i).trans (le_bigBox_e c₁ e γ)) (le_bigBox_γ c₁ e γ)
      le_rfl (le_bigBox_c c e γ) (fun i => (hbox i).trans (le_bigBox_e c e γ)) (le_bigBox_γ c e γ)]

/-- **Definition 5.17 and Lemma 5.18: the convolution `𝔡₁ * 𝔡₂`** of a distribution supported in a box with any
distribution; it is a distribution. -/
def convDist (hD₁ : D₁.VanishOff γ) : Dist S n := (convPieces D₁ D₂ hγ hγS hD₁).toDist

/-- **`(𝔡₁ * 𝔡₂)(a, v(c)) = 𝔡₁'(x ↦ 𝔡₂(a - x, v(c)) 𝟙_{|x| ≤ |γ|})`.** -/
theorem val_convDist (hD₁ : D₁.VanishOff γ) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) :
    (convDist D₁ D₂ hγ hγS hD₁).val T hST a ha c hc hcT e he heT =
      D₁.funct T hST (kerConv D₂ T hST c (bigBox c e γ) hc (maxPt_ne_zero (maxPt_ne_zero hc he) hγ) hcT
        (maxPt_mem (maxPt_mem hcT heT) (hST hγS)) a ha c hc hcT γ hγ (hST hγS)) := by
  rw [convDist, Pieces.val_toDist _ T hST a ha c hc hcT e he heT hae]
  exact integral_convPiece D₁ D₂ hγ hγS hD₁ T hST c e hc he hcT heT a ha c hc hcT le_rfl

end ConvDist

theorem Dist.val_congr_pt {S : Setting M} {n : ℕ} (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    {p q : Fin n → VF M} (hpq : p = q) (hp : ∀ i, (p i).val ∈ (T.C.base : Set M))
    (hq : ∀ i, (q i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) :
    D.val T hST p hp c hc hcT e he heT = D.val T hST q hq c hc hcT e he heT := by
  subst hpq; rfl

/-- **`δ₀ * 𝔡 = 𝔡`.** -/
theorem dirac_convDist {S : Setting M} {n : ℕ} (D : Dist S n) {γ : VF M} (hγ : γ ≠ 0)
    (hγS : γ.val ∈ (S.C.base : Set M)) :
    convDist (dirac (0 : Fin n → VF M) (fun _ => S.zero_mem_base)) D hγ hγS (dirac_vanishOff γ) = D := by
  refine Dist.ext_val fun T hST a ha c hc hcT e he heT hae _ => ?_
  rw [val_convDist _ _ _ _ _ T hST a ha c hc hcT e he heT hae, funct_dirac,
    valAt_kerConv_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ (fun i => by simp) le_rfl
      (le_bigBox_c c e γ) (fun i => by simpa using (hae i).trans (le_bigBox_e c e γ)),
    D.val_congr_pt T hST (sub_zero a) _ ha]
  exact D.val_indep T hST a ha c c hc hc hcT hcT rfl _ _ _ he _ heT
    (fun i => (hae i).trans (le_bigBox_e c e γ)) hae

end FourierSection5.Bdd
