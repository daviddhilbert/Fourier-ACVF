import FourierSection5.BoundedProdDirac

/-!
# Section 5 over `KRC^⋄`: the tensor product of distributions (Definition 5.16)

Tools: boxes and balls of `VF^{n₁ + n₂}` split (`inBox_append_iff`, `indBall_append`), `(f ⊗ g)(k ⊗ l) = fk ⊗ gl`,
constancy and support of tensor products, and **Fubini** `∫ f ⊗ g = ∫ f ∫ g` (`integralIFn_tensorIFn`, through the
inner integral and the values of fibres).

`tensorDist D₁ D₂`, from the pieces `(𝐜_{-v(c)}^{n₁} 𝔡₁_{c,E}) ⊗ (𝐜_{-v(c)}^{n₂} 𝔡₂_{c,E})` with `E = max(c, e)`:
`(𝔡₁ ⊗ 𝔡₂)((a₁, a₂), v(c)) = 𝔡₁(a₁, v(c)) 𝔡₂(a₂, v(c))` (`val_tensorDist`) and
`(𝔡₁ ⊗ 𝔡₂)'(f₁ ⊗ f₂) = 𝔡₁'(f₁) 𝔡₂'(f₂)` (`funct_tensorDist`). Distributions are determined by their ball values
(`Dist.ext_val`); `(f ⊗ g)^ = f̂ ⊗ ĝ` (`fourierIFn_tensorIFn`), and **`𝓕(𝔡₁ ⊗ 𝔡₂) = 𝔡̂₁ ⊗ 𝔡̂₂`**
(`fourierDist_tensorDist`).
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

section TensorTools

variable {T : Setting M} {n₁ n₂ : ℕ}

theorem inBox_append_iff (e : VF M) (x : Fin n₁ → VF M) (y : Fin n₂ → VF M) :
    InBox e (Fin.append x y) ↔ InBox e x ∧ InBox e y := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd n₂ i),
      fun i => by simpa only [Fin.append_right] using h (Fin.natAdd n₁ i)⟩
  · rintro ⟨hx, hy⟩ k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact hx i
    · rw [Fin.append_right]; exact hy i

theorem ball_append_iff (x a : Fin n₁ → VF M) (y b : Fin n₂ → VF M) (c : VF M) :
    (∀ k, Valued.v (Fin.append x y k - Fin.append a b k) < Valued.v c) ↔
      (∀ i, Valued.v (x i - a i) < Valued.v c) ∧ (∀ j, Valued.v (y j - b j) < Valued.v c) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd n₂ i),
      fun j => by simpa only [Fin.append_right] using h (Fin.natAdd n₁ j)⟩
  · rintro ⟨hx, hy⟩ k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.append_left, Fin.append_left]; exact hx i
    · rw [Fin.append_right, Fin.append_right]; exact hy j

/-- **A ball of `VF^{n₁ + n₂}` is a tensor product of balls.** -/
theorem indBall_append (a : Fin n₁ → VF M) (b : Fin n₂ → VF M) (c : VF M) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M))
    (hcT : c.val ∈ (T.C.base : Set M)) :
    indBall T (Fin.append a b) c hc (append_mem_base ha hb) hcT =
      tensorIFn T n₁ n₂ (indBall T a c hc ha hcT) (indBall T b c hc hb hcT) := by
  refine ifn_ext fun z => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  rw [valueKCC_tensorIFn]
  by_cases hx : ∀ i, Valued.v (x i - a i) < Valued.v c
  · by_cases hy : ∀ j, Valued.v (y j - b j) < Valued.v c
    · rw [valueKCC_indBall_mem _ _ _ _ _ _ ((ball_append_iff x a y b c).mpr ⟨hx, hy⟩),
        valueKCC_indBall_mem _ _ _ _ _ _ hx, valueKCC_indBall_mem _ _ _ _ _ _ hy, map_one, map_one, mul_one]
    · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ (fun h => hy ((ball_append_iff x a y b c).mp h).2),
        valueKCC_indBall_not_mem _ _ _ _ _ _ hy, map_zero, mul_zero]
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ (fun h => hx ((ball_append_iff x a y b c).mp h).1),
      valueKCC_indBall_not_mem _ _ _ _ _ _ hx, map_zero, zero_mul]

/-- **`(f ⊗ g)(k ⊗ l) = (f k) ⊗ (g l)`.** -/
theorem mulIFn_tensorIFn (f k : IFn T n₁) (g l : IFn T n₂) :
    mulIFn T (n₁ + n₂) (tensorIFn T n₁ n₂ f g) (tensorIFn T n₁ n₂ k l) =
      tensorIFn T n₁ n₂ (mulIFn T n₁ f k) (mulIFn T n₂ g l) := by
  refine ifn_ext fun z => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  rw [valueKCC_mulIFn, valueKCC_tensorIFn, valueKCC_tensorIFn, valueKCC_tensorIFn, valueKCC_mulIFn, valueKCC_mulIFn,
    map_mul, map_mul]
  ring

theorem ConstAt.tensor {r : VF M} {f : IFn T n₁} {g : IFn T n₂} (hf : ConstAt r f) (hg : ConstAt r g) :
    ConstAt r (tensorIFn T n₁ n₂ f g) := by
  intro U hTU z z' hz hz' hzz
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  obtain ⟨x', y', rfl⟩ : ∃ x y, Fin.append x y = z' := ⟨_, _, append_split z'⟩
  have hx : ∀ i, (x i).val ∈ (U.C.base : Set M) := fun i => by simpa only [Fin.append_left] using hz (Fin.castAdd n₂ i)
  have hy : ∀ i, (y i).val ∈ (U.C.base : Set M) := fun i => by simpa only [Fin.append_right] using hz (Fin.natAdd n₁ i)
  have hx' : ∀ i, (x' i).val ∈ (U.C.base : Set M) := fun i => by
    simpa only [Fin.append_left] using hz' (Fin.castAdd n₂ i)
  have hy' : ∀ i, (y' i).val ∈ (U.C.base : Set M) := fun i => by
    simpa only [Fin.append_right] using hz' (Fin.natAdd n₁ i)
  have h2 := (ball_append_iff x x' y y' r).mp hzz
  rw [ifnBc_tensorIFn, valAt_tensorIFn _ _ x y hx hy, valAt_tensorIFn _ _ x' y' hx' hy',
    hf U hTU x x' hx hx' h2.1, hg U hTU y y' hy hy' h2.2]

theorem supp_tensor {e : VF M} {f : IFn T n₁} {g : IFn T n₂} (hf : ∀ x, ¬ InBox e x → valueKCC f x = 0)
    (hg : ∀ x, ¬ InBox e x → valueKCC g x = 0) : ∀ z, ¬ InBox e z → valueKCC (tensorIFn T n₁ n₂ f g) z = 0 := by
  intro z hz
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  rw [valueKCC_tensorIFn]
  by_cases hx : InBox e x
  · rw [hg y (fun hy => hz ((inBox_append_iff e x y).mpr ⟨hx, hy⟩)), map_zero, mul_zero]
  · rw [hf x hx, map_zero, zero_mul]

/-- **Fubini for tensor products**: `∫ f ⊗ g = ∫ f ∫ g`. -/
theorem integralIFn_tensorIFn (f : IFn T n₁) (g : IFn T n₂) :
    integralIFn T (n₁ + n₂) (tensorIFn T n₁ n₂ f g) = integralIFn T n₁ f * integralIFn T n₂ g := by
  obtain ⟨Hr, hHr⟩ := Submodule.Quotient.mk_surjective _ (tensorIFn T n₁ n₂ f g)
  have hin : innerIFn T n₁ n₂ (tensorIFn T n₁ n₂ f g) = integralIFn T n₂ g • f := by
    refine ifn_ext_valAt fun x => ?_
    set U := ext0 T x with hU
    have hTU : (T.C.base : Set M) ⊆ U.C.base := base_subset_ext0 T x
    have hxU : ∀ i, (x i).val ∈ (U.C.base : Set M) := coord_mem_ext0 (S := T) x
    rw [← hHr, valAt_innerIFn hTU Hr x hxU, ifnBc_kccSmul, valAt_kccSmul]
    have hfib : ifnBc (reduce_extendVF_le T U x hTU hxU) (fibreIFn Hr x) = valAt (ifnBc hTU f) x hxU • ifnBc hTU g := by
      refine ifn_ext_valAt fun y => ?_
      have hUV : (U.C.base : Set M) ⊆ (ext0 U y).C.base := base_subset_ext0 U y
      have hyV : ∀ i, (y i).val ∈ ((ext0 U y).C.base : Set M) := coord_mem_ext0 (S := U) y
      rw [ifnBc_ifnBc, valAt_fibreIFn Hr x _ y hyV, hHr, ifnBc_tensorIFn,
        valAt_tensorIFn _ _ x y (fun i => hUV (hxU i)) hyV, ifnBc_kccSmul, valAt_kccSmul, ifnBc_ifnBc]
      congr 1
      rw [← ifnBc_ifnBc hTU hUV, valAt_ifnBc]
    rw [hfib, integralIFn_smul, integralIFn_ifnBc, mul_comm]
  rw [← integralIFn_inner, hin, integralIFn_smul, mul_comm]

end TensorTools

/-! ### Definition 5.16: the tensor product of distributions -/

section TensorDist

variable {S : Setting M}

/-- **The ball value from a smaller radius**: `𝐜_{-v(c')}ⁿ ∫ 𝔡_{c',E} 𝟙_{𝔬(a, v(c))} = 𝔡(a, v(c))` (coherence). -/
theorem integral_distPiece {n : ℕ} (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c' E : VF M) (hc' : c' ≠ 0) (hE : E ≠ 0) (hc'T : c'.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hcc : Valued.v c' ≤ Valued.v c) (hcE : Valued.v c ≤ Valued.v E)
    (hbox : InBox E a) :
    toKCC T (cPow T n c' hc' hc'T) * integralIFn T n (mulIFn T n (ifnBc (sce_le hST hc'T hET) (D.fam c' E hc' hE))
      (indBall T a c hc ha hcT)) = D.val T hST a ha c hc hcT E hE hET := by
  have h := D.coh T hST c c' E hc hc' hE hcT hc'T hET a ha hcc hbox hcE
  rw [mulIFn_comm, ← h, ← mul_assoc, ← map_mul, mul_comm (cPow T n c' hc' hc'T), oPow'_mul_cPow, map_one, one_mul]
  rfl

variable {n₁ n₂ : ℕ} (D₁ : Dist S n₁) (D₂ : Dist S n₂)

theorem integral_tensor_dist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c' E : VF M) (hc' : c' ≠ 0)
    (hE : E ≠ 0) (hc'T : c'.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M)) (a₁ : Fin n₁ → VF M)
    (a₂ : Fin n₂ → VF M) (ha₁ : ∀ i, (a₁ i).val ∈ (T.C.base : Set M)) (ha₂ : ∀ i, (a₂ i).val ∈ (T.C.base : Set M))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (hcc : Valued.v c' ≤ Valued.v c)
    (hcE : Valued.v c ≤ Valued.v E) (hb₁ : InBox E a₁) (hb₂ : InBox E a₂) :
    integralIFn T (n₁ + n₂) (mulIFn T (n₁ + n₂) (tensorIFn T n₁ n₂
        (toKCC T (cPow T n₁ c' hc' hc'T) • ifnBc (sce_le hST hc'T hET) (D₁.fam c' E hc' hE))
        (toKCC T (cPow T n₂ c' hc' hc'T) • ifnBc (sce_le hST hc'T hET) (D₂.fam c' E hc' hE)))
      (indBall T (Fin.append a₁ a₂) c hc (append_mem_base ha₁ ha₂) hcT)) =
      D₁.val T hST a₁ ha₁ c hc hcT E hE hET * D₂.val T hST a₂ ha₂ c hc hcT E hE hET := by
  rw [indBall_append a₁ a₂ c hc ha₁ ha₂ hcT, mulIFn_tensorIFn, integralIFn_tensorIFn, mulIFn_kccSmul_left,
    mulIFn_kccSmul_left, integralIFn_smul, integralIFn_smul, integral_distPiece D₁ T hST c' E hc' hE hc'T hET a₁ ha₁ c hc hcT hcc hcE hb₁,
    integral_distPiece D₂ T hST c' E hc' hE hc'T hET a₂ ha₂ c hc hcT hcc hcE hb₂]

/-- `𝐜_{-v(c)}ⁿ 𝔡_{c, max(c, e)}` over `S⟨c, e⟩`. -/
def distPc {n : ℕ} (D : Dist S n) (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) : IFn (sce S c e) n :=
  toKCC _ (cPow _ n c hc (c_mem_sce S c e)) •
    ifnBc (sce_le (base_subset_ext0 S (pt2 c e)) (c_mem_sce S c e) (maxPt_mem (c_mem_sce S c e) (e_mem_sce S c e)))
      (D.fam c (maxPt c e) hc (maxPt_ne_zero hc he))

/-- The pieces of `𝔡₁ ⊗ 𝔡₂`. -/
def tensorPiece (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) : IFn (sce S c e) (n₁ + n₂) :=
  tensorIFn _ n₁ n₂ (distPc D₁ c e hc he) (distPc D₂ c e hc he)

theorem ifnBc_tensorPiece (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : VF M) (hc : c ≠ 0)
    (he : e ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) :
    ifnBc (sce_le hST hcT heT) (tensorPiece D₁ D₂ c e hc he) = tensorIFn T n₁ n₂
      (toKCC T (cPow T n₁ c hc hcT) • ifnBc (sce_le hST hcT (maxPt_mem hcT heT)) (D₁.fam c (maxPt c e) hc (maxPt_ne_zero hc he)))
      (toKCC T (cPow T n₂ c hc hcT) • ifnBc (sce_le hST hcT (maxPt_mem hcT heT)) (D₂.fam c (maxPt c e) hc (maxPt_ne_zero hc he))) := by
  rw [tensorPiece, ifnBc_tensorIFn, distPc, distPc, ifnBc_kccSmul, ifnBc_kccSmul, ifnBc_ifnBc, ifnBc_ifnBc, kccBc_cPow,
    kccBc_cPow]

theorem integral_tensorPiece (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c' e' : VF M) (hc' : c' ≠ 0)
    (he' : e' ≠ 0) (hc'T : c'.val ∈ (T.C.base : Set M)) (he'T : e'.val ∈ (T.C.base : Set M)) (a : Fin (n₁ + n₂) → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (hcc : Valued.v c' ≤ Valued.v c) (hcE : Valued.v c ≤ Valued.v (maxPt c' e')) (hb : InBox e' a) :
    integralIFn T (n₁ + n₂) (mulIFn T (n₁ + n₂) (ifnBc (sce_le hST hc'T he'T) (tensorPiece D₁ D₂ c' e' hc' he'))
      (indBall T a c hc ha hcT)) =
      D₁.val T hST (fun i => a (Fin.castAdd n₂ i)) (fun _ => ha _) c hc hcT (maxPt c' e') (maxPt_ne_zero hc' he')
          (maxPt_mem hc'T he'T) *
        D₂.val T hST (fun i => a (Fin.natAdd n₁ i)) (fun _ => ha _) c hc hcT (maxPt c' e') (maxPt_ne_zero hc' he')
          (maxPt_mem hc'T he'T) := by
  have hsplit := append_split a
  have hb' := (inBox_append_iff e' _ _).mp (hsplit.symm ▸ hb)
  have hball : indBall T a c hc ha hcT = indBall T (Fin.append (fun i => a (Fin.castAdd n₂ i)) (fun i => a (Fin.natAdd n₁ i)))
      c hc (append_mem_base (fun i => ha _) (fun i => ha _)) hcT := by
    congr 1; exact hsplit.symm
  rw [hball, ifnBc_tensorPiece D₁ D₂ T hST c' e' hc' he' hc'T he'T]
  exact integral_tensor_dist D₁ D₂ T hST c' _ hc' _ hc'T _ _ _ _ _ c hc hcT hcc hcE
    (fun i => (hb'.1 i).trans (le_maxPt_right c' e')) (fun i => (hb'.2 i).trans (le_maxPt_right c' e'))

/-- **The pieces of the tensor product.** -/
def tensorPieces : Pieces S (n₁ + n₂) where
  piece := tensorPiece D₁ D₂
  cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T a ha hv hb hb' := by
    have hb₁ := (inBox_append_iff e _ _).mp ((append_split a).symm ▸ hb)
    have hb₁' := (inBox_append_iff e' _ _).mp ((append_split a).symm ▸ hb')
    rw [integral_tensorPiece D₁ D₂ T hST c' e' hc' he' hc'T he'T a ha c hc hcT hv.le
        (hv.symm.le.trans (le_maxPt_left c' e')) hb',
      integral_tensorPiece D₁ D₂ T hST c e hc he hcT heT a ha c hc hcT le_rfl (le_maxPt_left c e) hb,
      D₁.val_indep T hST _ _ c c hc hc hcT hcT rfl _ _ _ _ _ _ (fun i => (hb₁'.1 i).trans (le_maxPt_right c' e'))
        (fun i => (hb₁.1 i).trans (le_maxPt_right c e)),
      D₂.val_indep T hST _ _ c c hc hc hcT hcT rfl _ _ _ _ _ _ (fun i => (hb₁'.2 i).trans (le_maxPt_right c' e'))
        (fun i => (hb₁.2 i).trans (le_maxPt_right c e))]
  cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc hce hbox := by
    have hb₁ := (inBox_append_iff e _ _).mp ((append_split a).symm ▸ hbox)
    rw [integral_tensorPiece D₁ D₂ T hST c' e hc' he hc'T heT a ha c hc hcT hcc (hce.trans (le_maxPt_right c' e)) hbox,
      integral_tensorPiece D₁ D₂ T hST c e hc he hcT heT a ha c hc hcT le_rfl (le_maxPt_left c e) hbox,
      D₁.val_indep T hST _ _ c c hc hc hcT hcT rfl _ _ _ _ _ _ (fun i => (hb₁.1 i).trans (le_maxPt_right c' e))
        (fun i => (hb₁.1 i).trans (le_maxPt_right c e)),
      D₂.val_indep T hST _ _ c c hc hc hcT hcT rfl _ _ _ _ _ _ (fun i => (hb₁.2 i).trans (le_maxPt_right c' e))
        (fun i => (hb₁.2 i).trans (le_maxPt_right c e))]
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    by_cases hc₁ : c₁ = 0
    · refine ⟨0, fun T hST c hc hcT a ha h₂ h₁ _ => ?_⟩
      exfalso
      rw [hc₁, map_zero] at h₁
      exact (Valuation.ne_zero_iff _).mpr hc₂ (le_antisymm (h₂.trans h₁) zero_le)
    have hE₀S : (maxPt c₁ e).val ∈ (S.C.base : Set M) := maxPt_mem hc₁S heS
    have hE₀ : maxPt c₁ e ≠ 0 := maxPt_ne_zero hc₁ he
    have hdown : ((sce S c₂ (maxPt c₁ e)).C.base : Set M) ⊆ S.C.base :=
      ext0_le_self (pt2 c₂ (maxPt c₁ e)) (fun j => by fin_cases j; exacts [hc₂S, hE₀S])
    refine ⟨tensorIFn S n₁ n₂ (toKCC S (cPow S n₁ c₂ hc₂ hc₂S) • ifnBc hdown (D₁.fam c₂ (maxPt c₁ e) hc₂ hE₀))
      (toKCC S (cPow S n₂ c₂ hc₂ hc₂S) • ifnBc hdown (D₂.fam c₂ (maxPt c₁ e) hc₂ hE₀)),
      fun T hST c hc hcT a ha h₂ h₁ hbox => ?_⟩
    have hb₁ := (inBox_append_iff e _ _).mp ((append_split a).symm ▸ hbox)
    rw [integral_tensorPiece D₁ D₂ T hST c e hc he hcT (hST heS) a ha c hc hcT le_rfl (le_maxPt_left c e) hbox,
      ifnBc_tensorIFn, ifnBc_kccSmul, ifnBc_kccSmul, ifnBc_ifnBc, ifnBc_ifnBc, kccBc_cPow, kccBc_cPow]
    have hball : indBall T a c hc ha hcT = indBall T (Fin.append (fun i => a (Fin.castAdd n₂ i))
        (fun i => a (Fin.natAdd n₁ i))) c hc (append_mem_base (fun i => ha _) (fun i => ha _)) hcT := by
      congr 1; exact (append_split a).symm
    rw [hball]
    have hE₁ : ∀ x : Fin n₁ → VF M, InBox e x → InBox (maxPt c₁ e) x := fun x hx i => (hx i).trans (le_maxPt_right c₁ e)
    have hE₂ : ∀ x : Fin n₂ → VF M, InBox e x → InBox (maxPt c₁ e) x := fun x hx i => (hx i).trans (le_maxPt_right c₁ e)
    rw [integral_tensor_dist D₁ D₂ T hST c₂ (maxPt c₁ e) hc₂ hE₀ (hST hc₂S) (hST hE₀S) _ _ _ _ c hc hcT h₂
        (h₁.trans (le_maxPt_left c₁ e)) (hE₁ _ hb₁.1) (hE₂ _ hb₁.2),
      D₁.val_indep T hST _ _ c c hc hc hcT hcT rfl _ _ _ _ _ _ (hE₁ _ hb₁.1)
        (fun i => (hb₁.1 i).trans (le_maxPt_right c e)),
      D₂.val_indep T hST _ _ c c hc hc hcT hcT rfl _ _ _ _ _ _ (hE₂ _ hb₁.2)
        (fun i => (hb₁.2 i).trans (le_maxPt_right c e))]

/-- **Definition 5.16: the tensor product `𝔡₁ ⊗ 𝔡₂`.** -/
def tensorDist : Dist S (n₁ + n₂) := (tensorPieces D₁ D₂).toDist

/-- **`(𝔡₁ ⊗ 𝔡₂)((a₁, a₂), v(c)) = 𝔡₁(a₁, v(c)) 𝔡₂(a₂, v(c))`.** -/
theorem val_tensorDist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a₁ : Fin n₁ → VF M)
    (a₂ : Fin n₂ → VF M) (ha₁ : ∀ i, (a₁ i).val ∈ (T.C.base : Set M)) (ha₂ : ∀ i, (a₂ i).val ∈ (T.C.base : Set M))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (hb₁ : InBox e a₁) (hb₂ : InBox e a₂) :
    (tensorDist D₁ D₂).val T hST (Fin.append a₁ a₂) (append_mem_base ha₁ ha₂) c hc hcT e he heT =
      D₁.val T hST a₁ ha₁ c hc hcT e he heT * D₂.val T hST a₂ ha₂ c hc hcT e he heT := by
  have hb : InBox e (Fin.append a₁ a₂) := (inBox_append_iff e a₁ a₂).mpr ⟨hb₁, hb₂⟩
  rw [tensorDist, Pieces.val_toDist _ T hST _ _ c hc hcT e he heT hb]
  show integralIFn T (n₁ + n₂) (mulIFn T (n₁ + n₂) (ifnBc _ (tensorPiece D₁ D₂ c e hc he)) _) = _
  rw [ifnBc_tensorPiece D₁ D₂ T hST c e hc he hcT heT, integral_tensor_dist D₁ D₂ T hST c (maxPt c e) hc (maxPt_ne_zero hc he) hcT (maxPt_mem hcT heT) a₁ a₂ ha₁ ha₂ c hc hcT le_rfl
      (le_maxPt_left c e) (fun i => (hb₁ i).trans (le_maxPt_right c e)) (fun i => (hb₂ i).trans (le_maxPt_right c e)),
    D₁.val_indep T hST _ _ c c hc hc hcT hcT rfl _ _ _ _ _ _ (fun i => (hb₁ i).trans (le_maxPt_right c e)) hb₁,
    D₂.val_indep T hST _ _ c c hc hc hcT hcT rfl _ _ _ _ _ _ (fun i => (hb₂ i).trans (le_maxPt_right c e)) hb₂]

/-- **`(𝔡₁ ⊗ 𝔡₂)'(f₁ ⊗ f₂) = 𝔡₁'(f₁) 𝔡₂'(f₂)`.** -/
theorem funct_tensorDist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f₁ : IFn T n₁) (f₂ : IFn T n₂) :
    (tensorDist D₁ D₂).funct T hST (tensorIFn T n₁ n₂ f₁ f₂) = D₁.funct T hST f₁ * D₂.funct T hST f₂ := by
  obtain ⟨sd₁⟩ := exists_sdata f₁
  obtain ⟨sd₂⟩ := exists_sdata f₂
  set r := minPt sd₁.r sd₂.r with hr
  set e := maxPt sd₁.e₁ sd₂.e₁ with he
  have hr0 : r ≠ 0 := minPt_ne_zero sd₁.hr0 sd₂.hr0
  have he0 : e ≠ 0 := maxPt_ne_zero sd₁.he₁0 sd₂.he₁0
  have hrT : r.val ∈ (T.C.base : Set M) := minPt_mem sd₁.hr sd₂.hr
  have heT : e.val ∈ (T.C.base : Set M) := maxPt_mem sd₁.he₁ sd₂.he₁
  have hs₁ : ∀ x, ¬ InBox e x → valueKCC f₁ x = 0 := fun x hx =>
    Dist.suppIn_box sd₁.supp x (fun h => hx (fun i => (h i).trans (le_maxPt_left _ _)))
  have hs₂ : ∀ x, ¬ InBox e x → valueKCC f₂ x = 0 := fun x hx =>
    Dist.suppIn_box sd₂.supp x (fun h => hx (fun i => (h i).trans (le_maxPt_right _ _)))
  have hc₁ : ConstAt r f₁ := sd₁.const.mono (minPt_le_left _ _)
  have hc₂ : ConstAt r f₂ := sd₂.const.mono (minPt_le_right _ _)
  rw [tensorDist, Pieces.funct_toDist _ T hST _ r e hr0 he0 hrT heT (supp_tensor hs₁ hs₂) (hc₁.tensor hc₂)]
  show integralIFn T (n₁ + n₂) (mulIFn T (n₁ + n₂) _ (ifnBc _ (tensorPiece D₁ D₂ r e hr0 he0))) = _
  have hE : ∀ (n : ℕ) (f : IFn T n), (∀ x, ¬ InBox e x → valueKCC f x = 0) → ∀ x, ¬ InBox (maxPt r e) x → valueKCC f x = 0 :=
    fun n f hs x hx => hs x (fun h => hx (fun i => (h i).trans (le_maxPt_right r e)))
  rw [ifnBc_tensorPiece D₁ D₂ T hST r e hr0 he0 hrT heT, mulIFn_tensorIFn, integralIFn_tensorIFn,
    D₁.funct_eq T hST f₁ r (maxPt r e) hr0 (maxPt_ne_zero hr0 he0) hrT (maxPt_mem hrT heT) (hE n₁ f₁ hs₁) hc₁,
    D₂.funct_eq T hST f₂ r (maxPt r e) hr0 (maxPt_ne_zero hr0 he0) hrT (maxPt_mem hrT heT) (hE n₂ f₂ hs₂) hc₂]
  unfold Dist.phi
  rw [mulIFn_comm f₁, mulIFn_comm f₂, mulIFn_kccSmul_left, mulIFn_kccSmul_left, integralIFn_smul, integralIFn_smul,
    mulIFn_comm (ifnBc _ (D₁.fam r _ hr0 _)), mulIFn_comm (ifnBc _ (D₂.fam r _ hr0 _))]

end TensorDist

/-! ### Extensionality by ball values, and the Fourier transform of a tensor product -/

/-- **A distribution is determined by its ball values** `𝔡(a, v(c))` with `|a| ≤ |e|`, `|c| ≤ |e|`. -/
theorem Dist.ext_val {S : Setting M} {n : ℕ} {D₁ D₂ : Dist S n}
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
      (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
      (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)), InBox e a → Valued.v c ≤ Valued.v e →
        D₁.val T hST a ha c hc hcT e he heT = D₂.val T hST a ha c hc hcT e he heT) :
    D₁ = D₂ := by
  refine Dist.ext_funct fun T hST f => ?_
  obtain ⟨sd⟩ := exists_sdata f
  rw [D₁.funct_eq T hST f sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁ (Dist.suppIn_box sd.supp) sd.const,
    D₂.funct_eq T hST f sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁ (Dist.suppIn_box sd.supp) sd.const]
  unfold Dist.phi
  congr 2
  refine ifn_ext_valAt fun x => ?_
  have h₀ := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  rw [ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_ifnBc, ifnBc_ifnBc]
  by_cases hxe : InBox sd.e₁ x
  · congr 1
    obtain ⟨e', he', he'T, h1, h2⟩ := exists_big sd.e₁ sd.r sd.he₁0 sd.hr0 (h₀ sd.he₁) (h₀ sd.hr)
    have hxe' : InBox e' x := fun i => (hxe i).trans h1
    have v₁ := D₁.val_indep _ (hST.trans h₀) x hx sd.r sd.r sd.hr0 sd.hr0 (h₀ sd.hr) (h₀ sd.hr) rfl sd.e₁ e' sd.he₁0
      he' (h₀ sd.he₁) he'T hxe hxe'
    have v₂ := D₂.val_indep _ (hST.trans h₀) x hx sd.r sd.r sd.hr0 sd.hr0 (h₀ sd.hr) (h₀ sd.hr) rfl sd.e₁ e' sd.he₁0
      he' (h₀ sd.he₁) he'T hxe hxe'
    exact v₁.trans ((h _ _ x hx sd.r sd.hr0 _ e' he' he'T hxe' h2).trans v₂.symm)
  · have h0 : valAt (ifnBc h₀ f) x hx = 0 := by
      rw [← valueKCC_eq_valAt]; exact Dist.suppIn_box sd.supp x hxe
    rw [h0, zero_mul, zero_mul]

section FourierTensor

variable {T : Setting M} {n₁ n₂ : ℕ}

theorem append_mem_left {x : Fin n₁ → VF M} {y : Fin n₂ → VF M} {U : Setting M}
    (h : ∀ k, (Fin.append x y k).val ∈ (U.C.base : Set M)) : ∀ i, (x i).val ∈ (U.C.base : Set M) :=
  fun i => by simpa only [Fin.append_left] using h (Fin.castAdd n₂ i)

theorem append_mem_right {x : Fin n₁ → VF M} {y : Fin n₂ → VF M} {U : Setting M}
    (h : ∀ k, (Fin.append x y k).val ∈ (U.C.base : Set M)) : ∀ i, (y i).val ∈ (U.C.base : Set M) :=
  fun i => by simpa only [Fin.append_right] using h (Fin.natAdd n₁ i)

/-- **`(f ⊗ g) exp_{(b₁, b₂)} = (f exp_{b₁}) ⊗ (g exp_{b₂})`.** -/
theorem twistIFn_tensorIFn (b₁ : Fin n₁ → VF M) (b₂ : Fin n₂ → VF M) (hb₁ : ∀ i, (b₁ i).val ∈ (T.C.base : Set M))
    (hb₂ : ∀ i, (b₂ i).val ∈ (T.C.base : Set M)) (f : IFn T n₁) (g : IFn T n₂) :
    twistIFn T (Fin.append b₁ b₂) (append_mem_base hb₁ hb₂) (tensorIFn T n₁ n₂ f g) =
      tensorIFn T n₁ n₂ (twistIFn T b₁ hb₁ f) (twistIFn T b₂ hb₂ g) := by
  refine ifn_ext fun z => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  rw [valueKCC_twistIFn, valueKCC_tensorIFn, valueKCC_tensorIFn, valueKCC_twistIFn, valueKCC_twistIFn, map_mul,
    map_mul, kccBc_kccExp, kccBc_kccExp]
  have hsum : ∑ k, Fin.append b₁ b₂ k * Fin.append x y k = (∑ i, b₁ i * x i) + ∑ j, b₂ j * y j := by
    rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
  rw [kccExp_congr _ hsum, kccExp_add _ _ (ext0_left_le x y (chi_mem_ext0 b₁ hb₁ x))
    (ext0_right_le x y (chi_mem_ext0 b₂ hb₂ y))]
  ring

/-- **The Fourier transform of a tensor product**: `(f ⊗ g)^ = f̂ ⊗ ĝ`. -/
theorem fourierIFn_tensorIFn (f : IFn T n₁) (g : IFn T n₂) :
    fourierIFn T (n₁ + n₂) (tensorIFn T n₁ n₂ f g) = tensorIFn T n₁ n₂ (fourierIFn T n₁ f) (fourierIFn T n₂ g) := by
  refine ifn_ext fun z => ?_
  obtain ⟨b₁, b₂, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  set U := ext0 T (Fin.append b₁ b₂) with hU
  have hb := coord_mem_ext0 (S := T) (Fin.append b₁ b₂)
  rw [valueKCC_fourierIFn, valueKCC_tensorIFn, valueKCC_fourierIFn, valueKCC_fourierIFn, fourierAt_bc, fourierAt_bc,
    ifnBc_tensorIFn, ifnBc_ifnBc, ifnBc_ifnBc]
  show integralIFn U (n₁ + n₂) (twistIFn U (Fin.append b₁ b₂) hb _) =
    integralIFn U n₁ (twistIFn U b₁ _ _) * integralIFn U n₂ (twistIFn U b₂ _ _)
  rw [show twistIFn U (Fin.append b₁ b₂) hb _ = twistIFn U (Fin.append b₁ b₂)
      (append_mem_base (append_mem_left hb) (append_mem_right hb)) _ from rfl,
    twistIFn_tensorIFn, integralIFn_tensorIFn]

end FourierTensor

section FourierTensorDist

variable {S : Setting M} {n₁ n₂ : ℕ} (D₁ : Dist S n₁) (D₂ : Dist S n₂)

/-- **`𝓕(𝔡₁ ⊗ 𝔡₂) = 𝔡̂₁ ⊗ 𝔡̂₂`** (Definition 5.16). -/
theorem fourierDist_tensorDist : fourierDist (tensorDist D₁ D₂) = tensorDist (fourierDist D₁) (fourierDist D₂) := by
  refine Dist.ext_val fun T hST a ha c hc hcT e he heT hae hce => ?_
  obtain ⟨a₁, a₂, rfl⟩ : ∃ x y, Fin.append x y = a := ⟨_, _, append_split a⟩
  have hb := (inBox_append_iff e a₁ a₂).mp hae
  rw [show ha = append_mem_base (append_mem_left ha) (append_mem_right ha) from rfl,
    val_tensorDist _ _ T hST a₁ a₂ (append_mem_left ha) (append_mem_right ha) c hc hcT e he heT hb.1 hb.2, val_fourierDist _ T hST _ _ c hc hcT e he heT hae,
    val_fourierDist _ T hST _ _ c hc hcT e he heT hb.1, val_fourierDist _ T hST _ _ c hc hcT e he heT hb.2,
    indBall_append a₁ a₂ c hc (append_mem_left ha) (append_mem_right ha) hcT, fourierIFn_tensorIFn, funct_tensorDist]

end FourierTensorDist

end FourierSection5.Bdd
