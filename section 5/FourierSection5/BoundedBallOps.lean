import FourierSection5.BoundedTensor

/-!
# Section 5 over `KRC^⋄`: identities for balls, and the regular distributions

Balls with equivalent centres and equal radii are equal (`indBall_congr`); products of nested and disjoint
balls (`mulIFn_indBall_in/_out`); `𝟙_{𝔬(a, v(c))} * 𝟙_{𝔬(0, v(c'))} = 𝐨_{v(c')}ⁿ 𝟙_{𝔬(a, v(c))}` for `|c'| ≤ |c|`
(`convIFn_indBall_small`); the reflection of a convolution and the adjunction `∫ k (g * b) = ∫ (k * b(-·)) g`
(`integral_mul_conv`, from Plancherel and Fourier inversion); the closed box `|x| ≤ |e|` (`cBox`).

The regular distribution of `g ∈ ifn(VFⁿ)` has the family `𝔡_{c,e} = (g * 𝟙_{𝔬(0, v(c))}) 𝟙_{|x| ≤ |e|}`
(`regFam`), with `𝔡_g(a, v(c)) = ∫_{𝔬(a, v(c))} g` (`valAt_regFam`); the fields of a distribution other than
local uniformity: `regFam_vanish`, `regFam_compat`, `regFam_inv`, `regFam_coh`.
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

section BallOps

variable {T : Setting M} {n : ℕ}

theorem v_sub_lt_trans {x y z : VF M} {g : VF M} (h1 : Valued.v (x - y) < Valued.v g) (h2 : Valued.v (y - z) < Valued.v g) :
    Valued.v (x - z) < Valued.v g := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]; exact Valuation.map_add_lt _ h1 h2

theorem valueKCC_zero' (x : Fin n → VF M) : valueKCC (0 : IFn T n) x = 0 := by
  have h := valueKCC_add (0 : IFn T n) 0 x
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- **Balls with equivalent centres and equal radii are equal.** -/
theorem indBall_congr (a a' : Fin n → VF M) (e e' : VF M) (he : e ≠ 0) (he' : e' ≠ 0)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (ha' : ∀ i, (a' i).val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) (he'T : e'.val ∈ (T.C.base : Set M))
    (hv : Valued.v e = Valued.v e') (haa : ∀ i, Valued.v (a i - a' i) < Valued.v e) :
    indBall T a e he ha heT = indBall T a' e' he' ha' he'T := by
  refine ifn_ext fun x => ?_
  by_cases hx : ∀ i, Valued.v (x i - a i) < Valued.v e
  · rw [valueKCC_indBall_mem _ _ _ _ _ _ hx, valueKCC_indBall_mem _ _ _ _ _ _ (fun i => hv ▸ v_sub_lt_trans (hx i) (haa i))]
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hx, valueKCC_indBall_not_mem _ _ _ _ _ _ (fun h => hx (fun i => by
      have h2 : Valued.v (a' i - a i) < Valued.v e := by rw [Valuation.map_sub_swap]; exact haa i
      exact v_sub_lt_trans (hv ▸ h i) h2))]

/-- **A smaller ball inside a ball**: `𝟙_{𝔬(a, v(c))} 𝟙_{𝔬(x, v(c'))} = 𝟙_{𝔬(x, v(c'))}`. -/
theorem mulIFn_indBall_in (a x : Fin n → VF M) (c c' : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M))
    (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M))
    (hcc : Valued.v c' ≤ Valued.v c) (hxa : ∀ i, Valued.v (x i - a i) < Valued.v c) :
    mulIFn T n (indBall T a c hc ha hcT) (indBall T x c' hc' hx hc'T) = indBall T x c' hc' hx hc'T := by
  refine ifn_ext fun y => ?_
  rw [valueKCC_mulIFn]
  by_cases hy : ∀ i, Valued.v (y i - x i) < Valued.v c'
  · rw [valueKCC_indBall_mem _ _ _ _ _ _ hy, valueKCC_indBall_mem _ _ _ _ _ _
      (fun i => v_sub_lt_trans (lt_of_lt_of_le (hy i) hcc) (hxa i)), one_mul]
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hy, mul_zero]

/-- **Disjoint balls**: `𝟙_{𝔬(a, v(c))} 𝟙_{𝔬(x, v(c'))} = 0` for `x ∉ 𝔬(a, v(c))`, `|c'| ≤ |c|`. -/
theorem mulIFn_indBall_out (a x : Fin n → VF M) (c c' : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M))
    (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M))
    (hcc : Valued.v c' ≤ Valued.v c) (hxa : ¬ ∀ i, Valued.v (x i - a i) < Valued.v c) :
    mulIFn T n (indBall T a c hc ha hcT) (indBall T x c' hc' hx hc'T) = 0 := by
  refine ifn_ext fun y => ?_
  rw [valueKCC_mulIFn, valueKCC_zero']
  by_cases hy : ∀ i, Valued.v (y i - x i) < Valued.v c'
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ (fun h => hxa (fun i => by
      have h2 : Valued.v (x i - y i) < Valued.v c := by
        rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le (hy i) hcc
      exact v_sub_lt_trans h2 (h i))), zero_mul]
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hy, mul_zero]

/-- **A ball convolved with a smaller ball at `0`**: `𝟙_{𝔬(a, v(c))} * 𝟙_{𝔬(0, v(c'))} = 𝐨_{v(c')}ⁿ 𝟙_{𝔬(a, v(c))}`. -/
theorem convIFn_indBall_small (a : Fin n → VF M) (c c' : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M))
    (hcc : Valued.v c' ≤ Valued.v c) :
    convIFn T n (indBall T a c hc ha hcT) (indBall T 0 c' hc' (fun _ => T.zero_mem_base) hc'T) =
      toKCC T (oPow' T n c' hc' hc'T) • indBall T a c hc ha hcT := by
  refine ifn_ext_valAt fun x => ?_
  set U := ext0 T x with hU
  have hTU : (T.C.base : Set M) ⊆ (U.C.base : Set M) := base_subset_ext0 T x
  have hxU : ∀ i, (x i).val ∈ (U.C.base : Set M) := coord_mem_ext0 (S := T) x
  rw [ifnBc_convIFn, ifnBc_indBall, ifnBc_indBall, ifnBc_kccSmul, ifnBc_indBall, valAt_kccSmul, kccBc_oPow']
  rw [show (indBall U 0 c' hc' (fun i => hTU ((fun _ => T.zero_mem_base) i)) (hTU hc'T)) =
    indBall U 0 c' hc' (fun _ => U.zero_mem_base) (hTU hc'T) from rfl, valAt_convIFn_indBall]
  by_cases hxa : ∀ i, Valued.v (x i - a i) < Valued.v c
  · rw [mulIFn_indBall_in _ _ _ _ _ _ _ hxU _ _ hcc hxa, integral_indBall', valAt_indBall_mem _ _ _ _ _ _ _ hxa,
      mul_one]
  · rw [mulIFn_indBall_out _ _ _ _ _ _ _ hxU _ _ hcc hxa, map_zero, valAt_indBall_not_mem _ _ _ _ _ _ _ hxa,
      mul_zero]

/-- **The reflection of a convolution.** -/
theorem reflIFn_convIFn (f g : IFn T n) :
    reflIFn T n (convIFn T n f g) = convIFn T n (reflIFn T n f) (reflIFn T n g) := by
  rw [← fourier_inversion, fourierIFn_convIFn, fourierIFn_mulIFn, fourier_inversion, fourier_inversion]

/-- **Convolution is adjoint to convolution by the reflection**: `∫ k (g * b) = ∫ (k * b(-·)) g`. -/
theorem integral_mul_conv (k g b : IFn T n) :
    integralIFn T n (mulIFn T n k (convIFn T n g b)) =
      integralIFn T n (mulIFn T n (convIFn T n k (reflIFn T n b)) g) := by
  have hL : integralIFn T n (mulIFn T n k (convIFn T n g b)) = integralIFn T n
      (mulIFn T n (mulIFn T n (fourierIFn T n g) (fourierIFn T n b)) (fourierIFn T n (reflIFn T n k))) := by
    rw [mulIFn_comm, plancherel, fourierIFn_convIFn]
  have hR : integralIFn T n (mulIFn T n (convIFn T n k (reflIFn T n b)) g) = integralIFn T n
      (mulIFn T n (fourierIFn T n g) (mulIFn T n (fourierIFn T n (reflIFn T n k)) (fourierIFn T n b))) := by
    rw [mulIFn_comm, plancherel, reflIFn_convIFn, reflIFn_reflIFn, fourierIFn_convIFn]
  rw [hL, hR, mulIFn_assoc, mulIFn_comm (fourierIFn T n b)]

variable (T) in
/-- The data of the closed box `{x : |xᵢ| ≤ |e|}`. -/
def cBoxData (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) : CharDataG T n where
  a := 0
  b := fun _ => 0
  e := fun _ => e
  he := fun _ => he
  ha := fun _ => T.zero_mem_base
  hb := fun _ => T.zero_mem_base
  heT := fun _ => heT
  oc := fun _ => true

variable (T) in
/-- **The indicator of the closed box** `|x| ≤ |e|` in `ifn(VFⁿ)`. -/
def cBox (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) : IFn T n :=
  charNGIFn (cBoxData T e he heT) 0 T.zero_mem_base

theorem charCond_cBox (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (d : Fin 1 → VF M)
    (x : Fin n → VF M) : charCondG (cBoxData T e he heT) 0 d x ↔ d 0 ∈ mmSet ∧ InBox e x := by
  simp [charCondG, cBoxData, inD, InBox]

theorem valueKCC_cBox_mem (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
    (hx : InBox e x) : valueKCC (cBox T e he heT) x = 1 := by
  rw [cBox, charNGIFn, valueKCC_mk]
  have hsl : lastSlice T (charNG T n (cBoxData T e he heT) 0 T.zero_mem_base) x = mmFun (ext0 T x) :=
    lastSlice_eq_of_agr _ x _ (fun d => by
      rw [charN_valueG]
      by_cases hd : d 0 ∈ mmSet
      · rw [if_pos ((charCond_cBox e he heT d x).mpr ⟨hd, hx⟩), mmFun_value_mem _ hd]; exact Agr.one
      · rw [if_neg (fun h => hd ((charCond_cBox e he heT d x).mp h).1), mmFun_value_not_mem _ hd]
        exact Agr.zero)
  unfold kccAt
  convert map_one (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
  exact Subtype.ext hsl

theorem valueKCC_cBox_not_mem (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
    (hx : ¬ InBox e x) : valueKCC (cBox T e he heT) x = 0 := by
  rw [cBox, charNGIFn, valueKCC_mk]
  have hsl : lastSlice T (charNG T n (cBoxData T e he heT) 0 T.zero_mem_base) x = 0 :=
    lastSlice_zero_of_value (fun d => by
      rw [charN_valueG, if_neg (fun h => hx ((charCond_cBox e he heT d x).mp h).2)])
  unfold kccAt
  convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
  exact Subtype.ext hsl

theorem ifnBc_cBox {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) : ifnBc h (cBox T e he heT) = cBox (n := n) U e he (h heT) := by
  refine ifn_ext fun x => ?_
  rw [valueKCC_ifnBc]
  by_cases hx : InBox e x
  · rw [valueKCC_cBox_mem _ _ _ _ hx, valueKCC_cBox_mem _ _ _ _ hx, map_one]
  · rw [valueKCC_cBox_not_mem _ _ _ _ hx, valueKCC_cBox_not_mem _ _ _ _ hx, map_zero]

theorem valAt_cBox_mem (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hbox : InBox e x) : valAt (cBox T e he heT) x hx = 1 := by
  rw [valAt, valueKCC_cBox_mem _ _ _ _ hbox, map_one]

/-- **A ball inside the box**: `𝟙_{𝔬(a, v(c))} 𝟙_{|x| ≤ |e|} = 𝟙_{𝔬(a, v(c))}` for `|a| ≤ |e|`, `|c| ≤ |e|`. -/
theorem mulIFn_indBall_cBox (a : Fin n → VF M) (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (hbox : InBox e a) (hce : Valued.v c ≤ Valued.v e) :
    mulIFn T n (indBall T a c hc ha hcT) (cBox T e he heT) = indBall T a c hc ha hcT := by
  refine ifn_ext fun y => ?_
  rw [valueKCC_mulIFn]
  by_cases hy : ∀ i, Valued.v (y i - a i) < Valued.v c
  · rw [valueKCC_indBall_mem _ _ _ _ _ _ hy, valueKCC_cBox_mem _ _ _ _ (fun i => by
      have e1 : y i = (y i - a i) + a i := by ring
      rw [e1]; exact Valuation.map_add_le _ ((hy i).le.trans hce) (hbox i)), mul_one]
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hy, zero_mul]

end BallOps

/-! ### Regular distributions -/

section Regular

variable {S : Setting M} {n : ℕ} (g : IFn S n)

/-- **The family of the regular distribution** `𝔡_g`: `𝔡_{c,e} = (g * 𝟙_{𝔬(0, v(c))}) 𝟙_{|x| ≤ |e|}` over `S⟨c, e⟩`,
whose value at `a` in the box is `∫_{𝔬(a, v(c))} g`. -/
def regFam (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) : IFn (sce S c e) n :=
  mulIFn (sce S c e) n (convIFn (sce S c e) n (ifnBc (base_subset_ext0 S (pt2 c e)) g)
    (indBall (sce S c e) 0 c hc (fun _ => (sce S c e).zero_mem_base) (c_mem_sce S c e)))
    (cBox (sce S c e) e he (e_mem_sce S c e))

theorem ifnBc_regFam {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) :
    ifnBc (sce_le hST hcT heT) (regFam g c e hc he) =
      mulIFn T n (convIFn T n (ifnBc hST g) (indBall T 0 c hc (fun _ => T.zero_mem_base) hcT)) (cBox T e he heT) := by
  rw [regFam, ifnBc_mulIFn, ifnBc_convIFn, ifnBc_ifnBc, ifnBc_indBall, ifnBc_cBox]

/-- **`𝔡_g(a, v(c)) = ∫_{𝔬(a, v(c))} g`** over every larger base, for `a` in the box. -/
theorem valAt_regFam {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hbox : InBox e x) :
    valAt (ifnBc (sce_le hST hcT heT) (regFam g c e hc he)) x hx =
      integralIFn T n (mulIFn T n (ifnBc hST g) (indBall T x c hc hx hcT)) := by
  rw [ifnBc_regFam g hST c e hc he hcT heT, valAt_mulIFn, valAt_cBox_mem _ _ _ _ _ hbox, mul_one, valAt_convIFn_indBall]

theorem regFam_vanish (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) (x : Fin n → VF M) (hx : ¬ InBox e x) :
    valueKCC (regFam g c e hc he) x = 0 := by
  rw [regFam, valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, mul_zero]

theorem regFam_coh (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c c' e : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (he : e ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hcc : Valued.v c' ≤ Valued.v c) (hbox : InBox e a) (hce : Valued.v c ≤ Valued.v e) :
    toKCC T (oPow' T n c' hc' hc'T) * valAt (ifnBc (sce_le hST hcT heT) (regFam g c e hc he)) a ha =
      integralIFn T n (mulIFn T n (indBall T a c hc ha hcT) (ifnBc (sce_le hST hc'T heT) (regFam g c' e hc' he))) := by
  rw [valAt_regFam g hST c e hc he hcT heT a ha hbox, ifnBc_regFam g hST c' e hc' he hc'T heT, mulIFn_comm (convIFn T n _ _), ← mulIFn_assoc,
    mulIFn_indBall_cBox _ _ _ _ _ _ _ _ hbox hce, integral_mul_conv, reflIFn_indBall]
  have h0 : indBall T (-0 : Fin n → VF M) c' hc' (neg_mem_base' (fun _ => T.zero_mem_base)) hc'T =
      indBall T 0 c' hc' (fun _ => T.zero_mem_base) hc'T := by
    congr 1; exact neg_zero
  rw [h0, convIFn_indBall_small _ _ _ _ _ _ _ _ hcc, mulIFn_kccSmul_left, integralIFn_smul, mulIFn_comm]

theorem regFam_compat (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c c' e e' : VF M) (hc : c ≠ 0)
    (hc' : c' ≠ 0) (he : e ≠ 0) (he' : e' ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) (he'T : e'.val ∈ (T.C.base : Set M)) (hv : Valued.v c = Valued.v c')
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hb : InBox e x) (hb' : InBox e' x) :
    valAt (ifnBc (sce_le hST hcT heT) (regFam g c e hc he)) x hx =
      valAt (ifnBc (sce_le hST hc'T he'T) (regFam g c' e' hc' he')) x hx := by
  rw [valAt_regFam g hST c e hc he hcT heT x hx hb, valAt_regFam g hST c' e' hc' he' hc'T he'T x hx hb',
    indBall_congr x x c c' hc hc' hx hx hcT hc'T hv (fun i => by rw [sub_self, map_zero]; exact (Valuation.pos_iff _).mpr hc)]

theorem regFam_inv (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (x x' : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hx' : ∀ i, (x' i).val ∈ (T.C.base : Set M))
    (hb : InBox e x) (hb' : InBox e x') (hxx : ∀ i, Valued.v (x i - x' i) < Valued.v c) :
    valAt (ifnBc (sce_le hST hcT heT) (regFam g c e hc he)) x hx =
      valAt (ifnBc (sce_le hST hcT heT) (regFam g c e hc he)) x' hx' := by
  rw [valAt_regFam g hST c e hc he hcT heT x hx hb, valAt_regFam g hST c e hc he hcT heT x' hx' hb',
    indBall_congr x x' c c hc hc hx hx' hcT hcT rfl hxx]

end Regular

end FourierSection5.Bdd
