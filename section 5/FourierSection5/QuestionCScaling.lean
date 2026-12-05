import FourierSection5.BoundedLibrary

/-! # Unit scaling of Fourier transforms of almost integrable functions on `VF` -/

set_option autoImplicit false

noncomputable section
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : Setting M}

/-- An auxiliary ball supplies the second coordinate required by `integralIFn_unary`.
Its integral is invertible, so it cancels after applying Fubini. -/
private theorem integralIFn_eq_of_unit_mul {T : Setting M} (u : VF M)
    (hu : Valued.v u = 1) (huT : u.val ∈ (T.C.base : Set M)) {f g : IFn T 1}
    (hfg : ∀ (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
      (x : Fin 1 → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
      valAt (ifnBc hTU f) x hx =
        valAt (ifnBc hTU g) (fun i => u * x i) (fun i => Bounded.vf_mul_mem (hTU huT) (hx i))) :
    integralIFn T 1 f = integralIFn T 1 g := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact zero_ne_one hu
  let i : Fin (1 + 1) := Fin.castAdd 1 0
  let j : Fin (1 + 1) := Fin.natAdd 1 0
  have hij : j ≠ i := by decide
  let k := indBall T (0 : Fin 1 → VF M) u hu0 (fun _ => T.zero_mem_base) huT
  let A := unaryIFn T (1 + 1) i j hij u⁻¹ 0 (inv_ne_zero hu0) (T.inv_mem_base huT) T.zero_mem_base
  have hpoint (x z : Fin 1 → VF M) :
      Bounded.unaryPt i j u⁻¹ 0 (Fin.append x z) = Fin.append (fun l => u * x l) z := by
    change Bounded.unaryPt (Fin.castAdd 1 0) (Fin.natAdd 1 0) u⁻¹ 0 (Fin.append x z) = _
    rw [unaryPt_scale]
    congr 1
    funext l
    change u⁻¹⁻¹ * x 0 = u * x l
    rw [Subsingleton.elim l 0]
    exact congrArg (fun t : VF M => t * x 0) (inv_inv u)
  have heq : tensorIFn T 1 1 f k = A (tensorIFn T 1 1 g k) := by
    refine ifn_ext_valAt fun p => ?_
    obtain ⟨x, z, rfl⟩ := exists_append (n := 1) (m := 1) p
    let U := ext0 T (Fin.append x z)
    have hTU := base_subset_ext0 T (Fin.append x z)
    have hp := coord_mem_ext0 (S := T) (Fin.append x z)
    have hx := append_mem_left (x := x) (y := z) hp
    have hz := append_mem_right (x := x) (y := z) hp
    have hux : ∀ l, (u * x l).val ∈ (U.C.base : Set M) := fun l => Bounded.vf_mul_mem (hTU huT) (hx l)
    have htrans : ∀ l, (Bounded.unaryPt i j u⁻¹ 0 (Fin.append x z) l).val ∈ (U.C.base : Set M) :=
      hpoint x z ▸ append_mem_base hux hz
    change valAt (ifnBc hTU (tensorIFn T 1 1 f k)) (Fin.append x z) (append_mem_base hx hz) =
      valAt (ifnBc hTU (A (tensorIFn T 1 1 g k))) (Fin.append x z) (append_mem_base hx hz)
    have hA := valAt_unaryIFn hTU i j hij u⁻¹ 0 (inv_ne_zero hu0) (T.inv_mem_base huT)
      T.zero_mem_base (tensorIFn T 1 1 g k) (Fin.append x z) (append_mem_base hx hz) htrans
    change valAt (ifnBc hTU (A (tensorIFn T 1 1 g k))) (Fin.append x z) _ = _ at hA
    rw [hA, valAt_congr_pt _ (hpoint x z) htrans (append_mem_base hux hz), ifnBc_tensorIFn, ifnBc_tensorIFn,
      valAt_tensorIFn _ _ x z hx hz, valAt_tensorIFn _ _ (fun l => u * x l) z hux hz, hfg U hTU x hx]
  have hJac : T.jac u⁻¹ (inv_ne_zero hu0) (T.inv_mem_base huT) = 1 := by
    have hfinite : finiteValue u⁻¹ (inv_ne_zero hu0) = 1 := by
      apply Subtype.ext
      change vfValue u⁻¹ = (1 : Gamma M).val
      rw [← vfValue_one' (M := M)]
      apply (DiamondIntegral.Section7.Lemma720.vfValue_eq_iff modelValued_compatible _ _).mpr
      erw [map_inv₀, hu, inv_one, map_one]
    show Bounded.toKRC T.hc (ModelValueGroup M) _ (Bounded.cls T.hc (Bounded.ptObj T.hc _)) = 1
    rw [ptObj_of_eq_one T.hc _ hfinite]
    rw [show (Bounded.cls T.hc (Bounded.pointObject T.hc (T.C.base : Set M)) :
      Bounded.KD T.hc (ModelValueGroup M) _) = 1 from ringClass_one _ T.hc _, map_one]
  have hA := integralIFn_unary i j hij u⁻¹ 0 (inv_ne_zero hu0) (T.inv_mem_base huT)
    T.zero_mem_base (tensorIFn T 1 1 g k)
  change integralIFn T (1 + 1) (A (tensorIFn T 1 1 g k)) = _ at hA
  rw [hJac, one_smul] at hA
  have hInt := (congrArg (integralIFn T (1 + 1)) heq).trans hA
  rw [integralIFn_tensorIFn, integralIFn_tensorIFn] at hInt
  have hUnit : IsUnit (integralIFn T 1 k) := by
    change IsUnit (integralIFn T 1 (indBall T 0 u hu0 (fun _ => T.zero_mem_base) huT))
    rw [integral_indBall']
    exact (IsUnit.of_mul_eq_one _ (oPow'_mul_cPow (T := T) (n := 1) u hu0 huT)).map (toKCC T)
  exact hUnit.mul_right_cancel hInt

/-- Every restriction `h.on` (the base change of `h.piece`) has equal values at `x` and
`u * x` when `x` is in its box. A unit preserves the box, and the unit, box parameter, and
point may belong to any extension of the base. -/
def AlmostInt.UnitInvariant (h : AlmostInt S 1) : Prop :=
  ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (u : VF M), Valued.v u = 1 → ∀ (huT : u.val ∈ (T.C.base : Set M))
      (x : Fin 1 → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)), InBox e x →
      valAt (h.on T hST e he heT) (fun i => u * x i) (fun i => Bounded.vf_mul_mem huT (hx i)) =
        valAt (h.on T hST e he heT) x hx

private theorem inBox_unit_mul {e u : VF M} (hu : Valued.v u = 1) (x : Fin 1 → VF M) :
    InBox e (fun i => u * x i) ↔ InBox e x := by
  unfold InBox
  refine forall_congr' fun i => ?_
  erw [Valuation.map_mul, hu, one_mul]

/-- The Fourier transform of the regular distribution of a unit-invariant function has
equal ball values at `u * a` and `a` at every point-coded radius. -/
theorem AlmostInt.fourierDist_ball_unit_mul (h : AlmostInt S 1) (hh : h.UnitInvariant)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a u c : VF M)
    (haT : a.val ∈ (T.C.base : Set M)) (huT : u.val ∈ (T.C.base : Set M))
    (hu : Valued.v u = 1) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) :
    (fourierDist h.dist).ball T hST (fun _ : Fin 1 => u * a) (fun _ => Bounded.vf_mul_mem huT haT)
        (finiteValue c hc) (T.value_named c hc hcT) =
      (fourierDist h.dist).ball T hST (fun _ : Fin 1 => a) (fun _ => haT)
        (finiteValue c hc) (T.value_named c hc hcT) := by
  -- The Fourier transform of the ball indicator is supported in the box coded by `c⁻¹`.
  simp only [Dist.ball, gball_eq_indBall _ _ c hc hcT, funct_fourierDist]
  rw [h.funct_dist T hST _ c⁻¹ (inv_ne_zero hc) (T.inv_mem_base hcT)
      (supp_fourier_indBall _ c hc _ hcT),
    h.funct_dist T hST _ c⁻¹ (inv_ne_zero hc) (T.inv_mem_base hcT)
      (supp_fourier_indBall _ c hc _ hcT)]
  apply integralIFn_eq_of_unit_mul u hu huT
  intro U hTU x hx
  rw [ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_fourierIFn, ifnBc_fourierIFn,
    ifnBc_indBall, ifnBc_indBall, valAt_fourierIFn, valAt_fourierIFn]
  erw [h.ifnBc_on hST hTU c⁻¹ (inv_ne_zero hc) (T.inv_mem_base hcT)]
  have hbox := inBox_unit_mul (e := c⁻¹) hu x
  by_cases hmem : InBox c⁻¹ x
  · rw [fourierAt_indBall_in _ _ c hc _ _ _ ((inBox_inv_iff c hc x).mp hmem),
      fourierAt_indBall_in _ _ c hc _ _ _ ((inBox_inv_iff c hc _).mp (hbox.mpr hmem)),
      hh U (hST.trans hTU) c⁻¹ (inv_ne_zero hc) (hTU (T.inv_mem_base hcT)) u hu (hTU huT) x hx hmem]
    congr 2
    apply kccExp_congr
    simp only [Fin.sum_univ_one]
    exact congrArg (fun z : VF M => 0 + z) ((mul_assoc u a (x 0)).trans (mul_left_comm u a (x 0)))
  · rw [fourierAt_indBall_out _ _ c hc _ _ _ (fun hy => hmem ((inBox_inv_iff c hc x).mpr hy)),
      fourierAt_indBall_out _ _ c hc _ _ _ (fun hy => hmem (hbox.mp ((inBox_inv_iff c hc _).mpr hy))),
      zero_mul, zero_mul]

/-- The same Fourier ball value at `b` and `a` when `v(b - a) > v(a)` in additive notation. -/
theorem AlmostInt.fourierDist_ball_eq_of_sub_lt (h : AlmostInt S 1) (hh : h.UnitInvariant)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a b c : VF M)
    (haT : a.val ∈ (T.C.base : Set M)) (hbT : b.val ∈ (T.C.base : Set M))
    (ha : a ≠ 0) (hab : Valued.v (b - a) < Valued.v a)
    (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) :
    (fourierDist h.dist).ball T hST (fun _ : Fin 1 => b) (fun _ => hbT)
        (finiteValue c hc) (T.value_named c hc hcT) =
      (fourierDist h.dist).ball T hST (fun _ : Fin 1 => a) (fun _ => haT)
        (finiteValue c hc) (T.value_named c hc hcT) := by
  have hvba : Valued.v b = Valued.v a := Valuation.map_eq_of_sub_lt Valued.v hab
  have hu : Valued.v (b / a) = 1 := by
    rw [map_div₀, hvba, div_self ((Valuation.ne_zero_iff Valued.v).mpr ha)]
  have huT : (b / a).val ∈ (T.C.base : Set M) := by
    rw [div_eq_mul_inv]
    exact Bounded.vf_mul_mem hbT (T.inv_mem_base haT)
  have ball_congr (x y : VF M) (hx : x.val ∈ (T.C.base : Set M))
      (hy : y.val ∈ (T.C.base : Set M)) (hxy : x = y) :
      (fourierDist h.dist).ball T hST (fun _ : Fin 1 => x) (fun _ => hx)
          (finiteValue c hc) (T.value_named c hc hcT) =
        (fourierDist h.dist).ball T hST (fun _ : Fin 1 => y) (fun _ => hy)
          (finiteValue c hc) (T.value_named c hc hcT) := by
    subst y
    rfl
  exact (ball_congr b (b / a * a) hbT (Bounded.vf_mul_mem huT haT) (div_mul_cancel₀ b ha).symm).trans
    (h.fourierDist_ball_unit_mul hh T hST a (b / a) c haT huT hu hc hcT)

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.AlmostInt.fourierDist_ball_unit_mul
#print axioms FourierSection5.Bdd.AlmostInt.fourierDist_ball_eq_of_sub_lt
