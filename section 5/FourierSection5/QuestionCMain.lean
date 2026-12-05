import FourierSection5.QuestionCSeparated
import FourierSection5.QuestionCTheoremUMain

/-!
# Question C in terms of locally integrable functions

Lemma 5.6 gives compatible restrictions of the Fourier density on bounded clopen
definable subsets of its stabilization locus.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open scoped BigOperators

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S T T' R : Setting M} {n : ℕ}

local notation "Pt" k => (Fin k → VF M)
local notation "Poly" k => MvPolynomial (Fin k) (VF M)
private abbrev Base (T : Setting M) : Set M := T.C.base
private abbrev DefOver (T : Setting M) (U : Set (Pt n)) : Prop :=
  (Base T).Definable LRV (vfValues '' U)
private abbrev BoundedVF (U : Set (Pt n)) : Prop :=
  ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i)

/-- A locally integrable function on the open definable set `V`, specified by its
zero-extended restrictions to bounded clopen definable subsets over each extension of `S`. -/
structure LocIntFn (S : Setting M) {n : ℕ} (V : Set (Pt n)) where
  V_def : DefOver S V
  V_open : IsOpen V
  on (T : Setting M) (hST : Base S ⊆ Base T) (U : Set (Pt n))
    (hU : DefOver T U) (hUcl : IsClopen U) (hUb : BoundedVF U) (hUV : U ⊆ V) : IFn T n
  vanish (T : Setting M) (hST : Base S ⊆ Base T) (U : Set (Pt n))
    (hU : DefOver T U) (hUcl : IsClopen U) (hUb : BoundedVF U) (hUV : U ⊆ V)
    (x : Pt n) (hx : x ∉ U) : valueKCC (on T hST U hU hUcl hUb hUV) x = 0
  agree (T T' : Setting M) (hST : Base S ⊆ Base T) (hTT' : Base T ⊆ Base T')
    (U W : Set (Pt n)) (hU : DefOver T U) (hW : DefOver T' W) (hUcl : IsClopen U)
    (hWcl : IsClopen W) (hUb : BoundedVF U) (hWb : BoundedVF W) (hUV : U ⊆ V) (hWV : W ⊆ V)
    (x : Pt n) (hxU : x ∈ U) (hxW : x ∈ W) :
      valueKCC (ifnBc hTT' (on T hST U hU hUcl hUb hUV)) x =
        valueKCC (on T' (hST.trans hTT') W hW hWcl hWb hWV) x

namespace LocIntFn

variable {V : Set (Fin n → VF M)} (f : LocIntFn S V)

/-- Every point of `V` has a ball inside `V` on which the restriction has constant values,
evaluated over common settings containing the center, radius and evaluation points. -/
def LocallyConstant : Prop :=
  ∀ (T : Setting M) (hST : Base S ⊆ Base T) (a : Pt n) (ha : ∀ i, (a i).val ∈ Base T),
    a ∈ V → ∃ (r : VF M) (_hr : r ≠ 0) (_hrT : r.val ∈ Base T)
      (hB : DefOver T (ballV a r)) (hBcl : IsClopen (ballV a r)) (hBb : BoundedVF (ballV a r))
      (hBV : ballV a r ⊆ V),
      ∀ (T' : Setting M) (hTT' : Base T ⊆ Base T') (b : Pt n) (hb : ∀ i, (b i).val ∈ Base T'),
        b ∈ ballV a r →
        let g := ifnBc hTT' (f.on T hST (ballV a r) hB hBcl hBb hBV)
        valAt g b hb = valAt g a (fun i => hTT' (ha i))

/-- The integral `∫_U f` of the restriction to `U`. -/
def integral (T : Setting M) (hST : Base S ⊆ Base T) (U : Set (Pt n))
    (hU : DefOver T U) (hUcl : IsClopen U) (hUb : BoundedVF U) (hUV : U ⊆ V) : KCC T :=
  integralIFn T n (f.on T hST U hU hUcl hUb hUV)

/-- On each bounded clopen definable `U ⊆ V`, the distribution on `𝟙_U` equals `∫_U f`. -/
def Represents (D : Dist S n) : Prop :=
  ∀ (T : Setting M) (hST : Base S ⊆ Base T) (U : Set (Pt n))
    (hU : DefOver T U) (hUcl : IsClopen U) (hUb : BoundedVF U) (hUV : U ⊆ V),
      D.funct T hST (clopenIndicator T U hU hUcl hUb) = f.integral T hST U hU hUcl hUb hUV

end LocIntFn

section Stabilization

variable {D : Dist S n} {K : D.Stab} {U W : Set (Fin n → VF M)}

private structure DensityParameters (K : D.Stab) (T : Setting M) (U : Set (Pt n)) where
  c : VF M
  e : VF M
  hc : c ≠ 0
  he : e ≠ 0
  hcT : c.val ∈ Base T
  heT : e.val ∈ Base T
  hce : Valued.v c ≤ Valued.v e
  inBox : ∀ x ∈ U, InBox e x
  p_le : ∀ x ∈ U, (K.p x).val ≤ vfValue c

private def DensityParameters.density (q : DensityParameters K T U) (hST : Base S ⊆ Base T) :
    IFn T n :=
  toKCC T (cPow T n q.c q.hc q.hcT) • ifnBc (sce_le hST q.hcT q.heT) (D.fam q.c q.e q.hc q.he)

private theorem exists_densityParameters (K : D.Stab) (hST : Base S ⊆ Base T)
    (hU : DefOver T U) (hUcl : IsClopen U) (hUb : BoundedVF U) (hUV : U ⊆ K.V) :
    ∃ q : DensityParameters K T U,
      ∀ φ : IFn T n, (∀ x, valueKCC φ x ≠ 0 → x ∈ U) →
        D.funct T hST φ = integralIFn T n (mulIFn T n φ (q.density hST)) := by
  obtain ⟨d⟩ := exists_sdata (clopenIndicator T U hU hUcl hUb)
  have hbox (x : Pt n) (hx : x ∈ U) : InBox d.e₁ x := by
    by_contra h
    have hz := Dist.suppIn_box d.supp x h
    rw [valueKCC_clopenIndicator, ite_eq_left hx] at hz
    let := FourierSection3.Bdd.kcc_nontrivial (ext0 T x)
    exact one_ne_zero hz
  obtain ⟨c, hc, hcT, hce, hp, hf⟩ :=
    K.lemma_5_6_closed T hST U hU hUcl.isClosed hUV d.e₁ d.he₁0 d.he₁ hbox
  exact ⟨⟨c, d.e₁, hc, d.he₁0, hcT, d.he₁, hce, hbox, hp⟩, hf⟩

private theorem DensityParameters.valAt_bc (q : DensityParameters K T U)
    (hST : Base S ⊆ Base T) (hTT' : Base T ⊆ Base T') (x : Pt n) (hx : ∀ i, (x i).val ∈ Base T') :
    valAt (ifnBc hTT' (q.density hST)) x hx =
      toKCC T' (cPow T' n q.c q.hc (hTT' q.hcT)) *
        D.val T' (hST.trans hTT') x hx q.c q.hc (hTT' q.hcT) q.e q.he (hTT' q.heT) := by
  rw [DensityParameters.density, ifnBc_kccSmul, kccBc_cPow, ifnBc_ifnBc, valAt_kccSmul, Dist.val]

private theorem DensityParameters.value_eq (q : DensityParameters K T U) (q' : DensityParameters K T' W)
    (hST : Base S ⊆ Base T) (hST' : Base S ⊆ Base T')
    (hTR : Base T ⊆ Base R) (hT'R : Base T' ⊆ Base R)
    (x : Pt n) (hx : ∀ i, (x i).val ∈ Base R) (hxU : x ∈ U) (hxW : x ∈ W) (hxV : x ∈ K.V) :
    valAt (ifnBc hTR (q.density hST)) x hx = valAt (ifnBc hT'R (q'.density hST')) x hx := by
  rw [q.valAt_bc, q'.valAt_bc]
  have hSR := hST.trans hTR
  rcases le_total (Valued.v q'.c) (Valued.v q.c) with h | h
  · rw [K.density_eq R hSR x hx hxV q.c q'.c q.hc q'.hc (hTR q.hcT) (hT'R q'.hcT)
        q.e q.he (hTR q.heT) (q.inBox x hxU) (q.p_le x hxU) h q.hce,
      D.val_indep R hSR x hx q'.c q'.c q'.hc q'.hc (hT'R q'.hcT) (hT'R q'.hcT)
        rfl q.e q'.e q.he q'.he (hTR q.heT) (hT'R q'.heT) (q.inBox x hxU) (q'.inBox x hxW)]
  · rw [K.density_eq R hSR x hx hxV q'.c q.c q'.hc q.hc (hT'R q'.hcT) (hTR q.hcT)
        q'.e q'.he (hT'R q'.heT) (q'.inBox x hxW) (q'.p_le x hxW) h q'.hce,
      D.val_indep R hSR x hx q.c q.c q.hc q.hc (hTR q.hcT) (hTR q.hcT)
        rfl q.e q'.e q.he q'.he (hTR q.heT) (hT'R q'.heT) (q.inBox x hxU) (q'.inBox x hxW)]

private theorem indicator_vanish (hU : DefOver T U) (hUcl : IsClopen U) (hUb : BoundedVF U)
    (x : Pt n) (hx : x ∉ U) : valueKCC (clopenIndicator T U hU hUcl hUb) x = 0 := by
  rw [valueKCC_clopenIndicator, ite_eq_right hx]

private theorem indicator_valAt_bc (hTT' : Base T ⊆ Base T')
    (hU : DefOver T U) (hUcl : IsClopen U) (hUb : BoundedVF U)
    (x : Pt n) (hx : ∀ i, (x i).val ∈ Base T') (hxU : x ∈ U) :
    valAt (ifnBc hTT' (clopenIndicator T U hU hUcl hUb)) x hx = 1 :=
  valAt_ifnBc_of_one hTT' (by rw [valueKCC_clopenIndicator, ite_eq_left hxU]) hx

private theorem stab_radius_named (K : D.Stab) (hST : Base S ⊆ Base T)
    (a : Pt n) (ha : ∀ i, (a i).val ∈ Base T) (haV : a ∈ K.V) :
    Bounded.GammaNamed (Base T) (K.p a) := by
  have hA : DefOver T ({a} : Set (Pt n)) := by
    unfold DefOver
    rw [Set.image_singleton]
    have h := Set.definable_iInter_of_finite (L := LRV) (A := Base T)
      (f := fun i : Fin n => {z : Fin n → M | z i = (a i).val})
      (fun i => (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ (ha i)))
    convert h using 1
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact funext_iff
  have hG : (Base T).Definable LRV (vfGammaGraph {a} K.p) := by
    rw [vfGammaGraph_restrict_of_subset (Set.singleton_subset_iff.mpr haV)]
    exact (K.p_def.mono hST).inter (hA.preimage_comp Sum.inl)
  simpa only [Bounded.GammaNamed, Set.image_singleton] using imageCodes_definable hG

/-- Lemma 5.6 gives a locally constant density on the stabilization locus. -/
theorem Dist.Stab.toLocInt (K : D.Stab) :
    ∃ f : LocIntFn S K.V, f.LocallyConstant ∧ f.Represents D := by
  have hDensity (T : Setting M) (hST : Base S ⊆ Base T) (U : Set (Pt n))
      (hU : DefOver T U) (hUcl : IsClopen U) (hUb : BoundedVF U) (hUV : U ⊆ K.V) :=
    exists_densityParameters K hST hU hUcl hUb hUV
  choose q hq using hDensity
  let f : LocIntFn S K.V :=
    { V_def := K.V_def
      V_open := K.V_open
      on := fun T hST U hU hUcl hUb hUV =>
        mulIFn T n (clopenIndicator T U hU hUcl hUb) ((q T hST U hU hUcl hUb hUV).density hST)
      vanish := by
        intro T hST U hU hUcl hUb hUV x hx
        rw [valueKCC_mulIFn, indicator_vanish hU hUcl hUb x hx, zero_mul]
      agree := by
        intro T T' hST hTT' U W hU hW hUcl hWcl hUb hWb hUV hWV x hxU hxW
        rw [valueKCC_eq_valAt, valueKCC_eq_valAt, ifnBc_ifnBc, ifnBc_mulIFn, ifnBc_mulIFn,
          valAt_mulIFn, valAt_mulIFn, indicator_valAt_bc _ hU hUcl hUb x _ hxU,
          indicator_valAt_bc _ hW hWcl hWb x _ hxW, one_mul, one_mul]
        exact (q T hST U hU hUcl hUb hUV).value_eq (q T' (hST.trans hTT') W hW hWcl hWb hWV)
          hST (hST.trans hTT') (hTT'.trans (base_subset_ext0 T' x)) (base_subset_ext0 T' x)
          x (coord_mem_ext0 (S := T') x) hxU hxW (hUV hxU) }
  refine ⟨f, ?_, ?_⟩
  · intro T hST a ha haV
    obtain ⟨r, hr, hrT, _, hpr⟩ := T.exists_point_above (K.p a) (stab_radius_named K hST a ha haV)
    have hsub : ballV a r ⊆ vfBall a (K.p a) := fun b hb i =>
      hpr.le.trans_lt ((vlt_iff r (b i - a i)).mpr (hb i))
    have hBV : ballV a r ⊆ K.V := hsub.trans (K.ball_sub a haV)
    have hB : DefOver T (ballV a r) := by
      unfold DefOver
      rw [ballV_eq a hr]
      exact vfBall_definable a ha (T.finiteValue_named_of_mem r hr hrT)
    have hBcl : IsClopen (ballV a r) :=
      ⟨isClosed_ballV a r hr, by rw [ballV_eq a hr]; exact vfBall_isOpen modelValued_compatible a _⟩
    obtain ⟨e, he, _, hae, hre⟩ := exists_box_pt T a ha r hr hrT
    have hBb : BoundedVF (ballV a r) := by
      refine ⟨finiteValue e he, fun b hb i => ?_⟩
      rw [finiteValue_val, vle_iff]
      exact inBox_of_ballV hae hre hb i
    have haB : a ∈ ballV a r := by
      rw [ballV_eq a hr]
      exact mem_vfBall_self a _
    refine ⟨r, hr, hrT, hB, hBcl, hBb, hBV, ?_⟩
    intro T' hTT' b hb hbB
    let d := q T hST (ballV a r) hB hBcl hBb hBV
    change valAt (ifnBc hTT' (mulIFn T n (clopenIndicator T _ hB hBcl hBb) (d.density hST))) b hb =
      valAt (ifnBc hTT' (mulIFn T n (clopenIndicator T _ hB hBcl hBb) (d.density hST))) a
        (fun i => hTT' (ha i))
    rw [ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn,
      indicator_valAt_bc _ hB hBcl hBb b hb hbB, indicator_valAt_bc _ hB hBcl hBb a _ haB,
      one_mul, one_mul, d.valAt_bc, d.valAt_bc,
      K.val_const T' (hST.trans hTT') a b (fun i => hTT' (ha i)) hb haV (hsub hbB)
        d.c d.hc (hTT' d.hcT) d.e d.he (hTT' d.heT) (d.inBox a haB) (d.inBox b hbB) d.hce]
  · intro T hST U hU hUcl hUb hUV
    exact hq T hST U hU hUcl hUb hUV _ (fun x hx => by
      by_contra h
      exact hx (indicator_vanish hU hUcl hUb x h))

end Stabilization

/-- A distribution agrees with `|G|` on every bounded clopen definable set on which
the zero-extended absolute polynomial is represented by an integrable function. -/
def Dist.AgreesWithAbsPoly (D : Dist S n) (G : Poly n) (hG : OverBase S G) : Prop :=
  ∀ (T : Setting M) (hST : Base S ⊆ Base T) (U : Set (Pt n))
    (hU : DefOver T U) (hUcl : IsClopen U) (hUb : BoundedVF U) (f : IFn T n),
      (∀ x, valueKCC f x = absPolyValue T G (fun d => hST (hG d)) U x) →
        D.funct T hST (clopenIndicator T U hU hUcl hUb) = integralIFn T n f

/-- Question C, unconditional. In one variable the Fourier density is locally
constant away from zero. -/
theorem questionC_oneVar_main (G : Poly 1) (hG : OverBase S G) (hG0 : G ≠ 0) :
    ∃ D : Dist S 1, D.AgreesWithAbsPoly G hG ∧
      ∃ f : LocIntFn S {x : Pt 1 | x 0 ≠ 0}, f.LocallyConstant ∧ f.Represents (fourierDist D) := by
  obtain ⟨D, hD, K, hK⟩ := questionC_oneVar G hG hG0
  refine ⟨D, hD, ?_⟩
  rw [← hK]
  exact K.toLocInt

/-- The coordinate product `∏ i, X i`. -/
def coordinateProduct (n : ℕ) : Poly n := ∏ i, MvPolynomial.X i

private theorem eval_coordinateProduct (x : Pt n) :
    MvPolynomial.eval x (coordinateProduct n) = ∏ i, x i := by
  simp only [coordinateProduct, MvPolynomial.eval_prod, MvPolynomial.eval_X]

/-- Question C, unconditional. For separated polynomials the exceptional
set is the proper Zariski closed set cut out by the coordinate product. -/
theorem questionC_separated_main (c : VF M) (hc : c ≠ 0) (hcS : c.val ∈ Base S)
    (G : Fin n → Poly 1) (hG : ∀ i, OverBase S (G i)) (hG0 : ∀ i, G i ≠ 0) :
    let Z : Set (Pt n) := {x | MvPolynomial.eval x (coordinateProduct n) = 0}
    Z = {x | ∃ i, x i = 0} ∧ Z ≠ Set.univ ∧
      ∃ D : Dist S n,
        D.AgreesWithAbsPoly (separatedPoly c G) (separatedPoly_coeff_mem c hcS G hG) ∧
          ∃ f : LocIntFn S Zᶜ, f.LocallyConstant ∧ f.Represents (fourierDist D) := by
  dsimp only
  have hZ : {x : Pt n | MvPolynomial.eval x (coordinateProduct n) = 0} = {x | ∃ i, x i = 0} := by
    ext x
    change MvPolynomial.eval x (coordinateProduct n) = 0 ↔ ∃ i, x i = 0
    rw [eval_coordinateProduct]
    have h := Set.ext_iff.mp (separated_locus_eq_prod_ne_zero (M := M) (n := n)) x
    change (∀ i, x i ≠ 0) ↔ (∏ i, x i) ≠ 0 at h
    exact not_iff_not.mp (h.symm.trans not_exists.symm)
  refine ⟨hZ, ?_, ?_⟩
  · intro h
    have hmem : (fun _ : Fin n => (1 : VF M)) ∈ {x : Pt n | ∃ i, x i = 0} := by
      rw [← hZ, h]
      exact Set.mem_univ _
    obtain ⟨_, hi⟩ := hmem
    have hv := congrArg (fun a : VF M => Valued.v a) hi
    rw [map_one, map_zero] at hv
    exact one_ne_zero hv
  · obtain ⟨D, hD, K, hK⟩ := questionC_separated c hc hcS G hG hG0
    refine ⟨D, hD, ?_⟩
    have heq : {x : Pt n | ∀ i, x i ≠ 0} = {x : Pt n | ∃ i, x i = 0}ᶜ :=
      Set.ext fun _ => not_exists.symm
    rw [hZ, ← heq, ← hK]
    exact K.toLocInt

/-- Given the nonzero polynomial and the Fourier stabilization locus supplied by
`theoremU_fourier`, the Fourier distribution has a locally constant density off a
proper Zariski closed set. -/
theorem questionC_of_fourier_stab (D : Dist S n)
    (h : ∃ P : Poly n, P ≠ 0 ∧ OverBase S P ∧
      ∃ K : (fourierDist D).Stab, K.V = {x | MvPolynomial.eval x P ≠ 0}) :
    ∃ (P : Poly n) (Z : Set (Pt n)), P ≠ 0 ∧ OverBase S P ∧
      Z = {x | MvPolynomial.eval x P = 0} ∧ Z ≠ Set.univ ∧
      ∃ f : LocIntFn S Zᶜ, f.LocallyConstant ∧ f.Represents (fourierDist D) := by
  obtain ⟨P, hP, hPS, K, hK⟩ := h
  refine ⟨P, {x | MvPolynomial.eval x P = 0}, hP, hPS, rfl, ?_, ?_⟩
  · obtain ⟨x, _, hx⟩ := poly_exists_nonroot_in_ball P hP 0 1
    intro hZ
    exact hx (show x ∈ {x | MvPolynomial.eval x P = 0} from hZ ▸ Set.mem_univ x)
  · change ∃ f : LocIntFn S {x | MvPolynomial.eval x P ≠ 0},
      f.LocallyConstant ∧ f.Represents (fourierDist D)
    rw [← hK]
    exact K.toLocInt

set_option pp.fullNames true

#print axioms Dist.Stab.toLocInt
#print axioms questionC_oneVar_main
#print axioms questionC_separated_main
#print axioms questionC_of_fourier_stab

end FourierSection5.Bdd
