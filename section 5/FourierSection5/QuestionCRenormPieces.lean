import FourierSection5.QuestionCOneVar
import FourierSection5.QuestionCUniform

/-!
# Renormalization of |G| along Z(G)

A tube retraction gives signed polynomial integrals on the two differences between
a test set and its inverse image. Integrating the moving differences produces
the densities used by `Pieces`.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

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

private def namedPolyWeight (T : Setting M) (a : VF M) (ha : a.val ∈ (T.C.base : Set M)) :
    KCC T :=
  if h : a ≠ 0 then toKCC T (T.jac a h ha) else 0

private theorem namedPolyWeight_congr {T : Setting M} {a b : VF M}
    (ha : a.val ∈ (T.C.base : Set M)) (hb : b.val ∈ (T.C.base : Set M)) (h : a = b) :
    namedPolyWeight T a ha = namedPolyWeight T b hb := by
  subst b
  rfl

private theorem namedPolyWeight_bc {T U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (a : VF M) (ha : a.val ∈ (T.C.base : Set M)) :
    kccBc hTU (namedPolyWeight T a ha) = namedPolyWeight U a (hTU ha) := by
  by_cases h : a ≠ 0
  · rw [namedPolyWeight, namedPolyWeight, dite_eq_left h, dite_eq_left h, kccBc_toKCC, jac_bc]
  · rw [namedPolyWeight, namedPolyWeight, dite_eq_right h, dite_eq_right h, map_zero]

private theorem bc_absPolyValue {n : ℕ} {T U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (G : MvPolynomial (Fin n) (VF M)) (hG : OverBase T G) (V : Set (Fin n → VF M))
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    kccBc (reduce_extendVF_le T U x hTU hx) (absPolyValue T G (fun d => hG d) V x) =
      if x ∈ V then namedPolyWeight U (MvPolynomial.eval x G)
        (polyEval_mem_base U G (fun d => hTU (hG d)) x hx) else 0 := by
  by_cases hV : x ∈ V
  · by_cases h : MvPolynomial.eval x G ≠ 0
    · rw [absPolyValue, ite_eq_left hV, ite_eq_left hV, namedPolyWeight, dite_eq_left h,
        dite_eq_left h, kccBc_toKCC, jac_bc]
    · rw [absPolyValue, ite_eq_left hV, ite_eq_left hV, namedPolyWeight, dite_eq_right h,
        dite_eq_right h, map_zero]
  · rw [absPolyValue, ite_eq_right hV, ite_eq_right hV, map_zero]

private theorem valAt_absPolyIFn_bc {n : ℕ} {S T U : Setting M}
    (hST : (S.C.base : Set M) ⊆ T.C.base) (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (G : MvPolynomial (Fin n) (VF M)) (hG : OverBase S G) (V : Set (Fin n → VF M))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hc : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (hz : ∀ x ∈ V, MvPolynomial.eval x G ≠ 0)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hTU (absPolyIFn S T hST G (fun d => hG d) V hd hc hb hz)) x hx =
      if x ∈ V then namedPolyWeight U (MvPolynomial.eval x G)
        (polyEval_mem_base U G (fun d => hTU (hST (hG d))) x hx) else 0 := by
  rw [valAt, valueKCC_ifnBc, kccBc_comp, valueKCC_absPolyIFn]
  exact bc_absPolyValue hTU G (fun d => hST (hG d)) V x hx

private theorem ifnBc_inner_renorm {n m : ℕ} {T U : Setting M}
    (hTU : (T.C.base : Set M) ⊆ U.C.base) (H : IFn T (n + m)) :
    ifnBc hTU (innerIFn T n m H) = innerIFn U n m (ifnBc hTU H) := by
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ H
  obtain ⟨F', hF'⟩ := Submodule.Quotient.mk_surjective _
    (ifnBc hTU (Submodule.Quotient.mk F : IFn T (n + m)))
  refine ifn_ext_valAt fun x => ?_
  let V := ext0 U x
  have hUV := base_subset_ext0 U x
  have hx := coord_mem_ext0 (S := U) x
  rw [ifnBc_ifnBc, valAt_innerIFn (hTU.trans hUV) F x hx, ← hF', valAt_innerIFn hUV F' x hx]
  apply congrArg (integralIFn V m)
  refine ifn_ext_valAt fun y => ?_
  have hy := coord_mem_ext0 (S := V) y
  rw [ifnBc_ifnBc, ifnBc_ifnBc, valAt_fibreIFn F x _ y hy, valAt_fibreIFn F' x _ y hy,
    hF', ifnBc_ifnBc]

private theorem valAt_renorm_indicator {n : ℕ} {T U : Setting M}
    (hTU : (T.C.base : Set M) ⊆ U.C.base) {V : Set (Fin n → VF M)}
    {f : IFn T n} (hf : ∀ x, valueKCC f x = if x ∈ V then 1 else 0)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hTU f) x hx = if x ∈ V then 1 else 0 := by
  rw [valAt, valueKCC_ifnBc, hf]
  split_ifs <;> simp only [map_zero, map_one]

private theorem valueKCC_ball_indicator {n : ℕ} {T : Setting M} (a : Fin n → VF M)
    (d : VF M) (hd : d ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hdT : d.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) :
    valueKCC (indBall T a d hd ha hdT) x = if x ∈ ballV a d then 1 else 0 := by
  by_cases hx : x ∈ ballV a d
  · rw [ite_eq_left hx, valueKCC_indBall_mem _ _ _ _ _ _ hx]
  · rw [ite_eq_right hx, valueKCC_indBall_not_mem _ _ _ _ _ _ hx]

private theorem mem_of_indicator_const {n : ℕ} {T : Setting M} {V : Set (Fin n → VF M)}
    {f : IFn T n} (hf : ∀ x, valueKCC f x = if x ∈ V then 1 else 0)
    {c : VF M} (hc : ConstAt c f) {x y : Fin n → VF M}
    (hx : x ∈ V) (hxy : y ∈ ballV x c) : y ∈ V := by
  by_contra hy
  let U := ext0 T (Fin.append x y)
  have hTU := base_subset_ext0 T (Fin.append x y)
  have hxU : ∀ i, (x i).val ∈ (U.C.base : Set M) := append_mem_left (coord_mem_ext0 (S := T) (Fin.append x y))
  have hyU : ∀ i, (y i).val ∈ (U.C.base : Set M) := append_mem_right (coord_mem_ext0 (S := T) (Fin.append x y))
  have heq := hc U hTU y x hyU hxU hxy
  rw [valAt_renorm_indicator hTU hf, valAt_renorm_indicator hTU hf, ite_eq_left hx,
    ite_eq_right hy] at heq
  let := kcc_nontrivial U
  exact zero_ne_one heq

private theorem valAt_renorm_sub {n : ℕ} {T : Setting M} (f g : IFn T n)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    valAt (f - g) x hx = valAt f x hx - valAt g x hx := by
  dsimp only [valAt]
  rw [valueKCC_sub']
  exact (kccBc (ext0_le_self x hx)).map_sub (valueKCC f x) (valueKCC g x)

section FibrePairing

variable {n : ℕ} {T : Setting M}

private def conditionalBall (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (P : Prop) (ha : P → ∀ i, (a i).val ∈ (T.C.base : Set M)) : IFn T n :=
  if h : P then indBall T a c hc (ha h) hcT else 0

private theorem valAt_conditionalBall {U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (P : Prop) (ha : P → ∀ i, (a i).val ∈ (T.C.base : Set M))
    (z : Fin n → VF M) (hz : ∀ i, (z i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hTU (conditionalBall c hc hcT a P ha)) z hz =
      if P ∧ z ∈ ballV a c then 1 else 0 := by
  unfold conditionalBall
  split_ifs with hP hzB
  · exact valAt_renorm_indicator hTU (valueKCC_ball_indicator a c hc (ha hP) hcT) z hz |>.trans
      (ite_eq_left hzB.2)
  · exact valAt_renorm_indicator hTU (valueKCC_ball_indicator a c hc (ha hP) hcT) z hz |>.trans
      (ite_eq_right (fun hz => hzB ⟨hP, hz⟩))
  · exact False.elim (hP (by assumption : P ∧ z ∈ ballV a c).1)
  · exact valAt_zero_bc _ _ _

private theorem integral_conditionalBall (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (a : Fin n → VF M) (P : Prop) (ha : P → ∀ i, (a i).val ∈ (T.C.base : Set M)) :
    integralIFn T n (conditionalBall c hc hcT a P ha) =
      toKCC T (oPow' T n c hc hcT) * (if P then 1 else 0) := by
  unfold conditionalBall
  split_ifs with hP
  · rw [integral_indBall', mul_one]
  · rw [map_zero, mul_zero]

/-- Integrate a signed incidence in the centre variable after exchanging the two blocks.
At a fixed point of the second block, each ball indicator has a scalar coefficient. -/
private theorem integral_signed_incidence (F : IFn T (n + n)) (f : IFn T n)
    (G : MvPolynomial (Fin n) (VF M)) (hG : OverBase T G)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (V H : Set (Fin n → VF M)) (r : (Fin n → VF M) → (Fin n → VF M))
    (hr : ∀ (U : Setting M), (T.C.base : Set M) ⊆ U.C.base →
      ∀ x ∈ H, (∀ i, (x i).val ∈ (U.C.base : Set M)) →
        ∀ i, (r x i).val ∈ (U.C.base : Set M))
    (hF : ∀ (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
      (z x : Fin n → VF M) (hz : ∀ i, (z i).val ∈ (U.C.base : Set M))
      (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
      valAt (ifnBc hTU F) (Fin.append z x) (append_mem_base hz hx) =
        namedPolyWeight U (MvPolynomial.eval x G)
          (polyEval_mem_base U G (fun d => hTU (hG d)) x hx) *
        ((if x ∈ V ∧ z ∈ ballV x c then 1 else 0) -
          (if x ∈ H ∧ z ∈ ballV (r x) c then 1 else 0)))
    (hf : ∀ (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
      valAt (ifnBc hTU f) x hx =
        namedPolyWeight U (MvPolynomial.eval x G)
          (polyEval_mem_base U G (fun d => hTU (hG d)) x hx) *
        ((if x ∈ V then 1 else 0) - (if x ∈ H then 1 else 0))) :
    toKCC T (cPow T n c hc hcT) * integralIFn T (n + n) F = integralIFn T n f := by
  have heq : innerIFn T n n (permIFn T (n + n) (swapPerm n) F) =
      toKCC T (oPow' T n c hc hcT) • f := by
    obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (permIFn T (n + n) (swapPerm n) F)
    refine ifn_ext_valAt fun x => ?_
    let U := ext0 T x
    have hTU := base_subset_ext0 T x
    have hx := coord_mem_ext0 (S := T) x
    let w := namedPolyWeight U (MvPolynomial.eval x G)
      (polyEval_mem_base U G (fun d => hTU (hG d)) x hx)
    let p := conditionalBall c hc (hTU hcT) x (x ∈ V) (fun _ => hx)
    let q := conditionalBall c hc (hTU hcT) (r x) (x ∈ H) (fun h => hr U hTU x h hx)
    have hfibre : ifnBc (reduce_extendVF_le T U x hTU hx) (fibreIFn P x) = w • (p - q) := by
      refine ifn_ext_valAt fun z => ?_
      have hUZ := base_subset_ext0 U z
      have hz := coord_mem_ext0 (S := U) z
      have hxZ := fun i => hUZ (hx i)
      rw [ifnBc_ifnBc, valAt_fibreIFn P x _ z hz, hP, valAt_permIFn]
      rw [valAt_congr_pt _ (append_comp_swap x z) _ (append_mem_base hz hxZ),
        hF (ext0 U z) (hTU.trans hUZ) z x hz hxZ]
      rw [ifnBc_kccSmul, valAt_kccSmul, ifnBc_sub', valAt_renorm_sub]
      dsimp only [w, p, q]
      rw [namedPolyWeight_bc, valAt_conditionalBall, valAt_conditionalBall]
    rw [← hP, valAt_innerIFn hTU P x hx, hfibre, integralIFn_smul, map_sub]
    rw [ifnBc_kccSmul, valAt_kccSmul, kccBc_oPow', hf]
    dsimp only [p, q, w]
    rw [integral_conditionalBall, integral_conditionalBall]
    ring
  rw [← integralIFn_perm (swapPerm n) F, ← integralIFn_inner, heq, integralIFn_smul,
    ← mul_assoc, ← map_mul, mul_comm (cPow T n c hc hcT), oPow'_mul_cPow, map_one, one_mul]

end FibrePairing

private theorem ballV_symm_renorm {n : ℕ} {z x : Fin n → VF M} {c : VF M} :
    x ∈ ballV z c ↔ z ∈ ballV x c := by
  constructor <;> intro h i <;> rw [Valuation.map_sub_swap] <;> exact h i

private theorem ballV_saturated_renorm {n : ℕ} {c d : VF M} (a : Fin n → VF M)
    (hcd : Valued.v c ≤ Valued.v d) :
    ∀ {x y}, x ∈ ballV a d → y ∈ ballV x c → y ∈ ballV a d :=
  fun hx hy i => v_sub_lt_trans ((hy i).trans_le hcd) (hx i)

private theorem ballV_clopen_renorm {n : ℕ} (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0) :
    IsClopen (ballV a c) := by
  refine ⟨isClosed_ballV a c hc, ?_⟩
  rw [ballV_eq a hc]
  exact vfBall_isOpen modelValued_compatible a _

private theorem ballV_bounded_renorm {n : ℕ} (a : Fin n → VF M) (c E : VF M) (hE : E ≠ 0)
    (ha : InBox E a) (hcE : Valued.v c ≤ Valued.v E) :
    ∃ γ : Gamma M, ∀ x ∈ ballV a c, ∀ i, γ.val ≤ vfValue (x i) :=
  ⟨finiteValue E hE, fun _ hx i => gamma_le_vfValue_of_v_le hE (inBox_of_ballV ha hcE hx i)⟩

private theorem box_bounded_renorm {n : ℕ} (E : VF M) (hE : E ≠ 0) :
    ∃ γ : Gamma M, ∀ x ∈ {x : Fin n → VF M | InBox E x}, ∀ i, γ.val ≤ vfValue (x i) :=
  ⟨finiteValue E hE, fun _ hx i => gamma_le_vfValue_of_v_le hE (hx i)⟩

private theorem saturated_incidence {n : ℕ} {U : Set (Fin n → VF M)} {c E : VF M}
    (hbox : ∀ z ∈ U, InBox E z)
    (hsat : ∀ {x y}, x ∈ U → y ∈ ballV x c → y ∈ U)
    {x z : Fin n → VF M} :
    (z ∈ U ∧ InBox E z ∧ x ∈ ballV z c) ↔ (x ∈ U ∧ z ∈ ballV x c) := by
  constructor
  · rintro ⟨hz, -, hzx⟩
    exact ⟨hsat hz hzx, ballV_symm_renorm.mp hzx⟩
  · rintro ⟨hx, hxz⟩
    have hz := hsat hx hxz
    exact ⟨hz, hbox z hz, ballV_symm_renorm.mpr hxz⟩


section Tube

variable {n : ℕ}

/-- A definable clopen tube for renormalization of |G| along Z(G). -/
structure PolyTube (S : Setting M) (G : MvPolynomial (Fin n) (VF M)) where
  W : Set (Fin n → VF M)
  r : (Fin n → VF M) → Fin n → VF M
  W_def : (S.C.base : Set M).Definable LRV (vfValues '' W)
  graph_def : (S.C.base : Set M).Definable LRV
    (vfCorrespondenceGraph W (fun x => {r x}))
  clopen : IsClopen W
  cont : ContinuousOn r W
  fixes : ∀ x, MvPolynomial.eval x G = 0 → x ∈ W ∧ r x = x
  lands : ∀ x ∈ W, MvPolynomial.eval (r x) G = 0
  small : ∀ x ∈ W, ∀ i, Valued.v (x i - r x i) < 1

namespace PolyTube

variable {S T : Setting M} {G : MvPolynomial (Fin n) (VF M)}

private theorem tubeBox_clopen (e : VF M) (he : e ≠ 0) :
    IsClopen {x : Fin n → VF M | InBox e x} := by
  have h (i : Fin n) : IsClopen {x : Fin n → VF M | Valued.v (x i) ≤ Valued.v e} := by
    have he' : Valued.v.restrict e ≠ 0 := Valued.v.restrict.ne_zero_iff.mpr he
    convert (Valued.isClopen_closedBall (VF M) he').preimage (continuous_apply i : Continuous (fun x : Fin n → VF M => x i)) using 1
    ext x
    exact (Valuation.restrict_le_iff Valued.v).symm
  convert isClopen_iInter_of_finite h using 1
  ext x
  exact (Set.mem_iInter (s := fun i : Fin n => {x : Fin n → VF M | Valued.v (x i) ≤ Valued.v e})).symm

private theorem tubeBox_definable (T : Setting M) (e : VF M)
    (he : e.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' {x : Fin n → VF M | InBox e x}) := by
  let A : Set M := T.C.base
  have hi (i : Fin n) : A.Definable LRV {z : Fin n → M | iLe (iRv e.val) (iRv (z i))} :=
    rvCode_compare_definable
      (rv_scalarCode_definable (LRV.definableFun_const (Fin n) he))
      (rv_scalarCode_definable (Set.DefinableFun.proj LRV (i := i)))
  convert (SpecialTransformations.Section8.vfRawUniverse_definable A n).inter
    (Set.definable_iInter_of_finite hi) using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => (x i).property, Set.mem_iInter.mpr fun i =>
      (FourierSection4.Bdd.v_le_iff_iLe e (x i)).mp (hx i)⟩
  · rintro ⟨hv, hz⟩
    let x : Fin n → VF M := fun i => ⟨z i, hv i⟩
    exact ⟨x, fun i => (FourierSection4.Bdd.v_le_iff_iLe e (x i)).mpr (Set.mem_iInter.mp hz i), rfl⟩

private theorem near_clopen (R : PolyTube S G) (γ : Gamma M) :
    IsClopen {x ∈ R.W | R.r x ∈ vfBall x γ} := by
  have h := (R.cont.sub continuous_id.continuousOn).preimage_isClopen_of_isClopen R.clopen
    ⟨vfBall_isClosed (0 : Fin n → VF M) γ, vfBall_isOpen modelValued_compatible _ _⟩
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  apply and_congr_right
  intro _
  change (∀ i, γ.val < vfValue (R.r x i - x i)) ↔
    ∀ i, γ.val < vfValue ((R.r x - x) i - (0 : Fin n → VF M) i)
  have hi (i : Fin n) : R.r x i - x i - (0 : VF M) = R.r x i - x i := sub_zero _
  simp only [Pi.sub_apply, Pi.zero_apply, hi]

private theorem near_definable (R : PolyTube S G) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (γ : Gamma M) (hγ : (gPt γ).val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' {x ∈ R.W | R.r x ∈ vfBall x γ}) := by
  let A : Set M := T.C.base
  let J := Fin n ⊕ Fin n
  have hcmp (i : Fin n) : A.Definable LRV {z : J → M |
      ¬ iLe (iRv (iVFAdd (z (.inr i)) (iVFNeg (z (.inl i))))) (iRv (gPt γ).val)} :=
    (rvCode_compare_definable
      (rv_scalarCode_definable (scalarSubCode_definable
        (Set.DefinableFun.proj LRV (i := (.inr i : J)))
        (Set.DefinableFun.proj LRV (i := (.inl i : J)))))
      (rv_scalarCode_definable (LRV.definableFun_const J hγ))).compl
  convert ((R.graph_def.mono hST).inter (Set.definable_iInter_of_finite hcmp)).image_comp
    (Sum.inl : Fin n → J) using 1
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨Sum.elim (vfValues x) (vfValues (R.r x)), ⟨⟨x, hx, R.r x, rfl, rfl⟩, ?_⟩, rfl⟩
    exact Set.mem_iInter.mpr fun i =>
      (v_lt_iff_not_iLe _ _).mp ((lt_gPt_iff γ _).mpr (hn i))
  · rintro ⟨a, ⟨⟨x, hx, y, hy, hya⟩, ha⟩, hz⟩
    have hyr : y = R.r x := Set.mem_singleton_iff.mp hy
    subst y
    subst a
    refine ⟨x, ⟨hx, fun i => ?_⟩, hz⟩
    exact (lt_gPt_iff γ _).mp ((v_lt_iff_not_iLe _ _).mpr (Set.mem_iInter.mp ha i))

/-- For renormalization of |G| along Z(G), sufficiently high polynomial
valuation in a bounded box forces the point and its retraction to be close. -/
theorem approach (R : PolyTube S G) (hG : OverBase S G)
    (e : VF M) (he : e ≠ 0) (γ : Gamma M) :
    ∃ β : Gamma M, ∀ x, InBox e x →
      β.val < vfValue (MvPolynomial.eval x G) → x ∈ R.W ∧ R.r x ∈ vfBall x γ := by
  let T := sce S (gPt γ) e
  have hST : (S.C.base : Set M) ⊆ T.C.base := base_subset_ext0 S _
  let N : Set (Fin n → VF M) := {x ∈ R.W | R.r x ∈ vfBall x γ}
  let U : Set (Fin n → VF M) := {x | InBox e x} \ N
  have hd : (T.C.base : Set M).Definable LRV (vfValues '' U) := by
    rw [show U = {x | InBox e x} \ N from rfl, Set.image_sdiff vfValues_injective]
    exact (tubeBox_definable T e (e_mem_sce S (gPt γ) e)).inter
      (near_definable R hST γ (c_mem_sce S (gPt γ) e)).compl
  have hc : IsClopen U := (tubeBox_clopen e he).diff (near_clopen R γ)
  have hb : ∃ b : Gamma M, ∀ x ∈ U, ∀ i, b.val ≤ vfValue (x i) :=
    ⟨finiteValue e he, fun _ hx i => gamma_le_vfValue_of_v_le he (hx.1 i)⟩
  have hz : ∀ x ∈ U, MvPolynomial.eval x G ≠ 0 := by
    intro x hx hzero
    obtain ⟨hxW, hr⟩ := R.fixes x hzero
    exact hx.2 ⟨hxW, by rw [hr]; exact mem_vfBall_self x γ⟩
  obtain ⟨⟨β, hβ⟩, -⟩ := poly_exists_uniform_radius S T hST G hG U hd hc hb hz
  refine ⟨β, fun x hx hval => ?_⟩
  by_contra hn
  exact (not_lt_of_ge (hβ x ⟨hx, hn⟩)) hval

/-- The retracted point is named over every setting that names the point of the tube. -/
theorem r_mem_base (R : PolyTube S G) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hxW : x ∈ R.W) :
    ∀ i, (R.r x i).val ∈ (T.C.base : Set M) := by
  let A : Set M := T.C.base
  let fill (z : Fin n → M) := Sum.elim (vfValues x) z
  have hfill : A.DefinableMap LRV fill := by
    rintro (i | i)
    · exact LRV.definableFun_const _ (hx i)
    · exact Set.DefinableFun.proj LRV
  let Y := fill ⁻¹' vfCorrespondenceGraph R.W (fun a => {R.r a})
  have hY : A.Definable LRV Y := (R.graph_def.mono hST).preimage_map hfill
  have hmem (z : Fin n → M) : z ∈ Y ↔ z = vfValues (R.r x) := by
    constructor
    · rintro ⟨a, ha, y, hy, he⟩
      have hax : a = x := vfValues_injective (funext fun i => congrFun he (.inl i))
      subst a
      have hyr : y = R.r x := Set.mem_singleton_iff.mp hy
      subst y
      exact funext fun i => (congrFun he (.inr i)).symm
    · rintro rfl
      exact ⟨x, hxW, R.r x, rfl, rfl⟩
  intro i
  apply T.hdcl
  refine (definableClosureAt_iff_raw T.hc _ .vf _).mpr ⟨?_, (R.r x i).property⟩
  change A.Definable LRV {z : Fin 1 → M | z 0 = (R.r x i).val}
  convert hY.image_comp (fun _ : Fin 1 => i) using 1
  ext z
  constructor
  · intro hz
    exact ⟨vfValues (R.r x), (hmem _).mpr rfl, funext fun j => by fin_cases j; exact hz.symm⟩
  · rintro ⟨y, hy, rfl⟩
    rw [(hmem _).mp hy]
    rfl

/-- The part of the tube retracted into a test set. -/
def hit (R : PolyTube S G) (V : Set (Fin n → VF M)) : Set (Fin n → VF M) :=
  {x ∈ R.W | R.r x ∈ V}

theorem hit_definable (R : PolyTube S G) (hST : (S.C.base : Set M) ⊆ T.C.base)
    {V : Set (Fin n → VF M)} (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) :
    (T.C.base : Set M).Definable LRV (vfValues '' R.hit V) := by
  have h := ((R.graph_def.mono hST).inter (hd.preimage_comp (Sum.inr : Fin n → Fin n ⊕ Fin n))).image_comp
    (Sum.inl : Fin n → Fin n ⊕ Fin n)
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hV⟩, rfl⟩
    exact ⟨Sum.elim (vfValues x) (vfValues (R.r x)), ⟨⟨x, hx, R.r x, rfl, rfl⟩, ⟨R.r x, hV, rfl⟩⟩, rfl⟩
  · rintro ⟨w, ⟨⟨x, hx, y, hy, hw⟩, ⟨a, ha, hae⟩⟩, hz⟩
    have hy' : y = R.r x := Set.mem_singleton_iff.mp hy
    subst y
    subst w
    have ha' : a = R.r x := vfValues_injective hae
    exact ⟨x, ⟨hx, ha' ▸ ha⟩, hz⟩

theorem hit_clopen (R : PolyTube S G) {V : Set (Fin n → VF M)} (hc : IsClopen V) :
    IsClopen (R.hit V) :=
  R.cont.preimage_isClopen_of_isClopen R.clopen hc

theorem hit_inBox (R : PolyTube S G) {V : Set (Fin n → VF M)} {x : Fin n → VF M}
    {e : VF M} (hx : x ∈ R.hit V) (hbox : ∀ y ∈ V, InBox e y) : InBox (maxPt e 1) x := by
  intro i
  have hsmall : Valued.v (x i - R.r x i) ≤ Valued.v (maxPt e 1) :=
    (R.small x hx.1 i).le.trans ((map_one (Valued.v : Valuation (VF M) (ModelValueGroup M))).symm.le.trans (le_maxPt_right e 1))
  calc
    Valued.v (x i) = Valued.v (x i - R.r x i + R.r x i) := congrArg (fun a : VF M => Valued.v a) (sub_add_cancel (x i) (R.r x i)).symm
    _ ≤ Valued.v (maxPt e 1) := Valuation.map_add_le _ hsmall ((hbox (R.r x) hx.2 i).trans (le_maxPt_left _ _))

private theorem hit_bounded (R : PolyTube S G) {V : Set (Fin n → VF M)}
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i)) :
    ∃ γ : Gamma M, ∀ x ∈ R.hit V, ∀ i, γ.val ≤ vfValue (x i) := by
  obtain ⟨γ, hγ⟩ := hb
  have hg : gPt γ ≠ 0 := gPt_ne γ
  have he : maxPt (gPt γ) 1 ≠ 0 :=
    (Valuation.pos_iff _).mp ((v_pos hg).trans_le (le_maxPt_left _ _))
  refine ⟨finiteValue _ he, fun x hx i => gamma_le_vfValue_of_v_le he (R.hit_inBox hx ?_ i)⟩
  exact fun y hy j => (vle_iff _ _).mp (by rw [← finiteValue_val (gPt γ) hg, finiteValue_gPt]; exact hγ y hy j)

private theorem mem_hit_at_root (R : PolyTube S G) (V : Set (Fin n → VF M))
    {x : Fin n → VF M} (hx : MvPolynomial.eval x G = 0) : x ∈ R.hit V ↔ x ∈ V :=
  ⟨fun h => (R.fixes x hx).2 ▸ h.2, fun h => ⟨(R.fixes x hx).1, (R.fixes x hx).2.symm ▸ h⟩⟩

private theorem absPolyValue_eq_weight_mul_indicator (T : Setting M)
    (hG : OverBase T G) (U : Set (Fin n → VF M)) (x : Fin n → VF M) :
    absPolyValue T G hG U x =
      absPolyValue T G hG Set.univ x * (if x ∈ U then 1 else 0) := by
  by_cases hx : x ∈ U <;> simp [absPolyValue, hx]

/-- The signed polynomial weight on the differences between a test set and its
retraction preimage, for renormalization of |G| along Z(G). -/
noncomputable def testIFn (R : PolyTube S G) (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (V : Set (Fin n → VF M))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hc : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i)) : IFn T n :=
  absPolyIFn S T hST G hG (V \ R.hit V)
      (by rw [Set.image_sdiff vfValues_injective]; exact hd.inter (R.hit_definable hST hd).compl)
      (hc.diff (R.hit_clopen hc)) (hb.imp fun _ hγ x hx => hγ x hx.1)
      (fun x hx hz => hx.2 ((R.mem_hit_at_root V hz).mpr hx.1)) -
    absPolyIFn S T hST G hG (R.hit V \ V)
      (by rw [Set.image_sdiff vfValues_injective]; exact (R.hit_definable hST hd).inter hd.compl)
      ((R.hit_clopen hc).diff hc) ((R.hit_bounded hb).imp fun _ hγ x hx => hγ x hx.1)
      (fun x hx hz => hx.2 ((R.mem_hit_at_root V hz).mp hx.1))

theorem valueKCC_testIFn (R : PolyTube S G) (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (V : Set (Fin n → VF M))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hc : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i)) (x : Fin n → VF M) :
    valueKCC (R.testIFn hG T hST V hd hc hb) x =
      absPolyValue T G (fun d => hST (hG d)) Set.univ x *
        ((if x ∈ V then 1 else 0) - (if x ∈ R.hit V then 1 else 0)) := by
  unfold testIFn
  rw [valueKCC_sub',
    valueKCC_absPolyIFn S T hST G hG (V \ R.hit V) _ _ _ _ x,
    valueKCC_absPolyIFn S T hST G hG (R.hit V \ V) _ _ _ _ x,
    absPolyValue_eq_weight_mul_indicator T (fun d => hST (hG d)) (V \ R.hit V) x,
    absPolyValue_eq_weight_mul_indicator T (fun d => hST (hG d)) (R.hit V \ V) x, ← mul_sub]
  by_cases hV : x ∈ V <;> by_cases hH : x ∈ R.hit V <;> simp [hV, hH]

private theorem testIFn_of_zero_free (R : PolyTube S G) (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (V : Set (Fin n → VF M))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hc : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (hz : ∀ x ∈ V, MvPolynomial.eval x G ≠ 0) :
    R.testIFn hG T hST V hd hc hb = absPolyIFn S T hST G hG V hd hc hb hz := by
  apply ifn_ext
  intro x
  have hhit : x ∉ R.hit V := fun hx => hz (R.r x) hx.2 (R.lands x hx.1)
  rw [R.valueKCC_testIFn, valueKCC_absPolyIFn S T hST G hG V hd hc hb hz,
    absPolyValue_eq_weight_mul_indicator T (fun d => hST (hG d)) V x, ite_eq_right hhit, sub_zero]

/-- For renormalization of |G| along Z(G), both test differences are unchanged
by any common finite valuation cutoff above a single bound. -/
theorem test_cutoff (R : PolyTube S G) (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (V : Set (Fin n → VF M))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hc : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i)) :
    ∃ β : Gamma M, ∀ μ : Gamma M, β ≤ μ →
      ((V \ R.hit V) ∩ {x | vfValue (MvPolynomial.eval x G) ≤ μ.val} = V \ R.hit V) ∧
      ((R.hit V \ V) ∩ {x | vfValue (MvPolynomial.eval x G) ≤ μ.val} = R.hit V \ V) := by
  let U := (V \ R.hit V) ∪ (R.hit V \ V)
  have hHdef := R.hit_definable hST hd
  have hHcl := R.hit_clopen hc
  have hUdef : (T.C.base : Set M).Definable LRV (vfValues '' U) := by
    change (T.C.base : Set M).Definable LRV (vfValues '' ((V \ R.hit V) ∪ (R.hit V \ V)))
    rw [Set.image_union, Set.image_sdiff vfValues_injective, Set.image_sdiff vfValues_injective]
    exact (hd.inter hHdef.compl).union (hHdef.inter hd.compl)
  have hUcl : IsClopen U := (hc.diff hHcl).union (hHcl.diff hc)
  have hUb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i) := by
    obtain ⟨δ, hδ⟩ := R.hit_bounded hb
    obtain ⟨γ, hγ⟩ := hb
    refine ⟨min γ δ, fun x hx i => ?_⟩
    rcases hx with hx | hx
    · exact (show (min γ δ).val ≤ γ.val from min_le_left _ _).trans (hγ x hx.1 i)
    · exact (show (min γ δ).val ≤ δ.val from min_le_right _ _).trans (hδ x hx.1 i)
  have hUz : ∀ x ∈ U, MvPolynomial.eval x G ≠ 0 := by
    intro x hx hz
    rcases hx with hx | hx
    · exact hx.2 ((R.mem_hit_at_root V hz).mpr hx.1)
    · exact hx.2 ((R.mem_hit_at_root V hz).mp hx.1)
  obtain ⟨⟨β, hβ⟩, -⟩ := poly_exists_uniform_radius S T hST G hG U hUdef hUcl hUb hUz
  refine ⟨β, fun μ hμ => ⟨Set.inter_eq_left.mpr ?_, Set.inter_eq_left.mpr ?_⟩⟩
  · exact fun x hx => (hβ x (Or.inl hx)).trans hμ
  · exact fun x hx => (hβ x (Or.inr hx)).trans hμ

end PolyTube

namespace PolyTube

local notation "X" n => (Fin n → VF M)
local notation "Poly" n => MvPolynomial (Fin n) (VF M)
variable {S : Setting M} {G : MvPolynomial (Fin n) (VF M)} (R : PolyTube S G)

/-- Raw codes for membership in a moving open polydisc. -/
private def tubeRawBall {α : Type} (z x : Fin n → (α → M) → M)
    (c : (α → M) → M) : Set (α → M) :=
  {w | ∀ i, ¬ iLe (iRv (iVFAdd (x i w) (iVFNeg (z i w)))) (iRv (c w))}

private theorem tubeRawBall_def {α : Type} (T : Setting M) (z x : Fin n → (α → M) → M)
    (c : (α → M) → M) (hz : ∀ i, (T.C.base : Set M).DefinableFun LRV (z i))
    (hx : ∀ i, (T.C.base : Set M).DefinableFun LRV (x i))
    (hc : (T.C.base : Set M).DefinableFun LRV c) :
    (T.C.base : Set M).Definable LRV (tubeRawBall z x c) := by
  have hd := Set.definable_iInter_of_finite (L := LRV) (A := (T.C.base : Set M)) (f := fun i : Fin n =>
    {w | iLe (iRv (iVFAdd (x i w) (iVFNeg (z i w)))) (iRv (c w))}ᶜ)
    (fun i => (rvCode_compare_definable
      (rv_scalarCode_definable (scalarSubCode_definable (hx i) (hz i)))
      (rv_scalarCode_definable hc)).compl)
  simpa only [tubeRawBall, Set.iInter_ofPred, Set.compl_ofPred] using hd

private theorem tubeRawBall_iff {α : Type} {z x : Fin n → (α → M) → M}
    {c : (α → M) → M} {w : α → M} {a y : X n} {b : VF M}
    (hz : ∀ i, z i w = (a i).val) (hx : ∀ i, x i w = (y i).val) (hc : c w = b.val) :
    w ∈ tubeRawBall z x c ↔ y ∈ ballV a b := by
  change (∀ i, ¬ iLe (iRv (iVFAdd (x i w) (iVFNeg (z i w)))) (iRv (c w))) ↔ _
  exact forall_congr' fun i => by
    rw [hz, hx, hc]
    exact (v_lt_iff_not_iLe (y i - a i) b).symm

/-- Raw codes for the retraction landing in a moving open polydisc. -/
private def tubeRawHit {α : Type} (z x : Fin n → α) (c : (α → M) → M) :
    Set (α → M) :=
  {w | ∃ y : Fin n → M,
    Sum.elim (w ∘ x) y ∈ vfCorrespondenceGraph R.W (fun p => {R.r p}) ∧
    Sum.elim w y ∈ tubeRawBall (fun i v => v (.inl (z i))) (fun i v => v (.inr i))
      (fun v => c (v ∘ Sum.inl))}

private theorem tubeRawHit_def {α : Type} [Finite α] (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (z x : Fin n → α)
    (c : (α → M) → M) (hc : (T.C.base : Set M).DefinableFun LRV c) :
    (T.C.base : Set M).Definable LRV (R.tubeRawHit z x c) := by
  have hg := (R.graph_def.mono hST).preimage_comp
    (Sum.elim (Sum.inl ∘ x) Sum.inr : Fin n ⊕ Fin n → α ⊕ Fin n)
  have hb := tubeRawBall_def T (fun i v => v (.inl (z i))) (fun i v => v (.inr i))
    (fun v => c (v ∘ Sum.inl)) (fun _ => Set.DefinableFun.proj LRV)
    (fun _ => Set.DefinableFun.proj LRV) (hc.comp (fun _ => Set.DefinableFun.proj LRV))
  have hd := (hg.inter hb).exists_of_finite
  convert hd using 1
  ext w
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  have h : Sum.elim w y ∘ Sum.elim (Sum.inl ∘ x) Sum.inr = Sum.elim (w ∘ x) y := by
    funext i
    cases i <;> rfl
  simp only [Set.mem_preimage, h]

private theorem tubeRawHit_iff {α : Type} {z x : Fin n → α} {c : (α → M) → M}
    {w : α → M} {a p : X n} {b : VF M}
    (hz : ∀ i, w (z i) = (a i).val) (hx : ∀ i, w (x i) = (p i).val) (hc : c w = b.val) :
    w ∈ R.tubeRawHit z x c ↔ p ∈ R.W ∧ R.r p ∈ ballV a b := by
  constructor
  · rintro ⟨y, ⟨q, hq, v, hv, he⟩, hb⟩
    have hqp : q = p := vfValues_injective (funext fun i =>
      (congrFun he (.inl i)).trans (hx i))
    subst q
    have hv' : v = R.r p := hv
    subst v
    have hc' : c (Sum.elim w y ∘ Sum.inl) = b.val := hc
    refine ⟨hq, (tubeRawBall_iff (w := Sum.elim w y) hz (fun i => ?_) hc').mp hb⟩
    exact (congrFun he (.inr i)).symm
  · rintro ⟨hp, hb⟩
    have hc' : c (Sum.elim w (vfValues (R.r p)) ∘ Sum.inl) = b.val := hc
    refine ⟨vfValues (R.r p), ⟨p, hp, R.r p, rfl, ?_⟩,
      (tubeRawBall_iff (w := Sum.elim w (vfValues (R.r p))) hz (fun _ => rfl) hc').mpr hb⟩
    funext i
    cases i with
    | inl i => exact (hx i).symm
    | inr i => rfl

/-- The incidence of a point in the ball about the first block of coordinates. -/
private def tubeJointA (c : VF M) : Set (X (n + n)) :=
  {p | p ∘ Fin.natAdd n ∈ ballV (p ∘ Fin.castAdd n) c}

/-- The incidence of the retraction in the ball about the first block of coordinates. -/
private def tubeJointH (c : VF M) : Set (X (n + n)) :=
  {p | p ∘ Fin.natAdd n ∈ R.W ∧ R.r (p ∘ Fin.natAdd n) ∈ ballV (p ∘ Fin.castAdd n) c}

private theorem tubeJointA_def (T : Setting M) (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' (tubeJointA c : Set (X (n + n)))) := by
  have hd := (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) (n + n)).inter
    (tubeRawBall_def T (fun i w => w (Fin.castAdd n i)) (fun i w => w (Fin.natAdd n i))
      (fun _ => c.val) (fun _ => Set.DefinableFun.proj LRV) (fun _ => Set.DefinableFun.proj LRV)
      (LRV.definableFun_const _ hc))
  convert hd using 1
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun i => (p i).property, (tubeRawBall_iff (fun _ => rfl) (fun _ => rfl) rfl).mpr hp⟩
  · rintro ⟨hw, hball⟩
    exact ⟨fun i => ⟨w i, hw i⟩, (tubeRawBall_iff (fun _ => rfl) (fun _ => rfl) rfl).mp hball, rfl⟩

private theorem tubeJointH_def (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' R.tubeJointH c) := by
  have hd := (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) (n + n)).inter
    (R.tubeRawHit_def T hST (Fin.castAdd n) (Fin.natAdd n) (fun _ => c.val) (LRV.definableFun_const _ hc))
  convert hd using 1
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun i => (p i).property,
      (R.tubeRawHit_iff (z := Fin.castAdd n) (x := Fin.natAdd n) (w := vfValues p)
        (c := fun _ => c.val) (fun _ => rfl) (fun _ => rfl) rfl).mpr hp⟩
  · rintro ⟨hw, hball⟩
    refine ⟨fun i => ⟨w i, hw i⟩, ?_, rfl⟩
    exact (R.tubeRawHit_iff (z := Fin.castAdd n) (x := Fin.natAdd n) (w := w)
        (c := fun _ => c.val) (fun _ => rfl) (fun _ => rfl) rfl).mp hball

private def tubeJointPos (V : Set (X n)) (c : VF M) : Set (X (n + n)) :=
  (fun p => p ∘ Fin.castAdd n) ⁻¹' V ∩ (tubeJointA c \ R.tubeJointH c)

private def tubeJointNeg (V : Set (X n)) (c : VF M) : Set (X (n + n)) :=
  (fun p => p ∘ Fin.castAdd n) ⁻¹' V ∩ (R.tubeJointH c \ tubeJointA c)

omit [M ⊨ Axioms.ACVF] in
private theorem tubeAppend_left (z x : X n) :
    Fin.append z x ∘ Fin.castAdd n = z := funext (Fin.append_left z x)

omit [M ⊨ Axioms.ACVF] in
private theorem tubeAppend_right (z x : X n) :
    Fin.append z x ∘ Fin.natAdd n = x := funext (Fin.append_right z x)

private theorem tubeJointPos_append (V : Set (X n)) (c : VF M) (z x : X n) :
    Fin.append z x ∈ R.tubeJointPos V c ↔
      z ∈ V ∧ x ∈ ballV z c ∧ ¬ (x ∈ R.W ∧ R.r x ∈ ballV z c) := by
  simp only [tubeJointPos, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, tubeJointA, tubeJointH,
    tubeAppend_left, tubeAppend_right, Set.mem_ofPred_eq]

private theorem tubeJointNeg_append (V : Set (X n)) (c : VF M) (z x : X n) :
    Fin.append z x ∈ R.tubeJointNeg V c ↔
      z ∈ V ∧ (x ∈ R.W ∧ R.r x ∈ ballV z c) ∧ x ∉ ballV z c := by
  simp only [tubeJointNeg, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, tubeJointA, tubeJointH,
    tubeAppend_left, tubeAppend_right, Set.mem_ofPred_eq]

private theorem tubeJointCut_def (T : Setting M) {V : Set (X n)} {A : Set (X (n + n))}
    (hV : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A)) :
    (T.C.base : Set M).Definable LRV (vfValues '' ((fun p => p ∘ Fin.castAdd n) ⁻¹' V ∩ A)) := by
  convert (hV.preimage_comp (Fin.castAdd n)).inter hA using 1
  ext w
  constructor
  · rintro ⟨p, ⟨hp, hA'⟩, rfl⟩
    exact ⟨⟨p ∘ Fin.castAdd n, hp, rfl⟩, ⟨p, hA', rfl⟩⟩
  · rintro ⟨⟨z, hV', he⟩, ⟨p, hA', rfl⟩⟩
    have hp : z = p ∘ Fin.castAdd n := vfValues_injective he
    exact ⟨p, ⟨show p ∘ Fin.castAdd n ∈ V from hp ▸ hV', hA'⟩, rfl⟩

private theorem tubeJointPos_def (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (V : Set (X n)) (hV : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' R.tubeJointPos V c) :=
  tubeJointCut_def T hV
    (vf_sdiff_definable _ _ (tubeJointA_def T c hc) (R.tubeJointH_def T hST c hc))

private theorem tubeJointNeg_def (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (V : Set (X n)) (hV : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' R.tubeJointNeg V c) :=
  tubeJointCut_def T hV
    (vf_sdiff_definable _ _ (R.tubeJointH_def T hST c hc) (tubeJointA_def T c hc))

private theorem tubeContinuous_left :
    Continuous (fun p : X (n + n) => p ∘ Fin.castAdd n) :=
  continuous_pi fun i => continuous_apply (Fin.castAdd n i)

private theorem tubeContinuous_right :
    Continuous (fun p : X (n + n) => p ∘ Fin.natAdd n) :=
  continuous_pi fun i => continuous_apply (Fin.natAdd n i)

private theorem tubeBallZero_clopen (c : VF M) (hc : c ≠ 0) :
    IsClopen (ballV (0 : X n) c) :=
  ⟨isClosed_ballV _ c hc, by
    rw [ballV_eq _ hc]
    exact vfBall_isOpen modelValued_compatible _ _⟩

private theorem tubeJointA_clopen (c : VF M) (hc : c ≠ 0) :
    IsClopen (tubeJointA c : Set (X (n + n))) := by
  have hd : Continuous (fun p : X (n + n) => p ∘ Fin.natAdd n - p ∘ Fin.castAdd n) :=
    tubeContinuous_right.sub tubeContinuous_left
  convert (tubeBallZero_clopen (n := n) c hc).preimage hd using 1
  ext p
  change (∀ i, Valued.v ((p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i) < Valued.v c) ↔
    (∀ i, Valued.v (((p ∘ Fin.natAdd n) - (p ∘ Fin.castAdd n)) i - 0) < Valued.v c)
  have hi (i : Fin n) : (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i - (0 : VF M) =
      (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i := sub_zero _
  simp only [Pi.sub_apply, hi]

private theorem tubeJointH_clopen (c : VF M) (hc : c ≠ 0) : IsClopen (R.tubeJointH c) := by
  let D : Set (X (n + n)) := (fun p => p ∘ Fin.natAdd n) ⁻¹' R.W
  have hD : IsClopen D := R.clopen.preimage tubeContinuous_right
  have hr : ContinuousOn (fun p : X (n + n) => R.r (p ∘ Fin.natAdd n)) D :=
    R.cont.comp tubeContinuous_right.continuousOn (fun _ hp => hp)
  have hd : ContinuousOn (fun p : X (n + n) => R.r (p ∘ Fin.natAdd n) - p ∘ Fin.castAdd n) D :=
    hr.sub tubeContinuous_left.continuousOn
  convert hd.preimage_isClopen_of_isClopen hD (tubeBallZero_clopen c hc) using 1
  ext p
  change (_ ∧ ∀ i, Valued.v (R.r (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i) < Valued.v c) ↔
    (_ ∧ ∀ i, Valued.v ((R.r (p ∘ Fin.natAdd n) - p ∘ Fin.castAdd n) i - 0) < Valued.v c)
  have hi (i : Fin n) : R.r (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i - (0 : VF M) =
      R.r (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i := sub_zero _
  simp only [Pi.sub_apply, hi]
  rfl

private theorem tubeJointPos_clopen (V : Set (X n)) (hV : IsClopen V) (c : VF M) (hc : c ≠ 0) :
    IsClopen (R.tubeJointPos V c) :=
  (hV.preimage tubeContinuous_left).inter ((tubeJointA_clopen c hc).diff (R.tubeJointH_clopen c hc))

private theorem tubeJointNeg_clopen (V : Set (X n)) (hV : IsClopen V) (c : VF M) (hc : c ≠ 0) :
    IsClopen (R.tubeJointNeg V c) :=
  (hV.preimage tubeContinuous_left).inter ((R.tubeJointH_clopen c hc).diff (tubeJointA_clopen c hc))

private theorem tubeJoint_bounded (V : Set (X n))
    (hV : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (c : VF M) (hc : c ≠ 0) :
    ∃ γ : Gamma M, ∀ p ∈ R.tubeJointPos V c ∪ R.tubeJointNeg V c,
      ∀ i, γ.val ≤ vfValue (p i) := by
  obtain ⟨γ, hγ⟩ := hV
  let e := gPt γ
  let B := maxPt c e
  let E := maxPt B 1
  have he : e ≠ 0 := gPt_ne γ
  have hcB : Valued.v c ≤ Valued.v B := le_maxPt_left _ _
  have hBE : Valued.v B ≤ Valued.v E := le_maxPt_left _ _
  have hE : E ≠ 0 := (Valuation.pos_iff _).mp ((v_pos hc).trans_le (hcB.trans hBE))
  refine ⟨finiteValue E hE, fun p hp i => ?_⟩
  have hz : p ∘ Fin.castAdd n ∈ V := hp.elim (·.1) (·.1)
  have hzB : InBox B (p ∘ Fin.castAdd n) := fun j => by
    apply le_trans _ (le_maxPt_right c e)
    refine (vle_iff e (p (Fin.castAdd n j))).mp ?_
    change (finiteValue e he).val ≤ vfValue (p (Fin.castAdd n j))
    rw [finiteValue_gPt]
    exact hγ _ hz j
  have hxE : InBox E (p ∘ Fin.natAdd n) := by
    rcases hp with hp | hp
    · exact fun j => (inBox_of_ballV hzB hcB hp.2.1 j).trans hBE
    · exact R.hit_inBox (V := ballV (p ∘ Fin.castAdd n) c) hp.2.1
        (fun _ hy => inBox_of_ballV hzB hcB hy)
  rw [finiteValue_val, vle_iff]
  exact Fin.addCases (motive := fun j => Valued.v (p j) ≤ Valued.v E)
    (fun j => (hzB j).trans hBE) hxE i

private def jointPoly (G : Poly n) : Poly (n + n) :=
  MvPolynomial.rename (Fin.natAdd n) G

private theorem jointPoly_overBase (hG : OverBase S G) : OverBase S (jointPoly G) := by
  intro d
  by_cases hd : ∃ a, Finsupp.mapDomain (Fin.natAdd n) a = d
  · obtain ⟨a, rfl⟩ := hd
    rw [jointPoly, MvPolynomial.coeff_rename_mapDomain _ (Fin.natAdd_injective n n)]
    exact hG a
  · rw [jointPoly, MvPolynomial.coeff_rename_eq_zero _ _ _ (fun a ha => (hd ⟨a, ha⟩).elim)]
    exact S.zero_mem_base

private theorem jointPoly_eval (p : X (n + n)) :
    MvPolynomial.eval p (jointPoly G) = MvPolynomial.eval (p ∘ Fin.natAdd n) G :=
  MvPolynomial.eval_rename _ _ _

private theorem tubeJointPos_nonzero (V : Set (X n)) (c : VF M) :
    ∀ p ∈ R.tubeJointPos V c, MvPolynomial.eval p (jointPoly G) ≠ 0 := by
  intro p hp hzero
  rw [jointPoly_eval] at hzero
  obtain ⟨hw, hr⟩ := R.fixes _ hzero
  exact hp.2.2 ⟨hw, hr.symm ▸ hp.2.1⟩

private theorem tubeJointNeg_nonzero (V : Set (X n)) (c : VF M) :
    ∀ p ∈ R.tubeJointNeg V c, MvPolynomial.eval p (jointPoly G) ≠ 0 := by
  intro p hp hzero
  rw [jointPoly_eval] at hzero
  obtain ⟨_, hr⟩ := R.fixes _ hzero
  apply hp.2.2
  change p ∘ Fin.natAdd n ∈ ballV (p ∘ Fin.castAdd n) c
  rw [← hr]
  exact hp.2.1.2

/-- The signed moving incidence weighted by the polynomial in the second block. -/
private def jointIFn (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (V : Set (X n))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hV : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) : IFn T (n + n) :=
  absPolyIFn S T hST (jointPoly G) (fun d => jointPoly_overBase hG d) (R.tubeJointPos V c)
      (R.tubeJointPos_def T hST V hd c hcT) (R.tubeJointPos_clopen V hV c hc)
      ((R.tubeJoint_bounded V hb c hc).imp fun _ hγ x hx => hγ x (Or.inl hx))
      (R.tubeJointPos_nonzero V c) -
    absPolyIFn S T hST (jointPoly G) (fun d => jointPoly_overBase hG d) (R.tubeJointNeg V c)
      (R.tubeJointNeg_def T hST V hd c hcT) (R.tubeJointNeg_clopen V hV c hc)
      ((R.tubeJoint_bounded V hb c hc).imp fun _ hγ x hx => hγ x (Or.inr hx))
      (R.tubeJointNeg_nonzero V c)

private theorem valAt_jointIFn (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (V : Set (X n))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hV : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    {U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (z x : X n) (hz : ∀ i, (z i).val ∈ (U.C.base : Set M))
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hTU (R.jointIFn hG T hST V hd hV hb c hc hcT))
      (Fin.append z x) (append_mem_base hz hx) =
      namedPolyWeight U (MvPolynomial.eval x G)
        (polyEval_mem_base U G (fun d => hTU (hST (hG d))) x hx) *
      ((if z ∈ V ∧ x ∈ ballV z c then 1 else 0) -
        (if z ∈ V ∧ x ∈ R.W ∧ R.r x ∈ ballV z c then 1 else 0)) := by
  unfold jointIFn
  rw [ifnBc_sub', valAt_renorm_sub,
    valAt_absPolyIFn_bc hST hTU (jointPoly G) (jointPoly_overBase hG) (R.tubeJointPos V c),
    valAt_absPolyIFn_bc hST hTU (jointPoly G) (jointPoly_overBase hG) (R.tubeJointNeg V c)]
  have he : MvPolynomial.eval (Fin.append z x) (jointPoly G) = MvPolynomial.eval x G := by
    rw [jointPoly_eval, tubeAppend_right]
  rw [namedPolyWeight_congr _ (polyEval_mem_base U G (fun d => hTU (hST (hG d))) x hx) he]
  rw [R.tubeJointPos_append, R.tubeJointNeg_append]
  by_cases hzV : z ∈ V <;> by_cases ha : x ∈ ballV z c <;>
    by_cases hh : x ∈ R.W ∧ R.r x ∈ ballV z c <;>
    simp [hzV, ha, hh]

private theorem jointIFn_bc (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (V : Set (X n))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hV : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    {U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base) :
    ifnBc hTU (R.jointIFn hG T hST V hd hV hb c hc hcT) =
      R.jointIFn hG U (hST.trans hTU) V (hd.mono hTU) hV hb c hc (hTU hcT) := by
  refine ifn_ext_valAt fun p => ?_
  obtain ⟨z, x, rfl⟩ : ∃ z x : X n, Fin.append z x = p :=
    ⟨p ∘ Fin.castAdd n, p ∘ Fin.natAdd n, Fin.append_castAdd_natAdd⟩
  let K := ext0 U (Fin.append z x)
  have hk : (U.C.base : Set M) ⊆ K.C.base := base_subset_ext0 U (Fin.append z x)
  have hmem := coord_mem_ext0 (S := U) (Fin.append z x)
  have hz : ∀ i, (z i).val ∈ (K.C.base : Set M) := append_mem_left hmem
  have hx : ∀ i, (x i).val ∈ (K.C.base : Set M) := append_mem_right hmem
  rw [ifnBc_ifnBc]
  exact (R.valAt_jointIFn hG T hST V hd hV hb c hc hcT (hTU.trans hk) z x hz hx).trans
    (R.valAt_jointIFn hG U (hST.trans hTU) V (hd.mono hTU) hV hb c hc (hTU hcT)
      hk z x hz hx).symm

end PolyTube

end Tube

section RenormalizedPieces

variable {n : ℕ} {S T : Setting M} {G : MvPolynomial (Fin n) (VF M)}

namespace PolyTube

private def density (R : PolyTube S G) (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c E : VF M) (hc : c ≠ 0) (hE : E ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M)) : IFn T n :=
  toKCC T (cPow T n c hc hcT) • innerIFn T n n
    (R.jointIFn hG T hST {z | InBox E z} (tubeBox_definable T E hET) (tubeBox_clopen E hE)
      (box_bounded_renorm E hE) c hc hcT)

private theorem density_bc (R : PolyTube S G) (hG : OverBase S G)
    {U : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (c E : VF M) (hc : c ≠ 0) (hE : E ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M)) :
    ifnBc hTU (R.density hG T hST c E hc hE hcT hET) =
      R.density hG U (hST.trans hTU) c E hc hE (hTU hcT) (hTU hET) := by
  rw [density, ifnBc_kccSmul, kccBc_cPow, ifnBc_inner_renorm, jointIFn_bc]
  rfl

/-- Pair a density with an indicator constant on its radius-`c` balls. -/
private theorem pairing (R : PolyTube S G) (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c E : VF M) (hc : c ≠ 0) (hE : E ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M))
    (V : Set (Fin n → VF M)) (hd : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (hcl : IsClopen V) (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (hbox : ∀ z ∈ V, InBox E z)
    (hsat : ∀ {x y}, x ∈ V → y ∈ ballV x c → y ∈ V)
    (f : IFn T n) (hf : ∀ x, valueKCC f x = if x ∈ V then 1 else 0) :
    integralIFn T n (mulIFn T n f (R.density hG T hST c E hc hE hcT hET)) =
      integralIFn T n (R.testIFn hG T hST V hd hcl hb) := by
  let J := R.jointIFn hG T hST {z | InBox E z} (tubeBox_definable T E hET)
    (tubeBox_clopen E hE) (box_bounded_renorm E hE) c hc hcT
  obtain ⟨d⟩ := exists_sdata J
  let B : IFn T n := cBox T d.e₁ d.he₁0 d.he₁
  have hB (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
      (z x : Fin n → VF M) (hz : ∀ i, (z i).val ∈ (U.C.base : Set M))
      (hx : ∀ i, (x i).val ∈ (U.C.base : Set M))
      (hn : valAt (ifnBc hTU J) (Fin.append z x) (append_mem_base hz hx) ≠ 0) :
      valAt (ifnBc hTU B) x hx = 1 := by
    have hbox' : InBox d.e₁ x := by
      by_contra hnot
      apply hn
      apply valAt_ifnBc_of_zero hTU (Dist.suppIn_box d.supp _ ?_)
      exact fun h => hnot (fun i => by simpa only [Fin.append_right] using h (Fin.natAdd n i))
    exact (by
      dsimp only [B]
      rw [ifnBc_cBox]
      exact valAt_cBox_mem _ _ _ _ _ hbox')
  let F := mulIFn T (n + n) (tensorIFn T n n f B) J
  have hpull : innerIFn T n n F = mulIFn T n f (innerIFn T n n J) :=
    innerIFn_mul_tensor f B J hB
  change integralIFn T n (mulIFn T n f (toKCC T (cPow T n c hc hcT) • innerIFn T n n J)) = _
  rw [mulIFn_comm f, mulIFn_kccSmul_left, integralIFn_smul, mulIFn_comm _ f, ← hpull, integralIFn_inner]
  apply integral_signed_incidence F (R.testIFn hG T hST V hd hcl hb) G (fun d => hST (hG d))
    c hc hcT V (R.hit V) R.r
  · intro U hTU x hxV hx
    exact R.r_mem_base (hST.trans hTU) x hx hxV.1
  · intro U hTU z x hz hx
    dsimp only [F]
    rw [ifnBc_mulIFn, valAt_mulIFn, ifnBc_tensorIFn, valAt_tensorIFn _ _ z x hz hx,
      valAt_renorm_indicator hTU hf z hz]
    have hstrip : ((if z ∈ V then 1 else 0) : KCC U) * valAt (ifnBc hTU B) x hx *
        valAt (ifnBc hTU J) (Fin.append z x) (append_mem_base hz hx) =
        (if z ∈ V then 1 else 0) * valAt (ifnBc hTU J) (Fin.append z x) (append_mem_base hz hx) := by
      by_cases hJ : valAt (ifnBc hTU J) (Fin.append z x) (append_mem_base hz hx) = 0
      · simp only [hJ, mul_zero]
      · rw [hB U hTU z x hz hx hJ, mul_one]
    rw [hstrip]
    dsimp only [J]
    rw [R.valAt_jointIFn hG T hST _ _ _ _ c hc hcT hTU z x hz hx]
    by_cases hzV : z ∈ V
    · have hA : x ∈ ballV z c ↔ x ∈ V ∧ z ∈ ballV x c := by
        simpa only [hzV, hbox z hzV, true_and] using
          (saturated_incidence (x := x) (z := z) hbox hsat)
      have hH : (x ∈ R.W ∧ R.r x ∈ ballV z c) ↔ x ∈ R.hit V ∧ z ∈ ballV (R.r x) c := by
        have hr : R.r x ∈ ballV z c ↔ R.r x ∈ V ∧ z ∈ ballV (R.r x) c := by
          simpa only [hzV, hbox z hzV, true_and] using
            (saturated_incidence (x := R.r x) (z := z) hbox hsat)
        rw [hr, hit, Set.mem_ofPred_eq, and_assoc]
      simp only [hzV, ite_true, Set.mem_ofPred_eq, hbox z hzV, true_and, one_mul, hH, hA]
    · have hA : ¬ (x ∈ V ∧ z ∈ ballV x c) := fun h => hzV (hsat h.1 h.2)
      have hH : ¬ (x ∈ R.hit V ∧ z ∈ ballV (R.r x) c) := fun h => hzV (hsat h.1.2 h.2)
      simp only [hzV, ite_false, zero_mul, hA, hH, sub_self, mul_zero]
  · intro U hTU x hx
    rw [valAt, valueKCC_ifnBc, kccBc_comp, R.valueKCC_testIFn, map_mul]
    rw [bc_absPolyValue hTU G (fun d => hST (hG d)) Set.univ x hx, ite_eq_left (Set.mem_univ x)]
    congr 1
    rw [(kccBc (reduce_extendVF_le T U x hTU hx)).map_sub]
    split_ifs <;> simp only [map_zero, map_one]

private theorem pairing_ball (R : PolyTube S G) (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c E d : VF M) (hc : c ≠ 0) (hE : E ≠ 0) (hd : d ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M))
    (hdT : d.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (haE : InBox E a)
    (hcD : Valued.v c ≤ Valued.v d) (hdE : Valued.v d ≤ Valued.v E) :
    integralIFn T n (mulIFn T n (R.density hG T hST c E hc hE hcT hET)
      (indBall T a d hd ha hdT)) =
      integralIFn T n (R.testIFn hG T hST (ballV a d)
        (by rw [ballV_eq a hd]; exact vfBall_definable a ha (T.finiteValue_named_of_mem d hd hdT))
        (ballV_clopen_renorm a d hd) (ballV_bounded_renorm a d E hE haE hdE)) := by
  rw [mulIFn_comm]
  exact R.pairing hG T hST c E hc hE hcT hET _ _ _ _
    (fun _ hx => inBox_of_ballV haE hdE hx) (ballV_saturated_renorm a hcD) _
    (valueKCC_ball_indicator a d hd ha hdT)

/-- The renormalization of |G| along Z(G), as normalized ball densities. -/
noncomputable def pieces (R : PolyTube S G) (hG : OverBase S G) : Pieces S n where
  piece c e hc he := R.density hG (sce S c e) (base_subset_ext0 S (pt2 c e)) c (maxPt c e)
    hc (maxPt_ne_zero hc he) (c_mem_sce S c e) (maxPt_mem (c_mem_sce S c e) (e_mem_sce S c e))
  cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T a ha hv hae hae' := by
    rw [R.density_bc, R.density_bc]
    exact (R.pairing_ball hG T hST c' (maxPt c' e') c hc' (maxPt_ne_zero hc' he') hc hc'T
      (maxPt_mem hc'T he'T) hcT a ha (fun i => (hae' i).trans (le_maxPt_right _ _)) hv.le
      (hv.symm.le.trans (le_maxPt_left _ _))).trans
      (R.pairing_ball hG T hST c (maxPt c e) c hc (maxPt_ne_zero hc he) hc hcT
        (maxPt_mem hcT heT) hcT a ha (fun i => (hae i).trans (le_maxPt_right _ _)) le_rfl
        (le_maxPt_left _ _)).symm
  cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc' hce hae := by
    rw [R.density_bc, R.density_bc]
    exact (R.pairing_ball hG T hST c' (maxPt c' e) c hc' (maxPt_ne_zero hc' he) hc hc'T
      (maxPt_mem hc'T heT) hcT a ha (fun i => (hae i).trans (le_maxPt_right _ _)) hcc'
      (hce.trans (le_maxPt_right _ _))).trans
      (R.pairing_ball hG T hST c (maxPt c e) c hc (maxPt_ne_zero hc he) hc hcT
        (maxPt_mem hcT heT) hcT a ha (fun i => (hae i).trans (le_maxPt_right _ _)) le_rfl
        (le_maxPt_left _ _)).symm
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    let E := maxPt c₁ e
    have hE : E ≠ 0 := (Valuation.pos_iff _).mp ((v_pos he).trans_le (le_maxPt_right c₁ e))
    have hES := maxPt_mem hc₁S heS
    refine ⟨R.density hG S Set.Subset.rfl c₂ E hc₂ hE hc₂S hES,
      fun T hST c hc hcT a ha hc₂c hcc₁ hae => ?_⟩
    rw [R.density_bc, R.density_bc]
    exact (R.pairing_ball hG T hST c₂ E c hc₂ hE hc (hST hc₂S) (hST hES) hcT a ha
      (fun i => (hae i).trans (le_maxPt_right _ _)) hc₂c (hcc₁.trans (le_maxPt_left _ _))).trans
      (R.pairing_ball hG T hST c (maxPt c e) c hc (maxPt_ne_zero hc he) hc hcT
        (maxPt_mem hcT (hST heS)) hcT a ha (fun i => (hae i).trans (le_maxPt_right _ _)) le_rfl
        (le_maxPt_left _ _)).symm

/-- The ball value for the renormalization of |G| along Z(G). -/
theorem val_pieces (R : PolyTube S G) (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) :
    (R.pieces hG).toDist.val T hST a ha c hc hcT e he heT =
      integralIFn T n (R.testIFn hG T hST (ballV a c)
        (by rw [ballV_eq a hc]; exact vfBall_definable a ha (T.finiteValue_named_of_mem c hc hcT))
        (ballV_clopen_renorm a c hc) (ballV_bounded_renorm a c (maxPt c e) (maxPt_ne_zero hc he)
          (fun i => (hae i).trans (le_maxPt_right _ _)) (le_maxPt_left _ _))) := by
  rw [Pieces.val_toDist _ T hST a ha c hc hcT e he heT hae]
  dsimp only [pieces]
  rw [R.density_bc]
  exact R.pairing_ball hG T hST c (maxPt c e) c hc (maxPt_ne_zero hc he) hc hcT
    (maxPt_mem hcT heT) hcT a ha (fun i => (hae i).trans (le_maxPt_right _ _)) le_rfl (le_maxPt_left _ _)

/-- The functional on a bounded clopen indicator is the signed integral for
renormalization of |G| along Z(G). -/
theorem funct_indicator (R : PolyTube S G) (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (U : Set (Fin n → VF M)) (hd : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hc : IsClopen U) (hb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i)) :
    (R.pieces hG).toDist.funct T hST (clopenIndicator T U hd hc hb) =
      integralIFn T n (R.testIFn hG T hST U hd hc hb) := by
  let f := clopenIndicator T U hd hc hb
  have hf := valueKCC_clopenIndicator U hd hc hb
  obtain ⟨d⟩ := exists_sdata f
  rw [(R.pieces hG).funct_toDist T hST f d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁
    (Dist.suppIn_box d.supp) d.const]
  dsimp only [pieces]
  rw [R.density_bc]
  refine R.pairing hG T hST d.r (maxPt d.r d.e₁) d.hr0 (maxPt_ne_zero d.hr0 d.he₁0) d.hr
    (maxPt_mem d.hr d.he₁) U hd hc hb (fun x hx i => ?_) (mem_of_indicator_const hf d.const) f hf
  have hxe : InBox d.e₁ x := by
    by_contra hnot
    have h0 := Dist.suppIn_box d.supp x hnot
    rw [hf x, ite_eq_left hx] at h0
    let := kcc_nontrivial (ext0 T x)
    exact one_ne_zero h0
  exact (hxe i).trans (le_maxPt_right _ _)

/-- On a bounded clopen set disjoint from the zeros, the renormalization of
|G| along Z(G) integrates the original polynomial weight. -/
theorem agree (R : PolyTube S G) (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (U : Set (Fin n → VF M)) (hd : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hc : IsClopen U) (hb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (hz : ∀ x ∈ U, MvPolynomial.eval x G ≠ 0) :
    (R.pieces hG).toDist.funct T hST (clopenIndicator T U hd hc hb) =
      integralIFn T n (absPolyIFn S T hST G hG U hd hc hb hz) := by
  rw [R.funct_indicator hG T hST U hd hc hb, R.testIFn_of_zero_free hG T hST U hd hc hb hz]

/-- Agreement for renormalization of |G| along Z(G) when the weight is
specified by the values of an integrable function. -/
theorem agree_of_values (R : PolyTube S G) (hG : OverBase S G) (hG0 : G ≠ 0)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (U : Set (Fin n → VF M)) (hd : (T.C.base : Set M).Definable LRV (vfValues '' U))
    (hc : IsClopen U) (hb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (f : IFn T n) (hf : ∀ x, valueKCC f x = absPolyValue T G (fun d => hST (hG d)) U x) :
    (R.pieces hG).toDist.funct T hST (clopenIndicator T U hd hc hb) = integralIFn T n f := by
  have hz := absPolyIFn_converse T G (fun d => hST (hG d)) hG0 hc.isOpen f hf
  rw [R.agree hG T hST U hd hc hb hz]
  congr 1
  exact ifn_ext fun x => (valueKCC_absPolyIFn S T hST G hG U hd hc hb hz x).trans (hf x).symm

end PolyTube

end RenormalizedPieces

section FamilyComparison

variable {n : ℕ} {S : Setting M} {G : MvPolynomial (Fin n) (VF M)}

namespace PolyTube

private theorem fam_eq_joint_inner (R : PolyTube S G) (hG : OverBase S G)
    (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) :
    (R.pieces hG).toDist.fam c e hc he =
      innerIFn (sce S c e) n n (R.jointIFn hG (sce S c e)
        (base_subset_ext0 S (pt2 c e)) {z | InBox e z}
        (tubeBox_definable _ e (e_mem_sce S c e)) (tubeBox_clopen e he)
        (box_bounded_renorm e he) c hc (c_mem_sce S c e)) := by
  let B := sce S c e
  have hSB : (S.C.base : Set M) ⊆ B.C.base := base_subset_ext0 S (pt2 c e)
  have hcB : c.val ∈ (B.C.base : Set M) := c_mem_sce S c e
  have heB : e.val ∈ (B.C.base : Set M) := e_mem_sce S c e
  let J := R.jointIFn hG B hSB {z | InBox e z}
    (tubeBox_definable B e heB) (tubeBox_clopen e he) (box_bounded_renorm e he) c hc hcB
  change _ = innerIFn B n n J
  obtain ⟨F, hF⟩ := Submodule.Quotient.mk_surjective _ J
  refine ifn_ext_valAt fun z => ?_
  let T := ext0 B z
  have hBT : (B.C.base : Set M) ⊆ T.C.base := base_subset_ext0 B z
  have hz : ∀ i, (z i).val ∈ (T.C.base : Set M) := coord_mem_ext0 (S := B) z
  change valAt (ifnBc hBT ((R.pieces hG).toDist.fam c e hc he)) z hz =
    valAt (ifnBc hBT (innerIFn B n n J)) z hz
  rw [← hF, valAt_innerIFn hBT F z hz]
  have hident : ifnBc (reduce_extendVF_le B T z hBT hz) (fibreIFn F z) = fibreIFn F z :=
    ifnBc_refl _
  rw [hident]
  have hfibre (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
      valAt (ifnBc hTU (fibreIFn F z)) x hx =
        namedPolyWeight U (MvPolynomial.eval x G)
          (polyEval_mem_base U G (fun d => hTU (hBT (hSB (hG d)))) x hx) *
          ((if InBox e z ∧ x ∈ ballV z c then 1 else 0) -
            (if InBox e z ∧ x ∈ R.W ∧ R.r x ∈ ballV z c then 1 else 0)) := by
    rw [valAt_fibreIFn F z _ x hx, hF]
    exact R.valAt_jointIFn hG B hSB _ _ _ _ c hc hcB (hBT.trans hTU)
      z x (fun i => hTU (hz i)) hx
  by_cases hbox : InBox e z
  · have hv := R.val_pieces hG T (hSB.trans hBT) z hz c e hc he
      (hBT hcB) (hBT heB) hbox
    change valAt (ifnBc hBT ((R.pieces hG).toDist.fam c e hc he)) z hz = _ at hv
    rw [hv]
    apply congrArg (integralIFn T n)
    refine ifn_ext_valAt fun x => ?_
    let U := ext0 T x
    have hTU : (T.C.base : Set M) ⊆ U.C.base := base_subset_ext0 T x
    have hx : ∀ i, (x i).val ∈ (U.C.base : Set M) := coord_mem_ext0 (S := T) x
    rw [hfibre U hTU x hx, valAt, valueKCC_ifnBc, kccBc_comp, R.valueKCC_testIFn, map_mul]
    rw [bc_absPolyValue hTU G (fun d => hBT (hSB (hG d))) Set.univ x hx,
      ite_eq_left (Set.mem_univ x)]
    congr 1
    simp only [hbox, true_and]
    let phi := kccBc (reduce_extendVF_le T U x hTU hx)
    change phi ((if x ∈ ballV z c then 1 else 0) - (if x ∈ R.hit (ballV z c) then 1 else 0)) =
      (if x ∈ ballV z c then 1 else 0) - (if x ∈ R.W ∧ R.r x ∈ ballV z c then 1 else 0)
    have hmap (P : Prop) : phi (if P then 1 else 0) = if P then 1 else 0 := by
      split_ifs <;> simp only [map_zero, map_one]
    rw [phi.map_sub, hmap, hmap]
    congr 1
    exact if_congr (show x ∈ R.hit (ballV z c) ↔ x ∈ R.W ∧ R.r x ∈ ballV z c from Iff.rfl)
      rfl rfl
  · rw [valAt_ifnBc_of_zero hBT ((R.pieces hG).toDist.vanish c e hc he z hbox)]
    rw [← map_zero (integralIFn T n)]
    apply congrArg (integralIFn T n)
    refine ifn_ext_valAt fun x => ?_
    rw [valAt_zero_bc, hfibre _ _ _ _]
    simp only [hbox, false_and, ite_false, sub_self, mul_zero]

end PolyTube

end FamilyComparison

section Uniform

open DiamondIntegral.Section6.DiamondProduct

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : Setting M} {l k j : ℕ}

private theorem tubeUniform_noLabels {T : Setting M} {D : Set (Fin j → VF M)}
    {ω : (Fin j → VF M) → Gamma M}
    (hω : (T.C.base : Set M).Definable LRV (vfGammaGraph D ω)) :
    (T.C.base : Set M).Definable LRV
      (mixedGammaGraph {q : Mixed M j 0 | q.1 ∈ D} (fun q => ω q.1)) := by
  have ht (q : Mixed M j 0) : mixedTuple q = vfValues q.1 := append_elim0 _ _
  convert hω using 1
  ext z
  change (_ ∧ ∃ q : Mixed M j 0, q.1 ∈ D ∧ mixedTuple q = z ∘ Sum.inl ∧ _) ↔ _
  constructor
  · rintro ⟨hz, q, hq, hqz, hpq⟩
    exact ⟨hz, q.1, hq, (ht q).symm.trans hqz, hpq⟩
  · rintro ⟨hz, x, hx, hxz, hpx⟩
    exact ⟨hz, (x, Fin.elim0), hx, (ht (x, Fin.elim0)).trans hxz, hpx⟩

private def tubeUniform_carrier (D : Set (Fin j → VF M))
    (hD : (S.C.base : Set M).Definable LRV (vfValues '' D)) :
    DefSet (rawMixedSpace (M := M) j 0) (S.C.base : Set M) :=
  ⟨{q | q.1 ∈ D}, Bounded.mixed_vf_definable hD⟩

private def tubeUniform_gObj (P : MvPolynomial (Fin j) (VF M)) (hP : OverBase S P)
    (D : Set (Fin j → VF M)) (hD : (S.C.base : Set M).Definable LRV (vfValues '' D))
    (hz : ∀ x ∈ D, MvPolynomial.eval x P ≠ 0) :
    Bounded.GObj (S.C.base : Set M) j :=
  ⟨0, tubeUniform_carrier D hD,
    gammaFormMap (tubeUniform_carrier D hD) (fun q => polyFiniteValue P q.1)
      (tubeUniform_noLabels (polyFiniteValue_graph_definable P hP hD hz))⟩

private theorem tubeUniform_eval_rename (P : MvPolynomial (Fin k) (VF M))
    (a : Fin l → VF M) (y : Fin k → VF M) :
    MvPolynomial.eval (Fin.append a y) (MvPolynomial.rename (Fin.natAdd l) P) =
      MvPolynomial.eval y P := by
  rw [MvPolynomial.eval_rename, show Fin.append a y ∘ Fin.natAdd l = y from
    funext (Fin.append_right a y)]

private theorem tubeUniform_overBase_rename {i j : ℕ} (σ : Fin i ↪ Fin j)
    {P : MvPolynomial (Fin i) (VF M)} (hP : OverBase S P) :
    OverBase S (MvPolynomial.rename σ P) := by
  intro d
  by_cases hd : d ∈ (MvPolynomial.rename σ P).support
  · rw [MvPolynomial.support_rename_of_injective σ.injective] at hd
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hd
    rw [MvPolynomial.coeff_rename_mapDomain σ σ.injective]
    exact hP e
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    exact S.zero_mem_base

private theorem tubeUniform_fibreDef {D : Set (Fin (l + k) → VF M)}
    (hD : (S.C.base : Set M).Definable LRV (vfValues '' D)) (a : Fin l → VF M) :
    (Bounded.adjoinPt (S.C.base : Set M) a).Definable LRV
      (vfValues '' {y : Fin k → VF M | Fin.append a y ∈ D}) := by
  let C := Bounded.fibreSet (tubeUniform_carrier D hD) a
  have h := properInvariant_fibre_definable C.carrier C.definable (Fin.elim0 : Fin 0 → RVInfinity M)
  have he : Set.range (rvValues (Fin.elim0 : Fin 0 → RVInfinity M)) = ∅ := Set.range_eq_empty _
  rw [he, Set.union_empty] at h
  exact h

/-- A polynomial form on a family of bounded clopen fibres avoiding its zeros. -/
private def tubeUniform_objFam {W : Set (Fin l → VF M)}
    (P : MvPolynomial (Fin k) (VF M)) (hP : OverBase S P)
    (D : Set (Fin (l + k) → VF M)) (hD : (S.C.base : Set M).Definable LRV (vfValues '' D))
    (hz : ∀ x ∈ D, MvPolynomial.eval x (MvPolynomial.rename (Fin.natAdd l) P) ≠ 0)
    (hc : ∀ a ∈ W, IsClopen {y : Fin k → VF M | Fin.append a y ∈ D})
    (hb : ∀ a ∈ W, ∃ γ : Gamma M, ∀ y : Fin k → VF M,
      Fin.append a y ∈ D → ∀ i, γ.val ≤ vfValue (y i)) :
    ObjFam S W k := by
  let X := tubeUniform_gObj (MvPolynomial.rename (Fin.natAdd l) P)
    (tubeUniform_overBase_rename ⟨Fin.natAdd l, Fin.natAdd_injective _ _⟩ hP) D hD hz
  refine ⟨X, fun a => ?_⟩
  let T := ext0 S a.val
  let V : Set (Fin k → VF M) := {y | Fin.append a.val y ∈ D}
  have hdV := (tubeUniform_fibreDef hD a.val).mono (adjoinPt_subset_ext0 S a.val)
  have hzV (y : Fin k → VF M) (hy : y ∈ V) : MvPolynomial.eval y P ≠ 0 := by
    rw [← tubeUniform_eval_rename P a.val y]
    exact hz _ hy
  obtain ⟨-, r, hr, hrT, hrv⟩ := poly_exists_uniform_radius S T
    (base_subset_ext0 S a.val) P hP V hdV (hc a.val a.property) (hb a.val a.property) hzV
  let δ := finiteValue r hr
  have hδ : Bounded.GammaNamed (Bounded.adjoinPt (S.C.base : Set M) a.val) δ :=
    finiteValue_named r hr (ext0_definable S a.val r.val hrT)
  have hmem (x : Fin k → VF M) (t : Fin X.labels → RVInfinity M) :
      (x, t) ∈ (Bounded.fibreSet X.carrier a.val).carrier ↔ x ∈ V := Iff.rfl
  have hf (x : Fin k → VF M) (t : Fin X.labels → RVInfinity M)
      (hx : (x, t) ∈ (Bounded.fibreSet X.carrier a.val).carrier) :
      gammaMapValue (X.fibreForm a.val) ⟨(x, t), hx⟩ = polyFiniteValue P x := by
    change polyFiniteValue (MvPolynomial.rename (Fin.natAdd l) P) (Fin.append a.val x) = _
    unfold polyFiniteValue
    rw [tubeUniform_eval_rename]
  refine ⟨⟨(Bounded.fibreSet X.carrier a.val).definable, ?_,
    ⟨1, fun _ _ i => i.elim0⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := hb a.val a.property
    exact ⟨γ, fun q hq => hγ q.1 hq⟩
  · intro t
    refine ⟨fun _ => δ, fun _ => hδ.mono Set.subset_union_left, fun x y hxy => ?_⟩
    exact (hmem x t).trans (Iff.trans
      ⟨fun hx => (hrv x hx y hxy.symm).1, fun hy => (hrv y hy x hxy).1⟩ (hmem y t).symm)
  · intro t
    refine ⟨fun _ => δ, fun _ => hδ.mono Set.subset_union_left, fun x y hx hy hxy => ?_⟩
    rw [hf x t hx, hf y t hy]
    simp only [polyFiniteValue, dite_eq_left (hzV x hx), dite_eq_left (hzV y hy)]
    exact Subtype.ext (hrv y hy x hxy).2
  · intro x
    change {t : Fin 0 → RVInfinity M | (x, t) ∈ _}.Finite
    exact Set.toFinite _

private def tubeUniform_assoc (n : ℕ) : Fin (1 + (n + n)) ≃ Fin ((1 + n) + n) :=
  finCongr (Nat.add_assoc 1 n n).symm

private def tubeUniform_point {n : ℕ} (q : Fin ((1 + n) + n) → VF M) :
    Fin (n + n) → VF M :=
  q ∘ tubeUniform_assoc n ∘ Fin.natAdd 1

private def tubeUniform_lift {n : ℕ} (P : MvPolynomial (Fin (n + n)) (VF M)) :
    MvPolynomial (Fin ((1 + n) + n)) (VF M) :=
  MvPolynomial.rename (⟨tubeUniform_assoc n ∘ Fin.natAdd 1,
    (tubeUniform_assoc n).injective.comp (Fin.natAdd_injective _ _)⟩ : Fin (n + n) ↪ Fin ((1 + n) + n)) P

private theorem tubeUniform_lift_eval {n : ℕ} (P : MvPolynomial (Fin (n + n)) (VF M))
    (q : Fin ((1 + n) + n) → VF M) :
    MvPolynomial.eval q (tubeUniform_lift P) = MvPolynomial.eval (tubeUniform_point q) P := by
  rw [tubeUniform_lift, MvPolynomial.eval_rename]
  rfl

private theorem tubeUniform_shuffle {j : ℕ} (x : Fin (1 + j) → VF M) :
    x ∘ shuffle 1 0 j 0 = x := by
  obtain ⟨a, b, rfl⟩ := exists_append x
  simpa only [append_elim0] using
    append_shuffle a b (Fin.elim0 : Fin 0 → VF M) (Fin.elim0 : Fin 0 → VF M)

omit [M ⊨ Axioms.ACVF] in
private theorem tubeUniform_liftEquiv {n : ℕ} (q : Fin ((1 + n) + n) → VF M) :
    q ∘ liftEquiv (tubeUniform_assoc n) 0 = q ∘ tubeUniform_assoc n := by
  apply congrArg (fun x : Fin (1 + (n + n)) ≃ Fin ((1 + n) + n) => q ∘ x)
  apply Equiv.ext
  intro i
  apply Fin.ext
  exact liftEquiv_finCongr_val _ i

private theorem tubeUniform_pintTerm {n : ℕ} {T : Setting M}
    (X : VFObject (M := M) (T.C.base : Set M) ((1 + n) + n)) :
    (⟨n, X⟩ : Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n)) =
      Bounded.HomRep.pint (n := 1 + n) (m := n) ⟨0, X⟩ := by
  change (⟨n, X⟩ : Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n)) =
    ⟨n, Bounded.permObj (finCongr (Nat.add_assoc (1 + n) n 0)) X⟩
  rw [Bounded.permObj_finCongr]

/-- Including the Ω-coordinate gives the representative used by the inner integral. -/
private theorem tubeUniform_productRep {n : ℕ} (T : Setting M)
    (P : MvPolynomial (Fin (n + n)) (VF M))
    (hP : ∀ d, (P.coeff d).val ∈ (T.C.base : Set M))
    (U : Set (Fin (n + n) → VF M))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' U)) (hc : IsClopen U)
    (hb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (hz : ∀ x ∈ U, MvPolynomial.eval x P ≠ 0)
    (X : VFObject (M := M) (T.C.base : Set M) ((1 + n) + n))
    (hlabels : X.labels = 0)
    (hmem : ∀ q : Mixed M ((1 + n) + n) X.labels, q ∈ X.carrier.carrier ↔
      (q.1 ∘ tubeUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet ∧ tubeUniform_point q.1 ∈ U)
    (hform : ∀ (q : Mixed M ((1 + n) + n) X.labels) (hq : q ∈ X.carrier.carrier),
      gammaMapValue X.form ⟨q, hq⟩ = polyFiniteValue P (tubeUniform_point q.1)) :
    ∃ F : IRep T (n + n), (Submodule.Quotient.mk F : IFn T (n + n)) =
      absPolyIFn T T Set.Subset.rfl P hP U hd hc hb hz ∧
      (innerIRep T n n F).1 =
        (Quotient.mk _ (⟨[⟨n, X⟩], []⟩ : Bounded.Rep (M := M)
          (T.C.base : Set M) (1 + n)) : T.Fun (1 + n)) := by
  unfold absPolyIFn
  refine ⟨⟨_, firstInv_prodFun_mm _⟩, rfl, ?_⟩
  let A := Bounded.maxObj T.hc (T.C.base : Set M)
  change _ = _
  simp only [innerIRep, LinearMap.coe_mk, AddHom.coe_mk, innerFun, mmFun, indFun,
    prodFun]
  change (Quotient.mk _ (⟨[_], []⟩ : Bounded.Rep (M := M) (T.C.base : Set M)
    (1 + n)) : T.Fun (1 + n)) = _
  congr 2
  rw [tubeUniform_pintTerm (T := T) X]
  apply congrArg (fun u => [u])
  apply congrArg (Bounded.HomRep.pint (n := 1 + n) (m := n))
  apply congrArg (fun u : VFObject (M := M) (T.C.base : Set M) ((1 + n) + n) =>
    (⟨0, u⟩ : Bounded.HomRep (M := M) (T.C.base : Set M) ((1 + n) + n)))
  refine Bounded.obj_ext hlabels.symm (fun q => ?_) (fun q hp hp' => ?_)
  · refine Iff.trans ?_ (hmem _).symm
    change ((q.1 ∘ liftEquiv (tubeUniform_assoc n) 0) ∘ shuffle 1 0 (n + n) 0, _) ∈
        (mixedProductDomain A.carrier _).carrier ↔ _
    erw [tubeUniform_shuffle, tubeUniform_liftEquiv (n := n) q.1, mem_mixedProductDomain]
    rfl
  · change gammaMapValue (productForm T.hc A _) _ = _
    erw [productForm_value, hform]
    change 1 * polyFiniteValue P
      (((q.1 ∘ liftEquiv (tubeUniform_assoc n) 0) ∘ shuffle 1 0 (n + n) 0) ∘
        Fin.natAdd 1) = _
    erw [tubeUniform_shuffle, tubeUniform_liftEquiv (n := n) q.1, one_mul]
    rfl

/-- The global carrier with blocks for radii, the Ω-coordinate, centres and points. -/
private def tubeUniform_dom {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) :
    Set (Fin (l + ((1 + n) + n)) → VF M) :=
  {q | ∃ h : Bounded.paramPart q ∈ W,
    let x := q ∘ Fin.natAdd l
    (x ∘ tubeUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet ∧
      tubeUniform_point x ∈ U ⟨Bounded.paramPart q, h⟩}

private theorem tubeUniform_dom_append {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) (a : W) (x : Fin ((1 + n) + n) → VF M) :
    Fin.append a.val x ∈ tubeUniform_dom U ↔
      (x ∘ tubeUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet ∧
      tubeUniform_point x ∈ U a := by
  simp only [tubeUniform_dom, Set.mem_ofPred_eq, Bounded.paramPart_append]
  rw [show Fin.append a.val x ∘ Fin.natAdd l = x from funext (Fin.append_right a.val x)]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨a.property, h⟩⟩

private theorem tubeUniform_dom_clopen {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) (a : W) (hU : IsClopen (U a)) :
    IsClopen {x | Fin.append a.val x ∈ tubeUniform_dom U} := by
  have h₁ : IsClopen {x : VF M | Valued.v x < 1} := by
    have h := Valued.isClopen_ball (VF M) (Valued.v.restrict (1 : VF M))
    convert h using 1
    ext x
    change Valued.v x < 1 ↔ Valued.v.restrict x < Valued.v.restrict (1 : VF M)
    rw [Valuation.restrict_lt_iff, map_one]
  have hp : Continuous (tubeUniform_point (M := M) (n := n)) :=
    continuous_pi (fun _ => continuous_apply _)
  convert (h₁.preimage (continuous_apply (tubeUniform_assoc n (Fin.castAdd (n + n) 0)))).inter
    (hU.preimage hp) using 1
  ext x
  exact (tubeUniform_dom_append U a x).trans (and_congr (mem_mmSet_iff_v _) Iff.rfl)

private theorem tubeUniform_dom_bounded {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) (a : W)
    (hU : ∃ γ : Gamma M, ∀ x ∈ U a, ∀ i, γ.val ≤ vfValue (x i)) :
    ∃ γ : Gamma M, ∀ x : Fin ((1 + n) + n) → VF M,
        Fin.append a.val x ∈ tubeUniform_dom U → ∀ i, γ.val ≤ vfValue (x i) := by
  obtain ⟨γ, hγ⟩ := hU
  refine ⟨min γ 1, fun x hx i => ?_⟩
  obtain ⟨h₁, h₂⟩ := (tubeUniform_dom_append U a x).mp hx
  let σ := tubeUniform_assoc n
  have hii : σ (σ.symm i) = i := σ.apply_symm_apply i
  rw [← hii]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (σ.symm i)
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (show (min γ 1).val ≤ (1 : Gamma M).val from min_le_right γ 1).trans
      (show (1 : Gamma M).val < _ from h₁).le
  · exact (show (min γ 1).val ≤ γ.val from min_le_left γ 1).trans (hγ _ h₂ j)

private def tubeUniform_family {n : ℕ} {W : Set (Fin l → VF M)}
    (P : MvPolynomial (Fin (n + n)) (VF M)) (hP : OverBase S P)
    (U : W → Set (Fin (n + n) → VF M))
    (hD : (S.C.base : Set M).Definable LRV (vfValues '' tubeUniform_dom U))
    (hc : ∀ a, IsClopen (U a))
    (hb : ∀ a, ∃ γ : Gamma M, ∀ x ∈ U a, ∀ i, γ.val ≤ vfValue (x i))
    (hz : ∀ a, ∀ x ∈ U a, MvPolynomial.eval x P ≠ 0) :
    ObjFam S W ((1 + n) + n) := by
  refine tubeUniform_objFam (tubeUniform_lift P) (tubeUniform_overBase_rename _ hP)
    (tubeUniform_dom U) hD ?_ (fun a ha => tubeUniform_dom_clopen U ⟨a, ha⟩ (hc _))
    (fun a ha => tubeUniform_dom_bounded U ⟨a, ha⟩ (hb _))
  intro x hx
  let a : W := ⟨Bounded.paramPart x, hx.choose⟩
  let y := x ∘ Fin.natAdd l
  have hxy : Fin.append a.val y = x := Fin.append_castAdd_natAdd
  rw [← hxy, tubeUniform_eval_rename, tubeUniform_lift_eval]
  exact hz a _ ((tubeUniform_dom_append U a y).mp (hxy ▸ hx)).2

private theorem tubeUniform_family_rep {n : ℕ} {W : Set (Fin l → VF M)}
    (P : MvPolynomial (Fin (n + n)) (VF M)) (hP : OverBase S P)
    (U : W → Set (Fin (n + n) → VF M))
    (hD : (S.C.base : Set M).Definable LRV (vfValues '' tubeUniform_dom U))
    (hc : ∀ a, IsClopen (U a))
    (hb : ∀ a, ∃ γ : Gamma M, ∀ x ∈ U a, ∀ i, γ.val ≤ vfValue (x i))
    (hz : ∀ a, ∀ x ∈ U a, MvPolynomial.eval x P ≠ 0)
    (a : W) (hd : ((ext0 S a.val).C.base : Set M).Definable LRV (vfValues '' U a)) :
    let T := ext0 S a.val
    let X := (tubeUniform_family P hP U hD hc hb hz).over a T Set.Subset.rfl
    ∃ F : IRep T n,
      (Submodule.Quotient.mk F : IFn T n) = innerIFn T n n
        (absPolyIFn S T (base_subset_ext0 S a.val) P hP (U a) hd (hc a) (hb a) (hz a)) ∧
      F.1 = (Quotient.mk _ (⟨[⟨n, X⟩], []⟩ : Bounded.Rep (M := M)
          (T.C.base : Set M) (1 + n)) : T.Fun (1 + n)) := by
  let T := ext0 S a.val
  let X := (tubeUniform_family P hP U hD hc hb hz).over a T Set.Subset.rfl
  obtain ⟨F, hv, hF⟩ := tubeUniform_productRep T P
    (fun d => base_subset_ext0 S a.val (hP d)) (U a) hd (hc a) (hb a) (hz a) X rfl
    (fun q => tubeUniform_dom_append U a q.1) (fun q hq => by
      change polyFiniteValue (MvPolynomial.rename (Fin.natAdd l) (tubeUniform_lift P))
        (Fin.append a.val q.1) = _
      simp only [polyFiniteValue, tubeUniform_eval_rename, tubeUniform_lift_eval])
  refine ⟨innerIRep T n n F, ?_, hF⟩
  change innerIFn T n n (Submodule.Quotient.mk F) = _
  rw [hv]
  rfl

private theorem tubeUniform_signed {n : ℕ} {W : Set (Fin l → VF M)} {a : W}
    {T : Setting M} {X Y : ObjFam S W ((1 + n) + n)}
    (haT : ((ext0 S a.val).C.base : Set M) ⊆ T.C.base)
    (F H : IRep T n)
    (hF : F.1 = (Quotient.mk _ (⟨[⟨n, X.over a T haT⟩], []⟩ :
      Bounded.Rep (M := M) (T.C.base : Set M) (1 + n)) : T.Fun (1 + n)))
    (hH : H.1 = (Quotient.mk _ (⟨[⟨n, Y.over a T haT⟩], []⟩ :
      Bounded.Rep (M := M) (T.C.base : Set M) (1 + n)) : T.Fun (1 + n))) :
    (⟨[⟨n, X⟩], [⟨n, Y⟩]⟩ : RepFam S W n).Presents a T haT
      ((Submodule.Quotient.mk F : IFn T n) - Submodule.Quotient.mk H) := by
  have hrep : (F - H).1 = (Quotient.mk _ ((⟨[⟨n, X⟩], [⟨n, Y⟩]⟩ : RepFam S W n).repAt
      a T haT) : T.Fun (1 + n)) := by
    change F.1 - H.1 = _
    rw [hF, hH]
    rfl
  have hInv : FirstInv T mmSet
      (Quotient.mk _ ((⟨[⟨n, X⟩], [⟨n, Y⟩]⟩ : RepFam S W n).repAt a T haT)) :=
    hrep ▸ (F - H).2
  exact ⟨hInv, (congrArg Submodule.Quotient.mk (Subtype.ext hrep.symm)).trans
    (Submodule.Quotient.mk_sub _)⟩

end Uniform

namespace PolyTube

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : Setting M} {n : ℕ} {G : MvPolynomial (Fin n) (VF M)}

private def tubeUniform_U (R : PolyTube S G) (s : Bool) (a : Radii M) :
    Set (Fin (n + n) → VF M) :=
  if s then R.tubeJointPos {z | InBox (a.val 1) z} (a.val 0)
  else R.tubeJointNeg {z | InBox (a.val 1) z} (a.val 0)

private theorem tubeUniform_U_def (R : PolyTube S G) (s : Bool) (a : Radii M) :
    ((ext0 S a.val).C.base : Set M).Definable LRV (vfValues '' R.tubeUniform_U s a) := by
  let T := ext0 S a.val
  have hBox := tubeBox_definable (n := n) T (a.val 1) (coord_mem_ext0 (S := S) a.val 1)
  have hc := coord_mem_ext0 (S := S) a.val 0
  have hST := base_subset_ext0 S a.val
  cases s
  · exact R.tubeJointNeg_def T hST _ hBox _ hc
  · exact R.tubeJointPos_def T hST _ hBox _ hc

private theorem tubeUniform_U_clopen (R : PolyTube S G) (s : Bool) (a : Radii M) :
    IsClopen (R.tubeUniform_U s a) := by
  have hBox := tubeBox_clopen (n := n) (a.val 1) a.property.2
  cases s
  · exact R.tubeJointNeg_clopen _ hBox _ a.property.1
  · exact R.tubeJointPos_clopen _ hBox _ a.property.1

private theorem tubeUniform_U_bounded (R : PolyTube S G) (s : Bool) (a : Radii M) :
    ∃ γ : Gamma M, ∀ x ∈ R.tubeUniform_U s a, ∀ i, γ.val ≤ vfValue (x i) := by
  obtain ⟨γ, hγ⟩ := R.tubeJoint_bounded {z | InBox (a.val 1) z}
    (box_bounded_renorm (a.val 1) a.property.2) (a.val 0) a.property.1
  refine ⟨γ, fun x hx => hγ x ?_⟩
  cases s
  · exact Or.inr hx
  · exact Or.inl hx

private theorem tubeUniform_U_nonzero (R : PolyTube S G) (s : Bool) (a : Radii M) :
    ∀ x ∈ R.tubeUniform_U s a, MvPolynomial.eval x (jointPoly G) ≠ 0 := by
  cases s
  · exact R.tubeJointNeg_nonzero _ _
  · exact R.tubeJointPos_nonzero _ _

private theorem tubeUniform_D_def (R : PolyTube S G) (s : Bool) :
    (S.C.base : Set M).Definable LRV (vfValues '' tubeUniform_dom (R.tubeUniform_U s)) := by
  let J := Fin (2 + ((1 + n) + n))
  let abc : Fin 2 → J := Fin.castAdd ((1 + n) + n)
  let d : J := Fin.natAdd 2 (tubeUniform_assoc n (Fin.castAdd (n + n) 0))
  let z : Fin n → J := Fin.natAdd 2 ∘ tubeUniform_assoc n ∘ Fin.natAdd 1 ∘ Fin.castAdd n
  let x : Fin n → J := Fin.natAdd 2 ∘ tubeUniform_assoc n ∘ Fin.natAdd 1 ∘ Fin.natAdd n
  let dom := SpecialTransformations.Section8.vfRawUniverse (M := M) (2 + ((1 + n) + n))
  let rad := (fun w : J → M => w ∘ abc) ⁻¹' (vfValues '' Radii M)
  let omega := {w : J → M | ¬ iLe (iRv (w d)) (iRv (1 : VF M).val)}
  let box := {w : J → M | ∀ i, iLe (iRv (w (abc 1))) (iRv (w (z i)))}
  let A := tubeRawBall (M := M) (fun i w => w (z i)) (fun i w => w (x i)) (fun w => w (abc 0))
  let H := R.tubeRawHit z x (fun w => w (abc 0))
  have hd : (S.C.base : Set M).Definable LRV dom :=
    SpecialTransformations.Section8.vfRawUniverse_definable _ _
  have hr : (S.C.base : Set M).Definable LRV rad := (radii_definable S).preimage_comp abc
  have ho : (S.C.base : Set M).Definable LRV omega :=
    (rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV))
      (rv_scalarCode_definable (LRV.definableFun_const _ S.one_mem_base))).compl
  have hb : (S.C.base : Set M).Definable LRV box := by
    have hh := Set.definable_iInter_of_finite (L := LRV) (A := (S.C.base : Set M)) (f := fun i : Fin n =>
      {w : J → M | iLe (iRv (w (abc 1))) (iRv (w (z i)))})
      (fun i => rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV))
        (rv_scalarCode_definable (Set.DefinableFun.proj LRV)))
    simpa only [box, Set.iInter_ofPred] using hh
  have hA : (S.C.base : Set M).Definable LRV A := tubeRawBall_def S _ _ _
    (fun _ => Set.DefinableFun.proj LRV) (fun _ => Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV)
  have hH : (S.C.base : Set M).Definable LRV H := R.tubeRawHit_def S Set.Subset.rfl z x _
    (Set.DefinableFun.proj LRV)
  have hh (q : J → VF M) :
      q ∈ tubeUniform_dom (R.tubeUniform_U s) ↔ vfValues q ∈ rad ∩ omega ∩ box ∩
        (if s then A \ H else H \ A) := by
    let p := q ∘ Fin.natAdd 2
    have ha : vfValues q ∈ rad ↔ Bounded.paramPart q ∈ Radii M := by
      constructor
      · rintro ⟨a, ha, he⟩
        have hab : a = Bounded.paramPart q := vfValues_injective he
        exact hab ▸ ha
      · intro hq
        exact ⟨Bounded.paramPart q, hq, rfl⟩
    have hω : vfValues q ∈ omega ↔
        (p ∘ tubeUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet := by
      rw [mem_mmSet_iff_v, ← map_one (Valued.v (R := VF M))]
      exact (v_lt_iff_not_iLe _ _).symm
    have hbox : vfValues q ∈ box ↔ InBox (q (abc 1)) (tubeUniform_point p ∘ Fin.castAdd n) :=
      forall_congr' fun _ => (v_le_iff_iLe _ _).symm
    have hab : vfValues q ∈ A ↔ tubeUniform_point p ∈ tubeJointA (q (abc 0)) :=
      tubeRawBall_iff (fun _ => rfl) (fun _ => rfl) rfl
    have hhit : vfValues q ∈ H ↔ tubeUniform_point p ∈ R.tubeJointH (q (abc 0)) :=
      R.tubeRawHit_iff (z := z) (x := x) (w := vfValues q) (c := fun w => w (abc 0))
        (fun _ => rfl) (fun _ => rfl) rfl
    let Q := tubeUniform_point p ∈ tubeJointA (q (abc 0))
    let K := tubeUniform_point p ∈ R.tubeJointH (q (abc 0))
    let B := InBox (q (abc 1)) (tubeUniform_point p ∘ Fin.castAdd n)
    let O := (p ∘ tubeUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet
    let C := Bounded.paramPart q ∈ Radii M
    have hD : q ∈ tubeUniform_dom (R.tubeUniform_U s) ↔
        ∃ _ : C, O ∧ B ∧ (if s then Q ∧ ¬ K else K ∧ ¬ Q) := by
      cases s <;> rfl
    rw [hD]
    simp only [Set.mem_inter_iff, ha, hω, hbox]
    change (∃ _ : C, O ∧ B ∧ (if s then Q ∧ ¬ K else K ∧ ¬ Q)) ↔
      ((C ∧ O) ∧ B) ∧ vfValues q ∈ (if s then A \ H else H \ A)
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_sdiff, hab, hhit] <;>
      change (∃ _ : C, O ∧ B ∧ _) ↔ ((C ∧ O) ∧ B) ∧ _ <;> tauto
  have hgeom : (S.C.base : Set M).Definable LRV
      (dom ∩ (rad ∩ omega ∩ box ∩ (if s then A \ H else H \ A))) :=
    hd.inter (((hr.inter ho).inter hb).inter (by cases s; exact hH.inter hA.compl; exact hA.inter hH.compl))
  convert hgeom using 1
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨fun i => (q i).property, (hh q).mp hq⟩
  · rintro ⟨hw, hq⟩
    let q : J → VF M := fun i => ⟨w i, hw i⟩
    exact ⟨q, (hh q).mpr hq, rfl⟩


/-- Uniformity for the renormalization of |G| along Z(G). -/
theorem uniform (R : PolyTube S G) (hG : OverBase S G) : (R.pieces hG).toDist.Uniform := by
  let P := jointPoly G
  let hP := jointPoly_overBase hG
  let X (s : Bool) := tubeUniform_family P hP (R.tubeUniform_U s) (R.tubeUniform_D_def s)
    (R.tubeUniform_U_clopen s) (R.tubeUniform_U_bounded s) (R.tubeUniform_U_nonzero s)
  refine ⟨⟨[⟨n, X true⟩], [⟨n, X false⟩]⟩, fun c e hc he => ?_⟩
  let a : Radii M := ⟨pt2 c e, hc, he⟩
  let T := sce S c e
  have spec (s : Bool) := tubeUniform_family_rep P hP (R.tubeUniform_U s) (R.tubeUniform_D_def s)
    (R.tubeUniform_U_clopen s) (R.tubeUniform_U_bounded s) (R.tubeUniform_U_nonzero s) a
    (R.tubeUniform_U_def s a)
  obtain ⟨F, hF, hFX⟩ := spec true
  obtain ⟨H, hH, hHY⟩ := spec false
  have h := tubeUniform_signed (a := a) (T := T) (X := X true) (Y := X false)
    Set.Subset.rfl F H hFX hHY
  rw [hF, hH, ← map_sub] at h
  exact (R.fam_eq_joint_inner hG c e hc he).symm ▸ h

end PolyTube

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.PolyTube.approach
#print axioms FourierSection5.Bdd.PolyTube.test_cutoff
#print axioms FourierSection5.Bdd.PolyTube.pieces
#print axioms FourierSection5.Bdd.PolyTube.val_pieces
#print axioms FourierSection5.Bdd.PolyTube.funct_indicator
#print axioms FourierSection5.Bdd.PolyTube.agree
#print axioms FourierSection5.Bdd.PolyTube.agree_of_values
#print axioms FourierSection5.Bdd.PolyTube.uniform
