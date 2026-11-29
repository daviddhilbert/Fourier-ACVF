import FourierSection2.BaseChange

/-!
# `fn(VFⁿ⁺¹, KRC)` is a `KRC`-module, and the integral is `KRC`-linear

The value of a function at `x` lies in `KRC_x`, and `c ∈ KRC` acts through the base change
`KRC → KRC_x` (`Setting.toPoint`): `(c • f)(x) = c_x · f(x)`. That `c • f` is again a function
is proved on generators. A positive class `[V]` of degree `p + 1` over `S` acts on
representatives by the left product `V · F`, whose value is `[V] · F(x)` (upstream
`presentation_left_product_row_class`) and whose integral is `[V] · ∫ F`
(`integralKRC_leftProduct`). The elements `[V] √u⁻⁽ᵖ⁺¹⁾` generate `KRC` as a ring
(`subring_eq_top`): `𝐪⁻¹ = [𝔐] √u⁻¹`, `𝐪 = [𝒪] √u⁻¹`, a class of degree `0` times `𝐪` is a sum of
classes of degree `1`, the normalized `√u` is `𝐪`, and `ū⁻¹ = 𝐪⁻²`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M) {n : ℕ}

/-! ### Generation of `KRC` -/

/-- `coeff : N → KRC`. -/
abbrev kcoeff : S.NormalizedRing →+* S.KRC := KRCRing.coeff S.NormalizedRing (S.normalize S.o0) (S.normalize S.c0)

/-- `ū = ō₀ c̄₀ ∈ N`. -/
abbrev ku : S.NormalizedRing := KRCRing.u S.NormalizedRing (S.normalize S.o0) (S.normalize S.c0)

/-- The normalized `√u`. -/
abbrev ks : S.KRC := KRCRing.s S.NormalizedRing (S.normalize S.o0) (S.normalize S.c0)

/-- `T₀ = N[ū⁻¹]`. -/
abbrev kT0 := KRCRing.T0 S.NormalizedRing (S.normalize S.o0) (S.normalize S.c0)

theorem ku_eq : S.ku = S.normalize S.c0 := by
  rw [ku, KRCRing.u, normalize_o0, one_mul]

theorem ks_sq : S.ks ^ 2 = S.kcoeff (S.normalize S.c0) :=
  (KRCRing.s_sq S.NormalizedRing (S.normalize S.o0) (S.normalize S.c0)).trans (congrArg S.kcoeff S.ku_eq)

/-- The normalized `√u` is `𝐪`. -/
theorem s_eq_q : S.ks = S.q := by
  show _ = KRCRing.ofDegree _ _ _ 1 _
  rw [KRCRing.ofDegree, ← ks_sq, pow_one, pow_two, mul_assoc, KRCRing.s_mul_sInv, mul_one]

theorem coeff_u_mul_qInv_sq : S.kcoeff S.ku * S.qInv ^ 2 = 1 := by
  have h : S.kcoeff S.ku = S.ks ^ 2 := (KRCRing.s_sq _ _ _).symm
  rw [h, s_eq_q, ← mul_pow, S.q_mul_qInv, one_pow]

section Generation

variable (R : Subring S.KRC) (hR : ∀ (p : ℕ) (a : S.RVClasses (p+1)), S.krcOf (p+1) a ∈ R)
include hR

theorem gen_qInv : S.qInv ∈ R := by rw [← krcOf_o0]; exact hR 0 _

theorem gen_q : S.q ∈ R := by rw [← krcOf_c0]; exact R.add_mem (hR 0 _) (hR 0 _)

theorem gen_krcOf_zero (a : S.RVClasses 0) : S.krcOf 0 a ∈ R := by
  have e : S.krcOf 0 a = (S.krcOf (0+1) (GradedMonoid.GMul.mul a (S.rvClass (HK.gammaCone S.hc S.C S.Ξ S.hΞ))) +
      S.krcOf (0+1) (GradedMonoid.GMul.mul a (S.rvClass S.unitsObject))) * S.qInv := by
    rw [← krcOf_mul, ← krcOf_mul, ← mul_add, krcOf_c0, mul_assoc, S.q_mul_qInv, mul_one]
  rw [e]
  exact R.mul_mem (R.add_mem (hR 0 _) (hR 0 _)) (S.gen_qInv R hR)

theorem gen_krcOf (d : ℕ) (a : S.RVClasses d) : S.krcOf d a ∈ R := by
  cases d with
  | zero => exact S.gen_krcOf_zero R hR a
  | succ p => exact hR p a

theorem gen_coeffOf (d : ℕ) (a : S.RVClasses d) : S.kcoeff (S.normalize (DirectSum.of S.RVClasses d a)) ∈ R := by
  have e : S.kcoeff (S.normalize (DirectSum.of S.RVClasses d a)) = S.krcOf d a * S.q ^ d := by
    rw [krcOf, KRCRing.ofDegree, ← s_eq_q, mul_assoc, ← mul_pow, KRCRing.sInv_mul_s, one_pow, mul_one]
  rw [e]
  exact R.mul_mem (S.gen_krcOf R hR d a) (R.pow_mem (S.gen_q R hR) d)

theorem gen_coeffNorm (x : S.RVSemiring) : S.kcoeff (S.normalize x) ∈ R := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; exact R.zero_mem
  | of d a => exact S.gen_coeffOf R hR d a
  | add x y hx hy => rw [map_add, map_add]; exact R.add_mem hx hy

theorem gen_coeff (m : S.NormalizedRing) : S.kcoeff m ∈ R := by
  obtain ⟨r, rfl⟩ := HK.normalized_gamma_ring_projection_surjective S.hc S.C S.Ξ S.hΞ m
  obtain ⟨x, y, rfl⟩ := semiringGroupification_exists_difference r
  rw [map_sub, map_sub]
  exact R.sub_mem (S.gen_coeffNorm R hR x) (S.gen_coeffNorm R hR y)

theorem gen_T0 (t : S.kT0) : algebraMap S.kT0 S.KRC t ∈ R := by
  obtain ⟨⟨m, ⟨_, ⟨j, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers S.ku) t
  let w : Submonoid.powers S.ku := ⟨S.ku ^ j, j, rfl⟩
  show algebraMap S.kT0 S.KRC (IsLocalization.mk' S.kT0 m w) ∈ R
  have hspec := IsLocalization.mk'_spec S.kT0 m w
  have hmap := congrArg (algebraMap S.kT0 S.KRC) hspec
  rw [map_mul] at hmap
  have hu : S.kcoeff (S.ku ^ j) * S.qInv ^ (2 * j) = 1 := by
    rw [map_pow, pow_mul, ← mul_pow, coeff_u_mul_qInv_sq, one_pow]
  have e : algebraMap S.kT0 S.KRC (IsLocalization.mk' S.kT0 m w) =
      S.kcoeff m * S.qInv ^ (2 * j) := by
    have h2 : S.kcoeff (S.ku ^ j) = algebraMap S.kT0 S.KRC (algebraMap S.NormalizedRing S.kT0 (S.ku ^ j)) := rfl
    have h3 : S.kcoeff m = algebraMap S.kT0 S.KRC (algebraMap S.NormalizedRing S.kT0 m) := rfl
    rw [← mul_one (algebraMap S.kT0 S.KRC _), ← hu, ← mul_assoc, h2, h3, ← hmap]
  rw [e]
  exact R.mul_mem (S.gen_coeff R hR m) (R.pow_mem (S.gen_qInv R hR) _)

/-- **The elements `x √u⁻⁽ᵖ⁺¹⁾` generate `KRC`.** A subring of `KRC` containing every
`krcOf (p+1) a` is everything. -/
theorem subring_eq_top : R = ⊤ := by
  have hs : S.ks ∈ R := by rw [s_eq_q]; exact S.gen_q R hR
  rw [eq_top_iff]
  rintro z -
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a => exact S.gen_T0 R hR a
    | add p r hp hr => rw [map_add]; exact R.add_mem hp hr
    | monomial j a _ =>
      rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact R.mul_mem (S.gen_T0 R hR a) (R.pow_mem hs _)

end Generation

/-! ### Multiplication of representatives by positive classes -/

/-- **The value of a left product** in `KRC_x`. -/
theorem krcValue_leftProduct {p k : ℕ} (V : GammaVolumeObjects S.base S.codes p) (F : S.Rep n k)
    (x : Fin (n+1) → VFType (M := M)) :
    S.krcValue (F.leftProduct S.hc S.C S.Ξ S.hΞ V) x =
      S.toPoint x (S.krcOf (p+1) (S.rvClass ⟨V.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr V.property⟩)) *
        S.krcValue F x := by
  have h := S.rowValue_leftProduct x V F
  rw [krcExt_krcOf, classExt_rvClass]
  simp only [krcValue, krcOf]
  rw [h, map_mul, KRCRing.ofDegree_mul]
  rfl

namespace FRep

variable {S}

/-- `[V] · P` for a positive coefficient `V` over `S`. -/
def coefMul {p : ℕ} (V : GammaVolumeObjects S.base S.codes p) (P : S.FRep n) : S.FRep n :=
  ⟨P.pos.map (fun F => ⟨(p+1)+F.1, F.2.leftProduct S.hc S.C S.Ξ S.hΞ V⟩),
    P.neg.map (fun F => ⟨(p+1)+F.1, F.2.leftProduct S.hc S.C S.Ξ S.hΞ V⟩)⟩

theorem value_coefMul {p : ℕ} (V : GammaVolumeObjects S.base S.codes p) (P : S.FRep n)
    (x : Fin (n+1) → VFType (M := M)) :
    (coefMul V P).value x =
      S.toPoint x (S.krcOf (p+1) (S.rvClass ⟨V.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr V.property⟩)) *
        P.value x := by
  simp only [value, coefMul, listValue, List.map_map, Function.comp_def, krcValue_leftProduct,
    mul_sub, List.sum_map_mul_left]

theorem integral_coefMul {p : ℕ} (V : GammaVolumeObjects S.base S.codes p) (P : S.FRep n) :
    (coefMul V P).integral =
      S.krcOf (p+1) (S.rvClass ⟨V.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr V.property⟩) *
        P.integral := by
  simp only [integral, coefMul, listIntegral, List.map_map, Function.comp_def, integralKRC_leftProduct,
    mul_sub, List.sum_map_mul_left]

end FRep

/-! ### The action of `KRC` -/

/-- `c ∈ KRC` acts on `fn(VFⁿ⁺¹, KRC)` with a linear integral. -/
def IsMult (n : ℕ) (c : S.KRC) : Prop := ∀ f : S.Fn n, ∃ g : S.Fn n,
    (∀ x, g.value x = S.toPoint x c * f.value x) ∧ g.integral = c * f.integral

theorem isMult_add {c d : S.KRC} (hc : S.IsMult n c) (hd : S.IsMult n d) : S.IsMult n (c + d) := by
  intro f
  obtain ⟨g, hg, hgi⟩ := hc f
  obtain ⟨g', hg', hgi'⟩ := hd f
  refine ⟨g + g', fun x => ?_, ?_⟩
  · rw [Fn.value_add, hg, hg', map_add, add_mul]
  · rw [Fn.integral_add, hgi, hgi', add_mul]

theorem isMult_mul {c d : S.KRC} (hc : S.IsMult n c) (hd : S.IsMult n d) : S.IsMult n (c * d) := by
  intro f
  obtain ⟨g, hg, hgi⟩ := hd f
  obtain ⟨g', hg', hgi'⟩ := hc g
  refine ⟨g', fun x => ?_, ?_⟩
  · rw [hg', hg, map_mul, mul_assoc]
  · rw [hgi', hgi, mul_assoc]

theorem isMult_one : S.IsMult n 1 := fun f => ⟨f, fun x => by rw [map_one, one_mul], by rw [one_mul]⟩

theorem isMult_zero : S.IsMult n 0 := fun f => ⟨0, fun x => by rw [Fn.value_zero, map_zero, zero_mul],
  by rw [zero_mul]; exact FRep.integral_zero⟩

theorem isMult_neg {c : S.KRC} (hc : S.IsMult n c) : S.IsMult n (-c) := by
  intro f
  obtain ⟨g, hg, hgi⟩ := hc f
  refine ⟨-g, fun x => by rw [Fn.value_neg, hg, map_neg, neg_mul], ?_⟩
  have h0 := Fn.integral_add g (-g)
  rw [add_neg_cancel] at h0
  have hz : (0 : S.Fn n).integral = 0 := FRep.integral_zero
  rw [hz] at h0
  rw [neg_mul, ← hgi]
  linear_combination -h0

/-- The elements of `KRC` that act on `fn(VFⁿ⁺¹, KRC)` with a linear integral, a subring. -/
def multipliers (n : ℕ) : Subring S.KRC where
  carrier := {c | S.IsMult n c}
  one_mem' := S.isMult_one
  mul_mem' := S.isMult_mul
  add_mem' := S.isMult_add
  zero_mem' := S.isMult_zero
  neg_mem' := S.isMult_neg

theorem isMult_all (n : ℕ) (c : S.KRC) : S.IsMult n c := by
  have h : S.multipliers n = ⊤ := by
    apply S.subring_eq_top
    intro p a
    obtain ⟨U, rfl⟩ := HK.gammaNamedRVClass_surjective S.hc S.C S.Ξ S.hΞ (p+1) a
    let V : GammaVolumeObjects S.base S.codes p := ⟨U.val, (HK.RVVolumeObject.Gamma.positive_iff _).mp U.property⟩
    intro f
    induction f using Quotient.inductionOn with
    | h P => exact ⟨⟦FRep.coefMul V P⟧, fun x => FRep.value_coefMul V P x, FRep.integral_coefMul V P⟩
  have hc : c ∈ S.multipliers n := by rw [h]; trivial
  exact hc

namespace Fn

variable {S}

/-- **`c • f`**, `(c • f)(x) = c_x · f(x)`. -/
instance : SMul S.KRC (S.Fn n) := ⟨fun c f => Classical.choose (S.isMult_all n c f)⟩

theorem value_smul (c : S.KRC) (f : S.Fn n) (x : Fin (n+1) → VFType (M := M)) :
    (c • f).value x = S.toPoint x c * f.value x :=
  (Classical.choose_spec (S.isMult_all n c f)).1 x

/-- **The integral is `KRC`-linear.** -/
theorem integral_smul (c : S.KRC) (f : S.Fn n) : (c • f).integral = c * f.integral :=
  (Classical.choose_spec (S.isMult_all n c f)).2

protected theorem one_smul' (f : S.Fn n) : (1 : S.KRC) • f = f :=
  Fn.ext fun x => by rw [value_smul, map_one, one_mul]

protected theorem mul_smul' (c d : S.KRC) (f : S.Fn n) : (c * d) • f = c • d • f :=
  Fn.ext fun x => by rw [value_smul, value_smul, value_smul, map_mul, mul_assoc]

protected theorem smul_zero' (c : S.KRC) : c • (0 : S.Fn n) = 0 :=
  Fn.ext fun x => by rw [value_smul, value_zero, mul_zero]

protected theorem smul_add' (c : S.KRC) (f g : S.Fn n) : c • (f + g) = c • f + c • g :=
  Fn.ext fun x => by rw [value_smul, value_add, value_add, value_smul, value_smul, mul_add]

protected theorem add_smul' (c d : S.KRC) (f : S.Fn n) : (c + d) • f = c • f + d • f :=
  Fn.ext fun x => by rw [value_smul, value_add, value_smul, value_smul, map_add, add_mul]

protected theorem zero_smul' (f : S.Fn n) : (0 : S.KRC) • f = 0 :=
  Fn.ext fun x => by rw [value_smul, value_zero, map_zero, zero_mul]

/-- **`fn(VFⁿ⁺¹, KRC)` is a `KRC`-module.** -/
instance : Module S.KRC (S.Fn n) where
  one_smul := Fn.one_smul'
  mul_smul := Fn.mul_smul'
  smul_zero := Fn.smul_zero'
  smul_add := Fn.smul_add'
  add_smul := Fn.add_smul'
  zero_smul := Fn.zero_smul'

/-- The integral as a `KRC`-linear map. -/
def integralLinear : S.Fn n →ₗ[S.KRC] S.KRC where
  toFun := integral
  map_add' := integral_add
  map_smul' := integral_smul

end Fn

end Setting

end FourierSection2
