import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The bounded coefficient ring: the algebra

`KRC` is to be the zeroth graded piece of `K[√u⁻¹]`, where
`K = K μ_Γ VF^⋄[*]` is graded by the number of `VF`-coordinates and `u = 𝐜₀ 𝐨₀` has degree `2`.
Let `A = K[t, t⁻¹] / (t² - u)`, graded with `t = √u` of degree `1`. Since `t` is a homogeneous
unit of degree `1`, `A = A₀[t, t⁻¹]`, so the zeroth graded piece `A₀` is `A / (t - 1)`, that is,
`K / (u - 1)`. An element `x √u⁻ᵏ` with `x` of degree `k` is the class of `x`.

This file is the ring theory used for that description; nothing here depends on valued fields.

* `Dehom u = R ⧸ (u - 1)`, with `Dehom.lift` (a ring map sending `u` to `1` factors).
* `TwistRing a = (R[a⁻¹])[w] / (w² - a⁻¹)`: a ring with a unit `w` such that `w² a = 1`
  (`TwistRing.w_sq_mul`). It is nontrivial when `a` is not nilpotent (`TwistRing.nontrivial`).
  A degree-blind ring map `F` with `F u = a` becomes, after multiplying degree `k` by `wᵏ`, a ring
  map sending `u` to `1`; this is how `KRC^⋄ ≠ 0` is deduced from `¬ IsNilpotent a`.
-/

noncomputable section

open Polynomial

namespace FourierSection2.Bounded

variable {R : Type*} [CommRing R]

/-- **The dehomogenization** `R ⧸ (u - 1)`. -/
abbrev Dehom (u : R) := R ⧸ Ideal.span {u - 1}

/-- The quotient map `R → R ⧸ (u - 1)`. -/
def dehom (u : R) : R →+* Dehom u := Ideal.Quotient.mk _

theorem dehom_surjective (u : R) : Function.Surjective (dehom u) := Ideal.Quotient.mk_surjective

theorem dehom_u (u : R) : dehom u u = 1 := by
  have h : dehom u (u - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h

/-- A ring map sending `u` to `1` factors through `R ⧸ (u - 1)`. -/
def Dehom.lift (u : R) {A : Type*} [CommRing A] (f : R →+* A) (hf : f u = 1) : Dehom u →+* A :=
  Ideal.Quotient.lift _ f (fun x hx => by
    have hle : Ideal.span {u - 1} ≤ RingHom.ker f := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, hf,
        map_one, sub_self]
    exact hle hx)

@[simp] theorem Dehom.lift_dehom (u : R) {A : Type*} [CommRing A] (f : R →+* A) (hf : f u = 1)
    (x : R) : Dehom.lift u f hf (dehom u x) = f x := rfl

/-- `R ⧸ (u - 1)` is nontrivial as soon as some ring map out of `R` sends `u` to `1` in a
nontrivial ring. -/
theorem Dehom.nontrivial_of_lift (u : R) {A : Type*} [CommRing A] [Nontrivial A] (f : R →+* A)
    (hf : f u = 1) : Nontrivial (Dehom u) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have := congrArg (Dehom.lift u f hf) h
  rw [map_zero, map_one] at this
  exact zero_ne_one this

/-! ### The twist ring -/

variable (a : R)

/-- `R[a⁻¹]`. -/
abbrev TwistBase := Localization.Away a

/-- The inverse of `a` in `R[a⁻¹]`. -/
def aInv : TwistBase a := IsLocalization.Away.invSelf a

theorem aInv_mul : algebraMap R (TwistBase a) a * aInv a = 1 :=
  IsLocalization.Away.mul_invSelf a

/-- The polynomial `X² - a⁻¹`. -/
def twistPoly : Polynomial (TwistBase a) := X ^ 2 - C (aInv a)

theorem twistPoly_monic : (twistPoly a).Monic := monic_X_pow_sub_C _ (by norm_num)

/-- **The twist ring** `R[a⁻¹][w] / (w² - a⁻¹)`. -/
abbrev TwistRing := AdjoinRoot (twistPoly a)

/-- The canonical ring map `R → TwistRing a`. -/
def twistOf : R →+* TwistRing a :=
  (algebraMap (TwistBase a) (TwistRing a)).comp (algebraMap R (TwistBase a))

/-- The root `w`, with `w² = a⁻¹`. -/
def TwistRing.w : TwistRing a := AdjoinRoot.root (twistPoly a)

theorem TwistRing.w_sq : TwistRing.w a ^ 2 = algebraMap (TwistBase a) (TwistRing a) (aInv a) := by
  have h : (aeval (TwistRing.w a)) (twistPoly a) = 0 := by
    rw [TwistRing.w, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [twistPoly, map_sub, map_pow, aeval_X, aeval_C] at h
  rw [sub_eq_zero] at h
  exact h

/-- `w² a = 1`. -/
theorem TwistRing.w_sq_mul : TwistRing.w a ^ 2 * twistOf a a = 1 := by
  rw [TwistRing.w_sq, twistOf, RingHom.comp_apply, ← map_mul, mul_comm, aInv_mul, map_one]

theorem TwistRing.w_isUnit : IsUnit (TwistRing.w a) := by
  have h : IsUnit (TwistRing.w a ^ 2) :=
    IsUnit.of_mul_eq_one _ (TwistRing.w_sq_mul a)
  rw [pow_two] at h
  exact isUnit_of_mul_isUnit_left h

/-- `R[a⁻¹]` is nontrivial when `a` is not nilpotent. -/
theorem twistBase_nontrivial (ha : ¬ IsNilpotent a) : Nontrivial (TwistBase a) := by
  rw [← not_subsingleton_iff_nontrivial, IsLocalization.subsingleton_iff (M := Submonoid.powers a)]
  rintro ⟨n, hn⟩
  exact ha ⟨n, hn⟩

/-- **The twist ring is nontrivial when `a` is not nilpotent**: it is free of rank `2` over the
nontrivial ring `R[a⁻¹]` (power basis `1, w`). -/
theorem TwistRing.nontrivial (ha : ¬ IsNilpotent a) : Nontrivial (TwistRing a) := by
  have := twistBase_nontrivial a ha
  let pb := AdjoinRoot.powerBasis' (twistPoly_monic a)
  have hdim : pb.dim = 2 := by
    simp only [pb, AdjoinRoot.powerBasis', twistPoly]
    exact natDegree_X_pow_sub_C
  have hi : 0 < pb.dim := by rw [hdim]; norm_num
  exact ⟨⟨0, pb.basis ⟨0, hi⟩, fun h => pb.basis.ne_zero _ h.symm⟩⟩

end FourierSection2.Bounded
