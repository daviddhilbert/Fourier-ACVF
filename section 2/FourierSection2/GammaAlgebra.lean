import FourierSection2.GammaProducts

/-!
# `fn(VFⁿ⁺¹ × Γˡ, KRC)` is a commutative `KRC`-algebra

The unit is `ofFn 1`, and `c ∈ KRC` acts by multiplication with the function `ofFn (c • 1)`:
`(c • F)(x, γ) = c_{x,γ} · F(x, γ)`, where `c_{x,γ}` is the image of `c` in `KRC_{S⟨γ⟩⟨x⟩}`
(`GFun.value_smul`). All laws are checked on values.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M)

/-- `S ≤ S⟨γ⟩⟨x⟩`. -/
theorem le_gammaPoint {l p : ℕ} (γ : Fin l → Values.Gamma (M := M)) (x : Fin p → VFType (M := M)) :
    S.Le ((S.extendGamma γ).extendVF x) :=
  Le.trans' (S.le_extendGamma γ) ((S.extendGamma γ).le_extendVF x)

/-- The image of `c ∈ KRC` in `KRC_{S⟨γ⟩⟨x⟩}`. -/
abbrev toGammaPoint {l p : ℕ} (γ : Fin l → Values.Gamma (M := M)) (x : Fin p → VFType (M := M)) :
    S.KRC →+* ((S.extendGamma γ).extendVF x).KRC :=
  krcExt (S.le_gammaPoint γ x)

variable {S} {n l : ℕ}

namespace GFun

instance : One (S.GFun n l) := ⟨ofFn 1⟩

theorem value_one (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    (1 : S.GFun n l).value x γ = 1 := by
  show (ofFn (l := l) (1 : S.Fn n)).value x γ = 1
  rw [value_ofFn, Fn.value_one, map_one]

instance : SMul S.KRC (S.GFun n l) := ⟨fun c F => ofFn (c • (1 : S.Fn n)) * F⟩

/-- **`(c • F)(x, γ) = c_{x,γ} · F(x, γ)`.** -/
theorem value_smul (c : S.KRC) (F : S.GFun n l) (x : Fin (n+1) → VFType (M := M))
    (γ : Fin l → Values.Gamma (M := M)) :
    (c • F).value x γ = S.toGammaPoint γ x c * F.value x γ := by
  show (ofFn (l := l) (c • (1 : S.Fn n)) * F).value x γ = _
  rw [value_mul, value_ofFn, Fn.value_smul, Fn.value_one, mul_one, toPoint,
    krcExt_krcExt (S.le_extendVF x) (S.extendVF_le_extendGamma_extendVF γ x) (S.le_gammaPoint γ x)]

protected theorem one_smul' (f : S.GFun n l) : (1 : S.KRC) • f = f :=
  ext fun x γ => by rw [value_smul, map_one, one_mul]

protected theorem mul_smul' (c d : S.KRC) (f : S.GFun n l) : (c * d) • f = c • d • f :=
  ext fun x γ => by rw [value_smul, value_smul, value_smul, map_mul, mul_assoc]

protected theorem smul_zero' (c : S.KRC) : c • (0 : S.GFun n l) = 0 :=
  ext fun x γ => by rw [value_smul, value_zero, mul_zero]

protected theorem smul_add' (c : S.KRC) (f g : S.GFun n l) : c • (f + g) = c • f + c • g :=
  ext fun x γ => by rw [value_smul, value_add, value_add, value_smul, value_smul, mul_add]

protected theorem add_smul' (c d : S.KRC) (f : S.GFun n l) : (c + d) • f = c • f + d • f :=
  ext fun x γ => by rw [value_smul, value_add, value_smul, value_smul, map_add, add_mul]

protected theorem zero_smul' (f : S.GFun n l) : (0 : S.KRC) • f = 0 :=
  ext fun x γ => by rw [value_smul, value_zero, map_zero, zero_mul]

/-- **`fn(VFⁿ⁺¹ × Γˡ, KRC)` is a `KRC`-module.** -/
instance : Module S.KRC (S.GFun n l) where
  one_smul := GFun.one_smul'
  mul_smul := GFun.mul_smul'
  smul_zero := GFun.smul_zero'
  smul_add := GFun.smul_add'
  add_smul := GFun.add_smul'
  zero_smul := GFun.zero_smul'

protected theorem mul_assoc' (f g h : S.GFun n l) : f * g * h = f * (g * h) :=
  ext fun x γ => by rw [value_mul, value_mul, value_mul, value_mul, mul_assoc]

protected theorem mul_comm' (f g : S.GFun n l) : f * g = g * f :=
  ext fun x γ => by rw [value_mul, value_mul, mul_comm]

protected theorem one_mul' (f : S.GFun n l) : 1 * f = f :=
  ext fun x γ => by rw [value_mul, value_one, one_mul]

protected theorem mul_one' (f : S.GFun n l) : f * 1 = f :=
  ext fun x γ => by rw [value_mul, value_one, mul_one]

protected theorem left_distrib' (f g h : S.GFun n l) : f * (g + h) = f * g + f * h :=
  ext fun x γ => by rw [value_mul, value_add, value_add, value_mul, value_mul, mul_add]

protected theorem right_distrib' (f g h : S.GFun n l) : (f + g) * h = f * h + g * h :=
  ext fun x γ => by rw [value_mul, value_add, value_add, value_mul, value_mul, add_mul]

protected theorem zero_mul' (f : S.GFun n l) : 0 * f = 0 :=
  ext fun x γ => by rw [value_mul, value_zero, zero_mul]

protected theorem mul_zero' (f : S.GFun n l) : f * 0 = 0 :=
  ext fun x γ => by rw [value_mul, value_zero, mul_zero]

/-- **`fn(VFⁿ⁺¹ × Γˡ, KRC)` is a commutative ring** under the pointwise operations. -/
instance : CommRing (S.GFun n l) where
  mul_assoc := GFun.mul_assoc'
  one_mul := GFun.one_mul'
  mul_one := GFun.mul_one'
  left_distrib := GFun.left_distrib'
  right_distrib := GFun.right_distrib'
  zero_mul := GFun.zero_mul'
  mul_zero := GFun.mul_zero'
  mul_comm := GFun.mul_comm'
  zsmul := fun k f => k • f
  zsmul_zero' := fun f => zero_zsmul f
  zsmul_succ' := fun k f => by
    change ((k.succ : ℤ) • f) = (k : ℤ) • f + f
    rw [Int.natCast_succ, add_zsmul, one_zsmul]
  zsmul_neg' := fun k f => by
    change (Int.negSucc k) • f = -(((k.succ : ℕ) : ℤ) • f)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel := fun f => neg_add_cancel f
  nsmul := fun k f => k • f
  nsmul_zero := fun f => zero_nsmul f
  nsmul_succ := fun k f => succ_nsmul f k

protected theorem smul_mul_assoc' (c : S.KRC) (f g : S.GFun n l) : (c • f) * g = c • (f * g) :=
  ext fun x γ => by rw [value_mul, value_smul, value_smul, value_mul, mul_assoc]

protected theorem mul_smul_comm' (c : S.KRC) (f g : S.GFun n l) : f * (c • g) = c • (f * g) :=
  ext fun x γ => by rw [value_mul, value_smul, value_smul, value_mul, mul_left_comm]

/-- **`fn(VFⁿ⁺¹ × Γˡ, KRC)` is a `KRC`-algebra.** -/
instance : Algebra S.KRC (S.GFun n l) := Algebra.ofModule GFun.smul_mul_assoc' GFun.mul_smul_comm'

theorem value_algebraMap (c : S.KRC) (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    (algebraMap S.KRC (S.GFun n l) c).value x γ = S.toGammaPoint γ x c := by
  rw [Algebra.algebraMap_eq_smul_one, value_smul, value_one, mul_one]

/-! ### Compatibility of the operations -/

theorem ofFn_one : ofFn (l := l) (1 : S.Fn n) = 1 := rfl

theorem ofFn_smul (c : S.KRC) (f : S.Fn n) : ofFn (l := l) (c • f) = c • ofFn f :=
  ext fun x γ => by
    rw [value_smul, value_ofFn, value_ofFn, Fn.value_smul, map_mul]
    exact congrArg (· * _) (krcExt_krcExt (S.le_extendVF x) (S.extendVF_le_extendGamma_extendVF γ x)
      (S.le_gammaPoint γ x) c)

theorem fibre_smul (c : S.KRC) (F : S.GFun n l) (γ : Fin l → Values.Gamma (M := M)) :
    (c • F).fibre γ = krcExt (S.le_extendGamma γ) c • F.fibre γ :=
  Fn.ext fun x => by
    rw [Fn.value_smul, value_fibre, value_fibre, value_smul]
    exact congrArg (· * _) (krcExt_krcExt (S.le_extendGamma γ) ((S.extendGamma γ).le_extendVF x)
      (S.le_gammaPoint γ x) c).symm

theorem fibre_one (γ : Fin l → Values.Gamma (M := M)) : (1 : S.GFun n l).fibre γ = 1 :=
  Fn.ext fun x => by rw [value_fibre, value_one, Fn.value_one]

theorem pullSection_smul (c : S.KRC) (F : S.GFun n l)
    (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : SpecialTransformations.Section5.GammaSetDefinable S.base (sectionGraph p)) :
    (c • F).pullSection p hp = c • F.pullSection p hp :=
  Fn.ext fun x => by
    rw [Fn.value_smul, value_pullSection, value_pullSection, value_smul, map_mul]
    exact congrArg (· * _) (krcExt_krcExt (S.le_gammaPoint (p x) x) (sectionLe p hp x)
      (S.le_extendVF x) c)

theorem pullSection_one (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : SpecialTransformations.Section5.GammaSetDefinable S.base (sectionGraph p)) :
    (1 : S.GFun n l).pullSection p hp = 1 :=
  Fn.ext fun x => by rw [value_pullSection, value_one, map_one, Fn.value_one]

end GFun

end Setting

end FourierSection2
