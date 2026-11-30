import FourierSection3.T35Closure

/-!
# Theorem 3.5 as a ring isomorphism

`fn(K)[Ω]` is closed under the normalized convolution `⋆` (`starK`, `T35Closure`) and `ρ` carries it
to the normalized convolution on `fn^b(Ω)` (`rhoFn_conv`), so `σ ∘ ρ` is multiplicative
(`rhoKCC_starK`). Hence the convolution induces a product on
`Q = fn(K)[Ω]/(fn¹(K)[Ω] + 𝒜)`, `[p] · [p'] = [p ⋆ p']` (`kq_mk_mul`), which makes `Q` a
commutative ring, and the isomorphism of Theorem 3.5 is a ring isomorphism (`theorem_3_5_ring`).

The ring axioms of `Q` are obtained from those of `KCC` through the injective map `Q → KCC`; the
product of `Q` is the one induced by the convolution of representatives (`kq_mk_mul`), and the unit
of `Q` is the class mapped to `1 = [𝟙_𝔐]`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-- **The normalized convolution on `fn(K)[Ω]`.** -/
def starK (p p' : fnKOfin S) : fnKOfin S := ⟨starFn S p p', starFn_mem p.2 p'.2⟩

variable {S}

theorem rho_starK (p p' : fnKOfin S) : rho S (starK S p p') = mulBil S (rho S p) (rho S p') :=
  Subtype.ext (rhoFn_conv (p : S.Fn 1) (p' : S.Fn 1))

/-- **`σ ∘ ρ` is multiplicative.** -/
theorem rhoKCC_starK (p p' : fnKOfin S) :
    rhoKCC S (starK S p p') = rhoKCC S p * rhoKCC S p' := by
  show kccMk S (rho S (starK S p p')) = kccMk S (rho S p) * kccMk S (rho S p')
  exact (congrArg (kccMk S) (rho_starK p p')).trans (kccMk_mul S _ _).symm

variable (S)

/-- `Q = fn(K)[Ω]/(fn¹(K)[Ω] + 𝒜)`. -/
abbrev KQ := fnKOfin S ⧸ (fn1 S ⊔ LinearMap.ker (rho S))

instance : Mul (KQ S) := ⟨fun x y => (theorem_3_5 S).symm (theorem_3_5 S x * theorem_3_5 S y)⟩
instance : One (KQ S) := ⟨(theorem_3_5 S).symm 1⟩
instance : Pow (KQ S) ℕ := ⟨fun x n => (theorem_3_5 S).symm (theorem_3_5 S x ^ n)⟩
instance : NatCast (KQ S) := ⟨fun n => (theorem_3_5 S).symm n⟩
instance : IntCast (KQ S) := ⟨fun n => (theorem_3_5 S).symm n⟩

theorem kq_map_mul (x y : KQ S) : theorem_3_5 S (x * y) = theorem_3_5 S x * theorem_3_5 S y :=
  (theorem_3_5 S).apply_symm_apply _

/-- **The product of `Q` is induced by the convolution**: `[p] · [p'] = [p ⋆ p']`. -/
theorem kq_mk_mul (p p' : fnKOfin S) :
    (Submodule.Quotient.mk p : KQ S) * Submodule.Quotient.mk p' = Submodule.Quotient.mk (starK S p p') := by
  apply (theorem_3_5 S).injective
  exact (kq_map_mul S _ _).trans (rhoKCC_starK p p').symm

/-- `Q` is a commutative ring. -/
instance : CommRing (KQ S) :=
  Function.Injective.commRing (theorem_3_5 S) (theorem_3_5 S).injective
    (theorem_3_5 S).map_zero ((theorem_3_5 S).apply_symm_apply _) (theorem_3_5 S).map_add (kq_map_mul S)
    (theorem_3_5 S).map_neg (theorem_3_5 S).map_sub
    (fun n x => (theorem_3_5 S).toLinearMap.toAddMonoidHom.map_nsmul n x)
    (fun n x => (theorem_3_5 S).toLinearMap.toAddMonoidHom.map_zsmul n x)
    (fun x n => (theorem_3_5 S).apply_symm_apply _) (fun n => (theorem_3_5 S).apply_symm_apply _)
    (fun n => (theorem_3_5 S).apply_symm_apply _)

/-- **Theorem 3.5**, as a ring isomorphism: `fn(K)[Ω]/(fn¹(K)[Ω] + 𝒜) ≃+* KCC`, induced by
`ρ`, where the product on the left is induced by the normalized convolution on `VF²`
(`kq_mk_mul`). -/
def theorem_3_5_ring : KQ S ≃+* KCC S where
  toEquiv := (theorem_3_5 S).toEquiv
  map_mul' := kq_map_mul S
  map_add' := (theorem_3_5 S).map_add

theorem theorem_3_5_ring_mk (p : fnKOfin S) :
    theorem_3_5_ring S (Submodule.Quotient.mk p) = kccMk S (rho S p) := rfl

end FourierSection3
