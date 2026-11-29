import FourierSection2.Convolution
import Integration7.GammaFunSupported

/-!
# Fubini for any set of retained coordinates

`Fubini.lean` and `FibreFunctions.lean` integrate out the head coordinate. For any set `E` of
retained coordinates, upstream (`GammaFun.aeCoordinateIntegral`, Gamma-named Theorem 7.14) moves
the discarded coordinates to the front by the Jacobian transform of a coordinate permutation and
integrates them out. On `fn` this is `Fn.coordIntegral σ`: for a permutation `σ` of
`VF^{(p+1)+d+1}`, the function `σ^jcb f` (`Fn.jacobian`) has its first `d+1` coordinates
integrated out, the last step being a single head integral. So

* `pr_E(f) ∈ fn(VF^{p+1}, KRC)` and its value at `a` is an integral over `S⟨a⟩`
  (`Fn.value_coordIntegral`), with `(σ^jcb f)(y) = [c(y)⁻¹]₀ f(y ∘ σ⁻¹)` (`Fn.value_jacobian_mem`);
* **Fubini**: `∫ pr_E(f) = ∫ f` (`Fn.integral_coordIntegral`), so integrating in any two orders
  gives the same result (`Fn.integral_coordIntegral_eq`).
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

namespace Fn

variable {S : Setting M} {p d : ℕ}

theorem mem_onSet_univ {n : ℕ} (f : S.Fn n) :
    f ∈ onSet (GammaFun.GammaVFSet.univ S.C S.Ξ S.hΞ n).set.carrier :=
  fun _ hx => absurd (Set.mem_univ _) hx

/-- **`pr_E(f)`**: the coordinates `σ(0), …, σ(d)` are moved to the front by the Jacobian
transform of the permutation `x ↦ x ∘ σ` and integrated out (upstream
`aeCoordinateIntegral` with `σ = volumeProjectionFibreOrder E`). -/
def coordIntegral (σ : Equiv.Perm (Fin ((p+1)+d+1))) (f : S.Fn ((p+1)+d)) : S.Fn p :=
  headIntegral (headIntegralIter (p := p+1) d
    (jacobian (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ) f))

/-- **`pr_E(f)(a) ∈ KRC_a` is an integral over `S⟨a⟩`**. -/
theorem value_coordIntegral (σ : Equiv.Perm (Fin ((p+1)+d+1))) (f : S.Fn ((p+1)+d))
    (a : Fin (p+1) → VFType (M := M)) :
    (coordIntegral σ f).value a =
      ((headIntegralIter (p := p+1) d
        (jacobian (GammaFun.coordinatePermutation S.C S.Ξ S.hΞ σ) f)).fibre a).integral :=
  value_headIntegral _ a

/-- **Fubini for any retained coordinates** (Gamma-named Theorem 7.14): `∫ pr_E(f) = ∫ f`. -/
theorem integral_coordIntegral (σ : Equiv.Perm (Fin ((p+1)+d+1))) (f : S.Fn ((p+1)+d)) :
    (coordIntegral σ f).integral = f.integral := by
  rw [coordIntegral, integral_headIntegral, integral_headIntegralIter,
    integral_jacobian _ f (mem_onSet_univ f)]

/-- **Integrating in two orders gives the same result.** -/
theorem integral_coordIntegral_eq (σ τ : Equiv.Perm (Fin ((p+1)+d+1))) (f : S.Fn ((p+1)+d)) :
    (coordIntegral σ f).integral = (coordIntegral τ f).integral := by
  rw [integral_coordIntegral, integral_coordIntegral]

theorem jacobian_add {n : ℕ} {X Y : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n}
    (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (f g : S.Fn n) :
    jacobian φ (f + g) = jacobian φ f + jacobian φ g := by
  induction f using Quotient.inductionOn with
  | h P => induction g using Quotient.inductionOn with
    | h Q =>
      apply congrArg (Quotient.mk _)
      show FRep.jacobian φ ⟨P.pos ++ Q.pos, P.neg ++ Q.neg⟩ =
        ⟨(FRep.jacobian φ P).pos ++ (FRep.jacobian φ Q).pos, (FRep.jacobian φ P).neg ++ (FRep.jacobian φ Q).neg⟩
      simp only [FRep.jacobian, List.map_append]

theorem coordIntegral_add (σ : Equiv.Perm (Fin ((p+1)+d+1))) (f g : S.Fn ((p+1)+d)) :
    coordIntegral σ (f + g) = coordIntegral σ f + coordIntegral σ g := by
  rw [coordIntegral, coordIntegral, coordIntegral, jacobian_add, headIntegralIter_add, headIntegral_add]

end Fn

end Setting

end FourierSection2
