import FourierSection3.BoundedT35Ring
import FourierSection2.BoundedCosetCentres

/-!
# Section 3 over `KRC^⋄`: Theorem 3.5, unconditional

Section 2's `Setting.exists_coset_centres` and `Setting.minkowski_definable` (module
`FourierSection2.BoundedCosetCentres`) are the hypotheses `CentresHyp S` and `MinkowskiHyp S`
(`centresHyp`, `minkowskiHyp`). Hence, over every setting `S`:

**Theorem 3.5** (bounded form). `σ ∘ ρ` induces an isomorphism of `KRC^⋄`-modules
`fn(K)[Ω] / (fn¹(K)[Ω] + 𝒜) ≃ fn^b(Ω) / fn^b(VF/𝒪) = KCC^⋄` (`theorem_3_5_bounded`), `𝒜 = ker ρ`, which is
multiplicative for the product induced by `p ⋆ p' = 𝐪² (p * p')` (`theorem_3_5_bounded_mul`; the product is well
defined on the quotient by `ker_absorb_bounded`).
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
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **Section 2's definable centres discharge `CentresHyp`.** -/
theorem centresHyp (S : Setting M) : CentresHyp S := by
  intro D hD hDd
  obtain ⟨E, h1, h2, h3, h4⟩ := S.exists_coset_centres D hD hDd
  exact ⟨E, h1, h2, h3, h4⟩

/-- **Section 2's Minkowski sums discharge `MinkowskiHyp`.** -/
theorem minkowskiHyp (S : Setting M) : MinkowskiHyp S :=
  fun E E' hE hE' => S.minkowski_definable E E' hE hE'

variable (S : Setting M)

/-- **Theorem 3.5** (bounded form, unconditional): `fn(K)[Ω] / (fn¹(K)[Ω] + 𝒜) ≃ KCC^⋄`, induced by `σ ∘ ρ`. -/
def theorem_3_5_bounded : (fnKOfin S ⧸ (fn1 S ⊔ LinearMap.ker (rhoLin S))) ≃ₗ[KR S] KCC S :=
  theorem_3_5 S (centresHyp S) (minkowskiHyp S)

theorem theorem_3_5_bounded_mk (p : fnKOfin S) :
    theorem_3_5_bounded S (Submodule.Quotient.mk p) = rhoKCC S p := rfl

/-- The product of `fn(K)[Ω]`, `p ⋆ p' = 𝐪² (p * p')`. -/
def starKb (p q : fnKOfin S) : fnKOfin S := starKfin S (minkowskiHyp S) p q

theorem starKb_val (p q : fnKOfin S) : (starKb S p q).1 = starK S p.1 q.1 := rfl

/-- `fn¹(K)[Ω] + 𝒜` absorbs `⋆`. -/
theorem ker_absorb_bounded {p : fnKOfin S} (hp : p ∈ fn1 S ⊔ LinearMap.ker (rhoLin S)) (q : fnKOfin S) :
    starKb S p q ∈ fn1 S ⊔ LinearMap.ker (rhoLin S) :=
  ker_absorb (centresHyp S) (minkowskiHyp S) hp q

/-- **Theorem 3.5, the product** (unconditional). -/
theorem theorem_3_5_bounded_mul (p q : fnKOfin S) :
    theorem_3_5_bounded S (Submodule.Quotient.mk (starKb S p q)) =
      theorem_3_5_bounded S (Submodule.Quotient.mk p) * theorem_3_5_bounded S (Submodule.Quotient.mk q) :=
  theorem_3_5_mul (centresHyp S) (minkowskiHyp S) p q

end FourierSection3.Bdd
