import FourierSection5.QuestionCSeparationProof
import «section 8».Theorem811

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Filter Topology FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section8
open SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open DiamondIntegral.Section4 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8

namespace FourierSection5.Bdd

/-- The coefficient of degree `m` of the zeta series on the Laurent-base annular quotient. -/
def puiseuxZetaCoeff (P : PuiseuxAmbient) (m : ℕ)
    (q : RelativeAnnularQuotient.Ring (puiseuxLaurentBase P)) : Hm.Rloc :=
  PowerSeries.coeff m (Hm.zetaQ P q)

/-- A single Laurent monomial in `h_m` evaluates at the affine-line class. -/
theorem puiseuxZetaCoeff_quotient_of_hm_single
    (P : PuiseuxAmbient) {m : ℕ} (hm : 0 < m)
    (x : RVBoundedRing.Ring (puiseuxLaurentBase P)) (z : ℤ)
    (a : EquivariantVariety.ModifiedRing)
    (hx : Hm.hm P ⟨m, hm⟩ x = AddMonoidAlgebra.single (z : ℚ) a) :
    puiseuxZetaCoeff P m (RelativeAnnularQuotient.quotient (puiseuxLaurentBase P) x) =
      algebraMap _ Hm.Rloc a * ((puiseuxAffineUnit ^ z : Hm.Rlocˣ) : Hm.Rloc) := by
  rw [puiseuxZetaCoeff, Hm.zetaQ_quotient, Hm.zeta, PowerSeries.coeff_mk,
    Hm.zetaCoeff, dite_eq_right hm.ne']
  change PuiseuxPolynomial.eta Hm.Lunit
    (PuiseuxPolynomial.integerPart Hm.Rloc (Hm.toLoc (Hm.hm P ⟨m, hm⟩ x))) = _
  rw [hx, Hm.toLoc_single, PuiseuxPolynomial.integerPart_single_int,
    PuiseuxPolynomial.eta, LaurentPolynomial.single_eq_C_mul_T,
    LaurentPolynomial.eval₂_C_mul_T]
  rfl

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.puiseuxZetaCoeff
#print axioms FourierSection5.Bdd.puiseuxZetaCoeff_quotient_of_hm_single
