import FourierSection5.QuestionCSeparationEncode
import FourierSection5.QuestionCSeparationZeta
import FourierSection5.QuestionCUnconditional

/-!
# The separation of values by their classes, and Question C for definable functions

Distinct values of nonzero base points have distinct classes `[v(a)]₀ ≠ [v(b)]₀` in `KCC`
(`NamedJacobianSeparatesValues`). A collision over an arbitrary setting is a finite certificate,
which transfers to the Laurent base of the Puiseux model (`puiseux_collision_of_collision`); there a
coefficient of the zeta function excludes it (`no_puiseux_collision`). With this, the answer to
Question C for definable functions holds without hypotheses.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 DiamondIntegral.Section5.PuiseuxOriginal
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Equal classes of `[v(a)]₀` and `[v(b)]₀` for nonzero base points force `v(a) = v(b)`. -/
theorem namedJacobianSeparatesValues_holds : NamedJacobianSeparatesValues M :=
  namedJacobianSeparatesValues_of_laurent_collision_transfer
    (fun T N _ h => puiseux_collision_of_collision puiseuxAmbient T N h)

/-- Question C for a definable function `G`, without hypotheses: a distribution agreeing with `|G|`
on every admissible set, and a locally constant density of its Fourier transform off a proper Zariski
closed set cut out by a nonzero polynomial over the base. -/
theorem questionC_definable_unconditional {S : Setting M} {n : ℕ}
    (G : (Fin n → VF M) → VF M) (hG : GraphOver S G) :
    ∃ D : Dist S n, D.AgreesWithAbsDef hG ∧
      ∃ (P : MvPolynomial (Fin n) (VF M)) (Z : Set (Fin n → VF M)),
        P ≠ 0 ∧ OverBase S P ∧ Z = {x | MvPolynomial.eval x P = 0} ∧ Z ≠ Set.univ ∧
          ∃ f : LocIntFn S Zᶜ, f.LocallyConstant ∧ f.Represents (fourierDist D) :=
  questionC_definable_of_weight_separation_noU1 namedJacobianSeparatesValues_holds G hG

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.namedJacobianSeparatesValues_holds
#print axioms FourierSection5.Bdd.questionC_definable_unconditional
