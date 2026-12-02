import FourierSection3.BoundedLemma34
import FourierSection2.BoundedRVCode

/-!
# Section 3 over `KRC^⋄`: Lemma 3.4, unconditional

Section 2's `Setting.exists_rv_code_exc` (module `FourierSection2.BoundedRVCode`) gives, for
every term over `VF`, an `RV`-valued code (the `RV` fibre, with its form, of a relative contraction) with equal
codes giving equal values, whose exceptional set is a definable finite union of cosets of `𝒪`. This is the
hypothesis `RVCodeHyp S` of `lemma_3_4_of_rvCodeHyp`, so (`lemma_3_4_bounded`):

**Lemma 3.4.** Every `f ∈ fn^b(Ω)` is `f' + f''` with `f'` vanishing off a finite union of cosets of `𝒪`
(and `𝔐`-invariant) and `f''` `𝒪`-invariant.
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

/-- **Section 2's `RV`-code statement discharges `RVCodeHyp`.** -/
theorem rvCodeHyp (S : Setting M) : RVCodeHyp S := by
  intro k X
  obtain ⟨m, c, h1, ⟨Fs, hFs⟩, hdef⟩ := S.exists_rv_code_exc X
  exact ⟨m, c, h1, ⟨Fs, hFs⟩, hdef⟩

/-- **Lemma 3.4** (bounded form, unconditional). -/
theorem lemma_3_4_bounded {S : Setting M} (f : S.Fun 1) (hf : Inv S mmSet f) :
    ∃ (f' f'' : S.Fun 1) (Fs : Finset (VF M)), f = f' + f'' ∧ Inv S mmSet f' ∧ Inv S ooSet f'' ∧
      ∀ a : Fin 1 → VF M, (∀ c₀ ∈ Fs, a 0 - c₀ ∉ ooSet) → Setting.Fun.value S f' a = 0 :=
  lemma_3_4_of_rvCodeHyp (rvCodeHyp S) f hf

end FourierSection3.Bdd
