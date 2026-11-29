import FourierSection2.Functions
import Integration7.GammaFunHeadFubini
import Integration7.GammaFunJacobians
import Integration7.GammaFunSupported
import Integration7.GammaHeadFibreFamilies
import Integration7.HeadFibreIntegralIsomorphisms

/-!
# Fubini and change of variables in `KRC`

* **Fubini, integral form.** Integrating out the head coordinate and then the remaining ones
  gives the integral (`integralKRC_headIntegral`, from upstream `presentation_head_fubini`); for
  any two nonempty sets of retained coordinates the iterated integrals agree, in the upstream
  form for almost-everywhere functions (`fubini_semiring`, from `gamma_named_theorem_7_14`).
* **Fubini, pointwise form.** The value at `x` of the head integral of `F` is the integral, over
  `S⟨x⟩`, of the fibre of `F` at `x` (`krcValue_headIntegral`, from upstream
  `headFibreIntegralVolumeIso`): `pr(f)(x) = ∫_{A_x} f ∈ KRC_x`.
* **Change of variables.** For a Γ-definable bijection `φ : X → Y` and a representative
  supported in `X`, the Jacobian transform `φ^jcb` (upstream `Presentation.jacobian`: the
  representative transported along `φ`, its form multiplied by a definable Jacobian value) has
  the same integral (`integralKRC_jacobian`, from `presentation_jacobian_integral`).

The factor `𝐪ⁿ⁺ᵏ` by which the normalizations differ does not appear: `integralKRC`
is defined with the appended integral of `integration_in_acvf` itself.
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

/-- The head integral `x ↦ ∫ F(-, x)` of a representative on `VFⁿ⁺²`, a representative on
`VFⁿ⁺¹` of one more degree. -/
abbrev headIntegral {k : ℕ} (F : S.Rep (n+1) k) : S.Rep n (k+1) :=
  F.headIntegral S.hc S.C S.Ξ S.hΞ S.generated

/-- **Fubini (head coordinate).** -/
theorem integralKRC_headIntegral {k : ℕ} (F : S.Rep (n+1) k) :
    S.integralKRC (S.headIntegral F) = S.integralKRC F := by
  rw [integralKRC, integralKRC, GammaFun.presentation_head_fubini S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1]
  rfl

/-- **Change of variables.** -/
theorem integralKRC_jacobian {k : ℕ} {X Y : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n}
    (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (F : S.Rep n k) (hF : F.SupportedIn S.C S.Ξ S.hΞ X) :
    S.integralKRC (F.jacobian S.hc S.C S.Ξ S.hΞ φ hF) = S.integralKRC F := by
  rw [integralKRC, integralKRC, GammaFun.presentation_appended_eq_of_integral S.hc S.C S.Ξ S.hΞ
    S.generated S.γ S.hγ S.hγ1 _ _
    (GammaFun.presentation_jacobian_integral S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 F φ hF)]

/-- **Fubini for almost-everywhere functions** (upstream form): for nonempty sets `E`,
`F` of retained coordinates, the iterated integrals agree in `𝐊₊ RV`, hence in `KRC`. -/
theorem fubini_semiring {k : ℕ} (E E' : Set (Fin (n+1))) (hE : E.Nonempty) (hE' : E'.Nonempty)
    (f : GammaFun.AEFunction S.hc S.C S.Ξ S.hΞ n k) :
    GammaFun.gammaSemiringIntegral S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
        (GammaFun.aeCoordinateIntegral S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
          (nonemptyVolumeCoordinateProjection E hE) f) =
      GammaFun.gammaSemiringIntegral S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
        (GammaFun.aeCoordinateIntegral S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
          (nonemptyVolumeCoordinateProjection E' hE') f) :=
  GammaFun.gamma_named_theorem_7_14 S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 E E' hE hE' f

/-! ### Fubini, pointwise form: the value of a head integral is a fibre integral -/

/-- Γ-certificates of contraction programs change base along a dominated base. -/
theorem _root_.FourierSection2.gammaProgram_changeBase {B B' : Base (M := M)} (h : GammaBaseDominated B B')
    {Sx : Set M} {a b c : ℕ} {X : SpecialTransformations.Section5.DefSet (M := M) Sx a b}
    {Y : SpecialTransformations.Section5.DefSet (M := M) Sx 0 c} :
    ∀ (T : OrderedContractionProgram Sx X Y), GammaProgramDefinable B T → GammaProgramDefinable B' T
  | .zero A, hT => h.set hT
  | .step T tail, hT => ⟨h.graph hT.1, h.set hT.2.1, gammaProgram_changeBase h tail hT.2.2⟩

/-- **The fibre of a representative at `x`**, as a representative over `S⟨x⟩` on `VF¹`: the
head fibre `(U_{(-, x)}, f, ω)`. -/
def fibreRep {k : ℕ} (F : S.Rep (n+1) k) (x : Fin (n+1) → VFType (M := M)) : (S.extendVF x).Rep 0 k where
  arity := F.arity
  family := (F.family.headFibre x).extendContext (S.rowContext_subset x)
  gamma := by
    have h := F.gamma.headFibre S.hc x (S.rowContext_subset x)
    exact ⟨(S.rowBase_dominated x).set h.domain, (S.rowBase_dominated x).set h.densityGraph⟩

/-- **Fubini, pointwise.** The value at `x` of the head integral of `F` is the integral, over
`S⟨x⟩`, of the fibre of `F` at `x` (`pr_E(f)(a) = ∫_{A_a} f ∈ KRC_a`). -/
theorem krcValue_headIntegral {k : ℕ} (F : S.Rep (n+1) k) (x : Fin (n+1) → VFType (M := M)) :
    S.krcValue (S.headIntegral F) x = (S.extendVF x).integralKRC (S.fibreRep F x) := by
  let T := F.headPrep S.hc S.C S.Ξ S.hΞ S.generated
  have hT := F.headPrep_map S.hc S.C S.Ξ S.hΞ S.generated
  have hTarget := F.headPrep_target S.hc S.C S.Ξ S.hΞ S.generated
  have hD := S.rowContext_subset x
  let R := headFibreStandardContraction S.hc S.codeContext (S.extCodeContext x) F.family T x hD
  have hR : GammaProgramDefinable (S.extendVF x).base R.program :=
    gammaProgram_changeBase (S.rowBase_dominated x) _
      (gamma_head_fibre_standard_contraction S.hc S.codeContext (S.extCodeContext x) F.family T hT hTarget x hD)
  rw [krcValue, integralKRC]
  congr 1
  rw [GammaFun.presentation_appended_integral_eq (S.extendVF x).hc (S.extendVF x).C (S.extendVF x).Ξ
    (S.extendVF x).hΞ (S.extendVF x).generated (S.extendVF x).γ (S.extendVF x).hγ (S.extendVF x).hγ1
    (S.fibreRep F x) R hR]
  have hRow : VolumeObjectGamma ((((S.headIntegral F).family).rowInContext x).extend hD) (S.extendVF x).base :=
    ((S.headIntegral F).gamma.row S.hc x |>.extend hD).changeBase (S.rowBase_dominated x)
  exact gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
    (headFibreIntegralVolumeIso S.hc S.codeContext (S.extCodeContext x) (S.extendVF x).Ξ F.family T x hD)
    (gamma_volume_iso_of_label_identity S.hc _ hRow rfl (fun _ => rfl))

end Setting

end FourierSection2
