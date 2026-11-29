import FourierSection2.Transport
import Integration7.GammaFunHeadFubini

/-!
# Multipliers `[1]₁` and `𝐜₀` on representatives

The proof of Lemma A multiplies representatives by powers of `u = 𝐨₀𝐜₀` and of `[1]₁ = 𝐨₀`.
Over the base, `[1]₁ · F` is the left product with the point object, and `𝐜₀ · F` is the sum of
the left products with the cone (class `𝐨₀`) and with `(K^×, id, 1)` (class `𝐚₀`). Their values
at `x` are `[1]₁ · rowValue F x` and `𝐜₀ · rowValue F x` in `𝐊₊ RV` over `S⟨x⟩`
(`rowValue_mulP`, `rowValue_mulC`). Their integrals in `KRC` are `𝐪⁻¹ ∫ F` and `𝐪 ∫ F`
(`integralKRC_mulP`, `integralKRC_mulC`).

The integral in `KRC` is taken through the appended integral of `integration_in_acvf`
(`Presentation.appendedIntegral`, the integral used by its 7.11, 7.14 and 7.15), which is
linear in coefficients (`presentation_left_product_appended_integral`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M)

/-- The point `({1}, id, 1)` as a coefficient over `S`. -/
def pointCoef : GammaVolumeObjects S.base S.codes 0 :=
  ⟨degreeOnePointVolumeObject S.codes, VolumeObjectGamma.degreeOnePoint S.hc _⟩

/-- The cone `(RV^{>1}, id, 1)` as a coefficient over `S`. -/
def coneCoef : GammaVolumeObjects S.base S.codes 0 :=
  ⟨degreeOneConeVolumeObject S.codes, VolumeObjectGamma.degreeOneCone S.hc _⟩

/-- `(K^×, id, 1)` as a coefficient over `S`. -/
def unitsCoef : GammaVolumeObjects S.base S.codes 0 :=
  ⟨residueUnitsVolumeObject S.codes, VolumeObjectGamma.residueUnits S.hc _⟩

/-- `[1]₁ · F`. -/
def mulP {n k : ℕ} (F : S.Rep n k) : S.Rep n ((0+1)+k) :=
  F.leftProduct S.hc S.C S.Ξ S.hΞ S.pointCoef

/-- `𝐜₀ · F = 𝐨₀ · F + 𝐚₀ · F`. -/
def mulC {n k : ℕ} (F : S.Rep n k) : S.Rep n ((0+1)+k) :=
  (F.leftProduct S.hc S.C S.Ξ S.hΞ S.coneCoef).add S.C S.Ξ S.hΞ
    (F.leftProduct S.hc S.C S.Ξ S.hΞ S.unitsCoef)

variable {n : ℕ} (x : Fin (n+1) → VFType (M := M))

theorem coefObj_point :
    DirectSum.of (S.extendVF x).RVClasses (0+1) ((S.extendVF x).rvClass (S.coefObj x S.pointCoef)) =
      (S.extendVF x).point := by
  change DirectSum.of _ 1 _ = DirectSum.of _ 1 _
  congr 1

theorem coefObj_cone :
    DirectSum.of (S.extendVF x).RVClasses (0+1) ((S.extendVF x).rvClass (S.coefObj x S.coneCoef)) =
      (S.extendVF x).o0 := by
  change DirectSum.of _ 1 _ = DirectSum.of _ 1 _
  congr 1

theorem coefObj_units :
    DirectSum.of (S.extendVF x).RVClasses (0+1) ((S.extendVF x).rvClass (S.coefObj x S.unitsCoef)) =
      (S.extendVF x).a0 := by
  change DirectSum.of _ 1 _ = DirectSum.of _ 1 _
  congr 1

/-- **The value of `[1]₁ · F`.** -/
theorem rowValue_mulP {k : ℕ} (F : S.Rep n k) :
    DirectSum.of (S.extendVF x).RVClasses (((0+1)+k)+1) (S.rowValue (S.mulP F) x) =
      (S.extendVF x).point * DirectSum.of (S.extendVF x).RVClasses (k+1) (S.rowValue F x) := by
  rw [mulP, rowValue_leftProduct, coefObj_point]

/-- **The value of `𝐜₀ · F`.** -/
theorem rowValue_mulC {k : ℕ} (F : S.Rep n k) :
    DirectSum.of (S.extendVF x).RVClasses (((0+1)+k)+1) (S.rowValue (S.mulC F) x) =
      (S.extendVF x).c0 * DirectSum.of (S.extendVF x).RVClasses (k+1) (S.rowValue F x) := by
  rw [mulC, rowValue_add, map_add, rowValue_leftProduct, rowValue_leftProduct, coefObj_cone,
    coefObj_units, Setting.c0, add_mul]

/-! ### Integrals of multiplied representatives -/

/-- Reindexing a class does not change its element of `KRC`. -/
theorem krcOf_reindex {d d' : ℕ} (h : d = d')
    (c : GammaVolumeBlowupClasses S.hc S.codeContext S.base d') :
    S.krcOf (d+1) (gammaClassReindex S.hc S.codeContext h c) = S.krcOf (d'+1) c := by
  subst h
  induction c using Quotient.inductionOn with
  | h U => rfl

/-- Products of positive classes in `KRC`. -/
theorem krcOf_prod {p q : ℕ} (U : GammaVolumeObjects S.base S.codes p)
    (W : GammaVolumeObjects S.base S.codes q) :
    S.krcOf (((p+1)+q)+1) (gammaVolumeBlowupClass S.hc S.codeContext S.base (U.prod S.hc W)) =
      S.krcOf (p+1) (gammaVolumeBlowupClass S.hc S.codeContext S.base U) *
        S.krcOf (q+1) (gammaVolumeBlowupClass S.hc S.codeContext S.base W) := by
  rw [krcOf_mul]
  exact congrArg (S.krcOf _) (HK.gammaNamedRVMul_class S.hc S.C S.Ξ S.hΞ
    (⟨U.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr U.property⟩ : S.RVObjects (p+1))
    (⟨W.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr W.property⟩ : S.RVObjects (q+1))).symm

/-- **Coefficient linearity of the integral in `KRC`.** -/
theorem integralKRC_leftProduct {p k : ℕ} (V : GammaVolumeObjects S.base S.codes p) (F : S.Rep n k) :
    S.integralKRC (F.leftProduct S.hc S.C S.Ξ S.hΞ V) =
      S.krcOf (p+1) (S.rvClass ⟨V.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr V.property⟩) *
        S.integralKRC F := by
  rw [integralKRC, integralKRC, GammaFun.presentation_left_product_appended_integral S.hc S.C S.Ξ S.hΞ
    S.generated S.γ S.hγ S.hγ1 V F, krcOf_reindex]
  exact S.krcOf_prod V _

/-- `∫ [1]₁ · F = 𝐪⁻¹ ∫ F` in `KRC`. -/
theorem integralKRC_mulP {k : ℕ} (F : S.Rep n k) :
    S.integralKRC (S.mulP F) = S.qInv * S.integralKRC F := by
  rw [mulP, integralKRC_leftProduct]
  congr 1
  have h : DirectSum.of S.RVClasses (0+1)
      (S.rvClass ⟨S.pointCoef.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr S.pointCoef.property⟩) =
      S.o0 := (S.o0_eq_point).symm
  simp only [krcOf, qInv, KRCRing.qInv]
  rw [h]

/-- `∫ 𝐜₀ · F = 𝐪 ∫ F` in `KRC`. -/
theorem integralKRC_mulC {k : ℕ} (F : S.Rep n k) :
    S.integralKRC (S.mulC F) = S.q * S.integralKRC F := by
  have hadd : S.integralKRC ((F.leftProduct S.hc S.C S.Ξ S.hΞ S.coneCoef).add S.C S.Ξ S.hΞ
      (F.leftProduct S.hc S.C S.Ξ S.hΞ S.unitsCoef)) =
      S.integralKRC (F.leftProduct S.hc S.C S.Ξ S.hΞ S.coneCoef) +
        S.integralKRC (F.leftProduct S.hc S.C S.Ξ S.hΞ S.unitsCoef) := by
    rw [integralKRC, integralKRC, integralKRC, GammaFun.presentation_appended_integral_add S.hc S.C S.Ξ
      S.hΞ S.generated S.γ S.hγ S.hγ1, krcOf_add]
  rw [mulC, hadd, integralKRC_leftProduct, integralKRC_leftProduct, ← add_mul, ← S.krcOf_c0]
  rfl

end Setting

end FourierSection2
