import FourierSection4.BoundedSupport
import FourierSection3.BallProduct

/-!
# Theorem 4.6 and Proposition 4.10 without hypothesis

Section 3 proves `𝐨_γ 𝐜_{-γ} = 1` for every `γ ∈ Γ(T)` over every setting
(`FourierSection3.ballProductHyp`), so the results proved here from `BallProductHyp` hold without it.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

/-- **Theorem 4.6 (Fourier inversion), at a definable point**: if `f̂` has bounded support (`F̂`
represents `0` outside `𝔬(0, δ)`), `H` is an integrable representative of `f̂` vanishing outside a
polydisc, and `f` is constant on `𝔬(a, ρ)` with `ρ < -δ`, then `f̂̂(-a) = f(a)` in `KCC`. -/
theorem fourier_inversion' {m : ℕ} (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ S.base.real) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma)
    (hhat : HatBounded δ hδ F) {H : S.Fn (m+1)} (hH : H ∈ intRepSubmodule S m) {β : Values.Gamma (M := M)}
    (hHX : XBound S β H) (hHF : LastInv S OOset (fourierRep S F - H))
    (ρ : Values.Gamma (M := M)) (hρ : ρ ∈ S.base.gamma) (hρδ : ρ < δ⁻¹) (hc : ConstAt S a ha ρ hρ F) :
    fourierAt (fun i => -a i) (neg_mem_base' ha) hH hHX = valueKCC a ha hF :=
  fourier_inversion ballProductHyp a ha hF hFX δ hδ hhat hH hHX hHF ρ hρ hρδ hc

/-- Theorem 4.6 for the cut-off transform `𝟙_{𝔬(0,δ)} f̂`. -/
theorem fourier_inversion_cut' {m : ℕ} (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ S.base.real) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma)
    (ρ : Values.Gamma (M := M)) (hρ : ρ ∈ S.base.gamma) (hρδ : ρ < δ⁻¹) (hc : ConstAt S a ha ρ hρ F) :
    fourierAt (fun i => -a i) (neg_mem_base' ha) (fourierCut_mem hF hFX δ hδ) (xBound_innerRep δ hδ (fourierRep S F)) =
      valueKCC a ha hF :=
  fourier_inversion_cut ballProductHyp a ha hF hFX δ hδ ρ hρ hρδ hc

/-- **Proposition 4.10, bounded support of `f̂`, at a definable point**: if `f` is uniformly constant
with radius `β` and `v(bᵢ₀) < -β`, then `f̂(b) = 0`. -/
theorem fourierAt_eq_zero' {m : ℕ} (b : Fin (m+1) → VFType (M := M))
    (hb : ∀ i, (b i).val ∈ S.base.real) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) {β : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma)
    (hUC : UnifConst S β hβ F) (i₀ : Fin (m+1)) (hi₀ : vval (b i₀) < β⁻¹.val) :
    fourierAt b hb hF hFX = 0 :=
  fourierAt_eq_zero ballProductHyp b hb hF hFX hβ hUC i₀ hi₀

end FourierSection4
