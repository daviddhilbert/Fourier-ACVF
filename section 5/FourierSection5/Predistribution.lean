import FourierSection5.Kernel

/-!
# Definition 5.1: predistributions

A predistribution on `VF^{m+1}` is a definable function `𝔡 ∈ fn(VF^{m+1} × Γ, KCC)`. Its radius `γ` is a
parameter in `Γ`: for every `γ ∈ Γ` the function
`𝔡_γ = 𝔡(-, γ)` is a function on `VF^{m+1}` defined over `S⟨γ⟩`, given by an almost integrable
representative `PreData.sl γ` over `extG S γ = S⟨γ⟩`. Over any setting `T ≥ S` with `γ ∈ Γ(T)` it is
base-changed to `T` (`PreData.slAt`), and its value at a point `a` definable over `T` is
`𝔡(a, γ) ∈ KCC_T` (`PreData.val`). Statements "for every `(a, γ)`" are statements over every such `T`;
the minimal one is `S⟨a, γ⟩`, and the others follow from it by base change.

The three conditions of Definition 5.1 (`Predist`):
* `𝔡_γ` is almost integrable for every `γ` (`PreData.almostInt`);
* `𝔡(a, γ) = 𝔡(a', γ)` if `v(a - a') > γ` (`Predist.inv`);
* coherence: `𝐨_{γ'}^{m+1} 𝔡(a, γ) = ∫_{x ∈ 𝔬(a, γ)} 𝔡(x, γ')` for `γ' ≥ γ` (`Predist.coh`; the paper's
  `𝔡(a, γ) = ∫_{𝔬(a,γ)} 𝐨_{γ'}^{-n} 𝔡(x, γ')`, multiplied by the unit `𝐨_{γ'}^n`).

The uniform definability of `𝔡` in `γ` (one definable function of `(a, γ)`) is a separate structure, in the
encoding of functions of `γ` by points (`Predist.Coded`, module
`Coded`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3 FourierSection4

namespace FourierSection5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **The functions `𝔡_γ`**, `γ ∈ Γ`: an almost integrable representative over `S⟨γ⟩` for each `γ`. -/
structure PreData (S : Setting M) (m : ℕ) where
  sl : (γ : Values.Gamma (M := M)) → (extG S γ).Fn (m+1)
  almostInt : ∀ γ, AlmostIntRep (extG S γ) (sl γ)

namespace PreData

variable {S : Setting M} {m : ℕ} (D : PreData S m)

/-- `𝔡_γ` over `T`, for `S ≤ T` and `γ ∈ Γ(T)`. -/
def slAt {T : Setting M} (h : S.Le T) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) : T.Fn (m+1) :=
  baseChangeFn (extG_le h hγ) (D.sl γ)

theorem almostInt_at {T : Setting M} (h : S.Le T) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    AlmostIntRep T (D.slAt h γ hγ) :=
  (D.almostInt γ).baseChange _

/-- **`𝔡(a, γ) ∈ KCC_T`.** -/
def val {T : Setting M} (h : S.Le T) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) : KCC T :=
  valK T (D.almostInt_at h γ hγ) a ha

/-- **`∫_{x ∈ 𝔬(a, γ)} 𝔡(x, γ') ∈ KCC_T`.** -/
def ballInt {T : Setting M} (h : S.Le T) (γ' : Values.Gamma (M := M)) (hγ' : γ' ∈ T.base.gamma)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) : KCC T :=
  intBall T (D.almostInt_at h γ' hγ') a ha γ hγ

end PreData

/-- **Definition 5.1: a predistribution on `VF^{m+1}`.** -/
structure Predist (S : Setting M) (m : ℕ) extends PreData S m where
  /-- `𝔡(a, γ) = 𝔡(a', γ)` when `𝔬(a, γ) = 𝔬(a', γ)`. -/
  inv : ∀ {T : Setting M} (h : S.Le T) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma)
    (a a' : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (ha' : ∀ i, (a' i).val ∈ T.base.real), (∀ i, γ.val < vval (a i - a' i)) →
      toPreData.val h γ hγ a ha = toPreData.val h γ hγ a' ha'
  /-- Coherence: `𝐨_{γ'}^{m+1} 𝔡(a, γ) = ∫_{x ∈ 𝔬(a, γ)} 𝔡(x, γ')` for `γ ≤ γ'`. -/
  coh : ∀ {T : Setting M} (h : S.Le T) (γ γ' : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma)
    (hγ' : γ' ∈ T.base.gamma), γ ≤ γ' → ∀ (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real),
      T.oBall hγ' ^ (m+1) • toPreData.val h γ hγ a ha = toPreData.ballInt h γ' hγ' a ha γ hγ

end FourierSection5
