import FourierSection5.Sets

/-!
# Regular predistributions (Definition 5.1, second part)

For an almost integrable `f` on `VF^{m+1}` (an almost integrable representative over `S`), the
predistribution `𝔡_f(a, γ) = ∫_{𝔬(a, γ)} f` (`regular f hf`):

* its functions `𝔡_{f,γ}` are represented over `S⟨γ⟩` by `regRep` (`regData`), and its values are the
  integrals over the balls (`regData_val`);
* it is almost integrable (`almostIntRep_regRep`), invariant (`ballT_eq`), and coherent by the averaging
  formula (Lemma 3.15, Section 3's `lemma_3_15'`, with the constant radius `γ'`; `regData_coh`).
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

/-- Base changes of functions compose. -/
theorem baseChangeFn_comp {S T U : Setting M} (h₁ : S.Le T) (h₂ : T.Le U) {n : ℕ} (f : S.Fn n) :
    baseChangeFn h₂ (baseChangeFn h₁ f) = baseChangeFn (FourierSection3.Le.trans' h₁ h₂) f :=
  Fn.ext fun x => (value_baseChangeFn h₂ _ x).trans ((congrArg _ (value_baseChangeFn h₁ f x)).trans
    ((krcExt_comp _ _ _).trans (value_baseChangeFn _ f x).symm))

theorem VFSet.ext' {S : Setting M} {n : ℕ} {D D' : VFSet S n} (h : D.carrier = D'.carrier) : D = D' := by
  cases D; cases D'; subst h; rfl

variable {S : Setting M} {m : ℕ}

/-- **`𝔬(a, γ) = 𝔬(a', γ)`** when `v(a - a') > γ`. -/
theorem ballT_eq (T : Setting M) (a a' : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (ha' : ∀ i, (a' i).val ∈ T.base.real) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma)
    (h : ∀ i, γ.val < vval (a i - a' i)) : ballT T a ha γ hγ = ballT T a' ha' γ hγ := by
  apply VFSet.ext'
  ext x
  constructor
  · intro hx i
    have e : x i - a' i = (x i - a i) + (a i - a' i) := by ring
    rw [e]; exact lt_vval_add (hx i) (h i)
  · intro hx i
    have e : x i - a i = (x i - a' i) + -(a i - a' i) := by ring
    rw [e]; exact lt_vval_add (hx i) (by rw [vval_neg]; exact h i)

theorem intBall_congr_center {T : Setting M} {G : T.Fn (m+1)} (hG : AlmostIntRep T G)
    (a a' : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (ha' : ∀ i, (a' i).val ∈ T.base.real) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma)
    (h : ∀ i, γ.val < vval (a i - a' i)) : intBall T hG a ha γ hγ = intBall T hG a' ha' γ hγ := by
  have e : restrA T (ballT T a ha γ hγ) G = restrA T (ballT T a' ha' γ hγ) G := by
    rw [ballT_eq T a a' ha ha' γ hγ h]
  exact congrArg (fun F : intRepSubmodule T m => integralIfn (S := T) m (Submodule.Quotient.mk F))
    (Subtype.ext e)

/-! ### The predata -/

/-- **The functions `𝔡_{f,γ} : a ↦ ∫_{𝔬(a,γ)} f`**, over `S⟨γ⟩`. -/
def regData (f : S.Fn (m+1)) (hf : AlmostIntRep S f) : PreData S m where
  sl γ := regRep (extG S γ) γ (extG_contains S γ) (baseChangeFn (le_extG S γ) f)
  almostInt γ := almostIntRep_regRep γ (extG_contains S γ) (hf.baseChange (le_extG S γ))

/-- **`𝔡_f(a, γ) = ∫_{𝔬(a, γ)} f`.** -/
theorem regData_val (f : S.Fn (m+1)) (hf : AlmostIntRep S f) {T : Setting M} (h : S.Le T)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) :
    (regData f hf).val h γ hγ a ha = intBall T (hf.baseChange h) a ha γ hγ := by
  have e : kslice (extG_le h hγ) (regK (extG S γ) γ (extG_contains S γ) (baseChangeFn (le_extG S γ) f)) a ha =
      restrA T (ballT T a ha γ hγ) (baseChangeFn h f) :=
    (kslice_regK _ γ _ _ a ha).trans (congrArg _ (baseChangeFn_comp _ _ f))
  have hk : kslice (extG_le h hγ) (regK (extG S γ) γ (extG_contains S γ) (baseChangeFn (le_extG S γ) f)) a ha ∈
      intRepSubmodule T m := by
    rw [e]; exact restrA_ballT_mem (hf.baseChange h) a ha γ hγ
  exact (valK_headIntegralIter (extG_le h hγ) _ ((regData f hf).almostInt_at h γ hγ) a ha hk).trans
    (congrArg (fun F : intRepSubmodule T m => integralIfn (S := T) m (Submodule.Quotient.mk F)) (Subtype.ext e))

end FourierSection5
