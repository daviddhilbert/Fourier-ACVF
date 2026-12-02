import FourierSection5.ConstBall

/-!
# The averaging formula in the form `𝐨_β^{m+1} ∫ h = ∫_x ∫_{𝔬(x, β)} h`

`integral_regRep`: for an integrable `h` and `β ∈ Γ(T)`, `𝐨_β^{m+1} ∫ h = ∫ R_β h` with
`R_β h(x) = ∫_{𝔬(x,β)} h` (`regRep`), from Lemma 3.15 with `A = VF^{m+1}` and the constant radius `β`.
`valK_regRep`: the value of `R_β h` at a point is the integral over the ball.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (GammaSetDefinable)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3 FourierSection4

namespace FourierSection5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {m : ℕ}

/-- `VF^{m+1}` as a definable set. -/
def univT (T : Setting M) (m : ℕ) : VFSet T m where
  carrier := Set.univ
  gamma := by
    convert gamma_univ T.base (n := m+1) (m := 0) using 1
    ext p
    simp

theorem restrA_univT {T : Setting M} (G : T.Fn (m+1)) : restrA T (univT T m) G = G := by
  apply Fn.ext
  intro w
  rw [restrA_value]
  have e : (if (selInit T m).toFun w ∈ (univT T m).carrier then (1 : (T.extendVF w).KRC) else 0) = 1 :=
    if_pos (Set.mem_univ _)
  rw [e, one_mul]

theorem baseChangeFn_refl {T : Setting M} {n : ℕ} (h : T.Le T) (G : T.Fn n) : baseChangeFn h G = G :=
  Fn.ext fun x => (value_baseChangeFn h G x).trans (krcExt_refl _ _ _)

/-- **The value of `R_β g` at `a` is `∫_{𝔬(a,β)} g`.** -/
theorem valK_regRep {U T : Setting M} (h : U.Le T) (β : Values.Gamma (M := M)) (hβU : β ∈ U.base.gamma)
    (hβT : β ∈ T.base.gamma) {g : U.Fn (m+1)} (hg : AlmostIntRep U g)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) :
    valK T ((almostIntRep_regRep β hβU hg).baseChange h) a ha = intBall T (hg.baseChange h) a ha β hβT := by
  have e : kslice h (regK U β hβU g) a ha = restrA T (ballT T a ha β hβT) (baseChangeFn h g) :=
    kslice_regK h β hβU g a ha
  have hk : kslice h (regK U β hβU g) a ha ∈ intRepSubmodule T m := by
    rw [e]; exact restrA_ballT_mem (hg.baseChange h) a ha β hβT
  exact (valK_headIntegralIter h _ _ a ha hk).trans
    (congrArg (fun F : intRepSubmodule T m => integralIfn (S := T) m (Submodule.Quotient.mk F)) (Subtype.ext e))

/-- `R_β h` is integrable when `h` is. -/
theorem regRep_mem {T : Setting M} (β : Values.Gamma (M := M)) (hβ : β ∈ T.base.gamma) {h : T.Fn (m+1)}
    (hh : h ∈ intRepSubmodule T m) : regRep T β hβ h ∈ intRepSubmodule T m := by
  have hinv := (almostIntRep_regRep β hβ (almostIntRep_of_mem hh)).1
  obtain ⟨-, ε, hε⟩ := hh
  refine ⟨hinv, ε, fun z hz => ?_⟩
  refine Fn.headIntegralIter_vanish (fun t : Fin (m+1+1) → VFType (M := M) =>
    ¬ ε.val < vval (t (Fin.last (m+1)))) (m+1) (regK T β hβ h) (fun w hw => ?_) z hz
  rw [regK_value]
  have hv : h.value ((selYD T m).toFun w) = 0 := by
    apply hε
    rw [selYD_last]
    rw [Fn.tailN_apply] at hw
    have e2 : (⟨m + 1 + (Fin.last (m+1) : Fin (m+1+1)).val, by omega⟩ : Fin ((m+1) + (m+1) + 1)) =
        Fin.last _ := Fin.ext (by simp)
    rw [e2] at hw
    exact hw
  rw [hv, map_zero, mul_zero]

/-- **The averaging formula**: `𝐨_β^{m+1} ∫ h = ∫ R_β h`. -/
theorem integral_regRep {T : Setting M} (β : Values.Gamma (M := M)) (hβ : β ∈ T.base.gamma) {h : T.Fn (m+1)}
    (hh : h ∈ intRepSubmodule T m) :
    T.oBall hβ ^ (m+1) • integralIfn (S := T) m (Submodule.Quotient.mk ⟨h, hh⟩) =
      integralIfn (S := T) m (Submodule.Quotient.mk ⟨regRep T β hβ h, regRep_mem β hβ hh⟩) := by
  have hsub : ∀ x ∈ (univT T m).carrier, ∀ y, (∀ i, β.val < vval (y i - x i)) → y ∈ (univT T m).carrier :=
    fun _ _ _ _ => Set.mem_univ _
  have key0 := smul_avgRep_eq (FourierSection3.Le.refl' T) β hβ hβ h (univT T m) hsub
  have e1 : restrA T (univT T m) (baseChangeFn (FourierSection3.Le.refl' T) h) = h :=
    (restrA_univT _).trans (baseChangeFn_refl _ _)
  have e2 : restrA T (univT T m) (baseChangeFn (FourierSection3.Le.refl' T) (regRep T β hβ h)) = regRep T β hβ h :=
    (restrA_univT _).trans (baseChangeFn_refl _ _)
  have key : @Eq (T.Fn (m+1)) (HSMul.hSMul (T.oBall hβ ^ (m+1) : T.KRC)
      (avgRep (avgConst T (univT T m) β hβ hsub) h : T.Fn (m+1))) (regRep T β hβ h) :=
    (congrArg (fun G : T.Fn (m+1) => HSMul.hSMul (T.oBall hβ ^ (m+1) : T.KRC)
      (avgRep (avgConst T (univT T m) β hβ hsub) G : T.Fn (m+1))) e1).symm.trans (key0.trans e2)
  have h315 := lemma_3_15' (avgConst T (univT T m) β hβ hsub) ⟨h, hh⟩
  have e0 : integralIfn (S := T) m (Submodule.Quotient.mk ⟨h, hh⟩) =
      integralIfn (S := T) m (Submodule.Quotient.mk ⟨avgRep (avgConst T (univT T m) β hβ hsub) h,
        avgRep_mem _ hh⟩) :=
    Eq.trans (congrArg (fun F : intRepSubmodule T m => integralIfn (S := T) m (Submodule.Quotient.mk F))
      (Subtype.ext (restrA_univT h).symm)) h315
  refine (congrArg (fun z : KCC T => (T.oBall hβ ^ (m+1) : T.KRC) • z) e0).trans ?_
  refine (map_smul (integralIfn (S := T) m) (T.oBall hβ ^ (m+1) : T.KRC) _).symm.trans ?_
  refine (congrArg (integralIfn (S := T) m) (Submodule.Quotient.mk_smul _ _ _).symm).trans ?_
  exact congrArg (fun F : intRepSubmodule T m => integralIfn (S := T) m (Submodule.Quotient.mk F)) (Subtype.ext key)

/-- `∫_{𝔬(a, β)} 𝟙_A g = ∫_{𝔬(a,β)} g` when `𝔬(a, β) ⊆ A`. -/
theorem intBall_restrA_of_sub {T : Setting M} {G : T.Fn (m+1)} (hG : AlmostIntRep T G) (A : VFSet T m)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (β : Values.Gamma (M := M)) (hβ : β ∈ T.base.gamma) (hsub : (ballT T a ha β hβ).carrier ⊆ A.carrier) :
    intBall T (hG.restrA A) a ha β hβ = intBall T hG a ha β hβ := by
  have e : restrA T (ballT T a ha β hβ) (restrA T A G) = restrA T (ballT T a ha β hβ) G := by
    apply Fn.ext
    intro w
    rw [restrA_value, restrA_value, restrA_value]
    by_cases hw : (selInit T m).toFun w ∈ (ballT T a ha β hβ).carrier
    · have e1 : (if (selInit T m).toFun w ∈ (ballT T a ha β hβ).carrier then (1 : (T.extendVF w).KRC) else 0) = 1 :=
        if_pos hw
      have e2 : (if (selInit T m).toFun w ∈ A.carrier then (1 : (T.extendVF w).KRC) else 0) = 1 := if_pos (hsub hw)
      rw [e1, e2, one_mul]
    · have e1 : (if (selInit T m).toFun w ∈ (ballT T a ha β hβ).carrier then (1 : (T.extendVF w).KRC) else 0) = 0 :=
        if_neg hw
      rw [e1, zero_mul, zero_mul]
  exact congrArg (fun F : intRepSubmodule T m => integralIfn (S := T) m (Submodule.Quotient.mk F)) (Subtype.ext e)

end FourierSection5
