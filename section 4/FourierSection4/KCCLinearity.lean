import FourierSection4.Unconditional

/-!
# `KCC`-linearity of the Fourier transform (Remark 4.3)

Section 3 lets `c ∈ fn^b(Ω)` act on integrable functions by `(c ⋆ F)(x, d) = 𝐪 ∫_y c(y) F(x, d - y)`
(`FourierSection3.actRep`; the action of `[c] ∈ KCC`). At a definable point `b`:

* `twistRep b (c ⋆ F) = c ⋆ twistRep b F` exactly (`twistRep_actRep`): the phase `d ↦ d - x·b`
  commutes with the convolution in `d`;
* **`(c f)^(b) = [c] f̂(b)`** in `KCC` (`fourierAt_actRep`), by `FourierSection3.lebIter_actRep`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-- **Pull-backs along maps fixing the head coordinate commute with the head integral.** -/
theorem headIntegral_pull {Q P : ℕ} (K : S.Fn (P+1)) (θ : S.VFPointMap Q P) (θ' : S.VFPointMap (Q+1) (P+1))
    (hθ : ∀ (y : VFType (M := M)) (t : Fin (Q+1) → VFType (M := M)),
      θ'.toFun (Fin.cons y t) = Fin.cons y (θ.toFun t)) :
    (Fn.headIntegral K).pull θ = Fn.headIntegral (K.pull θ') := by
  apply Fn.ext
  intro t
  have hfib : (K.pull θ').fibre t = baseChangeFn (θ.le t) (K.fibre (θ.toFun t)) := by
    apply Fn.ext
    intro y
    have E := le_of_eq' (S.extendVF_cons t y).symm
    have E' := le_of_eq' (S.extendVF_cons (θ.toFun t) y).symm
    calc ((K.pull θ').fibre t).value y
        = krcExt E ((K.pull θ').value (Fin.cons (y 0) t)) := fibre_value_eq_krcExt _ t y
      _ = krcExt E (krcExt (θ'.le _) (K.value (θ'.toFun (Fin.cons (y 0) t)))) := congrArg _ (Fn.value_pull _ _ _)
      _ = krcExt (FourierSection3.Le.trans' E' (extendVF_mono (θ.le t) y))
            (K.value (Fin.cons (y 0) (θ.toFun t))) :=
          (krcExt_comp _ _ _).trans (krcExt_value_congr S K (hθ (y 0) t) _ _)
      _ = krcExt (extendVF_mono (θ.le t) y) (krcExt E' (K.value (Fin.cons (y 0) (θ.toFun t)))) :=
          (krcExt_comp _ _ _).symm
      _ = krcExt (extendVF_mono (θ.le t) y) ((K.fibre (θ.toFun t)).value y) :=
          congrArg _ (fibre_value_eq_krcExt K _ y).symm
      _ = _ := (value_baseChangeFn _ _ y).symm
  calc ((Fn.headIntegral K).pull θ).value t
      = krcExt (θ.le t) ((Fn.headIntegral K).value (θ.toFun t)) := Fn.value_pull _ _ t
    _ = krcExt (θ.le t) ((K.fibre (θ.toFun t)).integral) := congrArg _ (Fn.value_headIntegral K _)
    _ = (baseChangeFn (θ.le t) (K.fibre (θ.toFun t))).integral := (integral_baseChangeFn _ _).symm
    _ = ((K.pull θ').fibre t).integral := congrArg _ hfib.symm
    _ = _ := (Fn.value_headIntegral _ t).symm

/-- The terms of `(y, x, d) ↦ (y, x, d - x · b)`. -/
def actTwTm {m : ℕ} (b : Fin (m+1) → VFType (M := M)) : Fin (m+1+1+1) → PTm M (m+1+1+1) :=
  Fin.lastCases
    (PTm.sub (PTm.proj (Fin.last _))
      (PTm.dot (m+1) (fun i => PTm.proj i.castSucc.succ) (fun i => PTm.const (b i))))
    (fun k => PTm.proj k.castSucc)

variable (S) in
def actTwPM {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real) :
    S.VFPointMap (m+1+1) (m+1+1) :=
  ptmPointMap S (actTwTm b) (fun k => by
    cases k using Fin.lastCases with
    | last =>
      rw [actTwTm, Fin.lastCases_last]
      exact ⟨trivial, PTm.base_dot (zero_mem_base S) _ _ _ (fun _ => trivial) hb⟩
    | cast k => rw [actTwTm, Fin.lastCases_castSucc]; exact trivial)

theorem actTwPM_castSucc {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin (m+1+1+1) → VFType (M := M)) (k : Fin (m+1+1)) : (actTwPM S b hb).toFun z k.castSucc = z k.castSucc := by
  show (actTwTm b k.castSucc).eval z = _
  rw [actTwTm, Fin.lastCases_castSucc]; rfl

theorem actTwPM_last {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin (m+1+1+1) → VFType (M := M)) :
    (actTwPM S b hb).toFun z (Fin.last _) = z (Fin.last _) - ∑ i, z i.castSucc.succ * b i := by
  show (actTwTm b (Fin.last _)).eval z = _
  rw [actTwTm, Fin.lastCases_last]
  show z (Fin.last _) - (PTm.dot (m+1) _ _).eval z = _
  rw [PTm.eval_dot]; rfl

theorem actTw_cons {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (y : VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    (actTwPM S b hb).toFun (Fin.cons y t) = Fin.cons y ((twistPM S b hb).toFun t) := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [actTwPM_last, cons_last_eq, cons_last_eq, twistPM_last]
    simp only [Fin.cons_succ]
  | cast k =>
    rw [actTwPM_castSucc]
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, twistPM_castSucc]

theorem actG_pull_actTw {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (c : S.Fn 0) (F : S.Fn (m+1)) :
    (actG S c F).pull (actTwPM S b hb) = actG S c (twistRep S b hb F) := by
  show (c.pull (headProj S m) * F.pull (shiftPointMap S m)).pull (actTwPM S b hb) =
    c.pull (headProj S m) * (F.pull (twistPM S b hb)).pull (shiftPointMap S m)
  rw [Fn.pull_mul]
  congr 1
  · refine pull_pull_eq' _ _ _ _ (fun z => funext fun _ => ?_)
    show (actTwPM S b hb).toFun z 0 = z 0
    exact actTwPM_castSucc b hb z 0
  · refine pull_pull_congr F _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [twistPM_last]
      show shiftPt ((actTwPM S b hb).toFun z) (Fin.last _) =
        shiftPt z (Fin.last _) - ∑ i, shiftPt z i.castSucc * b i
      simp only [shiftPt, Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [actTwPM_last, show (0 : Fin (m+1+1+1)) = Fin.castSucc 0 from rfl, actTwPM_castSucc]
      ring
    | cast k =>
      rw [twistPM_castSucc]
      show shiftPt ((actTwPM S b hb).toFun z) k.castSucc = shiftPt z k.castSucc
      simp only [shiftPt, Fin.lastCases_castSucc]
      rw [Fin.succ_castSucc, actTwPM_castSucc]

/-- **`(c f) exp_b = c (f exp_b)`** on representatives, exactly. -/
theorem twistRep_actRep {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (c : S.Fn 0) (F : S.Fn (m+1)) :
    twistRep S b hb (actRep S c F) = actRep S c (twistRep S b hb F) := by
  show (S.q • Fn.headIntegral (actG S c F)).pull (twistPM S b hb) = S.q • Fn.headIntegral (actG S c (twistRep S b hb F))
  rw [Fn.pull_smul, headIntegral_pull _ _ (actTwPM S b hb) (actTw_cons b hb), actG_pull_actTw]

/-- `c f` vanishes outside `𝔬(0, α)` when `f` does. -/
theorem XBound.actRep {m : ℕ} {F : S.Fn (m+1)} {α : Values.Gamma (M := M)} (hF : XBound S α F) (c : S.Fn 0) :
    XBound S α (FourierSection3.actRep S c F) := by
  intro z hz
  have h0 : (Fn.headIntegral (actG S c F)).value z = 0 := by
    refine Fn.headIntegral_vanish (fun t => ¬ ∀ i : Fin (m+1), α.val < vval (t i.castSucc)) _ ?_ z hz
    intro w hw
    have hv : (actG S c F).value w = krcExt ((headProj S m).le w) (c.value ((headProj S m).toFun w)) *
        krcExt ((shiftPointMap S m).le w) (F.value ((shiftPointMap S m).toFun w)) :=
      (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _))
    have hF0 : F.value ((shiftPointMap S m).toFun w) = 0 := hF _ (fun h => hw fun i => by
      have := h i
      show α.val < vval (w i.castSucc.succ)
      simpa [shiftPointMap, shiftPt] using this)
    exact hv.trans ((congrArg (_ * ·) ((congrArg (krcExt _) hF0).trans (map_zero _))).trans (mul_zero _))
  have e : (FourierSection3.actRep S c F).value z = S.toPoint z S.q * (Fn.headIntegral (actG S c F)).value z :=
    Fn.value_smul _ _ z
  exact e.trans ((congrArg _ h0).trans (mul_zero _))

/-- **`KCC`-linearity of the Fourier transform** (Remark 4.3): `(c f)^(b) = [c] f̂(b)` for
`c ∈ fn^b(Ω)` and `b` definable. -/
theorem fourierAt_actRep {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    {c : S.Fn 0} (hc : c ∈ fnbOmega S) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) :
    fourierAt b hb (actRep_mem hc hF) (hFX.actRep c) = kccMk S ⟨c, hc⟩ * fourierAt b hb hF hFX := by
  have e : fourierAtRep b hb (actRep_mem hc hF) (hFX.actRep c) = mulBil S ⟨c, hc⟩ (fourierAtRep b hb hF hFX) := by
    apply Subtype.ext
    show lebIter (m+1) (twistRep S b hb (actRep S c F)) = mulOmegaFn S c (lebIter (m+1) (twistRep S b hb F))
    rw [twistRep_actRep, lebIter_actRep]
  exact (congrArg (kccMk S) e).trans (kccMk_mul S _ _).symm

end FourierSection4
