import FourierSection5.DistBall

/-!
# Definition 5.11: vanishing, essential points and the support of a distribution

* `Predist.VanishesAt D a γ`: `𝔡(a', γ') = 0` for every `a' ∈ 𝔬(a, γ)` and every `γ' ≥ γ` (over every base
  containing `a'`, `γ'`); `Predist.Vanishes D a`: for some `γ`; `Predist.supp D`: the essential points.
* `dist_eq_zero_of_vanishesAt`: **if `𝔡` vanishes at `a` with radius `γ`, then `𝔡'(f) = 0` for every
  `f ∈ 𝒮_n` vanishing outside `𝔬(a, γ)`** (the consequence of Definition 5.5 stated in Definition 5.11).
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

variable {m : ℕ} {S : Setting M}

/-- **`𝔡` vanishes on `𝔬(a, γ)` at all radii `≥ γ`.** -/
def Predist.VanishesAt (D : Predist S m) (a : Fin (m+1) → VFType (M := M)) (γ : Values.Gamma (M := M)) : Prop :=
  ∀ (T : Setting M) (h : S.Le T) (a' : Fin (m+1) → VFType (M := M)) (ha' : ∀ i, (a' i).val ∈ T.base.real),
    (∀ i, γ.val < vval (a' i - a i)) → ∀ (γ' : Values.Gamma (M := M)) (hγ' : γ' ∈ T.base.gamma), γ ≤ γ' →
      D.val h γ' hγ' a' ha' = 0

/-- **`𝔡` vanishes at `a`** (Definition 5.11). -/
def Predist.Vanishes (D : Predist S m) (a : Fin (m+1) → VFType (M := M)) : Prop :=
  ∃ γ : Values.Gamma (M := M), D.VanishesAt a γ

/-- **The support of `𝔡`**: its essential points (Definition 5.11). -/
def Predist.supp (D : Predist S m) : Set (Fin (m+1) → VFType (M := M)) := {a | ¬ D.Vanishes a}

theorem Predist.VanishesAt.mono {D : Predist S m} {a : Fin (m+1) → VFType (M := M)} {γ δ : Values.Gamma (M := M)}
    (h : D.VanishesAt a γ) (hle : γ ≤ δ) : D.VanishesAt a δ := fun T hT a' ha' ha γ' hγ' hδ =>
  h T hT a' ha' (fun i => lt_of_le_of_lt (show γ.val ≤ δ.val from hle) (ha i)) γ' hγ' (hle.trans hδ)

theorem baseChangeFn_zero' {T T' : Setting M} (h : T.Le T') {n : ℕ} : baseChangeFn h (0 : T.Fn n) = 0 :=
  Fn.ext fun x => (value_baseChangeFn h 0 x).trans ((congrArg _ (Fn.value_zero x)).trans ((map_zero _).trans
    (Fn.value_zero x).symm))

theorem valK_zero' {T : Setting M} (h0 : AlmostIntRep T (0 : T.Fn (m+1))) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) : valK T h0 a ha = 0 := by
  have e : (⟨valueAt T a ha (0 : T.Fn (m+1)), valueAt_mem_of_almost h0 a ha⟩ : fnbOmega T) = 0 :=
    Subtype.ext (Fn.pull_zero _)
  exact (congrArg (kccMk T) e).trans (map_zero _)

/-- The value of `f` vanishes at points where `F(x, ·)` vanishes. -/
theorem valK_eq_zero_of_vanish {T : Setting M} {F : T.Fn (m+1)} (hF : AlmostIntRep T F)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (hz : ∀ z : Fin (m+1+1) → VFType (M := M), (∀ i : Fin (m+1), z i.castSucc = a i) → F.value z = 0) :
    valK T hF a ha = 0 := by
  have e : valueAt T a ha F = 0 := by
    apply Fn.ext
    intro d
    refine (Fn.value_pull _ _ d).trans ?_
    rw [hz _ (fun i => prependPM_castSucc a ha d i), map_zero]
    exact (Fn.value_zero d).symm
  exact (congrArg (kccMk T) (Subtype.ext e)).trans (map_zero _)

set_option maxHeartbeats 1000000 in
/-- **`𝔡'(f) = 0` for `f ∈ 𝒮_n` vanishing outside `𝔬(a, γ)`, `γ ∈ Γ(S)`, when `𝔡` vanishes on `𝔬(a, γ)` at all
radii `≥ γ`** (Definition 5.11; the radius `γ` is taken in `Γ(S)`, so that the bound `β` of Definition 5.5 can be
chosen `≥ γ`). -/
theorem dist_eq_zero_of_vanishesAt (D : Predist S m) {a : Fin (m+1) → VFType (M := M)} {γ : Values.Gamma (M := M)}
    (hγ : γ ∈ S.base.gamma) (hv : D.VanishesAt a γ) {F : S.Fn (m+1)} (hF : SchwartzRep S F)
    (hsupp : ∀ z : Fin (m+1+1) → VFType (M := M), ¬ (∀ i : Fin (m+1), γ.val < vval (z i.castSucc - a i)) →
      F.value z = 0) :
    dist D.toPreData F hF = 0 := by
  obtain ⟨d⟩ := exists_distData hF
  have hβ : max γ d.β ∈ S.base.gamma := by
    rcases le_total γ d.β with h | h
    · rw [max_eq_right h]; exact d.hβ
    · rw [max_eq_left h]; exact hγ
  rw [dist_eq D hF d.hα hβ d.hβ d.xb d.uc (le_max_right _ _) d.le]
  unfold distVal
  have hFa := almostIntRep_of_mem hF.1
  have hG := D.almostInt_at (FourierSection3.Le.refl' S) (max γ d.β) hβ
  have hz0 : (0 : S.Fn (m+1)) ∈ intRepSubmodule S m := Submodule.zero_mem _
  have h0 : integralIfn (S := S) m (Submodule.Quotient.mk
      ⟨distRep D.toPreData F d.α d.hα (max γ d.β) hβ, distRep_mem D.toPreData hF.1 d.α d.hα (max γ d.β) hβ⟩) = 0 := by
    refine (integralIfn_congr _ hz0 ?_).trans ?_
    · refine lastInv_sub_of_valK (almostIntRep_mulRep hFa (hG.restrA _)) (almostIntRep_of_mem hz0) (fun x => ?_)
      have hV := S.le_extendVF x
      have hxV := S.extendVF_contains x
      have hFV := hFa.baseChange hV
      have hGV := hG.baseChange hV
      have e1 : baseChangeFn hV (distRep D.toPreData F d.α d.hα (max γ d.β) hβ) =
          FourierSection4.mulRep (S.extendVF x) (baseChangeFn hV F)
            (restrA (S.extendVF x) (ball0 (S.extendVF x) m d.α (hV.gamma d.hα))
              (baseChangeFn hV (D.slAt (FourierSection3.Le.refl' S) (max γ d.β) hβ))) :=
        (baseChangeFn_mulRep hV _ _).trans (congrArg _ (baseChangeFn_restrA_ballT hV _ _ d.α d.hα _))
      rw [valK_congr e1 _ (almostIntRep_mulRep hFV (hGV.restrA _)), valK_congr (baseChangeFn_zero' hV) _
        (almostIntRep_of_mem (Submodule.zero_mem _)), valK_zero', valK_mulRep hFV (hGV.restrA _)]
      rcases Classical.em (∀ i, γ.val < vval (x i - a i)) with hx | hx
      · have hD : valK (S.extendVF x) (hGV.restrA (ball0 (S.extendVF x) m d.α (hV.gamma d.hα))) x hxV = 0 := by
          by_cases hx0 : x ∈ (ball0 (S.extendVF x) m d.α (hV.gamma d.hα)).carrier
          · refine (valK_restrA_mem hGV _ x hxV hx0).trans ?_
            refine (valK_congr (baseChangeFn_comp _ _ _) hGV (D.almostInt_at hV _ (hV.gamma hβ)) x hxV).trans ?_
            exact hv (S.extendVF x) hV x hxV hx _ (hV.gamma hβ) (le_max_left _ _)
          · exact valK_restrA_not_mem hGV _ x hxV hx0
        exact (congrArg (valK (S.extendVF x) hFV x hxV * ·) hD).trans (mul_zero _)
      · have hF0 := valK_eq_zero_of_vanish hFV x hxV (fun z hz => by
          rw [value_baseChangeFn, hsupp z (fun h => hx fun i => by rw [← hz i]; exact h i), map_zero])
        exact (congrArg (· * valK (S.extendVF x) (hGV.restrA (ball0 (S.extendVF x) m d.α (hV.gamma d.hα))) x hxV)
          hF0).trans (zero_mul _)
    · exact (congrArg (integralIfn (S := S) m) (Submodule.Quotient.mk_zero _)).trans (map_zero _)
  rw [h0, smul_zero]

end FourierSection5
