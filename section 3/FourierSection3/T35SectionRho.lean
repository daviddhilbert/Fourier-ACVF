import FourierSection3.T35Section

/-!
# Theorem 3.5: `ρ(s(g)) = g`

For `g` vanishing off `⋃ Φ`, `ρ(s(g)) = g` (`rho_sFn`). Over `S⟨d⟩` the integrand of
`ρ(s(g))(d)` is `y ↦ 𝟙_E(y) 𝟙_𝒪(d - y) g(d)` (the point `y + (d - y)` is `d`): it is
`g(d) 𝟙_{u + 𝔐}` if `d` lies in the member of `Φ` with centre `u` (`gE_fibre_dom`), and `0`
otherwise (`gE_fibre_notdom`). Its integral is `g(d) 𝐪⁻¹` (translation invariance and
`vol(𝔐) = 𝐪⁻¹`), resp. `0`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M} {Φ : CosetFamily S ooSub}

/-- The value of the integrand of `ρ(s(g))(d)` at `y`, in `KRC_{d, y}`. -/
theorem sFn_fibre_value (g : S.Fn 0) (d y : Fin (0+1) → VFType (M := M)) :
    ((((sFn Φ g).pull (sigmaPM S)).fibre d).value y) =
      ((if (fun _ => y 0) ∈ (gEVF Φ).carrier then 1 else 0) *
        (if d 0 - y 0 ∈ OOset then 1 else 0)) *
      (S.extendVF d).toPoint y (g.value d) := by
  let z : Fin (1+1) → VFType (M := M) := Fin.cons (y 0) d
  have hz0 : z 0 = y 0 := rfl
  have hz1 : z 1 = d 0 := rfl
  have hσ : (sigmaPM S).toFun z = ![y 0, d 0 - y 0] := by
    rw [sigmaPM_apply, hz0, hz1]
  have E0 := le_of_eq' (S.extendVF_cons d y).symm
  have hv := fibre_value_eq_krcExt ((sFn Φ g).pull (sigmaPM S)) d y
  have h2 : (S.extendVF z).Le ((S.extendVF d).extendVF y) := E0
  have hsF := krcExt_sFn (Φ := Φ) g ((sigmaPM S).toFun z) (Le.trans' ((sigmaPM S).le z) h2)
  have hadd : (addPM S).toFun ((sigmaPM S).toFun z) = d := by
    rw [addPM_apply, hσ]
    funext i
    rw [fin1_eq_zero i]
    show y 0 - (0 - (d 0 - y 0)) = d 0
    abel
  have hg : krcExt (Le.trans' ((addPM S).le _) (Le.trans' ((sigmaPM S).le z) h2))
      (g.value ((addPM S).toFun ((sigmaPM S).toFun z))) = (S.extendVF d).toPoint y (g.value d) :=
    krcExt_value_congr S g hadd _ _
  have hE : ((fun _ : Fin (0+1) => (sigmaPM S).toFun z 0) ∈ (gEVF Φ).carrier) ↔
      (fun _ : Fin (0+1) => y 0) ∈ (gEVF Φ).carrier := by
    rw [hσ]; exact Iff.rfl
  have hO : ((fun _ : Fin (0+1) => (sigmaPM S).toFun z 1) ∈ (ooVF S).carrier) ↔ d 0 - y 0 ∈ OOset := by
    rw [hσ]; exact Iff.rfl
  calc (((sFn Φ g).pull (sigmaPM S)).fibre d).value y
      = krcExt h2 (((sFn Φ g).pull (sigmaPM S)).value z) := hv
    _ = krcExt h2 (krcExt ((sigmaPM S).le z) ((sFn Φ g).value ((sigmaPM S).toFun z))) :=
        congrArg (krcExt h2) (Fn.value_pull _ _ z)
    _ = krcExt (Le.trans' ((sigmaPM S).le z) h2) ((sFn Φ g).value ((sigmaPM S).toFun z)) :=
        krcExt_comp _ _ _
    _ = ((if (fun _ : Fin (0+1) => (sigmaPM S).toFun z 0) ∈ (gEVF Φ).carrier then 1 else 0) *
          (if (fun _ : Fin (0+1) => (sigmaPM S).toFun z 1) ∈ (ooVF S).carrier then 1 else 0)) *
          krcExt (Le.trans' ((addPM S).le _) (Le.trans' ((sigmaPM S).le z) h2))
            (g.value ((addPM S).toFun ((sigmaPM S).toFun z))) := hsF
    _ = _ := congrArg₂ (· * ·) (congrArg₂ (· * ·) (if_congr hE rfl rfl) (if_congr hO rfl rfl)) hg

/-- **`ρ(s(g)) = g`** for `g` vanishing off `⋃ Φ`. -/
theorem rho_sFn (g : S.Fn 0) (hsupp : ∀ d, d ∉ gDomCarrier Φ → g.value d = 0) :
    rhoFn S (sFn Φ g) = g := by
  apply Fn.ext
  intro d
  let S' := S.extendVF d
  let F := (sFn Φ g).pull (sigmaPM S)
  have hρ : (rhoFn S (sFn Φ g)).value d = S'.q * (F.fibre d).integral :=
    (rhoFn_value _ d).trans (congrArg₂ (· * ·) (krcExt_q _) (Fn.value_headIntegral F d))
  by_cases hd : ∃ u : VFType (M := M), ![(d 0).val, u.val] ∈ gRel Φ
  · obtain ⟨u, hu⟩ := hd
    have hu' : u.val ∈ S'.base.real := gcenter_mem_extend Φ d u hu
    let aff := affVFPointMap S' false (fun _ : Fin (0+1) => u) (fun _ => hu')
    let Bf : S'.Fn 0 := (indicator S' (mmVF S')).pull aff
    have hfib : F.fibre d = g.value d • Bf := by
      apply Fn.ext
      intro y
      have hB : Bf.value y = if y 0 - u ∈ MMset then 1 else 0 :=
        (Fn.value_pull aff (indicator S' (mmVF S')) y).trans
          ((krcExt_indicator_value (mmVF S') (aff.toFun y) (aff.le y)).trans (if_congr Iff.rfl rfl rfl))
      have R : (g.value d • Bf).value y = S'.toPoint y (g.value d) * (if y 0 - u ∈ MMset then 1 else 0) :=
        (Fn.value_smul _ _ y).trans (congrArg _ hB)
      refine (sFn_fibre_value g d y).trans (Eq.trans ?_ R.symm)
      have key := gE_fibre_dom (d 0) (y 0) u hu
      by_cases h1 : (fun _ : Fin (0+1) => y 0) ∈ (gEVF Φ).carrier ∧ d 0 - y 0 ∈ OOset
      · simp only [if_pos h1.1, if_pos h1.2, if_pos (key.mp h1), one_mul, mul_one]
        rfl
      · have h3 : ¬ y 0 - u ∈ MMset := fun h => h1 (key.mpr h)
        simp only [if_neg h3, mul_zero]
        by_cases h4 : (fun _ : Fin (0+1) => y 0) ∈ (gEVF Φ).carrier
        · have h5 : ¬ d 0 - y 0 ∈ OOset := fun h => h1 ⟨h4, h⟩
          simp only [if_neg h5, mul_zero, zero_mul]
        · simp only [if_neg h4, zero_mul]
    have hint : (F.fibre d).integral = g.value d * S'.qInv :=
      calc (F.fibre d).integral = (g.value d • Bf).integral := congrArg _ hfib
        _ = g.value d * Bf.integral := Fn.integral_smul _ _
        _ = g.value d * S'.qInv :=
            congrArg _ ((integral_pull_aff (S := S') false _ _ _).trans (integral_mm (S := S')))
    rw [hρ, hint, mul_comm (g.value d), ← mul_assoc, S'.q_mul_qInv, one_mul]
  · have hfib : F.fibre d = 0 := by
      apply Fn.ext
      intro y
      refine (sFn_fibre_value g d y).trans (Eq.trans ?_ (Fn.value_zero y).symm)
      have hn := gE_fibre_notdom (Φ := Φ) (d 0) (y 0) hd
      by_cases h4 : (fun _ : Fin (0+1) => y 0) ∈ (gEVF Φ).carrier
      · have h5 : ¬ d 0 - y 0 ∈ OOset := fun h => hn ⟨h4, h⟩
        simp only [if_neg h5, mul_zero, zero_mul]
      · simp only [if_neg h4, zero_mul]
    have hd' : d ∉ gDomCarrier Φ := hd
    rw [hρ, hfib, hsupp d hd']
    show S'.q * (Fn.integralHom (S := S') (n := 0)) 0 = 0
    rw [map_zero, mul_zero]

end FourierSection3
