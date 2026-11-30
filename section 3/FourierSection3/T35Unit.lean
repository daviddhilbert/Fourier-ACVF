import FourierSection3.T35Ring

/-!
# Theorem 3.5: the unit

`𝟙_{𝔐×𝔐}(t, s) = 𝟙_𝔐(t) 𝟙_𝔐(s)` lies in `fn(K)[Ω]` (`oneK_mem`) and `ρ(𝟙_{𝔐×𝔐}) = 𝟙_𝔐`
(`rho_oneK`): over `S⟨d⟩` the integrand `y ↦ 𝟙_𝔐(y) 𝟙_𝔐(d - y)` is `𝟙_𝔐(d) 𝟙_𝔐`, of integral
`𝟙_𝔐(d) 𝐪⁻¹`. Hence the unit of `fn(K)[Ω]/(fn¹(K)[Ω] + 𝒜)` is the class of `𝟙_{𝔐×𝔐}`
(`kq_one_eq`).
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

variable (S : Setting M)

/-- **`𝟙_{𝔐×𝔐}(t, s) = 𝟙_𝔐(t) 𝟙_𝔐(s)`.** -/
def oneKFn : S.Fn 1 := (indicator S (mmVF S)).pull (pr0PM S) * (indicator S (mmVF S)).pull (pr1PM S)

variable {S}

theorem krcExt_oneKFn {T : Setting M} (x : Fin (1+1) → VFType (M := M)) (h : (S.extendVF x).Le T) :
    krcExt h ((oneKFn S).value x) =
      (if x 0 ∈ MMset then 1 else 0) * (if x 1 ∈ MMset then 1 else 0) := by
  have i0 := krcExt_pull_indicator (mmVF S) (pr0PM S) x h
  have i1 := krcExt_pull_indicator (mmVF S) (pr1PM S) x h
  rw [pr0PM_apply] at i0
  rw [pr1PM_apply] at i1
  exact (congrArg (krcExt h) (Fn.value_mul _ _ x)).trans ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (i0.trans (if_congr Iff.rfl rfl rfl)) (i1.trans (if_congr Iff.rfl rfl rfl))))

theorem oneKFn_value (x : Fin (1+1) → VFType (M := M)) :
    (oneKFn S).value x = (if x 0 ∈ MMset then 1 else 0) * (if x 1 ∈ MMset then 1 else 0) := by
  have h := krcExt_oneKFn (S := S) x (Le.refl' (S.extendVF x))
  rw [krcExt_refl] at h
  exact h

theorem mm_shift_iff (a e : VFType (M := M)) (he : e ∈ MMset) : a ∈ MMset ↔ a - e ∈ MMset :=
  ⟨fun h => MMset_sub h he, fun h => by
    have : a = (a - e) - (-e) := by abel
    rw [this]; exact MMset_sub h ((neg_mem_MMset_iff e).mpr he)⟩

theorem oneK_firstInv : FirstInv S MMset (oneKFn S) := by
  intro x x' e he h1 h0 h h'
  have hA : x 0 ∈ MMset ↔ x' 0 ∈ MMset := by rw [h0]; exact mm_shift_iff (x 0) e he
  have hB : x 1 ∈ MMset ↔ x' 1 ∈ MMset := by rw [h1]
  exact (krcExt_oneKFn x h).trans ((congrArg₂ (· * ·) (if_congr hA rfl rfl) (if_congr hB rfl rfl)).trans
    (krcExt_oneKFn x' h').symm)

theorem oneK_lastInv : LastInv S MMset (oneKFn S) := by
  intro x x' e he hin hlast h h'
  have h0 : x' 0 = x 0 := hin 0
  have h1 : x' 1 = x 1 - e := hlast
  have hA : x 0 ∈ MMset ↔ x' 0 ∈ MMset := by rw [h0]
  have hB : x 1 ∈ MMset ↔ x' 1 ∈ MMset := by rw [h1]; exact mm_shift_iff (x 1) e he
  exact (krcExt_oneKFn x h).trans ((congrArg₂ (· * ·) (if_congr hA rfl rfl) (if_congr hB rfl rfl)).trans
    (krcExt_oneKFn x' h').symm)

variable (S) in
theorem mm_finMCosets : FinMCosets S (mmVF S) := by
  refine ⟨{0}, fun x => ⟨fun h => ⟨0, Finset.mem_singleton_self _, ?_⟩, fun ⟨c, hc, h⟩ => ?_⟩⟩
  · rw [sub_zero]; exact (mem_mmVF S x).mp h
  · rw [Finset.mem_singleton.mp hc, sub_zero] at h; exact (mem_mmVF S x).mpr h

/-- **`𝟙_{𝔐×𝔐} ∈ fn(K)[Ω]`.** -/
theorem oneK_mem : oneKFn S ∈ fnKOfin S := by
  refine ⟨⟨fun x hx => ?_, oneK_firstInv, oneK_lastInv⟩, mmVF S, mm_finMCosets S, fun x hx => ?_⟩
  · have h1 : x 1 ∉ MMset := fun h => hx (MMset_subset_OOset h)
    rw [oneKFn_value]; simp only [if_neg h1, mul_zero]
  · have h0 : x 0 ∉ MMset := fun h => hx ((mem_mmVF S _).mpr h)
    rw [oneKFn_value]; simp only [if_neg h0, zero_mul]

/-- **`ρ(𝟙_{𝔐×𝔐}) = 𝟙_𝔐`.** -/
theorem rho_oneK : rhoFn S (oneKFn S) = indicator S (mmVF S) := by
  apply Fn.ext
  intro d
  let S' := S.extendVF d
  let F := (oneKFn S).pull (sigmaPM S)
  let c := (indicator S (mmVF S)).value d
  have hfib : F.fibre d = c • indicator S' (mmVF S') := by
    apply Fn.ext
    intro y
    let z : Fin (1+1) → VFType (M := M) := Fin.cons (y 0) d
    have E0 : (S.extendVF z).Le (S'.extendVF y) := le_of_eq' (S.extendVF_cons d y).symm
    have hσ : (sigmaPM S).toFun z = ![y 0, d 0 - y 0] := by
      rw [sigmaPM_apply]; rfl
    have L : (F.fibre d).value y = (if y 0 ∈ MMset then 1 else 0) * (if d 0 - y 0 ∈ MMset then 1 else 0) := by
      refine (fibre_value_eq_krcExt F d y).trans ?_
      refine (congrArg (krcExt E0) (Fn.value_pull _ _ z)).trans ((krcExt_comp _ _ _).trans ?_)
      refine (krcExt_oneKFn _ _).trans ?_
      rw [hσ]; rfl
    have hc : S'.toPoint y c = if d 0 ∈ MMset then 1 else 0 :=
      (krcExt_indicator_value (mmVF S) d (S'.le_extendVF y)).trans (if_congr Iff.rfl rfl rfl)
    have R : (c • indicator S' (mmVF S')).value y =
        (if d 0 ∈ MMset then 1 else 0) * (if y 0 ∈ MMset then 1 else 0) := by
      refine (Fn.value_smul _ _ y).trans (congrArg₂ (· * ·) hc ?_)
      rw [indicator_mm_value]
    rw [L, R]
    by_cases hd : d 0 ∈ MMset
    · by_cases hy : y 0 ∈ MMset
      · simp only [if_pos hd, if_pos hy, if_pos (MMset_sub hd hy)]
      · have hdy : d 0 - y 0 ∉ MMset := fun h => hy (by
          have : y 0 = d 0 - (d 0 - y 0) := by abel
          rw [this]; exact MMset_sub hd h)
        simp only [if_neg hy, if_neg hdy, mul_zero]
    · by_cases hy : y 0 ∈ MMset
      · have hdy : d 0 - y 0 ∉ MMset := fun h => hd (by
          have : d 0 = (d 0 - y 0) + y 0 := by abel
          rw [this]; exact MMset_add h hy)
        simp only [if_neg hd, if_neg hdy, mul_zero, zero_mul]
      · simp only [if_neg hd, if_neg hy, mul_zero, zero_mul]
  have hint : (F.fibre d).integral = c * S'.qInv :=
    (congrArg Fn.integral hfib).trans ((Fn.integral_smul _ _).trans (congrArg _ (integral_mm (S := S'))))
  calc (rhoFn S (oneKFn S)).value d = S'.q * (F.fibre d).integral := rhoFn_value' _ d
    _ = S'.q * (c * S'.qInv) := congrArg _ hint
    _ = c := by rw [mul_comm c, ← mul_assoc, S'.q_mul_qInv, one_mul]

variable (S)

/-- `𝟙_{𝔐×𝔐}` as an element of `fn(K)[Ω]`. -/
def oneK : fnKOfin S := ⟨oneKFn S, oneK_mem⟩

/-- **The unit of `fn(K)[Ω]/(fn¹(K)[Ω] + 𝒜)` is the class of `𝟙_{𝔐×𝔐}`.** -/
theorem kq_one_eq : (1 : KQ S) = Submodule.Quotient.mk (oneK S) := by
  apply (theorem_3_5 S).injective
  refine ((theorem_3_5 S).apply_symm_apply 1).trans ?_
  show (1 : KCC S) = kccMk S (rho S (oneK S))
  have h : rho S (oneK S) = oneOmega S := Subtype.ext rho_oneK
  rw [h]; rfl

end FourierSection3
