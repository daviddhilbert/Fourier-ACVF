import FourierSection2.Setting

/-!
# `Γ(S)` is a subgroup of `Γ`

`Γ(S)` is the set of `Γ`-points definable over `S` (`S` equals its definable closure,
`Setting.closureBase_base`). It is a subgroup of `Γ`: for `γ, δ ∈ Γ(S)` the `RV`-preimage of
`γ δ⁻¹` is the projection of `{(t, u, w) : t · u = w, u ∈ rv⁻¹… δ, w ∈ … γ}`, and the graph of
the multiplication of `RV` is `∅`-definable by an equality formula.

This is used for the remark on bounded supports with an open polydisc whose radius is in
`Γ(S)` (`Supports.lean`); no dependency states it.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters

namespace FourierSection2

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

omit hM in
/-- The graph `{(t, u, w) : t · u = w}` of the multiplication of `RV` is `∅`-definable. -/
theorem rvMul_graph_definable (A : Set M) :
    SpecialTransformations.Section3.DefinableOver A (fun _ : Fin 3 => .rv)
      {z | (∀ i, iRV (z i)) ∧ iRVMul (z 0) (z 1) = z 2} := by
  let p : Parameters A := ⟨0, Fin.elim0, (fun _ => .vf), (fun i => i.elim0), (fun i => i.elim0)⟩
  let ts : Fin 2 → LRV.Term (Fin 0 ⊕ Fin 3) := ![.var (.inr 0), .var (.inr 1)]
  let φ : LRV.BoundedFormula (Fin 0) 3 := pEqG (Term.func Fn.rvMul ts) (.var (.inr 2))
  have hw : WellSorted p.sorts (fun _ : Fin 3 => .rv) φ := by
    refine wellSorted_pEqG _ _ (s := .rv) ?_ rfl
    rfl
  refine ⟨p, φ, hw, ?_⟩
  ext z
  have he : (fun i => (ts i).realize (Sum.elim (Fin.elim0 : Fin 0 → M) z)) = ![z 0, z 1] := by
    funext i
    fin_cases i <;> rfl
  change ((∀ i, iRV (z i)) ∧ iRVMul (z 0) (z 1) = z 2) ↔
    (∀ i, iRV (z i)) ∧ Structure.funMap (L := LRV) Fn.rvMul
      (fun i => (ts i).realize (Sum.elim (Fin.elim0 : Fin 0 → M) z)) = z 2
  rw [he]
  rfl

theorem mem_gammaPullback_singleton_iff {t : M} {γ : Values.Gamma (M := M)} :
    t ∈ Values.gammaPullback {γ} ↔
      ∃ ht : iRV t, ∃ _ : t ≠ iRVZero, Values.vrv ⟨t, ht⟩ = γ.val := by
  constructor
  · rintro ⟨ht, h0, hγ⟩
    exact ⟨ht, h0, congrArg Subtype.val hγ⟩
  · rintro ⟨ht, h0, he⟩
    exact ⟨ht, h0, Subtype.ext he⟩

/-- Every value has a nonzero `RV`-preimage. -/
theorem exists_rv_of_gamma (γ : Values.Gamma (M := M)) :
    ∃ t : M, ∃ ht : iRV t, t ≠ iRVZero ∧ Values.vrv ⟨t, ht⟩ = γ.val := by
  obtain ⟨u, hu⟩ := Values.vrv_surjective γ.val
  have h0 : u.val ≠ iRVZero := fun h => γ.property (hu ▸ (Values.vrv_eq_infinity_iff u).mpr h)
  exact ⟨u.val, u.property, h0, hu⟩

/-- **Quotients of definable values are definable**: if `γ, δ` are definable over `B`, so is
`γ δ⁻¹`. -/
theorem gammaDefinableClosure_div (B : Base (M := M)) {γ δ : Values.Gamma (M := M)}
    (hγ : GammaDefinableClosureAtBase B γ) (hδ : GammaDefinableClosureAtBase B δ) :
    GammaDefinableClosureAtBase B (γ * δ⁻¹) := by
  have hG := real_definableOverBase B _ _ (rvMul_graph_definable (M := M) B.real)
  have hδ' := DefinableOverBase.preimage_real hδ (fun _ : Fin 3 => .rv) (fun _ : Fin 1 => (1 : Fin 3))
  have hγ' := DefinableOverBase.preimage_real hγ (fun _ : Fin 3 => .rv) (fun _ : Fin 1 => (2 : Fin 3))
  have hp := ((hG.inter hδ').inter hγ').image_real (fun _ : Fin 1 => (0 : Fin 3))
  change DefinableOverBase B (fun _ : Fin 1 => .rv) {z | z 0 ∈ Values.gammaPullback {γ * δ⁻¹}}
  convert hp using 1
  all_goals try rfl
  ext z
  constructor
  · intro hz
    obtain ⟨ht, ht0, htv⟩ := mem_gammaPullback_singleton_iff.mp hz
    obtain ⟨u, hu, hu0, huv⟩ := exists_rv_of_gamma δ
    have hw : iRV (iRVMul (z 0) u) := rv_mul_mem hM ht hu
    have hw0 : iRVMul (z 0) u ≠ iRVZero := fun h => ((rv_mul_eq_zero_of_model hM ht hu).mp h).elim ht0 hu0
    have hwv : Values.vrv ⟨iRVMul (z 0) u, hw⟩ = γ.val := by
      rw [Values.vrv_mul ⟨z 0, ht⟩ ⟨u, hu⟩, htv, huv, ← Values.gamma_val_mul, inv_mul_cancel_right]
    have hs : ∀ i, iRV ((![z 0, u, iRVMul (z 0) u] : Fin 3 → M) i) := by
      intro i; fin_cases i
      · exact ht
      · exact hu
      · exact hw
    refine ⟨![z 0, u, iRVMul (z 0) u], ⟨⟨⟨hs, rfl⟩, ?_, hs⟩, ?_, hs⟩, ?_⟩
    · exact mem_gammaPullback_singleton_iff.mpr ⟨hu, hu0, huv⟩
    · exact mem_gammaPullback_singleton_iff.mpr ⟨hw, hw0, hwv⟩
    · funext i; fin_cases i; rfl
  · rintro ⟨w, ⟨⟨⟨hs, hmul⟩, hδw, _⟩, hγw, _⟩, he⟩
    have hz : w 0 = z 0 := congrFun he 0
    obtain ⟨hu, hu0, huv⟩ := mem_gammaPullback_singleton_iff.mp hδw
    obtain ⟨hw, hw0, hwv⟩ := mem_gammaPullback_singleton_iff.mp hγw
    show z 0 ∈ Values.gammaPullback {γ * δ⁻¹}
    rw [← hz]
    have ht0 : w 0 ≠ iRVZero := by
      intro h
      apply hw0
      change w 2 = iRVZero
      rw [← hmul, h]
      exact rv_mul_zero_left_of_model hM (hs 1)
    refine mem_gammaPullback_singleton_iff.mpr ⟨hs 0, ht0, ?_⟩
    have hprod : Values.vrv ⟨w 0, hs 0⟩ * δ.val = γ.val := by
      rw [← huv]
      have hm : (⟨iRVMul (w 0) (w 1), rv_mul_mem hM (hs 0) (hs 1)⟩ : CanonicalRV.RVSort M) =
          ⟨w 2, hs 2⟩ := Subtype.ext hmul
      exact (Values.vrv_mul ⟨w 0, hs 0⟩ ⟨w 1, hs 1⟩).symm.trans ((congrArg Values.vrv hm).trans hwv)
    let τ : Values.Gamma (M := M) := ⟨Values.vrv ⟨w 0, hs 0⟩, fun h =>
      ht0 ((Values.vrv_eq_infinity_iff _).mp h)⟩
    have hτ : τ * δ = γ := Subtype.ext hprod
    have : τ = γ * δ⁻¹ := eq_mul_inv_of_mul_eq hτ
    exact congrArg Subtype.val this

namespace Setting

theorem mem_gamma_iff (S : Setting M) (γ : Values.Gamma (M := M)) :
    γ ∈ S.base.gamma ↔ GammaDefinableClosureAtBase S.base γ := by
  constructor
  · exact gamma_name_definable S.base γ
  · intro h
    have hb := congrArg Base.gamma S.closureBase_base
    rw [← hb]
    exact h

/-- **`Γ(S)` is a subgroup of `Γ`.** -/
def gammaSubgroup (S : Setting M) : Subgroup (Values.Gamma (M := M)) :=
  Subgroup.ofDiv S.base.gamma ⟨S.γ, S.hγ⟩ (fun γ hγ δ hδ =>
    (S.mem_gamma_iff _).mpr (by
      exact gammaDefinableClosure_div S.base ((S.mem_gamma_iff γ).mp hγ) ((S.mem_gamma_iff δ).mp hδ)))

@[simp] theorem mem_gammaSubgroup (S : Setting M) (γ : Values.Gamma (M := M)) :
    γ ∈ S.gammaSubgroup ↔ γ ∈ S.base.gamma := Iff.rfl

theorem gamma_mul_mem (S : Setting M) {γ δ : Values.Gamma (M := M)}
    (hγ : γ ∈ S.base.gamma) (hδ : δ ∈ S.base.gamma) : γ * δ ∈ S.base.gamma :=
  S.gammaSubgroup.mul_mem hγ hδ

theorem gamma_inv_mem (S : Setting M) {γ : Values.Gamma (M := M)}
    (hγ : γ ∈ S.base.gamma) : γ⁻¹ ∈ S.base.gamma :=
  S.gammaSubgroup.inv_mem hγ

theorem gamma_one_mem (S : Setting M) : (1 : Values.Gamma (M := M)) ∈ S.base.gamma :=
  S.gammaSubgroup.one_mem

/-- **`Γ(S)` is unbounded below**: below every `c ∈ Γ(S)` there is an element of `Γ(S)`. -/
theorem exists_gamma_lt (S : Setting M) {c : Values.Gamma (M := M)} (hc : c ∈ S.base.gamma) :
    ∃ γ ∈ S.base.gamma, γ < c :=
  ⟨c * S.γ⁻¹, S.gamma_mul_mem hc (S.gamma_inv_mem S.hγ),
    mul_lt_of_lt_one_right' c (inv_lt_one'.mpr S.hγ1)⟩

/-- **`Γ(S)` is unbounded above.** -/
theorem exists_gamma_gt (S : Setting M) {c : Values.Gamma (M := M)} (hc : c ∈ S.base.gamma) :
    ∃ γ ∈ S.base.gamma, c < γ :=
  ⟨c * S.γ, S.gamma_mul_mem hc S.hγ, lt_mul_of_one_lt_right' c S.hγ1⟩

end Setting

end FourierSection2
