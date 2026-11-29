import FourierSection2.LiftFunctions3
import FourierSection2.Example218Groups

/-!
# Example 2.18: the volumes

The volumes of Convention 2.17 and Example 2.18 as integrals of functions in `fn`:

* one variable: `vol(𝔪) = 𝐪⁻¹`, `vol(𝒰) = 𝐪 - 𝐪⁻¹`, `vol(𝒪) = 𝐪`, `vol_τ(𝒰) = 𝐥`
  (`integral_coneFn`, `integral_unitsFn`, `integral_ballFn`, `integral_tauFn`);
* three variables, in the coordinates `(x, y, z)` of `Ĝ` and with the Haar form `τ = rv(x)⁻¹`:
  **`vol_τ(Î) = 𝐥`** (`integral_iwahoriFn`, `Î = 𝒰 × 𝒪 × 𝔪`) and **`vol_τ(K̂') = 𝐥 𝐪²`**
  (`integral_kPrimeFn`, `K̂' = 𝒰 × 𝒪 × 𝒪`).

Each function is characterized by its values (`Fn.ext`): `[τ(x)]₀ = [rv(x)⁻¹]₀` on the set and
`0` outside.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open SpecialTransformations.Section4 (tupleRV)
open FourierSection2.Example218 (val val_le_iff)

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### `RV`-conditions and the valuation -/

theorem iLe_rv_one_iff (a : VFType (M := M)) :
    iLe (CanonicalRV.encodedRv a).val iRVOne ↔ 1 ≤ val a := by
  have h1 : (CanonicalRV.encodedRv (1 : VFType (M := M))).val = iRVOne := RVCalc.rv_one hM
  rw [← h1, ← Values.vrv_le_iff]
  have := val_le_iff (M := M) 1 a
  rw [map_one] at this
  exact this.symm

theorem iLe_one_rv_iff (a : VFType (M := M)) :
    iLe iRVOne (CanonicalRV.encodedRv a).val ↔ val a ≤ 1 := by
  have h1 : (CanonicalRV.encodedRv (1 : VFType (M := M))).val = iRVOne := RVCalc.rv_one hM
  rw [← h1, ← Values.vrv_le_iff]
  have := val_le_iff (M := M) a 1
  rw [map_one] at this
  exact this.symm

theorem mem_positiveRV_rv (S0 : Set M) (a : VFType (M := M)) :
    ![CanonicalRV.encodedRv a] ∈ (positiveRV S0).carrier ↔ val a < 1 := by
  show ¬ iLe (CanonicalRV.encodedRv a).val iRVOne ↔ _
  rw [iLe_rv_one_iff, not_le]

theorem mem_unitsRV_rv (S0 : Set M) (a : VFType (M := M)) :
    ![CanonicalRV.encodedRv a] ∈ (unitsRV S0).carrier ↔ val a = 1 := by
  show iLe (CanonicalRV.encodedRv a).val iRVOne ∧ iLe iRVOne (CanonicalRV.encodedRv a).val ↔ _
  rw [iLe_rv_one_iff, iLe_one_rv_iff]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

namespace Setting

variable (S : Setting M)

/-! ### The degree-one objects -/

/-- The cone `(RV^{>1}, id, 1)`: its lift is `𝔪`. -/
def coneD : S.DegOne := ⟨positiveRV S.codes, VolumeForm.one _, VolumeObjectGamma.degreeOneCone S.hc _⟩

/-- `(K^×, id, 1)`: its lift is `𝒰`. -/
def unitsD : S.DegOne := ⟨unitsRV S.codes, VolumeForm.one _, VolumeObjectGamma.residueUnits S.hc _⟩

/-- `(K^×, id, τ)`: its lift is `(𝒰, τ)`. -/
def tauD : S.DegOne := ⟨unitsRV S.codes, tauForm S.codes, VolumeObjectGamma.tauUnits S.hc _⟩

theorem krcOf_coneD :
    S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base S.coneD.obj) = S.qInv := S.krcOf_o0

theorem krcOf_unitsD :
    S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base S.unitsD.obj) = S.q - S.qInv := S.krcOf_a0

theorem krcOf_tauD :
    S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base S.tauD.obj) = S.ell := rfl

/-! ### One variable -/

/-- **`vol(𝔪) = 𝐪⁻¹`** (Convention 2.17). -/
theorem integral_coneFn : S.coneD.fn.integral = S.qInv := S.coneD.integral_fn.trans S.krcOf_coneD

/-- **`vol(𝒰) = 𝐪 - 𝐪⁻¹`.** -/
theorem integral_unitsFn : S.unitsD.fn.integral = S.q - S.qInv := S.unitsD.integral_fn.trans S.krcOf_unitsD

/-- **`vol_τ(𝒰) = 𝐥`.** -/
theorem integral_tauFn : S.tauD.fn.integral = S.ell := S.tauD.integral_fn.trans S.krcOf_tauD

/-- **`vol(𝒪) = 𝐪`**: `1_𝒪 = 1_𝔪 + 1_𝒰`. -/
theorem integral_ballFn : (S.coneD.fn + S.unitsD.fn).integral = S.q := by
  rw [Fn.integral_add, integral_coneFn, integral_unitsFn]; ring

/-! ### Three variables: `Î` and `K̂'` -/

/-- The triple `(V₁, V₂, V₃)`. -/
abbrev tri (V₁ V₂ V₃ : S.DegOne) : S.DegTriple := ⟨V₁, V₂, V₃⟩

theorem integral_tri (V₁ V₂ V₃ : S.DegOne) :
    (S.tri V₁ V₂ V₃).fn.integral =
      S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base V₁.obj) *
        S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base V₂.obj) *
          S.krcOf 1 (gammaVolumeBlowupClass S.hc S.codeContext S.base V₃.obj) :=
  (S.tri V₁ V₂ V₃).integral_fn

/-- **`τ · 1_Î`**, `Î = 𝒰 × 𝒪 × 𝔪 = 𝒰 × 𝔪 × 𝔪 ⊔ 𝒰 × 𝒰 × 𝔪`. -/
def iwahoriFn : S.Fn 2 := (S.tri S.tauD S.coneD S.coneD).fn + (S.tri S.tauD S.unitsD S.coneD).fn

/-- **`vol_τ(I) = 𝐥`** (Example 2.18). -/
theorem integral_iwahoriFn : S.iwahoriFn.integral = S.ell := by
  rw [iwahoriFn, Fn.integral_add, integral_tri, integral_tri, krcOf_tauD, krcOf_coneD, krcOf_unitsD]
  have h := S.q_mul_qInv
  linear_combination S.ell * h

/-- **`τ · 1_{K̂'}`**, `K̂' = 𝒰 × 𝒪 × 𝒪`. -/
def kPrimeFn : S.Fn 2 :=
  (S.tri S.tauD S.coneD S.coneD).fn + (S.tri S.tauD S.unitsD S.coneD).fn +
    (S.tri S.tauD S.coneD S.unitsD).fn + (S.tri S.tauD S.unitsD S.unitsD).fn

/-- **`vol_τ(K̂') = 𝐥 𝐪²`** (Example 2.18). -/
theorem integral_kPrimeFn : S.kPrimeFn.integral = S.ell * S.q ^ 2 := by
  rw [kPrimeFn, Fn.integral_add, Fn.integral_add, Fn.integral_add, integral_tri, integral_tri, integral_tri,
    integral_tri, krcOf_tauD, krcOf_coneD, krcOf_unitsD]
  ring

/-! ### Values -/

/-- `rv(x_i)⁻¹ ∈ RV(S⟨x⟩)^×` for `x_i ≠ 0`. -/
def rvInvUnit {n : ℕ} (x : Fin (n+1) → VFType (M := M)) (i : Fin (n+1)) (h : x i ≠ 0) :
    (S.extendVF x).RVUnit :=
  ⟨(CanonicalRV.encodedRv (x i))⁻¹, (S.extendVF x).base_inv_mem
      ((S.extendVF x).C.base.fun_mem Fn.rvMap ![(x i).val] (fun j => by
        fin_cases j; exact S.extendVF_contains x i)),
    inv_ne_zero ((RVOperations.rv_ne_zero (x i)).mpr h)⟩

theorem ne_zero_of_val_eq_one {a : VFType (M := M)} (h : val a = 1) : a ≠ 0 := by
  intro h0; rw [h0, map_zero] at h; exact zero_ne_one h

theorem tri_value_mem (V₂ V₃ : S.DegOne) (x : Fin (2+1) → VFType (M := M)) (hx : val (x 0) = 1)
    (hA : tupleRV x ∈ (S.tri S.tauD V₂ V₃).obj.val.underlying.obj.domain.carrier)
    (h2 : ∀ u h, V₂.ω.value ⟨u, h⟩ = 1) (h3 : ∀ u h, V₃.ω.value ⟨u, h⟩ = 1) :
    (S.tri S.tauD V₂ V₃).fn.value x = (S.extendVF x).rv0 (S.rvInvUnit x 0 (ne_zero_of_val_eq_one hx)) := by
  refine (S.tri S.tauD V₂ V₃).value_fn_mem _ hA ?_
  obtain ⟨h₁, h₂, h₃⟩ := ((S.tri S.tauD V₂ V₃).mem_dom _).mp hA
  rw [DegTriple.form_value _ _ h₁ h₂ h₃, h2, h3, mul_one, mul_one]
  rfl

theorem one_value_eq {S0 : Set M}
    (A : SpecialTransformations.DefinableGeometry.DefSet (SpecialTransformations.Section4.rawRVSpace (M := M) 1) S0)
    (u) (h : u ∈ A.carrier) : (VolumeForm.one A).value ⟨u, h⟩ = 1 := VolumeForm.one_value A _

/-- **`τ · 1_Î` on `Î`**: the value at `(x, y, z) ∈ 𝒰 × 𝒪 × 𝔪` is `[rv(x)⁻¹]₀`. -/
theorem iwahoriFn_value_mem (x : Fin (2+1) → VFType (M := M))
    (hx : val (x 0) = 1 ∧ val (x 1) ≤ 1 ∧ val (x 2) < 1) :
    S.iwahoriFn.value x = (S.extendVF x).rv0 (S.rvInvUnit x 0 (ne_zero_of_val_eq_one hx.1)) := by
  obtain ⟨h0, h1, h2⟩ := hx
  rw [iwahoriFn, Fn.value_add]
  rcases lt_or_eq_of_le h1 with h1 | h1
  · have hA : tupleRV x ∈ (S.tri S.tauD S.coneD S.coneD).obj.val.underlying.obj.domain.carrier :=
      ((S.tri S.tauD S.coneD S.coneD).mem_dom _).mpr ⟨(mem_unitsRV_rv _ _).mpr h0,
        (mem_positiveRV_rv _ _).mpr h1, (mem_positiveRV_rv _ _).mpr h2⟩
    have hB : tupleRV x ∉ (S.tri S.tauD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier := by
      rw [DegTriple.mem_dom]
      rintro ⟨_, hu, _⟩
      exact absurd ((mem_unitsRV_rv _ _).mp hu) (ne_of_lt h1)
    rw [S.tri_value_mem _ _ x h0 hA (one_value_eq _) (one_value_eq _),
      (S.tri S.tauD S.unitsD S.coneD).value_fn_not_mem hB, add_zero]
  · have hA : tupleRV x ∈ (S.tri S.tauD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier :=
      ((S.tri S.tauD S.unitsD S.coneD).mem_dom _).mpr ⟨(mem_unitsRV_rv _ _).mpr h0,
        (mem_unitsRV_rv _ _).mpr h1, (mem_positiveRV_rv _ _).mpr h2⟩
    have hB : tupleRV x ∉ (S.tri S.tauD S.coneD S.coneD).obj.val.underlying.obj.domain.carrier := by
      rw [DegTriple.mem_dom]
      rintro ⟨_, hu, _⟩
      exact absurd ((mem_positiveRV_rv _ _).mp hu) (by rw [h1]; exact lt_irrefl 1)
    rw [S.tri_value_mem _ _ x h0 hA (one_value_eq _) (one_value_eq _),
      (S.tri S.tauD S.coneD S.coneD).value_fn_not_mem hB, zero_add]

/-- **`τ · 1_Î` vanishes off `Î`.** -/
theorem iwahoriFn_value_not_mem (x : Fin (2+1) → VFType (M := M))
    (hx : ¬ (val (x 0) = 1 ∧ val (x 1) ≤ 1 ∧ val (x 2) < 1)) : S.iwahoriFn.value x = 0 := by
  rw [iwahoriFn, Fn.value_add]
  have hA : tupleRV x ∉ (S.tri S.tauD S.coneD S.coneD).obj.val.underlying.obj.domain.carrier := by
    rw [DegTriple.mem_dom]
    rintro ⟨h0, h1, h2⟩
    exact hx ⟨(mem_unitsRV_rv _ _).mp h0, ((mem_positiveRV_rv _ _).mp h1).le, (mem_positiveRV_rv _ _).mp h2⟩
  have hB : tupleRV x ∉ (S.tri S.tauD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier := by
    rw [DegTriple.mem_dom]
    rintro ⟨h0, h1, h2⟩
    exact hx ⟨(mem_unitsRV_rv _ _).mp h0, ((mem_unitsRV_rv _ _).mp h1).le, (mem_positiveRV_rv _ _).mp h2⟩
  rw [(S.tri S.tauD S.coneD S.coneD).value_fn_not_mem hA,
    (S.tri S.tauD S.unitsD S.coneD).value_fn_not_mem hB, add_zero]

end Setting

end FourierSection2
