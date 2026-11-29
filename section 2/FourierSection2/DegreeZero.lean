import FourierSection2.FnUnit
import Integration7.GammaVolumeDensityRescaling
import Integration7.ScalarRVAlgebra

/-!
# The classes `[r]₀` in `KRC`

For `r ∈ RV(S)^×`, `[r]₀ ∈ 𝐊₊ µRV[0]` is the class of one point with the form `r`,
with `[(U, f, rω)] = [r]₀ [(U, f, ω)]` and `[r]₀ [r']₀ = [r r']₀`. Here these classes are taken
in `KRC`, where all the later sections use them: `rv0 r = [({1}, id, r)] √u⁻¹ · 𝐪`, the image of
`[r]₀ = [r]₀ [1]₁ · [1]₁⁻¹`. Proved: `krcOf_rescale` (`[(U, f, rω)] √u⁻ᵏ = rv0 r · [(U, f, ω)] √u⁻ᵏ`),
`rv0_mul`, `rv0_one`. The rescaling of positive objects and its Γ-certificate are upstream
(`GammaVolumeObjects.rescale`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

/-- An element `r ∈ RV(S)^×`. -/
structure RVUnit (S : Setting M) where
  val : CanonicalRV.RVSort M
  mem : val.val ∈ (S.C.base : Set M)
  ne_zero : val ≠ 0

variable (S : Setting M)

theorem RVUnit.mem_codes {S : Setting M} (r : S.RVUnit) : r.val.val ∈ S.codes :=
  gamma_named_code_context_base S.C S.Ξ S.hΞ r.mem

theorem RVUnit.mem_closure {S : Setting M} (r : S.RVUnit) :
    r.val.val ∈ Substructure.closure LRV S.base.real :=
  Substructure.subset_closure r.mem

/-- `(U, f, rω)` for a positive object `U = (U, f, ω)` over `S`. -/
def rescaleObj {p : ℕ} (V : GammaVolumeObjects S.base S.codes p) (r : S.RVUnit) :
    GammaVolumeObjects S.base S.codes p :=
  V.rescale S.hc r.val r.mem_codes r.mem_closure r.ne_zero

/-- A positive object as an object of `µRV[p+1]`. -/
abbrev toObj {p : ℕ} (V : GammaVolumeObjects S.base S.codes p) : S.RVObjects (p+1) :=
  ⟨V.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr V.property⟩

/-- **`[r]₀` in `KRC`**: `[({1}, id, r)] √u⁻¹ · 𝐪`. -/
def rv0 (r : S.RVUnit) : S.KRC := S.krcOf (0+1) (S.rvClass (S.toObj (S.rescaleObj S.pointCoef r))) * S.q

theorem krcOf_point : S.krcOf (0+1) (S.rvClass (S.toObj S.pointCoef)) = S.qInv := by
  show KRCRing.ofDegree _ _ _ 1 (S.normalize S.point) = KRCRing.ofDegree _ _ _ 1 (S.normalize S.o0)
  rw [S.o0_eq_point]

/-- Two positive objects with the same underlying finite object and forms that agree have
the same class. -/
theorem rvClass_eq_of_form {p : ℕ} (U V : GammaVolumeObjects S.base S.codes p)
    (hU : U.val.underlying = V.val.underlying)
    (hf : ∀ u : U.val.underlying.obj.domain, V.val.form.value (hU ▸ u) = U.val.form.value u) :
    S.rvClass (S.toObj U) = S.rvClass (S.toObj V) := by
  obtain ⟨⟨Uu, Uf⟩, hUg⟩ := U
  obtain ⟨⟨Vu, Vf⟩, hVg⟩ := V
  change Uu = Vu at hU
  subst hU
  let e := RVVolumeIso.of_preserving_coordinates_full S.hc S.codeContext
    (U := ⟨Uu, Uf⟩) (V := ⟨Uu, Vf⟩) (Iso.refl _) (fun _ => rfl) (fun u => hf u)
  exact gammaVolumeBlowupClass_iso S.hc S.codeContext S.base (U := ⟨_, hUg⟩) (V := ⟨_, hVg⟩) e
    (gamma_volume_iso_of_label_identity S.hc e hUg rfl (fun _ => rfl))

/-- `[(U, f, rω)] · [1]₁ = [U] · [({1}, id, r)]`. -/
theorem rescale_prod_point {p : ℕ} (V : GammaVolumeObjects S.base S.codes p) (r : S.RVUnit) :
    S.rvClass (S.toObj ((S.rescaleObj V r).prod S.hc S.pointCoef)) =
      S.rvClass (S.toObj (V.prod S.hc (S.rescaleObj S.pointCoef r))) := by
  refine S.rvClass_eq_of_form ((S.rescaleObj V r).prod S.hc S.pointCoef)
    (V.prod S.hc (S.rescaleObj S.pointCoef r)) rfl (fun u => ?_)
  change V.val.form.value _ * (r.val * 1) = (r.val * V.val.form.value _) * 1
  rw [mul_one, mul_one, mul_comm]
  rfl

/-- **`[(U, f, rω)] = [r]₀ [(U, f, ω)]`, in `KRC`.** -/
theorem krcOf_rescale {p : ℕ} (V : GammaVolumeObjects S.base S.codes p) (r : S.RVUnit) :
    S.krcOf (p+1) (S.rvClass (S.toObj (S.rescaleObj V r))) =
      S.rv0 r * S.krcOf (p+1) (S.rvClass (S.toObj V)) := by
  have h1 := S.krcOf_prod (S.rescaleObj V r) S.pointCoef
  have h2 := S.krcOf_prod V (S.rescaleObj S.pointCoef r)
  have key : S.krcOf (p+1) (S.rvClass (S.toObj (S.rescaleObj V r))) * S.krcOf (0+1) (S.rvClass (S.toObj S.pointCoef)) =
      S.krcOf (p+1) (S.rvClass (S.toObj V)) * S.krcOf (0+1) (S.rvClass (S.toObj (S.rescaleObj S.pointCoef r))) := by
    refine h1.symm.trans (Eq.trans ?_ h2)
    exact congrArg (S.krcOf (((p+1)+0)+1)) (S.rescale_prod_point V r)
  rw [krcOf_point] at key
  calc S.krcOf (p+1) (S.rvClass (S.toObj (S.rescaleObj V r)))
      = S.krcOf (p+1) (S.rvClass (S.toObj (S.rescaleObj V r))) * S.qInv * S.q := by
        rw [mul_assoc, mul_comm S.qInv, S.q_mul_qInv, mul_one]
    _ = S.rv0 r * S.krcOf (p+1) (S.rvClass (S.toObj V)) := by
        rw [key, rv0]; ring

/-- **`[r]₀ [r']₀ = [r r']₀`.** -/
theorem rv0_mul (r r' r'' : S.RVUnit) (h : r''.val = r.val * r'.val) :
    S.rv0 r * S.rv0 r' = S.rv0 r'' := by
  have e : S.rvClass (S.toObj (S.rescaleObj (S.rescaleObj S.pointCoef r') r)) =
      S.rvClass (S.toObj (S.rescaleObj S.pointCoef r'')) := by
    refine S.rvClass_eq_of_form (S.rescaleObj (S.rescaleObj S.pointCoef r') r)
      (S.rescaleObj S.pointCoef r'') rfl (fun u => ?_)
    change r''.val * 1 = r.val * (r'.val * 1)
    rw [h, mul_assoc]
  have h1 := S.krcOf_rescale (S.rescaleObj S.pointCoef r') r
  rw [e] at h1
  calc S.rv0 r * S.rv0 r'
      = (S.rv0 r * S.krcOf (0+1) (S.rvClass (S.toObj (S.rescaleObj S.pointCoef r')))) * S.q := by
        exact (mul_assoc _ _ _).symm
    _ = S.rv0 r'' := by rw [← h1]; rfl

/-- **`[1]₀ = 1`.** -/
theorem rv0_one (r : S.RVUnit) (h : r.val = 1) : S.rv0 r = 1 := by
  have e : S.rvClass (S.toObj (S.rescaleObj S.pointCoef r)) = S.rvClass (S.toObj S.pointCoef) := by
    refine S.rvClass_eq_of_form (S.rescaleObj S.pointCoef r) S.pointCoef rfl (fun u => ?_)
    change (1 : CanonicalRV.RVSort M) = r.val * 1
    rw [h, mul_one]
  rw [rv0, e, krcOf_point, mul_comm, S.q_mul_qInv]

/-! ### Products and powers in `RV(S)^×`, and the form `a̲` -/

theorem base_mul_mem {x y : CanonicalRV.RVSort M} (hx : x.val ∈ (S.C.base : Set M))
    (hy : y.val ∈ (S.C.base : Set M)) : (x * y).val ∈ (S.C.base : Set M) := by
  rw [RVOperations.mul_val]
  exact S.C.base.fun_mem Fn.rvMul ![x.val, y.val] (fun i => by fin_cases i <;> assumption)

theorem base_one_mem : (1 : CanonicalRV.RVSort M).val ∈ (S.C.base : Set M) := by
  rw [RVOperations.one_val]
  exact S.C.base.fun_mem Fn.rvOne (fun i => i.elim0) (fun i => i.elim0)

theorem base_pow_mem {x : CanonicalRV.RVSort M} (hx : x.val ∈ (S.C.base : Set M)) :
    ∀ k : ℕ, (x ^ k).val ∈ (S.C.base : Set M)
  | 0 => by rw [pow_zero]; exact S.base_one_mem
  | k+1 => by rw [pow_succ]; exact S.base_mul_mem (base_pow_mem hx k) hx

/-- The product in `RV(S)^×`. -/
def RVUnit.mul {S : Setting M} (r r' : S.RVUnit) : S.RVUnit :=
  ⟨r.val * r'.val, S.base_mul_mem r.mem r'.mem, mul_ne_zero r.ne_zero r'.ne_zero⟩

/-- Powers in `RV(S)^×`. -/
def RVUnit.pow {S : Setting M} (r : S.RVUnit) (k : ℕ) : S.RVUnit :=
  ⟨r.val ^ k, S.base_pow_mem r.mem k, pow_ne_zero k r.ne_zero⟩

/-- The unit `1` of `RV(S)^×`. -/
def RVUnit.one (S : Setting M) : S.RVUnit := ⟨1, S.base_one_mem, one_ne_zero⟩

theorem rv0_mul' (r r' : S.RVUnit) : S.rv0 r * S.rv0 r' = S.rv0 (r.mul r') := S.rv0_mul r r' _ rfl

theorem rv0_one' : S.rv0 (RVUnit.one S) = 1 := S.rv0_one _ rfl

theorem rv0_pow (r : S.RVUnit) : ∀ k : ℕ, S.rv0 (r.pow k) = S.rv0 r ^ k
  | 0 => by rw [pow_zero]; exact S.rv0_one _ (pow_zero _)
  | k+1 => by
    rw [pow_succ, ← rv0_pow r k, S.rv0_mul (r.pow k) r (r.pow (k+1)) (pow_succ _ _)]

/-- `rv(a) ∈ RV(S⟨a⟩)^×` for `a ∈ VF^×` (Convention 2.17). -/
def rvUnitOf (a : VFType (M := M)) (ha : a ≠ 0) : (S.extendVF ![a]).RVUnit :=
  ⟨CanonicalRV.encodedRv a, (S.extendVF ![a]).C.base.fun_mem Fn.rvMap ![a.val] (fun i => by
      fin_cases i; exact S.extendVF_contains ![a] 0),
    (RVOperations.rv_ne_zero a).mpr ha⟩

/-- **The form `a̲`** on `VFⁿ` over `S⟨a⟩`: the constant form `rv(a)ⁿ`, acting on
`fn(VFⁿ, KRC_a)` as multiplication by `[rv(a)]₀ⁿ`. -/
def underline (a : VFType (M := M)) (ha : a ≠ 0) (n : ℕ) : (S.extendVF ![a]).KRC :=
  (S.extendVF ![a]).rv0 ((S.rvUnitOf a ha).pow n)

theorem underline_eq (a : VFType (M := M)) (ha : a ≠ 0) (n : ℕ) :
    S.underline a ha n = (S.extendVF ![a]).rv0 (S.rvUnitOf a ha) ^ n :=
  (S.extendVF ![a]).rv0_pow _ n

/-! ### The form `τ` and `𝐥` (Notation 2.15) -/

end Setting

theorem units_ne_zero {S : Set M} (t : unitsRV (M := M) S) : t.val 0 ≠ 0 := by
  intro h0
  have h1 : iLe (t.val 0).val iRVOne := t.property.1
  rw [h0, RVOperations.zero_val] at h1
  exact RVCalc.rv_one_ne_zero (inferInstance : M ⊨ Axioms.ACVF)
    (RVCalc.le_infty_eq inferInstance (SpecialTransformations.Milestone0.Transfer.rv_one_mem inferInstance) h1)

/-- **The form `τ : s ↦ s⁻¹`** on `K^×` (`τ(a) = rv(a)⁻¹`, induced on `RV^×`). -/
def tauForm (S : Set M) : VolumeForm (unitsRV (M := M) S) where
  map := (rvInverse S).comp (SpecialTransformations.DefinableGeometry.Map.id (unitsRV (M := M) S)).toUniv
  nonzero a := inv_ne_zero (units_ne_zero a)

/-- The object `(K^×, id, τ)` of `µRV[1]`, whose lift is `(𝒰, τ)`. -/
def tauUnitsObject (S : Set M) : PositiveRVVolumeObject (M := M) S 0 :=
  ⟨unitsVolumeRVObject S, tauForm S⟩

theorem VolumeObjectGamma.tauUnits (hc : CanonicalStructure.IsCanonical (M := M))
    {B : SpecialTransformations.Section3.GammaParameters.Base (M := M)} (S : Set M) :
    VolumeObjectGamma (tauUnitsObject (M := M) S) B := by
  have hD : SpecialTransformations.Section5.GammaSetDefinable B {p : SpecialTransformations.Section5.Point (M := M) 0 1 |
      p.2 ∈ (tauUnitsObject (M := M) S).underlying.obj.domain.carrier} :=
    gamma_unitsRV hc
  refine ⟨gamma_rv_coordinate_map hc _ id hD (fun _ => rfl), ?_⟩
  exact gamma_real_rv_map_graph hc B (tauUnitsObject (M := M) S).form.map
    (rvInverse B.real) hD (fun u => funext fun i => by
      fin_cases i
      exact (rvInverse_value S _).trans (rvInverse_value B.real _).symm)

namespace Setting

variable (S : Setting M)

/-- `(K^×, id, τ)` over `S`. -/
def tauObject : S.RVObjects 1 :=
  ⟨tauUnitsObject S.codes, (HK.RVVolumeObject.Gamma.positive_iff _).mpr (VolumeObjectGamma.tauUnits S.hc _)⟩

/-- **`𝐥 = 𝐚₀^τ √u⁻¹ = vol_τ(𝒰)`** (Notation 2.15, Convention 2.17). -/
def ell : S.KRC := S.krcOf 1 (S.rvClass S.tauObject)

end Setting

end FourierSection2
