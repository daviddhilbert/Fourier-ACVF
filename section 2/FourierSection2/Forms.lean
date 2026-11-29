import FourierSection2.Balls

/-!
# Volume forms acting on `fn(VFⁿ⁺¹, KRC)` (Convention 2.17)

A volume form is a definable function `ω : VFⁿ⁺¹ → RV^×` (`Setting.Form`): a function whose
graph is Γ-definable over the base. Its value at `x` lies in `RV(S⟨x⟩)`
(`value_mem_extendVF`, from upstream `gamma_vf_fibre`). It acts on functions by
multiplying the forms of a representative, that is by multiplication with
`a ↦ [ω(a)]₀` (`Fn.weight`, `Fn.value_weight`). The representative of `a ↦ [ω(a)]₀` is
`𝐪 · W_ω`, where `W_ω` has fibre `({1}, id, ω(a))` over `a` (a native set
`{(a, 1, ω(a))}`). Forms with `ω ω' = 1` act by inverse automorphisms (`Fn.weight_mul_weight`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput carrier VF RV)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

/-- **A volume form `ω : VFⁿ⁺¹ → RV^×`** over `S`: a function with Γ-definable
graph. -/
structure Form (S : Setting M) (n : ℕ) where
  toFun : (Fin (n+1) → VF (M := M)) → CanonicalRV.RVSort M
  ne_zero : ∀ x, toFun x ≠ 0
  gamma : GammaSetDefinable S.base {q : Point (M := M) (n+1) 1 | q.2 0 = toFun q.1}

variable (S : Setting M) {n : ℕ}

/-- **Values of definable functions lie in the definable closure.** If the graph of
`f : VFᵐ → RV` is Γ-definable over `S`, then `f(x) ∈ RV(S⟨x⟩)`. Upstream `gamma_vf_fibre`
makes the fibre `{f(x)}` Γ-definable over `⟨C.base ∪ x, Ξ⟩`, and the definable closure is the
set of Γ-definable singletons. -/
theorem value_mem_extendVF {m : ℕ} (f : (Fin m → VF (M := M)) → CanonicalRV.RVSort M)
    (hf : GammaSetDefinable S.base {q : Point (M := M) m 1 | q.2 0 = f q.1})
    (x : Fin m → VFType (M := M)) : (f x).val ∈ ((S.extendVF x).C.base : Set M) := by
  have h := gamma_vf_fibre hf x
  have hset : SpecialTransformations.Section5.gammaPointCode ''
      {q : Point (M := M) 0 1 | (x, q.2) ∈ {q : Point (M := M) m 1 | q.2 0 = f q.1}} =
      {z : Fin (0+1) → M | z 0 ∈ ({(f x).val} : Set M)} := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact congrArg Subtype.val hq
    · intro hz
      refine ⟨(Fin.elim0, fun _ => f x), rfl, ?_⟩
      funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      exact (Set.mem_singleton_iff.mp hz).symm
  have hD : DefinableAtBase (rowGammaBase S.base x) .rv {(f x).val} := by
    have h' : DefinableOverBase (rowGammaBase S.base x) (SpecialTransformations.Section5.gammaPointSort 0 1)
        (SpecialTransformations.Section5.gammaPointCode ''
          {q : Point (M := M) 0 1 | (x, q.2) ∈ {q : Point (M := M) m 1 | q.2 0 = f q.1}}) := h
    rw [gammaPointSort_zero_one, hset] at h'
    exact h'
  have hmem : (f x).val ∈ (closureBase (rowGammaBase S.base x)).real := ⟨.rv, hD⟩
  have hmono := closureBase_mono (B := rowGammaBase S.base x)
    (C := ⟨S.base.real ∪ Set.range (fun j => (x j).val), S.base.gamma ∪ ∅⟩)
    (Set.Subset.refl _) Set.subset_union_left
  exact hmono.1 hmem

theorem Form.mem {S : Setting M} (ω : S.Form n) (x : Fin (n+1) → VFType (M := M)) :
    (ω.toFun x).val ∈ ((S.extendVF x).C.base : Set M) :=
  S.value_mem_extendVF ω.toFun ω.gamma x

/-- The value `ω(x)` as an element of `RV(S⟨x⟩)^×`. -/
def Form.unitAt {S : Setting M} (ω : S.Form n) (x : Fin (n+1) → VF (M := M)) : (S.extendVF x).RVUnit :=
  ⟨ω.toFun x, ω.mem x, ω.ne_zero x⟩

/-- The native set `{(x, 1, ω(x))}`. -/
def weightCarrier (ω : S.Form n) : Set (Point (M := M) (n+1) 2) :=
  {q | (q.2 0).val = iRVOne ∧ q.2 1 = ω.toFun q.1}

theorem weightCarrier_gamma (ω : S.Form n) : GammaSetDefinable S.base (S.weightCarrier ω) := by
  have L := gammaLogicInput S.base
  have h1 := gamma_mixed_coordinate_preimage (gamma_oneRV (S := S.codes) (B := S.base) S.hc)
    (Fin.elim0 : Fin 0 → Fin (n+1)) (fun _ : Fin 1 => (0 : Fin 2))
  have h2 := gamma_mixed_coordinate_preimage ω.gamma (id : Fin (n+1) → Fin (n+1)) (fun _ : Fin 1 => (1 : Fin 2))
  convert L.inter h1 h2 using 1
  ext q
  exact Iff.rfl

/-- `{(x, 1, ω(x))}` as a native set over the code context. -/
def weightDefSet (ω : S.Form n) : SpecialTransformations.Section5.DefSet (M := M) S.codes (n+1) 2 :=
  SpecialTransformations.Section5.PresentedSet.mk (S.weightCarrier ω)
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names (S.weightCarrier_gamma ω))
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

theorem weightCarrier_eq (ω : S.Form n) (q : Point (M := M) (n+1) 2) (hq : q ∈ S.weightCarrier ω) :
    q.2 = ![1, ω.toFun q.1] := by
  funext i
  fin_cases i
  · exact Subtype.ext (hq.1.trans RVOperations.one_val.symm)
  · exact hq.2

/-- **`W_ω`**: the representative with fibre `({1}, id, ω(x))` over `x`. -/
def weightRep (ω : S.Form n) : S.Rep n 0 :=
  GammaFun.Presentation.ofNative S.hc S.C S.Ξ S.hΞ (S.weightDefSet ω) (S.weightCarrier_gamma ω)
    (fun _ => (0 : Fin 2))
    (fun x t => by
      apply (Set.finite_singleton (![1, ω.toFun x] : Fin 2 → CanonicalRV.RVSort M)).subset
      rintro r ⟨hr, _⟩
      exact S.weightCarrier_eq ω (x, r) hr)
    1
    (fun q hq => by
      rw [show q.2 1 = ω.toFun q.1 from hq.2]
      exact fun h => ω.ne_zero q.1 (Subtype.ext (h.trans RVOperations.zero_val.symm)))

variable (x : Fin (n+1) → VFType (M := M))

theorem weightRow_mem (ω : S.Form n) (r : (S.rowObject (S.weightRep ω) x).val.underlying.obj.domain) :
    r.val = ![1, ω.toFun x] :=
  S.weightCarrier_eq ω (x, r.val) r.property

/-- The map from the fibre `{(1, ω(x))}` of `W_ω` to the point `RV⁰`. -/
def weightRowMap (ω : S.Form n) : Map (S.rowObject (S.weightRep ω) x).val.underlying.obj.domain
    (degreeOnePointVolumeObject (S.extendVF x).codes).underlying.obj.domain :=
  (rvCoordinateSelectMap (S.extendVF x).codes (Fin.elim0 : Fin 0 → Fin 2)).restrict (Set.subset_univ _)

theorem weightRowMap_bijective (ω : S.Form n) : Function.Bijective (S.weightRowMap x ω) := by
  constructor
  · intro u v _
    exact Subtype.ext ((S.weightRow_mem x ω u).trans (S.weightRow_mem x ω v).symm)
  · intro w
    have hmem : (![1, ω.toFun x] : Fin 2 → CanonicalRV.RVSort M) ∈
        (S.rowObject (S.weightRep ω) x).val.underlying.obj.domain.carrier := by
      show (x, (![1, ω.toFun x] : Fin 2 → CanonicalRV.RVSort M)) ∈ S.weightCarrier ω
      exact ⟨RVOperations.one_val, rfl⟩
    exact ⟨⟨_, hmem⟩, Subtype.ext (funext fun i => i.elim0)⟩

/-- **The fibre of `W_ω` is the point with the form `ω(x)`.** -/
def weightRowIso (ω : S.Form n) :
    RVVolumeIso (S.rowObject (S.weightRep ω) x).val
      ((S.extendVF x).rescaleObj (S.extendVF x).pointCoef (ω.unitAt x)).val :=
  RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext x)
    (rvFiniteIsoOfAmbient (rvIsoOfVolumePreservingBijection (S.weightRowMap x ω)
      (S.weightRowMap_bijective x ω) (fun u => by
        funext ⟨iv, hiv⟩
        have hiv0 : iv = 0 := by simpa using hiv
        subst hiv0
        change (1 : CanonicalRV.RVSort M) = (show Fin 2 → CanonicalRV.RVSort M from u.val) 0
        rw [S.weightRow_mem x ω u]; rfl)))
    (fun u => by
      funext ⟨iv, hiv⟩
      have hiv0 : iv = 0 := by simpa using hiv
      subst hiv0
      change (1 : CanonicalRV.RVSort M) = (show Fin 2 → CanonicalRV.RVSort M from u.val) 0
      rw [S.weightRow_mem x ω u]; rfl)
    (fun u => by
      change ω.toFun x * 1 = (show Fin 2 → CanonicalRV.RVSort M from u.val) 1
      rw [S.weightRow_mem x ω u, mul_one]; rfl)

theorem rowValue_weightRep (ω : S.Form n) :
    S.rowValue (S.weightRep ω) x =
      (S.extendVF x).rvClass ((S.extendVF x).toObj ((S.extendVF x).rescaleObj (S.extendVF x).pointCoef (ω.unitAt x))) := by
  have hR : VolumeObjectGamma (S.rowObject (S.weightRep ω) x).val (S.extendVF x).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (S.weightRep ω) x).property
  exact gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
    (U := ⟨_, hR⟩) (V := (S.extendVF x).rescaleObj (S.extendVF x).pointCoef (ω.unitAt x))
    (S.weightRowIso x ω)
    (gamma_volume_iso_of_full_map (S.weightRowIso x ω) (S.weightRowMap x ω)
      (gamma_essential_volume_domain _ hR.coordinates)
      (gamma_rv_coordinate_map S.hc (S.weightRowMap x ω) (Fin.elim0 : Fin 0 → Fin 2) hR.coordinates.domain
        (fun w => funext fun i => i.elim0))
      (fun u => funext fun i => i.elim0))

/-- **The value of `W_ω` at `x` is `[ω(x)]₀ 𝐪⁻¹`.** -/
theorem krcValue_weightRep (ω : S.Form n) :
    S.krcValue (S.weightRep ω) x = (S.extendVF x).rv0 (ω.unitAt x) * (S.extendVF x).qInv := by
  rw [krcValue, rowValue_weightRep]
  change (S.extendVF x).krcOf (0+1) _ = _
  rw [(S.extendVF x).krcOf_rescale, krcOf_point]

namespace Fn

variable {S}

/-- **The function `a ↦ [ω(a)]₀`** in `fn(VFⁿ⁺¹, KRC)`. -/
def weight (ω : S.Form n) : S.Fn n := S.q • ofRep (S.weightRep ω)

theorem value_weight (ω : S.Form n) (x : Fin (n+1) → VFType (M := M)) :
    (weight ω).value x = (S.extendVF x).rv0 (ω.unitAt x) := by
  rw [weight, value_smul, value_ofRep, krcValue_weightRep, toPoint, krcExt_q, mul_comm,
    mul_assoc, mul_comm (S.extendVF x).qInv, (S.extendVF x).q_mul_qInv, mul_one]

/-- **The action of `ω`**: multiplying the forms of a representative by `ω`, i.e.
multiplication by `a ↦ [ω(a)]₀`. -/
def withForm (ω : S.Form n) (f : S.Fn n) : S.Fn n := weight ω * f

theorem value_withForm (ω : S.Form n) (f : S.Fn n) (x : Fin (n+1) → VFType (M := M)) :
    (withForm ω f).value x = (S.extendVF x).rv0 (ω.unitAt x) * f.value x := by
  rw [withForm, value_mul, value_weight]

/-- Forms with `ω ω' = 1` act by inverse automorphisms. -/
theorem weight_mul_weight (ω ω' : S.Form n) (h : ∀ x, ω.toFun x * ω'.toFun x = 1) :
    weight ω * weight ω' = 1 := by
  apply Fn.ext
  intro x
  rw [value_mul, value_weight, value_weight, value_one,
    (S.extendVF x).rv0_mul (ω.unitAt x) (ω'.unitAt x) (RVUnit.one _) (h x).symm, rv0_one']

theorem withForm_withForm (ω ω' : S.Form n) (h : ∀ x, ω.toFun x * ω'.toFun x = 1) (f : S.Fn n) :
    withForm ω' (withForm ω f) = f := by
  rw [withForm, withForm, ← mul_assoc, mul_comm (weight ω'), weight_mul_weight ω ω' h, one_mul]

/-- `∫_{(VFⁿ⁺¹, ω)} f`: the integral against the form `ω`. -/
def integralForm (ω : S.Form n) (f : S.Fn n) : S.KRC := (withForm ω f).integral

end Fn

end Setting

end FourierSection2
