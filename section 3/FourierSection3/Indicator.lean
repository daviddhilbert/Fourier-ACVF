import FourierSection2.Library

/-!
# Indicator functions of definable sets

For a set `D ⊆ VFⁿ⁺¹` definable over the base (with `Γ`-parameters from `Γ(S)`), the
representative `indRep S D` has fibre `({1}, id, 1)` over the points of `D` and the empty fibre
elsewhere. Its value is `𝐪⁻¹` on `D` and `0` off `D`, so `𝟙_D = 𝐪 · indRep S D` has value `1` on
`D` and `0` off `D` (`value_indicator_mem`, `value_indicator_not_mem`). Multiplying by `𝟙_D`
restricts a function to `D` (`restrictFn`). This is the construction of Section 2's unit
representative with the carrier cut down to `D × {1}`.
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
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **A subset of `VFⁿ⁺¹` definable over the base `S`** (with names of `Γ(S)` as parameters). -/
structure VFSet (S : Setting M) (n : ℕ) where
  carrier : Set (Fin (n+1) → VFType (M := M))
  gamma : GammaSetDefinable S.base {p : Point (M := M) (n+1) 0 | p.1 ∈ carrier}

variable (S : Setting M) {n : ℕ}

/-- The native set `D × {1}`. -/
def indCarrier (D : VFSet S n) : Set (Point (M := M) (n+1) 1) :=
  {q | q.2 ∈ (oneRV (M := M) S.codes).carrier ∧ q.1 ∈ D.carrier}

theorem indCarrier_gamma (D : VFSet S n) : GammaSetDefinable S.base (indCarrier S D) := by
  have h1 := S.unitCarrier_gamma (n := n)
  have h2 := gamma_mixed_coordinate_preimage D.gamma (id : Fin (n+1) → Fin (n+1))
    (Fin.elim0 : Fin 0 → Fin 1)
  have h := (gammaLogicInput S.base).inter h1 h2
  convert h using 1
  ext q
  exact Iff.rfl

/-- `D × {1}` as a native set over the code context. -/
def indDefSet (D : VFSet S n) : SpecialTransformations.Section5.DefSet (M := M) S.codes (n+1) 1 :=
  SpecialTransformations.Section5.PresentedSet.mk (indCarrier S D)
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names (indCarrier_gamma S D))
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

theorem indCarrier_one (D : VFSet S n) (q : Point (M := M) (n+1) 1) (hq : q ∈ indCarrier S D) :
    q.2 = fun _ => 1 :=
  S.unitCarrier_one q hq.1

/-- **The representative with fibre the point `({1}, id, 1)` over `D` and empty elsewhere.** -/
def indRep (D : VFSet S n) : S.Rep n 0 :=
  GammaFun.Presentation.ofNative S.hc S.C S.Ξ S.hΞ (indDefSet S D) (indCarrier_gamma S D)
    id (fun x t => (Set.finite_singleton t).subset (fun r hr => hr.2)) 0
    (fun q hq => by
      rw [indCarrier_one S D q hq]
      exact fun h => (one_ne_zero : (1 : CanonicalRV.RVSort M) ≠ 0) (Subtype.ext (h.trans RVOperations.zero_val.symm)))

variable (D : VFSet S n) (x : Fin (n+1) → VFType (M := M))

theorem indRow_mem (r : (S.rowObject (indRep S D) x).val.underlying.obj.domain) :
    r.val = fun _ => 1 :=
  indCarrier_one S D (x, r.val) r.property

theorem indRow_in (r : (S.rowObject (indRep S D) x).val.underlying.obj.domain) : x ∈ D.carrier :=
  (show (x, r.val) ∈ indCarrier S D from r.property).2

/-- The map from the fibre of `indRep` to the point `RV⁰`. -/
def indRowMap : Map (S.rowObject (indRep S D) x).val.underlying.obj.domain
    (degreeOnePointVolumeObject (S.extendVF x).codes).underlying.obj.domain :=
  (rvCoordinateSelectMap (S.extendVF x).codes (Fin.elim0 : Fin 0 → Fin 1)).restrict (Set.subset_univ _)

theorem indRowMap_bijective (hx : x ∈ D.carrier) : Function.Bijective (indRowMap S D x) := by
  constructor
  · intro u v _
    exact Subtype.ext ((indRow_mem S D x u).trans (indRow_mem S D x v).symm)
  · intro w
    have hmem : (fun _ => (1 : CanonicalRV.RVSort M)) ∈
        (S.rowObject (indRep S D) x).val.underlying.obj.domain.carrier := by
      show (x, fun _ => (1 : CanonicalRV.RVSort M)) ∈ indCarrier S D
      exact ⟨(RVOperations.one_val : (1 : CanonicalRV.RVSort M).val = iRVOne), hx⟩
    refine ⟨⟨_, hmem⟩, Subtype.ext (funext fun i => i.elim0)⟩

theorem indRow_value (u : (S.rowObject (indRep S D) x).val.underlying.obj.domain) :
    (degreeOnePointVolumeObject (S.extendVF x).codes).underlying.obj.value (indRowMap S D x u) =
      (S.rowObject (indRep S D) x).val.underlying.obj.value u := by
  rw [degree_one_point_volume_coordinates]
  exact (indRow_mem S D x u).symm

theorem indRow_density (u : (S.rowObject (indRep S D) x).val.underlying.obj.domain) :
    (degreeOnePointVolumeObject (S.extendVF x).codes).form.value (indRowMap S D x u) =
      (S.rowObject (indRep S D) x).val.form.value u := by
  change (1 : CanonicalRV.RVSort M) = (show Fin 1 → CanonicalRV.RVSort M from u.val) 0
  rw [indRow_mem S D x u]

/-- **Over `D` the fibre of `indRep` is the point.** -/
def indRowIso (hx : x ∈ D.carrier) :
    RVVolumeIso (S.rowObject (indRep S D) x).val (degreeOnePointVolumeObject (S.extendVF x).codes) :=
  RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext x)
    (rvFiniteIsoOfAmbient (rvIsoOfVolumePreservingBijection (indRowMap S D x) (indRowMap_bijective S D x hx)
      (fun u => indRow_value S D x u)))
    (fun u => indRow_value S D x u) (fun u => indRow_density S D x u)

theorem rowValue_indRep_mem (hx : x ∈ D.carrier) :
    S.rowValue (indRep S D) x = (S.extendVF x).rvClass (HK.gammaPoint (S.extendVF x).hc
      (S.extendVF x).C (S.extendVF x).Ξ (S.extendVF x).hΞ) := by
  have hR : VolumeObjectGamma (S.rowObject (indRep S D) x).val (S.extendVF x).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (indRep S D) x).property
  exact gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
    (U := ⟨_, hR⟩) (V := ⟨_, VolumeObjectGamma.degreeOnePoint S.hc _⟩) (indRowIso S D x hx)
    (gamma_volume_iso_of_full_map (indRowIso S D x hx) (indRowMap S D x)
      (gamma_essential_volume_domain _ hR.coordinates)
      (gamma_rv_coordinate_map S.hc (indRowMap S D x) (Fin.elim0 : Fin 0 → Fin 1) hR.coordinates.domain
        (fun w => funext fun i => i.elim0))
      (fun u => funext fun i => i.elim0))

theorem rowValue_indRep_not_mem (hx : x ∉ D.carrier) : S.rowValue (indRep S D) x = 0 := by
  have hR : VolumeObjectGamma (S.rowObject (indRep S D) x).val (S.extendVF x).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (indRep S D) x).property
  have hE : (S.rowObject (indRep S D) x).val.underlying.obj.domain.carrier = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun r hr => hx (indRow_in S D x ⟨r, hr⟩)
  let E := GammaVolumeObjects.empty (S.extendVF x).base (S.extCodeContext x).base 0
  have h := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
    (U := ⟨_, hR⟩) (V := E)
    (RVVolumeIso.of_empty S.hc (S.extCodeContext x) _ _ hE rfl)
    (gamma_volume_iso_of_empty _ hE)
  exact h.trans (gammaVolumeBlowupClass_empty S.hc (S.extCodeContext x) (S.extendVF x).base 0)

theorem krcValue_indRep_mem (hx : x ∈ D.carrier) :
    S.krcValue (indRep S D) x = (S.extendVF x).qInv := by
  rw [krcValue, rowValue_indRep_mem S D x hx]
  show KRCRing.ofDegree _ _ _ 1 ((S.extendVF x).normalize (S.extendVF x).point) =
    KRCRing.ofDegree _ _ _ 1 ((S.extendVF x).normalize (S.extendVF x).o0)
  rw [(S.extendVF x).o0_eq_point]

theorem krcValue_indRep_not_mem (hx : x ∉ D.carrier) : S.krcValue (indRep S D) x = 0 := by
  rw [krcValue, rowValue_indRep_not_mem S D x hx]
  simp [krcOf, KRCRing.ofDegree_zero]

/-- **The indicator function `𝟙_D`.** -/
def indicator : S.Fn n := S.q • Fn.ofRep (indRep S D)

theorem value_indicator_mem (hx : x ∈ D.carrier) : (indicator S D).value x = 1 := by
  rw [indicator, Fn.value_smul, Fn.value_ofRep, krcValue_indRep_mem S D x hx, toPoint, krcExt_q,
    (S.extendVF x).q_mul_qInv]

theorem value_indicator_not_mem (hx : x ∉ D.carrier) : (indicator S D).value x = 0 := by
  rw [indicator, Fn.value_smul, Fn.value_ofRep, krcValue_indRep_not_mem S D x hx, mul_zero]

/-- **The restriction `f · 𝟙_D`** of a function to a definable set. -/
def restrictFn (f : S.Fn n) : S.Fn n := f * indicator S D

theorem value_restrictFn_mem (f : S.Fn n) (hx : x ∈ D.carrier) :
    (restrictFn S D f).value x = f.value x := by
  rw [restrictFn, Fn.value_mul, value_indicator_mem S D x hx, mul_one]

theorem value_restrictFn_not_mem (f : S.Fn n) (hx : x ∉ D.carrier) :
    (restrictFn S D f).value x = 0 := by
  rw [restrictFn, Fn.value_mul, value_indicator_not_mem S D x hx, mul_zero]

end FourierSection3
