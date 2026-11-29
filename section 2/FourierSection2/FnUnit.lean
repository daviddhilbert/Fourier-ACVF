import FourierSection2.FnProducts
import Integration7.GammaNativeCommonNames
import Integration7.GammaVolumeFullChartRestriction
import Integration7.GammaEssentialVolumeGraphs
import IntegrationSection6.GammaRVRealSets

/-!
# The constant function `1` and the ring `fn(VFⁿ⁺¹, KRC)`

The representative `unitRep` has fibre `({1}, id, 1)` over every point, the point object of
degree `1`; its value is `[1]₁ √u⁻¹ = 𝐪⁻¹`. Hence `𝐪 · unitRep` has value `1` everywhere, and
`fn(VFⁿ⁺¹, KRC)` is a commutative ring and a `KRC`-algebra under the pointwise operations.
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

section OneRV

variable {M : Type} [sM : LRV.Structure M]

/-- The set `{1} ⊆ RV`. -/
def oneRV (S : Set M) : DefSet (rawRVSpace (M := M) 1) S where
  carrier := {s | (s 0).val = iRVOne}
  definable := by
    have hr : (∅ : Set M).Definable LRV {z : Fin 1 → M | z (0 : Fin 1) = iRVOne} :=
      SpecialTransformations.DefinableConstants.function_symbol (L := LRV) Fn.rvOne Fin.elim0
        (fun i => i.elim0)
    have hd := (rawRVSpace (M := M) 1).definable_domain S
    change S.Definable LRV _
    convert hd.inter (hr.mono (Set.empty_subset S)) using 1
    ext z
    constructor
    · rintro ⟨hz, hs⟩
      refine ⟨hz, ?_⟩
      change z (0 : Fin 1) = iRVOne
      change (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val = iRVOne at hs
      have he := congrFun (rvValues_decode ⟨z,hz⟩) 0
      change (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val = z (0 : Fin 1) at he
      rwa [he] at hs
    · rintro ⟨hz, hs⟩
      refine ⟨hz, ?_⟩
      change (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val = iRVOne
      have he := congrFun (rvValues_decode ⟨z,hz⟩) 0
      change (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val = z (0 : Fin 1) at he
      rwa [he]

variable [hM : M ⊨ Axioms.ACVF]

local notation "N" => (@CanonicalStructure.normalize M sM)

theorem gamma_oneRV (hc : CanonicalStructure.IsCanonical (M := M)) {B : SpecialTransformations.Section3.GammaParameters.Base (M := M)} {S : Set M} :
    GammaSetDefinable B {p : Point (M := M) 0 1 | p.2 ∈ (oneRV (M := M) S).carrier} := by
  have h : GammaSetDefinable B {p : Point (M := M) 0 1 |
      p.2 ∈ @DefSet.carrier LRV M N _ B.real (@oneRV M N B.real)} := gamma_rv_set_of_real _
  convert h using 1
  ext p
  change ((p.2 0).val = @iRVOne M sM) ↔ ((p.2 0).val = @iRVOne M N)
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical hc]

end OneRV

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M) {n : ℕ}

/-- The native set `VFⁿ⁺¹ × {1}`. -/
def unitCarrier : Set (Point (M := M) (n+1) 1) := {q | q.2 ∈ (oneRV (M := M) S.codes).carrier}

theorem unitCarrier_gamma : GammaSetDefinable S.base (S.unitCarrier (n := n)) := by
  have h := gamma_mixed_coordinate_preimage (gamma_oneRV (S := S.codes) (B := S.base) S.hc)
    (Fin.elim0 : Fin 0 → Fin (n+1)) (id : Fin 1 → Fin 1)
  convert h using 1
  ext q
  exact Iff.rfl

/-- `VFⁿ⁺¹ × {1}` as a native set over the code context. -/
def unitDefSet : SpecialTransformations.Section5.DefSet (M := M) S.codes (n+1) 1 :=
  SpecialTransformations.Section5.PresentedSet.mk (S.unitCarrier (n := n))
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names (S.unitCarrier_gamma (n := n)))
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

theorem unitCarrier_one (q : Point (M := M) (n+1) 1) (hq : q ∈ S.unitCarrier) : q.2 = fun _ => 1 := by
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact Subtype.ext ((show (q.2 0).val = iRVOne from hq).trans RVOperations.one_val.symm)

/-- **The representative with fibre the point `({1}, id, 1)` everywhere.** -/
def unitRep : S.Rep n 0 :=
  GammaFun.Presentation.ofNative S.hc S.C S.Ξ S.hΞ (S.unitDefSet (n := n)) (S.unitCarrier_gamma (n := n))
    id (fun x t => (Set.finite_singleton t).subset (fun r hr => hr.2)) 0
    (fun q hq => by
      rw [S.unitCarrier_one q hq]
      exact fun h => (one_ne_zero : (1 : CanonicalRV.RVSort M) ≠ 0) (Subtype.ext (h.trans RVOperations.zero_val.symm)))

variable (x : Fin (n+1) → VFType (M := M))

theorem unitRow_mem (r : (S.rowObject (S.unitRep (n := n)) x).val.underlying.obj.domain) :
    r.val = fun _ => 1 :=
  S.unitCarrier_one (x, r.val) r.property

/-- The map from the fibre `{1} ⊆ RV¹` of `unitRep` to the point `RV⁰`. -/
def unitRowMap : Map (S.rowObject (S.unitRep (n := n)) x).val.underlying.obj.domain
    (degreeOnePointVolumeObject (S.extendVF x).codes).underlying.obj.domain :=
  (rvCoordinateSelectMap (S.extendVF x).codes (Fin.elim0 : Fin 0 → Fin 1)).restrict (Set.subset_univ _)

theorem unitRowMap_bijective : Function.Bijective (S.unitRowMap x) := by
  constructor
  · intro u v _
    exact Subtype.ext ((S.unitRow_mem x u).trans (S.unitRow_mem x v).symm)
  · intro w
    have hmem : (fun _ => (1 : CanonicalRV.RVSort M)) ∈
        (S.rowObject (S.unitRep (n := n)) x).val.underlying.obj.domain.carrier := by
      show (x, fun _ => (1 : CanonicalRV.RVSort M)) ∈ S.unitCarrier
      exact (RVOperations.one_val : (1 : CanonicalRV.RVSort M).val = iRVOne)
    refine ⟨⟨_, hmem⟩, Subtype.ext (funext fun i => i.elim0)⟩

theorem unitRow_value (u : (S.rowObject (S.unitRep (n := n)) x).val.underlying.obj.domain) :
    (degreeOnePointVolumeObject (S.extendVF x).codes).underlying.obj.value (S.unitRowMap x u) =
      (S.rowObject (S.unitRep (n := n)) x).val.underlying.obj.value u := by
  rw [degree_one_point_volume_coordinates]
  exact (S.unitRow_mem x u).symm

theorem unitRow_density (u : (S.rowObject (S.unitRep (n := n)) x).val.underlying.obj.domain) :
    (degreeOnePointVolumeObject (S.extendVF x).codes).form.value (S.unitRowMap x u) =
      (S.rowObject (S.unitRep (n := n)) x).val.form.value u := by
  change (1 : CanonicalRV.RVSort M) = (show Fin 1 → CanonicalRV.RVSort M from u.val) 0
  rw [S.unitRow_mem x u]

/-- **The fibre of `unitRep` is the point.** -/
def unitRowIso : RVVolumeIso (S.rowObject (S.unitRep (n := n)) x).val (degreeOnePointVolumeObject (S.extendVF x).codes) :=
  RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext x)
    (rvFiniteIsoOfAmbient (rvIsoOfVolumePreservingBijection (S.unitRowMap x) (S.unitRowMap_bijective x)
      (fun u => S.unitRow_value x u)))
    (fun u => S.unitRow_value x u) (fun u => S.unitRow_density x u)

theorem rowValue_unitRep :
    S.rowValue (S.unitRep (n := n)) x = (S.extendVF x).rvClass (HK.gammaPoint (S.extendVF x).hc
      (S.extendVF x).C (S.extendVF x).Ξ (S.extendVF x).hΞ) := by
  have hR : VolumeObjectGamma (S.rowObject (S.unitRep (n := n)) x).val (S.extendVF x).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (S.unitRep (n := n)) x).property
  exact gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
    (U := ⟨_, hR⟩) (V := ⟨_, VolumeObjectGamma.degreeOnePoint S.hc _⟩) (S.unitRowIso x)
    (gamma_volume_iso_of_full_map (S.unitRowIso x) (S.unitRowMap x)
      (gamma_essential_volume_domain _ hR.coordinates)
      (gamma_rv_coordinate_map S.hc (S.unitRowMap x) (Fin.elim0 : Fin 0 → Fin 1) hR.coordinates.domain
        (fun w => funext fun i => i.elim0))
      (fun u => funext fun i => i.elim0))

/-- **The value of `unitRep` is `𝐪⁻¹`.** -/
theorem krcValue_unitRep : S.krcValue (S.unitRep (n := n)) x = (S.extendVF x).qInv := by
  rw [krcValue, rowValue_unitRep]
  show KRCRing.ofDegree _ _ _ 1 ((S.extendVF x).normalize (S.extendVF x).point) =
    KRCRing.ofDegree _ _ _ 1 ((S.extendVF x).normalize (S.extendVF x).o0)
  rw [(S.extendVF x).o0_eq_point]

namespace Fn

variable {S}

instance : One (S.Fn n) := ⟨S.q • ofRep (S.unitRep (n := n))⟩

theorem value_one (x : Fin (n+1) → VFType (M := M)) : (1 : S.Fn n).value x = 1 := by
  show (S.q • ofRep (S.unitRep (n := n))).value x = 1
  rw [value_smul, value_ofRep, krcValue_unitRep, toPoint, krcExt_q, (S.extendVF x).q_mul_qInv]

protected theorem mul_assoc' (f g h : S.Fn n) : f * g * h = f * (g * h) :=
  Fn.ext fun x => by rw [value_mul, value_mul, value_mul, value_mul, mul_assoc]

protected theorem mul_comm' (f g : S.Fn n) : f * g = g * f :=
  Fn.ext fun x => by rw [value_mul, value_mul, mul_comm]

protected theorem one_mul' (f : S.Fn n) : 1 * f = f :=
  Fn.ext fun x => by rw [value_mul, value_one, one_mul]

protected theorem mul_one' (f : S.Fn n) : f * 1 = f :=
  Fn.ext fun x => by rw [value_mul, value_one, mul_one]

protected theorem left_distrib' (f g h : S.Fn n) : f * (g + h) = f * g + f * h :=
  Fn.ext fun x => by rw [value_mul, value_add, value_add, value_mul, value_mul, mul_add]

protected theorem right_distrib' (f g h : S.Fn n) : (f + g) * h = f * h + g * h :=
  Fn.ext fun x => by rw [value_mul, value_add, value_add, value_mul, value_mul, add_mul]

protected theorem zero_mul' (f : S.Fn n) : 0 * f = 0 :=
  Fn.ext fun x => by rw [value_mul, value_zero, zero_mul]

protected theorem mul_zero' (f : S.Fn n) : f * 0 = 0 :=
  Fn.ext fun x => by rw [value_mul, value_zero, mul_zero]

/-- **`fn(VFⁿ⁺¹, KRC)` is a commutative ring** under the pointwise operations. -/
instance : CommRing (S.Fn n) where
  mul_assoc := Fn.mul_assoc'
  one_mul := Fn.one_mul'
  mul_one := Fn.mul_one'
  left_distrib := Fn.left_distrib'
  right_distrib := Fn.right_distrib'
  zero_mul := Fn.zero_mul'
  mul_zero := Fn.mul_zero'
  mul_comm := Fn.mul_comm'
  zsmul := fun k f => k • f
  zsmul_zero' := fun f => zero_zsmul f
  zsmul_succ' := fun k f => by
    change ((k.succ : ℤ) • f) = (k : ℤ) • f + f
    rw [Int.natCast_succ, add_zsmul, one_zsmul]
  zsmul_neg' := fun k f => by
    change (Int.negSucc k) • f = -(((k.succ : ℕ) : ℤ) • f)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel := fun f => neg_add_cancel f
  nsmul := fun k f => k • f
  nsmul_zero := fun f => zero_nsmul f
  nsmul_succ := fun k f => succ_nsmul f k

protected theorem smul_mul_assoc' (c : S.KRC) (f g : S.Fn n) : (c • f) * g = c • (f * g) :=
  Fn.ext fun x => by rw [value_mul, value_smul, value_smul, value_mul, mul_assoc]

protected theorem mul_smul_comm' (c : S.KRC) (f g : S.Fn n) : f * (c • g) = c • (f * g) :=
  Fn.ext fun x => by rw [value_mul, value_smul, value_smul, value_mul, mul_left_comm]

/-- **`fn(VFⁿ⁺¹, KRC)` is a `KRC`-algebra.** -/
instance : Algebra S.KRC (S.Fn n) := Algebra.ofModule Fn.smul_mul_assoc' Fn.mul_smul_comm'

theorem value_algebraMap (c : S.KRC) (x : Fin (n+1) → VFType (M := M)) :
    (algebraMap S.KRC (S.Fn n) c).value x = S.toPoint x c := by
  rw [Algebra.algebraMap_eq_smul_one, value_smul, value_one, mul_one]

end Fn

end Setting

end FourierSection2
