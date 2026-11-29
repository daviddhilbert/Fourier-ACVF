import FourierSection2.IntegrationTheorem
import Integration7.LowerDimensionVolumeProductSwaps
import Integration7.GammaNamedBlowupProducts
import Integration7.GammaFunZeroHead

/-!
# Commutativity of the Gamma-named normalized coefficient ring

The ring `KRC` of Notation 2.15 is a commutative ring. In the pinned `integration_in_acvf`
the graded semiring `𝐊₊ RV` over the base `⟨C.base, Ξ⟩` is not known to be commutative: the
coordinate swap `U × V → V × U` of two positive-degree objects is an isomorphism only after
the form is rescaled by the RV class of the sign of the swap
(`GammaVolumeObjects.signedSwap`). Upstream proves commutativity only for the normalized ring
over a real base with the common-names hypothesis (`HK.normalizedRVVolumeCommRing`), and for
the Gamma-named normalized ring `HK.NormalizedGammaRVRing` only that the point is central.

This file proves that `HK.NormalizedGammaRVRing` is commutative, by the argument of the HK
case: after a factor `[1]₁` is added, an object has `RV`-dimension smaller than its degree,
and below full dimension the unsigned coordinate swap is an isomorphism of `µRV`
(`volumeUnsignedProductSwapIsoOfDim`). Its graph is the coordinate swap, which is
Γ-definable (`gamma_volume_iso_of_full_map`, as for the signed swap upstream). Since the
point normalizes to `1`, homogeneous classes commute after normalization; weighted
degree-zero classes are raised to degree one by the point.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry SpecialTransformations.Section9
open SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput)
open IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

section Geometry

variable {B : Base (M := M)} {n m : ℕ}

set_option allowUnsafeReducibility true in
attribute [local reducible] PositiveRVVolumeObject.prod rvFiniteProductObject

/-- The unsigned product swap below full dimension has a Γ-definable graph. -/
theorem gamma_volume_unsigned_product_swap_iso
    (hc : CanonicalStructure.IsCanonical (M := M)) (C : BaseContext M)
    {U : PositiveRVVolumeObject (M := M) (C.base : Set M) n}
    {V : PositiveRVVolumeObject (M := M) (C.base : Set M) m}
    (hU : VolumeObjectGamma U B) (hV : VolumeObjectGamma V B)
    (hd : rvDim (U.prod V).essential.obj.domain < ((n+1)+m)+1) :
    (volumeUnsignedProductSwapIsoOfDim C U V hd).GammaDefinable B := by
  have hUV := hU.prod hc hV
  exact gamma_volume_iso_of_full_map _ (rvProductSwapMap U.underlying.obj V.underlying.obj)
    (gamma_essential_volume_domain _ hUV.coordinates)
    (gamma_rv_coordinate_map hc _ _ hUV.domain_graph (rv_product_swap_raw U.underlying.obj V.underlying.obj))
    (fun _ => rfl)

/-- A product with a point factor on the left has `RV`-dimension below its degree. -/
theorem point_left_product_dimension_lt (C : BaseContext M)
    (U : PositiveRVVolumeObject (M := M) (C.base : Set M) n)
    (V : PositiveRVVolumeObject (M := M) (C.base : Set M) m) :
    rvDim ((U.prod (degreeOnePointVolumeObject (C.base : Set M))).prod V).essential.obj.domain <
      ((((n+1)+0)+1)+m)+1 := by
  let P := degreeOnePointVolumeObject (M := M) (C.base : Set M)
  have hP : rvDim P.underlying.obj.domain ≤ 0 := rvDim_le_arity P.underlying.obj.domain
  have hX : rvDim (U.prod P).underlying.obj.domain ≤ n+1 :=
    (rvDim_productDomain_le U.underlying.obj.domain P.underlying.obj.domain).trans
      (by simpa only [Nat.add_zero] using Nat.add_le_add (finite_rv_object_dimension_bound U.underlying) hP)
  have hV : rvDim V.underlying.obj.domain ≤ m+1 := finite_rv_object_dimension_bound V.underlying
  have hXV : rvDim ((U.prod P).prod V).underlying.obj.domain ≤ (n+1)+(m+1) :=
    (rvDim_productDomain_le (U.prod P).underlying.obj.domain V.underlying.obj.domain).trans
      (Nat.add_le_add hX hV)
  exact Nat.lt_succ_of_le ((essential_rv_dimension_le ((U.prod P).prod V).underlying).trans
    (hXV.trans (by omega)))

end Geometry

namespace NormalizedCommutativity

variable (hc : CanonicalStructure.IsCanonical (M := M)) (C : BaseContext M)
variable (Ξ : Set (Values.Gamma (M := M))) (hΞ : Cardinal.mk Ξ < C.κ)

set_option quotPrecheck false
local notation "𝔅" => gammaNamedBase C Ξ
local notation "𝔇" => gammaNamedCodeContext C Ξ hΞ
local notation "𝔖" => ((gammaNamedCodeContext C Ξ hΞ).base : Set M)

/-- With a point factor, two positive Gamma-named classes commute in `𝐊₊ RV`. -/
theorem point_left_product_swap {k m : ℕ} (U : HK.GammaRVObjects 𝔅 𝔖 (k+1))
    (V : HK.GammaRVObjects 𝔅 𝔖 (m+1)) :
    HEq (HK.gammaNamedRVClass hc C Ξ hΞ ((U.product hc (HK.gammaPoint hc C Ξ hΞ)).product hc V))
      (HK.gammaNamedRVClass hc C Ξ hΞ (V.product hc (U.product hc (HK.gammaPoint hc C Ξ hΞ)))) := by
  let P := degreeOnePointVolumeObject (M := M) 𝔖
  have hP : VolumeObjectGamma P 𝔅 := VolumeObjectGamma.degreeOnePoint hc _
  let U' : GammaVolumeObjects 𝔅 𝔖 k := ⟨U.val, (HK.RVVolumeObject.Gamma.positive_iff U.val).mp U.property⟩
  let V' : GammaVolumeObjects 𝔅 𝔖 m := ⟨V.val, (HK.RVVolumeObject.Gamma.positive_iff V.val).mp V.property⟩
  let X : GammaVolumeObjects 𝔅 𝔖 ((k+1)+0) := ⟨U'.val.prod P, U'.property.prod hc hP⟩
  let h := positiveProduct_degree_swap ((k+1)+0) m
  let W : GammaVolumeObjects 𝔅 𝔖 ((m+1)+((k+1)+0)) := ⟨V'.val.prod X.val, V'.property.prod hc X.property⟩
  have hd := point_left_product_dimension_lt 𝔇 U'.val V'.val
  have e1 : gammaVolumeBlowupClass hc 𝔇 𝔅 ⟨X.val.prod V'.val, X.property.prod hc V'.property⟩ =
      gammaVolumeBlowupClass hc 𝔇 𝔅 (W.reindexDegree h) :=
    gammaVolumeBlowupClass_iso hc 𝔇 𝔅 (volumeUnsignedProductSwapIsoOfDim 𝔇 X.val V'.val hd)
      (gamma_volume_unsigned_product_swap_iso hc 𝔇 X.property V'.property hd)
  exact (heq_of_eq e1).trans (gamma_class_reindex_heq hc 𝔇 𝔅 h W)

local notation "𝔉" => HK.GammaNamedRVClasses hc C Ξ hΞ

theorem of_mul_of_class {n m : ℕ} (U : HK.GammaRVObjects 𝔅 𝔖 n) (V : HK.GammaRVObjects 𝔅 𝔖 m) :
    DirectSum.of 𝔉 n (HK.gammaNamedRVClass hc C Ξ hΞ U) * DirectSum.of 𝔉 m (HK.gammaNamedRVClass hc C Ξ hΞ V) =
      DirectSum.of 𝔉 (n+m) (HK.gammaNamedRVClass hc C Ξ hΞ (U.product hc V)) := by
  rw [DirectSum.of_mul_of]
  exact congrArg (DirectSum.of 𝔉 (n+m)) (HK.gammaNamedRVMul_class hc C Ξ hΞ U V)

/-- Positive homogeneous classes commute once a point factor is added. -/
theorem positive_point_commute {k m : ℕ} (a : 𝔉 (k+1)) (b : 𝔉 (m+1)) :
    DirectSum.of 𝔉 (k+1) a * HK.gammaPointClass hc C Ξ hΞ * DirectSum.of 𝔉 (m+1) b =
      DirectSum.of 𝔉 (m+1) b * (DirectSum.of 𝔉 (k+1) a * HK.gammaPointClass hc C Ξ hΞ) := by
  obtain ⟨U, rfl⟩ := HK.gammaNamedRVClass_surjective hc C Ξ hΞ (k+1) a
  obtain ⟨V, rfl⟩ := HK.gammaNamedRVClass_surjective hc C Ξ hΞ (m+1) b
  rw [HK.gammaPointClass, of_mul_of_class, of_mul_of_class, of_mul_of_class]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  exact Sigma.ext (show (k + 1 + 1) + (m + 1) = (m + 1) + (k + 1 + 1) by omega)
    (point_left_product_swap hc C Ξ hΞ U V)

/-- The normalization into the localization at the point. -/
local notation "ν" => HK.normalizedGammaSemiringMap hc C Ξ hΞ

theorem normalized_point : ν (HK.gammaPointClass hc C Ξ hΞ) = 1 :=
  HK.normalized_gamma_semiring_point hc C Ξ hΞ

theorem normalized_raise (n : ℕ) (a : 𝔉 n) :
    ∃ a' : 𝔉 (n+1), ν (DirectSum.of 𝔉 n a) = ν (DirectSum.of 𝔉 (n+1) a') := by
  refine ⟨GradedMonoid.GMul.mul a (HK.gammaNamedRVClass hc C Ξ hΞ (HK.gammaPoint hc C Ξ hΞ)), ?_⟩
  have h : DirectSum.of 𝔉 n a * HK.gammaPointClass hc C Ξ hΞ =
      DirectSum.of 𝔉 (n+1) (GradedMonoid.GMul.mul a
        (HK.gammaNamedRVClass hc C Ξ hΞ (HK.gammaPoint hc C Ξ hΞ))) := by
    rw [HK.gammaPointClass, DirectSum.of_mul_of]
  rw [← h, map_mul, normalized_point, mul_one]

theorem normalized_positive_commute {k m : ℕ} (a : 𝔉 (k+1)) (b : 𝔉 (m+1)) :
    Commute (ν (DirectSum.of 𝔉 (k+1) a)) (ν (DirectSum.of 𝔉 (m+1) b)) := by
  have h := congrArg ν (positive_point_commute hc C Ξ hΞ a b)
  simp only [map_mul, normalized_point, mul_one] at h
  exact h

theorem normalized_homogeneous_commute {n m : ℕ} (a : 𝔉 n) (b : 𝔉 m) :
    Commute (ν (DirectSum.of 𝔉 n a)) (ν (DirectSum.of 𝔉 m b)) := by
  obtain ⟨a', ha⟩ := normalized_raise hc C Ξ hΞ n a
  obtain ⟨b', hb⟩ := normalized_raise hc C Ξ hΞ m b
  rw [ha, hb]
  exact normalized_positive_commute hc C Ξ hΞ a' b'

theorem normalized_semiring_commute (a b : HK.GammaNamedRVSemiring hc C Ξ hΞ) :
    Commute (ν a) (ν b) := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add a c ha hc' => rw [map_add]; exact ha.add_left hc'
  | of n a =>
    induction b using DirectSum.induction_on with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add b c hb hc' => rw [map_add]; exact hb.add_right hc'
    | of m b => exact normalized_homogeneous_commute hc C Ξ hΞ a b

/-- **The Gamma-named normalized coefficient ring is commutative.** -/
theorem normalized_ring_mul_comm (x y : HK.NormalizedGammaRVRing hc C Ξ hΞ) : x * y = y * x := by
  obtain ⟨a, b, hx⟩ := (HK.normalized_gamma_ring_range_iff_difference hc C Ξ hΞ x.val).mp x.property
  obtain ⟨c, d, hy⟩ := (HK.normalized_gamma_ring_range_iff_difference hc C Ξ hΞ y.val).mp y.property
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [hx, hy]
  exact (((normalized_semiring_commute hc C Ξ hΞ a c).sub_left
      (normalized_semiring_commute hc C Ξ hΞ b c)).sub_right
    ((normalized_semiring_commute hc C Ξ hΞ a d).sub_left
      (normalized_semiring_commute hc C Ξ hΞ b d))).eq

end NormalizedCommutativity

/-- The Gamma-named normalized coefficient ring as a commutative ring. -/
instance normalizedGammaCommRing (hc : CanonicalStructure.IsCanonical (M := M)) (C : BaseContext M)
    (Ξ : Set (Values.Gamma (M := M))) (hΞ : Cardinal.mk Ξ < C.κ) :
    CommRing (HK.NormalizedGammaRVRing hc C Ξ hΞ) where
  toRing := Subring.toRing _
  mul_comm := NormalizedCommutativity.normalized_ring_mul_comm hc C Ξ hΞ

end FourierSection2
