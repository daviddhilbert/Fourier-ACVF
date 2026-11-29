import FourierSection2.KRCAlgebra
import FourierSection2.NormalizedCommutativity
import Integration7.GammaActualRVProducts
import Integration7.GammaNamedBasicGeneration
import IntegrationSection6.GammaRVRealSets
import IntegrationSection6.FiniteGammaBasicFactors

/-!
# The special volumes and the ring `KRC` over the base (Notation 2.15)

The elements `𝐨₀ = ∫ [(𝔬(0, 0), 1)]` and `𝐜₀ = ∫ [(𝔠(0, 0), 1)]` of `𝐊 RV`, and the ring
`KRC` of Notation 2.15 over the base `S` of a `Setting`.

By Theorem 2.13 the integral of the lift of an object of `µRV[1]` is its class. The disc
`𝔬(0, 0) = 𝔐` is the lift of the cone `(RV^{>1}, id, 1)`, whose domain `RV^{>1}` includes the
absorbing element (upstream `degreeOneConeVolumeObject`; its lift is `rv⁻¹(RV^{>1}) = 𝔐`). The
annulus `v⁻¹(0) = 𝒰` is the lift of `(K^×, id, 1)`. So

* `𝐨₀ = [(RV^{>1}, id, 1)]`, `𝐚₀ = [(K^×, id, 1)]` and `𝐜₀ = 𝐨₀ + 𝐚₀`,

as in Notation 2.15. The object `(K^×, id, 1)` is not in `integration_in_acvf`; it is built
here (`residueUnitsVolumeObject`) exactly as the cone is built upstream. The identification of
the lifts of these two objects with `𝔐` and `𝒰` is how the paper's `𝐨₀`, `𝐚₀` correspond to
these classes; it is the definition of the lift and is not restated as a Lean theorem here.

`𝐨₀ = [1]₁` holds already in `𝐊₊ RV`: it is the basic relation `[point] = [cone]`
behind Theorem 7.13 (`cone_class_eq_point`).

`KRC` is `KRCRing` of `KRCAlgebra.lean` for the Gamma-named normalized ring, which is
commutative by `NormalizedCommutativity.lean`, with `o, c` the normalized images of `𝐨₀`, `𝐜₀`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput)
open IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

section Units

variable {M : Type} [sM : LRV.Structure M]

/-- The residue-field units `K^× = {t ∈ RV : t ≤ 1 ≤ t}`, the equivalence class of `1` for the
preorder of `RV` (Definition 2.2). The absorbing element is not in it. -/
def unitsRV (S : Set M) : DefSet (rawRVSpace (M := M) 1) S where
  carrier := {s | iLe (s 0).val iRVOne ∧ iLe iRVOne (s 0).val}
  definable := by
    have hc : (∅ : Set M).DefinableFun LRV (fun _ : Fin 1 → M => iRVOne) :=
      SpecialTransformations.DefinableConstants.constant
        (SpecialTransformations.DefinableConstants.function_symbol (L := LRV) Fn.rvOne Fin.elim0
          (fun i => i.elim0))
    have hm1 : (∅ : Set M).DefinableMap LRV (fun z : Fin 1 → M => ![z 0, iRVOne]) := by
      intro i; fin_cases i
      · exact Set.DefinableFun.proj LRV
      · exact hc
    have hm2 : (∅ : Set M).DefinableMap LRV (fun z : Fin 1 → M => ![iRVOne, z 0]) := by
      intro i; fin_cases i
      · exact hc
      · exact Set.DefinableFun.proj LRV
    have hr : (∅ : Set M).Definable LRV
        {z : Fin 1 → M | iLe (z (0 : Fin 1)) iRVOne ∧ iLe iRVOne (z (0 : Fin 1))} :=
      ((SpecialTransformations.Section3.GammaParameters.raw_le_definable (∅ : Set M)).preimage_map hm1).inter
        ((SpecialTransformations.Section3.GammaParameters.raw_le_definable (∅ : Set M)).preimage_map hm2)
    have hd := (rawRVSpace (M := M) 1).definable_domain S
    change S.Definable LRV _
    convert hd.inter (hr.mono (Set.empty_subset S)) using 1
    ext z
    constructor
    · rintro ⟨hz, hs⟩
      refine ⟨hz, ?_⟩
      change iLe (z (0 : Fin 1)) iRVOne ∧ iLe iRVOne (z (0 : Fin 1))
      change iLe (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val iRVOne ∧
        iLe iRVOne (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val at hs
      have he := congrFun (rvValues_decode ⟨z,hz⟩) 0
      change (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val = z (0 : Fin 1) at he
      rwa [he] at hs
    · rintro ⟨hz, hs⟩
      refine ⟨hz, ?_⟩
      change iLe (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val iRVOne ∧
        iLe iRVOne (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val
      have he := congrFun (rvValues_decode ⟨z,hz⟩) 0
      change (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val = z (0 : Fin 1) at he
      rwa [he]

/-- The finite-volume RV object `(K^×, id)` of degree `1`. -/
def unitsVolumeRVObject (S : Set M) : RVFiniteObject (M := M) S 1 :=
  ⟨RVObject.mk 1 (unitsRV S) (selectRVTuple id (unitsRV S)),
    @SpecialTransformations.DefinableGeometry.Map.finiteFibres_of_injective LRV M sM _ _ S _ _ _
      (fun _ _ h => Subtype.ext (congrArg
        (fun q : @SpecialTransformations.DefinableGeometry.DefSet.univ LRV M sM
          (@SpecialTransformations.Section4.rawRVSpace M sM 1) S => q.val) h))⟩

variable [hM : M ⊨ Axioms.ACVF]

/-- **The object `(K^×, id, 1)` of `µRV[1]`**, whose lift is the annulus `𝒰 = v⁻¹(0)`. -/
def residueUnitsVolumeObject (S : Set M) : PositiveRVVolumeObject (M := M) S 0 :=
  ⟨unitsVolumeRVObject S, VolumeForm.one _⟩

local notation "N" => (@CanonicalStructure.normalize M sM)

theorem gamma_unitsRV (hc : CanonicalStructure.IsCanonical (M := M)) {B : Base (M := M)} {S : Set M} :
    GammaSetDefinable B {p : Point (M := M) 0 1 | p.2 ∈ (unitsRV (M := M) S).carrier} := by
  have h : GammaSetDefinable B {p : Point (M := M) 0 1 |
      p.2 ∈ @DefSet.carrier LRV M N _ B.real (@unitsRV M N B.real)} := gamma_rv_set_of_real _
  convert h using 1
  ext p
  change (@iLe M sM (p.2 0).val (@iRVOne M sM) ∧ @iLe M sM (@iRVOne M sM) (p.2 0).val) ↔
    (@iLe M N (p.2 0).val (@iRVOne M N) ∧ @iLe M N (@iRVOne M N) (p.2 0).val)
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical hc]

theorem VolumeObjectGamma.residueUnits (hc : CanonicalStructure.IsCanonical (M := M))
    {B : Base (M := M)} (S : Set M) :
    VolumeObjectGamma (residueUnitsVolumeObject (M := M) S) B := by
  have hD : GammaSetDefinable B {p : Point (M := M) 0 1 |
      p.2 ∈ (residueUnitsVolumeObject (M := M) S).underlying.obj.domain.carrier} :=
    gamma_unitsRV hc
  refine ⟨gamma_rv_coordinate_map hc _ id hD (fun _ => rfl), ?_⟩
  exact RVMapGamma.scalarOne hc _ hD

end Units

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M)

/-- The object `(K^×, id, 1)` of `µRV[1]` over `S`. -/
def unitsObject : S.RVObjects 1 :=
  ⟨residueUnitsVolumeObject S.codes,
    (HK.RVVolumeObject.Gamma.positive_iff _).mpr (VolumeObjectGamma.residueUnits S.hc _)⟩

/-- `𝐨₀ = ∫ [(𝔬(0,0), 1)]`, the class of the cone `(RV^{>1}, id, 1)` whose lift is `𝔐`. -/
def o0 : S.RVSemiring :=
  DirectSum.of S.RVClasses 1 (S.rvClass (HK.gammaCone S.hc S.C S.Ξ S.hΞ))

/-- `𝐚₀ = ∫ [(v⁻¹(0), 1)]`, the class of `(K^×, id, 1)`. -/
def a0 : S.RVSemiring := DirectSum.of S.RVClasses 1 (S.rvClass S.unitsObject)

/-- `𝐜₀ = 𝐨₀ + 𝐚₀ = ∫ [(𝔠(0,0), 1)]` (Notation 2.15). -/
def c0 : S.RVSemiring := S.o0 + S.a0

/-- **`𝐨₀ = [1]₁`** (Notation 2.15), already in `𝐊₊ RV`. -/
theorem o0_eq_point : S.o0 = S.point := by
  have h : HK.gammaNamedRVClass S.hc S.C S.Ξ S.hΞ (HK.gammaPoint S.hc S.C S.Ξ S.hΞ) =
      HK.gammaNamedRVClass S.hc S.C S.Ξ S.hΞ (HK.gammaCone S.hc S.C S.Ξ S.hΞ) :=
    (gammaVolumeBlowupClass_eq_iff S.hc (gammaNamedCodeContext S.C S.Ξ S.hΞ) S.base).mpr
      (gamma_degree_one_basic_volume_relation S.hc (gammaNamedCodeContext S.C S.Ξ S.hΞ))
  change DirectSum.of S.RVClasses 1 (HK.gammaNamedRVClass S.hc S.C S.Ξ S.hΞ (HK.gammaCone S.hc S.C S.Ξ S.hΞ)) =
    DirectSum.of S.RVClasses 1 (HK.gammaNamedRVClass S.hc S.C S.Ξ S.hΞ (HK.gammaPoint S.hc S.C S.Ξ S.hΞ))
  rw [h]

theorem normalize_o0 : S.normalize S.o0 = 1 := by
  rw [o0_eq_point]; exact S.normalize_point

/-- **The coefficient ring `KRC`** of Notation 2.15 over the base `S`. -/
abbrev KRC := KRCRing S.NormalizedRing (S.normalize S.o0) (S.normalize S.c0)

/-- The element `x √(𝐜₀𝐨₀)⁻ᵏ` of `KRC` given by a class `x` of degree `k`. -/
def krcOf (k : ℕ) (x : S.RVClasses k) : S.KRC :=
  KRCRing.ofDegree _ _ _ k (S.normalize (DirectSum.of S.RVClasses k x))

/-- `𝐪 = 𝐜₀ √(𝐜₀𝐨₀)⁻¹`. -/
abbrev q : S.KRC := KRCRing.q _ _ _

/-- `𝐪⁻¹ = 𝐨₀ √(𝐜₀𝐨₀)⁻¹`. -/
abbrev qInv : S.KRC := KRCRing.qInv _ _ _

theorem q_mul_qInv : S.q * S.qInv = 1 := KRCRing.q_mul_qInv _ _ _

theorem q_isUnit : IsUnit S.q := KRCRing.q_isUnit _ _ _

/-- `𝐪⁻¹ = √(𝐜₀𝐨₀)⁻¹ [1]₁`-normalized: since `𝐨₀ = [1]₁`, `x √u⁻ᵏ = x̄ 𝐪⁻ᵏ`. -/
theorem krcOf_eq_qInv_pow (k : ℕ) (x : S.RVClasses k) :
    S.krcOf k x = KRCRing.coeff _ _ _ (S.normalize (DirectSum.of S.RVClasses k x)) * S.qInv ^ k :=
  KRCRing.ofDegree_eq_qInv_pow_of_o_eq_one _ _ _ (S.normalize_o0) k _

theorem krcOf_mul {k l : ℕ} (x : S.RVClasses k) (y : S.RVClasses l) :
    S.krcOf k x * S.krcOf l y = S.krcOf (k + l) (GradedMonoid.GMul.mul x y) := by
  rw [krcOf, krcOf, krcOf, KRCRing.ofDegree_mul, ← map_mul, DirectSum.of_mul_of]

theorem krcOf_add {k : ℕ} (x y : S.RVClasses k) :
    S.krcOf k (x + y) = S.krcOf k x + S.krcOf k y := by
  rw [krcOf, krcOf, krcOf, map_add, map_add, KRCRing.ofDegree_add]

/-- `vol(𝔐) = 𝐨₀ √(𝐜₀𝐨₀)⁻¹ = 𝐪⁻¹` (Convention 2.17). -/
theorem krcOf_o0 : S.krcOf 1 (S.rvClass (HK.gammaCone S.hc S.C S.Ξ S.hΞ)) = S.qInv := rfl

/-- `vol(𝔒) = 𝐜₀ √(𝐜₀𝐨₀)⁻¹ = 𝐪` (Convention 2.17). -/
theorem krcOf_c0 :
    S.krcOf 1 (S.rvClass (HK.gammaCone S.hc S.C S.Ξ S.hΞ)) + S.krcOf 1 (S.rvClass S.unitsObject) =
      S.q := by
  rw [← krcOf_add, krcOf, map_add]
  rfl

/-- `vol(𝒰) = 𝐪 - 𝐪⁻¹ = (𝐪² - 1)/𝐪` (Convention 2.17). -/
theorem krcOf_a0 : S.krcOf 1 (S.rvClass S.unitsObject) = S.q - S.qInv := by
  rw [← krcOf_c0, krcOf_o0]; ring

end Setting

end FourierSection2
