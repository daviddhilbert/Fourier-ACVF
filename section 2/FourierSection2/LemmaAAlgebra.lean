import FourierSection2.KRCAlgebra
import FourierSection2.NormalizedCommutativity
import HilbertMathlib.Foundation.Grothendieck.SemiringGroupificationGrothendieck

/-!
# The algebra behind Lemma A

An equality of values in `KRC_x` unwinds to an equality in `𝐊₊ RV(S⟨x⟩)` after multiplying
by powers of `u = 𝐜₀𝐨₀` and of `[1]₁` and adding a witness class:

* `KRCRing.ofDegree_eq_iff`: in `KRC = N[ū⁻¹][s]/(s² - ū)`, `x̄ s⁻ᵏ = ȳ s⁻ᵏ` if and only if
  `ūⁿ x̄ = ūⁿ ȳ` in `N` for some `n` (the subring `T₀` embeds in `KRC`, and `T₀ = N[ū⁻¹]`);
* `normalized_homogeneous_eq`: in the Gamma-named normalized ring, two homogeneous classes of the
  same degree with equal normalized images satisfy `c + [1]₁ᵐ a = c + [1]₁ᵐ b` in `𝐊₊ RV` for
  some `m` and some class `c` (Ore localization at the central point, and the groupification
  of a semiring as its Grothendieck group, `semiring_groupification_of_eq_iff`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Polynomial

namespace FourierSection2

namespace KRCRing

variable {N : Type*} [CommRing N] {o c : N}

/-- `T₀ → KRC` is injective: a constant is divisible by the monic quadratic `X² - ū` only if
it is zero. -/
theorem algebraMap_T0_injective :
    Function.Injective (algebraMap (T0 N o c) (KRCRing N o c)) := by
  rcases subsingleton_or_nontrivial (T0 N o c) with hs | hs
  · intro a b _; exact Subsingleton.elim _ _
  intro a b h
  rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.of, RingHom.comp_apply, RingHom.comp_apply,
    AdjoinRoot.mk_eq_mk] at h
  by_contra hab
  have h0 : (C (a - b) : Polynomial (T0 N o c)) ≠ 0 := by
    rw [Ne, C_eq_zero, sub_eq_zero]; exact hab
  have hdeg : degree (C (a - b) : Polynomial (T0 N o c)) < degree (poly N o c) := by
    rw [degree_C (by rwa [Ne, C_eq_zero] at h0), degree_eq_natDegree (poly_monic N o c).ne_zero,
      poly_natDegree]
    exact WithBot.coe_lt_coe.mpr (by norm_num)
  exact (poly_monic N o c).not_dvd_of_degree_lt h0 hdeg (by simpa [map_sub] using h)

/-- **`x √u⁻ᵏ = y √u⁻ᵏ` in `KRC` iff `uⁿ x = uⁿ y` for some `n`.** -/
theorem ofDegree_eq_iff (k : ℕ) (x y : N) :
    ofDegree N o c k x = ofDegree N o c k y ↔ ∃ n : ℕ, u N o c ^ n * x = u N o c ^ n * y := by
  constructor
  · intro h
    have h1 : coeff N o c x = coeff N o c y := by
      have hs : (s N o c) ^ k * sInv N o c ^ k = 1 := by rw [← mul_pow, s_mul_sInv, one_pow]
      calc coeff N o c x = coeff N o c x * (sInv N o c ^ k * s N o c ^ k) := by
            rw [mul_comm (sInv N o c ^ k), hs, mul_one]
        _ = ofDegree N o c k x * s N o c ^ k := by rw [ofDegree]; ring
        _ = ofDegree N o c k y * s N o c ^ k := by rw [h]
        _ = coeff N o c y * (sInv N o c ^ k * s N o c ^ k) := by rw [ofDegree]; ring
        _ = coeff N o c y := by rw [mul_comm (sInv N o c ^ k), hs, mul_one]
    have h2 : algebraMap N (T0 N o c) x = algebraMap N (T0 N o c) y :=
      algebraMap_T0_injective h1
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (u N o c)) _).mp h2
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    have h2 : algebraMap N (T0 N o c) x = algebraMap N (T0 N o c) y :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (u N o c)) _).mpr ⟨⟨_, n, rfl⟩, hn⟩
    simp only [ofDegree, coeff, RingHom.comp_apply, h2]

/-- The decomposition `a + b √u` is unique. -/
theorem decomposition_unique {t0 t1 t0' t1' : T0 N o c}
    (h : algebraMap (T0 N o c) (KRCRing N o c) t0 + algebraMap (T0 N o c) (KRCRing N o c) t1 * s N o c =
      algebraMap (T0 N o c) (KRCRing N o c) t0' + algebraMap (T0 N o c) (KRCRing N o c) t1' * s N o c) :
    t0 = t0' ∧ t1 = t1' := by
  rcases subsingleton_or_nontrivial (T0 N o c) with hs | hs
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hmk : AdjoinRoot.mk (poly N o c) (C t0 + C t1 * X) = AdjoinRoot.mk (poly N o c) (C t0' + C t1' * X) := by
    simpa [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq, s] using h
  rw [AdjoinRoot.mk_eq_mk] at hmk
  set d : Polynomial (T0 N o c) := (C t0 + C t1 * X) - (C t0' + C t1' * X) with hd
  have hdeg : d.degree < (poly N o c).degree := by
    rw [degree_eq_natDegree (poly_monic N o c).ne_zero, poly_natDegree]
    calc d.degree ≤ 1 := by
          rw [hd]
          refine (degree_sub_le _ _).trans (max_le ?_ ?_) <;>
            exact (degree_add_le _ _).trans (max_le (degree_C_le.trans (by norm_num))
              ((degree_mul_le _ _).trans (by
                calc degree (C _) + degree X ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
                  _ = 1 := by norm_num)))
      _ < ((2 : ℕ) : WithBot ℕ) := by exact_mod_cast (by norm_num : (1 : ℕ) < 2)
  have hd0 : d = 0 := by
    by_contra hne
    exact (poly_monic N o c).not_dvd_of_degree_lt hne hdeg hmk
  have h0 := congrArg (fun q : Polynomial (T0 N o c) => q.coeff 0) hd0
  have h1 := congrArg (fun q : Polynomial (T0 N o c) => q.coeff 1) hd0
  simp [hd] at h0 h1
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩

/-- **Parity separation.** If `x √u⁻ᵏ + y √u⁻⁽ᵏ⁺¹⁾ = x' √u⁻ᵏ + y' √u⁻⁽ᵏ⁺¹⁾`, the two parts agree
separately. -/
theorem ofDegree_parity (k : ℕ) {x y x' y' : N}
    (h : ofDegree N o c k x + ofDegree N o c (k+1) y = ofDegree N o c k x' + ofDegree N o c (k+1) y') :
    ofDegree N o c k x = ofDegree N o c k x' ∧ ofDegree N o c (k+1) y = ofDegree N o c (k+1) y' := by
  -- write `s⁻¹ = ū⁻¹ s` and `s⁻² = ū⁻¹`
  have hu : IsUnit (algebraMap N (T0 N o c) (u N o c)) := IsLocalization.Away.algebraMap_isUnit _
  let v := hu.unit
  have hsInv : sInv N o c = algebraMap (T0 N o c) (KRCRing N o c) (↑v⁻¹) * s N o c := by
    have hv : algebraMap (T0 N o c) (KRCRing N o c) (v : T0 N o c) = s N o c ^ 2 := by
      rw [IsUnit.unit_spec, s_sq]; rfl
    have hvi : algebraMap (T0 N o c) (KRCRing N o c) (↑v⁻¹) * s N o c ^ 2 = 1 := by
      rw [← hv, ← map_mul, Units.inv_mul, map_one]
    calc sInv N o c = sInv N o c * (algebraMap (T0 N o c) (KRCRing N o c) (↑v⁻¹) * s N o c ^ 2) := by
          rw [hvi, mul_one]
      _ = algebraMap (T0 N o c) (KRCRing N o c) (↑v⁻¹) * s N o c * (sInv N o c * s N o c) := by ring
      _ = _ := by rw [sInv_mul_s, mul_one]
  -- every `x s⁻ʲ` is `a` or `a s` with `a ∈ T₀`, according to the parity of `j`
  have hform : ∀ (j : ℕ) (z : N), ∃ t : T0 N o c,
      ofDegree N o c j z = algebraMap (T0 N o c) (KRCRing N o c) t * s N o c ^ (j % 2) := by
    intro j z
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ j = 2 * q + r := ⟨j / 2, j % 2, Nat.mod_lt _ (by norm_num),
      (Nat.div_add_mod j 2).symm⟩
    refine ⟨algebraMap N (T0 N o c) z * (↑v⁻¹) ^ (q + r), ?_⟩
    have hmod : (2 * q + r) % 2 = r := by omega
    rw [hmod, ofDegree, coeff, RingHom.comp_apply, hsInv, mul_pow, map_mul, map_pow]
    have hs2 : s N o c ^ 2 = algebraMap (T0 N o c) (KRCRing N o c) (v : T0 N o c) := by
      rw [IsUnit.unit_spec, s_sq]; rfl
    have hsr : s N o c ^ (2 * q + r) = algebraMap (T0 N o c) (KRCRing N o c) ((v : T0 N o c) ^ q) * s N o c ^ r := by
      rw [pow_add, pow_mul, hs2, map_pow]
    rw [hsr]
    have hvv : algebraMap (T0 N o c) (KRCRing N o c) (↑v⁻¹) ^ (2 * q + r) *
        algebraMap (T0 N o c) (KRCRing N o c) ((v : T0 N o c) ^ q) =
        algebraMap (T0 N o c) (KRCRing N o c) (↑v⁻¹) ^ (q + r) := by
      rw [← map_pow, ← map_pow, ← map_mul]
      congr 1
      rw [show 2 * q + r = (q + r) + q by ring, pow_add, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    calc algebraMap (T0 N o c) (KRCRing N o c) (algebraMap N (T0 N o c) z) *
          (algebraMap (T0 N o c) (KRCRing N o c) (↑v⁻¹) ^ (2 * q + r) *
            (algebraMap (T0 N o c) (KRCRing N o c) ((v : T0 N o c) ^ q) * s N o c ^ r))
        = algebraMap (T0 N o c) (KRCRing N o c) (algebraMap N (T0 N o c) z) *
          (algebraMap (T0 N o c) (KRCRing N o c) (↑v⁻¹) ^ (2 * q + r) *
            algebraMap (T0 N o c) (KRCRing N o c) ((v : T0 N o c) ^ q)) * s N o c ^ r := by ring
      _ = _ := by rw [hvv]
  obtain ⟨a, ha⟩ := hform k x
  obtain ⟨b, hb⟩ := hform (k+1) y
  obtain ⟨a', ha'⟩ := hform k x'
  obtain ⟨b', hb'⟩ := hform (k+1) y'
  rw [ha, hb, ha', hb'] at h ⊢
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hk1 : (k+1) % 2 = 1 := by omega
    rw [hk, hk1, pow_zero, pow_one, mul_one, mul_one] at h ⊢
    obtain ⟨e0, e1⟩ := decomposition_unique h
    exact ⟨by rw [e0], by rw [e1]⟩
  · have hk1 : (k+1) % 2 = 0 := by omega
    rw [hk, hk1, pow_zero, pow_one, mul_one, mul_one] at h ⊢
    rw [add_comm (algebraMap _ _ a * _), add_comm (algebraMap _ _ a' * _)] at h
    obtain ⟨e0, e1⟩ := decomposition_unique h
    exact ⟨by rw [e1], by rw [e0]⟩

end KRCRing

end FourierSection2

namespace FourierSection2.NormalizedCommutativity

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open IntegrationInACVF.Section7

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M)) (C : BaseContext M)
variable (Ξ : Set (Values.Gamma (M := M))) (hΞ : Cardinal.mk Ξ < C.κ)

local notation "𝔉" => HK.GammaNamedRVClasses hc C Ξ hΞ

/-- Equality in the central localization at the point, for images of the groupification. -/
theorem centralAway_of_eq {A B : HK.GammaNamedRVRing hc C Ξ hΞ}
    (h : HK.gammaPointLocalizationMap hc C Ξ hΞ A = HK.gammaPointLocalizationMap hc C Ξ hΞ B) :
    ∃ m : ℕ, HK.gammaPointRing hc C Ξ hΞ ^ m * A = HK.gammaPointRing hc C Ξ hΞ ^ m * B := by
  change OreLocalization.numeratorRingHom A = OreLocalization.numeratorRingHom B at h
  rw [OreLocalization.numeratorRingHom_apply, OreLocalization.numeratorRingHom_apply,
    OreLocalization.oreDiv_eq_iff] at h
  obtain ⟨⟨_, m, rfl⟩, v, h1, h2⟩ := h
  simp only [OneMemClass.coe_one, mul_one] at h2
  subst h2
  exact ⟨m, h1.symm⟩

/-- **Normalized equality of homogeneous classes.** If two classes of the same degree have
the same image in the normalized ring, then `c + [1]₁ᵐ a = c + [1]₁ᵐ b` in `𝐊₊ RV` for some
`m` and some class `c`. -/
theorem normalized_homogeneous_eq {D : ℕ} (a b : 𝔉 D)
    (h : HK.normalizedGammaCoefficientMap hc C Ξ hΞ (DirectSum.of 𝔉 D a) =
      HK.normalizedGammaCoefficientMap hc C Ξ hΞ (DirectSum.of 𝔉 D b)) :
    ∃ (m : ℕ) (c : HK.GammaNamedRVSemiring hc C Ξ hΞ),
      c + HK.gammaPointClass hc C Ξ hΞ ^ m * DirectSum.of 𝔉 D a =
        c + HK.gammaPointClass hc C Ξ hΞ ^ m * DirectSum.of 𝔉 D b := by
  -- the normalized map is the restriction of the semiring normalization
  have h1 : HK.normalizedGammaSemiringMap hc C Ξ hΞ (DirectSum.of 𝔉 D a) =
      HK.normalizedGammaSemiringMap hc C Ξ hΞ (DirectSum.of 𝔉 D b) := by
    have := congrArg Subtype.val h
    change HK.normalizedGammaRingMap hc C Ξ hΞ (semiringGroupificationOf _ (DirectSum.of 𝔉 D a)) =
      HK.normalizedGammaRingMap hc C Ξ hΞ (semiringGroupificationOf _ (DirectSum.of 𝔉 D b)) at this
    rwa [HK.normalizedGammaRingMap, semiringGroupificationLift_of, semiringGroupificationLift_of] at this
  rw [HK.normalized_gamma_semiring_homogeneous, HK.normalized_gamma_semiring_homogeneous] at h1
  -- cancel the unit `[1]₁⁻ᴰ`
  have h2 : HK.gammaPointLocalizationCoefficients hc C Ξ hΞ (DirectSum.of 𝔉 D a) =
      HK.gammaPointLocalizationCoefficients hc C Ξ hΞ (DirectSum.of 𝔉 D b) := by
    have hu : IsUnit ((↑(HK.gammaLocalizedPointUnit hc C Ξ hΞ)⁻¹ :
        HK.GammaPointLocalization hc C Ξ hΞ) ^ D) := (Units.isUnit _).pow D
    exact hu.mul_left_injective h1
  obtain ⟨m, hm⟩ := centralAway_of_eq hc C Ξ hΞ h2
  -- back to the semiring through the groupification
  have h3 : semiringGroupificationOf _ (HK.gammaPointClass hc C Ξ hΞ ^ m * DirectSum.of 𝔉 D a) =
      semiringGroupificationOf _ (HK.gammaPointClass hc C Ξ hΞ ^ m * DirectSum.of 𝔉 D b) := by
    rw [map_mul, map_mul, map_pow]
    exact hm
  obtain ⟨c, hc'⟩ := (semiring_groupification_of_eq_iff _ _ _).mp h3
  exact ⟨m, c, hc'⟩

end FourierSection2.NormalizedCommutativity
