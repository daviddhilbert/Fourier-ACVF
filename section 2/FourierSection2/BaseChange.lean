import FourierSection2.FibreFunctions

/-!
# Base change `𝐊₊ RV(S) → 𝐊₊ RV(S')` and `KRC → KRC_a`

For settings `S ≤ S'` (the base and the code context of `S` lie in those of `S'`; for example
`S' = S⟨a⟩`, `Setting.le_extendVF`), an object of `µRV[k]` over `S` is an object over `S'`
(`objExt`), and this respects isomorphism, blowup equivalence, coproducts, products, the unit
and the point. Hence a semiring homomorphism `𝐊₊ RV(S) → 𝐊₊ RV(S')` (`rvExt`), the induced maps
of Grothendieck rings, of the localizations at `[1]₁` and of the normalized rings, and finally
a ring homomorphism `KRC → KRC_{S'}` (`krcExt`) with `krcExt (x √u⁻ᵏ) = x √u⁻ᵏ`
(`krcExt_krcOf`), `krcExt 𝐪 = 𝐪`. It is not known to be injective, and nothing here
claims it is.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

/-- `S ≤ T`: the base and the code context of `S` lie in those of `T`. -/
structure Le (S T : Setting M) : Prop where
  real : S.base.real ⊆ T.base.real
  gamma : S.base.gamma ⊆ T.base.gamma
  codes : S.codes ⊆ T.codes

theorem le_extendVF (S : Setting M) {p : ℕ} (a : Fin p → VFType (M := M)) : S.Le (S.extendVF a) :=
  ⟨(S.base_le_extendVF a).1, (S.base_le_extendVF a).2, S.codes_subset_extend _ _ _ _ _⟩

theorem le_extendGamma (S : Setting M) {p : ℕ} (δ : Fin p → Values.Gamma (M := M)) :
    S.Le (S.extendGamma δ) :=
  ⟨(S.base_le_extendedBase _ _).1, (S.base_le_extendedBase _ _).2, S.codes_subset_extend _ _ _ _ _⟩

variable {S T : Setting M}

theorem Le.dom (h : S.Le T) : GammaBaseDominated S.base T.base :=
  GammaBaseDominated.of_subset h.real h.gamma

/-! ### Objects and classes -/

/-- An object of `µRV[d]` over `S` as an object over `T`. -/
def objExt (h : S.Le T) : {d : ℕ} → S.RVObjects d → T.RVObjects d
  | 0, U => ⟨HK.ZeroRVVolumeObject.extend U.val h.codes,
      (HK.RVVolumeObject.Gamma.zero_iff _).mpr
        ((((HK.RVVolumeObject.Gamma.zero_iff _).mp U.property).extend h.codes).changeBase h.dom)⟩
  | _+1, U => ⟨PositiveRVVolumeObject.extend U.val h.codes,
      (HK.RVVolumeObject.Gamma.positive_iff _).mpr
        ((((HK.RVVolumeObject.Gamma.positive_iff _).mp U.property).extend h.codes).changeBase h.dom)⟩

/-- Classes over `S` to classes over `T`. -/
def classExt (h : S.Le T) : (d : ℕ) → S.RVClasses d → T.RVClasses d
  | 0 => Quotient.map
      (fun U : HK.GammaZeroRVObjects S.base S.codes =>
        (⟨HK.ZeroRVVolumeObject.extend U.val h.codes, (U.property.extend h.codes).changeBase h.dom⟩ :
          HK.GammaZeroRVObjects T.base T.codes))
      (fun _ _ ⟨e, he⟩ => ⟨e.extend h.codes, h.dom.graph (he.extend h.codes)⟩)
  | k+1 => Quotient.map
      (fun U : GammaVolumeObjects S.base S.codes k =>
        (⟨PositiveRVVolumeObject.extend U.val h.codes, (U.property.extend h.codes).changeBase h.dom⟩ :
          GammaVolumeObjects T.base T.codes k))
      (fun _ _ e => (e.extend h.codes).changeBase h.dom)

theorem classExt_rvClass (h : S.Le T) {d : ℕ} (U : S.RVObjects d) :
    classExt h d (S.rvClass U) = T.rvClass (objExt h U) := by
  cases d <;> rfl

theorem classExt_zero (h : S.Le T) (d : ℕ) : classExt h d 0 = 0 := by
  rw [HK.gammaNamedRV_zero_eq, HK.gammaNamedRV_zero_eq]
  exact (classExt_rvClass h _).trans (by cases d <;> rfl)

theorem classExt_add (h : S.Le T) (d : ℕ) (a b : S.RVClasses d) :
    classExt h d (a + b) = classExt h d a + classExt h d b := by
  induction a using HK.gamma_named_class_induction S.hc S.C S.Ξ S.hΞ with
  | h U =>
  induction b using HK.gamma_named_class_induction S.hc S.C S.Ξ S.hΞ with
  | h V =>
  change classExt h d (S.rvClass U + S.rvClass V) = classExt h d (S.rvClass U) + classExt h d (S.rvClass V)
  rw [HK.gammaNamedRV_add_eq, classExt_rvClass, classExt_rvClass, classExt_rvClass,
    HK.gammaNamedRV_add_eq]
  congr 1
  cases d <;> rfl

/-- `classExt` as an additive map. -/
def classExtHom (h : S.Le T) (d : ℕ) : S.RVClasses d →+ T.RVClasses d where
  toFun := classExt h d
  map_zero' := classExt_zero h d
  map_add' := classExt_add h d

theorem classExt_mul (h : S.Le T) {i j : ℕ} (a : S.RVClasses i) (b : S.RVClasses j) :
    classExt h (i+j) (GradedMonoid.GMul.mul a b) =
      GradedMonoid.GMul.mul (classExt h i a) (classExt h j b) := by
  induction a using HK.gamma_named_class_induction S.hc S.C S.Ξ S.hΞ with
  | h U =>
  induction b using HK.gamma_named_class_induction S.hc S.C S.Ξ S.hΞ with
  | h V =>
  change classExt h (i+j) (HK.gammaNamedRVMul S.hc S.C S.Ξ S.hΞ (S.rvClass U) (S.rvClass V)) =
    HK.gammaNamedRVMul T.hc T.C T.Ξ T.hΞ (classExt h i (S.rvClass U)) (classExt h j (S.rvClass V))
  rw [HK.gammaNamedRVMul_class, classExt_rvClass, classExt_rvClass, classExt_rvClass,
    HK.gammaNamedRVMul_class]
  congr 1
  cases i <;> cases j <;> rfl

theorem classExt_one (h : S.Le T) :
    classExt h 0 (GradedMonoid.GOne.one : S.RVClasses 0) = (GradedMonoid.GOne.one : T.RVClasses 0) :=
  rfl

/-! ### The semiring homomorphism and its localizations -/

/-- **Base change `𝐊₊ RV(S) → 𝐊₊ RV(T)`.** -/
def rvExt (h : S.Le T) : S.RVSemiring →+* T.RVSemiring :=
  DirectSum.toSemiring (fun d => (DirectSum.of T.RVClasses d).comp (classExtHom h d))
    (by
      change DirectSum.of T.RVClasses 0 (classExt h 0 GradedMonoid.GOne.one) = 1
      rw [classExt_one]; rfl)
    (fun {i j} a b => by
      change DirectSum.of T.RVClasses (i+j) (classExt h (i+j) (GradedMonoid.GMul.mul a b)) =
        DirectSum.of T.RVClasses i (classExt h i a) * DirectSum.of T.RVClasses j (classExt h j b)
      rw [classExt_mul, DirectSum.of_mul_of])

theorem rvExt_of (h : S.Le T) (d : ℕ) (a : S.RVClasses d) :
    rvExt h (DirectSum.of S.RVClasses d a) = DirectSum.of T.RVClasses d (classExt h d a) :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem rvExt_point (h : S.Le T) : rvExt h S.point = T.point := by
  rw [point, HK.gammaPointClass, rvExt_of, classExt_rvClass]
  rfl

theorem rvExt_o0 (h : S.Le T) : rvExt h S.o0 = T.o0 := by
  rw [o0, rvExt_of, classExt_rvClass]
  rfl

theorem rvExt_a0 (h : S.Le T) : rvExt h S.a0 = T.a0 := by
  rw [a0, rvExt_of, classExt_rvClass]
  rfl

theorem rvExt_c0 (h : S.Le T) : rvExt h S.c0 = T.c0 := by
  rw [c0, c0, map_add, rvExt_o0, rvExt_a0]

/-- The induced map of Grothendieck rings `𝐊 RV(S) → 𝐊 RV(T)`. -/
def ringExt (h : S.Le T) : S.RVRing →+* T.RVRing := semiringGroupificationMap (rvExt h)

theorem ringExt_point (h : S.Le T) :
    ringExt h (HK.gammaPointRing S.hc S.C S.Ξ S.hΞ) = HK.gammaPointRing T.hc T.C T.Ξ T.hΞ := by
  rw [HK.gammaPointRing, ringExt, semiringGroupificationMap_of]
  exact congrArg _ (rvExt_point h)

/-- The induced map of the localizations at `[1]₁`. -/
def locExt (h : S.Le T) :
    HK.GammaPointLocalization S.hc S.C S.Ξ S.hΞ →+* HK.GammaPointLocalization T.hc T.C T.Ξ T.hΞ :=
  centralAwayLift _ ((HK.gammaPointLocalizationMap T.hc T.C T.Ξ T.hΞ).comp (ringExt h)) (by
    change IsUnit (HK.gammaPointLocalizationMap T.hc T.C T.Ξ T.hΞ (ringExt h _))
    rw [ringExt_point]
    exact centralAwayMap_point_isUnit _)

theorem locExt_map (h : S.Le T) (r : S.RVRing) :
    locExt h (HK.gammaPointLocalizationMap S.hc S.C S.Ξ S.hΞ r) =
      HK.gammaPointLocalizationMap T.hc T.C T.Ξ T.hΞ (ringExt h r) :=
  centralAwayLift_map _ _ _ r

theorem locExt_coefficients (h : S.Le T) (a : S.RVSemiring) :
    locExt h (HK.gammaPointLocalizationCoefficients S.hc S.C S.Ξ S.hΞ a) =
      HK.gammaPointLocalizationCoefficients T.hc T.C T.Ξ T.hΞ (rvExt h a) := by
  change locExt h (HK.gammaPointLocalizationMap S.hc S.C S.Ξ S.hΞ (semiringGroupificationOf _ a)) =
    HK.gammaPointLocalizationMap T.hc T.C T.Ξ T.hΞ (semiringGroupificationOf _ (rvExt h a))
  rw [locExt_map, ringExt, semiringGroupificationMap_of]

theorem locExt_unit (h : S.Le T) :
    locExt h (HK.gammaLocalizedPointUnit S.hc S.C S.Ξ S.hΞ : HK.GammaPointLocalization S.hc S.C S.Ξ S.hΞ) =
      (HK.gammaLocalizedPointUnit T.hc T.C T.Ξ T.hΞ : HK.GammaPointLocalization T.hc T.C T.Ξ T.hΞ) := by
  rw [HK.gamma_localized_point_unit_value, HK.gamma_localized_point_unit_value, locExt_map,
    ringExt_point]

theorem locExt_unit_inv (h : S.Le T) :
    locExt h (↑(HK.gammaLocalizedPointUnit S.hc S.C S.Ξ S.hΞ)⁻¹ : HK.GammaPointLocalization S.hc S.C S.Ξ S.hΞ) =
      (↑(HK.gammaLocalizedPointUnit T.hc T.C T.Ξ T.hΞ)⁻¹ : HK.GammaPointLocalization T.hc T.C T.Ξ T.hΞ) := by
  have hu : Units.map (locExt h).toMonoidHom (HK.gammaLocalizedPointUnit S.hc S.C S.Ξ S.hΞ) =
      HK.gammaLocalizedPointUnit T.hc T.C T.Ξ T.hΞ :=
    Units.ext (locExt_unit h)
  have := congrArg (fun u => ((u⁻¹ : (HK.GammaPointLocalization T.hc T.C T.Ξ T.hΞ)ˣ) :
    HK.GammaPointLocalization T.hc T.C T.Ξ T.hΞ)) hu
  simpa [Units.coe_map_inv] using this

theorem locExt_normalized (h : S.Le T) (a : S.RVSemiring) :
    locExt h (HK.normalizedGammaSemiringMap S.hc S.C S.Ξ S.hΞ a) =
      HK.normalizedGammaSemiringMap T.hc T.C T.Ξ T.hΞ (rvExt h a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of d x =>
    rw [HK.normalized_gamma_semiring_homogeneous, rvExt_of, HK.normalized_gamma_semiring_homogeneous,
      map_mul, map_pow, locExt_coefficients, locExt_unit_inv, rvExt_of]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem locExt_normalizedRing (h : S.Le T) (r : S.RVRing) :
    locExt h (HK.normalizedGammaRingMap S.hc S.C S.Ξ S.hΞ r) =
      HK.normalizedGammaRingMap T.hc T.C T.Ξ T.hΞ (ringExt h r) := by
  have := semiringGroupification_hom_ext (f := (locExt h).comp (HK.normalizedGammaRingMap S.hc S.C S.Ξ S.hΞ))
    (g := (HK.normalizedGammaRingMap T.hc T.C T.Ξ T.hΞ).comp (ringExt h)) (fun a => by
      simp only [RingHom.comp_apply, HK.normalizedGammaRingMap, ringExt, semiringGroupificationMap_of,
        semiringGroupificationLift_of]
      exact locExt_normalized h a)
  exact DFunLike.congr_fun this r

/-- The induced map of the normalized rings. -/
def normExt (h : S.Le T) : S.NormalizedRing →+* T.NormalizedRing :=
  (locExt h).restrict _ _ (fun x hx => by
    obtain ⟨r, rfl⟩ := hx
    exact ⟨ringExt h r, (locExt_normalizedRing h r).symm⟩)

theorem normExt_normalize (h : S.Le T) (a : S.RVSemiring) :
    normExt h (S.normalize a) = T.normalize (rvExt h a) := by
  apply Subtype.ext
  change locExt h (HK.normalizedGammaRingMap S.hc S.C S.Ξ S.hΞ (semiringGroupificationOf _ a)) =
    HK.normalizedGammaRingMap T.hc T.C T.Ξ T.hΞ (semiringGroupificationOf _ (rvExt h a))
  rw [locExt_normalizedRing, ringExt, semiringGroupificationMap_of]

/-- **Base change `KRC → KRC_T`**; for `T = S⟨a⟩` this is `KRC → KRC_a`. -/
def krcExt (h : S.Le T) : S.KRC →+* T.KRC :=
  KRCRing.map (normExt h) (by rw [normExt_normalize, rvExt_o0]) (by rw [normExt_normalize, rvExt_c0])

theorem krcExt_krcOf (h : S.Le T) (d : ℕ) (a : S.RVClasses d) :
    krcExt h (S.krcOf d a) = T.krcOf d (classExt h d a) := by
  rw [krcExt, krcOf, KRCRing.map_ofDegree, normExt_normalize, rvExt_of]
  rfl

theorem krcExt_q (h : S.Le T) : krcExt h S.q = T.q := KRCRing.map_q _ _ _

theorem krcExt_qInv (h : S.Le T) : krcExt h S.qInv = T.qInv := KRCRing.map_qInv _ _ _

/-- The base change `KRC → KRC_x` to `S⟨x⟩`. -/
abbrev toPoint (S : Setting M) {p : ℕ} (x : Fin p → VFType (M := M)) : S.KRC →+* (S.extendVF x).KRC :=
  krcExt (S.le_extendVF x)

end Setting

end FourierSection2
