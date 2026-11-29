import FourierSection2.BaseChange

/-!
# Base changes compose

For settings `S ≤ T ≤ U`, the base change `KRC_S → KRC_U` is the composite of `KRC_S → KRC_T`
and `KRC_T → KRC_U` (`krcExt_krcExt`), and it does not depend on the proof of `S ≤ U`. Each
step of the construction of `krcExt` (`classExt`, `rvExt`, `ringExt`, `locExt`, `normExt`,
`KRCRing.map`) composes. This is what makes pullbacks and fibres `KRC`-linear
(`Hecke.lean`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

namespace KRCRing

variable {N : Type*} [CommRing N] {o c : N}
variable {N' : Type*} [CommRing N'] {o' c' : N'}
variable {N'' : Type*} [CommRing N''] {o'' c'' : N''}

/-- Ring homomorphisms out of `KRC` agreeing on the coefficients and on `s` agree. -/
theorem ringHom_ext {R : Type*} [CommRing R] {F G : KRCRing N o c →+* R}
    (h1 : ∀ x, F (coeff N o c x) = G (coeff N o c x)) (h2 : F (s N o c) = G (s N o c)) : F = G := by
  have hT : F.comp (algebraMap (T0 N o c) (KRCRing N o c)) = G.comp (algebraMap (T0 N o c) (KRCRing N o c)) :=
    IsLocalization.ringHom_ext (Submonoid.powers (u N o c)) (RingHom.ext fun x => h1 x)
  apply RingHom.ext
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      exact congrArg (fun φ : T0 N o c →+* R => φ a) hT
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | monomial n a _ =>
      have ha : F (AdjoinRoot.of (poly N o c) a) = G (AdjoinRoot.of (poly N o c) a) := by
        rw [← AdjoinRoot.algebraMap_eq]
        exact congrArg (fun φ : T0 N o c →+* R => φ a) hT
      have hs : F (AdjoinRoot.root (poly N o c)) = G (AdjoinRoot.root (poly N o c)) := h2
      rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_mul, map_pow, map_pow, ha, hs]

theorem map_comp (φ : N →+* N') (ho : φ o = o') (hc : φ c = c')
    (ψ : N' →+* N'') (ho' : ψ o' = o'') (hc' : ψ c' = c'') :
    (map ψ ho' hc').comp (map φ ho hc) =
      map (ψ.comp φ) (by rw [RingHom.comp_apply, ho, ho']) (by rw [RingHom.comp_apply, hc, hc']) :=
  ringHom_ext (fun x => by simp only [RingHom.comp_apply, map_coeff])
    (by simp only [RingHom.comp_apply, map_s])

theorem map_congr {φ φ' : N →+* N'} (h : φ = φ') (ho : φ o = o') (hc : φ c = c')
    (ho₂ : φ' o = o') (hc₂ : φ' c = c') : map φ ho hc = map φ' ho₂ hc₂ := by
  subst h; rfl

end KRCRing

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable {S T U : Setting M}

theorem Le.trans' (h₁ : S.Le T) (h₂ : T.Le U) : S.Le U :=
  ⟨h₁.real.trans h₂.real, h₁.gamma.trans h₂.gamma, h₁.codes.trans h₂.codes⟩

theorem classExt_classExt (h₁ : S.Le T) (h₂ : T.Le U) (h₃ : S.Le U) (d : ℕ) (a : S.RVClasses d) :
    classExt h₂ d (classExt h₁ d a) = classExt h₃ d a := by
  induction a using HK.gamma_named_class_induction S.hc S.C S.Ξ S.hΞ with
  | h V =>
    rw [classExt_rvClass, classExt_rvClass, classExt_rvClass]
    cases d <;> rfl

theorem rvExt_comp (h₁ : S.Le T) (h₂ : T.Le U) (h₃ : S.Le U) :
    (rvExt h₂).comp (rvExt h₁) = rvExt h₃ := by
  apply DirectSum.ringHom_ext
  intro d a
  rw [RingHom.comp_apply, rvExt_of, rvExt_of, rvExt_of, classExt_classExt]

theorem ringExt_comp (h₁ : S.Le T) (h₂ : T.Le U) (h₃ : S.Le U) :
    (ringExt h₂).comp (ringExt h₁) = ringExt h₃ := by
  apply semiringGroupification_hom_ext
  intro a
  rw [RingHom.comp_apply, ringExt, ringExt, ringExt, semiringGroupificationMap_of,
    semiringGroupificationMap_of, semiringGroupificationMap_of, ← RingHom.comp_apply (rvExt h₂),
    rvExt_comp]

theorem locExt_comp (h₁ : S.Le T) (h₂ : T.Le U) (h₃ : S.Le U) :
    (locExt h₂).comp (locExt h₁) = locExt h₃ := by
  let F := (HK.gammaPointLocalizationMap U.hc U.C U.Ξ U.hΞ).comp (ringExt h₃)
  have hF : IsUnit (F (HK.gammaPointRing S.hc S.C S.Ξ S.hΞ)) := by
    change IsUnit (HK.gammaPointLocalizationMap U.hc U.C U.Ξ U.hΞ (ringExt h₃ _))
    rw [ringExt_point]
    exact centralAwayMap_point_isUnit _
  have e1 := centralAwayLift_unique _ F hF ((locExt h₂).comp (locExt h₁)) (fun r => by
    change locExt h₂ (locExt h₁ (HK.gammaPointLocalizationMap S.hc S.C S.Ξ S.hΞ r)) = F r
    rw [locExt_map, locExt_map]
    change HK.gammaPointLocalizationMap U.hc U.C U.Ξ U.hΞ (ringExt h₂ (ringExt h₁ r)) =
      HK.gammaPointLocalizationMap U.hc U.C U.Ξ U.hΞ (ringExt h₃ r)
    rw [← RingHom.comp_apply (ringExt h₂), ringExt_comp])
  have e2 := centralAwayLift_unique _ F hF (locExt h₃) (fun r => by
    change locExt h₃ (HK.gammaPointLocalizationMap S.hc S.C S.Ξ S.hΞ r) = F r
    exact locExt_map h₃ r)
  exact e1.trans e2.symm

theorem normExt_comp (h₁ : S.Le T) (h₂ : T.Le U) (h₃ : S.Le U) :
    (normExt h₂).comp (normExt h₁) = normExt h₃ := by
  ext x
  change locExt h₂ (locExt h₁ x.val) = locExt h₃ x.val
  rw [← RingHom.comp_apply, locExt_comp]

/-- **Base changes compose**: `KRC_S → KRC_T → KRC_U` is `KRC_S → KRC_U`. -/
theorem krcExt_krcExt (h₁ : S.Le T) (h₂ : T.Le U) (h₃ : S.Le U) (x : S.KRC) :
    krcExt h₂ (krcExt h₁ x) = krcExt h₃ x := by
  have e := KRCRing.map_comp (normExt h₁) (by rw [normExt_normalize, rvExt_o0])
    (by rw [normExt_normalize, rvExt_c0]) (normExt h₂) (by rw [normExt_normalize, rvExt_o0])
    (by rw [normExt_normalize, rvExt_c0])
  have e' := e.trans (KRCRing.map_congr (normExt_comp h₁ h₂ h₃) _ _
    (by rw [normExt_normalize, rvExt_o0]) (by rw [normExt_normalize, rvExt_c0]))
  exact congrArg (fun F : S.KRC →+* U.KRC => F x) e'

/-- `krcExt` does not depend on the proof of `S ≤ T`. -/
theorem krcExt_congr (h h' : S.Le T) (x : S.KRC) : krcExt h x = krcExt h' x := rfl

end Setting

end FourierSection2
