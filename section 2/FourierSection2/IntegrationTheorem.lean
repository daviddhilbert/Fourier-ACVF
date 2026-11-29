import FourierSection2.Setting
import Integration7.GammaNamedSection7Results
import Integration7.GammaFunNormalizedRing

/-!
# The integration theorem (Notation 2.12, Theorem 2.13)

Theorem 2.13 is the summary of Proposition 7.9 and Theorems 7.10, 7.13 of
*Integration in ACVF*. Over the base `S = ⟨C.base, Ξ⟩` of a `Setting` these are the
Gamma-named results of the pinned `integration_in_acvf`, which carry no hypothesis putting
names of `Γ`-points into the real base. This file restates them over a `Setting`. Every
statement is a direct application of the upstream theorem; the hypotheses of the setting
(saturation, characteristic `(0, 0)`, smallness, `(VF, Γ)`-generation, the named nontrivial
value) are the fields of `S`.

Notation:

* `S.RVClasses k` is `𝐊₊ µRV[k] / µI_sp` (written `𝐊₊ RV_k` in the paper), the classes of
  `µRV[k]` modulo the blowup congruence; `S.VFClasses k` is `𝐊₊ µVF[k]`.
* `S.RVRing` is `𝐊 RV`, the Grothendieck ring of `⊕ₖ 𝐊₊ RV_k`; `S.VFRing` is `𝐊 µVF[*]`.
* `S.point` is `[1]₁`, the class of `({1}, id, 1)`; `S.cone` is the class of
  `((RV°°)ˣ, id, 1)`; `S.j = [cone] - [1]₁` is the element `𝐣` of Notation 2.12.

The theorem holds over every `S⟨a⟩`: apply these statements to `S.extendVF a` or
`S.extendGamma δ`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M)

/-- The code context of the base: objects over `S` are coded over it (upstream convention). -/
abbrev codes : Set M := ((gammaNamedCodeContext S.C S.Ξ S.hΞ).base : Set M)

/-- Objects of `µRV[k]` over `S` (Definition 2.9, as corrected here). -/
abbrev RVObjects (k : ℕ) := HK.GammaRVObjects S.base S.codes k

/-- `𝐊₊ RV_k = 𝐊₊ µRV[k] / µI_sp`. -/
abbrev RVClasses (k : ℕ) := HK.GammaNamedRVClasses S.hc S.C S.Ξ S.hΞ k

/-- `𝐊₊ µVF[k]`. -/
abbrev VFClasses (k : ℕ) := HK.GammaNamedVFClasses S.hc S.C S.Ξ S.hΞ k

/-- The class of an object of `µRV[k]` in `𝐊₊ RV_k`. -/
abbrev rvClass {k : ℕ} (U : S.RVObjects k) : S.RVClasses k := HK.gammaNamedRVClass S.hc S.C S.Ξ S.hΞ U

/-- The class in `𝐊₊ µVF[k]` of the lift `𝕃 U` of an object of `µRV[k]`. -/
abbrev liftClass {k : ℕ} (U : S.RVObjects k) : S.VFClasses k :=
  HK.gammaNamedVFLiftClass S.hc S.C S.Ξ S.hΞ U

/-- The graded semiring `𝐊₊ RV = ⊕ₖ 𝐊₊ RV_k`. -/
abbrev RVSemiring := HK.GammaNamedRVSemiring S.hc S.C S.Ξ S.hΞ

/-- `𝐊 RV`, the Grothendieck ring of `𝐊₊ RV`. -/
abbrev RVRing := HK.GammaNamedRVRing S.hc S.C S.Ξ S.hΞ

/-- The graded semiring `𝐊₊ µVF[*]`. -/
abbrev VFSemiring : Type := by
  letI := HK.gammaNamedVFClassesAddCommMonoid S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
  letI := HK.gammaNamedVFClassGradedSemiring S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
  exact HK.GammaNamedVFSemiring S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1

/-- `𝐊 µVF[*]`. -/
abbrev VFRing : Type := HK.GammaNamedVFRing S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1

/-- **Theorem 2.13, the lifting criterion** (Int Proposition 7.8 in all degrees, with the
weighted degree-zero convention): two objects of `µRV[k]` have the same class in
`𝐊₊ RV_k` if and only if their lifts have the same class in `𝐊₊ µVF[k]`. -/
theorem theorem_2_13_lift {k : ℕ} (U V : S.RVObjects k) :
    S.rvClass U = S.rvClass V ↔ S.liftClass U = S.liftClass V :=
  HK.gamma_named_proposition_7_8 S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 U V

/-- **Theorem 2.13, the isomorphism `∫₊ : 𝐊₊ µVF[k] → 𝐊₊ RV_k`** in each degree `k ≥ 0`
(Int Proposition 7.9). -/
def integrationAddEquiv (k : ℕ) :
    letI := HK.gammaNamedVFClassesAddCommMonoid S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 k
    S.VFClasses k ≃+ S.RVClasses k :=
  HK.gammaNamedIntegrationAddEquiv S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 k

/-- **Theorem 2.13, the semiring isomorphism `∫₊ : 𝐊₊ µVF[*] → 𝐊₊ RV`** (Int Theorem 7.10). -/
def integrationSemiringEquiv :
    letI := HK.gammaNamedVFClassesAddCommMonoid S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
    letI := HK.gammaNamedVFClassGradedSemiring S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
    HK.GammaNamedVFSemiring S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 ≃+* S.RVSemiring :=
  HK.gammaNamedGradedIntegrationEquiv S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1

/-- **Theorem 2.13, `∫₊ [A] = [U] / µI_sp` if and only if `[A] = [𝕃 U]`** (Int Theorem 7.10). -/
theorem theorem_2_13_integration_iff
    (a : letI := HK.gammaNamedVFClassesAddCommMonoid S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
      letI := HK.gammaNamedVFClassGradedSemiring S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
      HK.GammaNamedVFSemiring S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1)
    (k : ℕ) (U : S.RVObjects k) :
    letI := HK.gammaNamedVFClassesAddCommMonoid S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
    letI := HK.gammaNamedVFClassGradedSemiring S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1
    S.integrationSemiringEquiv a = DirectSum.of S.RVClasses k (S.rvClass U) ↔
      a = DirectSum.of S.VFClasses k (S.liftClass U) :=
  HK.gamma_named_theorem_7_10 S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 a k U

/-- **Theorem 2.13, the ring isomorphism `∫ : 𝐊 µVF[*] → 𝐊 RV`** after groupification
(Int Theorem 7.10). -/
def integrationRingEquiv : S.VFRing ≃+* S.RVRing :=
  HK.gammaNamedIntegrationRingEquiv S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1

/-! ### The element `𝐣` and the kernel (Notation 2.12, Theorem 2.13) -/

/-- The ring `𝐊 µRV[*]` of isomorphism classes, before the blowup congruence. -/
abbrev RawRVRing := HK.GammaNamedRawRVRing S.hc S.C S.Ξ S.hΞ

/-- `[1]₁ = [({1}, id, 1)]`, in the raw ring. -/
def rawPoint : S.RawRVRing :=
  semiringGroupificationOf _ (HK.gammaIsoSemiringClass S.hc S.C S.Ξ S.hΞ (HK.gammaPoint S.hc S.C S.Ξ S.hΞ))

/-- The class of the cone `((RV°°)ˣ, id, 1)`, in the raw ring. -/
def rawCone : S.RawRVRing :=
  semiringGroupificationOf _ (HK.gammaIsoSemiringClass S.hc S.C S.Ξ S.hΞ (HK.gammaCone S.hc S.C S.Ξ S.hΞ))

/-- **`𝐣 = [((RV°°)ˣ, id, 1)] - [1]₁`** (Notation 2.12, as corrected here). -/
def j : S.RawRVRing := S.rawCone - S.rawPoint

theorem j_eq_neg_basic_difference : S.j = -HK.gammaNamedRawBasicDifference S.hc S.C S.Ξ S.hΞ := by
  simp [j, rawCone, rawPoint, HK.gammaNamedRawBasicDifference]

/-- The kernel of `𝐊 µRV[*] → 𝐊 RV`, the kernel of lifting. -/
abbrev kernel : Ideal S.RawRVRing := HK.gammaNamedRawVolumeKernelIdeal S.hc S.C S.Ξ S.hΞ

/-- **Theorem 2.13, the kernel is generated by `𝐣`** (Int Theorem 7.13): the kernel of
`𝐊 µRV[*] → 𝐊 RV` is the two-sided ideal generated by `𝐣`. -/
theorem kernel_eq_span_j : S.kernel = (TwoSidedIdeal.span {S.j}).asIdeal := by
  rw [kernel, HK.gamma_named_raw_volume_kernel_principal, HK.gammaNamedBasicVolumeRelationIdeal,
    j_eq_neg_basic_difference]
  congr 1
  apply le_antisymm
  · exact TwoSidedIdeal.span_le.mpr (by
      rintro x rfl
      have h : -HK.gammaNamedRawBasicDifference S.hc S.C S.Ξ S.hΞ ∈
          TwoSidedIdeal.span {-HK.gammaNamedRawBasicDifference S.hc S.C S.Ξ S.hΞ} :=
        TwoSidedIdeal.subset_span rfl
      simpa using (TwoSidedIdeal.neg_mem _ h))
  · exact TwoSidedIdeal.span_le.mpr (by
      rintro x rfl
      exact TwoSidedIdeal.neg_mem _ (TwoSidedIdeal.subset_span rfl))

/-- **Theorem 2.13, `∫ : 𝐊 µVF[*] ≅ 𝐊 µRV[*] / (𝐣)`** (Int Theorem 7.13). -/
def integrationQuotientEquiv :
    S.VFRing ≃+* (S.RawRVRing ⧸ HK.gammaNamedBasicVolumeRelationIdeal S.hc S.C S.Ξ S.hΞ) :=
  HK.gamma_named_theorem_7_13 S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1

/-! ### The normalized ring

`integration_in_acvf` states Fubini and the change of variables (Int Theorems 7.14, 7.15) over
the normalized coefficient ring: `𝐊 RV` localized at `[1]₁`, a class of degree `k` divided by
`[1]₁ᵏ`. -/

/-- The point class `[1]₁` in `𝐊₊ RV`. -/
abbrev point : S.RVSemiring := HK.gammaPointClass S.hc S.C S.Ξ S.hΞ

/-- `[1]₁` is central in `𝐊₊ RV` (upstream). -/
theorem point_commutes (a : S.RVSemiring) : Commute a S.point :=
  HK.gamma_point_class_commutes S.hc S.C S.Ξ S.hΞ a

/-- The normalized coefficient ring of `integration_in_acvf`. -/
abbrev NormalizedRing := HK.NormalizedGammaRVRing S.hc S.C S.Ξ S.hΞ

/-- The normalization `𝐊₊ RV → NormalizedRing`, `x ↦ x [1]₁⁻ᵏ` on degree `k`. -/
abbrev normalize : S.RVSemiring →+* S.NormalizedRing :=
  HK.normalizedGammaCoefficientMap S.hc S.C S.Ξ S.hΞ

theorem normalize_point : S.normalize S.point = 1 :=
  HK.normalized_gamma_coefficient_point S.hc S.C S.Ξ S.hΞ

end Setting

end FourierSection2
