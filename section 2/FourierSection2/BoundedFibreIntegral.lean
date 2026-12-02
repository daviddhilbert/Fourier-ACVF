import FourierSection2.BoundedIntegralRV

/-!
# The hypothesis of Lemma A at a point, over `S⟨a⟩` and on the `RV` side

Let `S` be a setting and `X`, `Y` objects of `μ_Γ VF^⋄[n + k]` over the base of `S`, read as
representatives of degree `k` on `VFⁿ`. For `a ∈ VFⁿ` the fibre `X_a` is an object over the base of
the setting `S⟨a⟩` (`Setting.fibreAt`); that base has a `VF`-generated field base
(`Setting.fieldBase`). If `X` and `Y` have the same value at `a`, then

* `Setting.gcl_fibreAt_of_valueAt_eq`: for every large `N` the objects `X_a × (𝒪 × 𝔐)ᴺ` and
  `Y_a × (𝒪 × 𝔐)ᴺ` have the same class in the Grothendieck group over `S⟨a⟩`;
* `Setting.integral_fibreAt_of_valueAt_eq`: for every large `N` their bounded integrals over
  `S⟨a⟩` become equal in `K₊ μ_Γ RV^db / μIsp^db` after adding one element.

Conversely, over the base of `S` itself, stable equality of the bounded integrals of
`X × (𝒪 × 𝔐)ᴺ⁺¹` and `Y × (𝒪 × 𝔐)ᴺ⁺¹` gives equal integrals in `KRC^⋄`
(`Setting.integral_eq_of_stable`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing
open DiamondIntegral.Section7.LiftClasses DiamondIntegral.Section7.Proposition724

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : Setting M)

theorem one_mem_base : (1 : VF M).val ∈ (S.C.base : Set M) :=
  (S.fieldBase.mem_iff 1).mp (one_mem _)

theorem zero_mem_base : (0 : VF M).val ∈ (S.C.base : Set M) :=
  (S.fieldBase.mem_iff 0).mp (zero_mem _)

theorem neg_one_mem_base : (-1 : VF M).val ∈ (S.C.base : Set M) :=
  (S.fieldBase.mem_iff (-1)).mp (neg_mem (one_mem _))

variable {n k : ℕ}

theorem adjoinPt_subset_extendVF (a : Fin n → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) a ⊆ ((S.extendVF a).C.base : Set M) := by
  rintro x (hx | ⟨i, rfl⟩)
  · exact (S.base_le_extendVF a).1 hx
  · exact S.extendVF_contains a i

/-- **The fibre `X_a` over the base of `S⟨a⟩`.** -/
def fibreAt (X : VFObject (M := M) (S.C.base : Set M) (n + k)) (a : Fin n → VF M) :
    VFObject (M := M) ((S.extendVF a).C.base : Set M) k :=
  Bounded.extObj (S.adjoinPt_subset_extendVF a) (Bounded.fibreObject X a)

/-- **Equal values at `a` give equal classes of `X_a uᴺ` and `Y_a uᴺ` in the Grothendieck group
over `S⟨a⟩`, for every large `N`.** -/
theorem gcl_fibreAt_of_valueAt_eq (X Y : VFObject (M := M) (S.C.base : Set M) (n + k)) (a : Fin n → VF M)
    (h : Bounded.valueAt S.hc (ModelValueGroup M) X a = Bounded.valueAt S.hc (ModelValueGroup M) Y a) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      Bounded.gcl S.hc (ModelValueGroup M) (Bounded.uPowObj S.hc (S.fibreAt X a) N) =
        Bounded.gcl S.hc (ModelValueGroup M) (Bounded.uPowObj S.hc (S.fibreAt Y a) N) := by
  obtain ⟨N₀, hN₀⟩ := (Bounded.valueAt_eq_iff S.hc (ModelValueGroup M) X Y a).mp h
  have hb := congrArg (Bounded.baseChange S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)) hN₀
  rw [map_mul, map_mul, map_pow, Bounded.baseChange_uD, Bounded.baseChange_cls, Bounded.baseChange_cls] at hb
  refine ⟨N₀, fun N hN => ?_⟩
  refine Bounded.gcl_eq_of_cls_eq S.hc (ModelValueGroup M) (S.extendVF a).one_mem_base
    (S.extendVF a).neg_one_mem_base (S.extendVF a).zero_mem_base (S.extendVF a).C.model00
    (S.extendVF a).C.uncountable (S.extendVF a).C.saturated modelValued_compatible (S.extendVF a).C.small
    (S.extendVF a).nontrivialGamma _ _ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Bounded.cls_uPowObj, Bounded.cls_uPowObj, pow_add]
  calc _ = (Bounded.uD S.hc (ModelValueGroup M) _ ^ N₀ * Bounded.cls S.hc (S.fibreAt X a)) *
        Bounded.uD S.hc (ModelValueGroup M) _ ^ d := by ring
    _ = (Bounded.uD S.hc (ModelValueGroup M) _ ^ N₀ * Bounded.cls S.hc (S.fibreAt Y a)) *
        Bounded.uD S.hc (ModelValueGroup M) _ ^ d := by rw [fibreAt, fibreAt, hb]
    _ = _ := by ring

/-! ### The bounded integral over the base of a setting -/

/-- The `VF`-names supporting the base of `S`: the names of its field. -/
def supportNames : Set M :=
  vfFieldNames S.fieldBase.field ∪ Set.range (vfValues (Fin.elim0 : Fin 0 → VF M))

theorem support :
    (∀ x ∈ S.supportNames, iVF x) ∧ S.supportNames ⊆ (S.C.base : Set M) ∧
      (S.C.base : Set M) ⊆ algebraicClosureSet S.supportNames ∧
      ∃ x : vfAlgebraicClosureField S.supportNames, x ≠ 0 ∧ Valued.v x.val ≠ 1 :=
  support_of_base S.fieldBase S.fieldBase_nontrivial

/-- **The bounded integral** `∫⁺ : K₊ μ_Γ VF^⋄[m + 1] → K₊ μ_Γ RV^db[m + 1] / μIsp^db` of
Forey and Yin, over the base of `S`. -/
def rvIntegral (m : ℕ) :
    KPlus (S.C.base : Set M) (ModelValueGroup M) S.hc (m + 1) →+ IspQuot (BT S.C.base) m :=
  integralOf S.C.model00 S.hc S.C.uncountable S.C.saturated modelValued_compatible S.supportNames
    S.support.1 S.support.2.1 S.support.2.2.1 S.support.2.2.2 S.C.small S.nontrivialGamma

/-- **Theorem 7.26 of Forey and Yin over the base of a setting** (semigroup part): the bounded
integral is bijective in every positive degree. -/
theorem rvIntegral_bijective (m : ℕ) : Function.Bijective (S.rvIntegral m) :=
  integral_bijective S.C.model00 S.hc S.C.uncountable S.C.saturated modelValued_compatible S.supportNames
    S.support.1 S.support.2.1 S.support.2.2.1 S.support.2.2.2 S.C.small S.nontrivialGamma
    S.fieldBase S.fieldBase_nontrivial

/-- Equality in the Grothendieck group is stable equality of the bounded integrals. -/
theorem gcl_eq_iff_rvIntegral {m : ℕ} (A B : VFObject (M := M) (S.C.base : Set M) (m + 1)) :
    Bounded.gcl S.hc (ModelValueGroup M) A = Bounded.gcl S.hc (ModelValueGroup M) B ↔
      ∃ q : IspQuot (BT S.C.base) m,
        S.rvIntegral m (vfClass (ModelValueGroup M) S.hc A) + q =
          S.rvIntegral m (vfClass (ModelValueGroup M) S.hc B) + q :=
  Bounded.gcl_eq_iff_integral S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
    modelValued_compatible S.supportNames S.support.1 S.support.2.1 S.support.2.2.1 S.support.2.2.2
    S.C.small S.nontrivialGamma S.fieldBase S.fieldBase_nontrivial A B

/-- **Equal values at `a`, on the `RV` side**: for every large `N` the bounded integrals over
`S⟨a⟩` of `X_a uᴺ⁺¹` and `Y_a uᴺ⁺¹` are equal after adding one element. -/
theorem integral_fibreAt_of_valueAt_eq (X Y : VFObject (M := M) (S.C.base : Set M) (n + k)) (a : Fin n → VF M)
    (h : Bounded.valueAt S.hc (ModelValueGroup M) X a = Bounded.valueAt S.hc (ModelValueGroup M) Y a) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ q : IspQuot (BT (S.extendVF a).C.base) (Bounded.uDeg k N + 1),
      (S.extendVF a).rvIntegral (Bounded.uDeg k N + 1)
          (vfClass (ModelValueGroup M) S.hc (Bounded.uPowObj S.hc (S.fibreAt X a) (N + 1))) + q =
        (S.extendVF a).rvIntegral (Bounded.uDeg k N + 1)
          (vfClass (ModelValueGroup M) S.hc (Bounded.uPowObj S.hc (S.fibreAt Y a) (N + 1))) + q := by
  obtain ⟨N₀, hN₀⟩ := S.gcl_fibreAt_of_valueAt_eq X Y a h
  exact ⟨N₀, fun N hN => ((S.extendVF a).gcl_eq_iff_rvIntegral _ _).mp (hN₀ (N + 1) (hN.trans N.le_succ))⟩

/-- **Back to `KRC^⋄`**: if the bounded integrals of `X uᴺ⁺¹` and `Y uᴺ⁺¹` over the base of `S`
are equal after adding one element, then `X` and `Y` have the same integral. -/
theorem integral_eq_of_stable (X Y : VFObject (M := M) (S.C.base : Set M) (n + k)) (N : ℕ)
    (h : ∃ q : IspQuot (BT S.C.base) (Bounded.uDeg (n + k) N + 1),
      S.rvIntegral (Bounded.uDeg (n + k) N + 1)
          (vfClass (ModelValueGroup M) S.hc (Bounded.uPowObj S.hc X (N + 1))) + q =
        S.rvIntegral (Bounded.uDeg (n + k) N + 1)
          (vfClass (ModelValueGroup M) S.hc (Bounded.uPowObj S.hc Y (N + 1))) + q) :
    Bounded.integral S.hc (ModelValueGroup M) X = Bounded.integral S.hc (ModelValueGroup M) Y := by
  have hg := (S.gcl_eq_iff_rvIntegral _ _).mpr h
  have hcls := Bounded.cls_eq_of_gcl_eq S.hc (ModelValueGroup M) hg
  rw [Bounded.cls_uPowObj, Bounded.cls_uPowObj] at hcls
  refine (Bounded.integral_eq_iff S.hc (ModelValueGroup M) X Y).mpr ⟨N + 1, ?_⟩
  rw [mul_comm, hcls, mul_comm]

end FourierSection2.Setting
