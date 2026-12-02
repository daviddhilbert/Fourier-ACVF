import FourierSection2.BoundedJacobianCoV

/-!
# Jacobian maps: what the hypothesis says, and a constructor

* `JacobianMap.φ_mem`, `ψ_mem`, `φ_ψ`, `ψ_φ`: a Jacobian map is a bijection `φ : A → B` with inverse `ψ`.
* `JacobianMap.ofInclusions`: a Jacobian map from a bijection `φ : A → B` with inverse `ψ` such that, for every radius
  `δ ≥ rad`, `B` is open at the radius `δ`, `ψ(y + 𝔬(0, δ)ⁿ) ⊆ ψ(y) + jac(y) 𝔬(0, δ)ⁿ` and
  `φ(ψ(y) + jac(y) 𝔬(0, δ)ⁿ) ⊆ y + 𝔬(0, δ)ⁿ` (first-order approximation of `ψ` and of `φ` at a definable radius).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open scoped Matrix

namespace FourierSection2.Setting

open Bounded Bounded.Graph Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

theorem lt_vfValue_zero (δ : Gamma M) : δ.val < vfValue (0 : VF M) := by
  rw [(vfValue_eq_infinity_iff (0 : VF M)).mpr rfl]
  exact lt_of_le_of_ne (Values.le_infinity _) δ.property

theorem lt_vfValue_sub_comm {δ : Gamma M} {a b : VF M} (h : δ.val < vfValue (a - b)) : δ.val < vfValue (b - a) := by
  have e : vfValue (b - a) = vfValue (a - b) := by
    rw [← neg_sub a b]
    exact vfValue_neg' (a - b)
  rw [e]
  exact h

namespace JacobianMap

variable {S : Setting M} {n : ℕ} (J : S.JacobianMap n)

/-- `φ` maps `A` into `B`. -/
theorem φ_mem {x : Fin n → VF M} (hx : x ∈ J.A) : J.φ x ∈ J.B :=
  ((J.jacobian J.rad le_rfl x (J.φ x)).mp ⟨hx, fun i => by rw [sub_self]; exact lt_vfValue_zero _⟩).1

/-- `ψ` maps `B` into `A`. -/
theorem ψ_mem {y : Fin n → VF M} (hy : y ∈ J.B) : J.ψ y ∈ J.A :=
  ((J.jacobian J.rad le_rfl (J.ψ y) y).mpr ⟨hy, 0, fun _ => lt_vfValue_zero _, by
    rw [Matrix.mulVec_zero, add_zero]⟩).1

/-- `φ ∘ ψ = id` on `B`. -/
theorem φ_ψ {y : Fin n → VF M} (hy : y ∈ J.B) : J.φ (J.ψ y) = y := by
  funext i
  by_contra hne
  have hd : y i - J.φ (J.ψ y) i ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h := ((J.jacobian (max (J.rad : Gamma M) (finiteValue _ hd)) (le_max_left _ _) (J.ψ y) y).mpr
    ⟨hy, 0, fun _ => lt_vfValue_zero _, by rw [Matrix.mulVec_zero, add_zero]⟩).2 i
  exact absurd h (not_lt.mpr (show (finiteValue _ hd).val ≤ (max (J.rad : Gamma M) (finiteValue _ hd)).val from
    le_max_right _ _))

/-- `ψ ∘ φ = id` on `A`. -/
theorem ψ_φ {x : Fin n → VF M} (hx : x ∈ J.A) : J.ψ (J.φ x) = x := by
  have hB := J.φ_mem hx
  have hinj : Function.Injective (J.jac (J.φ x)).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (J.jac_det _ hB)))
  have hz : ∀ δ : Gamma M, ∀ i, δ.val < vfValue (J.φ x i - J.φ x i) := fun δ i => by
    rw [sub_self]
    exact lt_vfValue_zero _
  obtain ⟨-, u₀, -, hu₀⟩ := (J.jacobian J.rad le_rfl x (J.φ x)).mp ⟨hx, hz _⟩
  by_contra hne
  have hu₀ne : u₀ ≠ 0 := by
    rintro rfl
    apply hne
    have h := hu₀
    rw [Matrix.mulVec_zero, add_zero] at h
    exact h.symm
  obtain ⟨i, hi⟩ : ∃ i, u₀ i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hu₀ne (funext hall)
  obtain ⟨-, u, hu, hxu⟩ := (J.jacobian (max (J.rad : Gamma M) (finiteValue _ hi)) (le_max_left _ _) x
    (J.φ x)).mp ⟨hx, hz _⟩
  have huu : u = u₀ := hinj (add_left_cancel (hxu.symm.trans hu₀))
  subst huu
  exact absurd (hu i) (not_lt.mpr (show (finiteValue _ hi).val ≤ (max (J.rad : Gamma M) (finiteValue _ hi)).val from
    le_max_right _ _))

/-- **A Jacobian map from first-order approximations of `ψ` and of `φ`** at a definable radius. -/
def ofInclusions (D : S.GraphData n) (B : Set (Fin n → VF M)) (ψ : (Fin n → VF M) → (Fin n → VF M))
    (jac : (Fin n → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (ψ_def : ∀ y ∈ B, ∀ i, (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(ψ y i).val})
    (jac_def : ∀ y ∈ B, ∀ i j, (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(jac y i j).val})
    (jac_det : ∀ y ∈ B, (jac y).det ≠ 0) (lam : S.Gam)
    (jac_bdd : ∀ y ∈ B, ∀ i j, (lam : Gamma M).val ≤ vfValue (jac y i j)) (rad : S.Gam)
    (hφ : ∀ x ∈ D.A, D.φ x ∈ B ∧ ψ (D.φ x) = x)
    (hopen : ∀ δ : Gamma M, (rad : Gamma M) ≤ δ → ∀ y ∈ B, ∀ y' : Fin n → VF M,
      (∀ i, δ.val < vfValue (y' i - y i)) → y' ∈ B)
    (hψ : ∀ δ : Gamma M, (rad : Gamma M) ≤ δ → ∀ y ∈ B, ∀ y' ∈ B, (∀ i, δ.val < vfValue (y' i - y i)) →
      ∃ u : Fin n → VF M, (∀ i, δ.val < vfValue (u i)) ∧ ψ y' = ψ y + jac y *ᵥ u)
    (hφ' : ∀ δ : Gamma M, (rad : Gamma M) ≤ δ → ∀ y ∈ B, ∀ u : Fin n → VF M, (∀ i, δ.val < vfValue (u i)) →
      ψ y + jac y *ᵥ u ∈ D.A ∧ ∀ i, δ.val < vfValue (D.φ (ψ y + jac y *ᵥ u) i - y i)) :
    S.JacobianMap n where
  toGraphData := D
  B := B
  ψ := ψ
  jac := jac
  ψ_def := ψ_def
  jac_def := jac_def
  jac_det := jac_det
  lam := lam
  jac_bdd := jac_bdd
  rad := rad
  jacobian := by
    intro δ hδ x y
    constructor
    · rintro ⟨hx, hD⟩
      obtain ⟨hB, hinv⟩ := hφ x hx
      have hy : y ∈ B := hopen δ hδ (D.φ x) hB y hD
      obtain ⟨u, hu, hxu⟩ := hψ δ hδ y hy (D.φ x) hB (fun i => lt_vfValue_sub_comm (hD i))
      exact ⟨hy, u, hu, hinv.symm.trans hxu⟩
    · rintro ⟨hy, u, hu, rfl⟩
      obtain ⟨hA, hD⟩ := hφ' δ hδ y hy u hu
      exact ⟨hA, fun i => lt_vfValue_sub_comm (hD i)⟩

end JacobianMap

end FourierSection2.Setting
