import FourierSection2.BoundedGraphInt

/-!
# Change of variables for definable bijections with the Jacobian property

A **Jacobian map** (`Setting.JacobianMap S n`) is a continuous definable map `φ` on a clopen definable set
`A ⊆ VFⁿ`, bounded on `A`, with a set `B`, a map `ψ` and matrices `jac y` (`y ∈ B`), definable pointwise over the
base, such that for every radius `δ` above a fixed `rad ∈ Γ(S)`:

  `x ∈ A` and `φ(x) ∈ y + 𝔬(0, δ)ⁿ`   if and only if   `y ∈ B` and `x ∈ ψ(y) + jac(y) 𝔬(0, δ)ⁿ`.

That is: `φ` is a bijection of `A` onto `B` with inverse `ψ` (`JacobianMap.φ_mem`, `ψ_mem`, `φ_ψ`, `ψ_φ`), `B` is
open at the radius `rad`, and `ψ` maps every small polydisc around `y` onto its image under the affine map
`u ↦ ψ(y) + jac(y) u` (the Jacobian property; `jac y` is the derivative of `ψ = φ⁻¹` at `y`). No decomposition of
`φ` into maps that change one coordinate is needed.

* **`Setting.Fun.cov J f`**, the function `φ^jcb f` on `VFⁿ`;
* **`Setting.Fun.cov_value`**: its value at `y ∈ B` is `𝐣_{v(det jac(y))} f(ψ(y))`, over the base of `S⟨y⟩`;
  `Setting.Fun.cov_value_of_not_mem`: it vanishes outside `B`;
* **`Setting.Fun.integral_cov : ∫ φ^jcb f = ∫ f`** for every function `f` on `A`.

Proof: let `Φ(x, y) = f(x) 𝟙[φ(x) ∈ y + 𝔬(0, δ)ⁿ]` (`Fun.graphInt`), for `δ = v(e)` large, `e ∈ VF(S)`. Integrating
`y` first gives `𝐨_δⁿ f(x)` (translation invariance over `S⟨x⟩`). Integrating `x` first gives, by the Jacobian
property and the local constancy of `f` at a uniform radius, `f(ψ(y))` times the volume of `ψ(y) + jac(y) 𝔬(0, δ)ⁿ`,
which is `𝐣_{v(det jac(y))} 𝐨_δⁿ` by the affine change of variables over `S⟨y⟩`. Fubini and the invertibility of
`𝐨_{v(e)}ⁿ` give the formula.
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

/-! ### Swapping the two factors of `VFⁿ × VFⁿ` -/

section Flip

variable {n : ℕ}

omit hM in
theorem append_comp_flipN (y x : Fin n → VF M) :
    Fin.append y x ∘ (finAddFlip : Equiv.Perm (Fin (n + n))) = Fin.append x y := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_left, Fin.append_right]
  · simp only [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

theorem flipN_sub (U : Setting M) (x y : Fin n → VF M) :
    Bounded.adjoinPt (U.C.base : Set M) (Fin.append y x) ⊆ Bounded.adjoinPt ((U.extendVF x).C.base : Set M) y := by
  rintro d (hd | ⟨i, rfl⟩)
  · exact Or.inl ((U.base_le_extendVF x).1 hd)
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · show (Fin.append y x (Fin.castAdd n l)).val ∈ _
      rw [Fin.append_left]
      exact Or.inr ⟨l, rfl⟩
    · show (Fin.append y x (Fin.natAdd n l)).val ∈ _
      rw [Fin.append_right]
      exact Or.inl (U.extendVF_contains x l)

theorem flipN_sub' (U : Setting M) (x y : Fin n → VF M) :
    Bounded.adjoinPt (U.C.base : Set M) (Fin.append x y) ⊆ Bounded.adjoinPt ((U.extendVF x).C.base : Set M) y := by
  rintro d (hd | ⟨i, rfl⟩)
  · exact Or.inl ((U.base_le_extendVF x).1 hd)
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · show (Fin.append x y (Fin.castAdd n l)).val ∈ _
      rw [Fin.append_left]
      exact Or.inl (U.extendVF_contains x l)
    · show (Fin.append x y (Fin.natAdd n l)).val ∈ _
      rw [Fin.append_right]
      exact Or.inr ⟨l, rfl⟩

/-- **The slice at `x` of a function on `VFⁿ × VFⁿ` with its two factors swapped**: its value at `y` is the value
at `(y, x)`. -/
theorem Fun.slice_flipN_value {U : Setting M} (Φ : U.Fun (n + n)) (x y : Fin n → VF M) :
    Fun.value (U.extendVF x) (Fun.slice U x (Fun.permute U (finAddFlip : Equiv.Perm (Fin (n + n))) Φ)) y =
      Bounded.baseChangeKRC U.hc (ModelValueGroup M) (flipN_sub U x y) (Fun.value U Φ (Fin.append y x)) := by
  have hpB : Bounded.pairBase (U.C.base : Set M) (Fin.append x y) (Fin.append y x) ⊆
      Bounded.adjoinPt ((U.extendVF x).C.base : Set M) y :=
    Set.union_subset (flipN_sub' U x y) (flipN_sub U x y)
  have hP : ∀ d ∈ Bounded.adjoinPt ((U.extendVF x).C.base : Set M) y ∪
      Bounded.pairBase (U.C.base : Set M) (Fin.append x y) (Fin.append y x),
      (Bounded.adjoinPt ((U.extendVF x).C.base : Set M) y).Definable₁ LRV {d} := by
    rintro d (hd | hd)
    · exact Bounded.definable₁_of_mem hd
    · exact Bounded.definable₁_of_mem (hpB hd)
  apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) U.hc Set.subset_union_left
  rw [Fun.slice_permute_value (S := U) (finAddFlip : Equiv.Perm (Fin (n + n))) Φ x y (Fin.append y x)
    (append_comp_flipN y x), Bounded.baseChangeKRC_comp]

end Flip

/-! ### The two iterated integrals of the thickened graph -/

section Graph

variable {S : Setting M} [S.FieldGenerated] {n : ℕ}

omit [S.FieldGenerated] in
/-- The coordinates of `φ(x)` are definable over `S ∪ {x}`. -/
theorem GraphData.φ_def (D : S.GraphData n) (x : Fin n → VF M) (j : Fin n) :
    (Bounded.adjoinPt (S.C.base : Set M) x).Definable₁ LRV {(D.φ x j).val} := by
  have hF : (Bounded.adjoinPt (S.C.base : Set M) x).DefinableFun LRV (fun _ : Fin 1 → M => D.code (vfValues x) j) :=
    ((D.code_def j).mono (Bounded.subset_adjoinPt (S.C.base : Set M) x)).comp
      (g := fun _ : Fin 1 → M => vfValues x) (fun i => LRV.definableFun_const _ (Or.inr ⟨i, rfl⟩))
  have h := (Set.DefinableFun.proj LRV (A := Bounded.adjoinPt (S.C.base : Set M) x) (i := (0 : Fin 1))).ofPred_eq hF
  rw [D.code_eq] at h
  exact h

/-- **The slice at `y` of the swapped thickened graph**: at `x` it is `f(x)` if `x ∈ A` and `φ(x)` is `δ`-close to
`y`, and `0` otherwise. -/
theorem Fun.graph_slice_value (D : S.GraphData n) (δ : S.Gam) (f : S.Fun n) (y x : Fin n → VF M) :
    Fun.value (S.extendVF y)
        (Fun.slice S y (Fun.permute S (finAddFlip : Equiv.Perm (Fin (n + n))) (Fun.graphInt D δ f))) x =
      if x ∈ D.A ∧ ∀ i, (δ : Gamma M).val < vfValue (y i - D.φ x i) then
        Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          (adjoinPt_mono_base (S₁ := S) (S₂ := S.extendVF y) (S.base_le_extendVF y).1 x) (Fun.value S f x)
      else 0 := by
  rw [Fun.slice_flipN_value, Fun.graphInt_value]
  split_ifs
  · rw [Bounded.baseChangeKRC_comp]
  · rw [map_zero]

/-- **Integrating `y` first**: `∫_y Φ(x, y) = 𝐨_δⁿ f(x)` for `x ∈ A`, and `0` otherwise. -/
theorem Fun.pint_graphInt (D : S.GraphData n) (δ : S.Gam) (f : S.Fun n) :
    Fun.pint S (Fun.graphInt D δ f) = (S.oo δ ^ n) • Fun.restr D.A D.A_def D.A_clopen f := by
  apply Fun.ext
  intro x
  apply S.baseChangeKRC_extendVF_injective_of_fieldGenerated x
  have hST : (S.C.base : Set M) ⊆ ((S.extendVF x).C.base : Set M) := (S.base_le_extendVF x).1
  rw [Fun.pint_value, Fun.smul_value, Fun.restr_value, map_mul, Bounded.baseChangeKRC_comp]
  have hV : Bounded.baseChangeKRC S.hc (ModelValueGroup M)
      ((Bounded.subset_adjoinPt (S.C.base : Set M) x).trans (S.adjoinPt_subset_extendVF x)) (S.oo δ ^ n) =
      (S.extendVF x).oo (gamLift hST δ) ^ n := baseChange_oo_pow hST δ n
  rw [hV]
  by_cases hx : x ∈ D.A
  · have hφT : ∀ j, (D.φ x j).val ∈ ((S.extendVF x).C.base : Set M) := fun j =>
      S.mem_extendVF_base x _ (D.φ_def x j)
    have hsl : Fun.slice S x (Fun.graphInt D δ f) =
        (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF x) (Fun.value S f x)) •
          Fun.translate (S.extendVF x) (D.φ x) hφT ((S.extendVF x).polyBallFun (gamLift hST δ) n) := by
      apply Fun.ext
      intro y
      rw [Fun.slice_value, Fun.graphInt_value, Fun.smul_value, Fun.translate_polyBall_value]
      by_cases hD : ∀ i, (δ : Gamma M).val < vfValue (y i - D.φ x i)
      · have hD' : ∀ i, ((gamLift hST δ : (S.extendVF x).Gam) : Gamma M).val < vfValue (y i - D.φ x i) := hD
        rw [if_pos (And.intro hx hD), if_pos hD', mul_one, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
      · have hD' : ¬ ∀ i, ((gamLift hST δ : (S.extendVF x).Gam) : Gamma M).val < vfValue (y i - D.φ x i) := hD
        rw [if_neg (fun h : x ∈ D.A ∧ ∀ i, (δ : Gamma M).val < vfValue (y i - D.φ x i) => hD h.2), if_neg hD',
          mul_zero, map_zero]
    rw [hsl, Fun.integral_smul, Fun.integral_translate, (S.extendVF x).integral_polyBallFun, if_pos hx, mul_comm]
  · have hsl : Fun.slice S x (Fun.graphInt D δ f) = 0 := Fun.ext fun y => by
      rw [Fun.slice_value, Fun.graphInt_value,
        if_neg (fun h : x ∈ D.A ∧ ∀ i, (δ : Gamma M).val < vfValue (y i - D.φ x i) => hx h.1), map_zero,
        Fun.value_zero]
    rw [hsl, Fun.integral_zero, if_neg hx, map_zero, mul_zero]

end Graph

/-! ### Jacobian maps -/

/-- The value of `L u` is large when the entries of `L` are bounded below and `u` is small. -/
theorem lt_vfValue_mulVec {n : ℕ} {L : Matrix (Fin n) (Fin n) (VF M)} {u : Fin n → VF M} {lam δ ρ : Gamma M}
    (hL : ∀ i j, lam.val ≤ vfValue (L i j)) (hu : ∀ j, δ.val < vfValue (u j)) (hρ : ρ < lam * δ) (i : Fin n) :
    ρ.val < vfValue ((L *ᵥ u) i) := by
  show ρ.val < vfValue (∑ j, L i j * u j)
  apply Finset.sum_induction (fun j => L i j * u j) (fun a => ρ.val < vfValue a)
  · intro a b ha hb
    exact lt_of_lt_of_le (lt_min ha hb) (min_le_value_add a b)
  · rw [(vfValue_eq_infinity_iff (0 : VF M)).mpr rfl]
    exact lt_of_le_of_ne (Values.le_infinity _) ρ.property
  · intro j _
    exact lt_of_lt_of_le (show ρ.val < (lam * δ).val from hρ) (lb_mul (hL i j) (hu j).le)

/-- **A definable bijection with the Jacobian property.** -/
structure JacobianMap (S : Setting M) (n : ℕ) extends GraphData S n where
  /-- The image. -/
  B : Set (Fin n → VF M)
  /-- The inverse. -/
  ψ : (Fin n → VF M) → (Fin n → VF M)
  /-- The derivative of the inverse. -/
  jac : (Fin n → VF M) → Matrix (Fin n) (Fin n) (VF M)
  ψ_def : ∀ y ∈ B, ∀ i, (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(ψ y i).val}
  jac_def : ∀ y ∈ B, ∀ i j, (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {(jac y i j).val}
  jac_det : ∀ y ∈ B, (jac y).det ≠ 0
  /-- A lower bound for the values of the entries of `jac`. -/
  lam : S.Gam
  jac_bdd : ∀ y ∈ B, ∀ i j, (lam : Gamma M).val ≤ vfValue (jac y i j)
  /-- The radius from which the Jacobian property holds. -/
  rad : S.Gam
  /-- **The Jacobian property**: `φ(x) ∈ y + 𝔬(0, δ)ⁿ` exactly when `x ∈ ψ(y) + jac(y) 𝔬(0, δ)ⁿ`. -/
  jacobian : ∀ δ : Gamma M, (rad : Gamma M) ≤ δ → ∀ x y : Fin n → VF M,
    (x ∈ A ∧ ∀ i, δ.val < vfValue (y i - φ x i)) ↔
      (y ∈ B ∧ ∃ u : Fin n → VF M, (∀ i, δ.val < vfValue (u i)) ∧ x = ψ y + jac y *ᵥ u)

namespace JacobianMap

variable {S : Setting M} {n : ℕ} (J : S.JacobianMap n)

theorem jac_mem {y : Fin n → VF M} (hy : y ∈ J.B) (a b : Fin n) :
    (J.jac y a b).val ∈ ((S.extendVF y).C.base : Set M) :=
  S.mem_extendVF_base y _ (J.jac_def y hy a b)

theorem ψ_mem_base {y : Fin n → VF M} (hy : y ∈ J.B) (j : Fin n) :
    (J.ψ y j).val ∈ ((S.extendVF y).C.base : Set M) :=
  S.mem_extendVF_base y _ (J.ψ_def y hy j)

theorem ψ_sub {y : Fin n → VF M} (hy : y ∈ J.B) :
    Bounded.adjoinPt (S.C.base : Set M) (J.ψ y) ⊆ ((S.extendVF y).C.base : Set M) := by
  rintro b (hb | ⟨j, rfl⟩)
  · exact (S.base_le_extendVF y).1 hb
  · exact J.ψ_mem_base hy j

variable [S.FieldGenerated]

/-- The radius, the inverse of the volume of the polydisc and the radius of constancy used for `f`. -/
theorem exists_data (f : S.Fun n) :
    ∃ (δ : S.Gam) (W : S.KRCDiamond), W * S.oo δ ^ n = 1 ∧ (J.rad : Gamma M) ≤ (δ : Gamma M) ∧
      ∃ ρ : S.Gam, (ρ : Gamma M) < (J.lam : Gamma M) * (δ : Gamma M) ∧
        ∀ (a a' : Fin n → VF M), (∀ i, (ρ : Gamma M).val < vfValue (a i - a' i)) →
          ∀ (B : Set M) (h : Bounded.adjoinPt (S.C.base : Set M) a ⊆ B)
            (h' : Bounded.adjoinPt (S.C.base : Set M) a' ⊆ B),
            Bounded.baseChangeKRC S.hc (ModelValueGroup M) h (Fun.value S f a) =
              Bounded.baseChangeKRC S.hc (ModelValueGroup M) h' (Fun.value S f a') := by
  obtain ⟨ρ, hρ⟩ := Fun.exists_uniform_radius f
  obtain ⟨e₁, he₁0, he₁S, h₁⟩ := S.exists_point_above_gam J.rad
  obtain ⟨e₂, he₂0, he₂S, h₂⟩ := S.exists_point_above_gam (ρ * J.lam⁻¹)
  have h₁' : (J.rad : Gamma M) < finiteValue e₁ he₁0 := h₁
  have h₂' : (ρ : Gamma M) * (J.lam : Gamma M)⁻¹ < finiteValue e₂ he₂0 := h₂
  have key : ∀ (e : VF M) (he0 : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M)),
      (J.rad : Gamma M) ≤ finiteValue e he0 → (ρ : Gamma M) * (J.lam : Gamma M)⁻¹ < finiteValue e he0 →
      ∃ (δ : S.Gam) (W : S.KRCDiamond), W * S.oo δ ^ n = 1 ∧ (J.rad : Gamma M) ≤ (δ : Gamma M) ∧
        ∃ ρ' : S.Gam, (ρ' : Gamma M) < (J.lam : Gamma M) * (δ : Gamma M) ∧
          ∀ (a a' : Fin n → VF M), (∀ i, (ρ' : Gamma M).val < vfValue (a i - a' i)) →
            ∀ (B : Set M) (h : Bounded.adjoinPt (S.C.base : Set M) a ⊆ B)
              (h' : Bounded.adjoinPt (S.C.base : Set M) a' ⊆ B),
              Bounded.baseChangeKRC S.hc (ModelValueGroup M) h (Fun.value S f a) =
                Bounded.baseChangeKRC S.hc (ModelValueGroup M) h' (Fun.value S f a') := by
    intro e he0 heS hr hl
    refine ⟨S.valueOf e he0 heS, S.boxInv e he0 heS n, S.boxInv_mul e he0 heS n, hr, ρ, ?_, hρ⟩
    have h := mul_inv_lt_iff_lt_mul.mp hl
    rw [mul_comm] at h
    exact h
  rcases le_total (finiteValue e₁ he₁0) (finiteValue e₂ he₂0) with h | h
  · exact key e₂ he₂0 he₂S (le_of_lt (lt_of_lt_of_le h₁' h)) h₂'
  · exact key e₁ he₁0 he₁S (le_of_lt h₁') (lt_of_lt_of_le h₂' h)

/-- The radius `δ = v(e)` used for `f`. -/
def covRad (f : S.Fun n) : S.Gam := Classical.choose (J.exists_data f)

/-- The inverse of the volume `𝐨_δⁿ`. -/
def covInv (f : S.Fun n) : S.KRCDiamond := Classical.choose (Classical.choose_spec (J.exists_data f))

theorem covInv_mul (f : S.Fun n) : J.covInv f * S.oo (J.covRad f) ^ n = 1 :=
  (Classical.choose_spec (Classical.choose_spec (J.exists_data f))).1

theorem rad_le_covRad (f : S.Fun n) : (J.rad : Gamma M) ≤ (J.covRad f : Gamma M) :=
  (Classical.choose_spec (Classical.choose_spec (J.exists_data f))).2.1

theorem exists_rho (f : S.Fun n) :
    ∃ ρ : S.Gam, (ρ : Gamma M) < (J.lam : Gamma M) * (J.covRad f : Gamma M) ∧
      ∀ (a a' : Fin n → VF M), (∀ i, (ρ : Gamma M).val < vfValue (a i - a' i)) →
        ∀ (B : Set M) (h : Bounded.adjoinPt (S.C.base : Set M) a ⊆ B)
          (h' : Bounded.adjoinPt (S.C.base : Set M) a' ⊆ B),
          Bounded.baseChangeKRC S.hc (ModelValueGroup M) h (Fun.value S f a) =
            Bounded.baseChangeKRC S.hc (ModelValueGroup M) h' (Fun.value S f a') :=
  (Classical.choose_spec (Classical.choose_spec (J.exists_data f))).2.2

end JacobianMap

/-! ### The change of variables -/

section CoV

variable {S : Setting M} [S.FieldGenerated] {n : ℕ}

/-- **The function `φ^jcb f`**: `y ↦ 𝐣_{v(det jac(y))} f(ψ(y))` on `B`, and `0` outside `B`
(`Fun.cov_value`, `Fun.cov_value_of_not_mem`). -/
def Fun.cov (J : S.JacobianMap n) (f : S.Fun n) : S.Fun n :=
  J.covInv f • Fun.pint S (Fun.permute S (finAddFlip : Equiv.Perm (Fin (n + n)))
    (Fun.graphInt J.toGraphData (J.covRad f) f))

/-- **`φ^jcb f` vanishes outside `B`.** -/
theorem Fun.cov_value_of_not_mem (J : S.JacobianMap n) (f : S.Fun n) {y : Fin n → VF M} (hy : y ∉ J.B) :
    Fun.value S (Fun.cov J f) y = 0 := by
  apply S.baseChangeKRC_extendVF_injective_of_fieldGenerated y
  have hsl : Fun.slice S y (Fun.permute S (finAddFlip : Equiv.Perm (Fin (n + n)))
      (Fun.graphInt J.toGraphData (J.covRad f) f)) = 0 := Fun.ext fun x => by
    rw [Fun.graph_slice_value, if_neg (fun h => hy ((J.jacobian _ (J.rad_le_covRad f) x y).mp h).1),
      Fun.value_zero]
  unfold Fun.cov
  rw [Fun.smul_value, map_mul, Fun.pint_value, hsl, Fun.integral_zero, mul_zero, map_zero]

/-- **The value of `φ^jcb f` at `y ∈ B`** is `𝐣_{v(det jac(y))} f(ψ(y))`, over the base of `S⟨y⟩`. -/
theorem Fun.cov_value (J : S.JacobianMap n) (f : S.Fun n) {y : Fin n → VF M} (hy : y ∈ J.B) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF y) (Fun.value S (Fun.cov J f) y) =
      (S.extendVF y).jac (J.jac y).det (J.jac_det y hy) ((S.extendVF y).det_mem (J.jac y) (J.jac_mem hy)) *
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (J.ψ_sub hy) (Fun.value S f (J.ψ y)) := by
  have hST : (S.C.base : Set M) ⊆ ((S.extendVF y).C.base : Set M) := (S.base_le_extendVF y).1
  have hδ := J.rad_le_covRad f
  obtain ⟨ρ, hρlt, hρ⟩ := J.exists_rho f
  have hsl : Fun.slice S y (Fun.permute S (finAddFlip : Equiv.Perm (Fin (n + n)))
      (Fun.graphInt J.toGraphData (J.covRad f) f)) =
      (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (J.ψ_sub hy) (Fun.value S f (J.ψ y))) •
        Fun.affine (S.extendVF y) (J.jac y) (J.jac_mem hy) (J.jac_det y hy) (J.ψ y) (J.ψ_mem_base hy)
          ((S.extendVF y).polyBallFun (gamLift hST (J.covRad f)) n) := by
    apply Fun.ext
    intro x
    rw [Fun.graph_slice_value, Fun.smul_value, Fun.affine_polyBall_value]
    by_cases hc : x ∈ J.A ∧ ∀ i, ((J.covRad f : S.Gam) : Gamma M).val < vfValue (y i - J.φ x i)
    · obtain ⟨-, u, hu, hxu⟩ := (J.jacobian _ hδ x y).mp hc
      have hex : ∃ u : Fin n → VF M,
          (∀ i, ((gamLift hST (J.covRad f) : (S.extendVF y).Gam) : Gamma M).val < vfValue (u i)) ∧
            J.jac y *ᵥ u + J.ψ y = x := ⟨u, hu, by rw [hxu, add_comm]⟩
      rw [if_pos hc, if_pos hex, mul_one, Bounded.baseChangeKRC_comp]
      refine hρ x (J.ψ y) (fun i => ?_) _ _ _
      have e : x i - J.ψ y i = (J.jac y *ᵥ u) i := by
        rw [hxu, Pi.add_apply, add_sub_cancel_left]
      rw [e]
      exact lt_vfValue_mulVec (J.jac_bdd y hy) hu hρlt i
    · have hnex : ¬ ∃ u : Fin n → VF M,
          (∀ i, ((gamLift hST (J.covRad f) : (S.extendVF y).Gam) : Gamma M).val < vfValue (u i)) ∧
            J.jac y *ᵥ u + J.ψ y = x := by
        rintro ⟨u, hu, hux⟩
        exact hc ((J.jacobian _ hδ x y).mpr ⟨hy, u, hu, by rw [← hux, add_comm]⟩)
      rw [if_neg hc, if_neg hnex, mul_zero]
  have hW : Bounded.baseChangeKRC S.hc (ModelValueGroup M) hST (J.covInv f) *
      (S.extendVF y).oo (gamLift hST (J.covRad f)) ^ n = 1 := by
    rw [← baseChange_oo_pow hST, ← map_mul, J.covInv_mul f, map_one]
  unfold Fun.cov
  rw [Fun.smul_value, map_mul, Bounded.baseChangeKRC_comp, Fun.pint_value, hsl, Fun.integral_smul,
    Fun.integral_affine, (S.extendVF y).integral_polyBallFun]
  have e : Bounded.baseChangeKRC S.hc (ModelValueGroup M)
      ((Bounded.subset_adjoinPt (S.C.base : Set M) y).trans (S.adjoinPt_subset_extendVF y)) (J.covInv f) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) hST (J.covInv f) := rfl
  rw [e]
  calc Bounded.baseChangeKRC S.hc (ModelValueGroup M) hST (J.covInv f) *
        (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (J.ψ_sub hy) (Fun.value S f (J.ψ y)) *
          ((S.extendVF y).jac (J.jac y).det (J.jac_det y hy) ((S.extendVF y).det_mem (J.jac y) (J.jac_mem hy)) *
            (S.extendVF y).oo (gamLift hST (J.covRad f)) ^ n))
      = (S.extendVF y).jac (J.jac y).det (J.jac_det y hy) ((S.extendVF y).det_mem (J.jac y) (J.jac_mem hy)) *
          Bounded.baseChangeKRC S.hc (ModelValueGroup M) (J.ψ_sub hy) (Fun.value S f (J.ψ y)) *
          (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hST (J.covInv f) *
            (S.extendVF y).oo (gamLift hST (J.covRad f)) ^ n) := by ring
    _ = _ := by rw [hW, mul_one]

/-- **The change of variables formula** `∫ φ^jcb f = ∫ f`, for a function `f` on `A` and a definable bijection
`φ : A → B` with the Jacobian property. -/
theorem Fun.integral_cov (J : S.JacobianMap n) (f : S.Fun n) (hf : Fun.InsideOn S J.A f) :
    Fun.integral S (Fun.cov J f) = Fun.integral S f := by
  have hr : Fun.restr J.A J.A_def J.A_clopen f = f := Fun.ext fun x => by
    rw [Fun.restr_value]
    split_ifs with hx
    · rfl
    · exact (hf.value_eq_zero x hx).symm
  unfold Fun.cov
  rw [Fun.integral_smul, Fun.integral_pint, Fun.integral_permute,
    ← Fun.integral_pint (S := S) (Fun.graphInt J.toGraphData (J.covRad f) f), Fun.pint_graphInt, hr,
    Fun.integral_smul, ← mul_assoc, J.covInv_mul f, one_mul]

end CoV

end FourierSection2.Setting
