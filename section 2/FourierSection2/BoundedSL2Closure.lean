import FourierSection2.BoundedSL2Units
import FourierSection2.BoundedSettingBC

/-!
# Closure of the Iwahori–Hecke algebra under convolution

* `Setting.pint_value_eq_of`: values of a partial integral at two points agree, after base change to a common
  setting `U`, when the integrand agrees pointwise along the two slices.
* `SL2Psi.mu_prod : μ(j a, x) = j μ(a, x)`.
* **`Setting.Fun.conv_isLeft`**: `f * g` is left `I`-invariant when `g` is.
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

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem mmul_assoc (A B C : Fin 2 → Fin 2 → VF M) : mmul (mmul A B) C = mmul A (mmul B C) := by
  funext i j
  simp only [mmul]
  ring

theorem prod_offLine {j a : Fin 3 → VF M} (hj : OffLine j) (ha : OffLine a) : OffLine (prod j a) := by
  rw [prod_eq]
  exact psi_offLine (by rw [det_mmul, det_ent hj, det_ent ha, one_mul])

/-- **`(j a) x⁻¹ = j (a x⁻¹)`.** -/
theorem mu_prod {j a x : Fin 3 → VF M} (hj : OffLine j) (ha : OffLine a) (hx : OffLine x) :
    mu (prod j a) x = prod j (mu a x) := by
  rw [mu_eq, ent_prod hj ha, prod_eq, ent_mu ha hx, mmul_assoc]

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M} [S.FieldGenerated]

/-- **Comparison of two values of a partial integral.** If, for every `x`, the values of `F` at `(a, x)` and
at `(b, x)` agree over `U ∪ {x}`, then the values of `∫ F(·, x) dx` at `a` and at `b` agree over `U`. -/
theorem pint_value_eq_of {n m : ℕ} (F : S.Fun (n + m)) (a b : Fin n → VF M) (U : Setting M)
    (ha : ((S.extendVF a).C.base : Set M) ⊆ (U.C.base : Set M))
    (hb : ((S.extendVF b).C.base : Set M) ⊆ (U.C.base : Set M))
    (hpt : ∀ x : Fin m → VF M,
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          (((S.adjoinPt_append_subset a x).trans (adjoinPt_mono_base ha x)))
          (Fun.value S F (Fin.append a x)) =
        Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          (((S.adjoinPt_append_subset b x).trans (adjoinPt_mono_base hb x)))
          (Fun.value S F (Fin.append b x))) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) ((S.adjoinPt_subset_extendVF a).trans ha)
        (Fun.value S (Fun.pint S F) a) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) ((S.adjoinPt_subset_extendVF b).trans hb)
        (Fun.value S (Fun.pint S F) b) := by
  have e1 := (Bounded.baseChangeKRC_comp S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a) ha
    (Fun.value S (Fun.pint S F) a)).symm
  have e2 := (Bounded.baseChangeKRC_comp S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF b) hb
    (Fun.value S (Fun.pint S F) b)).symm
  rw [e1, e2, Fun.pint_value, Fun.pint_value, ← Fun.integral_bc ha, ← Fun.integral_bc hb]
  congr 1
  apply Fun.ext
  intro x
  rw [Fun.bc_value, Fun.bc_value, Fun.slice_value, Fun.slice_value, Bounded.baseChangeKRC_comp,
    Bounded.baseChangeKRC_comp]
  exact hpt x

/-- An expression in `(p, q)` is definable over `S ∪ {(p, q)}`. -/
theorem vexpr_def6 (T : Set M) (e : VExpr 6) (p q : Fin 3 → VF M) :
    (Bounded.adjoinPt T (Fin.append p q)).Definable₁ LRV {(e.eval (Fin.append p q)).val} := by
  have hF : (Bounded.adjoinPt T (Fin.append p q)).DefinableFun LRV
      (fun _ : Fin 1 → M => e.code (vfValues (Fin.append p q))) :=
    (VExpr.code_definable _ e).comp (fun j => LRV.definableFun_const _ (Or.inr ⟨j, rfl⟩))
  have h := (Set.DefinableFun.proj LRV (A := Bounded.adjoinPt T (Fin.append p q)) (i := (0 : Fin 1))).ofPred_eq hF
  rw [VExpr.code_vfValues] at h
  exact h

theorem mem_append_right (T : Set M) (p q : Fin 3 → VF M) (i : Fin 3) :
    (q i).val ∈ Bounded.adjoinPt T (Fin.append p q) :=
  Or.inr ⟨Fin.natAdd 3 i, by
    show (Fin.append p q (Fin.natAdd 3 i)).val = (q i).val
    rw [Fin.append_right]⟩

theorem mem_append_left (T : Set M) (p q : Fin 3 → VF M) (i : Fin 3) :
    (p i).val ∈ Bounded.adjoinPt T (Fin.append p q) :=
  Or.inr ⟨Fin.castAdd 3 i, by
    show (Fin.append p q (Fin.castAdd 3 i)).val = (p i).val
    rw [Fin.append_left]⟩

/-- The left `I`-invariance of `g` transfers to the integrand: `g(μ(j a, x)) = g(μ(a, x))`. -/
theorem left_inv_pt {g : S.Fun 3} {N : S.Gam} (hg : Fun.InsideOn S (GDom (N : Gamma M)) g)
    (hgL : Fun.IsLeftIwahori g) {j a x : Fin 3 → VF M} (hj : j ∈ iwSet) (ha : OffLine a) (B : Set M)
    (h1 : Bounded.adjoinPt (S.C.base : Set M) (mu a x) ⊆ B)
    (h2 : Bounded.adjoinPt (S.C.base : Set M) (mu (prod j a) x) ⊆ B)
    (hjB : ∀ i, (j i).val ∈ B) (hSB : (S.C.base : Set M) ⊆ B) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) h2 (Fun.value S g (mu (prod j a) x)) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) h1 (Fun.value S g (mu a x)) := by
  have hjoff : OffLine j := offLine_of_gDom (iwSet_gDom hj)
  by_cases hx : OffLine x
  · have hm := mu_offLine ha hx
    have hPB : pBase (S.C.base : Set M) j (mu a x) ⊆ B := by
      rintro b (hb | ⟨i, rfl⟩)
      · rcases hb with hb | ⟨i, rfl⟩
        · exact hSB hb
        · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
          · show (Fin.append j (mu a x) (Fin.castAdd 3 l)).val ∈ B
            rw [Fin.append_left]
            exact hjB l
          · show (Fin.append j (mu a x) (Fin.natAdd 3 l)).val ∈ B
            rw [Fin.append_right]
            exact h1 (Or.inr ⟨l, rfl⟩)
      · show (prod j (mu a x) i).val ∈ B
        rw [← mu_prod hjoff ha hx]
        exact h2 (Or.inr ⟨i, rfl⟩)
    have hl := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hPB) (hgL j (mu a x) hj hm)
    rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp] at hl
    have e : ∀ (k₁ : Bounded.adjoinPt (S.C.base : Set M) (prod j (mu a x)) ⊆ B)
        (k₂ : Bounded.adjoinPt (S.C.base : Set M) (mu (prod j a) x) ⊆ B),
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) k₁ (Fun.value S g (prod j (mu a x))) =
          Bounded.baseChangeKRC S.hc (ModelValueGroup M) k₂ (Fun.value S g (mu (prod j a) x)) := by
      rw [← mu_prod hjoff ha hx]
      intro k₁ k₂
      rfl
    rw [← e _ h2]
    exact hl
  · rw [Fun.value_eq_zero_of_not_offLine hg (mu_of_not_offLine_right hx _),
      Fun.value_eq_zero_of_not_offLine hg (mu_of_not_offLine_right hx _), map_zero, map_zero]

/-- **Closure, left invariance**: `f * g` is left `I`-invariant when `g` is (and `g` is bounded). -/
theorem Fun.conv_isLeft (N₁ N₂ : S.Gam) (f g : S.Fun 3) (hg : Fun.InsideOn S (GDom (N₂ : Gamma M)) g)
    (hgL : Fun.IsLeftIwahori g) : Fun.IsLeftIwahori (Fun.conv S N₁ N₂ f g) := by
  intro j a hj ha
  have hjoff : OffLine j := offLine_of_gDom (iwSet_gDom hj)
  set b := prod j a with hbdef
  let U := S.extendVF (Fin.append j a)
  have hbdefin : ∀ i, (Bounded.adjoinPt (S.C.base : Set M) (Fin.append j a)).Definable₁ LRV {(b i).val} :=
    fun i => vexpr_def6 _ (prodE i) j a
  have haU : ((S.extendVF a).C.base : Set M) ⊆ (U.C.base : Set M) :=
    S.extendVF_base_subset a (Fin.append j a) (fun i => Bounded.definable₁_of_mem (mem_append_right _ j a i))
  have hbU : ((S.extendVF b).C.base : Set M) ⊆ (U.C.base : Set M) :=
    S.extendVF_base_subset b (Fin.append j a) hbdefin
  have hUbase : ∀ c, c ∈ Bounded.adjoinPt (S.C.base : Set M) (Fin.append j a) → c ∈ (U.C.base : Set M) :=
    fun c hc => S.adjoinPt_subset_extendVF (Fin.append j a) hc
  have hjU : ∀ i, (j i).val ∈ (U.C.base : Set M) := fun i => hUbase _ (mem_append_left _ j a i)
  have haU' : ∀ i, (a i).val ∈ (U.C.base : Set M) := fun i => hUbase _ (mem_append_right _ j a i)
  have hbU' : ∀ i, (b i).val ∈ (U.C.base : Set M) := fun i => S.mem_extendVF_base _ (b i) (hbdefin i)
  -- the pointwise comparison of the integrands
  have hpt : ∀ x : Fin 3 → VF M,
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          (((S.adjoinPt_append_subset a x).trans (adjoinPt_mono_base haU x)))
          (Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append a x)) =
        Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          (((S.adjoinPt_append_subset b x).trans (adjoinPt_mono_base hbU x)))
          (Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append b x)) := by
    intro x
    let Bx : Set M := Bounded.adjoinPt (U.C.base : Set M) x ∪ Set.range (vfValues (mu a x)) ∪
      Set.range (vfValues (mu b x))
    have hXB : Bounded.adjoinPt (U.C.base : Set M) x ⊆ Bx := fun c hc => Or.inl (Or.inl hc)
    have hAx : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a x) ⊆ Bounded.adjoinPt (U.C.base : Set M) x :=
      (S.adjoinPt_append_subset a x).trans (adjoinPt_mono_base haU x)
    have hBx : Bounded.adjoinPt (S.C.base : Set M) (Fin.append b x) ⊆ Bounded.adjoinPt (U.C.base : Set M) x :=
      (S.adjoinPt_append_subset b x).trans (adjoinPt_mono_base hbU x)
    have hCa : convBase (S.C.base : Set M) a x ⊆ Bx := by
      rintro c (hc | hc)
      · exact hXB (hAx hc)
      · exact Or.inl (Or.inr hc)
    have hCb : convBase (S.C.base : Set M) b x ⊆ Bx := by
      rintro c (hc | hc)
      · exact hXB (hBx hc)
      · exact Or.inr hc
    have hP : ∀ c ∈ Bx, (Bounded.adjoinPt (U.C.base : Set M) x).Definable₁ LRV {c} := by
      rintro c ((hc | hc) | hc)
      · exact Bounded.definable₁_of_mem hc
      · exact (convBase_params (S := (S.C.base : Set M)) a x c (Or.inr hc)).mono hAx
      · exact (convBase_params (S := (S.C.base : Set M)) b x c (Or.inr hc)).mono hBx
    apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc hXB
    have ea := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCa) (Fun.convInt_value N₁ N₂ f g a x)
    have eb := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCb) (Fun.convInt_value N₁ N₂ f g b x)
    rw [Bounded.baseChangeKRC_comp] at ea eb
    rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp, ea, eb, map_mul, map_mul,
      Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp,
      Bounded.baseChangeKRC_comp, Fun.rv_eq_value hg, Fun.rv_eq_value hg]
    congr 1
    exact (left_inv_pt hg hgL hj ha Bx _ _ (fun i => hXB (Or.inl (hjU i)))
      (fun c hc => hXB (Or.inl ((S.base_le_extendVF (Fin.append j a)).1 hc)))).symm
  have hcmp := pint_value_eq_of (Fun.convInt S N₁ N₂ f g) a b U haU hbU hpt
  -- back to the base `S ∪ {(j, a)} ∪ {j a}`
  have hPU : pBase (S.C.base : Set M) j a ⊆ (U.C.base : Set M) := by
    rintro c (hc | ⟨i, rfl⟩)
    · exact hUbase c hc
    · exact hbU' i
  have hP : ∀ c ∈ (U.C.base : Set M), (pBase (S.C.base : Set M) j a).Definable₁ LRV {c} :=
    fun c hc => (S.extendVF_definable_of_fieldGenerated (Fin.append j a) c hc).mono (fun d hd => Or.inl hd)
  apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc hPU
  rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
  exact hcmp.symm

end FourierSection2.Setting
