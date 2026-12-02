import FourierSection2.BoundedSL2RightClosure
import FourierSection2.BoundedSL2TripleFun

/-!
# Associativity of the convolution on `SL₂`

**`Setting.Fun.conv_assoc`**: `(f * g) * h = f * (g * h)` for bounded functions on `G = SL₂` (in the coordinates
`Ψ`, Haar form `0`), whenever `f * g` is a function on `G_{N₁₂}` and `g * h` a function on `G_{N₂₃}`.

Proof, at a point `a`, over the base of `S⟨a⟩`: both sides are the integral over `G × G` of the three-factor integrand
`Θ(a, y, x) = f(x) g(y x⁻¹) h(a y⁻¹)` (`Fun.tripleInt`). Integrating `x` first gives `(f * g)(y) h(a y⁻¹)`
(`assoc_left`); swapping the two factors (`Fun.permute`) and integrating `y` first gives, by the right invariance of
the Haar integral under `y ↦ y x⁻¹` over `S⟨a, x⟩` (`Fun.integral_rtrans`), `f(x) (g * h)(a x⁻¹)` (`assoc_right`).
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
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension
open DiamondIntegral.Section7.LiftClasses DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.RealBase

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **`μ(μ(a, x), μ(y, x)) = μ(a, y)`**: `(a x⁻¹)(y x⁻¹)⁻¹ = a y⁻¹`. -/
theorem mu_mu_mu {a x y : Fin 3 → VF M} (ha : OffLine a) (hx : OffLine x) (hy : OffLine y) :
    mu (mu a x) (mu y x) = mu a y := by
  rw [mu_eq (mu a x) (mu y x), ent_mu ha hx, ent_mu hy hx, adj_mmul, adj_adj, ← mmul_assoc,
    mmul_adj_mmul _ _ (det_ent hx), mu_eq a y]

omit [M ⊨ Axioms.ACVF] in
theorem append_comp_flip (y x : Fin 3 → VF M) :
    Fin.append y x ∘ (finAddFlip : Equiv.Perm (Fin (3 + 3))) = Fin.append x y := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_left, Fin.append_right]
  · simp only [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- **`S⟨b⟩ ⊆ T⟨c⟩`** when `S ⊆ T` and every coordinate of `b` is definable over `T ∪ {c}`. -/
theorem extendVF_base_subset' (S T : Setting M) {p q : ℕ} (b : Fin p → VF M) (c : Fin q → VF M)
    (hST : S.base.real ⊆ T.base.real) (hSTg : S.base.gamma ⊆ T.base.gamma)
    (h : ∀ i, (Bounded.adjoinPt (T.C.base : Set M) c).Definable₁ LRV {(b i).val}) :
    ((S.extendVF b).C.base : Set M) ⊆ ((T.extendVF c).C.base : Set M) := by
  have hmono := (closureBase_mono
    (B := (⟨S.base.real ∪ Set.range (fun j => (b j).val), S.base.gamma ∪ ∅⟩ : Base (M := M)))
    (C := closureBase (⟨T.base.real ∪ Set.range (fun j => (c j).val), T.base.gamma ∪ ∅⟩ : Base (M := M))) ?_ ?_).1
  · rw [closureBase_idempotent] at hmono
    exact hmono
  · rintro x (hx | ⟨j, rfl⟩)
    · exact (subset_closureBase _).1 (Or.inl (hST hx))
    · exact T.mem_extendVF_base c (b j) (h j)
  · rintro γ (hγ | hγ)
    · exact (subset_closureBase _).2 (Or.inl (hSTg hγ))
    · exact hγ.elim

variable {S : Setting M} [S.FieldGenerated]

/-- The integrand vanishes when `a x⁻¹ ∉ G_{N₂}`. -/
theorem Fun.convInt_value_eq_zero_mu (N₁ N₂ : S.Gam) (f g : S.Fun 3) (a x : Fin 3 → VF M)
    (hm : mu a x ∉ GDom (N₂ : Gamma M)) : Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append a x) = 0 := by
  apply Bounded.baseChangeKRC_injective_of_definable (convBase_params (S := (S.C.base : Set M)) a x)
    (ModelValueGroup M) S.hc (convBase_left _ a x)
  rw [Fun.convInt_value, map_zero]
  have h0 : Fun.rv N₂ g (mu a x) = 0 := if_neg hm
  rw [h0, map_zero, mul_zero]

/-- The three-factor integrand vanishes when `y ∉ G_{N₁}`. -/
theorem Fun.tripleInt_value_eq_zero (N₁ N₂ : S.Gam) (F : S.Fun (3 + 3)) (h : S.Fun 3) (a y x : Fin 3 → VF M)
    (hy : y ∉ GDom (N₁ : Gamma M)) : Fun.value S (Fun.tripleInt S N₁ N₂ F h) (Fin.append a (Fin.append y x)) = 0 := by
  apply Bounded.baseChangeKRC_injective_of_definable (tripleBase_params (S := (S.C.base : Set M)) a y x)
    (ModelValueGroup M) S.hc (tripleBase_left _ a y x)
  rw [Fun.tripleInt_value, map_zero]
  have h0 : Fun.rvL N₁ F (Fin.append y x) = 0 := if_neg (fun h' => hy ((mem_gDomL_append y x).mp h'))
  rw [h0, map_zero, zero_mul]

/-- The three-factor integrand vanishes where `F` does. -/
theorem Fun.tripleInt_value_eq_zero_of (N₁ N₂ : S.Gam) (F : S.Fun (3 + 3)) (h : S.Fun 3) (a y x : Fin 3 → VF M)
    (hF : Fun.value S F (Fin.append y x) = 0) :
    Fun.value S (Fun.tripleInt S N₁ N₂ F h) (Fin.append a (Fin.append y x)) = 0 := by
  apply Bounded.baseChangeKRC_injective_of_definable (tripleBase_params (S := (S.C.base : Set M)) a y x)
    (ModelValueGroup M) S.hc (tripleBase_left _ a y x)
  rw [Fun.tripleInt_value, map_zero]
  have h0 : Fun.rvL N₁ F (Fin.append y x) = 0 := by
    unfold Fun.rvL
    split_ifs
    · exact hF
    · rfl
  rw [h0, map_zero, zero_mul]

/-- The three-factor integrand vanishes when `a y⁻¹ ∉ G_{N₂}`. -/
theorem Fun.tripleInt_value_eq_zero_mu (N₁ N₂ : S.Gam) (F : S.Fun (3 + 3)) (h : S.Fun 3) (a y x : Fin 3 → VF M)
    (hm : mu a y ∉ GDom (N₂ : Gamma M)) :
    Fun.value S (Fun.tripleInt S N₁ N₂ F h) (Fin.append a (Fin.append y x)) = 0 := by
  apply Bounded.baseChangeKRC_injective_of_definable (tripleBase_params (S := (S.C.base : Set M)) a y x)
    (ModelValueGroup M) S.hc (tripleBase_left _ a y x)
  rw [Fun.tripleInt_value, map_zero]
  have h0 : Fun.rv N₂ h (mu a y) = 0 := if_neg hm
  rw [h0, map_zero, mul_zero]

/-- A convolution vanishes at `a` when its integrand vanishes on the slice at `a`. -/
theorem Fun.conv_value_eq_zero_of {N₁ N₂ : S.Gam} {f g : S.Fun 3} {a : Fin 3 → VF M}
    (h0 : ∀ x, Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append a x) = 0) :
    Fun.value S (Fun.conv S N₁ N₂ f g) a = 0 := by
  apply S.baseChangeKRC_extendVF_injective_of_fieldGenerated a
  rw [Fun.conv_value, map_zero]
  have hs : Fun.slice S a (Fun.convInt S N₁ N₂ f g) = 0 := Fun.ext fun x => by
    rw [Fun.slice_value, h0 x, map_zero, Fun.value_zero]
  rw [hs, Fun.integral_zero]

/-- The convolution does not depend on the radius of the first factor. -/
theorem Fun.conv_congr_left {N₁ N₁' N₂ : S.Gam} {f g : S.Fun 3} (hf : Fun.InsideOn S (GDom (N₁ : Gamma M)) f)
    (hf' : Fun.InsideOn S (GDom (N₁' : Gamma M)) f) :
    Fun.conv S N₁ N₂ f g = Fun.conv S N₁' N₂ f g := by
  have e : Fun.convInt S N₁ N₂ f g = Fun.convInt S N₁' N₂ f g := by
    apply Fun.ext
    intro p
    have hp : Fin.append (fun i => p (Fin.castAdd 3 i)) (fun i => p (Fin.natAdd 3 i)) = p :=
      Fin.append_castAdd_natAdd
    rw [← hp]
    apply Bounded.baseChangeKRC_injective_of_definable (convBase_params (S := (S.C.base : Set M)) _ _)
      (ModelValueGroup M) S.hc (convBase_left _ _ _)
    rw [Fun.convInt_value, Fun.convInt_value, Fun.rv_eq_value hf, Fun.rv_eq_value hf']
  unfold Fun.conv
  rw [e]

/-- **Integrating `x` first**: `∫_y (f * g)_{N₁₂}(y) h_{N₃}(a y⁻¹) = ∫_{(y, x)} Θ(a, y, x)`. -/
theorem assoc_left (N₁ N₂ N₁₂ N₃ : S.Gam) (f g h : S.Fun 3) (a : Fin 3 → VF M) :
    Fun.integral (S.extendVF a) (Fun.slice S a (Fun.convInt S N₁₂ N₃ (Fun.conv S N₁ N₂ f g) h)) =
      Fun.integral (S.extendVF a) (Fun.slice S a (Fun.tripleInt S N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h)) := by
  rw [← Fun.integral_pint (S := S.extendVF a) (Fun.slice S a (Fun.tripleInt S N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h))]
  congr 1
  apply Fun.ext
  intro y
  apply (S.extendVF a).baseChangeKRC_extendVF_injective_of_fieldGenerated y
  rw [Fun.pint_value]
  have hSU : (S.C.base : Set M) ⊆ ((S.extendVF a).C.base : Set M) := (S.base_le_extendVF a).1
  have hUW : ((S.extendVF a).C.base : Set M) ⊆ (((S.extendVF a).extendVF y).C.base : Set M) :=
    ((S.extendVF a).base_le_extendVF y).1
  have hSW := hSU.trans hUW
  have haW : ∀ i, (a i).val ∈ (((S.extendVF a).extendVF y).C.base : Set M) := fun i =>
    hUW (S.extendVF_contains a i)
  have hyW : ∀ i, (y i).val ∈ (((S.extendVF a).extendVF y).C.base : Set M) := fun i =>
    (S.extendVF a).extendVF_contains y i
  have hmuW : ∀ i, (mu a y i).val ∈ (((S.extendVF a).extendVF y).C.base : Set M) := fun i =>
    (S.extendVF a).mem_extendVF_base y _
      ((convBase_params (S := (S.C.base : Set M)) a y _ (Or.inr ⟨i, rfl⟩)).mono (S.adjoinPt_append_subset a y))
  by_cases hy : y ∈ GDom (N₁₂ : Gamma M)
  · have hmuW' : Bounded.adjoinPt (S.C.base : Set M) (mu a y) ⊆ (((S.extendVF a).extendVF y).C.base : Set M) := by
      rintro b (hb | ⟨i, rfl⟩)
      · exact hSW hb
      · exact hmuW i
    have hyW' : ((S.extendVF y).C.base : Set M) ⊆ (((S.extendVF a).extendVF y).C.base : Set M) :=
      extendVF_base_subset' S (S.extendVF a) y y (S.base_le_extendVF a).1 (S.base_le_extendVF a).2
        (fun i => Bounded.definable₁_of_mem (Or.inr ⟨i, rfl⟩))
    have hsl : Fun.slice (S.extendVF a) y (Fun.slice S a (Fun.tripleInt S N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h)) =
        (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hmuW' (Fun.rv N₃ h (mu a y))) •
          Fun.bc hyW' (Fun.slice S y (Fun.convInt S N₁ N₂ f g)) := by
      apply Fun.ext
      intro x
      rw [Fun.slice_value, Fun.slice_value, Bounded.baseChangeKRC_comp, Fun.smul_value, Fun.bc_value,
        Fun.slice_value, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
      have hTB : tripleBase (S.C.base : Set M) a y x ⊆
          Bounded.adjoinPt (((S.extendVF a).extendVF y).C.base : Set M) x := by
        rintro b ((hb | ⟨i, rfl⟩) | ⟨i, rfl⟩)
        · exact Or.inl (hSW hb)
        · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
          · show (Fin.append a (Fin.append y x) (Fin.castAdd (3 + 3) l)).val ∈ _
            rw [Fin.append_left]
            exact Or.inl (haW l)
          · show (Fin.append a (Fin.append y x) (Fin.natAdd 3 l)).val ∈ _
            rw [Fin.append_right]
            refine Fin.addCases (fun l' => ?_) (fun l' => ?_) l
            · show (Fin.append y x (Fin.castAdd 3 l')).val ∈ _
              rw [Fin.append_left]
              exact Or.inl (hyW l')
            · show (Fin.append y x (Fin.natAdd 3 l')).val ∈ _
              rw [Fin.append_right]
              exact Or.inr ⟨l', rfl⟩
        · exact Or.inl (hmuW i)
      have e := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hTB)
        (Fun.tripleInt_value N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h a y x)
      rw [Bounded.baseChangeKRC_comp] at e
      rw [e, map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
      have hr : Fun.rvL N₁₂ (Fun.convInt S N₁ N₂ f g) (Fin.append y x) =
          Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append y x) := if_pos ((mem_gDomL_append y x).mpr hy)
      rw [hr, mul_comm]
    rw [hsl, Fun.integral_smul, Fun.integral_bc, ← Fun.pint_value, Fun.slice_value, Bounded.baseChangeKRC_comp,
      Bounded.baseChangeKRC_comp]
    have hCW : convBase (S.C.base : Set M) a y ⊆ (((S.extendVF a).extendVF y).C.base : Set M) := by
      rintro b ((hb | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hSW hb
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · show (Fin.append a y (Fin.castAdd 3 l)).val ∈ _
          rw [Fin.append_left]
          exact haW l
        · show (Fin.append a y (Fin.natAdd 3 l)).val ∈ _
          rw [Fin.append_right]
          exact hyW l
      · exact hmuW i
    have e := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCW)
      (Fun.convInt_value N₁₂ N₃ (Fun.conv S N₁ N₂ f g) h a y)
    rw [Bounded.baseChangeKRC_comp] at e
    rw [e, map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
    have hr : Fun.rv N₁₂ (Fun.conv S N₁ N₂ f g) y = Fun.value S (Fun.conv S N₁ N₂ f g) y := if_pos hy
    rw [hr, mul_comm]
    rfl
  · have h0 : Fun.slice (S.extendVF a) y (Fun.slice S a (Fun.tripleInt S N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h)) = 0 :=
      Fun.ext fun x => by
        rw [Fun.slice_value, Fun.slice_value, Bounded.baseChangeKRC_comp,
          Fun.tripleInt_value_eq_zero N₁₂ N₃ _ h a y x hy, map_zero, Fun.value_zero]
    rw [h0, Fun.integral_zero, Fun.slice_value, Bounded.baseChangeKRC_comp,
      Fun.convInt_value_eq_zero N₁₂ N₃ _ h a y hy, map_zero]

omit [S.FieldGenerated] in
theorem flip_sub (U : Setting M) (x y : Fin 3 → VF M) :
    Bounded.adjoinPt (U.C.base : Set M) (Fin.append y x) ⊆ Bounded.adjoinPt ((U.extendVF x).C.base : Set M) y := by
  rintro d (hd | ⟨i, rfl⟩)
  · exact Or.inl ((U.base_le_extendVF x).1 hd)
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · show (Fin.append y x (Fin.castAdd 3 l)).val ∈ _
      rw [Fin.append_left]
      exact Or.inr ⟨l, rfl⟩
    · show (Fin.append y x (Fin.natAdd 3 l)).val ∈ _
      rw [Fin.append_right]
      exact Or.inl (U.extendVF_contains x l)

omit [S.FieldGenerated] in
theorem flip_sub' (U : Setting M) (x y : Fin 3 → VF M) :
    Bounded.adjoinPt (U.C.base : Set M) (Fin.append x y) ⊆ Bounded.adjoinPt ((U.extendVF x).C.base : Set M) y := by
  rintro d (hd | ⟨i, rfl⟩)
  · exact Or.inl ((U.base_le_extendVF x).1 hd)
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · show (Fin.append x y (Fin.castAdd 3 l)).val ∈ _
      rw [Fin.append_left]
      exact Or.inl (U.extendVF_contains x l)
    · show (Fin.append x y (Fin.natAdd 3 l)).val ∈ _
      rw [Fin.append_right]
      exact Or.inr ⟨l, rfl⟩

omit [S.FieldGenerated] in
/-- **The slice at `x` of a function with its two factors swapped**: its value at `y` is the value at `(y, x)`. -/
theorem Fun.slice_flip_value {U : Setting M} (Φ : U.Fun (3 + 3)) (x y : Fin 3 → VF M) :
    Fun.value (U.extendVF x) (Fun.slice U x (Fun.permute U (finAddFlip : Equiv.Perm (Fin (3 + 3))) Φ)) y =
      Bounded.baseChangeKRC U.hc (ModelValueGroup M) (flip_sub U x y) (Fun.value U Φ (Fin.append y x)) := by
  have hpB : Bounded.pairBase (U.C.base : Set M) (Fin.append x y) (Fin.append y x) ⊆
      Bounded.adjoinPt ((U.extendVF x).C.base : Set M) y :=
    Set.union_subset (flip_sub' U x y) (flip_sub U x y)
  have hP : ∀ d ∈ Bounded.adjoinPt ((U.extendVF x).C.base : Set M) y ∪
      Bounded.pairBase (U.C.base : Set M) (Fin.append x y) (Fin.append y x),
      (Bounded.adjoinPt ((U.extendVF x).C.base : Set M) y).Definable₁ LRV {d} := by
    rintro d (hd | hd)
    · exact Bounded.definable₁_of_mem hd
    · exact Bounded.definable₁_of_mem (hpB hd)
  apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) U.hc Set.subset_union_left
  rw [Fun.slice_permute_value (S := U) (finAddFlip : Equiv.Perm (Fin (3 + 3))) Φ x y (Fin.append y x)
    (append_comp_flip y x), Bounded.baseChangeKRC_comp]

/-- **Integrating `y` first**: `∫_{(y, x)} Θ(a, y, x) = ∫_x f_{N₁}(x) (g * h)_{N₂₃}(a x⁻¹)`, when the integrand `F` of
`f * g` vanishes for `y ∉ G_{N₁₂}` and `g * h` is a function on `G_{N₂₃}`. -/
theorem assoc_right (N₁ N₂ N₃ N₁₂ N₂₃ : S.Gam) (f g h : S.Fun 3)
    (hF : ∀ y x : Fin 3 → VF M, y ∉ GDom (N₁₂ : Gamma M) →
      Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append y x) = 0)
    (hgh : Fun.InsideOn S (GDom (N₂₃ : Gamma M)) (Fun.conv S N₂ N₃ g h)) (a : Fin 3 → VF M) :
    Fun.integral (S.extendVF a) (Fun.slice S a (Fun.tripleInt S N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h)) =
      Fun.integral (S.extendVF a) (Fun.slice S a (Fun.convInt S N₁ N₂₃ f (Fun.conv S N₂ N₃ g h))) := by
  by_cases ha : OffLine a
  swap
  · have h1 : Fun.slice S a (Fun.tripleInt S N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h) = 0 := by
      apply Fun.ext
      intro p
      have hp : Fin.append (fun i => p (Fin.castAdd 3 i)) (fun i => p (Fin.natAdd 3 i)) = p :=
        Fin.append_castAdd_natAdd
      rw [← hp, Fun.slice_value, Fun.tripleInt_value_eq_zero_mu N₁₂ N₃ _ h a _ _
        (fun h' => mu_of_not_offLine ha _ (offLine_of_gDom h')), map_zero, Fun.value_zero]
    have h2 : Fun.slice S a (Fun.convInt S N₁ N₂₃ f (Fun.conv S N₂ N₃ g h)) = 0 := by
      apply Fun.ext
      intro x
      rw [Fun.slice_value, Fun.convInt_value_eq_zero_mu N₁ N₂₃ f _ a x
        (fun h' => mu_of_not_offLine ha _ (offLine_of_gDom h')), map_zero, Fun.value_zero]
    rw [h1, h2, Fun.integral_zero, Fun.integral_zero]
  rw [← Fun.integral_permute (S := S.extendVF a) (finAddFlip : Equiv.Perm (Fin (3 + 3)))
      (Fun.slice S a (Fun.tripleInt S N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h)),
    ← Fun.integral_pint (S := S.extendVF a) (Fun.permute (S.extendVF a) (finAddFlip : Equiv.Perm (Fin (3 + 3)))
      (Fun.slice S a (Fun.tripleInt S N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h)))]
  congr 1
  apply Fun.ext
  intro x
  apply (S.extendVF a).baseChangeKRC_extendVF_injective_of_fieldGenerated x
  rw [Fun.pint_value]
  have hSU : (S.C.base : Set M) ⊆ ((S.extendVF a).C.base : Set M) := (S.base_le_extendVF a).1
  have hUW : ((S.extendVF a).C.base : Set M) ⊆ (((S.extendVF a).extendVF x).C.base : Set M) :=
    ((S.extendVF a).base_le_extendVF x).1
  have hSW := hSU.trans hUW
  have haW : ∀ i, (a i).val ∈ (((S.extendVF a).extendVF x).C.base : Set M) := fun i =>
    hUW (S.extendVF_contains a i)
  have hxW : ∀ i, (x i).val ∈ (((S.extendVF a).extendVF x).C.base : Set M) := fun i =>
    (S.extendVF a).extendVF_contains x i
  have hmdef : ∀ i, (Bounded.adjoinPt ((S.extendVF a).C.base : Set M) x).Definable₁ LRV {(mu a x i).val} :=
    fun i => (convBase_params (S := (S.C.base : Set M)) a x _ (Or.inr ⟨i, rfl⟩)).mono (S.adjoinPt_append_subset a x)
  have hmW : ∀ i, (mu a x i).val ∈ (((S.extendVF a).extendVF x).C.base : Set M) := fun i =>
    (S.extendVF a).mem_extendVF_base x _ (hmdef i)
  have hCW : convBase (S.C.base : Set M) a x ⊆ (((S.extendVF a).extendVF x).C.base : Set M) := by
    rintro b ((hb | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hSW hb
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · show (Fin.append a x (Fin.castAdd 3 l)).val ∈ _
        rw [Fin.append_left]
        exact haW l
      · show (Fin.append a x (Fin.natAdd 3 l)).val ∈ _
        rw [Fin.append_right]
        exact hxW l
    · exact hmW i
  by_cases hx : x ∈ GDom (N₁ : Gamma M)
  · have hxoff : OffLine x := offLine_of_gDom hx
    let N₂' : ((S.extendVF a).extendVF x).Gam :=
      ⟨(N₂ : Gamma M), ((S.extendVF a).extendVF x).gam_of_named ((S.named N₂).mono hSW)⟩
    have hmW' : ((S.extendVF (mu a x)).C.base : Set M) ⊆ (((S.extendVF a).extendVF x).C.base : Set M) :=
      extendVF_base_subset' S (S.extendVF a) (mu a x) x (S.base_le_extendVF a).1 (S.base_le_extendVF a).2 hmdef
    have hΨ : Fun.InsideOn ((S.extendVF a).extendVF x) (GDom ((N₂' : ((S.extendVF a).extendVF x).Gam) : Gamma M))
        (Fun.bc hmW' (Fun.slice S (mu a x) (Fun.convInt S N₂ N₃ g h))) :=
      Fun.insideOn_of_vanish (GDom _) (gDom_definable (((S.extendVF a).extendVF x).named N₂'))
        (gDom_clopen modelValued_compatible _) _
        (fun z hz => by rw [value_bc_slice, Fun.convInt_value_eq_zero N₂ N₃ g h (mu a x) z hz, map_zero])
    have hfx : Bounded.adjoinPt (S.C.base : Set M) x ⊆ (((S.extendVF a).extendVF x).C.base : Set M) := by
      rintro b (hb | ⟨i, rfl⟩)
      · exact hSW hb
      · exact hxW i
    have hsl : Fun.slice (S.extendVF a) x (Fun.permute (S.extendVF a) (finAddFlip : Equiv.Perm (Fin (3 + 3)))
          (Fun.slice S a (Fun.tripleInt S N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h))) =
        (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hfx (Fun.rv N₁ f x)) •
          Fun.rtrans (S := (S.extendVF a).extendVF x) N₂' x hxW hxoff
            (Fun.bc hmW' (Fun.slice S (mu a x) (Fun.convInt S N₂ N₃ g h))) := by
      apply Fun.ext
      intro y
      rw [Fun.slice_flip_value, Fun.slice_value, Bounded.baseChangeKRC_comp, Fun.smul_value]
      by_cases hy : OffLine y
      · have hmu : mu (mu a x) (mu y x) = mu a y := mu_mu_mu ha hxoff hy
        let B : Set M := Bounded.adjoinPt (((S.extendVF a).extendVF x).C.base : Set M) y ∪
          Set.range (vfValues (mu y x)) ∪ Set.range (vfValues (mu a y))
        have hTB : Bounded.adjoinPt (((S.extendVF a).extendVF x).C.base : Set M) y ⊆ B :=
          fun d hd => Or.inl (Or.inl hd)
        have hP : ∀ d ∈ B, (Bounded.adjoinPt (((S.extendVF a).extendVF x).C.base : Set M) y).Definable₁ LRV {d} := by
          rintro d ((hd | ⟨k, rfl⟩) | hd)
          · exact Bounded.definable₁_of_mem hd
          · exact vexpr_def_append (S := (S.extendVF a).extendVF x) (muE k) y x hxW
          · exact (convBase_params (S := (S.C.base : Set M)) a y d (Or.inr hd)).mono
              (adjoinPt_append_sub_of hSW a y haW)
        apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc hTB
        rw [map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
        -- the left side: `Θ(a, y, x) = F(y, x) h(a y⁻¹) = f(x) g(y x⁻¹) h(a y⁻¹)`
        have hTB3 : tripleBase (S.C.base : Set M) a y x ⊆ B := by
          rintro b ((hb | ⟨i, rfl⟩) | hb)
          · exact hTB (Or.inl (hSW hb))
          · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
            · show (Fin.append a (Fin.append y x) (Fin.castAdd (3 + 3) l)).val ∈ B
              rw [Fin.append_left]
              exact hTB (Or.inl (haW l))
            · show (Fin.append a (Fin.append y x) (Fin.natAdd 3 l)).val ∈ B
              rw [Fin.append_right]
              refine Fin.addCases (fun l' => ?_) (fun l' => ?_) l
              · show (Fin.append y x (Fin.castAdd 3 l')).val ∈ B
                rw [Fin.append_left]
                exact hTB (Or.inr ⟨l', rfl⟩)
              · show (Fin.append y x (Fin.natAdd 3 l')).val ∈ B
                rw [Fin.append_right]
                exact hTB (Or.inl (hxW l'))
          · exact Or.inr hb
        have e1 := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hTB3)
          (Fun.tripleInt_value N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h a y x)
        rw [Bounded.baseChangeKRC_comp] at e1
        have hr : Fun.rvL N₁₂ (Fun.convInt S N₁ N₂ f g) (Fin.append y x) =
            Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append y x) := by
          unfold Fun.rvL
          split_ifs with h'
          · rfl
          · exact (hF y x (fun hy' => h' ((mem_gDomL_append y x).mpr hy'))).symm
        rw [e1, map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp, hr]
        have hCyx : convBase (S.C.base : Set M) y x ⊆ B := by
          rintro b ((hb | ⟨i, rfl⟩) | hb)
          · exact hTB (Or.inl (hSW hb))
          · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
            · show (Fin.append y x (Fin.castAdd 3 l)).val ∈ B
              rw [Fin.append_left]
              exact hTB (Or.inr ⟨l, rfl⟩)
            · show (Fin.append y x (Fin.natAdd 3 l)).val ∈ B
              rw [Fin.append_right]
              exact hTB (Or.inl (hxW l))
          · exact Or.inl (Or.inr hb)
        have e2 := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCyx) (Fun.convInt_value N₁ N₂ f g y x)
        rw [Bounded.baseChangeKRC_comp] at e2
        rw [e2, map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
        -- the right side: `f(x) Ψ(y x⁻¹) = f(x) g(y x⁻¹) h((a x⁻¹)(y x⁻¹)⁻¹)`
        have hRB : rBase ((S.extendVF a).extendVF x) y x ⊆ B := by
          rintro d (hd | hd)
          · exact Or.inl (Or.inl hd)
          · exact Or.inl (Or.inr hd)
        have hR := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hRB)
          (Fun.rtrans_value (S := (S.extendVF a).extendVF x) N₂' x hxW hxoff _ hΨ y)
        rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp] at hR
        rw [hR, value_bc_slice, Bounded.baseChangeKRC_comp]
        have hCG : convBase (S.C.base : Set M) (mu a x) (mu y x) ⊆ B := by
          rintro b ((hb | ⟨i, rfl⟩) | ⟨k, rfl⟩)
          · exact hTB (Or.inl (hSW hb))
          · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
            · show (Fin.append (mu a x) (mu y x) (Fin.castAdd 3 l)).val ∈ B
              rw [Fin.append_left]
              exact hTB (Or.inl (hmW l))
            · show (Fin.append (mu a x) (mu y x) (Fin.natAdd 3 l)).val ∈ B
              rw [Fin.append_right]
              exact Or.inl (Or.inr ⟨l, rfl⟩)
          · refine Or.inr ⟨k, ?_⟩
            show (mu a y k).val = (mu (mu a x) (mu y x) k).val
            rw [hmu]
        have e3 := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCG)
          (Fun.convInt_value N₂ N₃ g h (mu a x) (mu y x))
        rw [Bounded.baseChangeKRC_comp] at e3
        rw [e3, map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp, mul_assoc]
        have e : ∀ (k₁ : Bounded.adjoinPt (S.C.base : Set M) (mu a y) ⊆ B)
            (k₂ : Bounded.adjoinPt (S.C.base : Set M) (mu (mu a x) (mu y x)) ⊆ B),
            Bounded.baseChangeKRC S.hc (ModelValueGroup M) k₁ (Fun.rv N₃ h (mu a y)) =
              Bounded.baseChangeKRC S.hc (ModelValueGroup M) k₂ (Fun.rv N₃ h (mu (mu a x) (mu y x))) := by
          rw [hmu]
          intro k₁ k₂
          rfl
        congr 2
        exact e _ _
      · have hz : mu y x ∉ GDom (N₂ : Gamma M) := fun h' => mu_of_not_offLine hy x (offLine_of_gDom h')
        rw [Fun.tripleInt_value_eq_zero_of N₁₂ N₃ _ h a y x (Fun.convInt_value_eq_zero_mu N₁ N₂ f g y x hz),
          map_zero]
        have hP : ∀ d ∈ rBase ((S.extendVF a).extendVF x) y x,
            (Bounded.adjoinPt (((S.extendVF a).extendVF x).C.base : Set M) y).Definable₁ LRV {d} := by
          rintro d (hd | ⟨k, rfl⟩)
          · exact Bounded.definable₁_of_mem hd
          · exact vexpr_def_append (S := (S.extendVF a).extendVF x) (muE k) y x hxW
        have hR0 : Fun.value ((S.extendVF a).extendVF x) (Fun.rtrans (S := (S.extendVF a).extendVF x) N₂' x hxW hxoff
            (Fun.bc hmW' (Fun.slice S (mu a x) (Fun.convInt S N₂ N₃ g h)))) y = 0 := by
          apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc
            (rBase_left (S := (S.extendVF a).extendVF x) y x)
          rw [Fun.rtrans_value (S := (S.extendVF a).extendVF x) N₂' x hxW hxoff _ hΨ y, value_bc_slice,
            Fun.convInt_value_eq_zero N₂ N₃ g h (mu a x) (mu y x) hz, map_zero, map_zero, map_zero]
        rw [hR0, mul_zero]
    rw [hsl, Fun.integral_smul, Fun.integral_rtrans (S := (S.extendVF a).extendVF x) N₂' x hxW hxoff _ hΨ,
      Fun.integral_bc, ← Fun.pint_value, Fun.slice_value, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
    have e := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCW)
      (Fun.convInt_value N₁ N₂₃ f (Fun.conv S N₂ N₃ g h) a x)
    rw [Bounded.baseChangeKRC_comp] at e
    rw [e, map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp, Fun.rv_eq_value hgh]
    rfl
  · have h0 : Fun.slice (S.extendVF a) x (Fun.permute (S.extendVF a) (finAddFlip : Equiv.Perm (Fin (3 + 3)))
        (Fun.slice S a (Fun.tripleInt S N₁₂ N₃ (Fun.convInt S N₁ N₂ f g) h))) = 0 :=
      Fun.ext fun y => by
        rw [Fun.slice_flip_value, Fun.slice_value, Fun.tripleInt_value_eq_zero_of N₁₂ N₃ _ h a y x
          (Fun.convInt_value_eq_zero N₁ N₂ f g y x hx), map_zero, map_zero, Fun.value_zero]
    rw [h0, Fun.integral_zero, Fun.slice_value, Bounded.baseChangeKRC_comp,
      Fun.convInt_value_eq_zero N₁ N₂₃ f _ a x hx, map_zero]

/-- **Associativity of the convolution**: `(f * g) * h = f * (g * h)`, for `f * g` a function on `G_{N₁₂}` and `g * h`
a function on `G_{N₂₃}`. -/
theorem Fun.conv_assoc {N₁ N₂ N₃ N₁₂ N₂₃ : S.Gam} {f g h : S.Fun 3}
    (hfg : Fun.InsideOn S (GDom (N₁₂ : Gamma M)) (Fun.conv S N₁ N₂ f g))
    (hgh : Fun.InsideOn S (GDom (N₂₃ : Gamma M)) (Fun.conv S N₂ N₃ g h)) :
    Fun.conv S N₁₂ N₃ (Fun.conv S N₁ N₂ f g) h = Fun.conv S N₁ N₂₃ f (Fun.conv S N₂ N₃ g h) := by
  obtain ⟨β₁, hβ₁⟩ := Fun.exists_support_bound f
  obtain ⟨β₂, hβ₂⟩ := Fun.exists_support_bound g
  let N' : S.Gam := ⟨(aBound (N₁ : Gamma M) β₁ N₂ β₂)⁻¹, S.gammaSubgroup.inv_mem (aBound_mem N₁ β₁ N₂ β₂)⟩
  have hF : ∀ y x : Fin 3 → VF M, y ∉ GDom (N' : Gamma M) →
      Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append y x) = 0 :=
    fun y x hy => Fun.convInt_support N₁ N₂ β₁ β₂ f g hβ₁ hβ₂ y x hy
  have hfg' : Fun.InsideOn S (GDom (N' : Gamma M)) (Fun.conv S N₁ N₂ f g) :=
    Fun.insideOn_of_vanish _ (gDom_definable (S.named N')) (gDom_clopen modelValued_compatible _) _
      (fun y hy => Fun.conv_value_eq_zero_of (fun x => hF y x hy))
  rw [Fun.conv_congr_left hfg hfg']
  apply Fun.ext
  intro a
  apply S.baseChangeKRC_extendVF_injective_of_fieldGenerated a
  rw [Fun.conv_value, Fun.conv_value, assoc_left N₁ N₂ N' N₃ f g h a, assoc_right N₁ N₂ N₃ N' N₂₃ f g h hF hgh a]

end FourierSection2.Setting
