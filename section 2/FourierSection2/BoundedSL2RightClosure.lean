import FourierSection2.BoundedSL2Closure
import FourierSection2.BoundedSL2Restrict

/-!
# Closure of the Iwahori–Hecke algebra: right invariance of a convolution

* `SL2Psi.mu_mu : μ(a, μ(y, x)) = μ(a x, y)`, that is `a (y x⁻¹)⁻¹ = (a x) y⁻¹`.
* `Setting.Fun.convInt_value_eq_zero`: the integrand `f_{N₁}(x) g_{N₂}(a x⁻¹)` vanishes for `x ∉ G_{N₁}`.
* `Setting.conv_value_prod`: `(f * g)(a x) = (f * g)(a)` for `x ∈ I` and `f` right `I`-invariant, by the right
  invariance of the Haar integral (`Fun.integral_rtrans`) over a base containing `a` and `x`.
* **`Setting.Fun.conv_isRight`**: `f * g` is right `I`-invariant when `f` is.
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

/-- **`μ(a, μ(y, x)) = μ(a x, y)`**: `a (y x⁻¹)⁻¹ = (a x) y⁻¹`. -/
theorem mu_mu {a x y : Fin 3 → VF M} (ha : OffLine a) (hx : OffLine x) (hy : OffLine y) :
    mu a (mu y x) = mu (prod a x) y := by
  rw [mu_eq a (mu y x), mu_eq (prod a x) y, ent_mu hy hx, ent_prod ha hx, adj_mmul, adj_adj, mmul_assoc]

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M} [S.FieldGenerated]

omit [S.FieldGenerated] in
theorem adjoinPt_append_sub_of {T T' : Set M} (hT : T ⊆ T') (b y : Fin 3 → VF M) (hb : ∀ i, (b i).val ∈ T') :
    Bounded.adjoinPt T (Fin.append b y) ⊆ Bounded.adjoinPt T' y := by
  rintro c (hc | ⟨i, rfl⟩)
  · exact Or.inl (hT hc)
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · show (Fin.append b y (Fin.castAdd 3 l)).val ∈ _
      rw [Fin.append_left]
      exact Or.inl (hb l)
    · show (Fin.append b y (Fin.natAdd 3 l)).val ∈ _
      rw [Fin.append_right]
      exact Or.inr ⟨l, rfl⟩

/-- **The integrand vanishes for `x ∉ G_{N₁}`.** -/
theorem Fun.convInt_value_eq_zero (N₁ N₂ : S.Gam) (f g : S.Fun 3) (a x : Fin 3 → VF M)
    (hx : x ∉ GDom (N₁ : Gamma M)) : Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append a x) = 0 := by
  apply Bounded.baseChangeKRC_injective_of_definable (convBase_params (S := (S.C.base : Set M)) a x)
    (ModelValueGroup M) S.hc (convBase_left _ a x)
  rw [Fun.convInt_value, map_zero]
  simp only [Fun.rv, if_neg hx, map_zero, zero_mul]

omit [S.FieldGenerated] in
/-- The value of the base change of a slice. -/
theorem value_bc_slice {U : Setting M} {a : Fin 3 → VF M}
    (h : ((S.extendVF a).C.base : Set M) ⊆ (U.C.base : Set M)) (F : S.Fun (3 + 3)) (z : Fin 3 → VF M) :
    Fun.value U (Fun.bc h (Fun.slice S a F)) z =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        ((S.adjoinPt_append_subset a z).trans (adjoinPt_mono_base h z)) (Fun.value S F (Fin.append a z)) := by
  rw [Fun.bc_value, Fun.slice_value, Bounded.baseChangeKRC_comp]

/-- **`(f * g)(a x) = (f * g)(a)` for `x ∈ I`** when `f` is right `I`-invariant, compared over the base of
`S⟨c⟩` for any `c` over which `a`, `x` and `a x` are definable. -/
theorem conv_value_prod (N₁ N₂ : S.Gam) (f g : S.Fun 3) (hf : Fun.InsideOn S (GDom (N₁ : Gamma M)) f)
    (hfR : Fun.IsRightIwahori f) {a x : Fin 3 → VF M} (ha : OffLine a) (hx : x ∈ iwSet)
    {q : ℕ} (c : Fin q → VF M)
    (hac : ∀ i, (Bounded.adjoinPt (S.C.base : Set M) c).Definable₁ LRV {(a i).val})
    (hxc : ∀ i, (Bounded.adjoinPt (S.C.base : Set M) c).Definable₁ LRV {(x i).val})
    (hbc : ∀ i, (Bounded.adjoinPt (S.C.base : Set M) c).Definable₁ LRV {(prod a x i).val}) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        ((S.adjoinPt_subset_extendVF (prod a x)).trans (S.extendVF_base_subset (prod a x) c hbc))
        (Fun.value S (Fun.conv S N₁ N₂ f g) (prod a x)) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        ((S.adjoinPt_subset_extendVF a).trans (S.extendVF_base_subset a c hac))
        (Fun.value S (Fun.conv S N₁ N₂ f g) a) := by
  have hxoff : OffLine x := offLine_of_gDom (iwSet_gDom hx)
  have haU := S.extendVF_base_subset a c hac
  have hbU := S.extendVF_base_subset (prod a x) c hbc
  have hST : (S.C.base : Set M) ⊆ ((S.extendVF c).C.base : Set M) := (S.base_le_extendVF c).1
  have haT : ∀ i, (a i).val ∈ ((S.extendVF c).C.base : Set M) := fun i => S.mem_extendVF_base c (a i) (hac i)
  have hxT : ∀ i, (x i).val ∈ ((S.extendVF c).C.base : Set M) := fun i => S.mem_extendVF_base c (x i) (hxc i)
  have hbT : ∀ i, (prod a x i).val ∈ ((S.extendVF c).C.base : Set M) := fun i =>
    S.mem_extendVF_base c (prod a x i) (hbc i)
  let N₁' : (S.extendVF c).Gam := ⟨(N₁ : Gamma M), (S.extendVF c).gam_of_named ((S.named N₁).mono hST)⟩
  have hΦa : Fun.InsideOn (S.extendVF c) (GDom ((N₁' : (S.extendVF c).Gam) : Gamma M))
      (Fun.bc haU (Fun.slice S a (Fun.convInt S N₁ N₂ f g))) :=
    Fun.insideOn_of_vanish (GDom _) (gDom_definable ((S.extendVF c).named N₁'))
      (gDom_clopen modelValued_compatible _) _
      (fun y hy => by rw [value_bc_slice, Fun.convInt_value_eq_zero N₁ N₂ f g a y hy, map_zero])
  have hrt : Fun.rtrans (S := S.extendVF c) N₁' x hxT hxoff (Fun.bc haU (Fun.slice S a (Fun.convInt S N₁ N₂ f g))) =
      Fun.bc hbU (Fun.slice S (prod a x) (Fun.convInt S N₁ N₂ f g)) := by
    apply Fun.ext
    intro y
    by_cases hy : OffLine y
    · have hmu : mu a (mu y x) = mu (prod a x) y := mu_mu ha hxoff hy
      let Bx : Set M := Bounded.adjoinPt ((S.extendVF c).C.base : Set M) y ∪ Set.range (vfValues (mu y x)) ∪
        Set.range (vfValues (mu (prod a x) y))
      have hTB : Bounded.adjoinPt ((S.extendVF c).C.base : Set M) y ⊆ Bx := fun d hd => Or.inl (Or.inl hd)
      have hRB : rBase (S.extendVF c) y x ⊆ Bx := by
        rintro d (hd | hd)
        · exact Or.inl (Or.inl hd)
        · exact Or.inl (Or.inr hd)
      have hbyT : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (prod a x) y) ⊆
          Bounded.adjoinPt ((S.extendVF c).C.base : Set M) y :=
        adjoinPt_append_sub_of hST (prod a x) y hbT
      have hP : ∀ d ∈ Bx, (Bounded.adjoinPt ((S.extendVF c).C.base : Set M) y).Definable₁ LRV {d} := by
        rintro d ((hd | ⟨k, rfl⟩) | hd)
        · exact Bounded.definable₁_of_mem hd
        · exact vexpr_def_append (S := S.extendVF c) (muE k) y x hxT
        · exact (convBase_params (S := (S.C.base : Set M)) (prod a x) y d (Or.inr hd)).mono hbyT
      apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc hTB
      have hR := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hRB)
        (Fun.rtrans_value (S := S.extendVF c) N₁' x hxT hxoff _ hΦa y)
      rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp] at hR
      rw [hR, value_bc_slice, value_bc_slice, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
      have hCa : convBase (S.C.base : Set M) a (mu y x) ⊆ Bx := by
        rintro d (hd | hd)
        · rcases hd with hd | ⟨i, rfl⟩
          · exact hTB (Or.inl (hST hd))
          · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
            · show (Fin.append a (mu y x) (Fin.castAdd 3 l)).val ∈ Bx
              rw [Fin.append_left]
              exact hTB (Or.inl (haT l))
            · show (Fin.append a (mu y x) (Fin.natAdd 3 l)).val ∈ Bx
              rw [Fin.append_right]
              exact Or.inl (Or.inr ⟨l, rfl⟩)
        · obtain ⟨k, rfl⟩ := hd
          refine Or.inr ⟨k, ?_⟩
          show (mu (prod a x) y k).val = (mu a (mu y x) k).val
          rw [hmu]
      have hCb : convBase (S.C.base : Set M) (prod a x) y ⊆ Bx := by
        rintro d (hd | hd)
        · exact hTB (hbyT hd)
        · exact Or.inr hd
      have hCyx : convBase (S.C.base : Set M) y x ⊆ Bx := by
        rintro d (hd | hd)
        · rcases hd with hd | ⟨i, rfl⟩
          · exact hTB (Or.inl (hST hd))
          · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
            · show (Fin.append y x (Fin.castAdd 3 l)).val ∈ Bx
              rw [Fin.append_left]
              exact hTB (Or.inr ⟨l, rfl⟩)
            · show (Fin.append y x (Fin.natAdd 3 l)).val ∈ Bx
              rw [Fin.append_right]
              exact hTB (Or.inl (hxT l))
        · exact Or.inl (Or.inr hd)
      have ea := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCa)
        (Fun.convInt_value N₁ N₂ f g a (mu y x))
      have eb := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCb)
        (Fun.convInt_value N₁ N₂ f g (prod a x) y)
      rw [Bounded.baseChangeKRC_comp] at ea eb
      rw [ea, eb, map_mul, map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp,
        Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp, Fun.rv_eq_value hf, Fun.rv_eq_value hf]
      congr 1
      · have hl := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCyx) (hfR y x hy hx)
        rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp] at hl
        exact hl
      · have e : ∀ (k₁ : Bounded.adjoinPt (S.C.base : Set M) (mu a (mu y x)) ⊆ Bx)
            (k₂ : Bounded.adjoinPt (S.C.base : Set M) (mu (prod a x) y) ⊆ Bx),
            Bounded.baseChangeKRC S.hc (ModelValueGroup M) k₁ (Fun.rv N₂ g (mu a (mu y x))) =
              Bounded.baseChangeKRC S.hc (ModelValueGroup M) k₂ (Fun.rv N₂ g (mu (prod a x) y)) := by
          rw [hmu]
          intro k₁ k₂
          rfl
        exact e _ _
    · have h0a : Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append a (mu y x)) = 0 :=
        Fun.convInt_value_eq_zero N₁ N₂ f g a _ (fun h => mu_of_not_offLine hy x (offLine_of_gDom h))
      have h0b : Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append (prod a x) y) = 0 :=
        Fun.convInt_value_eq_zero N₁ N₂ f g (prod a x) _ (fun h => hy (offLine_of_gDom h))
      have hP : ∀ d ∈ rBase (S.extendVF c) y x,
          (Bounded.adjoinPt ((S.extendVF c).C.base : Set M) y).Definable₁ LRV {d} := by
        rintro d (hd | ⟨k, rfl⟩)
        · exact Bounded.definable₁_of_mem hd
        · exact vexpr_def_append (S := S.extendVF c) (muE k) y x hxT
      apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc
        (rBase_left (S := S.extendVF c) y x)
      rw [Fun.rtrans_value (S := S.extendVF c) N₁' x hxT hxoff _ hΦa y, value_bc_slice, value_bc_slice, h0a, h0b,
        map_zero, map_zero, map_zero, map_zero]
  have hint : Fun.integral (S.extendVF c) (Fun.bc hbU (Fun.slice S (prod a x) (Fun.convInt S N₁ N₂ f g))) =
      Fun.integral (S.extendVF c) (Fun.bc haU (Fun.slice S a (Fun.convInt S N₁ N₂ f g))) := by
    rw [← hrt]
    exact Fun.integral_rtrans (S := S.extendVF c) N₁' x hxT hxoff _ hΦa
  have e1 := (Bounded.baseChangeKRC_comp S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF (prod a x)) hbU
    (Fun.value S (Fun.conv S N₁ N₂ f g) (prod a x))).symm
  have e2 := (Bounded.baseChangeKRC_comp S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a) haU
    (Fun.value S (Fun.conv S N₁ N₂ f g) a)).symm
  rw [e1, e2, Fun.conv_value, Fun.conv_value, ← Fun.integral_bc haU, ← Fun.integral_bc hbU]
  exact hint

/-- **Closure, right invariance**: `f * g` is right `I`-invariant when `f` is (and `f` is a function on
`G_{N₁}`). -/
theorem Fun.conv_isRight (N₁ N₂ : S.Gam) (f g : S.Fun 3) (hf : Fun.InsideOn S (GDom (N₁ : Gamma M)) f)
    (hfR : Fun.IsRightIwahori f) : Fun.IsRightIwahori (Fun.conv S N₁ N₂ f g) := by
  intro a x ha hx
  have hxoff : OffLine x := offLine_of_gDom (iwSet_gDom hx)
  have hmoff : OffLine (mu a x) := mu_offLine ha hxoff
  have hpm : prod (mu a x) x = a := prod_mu hxoff ha
  have hmc : ∀ i, (Bounded.adjoinPt (S.C.base : Set M) (Fin.append a x)).Definable₁ LRV {(mu a x i).val} :=
    fun i => vexpr_def6 _ (muE i) a x
  have hxc : ∀ i, (Bounded.adjoinPt (S.C.base : Set M) (Fin.append a x)).Definable₁ LRV {(x i).val} :=
    fun i => Bounded.definable₁_of_mem (mem_append_right _ a x i)
  have hpc : ∀ i, (Bounded.adjoinPt (S.C.base : Set M) (Fin.append a x)).Definable₁ LRV
      {(prod (mu a x) x i).val} := fun i => by
    rw [hpm]
    exact Bounded.definable₁_of_mem (mem_append_left _ a x i)
  have key := conv_value_prod N₁ N₂ f g hf hfR hmoff hx (Fin.append a x) hmc hxc hpc
  have hCU : convBase (S.C.base : Set M) a x ⊆ ((S.extendVF (Fin.append a x)).C.base : Set M) := by
    rintro d (hd | ⟨k, rfl⟩)
    · exact S.adjoinPt_subset_extendVF (Fin.append a x) hd
    · exact S.mem_extendVF_base (Fin.append a x) (mu a x k) (hmc k)
  have hP : ∀ d ∈ ((S.extendVF (Fin.append a x)).C.base : Set M),
      (convBase (S.C.base : Set M) a x).Definable₁ LRV {d} := fun d hd =>
    (S.extendVF_definable_of_fieldGenerated (Fin.append a x) d hd).mono (convBase_left _ a x)
  apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc hCU
  rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
  have e : ∀ (k₁ : Bounded.adjoinPt (S.C.base : Set M) (prod (mu a x) x) ⊆
        ((S.extendVF (Fin.append a x)).C.base : Set M))
      (k₂ : Bounded.adjoinPt (S.C.base : Set M) a ⊆ ((S.extendVF (Fin.append a x)).C.base : Set M)),
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) k₁ (Fun.value S (Fun.conv S N₁ N₂ f g) (prod (mu a x) x)) =
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) k₂ (Fun.value S (Fun.conv S N₁ N₂ f g) a) := by
    rw [hpm]
    intro k₁ k₂
    rfl
  rw [← e ((S.adjoinPt_subset_extendVF (prod (mu a x) x)).trans
    (S.extendVF_base_subset (prod (mu a x) x) (Fin.append a x) hpc)) _]
  exact key.symm

/-! ### The support of a convolution -/

omit [S.FieldGenerated] in
theorem min_mem_gam {x y : Gamma M} (hx : x ∈ S.gammaSubgroup) (hy : y ∈ S.gammaSubgroup) :
    min x y ∈ S.gammaSubgroup := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption

omit [S.FieldGenerated] in
theorem aBound_mem (N₁ β₁ N₂ β₂ : S.Gam) :
    aBound (N₁ : Gamma M) β₁ N₂ β₂ ∈ S.gammaSubgroup := by
  have e : ∀ N β : S.Gam, entBound (N : Gamma M) β ∈ S.gammaSubgroup := fun N β =>
    min_mem_gam β.2 (min_mem_gam (S.gammaSubgroup.mul_mem β.2 β.2) (S.gammaSubgroup.inv_mem N.2))
  exact S.gammaSubgroup.mul_mem (e N₂ β₂) (e N₁ β₁)

omit [S.FieldGenerated] in
theorem rv_eq_zero_of {N β : S.Gam} {f : S.Fun 3}
    (hfβ : ∀ x, (∃ i, ¬ (β : Gamma M).val < vfValue (x i)) → Fun.value S f x = 0) {x : Fin 3 → VF M}
    (h : ¬ (x ∈ GDom (N : Gamma M) ∧ Bdd (β : Gamma M) x)) : Fun.rv N f x = 0 := by
  unfold Fun.rv
  split_ifs with hx
  · have hb : ¬ Bdd (β : Gamma M) x := fun hb => h ⟨hx, hb⟩
    unfold Bdd at hb
    push_neg at hb
    obtain ⟨j, hj⟩ := hb
    exact hfβ x ⟨j, not_lt.mpr hj.le⟩
  · rfl

/-- **The integrand vanishes unless `a` lies in `G_{N₃}`**, `N₃ = aBound(N₁, β₁, N₂, β₂)⁻¹`, where `β₁`, `β₂` bound
the supports of `f`, `g`. -/
theorem Fun.convInt_support (N₁ N₂ β₁ β₂ : S.Gam) (f g : S.Fun 3)
    (hfβ : ∀ x, (∃ i, ¬ (β₁ : Gamma M).val < vfValue (x i)) → Fun.value S f x = 0)
    (hgβ : ∀ x, (∃ i, ¬ (β₂ : Gamma M).val < vfValue (x i)) → Fun.value S g x = 0)
    (a x : Fin 3 → VF M) (ha : a ∉ GDom (aBound (N₁ : Gamma M) β₁ N₂ β₂)⁻¹) :
    Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append a x) = 0 := by
  apply Bounded.baseChangeKRC_injective_of_definable (convBase_params (S := (S.C.base : Set M)) a x)
    (ModelValueGroup M) S.hc (convBase_left _ a x)
  rw [Fun.convInt_value, map_zero]
  by_cases h1 : x ∈ GDom (N₁ : Gamma M) ∧ Bdd (β₁ : Gamma M) x
  · by_cases h2 : mu a x ∈ GDom (N₂ : Gamma M) ∧ Bdd (β₂ : Gamma M) (mu a x)
    · exact absurd (a_gDom_bdd h1.1 h1.2 h2.1 h2.2).1 ha
    · rw [rv_eq_zero_of hgβ h2, map_zero, mul_zero]
  · rw [rv_eq_zero_of hfβ h1, map_zero, zero_mul]

/-- **A convolution is again a function on some `G_N`**: `f * g` vanishes outside `G_{N₃}` for an `N₃ ∈ Γ(S)`. -/
theorem Fun.conv_inside (N₁ N₂ : S.Gam) (f g : S.Fun 3) :
    ∃ N₃ : S.Gam, Fun.InsideOn S (GDom (N₃ : Gamma M)) (Fun.conv S N₁ N₂ f g) := by
  obtain ⟨β₁, hβ₁⟩ := Fun.exists_support_bound f
  obtain ⟨β₂, hβ₂⟩ := Fun.exists_support_bound g
  let N₃ : S.Gam := ⟨(aBound (N₁ : Gamma M) β₁ N₂ β₂)⁻¹, S.gammaSubgroup.inv_mem (aBound_mem N₁ β₁ N₂ β₂)⟩
  refine ⟨N₃, Fun.insideOn_of_vanish _ (gDom_definable (S.named N₃)) (gDom_clopen modelValued_compatible _) _
    (fun a ha => ?_)⟩
  apply S.baseChangeKRC_extendVF_injective_of_fieldGenerated a
  rw [Fun.conv_value, map_zero]
  have h0 : Fun.slice S a (Fun.convInt S N₁ N₂ f g) = 0 := Fun.ext fun x => by
    rw [Fun.slice_value, Fun.convInt_support N₁ N₂ β₁ β₂ f g hβ₁ hβ₂ a x ha, map_zero, Fun.value_zero]
  rw [h0, Fun.integral_zero]

/-- **The convolution does not depend on the radii**: if `f` is a function on `G_{N₁}` and on `G_{N₁'}`, and `g` on
`G_{N₂}` and on `G_{N₂'}`, the two convolutions agree. -/
theorem Fun.conv_congr {N₁ N₁' N₂ N₂' : S.Gam} {f g : S.Fun 3} (hf : Fun.InsideOn S (GDom (N₁ : Gamma M)) f)
    (hf' : Fun.InsideOn S (GDom (N₁' : Gamma M)) f) (hg : Fun.InsideOn S (GDom (N₂ : Gamma M)) g)
    (hg' : Fun.InsideOn S (GDom (N₂' : Gamma M)) g) :
    Fun.conv S N₁ N₂ f g = Fun.conv S N₁' N₂' f g := by
  have e : Fun.convInt S N₁ N₂ f g = Fun.convInt S N₁' N₂' f g := by
    apply Fun.ext
    intro p
    have hp : Fin.append (fun i => p (Fin.castAdd 3 i)) (fun i => p (Fin.natAdd 3 i)) = p :=
      Fin.append_castAdd_natAdd
    rw [← hp]
    apply Bounded.baseChangeKRC_injective_of_definable (convBase_params (S := (S.C.base : Set M)) _ _)
      (ModelValueGroup M) S.hc (convBase_left _ _ _)
    rw [Fun.convInt_value, Fun.convInt_value, Fun.rv_eq_value hf, Fun.rv_eq_value hf', Fun.rv_eq_value hg,
      Fun.rv_eq_value hg']
  unfold Fun.conv
  rw [e]

/-! ### The Iwahori–Hecke algebra is closed under convolution -/

/-- **The Iwahori–Hecke algebra** (Example 2.18): the bounded functions on `G` (functions on some `G_N`,
`N ∈ Γ(S)`) that are left and right `I`-invariant. -/
def Fun.IsHecke (f : S.Fun 3) : Prop :=
  (∃ N : S.Gam, Fun.InsideOn S (GDom (N : Gamma M)) f) ∧ Fun.IsLeftIwahori f ∧ Fun.IsRightIwahori f

/-- **Closure under convolution**: the convolution of two elements of the Iwahori–Hecke algebra is in it. -/
theorem Fun.conv_isHecke {N₁ N₂ : S.Gam} {f g : S.Fun 3} (hf : Fun.InsideOn S (GDom (N₁ : Gamma M)) f)
    (hg : Fun.InsideOn S (GDom (N₂ : Gamma M)) g) (hfH : Fun.IsHecke f) (hgH : Fun.IsHecke g) :
    Fun.IsHecke (Fun.conv S N₁ N₂ f g) :=
  ⟨Fun.conv_inside N₁ N₂ f g, Fun.conv_isLeft N₁ N₂ f g hg hgH.2.1, Fun.conv_isRight N₁ N₂ f g hf hfH.2.2⟩

end FourierSection2.Setting
