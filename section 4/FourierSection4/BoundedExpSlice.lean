import FourierSection4.BoundedTwist

/-!
# Section 4 over `KRC^⋄`: `f exp_b` at a point is `exp(χ_b(x)) f(x)`, and `KCC^⋄`-linearity

* `starFun_ec_left`: for an `𝔐`-invariant `f` on `VF`, `e_w ⋆ f` is the translate `d ↦ f(d - w)`.
* **`lastSlice_twist`**: the last slice at `x` of `F(d - Σ bᵢ xᵢ, x)` is `e_{χ_b(x)} ⋆ F(·, x)`: the value
  of `f exp_b` at `x` is `exp(χ_b(x)) f(x)` in `KCC^⋄` over `S⁰⟨x⟩`, the paper's definition of the product.
* `twist_convFirst`: the twist commutes with the action of `KCC^⋄`; **`fourierAt_smul`**: `f ↦ f̂(b)`
  is `KCC^⋄`-linear (Remark 4.3).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

/-! ### `e_w ⋆ f` is a translate -/

section Translate

variable {S : Setting M}

theorem base_closed {T : Setting M} {b : M} (hb : b ∈ Substructure.closure LRV (T.C.base : Set M)) :
    b ∈ (T.C.base : Set M) :=
  (Substructure.closure_le.mpr subset_rfl) hb

/-- **`e_w ⋆ f = f(· - w)`** for an `𝔐`-invariant `f`, at every point. -/
theorem starFun_ec_left (w : VF M) (hw : w.val ∈ (S.C.base : Set M)) (f : S.Fun 1) (hf : Inv S mmSet f)
    (a : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (starFun S (ecFun S w hw) f) a) (Setting.Fun.value S f (a - cst w)) := by
  set T := ext0 S a with hT
  have hwT : w.val ∈ (T.C.base : Set M) := base_subset_ext0 S a hw
  have haT : (a 0).val ∈ (T.C.base : Set M) := coord_mem_ext0 (S := S) a 0
  have hawT : ((a - cst w) 0).val ∈ (T.C.base : Set M) := base_closed
    (vf_sub_mem_closure' (mem_closure_of_mem haT) (mem_closure_of_mem hwT))
  have hPT : Bounded.adjoinPt (S.C.base : Set M) (a - cst w) ⊆ (T.C.base : Set M) := by
    rintro b (hb | ⟨i, rfl⟩)
    · exact base_subset_ext0 S a hb
    · rw [Subsingleton.elim i 0]; exact hawT
  set c₀ : KR T := Bounded.baseChangeKRC S.hc G hPT (Setting.Fun.value S f (a - cst w)) with hc₀
  have hq : Agr S.hc (toPt S a (qS S)) (qS T) := by
    rw [show qS T = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S a) (qS S) from
      (baseChangeKRC_qD S.hc (base_subset_ext0 S a)).symm]
    exact Agr.scalar _ _ _
  have hqq : qS T * qInvS T = 1 := Bounded.qD_mul_qInvD _ _ _
  have hsl : Setting.Fun.slice S.reduce a (shearFun S (prodFun S f (ecFun S w hw))) = c₀ • ecFun T w hwT := by
    refine slice_eq_of_agr _ _ _ (fun x => ?_)
    have e1 := convIntegrand_value (ecFun S w hw) f a x
    rw [smul_value]
    set Y := Bounded.adjoinPt (T.C.base : Set M) x with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S a).trans hBY
    have ha : (a 0).val ∈ cl Y := hBY haT
    have hx : (x 0).val ∈ cl Y := subset_cl Y (coord_mem_adjoinPt x 0)
    have hax : ((a - x) 0).val ∈ cl Y := vf_sub_mem_closure' ha hx
    have hP1 : Bounded.adjoinPt (S.C.base : Set M) (pt2 a x) ⊆ cl Y := adjoinPt_sub_cl hS0 _ (pt2_closure ha hx)
    have hP2 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (a - x) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (pt2_closure hax hx)
    have hP3 : Bounded.adjoinPt (S.C.base : Set M) (a - x) ⊆ cl Y := adjoinPt_sub_cl hS0 _ (fin1_closure hax)
    have hP4 : Bounded.adjoinPt (S.C.base : Set M) x ⊆ cl Y := adjoinPt_sub_cl hS0 _ (fin1_closure hx)
    have hP5 : Bounded.adjoinPt (S.C.base : Set M) (a - cst w) ⊆ cl Y := hPT.trans hBY
    have hA2 : Bounded.adjoinPt (T.C.base : Set M) x ⊆ cl Y := subset_cl Y
    have hP6 : Bounded.adjoinPt (T.C.base : Set M) x ⊆ cl Y := subset_cl Y
    refine agr_via Y hP1 hA2 (fun b hb => Or.inr hb) ?_
    rw [e1.bc_eq hP1 hP2]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    by_cases hxw : x 0 - w ∈ mmSet
    · rw [ecFun_value_mem w hw x hxw, ecFun_value_mem w hwT x hxw, map_one, map_one, mul_one, mul_one]
      have hinv := hf (a - x) (a - cst w) (by
        show a 0 - x 0 - (a 0 - w) ∈ mmSet
        rw [show a 0 - x 0 - (a 0 - w) = -(x 0 - w) by ring]
        exact neg_mem_mmSet hxw)
      rw [hinv.bc_eq hP3 hP5, toPt, hc₀, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
    · rw [ecFun_value_not_mem w hw x hxw, ecFun_value_not_mem w hwT x hxw, map_zero, map_zero, mul_zero,
        mul_zero]
  have hconv : Agr S.hc (Setting.Fun.value S (convFun S (ecFun S w hw) f) a) (c₀ * qInvS T) := by
    refine pint_value_agr _ a _ ?_
    rw [hsl, integral_smul, ecFun_integral]
    exact Agr.refl _
  rw [starFun, smul_value]
  have h := hq.mul hconv
  rw [show qS T * (c₀ * qInvS T) = c₀ by rw [mul_left_comm, hqq, mul_one] ] at h
  refine h.trans (Agr.bc hPT _) (fun b hb => (ext0_definable S a b hb).mono Set.subset_union_left)

end Translate

/-! ### The last slices of the twist -/

section LastSliceTwist

variable {S : Setting M} {n : ℕ} (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S.C.base : Set M))

include hb in
theorem chi_mem_ext0 (x : Fin n → VF M) : (∑ i, b i * x i).val ∈ ((ext0 S x).C.base : Set M) := by
  refine base_closed (vf_sum_mem_closure Finset.univ (fun i => b i * x i)
    (mem_closure_of_mem (ext0 S x).zero_mem_base) (fun i _ => ?_))
  exact Bounded.vf_mul_mem_closure (mem_closure_of_mem (base_subset_ext0 S x (hb i)))
    (mem_closure_of_mem (coord_mem_ext0 (S := S) x i))

include hb in
/-- **`(f exp_b)(x) = exp(χ_b(x)) f(x)`**: the last slice of the twist at `x` is `e_{χ_b(x)} ⋆ F(·, x)`. -/
theorem lastSlice_twist (F : S.Fun (1 + n)) (hF : FirstInv S mmSet F) (x : Fin n → VF M) :
    lastSlice S (twist S b hb F) x =
      starFun (ext0 S x) (ecFun (ext0 S x) (∑ i, b i * x i) (chi_mem_ext0 b hb x)) (lastSlice S F x) := by
  set T := ext0 S x with hT
  set w := ∑ i, b i * x i with hw
  have hwT : w.val ∈ (T.C.base : Set M) := chi_mem_ext0 b hb x
  have hFx : Inv T mmSet (lastSlice S F x) := (firstInv_iff_lastSlice mmSet F).mp hF x
  refine lastSlice_eq_of_agr _ x _ (fun d => ?_)
  have e1 := twist_value b hb F d x
  have e2 := lastSlice_value F x (d - cst w)
  have e3 := starFun_ec_left (S := T) w hwT (lastSlice S F x) hFx d
  have hd : cst (d 0 - w) = d - cst w := fin1_ext (by simp [cst])
  rw [hd] at e1
  set Y := Bounded.adjoinPt (T.C.base : Set M) d with hY
  have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S x).trans hBY
  have hdY : (d 0).val ∈ cl Y := subset_cl Y (coord_mem_adjoinPt d 0)
  have hdw : ((d - cst w) 0).val ∈ cl Y := vf_sub_mem_closure' hdY (hBY hwT)
  have hxY : ∀ i, (x i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 (S := S) x i)
  have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure (fin1_closure hdY) hxY)
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - cst w) x) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure (fin1_closure hdw) hxY)
  have hP3 : Bounded.adjoinPt (T.C.base : Set M) (d - cst w) ⊆ cl Y := adjoinPt_sub_cl hBY _ (fin1_closure hdw)
  have hP4 : Bounded.adjoinPt (T.C.base : Set M) d ⊆ cl Y := subset_cl Y
  refine agr_via Y hP1 hP4 (fun c hc => Or.inr hc) ?_
  rw [e1.bc_eq hP1 hP2, e2.symm.bc_eq hP2 hP3, e3.bc_eq hP4 hP3]

end LastSliceTwist

/-! ### `KCC^⋄`-linearity -/

section KCCLinear

variable {S : Setting M} {n : ℕ} (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S.C.base : Set M))

include hb in
/-- **The twist commutes with the action of `KCC^⋄`.** -/
theorem twist_convFirst (c : S.Fun 1) (F : S.Fun (1 + n)) (hF : FirstInv S mmSet F) :
    twist S b hb (convFirst S c F) = convFirst S c (twist S b hb F) := by
  refine lastSlice_ext fun x => ?_
  rw [lastSlice_twist b hb _ (firstInv_convFirst c hF) x, lastSlice_convFirst, lastSlice_convFirst,
    lastSlice_twist b hb _ hF x, ← starFun_assoc, ← starFun_assoc, starFun_comm (ecFun _ _ _)]

/-- **`f̂(b)` is `KCC^⋄`-linear** (Remark 4.3). -/
theorem fourierAt_smul (k : KCC S) (f : IFn S n) :
    fourierAt S b hb (k • f) = k * fourierAt S b hb f := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective k
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [kcc_smul_mk, fourierAt, LinearMap.comp_apply, twistIFn_mk]
  have e : twistIRep S b hb (convFirstLin S n c F) = convFirstLin S n c (twistIRep S b hb F) :=
    Subtype.ext (twist_convFirst b hb c.1 F.1 F.2)
  rw [e, ← kcc_smul_mk, integralIFn_smul]
  rfl

end KCCLinear

end FourierSection4.Bdd
