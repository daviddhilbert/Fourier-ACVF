import FourierSection3.BoundedIFnModule

/-!
# Section 3 over `KRC^⋄`: Proposition 3.9, `∫` is a homomorphism of `KCC^⋄`-modules

* `leb_convFirst`: **`∫ (c ⋆ F(·, x))(d) dx = (c ⋆ ∫ F(·, x) dx)(d)`**, by Fubini over the bases
  `S⁰⟨d⟩`: with `K(x, u) = F(d - u, x) c(u)`, both sides are `𝐪 ∫ K`.
* **`integralIFn_smul`**: `∫ c f = c ∫ f` for `c ∈ KCC^⋄`, `f ∈ ifn(VFⁿ)`; and `integralIFnKCC`,
  the integral as a `KCC^⋄`-linear map.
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
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

theorem append_finAddFlip' {α : Type*} {p q : ℕ} (a : Fin p → α) (b : Fin q → α) :
    (Fin.append a b) ∘ (finAddFlip : Fin (q + p) ≃ Fin (p + q)) = Fin.append b a := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

theorem append_assoc_cast {α : Type*} {p q r : ℕ} (a : Fin p → α) (b : Fin q → α) (c : Fin r → α) :
    (Fin.append a (Fin.append b c)) ∘ (finCongr (Nat.add_assoc p q r)) = Fin.append (Fin.append a b) c := by
  rw [Fin.append_assoc]
  funext i
  simp

section Prop39

variable {S : Setting M} {n : ℕ}

/-- `K(x, u) = F(d - u, x) c(u)`, over the base of `S⁰⟨d⟩`. -/
def kFun (S : Setting M) (c : S.Fun 1) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) : (ext0 S d).Fun (n + 1) :=
  Setting.Fun.slice (n := 1) (m := n + 1) S.reduce d
    (reindexFun S (finCongr (Nat.add_assoc 1 n 1)) (shearD S (prodFun S F c)))

theorem kFun_value (c : S.Fun 1) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) (x : Fin n → VF M) (u : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value (ext0 S d) (kFun S c F d) (Fin.append x u))
      (Setting.Fun.value S (shearD S (prodFun S F c)) (Fin.append (Fin.append d x) u)) := by
  have e1 := slice_agr (n := 1) (m := n + 1)
    (reindexFun S (finCongr (Nat.add_assoc 1 n 1)) (shearD S (prodFun S F c))) d (Fin.append x u)
  have e2 := reindexFun_value (finCongr (Nat.add_assoc 1 n 1)) (shearD S (prodFun S F c))
    (Fin.append d (Fin.append x u))
  rw [append_assoc_cast] at e2
  refine e1.trans e2 (fun b hb => ?_)
  -- the parameters `(d, (x, u))` and `((d, x), u)` are the same
  rcases hb with hb | ⟨i, rfl⟩
  · exact Bounded.definable₁_of_mem (Or.inr (Or.inl hb))
  · refine Bounded.definable₁_of_mem (Or.inr (Or.inr ⟨finCongr (Nat.add_assoc 1 n 1) |>.symm i, ?_⟩))
    have h := congrFun (append_assoc_cast d x u) ((finCongr (Nat.add_assoc 1 n 1)).symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    simp [vfValues, h]

end Prop39

section Prop39b

variable {S : Setting M} {n : ℕ}

theorem pt_dxu_sub {d u : Fin 1 → VF M} {x : Fin n → VF M} {U : Set M}
    (hB : (S.C.base : Set M) ⊆ U) (hd : ∀ i, (d i).val ∈ U) (hx : ∀ i, (x i).val ∈ U) (hu : ∀ i, (u i).val ∈ U) :
    Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) u) ⊆ U := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact hB hb
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · simpa [vfValues, Fin.append_left] using hd j
      · simpa [vfValues, Fin.append_left, Fin.append_right] using hx j
    · simpa [vfValues, Fin.append_right] using hu l

/-- **Claim 1**: the slice at `d` of `convFirst c F` is `𝐪 ∫ K(x, u) du`. -/
theorem slice_convFirst (c : S.Fun 1) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) :
    Setting.Fun.slice (n := 1) (m := n) S.reduce d (convFirst S c F) =
      qS (ext0 S d) • Setting.Fun.pint (ext0 S d) (n := n) (m := 1) (kFun S c F d) := by
  set T := ext0 S d with hT
  set H := shearD S (prodFun S F c) with hH
  refine slice_eq_of_agr _ d _ (fun x => ?_)
  set T2 := ext0 S (Fin.append d x) with hT2
  set T1 := ext0 T x with hT1
  have hTT2 : (T.C.base : Set M) ⊆ (T2.C.base : Set M) := extendVF_mono_left S.reduce d x
  have hxT2 : ∀ j, (x j).val ∈ (T2.C.base : Set M) := fun j => adjoinPt_subset_ext0 S _
    (Or.inr ⟨Fin.natAdd 1 j, by simp [vfValues, Fin.append_right]⟩)
  have hdT2 : ∀ j, (d j).val ∈ (T2.C.base : Set M) := fun j => adjoinPt_subset_ext0 S _
    (Or.inr ⟨Fin.castAdd n j, by simp [vfValues, Fin.append_left]⟩)
  have h12 : (T1.C.base : Set M) ⊆ (T2.C.base : Set M) := reduce_extendVF_le T T2 x hTT2 hxT2
  have hint : Agr S.hc (Setting.Fun.integral T1 (Setting.Fun.slice (n := n) (m := 1) T.reduce x (kFun S c F d)))
      (Setting.Fun.integral T2 (Setting.Fun.slice (n := 1 + n) (m := 1) S.reduce (Fin.append d x) H)) := by
    refine integral_agr_of_le h12 _ _ (fun u => ?_)
    have e1 := slice_agr (S := T) (n := n) (m := 1) (kFun S c F d) x u
    have e2 := kFun_value c F d x u
    have e3 := slice_agr (n := 1 + n) (m := 1) H (Fin.append d x) u
    have hsub : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) u) ⊆
        Bounded.adjoinPt (T2.C.base : Set M) u :=
      pt_dxu_sub (fun b hb => Or.inl (base_subset_ext0 S _ hb)) (fun i => Or.inl (hdT2 i))
        (fun i => Or.inl (hxT2 i)) (fun i => Or.inr ⟨i, rfl⟩)
    set Y := Bounded.adjoinPt (T2.C.base : Set M) u with hY
    have hA1 : Bounded.adjoinPt (T1.C.base : Set M) u ⊆ cl Y := fun b hb => subset_cl Y (adjoinPt_mono h12 u hb)
    have hA2 : Bounded.adjoinPt (T2.C.base : Set M) u ⊆ cl Y := subset_cl Y
    have hA3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append x u) ⊆ cl Y := by
      rintro b (hb | ⟨i, rfl⟩)
      · exact subset_cl Y (Or.inl (hTT2 hb))
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · exact subset_cl Y (Or.inl (by simpa [vfValues, Fin.append_left] using hxT2 j))
        · exact subset_cl Y (Or.inr ⟨j, by simp [vfValues, Fin.append_right]⟩)
    have hA4 := hsub.trans (subset_cl Y)
    refine agr_via Y hA1 hA2 (fun b hb => Or.inr hb) ?_
    rw [e1.bc_eq hA1 hA3, e2.bc_eq hA3 hA4, e3.bc_eq hA2 hA4]
  have hL := pint_agr_slice (n := 1 + n) (m := 1) H (Fin.append d x)
  have hR := pint_agr_slice (S := T) (n := n) (m := 1) (kFun S c F d) x
  rw [convFirst, smul_value, smul_value]
  have hq : Agr S.hc (toPt S (Fin.append d x) (qS S)) (toPt T x (qS T)) := by
    rw [show qS T = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S d) (qS S) from
      (baseChangeKRC_qD S.hc (base_subset_ext0 S d)).symm, toPt, toPt, baseChangeKRC_baseChangeKRC]
    exact Agr.scalar _ _ _
  refine hq.mul ?_
  refine (hL.trans hint.symm (fun b hb => ?_)).trans hR.symm (fun b hb => ?_)
  · exact (ext0_definable S _ b hb).mono Set.subset_union_left
  · exact (ext0_definable T x b hb).mono Set.subset_union_right

end Prop39b

section Prop39c

variable {S : Setting M} {n : ℕ}

/-- `K'(u, x) = K(x, u)`. -/
def kFun' (S : Setting M) (c : S.Fun 1) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) : (ext0 S d).Fun (1 + n) :=
  reindexFun (ext0 S d) (finAddFlip : Fin (n + 1) ≃ Fin (1 + n)) (kFun S c F d)

/-- **Claim 2**: integrating out `x` first gives `u ↦ (leb F)(d - u) c(u)`. -/
theorem pint_kFun' (c : S.Fun 1) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) :
    Setting.Fun.pint (ext0 S d) (n := 1) (m := n) (kFun' S c F d) =
      Setting.Fun.slice (n := 1) (m := 1) S.reduce d (shearFun S (prodFun S (leb F) c)) := by
  set T := ext0 S d with hT
  refine Setting.Fun.ext fun u => Agr.eq ?_
  set T3 := ext0 T u with hT3
  set Tz := ext0 S (d - u) with hTz'
  have hdT : (d 0).val ∈ (T.C.base : Set M) := coord_mem_ext0 (S := S) d 0
  have hTT3 : (T.C.base : Set M) ⊆ (T3.C.base : Set M) := base_subset_ext0 T u
  have hBT3 : (S.C.base : Set M) ⊆ (T3.C.base : Set M) := (base_subset_ext0 S d).trans hTT3
  have huT3 : (u 0).val ∈ (T3.C.base : Set M) := coord_mem_ext0 (S := T) u 0
  have hduT3 : ((d - u) 0).val ∈ (T3.C.base : Set M) :=
    mem_ext0_of_closure T u (vf_sub_mem_closure' (mem_closure_of_mem (Or.inl hdT))
      (mem_closure_of_mem (coord_mem_adjoinPt u 0)))
  have hTz : (Tz.C.base : Set M) ⊆ (T3.C.base : Set M) :=
    reduce_extendVF_le S T3 (d - u) hBT3 (fin1_mem_base hduT3)
  have huB : Bounded.adjoinPt (S.C.base : Set M) u ⊆ (T3.C.base : Set M) :=
    adjoinPt_sub_base hBT3 _ (fin1_mem_base huT3)
  set cu : KR T3 := Bounded.baseChangeKRC S.hc G huB (Setting.Fun.value S c u) with hcu
  have hsl : Setting.Fun.slice (n := 1) (m := n) T.reduce u (kFun' S c F d) =
      cu • funBc Tz T3 hTz (Setting.Fun.slice (n := 1) (m := n) S.reduce (d - u) F) := by
    refine slice_eq_of_agr (S := T) _ u _ (fun x => ?_)
    have e1 := reindexFun_value (S := T) (finAddFlip : Fin (n + 1) ≃ Fin (1 + n)) (kFun S c F d) (Fin.append u x)
    rw [append_finAddFlip'] at e1
    change Agr _ (Setting.Fun.value T (kFun' S c F d) (Fin.append u x)) _ at e1
    have e2 := kFun_value c F d x u
    have e3 := shearD_value (prodFun S F c) d u x
    rw [prodFun_value] at e3
    have e4 := slice_agr (n := 1) (m := n) F (d - u) x
    rw [smul_value, funBc_value]
    set Y := Bounded.adjoinPt (T3.C.base : Set M) x with hY
    have hBY : (T3.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hd' : ∀ i, (d i).val ∈ cl Y := fin1_closure (hBY (hTT3 hdT))
    have hu' : ∀ i, (u i).val ∈ cl Y := fin1_closure (hBY huT3)
    have hdu' : ∀ i, ((d - u) i).val ∈ cl Y := fin1_closure (hBY hduT3)
    have hx' : ∀ i, (x i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt x i)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := hBT3.trans hBY
    have hT0 : (T.C.base : Set M) ⊆ cl Y := hTT3.trans hBY
    have hA1 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append u x) ⊆ cl Y :=
      adjoinPt_sub_cl hT0 _ (append_closure hu' hx')
    have hA2 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append x u) ⊆ cl Y :=
      adjoinPt_sub_cl hT0 _ (append_closure hx' hu')
    have hA3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) u) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd' hx') hu')
    have hA4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (d - u) x) u) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdu' hx') hu')
    have hA5 : Bounded.adjoinPt (T3.C.base : Set M) x ⊆ cl Y := subset_cl Y
    have hA6 : Bounded.adjoinPt (Tz.C.base : Set M) x ⊆ cl Y := fun b hb => hA5 (adjoinPt_mono hTz x hb)
    have hA7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - u) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdu' hx')
    refine agr_via Y hA1 hA5 (fun b hb => Or.inr hb) ?_
    rw [e1.bc_eq hA1 hA2, e2.bc_eq hA2 hA3, e3.bc_eq hA3 hA4, hcu, toPt]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e4.bc_eq _ hA7, mul_comm]
    congr 1
    exact (baseChangeKRC_baseChangeKRC S.hc G huB _ _).symm
  have h1 := pint_agr_slice (S := T) (n := 1) (m := n) (kFun' S c F d) u
  rw [hsl, integral_smul, funBc_integral] at h1
  have h2 := pint_agr_slice (n := 1) (m := n) F (d - u)
  have h3 := slice_agr (n := 1) (m := 1) (shearFun S (prodFun S (leb F) c)) d u
  have h4 := convIntegrand_value c (leb F) d u
  have hP : Bounded.adjoinPt (T.C.base : Set M) u ⊆ (T3.C.base : Set M) := adjoinPt_subset_ext0 T u
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (pt2 d u) ⊆ (T3.C.base : Set M) :=
    adjoinPt_sub_base hBT3 _ (pt2_mem_base (hTT3 hdT) huT3)
  have hP3 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (d - u) u) ⊆ (T3.C.base : Set M) :=
    adjoinPt_sub_base hBT3 _ (pt2_mem_base hduT3 huT3)
  have hP4 : Bounded.adjoinPt (S.C.base : Set M) (d - u) ⊆ (T3.C.base : Set M) :=
    adjoinPt_sub_base hBT3 _ (fin1_mem_base hduT3)
  refine agr_of_bc_eq hP hP (fun b hb => (ext0_definable T u b hb).mono Set.subset_union_left) ?_
  rw [h1.bc_eq hP subset_rfl, baseChangeKRC_refl, h3.bc_eq hP hP2, h4.bc_eq hP2 hP3]
  simp only [map_mul, baseChangeKRC_baseChangeKRC]
  have h2' : Agr S.hc (Setting.Fun.value S (leb F) (d - u)) _ := h2
  rw [h2'.bc_eq hP4 hTz, hcu, mul_comm]

/-- **Fubini for the action**: `leb(c ⋆ F) = c ⋆ leb F`. -/
theorem leb_convFirst (c : S.Fun 1) (F : S.Fun (1 + n)) : leb (convFirst S c F) = starFun S c (leb F) := by
  refine Setting.Fun.ext fun d => Agr.eq ?_
  set T := ext0 S d with hT
  have hL := pint_agr_slice (n := 1) (m := n) (convFirst S c F) d
  rw [slice_convFirst, integral_smul, Setting.Fun.integral_pint] at hL
  have hR := pint_agr_slice (n := 1) (m := 1) (shearFun S (prodFun S (leb F) c)) d
  rw [← pint_kFun', Setting.Fun.integral_pint, kFun', reindexFun_integral] at hR
  rw [starFun, smul_value]
  have hq : Agr S.hc (toPt S d (qS S)) (qS T) := by
    rw [show qS T = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S d) (qS S) from
      (baseChangeKRC_qD S.hc (base_subset_ext0 S d)).symm, toPt]
    exact Agr.scalar _ _ _
  have hR' := hq.mul hR
  exact hL.trans hR'.symm (fun b hb => (ext0_definable S d b hb).mono Set.subset_union_left)

/-- **Proposition 3.9**: `∫ c f = c ∫ f` for `c ∈ KCC^⋄` and `f ∈ ifn(VFⁿ)`. -/
theorem integralIFn_smul (c : KCC S) (f : IFn S n) :
    integralIFn S n (c • f) = c * integralIFn S n f := by
  obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [kcc_smul_mk, integralIFn_mk, integralIFn_mk, ← map_mul]
  exact congrArg _ (Subtype.ext (leb_convFirst c₀.1 F.1))

variable (S n)

/-- **Proposition 3.9**: the integral `ifn(VFⁿ) → KCC^⋄` is a homomorphism of `KCC^⋄`-modules. -/
def integralIFnKCC : IFn S n →ₗ[KCC S] KCC S where
  toFun := integralIFn S n
  map_add' := (integralIFn S n).map_add
  map_smul' := integralIFn_smul

end Prop39c

end FourierSection3.Bdd
