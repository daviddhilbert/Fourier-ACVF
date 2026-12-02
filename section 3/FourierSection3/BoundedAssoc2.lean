import FourierSection3.BoundedAssoc

/-!
# Section 3 over `KRC^⋄`: associativity of the convolution (conclusion)

* `pint_phiFun`: `∫ w(a - y) v(y - x) u(x) dx = w(a - y) (u * v)(y)`.
* `pint_swap_phiFun`: `∫ w(a - y) v(y - x) u(x) dy = u(x) (v * w)(a - x)`.
* `pint2_swap`: swapping the two integrated coordinates does not change the partial integral.
* `convFun_assoc`: **`(u * v) * w = u * (v * w)`**, and `starFun_assoc` for the normalized convolution.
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

variable {S : Setting M}

theorem coord_mem_ext0 {n : ℕ} (a : Fin n → VF M) (i : Fin n) : (a i).val ∈ ((ext0 S a).C.base : Set M) :=
  adjoinPt_subset_ext0 S a (coord_mem_adjoinPt a i)

theorem pt2_mem_ext0 (a y : Fin 1 → VF M) :
    (a 0).val ∈ ((ext0 S (pt2 a y)).C.base : Set M) ∧ (y 0).val ∈ ((ext0 S (pt2 a y)).C.base : Set M) :=
  ⟨adjoinPt_subset_ext0 S _ (mem_adjoinPt_pt2_left a y), adjoinPt_subset_ext0 S _ (mem_adjoinPt_pt2_right a y)⟩

theorem sub_mem_ext0 (a y : Fin 1 → VF M) : ((a - y) 0).val ∈ ((ext0 S (pt2 a y)).C.base : Set M) :=
  mem_ext0_of_closure S _ (vf_sub_mem_closure' (mem_closure_of_mem (mem_adjoinPt_pt2_left a y))
    (mem_closure_of_mem (mem_adjoinPt_pt2_right a y)))

theorem adjoinPt_sub_base {T : Setting M} (hS : (S.C.base : Set M) ⊆ T.C.base) {n : ℕ} (p : Fin n → VF M)
    (hp : ∀ i, (p i).val ∈ (T.C.base : Set M)) : Bounded.adjoinPt (S.C.base : Set M) p ⊆ (T.C.base : Set M) := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact hS hb
  · exact hp i

theorem pt2_mem_base {T : Setting M} {a y : Fin 1 → VF M} (ha : (a 0).val ∈ (T.C.base : Set M))
    (hy : (y 0).val ∈ (T.C.base : Set M)) : ∀ i, (pt2 a y i).val ∈ (T.C.base : Set M) := by
  intro i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [Subsingleton.elim l 0, pt2_left]; exact ha
  · rw [Subsingleton.elim l 0, pt2_right]; exact hy

theorem fin1_mem_base {T : Setting M} {a : Fin 1 → VF M} (ha : (a 0).val ∈ (T.C.base : Set M)) :
    ∀ i, (a i).val ∈ (T.C.base : Set M) := fun i => by rw [Subsingleton.elim i 0]; exact ha

/-! ### Integrating out `x` -/

theorem pint_phiFun (u v w : S.Fun 1) :
    Setting.Fun.pint S (n := 1 + 1) (m := 1) (phiFun S u v w) = shearFun S (prodFun S w (convFun S u v)) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨a, y, rfl⟩ := exists_append p
  refine Agr.eq ?_
  set T := ext0 S (pt2 a y) with hT
  set Ty := ext0 S y with hTyd
  have hTy : (Ty.C.base : Set M) ⊆ (T.C.base : Set M) := extendVF_mono_right S.reduce a y
  have hBT : (S.C.base : Set M) ⊆ (T.C.base : Set M) := base_subset_ext0 S _
  have haT := (pt2_mem_ext0 (S := S) a y).1
  have hyT := (pt2_mem_ext0 (S := S) a y).2
  have hayT := sub_mem_ext0 (S := S) a y
  have hay : Bounded.adjoinPt (S.C.base : Set M) (a - y) ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (fin1_mem_base hayT)
  set c : KR T := Bounded.baseChangeKRC S.hc G hay (Setting.Fun.value S w (a - y)) with hc
  set Q := shearFun S (prodFun S v u) with hQ
  have hslice : Setting.Fun.slice S.reduce (pt2 a y) (phiFun S u v w) =
      c • funBc Ty T hTy (Setting.Fun.slice S.reduce y Q) := by
    refine slice_eq_of_agr _ _ _ (fun x => ?_)
    have e1 := phiFun_value u v w a y x
    have e2 := slice_agr Q y x
    have e3 := convIntegrand_value u v y x
    rw [smul_value, funBc_value]
    set Y := Bounded.adjoinPt (T.C.base : Set M) x with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have ha : (a 0).val ∈ cl Y := hBY haT
    have hy : (y 0).val ∈ cl Y := hBY hyT
    have hx : (x 0).val ∈ cl Y := subset_cl Y (coord_mem_adjoinPt x 0)
    have hay' : ((a - y) 0).val ∈ cl Y := vf_sub_mem_closure' ha hy
    have hyx : ((y - x) 0).val ∈ cl Y := vf_sub_mem_closure' hy hx
    have hB : (S.C.base : Set M) ⊆ cl Y := hBT.trans hBY
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (pt3 a y x) ⊆ cl Y := adjoinPt_sub_cl hB _ (pt3_closure ha hy hx)
    have hS2 : Bounded.adjoinPt (S.C.base : Set M) (pt3 (a - y) (y - x) x) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (pt3_closure hay' hyx hx)
    have hS3 : Bounded.adjoinPt (T.C.base : Set M) x ⊆ cl Y := subset_cl Y
    have hS4 : Bounded.adjoinPt (Ty.C.base : Set M) x ⊆ cl Y := fun b hb => hS3 (adjoinPt_mono hTy x hb)
    have hS5 : Bounded.adjoinPt (S.C.base : Set M) (pt2 y x) ⊆ cl Y := adjoinPt_sub_cl hB _ (pt2_closure hy hx)
    have hS6 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (y - x) x) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (pt2_closure hyx hx)
    refine agr_via Y hS1 hS3 (fun b hb => Or.inr hb) ?_
    rw [e1.bc_eq hS1 hS2, hc, toPt]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e2.bc_eq _ hS5, e3.bc_eq hS5 hS6]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [mul_assoc]
    congr 1
    exact (baseChangeKRC_baseChangeKRC S.hc G hay _ _).symm
  have h1 := pint_agr_slice (phiFun S u v w) (pt2 a y)
  have h2 : Agr S.hc (Setting.Fun.value S (convFun S u v) y) _ := pint_agr_slice Q y
  have h3 := convIntegrand_value (convFun S u v) w a y
  rw [hslice, integral_smul, funBc_integral] at h1
  have hP : Bounded.adjoinPt (S.C.base : Set M) (pt2 a y) ⊆ (T.C.base : Set M) := adjoinPt_subset_ext0 S _
  have hyB : Bounded.adjoinPt (S.C.base : Set M) y ⊆ (T.C.base : Set M) := adjoinPt_sub_base hBT _ (fin1_mem_base hyT)
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (a - y) y) ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (pt2_mem_base hayT hyT)
  refine agr_of_bc_eq hP hP (fun b hb => (ext0_definable S _ b hb).mono Set.subset_union_left) ?_
  rw [h1.bc_eq hP subset_rfl, baseChangeKRC_refl, h3.bc_eq hP hP2]
  simp only [map_mul, baseChangeKRC_baseChangeKRC]
  rw [h2.bc_eq _ hTy, hc]

/-! ### Integrating out `y` -/

theorem pint_swap_phiFun (u v w : S.Fun 1) :
    Setting.Fun.pint S (n := 1 + 1) (m := 1) (permFun S (Equiv.swap i1 i2) (phiFun S u v w)) =
      shearFun S (prodFun S (convFun S v w) u) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨a, x, rfl⟩ := exists_append p
  refine Agr.eq ?_
  set T := ext0 S (pt2 a x) with hT
  set Tz := ext0 S (a - x) with hTzd
  have haT := (pt2_mem_ext0 (S := S) a x).1
  have hxT := (pt2_mem_ext0 (S := S) a x).2
  have haxT := sub_mem_ext0 (S := S) a x
  have hTz : (Tz.C.base : Set M) ⊆ (T.C.base : Set M) :=
    extendVF_mono_mem S.reduce (a - x) (pt2 a x) (fin1_mem_base haxT)
  have hBT : (S.C.base : Set M) ⊆ (T.C.base : Set M) := base_subset_ext0 S _
  have hxB : Bounded.adjoinPt (S.C.base : Set M) x ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (fin1_mem_base hxT)
  set c : KR T := Bounded.baseChangeKRC S.hc G hxB (Setting.Fun.value S u x) with hc
  set Q := shearFun S (prodFun S w v) with hQ
  have hw : ∀ j, ((cst (x 0)) j).val ∈ (T.C.base : Set M) := fun _ => hxT
  have hslice : Setting.Fun.slice S.reduce (pt2 a x) (permFun S (Equiv.swap i1 i2) (phiFun S u v w)) =
      c • Setting.Fun.translate T (cst (x 0)) hw (funBc Tz T hTz (Setting.Fun.slice S.reduce (a - x) Q)) := by
    refine slice_eq_of_agr _ _ _ (fun y => ?_)
    have e0 := permFun_value (Equiv.swap i1 i2) (phiFun S u v w) (pt3 a x y)
    rw [pt3_swap] at e0
    have e1 := phiFun_value u v w a y x
    rw [smul_value]
    have e4 : Agr S.hc (Setting.Fun.value T (Setting.Fun.translate T (cst (x 0)) hw
        (funBc Tz T hTz (Setting.Fun.slice S.reduce (a - x) Q))) y)
        (Setting.Fun.value T (funBc Tz T hTz (Setting.Fun.slice S.reduce (a - x) Q)) (y - cst (x 0))) :=
      Setting.Fun.translate_value (S := T) _ hw _ y
    have hyx : y - cst (x 0) = y - x := by funext i; rw [Subsingleton.elim i 0]; rfl
    rw [hyx, funBc_value] at e4
    have e5 := slice_agr Q (a - x) (y - x)
    have e6 := convIntegrand_value v w (a - x) (y - x)
    have hpts : a - x - (y - x) = a - y := by funext i; simp
    rw [hpts] at e6
    set Y := Bounded.adjoinPt (T.C.base : Set M) y with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have ha : (a 0).val ∈ cl Y := hBY haT
    have hx : (x 0).val ∈ cl Y := hBY hxT
    have hy : (y 0).val ∈ cl Y := subset_cl Y (coord_mem_adjoinPt y 0)
    have hay : ((a - y) 0).val ∈ cl Y := vf_sub_mem_closure' ha hy
    have hyx' : ((y - x) 0).val ∈ cl Y := vf_sub_mem_closure' hy hx
    have hax : ((a - x) 0).val ∈ cl Y := vf_sub_mem_closure' ha hx
    have hB : (S.C.base : Set M) ⊆ cl Y := hBT.trans hBY
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (pt3 a x y) ⊆ cl Y := adjoinPt_sub_cl hB _ (pt3_closure ha hx hy)
    have hS2 : Bounded.adjoinPt (S.C.base : Set M) (pt3 a y x) ⊆ cl Y := adjoinPt_sub_cl hB _ (pt3_closure ha hy hx)
    have hS3 : Bounded.adjoinPt (S.C.base : Set M) (pt3 (a - y) (y - x) x) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (pt3_closure hay hyx' hx)
    have hS4 : Bounded.adjoinPt (T.C.base : Set M) y ⊆ cl Y := subset_cl Y
    have hS5 : Bounded.adjoinPt (T.C.base : Set M) (y - x) ⊆ cl Y := adjoinPt_sub_cl hBY _ (fin1_closure hyx')
    have hS6 : Bounded.adjoinPt (Tz.C.base : Set M) (y - x) ⊆ cl Y := fun b hb => hS5 (adjoinPt_mono hTz _ hb)
    have hS7 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (a - x) (y - x)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (pt2_closure hax hyx')
    have hS8 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (a - y) (y - x)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (pt2_closure hay hyx')
    have hS9 : Bounded.pairBase (T.C.base : Set M) y (y - x) ⊆ cl Y := Set.union_subset hS4 hS5
    refine agr_via Y hS1 hS4 (fun b hb => Or.inr hb) ?_
    rw [e0.bc_eq hS1 hS2, e1.bc_eq hS2 hS3, hc, toPt]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e4.bc_eq hS4 hS5]
    simp only [baseChangeKRC_baseChangeKRC]
    rw [e5.bc_eq _ hS7, e6.bc_eq hS7 hS8]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [mul_comm]
    congr 1
    · exact (baseChangeKRC_baseChangeKRC S.hc G hxB _ _).symm
  have h1 := pint_agr_slice (permFun S (Equiv.swap i1 i2) (phiFun S u v w)) (pt2 a x)
  have h2 : Agr S.hc (Setting.Fun.value S (convFun S v w) (a - x)) _ := pint_agr_slice Q (a - x)
  have h3 := convIntegrand_value u (convFun S v w) a x
  rw [hslice, integral_smul, Setting.Fun.integral_translate, funBc_integral] at h1
  have hP : Bounded.adjoinPt (S.C.base : Set M) (pt2 a x) ⊆ (T.C.base : Set M) := adjoinPt_subset_ext0 S _
  have haxB : Bounded.adjoinPt (S.C.base : Set M) (a - x) ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (fin1_mem_base haxT)
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (a - x) x) ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (pt2_mem_base haxT hxT)
  refine agr_of_bc_eq hP hP (fun b hb => (ext0_definable S _ b hb).mono Set.subset_union_left) ?_
  rw [h1.bc_eq hP subset_rfl, baseChangeKRC_refl, h3.bc_eq hP hP2]
  simp only [map_mul, baseChangeKRC_baseChangeKRC]
  rw [h2.bc_eq _ hTz, hc, mul_comm]

/-! ### Swapping the integrated coordinates -/

theorem append_swap12 (a : Fin 1 → VF M) (z : Fin 2 → VF M) :
    (Fin.append a z : Fin (1 + 2) → VF M) ∘ (Equiv.swap i1 i2 : Equiv.Perm (Fin (1 + 2))) =
      Fin.append a (z ∘ Equiv.swap 0 1) := by
  funext k
  fin_cases k <;> rfl

theorem pint2_swap (Φ : S.Fun (1 + 1 + 1)) :
    Setting.Fun.pint S (n := 1) (m := 2) (permFun S (n := 1 + 2) (Equiv.swap i1 i2) Φ) =
      Setting.Fun.pint S (n := 1) (m := 2) Φ := by
  refine pint_eq_of_slices _ _ (fun a => ?_)
  have hsl : Setting.Fun.slice (n := 1) (m := 2) S.reduce a (permFun S (n := 1 + 2) (Equiv.swap i1 i2) Φ) =
      permFun (ext0 S a) (Equiv.swap 0 1) (Setting.Fun.slice (n := 1) (m := 2) S.reduce a Φ) := by
    refine slice_eq_of_agr _ _ _ (fun z => ?_)
    have e1 := permFun_value (S := S) (n := 1 + 2) (Equiv.swap i1 i2) Φ (Fin.append a z)
    rw [append_swap12] at e1
    have e2 := permFun_value (S := ext0 S a) (Equiv.swap 0 1) (Setting.Fun.slice (n := 1) (m := 2) S.reduce a Φ) z
    have e3 := slice_agr (n := 1) (m := 2) Φ a (z ∘ Equiv.swap 0 1)
    set Y := Bounded.adjoinPt ((ext0 S a).C.base : Set M) z with hY
    have hBY : ((ext0 S a).C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hz : ∀ i, (z i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt z i)
    have hzs : ∀ i, ((z ∘ Equiv.swap 0 1) i).val ∈ cl Y := fun i => hz _
    have hB : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S a).trans hBY
    have haY : ∀ i, (a i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 a i)
    have happ : ∀ (q : Fin 2 → VF M), (∀ i, (q i).val ∈ cl Y) → ∀ i, ((Fin.append a q) i).val ∈ cl Y := by
      intro q hq i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [Fin.append_left]; exact haY l
      · rw [Fin.append_right]; exact hq l
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a z) ⊆ cl Y := adjoinPt_sub_cl hB _ (happ z hz)
    have hS2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a (z ∘ Equiv.swap 0 1)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (happ _ hzs)
    have hS3 : Bounded.adjoinPt ((ext0 S a).C.base : Set M) z ⊆ cl Y := subset_cl Y
    have hS4 : Bounded.adjoinPt ((ext0 S a).C.base : Set M) (z ∘ Equiv.swap 0 1) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ hzs
    refine agr_via Y hS1 hS3 (fun b hb => Or.inr hb) ?_
    rw [e1.bc_eq hS1 hS2, e2.bc_eq hS3 hS4, e3.bc_eq hS4 hS2]
  rw [hsl, permFun_integral]

/-! ### Associativity -/

/-- **The convolution is associative.** -/
theorem convFun_assoc (u v w : S.Fun 1) : convFun S (convFun S u v) w = convFun S u (convFun S v w) := by
  calc convFun S (convFun S u v) w
      = Setting.Fun.pint S (n := 1) (m := 1) (shearFun S (prodFun S w (convFun S u v))) := rfl
    _ = Setting.Fun.pint S (n := 1) (m := 1) (Setting.Fun.pint S (n := 1 + 1) (m := 1) (phiFun S u v w)) := by
        rw [pint_phiFun]
    _ = Setting.Fun.pint S (n := 1) (m := 2) (phiFun S u v w) := pint_pint _
    _ = Setting.Fun.pint S (n := 1) (m := 2) (permFun S (Equiv.swap i1 i2) (phiFun S u v w)) :=
        (pint2_swap _).symm
    _ = Setting.Fun.pint S (n := 1) (m := 1)
          (Setting.Fun.pint S (n := 1 + 1) (m := 1) (permFun S (Equiv.swap i1 i2) (phiFun S u v w))) :=
        (pint_pint _).symm
    _ = Setting.Fun.pint S (n := 1) (m := 1) (shearFun S (prodFun S (convFun S v w) u)) := by
        rw [pint_swap_phiFun]
    _ = convFun S u (convFun S v w) := rfl

end FourierSection3.Bdd
