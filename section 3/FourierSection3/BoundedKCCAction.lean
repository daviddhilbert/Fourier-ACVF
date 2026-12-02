import FourierSection3.BoundedIntegrable

/-!
# Section 3 over `KRC^⋄`: the action of `KCC^⋄` on `ifn(VFⁿ)`

* `funBc_mmFun`, `funBc_inv`, `funBc_starFun`: base change of functions on `VF` to a setting with a
  larger base preserves `𝟙_𝔐`, invariance and the normalized convolution.
* `convFirst c F = 𝐪 ∫ F(d - u, x) c(u) du`: the normalized convolution in the first coordinate, with
  `x` as a parameter; **`lastSlice_convFirst`**: its last slices are the normalized convolutions of
  the last slices of `F` with `c`, over the bases `S⁰⟨x⟩`.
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

/-! ### Base change of functions on `VF` -/

section BaseChangeConv

variable {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base)

theorem funBc_agr (f : S.Fun 1) (a : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value T (funBc S T hST f) a) (Setting.Fun.value S f a) := by
  rw [funBc_value]
  exact Agr.bc _ _

theorem funBc_mmFun : funBc S T hST (mmFun S) = mmFun T := by
  refine Setting.Fun.ext fun a => ?_
  rw [funBc_value]
  by_cases h : a 0 ∈ mmSet
  · rw [mmFun_value_mem a h, mmFun_value_mem a h, map_one]
  · rw [mmFun_value_not_mem a h, mmFun_value_not_mem a h, map_zero]

theorem funBc_inv {W : Set (VF M)} {f : S.Fun 1} (hf : Inv S W f) : Inv T W (funBc S T hST f) := by
  intro a a' h
  rw [funBc_value, funBc_value]
  exact (hf a a' h).mono _ _

include hST in
/-- The base of `S⁰⟨d⟩` lies in the base of `T⁰⟨d⟩`. -/
theorem ext0_mono (d : Fin 1 → VF M) : ((ext0 S d).C.base : Set M) ⊆ ((ext0 T d).C.base : Set M) :=
  reduce_extendVF_le S (ext0 T d) d (hST.trans (base_subset_ext0 T d)) (fun j => coord_mem_ext0 (S := T) d j)

/-- **Base change commutes with the normalized convolution.** -/
theorem funBc_starFun (c c' : S.Fun 1) :
    funBc S T hST (starFun S c c') = starFun T (funBc S T hST c) (funBc S T hST c') := by
  refine Setting.Fun.ext fun d => Agr.eq ?_
  rw [funBc_value, starFun, starFun, smul_value, smul_value, map_mul]
  set T1 := ext0 S d with hT1
  set T2 := ext0 T d with hT2
  have h12 : (T1.C.base : Set M) ⊆ (T2.C.base : Set M) := ext0_mono hST d
  -- the two convolutions at `d`
  have hS := pint_agr_slice (shearFun S (prodFun S c' c)) d
  have hT := pint_agr_slice (shearFun T (prodFun T (funBc S T hST c') (funBc S T hST c))) d
  have hint : Agr S.hc (Setting.Fun.integral T1 (Setting.Fun.slice S.reduce d (shearFun S (prodFun S c' c))))
      (Setting.Fun.integral T2 (Setting.Fun.slice T.reduce d (shearFun T (prodFun T (funBc S T hST c')
        (funBc S T hST c))))) := by
    refine integral_agr_of_le h12 _ _ (fun u => ?_)
    have e1 := slice_agr (shearFun S (prodFun S c' c)) d u
    have e2 := convIntegrand_value c c' d u
    have e3 := slice_agr (shearFun T (prodFun T (funBc S T hST c') (funBc S T hST c))) d u
    have e4 := convIntegrand_value (S := T) (funBc S T hST c) (funBc S T hST c') d u
    rw [funBc_value, funBc_value] at e4
    set Y := Bounded.adjoinPt (T2.C.base : Set M) u with hY
    have hBY : (T2.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hT0 : (T.C.base : Set M) ⊆ cl Y := (base_subset_ext0 T d).trans hBY
    have hS0 : (S.C.base : Set M) ⊆ cl Y := hST.trans hT0
    have hd : (d 0).val ∈ cl Y := hBY (coord_mem_ext0 (S := T) d 0)
    have hu : (u 0).val ∈ cl Y := subset_cl Y (coord_mem_adjoinPt u 0)
    have hdu : ((d - u) 0).val ∈ cl Y := vf_sub_mem_closure' hd hu
    have hA1 : Bounded.adjoinPt (T1.C.base : Set M) u ⊆ cl Y := fun b hb => subset_cl Y (adjoinPt_mono h12 u hb)
    have hA2 : Bounded.adjoinPt (T2.C.base : Set M) u ⊆ cl Y := subset_cl Y
    have hP1 : Bounded.adjoinPt (S.C.base : Set M) (pt2 d u) ⊆ cl Y := adjoinPt_sub_cl hS0 _ (pt2_closure hd hu)
    have hP2 : Bounded.adjoinPt (T.C.base : Set M) (pt2 d u) ⊆ cl Y := adjoinPt_sub_cl hT0 _ (pt2_closure hd hu)
    have hQ1 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (d - u) u) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (pt2_closure hdu hu)
    have hQ2 : Bounded.adjoinPt (T.C.base : Set M) (pt2 (d - u) u) ⊆ cl Y :=
      adjoinPt_sub_cl hT0 _ (pt2_closure hdu hu)
    refine agr_via Y hA1 hA2 (fun b hb => Or.inr hb) ?_
    rw [e1.bc_eq hA1 hP1, e2.bc_eq hP1 hQ1, e3.bc_eq hA2 hP2, e4.bc_eq hP2 hQ2]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
  -- the factors `𝐪`
  have hq : Agr S.hc (Bounded.baseChangeKRC S.hc G (adjoinPt_mono hST d) (toPt S d (qS S))) (toPt T d (qS T)) := by
    rw [show qS T = Bounded.baseChangeKRC S.hc G hST (qS S) from (baseChangeKRC_qD S.hc hST).symm, toPt, toPt]
    simp only [baseChangeKRC_baseChangeKRC]
    exact Agr.refl _
  refine hq.mul ?_
  have hS' := hS.mono_left (adjoinPt_mono hST d)
  refine (hS'.trans hint (fun b hb => ?_)).trans hT.symm (fun b hb => ?_)
  · exact Bounded.definable₁_of_mem (Or.inr (h12 hb))
  · exact (ext0_definable T d b hb).mono Set.subset_union_left

end BaseChangeConv

/-! ### The convolution in the first coordinate -/

section ConvFirst

variable {n : ℕ}

/-- The index of `d` in `VF^{(1 + n) + 1}`. -/
abbrev iD : Fin (1 + n + 1) := Fin.castAdd 1 (Fin.castAdd n 0)

/-- The index of `u` in `VF^{(1 + n) + 1}`. -/
abbrev iU : Fin (1 + n + 1) := Fin.natAdd (1 + n) 0

theorem iU_ne_iD : (iU : Fin (1 + n + 1)) ≠ iD := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
  omega

theorem unaryPt_D (d u : Fin 1 → VF M) (x : Fin n → VF M) :
    Bounded.unaryPt (iD (n := n)) iU (1 : VF M) 1 (Fin.append (Fin.append d x) u) =
      Fin.append (Fin.append (d - u) x) u := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · rw [Subsingleton.elim j 0]
      simp only [Bounded.unaryPt, Function.update_self, Fin.append_left, Fin.append_right]
      simp
    · have hne : (Fin.castAdd 1 (Fin.natAdd 1 j) : Fin (1 + n + 1)) ≠ iD := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
        omega
      simp only [Bounded.unaryPt]
      rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right]
  · have hne : (Fin.natAdd (1 + n) l : Fin (1 + n + 1)) ≠ iD := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
      omega
    simp only [Bounded.unaryPt]
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

variable (S : Setting M)

/-- The shear `(d, x, u) ↦ F(d - u, x, u)`. -/
def shearD (F : S.Fun (1 + n + 1)) : S.Fun (1 + n + 1) :=
  Setting.Fun.unary S iD iU iU_ne_iD 1 1 one_ne_zero S.one_mem_base S.one_mem_base F

/-- **The normalized convolution in the first coordinate**: `𝐪 ∫ F(d - u, x) c(u) du`. -/
def convFirst (c : S.Fun 1) (F : S.Fun (1 + n)) : S.Fun (1 + n) :=
  qS S • Setting.Fun.pint S (n := 1 + n) (m := 1) (shearD S (prodFun S F c))

variable {S}

theorem shearD_value (F : S.Fun (1 + n + 1)) (d u : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (shearD S F) (Fin.append (Fin.append d x) u))
      (Setting.Fun.value S F (Fin.append (Fin.append (d - u) x) u)) := by
  have h := Setting.Fun.unary_value (S := S) iD iU iU_ne_iD 1 1 one_ne_zero S.one_mem_base S.one_mem_base F
    (Fin.append (Fin.append d x) u)
  rw [unaryPt_D] at h
  exact h

theorem append_closure {Y : Set M} {p q : ℕ} {a : Fin p → VF M} {b : Fin q → VF M}
    (ha : ∀ i, (a i).val ∈ cl Y) (hb : ∀ i, (b i).val ∈ cl Y) : ∀ i, (Fin.append a b i).val ∈ cl Y := by
  intro i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [Fin.append_left]; exact ha l
  · rw [Fin.append_right]; exact hb l

/-- **The last slices of `convFirst c F`** are the normalized convolutions of the last slices of `F`
with `c`. -/
theorem lastSlice_convFirst (c : S.Fun 1) (F : S.Fun (1 + n)) (x : Fin n → VF M) :
    lastSlice S (convFirst S c F) x =
      starFun (ext0 S x) (funBc S (ext0 S x) (base_subset_ext0 S x) c) (lastSlice S F x) := by
  set T := ext0 S x with hT
  set c' := funBc S T (base_subset_ext0 S x) c with hc'
  set Fx := lastSlice S F x with hFx
  set H := shearD S (prodFun S F c) with hH
  refine lastSlice_eq_of_agr _ x _ (fun d => ?_)
  set T1 := ext0 T d with hT1
  set T2 := ext0 S (Fin.append d x) with hT2
  have hTT2 : (T.C.base : Set M) ⊆ (T2.C.base : Set M) := extendVF_mono_right S.reduce d x
  have hdT2 : ∀ j, (d j).val ∈ (T2.C.base : Set M) := fun j => adjoinPt_subset_ext0 S _
    (Or.inr ⟨Fin.castAdd n j, by simp [vfValues, Fin.append_left]⟩)
  have h12 : (T1.C.base : Set M) ⊆ (T2.C.base : Set M) := reduce_extendVF_le T T2 d hTT2 hdT2
  -- the two integrals
  have hint : Agr S.hc (Setting.Fun.integral T1 (Setting.Fun.slice (n := 1) (m := 1) T.reduce d
        (shearFun T (prodFun T Fx c'))))
      (Setting.Fun.integral T2 (Setting.Fun.slice (n := 1 + n) (m := 1) S.reduce (Fin.append d x) H)) := by
    refine integral_agr_of_le h12 _ _ (fun u => ?_)
    have e1 := slice_agr (S := T) (shearFun T (prodFun T Fx c')) d u
    have e2 := convIntegrand_value (S := T) c' Fx d u
    have e3 := lastSlice_value F x (d - u)
    have e4 := slice_agr (n := 1 + n) (m := 1) H (Fin.append d x) u
    have e5 := shearD_value (prodFun S F c) d u x
    rw [prodFun_value] at e5
    rw [hc', funBc_value] at e2
    set Y := Bounded.adjoinPt (T2.C.base : Set M) u with hY
    have hBY : (T2.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hT0 : (T.C.base : Set M) ⊆ cl Y := hTT2.trans hBY
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S x).trans hT0
    have hd : (d 0).val ∈ cl Y := hBY (hdT2 0)
    have hu : (u 0).val ∈ cl Y := subset_cl Y (coord_mem_adjoinPt u 0)
    have hdu : ((d - u) 0).val ∈ cl Y := vf_sub_mem_closure' hd hu
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => hT0 (coord_mem_ext0 (S := S) x i)
    have hd' : ∀ i, (d i).val ∈ cl Y := fin1_closure hd
    have hu' : ∀ i, (u i).val ∈ cl Y := fin1_closure hu
    have hdu' : ∀ i, ((d - u) i).val ∈ cl Y := fin1_closure hdu
    have hA1 : Bounded.adjoinPt (T1.C.base : Set M) u ⊆ cl Y := fun b hb => subset_cl Y (adjoinPt_mono h12 u hb)
    have hA2 : Bounded.adjoinPt (T2.C.base : Set M) u ⊆ cl Y := subset_cl Y
    have hP1 : Bounded.adjoinPt (T.C.base : Set M) (pt2 d u) ⊆ cl Y := adjoinPt_sub_cl hT0 _ (pt2_closure hd hu)
    have hP2 : Bounded.adjoinPt (T.C.base : Set M) (pt2 (d - u) u) ⊆ cl Y :=
      adjoinPt_sub_cl hT0 _ (pt2_closure hdu hu)
    have hP3 : Bounded.adjoinPt (T.C.base : Set M) (d - u) ⊆ cl Y := adjoinPt_sub_cl hT0 _ hdu'
    have hP4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - u) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdu' hx)
    have hP5 : Bounded.adjoinPt (S.C.base : Set M) u ⊆ cl Y := adjoinPt_sub_cl hS0 _ hu'
    have hP6 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) u) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd' hx) hu')
    have hP7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (d - u) x) u) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdu' hx) hu')
    refine agr_via Y hA1 hA2 (fun b hb => Or.inr hb) ?_
    rw [e1.bc_eq hA1 hP1, e2.bc_eq hP1 hP2, e4.bc_eq hA2 hP6, e5.bc_eq hP6 hP7]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e3.bc_eq _ hP4]
  -- the factors `𝐪` and the values
  have hL := pint_agr_slice (n := 1 + n) (m := 1) H (Fin.append d x)
  have hR := pint_agr_slice (S := T) (shearFun T (prodFun T Fx c')) d
  rw [convFirst, starFun, smul_value, smul_value]
  have hq : Agr S.hc (toPt S (Fin.append d x) (qS S)) (toPt T d (qS T)) := by
    rw [show qS T = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S x) (qS S) from
      (baseChangeKRC_qD S.hc (base_subset_ext0 S x)).symm, toPt, toPt, baseChangeKRC_baseChangeKRC]
    exact Agr.scalar _ _ _
  refine hq.mul ?_
  refine (hL.trans hint.symm (fun b hb => ?_)).trans hR.symm (fun b hb => ?_)
  · exact (ext0_definable S _ b hb).mono Set.subset_union_left
  · exact (ext0_definable T d b hb).mono Set.subset_union_right

end ConvFirst

end FourierSection3.Bdd
