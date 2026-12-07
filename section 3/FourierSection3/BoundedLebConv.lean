import FourierSection3.BoundedConvKCC

/-!
# Section 3 over `KRC^⋄`: the integral of a convolution, and Lemma 3.15 (averaging)

* `leb_convN`: `leb(F * G) = leb F * leb G` for representatives on `VF^{1+n}`: integrating out the
  `x`-coordinates of a convolution on `VF^{1+n}` gives the convolution on `VF` of the partial integrals.
  Through `G((d, x) - (u, y)) F(u, y)` on four blocks: exchange of the inner blocks, a translation
  `x ↦ x + y` in the slice (`pint_xi_x`) and a product with a function constant in `y` (`pint_ups_y`).
* **`integralIFn_convIFn`**: `∫ (f * g) = ∫ f ∫ g` in `KCC^⋄`.
* **Lemma 3.15** (`lemma_3_15`), for open polydiscs `∏ 𝔬(0, v(eᵢ))` with `eᵢ ∈ VF(S)`: with the box
  `𝟙_𝔐(d) 𝟙_{∏ 𝔬(0, v(eᵢ))}(x)` (`boxIFn`, the function `𝟙_{∏ 𝔬(0, v(eᵢ))}` with values in `KCC^⋄`),
  `∫ f = (∏ 𝐨_{v(eᵢ)})⁻¹ ∫ (f * box)`, where `(f * box)(x) = ∫_{y ∈ ∏ 𝔬(xᵢ, v(eᵢ))} f(y)`
  (`(∏ 𝐨_{v(eᵢ)})⁻¹ = ∏ 𝐜_{-v(eᵢ)}`, `oProd_mul_cProd`). Radii that are not values of points of the base,
  and non-constant radii (reduced to constant ones by Lemma 3.2 in the earlier version of the paper), are deferred.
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

section LebConv

variable {S : Setting M} {n : ℕ}

/-- The index of `d` in `VF^{1 + (1 + n)}`. -/
abbrev iD1 : Fin (1 + (1 + n)) := Fin.castAdd (1 + n) 0
/-- The index of `u` in `VF^{1 + (1 + n)}`. -/
abbrev iU1 : Fin (1 + (1 + n)) := Fin.natAdd 1 (Fin.castAdd n 0)

theorem iU1_ne_iD1 : (iU1 : Fin (1 + (1 + n))) ≠ iD1 := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd, Fin.val_zero] at h'
  omega

theorem unaryPt_D1 (d u : Fin 1 → VF M) (y : Fin n → VF M) :
    Bounded.unaryPt (iD1 (n := n)) iU1 (1 : VF M) 1 (Fin.append d (Fin.append u y)) =
      Fin.append (d - u) (Fin.append u y) := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · rw [Subsingleton.elim l 0]
    simp only [Bounded.unaryPt, Function.update_self, Fin.append_left, Fin.append_right]
    simp
  · have hne : (Fin.natAdd 1 l : Fin (1 + (1 + n))) ≠ iD1 := by
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.coe_natAdd, Fin.coe_castAdd, Fin.val_zero] at h'
      omega
    simp only [Bounded.unaryPt]
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

variable (S) in
/-- `Υ(d, u, y) = (leb G)(d - u) F(u, y)`. -/
def upsF (F G' : S.Fun (1 + n)) : S.Fun (1 + (1 + n)) :=
  Setting.Fun.unary S iD1 iU1 iU1_ne_iD1 1 1 one_ne_zero S.one_mem_base S.one_mem_base (prodFun S (leb G') F)

theorem upsF_value (F G' : S.Fun (1 + n)) (d u : Fin 1 → VF M) (y : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (upsF S F G') (Fin.append d (Fin.append u y)))
      (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (d - u) (Fin.append u y)) (Setting.Fun.value S (leb G') (d - u)) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (d - u) (Fin.append u y))
          (Setting.Fun.value S F (Fin.append u y))) := by
  have h := Setting.Fun.unary_value (S := S) iD1 iU1 iU1_ne_iD1 1 1 one_ne_zero S.one_mem_base S.one_mem_base
    (prodFun S (leb G') F) (Fin.append d (Fin.append u y))
  rw [unaryPt_D1, prodFun_value] at h
  exact h

variable (S) in
/-- `Ξ(d, x, u, y) = G((d, x) - (u, y)) F(u, y)` on `VF^{1 + (n + (1 + n))}`. -/
abbrev xi1 (F G' : S.Fun (1 + n)) : S.Fun (1 + (n + (1 + n))) :=
  reindexFun S (finCongr (Nat.add_assoc 1 n (1 + n))) (shearN S (prodFun S G' F))

variable (S) in
/-- `Ξ` with the inner blocks exchanged: `(d, (u, y), x)`. -/
abbrev xi2 (F G' : S.Fun (1 + n)) : S.Fun (1 + ((1 + n) + n)) :=
  reindexFun S (swapInG 1 (1 + n) n) (xi1 S F G')

/-! ### Integrating out `x` -/

theorem pint_xi_x (F G' : S.Fun (1 + n)) :
    Setting.Fun.pint S (n := 1 + (1 + n)) (m := n)
        (reindexFun S (finCongr (Nat.add_assoc 1 (1 + n) n).symm) (xi2 S F G')) = upsF S F G' := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, q, rfl⟩ := exists_append p
  obtain ⟨u, y, rfl⟩ := exists_append q
  refine Agr.eq ?_
  set P := Fin.append d (Fin.append u y) with hP
  set T := ext0 S P with hT
  set T' := ext0 S (d - u) with hT'd
  have hBT : (S.C.base : Set M) ⊆ (T.C.base : Set M) := base_subset_ext0 S _
  have hPT : ∀ i, (P i).val ∈ (T.C.base : Set M) := coord_mem_ext0 _
  have hdT : ∀ i, (d i).val ∈ (T.C.base : Set M) := fun i => by simpa only [hP, Fin.append_left] using hPT (Fin.castAdd (1 + n) i)
  have huyT : ∀ i, ((Fin.append u y) i).val ∈ (T.C.base : Set M) := fun i => by
    simpa only [hP, Fin.append_right] using hPT (Fin.natAdd 1 i)
  have huT : ∀ i, (u i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_left] using huyT (Fin.castAdd n i)
  have hyT : ∀ i, (y i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_right] using huyT (Fin.natAdd 1 i)
  have hsubT : ∀ i, ((d - u) i).val ∈ (T.C.base : Set M) := fun i =>
    (Substructure.closure_le.mpr (subset_refl _) : Substructure.closure LRV (T.C.base : Set M) ≤ _)
      (vf_sub_mem_closure' (mem_closure_of_mem (hdT i)) (mem_closure_of_mem (huT i)))
  have hT'T : (T'.C.base : Set M) ⊆ (T.C.base : Set M) := extendVF_mono_mem S.reduce (d - u) P hsubT
  have huyB : Bounded.adjoinPt (S.C.base : Set M) (Fin.append u y) ⊆ (T.C.base : Set M) := adjoinPt_sub_base hBT _ huyT
  set cc : KR T := Bounded.baseChangeKRC S.hc G huyB (Setting.Fun.value S F (Fin.append u y)) with hcc
  have hslice : Setting.Fun.slice S.reduce P
        (reindexFun S (finCongr (Nat.add_assoc 1 (1 + n) n).symm) (xi2 S F G')) =
      cc • Setting.Fun.translate T y hyT (funBc T' T hT'T (Setting.Fun.slice (n := 1) (m := n) S.reduce (d - u) G')) := by
    refine slice_eq_of_agr _ _ _ (fun x => ?_)
    have e0 := reindexFun_value (finCongr (Nat.add_assoc 1 (1 + n) n).symm) (xi2 S F G') (Fin.append P x)
    rw [hP, append_assoc_gen'] at e0
    have e0' := reindexFun_value (swapInG 1 (1 + n) n) (xi1 S F G') (Fin.append d (Fin.append (Fin.append u y) x))
    rw [append_swapInG_gen, append_swapG] at e0'
    have e0'' := reindexFun_value (finCongr (Nat.add_assoc 1 n (1 + n))) (shearN S (prodFun S G' F))
      (Fin.append d (Fin.append x (Fin.append u y)))
    rw [append_assoc_gen] at e0''
    have e1 := convN_integrand F G' (Fin.append d x) (Fin.append u y)
    rw [append_sub_append] at e1
    rw [smul_value]
    have e4 : Agr S.hc (Setting.Fun.value T (Setting.Fun.translate T y hyT
        (funBc T' T hT'T (Setting.Fun.slice (n := 1) (m := n) S.reduce (d - u) G'))) x)
        (Setting.Fun.value T (funBc T' T hT'T (Setting.Fun.slice (n := 1) (m := n) S.reduce (d - u) G')) (x - y)) :=
      Setting.Fun.translate_value (S := T) _ hyT _ x
    rw [funBc_value] at e4
    have e5 := slice_agr (n := 1) (m := n) G' (d - u) (x - y)
    set Y := Bounded.adjoinPt (T.C.base : Set M) x with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => hBY (hdT i)
    have hu : ∀ i, (u i).val ∈ cl Y := fun i => hBY (huT i)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => hBY (hyT i)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt x i)
    have hB : (S.C.base : Set M) ⊆ cl Y := hBT.trans hBY
    have huy := append_closure hu hy
    have hS0 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d (Fin.append u y)) x) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure hd huy) hx)
    have hS0' : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append (Fin.append u y) x)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure hd (append_closure huy hx))
    have hS0'' : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x (Fin.append u y))) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure hd (append_closure hx huy))
    have hSK : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) (Fin.append u y)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure hd hx) huy)
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (d - u) (x - y)) (Fin.append u y)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure (sub_mem_cl hd hu) (sub_mem_cl hx hy)) huy)
    have hS4 : Bounded.adjoinPt (T.C.base : Set M) x ⊆ cl Y := subset_cl Y
    have hS5 : Bounded.adjoinPt (T.C.base : Set M) (x - y) ⊆ cl Y := adjoinPt_sub_cl hBY _ (sub_mem_cl hx hy)
    have hS7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - u) (x - y)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (sub_mem_cl hd hu) (sub_mem_cl hx hy))
    refine agr_via Y hS0 hS4 (fun b hb => Or.inr hb) ?_
    rw [e0.bc_eq hS0 hS0', e0'.bc_eq hS0' hS0'', e0''.bc_eq hS0'' hSK, e1.bc_eq hSK hS1, hcc, toPt]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e4.bc_eq hS4 hS5]
    try simp only [baseChangeKRC_baseChangeKRC]
    rw [e5.bc_eq _ hS7]
    try simp only [baseChangeKRC_baseChangeKRC]
    rw [mul_comm]
    congr 1
    exact (baseChangeKRC_baseChangeKRC S.hc G huyB _ _).symm
  have h1 := pint_agr_slice (reindexFun S (finCongr (Nat.add_assoc 1 (1 + n) n).symm) (xi2 S F G')) P
  have h2 : Agr S.hc (Setting.Fun.value S (leb G') (d - u)) _ := pint_agr_slice (n := 1) (m := n) G' (d - u)
  have h3 := upsF_value F G' d u y
  rw [hslice, integral_smul, Setting.Fun.integral_translate, funBc_integral] at h1
  have hPB : Bounded.adjoinPt (S.C.base : Set M) P ⊆ (T.C.base : Set M) := adjoinPt_subset_ext0 S _
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - u) (Fin.append u y)) ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (fun i => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [Fin.append_left]; exact hsubT l
      · rw [Fin.append_right]; exact huyT l)
  refine agr_of_bc_eq hPB hPB (fun b hb => (ext0_definable S _ b hb).mono Set.subset_union_left) ?_
  rw [h1.bc_eq hPB subset_rfl, baseChangeKRC_refl, h3.bc_eq hPB hP2]
  simp only [map_mul, baseChangeKRC_baseChangeKRC]
  rw [h2.bc_eq _ hT'T, hcc, mul_comm]

/-! ### Integrating out `y` -/

theorem pint_ups_y (F G' : S.Fun (1 + n)) :
    Setting.Fun.pint S (n := 1 + 1) (m := n) (reindexFun S (finCongr (Nat.add_assoc 1 1 n).symm) (upsF S F G')) =
      shearFun S (prodFun S (leb G') (leb F)) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, u, rfl⟩ := exists_append p
  refine Agr.eq ?_
  set T := ext0 S (Fin.append d u) with hT
  set Tu := ext0 S u with hTud
  have hTu : (Tu.C.base : Set M) ⊆ (T.C.base : Set M) := extendVF_mono_right S.reduce d u
  have hBT : (S.C.base : Set M) ⊆ (T.C.base : Set M) := base_subset_ext0 S _
  have hduT : ∀ i, ((Fin.append d u) i).val ∈ (T.C.base : Set M) := coord_mem_ext0 _
  have hdT : ∀ i, (d i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_left] using hduT (Fin.castAdd 1 i)
  have huT : ∀ i, (u i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_right] using hduT (Fin.natAdd 1 i)
  have hsubT : ∀ i, ((d - u) i).val ∈ (T.C.base : Set M) := fun i =>
    (Substructure.closure_le.mpr (subset_refl _) : Substructure.closure LRV (T.C.base : Set M) ≤ _)
      (vf_sub_mem_closure' (mem_closure_of_mem (hdT i)) (mem_closure_of_mem (huT i)))
  have hduB : Bounded.adjoinPt (S.C.base : Set M) (d - u) ⊆ (T.C.base : Set M) := adjoinPt_sub_base hBT _ hsubT
  set cc : KR T := Bounded.baseChangeKRC S.hc G hduB (Setting.Fun.value S (leb G') (d - u)) with hcc
  have hslice : Setting.Fun.slice S.reduce (Fin.append d u)
        (reindexFun S (finCongr (Nat.add_assoc 1 1 n).symm) (upsF S F G')) =
      cc • funBc Tu T hTu (Setting.Fun.slice (n := 1) (m := n) S.reduce u F) := by
    refine slice_eq_of_agr _ _ _ (fun y => ?_)
    have e0 := reindexFun_value (finCongr (Nat.add_assoc 1 1 n).symm) (upsF S F G') (Fin.append (Fin.append d u) y)
    rw [append_assoc_gen'] at e0
    have e1 := upsF_value F G' d u y
    have e2 := slice_agr (n := 1) (m := n) F u y
    rw [smul_value, funBc_value]
    set Y := Bounded.adjoinPt (T.C.base : Set M) y with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => hBY (hdT i)
    have hu : ∀ i, (u i).val ∈ cl Y := fun i => hBY (huT i)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt y i)
    have hB : (S.C.base : Set M) ⊆ cl Y := hBT.trans hBY
    have hS0 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d u) y) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure hd hu) hy)
    have hS0' : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append u y)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure hd (append_closure hu hy))
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - u) (Fin.append u y)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (sub_mem_cl hd hu) (append_closure hu hy))
    have hS3 : Bounded.adjoinPt (T.C.base : Set M) y ⊆ cl Y := subset_cl Y
    have hS5 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append u y) ⊆ cl Y := adjoinPt_sub_cl hB _ (append_closure hu hy)
    refine agr_via Y hS0 hS3 (fun b hb => Or.inr hb) ?_
    rw [e0.bc_eq hS0 hS0', e1.bc_eq hS0' hS1, hcc, toPt]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e2.bc_eq _ hS5]
    try simp only [baseChangeKRC_baseChangeKRC]
    congr 1
    exact (baseChangeKRC_baseChangeKRC S.hc G hduB _ _).symm
  have h1 := pint_agr_slice (reindexFun S (finCongr (Nat.add_assoc 1 1 n).symm) (upsF S F G')) (Fin.append d u)
  have h2 : Agr S.hc (Setting.Fun.value S (leb F) u) _ := pint_agr_slice (n := 1) (m := n) F u
  have h3 := convIntegrand_value (leb F) (leb G') d u
  rw [hslice, integral_smul, funBc_integral] at h1
  have hP : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d u) ⊆ (T.C.base : Set M) := adjoinPt_subset_ext0 S _
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (d - u) u) ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (fun i => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · show ((Fin.append (d - u) u) (Fin.castAdd 1 l)).val ∈ _
        rw [Fin.append_left]; exact hsubT l
      · show ((Fin.append (d - u) u) (Fin.natAdd 1 l)).val ∈ _
        rw [Fin.append_right]; exact huT l)
  refine agr_of_bc_eq hP hP (fun b hb => (ext0_definable S _ b hb).mono Set.subset_union_left) ?_
  rw [h1.bc_eq hP subset_rfl, baseChangeKRC_refl, h3.bc_eq hP hP2]
  simp only [map_mul, baseChangeKRC_baseChangeKRC]
  rw [h2.bc_eq _ hTu, hcc]

/-! ### `leb (F * G) = leb F * leb G` -/

/-- **Integrating out `x` in a convolution on `VF^{1+n}`** gives the convolution on `VF` of the partial
integrals. -/
theorem leb_convN (F G' : S.Fun (1 + n)) : leb (convN S F G') = convFun S (leb F) (leb G') := by
  have hX : reindexFun S (finCongr (Nat.add_assoc 1 n (1 + n)).symm) (xi1 S F G') = shearN S (prodFun S G' F) :=
    reindexFun_reindexFun _ _ (fun i => Fin.ext rfl) _
  calc leb (convN S F G')
      = Setting.Fun.pint S (n := 1) (m := n) (Setting.Fun.pint S (n := 1 + n) (m := 1 + n)
          (shearN S (prodFun S G' F))) := rfl
    _ = Setting.Fun.pint S (n := 1) (m := n) (Setting.Fun.pint S (n := 1 + n) (m := 1 + n)
          (reindexFun S (finCongr (Nat.add_assoc 1 n (1 + n)).symm) (xi1 S F G'))) := by rw [hX]
    _ = Setting.Fun.pint S (n := 1) (m := n + (1 + n)) (xi1 S F G') := pint_pint_gen _
    _ = Setting.Fun.pint S (n := 1) (m := (1 + n) + n) (xi2 S F G') := (pint_inner_swapG _).symm
    _ = Setting.Fun.pint S (n := 1) (m := 1 + n) (Setting.Fun.pint S (n := 1 + (1 + n)) (m := n)
          (reindexFun S (finCongr (Nat.add_assoc 1 (1 + n) n).symm) (xi2 S F G'))) := (pint_pint_gen _).symm
    _ = Setting.Fun.pint S (n := 1) (m := 1 + n) (upsF S F G') := by rw [pint_xi_x]
    _ = Setting.Fun.pint S (n := 1) (m := 1) (Setting.Fun.pint S (n := 1 + 1) (m := n)
          (reindexFun S (finCongr (Nat.add_assoc 1 1 n).symm) (upsF S F G'))) := (pint_pint_gen _).symm
    _ = Setting.Fun.pint S (n := 1) (m := 1) (shearFun S (prodFun S (leb G') (leb F))) := by rw [pint_ups_y]
    _ = convFun S (leb F) (leb G') := rfl

theorem leb_ifnConv (F G' : S.Fun (1 + n)) : leb (ifnConv S F G') = starFun S (leb F) (leb G') := by
  rw [ifnConv, leb_smul, leb_convN]
  rfl

/-- **The integral of a convolution is the product of the integrals**: `∫ (f * g) = ∫ f ∫ g`. -/
theorem integralIFn_convIFn (f g : IFn S n) :
    integralIFn S n (convIFn S n f g) = integralIFn S n f * integralIFn S n g := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  rw [convIFn_mk, integralIFn_mk, integralIFn_mk, integralIFn_mk, ← map_mul]
  exact congrArg _ (Subtype.ext (leb_ifnConv F.1 G'.1))

end LebConv

/-! ### Lemma 3.15 -/

section Averaging

variable {S : Setting M} {n : ℕ}

theorem zero_mem_ooSet : (0 : VF M) ∈ ooSet := mmSet_subset_ooSet zero_mem_mmSet

variable (S) in
/-- The data of the box `𝟙_𝔐(d) 𝟙_{∏ 𝔬(0, v(eᵢ))}(x)`. -/
def boxData (e : Fin n → VF M) (he : ∀ i, e i ≠ 0) (heS : ∀ i, (e i).val ∈ (S.C.base : Set M)) : CharData S n where
  a := 0
  b := 0
  e := e
  he := he
  ha _ := S.zero_mem_base
  hb _ := S.zero_mem_base
  heT := heS

variable (S) in
/-- **The box** `𝟙_{∏ 𝔬(0, v(eᵢ))}` as an integrable function with values in `KCC^⋄`; convolution with it
averages over the polydiscs `∏ 𝔬(xᵢ, v(eᵢ))`. -/
def boxIFn (e : Fin n → VF M) (he : ∀ i, e i ≠ 0) (heS : ∀ i, (e i).val ∈ (S.C.base : Set M)) : IFn S n :=
  charNIFn (boxData S e he heS) 0 S.zero_mem_base

variable (S) in
/-- `∏ 𝐜_{-v(eᵢ)}`, the inverse of the volume `∏ 𝐨_{v(eᵢ)}` of the box. -/
def cProd (e : Fin n → VF M) (he : ∀ i, e i ≠ 0) (heS : ∀ i, (e i).val ∈ (S.C.base : Set M)) : KR S :=
  ∏ i, Bounded.toKRC S.hc G _ (Bounded.cD S.hc G (hγi S (e i) (he i) (heS i)))

theorem oProd_mul_cProd (e : Fin n → VF M) (he : ∀ i, e i ≠ 0) (heS : ∀ i, (e i).val ∈ (S.C.base : Set M)) :
    oProd (boxData S e he heS) * cProd S e he heS = 1 := by
  rw [oProd, cProd, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => oD_mul_cD_inv S (e i) (he i) (heS i))

/-- **The integral of the box** is its volume `∏ 𝐨_{v(eᵢ)}`. -/
theorem integral_boxIFn (e : Fin n → VF M) (he : ∀ i, e i ≠ 0) (heS : ∀ i, (e i).val ∈ (S.C.base : Set M)) :
    integralIFn S n (boxIFn S e he heS) = toKCC S (oProd (boxData S e he heS)) := by
  rw [boxIFn, lemma_3_14_N_inside_KCC _ _ _ (fun i => by
    show (0 : VF M) * e i ∈ ooSet
    rw [zero_mul]; exact zero_mem_ooSet)]
  have h0 : (0 : VF M) + ∑ i, (boxData S e he heS).a i * (boxData S e he heS).b i = 0 := by simp [boxData]
  rw [kccExp_congr _ h0, kccExp_zero, mul_one]

/-- **Lemma 3.15 (averaging)** for open polydiscs `∏ 𝔬(xᵢ, v(eᵢ))` with `eᵢ ∈ VF(S)`:
`∫ f = (∏ 𝐨_{v(eᵢ)})⁻¹ ∫_x ∫_{y ∈ ∏ 𝔬(xᵢ, v(eᵢ))} f(y)`, the inner integral being `(f * box)(x)`. -/
theorem lemma_3_15 (f : IFn S n) (e : Fin n → VF M) (he : ∀ i, e i ≠ 0)
    (heS : ∀ i, (e i).val ∈ (S.C.base : Set M)) :
    integralIFn S n f = toKCC S (cProd S e he heS) * integralIFn S n (convIFn S n f (boxIFn S e he heS)) := by
  rw [integralIFn_convIFn, integral_boxIFn, mul_left_comm, ← map_mul, mul_comm (cProd S e he heS),
    oProd_mul_cProd, map_one, mul_one]

end Averaging

end FourierSection3.Bdd
