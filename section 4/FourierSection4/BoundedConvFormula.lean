import FourierSection4.BoundedExpSlice

/-!
# Section 4 over `KRC^⋄`: the convolution formula at a point of the base (Proposition 4.4)

* `twist_convN`: `(f * g) exp_b = (f exp_b) * (g exp_b)` exactly on representatives: at `w = (d, a)` the
  integrand of the right side, `v = (u, y) ↦ G(d - u - χ_b(a - y), a - y) F(u - χ_b(y), y)`, is the twist
  of the integrand of the left side at `(d - χ_b(a), a)`; the twist has Jacobian `1`.
* **`fourierAt_convIFn`**: `(f * g)^(b) = f̂(b) ĝ(b)` (Proposition 4.4), from `twist_convN` and
  `∫ (f * g) = ∫ f ∫ g` (Section 3's `integralIFn_convIFn`).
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

section ConvFormula

variable {S : Setting M} {n : ℕ} (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S.C.base : Set M))

theorem chi_mem_cl {Y : Set M} (hB : (S.C.base : Set M) ⊆ cl Y) (hb : ∀ i, (b i).val ∈ (S.C.base : Set M))
    {x : Fin n → VF M} (hx : ∀ i, (x i).val ∈ cl Y) : (∑ i, b i * x i).val ∈ cl Y :=
  vf_sum_mem_closure Finset.univ (fun i => b i * x i) (hB S.zero_mem_base)
    (fun i _ => Bounded.vf_mul_mem_closure (hB (hb i)) (hx i))

include hb in
/-- **`(f * g) exp_b = (f exp_b) * (g exp_b)`** on representatives. -/
theorem twist_convN (F G' : S.Fun (1 + n)) :
    twist S b hb (convN S F G') = convN S (twist S b hb F) (twist S b hb G') := by
  refine Setting.Fun.ext fun w => Agr.eq ?_
  obtain ⟨d, a, rfl⟩ := exists_append w
  set p : Fin (1 + n) → VF M := Fin.append (cst (d 0 - ∑ i, b i * a i)) a with hp
  set Tp := ext0 S p with hTp
  set Tw := ext0 S (Fin.append d a) with hTw
  have hdw : ∀ i, (d i).val ∈ (Tw.C.base : Set M) := fun i => by
    have := coord_mem_ext0 (S := S) (Fin.append d a) (Fin.castAdd n i); rwa [Fin.append_left] at this
  have haw : ∀ i, (a i).val ∈ (Tw.C.base : Set M) := fun i => by
    have := coord_mem_ext0 (S := S) (Fin.append d a) (Fin.natAdd 1 i); rwa [Fin.append_right] at this
  have hbT : ∀ i, (b i).val ∈ (Tw.C.base : Set M) := fun i => base_subset_ext0 S _ (hb i)
  have hpw : ∀ i, (p i).val ∈ (Tw.C.base : Set M) := by
    have hc : (d 0 - ∑ i, b i * a i).val ∈ (Tw.C.base : Set M) := base_closed (vf_sub_mem_closure'
      (mem_closure_of_mem (hdw 0)) (chi_mem_cl b (fun c hc => mem_closure_of_mem hc) hbT
        (fun i => mem_closure_of_mem (haw i))))
    intro i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · rw [hp, Fin.append_left]; exact hc
    · rw [hp, Fin.append_right]; exact haw l
  have hTpw : (Tp.C.base : Set M) ⊆ Tw.C.base := reduce_extendVF_le S Tw p (base_subset_ext0 S _) hpw
  set hpS := Setting.Fun.slice S.reduce p (shearN S (prodFun S G' F)) with hhpS
  set hwS := Setting.Fun.slice S.reduce (Fin.append d a)
    (shearN S (prodFun S (twist S b hb G') (twist S b hb F))) with hhwS
  -- the two slices
  have hsl : hwS = twist Tw b hbT (funBc Tp Tw hTpw hpS) := by
    refine Setting.Fun.ext fun v => Agr.eq ?_
    obtain ⟨u, y, rfl⟩ := exists_append v
    set q : Fin (1 + n) → VF M := Fin.append (cst (u 0 - ∑ i, b i * y i)) y with hq
    have e1 := slice_agr (shearN S (prodFun S (twist S b hb G') (twist S b hb F))) (Fin.append d a)
      (Fin.append u y)
    have e2 := convN_integrand (twist S b hb F) (twist S b hb G') (Fin.append d a) (Fin.append u y)
    rw [append_sub_append] at e2
    have e3 := twist_value b hb G' (d - u) (a - y)
    have e4 := twist_value b hb F u y
    have e5 := twist_value b hbT (funBc Tp Tw hTpw hpS) u y
    rw [funBc_value] at e5
    have e6 := slice_agr (shearN S (prodFun S G' F)) p q
    have e7 := convN_integrand F G' p q
    have hpq : p - q = Fin.append (cst ((d - u) 0 - ∑ i, b i * (a - y) i)) (a - y) := by
      rw [hp, hq, append_sub_append]
      congr 1
      funext j
      simp only [cst, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hpq] at e7
    set Y := Bounded.adjoinPt (Tw.C.base : Set M) (Fin.append u y) with hY
    have hBY : (Tw.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
    have hpY : (Tp.C.base : Set M) ⊆ cl Y := hTpw.trans hBY
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => hBY (hdw i)
    have ha : ∀ i, (a i).val ∈ cl Y := fun i => hBY (haw i)
    have huy : ∀ i, ((Fin.append u y) i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt _ i)
    have hu : ∀ i, (u i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using huy (Fin.castAdd n i)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using huy (Fin.natAdd 1 i)
    have hdu := sub_mem_cl hd hu
    have hay := sub_mem_cl ha hy
    have hq0 : ∀ i, (q i).val ∈ cl Y := append_closure (fin1_closure (vf_sub_mem_closure' (hu 0)
      (chi_mem_cl b hS0 hb hy))) hy
    have hpY' : ∀ i, (p i).val ∈ cl Y := fun i => hBY (hpw i)
    have hr0 : ∀ i, ((Fin.append (cst ((d - u) 0 - ∑ i, b i * (a - y) i)) (a - y)) i).val ∈ cl Y :=
      append_closure (fin1_closure (vf_sub_mem_closure' (hdu 0) (chi_mem_cl b hS0 hb hay))) hay
    have hA1 : Bounded.adjoinPt (Tw.C.base : Set M) (Fin.append u y) ⊆ cl Y := subset_cl Y
    have hA2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d a) (Fin.append u y)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd ha) huy)
    have hA3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - u) (a - y)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdu hay)
    have hA4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append u y) ⊆ cl Y := adjoinPt_sub_cl hS0 _ huy
    have hA5 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst ((d - u) 0 - ∑ i, b i * (a - y) i)) (a - y))
        ⊆ cl Y := adjoinPt_sub_cl hS0 _ hr0
    have hA6 : Bounded.adjoinPt (S.C.base : Set M) q ⊆ cl Y := adjoinPt_sub_cl hS0 _ hq0
    have hA7 : Bounded.adjoinPt (Tp.C.base : Set M) q ⊆ cl Y := adjoinPt_sub_cl hpY _ hq0
    have hA8 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append p q) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hpY' hq0)
    have hA9 : Bounded.adjoinPt (Tw.C.base : Set M) q ⊆ cl Y := adjoinPt_sub_cl hBY _ hq0
    refine agr_via Y hA1 hA1 (fun c hc => Or.inl hc) ?_
    rw [e1.bc_eq hA1 hA2, e2.bc_eq hA2 (adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdu hay) huy)),
      e5.bc_eq hA1 hA9]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e3.bc_eq _ hA5, e4.bc_eq _ hA6, e6.bc_eq hA7 hA8, e7.bc_eq hA8 (adjoinPt_sub_cl hS0 _
      (append_closure hr0 hq0))]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rfl
  -- the two values
  have e1 := twist_value b hb (convN S F G') d a
  have e2 := pint_agr_slice (n := 1 + n) (m := 1 + n) (shearN S (prodFun S G' F)) p
  have e3 := pint_agr_slice (n := 1 + n) (m := 1 + n)
    (shearN S (prodFun S (twist S b hb G') (twist S b hb F))) (Fin.append d a)
  have hint : Setting.Fun.integral Tw hwS = Bounded.baseChangeKRC S.hc G hTpw (Setting.Fun.integral Tp hpS) := by
    rw [hsl, twist_integral, funBc_integral]
  have hmid : Agr S.hc (Setting.Fun.integral Tp hpS) (Setting.Fun.integral Tw hwS) := by
    rw [hint]; exact (Agr.bc _ _).symm
  refine ((e1.trans e2 (fun c hc => (twist_params b hb d a c hc).mono Set.subset_union_left)).trans hmid
    (fun c hc => ?_)).trans e3.symm (fun c hc => (ext0_definable S _ c hc).mono Set.subset_union_right)
  refine ((ext0_definable S p c hc).mono (fun c' hc' => ?_))
  rcases hc' with hc' | ⟨i, rfl⟩
  · exact Or.inl (Or.inl hc')
  · exact Or.inr (hpw i)

include hb in
theorem twist_ifnConv (F G' : S.Fun (1 + n)) :
    twist S b hb (ifnConv S F G') = ifnConv S (twist S b hb F) (twist S b hb G') := by
  rw [ifnConv, ifnConv, twist_smul, twist_convN]

/-- **Proposition 4.4 (convolution formula)** at a point of the base: `(f * g)^(b) = f̂(b) ĝ(b)`. -/
theorem fourierAt_convIFn (f g : IFn S n) :
    fourierAt S b hb (convIFn S n f g) = fourierAt S b hb f * fourierAt S b hb g := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  have e : twistIFn S b hb (convIFn S n (Submodule.Quotient.mk F) (Submodule.Quotient.mk G')) =
      convIFn S n (twistIFn S b hb (Submodule.Quotient.mk F)) (twistIFn S b hb (Submodule.Quotient.mk G')) := by
    rw [convIFn_mk, twistIFn_mk, twistIFn_mk, twistIFn_mk, convIFn_mk]
    exact congrArg _ (Subtype.ext (twist_ifnConv b hb F.1 G'.1))
  rw [fourierAt, LinearMap.comp_apply, e, integralIFn_convIFn]
  rfl

end ConvFormula

end FourierSection4.Bdd
