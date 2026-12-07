import FourierSection3.BoundedConvSubgroup

/-!
# Section 3 over `KRC^⋄`: comparison through the fibres of a coordinate projection

Lemma 3.2 of the earlier version of the paper compared integrals through the fibres of a definable map
`φ : A → VFᵐ × Γˡ`; the revised paper has an unnumbered paragraph and a remark after Proposition 3.11 instead. In the
bounded setting a function can only be restricted to clopen pieces, and integrals over arbitrary definable
sets are not available, so the statement is written for the fibration of `VF^{n₁+n₂}` by the projection to
the first `n₁` coordinates, whose fibres are the clopen `{x₁} × VF^{n₂}`:

* `fibreRep F x₁`: the function `(d, y) ↦ F(d, x₁, y)` on `VF^{1+n₂}` over `S⁰⟨x₁⟩` (`fibreRep_value`), a
  representative of a function on the fibre with values in `KCC^⋄` (`fibreIRep`);
* `lastSlice_innerFun`: the last slice at `x₁` of the inner integral is `leb` of the fibre;
* **`lemma_3_2`**: if `∫_{fibre at x₁} f = ∫_{fibre at x₁} g` in `KCC^⋄` over `S⁰⟨x₁⟩` for every `x₁`, then
  `∫ f = ∫ g`.

The `Γ`-parameters of the paper (fibres `φ⁻¹(a, γ)`) are not covered: like radii outside `Λ`, they are
not treated here.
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

section Lemma32

variable {S : Setting M} {n₁ n₂ : ℕ}

/-- The move of `x₁` to the front: `(x₁, (d, y)) ↦ (d, (x₁, y))`. -/
def frontEquiv (n₁ n₂ : ℕ) : Fin (1 + (n₁ + n₂)) ≃ Fin (n₁ + (1 + n₂)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc (Fin 1) (Fin n₁) (Fin n₂)).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm (Fin 1) (Fin n₁)) (Equiv.refl (Fin n₂))).trans
        ((Equiv.sumAssoc (Fin n₁) (Fin 1) (Fin n₂)).trans
          ((Equiv.sumCongr (Equiv.refl (Fin n₁)) finSumFinEquiv).trans finSumFinEquiv)))))

theorem append_frontEquiv {α : Type*} (x₁ : Fin n₁ → α) (d : Fin 1 → α) (y : Fin n₂ → α) :
    Fin.append x₁ (Fin.append d y) ∘ frontEquiv n₁ n₂ = Fin.append d (Fin.append x₁ y) := by
  funext p
  refine Fin.addCases (fun i => ?_) (fun q => Fin.addCases (fun j => ?_) (fun j => ?_) q) p
  · simp only [Function.comp_apply, frontEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, Equiv.sumAssoc_symm_apply_inl, Equiv.sumComm_apply,
      Sum.swap_inl, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]
  · simp only [Function.comp_apply, frontEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply,
      Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumComm_apply, Sum.swap_inr, Equiv.sumAssoc_apply_inl_inl,
      finSumFinEquiv_apply_left, Fin.append_left, Fin.append_right]
  · simp only [Function.comp_apply, frontEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, Equiv.sumAssoc_symm_apply_inr_inr,
      Equiv.sumAssoc_apply_inr, finSumFinEquiv_apply_right, Fin.append_right]

theorem append_frontEquiv_symm {α : Type*} (x₁ : Fin n₁ → α) (d : Fin 1 → α) (y : Fin n₂ → α) :
    Fin.append d (Fin.append x₁ y) ∘ (frontEquiv n₁ n₂).symm = Fin.append x₁ (Fin.append d y) := by
  rw [← append_frontEquiv x₁ d y]
  funext i
  simp

variable (S) in
/-- **The fibre at `x₁`**: `(d, y) ↦ F(d, x₁, y)` over `S⁰⟨x₁⟩`. -/
def fibreRep (F : S.Fun (1 + (n₁ + n₂))) (x₁ : Fin n₁ → VF M) : (ext0 S x₁).Fun (1 + n₂) :=
  Setting.Fun.slice (n := n₁) (m := 1 + n₂) S.reduce x₁ (reindexFun S (frontEquiv n₁ n₂) F)

theorem fibreRep_value (F : S.Fun (1 + (n₁ + n₂))) (x₁ : Fin n₁ → VF M) (d : Fin 1 → VF M) (y : Fin n₂ → VF M) :
    Agr S.hc (Setting.Fun.value (ext0 S x₁) (fibreRep S F x₁) (Fin.append d y))
      (Setting.Fun.value S F (Fin.append d (Fin.append x₁ y))) := by
  have e1 := slice_agr (n := n₁) (m := 1 + n₂) (reindexFun S (frontEquiv n₁ n₂) F) x₁ (Fin.append d y)
  have e2 := reindexFun_value (frontEquiv n₁ n₂) F (Fin.append x₁ (Fin.append d y))
  rw [append_frontEquiv] at e2
  exact e1.trans e2 (fun b hb => Bounded.definable₁_of_mem (Or.inr (adjoinPt_comp_subset (frontEquiv n₁ n₂).symm _
    (by rw [append_frontEquiv_symm]; exact hb))))

theorem adjoinPt_fibre_sub (x₁ : Fin n₁ → VF M) (d : Fin 1 → VF M) (y : Fin n₂ → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x₁ y)) ⊆
      Bounded.adjoinPt ((ext0 S x₁).C.base : Set M) (Fin.append d y) := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact Or.inl (base_subset_ext0 S x₁ hb)
  · refine Fin.addCases (fun j => ?_) (fun q => Fin.addCases (fun j => ?_) (fun j => ?_) q) i
    · exact Or.inr ⟨Fin.castAdd n₂ j, by simp [vfValues, Fin.append_left]⟩
    · refine Or.inl (adjoinPt_subset_ext0 S x₁ (Or.inr ⟨j, ?_⟩))
      simp [vfValues, Fin.append_left, Fin.append_right]
    · exact Or.inr ⟨Fin.natAdd 1 j, by simp [vfValues, Fin.append_left, Fin.append_right]⟩

theorem fibreRep_params (x₁ : Fin n₁ → VF M) (d : Fin 1 → VF M) (y : Fin n₂ → VF M) :
    ∀ b ∈ Bounded.adjoinPt ((ext0 S x₁).C.base : Set M) (Fin.append d y),
      (Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x₁ y))).Definable₁ LRV {b} := by
  rintro b (hb | ⟨i, rfl⟩)
  · refine (ext0_definable S x₁ b hb).mono ?_
    rintro z (hz | ⟨j, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨Fin.natAdd 1 (Fin.castAdd n₂ j), by simp [vfValues, Fin.append_left, Fin.append_right]⟩
  · refine Bounded.definable₁_of_mem (Or.inr ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact ⟨Fin.castAdd (n₁ + n₂) j, by simp [vfValues, Fin.append_left]⟩
    · exact ⟨Fin.natAdd 1 (Fin.natAdd n₁ j), by simp [vfValues, Fin.append_left, Fin.append_right]⟩

theorem firstInv_fibreRep {W : Set (VF M)} {F : S.Fun (1 + (n₁ + n₂))} (hF : FirstInv S W F) (x₁ : Fin n₁ → VF M) :
    FirstInv (ext0 S x₁) W (fibreRep S F x₁) := by
  intro d d' y h
  have e1 := fibreRep_value F x₁ d y
  have e2 := fibreRep_value F x₁ d' y
  exact (e1.trans (hF d d' (Fin.append x₁ y) h) (fun b hb => Bounded.definable₁_of_mem
    (Or.inl (adjoinPt_fibre_sub x₁ d y hb)))).trans e2.symm
    (fun b hb => Bounded.definable₁_of_mem (Or.inr (adjoinPt_fibre_sub x₁ d' y hb)))

/-- The class of the fibre in `ifn(VF^{n₂})` over `S⁰⟨x₁⟩`. -/
def fibreIFn (F : IRep S (n₁ + n₂)) (x₁ : Fin n₁ → VF M) : IFn (ext0 S x₁) n₂ :=
  Submodule.Quotient.mk ⟨fibreRep S F.1 x₁, firstInv_fibreRep F.2 x₁⟩

/-- **The last slice of the inner integral at `x₁` is `leb` of the fibre at `x₁`.** -/
theorem lastSlice_innerFun (F : S.Fun (1 + (n₁ + n₂))) (x₁ : Fin n₁ → VF M) :
    lastSlice S (innerFun S (n₁ := n₁) (n₂ := n₂) F) x₁ = leb (fibreRep S F x₁) := by
  refine lastSlice_eq_of_agr _ x₁ _ (fun d => ?_)
  set T' := ext0 S x₁ with hT'
  set Fr := reindexFun S (finCongr (Nat.add_assoc 1 n₁ n₂).symm) F with hFr
  set T2 := ext0 S (Fin.append d x₁) with hT2
  set T1 := ext0 T' d with hT1
  have hT'2 : (T'.C.base : Set M) ⊆ (T2.C.base : Set M) := extendVF_mono_right S.reduce d x₁
  have hdT2 : ∀ j, (d j).val ∈ (T2.C.base : Set M) := fun j => adjoinPt_subset_ext0 S _
    (Or.inr ⟨Fin.castAdd n₁ j, by simp [vfValues, Fin.append_left]⟩)
  have hx₁T2 : ∀ j, (x₁ j).val ∈ (T2.C.base : Set M) := fun j => adjoinPt_subset_ext0 S _
    (Or.inr ⟨Fin.natAdd 1 j, by simp [vfValues, Fin.append_right]⟩)
  have h12 : (T1.C.base : Set M) ⊆ (T2.C.base : Set M) := reduce_extendVF_le T' T2 d hT'2 hdT2
  have hL := pint_agr_slice (n := 1 + n₁) (m := n₂) Fr (Fin.append d x₁)
  have hR := pint_agr_slice (S := T') (n := 1) (m := n₂) (fibreRep S F x₁) d
  have hint : Agr S.hc (Setting.Fun.integral T1 (Setting.Fun.slice (n := 1) (m := n₂) T'.reduce d (fibreRep S F x₁)))
      (Setting.Fun.integral T2 (Setting.Fun.slice (n := 1 + n₁) (m := n₂) S.reduce (Fin.append d x₁) Fr)) := by
    refine integral_agr_of_le h12 _ _ (fun y => ?_)
    have e1 := slice_agr (S := T') (n := 1) (m := n₂) (fibreRep S F x₁) d y
    have e1' := fibreRep_value F x₁ d y
    have e2 := slice_agr (n := 1 + n₁) (m := n₂) Fr (Fin.append d x₁) y
    have e3 := reindexFun_value (finCongr (Nat.add_assoc 1 n₁ n₂).symm) F (Fin.append (Fin.append d x₁) y)
    rw [append_assoc_cast'] at e3
    set Y := Bounded.adjoinPt (T2.C.base : Set M) y with hY
    have hBY : (T2.C.base : Set M) ⊆ cl Y := fun z hz => subset_cl Y (Or.inl hz)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt y i)
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => hBY (hdT2 i)
    have hx₁ : ∀ i, (x₁ i).val ∈ cl Y := fun i => hBY (hx₁T2 i)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
    have hA1 : Bounded.adjoinPt (T1.C.base : Set M) y ⊆ cl Y := fun z hz => subset_cl Y (adjoinPt_mono h12 y hz)
    have hA2 : Bounded.adjoinPt (T2.C.base : Set M) y ⊆ cl Y := subset_cl Y
    have hA3 : Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d y) ⊆ cl Y :=
      adjoinPt_sub_cl (hT'2.trans hBY) _ (append_closure hd hy)
    have hA4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x₁) y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hx₁) hy)
    have hA5 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x₁ y)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hd (append_closure hx₁ hy))
    refine agr_via Y hA1 hA2 (fun z hz => Or.inr hz) ?_
    rw [e1.bc_eq hA1 hA3, e1'.bc_eq hA3 hA5, e2.bc_eq hA2 hA4, e3.bc_eq hA4 hA5]
  refine (hL.trans hint.symm (fun z hz => (ext0_definable S _ z hz).mono Set.subset_union_left)).trans hR.symm
    (fun z hz => (ext0_definable T' d z hz).mono Set.subset_union_right)

theorem lastSlice_sub (F F' : S.Fun (1 + n₁)) (x : Fin n₁ → VF M) :
    lastSlice S (F - F') x = lastSlice S F x - lastSlice S F' x := by
  refine lastSlice_eq_of_agr _ x _ (fun d => ?_)
  simp only [sub_eq_add_neg, Setting.Fun.value_add, Setting.Fun.value_neg]
  exact (lastSlice_value F x d).symm.add (lastSlice_value F' x d).symm.neg

/-- **Lemma 3.2** for the fibres `{x₁} × VF^{n₂}` of the projection: if the integrals over every fibre agree
(in `KCC^⋄` over `S⁰⟨x₁⟩`), the integrals agree. -/
theorem lemma_3_2 (F F' : IRep S (n₁ + n₂))
    (h : ∀ x₁ : Fin n₁ → VF M, integralIFn (ext0 S x₁) n₂ (fibreIFn F x₁) = integralIFn (ext0 S x₁) n₂ (fibreIFn F' x₁)) :
    integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F) = integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F') := by
  rw [← integralIFn_inner, ← integralIFn_inner]
  show integralIFn S n₁ (Submodule.Quotient.mk (innerIRep S n₁ n₂ F)) =
    integralIFn S n₁ (Submodule.Quotient.mk (innerIRep S n₁ n₂ F'))
  rw [integralIFn_mk, integralIFn_mk]
  refine (Ideal.Quotient.eq).mpr ?_
  show Inv S ooSet (leb (innerFun S F.1) - leb (innerFun S F'.1))
  have hd : FirstInv S ooSet (innerFun S (n₁ := n₁) (n₂ := n₂) F.1 - innerFun S F'.1) := by
    rw [firstInv_iff_lastSlice]
    intro x₁
    rw [lastSlice_sub, lastSlice_innerFun, lastSlice_innerFun]
    have hx := h x₁
    rw [fibreIFn, fibreIFn, integralIFn_mk, integralIFn_mk] at hx
    have hx' := (Ideal.Quotient.eq).mp hx
    exact hx'
  have hl := leb_inv hd
  have hneg : leb (-innerFun S (n₁ := n₁) (n₂ := n₂) F'.1) = -leb (innerFun S (n₁ := n₁) (n₂ := n₂) F'.1) := by
    rw [← neg_one_smul (KR S) (innerFun S F'.1), leb_smul, neg_one_smul]
  rwa [sub_eq_add_neg, leb_add, hneg, ← sub_eq_add_neg] at hl

end Lemma32

end FourierSection3.Bdd
