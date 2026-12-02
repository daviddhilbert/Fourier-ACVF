import FourierSection2.BoundedSL2Right

/-!
# Group identities in the coordinates `Ψ`, left invariance, and the right unit law

* `SL2Psi.prodE`, `prod j a = Ψ(Ψ⁻¹(j) Ψ⁻¹(a))`; `ent_prod`;
* `mu_swap : μ(x, a) = Ψ(adj Ψ⁻¹(μ(a, x)))` (`(a x⁻¹)⁻¹ = x a⁻¹`), `prod_mu_swap : μ(x, a) · a = x`;
* `iwSet_inv`: `I = I⁻¹`; `mu_swap_mem_iff : a x⁻¹ ∈ I ↔ x a⁻¹ ∈ I`;
* `Setting.Fun.IsLeftIwahori`: `f(j a) = f(a)` for `j ∈ I`;
* **`Setting.Fun.conv_iwI_right : f ∗ 𝟙_I = 𝐥 · f`** for left `I`-invariant bounded `f`.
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

open VExpr

/-- **`prod j a = Ψ(Ψ⁻¹(j) Ψ⁻¹(a))`** as expressions in `(j, a)`. -/
def prodE : Fin 3 → VExpr 6 := psiE (mulE entL entR)

/-- The product `j a` in the coordinates `Ψ`. -/
def prod (j a : Fin 3 → VF M) : Fin 3 → VF M := fun k => (prodE k).eval (Fin.append j a)

theorem prod_eq (j a : Fin 3 → VF M) : prod j a = psi (mmul (ent j) (ent a)) := by
  funext k
  rw [prod, prodE, eval_psiE]
  congr 2
  funext i i'
  rw [eval_mulE]
  congr 1
  · funext i₁ i₂
    exact eval_entL j a i₁ i₂
  · funext i₁ i₂
    exact eval_entR j a i₁ i₂

theorem ent_prod {j a : Fin 3 → VF M} (hj : OffLine j) (ha : OffLine a) : ent (prod j a) = mmul (ent j) (ent a) := by
  rw [prod_eq]
  exact ent_psi (by rw [det_mmul, det_ent hj, det_ent ha, one_mul])

theorem adj_mmul (A B : Fin 2 → Fin 2 → VF M) : adj (mmul A B) = mmul (adj B) (adj A) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [adj, mmul] <;> ring

theorem adj_adj (A : Fin 2 → Fin 2 → VF M) : adj (adj A) = A := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [adj]

theorem mu_offLine {a x : Fin 3 → VF M} (ha : OffLine a) (hx : OffLine x) : OffLine (mu a x) := by
  rw [mu_eq]
  exact psi_offLine (by rw [det_mmul, det_adj, det_ent ha, det_ent hx, one_mul])

/-- **`(a x⁻¹)⁻¹ = x a⁻¹`.** -/
theorem mu_swap {a x : Fin 3 → VF M} (ha : OffLine a) (hx : OffLine x) : mu x a = psi (adj (ent (mu a x))) := by
  rw [ent_mu ha hx, adj_mmul, adj_adj, mu_eq]

/-- **`(x a⁻¹) a = x`.** -/
theorem prod_mu {a x : Fin 3 → VF M} (ha : OffLine a) (hx : OffLine x) : prod (mu x a) a = x := by
  rw [prod_eq, ent_mu hx ha, mmul_adj_mmul _ _ (det_ent ha), psi_ent hx]

/-! ### `I = I⁻¹` -/

theorem one_lt_mul_le {u w : VF M} (hu : (1 : Gamma M).val < vfValue u) (hw : (1 : Gamma M).val ≤ vfValue w) :
    (1 : Gamma M).val < vfValue (u * w) := by
  rw [vfValue_mul_eq]
  have h := mul_le_mul_right hw (vfValue u)
  rw [Values.gamma_val_one, mul_one] at h
  rw [Values.gamma_val_one] at hu ⊢
  exact lt_of_lt_of_le hu h

theorem iwSet_inv {p : Fin 3 → VF M} (hp : p ∈ iwSet) : psi (adj (ent p)) ∈ iwSet := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hp
  have hoff : OffLine p := Or.inl (ne_zero_of_vfValue_le h0.le)
  have hc : Chart1 p := by
    show vfValue (p 0) ≤ vfValue (p 1)
    rw [h0]
    exact h1
  have hp0 : p 0 ≠ 0 := ne0_of_chart1 hoff hc
  have e10 : ent p 1 0 = p 2 * p 0 := by rw [ent10, if_pos hc]
  have e11 : ent p 1 1 = (p 0)⁻¹ + p 2 * p 1 := by rw [ent11, if_pos hc]
  have hinv : vfValue (p 0)⁻¹ = (1 : Gamma M).val := by
    rw [vfValue_inv_eq hp0, h0, ← Values.gamma_val_inv, inv_one]
  have hq0 : vfValue ((p 0)⁻¹ + p 2 * p 1) = (1 : Gamma M).val := by
    have hlt : (1 : Gamma M).val < vfValue ((p 0)⁻¹ - ((p 0)⁻¹ + p 2 * p 1)) := by
      rw [show (p 0)⁻¹ - ((p 0)⁻¹ + p 2 * p 1) = -(p 2 * p 1) by ring, vfValue_neg']
      exact one_lt_mul_le h2 h1
    rw [vfValue_eq_of_close (α := 1) hinv.le hlt, hinv]
  have hq0ne : (p 0)⁻¹ + p 2 * p 1 ≠ 0 := ne_zero_of_vfValue_le hq0.le
  have hadj0 : adj (ent p) 0 0 = (p 0)⁻¹ + p 2 * p 1 := e11
  have hadj1 : adj (ent p) 0 1 = -p 1 := rfl
  have hadj2 : adj (ent p) 1 0 = -(p 2 * p 0) := by
    show -ent p 1 0 = _
    rw [e10]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show vfValue (adj (ent p) 0 0) = _
    rw [hadj0, hq0]
  · show _ ≤ vfValue (adj (ent p) 0 1)
    rw [hadj1, vfValue_neg']
    exact h1
  · show _ < vfValue (if vfValue (adj (ent p) 0 0) ≤ vfValue (adj (ent p) 0 1) then
      adj (ent p) 1 0 * (adj (ent p) 0 0)⁻¹ else adj (ent p) 1 1 * (adj (ent p) 0 1)⁻¹)
    have hcq : vfValue (adj (ent p) 0 0) ≤ vfValue (adj (ent p) 0 1) := by
      rw [hadj0, hadj1, hq0, vfValue_neg']
      exact h1
    rw [if_pos hcq, hadj2, hadj0, vfValue_mul_eq, vfValue_inv_eq hq0ne, hq0, vfValue_neg', vfValue_mul_eq, h0]
    have e : vfValue (p 2) * (1 : Gamma M).val * ((1 : Gamma M).val)⁻¹ = vfValue (p 2) := by
      rw [Values.gamma_val_one, inv_one, mul_one, mul_one]
    rw [e]
    exact h2

theorem psi_adj_psi_adj {p : Fin 3 → VF M} (hp : OffLine p) : psi (adj (ent (psi (adj (ent p))))) = p := by
  rw [ent_psi (by rw [det_adj, det_ent hp]), adj_adj, psi_ent hp]

/-- **`a x⁻¹ ∈ I ↔ x a⁻¹ ∈ I`.** -/
theorem mu_swap_mem_iff {a x : Fin 3 → VF M} (ha : OffLine a) (hx : OffLine x) :
    mu a x ∈ iwSet ↔ mu x a ∈ iwSet := by
  rw [mu_swap ha hx]
  constructor
  · exact iwSet_inv
  · intro h
    have := iwSet_inv h
    rwa [psi_adj_psi_adj (mu_offLine ha hx)] at this

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem mu_of_not_offLine_right {x : Fin 3 → VF M} (hx : ¬ OffLine x) (a : Fin 3 → VF M) : ¬ OffLine (mu a x) := by
  simp only [OffLine, not_or, not_not] at hx
  have he : ∀ i j, ent x i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hx.1
    · exact hx.2
    · show ent x 1 0 = 0
      rw [ent10]
      simp [hx.1, hx.2]
    · show ent x 1 1 = 0
      rw [ent11]
      simp [hx.1, hx.2]
  rw [mu_eq]
  simp only [OffLine, not_or, not_not, psi, mmul, adj, he]
  simp

/-- The base `S ∪ {(j, a)} ∪ {j a}`. -/
def pBase (S : Set M) (j a : Fin 3 → VF M) : Set M := adjoinPt S (Fin.append j a) ∪ Set.range (vfValues (prod j a))

theorem pBase_a (S : Set M) (j a : Fin 3 → VF M) : adjoinPt S a ⊆ pBase S j a := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact Or.inl (Or.inl hb)
  · refine Or.inl (Or.inr ⟨Fin.natAdd 3 i, ?_⟩)
    show (Fin.append j a (Fin.natAdd 3 i)).val = (a i).val
    rw [Fin.append_right]

theorem pBase_prod (S : Set M) (j a : Fin 3 → VF M) : adjoinPt S (prod j a) ⊆ pBase S j a := by
  rintro b (hb | hb)
  · exact Or.inl (Or.inl hb)
  · exact Or.inr hb

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M} [S.FieldGenerated]

/-- **Left `I`-invariance**: `f(j a) = f(a)` for every `j ∈ I`, compared over `S ∪ {j, a} ∪ {j a}`. -/
def Fun.IsLeftIwahori (f : S.Fun 3) : Prop :=
  ∀ j a : Fin 3 → VF M, j ∈ iwSet → OffLine a →
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (pBase_prod (S.C.base : Set M) j a) (Fun.value S f (prod j a)) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (pBase_a (S.C.base : Set M) j a) (Fun.value S f a)

theorem mem_extendVF (a : Fin 3 → VF M) (i : Fin 3) : (a i).val ∈ ((S.extendVF a).C.base : Set M) :=
  S.adjoinPt_subset_extendVF a (Or.inr ⟨i, rfl⟩)

theorem adjoinPt_append_sub (a x : Fin 3 → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) (Fin.append x a) ⊆ Bounded.adjoinPt ((S.extendVF a).C.base : Set M) x := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact Or.inl ((S.base_le_extendVF a).1 hb)
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Or.inr ⟨l, ?_⟩
      show (x l).val = (Fin.append x a (Fin.castAdd 3 l)).val
      rw [Fin.append_left]
    · refine Or.inl ?_
      show (Fin.append x a (Fin.natAdd 3 l)).val ∈ _
      rw [Fin.append_right]
      exact mem_extendVF a l

/-- **The right unit law**: `∫_x f(x) 𝟙_I(a x⁻¹) = 𝐥 f(a)` for every left `I`-invariant bounded function `f` on `G`;
that is, `f * 𝟙_I = f` for the convolution normalized by `𝐥⁻¹`. -/
theorem Fun.conv_iwI_right (N : S.Gam) (f : S.Fun 3) (hf : Fun.InsideOn S (GDom (N : Gamma M)) f)
    (hinv : Fun.IsLeftIwahori f) : Fun.conv S N 1 f (Fun.iwI S) = S.ell • f := by
  apply Fun.ext
  intro a
  apply S.baseChangeKRC_extendVF_injective_of_fieldGenerated a
  rw [Fun.conv_value, Fun.smul_value, map_mul, Bounded.baseChangeKRC_comp]
  set T : Set M := ((S.extendVF a).C.base : Set M) with hT
  set c := Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a) (Fun.value S f a) with hcdef
  by_cases ha : OffLine a
  · have hβ : ∀ i, (a i).val ∈ ((S.extendVF a).C.base : Set M) := mem_extendVF a
    have hslice : Fun.slice S a (Fun.convInt S N 1 f (Fun.iwI S)) =
        c • Fun.rtrans (S := S.extendVF a) 1 a hβ ha (Fun.iwI (S.extendVF a)) := by
      apply Fun.ext
      intro x
      rw [Fun.slice_value, Fun.smul_value]
      let B : Set M := Bounded.adjoinPt T x ∪ Set.range (vfValues (mu a x)) ∪ Set.range (vfValues (mu x a))
      have hTB : Bounded.adjoinPt T x ⊆ B := fun b hb => Or.inl (Or.inl hb)
      have hCB : convBase (S.C.base : Set M) a x ⊆ B := by
        rintro b (hb | hb)
        · exact Or.inl (Or.inl (S.adjoinPt_append_subset a x hb))
        · exact Or.inl (Or.inr hb)
      have hRB : (S.extendVF a).rBase x a ⊆ B := by
        rintro b (hb | hb)
        · exact Or.inl (Or.inl hb)
        · exact Or.inr hb
      have hP : ∀ b ∈ B, (Bounded.adjoinPt T x).Definable₁ LRV {b} := by
        rintro b ((hb | hb) | hb)
        · exact Bounded.definable₁_of_mem hb
        · exact (convBase_params (S := (S.C.base : Set M)) a x b (Or.inr hb)).mono (S.adjoinPt_append_subset a x)
        · exact (convBase_params (S := (S.C.base : Set M)) x a b (Or.inr hb)).mono (adjoinPt_append_sub a x)
      apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc hTB
      have hL := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCB) (Fun.convInt_value N 1 f (Fun.iwI S) a x)
      rw [Bounded.baseChangeKRC_comp] at hL
      rw [Bounded.baseChangeKRC_comp, hL, map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp,
        Fun.rv_iwI, Fun.rv_eq_value hf, map_mul]
      have hR := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hRB)
        (Fun.rtrans_value (S := S.extendVF a) 1 a hβ ha (Fun.iwI (S.extendVF a)) Fun.iwI_inside x)
      rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp] at hR
      rw [Bounded.baseChangeKRC_comp, hR, Fun.iwI_value]
      by_cases hm : mu a x ∈ iwSet
      · have hx : OffLine x := by
          by_contra hx
          exact mu_of_not_offLine_right hx a (offLine_of_gDom (iwSet_gDom hm))
        have hm' : mu x a ∈ iwSet := (mu_swap_mem_iff ha hx).mp hm
        rw [if_pos hm, if_pos hm', map_one, map_one, mul_one, mul_one, hcdef, Bounded.baseChangeKRC_comp]
        -- left invariance with `j = x a⁻¹`
        have hl := hinv (mu x a) a hm' ha
        let B' : Set M := B ∪ pBase (S.C.base : Set M) (mu x a) a
        have hBB' : B ⊆ B' := Set.subset_union_left
        have hPB' : pBase (S.C.base : Set M) (mu x a) a ⊆ B' := Set.subset_union_right
        have hP' : ∀ b ∈ B', B.Definable₁ LRV {b} := by
          rintro b (hb | (hb | hb))
          · exact Bounded.definable₁_of_mem hb
          · rcases hb with hb | ⟨i, rfl⟩
            · exact Bounded.definable₁_of_mem (Or.inl (Or.inl (Or.inl ((S.base_le_extendVF a).1 hb))))
            · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
              · exact Bounded.definable₁_of_mem (Or.inr ⟨l, by
                  show (mu x a l).val = (Fin.append (mu x a) a (Fin.castAdd 3 l)).val
                  rw [Fin.append_left]⟩)
              · refine Bounded.definable₁_of_mem (Or.inl (Or.inl (Or.inl ?_)))
                show (Fin.append (mu x a) a (Fin.natAdd 3 l)).val ∈ _
                rw [Fin.append_right]
                exact mem_extendVF a l
          · obtain ⟨i, rfl⟩ := hb
            refine Bounded.definable₁_of_mem (Or.inl (Or.inl (Or.inr ⟨i, ?_⟩)))
            show (x i).val = (prod (mu x a) a i).val
            rw [prod_mu ha hx]
        apply Bounded.baseChangeKRC_injective_of_definable hP' (ModelValueGroup M) S.hc hBB'
        have hl' := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hPB') hl
        rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp] at hl'
        rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp]
        have e : ∀ (h₁ : Bounded.adjoinPt (S.C.base : Set M) (prod (mu x a) a) ⊆ B')
            (h₂ : Bounded.adjoinPt (S.C.base : Set M) x ⊆ B'),
            Bounded.baseChangeKRC S.hc (ModelValueGroup M) h₁ (Fun.value S f (prod (mu x a) a)) =
              Bounded.baseChangeKRC S.hc (ModelValueGroup M) h₂ (Fun.value S f x) := by
          rw [prod_mu ha hx]
          intro h₁ h₂
          rfl
        rw [← e _ _]
        exact hl'
      · have hm' : mu x a ∉ iwSet := by
          intro h'
          by_cases hx : OffLine x
          · exact hm ((mu_swap_mem_iff ha hx).mpr h')
          · exact mu_of_not_offLine hx a (offLine_of_gDom (iwSet_gDom h'))
        rw [if_neg hm, if_neg hm', map_zero, map_zero, mul_zero, mul_zero]
    rw [hslice, Fun.integral_smul, Fun.integral_rtrans 1 a hβ ha _ Fun.iwI_inside, Fun.integral_iwI,
      ← baseChangeKRC_ell a, mul_comm]
  · have hslice : Fun.slice S a (Fun.convInt S N 1 f (Fun.iwI S)) = 0 := by
      apply Fun.ext
      intro x
      rw [Fun.slice_value, Fun.value_zero]
      have hP : ∀ b ∈ convBase (S.C.base : Set M) a x,
          (Bounded.adjoinPt (S.C.base : Set M) (Fin.append a x)).Definable₁ LRV {b} :=
        convBase_params (S := (S.C.base : Set M)) a x
      have h0 : Fun.value S (Fun.convInt S N 1 f (Fun.iwI S)) (Fin.append a x) = 0 := by
        apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc (convBase_left _ a x)
        rw [Fun.convInt_value, Fun.rv_iwI, if_neg (fun h => mu_of_not_offLine ha x (offLine_of_gDom (iwSet_gDom h))),
          map_zero, mul_zero, map_zero]
      rw [h0, map_zero]
    rw [hslice, Fun.integral_zero, hcdef, Fun.value_eq_zero_of_not_offLine hf ha, map_zero, mul_zero]

end FourierSection2.Setting
