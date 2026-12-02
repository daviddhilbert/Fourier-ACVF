import FourierSection3.BoundedAssocN

/-!
# Section 3 over `KRC^⋄`: `KCC^⋄`-bilinearity of the convolution (Proposition 3.16, conclusion)

For `c ∈ fn^b(Ω)` and representatives `F`, `G` on `VF^{1+n}`, both `c ⋆ (F * G)` and `F * (c ⋆ G)` are
`𝐪²` times the integral over `(u, v) ∈ VF × VF^{1+n}` of

  `K(w; u, v) = G(w - (u, 0) - v) c(u) F(v)`,

the first integrating out `v` first and the second `u` first. So they are equal (Fubini, an exchange
of the two inner blocks), without any change of variables:

* `pint_K_v`: `∫ K(w; u, v) dv = c(u) (F * G)(w - (u, 0))`;
* `pint_K2_u`: `∫ K(w; u, v) du = F(v) (c ⋆ G)(w - v)` (up to `𝐪`);
* `pint_inner_swapG`: exchanging two inner blocks of any sizes does not change the integral;
* **`convFirst_ifnConv`**: `c ⋆ (F * G) = F * (c ⋆ G)`;
* **`convIFn_smul_left`, `convIFn_smul_right`**: the convolution on `ifn(VFⁿ)` is `KCC^⋄`-bilinear.

With `BoundedConvIFn` and `BoundedAssocN` this is Proposition 3.16 for `A = VFⁿ`: the convolution on
`ifn(VFⁿ)` is `KCC^⋄`-bilinear, associative and commutative.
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

/-! ### Exchanging inner blocks of any sizes -/

section SwapG

/-- The exchange of blocks of sizes `q` and `p`. -/
def swapG (p q : ℕ) : Fin (q + p) ≃ Fin (p + q) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin q) (Fin p)).trans finSumFinEquiv)

/-- The exchange of the two inner blocks of `VF^{k + (q + p)}`. -/
def swapInG (k p q : ℕ) : Fin (k + (q + p)) ≃ Fin (k + (p + q)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin k)) (swapG p q)).trans finSumFinEquiv)

variable {p q k : ℕ}

theorem swapG_castAdd (j : Fin q) : swapG p q (Fin.castAdd p j) = Fin.natAdd p j := by
  simp only [swapG, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
    finSumFinEquiv_apply_right]

theorem swapG_natAdd (j : Fin p) : swapG p q (Fin.natAdd q j) = Fin.castAdd q j := by
  simp only [swapG, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr,
    finSumFinEquiv_apply_left]

theorem append_swapG {α : Type*} (x : Fin p → α) (y : Fin q → α) : Fin.append x y ∘ swapG p q = Fin.append y x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, swapG_castAdd, Fin.append_left, Fin.append_right]
  · simp only [Function.comp_apply, swapG_natAdd, Fin.append_left, Fin.append_right]

theorem swapInG_castAdd (j : Fin k) : swapInG k p q (Fin.castAdd (q + p) j) = Fin.castAdd (p + q) j := by
  simp only [swapInG, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.refl_apply, finSumFinEquiv_apply_left]

theorem swapInG_natAdd (z : Fin (q + p)) : swapInG k p q (Fin.natAdd k z) = Fin.natAdd k (swapG p q z) := by
  simp only [swapInG, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right]

theorem append_swapInG_gen {α : Type*} (a : Fin k → α) (z : Fin (p + q) → α) :
    Fin.append a z ∘ swapInG k p q = Fin.append a (z ∘ swapG p q) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, swapInG_castAdd, Fin.append_left]
  · simp only [Function.comp_apply, swapInG_natAdd, Fin.append_right]

variable {S : Setting M}

/-- Two partial integrals (over blocks of possibly different sizes) with slices of equal integrals
are equal. -/
theorem pint_eq_of_slices' {n m m' : ℕ} (F : S.Fun (n + m)) (F' : S.Fun (n + m'))
    (h : ∀ a, Setting.Fun.integral (ext0 S a) (Setting.Fun.slice S.reduce a F) =
      Setting.Fun.integral (ext0 S a) (Setting.Fun.slice S.reduce a F')) :
    Setting.Fun.pint S F = Setting.Fun.pint S F' :=
  Setting.Fun.ext fun a => (pint_value_agr F a _ ((Agr.of_eq (h a)).trans (pint_agr_slice F' a).symm
    (fun b hb => Bounded.definable₁_of_mem (Or.inl hb)))).eq

/-- **Exchanging two inner blocks does not change the integral over both.** -/
theorem pint_inner_swapG (Φ : S.Fun (k + (q + p))) :
    Setting.Fun.pint S (n := k) (m := p + q) (reindexFun S (swapInG k p q) Φ) =
      Setting.Fun.pint S (n := k) (m := q + p) Φ := by
  refine pint_eq_of_slices' _ _ (fun a => ?_)
  have hsl : Setting.Fun.slice (n := k) (m := p + q) S.reduce a (reindexFun S (swapInG k p q) Φ) =
      reindexFun (ext0 S a) (swapG p q) (Setting.Fun.slice (n := k) (m := q + p) S.reduce a Φ) := by
    refine slice_eq_of_agr _ _ _ (fun z => ?_)
    have e1 := reindexFun_value (S := S) (swapInG k p q) Φ (Fin.append a z)
    rw [append_swapInG_gen] at e1
    have e2 := reindexFun_value (S := ext0 S a) (swapG p q) (Setting.Fun.slice (n := k) (m := q + p) S.reduce a Φ) z
    have e3 := slice_agr (n := k) (m := q + p) Φ a (z ∘ swapG p q)
    set Y := Bounded.adjoinPt ((ext0 S a).C.base : Set M) z with hY
    have hBY : ((ext0 S a).C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hz : ∀ i, (z i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt z i)
    have hzs : ∀ i, ((z ∘ swapG p q) i).val ∈ cl Y := fun i => hz _
    have hB : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S a).trans hBY
    have haY : ∀ i, (a i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 a i)
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a z) ⊆ cl Y := adjoinPt_sub_cl hB _ (append_closure haY hz)
    have hS2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a (z ∘ swapG p q)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure haY hzs)
    have hS3 : Bounded.adjoinPt ((ext0 S a).C.base : Set M) z ⊆ cl Y := subset_cl Y
    have hS4 : Bounded.adjoinPt ((ext0 S a).C.base : Set M) (z ∘ swapG p q) ⊆ cl Y := adjoinPt_sub_cl hBY _ hzs
    refine agr_via Y hS1 hS3 (fun b hb => Or.inr hb) ?_
    rw [e1.bc_eq hS1 hS2, e2.bc_eq hS3 hS4, e3.bc_eq hS4 hS2]
  rw [hsl, reindexFun_integral]

/-- Reindexing back and forth gives the function back. -/
theorem reindexFun_reindexFun {n m : ℕ} (e₁ : Fin n ≃ Fin m) (e₂ : Fin m ≃ Fin n) (h : ∀ i, e₂ (e₁ i) = i)
    (f : S.Fun n) : reindexFun S e₂ (reindexFun S e₁ f) = f := by
  refine Setting.Fun.ext fun r => Agr.eq ?_
  have e1 := reindexFun_value e₂ (reindexFun S e₁ f) r
  have e2 := reindexFun_value e₁ f (r ∘ e₂)
  have hr : (r ∘ e₂) ∘ e₁ = r := funext fun i => by simp only [Function.comp_apply, h]
  rw [hr] at e2
  exact e1.trans e2 (fun b hb => (reindex_params e₂ r b hb).mono Set.subset_union_left)

end SwapG

/-! ### The function `K` -/

section KFun

variable {S : Setting M} {n : ℕ}

/-- The index of `d` in `VF^{1+n}`. -/
abbrev d0 : Fin (1 + n) := Fin.castAdd n 0

/-- The partners in `VF^{(1+n)+1}` of the shear by `v`: `wᵢ ↦ vᵢ`. -/
def Jk : Fin (1 + n + 1) → Fin (1 + n) := fun p =>
  Fin.addCases (motive := fun _ => Fin (1 + n)) (fun i => i) (fun _ => d0) p

def listK (n : ℕ) : List (Fin (1 + n + 1)) := (List.finRange (1 + n)).map (Fin.castAdd 1)

theorem ptL_K (w v : Fin (1 + n) → VF M) (u : Fin 1 → VF M) :
    ptL Jk (1 : VF M) 1 (listK n) (Fin.append (Fin.append w u) v) = Fin.append (Fin.append (w - v) u) v := by
  rw [listK, ptL_append _ _ _ _ ((List.nodup_finRange (1 + n)).map (fun _ _ h => Fin.castAdd_injective _ _ h))]
  congr 1
  funext p
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · have hm : (Fin.castAdd 1 i : Fin (1 + n + 1)) ∈ (List.finRange (1 + n)).map (Fin.castAdd 1) :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    rw [if_pos hm]
    simp [Jk, Fin.append_left]
  · have hm : (Fin.natAdd (1 + n) j : Fin (1 + n + 1)) ∉ (List.finRange (1 + n)).map (Fin.castAdd 1) := by
      intro h
      obtain ⟨i, -, hi⟩ := List.mem_map.mp h
      have h' := congrArg Fin.val hi
      simp only [Fin.coe_castAdd, Fin.coe_natAdd] at h'
      have := i.isLt
      omega
    rw [if_neg hm]
    simp only [Fin.append_right]

variable (S) in
/-- The convolution in the first coordinate without the factor `𝐪`: `∫ G(w - (u, 0)) c(u) du`. -/
def convFirst0 (c : S.Fun 1) (G' : S.Fun (1 + n)) : S.Fun (1 + n) :=
  Setting.Fun.pint S (n := 1 + n) (m := 1) (shearD S (prodFun S G' c))

theorem convFirst_eq (c : S.Fun 1) (G' : S.Fun (1 + n)) : convFirst S c G' = qS S • convFirst0 S c G' := rfl

variable (S) in
/-- **`K(w, u, v) = G(w - (u, 0) - v) c(u) F(v)`** on `VF^{((1+n)+1)+(1+n)}`. -/
def kFunK (c : S.Fun 1) (F G' : S.Fun (1 + n)) : S.Fun (1 + n + 1 + (1 + n)) :=
  unaryL Jk 1 1 S one_ne_zero S.one_mem_base S.one_mem_base (listK n) (prodFun S (shearD S (prodFun S G' c)) F)

theorem shearD_value' (H : S.Fun (1 + n + 1)) (w : Fin (1 + n) → VF M) (u : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (shearD S H) (Fin.append w u))
      (Setting.Fun.value S H (Fin.append (w - Fin.append u 0) u)) := by
  have hw : w = Fin.append (w ∘ Fin.castAdd n) (w ∘ Fin.natAdd 1) := (Fin.append_castAdd_natAdd).symm
  have h := shearD_value H (w ∘ Fin.castAdd n) u (w ∘ Fin.natAdd 1)
  rw [← hw] at h
  have e : Fin.append (w ∘ Fin.castAdd n - u) (w ∘ Fin.natAdd 1) = w - Fin.append u 0 := by
    conv_rhs => rw [hw]
    rw [append_sub_append, sub_zero]
  rwa [e] at h

theorem kFunK_value (c : S.Fun 1) (F G' : S.Fun (1 + n)) (w v : Fin (1 + n) → VF M) (u : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (kFunK S c F G') (Fin.append (Fin.append w u) v))
      (Setting.Fun.value S (prodFun S (shearD S (prodFun S G' c)) F) (Fin.append (Fin.append (w - v) u) v)) := by
  have h := unaryL_value Jk (1 : VF M) 1 S one_ne_zero S.one_mem_base S.one_mem_base (listK n)
    (prodFun S (shearD S (prodFun S G' c)) F) (Fin.append (Fin.append w u) v)
  rwa [ptL_K] at h

/-! ### Integrating out `v` -/

theorem pint_K_v (c : S.Fun 1) (F G' : S.Fun (1 + n)) :
    Setting.Fun.pint S (n := 1 + n + 1) (m := 1 + n) (kFunK S c F G') = shearD S (prodFun S (convN S F G') c) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨w, u, rfl⟩ := exists_append p
  refine Agr.eq ?_
  set ub : Fin (1 + n) → VF M := Fin.append u 0 with hub
  set T := ext0 S (Fin.append w u) with hT
  set T' := ext0 S (w - ub) with hT'd
  have hBT : (S.C.base : Set M) ⊆ (T.C.base : Set M) := base_subset_ext0 S _
  have hwuT' : ∀ i, ((Fin.append w u) i).val ∈ (T.C.base : Set M) := coord_mem_ext0 _
  have hwT : ∀ i, (w i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_left] using hwuT' (Fin.castAdd 1 i)
  have huT : ∀ i, (u i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_right] using hwuT' (Fin.natAdd (1 + n) i)
  have hubT : ∀ i, (ub i).val ∈ (T.C.base : Set M) := fun i => by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · rw [hub, Fin.append_left]; exact huT l
    · rw [hub, Fin.append_right]; exact T.zero_mem_base
  have hsubT : ∀ i, ((w - ub) i).val ∈ (T.C.base : Set M) := fun i =>
    (Substructure.closure_le.mpr (subset_refl _) : Substructure.closure LRV (T.C.base : Set M) ≤ _)
      (vf_sub_mem_closure' (mem_closure_of_mem (hwT i)) (mem_closure_of_mem (hubT i)))
  have hT'T : (T'.C.base : Set M) ⊆ (T.C.base : Set M) := extendVF_mono_mem S.reduce (w - ub) (Fin.append w u) hsubT
  have huB : Bounded.adjoinPt (S.C.base : Set M) u ⊆ (T.C.base : Set M) := adjoinPt_sub_base hBT _ huT
  set cc : KR T := Bounded.baseChangeKRC S.hc G huB (Setting.Fun.value S c u) with hcc
  set Q := shearN S (prodFun S G' F) with hQ
  have hslice : Setting.Fun.slice S.reduce (Fin.append w u) (kFunK S c F G') =
      cc • funBc T' T hT'T (Setting.Fun.slice S.reduce (w - ub) Q) := by
    refine slice_eq_of_agr _ _ _ (fun v => ?_)
    have e1 := kFunK_value c F G' w v u
    rw [prodFun_value] at e1
    have e2 := shearD_value' (prodFun S G' c) (w - v) u
    rw [prodFun_value, sub_right_comm] at e2
    have e3 := slice_agr Q (w - ub) v
    have e4 := convN_integrand F G' (w - ub) v
    rw [smul_value, funBc_value]
    set Y := Bounded.adjoinPt (T.C.base : Set M) v with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hw : ∀ i, (w i).val ∈ cl Y := fun i => hBY (hwT i)
    have hu : ∀ i, (u i).val ∈ cl Y := fun i => hBY (huT i)
    have hubY : ∀ i, (ub i).val ∈ cl Y := fun i => hBY (hubT i)
    have hv : ∀ i, (v i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt v i)
    have hB : (S.C.base : Set M) ⊆ cl Y := hBT.trans hBY
    have hwv := sub_mem_cl hw hv
    have hwub := sub_mem_cl hw hubY
    have hS0 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append w u) v) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure hw hu) hv)
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (w - v) u) v) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure hwv hu) hv)
    have hS2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (w - v) u) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure hwv hu)
    have hS3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (w - ub - v) u) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (sub_mem_cl hwub hv) hu)
    have hS4 : Bounded.adjoinPt (T.C.base : Set M) v ⊆ cl Y := subset_cl Y
    have hS5 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (w - ub) v) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure hwub hv)
    have hS6 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (w - ub - v) v) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (sub_mem_cl hwub hv) hv)
    refine agr_via Y hS0 hS4 (fun b hb => Or.inr hb) ?_
    rw [e1.bc_eq hS0 hS1]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e2.bc_eq _ hS3, hcc, toPt]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e3.bc_eq _ hS5, e4.bc_eq hS5 hS6]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [mul_comm (Bounded.baseChangeKRC S.hc G _ (Setting.Fun.value S G' (w - ub - v))) _]
    rw [mul_assoc]
    congr 1
    exact (baseChangeKRC_baseChangeKRC S.hc G huB _ _).symm
  have h1 := pint_agr_slice (kFunK S c F G') (Fin.append w u)
  have h2 : Agr S.hc (Setting.Fun.value S (convN S F G') (w - ub)) _ := pint_agr_slice Q (w - ub)
  have h3 := shearD_value' (prodFun S (convN S F G') c) w u
  rw [prodFun_value] at h3
  rw [hslice, integral_smul, funBc_integral] at h1
  have hP : Bounded.adjoinPt (S.C.base : Set M) (Fin.append w u) ⊆ (T.C.base : Set M) := adjoinPt_subset_ext0 S _
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (w - ub) u) ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (fun i => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [Fin.append_left]; exact hsubT l
      · rw [Fin.append_right]; exact huT l)
  refine agr_of_bc_eq hP hP (fun b hb => (ext0_definable S _ b hb).mono Set.subset_union_left) ?_
  rw [h1.bc_eq hP subset_rfl, baseChangeKRC_refl, h3.bc_eq hP hP2]
  simp only [map_mul, baseChangeKRC_baseChangeKRC]
  rw [h2.bc_eq _ hT'T, hcc, mul_comm]

/-! ### Integrating out `u` -/

variable (S) in
/-- `K` on `VF^{(1+n) + (1 + (1+n))}`. -/
abbrev kFunK' (c : S.Fun 1) (F G' : S.Fun (1 + n)) : S.Fun (1 + n + (1 + (1 + n))) :=
  reindexFun S (finCongr (Nat.add_assoc (1 + n) 1 (1 + n))) (kFunK S c F G')

variable (S) in
/-- `K` with the inner blocks exchanged: `(w, v, u)`. -/
abbrev kFunK2 (c : S.Fun 1) (F G' : S.Fun (1 + n)) : S.Fun (1 + n + (1 + n + 1)) :=
  reindexFun S (swapInG (1 + n) (1 + n) 1) (kFunK' S c F G')

theorem append_assoc_gen {α : Type*} {k p q : ℕ} (a : Fin k → α) (b : Fin p → α) (z : Fin q → α) :
    Fin.append a (Fin.append b z) ∘ finCongr (Nat.add_assoc k p q) = Fin.append (Fin.append a b) z := by
  rw [Fin.append_assoc]
  rfl

theorem append_assoc_gen' {α : Type*} {k p q : ℕ} (a : Fin k → α) (b : Fin p → α) (z : Fin q → α) :
    Fin.append (Fin.append a b) z ∘ finCongr (Nat.add_assoc k p q).symm = Fin.append a (Fin.append b z) := by
  rw [Fin.append_assoc]
  funext i
  simp

theorem pint_K2_u (c : S.Fun 1) (F G' : S.Fun (1 + n)) :
    Setting.Fun.pint S (n := 1 + n + (1 + n)) (m := 1)
        (reindexFun S (finCongr (Nat.add_assoc (1 + n) (1 + n) 1).symm) (kFunK2 S c F G')) =
      shearN S (prodFun S (convFirst0 S c G') F) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨w, v, rfl⟩ := exists_append p
  refine Agr.eq ?_
  set T := ext0 S (Fin.append w v) with hT
  set T' := ext0 S (w - v) with hT'd
  set H := shearD S (prodFun S G' c) with hH
  have hBT : (S.C.base : Set M) ⊆ (T.C.base : Set M) := base_subset_ext0 S _
  have hwvT' : ∀ i, ((Fin.append w v) i).val ∈ (T.C.base : Set M) := coord_mem_ext0 _
  have hwT : ∀ i, (w i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_left] using hwvT' (Fin.castAdd (1 + n) i)
  have hvT : ∀ i, (v i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_right] using hwvT' (Fin.natAdd (1 + n) i)
  have hsubT : ∀ i, ((w - v) i).val ∈ (T.C.base : Set M) := fun i =>
    (Substructure.closure_le.mpr (subset_refl _) : Substructure.closure LRV (T.C.base : Set M) ≤ _)
      (vf_sub_mem_closure' (mem_closure_of_mem (hwT i)) (mem_closure_of_mem (hvT i)))
  have hT'T : (T'.C.base : Set M) ⊆ (T.C.base : Set M) := extendVF_mono_mem S.reduce (w - v) (Fin.append w v) hsubT
  have hvB : Bounded.adjoinPt (S.C.base : Set M) v ⊆ (T.C.base : Set M) := adjoinPt_sub_base hBT _ hvT
  set cc : KR T := Bounded.baseChangeKRC S.hc G hvB (Setting.Fun.value S F v) with hcc
  have hslice : Setting.Fun.slice S.reduce (Fin.append w v)
        (reindexFun S (finCongr (Nat.add_assoc (1 + n) (1 + n) 1).symm) (kFunK2 S c F G')) =
      cc • funBc T' T hT'T (Setting.Fun.slice S.reduce (w - v) H) := by
    refine slice_eq_of_agr _ _ _ (fun u => ?_)
    have e0 := reindexFun_value (finCongr (Nat.add_assoc (1 + n) (1 + n) 1).symm) (kFunK2 S c F G')
      (Fin.append (Fin.append w v) u)
    rw [append_assoc_gen'] at e0
    have e0' := reindexFun_value (swapInG (1 + n) (1 + n) 1) (kFunK' S c F G') (Fin.append w (Fin.append v u))
    rw [append_swapInG_gen, append_swapG] at e0'
    have e0'' := reindexFun_value (finCongr (Nat.add_assoc (1 + n) 1 (1 + n))) (kFunK S c F G')
      (Fin.append w (Fin.append u v))
    rw [append_assoc_gen] at e0''
    have e1 := kFunK_value c F G' w v u
    rw [prodFun_value] at e1
    have e3 := slice_agr H (w - v) u
    rw [smul_value, funBc_value]
    set Y := Bounded.adjoinPt (T.C.base : Set M) u with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hw : ∀ i, (w i).val ∈ cl Y := fun i => hBY (hwT i)
    have hv : ∀ i, (v i).val ∈ cl Y := fun i => hBY (hvT i)
    have hu : ∀ i, (u i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt u i)
    have hB : (S.C.base : Set M) ⊆ cl Y := hBT.trans hBY
    have hwv := sub_mem_cl hw hv
    have hS0 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append w v) u) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure hw hv) hu)
    have hS0' : Bounded.adjoinPt (S.C.base : Set M) (Fin.append w (Fin.append v u)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure hw (append_closure hv hu))
    have hS0'' : Bounded.adjoinPt (S.C.base : Set M) (Fin.append w (Fin.append u v)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure hw (append_closure hu hv))
    have hSK : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append w u) v) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure hw hu) hv)
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (w - v) u) v) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure hwv hu) hv)
    have hS2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (w - v) u) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure hwv hu)
    have hS4 : Bounded.adjoinPt (T.C.base : Set M) u ⊆ cl Y := subset_cl Y
    refine agr_via Y hS0 hS4 (fun b hb => Or.inr hb) ?_
    rw [e0.bc_eq hS0 hS0', e0'.bc_eq hS0' hS0'', e0''.bc_eq hS0'' hSK, e1.bc_eq hSK hS1]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [hcc, toPt]
    rw [e3.bc_eq _ hS2]
    simp only [baseChangeKRC_baseChangeKRC]
    rw [mul_comm]
    congr 1
    exact (baseChangeKRC_baseChangeKRC S.hc G hvB _ _).symm
  have h1 := pint_agr_slice (reindexFun S (finCongr (Nat.add_assoc (1 + n) (1 + n) 1).symm) (kFunK2 S c F G'))
    (Fin.append w v)
  have h2 : Agr S.hc (Setting.Fun.value S (convFirst0 S c G') (w - v)) _ := pint_agr_slice H (w - v)
  have h3 := convN_integrand F (convFirst0 S c G') w v
  rw [hslice, integral_smul, funBc_integral] at h1
  have hP : Bounded.adjoinPt (S.C.base : Set M) (Fin.append w v) ⊆ (T.C.base : Set M) := adjoinPt_subset_ext0 S _
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (w - v) v) ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (fun i => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [Fin.append_left]; exact hsubT l
      · rw [Fin.append_right]; exact hvT l)
  refine agr_of_bc_eq hP hP (fun b hb => (ext0_definable S _ b hb).mono Set.subset_union_left) ?_
  rw [h1.bc_eq hP subset_rfl, baseChangeKRC_refl, h3.bc_eq hP hP2]
  simp only [map_mul, baseChangeKRC_baseChangeKRC]
  rw [h2.bc_eq _ hT'T, hcc, mul_comm]

/-! ### `c ⋆ (F * G) = F * (c ⋆ G)` -/

theorem convFirst0_convN (c : S.Fun 1) (F G' : S.Fun (1 + n)) :
    convFirst0 S c (convN S F G') = convN S F (convFirst0 S c G') := by
  have hK : reindexFun S (finCongr (Nat.add_assoc (1 + n) 1 (1 + n)).symm) (kFunK' S c F G') = kFunK S c F G' :=
    reindexFun_reindexFun _ _ (fun i => Fin.ext rfl) _
  calc convFirst0 S c (convN S F G')
      = Setting.Fun.pint S (n := 1 + n) (m := 1) (shearD S (prodFun S (convN S F G') c)) := rfl
    _ = Setting.Fun.pint S (n := 1 + n) (m := 1) (Setting.Fun.pint S (n := 1 + n + 1) (m := 1 + n)
          (kFunK S c F G')) := by rw [pint_K_v]
    _ = Setting.Fun.pint S (n := 1 + n) (m := 1) (Setting.Fun.pint S (n := 1 + n + 1) (m := 1 + n)
          (reindexFun S (finCongr (Nat.add_assoc (1 + n) 1 (1 + n)).symm) (kFunK' S c F G'))) := by rw [hK]
    _ = Setting.Fun.pint S (n := 1 + n) (m := 1 + (1 + n)) (kFunK' S c F G') := pint_pint_gen _
    _ = Setting.Fun.pint S (n := 1 + n) (m := 1 + n + 1) (kFunK2 S c F G') := (pint_inner_swapG _).symm
    _ = Setting.Fun.pint S (n := 1 + n) (m := 1 + n) (Setting.Fun.pint S (n := 1 + n + (1 + n)) (m := 1)
          (reindexFun S (finCongr (Nat.add_assoc (1 + n) (1 + n) 1).symm) (kFunK2 S c F G'))) :=
        (pint_pint_gen _).symm
    _ = Setting.Fun.pint S (n := 1 + n) (m := 1 + n) (shearN S (prodFun S (convFirst0 S c G') F)) := by
        rw [pint_K2_u]
    _ = convN S F (convFirst0 S c G') := rfl

/-- **`c ⋆ (F * G) = F * (c ⋆ G)`** for representatives. -/
theorem convFirst_ifnConv (c : S.Fun 1) (F G' : S.Fun (1 + n)) :
    convFirst S c (ifnConv S F G') = ifnConv S F (convFirst S c G') := by
  rw [convFirst_eq, convFirst_eq, ifnConv, ifnConv, convFirst0, prodFun_smul_left, shearD_smul, pint_smul,
    ← convFirst0, convFirst0_convN, convN_smul_right]

end KFun

/-! ### `KCC^⋄`-bilinearity on `ifn(VFⁿ)` -/

section KCCBilinear

variable {S : Setting M} {n : ℕ}

/-- **The convolution on `ifn(VFⁿ)` is `KCC^⋄`-linear in the second factor.** -/
theorem convIFn_smul_right (c : KCC S) (f g : IFn S n) : convIFn S n f (c • g) = c • convIFn S n f g := by
  obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (convFirst_ifnConv c₀.1 F.1 G'.1).symm)

/-- **The convolution on `ifn(VFⁿ)` is `KCC^⋄`-linear in the first factor.** -/
theorem convIFn_smul_left (c : KCC S) (f g : IFn S n) : convIFn S n (c • f) g = c • convIFn S n f g := by
  rw [convIFn_comm, convIFn_smul_right, convIFn_comm]

end KCCBilinear

end FourierSection3.Bdd
