import FourierSection3.T35SectionRho

/-!
# Theorem 3.5: the section lies in `fn(K)[Ω]`

For `g ∈ fn^b(Ω)`, `s(g) ∈ fn(K)[Ω]` (`sFn_mem`); if moreover `g ∈ fn^b(VF/𝒪)`, then
`s(g)` is `K`-constant (`sFn_kconst`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M} {Φ : CosetFamily S ooSub}

/-- `E` is a union of cosets of `𝔐`. -/
theorem gE_mclosed (a b : VFType (M := M)) (ha : (fun _ : Fin (0+1) => a) ∈ (gEVF Φ).carrier)
    (hab : a - b ∈ MMset) : (fun _ : Fin (0+1) => b) ∈ (gEVF Φ).carrier := by
  obtain ⟨u, hu, hau⟩ := ha
  refine ⟨u, gRel_coset Φ a b u.val hu (MMset_subset_OOset hab), ?_⟩
  have he : b - u = (a - u) - (a - b) := by abel
  show b - u ∈ MMset
  rw [he]; exact MMset_sub hau hab

/-- Invariance of a function on `VF`, transported to any common base. -/
theorem inv_transport {W : Set (VFType (M := M))} {g : S.Fn 0} (hg : IsInvariant S W g)
    (w w' : Fin (0+1) → VFType (M := M)) (e : VFType (M := M)) (he : e ∈ W) (hw' : w' 0 = w 0 - e)
    {T : Setting M} (h : (S.extendVF w).Le T) (h' : (S.extendVF w').Le T) (heT : e.val ∈ T.base.real) :
    krcExt h (g.value w) = krcExt h' (g.value w') := by
  have hwT : (w 0).val ∈ T.base.real := h.real (S.extendVF_contains w 0)
  have hST : S.Le T := Le.trans' (S.le_extendVF w) h
  have B : (S.extendVF (Fin.snoc w e)).Le T := le_extendVF_of_le hST _ (snoc_mem (U := T) w e
    (fun i => by rw [fin1_eq_zero i]; exact hwT) heT)
  have h1 : (S.extendVF w).Le (S.extendVF (Fin.snoc w e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem w e)
  have h2 : (S.extendVF w').Le (S.extendVF (Fin.snoc w e)) := by
    apply S.le_extendVF_of_mem
    intro i
    rw [fin1_eq_zero i, hw']
    exact sub_mem_base _ (snoc_left_mem w e 0) (snoc_right_mem w e)
  have key := congrArg (krcExt B) (hg w w' e he (fun i => i.elim0) hw' h1 h2)
  exact (krcExt_comp h1 B _).symm.trans (key.trans (krcExt_comp h2 B _))

theorem sFn_value_eq (g : S.Fn 0) (x : Fin (1+1) → VFType (M := M)) :
    (sFn Φ g).value x =
      ((if (fun _ => x 0) ∈ (gEVF Φ).carrier then 1 else 0) *
        (if (fun _ => x 1) ∈ (ooVF S).carrier then 1 else 0)) *
      krcExt ((addPM S).le x) (g.value ((addPM S).toFun x)) := by
  have h := krcExt_sFn (Φ := Φ) g x (Le.refl' (S.extendVF x))
  rw [krcExt_refl] at h
  exact h

theorem sFn_vanish_O (g : S.Fn 0) (x : Fin (1+1) → VFType (M := M)) (hx : x 1 ∉ OOset) :
    (sFn Φ g).value x = 0 := by
  rw [sFn_value_eq]
  have hx' : (fun _ : Fin (0+1) => x 1) ∉ (ooVF S).carrier := hx
  simp only [if_neg hx', mul_zero, zero_mul]

theorem sFn_vanish_E (g : S.Fn 0) (x : Fin (1+1) → VFType (M := M))
    (hx : (fun _ : Fin (0+1) => x 0) ∉ (gEVF Φ).carrier) : (sFn Φ g).value x = 0 := by
  rw [sFn_value_eq]
  simp only [if_neg hx, zero_mul]

/-- The `g`-factor of `s(g)` at two points, transported to a common base. -/
theorem sFn_g_factor {W : Set (VFType (M := M))} {g : S.Fn 0} (hg : IsInvariant S W g)
    (x x' : Fin (1+1) → VFType (M := M)) (e : VFType (M := M)) (he : e ∈ W)
    (hsum : x' 0 - (0 - x' 1) = (x 0 - (0 - x 1)) - e)
    {T : Setting M} (h : (S.extendVF x).Le T) (h' : (S.extendVF x').Le T) (heT : e.val ∈ T.base.real) :
    krcExt (Le.trans' ((addPM S).le x) h) (g.value ((addPM S).toFun x)) =
      krcExt (Le.trans' ((addPM S).le x') h') (g.value ((addPM S).toFun x')) := by
  apply inv_transport hg _ _ e he _ _ _ heT
  rw [addPM_apply, addPM_apply]
  exact hsum

/-- **`s(g) ∈ fn(K)[Ω]`** for `g ∈ fn^b(Ω)`. -/
theorem sFn_mem (g : S.Fn 0) (hg : g ∈ fnbOmega S) : sFn Φ g ∈ fnKOfin S := by
  refine ⟨⟨fun x hx => sFn_vanish_O g x hx, ?_, ?_⟩, gEVF Φ, gE_finM Φ, fun x hx => sFn_vanish_E g x hx⟩
  · -- invariance in the first coordinate
    intro x x' e he h1 h0 h h'
    have heT : e.val ∈ (S.extendVF (Fin.snoc x e)).base.real := snoc_right_mem x e
    refine (krcExt_sFn g x h).trans (Eq.trans ?_ (krcExt_sFn g x' h').symm)
    have hA : (fun _ : Fin (0+1) => x 0) ∈ (gEVF Φ).carrier ↔ (fun _ : Fin (0+1) => x' 0) ∈ (gEVF Φ).carrier := by
      rw [h0]
      constructor
      · intro hx; exact gE_mclosed _ _ hx (by rw [sub_sub_cancel]; exact he)
      · intro hx
        refine gE_mclosed _ _ hx ?_
        have : x 0 - e - x 0 = -e := by abel
        rw [this]
        show -e ∈ MMset
        rw [neg_mem_MMset_iff]; exact he
    have hB : (fun _ : Fin (0+1) => x 1) ∈ (ooVF S).carrier ↔ (fun _ : Fin (0+1) => x' 1) ∈ (ooVF S).carrier := by
      rw [h1]
    have hG := sFn_g_factor hg.1 x x' e he (by rw [h0, h1]; abel) h h' heT
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (if_congr hA rfl rfl) (if_congr hB rfl rfl)) hG
  · -- invariance in the last coordinate
    intro x x' e he hin hlast h h'
    have h0 : x' 0 = x 0 := hin 0
    have h1 : x' 1 = x 1 - e := hlast
    have heT : e.val ∈ (S.extendVF (Fin.snoc x e)).base.real := snoc_right_mem' x e
    refine (krcExt_sFn g x h).trans (Eq.trans ?_ (krcExt_sFn g x' h').symm)
    have hA : (fun _ : Fin (0+1) => x 0) ∈ (gEVF Φ).carrier ↔ (fun _ : Fin (0+1) => x' 0) ∈ (gEVF Φ).carrier := by
      rw [h0]
    have hB : (fun _ : Fin (0+1) => x 1) ∈ (ooVF S).carrier ↔ (fun _ : Fin (0+1) => x' 1) ∈ (ooVF S).carrier := by
      rw [h1]
      show x 1 ∈ OOset ↔ x 1 - e ∈ OOset
      have heO : e ∈ OOset := MMset_subset_OOset he
      constructor
      · intro hx; exact OOset_sub hx heO
      · intro hx
        have : x 1 = (x 1 - e) + e := by abel
        rw [this]; exact OOset_add hx heO
    have hG := sFn_g_factor hg.1 x x' e he (by rw [h0, h1]; abel) h h' heT
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (if_congr hA rfl rfl) (if_congr hB rfl rfl)) hG

/-- **`s(g)` is `K`-constant** for `g ∈ fn^b(VF/𝒪)`. -/
theorem sFn_kconst (g : S.Fn 0) (hg : g ∈ fnbVFO S) : KConst S (sFn Φ g) := by
  intro x x' h0 hx hx' T h h'
  refine (krcExt_sFn g x h).trans (Eq.trans ?_ (krcExt_sFn g x' h').symm)
  have hA : (fun _ : Fin (0+1) => x 0) ∈ (gEVF Φ).carrier ↔ (fun _ : Fin (0+1) => x' 0) ∈ (gEVF Φ).carrier := by
    rw [h0]
  have hB : (fun _ : Fin (0+1) => x 1) ∈ (ooVF S).carrier ↔ (fun _ : Fin (0+1) => x' 1) ∈ (ooVF S).carrier :=
    ⟨fun _ => hx', fun _ => hx⟩
  have heT : (x 1 - x' 1).val ∈ T.base.real :=
    sub_mem_base _ (h.real (S.extendVF_contains x 1)) (h'.real (S.extendVF_contains x' 1))
  have hG := sFn_g_factor hg.1 x x' (x 1 - x' 1) (OOset_sub hx hx') (by rw [h0]; abel) h h' heT
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (if_congr hA rfl rfl) (if_congr hB rfl rfl)) hG

end FourierSection3
