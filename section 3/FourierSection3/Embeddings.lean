import FourierSection3.CharacterIntegrals

/-!
# The embedding `KRC → KCC`

`e_x = x · 𝟙_𝔐` (`krcToKCC x = x • exp(θ(0))`). **If `x ≠ x'` then `e_x - e_{x'} ∉ fn^b(VF/𝒪)`**
(`krcToKCC_injective`): an `𝒪`-invariant `g` satisfies `g(0) = g(1)`, an equality in `KRC` since
`0` and `1` are definable (`extendVF_eq_self`: `S⟨c⟩ = S` for `c ∈ VF(S)`), whereas
`(e_x - e_{x'})(0) = x - x'` and `(e_x - e_{x'})(1) = 0`. The argument works over any setting, in
particular over every `S⟨a⟩`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **`S⟨c⟩ = S` for a tuple `c` of points of the base.** -/
theorem extendVF_eq_self (S : Setting M) {p : ℕ} (c : Fin p → VFType (M := M))
    (hc : ∀ i, (c i).val ∈ S.base.real) : S.extendVF c = S := by
  have hB : closureBase (⟨S.base.real ∪ Set.range (fun j => (c j).val), S.base.gamma ∪ ∅⟩ : Base (M := M)) =
      S.base := by
    have h1 : (⟨S.base.real ∪ Set.range (fun j => (c j).val), S.base.gamma ∪ ∅⟩ : Base (M := M)) = S.base := by
      have hr : S.base.real ∪ Set.range (fun j => (c j).val) = S.base.real :=
        Set.union_eq_left.mpr (by rintro _ ⟨j, rfl⟩; exact hc j)
      have hg : S.base.gamma ∪ ∅ = S.base.gamma := Set.union_empty _
      rw [hr, hg]
    rw [h1, S.closureBase_base]
  refine eq_of_C (baseContext_eq rfl ?_) (congrArg Base.gamma hB) rfl
  apply Substructure.ext
  intro z
  show z ∈ (closureBase _).real ↔ z ∈ (S.C.base : Set M)
  rw [hB]

variable (S : Setting M)

/-- **`e_x = x · 𝟙_𝔐 ∈ KCC`**. -/
def krcToKCC : S.KRC →ₗ[S.KRC] KCC S :=
  LinearMap.toSpanSingleton S.KRC (KCC S) (expClass S 0 (zero_mem_base S))

theorem zero_mem_MMset : (0 : VFType (M := M)) ∈ MMset := by
  rw [mem_MMset_iff, vval_zero]
  exact SpecialTransformations.Section9.value_lt_infinity one_ne_zero

theorem one_not_mem_MMset : (1 : VFType (M := M)) ∉ MMset := by
  rw [mem_MMset_iff, vval_one]; exact lt_irrefl _

theorem one_mem_OOset : (1 : VFType (M := M)) ∈ OOset := by
  rw [mem_OOset_iff, vval_one]

/-- `castKRC` along `S⟨c⟩ = S` undoes the base change `S ≤ S⟨c⟩`. -/
theorem castKRC_krcExt_self {T : Setting M} (e : T = S) (h : S.Le T) (x : S.KRC) :
    castKRC e (krcExt h x) = x := by
  rw [castKRC_eq_krcExt]
  exact (krcExt_comp h (le_of_eq' e) x).trans (krcExt_refl S _ x)

set_option maxHeartbeats 400000 in
/-- If `x · 𝟙_𝔐` is `𝒪`-invariant then `x = 0`. -/
theorem eq_zero_of_smul_expFn_mem (x : S.KRC) (hmem : x • expFn S 0 (zero_mem_base S) ∈ fnbVFO S) : x = 0 := by
  have hinv := hmem.1
  have h1S : ∀ i, ((fun _ : Fin 1 => (1 : VFType (M := M))) i).val ∈ S.base.real := fun _ => one_mem_base S
  have h0S : ∀ i, ((fun _ : Fin 1 => (0 : VFType (M := M))) i).val ∈ S.base.real := fun _ => zero_mem_base S
  have hsn := snoc_mem (fun _ : Fin 1 => (1 : VFType (M := M))) 1 h1S (one_mem_base S)
  have hT := extendVF_eq_self S _ hsn
  have hle1 := S.le_extendVF_of_mem _ _ (snoc_left_mem (S := S) (fun _ : Fin 1 => (1 : VFType (M := M))) 1)
  have hle0 : (S.extendVF (fun _ : Fin 1 => (0 : VFType (M := M)))).Le
      (S.extendVF (Fin.snoc (fun _ : Fin 1 => (1 : VFType (M := M))) (1 : VFType (M := M)))) :=
    S.le_extendVF_of_mem _ _ (fun i => (S.le_extendVF _).real (h0S i))
  have hsub : (fun _ : Fin 1 => (0 : VFType (M := M))) (Fin.last 0) =
      (fun _ : Fin 1 => (1 : VFType (M := M))) (Fin.last 0) - 1 := (sub_self _).symm
  have key := hinv (fun _ => 1) (fun _ => 0) 1 one_mem_OOset (fun i => i.elim0) hsub hle1 hle0
  have v1 : (x • expFn S 0 (zero_mem_base S)).value (fun _ => 1) = 0 := by
    have e := Fn.value_smul x (expFn S 0 (zero_mem_base S)) (fun _ => 1)
    have ev := expFn_value (S := S) 0 (zero_mem_base S) (fun _ => 1)
    have hn : ¬ ((fun _ : Fin 1 => (1 : VFType (M := M))) 0 - 0 ∈ MMset) := by
      rw [sub_zero]; exact one_not_mem_MMset
    rw [if_neg hn] at ev
    rw [e, ev, mul_zero]
  have v0 : (x • expFn S 0 (zero_mem_base S)).value (fun _ => 0) = S.toPoint (fun _ => 0) x := by
    have e := Fn.value_smul x (expFn S 0 (zero_mem_base S)) (fun _ => 0)
    have ev := expFn_value (S := S) 0 (zero_mem_base S) (fun _ => 0)
    have hn : ((fun _ : Fin 1 => (0 : VFType (M := M))) 0 - 0 ∈ MMset) := by
      rw [sub_zero]; exact zero_mem_MMset
    rw [if_pos hn] at ev
    rw [e, ev, mul_one]
  rw [v1, v0, map_zero] at key
  have e2 : krcExt hle0 (S.toPoint (fun _ : Fin 1 => (0 : VFType (M := M))) x) =
      krcExt (Le.trans' (S.le_extendVF _) hle0) x := krcExt_comp (S.le_extendVF _) hle0 x
  have hb : (S.extendVF (Fin.snoc (fun _ : Fin 1 => (1 : VFType (M := M))) (1 : VFType (M := M)))).Le S :=
    le_of_eq' hT
  have e3 : krcExt hb (krcExt (Le.trans' (S.le_extendVF _) hle0) x) = x :=
    (krcExt_comp _ hb x).trans (krcExt_refl S _ x)
  calc x = krcExt hb (krcExt (Le.trans' (S.le_extendVF _) hle0) x) := e3.symm
    _ = krcExt hb (krcExt hle0 (S.toPoint (fun _ : Fin 1 => (0 : VFType (M := M))) x)) := congrArg _ e2.symm
    _ = krcExt hb 0 := congrArg _ key.symm
    _ = 0 := map_zero _

/-- **`KRC → KCC` is injective**: `e_x - e_{x'} ∉ fn^b(VF/𝒪)` for `x ≠ x'`. -/
theorem krcToKCC_injective : Function.Injective (krcToKCC S) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply eq_zero_of_smul_expFn_mem S x
  have h0 : kccMk S (x • ⟨expFn S 0 (zero_mem_base S), expFn_mem _ _⟩) = 0 := by
    rw [map_smul]; exact hx
  exact (kccMk_eq_zero_iff S _).mp h0

end FourierSection3
