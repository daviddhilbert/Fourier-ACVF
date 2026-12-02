import FourierSection2.BoundedUnaryChart

/-!
# The inverse on `VF` as a definable code (bounded chain)

The language `L_RV` has no symbol for the inverse on `VF`; its graph is `∅`-definable, so the inverse
(with `0⁻¹ = 0`) has a definable code (`Bounded.invCode_definableFun`). This repeats, for the modules of
the bounded rebuild, the construction of `FourierSection2.invCode` in `RationalMaps.lean` (which lives in
the import chain of the first version and is not imported here).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3

namespace FourierSection2.Bounded

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- An element of `VF` from a code of sort `VF`. -/
def vfMk (x : M) (hx : iVF x) : VFType (M := M) := ⟨x, hx⟩

/-- The code of the inverse on `VF`, with `0⁻¹ = 0`; the identity off `VF`. -/
def invCode (x : M) : M := if hx : iVF x then ((vfMk x hx)⁻¹).val else x

theorem invCode_val (a : VFType (M := M)) : invCode a.val = (a⁻¹).val := by
  unfold invCode
  rw [dif_pos a.property]
  rfl

theorem invCode_iff (x w : M) : invCode x = w ↔
    (iVF x ∧ x ≠ iVFZero ∧ iVF w ∧ iVFMul x w = iVFOne) ∨ (iVF x ∧ x = iVFZero ∧ w = iVFZero) ∨
      (¬ iVF x ∧ w = x) := by
  unfold invCode
  by_cases hx : iVF x
  · rw [dif_pos hx]
    by_cases h0 : x = iVFZero
    · have ha : vfMk x hx = 0 := Subtype.ext h0
      rw [ha, inv_zero]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨hx, h0, h.symm⟩)
      · rintro (⟨_, h, _⟩ | ⟨_, _, hw⟩ | ⟨h, _⟩)
        · exact absurd h0 h
        · exact hw.symm
        · exact absurd hx h
    · have ha : vfMk x hx ≠ 0 := fun h => h0 (congrArg Subtype.val h)
      constructor
      · intro h
        subst h
        exact Or.inl ⟨hx, h0, ((vfMk x hx)⁻¹).property, vfInv_val ha⟩
      · rintro (⟨_, _, hw, hm⟩ | ⟨_, h, _⟩ | ⟨h, _⟩)
        · have hm' : vfMk x hx * vfMk w hw = 1 := Subtype.ext hm
          have he : (vfMk x hx)⁻¹ = vfMk w hw := inv_eq_of_mul_eq_one_right hm'
          exact congrArg Subtype.val he
        · exact absurd h h0
        · exact absurd hx h
  · rw [dif_neg hx]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨hx, h.symm⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hw⟩)
      · exact absurd h hx
      · exact absurd h hx
      · exact hw.symm

/-- **The inverse on `VF` is `∅`-definable** (in the ambient structure). -/
theorem invCode_definableFun (S0 : Set M) {α : Type} (j : α) :
    S0.DefinableFun LRV (fun z : α → M => invCode (z j)) := by
  have hvf : ∀ k : Option α, S0.Definable LRV {v : Option α → M | iVF (v k)} := fun k =>
    ((definableAt_sort S0 .vf).raw_definable).preimage_comp (fun _ : Fin 1 => k)
  have hzero : S0.DefinableFun LRV (fun _ : Option α → M => iVFZero) :=
    ((Set.DefinableFun.fun_symbol (L := LRV) (M := M) Fn.vfZero).of_empty (A := S0)).comp
      (g := fun _ : Option α → M => (Fin.elim0 : Fin 0 → M)) (fun i => i.elim0)
  have hone : S0.DefinableFun LRV (fun _ : Option α → M => iVFOne) :=
    ((Set.DefinableFun.fun_symbol (L := LRV) (M := M) Fn.vfOne).of_empty (A := S0)).comp
      (g := fun _ : Option α → M => (Fin.elim0 : Fin 0 → M)) (fun i => i.elim0)
  have hmul : S0.DefinableFun LRV (fun v : Option α → M => iVFMul (v (some j)) (v none)) :=
    ((Set.DefinableFun.fun_symbol (L := LRV) (M := M) Fn.vfMul).of_empty (A := S0)).comp
      (g := fun v : Option α → M => ![v (some j), v none]) (fun i => by
        fin_cases i
        · exact Set.DefinableFun.proj LRV
        · exact Set.DefinableFun.proj LRV)
  have hx0 := (Set.DefinableFun.proj LRV (A := S0) (i := (some j : Option α))).ofPred_eq hzero
  have hw0 := (Set.DefinableFun.proj LRV (A := S0) (i := (none : Option α))).ofPred_eq hzero
  have hm1 := hmul.ofPred_eq hone
  have hwx := (Set.DefinableFun.proj LRV (A := S0) (i := (none : Option α))).ofPred_eq
    (Set.DefinableFun.proj LRV (A := S0) (i := (some j : Option α)))
  have hA := (((hvf (some j)).inter hx0.compl).inter (hvf none)).inter hm1
  have hB := ((hvf (some j)).inter hx0).inter hw0
  have hC := (hvf (some j)).compl.inter hwx
  show S0.Definable LRV (Function.tupleGraph _)
  convert (hA.union hB).union hC using 1
  ext v
  simp only [Function.tupleGraph, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
    Function.comp_apply]
  rw [invCode_iff]
  tauto


/-- The code of the inverse, at a point of `VF`. -/
theorem invCode_vf (a : VFType (M := M)) : invCode a.val = (a⁻¹).val := invCode_val a

end FourierSection2.Bounded
