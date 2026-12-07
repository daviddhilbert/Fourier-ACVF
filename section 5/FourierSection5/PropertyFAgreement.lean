import FourierSection5.PropertyFRing
import FourierSection5.BoundedEscape

/-!
# Section 5 over `KRC^⋄`: definable loci of agreement

For a function of `(d, x)`, agreement of its values at `(d, x)` and `(d', x)` persists on a
definable locus in the parameter tuple `(x, d, d')`. Vanishing of an integrable function at
`x` is agreement for all such pairs with `d - d' ∈ 𝒪`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd.PropertyFProof

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : Setting M} {n : ℕ}
local notation "G" => ModelValueGroup M

private def argIndex (n : ℕ) (j : Fin 2) : Fin (1 + n) → Fin (n + 2) :=
  Fin.addCases (fun _ => Fin.natAdd n j) (Fin.castAdd 2)

private def argMap (S : Setting M) (n : ℕ) (j : Fin 2) : Bounded.PullMap (Base S) (n + 2) (1 + n) where
  θ w := w ∘ argIndex n j
  codes w := w ∘ argIndex n j
  codes_def _ := Set.DefinableFun.proj LRV
  codes_eq _ := rfl

/-- The argument `(d, x)` selected from `(x, d, d')`. -/
def leftArg (w : Pt M (n + 2)) : Pt M (1 + n) := w ∘ argIndex n 0

/-- The argument `(d', x)` selected from `(x, d, d')`. -/
def rightArg (w : Pt M (n + 2)) : Pt M (1 + n) := w ∘ argIndex n 1

/-- Agreement of the two values over their joint parameters. -/
def AgreeAt (F : S.Fun (1 + n)) (w : Pt M (n + 2)) : Prop :=
  Agr S.hc (Setting.Fun.value S F (leftArg w)) (Setting.Fun.value S F (rightArg w))

private theorem argBase_le (j : Fin 2) (w : Pt M (n + 2)) :
    Bounded.adjoinPt (Base S) ((argMap S n j).θ w) ⊆ Base (ext0 S w) := by
  apply Set.Subset.trans _ (adjoinPt_subset_ext0 S w)
  rintro b (hb | ⟨i, rfl⟩)
  · exact Or.inl hb
  · exact Or.inr ⟨argIndex n j i, rfl⟩

private theorem jointBase_le (w : Pt M (n + 2)) :
    Bounded.adjoinPt (Base S) w ⊆
      Bounded.adjoinPt (Base S) (leftArg w) ∪ Bounded.adjoinPt (Base S) (rightArg w) := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact Or.inl (Or.inl hb)
  · refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · refine Or.inl (Or.inr ⟨Fin.natAdd 1 k, ?_⟩)
      simp [vfValues, leftArg, argIndex]
    · fin_cases j
      · refine Or.inl (Or.inr ⟨Fin.castAdd n 0, ?_⟩)
        simp [vfValues, leftArg, argIndex]
      · refine Or.inr (Or.inr ⟨Fin.castAdd n 0, ?_⟩)
        simp [vfValues, rightArg, argIndex]

private theorem agreeAt_iff_bc_eq (F : S.Fun (1 + n)) (w : Pt M (n + 2)) :
    AgreeAt F w ↔
      Bounded.baseChangeKRC S.hc G (argBase_le (S := S) 0 w) (Setting.Fun.value S F (leftArg w)) =
        Bounded.baseChangeKRC S.hc G (argBase_le (S := S) 1 w) (Setting.Fun.value S F (rightArg w)) :=
  ⟨fun h => h.bc_eq _ _, fun h => agr_of_bc_eq _ _
    (fun b hb => (ext0_definable S w b hb).mono (jointBase_le w)) h⟩

private abbrev AllPoints (M : Type) [LRV.Structure M] (l : ℕ) := (Set.univ : Set (Pt M l))

private def homFamily (X : Bounded.HomRep (M := M) (Base S) (1 + n)) :
    ObjFam S (AllPoints M (1 + n)) X.1 where
  X := Bounded.GObj.ofObj X.2
  ok a := let Y := Bounded.fibreObject (k := X.1) X.2 a.val
    ⟨Y.proper, Y.formCovariant, Y.finiteRV⟩

private def evalFamily (j : Fin 2) (X : Bounded.HomRep (M := M) (Base S) (1 + n)) :
    Σ k, ObjFam S (AllPoints M (n + 2)) k :=
  ⟨X.1, (homFamily X).pullback (argMap S n j) (fun _ => Set.mem_univ _)⟩

private theorem evalFamily_class (j : Fin 2) (X : Bounded.HomRep (M := M) (Base S) (1 + n))
    (w : AllPoints M (n + 2)) :
    classKR (ext0 S w.val) ((evalFamily j X).2.obj w) =
      Bounded.baseChangeKRC S.hc G (argBase_le (S := S) j w.val)
        (Bounded.valueAt S.hc G (k := X.1) X.2 ((argMap S n j).θ w.val)) := by
  rw [Escape.bc_valueAt]
  have h := (homFamily X).pullback_over (argMap S n j) (fun _ => Set.mem_univ _) w
    (ext0 S w.val) (Set.Subset.rfl)
  rw [ObjFam.over, extObj_refl] at h
  rw [classKR, evalFamily, h, ObjFam.over, ObjFam.obj, extObj_extObj]
  rfl

private theorem evalFamily_sum (j : Fin 2) (L : List (Bounded.HomRep (M := M) (Base S) (1 + n)))
    (w : AllPoints M (n + 2)) :
    familySum (L.map (evalFamily j)) w =
      Bounded.baseChangeKRC S.hc G (argBase_le (S := S) j w.val)
        (L.map (fun X => Bounded.valueAt S.hc G (k := X.1) X.2 ((argMap S n j).θ w.val))).sum := by
  rw [familySum, List.map_map, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left (fun X _ => evalFamily_class j X w)

private theorem agreeAt_iff_familySum (R : Bounded.Rep (M := M) (Base S) (1 + n))
    (w : AllPoints M (n + 2)) :
    AgreeAt (Quotient.mk _ R : S.Fun (1 + n)) w.val ↔
      familySum (R.pos.map (evalFamily 0) ++ R.neg.map (evalFamily 1)) w =
        familySum (R.pos.map (evalFamily 1) ++ R.neg.map (evalFamily 0)) w := by
  rw [agreeAt_iff_bc_eq]
  change Bounded.baseChangeKRC S.hc G (argBase_le (S := S) 0 w.val) (R.value S.hc G (leftArg w.val)) =
    Bounded.baseChangeKRC S.hc G (argBase_le (S := S) 1 w.val) (R.value S.hc G (rightArg w.val)) ↔ _
  simp only [Bounded.Rep.value, map_sub, sub_eq_sub_iff_add_eq_add]
  have append_sum (L R' : List (Σ k, ObjFam S (AllPoints M (n + 2)) k)) :
      familySum (L ++ R') w = familySum L w + familySum R' w := by
    simp only [familySum, List.map_append, List.sum_append]
  simp only [append_sum, evalFamily_sum]
  rfl

theorem agreeAt_on_locus (F : S.Fun (1 + n)) (w : Pt M (n + 2)) (h : AgreeAt F w) :
    OnLocus S w (AgreeAt F) := by
  obtain ⟨R, rfl⟩ := Quotient.exists_rep F
  have hW := univ_definable (Base S) (n + 2)
  obtain ⟨V, hV, hw, hR⟩ := familySum_eq_on_locus hW _ _ ⟨w, Set.mem_univ _⟩
    ((agreeAt_iff_familySum R _).mp h)
  refine ⟨V, hV, hw, fun b hb => ?_⟩
  obtain ⟨hb', hEq⟩ := hR b hb
  exact (agreeAt_iff_familySum R ⟨b, hb'⟩).mpr hEq

private theorem lastSlice_inv_iff (F : S.Fun (1 + n)) (x : Pt M n) :
    Inv (ext0 S x) ooSet (lastSlice S F x) ↔
      ∀ d d' : Pt M 1, d 0 - d' 0 ∈ ooSet →
        Agr S.hc (Setting.Fun.value S F (Fin.append d x)) (Setting.Fun.value S F (Fin.append d' x)) := by
  constructor
  · intro h d d' hdd'
    refine ((lastSlice_value F x d).symm.trans (h d d' hdd') ?_).trans
      (lastSlice_value F x d') ?_
    · rintro b (hb | ⟨i, rfl⟩)
      · exact (ext0_definable S x b hb).mono (fun c hc => Or.inl (adjoinPt_append_right' d x hc))
      · exact Bounded.definable₁_of_mem (Or.inl (Or.inr ⟨Fin.castAdd n i, by simp [vfValues]⟩))
    · rintro b (hb | ⟨i, rfl⟩)
      · exact (ext0_definable S x b hb).mono (fun c hc => Or.inl (adjoinPt_append_right' d x hc))
      · exact Bounded.definable₁_of_mem (Or.inr (Or.inr ⟨Fin.castAdd n i, by simp [vfValues]⟩))
  · intro h d d' hdd'
    exact ((lastSlice_value F x d).trans (h d d' hdd')
      (fun _ hb => Bounded.definable₁_of_mem (Or.inl (adjoinPt_append_dx x d hb)))).trans
      (lastSlice_value F x d').symm (fun _ hb => Bounded.definable₁_of_mem (Or.inr (adjoinPt_append_dx x d' hb)))

omit [M ⊨ Axioms.ACVF] in
private theorem select_append (j : Fin 2) (x : Pt M n) (p : Pt M 2) :
    Fin.append x p ∘ argIndex n j = Fin.append (fun _ : Fin 1 => p j) x := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [argIndex]

private theorem agreeAt_append_iff (F : S.Fun (1 + n)) (x : Pt M n) (p : Pt M 2) :
    AgreeAt F (Fin.append x p) ↔
      Agr S.hc (Setting.Fun.value S F (Fin.append (fun _ : Fin 1 => p 0) x))
        (Setting.Fun.value S F (Fin.append (fun _ : Fin 1 => p 1) x)) :=
  Iff.of_eq (congrArg₂ (fun a b : Pt M (1 + n) =>
    Agr S.hc (Setting.Fun.value S F a) (Setting.Fun.value S F b))
    (select_append 0 x p) (select_append 1 x p))

theorem valueKCC_mk_eq_zero_iff (F : IRep S n) (x : Pt M n) :
    valueKCC (Submodule.Quotient.mk F : IFn S n) x = 0 ↔
      ∀ p : Pt M 2, p 0 - p 1 ∈ ooSet → AgreeAt F.1 (Fin.append x p) := by
  rw [valueKCC_mk, kccAt, Ideal.Quotient.eq_zero_iff_mem, mem_fnVOIdeal, lastSlice_inv_iff]
  constructor
  · intro h p hp
    exact (agreeAt_append_iff F.1 x p).mpr (h (fun _ => p 0) (fun _ => p 1) hp)
  · intro h d d' hdd'
    let p : Pt M 2 := ![d 0, d' 0]
    have hd : (fun _ : Fin 1 => p 0) = d := funext (fun i => congrArg d (Subsingleton.elim 0 i))
    have hd' : (fun _ : Fin 1 => p 1) = d' := funext (fun i => congrArg d' (Subsingleton.elim 0 i))
    exact (congrArg₂ (fun a b : Pt M 1 => Agr S.hc
      (Setting.Fun.value S F.1 (Fin.append a x)) (Setting.Fun.value S F.1 (Fin.append b x))) hd hd').mp
        ((agreeAt_append_iff F.1 x p).mp (h p hdd'))

end FourierSection5.Bdd.PropertyFProof
