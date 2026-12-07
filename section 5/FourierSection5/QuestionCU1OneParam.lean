import FourierSection5.QuestionCU1Control
import FourierSection2.BoundedRVCode

/-!
# Polynomial control for one-parameter families with a proper total representative
-/

set_option autoImplicit false
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private abbrev Base (S : Setting M) : Set M := S.C.base
local notation "G" => ModelValueGroup M
local notation "rvFibre" => SpecialTransformations.Section8.rvFibre

private theorem lemmaU1KR_oneParam_of_rep (S : Setting M) {k : ℕ}
    {W : Set (Fin 1 → VF M)} (F : ObjFam S W k)
    (X : VFObject (M := M) (Base S) (1 + k))
    (hX : ∀ a : W, Bounded.fibreObject X a.val = F.X.fibre a.val (F.ok a)) :
    RVControlled S W (fun a b =>
      let T := joint S a.val b.val
      classKR T (F.over a T (ext0_left_le (S := S) a.val b.val)) =
        classKR T (F.over b T (ext0_right_le (S := S) a.val b.val))) := by
  obtain ⟨m, c, hc, hgraph, _, hvalue⟩ := S.exists_rv_code X
  let idx : Fin (m + 1) → Fin 1 ⊕ Fin m := Fin.cases (.inl 0) Sum.inr
  let D : Set (Fin 1 ⊕ Fin m → M) :=
    {z | z ∘ idx ∈ BallFibreConstancy.graph c}
  have hD : (Base S).Definable LRV D := hgraph.preimage_comp idx
  have hmem (a : Fin 1 → VF M) (t : Fin m → CanonicalRV.RVSort M) :
      t ∈ rvFibre D a ↔ (fun i => (t i).val) ∈ c (a 0) := by
    have hcoords : Sum.elim (vfValues a) (fun i => (t i).val) ∘ idx =
        Fin.cons (a 0).val (fun i => (t i).val) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [idx, vfValues]
      · simp [idx]
    change Sum.elim (vfValues a) (fun i => (t i).val) ∘ idx ∈
      BallFibreConstancy.graph c ↔ _
    rw [hcoords, BallFibreConstancy.mem_graph]
  obtain ⟨N, P, hP, hrows⟩ := rvControlled_rvFibre S W D hD
  refine ⟨N, P, hP, fun a b hab => ?_⟩
  have hrow := hrows a b hab
  have hsub (u v : W) (hrow : rvFibre D u.val = rvFibre D v.val) :
      c (u.val 0) ⊆ c (v.val 0) := by
    intro ys hys
    let t : Fin m → CanonicalRV.RVSort M := fun i => ⟨ys i, hc (u.val 0) ys hys i⟩
    have ht : t ∈ rvFibre D u.val := (hmem u.val t).mpr hys
    rw [hrow] at ht
    exact (hmem v.val t).mp ht
  have hcodes := Set.Subset.antisymm (hsub a b hrow) (hsub b a hrow.symm)
  have ha : (fun _ : Fin 1 => a.val 0) = a.val :=
    funext (fun i => congrArg a.val (Subsingleton.elim 0 i))
  have hb : (fun _ : Fin 1 => b.val 0) = b.val :=
    funext (fun i => congrArg b.val (Subsingleton.elim 0 i))
  have hv := hvalue (a.val 0) (b.val 0) hcodes
  rw [ha, hb] at hv
  have he := baseChangeKRC_eq_of_eq S.hc G Set.subset_union_left Set.subset_union_right
    (jointBase_subset S a.val b.val) hv
  simpa only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls, hX,
    classKR, ObjFam.over, ObjFam.obj, Bounded.extObj_comp] using he

/-- The class form of Lemma U1 for a one-parameter family given by a proper total object. -/
theorem lemmaU1KR_oneParam_of_total (S : Setting M) {k : ℕ}
    {W : Set (Fin 1 → VF M)} (F : ObjFam S W k)
    (X : VFObject (M := M) (Base S) (1 + k)) (hX : F.X = Bounded.GObj.ofObj X) :
    RVControlled S W (fun a b =>
      let T := joint S a.val b.val
      classKR T (F.over a T (ext0_left_le (S := S) a.val b.val)) =
        classKR T (F.over b T (ext0_right_le (S := S) a.val b.val))) := by
  refine lemmaU1KR_oneParam_of_rep S F X (fun a => ?_)
  generalize F.ok a = h
  revert h
  rw [hX]
  intro h
  exact Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

/-- The class form of Lemma U1 for a one-parameter family whose truncation to its parameter
domain is proper over the base. -/
theorem lemmaU1KR_oneParam_of_properOn (S : Setting M) {k : ℕ}
    {W : Set (Fin 1 → VF M)} (hW : (Base S).Definable LRV (vfValues '' W))
    (F : ObjFam S W k) (hProper : F.X.ProperOn Set.Subset.rfl W hW) :
    RVControlled S W (fun a b =>
      let T := joint S a.val b.val
      classKR T (F.over a T (ext0_left_le (S := S) a.val b.val)) =
        classKR T (F.over b T (ext0_right_le (S := S) a.val b.val))) := by
  refine lemmaU1KR_oneParam_of_rep S F (F.X.truncOf Set.Subset.rfl W hW hProper)
    (fun a => ?_)
  rw [F.X.fibreObject_truncOf Set.Subset.rfl W hW hProper a.property (F.ok a)]
  exact Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.lemmaU1KR_oneParam_of_total
#print axioms FourierSection5.Bdd.lemmaU1KR_oneParam_of_properOn
