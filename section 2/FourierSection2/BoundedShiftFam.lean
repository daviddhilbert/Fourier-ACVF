import FourierSection2.BoundedCancelSum
import FourierSection2.BoundedLabelBound
import FourierSection2.BoundedRelContrAll

/-!
# The shift of a family on a definable set

For a family `Z` over `T`, a `T`-definable set `Bad ⊆ VF` and a point `e` of `T`, the family
`Z.shift Bad e` has the fibre of `Z` at `a + e` for `a ∈ Bad`, and the fibre of `Z` at `a` for
`a ∉ Bad`, with the forms of those fibres (`Fam.mem_shift`, `Fam.shift_form`). Its fibre class at
`a` is the fibre class of `Z` at that point, moved to `T⟨a⟩` (`Fam.fibreCls_shift`).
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
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.Lemma714Schema DiamondIntegral.Section7.Lemma714Reduce

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {T : LRV.Substructure M} {k : ℕ}

/-- The point whose fibre the shifted family has at `a`. -/
def shiftPt (Bad : Set (Fin 1 → VF M)) (e : VF M) (a : Fin 1 → VF M) : Fin 1 → VF M :=
  if a ∈ Bad then a + (fun _ => e) else a

theorem adjoin_shiftPt_subset (Bad : Set (Fin 1 → VF M)) {e : VF M} (he : e.val ∈ (T : Set M)) (a : Fin 1 → VF M) :
    (adjoin T (shiftPt Bad e a) : Set M) ⊆ (adjoin T a : Set M) := by
  unfold shiftPt
  split_ifs
  · exact adjoin_add_subset a _ (fun _ => he)
  · exact subset_rfl

/-- The complement of a definable set of points is definable. -/
theorem vfCompl_definable {S : Set M} {Bad : Set (Fin 1 → VF M)} (hBad : S.Definable LRV (vfValues '' Bad)) :
    S.Definable LRV (vfValues '' Badᶜ) := by
  have h := (vf_univ_definable (n := 1) S).sdiff hBad
  convert h using 1
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, Set.mem_univ _, rfl⟩, fun ⟨b, hb, hbe⟩ => ha ((vfValues_injective hbe) ▸ hb)⟩
  · rintro ⟨⟨a, -, rfl⟩, hnot⟩
    exact ⟨a, fun ha => hnot ⟨a, ha, rfl⟩, rfl⟩

namespace Fam

variable (Z : Fam (M := M) T k) (Bad : Set (Fin 1 → VF M))
  (hBad : (T : Set M).Definable LRV (vfValues '' Bad)) (e : VF M) (he : e.val ∈ (T : Set M))

/-- The shifted set. -/
def shiftAll : DefSet (rawMixedSpace (M := M) 1 Z.r) (T : Set M) :=
  ⟨shiftSet Z.A.carrier Bad (fun _ => e), shiftSet_definable Z.A.carrier Bad e Z.A.definable hBad he⟩

/-- The part of the shifted set outside `Bad`. -/
def shiftOut : DefSet (rawMixedSpace (M := M) 1 Z.r) (T : Set M) :=
  ⟨{q | q ∈ (Z.shiftAll Bad hBad e he).carrier ∧ q.1 ∈ Badᶜ},
    restrict_definable (Z.shiftAll Bad hBad e he) (vfCompl_definable hBad)⟩

/-- The part of the shifted set over `Bad`. -/
def shiftIn : DefSet (rawMixedSpace (M := M) 1 Z.r) (T : Set M) :=
  ⟨{q | q ∈ (Z.shiftAll Bad hBad e he).carrier ∧ q.1 ∈ Bad}, restrict_definable (Z.shiftAll Bad hBad e he) hBad⟩

theorem shiftOut_sub : (Z.shiftOut Bad hBad e he).carrier ⊆ Z.A.carrier := by
  rintro q ⟨hq | hq, hqB⟩
  · exact hq.2
  · exact (hqB hq.1).elim

theorem shiftIn_add (q : Mixed M 1 Z.r) (hq : q ∈ (Z.shiftIn Bad hBad e he).carrier) : addPt e q ∈ Z.A.carrier := by
  obtain ⟨hq | hq, hqB⟩ := hq
  · exact (hq.1 hqB).elim
  · exact hq.2

/-- `(a, t) ↦ (a + e, t)` as a definable map. -/
def addMap (A : DefSet (rawMixedSpace (M := M) 1 Z.r) (T : Set M)) :
    Map A (DefSet.univ (rawMixedSpace (M := M) 1 Z.r) (T : Set M)) :=
  Map.ofCodes A (fun p : Mixed M 1 Z.r => addPt e p) (addCodes e) (addCodes_definable e he)
    (fun cd => (addCodes_decode e cd) ▸ mixedValues_mem_domain _)
    (fun cd => mixedValues_injective ((mixedValues_decode _).trans (addCodes_decode e cd)))

/-- The translation from the part over `Bad` to the family. -/
def shiftMap : Map (Z.shiftIn Bad hBad e he) Z.A :=
  (addMap Z e he (Z.shiftIn Bad hBad e he)).corestrict (fun q => Z.shiftIn_add Bad hBad e he q.val q.property)

/-- The underlying set of the shifted family. -/
def shiftA : DefSet (rawMixedSpace (M := M) 1 Z.r) (T : Set M) :=
  unionSet (Z.shiftOut Bad hBad e he) (Z.shiftIn Bad hBad e he)

theorem shift_disjoint (q : Mixed M 1 Z.r) (h₁ : q ∈ (Z.shiftOut Bad hBad e he).carrier) :
    q ∉ (Z.shiftIn Bad hBad e he).carrier := fun h₂ => h₁.2 h₂.2

theorem mem_shiftA (a : Fin 1 → VF M) (u : Fin Z.r → RVInfinity M) :
    (a, u) ∈ (Z.shiftA Bad hBad e he).carrier ↔ (shiftPt Bad e a, u) ∈ Z.A.carrier := by
  have hs := shiftSet_mem Z.A.carrier Bad (fun _ => e) a u
  unfold shiftPt
  by_cases ha : a ∈ Bad
  · rw [ite_eq_left ha] at hs ⊢
    constructor
    · rintro (⟨-, hq⟩ | ⟨hq, -⟩)
      · exact (hq ha).elim
      · exact hs.mp hq
    · intro h
      exact Or.inr ⟨hs.mpr h, ha⟩
  · rw [ite_eq_right ha] at hs ⊢
    constructor
    · rintro (⟨hq, -⟩ | ⟨-, hq⟩)
      · exact hs.mp hq
      · exact (ha hq).elim
    · intro h
      exact Or.inl ⟨hs.mpr h, ha⟩

theorem shiftA_carrier :
    (Z.shiftA Bad hBad e he).carrier = shiftSet Z.A.carrier Bad (fun _ => e) := by
  ext ⟨a, u⟩
  rw [mem_shiftA, shiftSet_mem]
  unfold shiftPt
  split_ifs <;> rfl

/-- **The shift of a family.** -/
def shift : Fam (M := M) T k where
  r := Z.r
  A := Z.shiftA Bad hBad e he
  ω := glueMap (Z.ω.comp (Map.inclusion (Z.shiftOut_sub Bad hBad e he))) (Z.ω.comp (Z.shiftMap Bad hBad e he))
    (Z.shift_disjoint Bad hBad e he)
  π := Z.π
  fin := fun a t => (Z.fin (shiftPt Bad e a) t).subset
    (fun u hu => ⟨(Z.mem_shiftA Bad hBad e he a u).mp hu.1, hu.2⟩)
  nz := by
    rintro ⟨a, u⟩ hq i
    exact Z.nz _ ((Z.mem_shiftA Bad hBad e he a u).mp hq) i
  rvb := fun a => by
    obtain ⟨γ, hγ⟩ := Z.rvb (shiftPt Bad e a)
    exact ⟨γ, fun u hu i => hγ u ((Z.mem_shiftA Bad hBad e he a u).mp hu) i⟩

theorem mem_shift (a : Fin 1 → VF M) (u : Fin Z.r → RVInfinity M) :
    (a, u) ∈ (Z.shift Bad hBad e he).A.carrier ↔ (shiftPt Bad e a, u) ∈ Z.A.carrier :=
  Z.mem_shiftA Bad hBad e he a u

/-- The form of the shifted family. -/
theorem shift_form (a : Fin 1 → VF M) (u : Fin Z.r → RVInfinity M)
    (h : (a, u) ∈ (Z.shift Bad hBad e he).A.carrier) :
    ((Z.shift Bad hBad e he).ω ⟨(a, u), h⟩).val =
      (Z.ω ⟨(shiftPt Bad e a, u), (Z.mem_shift Bad hBad e he a u).mp h⟩).val := by
  by_cases ha : a ∈ Bad
  · have h2 : (a, u) ∈ (Z.shiftIn Bad hBad e he).carrier := by
      rcases h with h | h
      · exact (h.2 ha).elim
      · exact h
    have e1 := glueMap_right (Z.ω.comp (Map.inclusion (Z.shiftOut_sub Bad hBad e he)))
      (Z.ω.comp (Z.shiftMap Bad hBad e he)) (Z.shift_disjoint Bad hBad e he) (a, u) h2
    refine (congrArg Subtype.val e1).trans ?_
    have hpt : (addPt e ((a, u) : Mixed M 1 Z.r)) = (shiftPt Bad e a, u) := by
      unfold shiftPt addPt
      rw [ite_eq_left ha]
    show (Z.ω ⟨addPt e ((a, u) : Mixed M 1 Z.r), _⟩).val = _
    congr 2
    exact Subtype.ext hpt
  · have h1 : (a, u) ∈ (Z.shiftOut Bad hBad e he).carrier := by
      rcases h with h | h
      · exact h
      · exact (ha h.2).elim
    have e1 := glueMap_left (Z.ω.comp (Map.inclusion (Z.shiftOut_sub Bad hBad e he)))
      (Z.ω.comp (Z.shiftMap Bad hBad e he)) (Z.shift_disjoint Bad hBad e he) (a, u) h1
    refine (congrArg Subtype.val e1).trans ?_
    have hpt : ((a, u) : Mixed M 1 Z.r) = (shiftPt Bad e a, u) := by
      unfold shiftPt
      rw [ite_eq_right ha]
    show (Z.ω ⟨((a, u) : Mixed M 1 Z.r), _⟩).val = _
    congr 2
    exact Subtype.ext hpt

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- **The fibre class of the shifted family** at `a` is the fibre class of the family at `a + e`
or at `a`, moved to `T⟨a⟩`. -/
theorem fibreCls_shift (a : Fin 1 → VF M) :
    (Z.shift Bad hBad e he).fibreCls hc a =
      clsExt (Transfer.ofSubset (B := BT (adjoin T (shiftPt Bad e a))) (C := BT (adjoin T a))
        (adjoin_shiftPt_subset Bad he a) (fun _ h => h)) (Z.fibreCls hc (shiftPt Bad e a)) :=
  cls_fibre_ext hc (Z.shift Bad hBad e he).A (Z.shift Bad hBad e he).ω a Z.A Z.ω (shiftPt Bad e a) Z.π
    ((Z.shift Bad hBad e he).fin a) (Z.shift Bad hBad e he).nz (Z.fin _) Z.nz _
    (fun u => Z.mem_shift Bad hBad e he a u) (fun u h₁ _ => Z.shift_form Bad hBad e he a u h₁)
    ((Z.shift Bad hBad e he).fibre_bounded a) (Z.fibre_bounded _)

end Fam

end FourierSection2.Bounded
