import FourierSection2.BoundedSupplementLibrary

/-!
# Comparing settings: inclusions of bases and base change of functions

* `Setting.extendVF_base_subset`: if every coordinate of `b` is definable over `S ∪ {c}`, the base of `S⟨b⟩` is
  contained in the base of `S⟨c⟩`.
* `Setting.Fun.bc h f`: for settings `S₁`, `S₂` with `S₁.base ⊆ S₂.base`, the base change of a function (each term
  of a representative extended to the larger base). `Fun.bc_value`: its value at `y` is the base change of the
  value; `Fun.integral_bc`: its integral is the base change of the integral.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension
open DiamondIntegral.Section7.LiftClasses DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.RealBase

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- **A point definable over `S ∪ {c}` lies in the base of `S⟨c⟩`.** -/
theorem mem_extendVF_base (S : Setting M) {q : ℕ} (c : Fin q → VF M) (v : VF M)
    (h : (Bounded.adjoinPt (S.C.base : Set M) c).Definable₁ LRV {v.val}) :
    v.val ∈ ((S.extendVF c).C.base : Set M) := by
  have h1 : DefinableOverBase (⟨Bounded.adjoinPt (S.C.base : Set M) c, ∅⟩ : Base (M := M))
      (fun _ : Fin 1 => SortTag.vf) {z : Fin 1 → M | z 0 ∈ ({v.val} : Set M)} :=
    (RealBase.real_base_iff S.hc).mpr ⟨h, fun z hz i => by
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      show iVF (z 0)
      have hz' : z 0 = v.val := hz
      rw [hz']
      exact v.property⟩
  have h2 : DefinableOverBase
      (⟨S.base.real ∪ Set.range (fun j : Fin q => (c j).val), S.base.gamma ∪ ∅⟩ : Base (M := M))
      (fun _ : Fin 1 => SortTag.vf) {z : Fin 1 → M | z 0 ∈ ({v.val} : Set M)} :=
    h1.mono (fun x hx => hx) (Set.empty_subset _)
  exact ⟨.vf, h2⟩

/-- **`S⟨b⟩ ⊆ S⟨c⟩`** when every coordinate of `b` is definable over `S ∪ {c}`. -/
theorem extendVF_base_subset (S : Setting M) {p q : ℕ} (b : Fin p → VF M) (c : Fin q → VF M)
    (h : ∀ i, (Bounded.adjoinPt (S.C.base : Set M) c).Definable₁ LRV {(b i).val}) :
    ((S.extendVF b).C.base : Set M) ⊆ ((S.extendVF c).C.base : Set M) := by
  have hmono := (closureBase_mono
    (B := (⟨S.base.real ∪ Set.range (fun j => (b j).val), S.base.gamma ∪ ∅⟩ : Base (M := M)))
    (C := closureBase (⟨S.base.real ∪ Set.range (fun j => (c j).val), S.base.gamma ∪ ∅⟩ : Base (M := M))) ?_ ?_).1
  · rw [closureBase_idempotent] at hmono
    exact hmono
  · rintro x (hx | ⟨j, rfl⟩)
    · exact (subset_closureBase _).1 (Or.inl hx)
    · exact S.mem_extendVF_base c (b j) (h j)
  · exact fun γ hγ => (subset_closureBase _).2 hγ

/-! ### Base change of functions -/

section BC

variable {S₁ S₂ : Setting M} (h : (S₁.C.base : Set M) ⊆ (S₂.C.base : Set M)) {n : ℕ}

include h in
theorem adjoinPt_mono_base (y : Fin n → VF M) :
    Bounded.adjoinPt (S₁.C.base : Set M) y ⊆ Bounded.adjoinPt (S₂.C.base : Set M) y :=
  Set.union_subset_union_left _ h

/-- The base change of a term. -/
def bcHom (X : Bounded.HomRep (M := M) (S₁.C.base : Set M) n) : Bounded.HomRep (M := M) (S₂.C.base : Set M) n :=
  ⟨X.1, Bounded.extObj h X.2⟩

/-- The base change of a representative. -/
def bcRep (R : Bounded.Rep (M := M) (S₁.C.base : Set M) n) : Bounded.Rep (M := M) (S₂.C.base : Set M) n :=
  ⟨R.pos.map (bcHom h), R.neg.map (bcHom h)⟩

theorem fibre_extObj {k : ℕ} (X : VFObject (M := M) (S₁.C.base : Set M) (n + k)) (y : Fin n → VF M) :
    Bounded.fibreObject (Bounded.extObj h X) y = Bounded.extObj (adjoinPt_mono_base h y) (Bounded.fibreObject X y) :=
  Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

theorem valueAt_extObj {k : ℕ} (X : VFObject (M := M) (S₁.C.base : Set M) (n + k)) (y : Fin n → VF M) :
    Bounded.valueAt S₂.hc (ModelValueGroup M) (Bounded.extObj h X) y =
      Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) (adjoinPt_mono_base h y)
        (Bounded.valueAt S₁.hc (ModelValueGroup M) X y) := by
  show Bounded.toKRC S₂.hc (ModelValueGroup M) _ (Bounded.cls S₂.hc (Bounded.fibreObject (Bounded.extObj h X) y)) =
    Bounded.toKRC S₁.hc (ModelValueGroup M) _ (Bounded.baseChange S₁.hc (ModelValueGroup M) _
      (Bounded.cls S₁.hc (Bounded.fibreObject X y)))
  rw [Bounded.baseChange_cls, fibre_extObj]

theorem bcRep_value (R : Bounded.Rep (M := M) (S₁.C.base : Set M) n) (y : Fin n → VF M) :
    (bcRep h R).value S₂.hc (ModelValueGroup M) y =
      Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) (adjoinPt_mono_base h y) (R.value S₁.hc (ModelValueGroup M) y) := by
  have e : ∀ L : List (Bounded.HomRep (M := M) (S₁.C.base : Set M) n),
      ((L.map (bcHom h)).map fun X => Bounded.valueAt S₂.hc (ModelValueGroup M) X.2 y).sum =
        Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) (adjoinPt_mono_base h y)
          (L.map fun X => Bounded.valueAt S₁.hc (ModelValueGroup M) X.2 y).sum := by
    intro L
    rw [map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => valueAt_extObj h X.2 y))
  show ((R.pos.map (bcHom h)).map fun X => Bounded.valueAt S₂.hc (ModelValueGroup M) X.2 y).sum -
      ((R.neg.map (bcHom h)).map fun X => Bounded.valueAt S₂.hc (ModelValueGroup M) X.2 y).sum = _
  rw [e, e]
  show _ = Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) _ (((R.pos.map fun X => Bounded.valueAt S₁.hc
    (ModelValueGroup M) X.2 y).sum) - ((R.neg.map fun X => Bounded.valueAt S₁.hc (ModelValueGroup M) X.2 y).sum))
  rw [map_sub]

theorem bcRep_integral (R : Bounded.Rep (M := M) (S₁.C.base : Set M) n) :
    (bcRep h R).integral S₂.hc (ModelValueGroup M) =
      Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) h (R.integral S₁.hc (ModelValueGroup M)) := by
  have e : ∀ L : List (Bounded.HomRep (M := M) (S₁.C.base : Set M) n),
      ((L.map (bcHom h)).map fun X => Bounded.integral S₂.hc (ModelValueGroup M) X.2).sum =
        Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) h
          (L.map fun X => Bounded.integral S₁.hc (ModelValueGroup M) X.2).sum := by
    intro L
    rw [map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left (fun X _ => ?_))
    show Bounded.toKRC S₂.hc (ModelValueGroup M) _ (Bounded.cls S₂.hc (Bounded.extObj h X.2)) =
      Bounded.toKRC S₁.hc (ModelValueGroup M) _ (Bounded.baseChange S₁.hc (ModelValueGroup M) h
        (Bounded.cls S₁.hc X.2))
    rw [Bounded.baseChange_cls]
  show ((R.pos.map (bcHom h)).map fun X => Bounded.integral S₂.hc (ModelValueGroup M) X.2).sum -
      ((R.neg.map (bcHom h)).map fun X => Bounded.integral S₂.hc (ModelValueGroup M) X.2).sum = _
  rw [e, e]
  show _ = Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) h (((R.pos.map fun X => Bounded.integral S₁.hc
    (ModelValueGroup M) X.2).sum) - ((R.neg.map fun X => Bounded.integral S₁.hc (ModelValueGroup M) X.2).sum))
  rw [map_sub]

/-- **The base change of a function** from `S₁` to `S₂` (`S₁.base ⊆ S₂.base`). -/
def Fun.bc (f : S₁.Fun n) : S₂.Fun n :=
  Quotient.map (bcRep h) (fun R R' hR y => by rw [bcRep_value, bcRep_value, hR y]) f

/-- **The value of the base change is the base change of the value.** -/
theorem Fun.bc_value (f : S₁.Fun n) (y : Fin n → VF M) :
    Fun.value S₂ (Fun.bc h f) y =
      Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) (adjoinPt_mono_base h y) (Fun.value S₁ f y) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact bcRep_value h R y

/-- **The integral of the base change is the base change of the integral.** -/
theorem Fun.integral_bc (f : S₁.Fun n) :
    Fun.integral S₂ (Fun.bc h f) = Bounded.baseChangeKRC S₁.hc (ModelValueGroup M) h (Fun.integral S₁ f) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact bcRep_integral h R

end BC

end FourierSection2.Setting
