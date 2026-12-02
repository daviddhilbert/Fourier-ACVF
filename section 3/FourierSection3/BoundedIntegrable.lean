import FourierSection3.BoundedReindex

/-!
# Section 3 over `KRC^⋄`: integrable functions and their integrals (Definition 3.8, Proposition 3.9)

In the bounded setting a representative of a function on `VFⁿ` with values in `KCC^⋄` is a function
`F(d, x)` on `VF¹⁺ⁿ` (first coordinate `d`, the `Ω`-variable) that is `𝔐`-invariant in `d`
(`FirstInv mmSet F`). Every such `F` has bounded support, so **every function is integrable**: the
uniform bound of Definition 3.8 holds automatically. Two representatives are equivalent when their
difference is `𝒪`-invariant in `d`.

* `IRep S n`: the representatives; `irepO S n`: those `𝒪`-invariant in `d`;
  `IFn S n = IRep S n ⧸ irepO S n`: **`ifn(VFⁿ) = fn(VFⁿ, KCC^⋄)`**.
* `leb F = ∫ F(d, x) dx` (`Setting.Fun.pint`), a function of `d`; `leb_inv`: `leb` preserves
  invariance in `d`.
* **`integralIFn : IFn S n →ₗ[KRC^⋄] KCC^⋄`**, `∫ f = [leb F]` (Proposition 3.9, `KRC^⋄`-linearity;
  the `KCC^⋄`-linearity is in `BoundedKCCAction`).
* `firstInv_iff_lastSlice`: invariance in `d` is invariance of every last slice `d ↦ F(d, x)`.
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

section Integrable

variable (S : Setting M) {n : ℕ}

/-- **Invariance in the first coordinate**: `F(d, x) = F(d', x)` whenever `d - d' ∈ W`. -/
def FirstInv (W : Set (VF M)) (F : S.Fun (1 + n)) : Prop :=
  ∀ (d d' : Fin 1 → VF M) (x : Fin n → VF M), d 0 - d' 0 ∈ W →
    Agr S.hc (Setting.Fun.value S F (Fin.append d x)) (Setting.Fun.value S F (Fin.append d' x))

variable {S}

theorem FirstInv.add {W : Set (VF M)} {F F' : S.Fun (1 + n)} (hF : FirstInv S W F) (hF' : FirstInv S W F') :
    FirstInv S W (F + F') := fun d d' x h => by
  rw [Setting.Fun.value_add, Setting.Fun.value_add]
  exact (hF d d' x h).add (hF' d d' x h)

theorem firstInv_zero (W : Set (VF M)) : FirstInv S W (0 : S.Fun (1 + n)) := fun d d' x _ => by
  rw [Setting.Fun.value_zero, Setting.Fun.value_zero]
  exact Agr.zero

theorem FirstInv.smul {W : Set (VF M)} (c : KR S) {F : S.Fun (1 + n)} (hF : FirstInv S W F) :
    FirstInv S W (c • F) := fun d d' x h => by
  rw [smul_value, smul_value]
  exact (Agr.scalar _ _ c).mul (hF d d' x h)

theorem FirstInv.mono {W W' : Set (VF M)} (hW : W ⊆ W') {F : S.Fun (1 + n)} (hF : FirstInv S W' F) :
    FirstInv S W F := fun d d' x h => hF d d' x (hW h)

variable (S n)

/-- The functions invariant in the first coordinate. -/
def firstInvSubmodule (W : Set (VF M)) : Submodule (KR S) (S.Fun (1 + n)) where
  carrier := {F | FirstInv S W F}
  zero_mem' := firstInv_zero W
  add_mem' := FirstInv.add
  smul_mem' c _ hF := FirstInv.smul c hF

/-- **Representatives** of functions on `VFⁿ` with values in `KCC^⋄`. -/
abbrev IRep : Type := ↥(firstInvSubmodule S n mmSet)

/-- The representatives that are `𝒪`-invariant in the first coordinate. -/
def irepO : Submodule (KR S) (IRep S n) where
  carrier := {F | FirstInv S ooSet F.1}
  zero_mem' := firstInv_zero ooSet
  add_mem' := FirstInv.add
  smul_mem' c _ hF := FirstInv.smul c hF

/-- **`ifn(VFⁿ) = fn(VFⁿ, KCC^⋄)`**: representatives up to `𝒪`-invariant differences. In the bounded
setting every representative is uniformly bounded, so every function is integrable. -/
abbrev IFn : Type := IRep S n ⧸ irepO S n

variable {S n}

/-- **`leb(F)(d) = ∫ F(d, x) dx`.** -/
def leb (F : S.Fun (1 + n)) : S.Fun 1 := Setting.Fun.pint S (n := 1) (m := n) F

theorem leb_inv {W : Set (VF M)} {F : S.Fun (1 + n)} (hF : FirstInv S W F) : Inv S W (leb F) :=
  fun a a' h => pint_value_agree S F a a' (fun y => hF a a' y h)

theorem leb_add (F F' : S.Fun (1 + n)) : leb (F + F') = leb F + leb F' := Setting.Fun.pint_add F F'

theorem leb_smul (c : KR S) (F : S.Fun (1 + n)) : leb (c • F) = c • leb F := pint_smul c F

variable (S n)

/-- `leb` on representatives, with values in `fn^b(Ω)`. -/
def lebIRep : IRep S n →ₗ[KR S] FnOmega S where
  toFun F := ⟨leb F.1, leb_inv F.2⟩
  map_add' F F' := Subtype.ext (leb_add F.1 F'.1)
  map_smul' c F := Subtype.ext (leb_smul c F.1)

/-- **The integral** `∫ : ifn(VFⁿ) → KCC^⋄`, `∫ f = [leb F]`; `KRC^⋄`-linear. -/
def integralIFn : IFn S n →ₗ[KR S] KCC S :=
  (irepO S n).liftQ ((Ideal.Quotient.mkₐ (KR S) (fnVOIdeal S)).toLinearMap.comp (lebIRep S n)) (by
    intro F hF
    show Ideal.Quotient.mk (fnVOIdeal S) _ = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (leb_inv (S := S) hF))

variable {S n}

theorem integralIFn_mk (F : IRep S n) :
    integralIFn S n (Submodule.Quotient.mk F) = Ideal.Quotient.mk (fnVOIdeal S) ⟨leb F.1, leb_inv F.2⟩ := rfl

/-! ### Invariance through last slices -/

theorem adjoinPt_append_right' (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) x ⊆ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x) :=
  adjoinPt_append_right d x

/-- **Invariance in the first coordinate is invariance of every last slice.** -/
theorem firstInv_iff_lastSlice (W : Set (VF M)) (F : S.Fun (1 + n)) :
    FirstInv S W F ↔ ∀ x, Inv (ext0 S x) W (lastSlice S F x) := by
  constructor
  · intro hF x d d' h
    have e1 := lastSlice_value F x d
    have e2 := lastSlice_value F x d'
    exact (e1.trans (hF d d' x h) (fun b hb => Bounded.definable₁_of_mem (Or.inl (adjoinPt_append_dx x d hb)))).trans
      e2.symm (fun b hb => Bounded.definable₁_of_mem (Or.inr (adjoinPt_append_dx x d' hb)))
  · intro hF d d' x h
    have e1 := (lastSlice_value F x d).symm
    have e2 := lastSlice_value F x d'
    refine (e1.trans (hF x d d' h) ?_).trans e2 ?_
    · rintro b (hb | ⟨i, rfl⟩)
      · exact (ext0_definable S x b hb).mono (fun c hc => Or.inl (adjoinPt_append_right' d x hc))
      · exact Bounded.definable₁_of_mem (Or.inl (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩))
    · rintro b (hb | ⟨i, rfl⟩)
      · exact (ext0_definable S x b hb).mono (fun c hc => Or.inl (adjoinPt_append_right' d x hc))
      · exact Bounded.definable₁_of_mem (Or.inr (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩))

end Integrable

end FourierSection3.Bdd
