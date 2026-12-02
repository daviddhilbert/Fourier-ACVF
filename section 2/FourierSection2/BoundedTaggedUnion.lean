import FourierSection2.BoundedRelabel
import «section 6».NonzeroBranchTags

/-!
# The tagged union of two families

For families `X₁`, `X₂` over `VF` with `k` head-start labels, `Fam.tunion X₁ X₂` has the labels
`(head-start labels, labels of X₁, labels of X₂, tag)`; the points of `X₁` carry the constant `rv(1)`
in the labels of `X₂` and the tag `rv(1)`, the points of `X₂` carry `rv(1)` in the labels of `X₁` and
the tag `rv(-1)`. `Fam.fibreCls_tunion`: the fibre class is the sum of the fibre classes.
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

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {T : LRV.Substructure M} {k : ℕ}

namespace Fam

variable (X₁ X₂ : Fam (M := M) T k)

/-- The labels of `X₁` inside the labels of the union. -/
def tι₁ : Fin (k + (X₁.r + X₂.r) + 1) → Option (Fin X₁.r) :=
  Fin.addCases (Fin.addCases (fun j => some (X₁.π j)) (Fin.addCases (fun i => some i) (fun _ => none)))
    (fun _ => none)

/-- The labels of `X₂` inside the labels of the union. -/
def tι₂ : Fin (k + (X₁.r + X₂.r) + 1) → Option (Fin X₂.r) :=
  Fin.addCases (Fin.addCases (fun j => some (X₂.π j)) (Fin.addCases (fun _ => none) (fun i => some i)))
    (fun _ => none)

/-- The constants on the side of `X₁`: all `rv(1)`. -/
def tc₁ : Fin (k + (X₁.r + X₂.r) + 1) → RVInfinity M := fun _ => branchTag false

/-- The constants on the side of `X₂`: `rv(1)`, and the tag `rv(-1)`. -/
def tc₂ : Fin (k + (X₁.r + X₂.r) + 1) → RVInfinity M :=
  Fin.addCases (fun _ => branchTag false) (fun _ => branchTag true)

def tκ₁ (i : Fin X₁.r) : Fin (k + (X₁.r + X₂.r) + 1) := Fin.castAdd 1 (Fin.natAdd k (Fin.castAdd X₂.r i))

def tκ₂ (i : Fin X₂.r) : Fin (k + (X₁.r + X₂.r) + 1) := Fin.castAdd 1 (Fin.natAdd k (Fin.natAdd X₁.r i))

/-- The head-start labels of the union. -/
def tπ (j : Fin k) : Fin (k + (X₁.r + X₂.r) + 1) := Fin.castAdd 1 (Fin.castAdd (X₁.r + X₂.r) j)

/-- The tag. -/
def ttag : Fin (k + (X₁.r + X₂.r) + 1) := Fin.natAdd (k + (X₁.r + X₂.r)) 0

theorem tι₁_κ (i : Fin X₁.r) : tι₁ X₁ X₂ (tκ₁ X₁ X₂ i) = some i := by
  simp [tι₁, tκ₁, Fin.addCases_left, Fin.addCases_right]

theorem tι₂_κ (i : Fin X₂.r) : tι₂ X₁ X₂ (tκ₂ X₁ X₂ i) = some i := by
  simp [tι₂, tκ₂, Fin.addCases_left, Fin.addCases_right]

theorem tι₁_π (j : Fin k) : tι₁ X₁ X₂ (tπ X₁ X₂ j) = some (X₁.π j) := by
  simp [tι₁, tπ, Fin.addCases_left]

theorem tι₂_π (j : Fin k) : tι₂ X₁ X₂ (tπ X₁ X₂ j) = some (X₂.π j) := by
  simp [tι₂, tπ, Fin.addCases_left]

theorem tι₁_tag : tι₁ X₁ X₂ (ttag X₁ X₂) = none := by
  simp [tι₁, ttag, Fin.addCases_right]

theorem tι₂_tag : tι₂ X₁ X₂ (ttag X₁ X₂) = none := by
  simp [tι₂, ttag, Fin.addCases_right]

theorem tc₂_tag : tc₂ (M := M) X₁ X₂ (ttag X₁ X₂) = branchTag true := by
  simp [tc₂, ttag, Fin.addCases_right]

theorem tc₂_value (j : Fin (k + (X₁.r + X₂.r) + 1)) : Values.vrv (tc₂ (M := M) X₁ X₂ j) = (1 : Gamma M).val := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [tc₂, Fin.addCases_left]
    exact branchTag_value false
  · simp only [tc₂, Fin.addCases_right]
    exact branchTag_value true

theorem tc₂_definable (j : Fin (k + (X₁.r + X₂.r) + 1)) :
    (T : Set M).DefinableFun LRV (fun _ : Fin 1 ⊕ Fin X₂.r → M => (tc₂ (M := M) X₁ X₂ j).val) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [tc₂, Fin.addCases_left]
    exact branchTag_definable _ false
  · simp only [tc₂, Fin.addCases_right]
    exact branchTag_definable _ true

/-- The copy of `X₁` in the union. -/
def tleft : Fam (M := M) T k :=
  X₁.relabel (k + (X₁.r + X₂.r) + 1) (tι₁ X₁ X₂) (tc₁ X₁ X₂) (fun _ => branchTag_definable _ false)
    (fun _ => branchTag_value false) (tκ₁ X₁ X₂) (tι₁_κ X₁ X₂) (tπ X₁ X₂) (tι₁_π X₁ X₂)

/-- The copy of `X₂` in the union. -/
def tright : Fam (M := M) T k :=
  X₂.relabel (k + (X₁.r + X₂.r) + 1) (tι₂ X₁ X₂) (tc₂ X₁ X₂) (tc₂_definable X₁ X₂)
    (tc₂_value X₁ X₂) (tκ₂ X₁ X₂) (tι₂_κ X₁ X₂) (tπ X₁ X₂) (tι₂_π X₁ X₂)

theorem tleft_tag (q : Mixed M 1 (k + (X₁.r + X₂.r) + 1)) (hq : q ∈ (tleft X₁ X₂).A.carrier) :
    q.2 (ttag X₁ X₂) = branchTag false := by
  have h := ((mem_relabelSet_iff (tι₁ X₁ X₂) (tc₁ X₁ X₂) (tκ₁ X₁ X₂) (tι₁_κ X₁ X₂)
    (fun _ => branchTag_definable _ false) X₁.A q.1 q.2).mp hq).2
  have e := congrFun h (ttag X₁ X₂)
  rw [e]
  show ((tι₁ X₁ X₂ (ttag X₁ X₂)).elim (tc₁ X₁ X₂ (ttag X₁ X₂)) (q.2 ∘ tκ₁ X₁ X₂)) = _
  rw [tι₁_tag]
  rfl

theorem tright_tag (q : Mixed M 1 (k + (X₁.r + X₂.r) + 1)) (hq : q ∈ (tright X₁ X₂).A.carrier) :
    q.2 (ttag X₁ X₂) = branchTag true := by
  have h := ((mem_relabelSet_iff (tι₂ X₁ X₂) (tc₂ X₁ X₂) (tκ₂ X₁ X₂) (tι₂_κ X₁ X₂)
    (tc₂_definable X₁ X₂) X₂.A q.1 q.2).mp hq).2
  have e := congrFun h (ttag X₁ X₂)
  rw [e]
  show ((tι₂ X₁ X₂ (ttag X₁ X₂)).elim (tc₂ X₁ X₂ (ttag X₁ X₂)) (q.2 ∘ tκ₂ X₁ X₂)) = _
  rw [tι₂_tag, ← tc₂_tag X₁ X₂]
  rfl

variable (h00 : M ⊨ Axioms.ACVF00)

include h00 in
theorem tdisjoint (q : Mixed M 1 (k + (X₁.r + X₂.r) + 1)) (h₁ : q ∈ (tleft X₁ X₂).A.carrier) :
    q ∉ (tright X₁ X₂).A.carrier := by
  intro h₂
  have e := (tleft_tag X₁ X₂ q h₁).symm.trans (tright_tag X₁ X₂ q h₂)
  cases branchTag_injective h00 e

/-- **The tagged union.** -/
def tunion : Fam (M := M) T k :=
  (tleft X₁ X₂).dunion (tright X₁ X₂).A (tright X₁ X₂).ω (tright X₁ X₂).fin (tright X₁ X₂).nz
    (tright X₁ X₂).rvb (tdisjoint X₁ X₂ h00)

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- **The fibre class of the tagged union is the sum of the fibre classes.** -/
theorem fibreCls_tunion (a : Fin 1 → VF M) :
    (tunion X₁ X₂ h00).fibreCls hc a = X₁.fibreCls hc a + X₂.fibreCls hc a := by
  have h := fibreCls_dunion hc (tleft X₁ X₂) (tright X₁ X₂).A (tright X₁ X₂).ω (tright X₁ X₂).fin
    (tright X₁ X₂).nz (tright X₁ X₂).rvb (tdisjoint X₁ X₂ h00) a
  have e1 : (tleft X₁ X₂).fibreCls hc a = X₁.fibreCls hc a := fibreCls_relabel hc X₁ _ _ _ _ _ _ _ _ _ a
  have e2 : (tright X₁ X₂).fibreCls hc a = X₂.fibreCls hc a := fibreCls_relabel hc X₂ _ _ _ _ _ _ _ _ _ a
  rw [← e1, ← e2]
  exact h

end Fam

end FourierSection2.Bounded
