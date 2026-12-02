import FourierSection3.BoundedSmul

/-!
# Section 3 over `KRC^⋄`: agreement of values over different parameter sets

The values of a function at two points lie in the rings `KRC^⋄` over two different sets of
parameters. `Agr x y` says that `x ∈ KRC^⋄(A)` and `y ∈ KRC^⋄(B)` have the same image over `A ∪ B`.

* `Agr.refl`, `Agr.symm`, `Agr.mono`, `Agr.bc`, and the ring operations (`Agr.add`, `Agr.mul`, …).
* `Agr.trans`: transitivity, when the middle set of parameters is definable over the outer ones.
* `agr_of_bc_eq`: equality over a larger set whose elements are definable over `A ∪ B` gives
  agreement.
* Term closure: `vf_add_mem_closure`, `vf_neg_mem_closure`, `vf_mul_mem_closure'`, and
  `definable_of_closure`, for points obtained from others by field operations.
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

section Agree

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {A B C : Set M}

/-- **Agreement**: `x` over `A` and `y` over `B` have the same image over `A ∪ B`. -/
def Agr (x : Bounded.KRCD hc G A) (y : Bounded.KRCD hc G B) : Prop :=
  Bounded.baseChangeKRC hc G (Set.subset_union_left : A ⊆ A ∪ B) x =
    Bounded.baseChangeKRC hc G (Set.subset_union_right : B ⊆ A ∪ B) y

variable {hc}

theorem Agr.refl (x : Bounded.KRCD hc G A) : Agr hc x x := rfl

theorem Agr.bc_eq {x : Bounded.KRCD hc G A} {y : Bounded.KRCD hc G B} (h : Agr hc x y) {U : Set M}
    (hA : A ⊆ U) (hB : B ⊆ U) : Bounded.baseChangeKRC hc G hA x = Bounded.baseChangeKRC hc G hB y := by
  have hU : A ∪ B ⊆ U := Set.union_subset hA hB
  have e1 := baseChangeKRC_baseChangeKRC hc G (Set.subset_union_left : A ⊆ A ∪ B) hU x
  have e2 := baseChangeKRC_baseChangeKRC hc G (Set.subset_union_right : B ⊆ A ∪ B) hU y
  rw [baseChangeKRC_congr hc G hA (Set.subset_union_left.trans hU), ← e1,
    baseChangeKRC_congr hc G hB (Set.subset_union_right.trans hU), ← e2]
  exact congrArg _ h

theorem agr_of_bc_eq {x : Bounded.KRCD hc G A} {y : Bounded.KRCD hc G B} {U : Set M}
    (hA : A ⊆ U) (hB : B ⊆ U) (hdef : ∀ b ∈ U, (A ∪ B).Definable₁ LRV {b})
    (h : Bounded.baseChangeKRC hc G hA x = Bounded.baseChangeKRC hc G hB y) : Agr hc x y :=
  baseChangeKRC_eq_of_definable hc G Set.subset_union_left Set.subset_union_right
    (Set.union_subset hA hB) hdef h

theorem Agr.symm {x : Bounded.KRCD hc G A} {y : Bounded.KRCD hc G B} (h : Agr hc x y) : Agr hc y x :=
  (h.bc_eq Set.subset_union_right Set.subset_union_left).symm

theorem Agr.of_eq {x y : Bounded.KRCD hc G A} (h : x = y) : Agr hc x y := h ▸ Agr.refl x

/-- A value agrees with its base change. -/
theorem Agr.bc (hAB : A ⊆ B) (x : Bounded.KRCD hc G A) : Agr hc (Bounded.baseChangeKRC hc G hAB x) x := by
  show Bounded.baseChangeKRC hc G _ (Bounded.baseChangeKRC hc G hAB x) = _
  rw [baseChangeKRC_baseChangeKRC]

theorem Agr.mono {A' B' : Set M} (hA : A ⊆ A') (hB : B ⊆ B') {x : Bounded.KRCD hc G A}
    {y : Bounded.KRCD hc G B} (h : Agr hc x y) :
    Agr hc (Bounded.baseChangeKRC hc G hA x) (Bounded.baseChangeKRC hc G hB y) := by
  show Bounded.baseChangeKRC hc G _ (Bounded.baseChangeKRC hc G hA x) =
    Bounded.baseChangeKRC hc G _ (Bounded.baseChangeKRC hc G hB y)
  rw [baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
  exact h.bc_eq _ _

theorem Agr.mono_left {A' : Set M} (hA : A ⊆ A') {x : Bounded.KRCD hc G A} {y : Bounded.KRCD hc G B}
    (h : Agr hc x y) : Agr hc (Bounded.baseChangeKRC hc G hA x) y := by
  have h' := h.mono hA subset_rfl
  rwa [baseChangeKRC_refl] at h'

theorem Agr.mono_right {B' : Set M} (hB : B ⊆ B') {x : Bounded.KRCD hc G A} {y : Bounded.KRCD hc G B}
    (h : Agr hc x y) : Agr hc x (Bounded.baseChangeKRC hc G hB y) := by
  have h' := h.mono subset_rfl hB
  rwa [baseChangeKRC_refl] at h'

/-- **Transitivity**, when the middle parameters are definable over the outer ones. -/
theorem Agr.trans {x : Bounded.KRCD hc G A} {y : Bounded.KRCD hc G B} {z : Bounded.KRCD hc G C}
    (h₁ : Agr hc x y) (h₂ : Agr hc y z) (hdef : ∀ b ∈ B, (A ∪ C).Definable₁ LRV {b}) : Agr hc x z := by
  have hA : A ⊆ A ∪ B ∪ C := fun b hb => Or.inl (Or.inl hb)
  have hB : B ⊆ A ∪ B ∪ C := fun b hb => Or.inl (Or.inr hb)
  have hC : C ⊆ A ∪ B ∪ C := fun b hb => Or.inr hb
  refine agr_of_bc_eq hA hC ?_ ((h₁.bc_eq hA hB).trans (h₂.bc_eq hB hC))
  rintro b ((hb | hb) | hb)
  · exact Bounded.definable₁_of_mem (Or.inl hb)
  · exact hdef b hb
  · exact Bounded.definable₁_of_mem (Or.inr hb)

/-- Transitivity when the middle parameters lie in the outer ones. -/
theorem Agr.trans_sub {x : Bounded.KRCD hc G A} {y : Bounded.KRCD hc G B} {z : Bounded.KRCD hc G C}
    (h₁ : Agr hc x y) (h₂ : Agr hc y z) (hsub : B ⊆ A ∪ C) : Agr hc x z :=
  h₁.trans h₂ (fun b hb => Bounded.definable₁_of_mem (hsub hb))

theorem Agr.add {x x' : Bounded.KRCD hc G A} {y y' : Bounded.KRCD hc G B} (h : Agr hc x y)
    (h' : Agr hc x' y') : Agr hc (x + x') (y + y') := by
  show Bounded.baseChangeKRC hc G _ (x + x') = Bounded.baseChangeKRC hc G _ (y + y')
  rw [map_add, map_add, h, h']

theorem Agr.mul {x x' : Bounded.KRCD hc G A} {y y' : Bounded.KRCD hc G B} (h : Agr hc x y)
    (h' : Agr hc x' y') : Agr hc (x * x') (y * y') := by
  show Bounded.baseChangeKRC hc G _ (x * x') = Bounded.baseChangeKRC hc G _ (y * y')
  rw [map_mul, map_mul, h, h']

theorem Agr.neg {x : Bounded.KRCD hc G A} {y : Bounded.KRCD hc G B} (h : Agr hc x y) :
    Agr hc (-x) (-y) := by
  show Bounded.baseChangeKRC hc G _ (-x) = Bounded.baseChangeKRC hc G _ (-y)
  rw [map_neg, map_neg, h]

theorem Agr.sub {x x' : Bounded.KRCD hc G A} {y y' : Bounded.KRCD hc G B} (h : Agr hc x y)
    (h' : Agr hc x' y') : Agr hc (x - x') (y - y') := by
  show Bounded.baseChangeKRC hc G _ (x - x') = Bounded.baseChangeKRC hc G _ (y - y')
  rw [map_sub, map_sub, h, h']

theorem Agr.zero : Agr hc (0 : Bounded.KRCD hc G A) (0 : Bounded.KRCD hc G B) := by
  show Bounded.baseChangeKRC hc G _ 0 = Bounded.baseChangeKRC hc G _ 0
  rw [map_zero, map_zero]

theorem Agr.one : Agr hc (1 : Bounded.KRCD hc G A) (1 : Bounded.KRCD hc G B) := by
  show Bounded.baseChangeKRC hc G _ 1 = Bounded.baseChangeKRC hc G _ 1
  rw [map_one, map_one]

/-- Scalars of a common base agree. -/
theorem Agr.scalar {S₀ : Set M} (hA : S₀ ⊆ A) (hB : S₀ ⊆ B) (c : Bounded.KRCD hc G S₀) :
    Agr hc (Bounded.baseChangeKRC hc G hA c) (Bounded.baseChangeKRC hc G hB c) := by
  show Bounded.baseChangeKRC hc G _ (Bounded.baseChangeKRC hc G hA c) =
    Bounded.baseChangeKRC hc G _ (Bounded.baseChangeKRC hc G hB c)
  rw [baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]

end Agree

/-! ### Points obtained by field operations -/

section Closure

theorem vf_add_mem_closure {Y : Set M} {x v : VF M} (hx : x.val ∈ Substructure.closure LRV Y)
    (hv : v.val ∈ Substructure.closure LRV Y) : (x + v).val ∈ Substructure.closure LRV Y :=
  (Substructure.closure LRV Y).fun_mem Fn.vfAdd ![x.val, v.val] (by
    intro i
    fin_cases i
    · exact hx
    · exact hv)

theorem vf_neg_mem_closure {Y : Set M} {v : VF M} (hv : v.val ∈ Substructure.closure LRV Y) :
    (-v).val ∈ Substructure.closure LRV Y :=
  (Substructure.closure LRV Y).fun_mem Fn.vfNeg ![v.val] (by
    intro i
    fin_cases i
    exact hv)

theorem vf_mul_mem_closure' {Y : Set M} {x v : VF M} (hx : x.val ∈ Substructure.closure LRV Y)
    (hv : v.val ∈ Substructure.closure LRV Y) : (x * v).val ∈ Substructure.closure LRV Y :=
  (Substructure.closure LRV Y).fun_mem Fn.vfMul ![x.val, v.val] (by
    intro i
    fin_cases i
    · exact hx
    · exact hv)

theorem vf_sub_mem_closure' {Y : Set M} {x v : VF M} (hx : x.val ∈ Substructure.closure LRV Y)
    (hv : v.val ∈ Substructure.closure LRV Y) : (x - v).val ∈ Substructure.closure LRV Y := by
  rw [sub_eq_add_neg]
  exact vf_add_mem_closure hx (vf_neg_mem_closure hv)

theorem definable_of_closure {Y : Set M} {b : M} (h : b ∈ Substructure.closure LRV Y) :
    Y.Definable₁ LRV {b} :=
  IntegrationInACVF.Section7.definable_singleton_mem_termClosure h

/-- The coordinates of a point all lie in the term closure of a set: then the set `S ∪ {p}` is
definable over it, elementwise. -/
theorem adjoinPt_definable {S Y : Set M} (hS : S ⊆ Y) {n : ℕ} (p : Fin n → VF M)
    (hp : ∀ i, (p i).val ∈ Substructure.closure LRV Y) :
    ∀ b ∈ Bounded.adjoinPt S p, Y.Definable₁ LRV {b} := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact Bounded.definable₁_of_mem (hS hb)
  · exact definable_of_closure (hp i)

theorem mem_closure_of_mem {Y : Set M} {b : M} (h : b ∈ Y) : b ∈ Substructure.closure LRV Y :=
  Substructure.subset_closure h

end Closure

end FourierSection3.Bdd
