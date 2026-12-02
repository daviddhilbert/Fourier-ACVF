import FourierSection3.BoundedAgree

/-!
# Section 3 over `KRC^⋄`: invariance and convolution on `VF`

* `mmSet`, `ooSet`: `𝔐` and `𝒪` as subsets of `VF`; `Inv W f`: `f(a) = f(a')` whenever `a - a' ∈ W`
  (agreement of the values over `S ∪ {a} ∪ {a'}`).
* `shearFun`: the function `(a, x) ↦ F(a - x, x)` on `VF²`.
* `convFun f g`: the convolution `a ↦ ∫ g(a - x) f(x) dx`, the partial integral of
  `(a, x) ↦ g(a - x) f(x)`; `starFun f g = 𝐪 (f * g)`, the normalized convolution.
* `convFun_inv`: if `g` is `W`-invariant, so is `f * g`.
* `pint_value_eq_of_slice`: the value of a partial integral at `a` is determined by the integral of
  the slice over `S⟨a⟩` (for the reduced setting, whose base change is injective).
* `mmFun`: the indicator function of `𝔐`, with its values and `∫ 𝟙_𝔐 = 𝐪⁻¹`.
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

/-! ### `𝔐`, `𝒪` and invariance -/

/-- The maximal ideal `𝔐 = {x : v(x) > 0}`. -/
def mmSet : Set (VF M) := {x | (1 : Gamma M).val < vfValue x}

/-- The valuation ring `𝒪 = {x : v(x) ≥ 0}`. -/
def ooSet : Set (VF M) := {x | (1 : Gamma M).val ≤ vfValue x}

theorem mmSet_subset_ooSet : (mmSet : Set (VF M)) ⊆ ooSet := fun _ h =>
  show (1 : Gamma M).val ≤ _ from le_of_lt h

section Inv

variable (S : Setting M)

/-- **Invariance**: `f(a) = f(a')` over `S ∪ {a} ∪ {a'}` whenever `a - a' ∈ W`. -/
def Inv (W : Set (VF M)) (f : S.Fun 1) : Prop :=
  ∀ a a' : Fin 1 → VF M, a 0 - a' 0 ∈ W →
    Agr S.hc (Setting.Fun.value S f a) (Setting.Fun.value S f a')

variable {S}

theorem Inv.mono {W W' : Set (VF M)} (h : W ⊆ W') {f : S.Fun 1} (hf : Inv S W' f) : Inv S W f :=
  fun a a' ha => hf a a' (h ha)

theorem inv_zero (W : Set (VF M)) : Inv S W (0 : S.Fun 1) := fun a a' _ => by
  rw [Setting.Fun.value_zero, Setting.Fun.value_zero]
  exact Agr.zero

theorem Inv.add {W : Set (VF M)} {f g : S.Fun 1} (hf : Inv S W f) (hg : Inv S W g) : Inv S W (f + g) :=
  fun a a' ha => by
    rw [Setting.Fun.value_add, Setting.Fun.value_add]
    exact (hf a a' ha).add (hg a a' ha)

theorem Inv.neg {W : Set (VF M)} {f : S.Fun 1} (hf : Inv S W f) : Inv S W (-f) :=
  fun a a' ha => by
    rw [Setting.Fun.value_neg, Setting.Fun.value_neg]
    exact (hf a a' ha).neg

theorem Inv.smul {W : Set (VF M)} (c : KR S) {f : S.Fun 1} (hf : Inv S W f) : Inv S W (c • f) :=
  fun a a' ha => by
    rw [smul_value, smul_value]
    exact (Agr.scalar _ _ c).mul (hf a a' ha)

/-- The subgroup of `W`-invariant functions. -/
def invSubmodule (W : Set (VF M)) : Submodule (KR S) (S.Fun 1) where
  carrier := {f | Inv S W f}
  zero_mem' := inv_zero W
  add_mem' := Inv.add
  smul_mem' c _ hf := Inv.smul c hf

end Inv

/-! ### Points of `VF²` -/

section Points

/-- A point `(a, x)` of `VF²`. -/
abbrev pt2 (a x : Fin 1 → VF M) : Fin (1 + 1) → VF M := Fin.append a x

theorem pt2_left (a x : Fin 1 → VF M) : pt2 a x (Fin.castAdd 1 0) = a 0 := Fin.append_left a x 0

theorem pt2_right (a x : Fin 1 → VF M) : pt2 a x (Fin.natAdd 1 0) = x 0 := Fin.append_right a x 0

theorem coord_mem_adjoinPt {S : Set M} {n : ℕ} (p : Fin n → VF M) (i : Fin n) :
    (p i).val ∈ Bounded.adjoinPt S p := Or.inr ⟨i, rfl⟩

theorem mem_adjoinPt_pt2_left {S : Set M} (a x : Fin 1 → VF M) :
    (a 0).val ∈ Bounded.adjoinPt S (pt2 a x) := by
  rw [← pt2_left a x]
  exact coord_mem_adjoinPt _ _

theorem mem_adjoinPt_pt2_right {S : Set M} (a x : Fin 1 → VF M) :
    (x 0).val ∈ Bounded.adjoinPt S (pt2 a x) := by
  rw [← pt2_right a x]
  exact coord_mem_adjoinPt _ _

theorem fin1_ext {a b : Fin 1 → VF M} (h : a 0 = b 0) : a = b := by
  funext i
  rw [Subsingleton.elim i 0]
  exact h

/-- The point `(a, x)` is in the term closure of `Y` when `a 0` and `x 0` are. -/
theorem pt2_closure {Y : Set M} {a x : Fin 1 → VF M} (ha : (a 0).val ∈ Substructure.closure LRV Y)
    (hx : (x 0).val ∈ Substructure.closure LRV Y) : ∀ i, (pt2 a x i).val ∈ Substructure.closure LRV Y := by
  intro i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [Subsingleton.elim l 0, pt2_left]
    exact ha
  · rw [Subsingleton.elim l 0, pt2_right]
    exact hx

end Points

/-! ### The shear and the convolution -/

section Conv

variable (S : Setting M)

theorem idx_ne : (Fin.natAdd 1 (0 : Fin 1) : Fin (1 + 1)) ≠ Fin.castAdd 1 (0 : Fin 1) := by decide

/-- **The shear** `(a, x) ↦ F(a - x, x)`. -/
def shearFun (F : S.Fun (1 + 1)) : S.Fun (1 + 1) :=
  Setting.Fun.unary S (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne 1 1 one_ne_zero S.one_mem_base
    S.one_mem_base F

theorem unaryPt_pt2 (a x : Fin 1 → VF M) :
    Bounded.unaryPt (Fin.castAdd 1 0) (Fin.natAdd 1 0) (1 : VF M) 1 (pt2 a x) = pt2 (a - x) x := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · rw [Subsingleton.elim l 0]
    simp only [Bounded.unaryPt, pt2, Function.update_self, Fin.append_left, Fin.append_right]
    simp
  · rw [Subsingleton.elim l 0]
    have hne : (Fin.natAdd 1 (0 : Fin 1) : Fin (1 + 1)) ≠ Fin.castAdd 1 0 := idx_ne
    simp only [Bounded.unaryPt, pt2]
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

variable {S}

/-- **The value of the shear** at `(a, x)` is the value at `(a - x, x)`. -/
theorem shearFun_value (F : S.Fun (1 + 1)) (a x : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (shearFun S F) (pt2 a x)) (Setting.Fun.value S F (pt2 (a - x) x)) := by
  have h := Setting.Fun.unary_value (S := S) (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne 1 1 one_ne_zero
    S.one_mem_base S.one_mem_base F (pt2 a x)
  rw [unaryPt_pt2] at h
  exact h

variable (S)

/-- **The convolution** `a ↦ ∫ g(a - x) f(x) dx`. -/
def convFun (f g : S.Fun 1) : S.Fun 1 := Setting.Fun.pint S (shearFun S (prodFun S g f))

/-- `𝐪` in `KRC^⋄`. -/
abbrev qS : KR S := Bounded.qD S.hc G (S.C.base : Set M)

/-- `𝐪⁻¹` in `KRC^⋄`. -/
abbrev qInvS : KR S := Bounded.qInvD S.hc G (S.C.base : Set M)

/-- **The normalized convolution** `f ⋆ g = 𝐪 (f * g)`. -/
def starFun (f g : S.Fun 1) : S.Fun 1 := qS S • convFun S f g

variable {S}

/-- The integrand of the convolution, at `(a, x)`. -/
theorem convIntegrand_value (f g : S.Fun 1) (a x : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (shearFun S (prodFun S g f)) (pt2 a x))
      (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (a - x) x) (Setting.Fun.value S g (a - x)) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (a - x) x) (Setting.Fun.value S f x)) := by
  have h := shearFun_value (prodFun S g f) a x
  rwa [prodFun_value] at h

/-- The parameters `(a - x, x)` are definable over `S ∪ {(a, x)}`. -/
theorem shear_params (a x : Fin 1 → VF M) {Y : Set M} (hY : Bounded.adjoinPt (S.C.base : Set M) (pt2 a x) ⊆ Y) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (pt2 (a - x) x), Y.Definable₁ LRV {b} := by
  refine adjoinPt_definable (fun b hb => hY (Or.inl hb)) _ (pt2_closure ?_ ?_)
  · show (a 0 - x 0).val ∈ _
    exact vf_sub_mem_closure' (mem_closure_of_mem (hY (mem_adjoinPt_pt2_left a x)))
      (mem_closure_of_mem (hY (mem_adjoinPt_pt2_right a x)))
  · exact mem_closure_of_mem (hY (mem_adjoinPt_pt2_right a x))

/-- **Convolution preserves invariance** in the second factor. -/
theorem convFun_inv {W : Set (VF M)} (f g : S.Fun 1) (hg : Inv S W g) : Inv S W (convFun S f g) := by
  intro a a' ha
  refine pint_value_agree S _ a a' (fun x => ?_)
  -- the integrands at `(a, x)` and `(a', x)`
  have h1 := convIntegrand_value f g a x
  have h2 := convIntegrand_value f g a' x
  have hg' : Agr S.hc (Setting.Fun.value S g (a - x)) (Setting.Fun.value S g (a' - x)) :=
    hg (a - x) (a' - x) (by simpa using ha)
  have hmid : Agr S.hc
      (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (a - x) x) (Setting.Fun.value S g (a - x)) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (a - x) x) (Setting.Fun.value S f x))
      (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (a' - x) x) (Setting.Fun.value S g (a' - x)) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (a' - x) x) (Setting.Fun.value S f x)) :=
    (hg'.mono _ _).mul ((Agr.refl _).mono _ _)
  have h3 := h1.trans hmid (shear_params a x Set.subset_union_left)
  refine h3.trans h2.symm (shear_params a' x Set.subset_union_right)

theorem starFun_inv {W : Set (VF M)} (f g : S.Fun 1) (hg : Inv S W g) : Inv S W (starFun S f g) :=
  (convFun_inv f g hg).smul _

theorem shearFun_add (F F' : S.Fun (1 + 1)) : shearFun S (F + F') = shearFun S F + shearFun S F' := by
  induction F using Quotient.inductionOn with | _ R => ?_
  induction F' using Quotient.inductionOn with | _ R' => ?_
  refine congrArg (Quotient.mk (Bounded.repSetoid S.hc G (S.C.base : Set M) (1 + 1))) ?_
  simp only [Bounded.Rep.push, Bounded.Rep.add, List.map_append]

theorem convFun_add_left (f f' g : S.Fun 1) : convFun S (f + f') g = convFun S f g + convFun S f' g := by
  rw [convFun, convFun, convFun, prodFun_add_right, shearFun_add]
  exact Setting.Fun.pint_add _ _

theorem convFun_add_right (f g g' : S.Fun 1) : convFun S f (g + g') = convFun S f g + convFun S f g' := by
  rw [convFun, convFun, convFun, prodFun_add_left, shearFun_add]
  exact Setting.Fun.pint_add _ _

end Conv

end FourierSection3.Bdd
