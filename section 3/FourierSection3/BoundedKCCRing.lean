import FourierSection3.BoundedKCC

/-!
# Section 3 over `KRC^⋄`: `fn^b(Ω)`, `fn^b(VF/𝒪)`, `KCC^⋄`, and `KRC^⋄ → KCC^⋄`

* `FnOmega S`: **`fn^b(Ω) = fn(VF)^𝔐`**, a commutative `KRC^⋄`-algebra under the normalized
  convolution, with unit `𝟙_𝔐`.
* `fnVOIdeal S`: **`fn^b(VF/𝒪) = fn(VF)^𝒪`**, an ideal of `fn^b(Ω)`.
* `KCC S`: **`KCC^⋄ = fn^b(Ω) ⧸ fn^b(VF/𝒪)`**, a commutative ring.
* `toKCC S : KRC^⋄ →+* KCC^⋄`, `x ↦ [x 𝟙_𝔐]` (the class of `e_x`); **`toKCC_injective`**, for every
  setting.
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

/-! ### Some values -/

theorem vfValue_one' : vfValue (1 : VF M) = (1 : Gamma M).val := by
  change Values.vfValueHom 1 = Values.gammaValHom 1
  rw [map_one, map_one]

theorem zero_mem_mmSet : (0 : VF M) ∈ mmSet := by
  show (1 : Gamma M).val < Values.vfValueHom 0
  rw [map_zero, ← Values.infinity_eq_zero]
  exact lt_of_le_of_ne (Values.le_infinity _) (1 : Gamma M).property

theorem one_not_mem_mmSet : (1 : VF M) ∉ mmSet := by
  intro h
  have h' : (1 : Gamma M).val < vfValue (1 : VF M) := h
  rw [vfValue_one'] at h'
  exact lt_irrefl _ h'

theorem one_mem_ooSet : (1 : VF M) ∈ ooSet := by
  show (1 : Gamma M).val ≤ vfValue (1 : VF M)
  rw [vfValue_one']

theorem neg_one_mem_ooSet : (-1 : VF M) ∈ ooSet := neg_mem_ooSet one_mem_ooSet

theorem two_not_mem_mmSet (h00 : M ⊨ Axioms.ACVF00) : (2 : VF M) ∉ mmSet := by
  intro h
  have h1 : Valued.v (2 : VF M) = 1 := by
    have := Barycentre.natCast_value_one (M := M) Valued.v modelValued_compatible h00 2 (by decide)
    simpa using this
  have e : vfValue (2 : VF M) = vfValue (1 : VF M) :=
    (DiamondIntegral.Section7.Lemma720.vfValue_eq_iff modelValued_compatible _ _).mpr (by rw [h1, map_one])
  have h' : (1 : Gamma M).val < vfValue (2 : VF M) := h
  rw [e, vfValue_one'] at h'
  exact lt_irrefl _ h'

/-! ### `fn^b(Ω)` as a ring -/

/-- **`fn^b(Ω)`**: the `𝔐`-invariant functions on `VF` (all functions have bounded support). -/
abbrev FnOmega (S : Setting M) := ↥(invSubmodule (S := S) mmSet)

variable {S : Setting M}

instance : Mul (FnOmega S) := ⟨fun f g => ⟨starFun S f.1 g.1, starFun_inv f.1 g.1 g.2⟩⟩

instance : One (FnOmega S) := ⟨⟨mmFun S, mmFun_inv⟩⟩

theorem FnOmega.mul_val (f g : FnOmega S) : (f * g).1 = starFun S f.1 g.1 := rfl

theorem FnOmega.one_val : (1 : FnOmega S).1 = mmFun S := rfl

/-- **`fn^b(Ω)` is a commutative ring** under the normalized convolution. -/
instance : CommRing (FnOmega S) :=
  { (inferInstance : AddCommGroup (FnOmega S)) with
    mul_assoc := fun f g h => Subtype.ext (starFun_assoc f.1 g.1 h.1)
    one_mul := fun f => Subtype.ext (starFun_mm_left f.1 f.2)
    mul_one := fun f => Subtype.ext (starFun_mm_right f.1 f.2)
    left_distrib := fun f g h => Subtype.ext (starFun_add_right f.1 g.1 h.1)
    right_distrib := fun f g h => Subtype.ext (starFun_add_left f.1 g.1 h.1)
    zero_mul := fun f => Subtype.ext (starFun_zero_left f.1)
    mul_zero := fun f => Subtype.ext (starFun_zero_right f.1)
    mul_comm := fun f g => Subtype.ext (starFun_comm f.1 g.1) }

/-- **`fn^b(Ω)` is a `KRC^⋄`-algebra.** -/
instance : Algebra (KR S) (FnOmega S) :=
  Algebra.ofModule (fun c f g => Subtype.ext (starFun_smul_left c f.1 g.1))
    (fun c f g => Subtype.ext (starFun_smul_right c f.1 g.1))

theorem algebraMap_val (c : KR S) : (algebraMap (KR S) (FnOmega S) c).1 = c • mmFun S := rfl

variable (S)

/-- **`fn^b(VF/𝒪)`**: the `𝒪`-invariant functions, an ideal of `fn^b(Ω)`. -/
def fnVOIdeal : Ideal (FnOmega S) where
  carrier := {f | Inv S ooSet f.1}
  add_mem' := fun hf hg => Inv.add hf hg
  zero_mem' := inv_zero ooSet
  smul_mem' := fun c f hf => starFun_inv c.1 f.1 hf

/-- **`KCC^⋄ = fn^b(Ω) ⧸ fn^b(VF/𝒪)`.** -/
abbrev KCC : Type := FnOmega S ⧸ fnVOIdeal S

/-- **`KRC^⋄ → KCC^⋄`**, `x ↦ [x 𝟙_𝔐]`. -/
def toKCC : KR S →+* KCC S := (Ideal.Quotient.mk (fnVOIdeal S)).comp (algebraMap (KR S) (FnOmega S))

variable {S}

theorem mem_fnVOIdeal (f : FnOmega S) : f ∈ fnVOIdeal S ↔ Inv S ooSet f.1 := Iff.rfl

/-- The base change of `KRC^⋄` from the base to the base with points of the base is injective. -/
theorem toPt_injective_of_mem {n : ℕ} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (S.C.base : Set M)) :
    Function.Injective (toPt S a) := by
  refine Bounded.baseChangeKRC_injective_of_definable ?_ G S.hc _
  rintro b (hb | ⟨i, rfl⟩)
  · exact Bounded.definable₁_of_mem hb
  · exact Bounded.definable₁_of_mem (ha i)

/-- **`KRC^⋄ → KCC^⋄` is injective**, over every setting. -/
theorem toKCC_injective : Function.Injective (toKCC S) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hmem : algebraMap (KR S) (FnOmega S) c ∈ fnVOIdeal S := Ideal.Quotient.eq_zero_iff_mem.mp hc
  have hinv := (mem_fnVOIdeal _).mp hmem
  rw [algebraMap_val] at hinv
  have h := hinv (cst 0) (cst 1) (by simpa using neg_one_mem_ooSet)
  rw [smul_value, smul_value, mmFun_value_mem (cst 0) zero_mem_mmSet,
    mmFun_value_not_mem (cst 1) one_not_mem_mmSet, mul_one, mul_zero] at h
  -- both points lie in the base, so the agreement descends to the base
  have h0 : ∀ i, ((cst (0 : VF M)) i).val ∈ (S.C.base : Set M) := fun _ => S.zero_mem_base
  have h1 : ∀ i, ((cst (1 : VF M)) i).val ∈ (S.C.base : Set M) := fun _ => S.one_mem_base
  have hU : Bounded.adjoinPt (S.C.base : Set M) (cst (0 : VF M)) ∪ Bounded.adjoinPt (S.C.base : Set M) (cst 1) ⊆
      (S.C.base : Set M) := Set.union_subset (adjoinPt_sub_base subset_rfl _ h0) (adjoinPt_sub_base subset_rfl _ h1)
  have e := h.bc_eq (Set.subset_union_left.trans hU) (Set.subset_union_right.trans hU)
  rw [map_zero, toPt, baseChangeKRC_baseChangeKRC, baseChangeKRC_congr S.hc G _ (subset_refl _),
    baseChangeKRC_refl] at e
  exact e

end FourierSection3.Bdd
