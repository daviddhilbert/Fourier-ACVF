import FourierSection3.BoundedConv

/-!
# Section 3 over `KRC^⋄`: values of partial integrals through slices; the unit of `⋆`

For the reduced setting `S⁰ = S.reduce` (same base and functions as `S`), the base of `S⁰⟨a⟩`
(`ext0 S a`) is definable over `S ∪ {a}`, so the value of a partial integral at `a` is determined
by the integral of the slice over `S⁰⟨a⟩`.

* `pint_agr_slice`: the value of `∫ F(a, y) dy` at `a` agrees with the integral of the slice.
* `slice_eq_of_agr`: a slice is identified by its values.
* `Agr.eq`: agreement over one set of parameters is equality.
* `mmFun`, `ooFun`: the indicator functions of `𝔐` and `𝒪`, with `∫ 𝟙_𝔐 = 𝐪⁻¹`, `∫ 𝟙_𝒪 = 𝐪`.
* `starFun_mm_left`: **`𝟙_𝔐 ⋆ f = f` for `f ∈ fn(VF)^𝔐`.**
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

/-! ### Agreement over one set is equality -/

theorem Agr.eq {hc : CanonicalStructure.IsCanonical (M := M)} {A : Set M}
    {x y : Bounded.KRCD hc G A} (h : Agr hc x y) : x = y := by
  refine Bounded.baseChangeKRC_injective_of_definable (S := A) (T := A ∪ A) ?_ G hc Set.subset_union_left h
  rintro b (hb | hb) <;> exact Bounded.definable₁_of_mem hb

/-! ### Slices over the reduced settings -/

section Slices

variable (S : Setting M) {n m : ℕ}

/-- The reduced setting at `a`, whose base is definable over `S ∪ {a}`. -/
abbrev ext0 (a : Fin n → VF M) : Setting M := S.reduce.extendVF a

theorem adjoinPt_subset_ext0 (a : Fin n → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) a ⊆ ((ext0 S a).C.base : Set M) :=
  S.reduce.adjoinPt_subset_extendVF a

theorem ext0_definable (a : Fin n → VF M) :
    ∀ b ∈ ((ext0 S a).C.base : Set M), (Bounded.adjoinPt (S.C.base : Set M) a).Definable₁ LRV {b} :=
  S.extendVF_definable a

theorem base_subset_ext0 (a : Fin n → VF M) : (S.C.base : Set M) ⊆ ((ext0 S a).C.base : Set M) :=
  (Bounded.subset_adjoinPt _ a).trans (adjoinPt_subset_ext0 S a)

/-- Points whose coordinates are in the term closure of `S ∪ {a}` are points of the base of `S⁰⟨a⟩`. -/
theorem mem_ext0_of_closure (a : Fin n → VF M) {b : M}
    (hb : b ∈ Substructure.closure LRV (Bounded.adjoinPt (S.C.base : Set M) a)) :
    b ∈ ((ext0 S a).C.base : Set M) :=
  (Substructure.closure_le.mpr (adjoinPt_subset_ext0 S a)) hb

variable {S}

/-- **The value of a partial integral at `a`** agrees with the integral of the slice at `a`. -/
theorem pint_agr_slice (F : S.Fun (n + m)) (a : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (Setting.Fun.pint S F) a)
      (Setting.Fun.integral (ext0 S a) (Setting.Fun.slice S.reduce a F)) := by
  have h := Setting.Fun.pint_value (S := S.reduce) a F
  rw [← h]
  exact (Agr.bc _ _).symm

theorem slice_agr (F : S.Fun (n + m)) (a : Fin n → VF M) (y : Fin m → VF M) :
    Agr S.hc (Setting.Fun.value (ext0 S a) (Setting.Fun.slice S.reduce a F) y)
      (Setting.Fun.value S F (Fin.append a y)) := by
  rw [Setting.Fun.slice_value]
  exact Agr.bc _ _

/-- **A slice is identified by its values.** -/
theorem slice_eq_of_agr (F : S.Fun (n + m)) (a : Fin n → VF M) (g : (ext0 S a).Fun m)
    (h : ∀ y, Agr S.hc (Setting.Fun.value S F (Fin.append a y)) (Setting.Fun.value (ext0 S a) g y)) :
    Setting.Fun.slice S.reduce a F = g := by
  refine Setting.Fun.ext fun y => ?_
  rw [Setting.Fun.slice_value]
  have e := (h y).bc_eq (S.reduce.adjoinPt_append_subset a y) subset_rfl
  rw [baseChangeKRC_refl] at e
  exact e

/-- The value of a partial integral at `a`, from the integral of the slice. -/
theorem pint_value_agr (F : S.Fun (n + m)) (a : Fin n → VF M) {A : Set M} (v : Bounded.KRCD S.hc G A)
    (hv : Agr S.hc (Setting.Fun.integral (ext0 S a) (Setting.Fun.slice S.reduce a F)) v) :
    Agr S.hc (Setting.Fun.value S (Setting.Fun.pint S F) a) v :=
  (pint_agr_slice F a).trans hv (fun b hb => (ext0_definable S a b hb).mono Set.subset_union_left)

/-- Two partial integrals with slices of equal integrals are equal. -/
theorem pint_eq_of_slices (F F' : S.Fun (n + m))
    (h : ∀ a, Setting.Fun.integral (ext0 S a) (Setting.Fun.slice S.reduce a F) =
      Setting.Fun.integral (ext0 S a) (Setting.Fun.slice S.reduce a F')) :
    Setting.Fun.pint S F = Setting.Fun.pint S F' :=
  Setting.Fun.ext fun a => (pint_value_agr F a _ ((Agr.of_eq (h a)).trans (pint_agr_slice F' a).symm
    (fun b hb => Bounded.definable₁_of_mem (Or.inl hb)))).eq

end Slices

/-! ### `𝐪` under base change -/

section Q

variable (hc : CanonicalStructure.IsCanonical (M := M)) {A B : Set M} (hAB : A ⊆ B)

theorem baseChangeKRC_qD : Bounded.baseChangeKRC hc G hAB (Bounded.qD hc G A) = Bounded.qD hc G B := by
  show Bounded.toKRC hc G B (Bounded.baseChange hc G hAB (Bounded.cD hc G (Bounded.gammaNamed_one hc A))) = _
  rw [Bounded.baseChange_cD]
  rfl

theorem baseChangeKRC_qInvD : Bounded.baseChangeKRC hc G hAB (Bounded.qInvD hc G A) = Bounded.qInvD hc G B := by
  show Bounded.toKRC hc G B (Bounded.baseChange hc G hAB (Bounded.oD hc G (Bounded.gammaNamed_one hc A))) = _
  rw [Bounded.baseChange_oD]
  rfl

end Q

/-! ### The indicator functions of `𝔐` and `𝒪` -/

section Balls

variable (S : Setting M)

/-- **`𝟙_𝔐`.** -/
def mmFun : S.Fun 1 := indFun S (Bounded.maxObj S.hc (S.C.base : Set M))

/-- **`𝟙_𝒪`.** -/
def ooFun : S.Fun 1 := indFun S (Bounded.intObj S.hc (S.C.base : Set M))

variable {S}

theorem memObj_maxObj (a : Fin 1 → VF M) :
    MemObj (Bounded.maxObj S.hc (S.C.base : Set M)) a ↔ a 0 ∈ mmSet :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

theorem memObj_intObj (a : Fin 1 → VF M) :
    MemObj (Bounded.intObj S.hc (S.C.base : Set M)) a ↔ a 0 ∈ ooSet :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

theorem mmFun_value_mem (a : Fin 1 → VF M) (ha : a 0 ∈ mmSet) : Setting.Fun.value S (mmFun S) a = 1 :=
  indFun_value_mem _ ⟨rfl, fun _ _ => rfl⟩ a ((memObj_maxObj a).mpr ha)

theorem mmFun_value_not_mem (a : Fin 1 → VF M) (ha : a 0 ∉ mmSet) : Setting.Fun.value S (mmFun S) a = 0 :=
  indFun_value_not_mem _ a (fun h => ha ((memObj_maxObj a).mp h))

theorem ooFun_value_mem (a : Fin 1 → VF M) (ha : a 0 ∈ ooSet) : Setting.Fun.value S (ooFun S) a = 1 :=
  indFun_value_mem _ ⟨rfl, fun _ _ => rfl⟩ a ((memObj_intObj a).mpr ha)

theorem ooFun_value_not_mem (a : Fin 1 → VF M) (ha : a 0 ∉ ooSet) : Setting.Fun.value S (ooFun S) a = 0 :=
  indFun_value_not_mem _ a (fun h => ha ((memObj_intObj a).mp h))

theorem mmFun_integral : Setting.Fun.integral S (mmFun S) = qInvS S :=
  indFun_integral _

theorem ooFun_integral : Setting.Fun.integral S (ooFun S) = qS S :=
  indFun_integral _

theorem neg_mem_mmSet {x : VF M} (hx : x ∈ mmSet) : -x ∈ mmSet := by
  show (1 : Gamma M).val < Values.vfValueHom (-x)
  rw [vfValue_neg]
  exact hx

theorem neg_mem_ooSet {x : VF M} (hx : x ∈ ooSet) : -x ∈ ooSet := by
  show (1 : Gamma M).val ≤ Values.vfValueHom (-x)
  rw [vfValue_neg]
  exact hx

end Balls

/-! ### The unit of the normalized convolution -/

section Unit

variable {S : Setting M}

/-- The parameters `S ∪ {a}` lie in `S ∪ {(a, x)}`. -/
theorem adjoinPt_left_pt2 (a x : Fin 1 → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) a ⊆ Bounded.adjoinPt (S.C.base : Set M) (pt2 a x) :=
  adjoinPt_append_left a x

/-- **`𝟙_𝔐 ⋆ f = f`** for every `𝔐`-invariant `f`. -/
theorem starFun_mm_left (f : S.Fun 1) (hf : Inv S mmSet f) : starFun S (mmFun S) f = f := by
  refine Setting.Fun.ext fun a => Agr.eq ?_
  set T := ext0 S a with hT
  set fa : KR T := Bounded.baseChangeKRC S.hc G (adjoinPt_subset_ext0 S a) (Setting.Fun.value S f a) with hfa
  -- the slice of the integrand at `a` is `f(a) 𝟙_𝔐`
  have hslice : Setting.Fun.slice S.reduce a (shearFun S (prodFun S f (mmFun S))) = fa • mmFun T := by
    refine slice_eq_of_agr _ a _ (fun x => ?_)
    have h1 := convIntegrand_value (mmFun S) f a x
    rw [smul_value]
    have hfa' : Agr S.hc (Setting.Fun.value S f a) (toPt T x fa) := by
      rw [hfa, toPt, baseChangeKRC_baseChangeKRC]
      exact (Agr.bc _ _).symm
    by_cases hx : x 0 ∈ mmSet
    · rw [mmFun_value_mem (S := S) x hx, map_one, mul_one] at h1
      rw [mmFun_value_mem (S := T) x hx, mul_one]
      have h2 : Agr S.hc (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (a - x) x)
          (Setting.Fun.value S f (a - x))) (Setting.Fun.value S f a) :=
        (hf (a - x) a (by simpa using neg_mem_mmSet hx)).mono_left _
      have h3 := h1.trans h2 (shear_params a x Set.subset_union_left)
      exact h3.trans hfa' (fun b hb => Bounded.definable₁_of_mem (Or.inl (adjoinPt_left_pt2 a x hb)))
    · rw [mmFun_value_not_mem (S := S) x hx, map_zero, mul_zero] at h1
      rw [mmFun_value_not_mem (S := T) x hx, mul_zero]
      exact h1.trans Agr.zero (shear_params a x Set.subset_union_left)
  -- the value of the convolution at `a`
  have hconv : Agr S.hc (Setting.Fun.value S (convFun S (mmFun S) f) a) (fa * qInvS T) := by
    refine pint_value_agr _ a _ ?_
    rw [hslice, integral_smul, mmFun_integral]
    exact Agr.refl _
  rw [starFun, smul_value]
  have hqT : qS T = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S a) (qS S) :=
    (baseChangeKRC_qD S.hc (base_subset_ext0 S a)).symm
  have hq : Agr S.hc (toPt S a (qS S)) (qS T) := by
    rw [hqT]
    exact Agr.scalar _ _ _
  have h4 := hq.mul hconv
  have hqq : qS T * qInvS T = 1 := Bounded.qD_mul_qInvD _ _ _
  have e : qS T * (fa * qInvS T) = fa := by
    calc qS T * (fa * qInvS T) = fa * (qS T * qInvS T) := by ring
      _ = fa := by rw [hqq, mul_one]
  rw [e, hfa] at h4
  exact h4.trans (Agr.bc _ _) (fun b hb => (ext0_definable S a b hb).mono Set.subset_union_left)

end Unit

end FourierSection3.Bdd
