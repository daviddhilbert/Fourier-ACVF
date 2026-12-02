import FourierSection4.BoundedLibrary

/-!
# Section 5 over `KRC^⋄`: indicators of open polydiscs

* `indBall S a e`: `𝟙_{𝔬(a, v(e))}` in `ifn(VFⁿ)`, `𝔬(a, v(e)) = {x : |xᵢ - aᵢ| < |e|}`, `a`, `e` in the base
  (Section 3's `charNGIFn` with frequency `0`).
* `integral_indBall`: `∫ 𝟙_{𝔬(a, v(e))} = 𝐨_{v(e)}ⁿ` (Lemma 3.14 at frequency `0`).
* `valueKCC_indBall_mem`, `valueKCC_indBall_not_mem`: its values in `KCC^⋄(S⁰⟨x⟩)`.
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
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

variable (S : Setting M) {n : ℕ}

/-- The data of the open polydisc `𝔬(a, v(e)) = {x : |xᵢ - aᵢ| < |e|}`. -/
def ballData (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) : CharDataG S n where
  a := a
  b := fun _ => 0
  e := fun _ => e
  he := fun _ => he
  ha := ha
  hb := fun _ => S.zero_mem_base
  heT := fun _ => heS
  oc := fun _ => false

/-- **The indicator `𝟙_{𝔬(a, v(e))}`** in `ifn(VFⁿ)`. -/
def indBall (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) : IFn S n :=
  charNGIFn (ballData S a e he ha heS) 0 S.zero_mem_base

/-- **`∫ 𝟙_{𝔬(a, v(e))} = 𝐨_{v(e)}ⁿ`.** -/
theorem integral_indBall (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) :
    integralIFn S n (indBall S a e he ha heS) = toKCC S (oProdG (ballData S a e he ha heS)) := by
  rw [indBall, lemma_3_14G_N_inside_KCC _ _ _ (fun i => by
    show (0 : VF M) * e ∈ ooSet
    rw [zero_mul]; exact zero_mem_ooSet)]
  have h0 : (0 : VF M) + ∑ i, (ballData S a e he ha heS).a i * (ballData S a e he ha heS).b i = 0 := by
    simp [ballData]
  rw [show kccExp S _ (sumAB_memG (ballData S a e he ha heS) 0 S.zero_mem_base) = kccExp S 0 S.zero_mem_base from by
    congr 1, kccExp_zero, mul_one]

variable {S}

theorem charCond_ball (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    charCondG (ballData S a e he ha heS) 0 d x ↔ d 0 ∈ mmSet ∧ ∀ i, Valued.v (x i - a i) < Valued.v e := by
  simp [charCondG, ballData, inD]

/-- `𝟙_{𝔬(a, v(e))}(x) = 1` for `x ∈ 𝔬(a, v(e))`. -/
theorem valueKCC_indBall_mem (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) (x : Fin n → VF M) (hx : ∀ i, Valued.v (x i - a i) < Valued.v e) :
    valueKCC (indBall S a e he ha heS) x = 1 := by
  rw [indBall, charNGIFn, valueKCC_mk]
  have hsl : lastSlice S (charNG S n (ballData S a e he ha heS) 0 S.zero_mem_base) x = mmFun (ext0 S x) :=
    lastSlice_eq_of_agr _ x _ (fun d => by
      rw [charN_valueG]
      by_cases hd : d 0 ∈ mmSet
      · rw [if_pos ((charCond_ball a e he ha heS d x).mpr ⟨hd, hx⟩), mmFun_value_mem _ hd]; exact Agr.one
      · rw [if_neg (fun h => hd ((charCond_ball a e he ha heS d x).mp h).1), mmFun_value_not_mem _ hd]
        exact Agr.zero)
  unfold kccAt
  convert map_one (Ideal.Quotient.mk (fnVOIdeal (ext0 S x))) using 2
  exact Subtype.ext hsl

/-- `𝟙_{𝔬(a, v(e))}(x) = 0` for `x ∉ 𝔬(a, v(e))`. -/
theorem valueKCC_indBall_not_mem (a : Fin n → VF M) (e : VF M) (he : e ≠ 0) (ha : ∀ i, (a i).val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) (x : Fin n → VF M) (hx : ¬ ∀ i, Valued.v (x i - a i) < Valued.v e) :
    valueKCC (indBall S a e he ha heS) x = 0 := by
  rw [indBall, charNGIFn, valueKCC_mk]
  have hsl : lastSlice S (charNG S n (ballData S a e he ha heS) 0 S.zero_mem_base) x = 0 :=
    lastSlice_zero_of_value (fun d => by
      rw [charN_valueG, if_neg (fun h => hx ((charCond_ball a e he ha heS d x).mp h).2)])
  unfold kccAt
  convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 S x))) using 2
  exact Subtype.ext hsl

end FourierSection5.Bdd
