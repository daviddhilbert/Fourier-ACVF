import FourierSection3.BoundedCharZero
import FourierSection3.BoundedExp

/-!
# Section 3 over `KRC^⋄`: the class of a two-point set of `Ω`-points is nonzero

For `b ∈ VF(S)` with `v(b) = 0`, the set `O' = {x : v(x² - b) > 0}` is the union of the two cosets of `𝔐` of the
square roots of `b` (`mem_twoSet_iff`). It is definable over `S` even when neither coset is. Its class as a set of
`Ω`-points is `[O'] = 𝐪 ∫ 𝟙_{O'}` (`twoPt`; a single coset of `𝔐` has class `𝐪 · 𝐪⁻¹ = 1`).

* **`twoPt_bc`**: over `S⁰⟨r⟩`, `r² = b`, the base change of `[O']` is `2`.
* **`twoPt_ne_zero`**: `[O'] ≠ 0` in `KRC^⋄`, since `KRC^⋄` has characteristic `0` (`kr_two_ne_zero`).

This is the last step of the example showing that one shift `t ∈ K(S)` for all of `p` does not give the kernel of
`ρ` when `K(S)` lacks square roots.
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

section TwoPoint

/-- `O' = {x : v(x² - b) > 0}`. -/
def twoSet (b : VF M) : Set (VF M) := {x | x * x - b ∈ mmSet}

theorem mem_mm_iff (x : VF M) : x ∈ mmSet ↔ Valued.v x < 1 := (v_lt_one_iff_disc x).symm

theorem v_eq_one_of_mul_self {r : VF M} (h : Valued.v r * Valued.v r = 1) : Valued.v r = 1 := by
  rcases le_total (Valued.v r) 1 with hr | hr
  · refine le_antisymm hr ?_
    calc (1 : ModelValueGroup M) = Valued.v r * Valued.v r := h.symm
      _ ≤ Valued.v r * 1 := mul_le_mul' (le_refl _) hr
      _ = Valued.v r := mul_one _
  · refine le_antisymm ?_ hr
    calc Valued.v r = Valued.v r * 1 := (mul_one _).symm
      _ ≤ Valued.v r * Valued.v r := mul_le_mul' (le_refl _) hr
      _ = 1 := h

/-- **`O'` is the union of the cosets of `𝔐` of the two square roots of `b`.** -/
theorem mem_twoSet_iff (h00 : M ⊨ Axioms.ACVF00) {b r : VF M} (hrb : r * r = b) (hb1 : Valued.v b = 1)
    (x : VF M) : x ∈ twoSet b ↔ x - r ∈ mmSet ∨ x - (-r) ∈ mmSet := by
  have h2 : Valued.v (2 : VF M) = 1 := by
    have := Barycentre.natCast_value_one (M := M) Valued.v modelValued_compatible h00 2 (by decide)
    simpa using this
  have hr1 : Valued.v r = 1 := v_eq_one_of_mul_self (by rw [← map_mul, hrb, hb1])
  have h2r : Valued.v (2 * r) = 1 := by rw [map_mul, h2, hr1, one_mul]
  have hfac : x * x - b = (x - r) * (x - -r) := by rw [← hrb]; ring
  show x * x - b ∈ mmSet ↔ _
  rw [mem_mm_iff, mem_mm_iff, mem_mm_iff, hfac, map_mul]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact absurd h (not_lt.mpr (one_le_mul hne.1 hne.2))
  · rintro (h | h)
    · have e : x - -r = (x - r) + 2 * r := by ring
      have hv : Valued.v (x - -r) = 1 := by
        rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [h2r]; exact h), h2r]
      rw [hv, mul_one]
      exact h
    · have e : x - r = (x - -r) + -(2 * r) := by ring
      have hn : Valued.v (-(2 * r)) = 1 := by rw [Valuation.map_neg, h2r]
      have hv : Valued.v (x - r) = 1 := by
        rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hn]; exact h), hn]
      rw [hv, one_mul]
      exact h

theorem twoSet_finMCosets (h00 : M ⊨ Axioms.ACVF00) {b r : VF M} (hrb : r * r = b) (hb1 : Valued.v b = 1) :
    FinMCosets (twoSet b) := by
  refine ⟨{r, -r}, fun x => ?_⟩
  rw [mem_twoSet_iff h00 hrb hb1]
  constructor
  · rintro (h | h)
    · exact ⟨r, Finset.mem_insert_self _ _, h⟩
    · exact ⟨-r, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
  · rintro ⟨c, hc, h⟩
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact Or.inl h
    · rw [Finset.mem_singleton.mp hc'] at h
      exact Or.inr h

omit [M ⊨ Axioms.ACVF] in
theorem sqSubMap_definable (B : Set M) {b : VF M} (hb : b.val ∈ B) :
    B.DefinableMap LRV (fun z : Fin 1 → M => fun _ : Fin 1 =>
      Structure.funMap (L := LRV) Fn.vfAdd ![Structure.funMap (L := LRV) Fn.vfMul ![z 0, z 0],
        Structure.funMap (L := LRV) Fn.vfNeg ![b.val] ]) := by
  intro _
  refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfAdd)).comp
    (show B.DefinableMap LRV (fun z : Fin 1 → M => ![Structure.funMap (L := LRV) Fn.vfMul ![z 0, z 0],
      Structure.funMap (L := LRV) Fn.vfNeg ![b.val] ]) from ?_)
  intro j
  fin_cases j
  · refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfMul)).comp
      (show B.DefinableMap LRV (fun z : Fin 1 → M => ![z 0, z 0]) from fun k => by
        fin_cases k
        · exact Set.DefinableFun.proj LRV
        · exact Set.DefinableFun.proj LRV)
  · exact (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfNeg)).comp
      (show B.DefinableMap LRV (fun _ : Fin 1 → M => ![b.val]) from fun k => by
        fin_cases k
        exact LRV.definableFun_const _ hb)

/-- **`O'` is definable over `S`.** -/
theorem twoSet_definable (S : Setting M) {b : VF M} (hb : b.val ∈ (S.C.base : Set M)) :
    (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier (twoSet b)) := by
  have h := codes_preimage_definable (B := (S.C.base : Set M)) _ (fun p : Fin 1 → VF M => fun _ : Fin 1 => p 0 * p 0 - b)
    (sqSubMap_definable _ hb) (fun p => rfl) (Bounded.openDiscSet_definable (Bounded.gammaNamed_one S.hc _))
  exact Bounded.mixed_vf_definable (X := {a : Fin 1 → VF M | a 0 ∈ twoSet b}) h

variable (S : Setting M)

/-- The object `O'`. -/
def twoObj (b : VF M) (hb : b.val ∈ (S.C.base : Set M)) (hE : FinMCosets (twoSet b)) :
    VFObject (M := M) (S.C.base : Set M) 1 :=
  ballObj S (twoSet b) (twoSet_definable S hb) (finMCosets_inv hE) (finMCosets_cover hE)

/-- **`[O'] = 𝐪 ∫ 𝟙_{O'}`**, the class of `O'` as a set of `Ω`-points. -/
def twoPt (b : VF M) (hb : b.val ∈ (S.C.base : Set M)) (hE : FinMCosets (twoSet b)) : KR S :=
  qS S * Setting.Fun.integral S (indFun S (twoObj S b hb hE))

variable {S}

theorem neg_mem_ext0 {r : VF M} : (-r).val ∈ ((ext0 S (cst r)).C.base : Set M) :=
  neg_mem_base (coord_mem_ext0 (cst r) 0)

/-- **Over `S⁰⟨r⟩`, `r² = b`, the indicator of `O'` is `e_r + e_{-r}`.** -/
theorem funBc_twoObj (h00 : M ⊨ Axioms.ACVF00) {b r : VF M} (hb : b.val ∈ (S.C.base : Set M)) (hrb : r * r = b)
    (hb1 : Valued.v b = 1) (hE : FinMCosets (twoSet b)) :
    funBc S (ext0 S (cst r)) (base_subset_ext0 S (cst r)) (indFun S (twoObj S b hb hE)) =
      ecFun (ext0 S (cst r)) r (coord_mem_ext0 (cst r) 0) + ecFun (ext0 S (cst r)) (-r) neg_mem_ext0 := by
  have h2r : 2 * r ∉ mmSet := by
    rw [mem_mm_iff, not_lt]
    have h2 : Valued.v (2 : VF M) = 1 := by
      have := Barycentre.natCast_value_one (M := M) Valued.v modelValued_compatible h00 2 (by decide)
      simpa using this
    have hr1 : Valued.v r = 1 := v_eq_one_of_mul_self (by rw [← map_mul, hrb, hb1])
    rw [map_mul, h2, hr1, one_mul]
  refine Setting.Fun.ext fun a => ?_
  rw [funBc_value, Setting.Fun.value_add]
  by_cases ha : a 0 ∈ twoSet b
  · rw [indFun_value_mem (twoObj S b hb hE) (plain_ballObj _ _ _ _) a ((memObj_ballObj _ _ _ _ a).mpr ha), map_one]
    rcases (mem_twoSet_iff h00 hrb hb1 (a 0)).mp ha with h | h
    · have h' : a 0 - -r ∉ mmSet := fun h' => h2r (by
        have := sub_mem_mmSet h' h
        rwa [show a 0 - -r - (a 0 - r) = 2 * r by ring] at this)
      rw [ecFun_value_mem r _ a h, ecFun_value_not_mem (-r) _ a h', add_zero]
    · have h' : a 0 - r ∉ mmSet := fun h' => h2r (by
        have := sub_mem_mmSet h h'
        rwa [show a 0 - -r - (a 0 - r) = 2 * r by ring] at this)
      rw [ecFun_value_not_mem r _ a h', ecFun_value_mem (-r) _ a h, zero_add]
  · rw [indFun_value_not_mem (twoObj S b hb hE) a (fun h => ha ((memObj_ballObj _ _ _ _ a).mp h)), map_zero]
    have h1 : a 0 - r ∉ mmSet := fun h => ha ((mem_twoSet_iff h00 hrb hb1 (a 0)).mpr (Or.inl h))
    have h2 : a 0 - -r ∉ mmSet := fun h => ha ((mem_twoSet_iff h00 hrb hb1 (a 0)).mpr (Or.inr h))
    rw [ecFun_value_not_mem r _ a h1, ecFun_value_not_mem (-r) _ a h2, add_zero]

/-- **Over `S⁰⟨√b⟩` the class of the two-point set `O'` is `2`.** -/
theorem twoPt_bc (h00 : M ⊨ Axioms.ACVF00) {b r : VF M} (hb : b.val ∈ (S.C.base : Set M)) (hrb : r * r = b)
    (hb1 : Valued.v b = 1) (hE : FinMCosets (twoSet b)) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (base_subset_ext0 S (cst r)) (twoPt S b hb hE) = 2 := by
  have hint := funBc_integral (base_subset_ext0 S (cst r)) (indFun S (twoObj S b hb hE))
  rw [funBc_twoObj h00 hb hrb hb1 hE, Setting.Fun.integral_add, ecFun_integral, ecFun_integral] at hint
  rw [twoPt, map_mul, ← hint]
  show Bounded.baseChangeKRC S.hc (ModelValueGroup M) _ (Bounded.qD S.hc (ModelValueGroup M) (S.C.base : Set M)) *
    (qInvS (ext0 S (cst r)) + qInvS (ext0 S (cst r))) = 2
  rw [baseChangeKRC_qD, ← two_mul, mul_left_comm, Bounded.qD_mul_qInvD, mul_one]

/-- **The class of a two-point set of `Ω`-points is nonzero**: for `b ∈ VF(S)` with `v(b) = 0`,
`[O'] = 𝐪 ∫ 𝟙_{O'} ≠ 0` in `KRC^⋄`, `O' = {x : v(x² - b) > 0}`. -/
theorem twoPt_ne_zero (h00 : M ⊨ Axioms.ACVF00) {b : VF M} (hb : b.val ∈ (S.C.base : Set M))
    (hb1 : Valued.v b = 1) (hE : FinMCosets (twoSet b)) : twoPt S b hb hE ≠ 0 := by
  letI : IsAlgClosed (VF M) := VFAlgClosed.isAlgClosed_vfType
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self b
  intro h0
  have h := twoPt_bc h00 hb hr.symm hb1 hE
  rw [h0, map_zero] at h
  exact kr_two_ne_zero (ext0 S (cst r)) h.symm

end TwoPoint

end FourierSection3.Bdd
