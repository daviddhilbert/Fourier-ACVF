import FourierSection3.BoundedKCCRing

/-!
# Section 3 over `KRC^⋄`: `Ω(S) → (KCC^⋄)^×`

For `c ∈ VF(S)`, `e_c = 𝟙_{c + 𝔐}` (`ecFun`, the translate of `𝟙_𝔐` by `c`) is `𝔐`-invariant, and

* `starFun_ec`: `e_c ⋆ e_d = e_{c + d}`; `ecFun_zero`: `e_0 = 𝟙_𝔐`;
* `kccExp c = [e_c] ∈ KCC^⋄` is a unit, and `c ↦ kccExp c` is a homomorphism from `(VF(S), +)` to
  `(KCC^⋄)^×` (`kccExp_add`, `kccExp_zero`, `kccExpUnit`);
* **`kccExp_eq_iff : kccExp c = kccExp d ↔ c - d ∈ 𝔐`**: the map `Ω(S) = VF(S)/𝔐(S) → (KCC^⋄)^×` is
  injective, **with no hypothesis**: `KRC^⋄ ≠ 0` is a theorem (Section 2,
  `Setting.krcDiamond_nontrivial`), and the residue characteristic is `0`.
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

/-! ### Arithmetic of `𝔐` -/

theorem add_mem_mmSet {x y : VF M} (hx : x ∈ mmSet) (hy : y ∈ mmSet) : x + y ∈ mmSet :=
  DiamondIntegral.Section7.Lemma720.lt_vfValue_add modelValued_compatible hx hy

theorem sub_mem_mmSet {x y : VF M} (hx : x ∈ mmSet) (hy : y ∈ mmSet) : x - y ∈ mmSet := by
  rw [sub_eq_add_neg]
  exact add_mem_mmSet hx (neg_mem_mmSet hy)

/-- Agreement with the same constant forces equality, when the other parameters are definable. -/
theorem Agr.eq_of_def {hc : CanonicalStructure.IsCanonical (M := M)} {A C : Set M}
    {x y : Bounded.KRCD hc G A} {z : Bounded.KRCD hc G C} (hxz : Agr hc x z) (hyz : Agr hc y z)
    (hdef : ∀ b ∈ C, A.Definable₁ LRV {b}) : x = y :=
  (hxz.trans hyz.symm (fun b hb => (hdef b hb).mono Set.subset_union_left)).eq

/-! ### `e_c` -/

section Exp

variable {S : Setting M}

/-- **`e_c = 𝟙_{c + 𝔐}`**, for `c ∈ VF(S)`. -/
def ecFun (S : Setting M) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) : S.Fun 1 :=
  Setting.Fun.translate S (cst c) (fun _ => hc) (mmFun S)

theorem sub_cst_def {T : Setting M} {c : VF M} (hc : c.val ∈ (T.C.base : Set M)) (a : Fin 1 → VF M) :
    ∀ b ∈ Bounded.adjoinPt (T.C.base : Set M) (a - cst c), (Bounded.adjoinPt (T.C.base : Set M) a).Definable₁ LRV {b} := by
  refine adjoinPt_definable (Bounded.subset_adjoinPt _ a) _ (fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact vf_sub_mem_closure' (mem_closure_of_mem (coord_mem_adjoinPt a 0))
    (mem_closure_of_mem (Or.inl hc))

theorem ecFun_value_mem (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) (a : Fin 1 → VF M)
    (ha : a 0 - c ∈ mmSet) : Setting.Fun.value S (ecFun S c hc) a = 1 := by
  have e : Agr S.hc (Setting.Fun.value S (ecFun S c hc) a) (Setting.Fun.value S (mmFun S) (a - cst c)) :=
    Setting.Fun.translate_value (S := S) (cst c) (fun _ => hc) (mmFun S) a
  rw [mmFun_value_mem (a - cst c) ha] at e
  exact Agr.eq_of_def e Agr.one (sub_cst_def hc a)

theorem ecFun_value_not_mem (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) (a : Fin 1 → VF M)
    (ha : a 0 - c ∉ mmSet) : Setting.Fun.value S (ecFun S c hc) a = 0 := by
  have e : Agr S.hc (Setting.Fun.value S (ecFun S c hc) a) (Setting.Fun.value S (mmFun S) (a - cst c)) :=
    Setting.Fun.translate_value (S := S) (cst c) (fun _ => hc) (mmFun S) a
  rw [mmFun_value_not_mem (a - cst c) ha] at e
  exact Agr.eq_of_def e Agr.zero (sub_cst_def hc a)

theorem ecFun_integral (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) :
    Setting.Fun.integral S (ecFun S c hc) = qInvS S := by
  rw [ecFun, Setting.Fun.integral_translate, mmFun_integral]

theorem ecFun_inv (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) : Inv S mmSet (ecFun S c hc) := by
  intro a a' ha
  have hiff : a 0 - c ∈ mmSet ↔ a' 0 - c ∈ mmSet := sub_mem_mmSet_iff ha
  by_cases h : a 0 - c ∈ mmSet
  · rw [ecFun_value_mem c hc a h, ecFun_value_mem c hc a' (hiff.mp h)]
    exact Agr.one
  · rw [ecFun_value_not_mem c hc a h, ecFun_value_not_mem c hc a' (fun h' => h (hiff.mpr h'))]
    exact Agr.zero

theorem ecFun_zero : ecFun S 0 S.zero_mem_base = mmFun S := by
  refine Setting.Fun.ext fun a => ?_
  by_cases h : a 0 ∈ mmSet
  · rw [ecFun_value_mem 0 S.zero_mem_base a (by simpa using h), mmFun_value_mem a h]
  · rw [ecFun_value_not_mem 0 S.zero_mem_base a (by simpa using h), mmFun_value_not_mem a h]

theorem ecFun_of_mem (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) (hcm : c ∈ mmSet) :
    ecFun S c hc = mmFun S := by
  refine Setting.Fun.ext fun a => ?_
  have hiff : a 0 - c ∈ mmSet ↔ a 0 ∈ mmSet := by
    have h := sub_mem_mmSet_iff (x := a 0 - c) (y := a 0) (d := 0) (by
      rw [show a 0 - c - a 0 = -c by ring]; exact neg_mem_mmSet hcm)
    simpa using h
  by_cases h : a 0 ∈ mmSet
  · rw [ecFun_value_mem c hc a (hiff.mpr h), mmFun_value_mem a h]
  · rw [ecFun_value_not_mem c hc a (fun h' => h (hiff.mp h')), mmFun_value_not_mem a h]

/-! ### `e_c ⋆ e_d = e_{c + d}` -/

theorem ec_add_mem (S : Setting M) (c d : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hd : d.val ∈ (S.C.base : Set M)) : (c + d).val ∈ (S.C.base : Set M) :=
  (Substructure.closure_le.mpr subset_rfl)
    (vf_add_mem_closure (mem_closure_of_mem hc) (mem_closure_of_mem hd))

/-- **`e_c ⋆ e_d = e_{c + d}`.** -/
theorem starFun_ec (c d : VF M) (hc : c.val ∈ (S.C.base : Set M)) (hd : d.val ∈ (S.C.base : Set M)) :
    starFun S (ecFun S c hc) (ecFun S d hd) = ecFun S (c + d) (ec_add_mem S c d hc hd) := by
  refine Setting.Fun.ext fun a => Agr.eq ?_
  set T := ext0 S a with hT
  have hcT : c.val ∈ (T.C.base : Set M) := base_subset_ext0 S a hc
  have hq : Agr S.hc (toPt S a (qS S)) (qS T) := by
    rw [show qS T = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S a) (qS S) from
      (baseChangeKRC_qD S.hc (base_subset_ext0 S a)).symm]
    exact Agr.scalar _ _ _
  have hqq : qS T * qInvS T = 1 := Bounded.qD_mul_qInvD _ _ _
  -- the integrand at `x`
  have hint : ∀ x : Fin 1 → VF M,
      Agr S.hc (Setting.Fun.value S (shearFun S (prodFun S (ecFun S d hd) (ecFun S c hc))) (pt2 a x))
        (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (a - x) x) (Setting.Fun.value S (ecFun S d hd) (a - x)) *
          Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (a - x) x) (Setting.Fun.value S (ecFun S c hc) x)) :=
    fun x => convIntegrand_value (ecFun S c hc) (ecFun S d hd) a x
  rw [starFun, smul_value]
  by_cases ha : a 0 - (c + d) ∈ mmSet
  · rw [ecFun_value_mem (c + d) _ a ha]
    have hsl : Setting.Fun.slice S.reduce a (shearFun S (prodFun S (ecFun S d hd) (ecFun S c hc))) =
        ecFun T c hcT := by
      refine slice_eq_of_agr _ _ _ (fun x => ?_)
      refine (hint x).trans ?_ (shear_params a x Set.subset_union_left)
      by_cases hx : x 0 - c ∈ mmSet
      · have hax : (a - x) 0 - d ∈ mmSet := by
          have e : (a - x) 0 - d = (a 0 - (c + d)) - (x 0 - c) := by simp; ring
          rw [e]; exact sub_mem_mmSet ha hx
        rw [ecFun_value_mem d hd _ hax, ecFun_value_mem c hc x hx, ecFun_value_mem c hcT x hx, map_one, map_one,
          one_mul]
        exact Agr.one
      · rw [ecFun_value_not_mem c hc x hx, ecFun_value_not_mem c hcT x hx, map_zero, mul_zero]
        exact Agr.zero
    have hconv : Agr S.hc (Setting.Fun.value S (convFun S (ecFun S c hc) (ecFun S d hd)) a) (qInvS T) := by
      refine pint_value_agr _ a _ ?_
      rw [hsl, ecFun_integral]
      exact Agr.refl _
    have h := hq.mul hconv
    rw [hqq] at h
    exact h.trans Agr.one (fun b hb => (ext0_definable S a b hb).mono Set.subset_union_left)
  · rw [ecFun_value_not_mem (c + d) _ a ha]
    have hsl : Setting.Fun.slice S.reduce a (shearFun S (prodFun S (ecFun S d hd) (ecFun S c hc))) = 0 := by
      refine slice_eq_of_agr _ _ _ (fun x => ?_)
      rw [Setting.Fun.value_zero]
      refine (hint x).trans ?_ (shear_params a x Set.subset_union_left)
      by_cases hx : x 0 - c ∈ mmSet
      · have hax : (a - x) 0 - d ∉ mmSet := by
          intro hax
          apply ha
          have e : a 0 - (c + d) = ((a - x) 0 - d) + (x 0 - c) := by simp; ring
          rw [e]; exact add_mem_mmSet hax hx
        rw [ecFun_value_not_mem d hd _ hax, map_zero, zero_mul]
        exact Agr.zero
      · rw [ecFun_value_not_mem c hc x hx, map_zero, mul_zero]
        exact Agr.zero
    have hconv : Agr S.hc (Setting.Fun.value S (convFun S (ecFun S c hc) (ecFun S d hd)) a) (0 : KR T) := by
      refine pint_value_agr _ a _ ?_
      rw [hsl, Setting.Fun.integral_zero]
      exact Agr.refl _
    have h := hq.mul hconv
    rw [mul_zero] at h
    exact h.trans Agr.zero (fun b hb => (ext0_definable S a b hb).mono Set.subset_union_left)

/-! ### `Ω(S) → (KCC^⋄)^×` -/

variable (S)

/-- **`exp(c) = [e_c] ∈ KCC^⋄`** for `c ∈ VF(S)`. -/
def kccExp (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) : KCC S :=
  Ideal.Quotient.mk (fnVOIdeal S) ⟨ecFun S c hc, ecFun_inv c hc⟩

variable {S}

theorem kccExp_add (c d : VF M) (hc : c.val ∈ (S.C.base : Set M)) (hd : d.val ∈ (S.C.base : Set M)) :
    kccExp S (c + d) (ec_add_mem S c d hc hd) = kccExp S c hc * kccExp S d hd := by
  rw [kccExp, kccExp, kccExp, ← map_mul]
  exact congrArg _ (Subtype.ext (starFun_ec c d hc hd).symm)

theorem kccExp_zero : kccExp S 0 S.zero_mem_base = 1 := by
  rw [kccExp, ← map_one (Ideal.Quotient.mk (fnVOIdeal S))]
  exact congrArg _ (Subtype.ext ecFun_zero)

theorem kccExp_congr {c d : VF M} (hc : c.val ∈ (S.C.base : Set M)) (h : c = d) :
    kccExp S c hc = kccExp S d (h ▸ hc) := by
  subst h; rfl

theorem neg_mem_base {c : VF M} (hc : c.val ∈ (S.C.base : Set M)) : (-c).val ∈ (S.C.base : Set M) :=
  (Substructure.closure_le.mpr subset_rfl) (vf_neg_mem_closure (mem_closure_of_mem hc))

theorem kccExp_mul_neg (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) :
    kccExp S c hc * kccExp S (-c) (neg_mem_base hc) = 1 := by
  rw [← kccExp_add, kccExp_congr _ (add_neg_cancel c), kccExp_zero]

/-- `exp(c)` as a unit of `KCC^⋄`. -/
def kccExpUnit (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) : (KCC S)ˣ :=
  ⟨kccExp S c hc, kccExp S (-c) (neg_mem_base hc), kccExp_mul_neg c hc,
    by rw [mul_comm]; exact kccExp_mul_neg c hc⟩

theorem kccExp_of_mem {c : VF M} (hc : c.val ∈ (S.C.base : Set M)) (hcm : c ∈ mmSet) :
    kccExp S c hc = 1 := by
  rw [kccExp, ← map_one (Ideal.Quotient.mk (fnVOIdeal S))]
  exact congrArg _ (Subtype.ext (ecFun_of_mem c hc hcm))

/-- **`exp(c) = 1` only for `c ∈ 𝔐`**, with no hypothesis: `KRC^⋄ ≠ 0` is a theorem. -/
theorem mem_of_kccExp_eq_one {c : VF M} (hc : c.val ∈ (S.C.base : Set M)) (h1 : kccExp S c hc = 1) :
    c ∈ mmSet := by
  by_contra hcm
  have hmem : (⟨ecFun S c hc, ecFun_inv c hc⟩ : FnOmega S) - 1 ∈ fnVOIdeal S := by
    rw [kccExp, ← map_one (Ideal.Quotient.mk (fnVOIdeal S))] at h1
    exact Ideal.Quotient.eq.mp h1
  have hinv : Inv S ooSet (ecFun S c hc - mmFun S) := hmem
  -- a point `t ∈ {1, -1}` of `𝒪 ∖ 𝔐` with `t - c ∉ 𝔐`
  obtain ⟨t, ht, htS, htO, htM, htc⟩ : ∃ t : VF M, (t = 1 ∨ t = -1) ∧ t.val ∈ (S.C.base : Set M) ∧
      -t ∈ ooSet ∧ t ∉ mmSet ∧ t - c ∉ mmSet := by
    by_cases h1c : (1 : VF M) - c ∈ mmSet
    · refine ⟨-1, Or.inr rfl, S.neg_one_mem_base, by simpa using one_mem_ooSet,
        fun h => one_not_mem_mmSet (by simpa using neg_mem_mmSet h), fun h => ?_⟩
      apply two_not_mem_mmSet S.C.model00
      have e : (2 : VF M) = (1 - c) - (-1 - c) := by ring
      rw [e]; exact sub_mem_mmSet h1c h
    · exact ⟨1, Or.inl rfl, S.one_mem_base, neg_one_mem_ooSet, one_not_mem_mmSet, h1c⟩
  have vsub : ∀ (f g : S.Fun 1) (a : Fin 1 → VF M),
      Setting.Fun.value S (f - g) a = Setting.Fun.value S f a - Setting.Fun.value S g a := fun f g a => by
    rw [sub_eq_add_neg, Setting.Fun.value_add, Setting.Fun.value_neg, ← sub_eq_add_neg]
  have h := hinv (cst 0) (cst t) (by simpa using htO)
  rw [vsub, vsub,
    ecFun_value_not_mem c hc (cst 0) (by simpa using fun h' => hcm (by simpa using neg_mem_mmSet h')),
    ecFun_value_not_mem c hc (cst t) htc, mmFun_value_mem (cst 0) zero_mem_mmSet,
    mmFun_value_not_mem (cst t) htM, sub_zero, zero_sub] at h
  have h0 : ∀ i, ((cst (0 : VF M)) i).val ∈ (S.C.base : Set M) := fun _ => S.zero_mem_base
  have ht' : ∀ i, ((cst t) i).val ∈ (S.C.base : Set M) := fun _ => htS
  have hU : Bounded.adjoinPt (S.C.base : Set M) (cst (0 : VF M)) ∪ Bounded.adjoinPt (S.C.base : Set M) (cst t) ⊆
      (S.C.base : Set M) := Set.union_subset (adjoinPt_sub_base subset_rfl _ h0) (adjoinPt_sub_base subset_rfl _ ht')
  have e := h.bc_eq (Set.subset_union_left.trans hU) (Set.subset_union_right.trans hU)
  rw [map_neg, map_one, map_zero, neg_eq_zero] at e
  exact (S.krcDiamond_nontrivial.exists_pair_ne.elim fun x hx => hx.elim fun y hxy =>
    hxy ((eq_of_zero_eq_one e.symm x y))).elim

/-- **`Ω(S) → (KCC^⋄)^×` is injective**: `exp(c) = exp(d)` iff `c - d ∈ 𝔐`. -/
theorem kccExp_eq_iff {c d : VF M} (hc : c.val ∈ (S.C.base : Set M)) (hd : d.val ∈ (S.C.base : Set M)) :
    kccExp S c hc = kccExp S d hd ↔ c - d ∈ mmSet := by
  have hcd : (c - d).val ∈ (S.C.base : Set M) := by
    rw [sub_eq_add_neg]; exact ec_add_mem S c (-d) hc (neg_mem_base hd)
  have key : kccExp S (c - d) hcd = kccExp S c hc * kccExp S (-d) (neg_mem_base hd) := by
    rw [kccExp_congr hcd (sub_eq_add_neg c d), kccExp_add]
  constructor
  · intro h
    refine mem_of_kccExp_eq_one hcd ?_
    rw [key, h, kccExp_mul_neg]
  · intro h
    have h1 := kccExp_of_mem hcd h
    rw [key] at h1
    calc kccExp S c hc = kccExp S c hc * (kccExp S (-d) (neg_mem_base hd) * kccExp S d hd) := by
          rw [mul_comm (kccExp S (-d) _), kccExp_mul_neg, mul_one]
      _ = kccExp S d hd := by rw [← mul_assoc, h1, one_mul]

end Exp

end FourierSection3.Bdd
