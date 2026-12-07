import FourierSection3.BoundedPaper
import Section3.GeneralCosetChoice
import Section3.GammaProjection

/-!
# Section 3 over `KRC^⋄`: the remaining laws around Theorem 3.5 and `KCC^⋄`

* `kcc_nontrivial`: `KCC^⋄ ≠ 0`, over every setting.
* **`Ω(S)` in `KCC^×`**: every coset of `𝔐` that is definable over the base contains a point of `VF(S)`
  (`exists_base_point_of_coset`, from special transformations' `lemma_3_13`); so `e_ω` is defined for every
  `ω ∈ Ω(S)` (`kccExpBall`, independent of the point: `kccExpBall_eq`), it is a unit (`isUnit_kccExpBall`), and
  `ω ↦ e_ω` is injective (`kccExpBall_eq_iff`).
* **The unit of `⋆`**: `𝟙_{𝔐×𝔐}` (`oneK`) lies in `fn(K)[Ω]` (`oneK_mem`) and `𝟙_{𝔐×𝔐} ⋆ p = p ⋆ 𝟙_{𝔐×𝔐} = p` for
  `p ∈ fn(K × Ω)` (`starK_oneK_left`, `starK_oneK_right`); **associativity of `⋆`** (`starK_assoc`).
* **`fn¹(K)[Ω]` is an ideal** (`fn1_starKfin`), **`fn(K)` and `fn^b(Ω)_fin` are subrings** of `fn^b(Ω)`
  (`fnK`, `fnOmegaFinRing`).
* **The embedding `fn(VFⁿ) ↪ fn(VFⁿ, KCC)`**, `f ↦ (x ↦ e_{f(x)})` (`embIFn`, injective: `embIFn_injective`).
* **Generators of `𝒜` with a constant shift** (the paper's generators `p − A_s(p)` are `antiDiagGens`): for
  `t ∈ 𝒪 ∩ VF(S)`, `A_{(t,-t)}` preserves `fn(K)[Ω]` (`antiDiag_mem`),
  `ρ(A_{(t,-t)} p) = ρ(p)` (`rhoFun_antiDiag`), so `p - A_{(t,-t)} p ∈ 𝒜 = ker ρ` (`gen_mem_ker`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section3.BallImaginaries
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section Laws

/-! ### `KCC^⋄ ≠ 0` -/

/-- **`KCC^⋄` is not the zero ring**, over every setting. -/
theorem kcc_nontrivial (S : Setting M) : Nontrivial (KCC S) :=
  haveI : Nontrivial (KR S) := S.krcDiamond_nontrivial
  (toKCC_injective (S := S)).nontrivial

/-! ### `Ω(S)` in the units of `KCC^⋄` -/

/-- **A ball definable over the base contains a point of the base.** -/
theorem exists_base_point_of_ball (S : Setting M) (D : Ball M) (hD : FamilyDefinableBase S.base {D}) :
    ∃ c : M, c ∈ (S.C.base : Set M) ∧ c ∈ underlying D := by
  obtain ⟨f, hfD, hfdef⟩ := lemma_3_13 (le_of_lt S.C.uncountable) S.C.saturated S.C.model00 S.base S.C.small
    S.generated {D} (Set.finite_singleton D) hD
  let D' : ({D} : Set (Ball M)) := ⟨D, rfl⟩
  have hrel := (centerRelation_definable_base S.base {D} f hfdef).image_real (fun _ : Fin 1 => (1 : Fin 2))
  have e : (fun x : Fin 2 → M => x ∘ (fun _ : Fin 1 => (1 : Fin 2))) '' centerRelation {D} f =
      {z : Fin 1 → M | z 0 ∈ ({f D'} : Set M)} := by
    ext z
    constructor
    · rintro ⟨x, ⟨E, -, hEx⟩, rfl⟩
      have hE : E = D' := Subtype.ext E.property
      rw [hE] at hEx
      exact hEx.symm
    · intro hz
      have hz' : z 0 = f D' := hz
      refine ⟨![f D', z 0], ⟨D', hfD D', hz'.symm⟩, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      rfl
  have hcl : DefinableClosureAtBase S.base .vf (f D') := by
    show DefinableOverBase S.base (fun _ : Fin 1 => SortTag.vf) {z | z 0 ∈ ({f D'} : Set M)}
    rw [← e]
    exact hrel
  have hmem : f D' ∈ (closureBase S.base).real := ⟨.vf, hcl⟩
  rw [S.closureBase_base] at hmem
  exact ⟨f D', hmem, hfD D'⟩

theorem mm_trans {x y z : VF M} (h1 : x - y ∈ mmSet) (h2 : y - z ∈ mmSet) : x - z ∈ mmSet := by
  have := add_mem_mmSet h1 h2
  rwa [show x - y + (y - z) = x - z by ring] at this

/-- **Every coset of `𝔐` definable over the base contains a point of `VF(S)`.** -/
theorem exists_base_point_of_coset (S : Setting M) (D : Ball M) (hD : FamilyDefinableBase S.base {D})
    (hcos : IsCosetOf mmSet D) : ∃ c : VF M, c.val ∈ (S.C.base : Set M) ∧ c.val ∈ underlying D := by
  obtain ⟨c, hcS, hcD⟩ := exists_base_point_of_ball S D hD
  obtain ⟨a, ha⟩ := hcos
  have hcD' := hcD
  rw [ha] at hcD'
  obtain ⟨x, -, rfl⟩ := hcD'
  exact ⟨x, hcS, hcD⟩

theorem coset_sub_mem {D : Ball M} (hcos : IsCosetOf mmSet D) {c d : VF M} (hc : c.val ∈ underlying D)
    (hd : d.val ∈ underlying D) : c - d ∈ mmSet := by
  obtain ⟨a, ha⟩ := hcos
  rw [ha] at hc hd
  obtain ⟨x, hx, hxc⟩ := hc
  obtain ⟨y, hy, hyd⟩ := hd
  have e1 : x = c := Subtype.ext hxc
  have e2 : y = d := Subtype.ext hyd
  subst e1; subst e2
  exact mm_trans hx (by have := neg_mem_mmSet hy; rwa [neg_sub] at this)

theorem coset_eq_of_points {D D' : Ball M} (hcos : IsCosetOf mmSet D) (hcos' : IsCosetOf mmSet D') {c c' : VF M}
    (hc : c.val ∈ underlying D) (hc' : c'.val ∈ underlying D') (hcc : c - c' ∈ mmSet) : D = D' := by
  obtain ⟨a, ha⟩ := hcos
  obtain ⟨a', ha'⟩ := hcos'
  rw [ha] at hc
  rw [ha'] at hc'
  obtain ⟨x, hx, hxc⟩ := hc
  obtain ⟨x', hx', hxc'⟩ := hc'
  have e1 : x = c := Subtype.ext hxc
  have e2 : x' = c' := Subtype.ext hxc'
  subst e1; subst e2
  have haa : a - a' ∈ mmSet := by
    have h1 : a - x ∈ mmSet := by have := neg_mem_mmSet hx; rwa [neg_sub] at this
    exact mm_trans (mm_trans h1 hcc) hx'
  apply underlying_injective
  rw [ha, ha']
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, mm_trans hz haa, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, mm_trans hz (by have := neg_mem_mmSet haa; rwa [neg_sub] at this), rfl⟩

variable (S : Setting M)

/-- A point of `VF(S)` in a definable coset `ω` of `𝔐`. -/
def ballPoint (D : Ball M) (hD : FamilyDefinableBase S.base {D}) (hcos : IsCosetOf mmSet D) : VF M :=
  Classical.choose (exists_base_point_of_coset S D hD hcos)

theorem ballPoint_spec (D : Ball M) (hD : FamilyDefinableBase S.base {D}) (hcos : IsCosetOf mmSet D) :
    (ballPoint S D hD hcos).val ∈ (S.C.base : Set M) ∧ (ballPoint S D hD hcos).val ∈ underlying D :=
  Classical.choose_spec (exists_base_point_of_coset S D hD hcos)

/-- **`e_ω` for every `ω ∈ Ω(S)`**: the class of `𝟙_ω`, through a point of `VF(S)` in `ω`. -/
def kccExpBall (D : Ball M) (hD : FamilyDefinableBase S.base {D}) (hcos : IsCosetOf mmSet D) : KCC S :=
  kccExp S (ballPoint S D hD hcos) (ballPoint_spec S D hD hcos).1

variable {S}

/-- `e_ω` does not depend on the point of `VF(S)` chosen in `ω`. -/
theorem kccExpBall_eq (D : Ball M) (hD : FamilyDefinableBase S.base {D}) (hcos : IsCosetOf mmSet D)
    (c : VF M) (hcS : c.val ∈ (S.C.base : Set M)) (hcD : c.val ∈ underlying D) :
    kccExpBall S D hD hcos = kccExp S c hcS :=
  (kccExp_eq_iff (S := S) _ _).mpr (coset_sub_mem hcos (ballPoint_spec S D hD hcos).2 hcD)

theorem isUnit_kccExpBall (D : Ball M) (hD : FamilyDefinableBase S.base {D}) (hcos : IsCosetOf mmSet D) :
    IsUnit (kccExpBall S D hD hcos) :=
  (kccExpUnit (S := S) _ (ballPoint_spec S D hD hcos).1).isUnit

/-- **`ω ↦ e_ω` is injective on `Ω(S)`.** -/
theorem kccExpBall_eq_iff (D D' : Ball M) (hD : FamilyDefinableBase S.base {D}) (hcos : IsCosetOf mmSet D)
    (hD' : FamilyDefinableBase S.base {D'}) (hcos' : IsCosetOf mmSet D') :
    kccExpBall S D hD hcos = kccExpBall S D' hD' hcos' ↔ D = D' := by
  constructor
  · intro h
    exact coset_eq_of_points hcos hcos' (ballPoint_spec S D hD hcos).2 (ballPoint_spec S D' hD' hcos').2
      ((kccExp_eq_iff (S := S) _ _).mp h)
  · rintro rfl
    rfl

/-! ### The unit and the associativity of `⋆` -/

variable (S) in
/-- **`𝟙_{𝔐×𝔐}`** on `VF²`. -/
def oneK : S.Fun (1 + 1) := prodFun S (mmFun S) (mmFun S)

theorem oneK_value (t s : Fin 1 → VF M) :
    Setting.Fun.value S (oneK S) (pt2 t s) = if t 0 ∈ mmSet ∧ s 0 ∈ mmSet then 1 else 0 := by
  show Setting.Fun.value S (prodFun S (mmFun S) (mmFun S)) (Fin.append t s) = _
  rw [prodFun_value]
  by_cases ht : t 0 ∈ mmSet <;> by_cases hs : s 0 ∈ mmSet
  · rw [mmFun_value_mem t ht, mmFun_value_mem s hs, map_one, map_one, mul_one, if_pos ⟨ht, hs⟩]
  · rw [mmFun_value_not_mem s hs, map_zero, mul_zero, if_neg (fun h => hs h.2)]
  · rw [mmFun_value_not_mem t ht, map_zero, zero_mul, if_neg (fun h => ht h.1)]
  · rw [mmFun_value_not_mem t ht, map_zero, zero_mul, if_neg (fun h => ht h.1)]

theorem mm_sub_iff {s s' : VF M} (h : s - s' ∈ mmSet) : s ∈ mmSet ↔ s' ∈ mmSet := by
  have h0 := sub_mem_mmSet_iff (d := 0) h
  simpa using h0

/-- **`𝟙_{𝔐×𝔐} ∈ fn(K)[Ω]`.** -/
theorem oneK_mem : oneK S ∈ fnKOfin S := by
  refine ⟨⟨fun t s hs => ?_, firstInv_prodFun_mm (mmFun S), fun t s s' hss => ?_⟩, mmSet, ⟨{0}, fun x => by simp⟩,
    (Bounded.maxObj S.hc (S.C.base : Set M)).carrier.definable, fun t s ht => ?_⟩
  · rw [oneK_value, if_neg (fun h => hs (mmSet_subset_ooSet h.2))]
  · rw [oneK_value, oneK_value]
    by_cases h : t 0 ∈ mmSet ∧ s 0 ∈ mmSet
    · rw [if_pos h, if_pos ⟨h.1, (mm_sub_iff hss).mp h.2⟩]; exact Agr.one
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, (mm_sub_iff hss).mpr h'.2⟩)]; exact Agr.zero
  · rw [oneK_value, if_neg (fun h => ht h.1)]

/-- **`𝟙_{𝔐×𝔐} * p = 𝐪⁻² p`** for `p` invariant under `𝔐` in each coordinate. -/
theorem convN_oneK (p : S.Fun (1 + 1)) (h1 : FirstInv S mmSet p) (h2 : SecondInv mmSet p) :
    convN S (oneK S) p = (qInvS S * qInvS S) • p := by
  refine Setting.Fun.ext fun w => ?_
  obtain ⟨t, s, rfl⟩ := exists_append w
  refine Agr.eq ?_
  set T := ext0 S (pt2 t s) with hT
  set Q := shearN S (prodFun S p (oneK S)) with hQ
  set c : KR T := Bounded.baseChangeKRC S.hc G (adjoinPt_subset_ext0 S (pt2 t s))
    (Setting.Fun.value S p (pt2 t s)) with hc
  have htT : (t 0).val ∈ (T.C.base : Set M) := (pt2_mem_ext0 t s).1
  have hsT : (s 0).val ∈ (T.C.base : Set M) := (pt2_mem_ext0 t s).2
  have hsl : Setting.Fun.slice (n := 1 + 1) (m := 1 + 1) S.reduce (pt2 t s) Q =
      c • funBc S T (base_subset_ext0 S (pt2 t s)) (oneK S) := by
    refine slice_eq_of_agr (S := S) (n := 1 + 1) (m := 1 + 1) Q (pt2 t s) _ (fun v => ?_)
    obtain ⟨v₁, v₂, rfl⟩ := exists_append v
    set C := Bounded.adjoinPt (T.C.base : Set M) (pt2 v₁ v₂) with hC
    have hBY : (T.C.base : Set M) ⊆ cl C := fun b hb => subset_cl C (Or.inl hb)
    have hB : (S.C.base : Set M) ⊆ cl C := (base_subset_ext0 S _).trans hBY
    have ht : (t 0).val ∈ cl C := hBY htT
    have hs : (s 0).val ∈ cl C := hBY hsT
    have hv₁ : (v₁ 0).val ∈ cl C := subset_cl C (mem_adjoinPt_pt2_left v₁ v₂)
    have hv₂ : (v₂ 0).val ∈ cl C := subset_cl C (mem_adjoinPt_pt2_right v₁ v₂)
    have s1 : ((t - v₁) 0).val ∈ cl C := vf_sub_mem_closure' ht hv₁
    have s2 : ((s - v₂) 0).val ∈ cl C := vf_sub_mem_closure' hs hv₂
    have e1 := convN_integrand (oneK S) p (pt2 t s) (Fin.append v₁ v₂)
    rw [show pt2 t s - Fin.append v₁ v₂ = pt2 (t - v₁) (s - v₂) from append_sub_append t v₁ s v₂] at e1
    have hBq : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (pt2 (t - v₁) (s - v₂)) (pt2 v₁ v₂)) ⊆ cl C :=
      adjoinPt_sub_cl hB _ (append_closure (pt2_closure s1 s2) (pt2_closure hv₁ hv₂))
    refine Agr.symm ?_
    rw [smul_value, funBc_value]
    have ho := oneK_value (S := S) v₁ v₂
    change Setting.Fun.value S (oneK S) (Fin.append v₁ v₂) = _ at ho
    rw [ho] at e1 ⊢
    by_cases hv : v₁ 0 ∈ mmSet ∧ v₂ 0 ∈ mmSet
    · rw [if_pos hv] at e1 ⊢
      rw [map_one, mul_one] at e1 ⊢
      have hp1 : Agr S.hc (Setting.Fun.value S p (pt2 (t - v₁) (s - v₂)))
          (Setting.Fun.value S p (pt2 t (s - v₂))) :=
        h1 (t - v₁) t (s - v₂) (by
          show t 0 - v₁ 0 - t 0 ∈ mmSet
          rw [show t 0 - v₁ 0 - t 0 = -v₁ 0 by ring]; exact neg_mem_mmSet hv.1)
      have hp2 : Agr S.hc (Setting.Fun.value S p (pt2 t (s - v₂))) (Setting.Fun.value S p (pt2 t s)) :=
        h2 t (s - v₂) s (by
          show s 0 - v₂ 0 - s 0 ∈ mmSet
          rw [show s 0 - v₂ 0 - s 0 = -v₂ 0 by ring]; exact neg_mem_mmSet hv.2)
      have hB1 : (T.C.base : Set M) ⊆ cl C := hBY
      have hB2 : Bounded.adjoinPt (S.C.base : Set M) (pt2 t s) ⊆ cl C :=
        (adjoinPt_subset_ext0 S (pt2 t s)).trans hBY
      have hB3 : Bounded.adjoinPt (S.C.base : Set M) (pt2 t (s - v₂)) ⊆ cl C :=
        adjoinPt_sub_cl hB _ (pt2_closure ht s2)
      have hB4 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (t - v₁) (s - v₂)) ⊆ cl C :=
        adjoinPt_sub_cl hB _ (pt2_closure s1 s2)
      exact agr_trans_cl (agr_trans_cl (agr_trans_cl (agr_trans_cl (agr_trans_cl (Agr.bc _ _) (Agr.bc _ _) hB1)
        hp2.symm hB2) hp1.symm hB3) (Agr.bc _ _).symm hB4) e1.symm hBq
    · rw [if_neg hv] at e1 ⊢
      rw [map_zero, mul_zero] at e1 ⊢
      exact agr_trans_cl Agr.zero e1.symm hBq
  have hint : Setting.Fun.integral T (Setting.Fun.slice (n := 1 + 1) (m := 1 + 1) S.reduce (pt2 t s) Q) =
      c * Bounded.baseChangeKRC S.hc G (base_subset_ext0 S (pt2 t s)) (qInvS S * qInvS S) := by
    rw [hsl, integral_smul, funBc_integral, oneK, prodFun_integral, mmFun_integral]
  have h3 := pint_agr_slice (n := 1 + 1) (m := 1 + 1) Q (pt2 t s)
  rw [hint] at h3
  rw [smul_value]
  refine h3.trans ?_ (fun b hb => (ext0_definable S _ b hb).mono Set.subset_union_left)
  rw [mul_comm]
  exact (Agr.scalar _ _ _).mul (Agr.bc _ _)

theorem qq_qInv : (qS S * qS S) * (qInvS S * qInvS S) = 1 := by
  rw [show (qS S * qS S) * (qInvS S * qInvS S) = (qInvS S * qS S) * (qInvS S * qS S) by ring, qInv_unit, one_mul]

/-- **`𝟙_{𝔐×𝔐} ⋆ p = p`** for `p ∈ fn(K × Ω)`. -/
theorem starK_oneK_left {p : S.Fun (1 + 1)} (hp : p ∈ fnKO S) : starK S (oneK S) p = p := by
  rw [starK, convN_oneK p hp.2.1 hp.2.2, smul_smul, qq_qInv, one_smul]

/-- **`p ⋆ 𝟙_{𝔐×𝔐} = p`** for `p ∈ fn(K × Ω)`. -/
theorem starK_oneK_right {p : S.Fun (1 + 1)} (hp : p ∈ fnKO S) : starK S p (oneK S) = p := by
  rw [starK, convN_comm, ← starK, starK_oneK_left hp]

/-- **Associativity of `⋆`.** -/
theorem starK_assoc (p q r : S.Fun (1 + 1)) : starK S (starK S p q) r = starK S p (starK S q r) := by
  rw [starK, starK, starK, starK, convN_smul_left, convN_smul_right, convN_assoc]

variable (S) in
/-- `𝟙_{𝔐×𝔐}` as an element of `fn(K)[Ω]`. -/
def oneKfin : fnKOfin S := ⟨oneK S, oneK_mem⟩

theorem starKfin_one_left (hMk : MinkowskiHyp S) (p : fnKOfin S) : starKfin S hMk (oneKfin S) p = p :=
  Subtype.ext (starK_oneK_left p.2.1)

theorem starKfin_one_right (hMk : MinkowskiHyp S) (p : fnKOfin S) : starKfin S hMk p (oneKfin S) = p :=
  Subtype.ext (starK_oneK_right p.2.1)

theorem starKfin_assoc (hMk : MinkowskiHyp S) (p q r : fnKOfin S) :
    starKfin S hMk (starKfin S hMk p q) r = starKfin S hMk p (starKfin S hMk q r) :=
  Subtype.ext (starK_assoc p.1 q.1 r.1)

/-! ### `fn¹(K)[Ω]` is an ideal -/

theorem kConst_convN {p q : S.Fun (1 + 1)} (hp : KConst p) (hq : KSupp q) : KConst (convN S q p) := by
  intro t s s' hs hs'
  refine pint_value_agree S _ (pt2 t s) (pt2 t s') (fun v => ?_)
  obtain ⟨v₁, v₂, rfl⟩ := exists_append v
  by_cases hv : v₂ 0 ∈ ooSet
  · have h1 := convN_integrand q p (pt2 t s) (Fin.append v₁ v₂)
    have h2 := convN_integrand q p (pt2 t s') (Fin.append v₁ v₂)
    have hg : Agr S.hc (Setting.Fun.value S p (pt2 t s - Fin.append v₁ v₂))
        (Setting.Fun.value S p (pt2 t s' - Fin.append v₁ v₂)) := by
      rw [pt2, pt2, append_sub_append, append_sub_append]
      exact hp (t - v₁) (s - v₂) (s' - v₂) (sub_mem_ooSet hs hv) (sub_mem_ooSet hs' hv)
    have hmid := (hg.mono (adjoinPt_append_left _ _) (adjoinPt_append_left _ _)).mul
      ((Agr.refl (Setting.Fun.value S q (Fin.append v₁ v₂))).mono (adjoinPt_append_right _ _)
        (adjoinPt_append_right _ _))
    have h3 := h1.trans hmid (shearN_params _ _ Set.subset_union_left)
    exact h3.trans h2.symm (shearN_params _ _ Set.subset_union_right)
  · rw [convN_integrand_zero q p (pt2 t s) (Fin.append v₁ v₂) (Or.inr (hq v₁ v₂ hv)),
      convN_integrand_zero q p (pt2 t s') (Fin.append v₁ v₂) (Or.inr (hq v₁ v₂ hv)), map_zero, map_zero]

/-- `p ⋆ q` is `K`-constant when `p` is and `q` vanishes unless `s ∈ 𝒪`. -/
theorem kConst_starK {p q : S.Fun (1 + 1)} (hp : KConst p) (hq : KSupp q) : KConst (starK S p q) := by
  rw [starK, convN_comm]
  exact (kConst_convN hp hq).smul _

/-- **`fn¹(K)[Ω]` is an ideal of `fn(K)[Ω]`.** -/
theorem fn1_starKfin (hMk : MinkowskiHyp S) {p : fnKOfin S} (hp : p ∈ fn1 S) (q : fnKOfin S) :
    starKfin S hMk p q ∈ fn1 S :=
  kConst_starK hp q.2.1.1

/-! ### Subrings of `fn^b(Ω)` -/

/-- The convolution `f * g` vanishes at `a` if, for every `x`, `f(x) = 0` or `g(a - x) = 0`. -/
theorem convFun_value_zero {f g : S.Fun 1} {a : Fin 1 → VF M}
    (h : ∀ x : Fin 1 → VF M, Setting.Fun.value S g (a - x) = 0 ∨ Setting.Fun.value S f x = 0) :
    Setting.Fun.value S (convFun S f g) a = 0 := by
  refine value_pint_zero (fun x => ?_)
  have e1 := shearFun_value (prodFun S g f) a x
  simp only [pt2] at e1
  rw [prodFun_value] at e1
  have h0 : Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (a - x) x) (Setting.Fun.value S g (a - x)) *
      Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (a - x) x) (Setting.Fun.value S f x) = 0 := by
    rcases h x with h | h
    · rw [h, map_zero, zero_mul]
    · rw [h, map_zero, mul_zero]
  rw [h0] at e1
  refine Agr.eq_of_def e1 Agr.zero ?_
  have ha : (a 0).val ∈ Substructure.closure LRV (Bounded.adjoinPt (S.C.base : Set M) (pt2 a x)) :=
    mem_closure_of_mem (mem_adjoinPt_pt2_left a x)
  have hx : (x 0).val ∈ Substructure.closure LRV (Bounded.adjoinPt (S.C.base : Set M) (pt2 a x)) :=
    mem_closure_of_mem (mem_adjoinPt_pt2_right a x)
  exact adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ (pt2_closure (vf_sub_mem_closure' ha hx) hx)

variable (S) in
/-- **`fn(K)`**: the elements of `fn^b(Ω)` that vanish outside `𝒪`; a subring. -/
def fnK : Subring (FnOmega S) where
  carrier := {f | ∀ a : Fin 1 → VF M, a 0 ∉ ooSet → Setting.Fun.value S f.1 a = 0}
  zero_mem' := fun a _ => Setting.Fun.value_zero _
  one_mem' := fun a ha => mmFun_value_not_mem a (fun h => ha (mmSet_subset_ooSet h))
  add_mem' := fun {f g} hf hg a ha => by
    show Setting.Fun.value S (f.1 + g.1) a = 0
    rw [Setting.Fun.value_add, hf a ha, hg a ha, add_zero]
  neg_mem' := fun {f} hf a ha => by
    show Setting.Fun.value S (-f.1) a = 0
    rw [Setting.Fun.value_neg, hf a ha, neg_zero]
  mul_mem' := fun {f g} hf hg a ha => by
    show Setting.Fun.value S (starFun S f.1 g.1) a = 0
    rw [starFun, smul_value, convFun_value_zero (fun x => ?_), mul_zero]
    by_cases hx : x 0 ∈ ooSet
    · left
      refine hg (a - x) (fun h => ha ?_)
      have := sub_mem_ooSet h (neg_mem_ooSet hx)
      simpa using this
    · exact Or.inr (hf x hx)

theorem finCosets_sum {E E' : Set (VF M)} (hE : FinCosets E) (hE' : FinCosets E') :
    FinCosets {x | ∃ y ∈ E, x - y ∈ E'} := by
  obtain ⟨Fs, hFs⟩ := hE
  obtain ⟨Fs', hFs'⟩ := hE'
  refine ⟨Finset.image (fun c : VF M × VF M => c.1 + c.2) (Fs ×ˢ Fs'), fun x => ?_⟩
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨c, hc, hyc⟩ := (hFs y).mp hy
    obtain ⟨c', hc', hxyc⟩ := (hFs' (x - y)).mp hxy
    refine ⟨c + c', Finset.mem_image.mpr ⟨(c, c'), Finset.mem_product.mpr ⟨hc, hc'⟩, rfl⟩, ?_⟩
    have := sub_mem_ooSet hyc (neg_mem_ooSet hxyc)
    rwa [show y - c - -(x - y - c') = x - (c + c') by ring] at this
  · rintro ⟨e, he, hxe⟩
    obtain ⟨⟨c, c'⟩, hcc, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hc, hc'⟩ := Finset.mem_product.mp hcc
    refine ⟨c, (hFs c).mpr ⟨c, hc, by rw [sub_self]; exact zero_mem_ooSet⟩, (hFs' (x - c)).mpr ⟨c', hc', ?_⟩⟩
    rw [show x - c - c' = x - (c + c') by ring]
    exact hxe

variable (S) in
/-- **`fn^b(Ω)_fin`** (`Paper.fnOmegaFin`) **is a subring of `fn^b(Ω)`**. -/
def fnOmegaFinRing : Subring (FnOmega S) where
  carrier := Paper.fnOmegaFin S
  zero_mem' := (Paper.fnOmegaFin S).zero_mem
  add_mem' := (Paper.fnOmegaFin S).add_mem
  neg_mem' := fun {f} hf => by
    have := (Paper.fnOmegaFin S).smul_mem (-1) hf
    rwa [neg_one_smul] at this
  one_mem' := ⟨ooSet, (Bounded.intObj S.hc (S.C.base : Set M)).carrier.definable, ⟨{0}, fun x => by simp⟩,
    fun a ha => mmFun_value_not_mem a (fun h => ha (mmSet_subset_ooSet h))⟩
  mul_mem' := by
    rintro f g ⟨E, hEd, hEf, hF⟩ ⟨E', hE'd, hE'f, hG⟩
    refine ⟨{x | ∃ y ∈ E, x - y ∈ E'}, minkowskiHyp S E E' hEd hE'd, finCosets_sum hEf hE'f, fun a ha => ?_⟩
    show Setting.Fun.value S (starFun S f.1 g.1) a = 0
    rw [starFun, smul_value, convFun_value_zero (fun x => ?_), mul_zero]
    by_cases hx : x 0 ∈ E
    · exact Or.inl (hG (a - x) (fun h => ha ⟨x 0, hx, h⟩))
    · exact Or.inr (hF x hx)

theorem fnOmegaFinRing_coe : ((fnOmegaFinRing S : Subring (FnOmega S)) : Set (FnOmega S)) = Paper.fnOmegaFin S := rfl

/-! ### The embedding `fn(VFⁿ) ↪ fn(VFⁿ, KCC)` -/

variable (S) in
/-- **`f ↦ (x ↦ e_{f(x)})`**, represented by `(d, x) ↦ 𝟙_𝔐(d) f(x)`. -/
def embIFn (n : ℕ) : S.Fun n →ₗ[KR S] IFn S n where
  toFun f := Submodule.Quotient.mk ⟨prodFun S (mmFun S) f, firstInv_prodFun_mm f⟩
  map_add' f g := by
    rw [← Submodule.Quotient.mk_add]
    exact congrArg _ (Subtype.ext (show prodFun S (mmFun S) (f + g) = prodFun S (mmFun S) f + prodFun S (mmFun S) g
      from prodFun_add_right _ _ _))
  map_smul' c f := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext (show prodFun S (mmFun S) (c • f) = c • prodFun S (mmFun S) f
      from prodFun_smul_right _ _ _))

theorem adjoinPt_append_cst_sub {n : ℕ} {c : VF M} (hc : c.val ∈ (S.C.base : Set M)) (x : Fin n → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst c) x) ⊆ Bounded.adjoinPt (S.C.base : Set M) x := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact Or.inl hb
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · exact Or.inl (by simpa [vfValues, Fin.append_left, cst] using hc)
    · exact Or.inr ⟨l, by simp [vfValues, Fin.append_right]⟩

/-- **The embedding is injective.** -/
theorem embIFn_injective (n : ℕ) : Function.Injective (embIFn S n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hO : FirstInv S ooSet (prodFun S (mmFun S) f) := (Submodule.Quotient.mk_eq_zero _).mp hf
  refine Setting.Fun.ext fun x => ?_
  rw [Setting.Fun.value_zero]
  have h := hO (cst 0) (cst 1) x (by
    show (0 : VF M) - 1 ∈ ooSet
    rw [zero_sub]; exact neg_mem_ooSet one_mem_ooSet)
  rw [prodFun_value, prodFun_value, mmFun_value_mem (cst 0) zero_mem_mmSet,
    mmFun_value_not_mem (cst 1) one_not_mem_mmSet, map_one, one_mul, map_zero, zero_mul] at h
  have h0 := adjoinPt_append_cst_sub (S := S) S.zero_mem_base x
  have h1 := adjoinPt_append_cst_sub (S := S) S.one_mem_base x
  refine Agr.eq_of_def ((Agr.bc _ _).symm.trans h (fun b hb => Bounded.definable₁_of_mem (Or.inl (h0 hb))))
    Agr.zero (fun b hb => Bounded.definable₁_of_mem (h1 hb))

/-! ### Generators of `𝒜` with a constant shift -/

theorem antiDiag_mem_base {t : VF M} (ht : t.val ∈ (S.C.base : Set M)) :
    ∀ j, ((pt2 (cst t) (cst (-t))) j).val ∈ (S.C.base : Set M) :=
  pt2_mem_base (T := S) ht (neg_mem_base ht)

variable (S) in
/-- **`A_{(t,-t)}`**: `p ↦ ((ω, s) ↦ p(ω - t, s + t))`, for `t ∈ VF(S)`. -/
def antiDiag (t : VF M) (ht : t.val ∈ (S.C.base : Set M)) (p : S.Fun (1 + 1)) : S.Fun (1 + 1) :=
  Setting.Fun.translate S (pt2 (cst t) (cst (-t))) (antiDiag_mem_base ht) p

theorem antiDiag_value (t : VF M) (ht : t.val ∈ (S.C.base : Set M)) (p : S.Fun (1 + 1)) (ω s : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (antiDiag S t ht p) (pt2 ω s))
      (Setting.Fun.value S p (pt2 (ω - cst t) (s - cst (-t)))) := by
  have h := Setting.Fun.translate_value (S := S) (pt2 (cst t) (cst (-t))) (antiDiag_mem_base ht) p (pt2 ω s)
  rw [show pt2 ω s - pt2 (cst t) (cst (-t)) = pt2 (ω - cst t) (s - cst (-t)) from
    append_sub_append ω (cst t) s (cst (-t))] at h
  exact h

theorem antiDiag_params (t : VF M) (ht : t.val ∈ (S.C.base : Set M)) (ω s : Fin 1 → VF M) {Y : Set M}
    (hY : Bounded.adjoinPt (S.C.base : Set M) (pt2 ω s) ⊆ Y) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (pt2 (ω - cst t) (s - cst (-t))), Y.Definable₁ LRV {b} := by
  have hω : (ω 0).val ∈ cl Y := subset_cl Y (hY (mem_adjoinPt_pt2_left ω s))
  have hs : (s 0).val ∈ cl Y := subset_cl Y (hY (mem_adjoinPt_pt2_right ω s))
  have htY : t.val ∈ cl Y := subset_cl Y (hY (Or.inl ht))
  have hnt : (-t).val ∈ cl Y := subset_cl Y (hY (Or.inl (neg_mem_base ht)))
  exact adjoinPt_definable (fun b hb => hY (Or.inl hb)) _
    (pt2_closure (vf_sub_mem_closure' hω htY) (vf_sub_mem_closure' hs hnt))

theorem antiDiag_zero (t : VF M) (ht : t.val ∈ (S.C.base : Set M)) (p : S.Fun (1 + 1)) (ω s : Fin 1 → VF M)
    (h0 : Setting.Fun.value S p (pt2 (ω - cst t) (s - cst (-t))) = 0) :
    Setting.Fun.value S (antiDiag S t ht p) (pt2 ω s) = 0 := by
  have e := antiDiag_value t ht p ω s
  rw [h0] at e
  exact Agr.eq_of_def e Agr.zero (antiDiag_params t ht ω s subset_rfl)

theorem singleton_definable {t : VF M} (ht : t.val ∈ (S.C.base : Set M)) :
    (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier ({t} : Set (VF M))) := by
  have h : (S.C.base : Set M).Definable LRV {z : Fin 1 → M | z 0 = t.val} :=
    (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ ht)
  have e : vfValues '' {a : Fin 1 → VF M | a 0 = t} = {z : Fin 1 → M | z 0 = t.val} := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      show (a 0).val = t.val
      rw [ha]
    · intro hz
      refine ⟨fun _ => t, rfl, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact hz.symm
  rw [← e] at h
  exact Bounded.mixed_vf_definable h

/-- **`A_{(t,-t)}` preserves `fn(K)[Ω]`** for `t ∈ 𝒪 ∩ VF(S)`. -/
theorem antiDiag_mem {t : VF M} (ht : t.val ∈ (S.C.base : Set M)) (htO : t ∈ ooSet) {p : S.Fun (1 + 1)}
    (hp : p ∈ fnKOfin S) : antiDiag S t ht p ∈ fnKOfin S := by
  obtain ⟨⟨hK, h1, h2⟩, E, hE, hEd, hT⟩ := hp
  refine ⟨⟨fun ω s hs => ?_, fun d d' x hdd => ?_, fun ω s s' hss => ?_⟩, {x | x - t ∈ E}, ?_, ?_,
    fun ω s hω => ?_⟩
  · refine antiDiag_zero t ht p ω s (hK _ _ (fun h => hs ?_))
    have := sub_mem_ooSet h htO
    simpa using this
  · have e1 := antiDiag_value t ht p d x
    have e2 := antiDiag_value t ht p d' x
    have hm := h1 (d - cst t) (d' - cst t) (x - cst (-t)) (by
      show d 0 - t - (d' 0 - t) ∈ mmSet
      rw [show d 0 - t - (d' 0 - t) = d 0 - d' 0 by ring]; exact hdd)
    exact (e1.trans hm (antiDiag_params t ht d x Set.subset_union_left)).trans e2.symm
      (antiDiag_params t ht d' x Set.subset_union_right)
  · have e1 := antiDiag_value t ht p ω s
    have e2 := antiDiag_value t ht p ω s'
    have hm := h2 (ω - cst t) (s - cst (-t)) (s' - cst (-t)) (by
      show s 0 - -t - (s' 0 - -t) ∈ mmSet
      rw [show s 0 - -t - (s' 0 - -t) = s 0 - s' 0 by ring]; exact hss)
    exact (e1.trans hm (antiDiag_params t ht ω s Set.subset_union_left)).trans e2.symm
      (antiDiag_params t ht ω s' Set.subset_union_right)
  · obtain ⟨Fs, hFs⟩ := hE
    refine ⟨Fs.image (· + t), fun x => ?_⟩
    rw [Set.mem_setOf_eq, hFs]
    constructor
    · rintro ⟨c, hc, hxc⟩
      exact ⟨c + t, Finset.mem_image.mpr ⟨c, hc, rfl⟩, by rwa [show x - (c + t) = x - t - c by ring]⟩
    · rintro ⟨c', hc', hxc⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      exact ⟨c, hc, by rwa [show x - t - c = x - (c + t) by ring]⟩
  · have hm := minkowskiHyp S E {t} hEd (singleton_definable ht)
    have e : {x : VF M | ∃ y ∈ E, x - y ∈ ({t} : Set (VF M))} = {x | x - t ∈ E} := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        have : x - y = t := hxy
        show x - t ∈ E
        rwa [show x - t = y by rw [← this]; ring]
      · intro hx
        exact ⟨x - t, hx, show x - (x - t) = t by ring⟩
    rwa [e] at hm
  · exact antiDiag_zero t ht p ω s (hT _ _ hω)

/-- **`ρ(A_{(t,-t)} p) = ρ(p)`** for `t ∈ VF(S)`: the substitution `y ↦ y - t` in the integral defining `ρ`. -/
theorem rhoFun_antiDiag (t : VF M) (ht : t.val ∈ (S.C.base : Set M)) (p : S.Fun (1 + 1)) :
    rhoFun S (antiDiag S t ht p) = rhoFun S p := by
  unfold rhoFun
  congr 1
  refine pint_eq_of_slices _ _ (fun d => ?_)
  set T := ext0 S d with hT
  have hcT : ∀ j, ((cst t : Fin 1 → VF M) j).val ∈ (T.C.base : Set M) := fun _ => base_subset_ext0 S d ht
  have hsl : Setting.Fun.slice (n := 1) (m := 1) S.reduce d (rhoIntegrand S (antiDiag S t ht p) : S.Fun (1 + 1)) =
      Setting.Fun.translate T (cst t) hcT
        (Setting.Fun.slice (n := 1) (m := 1) S.reduce d (rhoIntegrand S p : S.Fun (1 + 1))) := by
    refine slice_eq_of_agr (S := S) (n := 1) (m := 1) (rhoIntegrand S (antiDiag S t ht p)) d _ (fun y => ?_)
    set C := Bounded.adjoinPt (T.C.base : Set M) y with hC
    have hBY : (T.C.base : Set M) ⊆ cl C := fun b hb => subset_cl C (Or.inl hb)
    have hB : (S.C.base : Set M) ⊆ cl C := (base_subset_ext0 S d).trans hBY
    have hd : (d 0).val ∈ cl C := hBY (coord_mem_ext0 d 0)
    have hy : (y 0).val ∈ cl C := subset_cl C (coord_mem_adjoinPt y 0)
    have htC : t.val ∈ cl C := hB ht
    have hntC : (-t).val ∈ cl C := hB (neg_mem_base ht)
    have s1 : ((y - cst t) 0).val ∈ cl C := vf_sub_mem_closure' hy htC
    have s2 : ((d - y) 0).val ∈ cl C := vf_sub_mem_closure' hd hy
    have s3 : ((d - (y - cst t)) 0).val ∈ cl C := vf_sub_mem_closure' hd s1
    have e1 : Agr S.hc (Setting.Fun.value T (Setting.Fun.translate T (cst t) hcT
        (Setting.Fun.slice (n := 1) (m := 1) S.reduce d (rhoIntegrand S p : S.Fun (1 + 1)))) y)
        (Setting.Fun.value T (Setting.Fun.slice (n := 1) (m := 1) S.reduce d (rhoIntegrand S p : S.Fun (1 + 1)))
          (y - cst t)) :=
      Setting.Fun.translate_value (S := T) (cst t) hcT _ y
    have e2 := slice_agr (n := 1) (m := 1) (rhoIntegrand S p) d (y - cst t)
    have e3 := rhoIntegrand_value p d (y - cst t)
    have e4 := rhoIntegrand_value (antiDiag S t ht p) d y
    have e5 := antiDiag_value t ht p y (d - y)
    have hpt : d - y - cst (-t) = d - (y - cst t) := by
      funext i
      simp only [Pi.sub_apply, cst]
      ring
    rw [hpt] at e5
    have hB1 : Bounded.adjoinPt (T.C.base : Set M) (y - cst t) ⊆ cl C :=
      adjoinPt_sub_cl hBY _ (fun i => by rw [Subsingleton.elim i 0]; exact s1)
    have hB2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (y - cst t)) ⊆ cl C :=
      adjoinPt_sub_cl hB _ (append_closure (fun i => by rw [Subsingleton.elim i 0]; exact hd)
        (fun i => by rw [Subsingleton.elim i 0]; exact s1))
    have hB3 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (y - cst t) (d - (y - cst t))) ⊆ cl C :=
      adjoinPt_sub_cl hB _ (pt2_closure s1 s3)
    have hB4 : Bounded.adjoinPt (S.C.base : Set M) (pt2 y (d - y)) ⊆ cl C :=
      adjoinPt_sub_cl hB _ (pt2_closure hy s2)
    exact (agr_trans_cl (agr_trans_cl (agr_trans_cl (agr_trans_cl e1 e2 hB1) e3 hB2) e5.symm hB3) e4.symm hB4).symm
  rw [hsl, Setting.Fun.integral_translate]

/-- **The generators with a constant shift lie in `𝒜`**: `p - A_{(t,-t)} p ∈ ker ρ` for `p ∈ fn(K)[Ω]` and `t ∈ 𝒪 ∩ VF(S)`. -/
theorem gen_mem_ker {t : VF M} (ht : t.val ∈ (S.C.base : Set M)) (htO : t ∈ ooSet) (p : fnKOfin S) :
    p - ⟨antiDiag S t ht p.1, antiDiag_mem ht htO p.2⟩ ∈ LinearMap.ker (rhoLin S) := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact Subtype.ext (rhoFun_antiDiag t ht p.1).symm

/-! ### Hypothesis-free forms (the hypotheses discharged by Section 2) -/

variable (S) in
/-- **`σ ∘ ρ` is surjective**, over every setting. -/
theorem rhoKCC_surjective_bounded : Function.Surjective (rhoKCC S) := rhoKCC_surjective (centresHyp S)

variable (S) in
/-- **The kernel of `σ ∘ ρ` is `fn¹(K)[Ω] + 𝒜`**, over every setting. -/
theorem ker_rhoKCC_bounded : LinearMap.ker (rhoKCC S) = fn1 S ⊔ LinearMap.ker (rhoLin S) :=
  ker_rhoKCC (centresHyp S) (minkowskiHyp S)

theorem starKb_comm (p q : fnKOfin S) : starKb S p q = starKb S q p := starKfin_comm (minkowskiHyp S) p q

theorem starKb_assoc (p q r : fnKOfin S) : starKb S (starKb S p q) r = starKb S p (starKb S q r) :=
  starKfin_assoc (minkowskiHyp S) p q r

theorem starKb_one_left (p : fnKOfin S) : starKb S (oneKfin S) p = p := starKfin_one_left (minkowskiHyp S) p

theorem starKb_one_right (p : fnKOfin S) : starKb S p (oneKfin S) = p := starKfin_one_right (minkowskiHyp S) p

theorem fn1_starKb {p : fnKOfin S} (hp : p ∈ fn1 S) (q : fnKOfin S) : starKb S p q ∈ fn1 S :=
  fn1_starKfin (minkowskiHyp S) hp q

end Laws

end FourierSection3.Bdd
