import FourierSection3.Polydiscs
import Section3.GammaDefinableClosureField

/-!
# Integrals of additive characters over polydiscs: Lemma 3.14

Over a setting `S` (in the paper `S⟨a, b, c⟩`), for `a, b ∈ VF(S)^{m+1}`, `c ∈ VF(S)` and radii
`γᵢ ∈ Γ(S)`, the function `exp(χ_b + t)` on `𝔟 = 𝔬(a, γ)`, with `t = θ(c)`, is represented by
`(x, d) ↦ 𝟙_𝔟(x) 𝟙_{χ_b(x) + t}(d) = 𝟙_𝔟(x) 𝟙_𝔐(d - x · b - c)` (`expRep`): the
pullback of `𝟙_𝔟` along `(x, d) ↦ x` times the pullback of `𝟙_𝔐` along the linear point map.

* `expRep` is an integrable representative (`expRep_mem`).
* `e_ω` for `ω = θ(C)`, `C ∈ VF(S)`: the class of `𝟙_{C + 𝔐}` in `KCC` (`expClass`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

local notation "Γ∞" => Values.GammaTop (M := M)

/-! ### More closure and order facts -/

theorem inv_mem_base (T : Setting M) {x : VFType (M := M)} (hx : x.val ∈ T.base.real) :
    (x⁻¹).val ∈ T.base.real := by
  have hcl : (closureBase T.base).real = T.base.real := by rw [T.closureBase_base]
  rw [← hcl] at hx ⊢
  obtain ⟨σ, hσ⟩ := hx
  have he : σ = .vf := CanonicalStructure.sort_unique hM (hσ.proper x.val (Set.mem_singleton _)) x.property
  subst he
  exact ⟨.vf, definableClosureAtBase_vf_inv T.base x hσ⟩

theorem one_mem_base (T : Setting M) : (1 : VFType (M := M)).val ∈ T.base.real := by
  have hcl : (closureBase T.base).real = T.base.real := by rw [T.closureBase_base]
  rw [← hcl]
  exact closureBase_real_fun_mem T.hc T.base Fn.vfOne ![] (fun i => i.elim0)

/-- Below every element of `Γ ∪ {∞}` there is an element of `Γ`. -/
theorem exists_gamma_lt (T : Setting M) (β : Γ∞) : ∃ γ : Values.Gamma (M := M), γ.val < β := by
  by_cases hβ : β = 0
  · refine ⟨1, ?_⟩
    rw [hβ]
    exact SpecialTransformations.Section9.value_lt_infinity
      (SpecialTransformations.Section9.finiteValue_ne_zero 1)
  · have hβ' : β ≠ Values.infinity := by rw [Values.infinity_eq_zero]; exact hβ
    let g : Values.Gamma (M := M) := ⟨β, hβ'⟩
    refine ⟨g * T.γ⁻¹, ?_⟩
    have hs : (1 : Γ∞) < T.γ.val := by
      have := T.hγ1
      rw [← Values.gamma_val_one]; exact this
    have hs0 : T.γ.val ≠ 0 := SpecialTransformations.Section9.finiteValue_ne_zero T.γ
    have hinv : T.γ.val⁻¹ < 1 := by
      have := mul_lt_mul_of_ne_zero hs (inv_ne_zero hs0)
      rwa [one_mul, mul_inv_cancel₀ hs0] at this
    rw [Values.gamma_val_mul, Values.gamma_val_inv]
    have := mul_lt_mul_of_ne_zero hinv (show g.val ≠ 0 from hβ)
    rwa [one_mul, mul_comm] at this

/-! ### Values of pulled-back indicators -/

variable {S : Setting M}

theorem value_pull_ind {m n : ℕ} (θ : S.VFPointMap m n) (D : VFSet S n) (z : Fin (m+1) → VFType (M := M)) :
    ((indicator S D).pull θ).value z = if θ.toFun z ∈ D.carrier then 1 else 0 := by
  rw [Fn.value_pull]
  split_ifs with h
  · rw [value_indicator_mem S D _ h, map_one]
  · rw [value_indicator_not_mem S D _ h, map_zero]

/-- Values that are `1` or `0` according to equivalent conditions agree after base change. -/
theorem krcExt_ite_congr {T U V : Setting M} (h : T.Le V) (h' : U.Le V) {P Q : Prop} [Decidable P] [Decidable Q]
    (hPQ : P ↔ Q) : krcExt h (if P then (1 : T.KRC) else 0) = krcExt h' (if Q then (1 : U.KRC) else 0) := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (hPQ.mp hP), map_one, map_one]
  · rw [if_neg hP, if_neg (fun hQ => hP (hPQ.mpr hQ)), map_zero, map_zero]

/-! ### `e_ω` for `ω = θ(C)` -/

variable (S)

/-- `𝟙_{C + 𝔐}`: the pullback of `𝟙_𝔐` along `d ↦ d - C`. -/
def expFn (C : VFType (M := M)) (hC : C.val ∈ S.base.real) : S.Fn 0 :=
  (indicator S (mmVF S)).pull (affVFPointMap S false (fun _ => C) (fun _ => hC))

variable {S}

theorem expFn_value (C : VFType (M := M)) (hC : C.val ∈ S.base.real) (d : Fin 1 → VFType (M := M)) :
    (expFn S C hC).value d = if d 0 - C ∈ MMset then 1 else 0 := value_pull_ind _ _ d

theorem expFn_isInvariant (C : VFType (M := M)) (hC : C.val ∈ S.base.real) :
    IsInvariant S MMset (expFn S C hC) := by
  intro x x' e he _ h2 h h'
  rw [expFn_value, expFn_value]
  apply krcExt_ite_congr
  have h2' : x' 0 = x 0 - e := h2
  rw [h2']
  constructor
  · intro hx; rw [show x 0 - e - C = (x 0 - C) - e by ring]; exact MMset_sub hx he
  · intro hx; rw [show x 0 - C = (x 0 - e - C) + e by ring]; exact MMset_add hx he

theorem expFn_bound (C : VFType (M := M)) (hC : C.val ∈ S.base.real) :
    ∃ γ : Values.Gamma (M := M), LastBound γ (expFn S C hC) := by
  obtain ⟨γ, hγ⟩ := exists_gamma_lt S (min 1 (vval C))
  refine ⟨γ, fun x hx => ?_⟩
  rw [expFn_value, if_neg]
  intro hm
  apply hx
  have hd : x (Fin.last 0) = (x 0 - C) + C := by
    rw [sub_add_cancel]; rfl
  rw [hd]
  refine lt_of_lt_of_le hγ (le_vval_add ?_ (min_le_right _ _))
  exact le_trans (min_le_left _ _) (le_of_lt ((mem_MMset_iff _).mp hm))

theorem expFn_mem (C : VFType (M := M)) (hC : C.val ∈ S.base.real) : expFn S C hC ∈ fnbOmega S := by
  obtain ⟨γ, hγ⟩ := expFn_bound C hC
  exact ⟨expFn_isInvariant C hC, hγ.hasBoundedSupport⟩

variable (S)

/-- **`e_ω = exp(ω) ∈ KCC` for `ω = θ(C)`** (the notation `exp` before Definition 3.8). -/
def expClass (C : VFType (M := M)) (hC : C.val ∈ S.base.real) : KCC S :=
  kccMk S ⟨expFn S C hC, expFn_mem C hC⟩

/-! ### The representative of `exp(χ_b + t)` on `𝔬(a, γ)` -/

section ExpRep

variable {m : ℕ} (a b : Fin (m+1) → VFType (M := M)) (c : VFType (M := M))
  (γ : Fin (m+1) → Values.Gamma (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
  (hb : ∀ i, (b i).val ∈ S.base.real) (hc : c.val ∈ S.base.real) (hγ : ∀ i, γ i ∈ S.base.gamma)

/-- **`(x, d) ↦ 𝟙_{𝔬(a,γ)}(x) 𝟙_𝔐(d - x · b - c)`**, representing `exp(χ_b + θ(c))` on `𝔬(a, γ)`
. -/
def expRep : S.Fn (m+1) :=
  (indicator S (polydisc S a ha γ hγ)).pull (projInit S m) *
    (indicator S (mmVF S)).pull (linVFPointMap S b c hb hc)

/-- The condition for `expRep (x, d) = 1`. -/
def ExpCond (z : Fin (m+2) → VFType (M := M)) : Prop :=
  (∀ i, (γ i).val < vval (z i.castSucc - a i)) ∧ linForm b c z ∈ MMset

variable {S a b c γ ha hb hc hγ}

theorem expRep_value (z : Fin (m+2) → VFType (M := M)) :
    (expRep S a b c γ ha hb hc hγ).value z = if ExpCond a b c γ z then 1 else 0 := by
  have e1 : (projInit S m).toFun z ∈ (polydisc S a ha γ hγ).carrier ↔
      ∀ i, (γ i).val < vval (z i.castSucc - a i) := Iff.rfl
  have e2 : (linVFPointMap S b c hb hc).toFun z ∈ (mmVF S).carrier ↔ linForm b c z ∈ MMset := Iff.rfl
  have hv := Fn.value_mul ((indicator S (polydisc S a ha γ hγ)).pull (projInit S m))
    ((indicator S (mmVF S)).pull (linVFPointMap S b c hb hc)) z
  rw [value_pull_ind, value_pull_ind] at hv
  refine hv.trans ?_
  by_cases h1 : ∀ i, (γ i).val < vval (z i.castSucc - a i)
  · by_cases h2 : linForm b c z ∈ MMset
    · rw [if_pos (e1.mpr h1), if_pos (e2.mpr h2), if_pos (show ExpCond a b c γ z from ⟨h1, h2⟩), one_mul]
    · rw [if_pos (e1.mpr h1), if_neg (fun h => h2 (e2.mp h)),
        if_neg (show ¬ ExpCond a b c γ z from fun h => h2 h.2), mul_zero]
  · rw [if_neg (fun h => h1 (e1.mp h)), if_neg (show ¬ ExpCond a b c γ z from fun h => h1 h.1), zero_mul]

theorem expRep_lastInv : LastInv S MMset (expRep S a b c γ ha hb hc hγ) := by
  intro z z' e he h1 h2 h h'
  rw [expRep_value, expRep_value]
  apply krcExt_ite_congr
  have hl : linForm b c z' = linForm b c z - e := by
    unfold linForm
    rw [h2]
    simp only [h1]
    ring
  unfold ExpCond
  rw [hl]
  simp only [h1]
  constructor
  · rintro ⟨hx, hm⟩; exact ⟨hx, MMset_sub hm he⟩
  · rintro ⟨hx, hm⟩
    refine ⟨hx, ?_⟩
    rw [show linForm b c z = (linForm b c z - e) + e by ring]
    exact MMset_add hm he

theorem expRep_bound : ∃ γ₀ : Values.Gamma (M := M), LastBound γ₀ (expRep S a b c γ ha hb hc hγ) := by
  let t : Fin (m+1) → Γ∞ := fun i => min (vval (a i)) (γ i).val * vval (b i)
  let β : Γ∞ := min (min 1 (vval c)) (Finset.univ.inf' Finset.univ_nonempty t)
  obtain ⟨γ₀, hγ₀⟩ := exists_gamma_lt S β
  refine ⟨γ₀, fun z hz => ?_⟩
  rw [expRep_value, if_neg]
  rintro ⟨hx, hm⟩
  apply hz
  have hd : z (Fin.last (m+1)) = linForm b c z + ((∑ i, z i.castSucc * b i) + c) := by
    unfold linForm; ring
  rw [hd]
  refine lt_of_lt_of_le hγ₀ (le_vval_add ?_ (le_vval_add ?_ ?_))
  · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_of_lt ((mem_MMset_iff _).mp hm))
  · apply le_vval_sum
    intro i
    have hti : β ≤ t i := le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i))
    refine le_trans hti ?_
    rw [vval_mul]
    apply mul_le_mul_left
    have hzi : z i.castSucc = a i + (z i.castSucc - a i) := by ring
    rw [hzi]
    exact le_vval_add (min_le_left _ _) (le_trans (min_le_right _ _) (le_of_lt (hx i)))
  · exact le_trans (min_le_left _ _) (min_le_right _ _)

theorem expRep_mem : expRep S a b c γ ha hb hc hγ ∈ intRepSubmodule S m :=
  ⟨expRep_lastInv, expRep_bound⟩

variable (S a b c γ ha hb hc hγ)

/-- **`exp(χ_b + θ(c))` on `𝔬(a, γ)` as an integrable `KCC`-valued function.** -/
def expIfn : Ifn S m := Submodule.Quotient.mk ⟨expRep S a b c γ ha hb hc hγ, expRep_mem⟩

/-- The point `a · b + c`. -/
def expCentre : VFType (M := M) := (∑ i, a i * b i) + c

include ha hb hc in
theorem expCentre_mem : (expCentre a b c).val ∈ S.base.real :=
  add_mem_base S (sum_mem_base S _ (fun i => mul_mem_base S (ha i) (hb i))) hc

variable {S a b c γ ha hb hc hγ}

/-! ### Lemma 3.14, first case -/

theorem one_lt_vval_prod {x y : VFType (M := M)} {g : Values.Gamma (M := M)} (hx : g.val < vval x)
    (hy : g⁻¹.val ≤ vval y) : (1 : Γ∞) < vval (x * y) := by
  rw [vval_mul]
  by_cases hy0 : vval y = 0
  · rw [hy0, mul_zero]
    exact SpecialTransformations.Section9.value_lt_infinity one_ne_zero
  · have h1 : (1 : Γ∞) = g.val * g⁻¹.val := by
      rw [Values.gamma_val_inv, mul_inv_cancel₀ (SpecialTransformations.Section9.finiteValue_ne_zero g)]
    rw [h1]
    exact lt_of_le_of_lt (mul_le_mul_right hy g.val) (mul_lt_mul_of_ne_zero hx hy0)

theorem krcExt_ite_one {T U : Setting M} (h : T.Le U) (P : Prop) [Decidable P] :
    krcExt h (if P then (1 : T.KRC) else 0) = if P then 1 else 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos hP, map_one]
  · rw [if_neg hP, if_neg hP, map_zero]

theorem ite_mul_ite_one {R : Type*} [CommRing R] (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : R) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem expCond_iff (hbγ : ∀ i, (γ i)⁻¹.val ≤ vval (b i)) (z : Fin (m+2) → VFType (M := M)) :
    ExpCond a b c γ z ↔ (∀ i, (γ i).val < vval (z i.castSucc - a i)) ∧
      z (Fin.last (m+1)) - expCentre a b c ∈ MMset := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hD : (∑ i, (z i.castSucc - a i) * b i) ∈ MMset :=
      (mem_MMset_iff _).mpr (lt_vval_sum (one_ne_zero_top (M := M)) _
        (fun i => one_lt_vval_prod (h1 i) (hbγ i)))
    have e : z (Fin.last (m+1)) - expCentre a b c = linForm b c z + ∑ i, (z i.castSucc - a i) * b i := by
      unfold linForm expCentre
      rw [Finset.sum_congr rfl (fun i _ => sub_mul (z i.castSucc) (a i) (b i)), Finset.sum_sub_distrib]
      ring
    exact (congrArg (fun t => t ∈ MMset) e).mpr (MMset_add h2 hD)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hD : (∑ i, (z i.castSucc - a i) * b i) ∈ MMset :=
      (mem_MMset_iff _).mpr (lt_vval_sum (one_ne_zero_top (M := M)) _
        (fun i => one_lt_vval_prod (h1 i) (hbγ i)))
    have e : linForm b c z = (z (Fin.last (m+1)) - expCentre a b c) - ∑ i, (z i.castSucc - a i) * b i := by
      unfold linForm expCentre
      rw [Finset.sum_congr rfl (fun i _ => sub_mul (z i.castSucc) (a i) (b i)), Finset.sum_sub_distrib]
      ring
    exact (congrArg (fun t => t ∈ MMset) e).mpr (MMset_sub h2 hD)

theorem expRep_eq_prod (hbγ : ∀ i, (γ i)⁻¹.val ≤ vval (b i)) :
    expRep S a b c γ ha hb hc hγ =
      (indicator S (polydisc S a ha γ hγ)).pull (projInit S m) *
        (expFn S (expCentre a b c) (expCentre_mem S a b c ha hb hc)).pull (projLast S m) := by
  apply Fn.ext
  intro z
  have hv := Fn.value_mul ((indicator S (polydisc S a ha γ hγ)).pull (projInit S m))
    ((expFn S (expCentre a b c) (expCentre_mem S a b c ha hb hc)).pull (projLast S m)) z
  rw [value_pull_ind, Fn.value_pull, expFn_value, krcExt_ite_one, ite_mul_ite_one] at hv
  rw [expRep_value, hv]
  exact if_congr (expCond_iff hbγ z) rfl rfl

/-- **Lemma 3.14, first case**: if `b ∈ 𝔟^ι - a`, i.e. `v(bᵢ) ≥ -γᵢ` for all `i`, then
`∫_{x ∈ 𝔬(a,γ)} exp(χ_b(x) + θ(c)) = vol(𝔬(a,γ)) exp(χ_b(a) + θ(c))` in `KCC`. -/
theorem lemma_3_14_inside (hbγ : ∀ i, (γ i)⁻¹.val ≤ vval (b i)) :
    integralIfn (S := S) m (expIfn S a b c γ ha hb hc hγ) =
      polydiscVol S a ha γ hγ • expClass S (expCentre a b c) (expCentre_mem S a b c ha hb hc) := by
  have hl : lebOmega m ⟨expRep S a b c γ ha hb hc hγ, expRep_mem⟩ =
      polydiscVol S a ha γ hγ • (⟨expFn S (expCentre a b c) (expCentre_mem S a b c ha hb hc),
        expFn_mem _ _⟩ : fnbOmega S) := by
    apply Subtype.ext
    show lebIter (m+1) (expRep S a b c γ ha hb hc hγ) = _
    rw [expRep_eq_prod hbγ, lebIter_prod]
    rfl
  calc integralIfn (S := S) m (expIfn S a b c γ ha hb hc hγ)
      = kccMk S (lebOmega m ⟨expRep S a b c γ ha hb hc hγ, expRep_mem⟩) := integralIfn_mk _
    _ = kccMk S (polydiscVol S a ha γ hγ • (⟨expFn S (expCentre a b c) (expCentre_mem S a b c ha hb hc),
          expFn_mem _ _⟩ : fnbOmega S)) := congrArg _ hl
    _ = _ := map_smul _ _ _

/-! ### Lemma 3.14, second case -/

/-- The shift `(x, d) ↦ (x - (e / bᵢ) εᵢ, d - e)`. -/
def expShift (b' : Fin (m+1) → VFType (M := M)) (i : Fin (m+1)) (j : Fin (m+2)) : VFType (M := M) :=
  if j = Fin.last (m+1) then -1 else if j = i.castSucc then -(b' i)⁻¹ else 0

theorem expShift_mem (T : Setting M) (b' : Fin (m+1) → VFType (M := M)) (hb' : ∀ i, (b' i).val ∈ T.base.real)
    (i : Fin (m+1)) : ∀ j, (expShift b' i j).val ∈ T.base.real := by
  intro j
  unfold expShift
  split_ifs
  · exact neg_mem_base T (one_mem_base T)
  · exact neg_mem_base T (inv_mem_base T (hb' i))
  · exact zero_mem_base T

theorem lt_vval_inv {β : Γ∞} {g : Values.Gamma (M := M)} (h : β < g⁻¹.val) : g.val < β⁻¹ := by
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0, ← Values.infinity_eq_zero] at h
    exact (not_lt.mpr (Values.le_infinity _)) h
  have hg : g.val ≠ 0 := SpecialTransformations.Section9.finiteValue_ne_zero g
  have := mul_lt_mul_of_ne_zero h (mul_ne_zero hg (inv_ne_zero hβ))
  rw [Values.gamma_val_inv] at this
  have e1 : β * (g.val * β⁻¹) = g.val := by
    rw [mul_comm g.val, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
  have e2 : g.val⁻¹ * (g.val * β⁻¹) = β⁻¹ := by
    rw [← mul_assoc, inv_mul_cancel₀ hg, one_mul]
  rwa [e1, e2] at this

theorem expCond_shift (i : Fin (m+1)) (hbi : vval (b i) < (γ i)⁻¹.val)
    (z z' : Fin (m+2) → VFType (M := M)) (e : VFType (M := M)) (he : e ∈ OOset)
    (hz' : ∀ j, z' j = z j + expShift b i j * e) :
    ExpCond a b c γ z ↔ ExpCond a b c γ z' := by
  have hb0 : b i ≠ 0 := by
    intro h0
    rw [h0, vval_zero, ← Values.infinity_eq_zero] at hbi
    exact (not_lt.mpr (Values.le_infinity _)) hbi
  have hinit : ∀ j : Fin (m+1), z' j.castSucc = z j.castSucc + (if j = i then -(b i)⁻¹ else 0) * e := by
    intro j
    rw [hz']
    congr 2
    unfold expShift
    rw [if_neg (Fin.castSucc_lt_last j).ne]
    exact if_congr Fin.castSucc_inj rfl rfl
  have hlast : z' (Fin.last (m+1)) = z (Fin.last (m+1)) - e := by
    rw [hz']
    unfold expShift
    rw [if_pos rfl, neg_one_mul, sub_eq_add_neg]
  have hlin : linForm b c z' = linForm b c z := by
    unfold linForm
    rw [hlast, Finset.sum_congr rfl (fun j _ => by rw [hinit j])]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rw [show -(b i)⁻¹ * e * b i = -e by field_simp]
    ring
  have hsmall : (γ i).val < vval ((b i)⁻¹ * e) := by
    rw [vval_mul, vval_inv]
    refine lt_of_lt_of_le (lt_vval_inv hbi) ?_
    have := mul_le_mul_right ((mem_OOset_iff e).mp he) (vval (b i))⁻¹
    rwa [mul_one] at this
  have hpoly : (∀ j, (γ j).val < vval (z j.castSucc - a j)) ↔ (∀ j, (γ j).val < vval (z' j.castSucc - a j)) := by
    apply forall_congr'
    intro j
    rw [hinit j]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      have e1 : z j.castSucc + -(b j)⁻¹ * e - a j = (z j.castSucc - a j) - (b j)⁻¹ * e := by ring
      have e2 : z j.castSucc - a j = (z j.castSucc + -(b j)⁻¹ * e - a j) + (b j)⁻¹ * e := by ring
      constructor
      · intro h; rw [e1]; exact lt_vval_sub h hsmall
      · intro h; rw [e2]; exact lt_vval_add h hsmall
    · rw [if_neg hji, zero_mul, add_zero]
  unfold ExpCond
  rw [hlin, hpoly]

theorem expRep_shiftInv (i : Fin (m+1)) (hbi : vval (b i) < (γ i)⁻¹.val) :
    ShiftInv S OOset (expShift b i) (expRep S a b c γ ha hb hc hγ) := by
  intro z z' e he hz' h h'
  rw [expRep_value, expRep_value]
  exact krcExt_ite_congr h h' (expCond_shift i hbi z z' e he hz')

/-- **Lemma 3.14, second case**: if `b ∉ 𝔟^ι - a`, i.e. `v(bᵢ) < -γᵢ` for some `i`, then
`∫_{x ∈ 𝔬(a,γ)} exp(χ_b(x) + θ(c)) = 0` in `KCC`. -/
theorem lemma_3_14_outside (i : Fin (m+1)) (hbi : vval (b i) < (γ i)⁻¹.val) :
    integralIfn (S := S) m (expIfn S a b c γ ha hb hc hγ) = 0 := by
  have hl := ShiftInv.lebIter (expShift_mem S b hb i)
    (expRep_shiftInv (S := S) (a := a) (b := b) (c := c) (γ := γ) (ha := ha) (hb := hb) (hc := hc)
      (hγ := hγ) i hbi)
  have hu : expShift b i (Fin.last (m+1)) = -1 := if_pos rfl
  rw [hu] at hl
  have hinv : IsInvariant S OOset (lebIter (m+1) (expRep S a b c γ ha hb hc hγ)) := hl.isInvariant
  rw [expIfn, integralIfn_mk, kccMk_eq_zero_iff]
  exact ⟨hinv, (lebIter_mem_fnbOmega ⟨expRep S a b c γ ha hb hc hγ, expRep_mem⟩).2⟩

end ExpRep

end FourierSection3
