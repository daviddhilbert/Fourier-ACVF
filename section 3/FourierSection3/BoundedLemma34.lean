import FourierSection3.BoundedLemma32

/-!
# Section 3 over `KRC^⋄`: Lemma 3.4 from an `RV`-valued code (conditional)

Lemma 3.4: every `f ∈ fn^b(Ω)` is `f' + f''` with `f'` supported in a finite union of cosets of `𝒪` and `f''`
`𝒪`-invariant. The proof splits into a definability part and a bookkeeping part. This module proves the
bookkeeping part from three explicit inputs, which are hypotheses of `lemma_3_4_of_code`:

* (code) a function `c : VF → Set (Fin m → M)` with `c(a) = c(a') ⟹ f(a) = f(a')` (in `KRC^⋄` over
  `S ∪ {a, a'}`). For bounded terms the literal fibres do not serve as `c`: they are `VF`-sets and move on
  every coset of `𝒪` (e.g. `X_a = a + 𝔐`). The intended `c` is the `RV` fibre of the relative contraction of
  Section 2 (`exists_relContr_all`), which needs the link `μIsp^db`-related classes ⟹ equal values in
  `KRC^⋄` (`FourierSection2.Setting.exists_rv_code`).
* (finiteness) the exceptional set `E = {x : c is not constant on x + 𝒪}` is a finite union of cosets of `𝒪`.
  With `c` `RV`-valued and its graph definable over the base this is special-transformations Lemma 3.18
  (`lemma_3_18_1_gamma_base`).
* (object) `E` is the set of points of a plain bounded object `D` over the base (`E` is definable and bounded).

Then (`lemma_3_4_of_code`) `f' = f · 𝟙_D` is `𝔐`-invariant and vanishes off `E`, and `f'' = f - f'` is
`𝒪`-invariant.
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

section Lemma34

variable {S : Setting M}

/-- The exceptional set of a code: the points whose coset of `𝒪` carries two different codes. -/
def ExcSet {m : ℕ} (c : VF M → Set (Fin m → M)) : Set (VF M) :=
  {x | ∃ y z, y - x ∈ ooSet ∧ z - x ∈ ooSet ∧ c y ≠ c z}

theorem oo_sub_left {x x' y : VF M} (h : x - x' ∈ ooSet) (hy : y - x ∈ ooSet) : y - x' ∈ ooSet := by
  have := sub_mem_ooSet hy (neg_mem_ooSet h)
  simpa using this

/-- The exceptional set is a union of cosets of `𝒪`. -/
theorem excSet_coset {m : ℕ} (c : VF M → Set (Fin m → M)) {x x' : VF M} (h : x - x' ∈ ooSet) :
    x ∈ ExcSet c ↔ x' ∈ ExcSet c := by
  have h' : x' - x ∈ ooSet := by rw [← neg_sub]; exact neg_mem_ooSet h
  constructor
  · rintro ⟨y, z, hy, hz, hne⟩
    exact ⟨y, z, oo_sub_left h hy, oo_sub_left h hz, hne⟩
  · rintro ⟨y, z, hy, hz, hne⟩
    exact ⟨y, z, oo_sub_left h' hy, oo_sub_left h' hz, hne⟩

/-- Off the exceptional set, the code is constant on cosets of `𝒪`. -/
theorem code_eq_of_not_exc {m : ℕ} (c : VF M → Set (Fin m → M)) {x x' : VF M} (h : x - x' ∈ ooSet)
    (hx : x ∉ ExcSet c) : c x = c x' := by
  by_contra hne
  have h' : x' - x ∈ ooSet := by rw [← neg_sub]; exact neg_mem_ooSet h
  have h0 : x - x ∈ ooSet := by rw [sub_self]; exact zero_mem_ooSet
  exact hx ⟨x, x', h0, h', hne⟩

/-- **Lemma 3.4 from a code** (see the module docstring for the three inputs). -/
theorem lemma_3_4_of_code (f : S.Fun 1) (hf : Inv S mmSet f) {m : ℕ} (c : VF M → Set (Fin m → M))
    (hc : ∀ a a' : Fin 1 → VF M, c (a 0) = c (a' 0) →
      Agr S.hc (Setting.Fun.value S f a) (Setting.Fun.value S f a'))
    (hfin : ∃ Fs : Finset (VF M), ∀ x, x ∈ ExcSet c ↔ ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet)
    (D : VFObject (M := M) (S.C.base : Set M) (1 + 0)) (hD : IsPlain D)
    (hDE : ∀ a : Fin 1 → VF M, MemObj D a ↔ a 0 ∈ ExcSet c) :
    ∃ f' f'' : S.Fun 1, f = f' + f'' ∧ Inv S mmSet f' ∧ Inv S ooSet f'' ∧
      (∀ a : Fin 1 → VF M, a 0 ∉ ExcSet c → Setting.Fun.value S f' a = 0) ∧
      ∃ Fs : Finset (VF M), ∀ x, x ∈ ExcSet c ↔ ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet := by
  set f' := f * indFun S D with hf'
  have hval1 : ∀ a : Fin 1 → VF M, a 0 ∈ ExcSet c → Setting.Fun.value S (indFun S D) a = 1 :=
    fun a ha => indFun_value_mem _ hD a ((hDE a).mpr ha)
  have hval0 : ∀ a : Fin 1 → VF M, a 0 ∉ ExcSet c → Setting.Fun.value S (indFun S D) a = 0 :=
    fun a ha => indFun_value_not_mem _ a (fun h => ha ((hDE a).mp h))
  have hind : Inv S ooSet (indFun S D) := by
    intro a a' h
    by_cases ha : a 0 ∈ ExcSet c
    · rw [hval1 a ha, hval1 a' ((excSet_coset c h).mp ha)]; exact Agr.one
    · rw [hval0 a ha, hval0 a' (fun h' => ha ((excSet_coset c h).mpr h'))]; exact Agr.zero
  refine ⟨f', f - f', by abel, ?_, ?_, ?_, hfin⟩
  · intro a a' h
    rw [hf', Setting.Fun.value_mul, Setting.Fun.value_mul]
    exact (hf a a' h).mul (hind.mono mmSet_subset_ooSet a a' h)
  · intro a a' h
    simp only [sub_eq_add_neg, Setting.Fun.value_add, Setting.Fun.value_neg, hf', Setting.Fun.value_mul]
    by_cases ha : a 0 ∈ ExcSet c
    · have ha' := (excSet_coset c h).mp ha
      rw [hval1 a ha, hval1 a' ha', mul_one, mul_one, add_neg_cancel, add_neg_cancel]
      exact Agr.zero
    · have ha' : a' 0 ∉ ExcSet c := fun h' => ha ((excSet_coset c h).mpr h')
      rw [hval0 a ha, hval0 a' ha', mul_zero, mul_zero, neg_zero, neg_zero, add_zero, add_zero]
      exact hc a a' (code_eq_of_not_exc c h ha)
  · intro a ha
    rw [hf', Setting.Fun.value_mul, hval0 a ha, mul_zero]

/-! ### The exceptional set as a plain bounded object -/

/-- `E` is a finite union of cosets of `𝒪`. -/
def FinCosets (E : Set (VF M)) : Prop := ∃ Fs : Finset (VF M), ∀ x, x ∈ E ↔ ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet

theorem finCosets_coset {E : Set (VF M)} (hE : FinCosets E) {x x' : VF M} (h : x - x' ∈ ooSet) :
    x ∈ E ↔ x' ∈ E := by
  obtain ⟨Fs, hFs⟩ := hE
  have h' : x' - x ∈ ooSet := by rw [← neg_sub]; exact neg_mem_ooSet h
  rw [hFs, hFs]
  constructor
  · rintro ⟨c₀, hc, hx⟩
    exact ⟨c₀, hc, by have := sub_mem_ooSet hx (neg_mem_ooSet h'); simpa using this⟩
  · rintro ⟨c₀, hc, hx⟩
    exact ⟨c₀, hc, by have := sub_mem_ooSet hx (neg_mem_ooSet h); simpa using this⟩

theorem finCosets_union {E E' : Set (VF M)} (hE : FinCosets E) (hE' : FinCosets E') : FinCosets (E ∪ E') := by
  obtain ⟨Fs, hFs⟩ := hE
  obtain ⟨Fs', hFs'⟩ := hE'
  refine ⟨Fs ∪ Fs', fun x => ?_⟩
  rw [Set.mem_union, hFs, hFs']
  constructor
  · rintro (⟨c₀, hc, hx⟩ | ⟨c₀, hc, hx⟩)
    · exact ⟨c₀, Finset.mem_union_left _ hc, hx⟩
    · exact ⟨c₀, Finset.mem_union_right _ hc, hx⟩
  · rintro ⟨c₀, hc, hx⟩
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Or.inl ⟨c₀, hc, hx⟩
    · exact Or.inr ⟨c₀, hc, hx⟩

theorem finCosets_excSet_coset {m : ℕ} (c : VF M → Set (Fin m → M)) : ∀ {x x' : VF M}, x - x' ∈ ooSet →
    (x ∈ ExcSet c ↔ x' ∈ ExcSet c) := fun h => excSet_coset c h

/-- Points of `𝒪`-cosets around finitely many centres have bounded values. -/
theorem finCosets_bounded {E : Set (VF M)} (hE : FinCosets E) : ∃ γ : Gamma M, ∀ x ∈ E, γ.val ≤ vfValue x := by
  obtain ⟨Fs, hFs⟩ := hE
  have key : ∀ c₀ : VF M, ∃ γ : Gamma M, ∀ x, x - c₀ ∈ ooSet → γ.val ≤ vfValue x := by
    intro c₀
    by_cases hc : c₀ = 0
    · refine ⟨1, fun x hx => ?_⟩
      rw [hc, sub_zero] at hx; exact hx
    · refine ⟨min 1 (finiteValue c₀ hc), fun x hx => ?_⟩
      have e : x = (x - c₀) + c₀ := by ring
      rw [e]
      refine le_trans ?_ (Bounded.min_le_value_add _ _)
      refine le_min (le_trans (show (min 1 (finiteValue c₀ hc)).val ≤ (1 : Gamma M).val from min_le_left _ _) hx)
        (le_of_eq ?_ |>.trans' (show (min 1 (finiteValue c₀ hc)).val ≤ (finiteValue c₀ hc).val from min_le_right _ _))
      exact finiteValue_val c₀ hc
  classical
  induction Fs using Finset.induction_on generalizing E with
  | empty => exact ⟨1, fun x hx => by obtain ⟨c₀, hc, -⟩ := (hFs x).mp hx; simp at hc⟩
  | insert c₁ Fs hc₁ ih =>
    obtain ⟨γ₁, hγ₁⟩ := key c₁
    obtain ⟨γ, hγ⟩ := ih (E := {x | ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet}) (fun x => Iff.rfl)
    refine ⟨min γ γ₁, fun x hx => ?_⟩
    obtain ⟨c₀, hc, hx'⟩ := (hFs x).mp hx
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact le_trans (show (min γ γ₁).val ≤ γ₁.val from min_le_right _ _) (hγ₁ x hx')
    · exact le_trans (show (min γ γ₁).val ≤ γ.val from min_le_left _ _) (hγ x ⟨c₀, hc, hx'⟩)

/-- The carrier `{(x, ()) : x ∈ E}`. -/
def excCarrier (E : Set (VF M)) : Set (Mixed M 1 0) := {p | p.1 0 ∈ E}

theorem excProper (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hE : FinCosets E) : ProperInvariant (S.C.base : Set M) (excCarrier E) := by
  obtain ⟨γ, hγ⟩ := finCosets_bounded hE
  refine ⟨hdef, ⟨γ, fun p hp i => ?_⟩, ⟨1, fun p _ i => i.elim0⟩, fun t => ⟨fun _ => 1, fun i => ?_, ?_⟩⟩
  · rw [Subsingleton.elim i 0]; exact hγ _ hp
  · exact (Bounded.gammaNamed_one S.hc _).mono Set.subset_union_left
  · intro x y hxy
    have h : x 0 - y 0 ∈ ooSet := mmSet_subset_ooSet (show (1 : Gamma M).val < vfValue (x 0 - y 0) from hxy 0)
    exact finCosets_coset hE h

variable (S) in
/-- **`𝟙_E`** for a definable finite union `E` of cosets of `𝒪`, as a plain bounded object. -/
def excObj (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hE : FinCosets E) : VFObject (M := M) (S.C.base : Set M) 1 :=
  plainObj S.hc ⟨excCarrier E, hdef⟩ (excProper E hdef hE)

theorem memObj_excObj (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hE : FinCosets E) (a : Fin 1 → VF M) : MemObj (excObj S E hdef hE) a ↔ a 0 ∈ E :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

/-! ### Lemma 3.4 from the `RV`-code statement of Section 2 -/

/-- **Lemma 3.4 from an exceptional set**: if `f` is `𝒪`-invariant at the points outside a definable finite
union `E` of cosets of `𝒪`, then `f = f · 𝟙_E + (f - f · 𝟙_E)` with the second term `𝒪`-invariant. -/
theorem lemma_3_4_of_exc (f : S.Fun 1) (hf : Inv S mmSet f) (E : Set (VF M))
    (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E)) (hE : FinCosets E)
    (hinv : ∀ a a' : Fin 1 → VF M, a 0 - a' 0 ∈ ooSet → a 0 ∉ E →
      Agr S.hc (Setting.Fun.value S f a) (Setting.Fun.value S f a')) :
    ∃ f' f'' : S.Fun 1, f = f' + f'' ∧ Inv S mmSet f' ∧ Inv S ooSet f'' ∧
      ∀ a : Fin 1 → VF M, a 0 ∉ E → Setting.Fun.value S f' a = 0 := by
  set D := excObj S E hdef hE
  have hD : IsPlain D := plainObj_isPlain S.hc _ _
  set f' := f * indFun S D with hf'
  have hval1 : ∀ a : Fin 1 → VF M, a 0 ∈ E → Setting.Fun.value S (indFun S D) a = 1 :=
    fun a ha => indFun_value_mem _ hD a ((memObj_excObj E hdef hE a).mpr ha)
  have hval0 : ∀ a : Fin 1 → VF M, a 0 ∉ E → Setting.Fun.value S (indFun S D) a = 0 :=
    fun a ha => indFun_value_not_mem _ a (fun h => ha ((memObj_excObj E hdef hE a).mp h))
  have hind : Inv S ooSet (indFun S D) := by
    intro a a' h
    by_cases ha : a 0 ∈ E
    · rw [hval1 a ha, hval1 a' ((finCosets_coset hE h).mp ha)]; exact Agr.one
    · rw [hval0 a ha, hval0 a' (fun h' => ha ((finCosets_coset hE h).mpr h'))]; exact Agr.zero
  refine ⟨f', f - f', by abel, ?_, ?_, ?_⟩
  · intro a a' h
    rw [hf', Setting.Fun.value_mul, Setting.Fun.value_mul]
    exact (hf a a' h).mul (hind.mono mmSet_subset_ooSet a a' h)
  · intro a a' h
    simp only [sub_eq_add_neg, Setting.Fun.value_add, Setting.Fun.value_neg, hf', Setting.Fun.value_mul]
    by_cases ha : a 0 ∈ E
    · have ha' := (finCosets_coset hE h).mp ha
      rw [hval1 a ha, hval1 a' ha', mul_one, mul_one, add_neg_cancel, add_neg_cancel]
      exact Agr.zero
    · have ha' : a' 0 ∉ E := fun h' => ha ((finCosets_coset hE h).mpr h')
      rw [hval0 a ha, hval0 a' ha', mul_zero, mul_zero, neg_zero, neg_zero, add_zero, add_zero]
      exact hinv a a' h ha
  · intro a ha
    rw [hf', Setting.Fun.value_mul, hval0 a ha, mul_zero]

variable (S) in
/-- **The `RV`-code statement** of Section 2 (`Setting.exists_rv_code`), as an explicit hypothesis: every term `X` over `VF` has a code `c` such that equal codes
give equal values, whose exceptional set is a finite union of cosets of `𝒪` and is definable over the
base. -/
def RVCodeHyp : Prop :=
  ∀ (k : ℕ) (X : VFObject (M := M) (S.C.base : Set M) (1 + k)), ∃ (m : ℕ) (c : VF M → Set (Fin m → M)),
    (∀ a a' : VF M, c a = c a' → Agr S.hc (Bounded.valueAt S.hc G X (cst a)) (Bounded.valueAt S.hc G X (cst a'))) ∧
    FinCosets (ExcSet c) ∧
    (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier (ExcSet c))

theorem definable_excCarrier_empty :
    (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier (∅ : Set (VF M))) := by
  show (S.C.base : Set M).Definable LRV ((rawMixedSpace (M := M) 1 0).preimage (excCarrier (∅ : Set (VF M))))
  convert (Set.definable_empty : (S.C.base : Set M).Definable LRV (∅ : Set (_ → M))) using 1
  ext z
  simp [excCarrier, Space.preimage]

theorem exists_exc_of_rvCode (hS : RVCodeHyp S) (L : List (Bounded.HomRep (M := M) (S.C.base : Set M) 1)) :
    ∃ E : Set (VF M), (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E) ∧ FinCosets E ∧
      ∀ X ∈ L, ∀ a a' : Fin 1 → VF M, a 0 - a' 0 ∈ ooSet → a 0 ∉ E →
        Agr S.hc (Bounded.valueAt S.hc G X.2 a) (Bounded.valueAt S.hc G X.2 a') := by
  induction L with
  | nil => exact ⟨∅, definable_excCarrier_empty, ⟨∅, fun x => by simp⟩, fun X hX => absurd hX List.not_mem_nil⟩
  | cons X L ih =>
    obtain ⟨E, hEd, hEf, hE⟩ := ih
    obtain ⟨m, c, hc, hcf, hcd⟩ := hS X.1 X.2
    refine ⟨ExcSet c ∪ E, ?_, finCosets_union hcf hEf, fun Y hY a a' h ha => ?_⟩
    · have hu : excCarrier (ExcSet c ∪ E) = excCarrier (ExcSet c) ∪ excCarrier E := rfl
      rw [hu]
      exact Space.Definable.union _ hcd hEd
    · rcases List.mem_cons.mp hY with rfl | hY
      · have hcode := code_eq_of_not_exc c h (fun h' => ha (Or.inl h'))
        have e1 : a = cst (a 0) := fin1_ext rfl
        have e2 : a' = cst (a' 0) := fin1_ext rfl
        rw [e1, e2]
        exact hc _ _ hcode
      · exact hE Y hY a a' h (fun h' => ha (Or.inr h'))

/-- **Lemma 3.4** (bounded form), assuming Section 2's `RV`-code statement `RVCodeHyp S`: every
`f ∈ fn^b(Ω)` is `f' + f''` with `f'` vanishing off a finite union of cosets of `𝒪` (and `𝔐`-invariant) and
`f''` `𝒪`-invariant. -/
theorem lemma_3_4_of_rvCodeHyp (hS : RVCodeHyp S) (f : S.Fun 1) (hf : Inv S mmSet f) :
    ∃ (f' f'' : S.Fun 1) (Fs : Finset (VF M)), f = f' + f'' ∧ Inv S mmSet f' ∧ Inv S ooSet f'' ∧
      ∀ a : Fin 1 → VF M, (∀ c₀ ∈ Fs, a 0 - c₀ ∉ ooSet) → Setting.Fun.value S f' a = 0 := by
  induction f using Quotient.inductionOn with | _ R => ?_
  obtain ⟨E, hEd, hEf, hE⟩ := exists_exc_of_rvCode hS (R.pos ++ R.neg)
  have hinv : ∀ a a' : Fin 1 → VF M, a 0 - a' 0 ∈ ooSet → a 0 ∉ E →
      Agr S.hc (Setting.Fun.value S (Quotient.mk _ R : S.Fun 1) a) (Setting.Fun.value S (Quotient.mk _ R : S.Fun 1) a') := by
    intro a a' h ha
    show Agr S.hc ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 a).sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 a).sum)
      ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 a').sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 a').sum)
    exact (agr_sum_of_list _ a a' (fun X hX => hE X (List.mem_append_left _ hX) a a' h ha)).sub
      (agr_sum_of_list _ a a' (fun X hX => hE X (List.mem_append_right _ hX) a a' h ha))
  obtain ⟨f', f'', h1, h2, h3, h4⟩ := lemma_3_4_of_exc _ hf E hEd hEf hinv
  obtain ⟨Fs, hFs⟩ := hEf
  exact ⟨f', f'', Fs, h1, h2, h3, fun a ha => h4 a (fun h' => by
    obtain ⟨c₀, hc, hx⟩ := (hFs (a 0)).mp h'
    exact ha c₀ hc hx)⟩

end Lemma34

end FourierSection3.Bdd
