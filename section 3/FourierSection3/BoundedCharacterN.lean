import FourierSection3.BoundedCharacter

/-!
# Section 3 over `KRC^⋄`: Lemma 3.14 in `n` variables (integrand)

For `a, b, e : Fin n → VF` and `c` in the base, `e i ≠ 0`, the restriction of `exp(χ_b(x) + θ(c))` to
the open polydisc `∏ 𝔬(aᵢ, v(eᵢ))` is represented by
`E_n(d, x) = 𝟙_𝔐(d - Σ bᵢ xᵢ - c) ∏ 𝟙_{𝔬(aᵢ, v(eᵢ))}(xᵢ)` (`charN`), defined by recursion on `n`:
`E_{n+1}(d, x', x) = E_n(d - b x, x') 𝟙_{𝔬(a, v(e))}(x)` (one shear per step).

* `charN_value_one`, `charN_value_zero`: its values.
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

section Shear

variable {n : ℕ}

theorem unaryPt_Db (b : VF M) (d u : Fin 1 → VF M) (x : Fin n → VF M) :
    Bounded.unaryPt (iD (n := n)) iU (1 : VF M) b (Fin.append (Fin.append d x) u) =
      Fin.append (Fin.append (cst (d 0 - b * u 0)) x) u := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · rw [Subsingleton.elim j 0]
      simp only [Bounded.unaryPt, Function.update_self, Fin.append_left, Fin.append_right]
      simp
    · have hne : (Fin.castAdd 1 (Fin.natAdd 1 j) : Fin (1 + n + 1)) ≠ iD := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
        omega
      simp only [Bounded.unaryPt]
      rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right]
  · have hne : (Fin.natAdd (1 + n) l : Fin (1 + n + 1)) ≠ iD := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
      omega
    simp only [Bounded.unaryPt]
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

variable (S : Setting M)

/-- The shear `(d, x, u) ↦ F(d - b u, x, u)`. -/
def shearDb (b : VF M) (hb : b.val ∈ (S.C.base : Set M)) (F : S.Fun (1 + n + 1)) : S.Fun (1 + n + 1) :=
  Setting.Fun.unary S iD iU iU_ne_iD 1 b one_ne_zero S.one_mem_base hb F

variable {S}

theorem shearDb_value (b : VF M) (hb : b.val ∈ (S.C.base : Set M)) (F : S.Fun (1 + n + 1))
    (d u : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (shearDb S b hb F) (Fin.append (Fin.append d x) u))
      (Setting.Fun.value S F (Fin.append (Fin.append (cst (d 0 - b * u 0)) x) u)) := by
  have h := Setting.Fun.unary_value (S := S) iD iU iU_ne_iD 1 b one_ne_zero S.one_mem_base hb F
    (Fin.append (Fin.append d x) u)
  rw [unaryPt_Db] at h
  exact h

end Shear

/-! ### The integrand -/

section CharN

/-- Parameters of a polydisc character: centres `a`, frequencies `b`, radii `v(e)`, all in the base. -/
structure CharData (T : Setting M) (n : ℕ) where
  a : Fin n → VF M
  b : Fin n → VF M
  e : Fin n → VF M
  he : ∀ i, e i ≠ 0
  ha : ∀ i, (a i).val ∈ (T.C.base : Set M)
  hb : ∀ i, (b i).val ∈ (T.C.base : Set M)
  heT : ∀ i, (e i).val ∈ (T.C.base : Set M)

variable {T : Setting M}

/-- The data without the last coordinate. -/
def CharData.init {n : ℕ} (D : CharData T (n + 1)) : CharData T n where
  a := D.a ∘ Fin.castSucc
  b := D.b ∘ Fin.castSucc
  e := D.e ∘ Fin.castSucc
  he i := D.he _
  ha i := D.ha _
  hb i := D.hb _
  heT i := D.heT _

/-- **The integrand** `E_n(d, x) = 𝟙_𝔐(d - Σ bᵢ xᵢ - c) ∏ 𝟙_{𝔬(aᵢ, v(eᵢ))}(xᵢ)`. -/
def charN (T : Setting M) : (n : ℕ) → CharData T n → (c : VF M) → c.val ∈ (T.C.base : Set M) → T.Fun (1 + n)
  | 0, _, c, hc => ecFun T c hc
  | n + 1, D, c, hc => shearDb T (D.b (Fin.last n)) (D.hb _)
      (prodFun T (charN T n D.init c hc) (trDisc T (D.a (Fin.last n)) (D.e (Fin.last n)) (D.he _) (D.ha _) (D.heT _)))

/-- The condition defining the support of `E_n`. -/
def charCond {n : ℕ} (D : CharData T n) (c : VF M) (d : Fin 1 → VF M) (x : Fin n → VF M) : Prop :=
  d 0 - ∑ i, D.b i * x i - c ∈ mmSet ∧ ∀ i, Valued.v (x i - D.a i) < Valued.v (D.e i)

theorem append_split_last {α : Type*} {n : ℕ} (d : Fin 1 → α) (x : Fin (n + 1) → α) :
    (Fin.append d x : Fin (1 + (n + 1)) → α) =
      (Fin.append (Fin.append d (x ∘ Fin.castSucc)) (fun _ : Fin 1 => x (Fin.last n)) : Fin (1 + n + 1) → α) := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · show Fin.append d x (Fin.castAdd (n + 1) l) =
      Fin.append (Fin.append d (x ∘ Fin.castSucc)) (fun _ : Fin 1 => x (Fin.last n)) (Fin.castAdd 1 (Fin.castAdd n l))
    rw [Fin.append_left, Fin.append_left, Fin.append_left]
  · refine Fin.lastCases ?_ (fun j => ?_) l
    · show Fin.append d x (Fin.natAdd 1 (Fin.last n)) =
        Fin.append (Fin.append d (x ∘ Fin.castSucc)) (fun _ : Fin 1 => x (Fin.last n)) (Fin.natAdd (1 + n) 0)
      rw [Fin.append_right, Fin.append_right]
    · show Fin.append d x (Fin.natAdd 1 (Fin.castSucc j)) =
        Fin.append (Fin.append d (x ∘ Fin.castSucc)) (fun _ : Fin 1 => x (Fin.last n)) (Fin.castAdd 1 (Fin.natAdd 1 j))
      rw [Fin.append_right, Fin.append_left, Fin.append_right]
      rfl

end CharN

section CharNValues

variable {T : Setting M}

theorem charCond_zero (D : CharData T 0) (c : VF M) (d : Fin 1 → VF M) (x : Fin 0 → VF M) :
    charCond D c d x ↔ d 0 - c ∈ mmSet := by
  simp [charCond]

theorem charCond_succ {n : ℕ} (D : CharData T (n + 1)) (c : VF M) (d : Fin 1 → VF M) (x : Fin (n + 1) → VF M) :
    charCond D c d x ↔ charCond D.init c (cst (d 0 - D.b (Fin.last n) * x (Fin.last n))) (x ∘ Fin.castSucc) ∧
      Valued.v (x (Fin.last n) - D.a (Fin.last n)) < Valued.v (D.e (Fin.last n)) := by
  unfold charCond
  rw [Fin.sum_univ_castSucc, Fin.forall_fin_succ']
  have e1 : d 0 - (∑ i : Fin n, D.b (Fin.castSucc i) * x (Fin.castSucc i) + D.b (Fin.last n) * x (Fin.last n)) - c =
      (d 0 - D.b (Fin.last n) * x (Fin.last n)) - ∑ i : Fin n, D.b (Fin.castSucc i) * x (Fin.castSucc i) - c := by ring
  simp only [e1, CharData.init, Function.comp_apply, cst]
  tauto

theorem split_params {n : ℕ} (D : CharData T (n + 1)) (d : Fin 1 → VF M) (x : Fin (n + 1) → VF M) :
    ∀ z ∈ Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append (cst (d 0 - D.b (Fin.last n) * x (Fin.last n)))
        (x ∘ Fin.castSucc)) (fun _ : Fin 1 => x (Fin.last n))),
      (Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x)).Definable₁ LRV {z} := by
  set Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x)
  have hd : (d 0).val ∈ cl Y := subset_cl Y (Or.inr ⟨Fin.castAdd (n + 1) 0, by simp [vfValues, Fin.append_left]⟩)
  have hx : ∀ i, (x i).val ∈ cl Y := fun i => subset_cl Y (Or.inr ⟨Fin.natAdd 1 i, by simp [vfValues, Fin.append_right]⟩)
  have hb : (D.b (Fin.last n)).val ∈ cl Y := subset_cl Y (Or.inl (D.hb _))
  refine adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ (append_closure (append_closure ?_ ?_) ?_)
  · intro i; exact vf_sub_mem_closure' hd (vf_mul_mem_closure' hb (hx _))
  · intro i; exact hx _
  · intro i; exact hx _

/-- **The values of `E_n`.** -/
theorem charN_value : ∀ (n : ℕ) (D : CharData T n) (c : VF M) (hc : c.val ∈ (T.C.base : Set M))
    (d : Fin 1 → VF M) (x : Fin n → VF M),
    Setting.Fun.value T (charN T n D c hc) (Fin.append d x) = if charCond D c d x then 1 else 0
  | 0, D, c, hc, d, x => by
    rw [append_elim0]
    show Setting.Fun.value T (ecFun T c hc) d = _
    by_cases h : d 0 - c ∈ mmSet
    · rw [ecFun_value_mem c hc d h, if_pos ((charCond_zero D c d x).mpr h)]
    · rw [ecFun_value_not_mem c hc d h, if_neg (fun h' => h ((charCond_zero D c d x).mp h'))]
  | n + 1, D, c, hc, d, x => by
    have e1 := shearDb_value (D.b (Fin.last n)) (D.hb _)
      (prodFun T (charN T n D.init c hc) (trDisc T (D.a (Fin.last n)) (D.e (Fin.last n)) (D.he _) (D.ha _) (D.heT _)))
      d (fun _ => x (Fin.last n)) (x ∘ Fin.castSucc)
    rw [prodFun_value, charN_value n D.init c hc, trDisc_value] at e1
    rw [show (Fin.append d x : Fin (1 + (n + 1)) → VF M) = _ from append_split_last d x]
    change Agr T.hc (Setting.Fun.value T (charN T (n + 1) D c hc) _) _ at e1
    have hcond := charCond_succ D c d x
    by_cases h1 : charCond D.init c (cst (d 0 - D.b (Fin.last n) * x (Fin.last n))) (x ∘ Fin.castSucc)
    · by_cases h2 : Valued.v (x (Fin.last n) - D.a (Fin.last n)) < Valued.v (D.e (Fin.last n))
      · rw [if_pos h1, if_pos (show Valued.v ((fun _ : Fin 1 => x (Fin.last n)) 0 - D.a (Fin.last n)) <
          Valued.v (D.e (Fin.last n)) from h2), map_one, map_one, one_mul] at e1
        rw [if_pos (hcond.mpr ⟨h1, h2⟩)]
        exact Agr.eq_of_def e1 Agr.one (by rw [← append_split_last d x]; exact split_params D d x)
      · rw [if_neg (show ¬ Valued.v ((fun _ : Fin 1 => x (Fin.last n)) 0 - D.a (Fin.last n)) <
          Valued.v (D.e (Fin.last n)) from h2), map_zero, mul_zero] at e1
        rw [if_neg (fun h => h2 (hcond.mp h).2)]
        exact Agr.eq_of_def e1 Agr.zero (by rw [← append_split_last d x]; exact split_params D d x)
    · rw [if_neg h1, map_zero, zero_mul] at e1
      rw [if_neg (fun h => h1 (hcond.mp h).1)]
      exact Agr.eq_of_def e1 Agr.zero (by rw [← append_split_last d x]; exact split_params D d x)

end CharNValues

section Inner

variable {S : Setting M} {n : ℕ}

theorem append_castSucc' {α : Type*} (x' : Fin n → α) (u : Fin 1 → α) :
    (Fin.append x' u : Fin (n + 1) → α) ∘ Fin.castSucc = x' := by
  funext i; exact Fin.append_left x' u i

theorem append_last' {α : Type*} (x' : Fin n → α) (u : Fin 1 → α) :
    (Fin.append x' u : Fin (n + 1) → α) (Fin.last n) = u 0 := by
  have h : (Fin.last n : Fin (n + 1)) = Fin.natAdd n 0 := Fin.ext (by simp)
  rw [h, Fin.append_right]

/-- The polydisc condition on `x'`. -/
def polyCond (D : CharData S n) (x' : Fin n → VF M) : Prop := ∀ i, Valued.v (x' i - D.a i) < Valued.v (D.e i)

theorem vf_sum_mem_closure {Y : Set M} {ι : Type*} (s : Finset ι) (f : ι → VF M)
    (h0 : (0 : VF M).val ∈ Substructure.closure LRV Y) (h : ∀ i ∈ s, (f i).val ∈ Substructure.closure LRV Y) :
    (∑ i ∈ s, f i).val ∈ Substructure.closure LRV Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact vf_add_mem_closure (h j (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem cprime_mem (D : CharData S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) (x' : Fin n → VF M) :
    (c + ∑ i : Fin n, D.init.b i * x' i).val ∈ ((ext0 S x').C.base : Set M) := by
  refine mem_ext0_of_closure S x' ?_
  refine vf_add_mem_closure (mem_closure_of_mem (Or.inl hc)) ?_
  refine vf_sum_mem_closure _ _ (mem_closure_of_mem (Or.inl S.zero_mem_base)) (fun i _ => ?_)
  exact vf_mul_mem_closure' (mem_closure_of_mem (Or.inl (D.hb _))) (mem_closure_of_mem (coord_mem_adjoinPt x' i))

/-- The data of the last coordinate, over `S⁰⟨x'⟩`. -/
def lastData (D : CharData S (n + 1)) (x' : Fin n → VF M) : CharData (ext0 S x') 1 where
  a := fun _ => D.a (Fin.last n)
  b := fun _ => D.b (Fin.last n)
  e := fun _ => D.e (Fin.last n)
  he _ := D.he _
  ha _ := base_subset_ext0 S x' (D.ha _)
  hb _ := base_subset_ext0 S x' (D.hb _)
  heT _ := base_subset_ext0 S x' (D.heT _)

/-- The last-coordinate integrand over `S⁰⟨x'⟩`, with `c' = c + Σ bᵢ x'ᵢ`. -/
abbrev lastChar (D : CharData S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) (x' : Fin n → VF M) :
    (ext0 S x').Fun (1 + 1) :=
  charFun (ext0 S x') (D.a (Fin.last n)) (D.b (Fin.last n)) (c + ∑ i : Fin n, D.init.b i * x' i) (D.e (Fin.last n))
    (D.he _) (base_subset_ext0 S x' (D.ha _)) (base_subset_ext0 S x' (D.hb _)) (cprime_mem D c hc x')
    (base_subset_ext0 S x' (D.heT _))

theorem charCond_last_iff (D : CharData S (n + 1)) (c : VF M) (d u : Fin 1 → VF M) (x' : Fin n → VF M)
    (hP : polyCond D.init x') :
    charCond D c d (Fin.append x' u) ↔
      (d 0 - D.b (Fin.last n) * u 0 - (c + ∑ i : Fin n, D.init.b i * x' i) ∈ mmSet ∧
        Valued.v (u 0 - D.a (Fin.last n)) < Valued.v (D.e (Fin.last n))) := by
  rw [charCond_succ, append_castSucc', append_last']
  unfold charCond
  have e1 : d 0 - D.b (Fin.last n) * u 0 - ∑ i, D.init.b i * x' i - c =
      d 0 - D.b (Fin.last n) * u 0 - (c + ∑ i : Fin n, D.init.b i * x' i) := by ring
  simp only [cst, e1]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hP⟩, h.2⟩⟩

/-- **The inner integral of `E_{n+1}` at a point of the polydisc** is the one-variable integral over
`S⁰⟨x'⟩`. -/
theorem inner_charN_agr (D : CharData S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (d : Fin 1 → VF M) (x' : Fin n → VF M) (hP : polyCond D.init x') :
    Agr S.hc (Setting.Fun.value S (innerFun S (n₁ := n) (n₂ := 1) (charN S (n + 1) D c hc)) (Fin.append d x'))
      (Setting.Fun.value (ext0 S x') (leb (lastChar D c hc x')) d) := by
  set T' := ext0 S x' with hT'
  set F := charN S (n + 1) D c hc with hF
  set Fr := reindexFun S (finCongr (Nat.add_assoc 1 n 1).symm) F with hFr
  set T2 := ext0 S (Fin.append d x') with hT2
  set T1 := ext0 T' d with hT1
  have hT'2 : (T'.C.base : Set M) ⊆ (T2.C.base : Set M) := extendVF_mono_right S.reduce d x'
  have hdT2 : ∀ j, (d j).val ∈ (T2.C.base : Set M) := fun j => adjoinPt_subset_ext0 S _
    (Or.inr ⟨Fin.castAdd n j, by simp [vfValues, Fin.append_left]⟩)
  have hx'T2 : ∀ j, (x' j).val ∈ (T2.C.base : Set M) := fun j => adjoinPt_subset_ext0 S _
    (Or.inr ⟨Fin.natAdd 1 j, by simp [vfValues, Fin.append_right]⟩)
  have h12 : (T1.C.base : Set M) ⊆ (T2.C.base : Set M) := reduce_extendVF_le T' T2 d hT'2 hdT2
  have hL := pint_agr_slice (n := 1 + n) (m := 1) Fr (Fin.append d x')
  have hR := pint_agr_slice (S := T') (n := 1) (m := 1) (lastChar D c hc x') d
  have hint : Agr S.hc (Setting.Fun.integral T1 (Setting.Fun.slice (n := 1) (m := 1) T'.reduce d (lastChar D c hc x')))
      (Setting.Fun.integral T2 (Setting.Fun.slice (n := 1 + n) (m := 1) S.reduce (Fin.append d x') Fr)) := by
    refine integral_agr_of_le h12 _ _ (fun u => ?_)
    have e1 := slice_agr (S := T') (n := 1) (m := 1) (lastChar D c hc x') d u
    have e2 := slice_agr (n := 1 + n) (m := 1) Fr (Fin.append d x') u
    have e3 := reindexFun_value (finCongr (Nat.add_assoc 1 n 1).symm) F (Fin.append (Fin.append d x') u)
    rw [append_assoc_cast'] at e3
    rw [charN_value] at e3
    set Y := Bounded.adjoinPt (T2.C.base : Set M) u with hY
    have hBY : (T2.C.base : Set M) ⊆ cl Y := fun z hz => subset_cl Y (Or.inl hz)
    have hu : ∀ i, (u i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt u i)
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => hBY (hdT2 i)
    have hx' : ∀ i, (x' i).val ∈ cl Y := fun i => hBY (hx'T2 i)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
    have hA1 : Bounded.adjoinPt (T1.C.base : Set M) u ⊆ cl Y := fun z hz => subset_cl Y (adjoinPt_mono h12 u hz)
    have hA2 : Bounded.adjoinPt (T2.C.base : Set M) u ⊆ cl Y := subset_cl Y
    have hA3 : Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d u) ⊆ cl Y :=
      adjoinPt_sub_cl (hT'2.trans hBY) _ (append_closure hd hu)
    have hA4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x') u) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hx') hu)
    have hA5 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x' u)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hd (append_closure hx' hu))
    refine agr_via Y hA1 hA2 (fun z hz => Or.inr hz) ?_
    rw [e1.bc_eq hA1 hA3, e2.bc_eq hA2 hA4, e3.bc_eq hA4 hA5]
    have hiff := charCond_last_iff D c d u x' hP
    by_cases hcnd : charCond D c d (Fin.append x' u)
    · rw [if_pos hcnd, charFun_value_one (D.he _) _ _ _ _ d u (hiff.mp hcnd).1 (hiff.mp hcnd).2, map_one, map_one]
    · rw [if_neg hcnd, charFun_value_zero (D.he _) _ _ _ _ d u (fun h => hcnd (hiff.mpr h)), map_zero, map_zero]
  refine (hL.trans hint.symm (fun z hz => (ext0_definable S _ z hz).mono Set.subset_union_left)).trans hR.symm
    (fun z hz => (ext0_definable T' d z hz).mono Set.subset_union_right)

end Inner

section InnerIdentity

variable {S : Setting M} {n : ℕ}

theorem polyCond_of_charCond (D : CharData S (n + 1)) (c : VF M) (d u : Fin 1 → VF M) (x' : Fin n → VF M)
    (h : charCond D c d (Fin.append x' u)) : polyCond D.init x' := by
  rw [charCond_succ, append_castSucc'] at h
  exact h.1.2

theorem charN_zero_of_not_poly (D : CharData S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (d : Fin 1 → VF M) (x' : Fin n → VF M) (hP : ¬ polyCond D.init x') :
    Setting.Fun.value S (innerFun S (n₁ := n) (n₂ := 1) (charN S (n + 1) D c hc)) (Fin.append d x') = 0 := by
  set F := charN S (n + 1) D c hc
  set Fr := reindexFun S (finCongr (Nat.add_assoc 1 n 1).symm) F
  have hsl : Setting.Fun.slice (n := 1 + n) (m := 1) S.reduce (Fin.append d x') Fr = 0 := by
    refine slice_eq_of_agr _ _ _ (fun u => ?_)
    rw [Setting.Fun.value_zero]
    have e3 := reindexFun_value (finCongr (Nat.add_assoc 1 n 1).symm) F (Fin.append (Fin.append d x') u)
    rw [append_assoc_cast', charN_value, if_neg (fun h => hP (polyCond_of_charCond D c d u x' h))] at e3
    exact e3.trans Agr.zero (fun z hz => (params_assoc d x' u z hz).mono Set.subset_union_left)
  have hL := pint_agr_slice (n := 1 + n) (m := 1) Fr (Fin.append d x')
  rw [hsl, Setting.Fun.integral_zero] at hL
  exact Agr.eq_of_def hL Agr.zero (ext0_definable S _)

theorem charCond_init_iff (D : CharData S (n + 1)) (c : VF M) (d : Fin 1 → VF M) (x' : Fin n → VF M)
    (hP : polyCond D.init x') :
    charCond D.init (c + D.a (Fin.last n) * D.b (Fin.last n)) d x' ↔
      d 0 - (D.a (Fin.last n) * D.b (Fin.last n) + (c + ∑ i : Fin n, D.init.b i * x' i)) ∈ mmSet := by
  unfold charCond
  have e1 : d 0 - ∑ i, D.init.b i * x' i - (c + D.a (Fin.last n) * D.b (Fin.last n)) =
      d 0 - (D.a (Fin.last n) * D.b (Fin.last n) + (c + ∑ i : Fin n, D.init.b i * x' i)) := by ring
  rw [e1]
  exact ⟨fun h => h.1, fun h => ⟨h, hP⟩⟩

theorem cab_mem (D : CharData S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) :
    (c + D.a (Fin.last n) * D.b (Fin.last n)).val ∈ (S.C.base : Set M) :=
  (Substructure.closure_le.mpr subset_rfl) (vf_add_mem_closure (mem_closure_of_mem hc)
    (vf_mul_mem_closure' (mem_closure_of_mem (D.ha _)) (mem_closure_of_mem (D.hb _))))

/-- The volume `𝐨_{v(e)}` of the last disc. -/
abbrev oLast (D : CharData S (n + 1)) : KR S :=
  Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (S.value_named (D.e (Fin.last n)) (D.he _) (D.heT _)))

/-- **Inner integral, inside case**: `∫ E_{n+1}(d, x', x) dx = 𝐨_{γ_n} E_n(d, x')` with `c` replaced by
`c + aₙ bₙ`. -/
theorem innerFun_charN_inside (D : CharData S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hin : D.b (Fin.last n) * D.e (Fin.last n) ∈ ooSet) :
    innerFun S (n₁ := n) (n₂ := 1) (charN S (n + 1) D c hc) =
      oLast D • charN S n D.init (c + D.a (Fin.last n) * D.b (Fin.last n)) (cab_mem D c hc) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, x', rfl⟩ := exists_append p
  refine Agr.eq ?_
  rw [smul_value, charN_value]
  by_cases hP : polyCond D.init x'
  · have h1 := inner_charN_agr D c hc d x' hP
    rw [lemma_3_14_inside (D.he _) _ _ _ _ hin, smul_value] at h1
    have hq : Agr S.hc (toPt S (Fin.append d x') (oLast D))
        (toPt (ext0 S x') d (Bounded.toKRC (ext0 S x').hc G _ (Bounded.oD (ext0 S x').hc G
          ((ext0 S x').value_named (D.e (Fin.last n)) (D.he _) (base_subset_ext0 S x' (D.heT _)))))) := by
      have e : Bounded.toKRC (ext0 S x').hc G _ (Bounded.oD (ext0 S x').hc G
          ((ext0 S x').value_named (D.e (Fin.last n)) (D.he _) (base_subset_ext0 S x' (D.heT _)))) =
          Bounded.baseChangeKRC S.hc G (base_subset_ext0 S x') (oLast D) := by
        rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_oD]
      rw [e, toPt, toPt, baseChangeKRC_baseChangeKRC]
      exact Agr.scalar _ _ _
    refine ((hq.mul ?_).trans h1.symm (fun z hz => ?_)).symm
    · by_cases hd : d 0 - (D.a (Fin.last n) * D.b (Fin.last n) + (c + ∑ i : Fin n, D.init.b i * x' i)) ∈ mmSet
      · rw [if_pos ((charCond_init_iff D c d x' hP).mpr hd), ecFun_value_mem _ _ d hd]; exact Agr.one
      · rw [if_neg (fun h => hd ((charCond_init_iff D c d x' hP).mp h)), ecFun_value_not_mem _ _ d hd]
        exact Agr.zero
    · rcases hz with hz | ⟨i, rfl⟩
      · exact (ext0_definable S x' z hz).mono (fun y hy => Or.inl (adjoinPt_append_right d x' hy))
      · exact Bounded.definable₁_of_mem (Or.inl (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩))
  · rw [charN_zero_of_not_poly D c hc d x' hP, if_neg (fun h => hP h.2), mul_zero]
    exact Agr.zero

end InnerIdentity

section NDim

variable {S : Setting M}

/-- Integrating out no coordinates. -/
theorem pint_zero {k : ℕ} (F : S.Fun (k + 0)) : Setting.Fun.pint S (n := k) (m := 0) F = F := by
  induction F using Quotient.inductionOn with | _ R => ?_
  refine Quotient.sound (fun a => ?_)
  have hX : ∀ X : Bounded.HomRep (M := M) (S.C.base : Set M) (k + 0),
      Bounded.valueAt S.hc G (Bounded.HomRep.pint (n := k) (m := 0) X).2 a = Bounded.valueAt S.hc G X.2 a := by
    intro X
    show Bounded.valueAt S.hc G (n := k) (k := 0 + X.1) (Bounded.permObj (finCongr (Nat.add_assoc k 0 X.1)) X.2) a = _
    rw [valueAt_cast S.hc G X.2 (rfl : k + 0 + X.1 = k + X.1) (Nat.add_assoc k 0 X.1) a, Bounded.permObj_finCongr]
  show ((R.pos.map (Bounded.HomRep.pint (n := k) (m := 0))).map fun X => Bounded.valueAt S.hc G X.2 a).sum -
      ((R.neg.map (Bounded.HomRep.pint (n := k) (m := 0))).map fun X => Bounded.valueAt S.hc G X.2 a).sum =
    (R.pos.map fun X => Bounded.valueAt S.hc G X.2 a).sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 a).sum
  simp only [List.map_map]
  congr 2 <;> exact List.map_congr_left (fun X _ => hX X)

theorem ecFun_congr {c c' : VF M} (h : c = c') (hc : c.val ∈ (S.C.base : Set M)) (hc' : c'.val ∈ (S.C.base : Set M)) :
    ecFun S c hc = ecFun S c' hc' := by
  subst h; rfl

/-- `∏ᵢ 𝐨_{v(eᵢ)}`, the volume of the polydisc. -/
def oProd {n : ℕ} (D : CharData S n) : KR S :=
  ∏ i, Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (S.value_named (D.e i) (D.he i) (D.heT i)))

theorem sumAB_mem {n : ℕ} (D : CharData S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) :
    (c + ∑ i, D.a i * D.b i).val ∈ (S.C.base : Set M) :=
  (Substructure.closure_le.mpr subset_rfl) (vf_add_mem_closure (mem_closure_of_mem hc)
    (vf_sum_mem_closure _ _ (mem_closure_of_mem S.zero_mem_base) (fun i _ =>
      vf_mul_mem_closure' (mem_closure_of_mem (D.ha i)) (mem_closure_of_mem (D.hb i)))))

/-- **Lemma 3.14 in `n` variables, inside case**: if `v(bᵢ) ≥ -v(eᵢ)` for all `i`,
`∫_x E_n(d, x) = (∏ 𝐨_{v(eᵢ)}) e_{c + Σ aᵢ bᵢ}(d)`. -/
theorem leb_charN_inside : ∀ (n : ℕ) (D : CharData S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hin : ∀ i, D.b i * D.e i ∈ ooSet),
    leb (charN S n D c hc) = oProd D • ecFun S (c + ∑ i, D.a i * D.b i) (sumAB_mem D c hc)
  | 0, D, c, hc, _ => by
    show Setting.Fun.pint S (n := 1) (m := 0) (ecFun S c hc) = _
    have h1 : oProd D = 1 := by simp [oProd]
    rw [pint_zero, h1, one_smul]
    exact ecFun_congr (by simp) _ _
  | n + 1, D, c, hc, hin => by
    rw [← leb_innerFun (n₁ := n) (n₂ := 1), innerFun_charN_inside D c hc (hin _), leb_smul,
      leb_charN_inside n D.init _ _ (fun i => hin _), smul_smul]
    have hprod : oLast D * oProd D.init = oProd D := by
      rw [oProd, oProd, Fin.prod_univ_castSucc, mul_comm]
    rw [hprod]
    congr 1
    refine ecFun_congr ?_ _ _
    rw [Fin.sum_univ_castSucc]
    simp only [CharData.init, Function.comp_apply]
    ring

theorem firstInv_charN {n : ℕ} (D : CharData S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) :
    FirstInv S mmSet (charN S n D c hc) := by
  intro d d' x h
  rw [charN_value, charN_value]
  have hiff : charCond D c d x ↔ charCond D c d' x := by
    unfold charCond
    have h' := sub_mem_mmSet_iff (x := d 0) (y := d' 0) (d := ∑ i, D.b i * x i + c) h
    rw [show d 0 - ∑ i, D.b i * x i - c = d 0 - (∑ i, D.b i * x i + c) by ring,
      show d' 0 - ∑ i, D.b i * x i - c = d' 0 - (∑ i, D.b i * x i + c) by ring]
    exact and_congr_left' h'
  by_cases h1 : charCond D c d x
  · rw [if_pos h1, if_pos (hiff.mp h1)]; exact Agr.one
  · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]; exact Agr.zero

/-- The class in `ifn(VFⁿ)` of the restriction of `exp(χ_b + θ(c))` to the open polydisc. -/
def charNIFn {n : ℕ} (D : CharData S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) : IFn S n :=
  Submodule.Quotient.mk ⟨charN S n D c hc, firstInv_charN D c hc⟩

/-- **Lemma 3.14 in `n` variables, inside case**, in `KCC^⋄`:
`∫_{∏ 𝔬(aᵢ, γᵢ)} exp(χ_b(x) + θ(c)) = vol(∏ 𝔬(aᵢ, γᵢ)) exp(χ_b(a) + θ(c))`. -/
theorem lemma_3_14_N_inside_KCC {n : ℕ} (D : CharData S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hin : ∀ i, D.b i * D.e i ∈ ooSet) :
    integralIFn S n (charNIFn D c hc) = toKCC S (oProd D) * kccExp S (c + ∑ i, D.a i * D.b i) (sumAB_mem D c hc) := by
  rw [charNIFn, integralIFn_mk, toKCC, RingHom.comp_apply, kccExp, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  rw [FnOmega.mul_val, algebraMap_val]
  show leb (charN S n D c hc) = _
  rw [leb_charN_inside n D c hc hin, starFun_smul_left, starFun_mm_left _ (ecFun_inv _ _)]

end NDim

section NDimOutside

variable {S : Setting M}

/-- **Inner integral, outside case**: if `v(bₙ) < -v(eₙ)`, the inner integral of `E_{n+1}` is
`𝒪`-invariant in `d`. -/
theorem firstInv_innerFun_charN_outside {n : ℕ} (D : CharData S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hout : D.b (Fin.last n) * D.e (Fin.last n) ∉ ooSet) :
    FirstInv S ooSet (innerFun S (n₁ := n) (n₂ := 1) (charN S (n + 1) D c hc)) := by
  intro d d' x' h
  by_cases hP : polyCond D.init x'
  · have h1 := inner_charN_agr D c hc d x' hP
    have h2 := inner_charN_agr D c hc d' x' hP
    have h3 := lemma_3_14_outside (D.he (Fin.last n)) (base_subset_ext0 S x' (D.ha (Fin.last n)))
      (base_subset_ext0 S x' (D.hb (Fin.last n))) (cprime_mem D c hc x') (base_subset_ext0 S x' (D.heT (Fin.last n)))
      hout d d' h
    have hdef : ∀ (d₁ : Fin 1 → VF M), ∀ z ∈ Bounded.adjoinPt ((ext0 S x').C.base : Set M) d₁,
        (Bounded.adjoinPt (S.C.base : Set M) (Fin.append d₁ x')).Definable₁ LRV {z} := by
      intro d₁ z hz
      rcases hz with hz | ⟨i, rfl⟩
      · exact (ext0_definable S x' z hz).mono (fun y hy => adjoinPt_append_right d₁ x' hy)
      · exact Bounded.definable₁_of_mem (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩)
    exact (h1.trans h3 (fun z hz => (hdef d z hz).mono Set.subset_union_left)).trans h2.symm
      (fun z hz => (hdef d' z hz).mono Set.subset_union_right)
  · rw [charN_zero_of_not_poly D c hc d x' hP, charN_zero_of_not_poly D c hc d' x' hP]
    exact Agr.zero

/-- **Lemma 3.14 in `n` variables, outside case**: if `v(bᵢ) < -v(eᵢ)` for some `i`, `∫_x E_n(d, x)` is
`𝒪`-invariant in `d`. -/
theorem leb_charN_outside : ∀ (n : ℕ) (D : CharData S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hout : ∃ i, D.b i * D.e i ∉ ooSet), Inv S ooSet (leb (charN S n D c hc))
  | 0, _, _, _, hout => absurd hout (by simp)
  | n + 1, D, c, hc, hout => by
    by_cases hlast : D.b (Fin.last n) * D.e (Fin.last n) ∈ ooSet
    · rw [← leb_innerFun (n₁ := n) (n₂ := 1), innerFun_charN_inside D c hc hlast, leb_smul]
      refine Inv.smul _ (leb_charN_outside n D.init _ _ ?_)
      obtain ⟨i, hi⟩ := hout
      refine Fin.lastCases (fun h => absurd hlast h) (fun j h => ⟨j, h⟩) i hi
    · rw [← leb_innerFun (n₁ := n) (n₂ := 1)]
      exact leb_inv (firstInv_innerFun_charN_outside D c hc hlast)

/-- **Lemma 3.14 in `n` variables, outside case**, in `KCC^⋄`: the integral is `0`. -/
theorem lemma_3_14_N_outside_KCC {n : ℕ} (D : CharData S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hout : ∃ i, D.b i * D.e i ∉ ooSet) : integralIFn S n (charNIFn D c hc) = 0 := by
  rw [charNIFn, integralIFn_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (leb_charN_outside n D c hc hout)

end NDimOutside

end FourierSection3.Bdd
