import FourierSection3.BoundedCharacterGNm
import FourierSection3.BoundedCharacterNG

/-! Copy of `BoundedCharacterNG.lean` with radii `v(e)` named over the base instead of `e` a point of the base (generated). -/

/-!
# Section 3 over `KRC^⋄`: Lemma 3.14 in `n` variables for open, closed and mixed polydiscs

The polydisc is `∏ 𝔟ᵢ` with `𝔟ᵢ = 𝔬(aᵢ, v(eᵢ))` or `𝔠(aᵢ, v(eᵢ))` (`CharDataGNm.oc`). The restriction of
`exp(χ_b(x) + θ(c))` to it is represented by `charNGNm` (recursion on `n`, one shear per step);
`lemma_3_14G_N_inside_KCCNm`: when the dual conditions `dualD` hold for all `i` (`v(bᵢ) ≥ -v(eᵢ)` for open
factors, `> -v(eᵢ)` for closed ones), the integral is `vol(∏ 𝔟ᵢ) exp(χ_b(a) + θ(c))` with
`vol = ∏ volGNm` (`𝐨` or `𝐜`); `lemma_3_14G_N_outside_KCCNm`: otherwise `0`.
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

theorem volG_ext0Nm (oc : Bool) (S : Setting M) {k : ℕ} (x' : Fin k → VF M) (e : VF M) (he : e ≠ 0)
    (heS : Bounded.GammaNamed (S.C.base : Set M) (finiteValue e he)) :
    volGNm oc (ext0 S x') e he (heS.mono (base_subset_ext0 S x')) =
      Bounded.baseChangeKRC S.hc G (base_subset_ext0 S x') (volGNm oc S e he heS) := by
  cases oc
  · show Bounded.toKRC _ G _ (Bounded.oD _ G _) = Bounded.baseChangeKRC S.hc G _ (Bounded.toKRC S.hc G _ (Bounded.oD S.hc G _))
    rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_oD]
  · show Bounded.toKRC _ G _ (Bounded.cD _ G _) = Bounded.baseChangeKRC S.hc G _ (Bounded.toKRC S.hc G _ (Bounded.cD S.hc G _))
    rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cD]

/-! ### The integrand -/

section CharN

/-- Parameters of a polydisc character: centres `a`, frequencies `b`, radii `v(e)`, all in the base. -/
structure CharDataGNm (T : Setting M) (n : ℕ) where
  a : Fin n → VF M
  b : Fin n → VF M
  e : Fin n → VF M
  he : ∀ i, e i ≠ 0
  ha : ∀ i, (a i).val ∈ (T.C.base : Set M)
  hb : ∀ i, (b i).val ∈ (T.C.base : Set M)
  heT : ∀ i, Bounded.GammaNamed (T.C.base : Set M) (finiteValue (e i) (he i))
  /-- `false`: the open disc `𝔬(aᵢ, v(eᵢ))`; `true`: the closed disc `𝔠(aᵢ, v(eᵢ))`. -/
  oc : Fin n → Bool

variable {T : Setting M}

/-- The data without the last coordinate. -/
def CharDataGNm.init {n : ℕ} (D : CharDataGNm T (n + 1)) : CharDataGNm T n where
  a := D.a ∘ Fin.castSucc
  b := D.b ∘ Fin.castSucc
  e := D.e ∘ Fin.castSucc
  he i := D.he _
  ha i := D.ha _
  hb i := D.hb _
  heT i := D.heT _
  oc := D.oc ∘ Fin.castSucc

/-- **The integrand** `E_n(d, x) = 𝟙_𝔐(d - Σ bᵢ xᵢ - c) ∏ 𝟙_{𝔬(aᵢ, v(eᵢ))}(xᵢ)`. -/
def charNGNm (T : Setting M) : (n : ℕ) → CharDataGNm T n → (c : VF M) → c.val ∈ (T.C.base : Set M) → T.Fun (1 + n)
  | 0, _, c, hc => ecFun T c hc
  | n + 1, D, c, hc => shearDb T (D.b (Fin.last n)) (D.hb _)
      (prodFun T (charNGNm T n D.init c hc) (trDiscGNm (D.oc (Fin.last n)) T (D.a (Fin.last n)) (D.e (Fin.last n)) (D.he _) (D.ha _) (D.heT _)))

/-- The condition defining the support of `E_n`. -/
def charCondGNm {n : ℕ} (D : CharDataGNm T n) (c : VF M) (d : Fin 1 → VF M) (x : Fin n → VF M) : Prop :=
  d 0 - ∑ i, D.b i * x i - c ∈ mmSet ∧ ∀ i, inD (D.oc i) (x i - D.a i) (D.e i)

end CharN

section CharNValues

variable {T : Setting M}

theorem charCond_zeroGNm (D : CharDataGNm T 0) (c : VF M) (d : Fin 1 → VF M) (x : Fin 0 → VF M) :
    charCondGNm D c d x ↔ d 0 - c ∈ mmSet := by
  simp [charCondGNm]

theorem charCond_succGNm {n : ℕ} (D : CharDataGNm T (n + 1)) (c : VF M) (d : Fin 1 → VF M) (x : Fin (n + 1) → VF M) :
    charCondGNm D c d x ↔ charCondGNm D.init c (cst (d 0 - D.b (Fin.last n) * x (Fin.last n))) (x ∘ Fin.castSucc) ∧
      inD (D.oc (Fin.last n)) (x (Fin.last n) - D.a (Fin.last n)) (D.e (Fin.last n)) := by
  unfold charCondGNm
  rw [Fin.sum_univ_castSucc, Fin.forall_fin_succ']
  have e1 : d 0 - (∑ i : Fin n, D.b (Fin.castSucc i) * x (Fin.castSucc i) + D.b (Fin.last n) * x (Fin.last n)) - c =
      (d 0 - D.b (Fin.last n) * x (Fin.last n)) - ∑ i : Fin n, D.b (Fin.castSucc i) * x (Fin.castSucc i) - c := by ring
  simp only [e1, CharDataGNm.init, Function.comp_apply, cst]
  tauto

theorem split_paramsGNm {n : ℕ} (D : CharDataGNm T (n + 1)) (d : Fin 1 → VF M) (x : Fin (n + 1) → VF M) :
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
theorem charN_valueGNm : ∀ (n : ℕ) (D : CharDataGNm T n) (c : VF M) (hc : c.val ∈ (T.C.base : Set M))
    (d : Fin 1 → VF M) (x : Fin n → VF M),
    Setting.Fun.value T (charNGNm T n D c hc) (Fin.append d x) = if charCondGNm D c d x then 1 else 0
  | 0, D, c, hc, d, x => by
    rw [append_elim0]
    show Setting.Fun.value T (ecFun T c hc) d = _
    by_cases h : d 0 - c ∈ mmSet
    · rw [ecFun_value_mem c hc d h, if_pos ((charCond_zeroGNm D c d x).mpr h)]
    · rw [ecFun_value_not_mem c hc d h, if_neg (fun h' => h ((charCond_zeroGNm D c d x).mp h'))]
  | n + 1, D, c, hc, d, x => by
    have e1 := shearDb_value (D.b (Fin.last n)) (D.hb _)
      (prodFun T (charNGNm T n D.init c hc) (trDiscGNm (D.oc (Fin.last n)) T (D.a (Fin.last n)) (D.e (Fin.last n)) (D.he _) (D.ha _) (D.heT _)))
      d (fun _ => x (Fin.last n)) (x ∘ Fin.castSucc)
    rw [prodFun_value, charN_valueGNm n D.init c hc, trDiscG_valueNm] at e1
    rw [show (Fin.append d x : Fin (1 + (n + 1)) → VF M) = _ from append_split_last d x]
    change Agr T.hc (Setting.Fun.value T (charNGNm T (n + 1) D c hc) _) _ at e1
    have hcond := charCond_succGNm D c d x
    by_cases h1 : charCondGNm D.init c (cst (d 0 - D.b (Fin.last n) * x (Fin.last n))) (x ∘ Fin.castSucc)
    · by_cases h2 : inD (D.oc (Fin.last n)) (x (Fin.last n) - D.a (Fin.last n)) (D.e (Fin.last n))
      · rw [if_pos h1, if_pos (show inD (D.oc (Fin.last n)) ((fun _ : Fin 1 => x (Fin.last n)) 0 - D.a (Fin.last n)) (D.e (Fin.last n)) from h2), map_one, map_one, one_mul] at e1
        rw [if_pos (hcond.mpr ⟨h1, h2⟩)]
        exact Agr.eq_of_def e1 Agr.one (by rw [← append_split_last d x]; exact split_paramsGNm D d x)
      · rw [if_neg (show ¬ inD (D.oc (Fin.last n)) ((fun _ : Fin 1 => x (Fin.last n)) 0 - D.a (Fin.last n)) (D.e (Fin.last n)) from h2), map_zero, mul_zero] at e1
        rw [if_neg (fun h => h2 (hcond.mp h).2)]
        exact Agr.eq_of_def e1 Agr.zero (by rw [← append_split_last d x]; exact split_paramsGNm D d x)
    · rw [if_neg h1, map_zero, zero_mul] at e1
      rw [if_neg (fun h => h1 (hcond.mp h).1)]
      exact Agr.eq_of_def e1 Agr.zero (by rw [← append_split_last d x]; exact split_paramsGNm D d x)

end CharNValues

section Inner

variable {S : Setting M} {n : ℕ}

/-- The polydisc condition on `x'`. -/
def polyCondGNm (D : CharDataGNm S n) (x' : Fin n → VF M) : Prop := ∀ i, inD (D.oc i) (x' i - D.a i) (D.e i)

theorem cprime_memGNm (D : CharDataGNm S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) (x' : Fin n → VF M) :
    (c + ∑ i : Fin n, D.init.b i * x' i).val ∈ ((ext0 S x').C.base : Set M) := by
  refine mem_ext0_of_closure S x' ?_
  refine vf_add_mem_closure (mem_closure_of_mem (Or.inl hc)) ?_
  refine vf_sum_mem_closure _ _ (mem_closure_of_mem (Or.inl S.zero_mem_base)) (fun i _ => ?_)
  exact vf_mul_mem_closure' (mem_closure_of_mem (Or.inl (D.hb _))) (mem_closure_of_mem (coord_mem_adjoinPt x' i))

/-- The data of the last coordinate, over `S⁰⟨x'⟩`. -/
def lastDataGNm (D : CharDataGNm S (n + 1)) (x' : Fin n → VF M) : CharDataGNm (ext0 S x') 1 where
  a := fun _ => D.a (Fin.last n)
  b := fun _ => D.b (Fin.last n)
  e := fun _ => D.e (Fin.last n)
  he _ := D.he _
  ha _ := base_subset_ext0 S x' (D.ha _)
  hb _ := base_subset_ext0 S x' (D.hb _)
  heT _ := (D.heT _).mono (base_subset_ext0 S x')
  oc _ := D.oc (Fin.last n)

/-- The last-coordinate integrand over `S⁰⟨x'⟩`, with `c' = c + Σ bᵢ x'ᵢ`. -/
abbrev lastCharGNm (D : CharDataGNm S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) (x' : Fin n → VF M) :
    (ext0 S x').Fun (1 + 1) :=
  charFunGNm (D.oc (Fin.last n)) (ext0 S x') (D.a (Fin.last n)) (D.b (Fin.last n)) (c + ∑ i : Fin n, D.init.b i * x' i) (D.e (Fin.last n))
    (D.he _) (base_subset_ext0 S x' (D.ha _)) (base_subset_ext0 S x' (D.hb _)) (cprime_memGNm D c hc x')
    ((D.heT _).mono (base_subset_ext0 S x'))

theorem charCond_last_iffGNm (D : CharDataGNm S (n + 1)) (c : VF M) (d u : Fin 1 → VF M) (x' : Fin n → VF M)
    (hP : polyCondGNm D.init x') :
    charCondGNm D c d (Fin.append x' u) ↔
      (d 0 - D.b (Fin.last n) * u 0 - (c + ∑ i : Fin n, D.init.b i * x' i) ∈ mmSet ∧
        inD (D.oc (Fin.last n)) (u 0 - D.a (Fin.last n)) (D.e (Fin.last n))) := by
  rw [charCond_succGNm, append_castSucc', append_last']
  unfold charCondGNm
  have e1 : d 0 - D.b (Fin.last n) * u 0 - ∑ i, D.init.b i * x' i - c =
      d 0 - D.b (Fin.last n) * u 0 - (c + ∑ i : Fin n, D.init.b i * x' i) := by ring
  simp only [cst, e1]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hP⟩, h.2⟩⟩

/-- **The inner integral of `E_{n+1}` at a point of the polydisc** is the one-variable integral over
`S⁰⟨x'⟩`. -/
theorem inner_charN_agrGNm (D : CharDataGNm S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (d : Fin 1 → VF M) (x' : Fin n → VF M) (hP : polyCondGNm D.init x') :
    Agr S.hc (Setting.Fun.value S (innerFun S (n₁ := n) (n₂ := 1) (charNGNm S (n + 1) D c hc)) (Fin.append d x'))
      (Setting.Fun.value (ext0 S x') (leb (lastCharGNm D c hc x')) d) := by
  set T' := ext0 S x' with hT'
  set F := charNGNm S (n + 1) D c hc with hF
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
  have hR := pint_agr_slice (S := T') (n := 1) (m := 1) (lastCharGNm D c hc x') d
  have hint : Agr S.hc (Setting.Fun.integral T1 (Setting.Fun.slice (n := 1) (m := 1) T'.reduce d (lastCharGNm D c hc x')))
      (Setting.Fun.integral T2 (Setting.Fun.slice (n := 1 + n) (m := 1) S.reduce (Fin.append d x') Fr)) := by
    refine integral_agr_of_le h12 _ _ (fun u => ?_)
    have e1 := slice_agr (S := T') (n := 1) (m := 1) (lastCharGNm D c hc x') d u
    have e2 := slice_agr (n := 1 + n) (m := 1) Fr (Fin.append d x') u
    have e3 := reindexFun_value (finCongr (Nat.add_assoc 1 n 1).symm) F (Fin.append (Fin.append d x') u)
    rw [append_assoc_cast'] at e3
    rw [charN_valueGNm] at e3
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
    have hiff := charCond_last_iffGNm D c d u x' hP
    by_cases hcnd : charCondGNm D c d (Fin.append x' u)
    · rw [if_pos hcnd, charFunG_value_oneNm (D.oc _) (D.he _) _ _ _ _ d u (hiff.mp hcnd).1 (hiff.mp hcnd).2, map_one, map_one]
    · rw [if_neg hcnd, charFunG_value_zeroNm (D.oc _) (D.he _) _ _ _ _ d u (fun h => hcnd (hiff.mpr h)), map_zero, map_zero]
  refine (hL.trans hint.symm (fun z hz => (ext0_definable S _ z hz).mono Set.subset_union_left)).trans hR.symm
    (fun z hz => (ext0_definable T' d z hz).mono Set.subset_union_right)

end Inner

section InnerIdentity

variable {S : Setting M} {n : ℕ}

theorem polyCond_of_charCondGNm (D : CharDataGNm S (n + 1)) (c : VF M) (d u : Fin 1 → VF M) (x' : Fin n → VF M)
    (h : charCondGNm D c d (Fin.append x' u)) : polyCondGNm D.init x' := by
  rw [charCond_succGNm, append_castSucc'] at h
  exact h.1.2

theorem charN_zero_of_not_polyGNm (D : CharDataGNm S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (d : Fin 1 → VF M) (x' : Fin n → VF M) (hP : ¬ polyCondGNm D.init x') :
    Setting.Fun.value S (innerFun S (n₁ := n) (n₂ := 1) (charNGNm S (n + 1) D c hc)) (Fin.append d x') = 0 := by
  set F := charNGNm S (n + 1) D c hc
  set Fr := reindexFun S (finCongr (Nat.add_assoc 1 n 1).symm) F
  have hsl : Setting.Fun.slice (n := 1 + n) (m := 1) S.reduce (Fin.append d x') Fr = 0 := by
    refine slice_eq_of_agr _ _ _ (fun u => ?_)
    rw [Setting.Fun.value_zero]
    have e3 := reindexFun_value (finCongr (Nat.add_assoc 1 n 1).symm) F (Fin.append (Fin.append d x') u)
    rw [append_assoc_cast', charN_valueGNm, if_neg (fun h => hP (polyCond_of_charCondGNm D c d u x' h))] at e3
    exact e3.trans Agr.zero (fun z hz => (params_assoc d x' u z hz).mono Set.subset_union_left)
  have hL := pint_agr_slice (n := 1 + n) (m := 1) Fr (Fin.append d x')
  rw [hsl, Setting.Fun.integral_zero] at hL
  exact Agr.eq_of_def hL Agr.zero (ext0_definable S _)

theorem charCond_init_iffGNm (D : CharDataGNm S (n + 1)) (c : VF M) (d : Fin 1 → VF M) (x' : Fin n → VF M)
    (hP : polyCondGNm D.init x') :
    charCondGNm D.init (c + D.a (Fin.last n) * D.b (Fin.last n)) d x' ↔
      d 0 - (D.a (Fin.last n) * D.b (Fin.last n) + (c + ∑ i : Fin n, D.init.b i * x' i)) ∈ mmSet := by
  unfold charCondGNm
  have e1 : d 0 - ∑ i, D.init.b i * x' i - (c + D.a (Fin.last n) * D.b (Fin.last n)) =
      d 0 - (D.a (Fin.last n) * D.b (Fin.last n) + (c + ∑ i : Fin n, D.init.b i * x' i)) := by ring
  rw [e1]
  exact ⟨fun h => h.1, fun h => ⟨h, hP⟩⟩

theorem cab_memGNm (D : CharDataGNm S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) :
    (c + D.a (Fin.last n) * D.b (Fin.last n)).val ∈ (S.C.base : Set M) :=
  (Substructure.closure_le.mpr subset_rfl) (vf_add_mem_closure (mem_closure_of_mem hc)
    (vf_mul_mem_closure' (mem_closure_of_mem (D.ha _)) (mem_closure_of_mem (D.hb _))))

/-- The volume `𝐨_{v(e)}` of the last disc. -/
abbrev oLastGNm (D : CharDataGNm S (n + 1)) : KR S :=
  volGNm (D.oc (Fin.last n)) S (D.e (Fin.last n)) (D.he _) (D.heT _)

/-- **Inner integral, inside case**: `∫ E_{n+1}(d, x', x) dx = 𝐨_{γ_n} E_n(d, x')` with `c` replaced by
`c + aₙ bₙ`. -/
theorem innerFun_charN_insideGNm (D : CharDataGNm S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hin : dualD (D.oc (Fin.last n)) (D.b (Fin.last n)) (D.e (Fin.last n))) :
    innerFun S (n₁ := n) (n₂ := 1) (charNGNm S (n + 1) D c hc) =
      oLastGNm D • charNGNm S n D.init (c + D.a (Fin.last n) * D.b (Fin.last n)) (cab_memGNm D c hc) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, x', rfl⟩ := exists_append p
  refine Agr.eq ?_
  rw [smul_value, charN_valueGNm]
  by_cases hP : polyCondGNm D.init x'
  · have h1 := inner_charN_agrGNm D c hc d x' hP
    rw [lemma_3_14G_insideNm (D.oc _) (D.he _) _ _ _ _ hin, smul_value] at h1
    have hq : Agr S.hc (toPt S (Fin.append d x') (oLastGNm D))
        (toPt (ext0 S x') d (volGNm (D.oc (Fin.last n)) (ext0 S x') (D.e (Fin.last n)) (D.he _)
          ((D.heT _).mono (base_subset_ext0 S x')))) := by
      rw [volG_ext0Nm, toPt, toPt, baseChangeKRC_baseChangeKRC]
      exact Agr.scalar _ _ _
    refine ((hq.mul ?_).trans h1.symm (fun z hz => ?_)).symm
    · by_cases hd : d 0 - (D.a (Fin.last n) * D.b (Fin.last n) + (c + ∑ i : Fin n, D.init.b i * x' i)) ∈ mmSet
      · rw [if_pos ((charCond_init_iffGNm D c d x' hP).mpr hd), ecFun_value_mem _ _ d hd]; exact Agr.one
      · rw [if_neg (fun h => hd ((charCond_init_iffGNm D c d x' hP).mp h)), ecFun_value_not_mem _ _ d hd]
        exact Agr.zero
    · rcases hz with hz | ⟨i, rfl⟩
      · exact (ext0_definable S x' z hz).mono (fun y hy => Or.inl (adjoinPt_append_right d x' hy))
      · exact Bounded.definable₁_of_mem (Or.inl (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩))
  · rw [charN_zero_of_not_polyGNm D c hc d x' hP, if_neg (fun h => hP h.2), mul_zero]
    exact Agr.zero

end InnerIdentity

section NDim

variable {S : Setting M}

/-- `∏ᵢ 𝐨_{v(eᵢ)}`, the volume of the polydisc. -/
def oProdGNm {n : ℕ} (D : CharDataGNm S n) : KR S :=
  ∏ i, volGNm (D.oc i) S (D.e i) (D.he i) (D.heT i)

theorem sumAB_memGNm {n : ℕ} (D : CharDataGNm S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) :
    (c + ∑ i, D.a i * D.b i).val ∈ (S.C.base : Set M) :=
  (Substructure.closure_le.mpr subset_rfl) (vf_add_mem_closure (mem_closure_of_mem hc)
    (vf_sum_mem_closure _ _ (mem_closure_of_mem S.zero_mem_base) (fun i _ =>
      vf_mul_mem_closure' (mem_closure_of_mem (D.ha i)) (mem_closure_of_mem (D.hb i)))))

/-- **Lemma 3.14 in `n` variables, inside case**: if `v(bᵢ) ≥ -v(eᵢ)` for all `i`,
`∫_x E_n(d, x) = (∏ 𝐨_{v(eᵢ)}) e_{c + Σ aᵢ bᵢ}(d)`. -/
theorem leb_charN_insideGNm : ∀ (n : ℕ) (D : CharDataGNm S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hin : ∀ i, dualD (D.oc i) (D.b i) (D.e i)),
    leb (charNGNm S n D c hc) = oProdGNm D • ecFun S (c + ∑ i, D.a i * D.b i) (sumAB_memGNm D c hc)
  | 0, D, c, hc, _ => by
    show Setting.Fun.pint S (n := 1) (m := 0) (ecFun S c hc) = _
    have h1 : oProdGNm D = 1 := by simp [oProdGNm]
    rw [pint_zero, h1, one_smul]
    exact ecFun_congr (by simp) _ _
  | n + 1, D, c, hc, hin => by
    rw [← leb_innerFun (n₁ := n) (n₂ := 1), innerFun_charN_insideGNm D c hc (hin _), leb_smul,
      leb_charN_insideGNm n D.init _ _ (fun i => hin _), smul_smul]
    have hprod : oLastGNm D * oProdGNm D.init = oProdGNm D := by
      rw [oProdGNm, oProdGNm, Fin.prod_univ_castSucc, mul_comm]
      rfl
    rw [hprod]
    congr 1
    refine ecFun_congr ?_ _ _
    rw [Fin.sum_univ_castSucc]
    simp only [CharDataGNm.init, Function.comp_apply]
    ring

theorem firstInv_charNGNm {n : ℕ} (D : CharDataGNm S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) :
    FirstInv S mmSet (charNGNm S n D c hc) := by
  intro d d' x h
  rw [charN_valueGNm, charN_valueGNm]
  have hiff : charCondGNm D c d x ↔ charCondGNm D c d' x := by
    unfold charCondGNm
    have h' := sub_mem_mmSet_iff (x := d 0) (y := d' 0) (d := ∑ i, D.b i * x i + c) h
    rw [show d 0 - ∑ i, D.b i * x i - c = d 0 - (∑ i, D.b i * x i + c) by ring,
      show d' 0 - ∑ i, D.b i * x i - c = d' 0 - (∑ i, D.b i * x i + c) by ring]
    exact and_congr_left' h'
  by_cases h1 : charCondGNm D c d x
  · rw [if_pos h1, if_pos (hiff.mp h1)]; exact Agr.one
  · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]; exact Agr.zero

/-- The class in `ifn(VFⁿ)` of the restriction of `exp(χ_b + θ(c))` to the open polydisc. -/
def charNGIFnNm {n : ℕ} (D : CharDataGNm S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M)) : IFn S n :=
  Submodule.Quotient.mk ⟨charNGNm S n D c hc, firstInv_charNGNm D c hc⟩

/-- **Lemma 3.14 in `n` variables, inside case**, in `KCC^⋄`:
`∫_{∏ 𝔬(aᵢ, γᵢ)} exp(χ_b(x) + θ(c)) = vol(∏ 𝔬(aᵢ, γᵢ)) exp(χ_b(a) + θ(c))`. -/
theorem lemma_3_14G_N_inside_KCCNm {n : ℕ} (D : CharDataGNm S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hin : ∀ i, dualD (D.oc i) (D.b i) (D.e i)) :
    integralIFn S n (charNGIFnNm D c hc) = toKCC S (oProdGNm D) * kccExp S (c + ∑ i, D.a i * D.b i) (sumAB_memGNm D c hc) := by
  rw [charNGIFnNm, integralIFn_mk, toKCC, RingHom.comp_apply, kccExp, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  rw [FnOmega.mul_val, algebraMap_val]
  show leb (charNGNm S n D c hc) = _
  rw [leb_charN_insideGNm n D c hc hin, starFun_smul_left, starFun_mm_left _ (ecFun_inv _ _)]

end NDim

section NDimOutside

variable {S : Setting M}

/-- **Inner integral, outside case**: if `v(bₙ) < -v(eₙ)`, the inner integral of `E_{n+1}` is
`𝒪`-invariant in `d`. -/
theorem firstInv_innerFun_charN_outsideGNm {n : ℕ} (D : CharDataGNm S (n + 1)) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hout : ¬ dualD (D.oc (Fin.last n)) (D.b (Fin.last n)) (D.e (Fin.last n))) :
    FirstInv S ooSet (innerFun S (n₁ := n) (n₂ := 1) (charNGNm S (n + 1) D c hc)) := by
  intro d d' x' h
  by_cases hP : polyCondGNm D.init x'
  · have h1 := inner_charN_agrGNm D c hc d x' hP
    have h2 := inner_charN_agrGNm D c hc d' x' hP
    have h3 := lemma_3_14G_outsideNm (D.oc (Fin.last n)) (D.he (Fin.last n)) (base_subset_ext0 S x' (D.ha (Fin.last n)))
      (base_subset_ext0 S x' (D.hb (Fin.last n))) (cprime_memGNm D c hc x') ((D.heT (Fin.last n)).mono (base_subset_ext0 S x'))
      hout d d' h
    have hdef : ∀ (d₁ : Fin 1 → VF M), ∀ z ∈ Bounded.adjoinPt ((ext0 S x').C.base : Set M) d₁,
        (Bounded.adjoinPt (S.C.base : Set M) (Fin.append d₁ x')).Definable₁ LRV {z} := by
      intro d₁ z hz
      rcases hz with hz | ⟨i, rfl⟩
      · exact (ext0_definable S x' z hz).mono (fun y hy => adjoinPt_append_right d₁ x' hy)
      · exact Bounded.definable₁_of_mem (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩)
    exact (h1.trans h3 (fun z hz => (hdef d z hz).mono Set.subset_union_left)).trans h2.symm
      (fun z hz => (hdef d' z hz).mono Set.subset_union_right)
  · rw [charN_zero_of_not_polyGNm D c hc d x' hP, charN_zero_of_not_polyGNm D c hc d' x' hP]
    exact Agr.zero

/-- **Lemma 3.14 in `n` variables, outside case**: if `v(bᵢ) < -v(eᵢ)` for some `i`, `∫_x E_n(d, x)` is
`𝒪`-invariant in `d`. -/
theorem leb_charN_outsideGNm : ∀ (n : ℕ) (D : CharDataGNm S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hout : ∃ i, ¬ dualD (D.oc i) (D.b i) (D.e i)), Inv S ooSet (leb (charNGNm S n D c hc))
  | 0, _, _, _, hout => absurd hout (by simp)
  | n + 1, D, c, hc, hout => by
    by_cases hlast : dualD (D.oc (Fin.last n)) (D.b (Fin.last n)) (D.e (Fin.last n))
    · rw [← leb_innerFun (n₁ := n) (n₂ := 1), innerFun_charN_insideGNm D c hc hlast, leb_smul]
      refine Inv.smul _ (leb_charN_outsideGNm n D.init _ _ ?_)
      obtain ⟨i, hi⟩ := hout
      refine Fin.lastCases (fun h => absurd hlast h) (fun j h => ⟨j, h⟩) i hi
    · rw [← leb_innerFun (n₁ := n) (n₂ := 1)]
      exact leb_inv (firstInv_innerFun_charN_outsideGNm D c hc hlast)

/-- **Lemma 3.14 in `n` variables, outside case**, in `KCC^⋄`: the integral is `0`. -/
theorem lemma_3_14G_N_outside_KCCNm {n : ℕ} (D : CharDataGNm S n) (c : VF M) (hc : c.val ∈ (S.C.base : Set M))
    (hout : ∃ i, ¬ dualD (D.oc i) (D.b i) (D.e i)) : integralIFn S n (charNGIFnNm D c hc) = 0 := by
  rw [charNGIFnNm, integralIFn_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (leb_charN_outsideGNm n D c hc hout)

end NDimOutside

end FourierSection3.Bdd

