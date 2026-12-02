import FourierSection4.BoundedInvA

/-!
# Section 4 over `KRC^⋄`: the inversion formula at a point of the base

* `leb_pint_swapXB`: Fubini, `∫_b ∫_x Φ(d, x, b) = ∫_{(x, b)} Φ`.
* `gBox`: `g(d) 𝟙_{∏ 𝔠(aᵢ, v(e))}(x)`, its values and its integral `𝐜_{v(e)}ⁿ g`.
* **`inversion_at`**: for a function `W(d, b, x) = 𝟙_{|b| < |e₂|} F(d - Σ xᵢbᵢ, x)` (the kernel of the global
  transform), `∫_b exp(χ_z(b)) ∫_x W = F(·, -z)` in `KCC^⋄`, when `F` is constant at radius `v(r)` and
  `|e₂| |r| > 1`. The inner integral over `b` at fixed `x` is the convolution of `F(·, x)` with the character
  integral of Lemma 3.14 (`inner = 𝐨ⁿ F(·, x)` on the closed polydisc `|x + z| ≤ |e₂|⁻¹`, `𝒪`-invariant
  outside); the outer integral is then `𝐨ⁿ 𝐜ⁿ F(·, -z) = F(·, -z)`.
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
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

/-! ### Reindexing and Fubini -/

section Fubini

variable {T : Setting M}

theorem reindexFun_comp' {n m k : ℕ} (e₁ : Fin n ≃ Fin m) (e₂ : Fin m ≃ Fin k) (e₃ : Fin n ≃ Fin k)
    (h : ∀ r : Fin k → VF M, (r ∘ e₂) ∘ e₁ = r ∘ e₃) (f : T.Fun n) :
    reindexFun T e₂ (reindexFun T e₁ f) = reindexFun T e₃ f := by
  refine Setting.Fun.ext fun r => Agr.eq ?_
  have e1 := reindexFun_value e₂ (reindexFun T e₁ f) r
  have e2 := reindexFun_value e₁ f (r ∘ e₂)
  have e3 := reindexFun_value e₃ f r
  rw [h r] at e2
  exact (e1.trans e2 (fun b hb => (reindex_params e₂ r b hb).mono Set.subset_union_left)).trans e3.symm
    (fun b hb => (reindex_params e₃ r b hb).mono Set.subset_union_left)

/-- **Fubini**: integrating `x` and then `b` is integrating `(x, b)`. -/
theorem leb_pint_swapXB {n : ℕ} (Φ : T.Fun (1 + (n + n))) :
    leb (Setting.Fun.pint T (n := 1 + n) (m := n) (reindexFun T (swapXB n) Φ)) = leb Φ := by
  have h1 := pint_inner_swapG (S := T) (k := 1) (p := n) (q := n) Φ
  have h2 := pint_pint_gen (S := T) (k := 1) (m₁ := n) (m₂ := n) (reindexFun T (swapInG 1 n n) Φ)
  have h3 : reindexFun T (finCongr (Nat.add_assoc 1 n n).symm) (reindexFun T (swapInG 1 n n) Φ) =
      reindexFun T (swapXB n) Φ := by
    refine reindexFun_comp' (T := T) _ _ _ (fun r => ?_) Φ
    obtain ⟨p, x, rfl⟩ := exists_append r
    obtain ⟨d, b, rfl⟩ := exists_append p
    rw [append_assoc_cast', append_swapInG_gen, append_swapG, comp_swapXB]
  show Setting.Fun.pint T (n := 1) (m := n) _ = Setting.Fun.pint T (n := 1) (m := n + n) Φ
  rw [← h3, h2, h1]

theorem leb_sub {n : ℕ} (F F' : T.Fun (1 + n)) : leb (F - F') = leb F - leb F' := by
  have h := leb_add (F - F') F'
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- The last slice of a multiple. -/
theorem lastSlice_smul {n : ℕ} (c : KR T) (F : T.Fun (1 + n)) (x : Fin n → VF M) :
    lastSlice T (c • F) x = Bounded.baseChangeKRC T.hc G (base_subset_ext0 T x) c • lastSlice T F x := by
  refine lastSlice_eq_of_agr _ x _ (fun d => ?_)
  rw [smul_value, smul_value]
  refine Agr.mul ?_ (lastSlice_value F x d).symm
  rw [toPt, toPt, baseChangeKRC_baseChangeKRC]
  exact Agr.scalar _ _ _

theorem toKRC_oD_congr {hc : CanonicalStructure.IsCanonical (M := M)} {A : Set M} {e e' : VF M} (h : e = e')
    (he : e ≠ 0) (he' : e' ≠ 0) (hγ : Bounded.GammaNamed A (finiteValue e he))
    (hγ' : Bounded.GammaNamed A (finiteValue e' he')) :
    Bounded.toKRC hc G A (Bounded.oD hc G hγ) = Bounded.toKRC hc G A (Bounded.oD hc G hγ') := by
  subst h; rfl

/-- **Base change of the volume `∏ 𝐨_{v(eᵢ)}`.** -/
theorem bc_oProd {S : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {n : ℕ} (D : CharData S n)
    (D' : CharData T n) (he : ∀ i, D'.e i = D.e i) :
    Bounded.baseChangeKRC S.hc G hST (oProd D) = oProd D' := by
  rw [oProd, oProd, map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_oD]
  exact toKRC_oD_congr (he i).symm _ _ _ _

end Fubini

/-! ### Closed polydiscs -/

section GBox

/-- **`g(d) 𝟙_{∏ 𝔠(aᵢ, v(e))}(x)`.** -/
def gBox (T : Setting M) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (g : T.Fun 1) :
    (n : ℕ) → (a : Fin n → VF M) → (∀ i, (a i).val ∈ (T.C.base : Set M)) → T.Fun (1 + n)
  | 0, _, _ => g
  | k + 1, a, ha => prodFun T (n := 1 + k) (m := 1) (gBox T e he heT g k (a ∘ Fin.castSucc) (fun i => ha _))
      (trDiscG true T (a (Fin.last k)) e he (ha _) heT)

variable {T : Setting M} {e : VF M} {he : e ≠ 0} {heT : e.val ∈ (T.C.base : Set M)} {g : T.Fun 1}

theorem gBox_succ_value (k : ℕ) (a : Fin (k + 1) → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (d : Fin 1 → VF M) (x' : Fin k → VF M) (u : Fin 1 → VF M) :
    Setting.Fun.value T (gBox T e he heT g (k + 1) a ha) (Fin.append (m := 1 + k) (n := 1) (Fin.append d x') u : Fin (1 + (k + 1)) → VF M) =
      Bounded.baseChangeKRC T.hc G (adjoinPt_append_left (Fin.append d x') u)
        (Setting.Fun.value T (gBox T e he heT g k (a ∘ Fin.castSucc) (fun i => ha _)) (Fin.append d x')) *
      Bounded.baseChangeKRC T.hc G (adjoinPt_append_right (Fin.append d x') u)
        (Setting.Fun.value T (trDiscG true T (a (Fin.last k)) e he (ha _) heT) u) :=
  prodFun_value (n := 1 + k) (m := 1) _ _ _ _

theorem gBox_value_in : ∀ (n : ℕ) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (d : Fin 1 → VF M) (x : Fin n → VF M), (∀ i, Valued.v (x i - a i) ≤ Valued.v e) →
    Agr T.hc (Setting.Fun.value T (gBox T e he heT g n a ha) (Fin.append d x)) (Setting.Fun.value T g d)
  | 0, a, ha, d, x, _ => by
    rw [append_elim0]; exact Agr.refl _
  | k + 1, a, ha, d, x, hx => by
    rw [show (Fin.append d x : Fin (1 + (k + 1)) → VF M) = _ from append_split_last d x, gBox_succ_value,
      trDiscG_value, if_pos (show inD true (x (Fin.last k) - a (Fin.last k)) e from
      hx _), map_one, mul_one]
    refine (Agr.bc _ _).trans (gBox_value_in k (a ∘ Fin.castSucc) (fun i => ha _) d (x ∘ Fin.castSucc)
      (fun i => hx _)) (fun c hc => ?_)
    exact Bounded.definable₁_of_mem (Or.inl (adjoinPt_append_left _ _ hc))

theorem gBox_value_out : ∀ (n : ℕ) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (d : Fin 1 → VF M) (x : Fin n → VF M), ¬ (∀ i, Valued.v (x i - a i) ≤ Valued.v e) →
    Setting.Fun.value T (gBox T e he heT g n a ha) (Fin.append d x) = 0
  | 0, a, ha, d, x, hx => absurd (fun i => Fin.elim0 i) hx
  | k + 1, a, ha, d, x, hx => by
    rw [show (Fin.append d x : Fin (1 + (k + 1)) → VF M) = _ from append_split_last d x, gBox_succ_value,
      trDiscG_value]
    by_cases hl : Valued.v (x (Fin.last k) - a (Fin.last k)) ≤ Valued.v e
    · rw [gBox_value_out k (a ∘ Fin.castSucc) (fun i => ha _) d (x ∘ Fin.castSucc)
        (fun h => hx (fun i => Fin.lastCases hl (fun j => h j) i)), map_zero, zero_mul]
    · rw [if_neg (show ¬ inD true (x (Fin.last k) - a (Fin.last k)) e from hl), map_zero, mul_zero]

theorem innerFun_prodFun {k : ℕ} (F : T.Fun (1 + k)) (D : T.Fun 1) :
    innerFun T (n₁ := k) (n₂ := 1) (prodFun T (n := 1 + k) (m := 1) F D : T.Fun (1 + (k + 1))) =
      Setting.Fun.integral T D • F := by
  have hre : reindexFun T (finCongr (Nat.add_assoc 1 k 1).symm)
      (prodFun T (n := 1 + k) (m := 1) F D : T.Fun (1 + (k + 1))) = prodFun T (n := 1 + k) (m := 1) F D :=
    Setting.Fun.ext fun r => Agr.eq (reindexFun_value _ _ r)
  rw [innerFun, hre, pint_prodFun]

/-- **The integral of `gBox`**: `∫ g(d) 𝟙_{∏ 𝔠(aᵢ, v(e))}(x) dx = 𝐜_{v(e)}ⁿ g`. -/
theorem leb_gBox : ∀ (n : ℕ) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)),
    leb (gBox T e he heT g n a ha) = volG true T e he heT ^ n • g
  | 0, a, ha => by
    rw [pow_zero, one_smul]
    exact pint_zero (S := T) (k := 1) g
  | k + 1, a, ha => by
    rw [← leb_innerFun (n₁ := k) (n₂ := 1)]
    show leb (innerFun T (n₁ := k) (n₂ := 1) (prodFun T (n := 1 + k) (m := 1) _ _ : T.Fun (1 + (k + 1)))) = _
    rw [innerFun_prodFun, leb_smul, leb_gBox k, smul_smul, trDiscG_integral, pow_succ, mul_comm]

end GBox

/-! ### The inversion formula at a point of the base -/

section Inversion

variable {T : Setting M} {n : ℕ}

theorem v_le_inv_of_ooSet {w e : VF M} (he : e ≠ 0) (h : w * e ∈ ooSet) : Valued.v w ≤ Valued.v e⁻¹ := by
  rw [mem_ooSet_iff_v, map_mul] at h
  have hv : 0 < Valued.v e := v_pos he
  rw [map_inv₀]
  calc Valued.v w = Valued.v w * Valued.v e * (Valued.v e)⁻¹ := (mul_inv_cancel_right₀ hv.ne' _).symm
    _ ≤ 1 * (Valued.v e)⁻¹ := mul_le_mul_of_nonneg_right h zero_le'
    _ = (Valued.v e)⁻¹ := one_mul _

theorem ooSet_of_v_le_inv {w e : VF M} (he : e ≠ 0) (h : Valued.v w ≤ Valued.v e⁻¹) : w * e ∈ ooSet := by
  rw [mem_ooSet_iff_v, map_mul]
  have hv : 0 < Valued.v e := v_pos he
  rw [map_inv₀] at h
  calc Valued.v w * Valued.v e ≤ (Valued.v e)⁻¹ * Valued.v e := mul_le_mul_of_nonneg_right h zero_le'
    _ = 1 := inv_mul_cancel₀ hv.ne'

theorem inv_lt_of_one_lt {e r : VF M} (he : e ≠ 0) (h : 1 < Valued.v e * Valued.v r) :
    Valued.v e⁻¹ < Valued.v r := by
  have hv : 0 < Valued.v e := v_pos he
  rw [map_inv₀]
  calc (Valued.v e)⁻¹ = (Valued.v e)⁻¹ * 1 := (mul_one _).symm
    _ < (Valued.v e)⁻¹ * (Valued.v e * Valued.v r) := mul_lt_mul_of_pos_left h (inv_pos.mpr hv)
    _ = Valued.v r := by rw [← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]

/-- **The inversion formula at a point `z` of the base.** `W(d, b, x) = 𝟙_{|b| < |e₂|} F(d - Σ xᵢbᵢ, x)`
represents the transform `F̂(d, b) = ∫ W(d, b, x) dx`; then `∫_b exp(χ_z(b)) F̂(·, b) db ≡ F(·, -z)` modulo
`𝒪`-invariant functions, i.e. `𝓕𝓕f(z) = f(-z)` in `KCC^⋄`. -/
theorem inversion_at (z : Fin n → VF M) (hz : ∀ i, (z i).val ∈ (T.C.base : Set M))
    (F : T.Fun (1 + n)) (hF : FirstInv T mmSet F) {r e₂ : VF M} (hconst : XConst r F)
    (he₂0 : e₂ ≠ 0) (he₂ : e₂.val ∈ (T.C.base : Set M)) (h2r : 1 < Valued.v e₂ * Valued.v r)
    (W : T.Fun ((1 + n) + n))
    (hWin : ∀ d b x, (∀ i, Valued.v (b i) < Valued.v e₂) →
      Agr T.hc (Setting.Fun.value T W (Fin.append (Fin.append d b) x))
        (Setting.Fun.value T F (Fin.append (cst (d 0 - ∑ i, x i * b i)) x)))
    (hWout : ∀ d b x, ¬ (∀ i, Valued.v (b i) < Valued.v e₂) →
      Setting.Fun.value T W (Fin.append (Fin.append d b) x) = 0)
    (g : T.Fun 1) (hg : ∀ d, Agr T.hc (Setting.Fun.value T g d) (Setting.Fun.value T F (Fin.append d (-z)))) :
    Inv T ooSet (leb (twist T z hz (Setting.Fun.pint T (n := 1 + n) (m := n) W)) - g) := by
  set V := twistBlk T z hz W with hVdef
  have hV : twist T z hz (Setting.Fun.pint T (n := 1 + n) (m := n) W) =
      Setting.Fun.pint T (n := 1 + n) (m := n) V := (pint_twistBlk z hz W).symm
  set Φ := reindexFun T (swapXB n).symm V with hΦdef
  have hΦV : reindexFun T (swapXB n) Φ = V :=
    reindexFun_reindexFun _ _ (fun i => Equiv.apply_symm_apply _ _) V
  set P := innerFun T (n₁ := n) (n₂ := n) Φ with hPdef
  have hleb : leb (Setting.Fun.pint T (n := 1 + n) (m := n) V) = leb P := by
    rw [hPdef, leb_innerFun, ← hΦV, leb_pint_swapXB]
  -- the values of `Φ`
  have hΦ : ∀ d x b, Agr T.hc (Setting.Fun.value T Φ (Fin.append d (Fin.append x b)))
      (Setting.Fun.value T V (Fin.append (Fin.append d b) x)) := by
    intro d x b
    have e := reindexFun_value (swapXB n).symm V (Fin.append d (Fin.append x b))
    have hp : Fin.append d (Fin.append x b) ∘ (swapXB n).symm = Fin.append (Fin.append d b) x := by
      rw [← comp_swapXB d b x]; funext i; simp
    rwa [hp] at e
  -- the closed polydisc
  set D₀ : CharData T n := boxData T (fun _ => e₂) (fun _ => he₂0) (fun _ => he₂) with hD₀
  have hnz : ∀ i, (-z i).val ∈ (T.C.base : Set M) := fun i => neg_mem_base (hz i)
  set Bx := gBox T e₂⁻¹ (inv_ne_zero he₂0) (T.inv_mem_base he₂) g n (-z) hnz with hBx
  set R := P - oProd D₀ • Bx with hR
  have hRinv : FirstInv T ooSet R := by
    refine (firstInv_iff_lastSlice ooSet R).mpr (fun x => ?_)
    rw [hR, lastSlice_sub', lastSlice_smul, hPdef, lastSlice_innerFun]
    set T' := ext0 T x with hT'
    set Fx := lastSlice T F x with hFx
    have hFxinv : Inv T' mmSet Fx := (firstInv_iff_lastSlice mmSet F).mp hF x
    have hxT : ∀ i, (x i).val ∈ (T'.C.base : Set M) := coord_mem_ext0 (S := T) x
    have hzT : ∀ i, (z i).val ∈ (T'.C.base : Set M) := fun i => base_subset_ext0 T x (hz i)
    have hw : ∀ i, (z i + x i).val ∈ (T'.C.base : Set M) := fun i =>
      base_closed (vf_add_mem_closure (mem_closure_of_mem (hzT i)) (mem_closure_of_mem (hxT i)))
    set Dw : CharData T' n := ⟨0, fun i => z i + x i, fun _ => e₂, fun _ => he₂0, fun _ => T'.zero_mem_base, hw,
      fun _ => base_subset_ext0 T x he₂⟩ with hDw
    set E := charN T' n Dw 0 T'.zero_mem_base with hE
    -- the fibre at `x` is the convolution of `F(·, x)` with the character integrand
    have hfibW : ∀ (d : Fin 1 → VF M) (b : Fin n → VF M),
        Agr T.hc (Setting.Fun.value T' (fibreRep T Φ x) (Fin.append d b))
          (Setting.Fun.value T W (Fin.append (Fin.append (cst (d 0 - ∑ i, z i * b i)) b) x)) := by
      intro d b
      have e1 := fibreRep_value Φ x d b
      have e2 := hΦ d x b
      have e3 := twistBlk_value z hz W d b x
      set Y := Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d b) with hY
      have hTY : (T'.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
      have hS0 : (T.C.base : Set M) ⊆ cl Y := (base_subset_ext0 T x).trans hTY
      have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩)
      have hb : ∀ i, (b i).val ∈ cl Y := fun i => subset_cl Y (Or.inr ⟨Fin.natAdd 1 i, by simp [vfValues, Fin.append_right]⟩)
      have hx : ∀ i, (x i).val ∈ cl Y := fun i => hTY (hxT i)
      have hc : (d 0 - ∑ i, z i * b i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
        (vf_sum_mem_closure Finset.univ _ (hS0 T.zero_mem_base) (fun i _ => Bounded.vf_mul_mem_closure (hS0 (hz i)) (hb i)))
      have hP1 : Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d b) ⊆ cl Y := subset_cl Y
      have hP2 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d (Fin.append x b)) ⊆ cl Y :=
        adjoinPt_sub_cl hS0 _ (append_closure hd (append_closure hx hb))
      have hP3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append d b) x) ⊆ cl Y :=
        adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hb) hx)
      have hP4 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append (cst (d 0 - ∑ i, z i * b i)) b) x) ⊆ cl Y :=
        adjoinPt_sub_cl hS0 _ (append_closure (append_closure (fin1_closure hc) hb) hx)
      refine agr_via Y hP1 hP4 (fun c hc => Or.inl hc) ?_
      rw [e1.bc_eq hP1 hP2, e2.bc_eq hP2 hP3, e3.bc_eq hP3 hP4]
    have hfibdef : ∀ (d : Fin 1 → VF M) (b : Fin n → VF M),
        ∀ c ∈ Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append (cst (d 0 - ∑ i, z i * b i)) b) x),
          (Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d b)).Definable₁ LRV {c} := by
      intro d b
      set Y := Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d b) with hY
      have hTY : (T'.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
      have hS0 : (T.C.base : Set M) ⊆ cl Y := (base_subset_ext0 T x).trans hTY
      have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩)
      have hb : ∀ i, (b i).val ∈ cl Y := fun i => subset_cl Y (Or.inr ⟨Fin.natAdd 1 i, by simp [vfValues, Fin.append_right]⟩)
      have hx : ∀ i, (x i).val ∈ cl Y := fun i => hTY (hxT i)
      have hc : (d 0 - ∑ i, z i * b i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
        (vf_sum_mem_closure Finset.univ _ (hS0 T.zero_mem_base) (fun i _ => Bounded.vf_mul_mem_closure (hS0 (hz i)) (hb i)))
      exact adjoinPt_definable (fun c hc => Or.inl (base_subset_ext0 T x hc)) _
        (append_closure (append_closure (fin1_closure hc) hb) hx)
    have hfib : fibreRep T Φ x = convFirst T' Fx E := by
      refine lastSlice_ext fun b => ?_
      rw [lastSlice_convFirst]
      set T'' := ext0 T' b with hT''
      by_cases hbox : ∀ i, Valued.v (b i) < Valued.v e₂
      · have hbT : ∀ i, (b i).val ∈ (T''.C.base : Set M) := coord_mem_ext0 (S := T') b
        set c : VF M := ∑ i, (z i + x i) * b i with hcdef
        have hcT : c.val ∈ (T''.C.base : Set M) := base_closed (vf_sum_mem_closure Finset.univ _
          (mem_closure_of_mem T''.zero_mem_base) (fun i _ => Bounded.vf_mul_mem_closure
            (mem_closure_of_mem (base_subset_ext0 T' b (hw i))) (mem_closure_of_mem (hbT i))))
        have hEb : lastSlice T' E b = ecFun T'' c hcT := by
          refine lastSlice_eq_of_agr _ b _ (fun d => ?_)
          rw [hE, charN_value]
          by_cases hd : d 0 - c ∈ mmSet
          · rw [ecFun_value_mem c hcT d hd, if_pos]
            · exact Agr.one
            · refine ⟨by simpa [hDw, hcdef] using hd, fun i => ?_⟩
              simpa [hDw] using hbox i
          · rw [ecFun_value_not_mem c hcT d hd, if_neg]
            · exact Agr.zero
            · rintro ⟨h1, _⟩
              exact hd (by simpa [hDw, hcdef] using h1)
        rw [hEb, starFun_comm]
        have hFbc : Inv T'' mmSet (funBc T' T'' (base_subset_ext0 T' b) Fx) := fun a a' h => by
          rw [funBc_value, funBc_value]; exact (hFxinv a a' h).mono _ _
        refine lastSlice_eq_of_agr _ b _ (fun d => ?_)
        have e1 := hfibW d b
        have e2 := hWin (cst (d 0 - ∑ i, z i * b i)) b x hbox
        have hpt : Fin.append (cst ((cst (d 0 - ∑ i, z i * b i) : Fin 1 → VF M) 0 - ∑ i, x i * b i)) x =
            Fin.append (d - cst c) x := by
          congr 1
          refine fin1_ext ?_
          simp only [cst, Pi.sub_apply, hcdef, add_mul, Finset.sum_add_distrib]
          ring
        rw [hpt] at e2
        have e3 := starFun_ec_left (S := T'') c hcT _ hFbc d
        rw [funBc_value] at e3
        have e4 := lastSlice_value F x (d - cst c)
        set Y := Bounded.adjoinPt (T''.C.base : Set M) d with hY
        have hBY : (T''.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
        have hT'Y : (T'.C.base : Set M) ⊆ cl Y := (base_subset_ext0 T' b).trans hBY
        have hS0 : (T.C.base : Set M) ⊆ cl Y := (base_subset_ext0 T x).trans hT'Y
        have hd : (d 0).val ∈ cl Y := subset_cl Y (coord_mem_adjoinPt d 0)
        have hb : ∀ i, (b i).val ∈ cl Y := fun i => hBY (hbT i)
        have hx : ∀ i, (x i).val ∈ cl Y := fun i => hT'Y (hxT i)
        have hdc : ((d - cst c) 0).val ∈ cl Y := vf_sub_mem_closure' hd (hBY hcT)
        have hc0 : (d 0 - ∑ i, z i * b i).val ∈ cl Y := vf_sub_mem_closure' hd
          (vf_sum_mem_closure Finset.univ _ (hS0 T.zero_mem_base) (fun i _ => Bounded.vf_mul_mem_closure (hS0 (hz i)) (hb i)))
        have hP1 : Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d b) ⊆ cl Y :=
          adjoinPt_sub_cl hT'Y _ (append_closure (fin1_closure hd) hb)
        have hP4 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append (cst (d 0 - ∑ i, z i * b i)) b) x) ⊆ cl Y :=
          adjoinPt_sub_cl hS0 _ (append_closure (append_closure (fin1_closure hc0) hb) hx)
        have hP5 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (d - cst c) x) ⊆ cl Y :=
          adjoinPt_sub_cl hS0 _ (append_closure (fin1_closure hdc) hx)
        have hP6 : Bounded.adjoinPt (T''.C.base : Set M) d ⊆ cl Y := subset_cl Y
        have hP7 : Bounded.adjoinPt (T'.C.base : Set M) (d - cst c) ⊆ cl Y := adjoinPt_sub_cl hT'Y _ (fin1_closure hdc)
        refine agr_via Y hP1 hP6 (fun c hc => Or.inr hc) ?_
        rw [e1.bc_eq hP1 hP4, e2.bc_eq hP4 hP5, e3.bc_eq hP6 (adjoinPt_sub_cl hBY _ (fin1_closure hdc)),
          baseChangeKRC_baseChangeKRC, e4.bc_eq hP7 hP5]
      · have hEb : lastSlice T' E b = 0 := lastSlice_zero_of_value (fun d => by
          rw [hE, charN_value, if_neg]
          rintro ⟨_, h2⟩
          exact hbox (fun i => by simpa [hDw] using h2 i))
        rw [hEb, starFun_zero_right]
        refine lastSlice_zero_of_value (fun d => ?_)
        have e1 := hfibW d b
        rw [hWout _ b x hbox] at e1
        exact Agr.eq_of_def e1 Agr.zero (hfibdef d b)
    rw [hfib, leb_convFirst]
    by_cases hin : ∀ i, Dw.b i * Dw.e i ∈ ooSet
    · rw [hE, leb_charN_inside n Dw 0 _ hin, starFun_smul_right,
        ecFun_congr (show (0 : VF M) + ∑ i, Dw.a i * Dw.b i = 0 by simp [hDw]) _ T'.zero_mem_base, ecFun_zero,
        starFun_comm, starFun_mm_left Fx hFxinv]
      have hBxx : lastSlice T Bx x = Fx := by
        refine lastSlice_eq_of_agr _ x _ (fun d => ?_)
        have hxin : ∀ i, Valued.v (x i - (-z) i) ≤ Valued.v e₂⁻¹ := fun i => by
          have h := v_le_inv_of_ooSet he₂0 (hin i)
          simpa [hDw, add_comm] using h
        have e1 := gBox_value_in (T := T) (e := e₂⁻¹) (he := inv_ne_zero he₂0) (heT := T.inv_mem_base he₂) (g := g)
          n (-z) hnz d x hxin
        have e2 := hg d
        have e3 := hconst d (-z) x (fun i => by
          have h := hxin i
          have h' : Valued.v ((-z) i - x i) = Valued.v (x i - (-z) i) := by
            rw [← Valuation.map_neg]; congr 1; ring
          rw [h']; exact lt_of_le_of_lt h (inv_lt_of_one_lt he₂0 h2r))
        have e4 := lastSlice_value F x d
        set Y := Bounded.adjoinPt (T'.C.base : Set M) d with hY
        have hBY : (T'.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
        have hS0 : (T.C.base : Set M) ⊆ cl Y := (base_subset_ext0 T x).trans hBY
        have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt d i)
        have hx : ∀ i, (x i).val ∈ cl Y := fun i => hBY (hxT i)
        have hnzY : ∀ i, ((-z) i).val ∈ cl Y := fun i => hS0 (hnz i)
        have hQ1 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x) ⊆ cl Y :=
          adjoinPt_sub_cl hS0 _ (append_closure hd hx)
        have hQ2 : Bounded.adjoinPt (T.C.base : Set M) d ⊆ cl Y := adjoinPt_sub_cl hS0 _ hd
        have hQ3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d (-z)) ⊆ cl Y :=
          adjoinPt_sub_cl hS0 _ (append_closure hd hnzY)
        have hQ4 : Bounded.adjoinPt (T'.C.base : Set M) d ⊆ cl Y := subset_cl Y
        refine agr_via Y hQ1 hQ4 (fun c hc => Or.inr hc) ?_
        rw [e1.bc_eq hQ1 hQ2, e2.bc_eq hQ2 hQ3, e3.bc_eq hQ3 hQ1, e4.symm.bc_eq hQ1 hQ4]
      rw [hBxx, bc_oProd (base_subset_ext0 T x) D₀ Dw (fun i => rfl), sub_self]
      exact inv_zero ooSet
    · push Not at hin
      obtain ⟨i₀, hi₀⟩ := hin
      have hBxx : lastSlice T Bx x = 0 := lastSlice_zero_of_value (fun d =>
        gBox_value_out n (-z) hnz d x (fun h => hi₀ (ooSet_of_v_le_inv he₂0 (by
          have := h i₀
          simpa [hDw, add_comm] using this))))
      rw [hBxx, smul_zero, sub_zero]
      exact starFun_inv _ _ (leb_charN_outside n Dw 0 _ ⟨i₀, hi₀⟩)
  -- integrating over `x`
  have hlebR := leb_inv hRinv
  have hBleb : leb Bx = volG true T e₂⁻¹ (inv_ne_zero he₂0) (T.inv_mem_base he₂) ^ n • g := leb_gBox n (-z) hnz
  have hone : oProd D₀ * volG true T e₂⁻¹ (inv_ne_zero he₂0) (T.inv_mem_base he₂) ^ n = 1 := by
    have hcst : oProd D₀ = Bounded.toKRC T.hc G _ (Bounded.oD T.hc G (T.value_named e₂ he₂0 he₂)) ^ n := by
      unfold oProd
      refine (Finset.prod_congr rfl (g := fun _ => Bounded.toKRC T.hc G _
        (Bounded.oD T.hc G (T.value_named e₂ he₂0 he₂))) (fun i _ => rfl)).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcst, ← mul_pow]
    rw [show Bounded.toKRC T.hc G _ (Bounded.oD T.hc G (T.value_named e₂ he₂0 he₂)) *
        volG true T e₂⁻¹ (inv_ne_zero he₂0) (T.inv_mem_base he₂) = 1 from oD_mul_cD_inv T e₂ he₂0 he₂, one_pow]
  have hlebR' : leb R = leb P - g := by
    rw [hR, leb_sub, leb_smul, hBleb, smul_smul, hone, one_smul]
  rw [hV, hleb, ← hlebR']
  exact hlebR

end Inversion

end FourierSection4.Bdd
