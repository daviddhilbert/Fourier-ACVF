import FourierSection5.BoundedQBall

/-!
# Section 5 over `KRC^⋄`: regular distributions

Fibres of functions on `VF^{n₁ + n₂}`: their slices are the slices of the function after base change
(`funBc_lastSlice_fibre`), so their values are the values of the function (`valAt_fibreIFn`), and the inner
integral at `x₁` is the integral of the fibre (`valueKCC_innerIFn_mk`, `valAt_innerIFn`).

**Regular distributions.** For `g ∈ ifn(VFⁿ)` over `S`, `regDist g` is the distribution with family
`regFam g` (Section `BoundedBallOps`); its local uniformity (`regFam_unif`) is the inner integral over `y` of
`𝟙_Q(c, x, y) 𝟙_{|(c, x)| ≤ |E|} g(y)` (the set `Q` of `BoundedQBall`, the closed box and the tensor product).
Its functional is integration against `g` (`funct_regDist`: `𝔡_g'(f) = ∫ f g`), and its ball values are
`𝔡_g(a, v(c)) = ∫_{𝔬(a, v(c))} g` (`val_regDist`).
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

section Fibres

variable {S : Setting M} {n₁ n₂ : ℕ}

theorem ext0_fibre_le (x₁ : Fin n₁ → VF M) (y : Fin n₂ → VF M) :
    ((ext0 (ext0 S x₁) y).C.base : Set M) ⊆ ((ext0 S (Fin.append x₁ y)).C.base : Set M) :=
  reduce_extendVF_le (ext0 S x₁) _ y (ext0_left_le x₁ y) (fun i => by
    simpa only [Fin.append_right] using coord_mem_ext0 (S := S) (Fin.append x₁ y) (Fin.natAdd n₁ i))

/-- **The slices of a fibre are the slices of the function**, after base change to a common setting. -/
theorem funBc_lastSlice_fibre {U : Setting M} (F : S.Fun (1 + (n₁ + n₂))) (x₁ : Fin n₁ → VF M) (y : Fin n₂ → VF M)
    (h1 : ((ext0 (ext0 S x₁) y).C.base : Set M) ⊆ U.C.base)
    (h2 : ((ext0 S (Fin.append x₁ y)).C.base : Set M) ⊆ U.C.base) :
    funBc _ U h1 (lastSlice (ext0 S x₁) (fibreRep S F x₁) y) = funBc _ U h2 (lastSlice S F (Fin.append x₁ y)) := by
  refine Setting.Fun.ext fun d => ?_
  rw [funBc_value, funBc_value]
  set T' := ext0 S (Fin.append x₁ y) with hT'
  have hA1 := ext0_fibre_le (S := S) x₁ y
  have e1 := lastSlice_value (fibreRep S F x₁) y d
  have e2 := fibreRep_value F x₁ d y
  have e3 := lastSlice_value F (Fin.append x₁ y) d
  set Y := Bounded.adjoinPt (T'.C.base : Set M) d with hY
  have hBY : (T'.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt (S := (T'.C.base : Set M)) d i)
  have hx₁ : ∀ i, (x₁ i).val ∈ cl Y := fun i => hBY (by
    simpa only [Fin.append_left] using coord_mem_ext0 (S := S) (Fin.append x₁ y) (Fin.castAdd n₂ i))
  have hy : ∀ i, (y i).val ∈ cl Y := fun i => hBY (by
    simpa only [Fin.append_right] using coord_mem_ext0 (S := S) (Fin.append x₁ y) (Fin.natAdd n₁ i))
  have hP1 : Bounded.adjoinPt ((ext0 (ext0 S x₁) y).C.base : Set M) d ⊆ cl Y :=
    fun c hc => subset_cl Y (adjoinPt_mono hA1 d hc)
  have hP2 : Bounded.adjoinPt ((ext0 S x₁).C.base : Set M) (Fin.append d y) ⊆ cl Y :=
    adjoinPt_sub_cl ((ext0_left_le x₁ y).trans hBY) _ (append_closure hd hy)
  have hP3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x₁ y)) ⊆ cl Y :=
    adjoinPt_sub_cl ((base_subset_ext0 S _).trans hBY) _ (append_closure hd (append_closure hx₁ hy))
  have hP4 : Bounded.adjoinPt (T'.C.base : Set M) d ⊆ cl Y := subset_cl Y
  have hagr : Agr S.hc (Setting.Fun.value _ (lastSlice (ext0 S x₁) (fibreRep S F x₁) y) d)
      (Setting.Fun.value _ (lastSlice S F (Fin.append x₁ y)) d) :=
    agr_via Y hP1 hP4 (fun c hc => Or.inr hc) (by rw [e1.bc_eq hP1 hP2, e2.bc_eq hP2 hP3, e3.bc_eq hP4 hP3])
  exact hagr.bc_eq _ _

/-- **The value of the inner integral** at `x₁` is the integral of the fibre at `x₁`. -/
theorem valueKCC_innerIFn_mk (F : IRep S (n₁ + n₂)) (x₁ : Fin n₁ → VF M) :
    valueKCC (innerIFn S n₁ n₂ (Submodule.Quotient.mk F)) x₁ = integralIFn (ext0 S x₁) n₂ (fibreIFn F x₁) := by
  show kccAt (innerIRep S n₁ n₂ F) x₁ = _
  unfold kccAt
  rw [fibreIFn, integralIFn_mk]
  congr 1
  exact Subtype.ext (lastSlice_innerFun F.1 x₁)

/-- **The values of a fibre** are the values of the function. -/
theorem valAt_fibreIFn {U : Setting M} (F : IRep S (n₁ + n₂)) (x₁ : Fin n₁ → VF M)
    (hU : ((ext0 S x₁).C.base : Set M) ⊆ U.C.base) (y : Fin n₂ → VF M) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hU (fibreIFn F x₁)) y hy =
      valAt (ifnBc ((base_subset_ext0 S x₁).trans hU) (Submodule.Quotient.mk F : IFn S (n₁ + n₂))) (Fin.append x₁ y)
        (append_mem_base (fun i => hU (coord_mem_ext0 (S := S) x₁ i)) hy) := by
  rw [valAt, valAt, valueKCC_ifnBc, valueKCC_ifnBc, kccBc_comp, kccBc_comp, fibreIFn, valueKCC_mk, valueKCC_mk]
  unfold kccAt
  rw [kccBc_mk, kccBc_mk]
  congr 1
  exact Subtype.ext (funBc_lastSlice_fibre F.1 x₁ y _ _)

/-- **The inner integral at a point of a larger base.** -/
theorem valAt_innerIFn {U : Setting M} (hSU : (S.C.base : Set M) ⊆ U.C.base) (F : IRep S (n₁ + n₂))
    (x₁ : Fin n₁ → VF M) (hx : ∀ i, (x₁ i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hSU (innerIFn S n₁ n₂ (Submodule.Quotient.mk F))) x₁ hx =
      integralIFn U n₂ (ifnBc (reduce_extendVF_le S U x₁ hSU hx) (fibreIFn F x₁)) := by
  rw [valAt, valueKCC_ifnBc, valueKCC_innerIFn_mk, kccBc_comp, integralIFn_ifnBc]

end Fibres

section RegularUnif

variable {S : Setting M} {n : ℕ}

theorem valAt_ifnBc_of_one {U : Setting M} (hSU : (S.C.base : Set M) ⊆ U.C.base) {f : IFn S n} {p : Fin n → VF M}
    (h : valueKCC f p = 1) (hp : ∀ i, (p i).val ∈ (U.C.base : Set M)) : valAt (ifnBc hSU f) p hp = 1 := by
  rw [valAt, valueKCC_ifnBc, h, map_one, map_one]

theorem valAt_ifnBc_of_zero {U : Setting M} (hSU : (S.C.base : Set M) ⊆ U.C.base) {f : IFn S n} {p : Fin n → VF M}
    (h : valueKCC f p = 0) (hp : ∀ i, (p i).val ∈ (U.C.base : Set M)) : valAt (ifnBc hSU f) p hp = 0 := by
  rw [valAt, valueKCC_ifnBc, h, map_zero, map_zero]

/-- The larger of `c₁` and `e`. -/
def maxPt (c₁ e : VF M) : VF M := if Valued.v c₁ ≤ Valued.v e then e else c₁

theorem maxPt_ne_zero {c₁ e : VF M} (hc₁ : c₁ ≠ 0) (he : e ≠ 0) : maxPt c₁ e ≠ 0 := by
  unfold maxPt; split_ifs <;> assumption

theorem le_maxPt_left (c₁ e : VF M) : Valued.v c₁ ≤ Valued.v (maxPt c₁ e) := by
  unfold maxPt; split_ifs with h
  · exact h
  · exact le_rfl

theorem le_maxPt_right (c₁ e : VF M) : Valued.v e ≤ Valued.v (maxPt c₁ e) := by
  unfold maxPt; split_ifs with h
  · exact le_rfl
  · push Not at h; exact h.le

theorem maxPt_mem {T : Setting M} {c₁ e : VF M} (hc₁ : c₁.val ∈ (T.C.base : Set M)) (he : e.val ∈ (T.C.base : Set M)) :
    (maxPt c₁ e).val ∈ (T.C.base : Set M) := by
  unfold maxPt; split_ifs <;> assumption

theorem inQ_append_iff (c₁ c₂ e c : VF M) (x y : Fin n → VF M) :
    InQ c₁ c₂ e (Fin.append (Fin.append (fun _ : Fin 1 => c) x) y) ↔
      Valued.v c₂ ≤ Valued.v c ∧ Valued.v c ≤ Valued.v c₁ ∧ InBox e x ∧ ∀ i, Valued.v (y i - x i) < Valued.v c := by
  simp only [InQ, InBox, Fin.append_left, Fin.append_right]

variable (g : IFn S n)

/-- **Local uniformity of the regular distribution**: `F(c, x) = ∫ 𝟙_Q(c, x, y) 𝟙_{|·| ≤ |E|}(c, x) g(y) dy`. -/
theorem regFam_unif (e c₁ c₂ : VF M) (he : e ≠ 0) (hc₂ : c₂ ≠ 0) (heS : e.val ∈ (S.C.base : Set M))
    (hc₁S : c₁.val ∈ (S.C.base : Set M)) (hc₂S : c₂.val ∈ (S.C.base : Set M)) :
    ∃ F : IFn S (1 + n),
      ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c : VF M) (hc : c ≠ 0)
        (hcT : c.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)),
        Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e x →
          valAt (ifnBc hST F) (Fin.append (fun _ => c) x)
              (fun i => Fin.addCases (fun _ => by simpa [Fin.append_left] using hcT)
                (fun j => by simpa [Fin.append_right] using hx j) i) =
            valAt (ifnBc (sce_le hST hcT (hST heS)) (regFam g c e hc he)) x hx := by
  by_cases hc₁ : c₁ = 0
  · refine ⟨0, fun T hST c hc hcT x hx h₂ h₁ _ => ?_⟩
    exfalso
    rw [hc₁, map_zero] at h₁
    exact (Valuation.ne_zero_iff _).mpr hc₂ (le_antisymm (h₂.trans h₁) zero_le)
  set E := maxPt c₁ e with hE
  have hE0 : E ≠ 0 := maxPt_ne_zero hc₁ he
  have hES : E.val ∈ (S.C.base : Set M) := maxPt_mem hc₁S heS
  set H : IFn S ((1 + n) + n) := mulIFn S ((1 + n) + n) (qIFn S hc₁ hc₂ he hc₁S hc₂S heS)
    (tensorIFn S (1 + n) n (cBox S E hE0 hES) g) with hH
  obtain ⟨Hr, hHr⟩ := Submodule.Quotient.mk_surjective _ H
  refine ⟨innerIFn S (1 + n) n H, fun T hST c hc hcT x hx h₂ h₁ hbox => ?_⟩
  set cx : Fin (1 + n) → VF M := Fin.append (fun _ => c) x with hcx
  have hcxT : ∀ i, (cx i).val ∈ (T.C.base : Set M) := append_mem_base (fun _ => hcT) hx
  rw [valAt_regFam g hST c e hc he hcT (hST heS) x hx hbox, ← hHr, valAt_innerIFn hST Hr cx hcxT]
  congr 1
  refine ifn_ext_valAt fun y => ?_
  set U := ext0 T y with hU
  have hTU : (T.C.base : Set M) ⊆ U.C.base := base_subset_ext0 T y
  have hyU : ∀ i, (y i).val ∈ (U.C.base : Set M) := coord_mem_ext0 (S := T) y
  have hcxU : ∀ i, (cx i).val ∈ (U.C.base : Set M) := fun i => hTU (hcxT i)
  rw [ifnBc_ifnBc, valAt_fibreIFn Hr cx _ y hyU, hHr, hH, ifnBc_mulIFn, valAt_mulIFn, ifnBc_tensorIFn,
    valAt_tensorIFn _ _ cx y hcxU hyU, ifnBc_mulIFn, valAt_mulIFn, ifnBc_ifnBc, ifnBc_indBall]
  have hB : valAt (ifnBc ((base_subset_ext0 S cx).trans ((reduce_extendVF_le S T cx hST hcxT).trans hTU))
      (cBox S E hE0 hES)) cx hcxU = 1 :=
    valAt_ifnBc_of_one _ (valueKCC_cBox_mem _ _ _ _ (fun i => Fin.addCases
      (fun _ => by simpa [hcx, Fin.append_left] using h₁.trans (le_maxPt_left c₁ e))
      (fun j => by simpa [hcx, Fin.append_right] using (hbox j).trans (le_maxPt_right c₁ e)) i)) _
  rw [hB, one_mul]
  by_cases hyx : ∀ i, Valued.v (y i - x i) < Valued.v c
  · rw [valAt_ifnBc_of_one _ (valueKCC_qIFn_mem _ _ _ _ _ _ _ ((inQ_append_iff c₁ c₂ e c x y).mpr ⟨h₂, h₁, hbox, hyx⟩)),
      valAt_indBall_mem _ _ _ _ _ _ _ hyx, one_mul, mul_one]
  · rw [valAt_ifnBc_of_zero _ (valueKCC_qIFn_not_mem _ _ _ _ _ _ _
      (fun h => hyx ((inQ_append_iff c₁ c₂ e c x y).mp h).2.2.2)), valAt_indBall_not_mem _ _ _ _ _ _ _ hyx, zero_mul,
      mul_zero]

/-- **The regular distribution** `𝔡_g` of `g ∈ ifn(VFⁿ)`: `𝔡_g(a, v(c)) = ∫_{𝔬(a, v(c))} g`. -/
def regDist : Dist S n where
  fam := regFam g
  vanish := regFam_vanish g
  compat := regFam_compat g
  inv := regFam_inv g
  coh := regFam_coh g
  unif := regFam_unif g

end RegularUnif

section RegularFunct

variable {T : Setting M} {n : ℕ}

/-- **Convolving a function constant at radius `|r|` with `𝟙_{𝔬(0, v(r))}`** multiplies it by `𝐨_{v(r)}ⁿ`. -/
theorem convIFn_indBall_of_constAt (f : IFn T n) (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (hc : ConstAt r f) :
    convIFn T n f (indBall T 0 r hr (fun _ => T.zero_mem_base) hrT) = toKCC T (oPow' T n r hr hrT) • f := by
  refine ifn_ext_valAt fun x => ?_
  have h := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  set T' := ext0 T x with hT'
  rw [ifnBc_convIFn, ifnBc_indBall, valAt_convIFn_indBall, ifnBc_kccSmul, valAt_kccSmul, kccBc_oPow']
  set c := valAt (ifnBc h f) x hx with hcdef
  have hfB : mulIFn T' n (ifnBc h f) (indBall T' x r hr hx (h hrT)) = c • indBall T' x r hr hx (h hrT) := by
    refine ifn_ext_valAt fun y => ?_
    have h' := base_subset_ext0 T' y
    have hy := coord_mem_ext0 (S := T') y
    rw [ifnBc_mulIFn, valAt_mulIFn, ifnBc_kccSmul, valAt_kccSmul, ifnBc_indBall]
    by_cases hyx : ∀ i, Valued.v (y i - x i) < Valued.v r
    · rw [valAt_indBall_mem _ _ _ _ _ _ _ hyx, mul_one, mul_one, ifnBc_ifnBc,
        hc (ext0 T' y) (h.trans h') y x hy (fun i => h' (hx i)) hyx, ← ifnBc_ifnBc h h', valAt_ifnBc]
    · rw [valAt_indBall_not_mem _ _ _ _ _ _ _ hyx, mul_zero, mul_zero]
  rw [hfB, integralIFn_smul, integral_indBall', mul_comm]

/-- A function supported in the box is unchanged by the box indicator. -/
theorem mulIFn_cBox_of_supp (f : IFn T n) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (hs : ∀ x, ¬ InBox e x → valueKCC f x = 0) : mulIFn T n f (cBox T e he heT) = f := by
  refine ifn_ext fun x => ?_
  rw [valueKCC_mulIFn]
  by_cases hx : InBox e x
  · rw [valueKCC_cBox_mem _ _ _ _ hx, mul_one]
  · rw [valueKCC_cBox_not_mem _ _ _ _ hx, hs x hx, mul_zero]

variable {S : Setting M} (g : IFn S n)

/-- **The functional of the regular distribution is integration against `g`**: `𝔡_g'(f) = ∫ f g`. -/
theorem funct_regDist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) :
    (regDist g).funct T hST f = integralIFn T n (mulIFn T n f (ifnBc hST g)) := by
  obtain ⟨d⟩ := exists_sdata f
  rw [Dist.funct_eq _ T hST f d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁ (Dist.suppIn_box d.supp) d.const]
  unfold Dist.phi
  show toKCC T (cPow T n d.r d.hr0 d.hr) * integralIFn T n (mulIFn T n f
    (ifnBc (sce_le hST d.hr d.he₁) (regFam g d.r d.e₁ d.hr0 d.he₁0))) = _
  rw [ifnBc_regFam g hST d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁, mulIFn_comm (convIFn T n _ _), ← mulIFn_assoc,
    mulIFn_cBox_of_supp f _ _ _ (Dist.suppIn_box d.supp), integral_mul_conv, reflIFn_indBall]
  have h0 : indBall T (-0 : Fin n → VF M) d.r d.hr0 (neg_mem_base' (fun _ => T.zero_mem_base)) d.hr =
      indBall T 0 d.r d.hr0 (fun _ => T.zero_mem_base) d.hr := by
    congr 1; exact neg_zero
  rw [h0, convIFn_indBall_of_constAt f d.r d.hr0 d.hr d.const, mulIFn_kccSmul_left, integralIFn_smul, ← mul_assoc,
    ← map_mul, mul_comm (cPow T n d.r d.hr0 d.hr), oPow'_mul_cPow, map_one, one_mul]

/-- **`𝔡_g(a, v(c)) = ∫_{𝔬(a, v(c))} g`.** -/
theorem val_regDist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) :
    (regDist g).val T hST a ha c hc hcT e he heT = integralIFn T n (mulIFn T n (ifnBc hST g) (indBall T a c hc ha hcT)) :=
  valAt_regFam g hST c e hc he hcT heT a ha hae

end RegularFunct

end FourierSection5.Bdd
