import FourierSection5.BoundedLemma56Cases

/-!
# Section 5 over `KRC^⋄`: the functional of the convolution (Definition 5.17) and the symmetric case

* `valAt_unaryIFn`: the values of `f ∘ φ` for a one-coordinate map `φ` (Section 3's `unaryIFn`), over every larger base.
* `shearI`, `valAt_shearI`: the block shear `F ↦ ((x, z) ↦ F(x + z, z))` on `VFⁿ × VFⁿ`.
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

section Unary

variable {T : Setting M} {n : ℕ}

theorem unaryPt_mem_base {U : Setting M} (i j : Fin n) {c e : VF M} (hcU : c.val ∈ (U.C.base : Set M))
    (heU : e.val ∈ (U.C.base : Set M)) (x : Fin n → VF M) (hx : ∀ l, (x l).val ∈ (U.C.base : Set M)) :
    ∀ l, (Bounded.unaryPt i j c e x l).val ∈ (U.C.base : Set M) := by
  intro l
  simp only [Bounded.unaryPt]
  by_cases hl : l = i
  · subst hl
    rw [Function.update_self]
    exact FourierSection2.Bounded.vf_mul_mem (base_inv hcU)
      (sub_mem_base' (hx l) (FourierSection2.Bounded.vf_mul_mem heU (hx j)))
  · rw [Function.update_of_ne hl]; exact hx l

/-- **The values of `f ∘ φ`**, `φ : x ↦ x[i := c⁻¹(xᵢ - e xⱼ)]` (Section 3's `unaryIFn`), over every larger base. -/
theorem valAt_unaryIFn {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (i j : Fin n) (hij : j ≠ i) (c e : VF M)
    (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (f : IFn T n)
    (x : Fin n → VF M) (hx : ∀ l, (x l).val ∈ (U.C.base : Set M))
    (hx' : ∀ l, (Bounded.unaryPt i j c e x l).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc h (unaryIFn T n i j hij c e hc0 hcT heT f)) x hx = valAt (ifnBc h f) (Bounded.unaryPt i j c e x) hx' := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  show valAt (Submodule.Quotient.mk (irepBc h ⟨unaryX T i j hij c e hc0 hcT heT F.1,
    firstInv_unaryX i j hij c e hc0 hcT heT F.2⟩)) x hx = valAt (Submodule.Quotient.mk (irepBc h F)) _ hx'
  rw [valAt, valAt, valueKCC_mk, valueKCC_mk]
  unfold kccAt
  rw [kccBc_mk, kccBc_mk]
  congr 1
  refine Subtype.ext (Setting.Fun.ext fun d => ?_)
  set y := Bounded.unaryPt i j c e x with hy
  show Setting.Fun.value U (funBc _ U _ (lastSlice U (funBc T U h (unaryX T i j hij c e hc0 hcT heT F.1)) x)) d =
    Setting.Fun.value U (funBc _ U _ (lastSlice U (funBc T U h F.1) y)) d
  rw [funBc_value, funBc_value]
  have e1 := lastSlice_value (funBc T U h (unaryX T i j hij c e hc0 hcT heT F.1)) x d
  have e2 := unaryX_value i j hij c e hc0 hcT heT F.1 d x
  have e3 := lastSlice_value (funBc T U h F.1) y d
  set Y := Bounded.adjoinPt (U.C.base : Set M) d with hY
  have hBY : (U.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt (S := (U.C.base : Set M)) d i)
  have hxY : ∀ i, (x i).val ∈ cl Y := fun i => hBY (hx i)
  have hyY : ∀ i, (y i).val ∈ cl Y := fun i => hBY (hx' i)
  have hP1 : Bounded.adjoinPt ((ext0 U x).C.base : Set M) d ⊆ cl Y :=
    fun c hc => subset_cl Y (adjoinPt_mono (ext0_le_self x hx) d hc)
  have hP2 : Bounded.adjoinPt (U.C.base : Set M) (Fin.append d x) ⊆ cl Y :=
    adjoinPt_sub_cl hBY _ (append_closure hd hxY)
  have hP3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x) ⊆ cl Y :=
    adjoinPt_sub_cl (h.trans hBY) _ (append_closure hd hxY)
  have hP4 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d y) ⊆ cl Y :=
    adjoinPt_sub_cl (h.trans hBY) _ (append_closure hd hyY)
  have hP5 : Bounded.adjoinPt (U.C.base : Set M) (Fin.append d y) ⊆ cl Y :=
    adjoinPt_sub_cl hBY _ (append_closure hd hyY)
  have hP6 : Bounded.adjoinPt ((ext0 U y).C.base : Set M) d ⊆ cl Y :=
    fun c hc => subset_cl Y (adjoinPt_mono (ext0_le_self y hx') d hc)
  have hagr : Agr U.hc (Setting.Fun.value _ (lastSlice U (funBc T U h (unaryX T i j hij c e hc0 hcT heT F.1)) x) d)
      (Setting.Fun.value _ (lastSlice U (funBc T U h F.1) y) d) := by
    refine agr_via Y hP1 hP6 (fun c hc => Or.inl (adjoinPt_mono (base_subset_ext0 U x) d hc)) ?_
    rw [e1.bc_eq hP1 hP2, funBc_value, baseChangeKRC_baseChangeKRC, e2.bc_eq hP3 hP4, e3.bc_eq hP6 hP5, funBc_value,
      baseChangeKRC_baseChangeKRC]
  exact hagr.bc_eq _ _

end Unary

/-! ### The block shear and the function `f†` -/

section Dagger

variable {T : Setting M} {n : ℕ}

theorem add_mem_base' {U : Setting M} {c d : VF M} (hc : c.val ∈ (U.C.base : Set M)) (hd : d.val ∈ (U.C.base : Set M)) :
    (c + d).val ∈ (U.C.base : Set M) := ec_add_mem U c d hc hd

variable (T) in
/-- The composite of the shears `xₖ ↦ xₖ + zₖ` (`k ∈ l`) on `VFⁿ × VFⁿ` (points `(x, z)`). -/
def shearI : List (Fin n) → IFn T (n + n) → IFn T (n + n)
  | [], F => F
  | k :: l, F => unaryIFn T (n + n) (Fin.castAdd n k) (Fin.natAdd n k) (blk_ne k k) 1 (-1) one_ne_zero
      T.one_mem_base T.neg_one_mem_base (shearI l F)

theorem ptL_mem {U : Setting M} (l : List (Fin n)) (y : Fin (n + n) → VF M)
    (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)) :
    ∀ i, (ptL (fun k : Fin n => k) (1 : VF M) (-1) l y i).val ∈ (U.C.base : Set M) := by
  induction l generalizing y with
  | nil => exact hy
  | cons k l ih => exact ih _ (unaryPt_mem_base _ _ U.one_mem_base U.neg_one_mem_base y hy)

theorem valAt_shearI {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (l : List (Fin n)) (F : IFn T (n + n))
    (y : Fin (n + n) → VF M) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc h (shearI T l F)) y hy =
      valAt (ifnBc h F) (ptL (fun k : Fin n => k) (1 : VF M) (-1) l y) (ptL_mem l y hy) := by
  induction l generalizing y with
  | nil => rfl
  | cons k l ih =>
    show valAt (ifnBc h (unaryIFn T (n + n) _ _ _ 1 (-1) _ _ _ (shearI T l F))) y hy = _
    rw [valAt_unaryIFn h _ _ _ 1 (-1) _ _ _ _ y hy (unaryPt_mem_base _ _ U.one_mem_base U.neg_one_mem_base y hy), ih]
    rfl

theorem ptL_add (x z : Fin n → VF M) :
    ptL (fun k : Fin n => k) (1 : VF M) (-1) (List.finRange n) (Fin.append x z) = Fin.append (x + z) z := by
  rw [ptL_append _ _ _ _ (List.nodup_finRange n)]
  congr 1
  funext i
  simp

variable (T) in
/-- **The function `f†`, cut to `𝔠(0, α)` in the first variable**: `(x₁, x₂) ↦ φ(x₁) f(x₁ + x₂)` (with `φ = 𝟙_{𝔠(0,α)}`
in Definition 5.17). -/
def dagIFn (f φ : IFn T n) : IFn T (n + n) :=
  permIFn T (n + n) (swapPerm n) (shearI T (List.finRange n) (tensorIFn T n n f φ))

theorem valAt_dagIFn {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (f φ : IFn T n) (x₁ x₂ : Fin n → VF M)
    (hx₁ : ∀ i, (x₁ i).val ∈ (U.C.base : Set M)) (hx₂ : ∀ i, (x₂ i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc h (dagIFn T f φ)) (Fin.append x₁ x₂) (append_mem_base hx₁ hx₂) =
      valAt (ifnBc h φ) x₁ hx₁ * valAt (ifnBc h f) (x₁ + x₂) (fun i => add_mem_base' (hx₁ i) (hx₂ i)) := by
  have hs21 : ∀ i, ((x₂ + x₁) i).val ∈ (U.C.base : Set M) := fun i => add_mem_base' (hx₂ i) (hx₁ i)
  rw [dagIFn, valAt_permIFn h, valAt_congr_pt _ (append_comp_swap x₁ x₂) _ (append_mem_base hx₂ hx₁), valAt_shearI h,
    valAt_congr_pt _ (ptL_add x₂ x₁) _ (append_mem_base hs21 hx₁), ifnBc_tensorIFn, valAt_tensorIFn _ _ _ _ hs21 hx₁,
    mul_comm, valAt_congr_pt _ (add_comm x₂ x₁) hs21 (fun i => add_mem_base' (hx₁ i) (hx₂ i))]

theorem valAt_dagIFn' {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (f φ : IFn T n) (x₁ x₂ : Fin n → VF M)
    (hz : ∀ k, (Fin.append x₁ x₂ k).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc h (dagIFn T f φ)) (Fin.append x₁ x₂) hz =
      valAt (ifnBc h φ) x₁ (append_mem_left hz) * valAt (ifnBc h f) (x₁ + x₂)
        (fun i => add_mem_base' (append_mem_left hz i) (append_mem_right hz i)) :=
  valAt_dagIFn h f φ x₁ x₂ (append_mem_left hz) (append_mem_right hz)

/-- **Fubini for `f†`**: `∫∫ φ(x₁) f(x₁ + x₂) k₁(x₁) k₂(x₂) = ∫ f ((φ k₁) * k₂)`. -/
theorem integral_dag_tensor (f φ k₁ k₂ : IFn T n) :
    integralIFn T (n + n) (mulIFn T (n + n) (dagIFn T f φ) (tensorIFn T n n k₁ k₂)) =
      integralIFn T n (mulIFn T n f (convIFn T n (mulIFn T n φ k₁) k₂)) := by
  have hin : innerIFn T n n (mulIFn T (n + n) (dagIFn T f φ) (tensorIFn T n n k₁ k₂)) =
      mulIFn T n (mulIFn T n φ k₁) (convIFn T n (reflIFn T n k₂) f) := by
    obtain ⟨F, hF⟩ := Submodule.Quotient.mk_surjective _ (mulIFn T (n + n) (dagIFn T f φ) (tensorIFn T n n k₁ k₂))
    refine ifn_ext_valAt fun x => ?_
    have h₀ := base_subset_ext0 T x
    have hx := coord_mem_ext0 (S := T) x
    have hR := reduce_extendVF_le T (ext0 T x) x h₀ hx
    rw [← hF, valAt_innerIFn h₀ F x hx, ifnBc_mulIFn, valAt_mulIFn, ifnBc_convIFn, valAt_convIFn, ifnBc_reflIFn,
      reflIFn_reflIFn]
    have hfib : ifnBc hR (fibreIFn F x) = valAt (ifnBc h₀ (mulIFn T n φ k₁)) x hx •
        mulIFn _ n (ifnBc h₀ k₂) (translateIFn _ n (-x) (neg_mem_base' hx) (ifnBc h₀ f)) := by
      refine ifn_ext_valAt fun y => ?_
      have h₁ := base_subset_ext0 (ext0 T x) y
      have hy := coord_mem_ext0 (S := ext0 T x) y
      have hx' : ∀ i, (x i).val ∈ ((ext0 (ext0 T x) y).C.base : Set M) := fun i => h₁ (hx i)
      have hxy : ∀ i, ((x + y) i).val ∈ ((ext0 (ext0 T x) y).C.base : Set M) := fun i => add_mem_base' (hx' i) (hy i)
      have L : valAt (ifnBc h₁ (ifnBc hR (fibreIFn F x))) y hy =
          valAt (ifnBc (h₀.trans h₁) φ) x hx' * valAt (ifnBc (h₀.trans h₁) f) (x + y) hxy *
            (valAt (ifnBc (h₀.trans h₁) k₁) x hx' * valAt (ifnBc (h₀.trans h₁) k₂) y hy) := by
        rw [ifnBc_ifnBc, valAt_fibreIFn F x (hR.trans h₁) y hy, hF, ifnBc_mulIFn, valAt_mulIFn,
          valAt_dagIFn _ f φ x y hx' hy, ifnBc_tensorIFn, valAt_tensorIFn _ _ x y hx' hy]
      have R : valAt (ifnBc h₁ (valAt (ifnBc h₀ (mulIFn T n φ k₁)) x hx •
            mulIFn _ n (ifnBc h₀ k₂) (translateIFn _ n (-x) (neg_mem_base' hx) (ifnBc h₀ f)))) y hy =
          valAt (ifnBc (h₀.trans h₁) φ) x hx' * valAt (ifnBc (h₀.trans h₁) k₁) x hx' *
            (valAt (ifnBc (h₀.trans h₁) k₂) y hy * valAt (ifnBc (h₀.trans h₁) f) (x + y) hxy) := by
        rw [ifnBc_kccSmul, valAt_kccSmul, ← valAt_ifnBc h₁ _ x hx, ifnBc_ifnBc, ifnBc_mulIFn, valAt_mulIFn,
          ifnBc_mulIFn, valAt_mulIFn, ifnBc_ifnBc, valAt_translateIFn h₁, ifnBc_ifnBc,
          valAt_congr_pt _ (show y - -x = x + y by funext i; simp [add_comm]) _ hxy]
      rw [L, R]
      ring
    rw [hfib, integralIFn_smul]
  rw [← integralIFn_inner, hin, convIFn_comm (reflIFn T n k₂) f, integral_mul_conv, reflIFn_reflIFn, mulIFn_comm]

end Dagger

/-! ### The functional of the convolution (Definition 5.17) -/

section ConvFunct

variable {T : Setting M} {n : ℕ}

theorem v_maxPt (a b : VF M) : Valued.v (maxPt a b) = max (Valued.v a) (Valued.v b) := by
  unfold maxPt
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_lt (not_le.mp h))).symm

theorem supp_dagIFn (f : IFn T n) (e γ : VF M) (hγ : γ ≠ 0) (hγT : γ.val ∈ (T.C.base : Set M))
    (hs : ∀ x, ¬ InBox e x → valueKCC f x = 0) :
    ∀ z, ¬ InBox (maxPt γ e) z → valueKCC (dagIFn T f (cBox T γ hγ hγT)) z = 0 := by
  intro z hz
  obtain ⟨x₁, x₂, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  have h₀ := base_subset_ext0 T (Fin.append x₁ x₂)
  have hz' := coord_mem_ext0 (S := T) (Fin.append x₁ x₂)
  have h1 := append_mem_left hz'
  have h2 := append_mem_right hz'
  rw [valueKCC_eq_valAt, valAt_dagIFn' h₀ f _ x₁ x₂ hz', ifnBc_cBox]
  by_cases hγx : InBox γ x₁
  · by_cases hex : InBox e (x₁ + x₂)
    · exfalso
      apply hz
      rw [inBox_append_iff]
      refine ⟨fun i => (hγx i).trans (le_maxPt_left γ e), fun i => ?_⟩
      have e1 : x₂ i = (x₁ + x₂) i - x₁ i := by simp
      rw [e1]
      refine (Valuation.map_sub _ _ _).trans (max_le ((hex i).trans (le_maxPt_right γ e))
        ((hγx i).trans (le_maxPt_left γ e)))
    · rw [valAt_ifnBc_of_zero h₀ (hs _ hex), mul_zero]
  · rw [show valAt (cBox _ γ hγ (h₀ hγT)) x₁ h1 = 0 by rw [valAt, valueKCC_cBox_not_mem _ _ _ _ hγx, map_zero], zero_mul]

theorem constAt_dagIFn {r : VF M} {f φ : IFn T n} (hf : ConstAt r f) (hφ : ConstAt r φ) : ConstAt r (dagIFn T f φ) := by
  intro U hTU z z' hz hz' hzz
  obtain ⟨x₁, x₂, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  obtain ⟨y₁, y₂, rfl⟩ : ∃ x y, Fin.append x y = z' := ⟨_, _, append_split z'⟩
  have d₁ : ∀ i, Valued.v (x₁ i - y₁ i) < Valued.v r := fun i => by
    simpa only [Fin.append_left] using hzz (Fin.castAdd n i)
  have d₂ : ∀ i, Valued.v (x₂ i - y₂ i) < Valued.v r := fun i => by
    simpa only [Fin.append_right] using hzz (Fin.natAdd n i)
  rw [valAt_dagIFn' hTU f φ x₁ x₂ hz, valAt_dagIFn' hTU f φ y₁ y₂ hz',
    hφ U hTU x₁ y₁ (append_mem_left hz) (append_mem_left hz') d₁,
    hf U hTU (x₁ + x₂) (y₁ + y₂) _ _ (fun i => by
      have e1 : (x₁ + x₂) i - (y₁ + y₂) i = (x₁ i - y₁ i) + (x₂ i - y₂ i) := by simp; ring
      rw [e1]; exact Valuation.map_add_lt _ (d₁ i) (d₂ i))]

/-- Members `𝔡_{r,E}`, `𝔡_{r,E'}` with `|E| = |E'|` are equal. -/
theorem Dist.fam_congr {S : Setting M} (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (r E E' : VF M) (hr : r ≠ 0) (hE : E ≠ 0) (hE' : E' ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (hET : E.val ∈ (T.C.base : Set M)) (hE'T : E'.val ∈ (T.C.base : Set M)) (h : Valued.v E = Valued.v E') :
    ifnBc (sce_le hST hrT hET) (D.fam r E hr hE) = ifnBc (sce_le hST hrT hE'T) (D.fam r E' hr hE') := by
  refine ifn_ext_valAt fun x => ?_
  have h₀ := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  rw [ifnBc_ifnBc, ifnBc_ifnBc]
  by_cases hxE : InBox E x
  · have hxE' : InBox E' x := fun i => (hxE i).trans h.le
    exact D.compat _ (hST.trans h₀) r r E E' hr hr hE hE' (h₀ hrT) (h₀ hrT) (h₀ hET) (h₀ hE'T) rfl x hx hxE hxE'
  · have hxE' : ¬ InBox E' x := fun h' => hxE fun i => (h' i).trans h.ge
    rw [valAt_ifnBc_of_zero _ (D.vanish r E hr hE x hxE), valAt_ifnBc_of_zero _ (D.vanish r E' hr hE' x hxE')]

/-- For `𝔡` supported in `|x| ≤ |γ|` and `|r| ≤ |γ| ≤ |E|`: `𝟙_{|x| ≤ |γ|} 𝔡_{r,E} = 𝔡_{r,γ}`. -/
theorem Dist.cBox_mul_fam {S : Setting M} (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (r E γ : VF M) (hr : r ≠ 0) (hE : E ≠ 0) (hγ : γ ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (hET : E.val ∈ (T.C.base : Set M)) (hγT : γ.val ∈ (T.C.base : Set M)) (hγE : Valued.v γ ≤ Valued.v E) :
    mulIFn T n (cBox T γ hγ hγT) (ifnBc (sce_le hST hrT hET) (D.fam r E hr hE)) =
      ifnBc (sce_le hST hrT hγT) (D.fam r γ hr hγ) := by
  refine ifn_ext_valAt fun x => ?_
  have h₀ := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  rw [ifnBc_mulIFn, valAt_mulIFn, ifnBc_cBox, ifnBc_ifnBc, ifnBc_ifnBc]
  by_cases hxγ : InBox γ x
  · rw [valAt_cBox_mem _ _ _ _ _ hxγ, one_mul]
    exact D.compat _ (hST.trans h₀) r r E γ hr hr hE hγ (h₀ hrT) (h₀ hrT) (h₀ hET) (h₀ hγT) rfl x hx
      (fun i => (hxγ i).trans hγE) hxγ
  · rw [show valAt (cBox _ γ hγ (h₀ hγT)) x hx = 0 by rw [valAt, valueKCC_cBox_not_mem _ _ _ _ hxγ, map_zero], zero_mul,
      valAt_ifnBc_of_zero _ (D.vanish r γ hr hγ x hxγ)]

theorem mulIFn_kccSmul_right' (c : KCC T) (f g : IFn T n) : mulIFn T n f (c • g) = c • mulIFn T n f g := by
  rw [mulIFn_comm, mulIFn_kccSmul_left, mulIFn_comm]

end ConvFunct

/-- **Definition 5.17: the functional of the convolution.** For `𝔡₁` supported in the box `|x| ≤ |γ|`,
`(𝔡₁ * 𝔡₂)(f) = (𝔡₁ ⊗ 𝔡₂)(f†)` with `f†(x₁, x₂) = 𝟙_{|x₁| ≤ |γ|} f(x₁ + x₂)`; by Definition 5.5 for `𝔡₁ ⊗ 𝔡₂`, this is
`∫ f(x₁ + x₂) 𝐨^{-2n}_β (𝔡₁ ⊗ 𝔡₂)(x₁, x₂, β)` over `𝔠(0, γ) × VFⁿ`. -/
theorem convDist_funct {S : Setting M} {n : ℕ} (D₁ D₂ : Dist S n) {γ : VF M} (hγ : γ ≠ 0)
    (hγS : γ.val ∈ (S.C.base : Set M)) (hD₁ : D₁.VanishOff γ) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (f : IFn T n) :
    (convDist D₁ D₂ hγ hγS hD₁).funct T hST f =
      (tensorDist D₁ D₂).funct T hST (dagIFn T f (cBox T γ hγ (hST hγS))) := by
  obtain ⟨sf⟩ := exists_sdata f
  have hγT := hST hγS
  have hr0 : minPt sf.r γ ≠ 0 := minPt_ne_zero sf.hr0 hγ
  have hrT : (minPt sf.r γ).val ∈ (T.C.base : Set M) := minPt_mem sf.hr hγT
  have hrγ : Valued.v (minPt sf.r γ) ≤ Valued.v γ := minPt_le_right _ _
  have hcf : ConstAt (minPt sf.r γ) f := sf.const.mono (minPt_le_left _ _)
  have hs := Dist.suppIn_box sf.supp
  have hE0 : maxPt γ sf.e₁ ≠ 0 := maxPt_ne_zero hγ sf.he₁0
  have hET : (maxPt γ sf.e₁).val ∈ (T.C.base : Set M) := maxPt_mem hγT sf.he₁
  rw [convDist, Pieces.funct_toDist _ T hST f _ sf.e₁ hr0 sf.he₁0 hrT sf.he₁ hs hcf,
    show (convPieces D₁ D₂ hγ hγS hD₁).piece = convPiece D₁ D₂ hγ hγS from rfl,
    ifnBc_convPiece D₁ D₂ hγ hγS T hST _ sf.e₁ hr0 sf.he₁0 hrT sf.he₁,
    tensorDist, Pieces.funct_toDist _ T hST _ _ (maxPt γ sf.e₁) hr0 hE0 hrT hET (supp_dagIFn f sf.e₁ γ hγ hγT hs)
      (constAt_dagIFn hcf (constAt_cBox γ _ hγ hγT hrγ)),
    show (tensorPieces D₁ D₂).piece = tensorPiece D₁ D₂ from rfl,
    ifnBc_tensorPiece D₁ D₂ T hST _ (maxPt γ sf.e₁) hr0 hE0 hrT hET, integral_dag_tensor,
    mulIFn_kccSmul_right', D₁.cBox_mul_fam T hST _ (maxPt (minPt sf.r γ) (maxPt γ sf.e₁)) γ hr0
      (maxPt_ne_zero hr0 hE0) hγ hrT (maxPt_mem hrT hET) hγT ((le_maxPt_left γ sf.e₁).trans (le_maxPt_right _ _)),
    D₁.fam_congr T hST _ (maxPt (minPt sf.r γ) γ) γ hr0 (maxPt_ne_zero hr0 hγ) hγ hrT (maxPt_mem hrT hγT) hγT
      (by rw [v_maxPt, max_eq_right hrγ]),
    D₂.fam_congr T hST _ (bigBox (minPt sf.r γ) sf.e₁ γ) (maxPt (minPt sf.r γ) (maxPt γ sf.e₁)) hr0
      (maxPt_ne_zero (maxPt_ne_zero hr0 sf.he₁0) hγ) (maxPt_ne_zero hr0 hE0) hrT (maxPt_mem (maxPt_mem hrT sf.he₁) hγT)
      (maxPt_mem hrT hET) (by simp only [bigBox, v_maxPt]; ac_rfl)]

/-- **Definition 5.17 with a radius in `Γ(S)`**: for `𝔡₁` of bounded support, supported in the box `|x| ≤ |γ|`,
`(𝔡₁ * 𝔡₂)(f) = (𝔡₁ ⊗ 𝔡₂)(f†)`, `f†(x₁, x₂) = 𝟙_{|x₁| ≤ |γ|} f(x₁ + x₂)`. -/
theorem Dist.conv_funct {S : Setting M} [S.FieldGenerated] {n : ℕ} (D₁ D₂ : Dist S n) (hD : D₁.HasBoundedSupport)
    {γ : VF M} (hγ : γ ≠ 0) (hγS : γ.val ∈ (S.C.base : Set M)) (hV : D₁.VanishOff γ) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) :
    (Dist.conv D₁ D₂ hD).funct T hST f = (tensorDist D₁ D₂).funct T hST (dagIFn T f (cBox T γ hγ (hST hγS))) := by
  rw [Dist.conv_eq D₁ D₂ hD hγ hγS hV, convDist_funct]

/-! ### The symmetric case: `𝔡₂` of bounded support -/

section Symmetric

variable {T : Setting M} {n : ℕ}

theorem permIFn_mulIFn (σ : Equiv.Perm (Fin n)) (f g : IFn T n) :
    permIFn T n σ (mulIFn T n f g) = mulIFn T n (permIFn T n σ f) (permIFn T n σ g) := by
  refine ifn_ext_valAt fun x => ?_
  rw [valAt_permIFn, ifnBc_mulIFn, valAt_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_permIFn, valAt_permIFn]

theorem permIFn_swap_tensor (k₁ k₂ : IFn T n) :
    permIFn T (n + n) (swapPerm n) (tensorIFn T n n k₁ k₂) = tensorIFn T n n k₂ k₁ := by
  refine ifn_ext_valAt fun z => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  have hz := coord_mem_ext0 (S := T) (Fin.append x y)
  rw [valAt_permIFn, valAt_congr_pt _ (append_comp_swap x y) _ (append_mem_base (append_mem_right hz) (append_mem_left hz)),
    ifnBc_tensorIFn, ifnBc_tensorIFn, valAt_tensorIFn _ _ y x (append_mem_right hz) (append_mem_left hz),
    valAt_tensorIFn _ _ x y (append_mem_left hz) (append_mem_right hz), mul_comm]

theorem swapPerm_swapPerm (i : Fin (n + n)) : swapPerm n (swapPerm n i) = i := (swapPerm n).apply_symm_apply i

theorem permIFn_swap_constAt {r : VF M} {F : IFn T (n + n)} (hF : ConstAt r F) :
    ConstAt r (permIFn T (n + n) (swapPerm n) F) := fun U hTU z z' hz hz' hzz => by
  rw [valAt_permIFn, valAt_permIFn]
  exact hF U hTU _ _ _ _ (fun i => hzz _)

theorem permIFn_swap_supp {e : VF M} {F : IFn T (n + n)} (hF : ∀ z, ¬ InBox e z → valueKCC F z = 0) :
    ∀ z, ¬ InBox e z → valueKCC (permIFn T (n + n) (swapPerm n) F) z = 0 := fun z hz => by
  rw [valueKCC_eq_valAt, valAt_permIFn]
  refine valAt_ifnBc_of_zero _ (hF _ fun h => hz fun i => ?_) _
  have := h (swapPerm n i)
  simpa only [Function.comp_apply, swapPerm_swapPerm] using this

/-- **The tensor product in the other order**: `(𝔡₂ ⊗ 𝔡₁)(F) = (𝔡₁ ⊗ 𝔡₂)(F ∘ swap)`. -/
theorem tensorDist_funct_swap {S : Setting M} (D₁ D₂ : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (F : IFn T (n + n)) :
    (tensorDist D₂ D₁).funct T hST F = (tensorDist D₁ D₂).funct T hST (permIFn T (n + n) (swapPerm n) F) := by
  obtain ⟨sd⟩ := exists_sdata F
  have hs := Dist.suppIn_box sd.supp
  rw [tensorDist, tensorDist, Pieces.funct_toDist _ T hST F sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁ hs sd.const,
    Pieces.funct_toDist _ T hST _ sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁ (permIFn_swap_supp hs)
      (permIFn_swap_constAt sd.const),
    show (tensorPieces D₂ D₁).piece = tensorPiece D₂ D₁ from rfl, show (tensorPieces D₁ D₂).piece = tensorPiece D₁ D₂ from rfl,
    ifnBc_tensorPiece D₂ D₁ T hST sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁,
    ifnBc_tensorPiece D₁ D₂ T hST sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁, ← permIFn_swap_tensor (_ • ifnBc _ (D₂.fam _ _ _ _)), ← permIFn_mulIFn,
    integralIFn_perm]

end Symmetric

/-- **The Fourier transform is injective on distributions** (Theorem 5.10 and the inversion formula). -/
theorem fourierDist_injective {S : Setting M} {n : ℕ} {D D' : Dist S n} (h : fourierDist D = fourierDist D') :
    D = D' := Dist.ext_funct fun T hST g => by
  have := congrArg (fun E : Dist S n => E.funct T hST (fourierIFn T n (reflIFn T n g))) h
  simpa only [funct_fourierDist, fourier_inversion, reflIFn_reflIFn] using this

/-- **The product of two regular distributions is commutative** (Definition 5.15: `𝔡𝔡' = 𝔡'𝔡`). -/
theorem Dist.mul_comm_of_isFn {S : Setting M} {n : ℕ} (D D' : Dist S n) (hD : D.IsFn) (hD' : D'.IsFn) :
    D.mul D' hD = D'.mul D hD' := by
  obtain ⟨h, hh⟩ := hD
  obtain ⟨h', hh'⟩ := hD'
  rw [Dist.mul_eq _ _ h hh, Dist.mul_eq _ _ h' hh']
  refine Dist.ext_funct fun T hST f => ?_
  obtain ⟨sd⟩ := exists_sdata f
  have hs := Dist.suppIn_box sd.supp
  rw [AlmostInt.funct_prod _ _ T hST f sd.e₁ sd.he₁0 sd.he₁ hs, AlmostInt.funct_prod _ _ T hST f sd.e₁ sd.he₁0 sd.he₁ hs,
    hh', AlmostInt.funct_dist _ T hST _ sd.e₁ sd.he₁0 sd.he₁ (supp_mul_left _ hs), hh,
    AlmostInt.funct_dist _ T hST _ sd.e₁ sd.he₁0 sd.he₁ (supp_mul_left _ hs), mulIFn_assoc, mulIFn_assoc,
    mulIFn_comm (h.on T hST sd.e₁ sd.he₁0 sd.he₁)]

/-- **Convolution is commutative** when both distributions have bounded support. -/
theorem Dist.conv_comm {S : Setting M} [S.FieldGenerated] {n : ℕ} (D₁ D₂ : Dist S n) (h₁ : D₁.HasBoundedSupport)
    (h₂ : D₂.HasBoundedSupport) : Dist.conv D₁ D₂ h₁ = Dist.conv D₂ D₁ h₂ :=
  fourierDist_injective (by
    rw [Dist.theorem_5_19, Dist.theorem_5_19, Dist.mul_comm_of_isFn])

/-- **Definition 5.17 when `𝔡₂` has bounded support**: `𝔡₁ * 𝔡₂` is the convolution built from `𝔡₂`. -/
noncomputable def Dist.convR {S : Setting M} [S.FieldGenerated] {n : ℕ} (D₁ D₂ : Dist S n)
    (hD : D₂.HasBoundedSupport) : Dist S n :=
  Dist.conv D₂ D₁ hD

/-- When both have bounded support, the two definitions agree. -/
theorem Dist.convR_eq_conv {S : Setting M} [S.FieldGenerated] {n : ℕ} (D₁ D₂ : Dist S n) (h₁ : D₁.HasBoundedSupport)
    (h₂ : D₂.HasBoundedSupport) : Dist.convR D₁ D₂ h₂ = Dist.conv D₁ D₂ h₁ :=
  (Dist.conv_comm D₁ D₂ h₁ h₂).symm

/-- **Definition 5.17, the functional, when `𝔡₂` has bounded support** (supported in `|x| ≤ |γ|`):
`(𝔡₁ * 𝔡₂)(f) = (𝔡₁ ⊗ 𝔡₂)(f†)` with `f†(x₁, x₂) = f(x₁ + x₂) 𝟙_{|x₂| ≤ |γ|}` (`permIFn` by the block swap of the
function `dagIFn`, whose values are `valAt_dagIFn`). -/
theorem Dist.convR_funct {S : Setting M} [S.FieldGenerated] {n : ℕ} (D₁ D₂ : Dist S n) (hD : D₂.HasBoundedSupport)
    {γ : VF M} (hγ : γ ≠ 0) (hγS : γ.val ∈ (S.C.base : Set M)) (hV : D₂.VanishOff γ) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) :
    (Dist.convR D₁ D₂ hD).funct T hST f =
      (tensorDist D₁ D₂).funct T hST (permIFn T (n + n) (swapPerm n) (dagIFn T f (cBox T γ hγ (hST hγS)))) := by
  rw [Dist.convR, Dist.conv_funct D₂ D₁ hD hγ hγS hV, tensorDist_funct_swap]

/-- **Theorem 5.19 when `𝔡₂` has bounded support**: `𝓕(𝔡₁ * 𝔡₂) = 𝔡̂₁ 𝔡̂₂`, the product being defined since `𝔡̂₂` is
regular (Lemma 5.14; Definition 5.15: `𝔡̂₁ 𝔡̂₂ = 𝔡̂₂ 𝔡̂₁`). -/
theorem Dist.theorem_5_19_right {S : Setting M} [S.FieldGenerated] {n : ℕ} (D₁ D₂ : Dist S n)
    (hD : D₂.HasBoundedSupport) :
    fourierDist (Dist.convR D₁ D₂ hD) = (fourierDist D₂).mul (fourierDist D₁) (Dist.lemma_5_14 D₂ hD) :=
  Dist.theorem_5_19 D₂ D₁ hD

end FourierSection5.Bdd
