import FourierSection4.BoundedKernelSet

/-!
# Section 4 over `KRC^⋄`: the twisted function as a function of `(d, x, b)`

For a representative `F(d, x)` and the kernel `E(y, x, b)` of `BoundedKernelSet`, let
`K(d, x, b) = 𝐪 ∫ F(d - y, x) E(y, x, b) dy` (`kerK`): the normalized convolution in the `Ω`-variable of
`f(x)` with `exp(χ_b(x))`, that is, the representative of `f(x) exp_b(x)` as a function of `(x, b)`.
It is built from the external product `F ⊠ E`, the identification of the two `x` blocks (`pullFun`), the
shear `d ↦ d - y` and a partial integral over `y`.

* **`kerK_value`**: if `F` is `𝔐`-invariant in `d` and `(x, b)` lies in the box, then
  `K(d, x, b) = F(d - Σ xᵢ bᵢ, x)`.
* `kerK_value_out`: outside the box, `K(d, x, b) = 0`.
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

section Indices

variable {n : ℕ}

/-- `((d', x'), (y, x'', b)) ↦ ((d, x, b), y)` with `d' ↦ d`, `x', x'' ↦ x`. -/
def cK (n : ℕ) : Fin ((1 + n) + (1 + (n + n))) → Fin ((1 + (n + n)) + 1) :=
  Fin.addCases (fun j => Fin.castAdd 1 (Fin.addCases (fun _ => Fin.castAdd (n + n) 0)
      (fun i => Fin.natAdd 1 (Fin.castAdd n i)) j))
    (Fin.addCases (fun _ => Fin.natAdd (1 + (n + n)) 0) (fun k => Fin.castAdd 1 (Fin.natAdd 1 k)))

theorem cK_surjective : Function.Surjective (cK n) := by
  intro q
  refine Fin.addCases (fun p => ?_) (fun u => ?_) q
  · refine Fin.addCases (fun j => ?_) (fun k => ?_) p
    · exact ⟨Fin.castAdd (1 + (n + n)) (Fin.castAdd n j), by rw [Subsingleton.elim j 0]; simp [cK]⟩
    · exact ⟨Fin.natAdd (1 + n) (Fin.natAdd 1 k), by simp [cK]⟩
  · exact ⟨Fin.natAdd (1 + n) (Fin.castAdd (n + n) u), by rw [Subsingleton.elim u 0]; simp [cK]⟩

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_cK {α : Type*} (d y : Fin 1 → α) (x b : Fin n → α) :
    Fin.append (Fin.append d (Fin.append x b)) y ∘ cK n =
      Fin.append (Fin.append d x) (Fin.append y (Fin.append x b)) := by
  funext q
  refine Fin.addCases (fun p => ?_) (fun u => ?_) q
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) p
    · rw [Subsingleton.elim j 0]; simp [cK]
    · simp [cK]
  · refine Fin.addCases (fun j => ?_) (fun k => ?_) u
    · rw [Subsingleton.elim j 0]; simp [cK]
    · simp [cK]

/-- The index of `d` in `((d, x, b), y)`. -/
abbrev dQ (n : ℕ) : Fin ((1 + (n + n)) + 1) := Fin.castAdd 1 (Fin.castAdd (n + n) 0)
/-- The index of `y` in `((d, x, b), y)`. -/
abbrev yQ (n : ℕ) : Fin ((1 + (n + n)) + 1) := Fin.natAdd (1 + (n + n)) 0

theorem yQ_ne_dQ : yQ n ≠ dQ n := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
  omega

theorem unaryPt_dQ (d y : Fin 1 → VF M) (x b : Fin n → VF M) :
    Bounded.unaryPt (dQ n) (yQ n) (1 : VF M) 1 (Fin.append (Fin.append d (Fin.append x b)) y) =
      Fin.append (Fin.append (d - y) (Fin.append x b)) y := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · rw [Subsingleton.elim j 0]
      simp only [Bounded.unaryPt, Function.update_self, Fin.append_left, Fin.append_right]
      simp
    · have hne : (Fin.castAdd 1 (Fin.natAdd 1 j) : Fin ((1 + (n + n)) + 1)) ≠ dQ n := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
        omega
      simp only [Bounded.unaryPt]
      rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right]
  · have hne : (Fin.natAdd (1 + (n + n)) l : Fin ((1 + (n + n)) + 1)) ≠ dQ n := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
      omega
    simp only [Bounded.unaryPt]
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

end Indices

section Kernel

variable (S : Setting M) {n : ℕ}

/-- `((d, x, b), y) ↦ F(d, x) E(y, x, b)`. -/
def kerPre (F : S.Fun (1 + n)) (E : S.Fun (1 + (n + n))) : S.Fun ((1 + (n + n)) + 1) :=
  pullFun (cK n) cK_surjective S (prodFun S F E)

/-- `((d, x, b), y) ↦ F(d - y, x) E(y, x, b)`. -/
def kerInt (F : S.Fun (1 + n)) (E : S.Fun (1 + (n + n))) : S.Fun ((1 + (n + n)) + 1) :=
  Setting.Fun.unary S (dQ n) (yQ n) yQ_ne_dQ 1 1 one_ne_zero S.one_mem_base S.one_mem_base (kerPre S F E)

/-- **`K(d, x, b) = 𝐪 ∫ F(d - y, x) E(y, x, b) dy`.** -/
def kerK (F : S.Fun (1 + n)) (E : S.Fun (1 + (n + n))) : S.Fun (1 + (n + n)) :=
  qS S • Setting.Fun.pint S (n := 1 + (n + n)) (m := 1) (kerInt S F E)

variable {S}

theorem kerInt_value (F : S.Fun (1 + n)) (E : S.Fun (1 + (n + n))) (d y : Fin 1 → VF M) (x b : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (kerInt S F E) (Fin.append (Fin.append d (Fin.append x b)) y))
      (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (Fin.append (d - y) x) (Fin.append y (Fin.append x b)))
          (Setting.Fun.value S F (Fin.append (d - y) x)) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (Fin.append (d - y) x) (Fin.append y (Fin.append x b)))
          (Setting.Fun.value S E (Fin.append y (Fin.append x b)))) := by
  have e1 : Agr S.hc (Setting.Fun.value S (kerInt S F E) (Fin.append (Fin.append d (Fin.append x b)) y))
      (Setting.Fun.value S (kerPre S F E) (Bounded.unaryPt (dQ n) (yQ n) (1 : VF M) 1
        (Fin.append (Fin.append d (Fin.append x b)) y))) :=
    Setting.Fun.unary_value (S := S) (dQ n) (yQ n) yQ_ne_dQ 1 1 one_ne_zero S.one_mem_base S.one_mem_base
      (kerPre S F E) (Fin.append (Fin.append d (Fin.append x b)) y)
  rw [unaryPt_dQ] at e1
  have e2 := pullFun_value (cK n) cK_surjective (prodFun S F E) (Fin.append (Fin.append (d - y) (Fin.append x b)) y)
  rw [comp_cK, prodFun_value] at e2
  set q : Fin ((1 + (n + n)) + 1) → VF M := Fin.append (Fin.append d (Fin.append x b)) y with hq
  have hall : ∀ i, (q i).val ∈ cl (Bounded.adjoinPt (S.C.base : Set M) q) :=
    fun i => subset_cl _ (coord_mem_adjoinPt q i)
  have hd : ∀ i, (d i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_left] using hall (Fin.castAdd 1 (Fin.castAdd (n + n) i))
  have hy : ∀ i, (y i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_right] using hall (Fin.natAdd (1 + (n + n)) i)
  have hxb : ∀ i, ((Fin.append x b) i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_left, Fin.append_right] using hall (Fin.castAdd 1 (Fin.natAdd 1 i))
  exact e1.trans e2 (fun c hc => (adjoinPt_definable (Bounded.subset_adjoinPt _ q) _
    (append_closure (append_closure (sub_mem_cl hd hy) hxb) hy) c hc).mono Set.subset_union_left)

theorem mem_mmSet_iff (z : VF M) : z ∈ mmSet ↔ Valued.v z < 1 := by
  show (1 : Gamma M).val < vfValue z ↔ _
  rw [← vfValue_one', vlt_iff, map_one]

variable {e₁ e₂ : VF M} (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0) (he₁ : e₁.val ∈ (S.C.base : Set M))
  (he₂ : e₂.val ∈ (S.C.base : Set M))

theorem dot_mem_ext0 {T : Setting M} {x b : Fin n → VF M} (hx : ∀ i, (x i).val ∈ (T.C.base : Set M))
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) : (∑ i, x i * b i).val ∈ (T.C.base : Set M) :=
  base_closed (vf_sum_mem_closure Finset.univ (fun i => x i * b i) (mem_closure_of_mem T.zero_mem_base)
    (fun i _ => Bounded.vf_mul_mem_closure (mem_closure_of_mem (hx i)) (mem_closure_of_mem (hb i))))

/-- **The kernel on the box**: `K(d, x, b) = F(d - Σ xᵢ bᵢ, x)` for `F` `𝔐`-invariant in `d`. -/
theorem kerK_value (F : S.Fun (1 + n)) (hF : FirstInv S mmSet F) (d : Fin 1 → VF M) (x b : Fin n → VF M)
    (hx : ∀ i, Valued.v (x i) < Valued.v e₁) (hb : ∀ i, Valued.v (b i) < Valued.v e₂) :
    Agr S.hc (Setting.Fun.value S (kerK S F (kernelFun S he₁0 he₂0 he₁ he₂)) (Fin.append d (Fin.append x b)))
      (Setting.Fun.value S F (Fin.append (cst (d 0 - ∑ i, x i * b i)) x)) := by
  set E := kernelFun S he₁0 he₂0 he₁ he₂ with hE
  set p : Fin (1 + (n + n)) → VF M := Fin.append d (Fin.append x b) with hp
  set T := ext0 S p with hT
  have hpT : ∀ i, (p i).val ∈ (T.C.base : Set M) := coord_mem_ext0 (S := S) p
  have hdT : ∀ i, (d i).val ∈ (T.C.base : Set M) := fun i => by
    simpa only [hp, Fin.append_left] using hpT (Fin.castAdd (n + n) i)
  have hxT : ∀ i, (x i).val ∈ (T.C.base : Set M) := fun i => by
    simpa only [hp, Fin.append_left, Fin.append_right] using hpT (Fin.natAdd 1 (Fin.castAdd n i))
  have hbT : ∀ i, (b i).val ∈ (T.C.base : Set M) := fun i => by
    simpa only [hp, Fin.append_right] using hpT (Fin.natAdd 1 (Fin.natAdd n i))
  set w := ∑ i, x i * b i with hw
  have hwT : w.val ∈ (T.C.base : Set M) := dot_mem_ext0 hxT hbT
  have hdwT : (d 0 - w).val ∈ (T.C.base : Set M) :=
    base_closed (vf_sub_mem_closure' (mem_closure_of_mem (hdT 0)) (mem_closure_of_mem hwT))
  have hPT : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst (d 0 - w)) x) ⊆ (T.C.base : Set M) := by
    rintro c (hc | ⟨i, rfl⟩)
    · exact base_subset_ext0 S p hc
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [vfValues, Fin.append_left, cst] using hdwT
      · simpa only [vfValues, Fin.append_right] using hxT j
  set c₀ : KR T := Bounded.baseChangeKRC S.hc G hPT (Setting.Fun.value S F (Fin.append (cst (d 0 - w)) x))
    with hc₀
  have hq : Agr S.hc (toPt S p (qS S)) (qS T) := by
    rw [show qS T = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S p) (qS S) from
      (baseChangeKRC_qD S.hc (base_subset_ext0 S p)).symm]
    exact Agr.scalar _ _ _
  have hqq : qS T * qInvS T = 1 := Bounded.qD_mul_qInvD _ _ _
  have hsl : Setting.Fun.slice S.reduce p (kerInt S F E) = c₀ • ecFun T w hwT := by
    refine slice_eq_of_agr _ _ _ (fun y => ?_)
    have e1 := kerInt_value F E d y x b
    rw [smul_value]
    set Y := Bounded.adjoinPt (T.C.base : Set M) y with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S p).trans hBY
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => hBY (hdT i)
    have hx' : ∀ i, (x i).val ∈ cl Y := fun i => hBY (hxT i)
    have hb' : ∀ i, (b i).val ∈ cl Y := fun i => hBY (hbT i)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt y i)
    have hdy := sub_mem_cl hd hy
    have hA1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d (Fin.append x b)) y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd (append_closure hx' hb')) hy)
    have hA2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (d - y) x) (Fin.append y (Fin.append x b)))
        ⊆ cl Y := adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdy hx') (append_closure hy
          (append_closure hx' hb')))
    have hA3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - y) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdy hx')
    have hA4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append y (Fin.append x b)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hy (append_closure hx' hb'))
    have hA5 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst (d 0 - w)) x) ⊆ cl Y := hPT.trans hBY
    have hA6 : Bounded.adjoinPt (T.C.base : Set M) y ⊆ cl Y := subset_cl Y
    have hA0 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append p y) ⊆ cl Y := by rw [hp]; exact hA1
    refine agr_via Y hA0 hA6 (fun c hc => Or.inr hc) ?_
    rw [e1.bc_eq hA0 hA2]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    have hmemE : Fin.append y (Fin.append x b) ∈ KSet e₁ e₂ ↔ y 0 - w ∈ mmSet := by
      rw [mem_mmSet_iff]
      constructor
      · rintro ⟨h1, -, -⟩
        simpa only [yI, xK, bK, Fin.append_left, Fin.append_right, hw] using h1
      · intro h
        refine ⟨?_, fun i => ?_, fun i => ?_⟩
        · simpa only [yI, xK, bK, Fin.append_left, Fin.append_right, hw] using h
        · simpa only [xK, Fin.append_left, Fin.append_right] using hx i
        · simpa only [bK, Fin.append_right] using hb i
    by_cases hyw : y 0 - w ∈ mmSet
    · rw [kernelFun_value_mem he₁0 he₂0 he₁ he₂ _ (hmemE.mpr hyw), ecFun_value_mem w hwT y hyw, map_one, map_one,
        mul_one, mul_one]
      have hinv := hF (d - y) (cst (d 0 - w)) x (by
        show d 0 - y 0 - (d 0 - w) ∈ mmSet
        rw [show d 0 - y 0 - (d 0 - w) = -(y 0 - w) by ring]
        exact neg_mem_mmSet hyw)
      rw [hinv.bc_eq hA3 hA5, toPt, hc₀, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
    · rw [kernelFun_value_not_mem he₁0 he₂0 he₁ he₂ _ (fun h => hyw (hmemE.mp h)), ecFun_value_not_mem w hwT y hyw,
        map_zero, map_zero, mul_zero, mul_zero]
  have hconv : Agr S.hc (Setting.Fun.value S (Setting.Fun.pint S (n := 1 + (n + n)) (m := 1) (kerInt S F E)) p)
      (c₀ * qInvS T) := by
    refine pint_value_agr _ p _ ?_
    rw [hsl, integral_smul, ecFun_integral]
    exact Agr.refl _
  rw [kerK, smul_value]
  have h := hq.mul hconv
  rw [show qS T * (c₀ * qInvS T) = c₀ by rw [mul_left_comm, hqq, mul_one] ] at h
  exact h.trans (Agr.bc hPT _) (fun c hc => (ext0_definable S p c hc).mono Set.subset_union_left)

/-- **Outside the box the kernel vanishes.** -/
theorem kerK_value_out (F : S.Fun (1 + n)) (d : Fin 1 → VF M) (x b : Fin n → VF M)
    (hout : ¬ ((∀ i, Valued.v (x i) < Valued.v e₁) ∧ ∀ i, Valued.v (b i) < Valued.v e₂)) :
    Setting.Fun.value S (kerK S F (kernelFun S he₁0 he₂0 he₁ he₂)) (Fin.append d (Fin.append x b)) = 0 := by
  set E := kernelFun S he₁0 he₂0 he₁ he₂ with hE
  set p : Fin (1 + (n + n)) → VF M := Fin.append d (Fin.append x b) with hp
  set T := ext0 S p with hT
  have hsl : Setting.Fun.slice S.reduce p (kerInt S F E) = 0 := by
    refine slice_eq_of_agr _ _ _ (fun y => ?_)
    rw [Setting.Fun.value_zero]
    refine (kerInt_value F E d y x b).trans ?_ (fun c hc => ?_)
    · have hnot : Fin.append y (Fin.append x b) ∉ KSet e₁ e₂ := by
        rintro ⟨-, h2, h3⟩
        exact hout ⟨fun i => by simpa only [xK, Fin.append_left, Fin.append_right] using h2 i,
          fun i => by simpa only [bK, Fin.append_right] using h3 i⟩
      rw [kernelFun_value_not_mem he₁0 he₂0 he₁ he₂ _ hnot, map_zero, mul_zero]
      exact Agr.zero
    · set q : Fin ((1 + (n + n)) + 1) → VF M := Fin.append (Fin.append d (Fin.append x b)) y with hq
      have hall : ∀ i, (q i).val ∈ cl (Bounded.adjoinPt (S.C.base : Set M) q) :=
        fun i => subset_cl _ (coord_mem_adjoinPt q i)
      have hd : ∀ i, (d i).val ∈ cl _ := fun i => by
        simpa only [hq, Fin.append_left] using hall (Fin.castAdd 1 (Fin.castAdd (n + n) i))
      have hy : ∀ i, (y i).val ∈ cl _ := fun i => by
        simpa only [hq, Fin.append_right] using hall (Fin.natAdd (1 + (n + n)) i)
      have hx' : ∀ i, (x i).val ∈ cl _ := fun i => by
        simpa only [hq, Fin.append_left, Fin.append_right] using hall (Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd n i)))
      have hb' : ∀ i, (b i).val ∈ cl _ := fun i => by
        simpa only [hq, Fin.append_left, Fin.append_right] using hall (Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd n i)))
      exact (adjoinPt_definable (Bounded.subset_adjoinPt _ q) _ (append_closure (append_closure (sub_mem_cl hd hy) hx')
        (append_closure hy (append_closure hx' hb'))) c hc).mono Set.subset_union_left
  have hconv : Agr S.hc (Setting.Fun.value S (Setting.Fun.pint S (n := 1 + (n + n)) (m := 1) (kerInt S F E)) p)
      (0 : KR T) := by
    refine pint_value_agr _ p _ ?_
    rw [hsl, Setting.Fun.integral_zero]
    exact Agr.refl _
  rw [kerK, smul_value]
  have hq : Agr S.hc (toPt S p (qS S)) (qS T) := by
    rw [show qS T = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S p) (qS S) from
      (baseChangeKRC_qD S.hc (base_subset_ext0 S p)).symm]
    exact Agr.scalar _ _ _
  have h := hq.mul hconv
  rw [mul_zero] at h
  exact (h.trans (Agr.zero (A := (T.C.base : Set M)) (B := Bounded.adjoinPt (S.C.base : Set M) p))
    (fun c hc => (ext0_definable S p c hc).mono Set.subset_union_left)).eq

end Kernel

end FourierSection4.Bdd
