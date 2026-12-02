import FourierSection3.BoundedGammaParam

/-!
# Section 3 over `KRC^⋄`: Lemma 3.2 with parameters in `Γ` and in `RV`, coded by points

The fibres of a definable map `φ` on `VFⁿ` with values in `Γ` or in `RV` are coded by points `c ∈ VF^×`: the fibre
over `v(c)`, respectively over `rv(c)`. A family of fibres is a function `𝔉(d; c, x)` on `VF^{1 + (l + n)}`
(`d` the `Ω`-variable, `c` the coding points), and the hypothesis of the lemma is that the integrals over `x` of
`𝔉(·; c, ·)` and `𝔊(·; c, ·)` agree over `S⁰⟨c⟩`, for every `c`.

* `codeInt 𝔉`: the integral over the coding points, `(d, x) ↦ ∫_c 𝔉(d; c, x)`; `integral_codeInt`.
* **`lemma_3_2_coded`** (any number `l` of parameters): if `∫_c 𝔉 = κ f`, `∫_c 𝔊 = κ g` and the integrals over every
  coded fibre agree, then **`κ ∫ f = κ ∫ g`**. Here `κ` is the volume of the set of the points coding one value.
* One parameter (`l = 1`). `Coded Z F 𝔉`: `𝔉(d; c, x) = 𝐣_{v(c)}⁻¹ F(d, x)` for `(c, x) ∈ Z` and `0` otherwise, the
  family of the restrictions of `F` to the fibres, `Z = {(c, x) : φ(x) is coded by c}`. The factor `𝐣_{v(c)}⁻¹` is a
  unit of `KRC^⋄` over `S⁰⟨c⟩`, so it does not change the hypothesis on the fibre over `c`.
  - **`lemma_3_2_gamma`** (`φ` with values in `Γ`, `φ(x) = v(h)` for a point `h ≠ 0` of `VF(S⁰⟨x⟩)`):
    **`𝐥 ∫ f = 𝐥 ∫ g`**, `𝐥 = 𝐪 - 𝐪⁻¹`; hence `∫ f = ∫ g` after inverting `𝐥` (`lemma_3_2_gamma_localized`) and
    when `𝐥` is not a zero divisor on `KCC^⋄` (`lemma_3_2_gamma_of_regular`).
  - **`lemma_3_2_rv`** (`φ` with values in `RV`, `φ(x) = rv(h)`, fibres over `rv(c)`): **`∫ f = ∫ g`**, with no
    factor: the points coding one value of `RV` form a ball, whose volume is a unit.

The condition `φ(x) ∈ v(VF(S⁰⟨x⟩)^×)` cannot be dropped in the `Γ`-form: see `pointCoded_counterexample`.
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

/-! ### Reindexing the coordinates `x`, between different arities -/

section Swap

variable {S : Setting M} {a b : ℕ}

/-- A bijection of the coordinates `x`, fixing `d`. -/
def liftXE (σ : Fin a ≃ Fin b) : Fin (1 + a) ≃ Fin (1 + b) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 1)) σ).trans finSumFinEquiv)

theorem append_liftXE {α : Type*} (σ : Fin a ≃ Fin b) (d : Fin 1 → α) (y : Fin b → α) :
    Fin.append d y ∘ liftXE σ = Fin.append d (y ∘ σ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [liftXE, Fin.append_left, Fin.append_right]

theorem params_liftXE (σ : Fin a ≃ Fin b) (d : Fin 1 → VF M) (y : Fin b → VF M) :
    ∀ z ∈ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (y ∘ σ)),
      (Bounded.adjoinPt (S.C.base : Set M) (Fin.append d y)).Definable₁ LRV {z} := by
  rw [← append_liftXE]
  exact reindex_params (liftXE σ) _

theorem firstInv_liftXE {W : Set (VF M)} (σ : Fin a ≃ Fin b) {F : S.Fun (1 + a)} (hF : FirstInv S W F) :
    FirstInv S W (reindexFun S (liftXE σ) F) := by
  intro d d' y h
  have e1 := reindexFun_value (liftXE σ) F (Fin.append d y)
  have e2 := reindexFun_value (liftXE σ) F (Fin.append d' y)
  rw [append_liftXE] at e1 e2
  exact (e1.trans (hF d d' (y ∘ σ) h) (fun z hz => (params_liftXE σ d y z hz).mono Set.subset_union_left)).trans
    e2.symm (fun z hz => (params_liftXE σ d' y z hz).mono Set.subset_union_right)

theorem leb_liftXE (σ : Fin a ≃ Fin b) (F : S.Fun (1 + a)) : leb (reindexFun S (liftXE σ) F) = leb F := by
  refine pint_eq_of_slices' _ _ (fun d => ?_)
  have hsl : Setting.Fun.slice (n := 1) (m := b) S.reduce d (reindexFun S (liftXE σ) F) =
      reindexFun (ext0 S d) σ (Setting.Fun.slice (n := 1) (m := a) S.reduce d F) := by
    refine slice_eq_of_agr _ d _ (fun y => ?_)
    have e1 := reindexFun_value (liftXE σ) F (Fin.append d y)
    rw [append_liftXE] at e1
    have e2 := reindexFun_value (S := ext0 S d) σ (Setting.Fun.slice (n := 1) (m := a) S.reduce d F) y
    have e3 := slice_agr (n := 1) (m := a) F d (y ∘ σ)
    refine e1.trans (e3.symm.trans e2.symm (fun z hz => ?_)) (fun z hz => ?_)
    · exact (reindex_params (S := ext0 S d) σ y z hz).mono Set.subset_union_right
    · exact (params_liftXE σ d y z hz).mono Set.subset_union_left
  rw [hsl, reindexFun_integral]

end Swap

/-! ### The integral over the coding points -/

section CodeInt

variable {S : Setting M} {l n : ℕ}

/-- `(d; c, x) ↔ (d; x, c)`. -/
def swapE (l n : ℕ) : Fin (1 + (l + n)) ≃ Fin (1 + (n + l)) := liftXE (finAddFlip : Fin (l + n) ≃ Fin (n + l))

theorem append_swapE {α : Type*} (d : Fin 1 → α) (x : Fin n → α) (c : Fin l → α) :
    Fin.append d (Fin.append x c) ∘ swapE l n = Fin.append d (Fin.append c x) := by
  rw [swapE, append_liftXE, append_finAddFlip']

/-- The family with the coding points last: `(d; x, c) ↦ 𝔉(d; c, x)`. -/
def swapIRep (𝔉 : IRep S (l + n)) : IRep S (n + l) :=
  ⟨reindexFun S (swapE l n) 𝔉.1, firstInv_liftXE _ 𝔉.2⟩

/-- **The integral over the coding points**: `(d, x) ↦ ∫_c 𝔉(d; c, x)`. -/
def codeInt (𝔉 : IRep S (l + n)) : IRep S n := innerIRep S n l (swapIRep 𝔉)

theorem integral_codeInt (𝔉 : IRep S (l + n)) :
    integralIFn S n (Submodule.Quotient.mk (codeInt 𝔉)) = integralIFn S (l + n) (Submodule.Quotient.mk 𝔉) := by
  rw [integralIFn_mk, integralIFn_mk]
  exact congrArg _ (Subtype.ext ((leb_innerFun _).trans (leb_liftXE _ _)))

/-- **Lemma 3.2 for a family coded by points.** Let `𝔉(d; c, x)`, `𝔊(d; c, x)` be the families of the restrictions of
`f`, `g` to the coded fibres, with `∫_c 𝔉 = κ f` and `∫_c 𝔊 = κ g`. If the integrals of `𝔉` and `𝔊` over the fibre of
every `c` agree over `S⁰⟨c⟩`, then `κ ∫ f = κ ∫ g`. -/
theorem lemma_3_2_coded (κ : KR S) (F G : IRep S n) (𝔉 𝔊 : IRep S (l + n))
    (hF : codeInt 𝔉 = κ • F) (hG : codeInt 𝔊 = κ • G)
    (h : ∀ c : Fin l → VF M, integralIFn (ext0 S c) n (fibreIFn 𝔉 c) = integralIFn (ext0 S c) n (fibreIFn 𝔊 c)) :
    κ • integralIFn S n (Submodule.Quotient.mk F) = κ • integralIFn S n (Submodule.Quotient.mk G) := by
  have h1 := lemma_3_2 𝔉 𝔊 h
  rw [← integral_codeInt, ← integral_codeInt, hF, hG, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
    map_smul, map_smul] at h1
  exact h1

/-- If the volume `κ` of the points coding one value is a unit, the integrals agree. -/
theorem lemma_3_2_coded_unit (κ : KR S) (hκ : IsUnit κ) (F G : IRep S n) (𝔉 𝔊 : IRep S (l + n))
    (hF : codeInt 𝔉 = κ • F) (hG : codeInt 𝔊 = κ • G)
    (h : ∀ c : Fin l → VF M, integralIFn (ext0 S c) n (fibreIFn 𝔉 c) = integralIFn (ext0 S c) n (fibreIFn 𝔊 c)) :
    integralIFn S n (Submodule.Quotient.mk F) = integralIFn S n (Submodule.Quotient.mk G) := by
  have h1 := lemma_3_2_coded κ F G 𝔉 𝔊 hF hG h
  obtain ⟨u, hu⟩ := hκ
  have h2 := congrArg (fun z => (↑u⁻¹ : KR S) • z) h1
  simp only [← hu, smul_smul, Units.inv_mul, one_smul] at h2
  exact h2

/-- The function of the coding points at `(d, x)`: `c ↦ 𝔉(d; c, x)`, over `S⁰⟨d, x⟩`. -/
def codeSlice (𝔉 : S.Fun (1 + (l + n))) (d : Fin 1 → VF M) (x : Fin n → VF M) : (ext0 S (Fin.append d x)).Fun l :=
  Setting.Fun.slice (n := 1 + n) (m := l) S.reduce (Fin.append d x)
    (reindexFun S (finCongr (Nat.add_assoc 1 n l).symm) (reindexFun S (swapE l n) 𝔉))

theorem adjoinPt_dxc_sub (d : Fin 1 → VF M) (x : Fin n → VF M) (c : Fin l → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x c)) ⊆
      Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append c x)) := by
  have e : Fin.append d (Fin.append x c) = Fin.append d (Fin.append c x) ∘ (swapE l n).symm := by
    rw [← append_swapE (l := l) d x c]
    funext i
    simp
  rw [e]
  exact adjoinPt_comp_subset _ _

theorem adjoinPt_dcx_sub (d : Fin 1 → VF M) (x : Fin n → VF M) (c : Fin l → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append c x)) ⊆
      Bounded.adjoinPt ((ext0 S (Fin.append d x)).C.base : Set M) c := by
  rintro z (hz | ⟨i, rfl⟩)
  · exact Or.inl (base_subset_ext0 S _ hz)
  · refine Fin.addCases (fun j => ?_) (fun q => Fin.addCases (fun j => ?_) (fun j => ?_) q) i
    · refine Or.inl ?_
      have h := coord_mem_ext0 (S := S) (Fin.append d x) (Fin.castAdd n j)
      simpa [vfValues, Fin.append_left] using h
    · exact Or.inr ⟨j, by simp [vfValues, Fin.append_left, Fin.append_right]⟩
    · refine Or.inl ?_
      have h := coord_mem_ext0 (S := S) (Fin.append d x) (Fin.natAdd 1 j)
      simpa [vfValues, Fin.append_right] using h

theorem codeSlice_agr (𝔉 : S.Fun (1 + (l + n))) (d : Fin 1 → VF M) (x : Fin n → VF M) (c : Fin l → VF M) :
    Agr S.hc (Setting.Fun.value (ext0 S (Fin.append d x)) (codeSlice 𝔉 d x) c)
      (Setting.Fun.value S 𝔉 (Fin.append d (Fin.append c x))) := by
  have e1 := slice_agr (n := 1 + n) (m := l)
    (reindexFun S (finCongr (Nat.add_assoc 1 n l).symm) (reindexFun S (swapE l n) 𝔉)) (Fin.append d x) c
  have e2 := reindexFun_value (finCongr (Nat.add_assoc 1 n l).symm) (reindexFun S (swapE l n) 𝔉)
    (Fin.append (Fin.append d x) c)
  rw [append_assoc_cast'] at e2
  have e3 := reindexFun_value (swapE l n) 𝔉 (Fin.append d (Fin.append x c))
  rw [append_swapE] at e3
  refine e1.trans (e2.trans e3 (fun z hz => ?_)) (fun z hz => ?_)
  · exact Bounded.definable₁_of_mem (Or.inr (adjoinPt_dxc_sub d x c hz))
  · exact Bounded.definable₁_of_mem (Or.inl (S.reduce.adjoinPt_append_subset (Fin.append d x) c hz))

theorem codeInt_agr (𝔉 : IRep S (l + n)) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (codeInt 𝔉).1 (Fin.append d x))
      (Setting.Fun.integral (ext0 S (Fin.append d x)) (codeSlice 𝔉.1 d x)) :=
  pint_agr_slice (n := 1 + n) (m := l) _ (Fin.append d x)

end CodeInt

/-! ### One parameter: normalized families -/

section OneParameter

variable {S : Setting M} {n : ℕ}

/-- **The weight `𝐣_{v(c)}⁻¹`**, a unit of `KRC^⋄` over `S⁰⟨c⟩`. -/
def jw (S : Setting M) (c : Fin 1 → VF M) (hc : c 0 ≠ 0) : KR (ext0 S c) :=
  (ext0 S c).jj ((ext0 S c).valueOf (c 0) hc (coord_mem_ext0 c 0))⁻¹

/-- **The normalized family of the restrictions of `F` to the fibres coded by `Z`**: `𝔉(d; c, x) = 𝐣_{v(c)}⁻¹ F(d, x)`
if `(c, x) ∈ Z`, and `0` otherwise. -/
def Coded (Z : Set ((Fin 1 → VF M) × (Fin n → VF M))) (F : S.Fun (1 + n)) (𝔉 : S.Fun (1 + (1 + n))) : Prop :=
  ∀ (d c : Fin 1 → VF M) (x : Fin n → VF M),
    ((c, x) ∈ Z → ∃ hc : c 0 ≠ 0, Agr S.hc (Setting.Fun.value S 𝔉 (Fin.append d (Fin.append c x)))
      (Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          (Set.subset_union_left : _ ⊆ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x) ∪ ((ext0 S c).C.base : Set M))
          (Setting.Fun.value S F (Fin.append d x)) *
        Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          (Set.subset_union_right : _ ⊆ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x) ∪ ((ext0 S c).C.base : Set M))
          (jw S c hc))) ∧
    ((c, x) ∉ Z → Setting.Fun.value S 𝔉 (Fin.append d (Fin.append c x)) = 0)

/-- **The value of the integral over the coding points**, from a function `k` of the coding points with the values
of the weight on the points coding `x`. -/
theorem codeInt_cell {Z : Set ((Fin 1 → VF M) × (Fin n → VF M))} {F : IRep S n} {𝔉 : IRep S (1 + n)}
    (h𝔉 : Coded Z F.1 𝔉.1) (d : Fin 1 → VF M) (x : Fin n → VF M) (k : (ext0 S (Fin.append d x)).Fun 1)
    (hk : ∀ c : Fin 1 → VF M,
      ((c, x) ∈ Z → ∀ hc : c 0 ≠ 0, Agr S.hc (jw S c hc) (Setting.Fun.value (ext0 S (Fin.append d x)) k c)) ∧
      ((c, x) ∉ Z → Setting.Fun.value (ext0 S (Fin.append d x)) k c = 0)) :
    Agr S.hc (Setting.Fun.value S (codeInt 𝔉).1 (Fin.append d x))
      (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (adjoinPt_subset_ext0 S (Fin.append d x))
          (Setting.Fun.value S F.1 (Fin.append d x)) *
        Setting.Fun.integral (ext0 S (Fin.append d x)) k) := by
  have hsl : codeSlice 𝔉.1 d x =
      (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (adjoinPt_subset_ext0 S (Fin.append d x))
        (Setting.Fun.value S F.1 (Fin.append d x)) : KR (ext0 S (Fin.append d x))) • k := by
    refine Setting.Fun.ext fun c => ?_
    have e := codeSlice_agr 𝔉.1 d x c
    rw [smul_value]
    by_cases hZ : (c, x) ∈ Z
    · obtain ⟨hc, hv⟩ := (h𝔉 d c x).1 hZ
      have hj := (hk c).1 hZ hc
      have hF : Agr S.hc (Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          (Set.subset_union_left : _ ⊆ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x) ∪
            ((ext0 S c).C.base : Set M)) (Setting.Fun.value S F.1 (Fin.append d x)))
          (toPt (ext0 S (Fin.append d x)) c
            (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (adjoinPt_subset_ext0 S (Fin.append d x))
              (Setting.Fun.value S F.1 (Fin.append d x)))) := by
        show Agr S.hc _ (Bounded.baseChangeKRC S.hc (ModelValueGroup M) _
          (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (adjoinPt_subset_ext0 S (Fin.append d x))
            (Setting.Fun.value S F.1 (Fin.append d x))))
        rw [baseChangeKRC_baseChangeKRC]
        exact Agr.scalar _ _ _
      have hJ : Agr S.hc (Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          (Set.subset_union_right : _ ⊆ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x) ∪
            ((ext0 S c).C.base : Set M)) (jw S c hc)) (Setting.Fun.value (ext0 S (Fin.append d x)) k c) :=
        (Agr.bc _ _).trans_sub hj (fun z hz => Or.inl (Or.inr hz))
      refine Agr.eq (e.trans (hv.trans (hF.mul hJ) ?_) ?_)
      · rintro z (hz | hz)
        · exact Bounded.definable₁_of_mem (Or.inr (Or.inl (adjoinPt_subset_ext0 S _ hz)))
        · exact (ext0_definable S c z hz).mono (fun w hw => Or.inr (adjoinPt_mono (base_subset_ext0 S _) c hw))
      · exact fun z hz => Bounded.definable₁_of_mem (Or.inl (adjoinPt_dcx_sub d x c hz))
    · rw [(h𝔉 d c x).2 hZ] at e
      rw [(hk c).2 hZ, mul_zero]
      exact Agr.eq_of_def e Agr.zero (fun z hz => Bounded.definable₁_of_mem (adjoinPt_dcx_sub d x c hz))
  have h1 := codeInt_agr 𝔉 d x
  rw [hsl, integral_smul] at h1
  exact h1

/-- **The points coding `x` have weighted volume `κ`.** -/
def Cell (Z : Set ((Fin 1 → VF M) × (Fin n → VF M))) (κ : KR S) (x : Fin n → VF M) : Prop :=
  ∀ d : Fin 1 → VF M, ∃ k : (ext0 S (Fin.append d x)).Fun 1,
    Setting.Fun.integral (ext0 S (Fin.append d x)) k =
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (base_subset_ext0 S (Fin.append d x)) κ ∧
      ∀ c : Fin 1 → VF M,
        ((c, x) ∈ Z → ∀ hc : c 0 ≠ 0, Agr S.hc (jw S c hc) (Setting.Fun.value (ext0 S (Fin.append d x)) k c)) ∧
        ((c, x) ∉ Z → Setting.Fun.value (ext0 S (Fin.append d x)) k c = 0)

/-- **`x` is outside the domain**: no point codes `x`, and `F`, `G` vanish at `x`. -/
def OutAt (Z : Set ((Fin 1 → VF M) × (Fin n → VF M))) (F G : S.Fun (1 + n)) (x : Fin n → VF M) : Prop :=
  (∀ c : Fin 1 → VF M, (c, x) ∉ Z) ∧
    ∀ d : Fin 1 → VF M, Setting.Fun.value S F (Fin.append d x) = 0 ∧ Setting.Fun.value S G (Fin.append d x) = 0

theorem codeInt_eq_smul {Z : Set ((Fin 1 → VF M) × (Fin n → VF M))} {κ : KR S} {F : IRep S n} {𝔉 : IRep S (1 + n)}
    (h𝔉 : Coded Z F.1 𝔉.1)
    (hZ : ∀ x, Cell Z κ x ∨ ((∀ c : Fin 1 → VF M, (c, x) ∉ Z) ∧
      ∀ d : Fin 1 → VF M, Setting.Fun.value S F.1 (Fin.append d x) = 0)) :
    codeInt 𝔉 = κ • F := by
  refine Subtype.ext (Setting.Fun.ext fun p => ?_)
  obtain ⟨d, x, rfl⟩ := exists_append p
  show Setting.Fun.value S (codeInt 𝔉).1 (Fin.append d x) = Setting.Fun.value S (κ • F.1) (Fin.append d x)
  rw [smul_value]
  rcases hZ x with hcell | ⟨hno, hF0⟩
  · obtain ⟨k, hk, hkv⟩ := hcell d
    have h1 := codeInt_cell h𝔉 d x k hkv
    rw [hk, mul_comm] at h1
    refine Agr.eq (h1.trans ((Agr.scalar _ _ κ).mul (Agr.bc _ _)) ?_)
    exact fun z hz => (ext0_definable S _ z hz).mono Set.subset_union_left
  · have h1 := codeInt_cell h𝔉 d x 0 (fun c => ⟨fun h => (hno c h).elim, fun _ => Setting.Fun.value_zero _⟩)
    rw [Setting.Fun.integral_zero, mul_zero] at h1
    rw [hF0 d, mul_zero]
    exact Agr.eq_of_def h1 Agr.zero (fun z hz => (ext0_definable S _ z hz))

/-- **Lemma 3.2 for a normalized family with one coding point**: if the points coding each `x` of the domain have
weighted volume `κ` and the integrals over every coded fibre agree, then `κ ∫ f = κ ∫ g`. -/
theorem lemma_3_2_cells (κ : KR S) (F G : IRep S n) (𝔉 𝔊 : IRep S (1 + n))
    (Z : Set ((Fin 1 → VF M) × (Fin n → VF M))) (h𝔉 : Coded Z F.1 𝔉.1) (h𝔊 : Coded Z G.1 𝔊.1)
    (hZ : ∀ x, Cell Z κ x ∨ OutAt Z F.1 G.1 x)
    (h : ∀ c : Fin 1 → VF M, integralIFn (ext0 S c) n (fibreIFn 𝔉 c) = integralIFn (ext0 S c) n (fibreIFn 𝔊 c)) :
    κ • integralIFn S n (Submodule.Quotient.mk F) = κ • integralIFn S n (Submodule.Quotient.mk G) :=
  lemma_3_2_coded κ F G 𝔉 𝔊
    (codeInt_eq_smul h𝔉 (fun x => (hZ x).imp id (fun h => ⟨h.1, fun d => (h.2 d).1⟩)))
    (codeInt_eq_smul h𝔊 (fun x => (hZ x).imp id (fun h => ⟨h.1, fun d => (h.2 d).2⟩))) h

end OneParameter

/-! ### One parameter: values in `Γ` and values in `RV` -/

section Forms

variable {S : Setting M} {n : ℕ}

theorem bc_ell {T : Setting M} (h : (S.C.base : Set M) ⊆ T.C.base) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) h S.ell = T.ell := by
  rw [S.ell_eq, T.ell_eq, map_sub]
  show Bounded.baseChangeKRC S.hc (ModelValueGroup M) h (Bounded.qD S.hc (ModelValueGroup M) (S.C.base : Set M)) -
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) h (Bounded.qInvD S.hc (ModelValueGroup M) (S.C.base : Set M)) = _
  rw [baseChangeKRC_qD, baseChangeKRC_qInvD]
  rfl

/-- The weight at `c` is `𝐣_δ` over any base where `δ = v(c)⁻¹` is named. -/
theorem jw_agr (T : Setting M) [T.FieldGenerated] (c : Fin 1 → VF M) (hc : c 0 ≠ 0) (δ : T.Gam)
    (hδ : (finiteValue (c 0) hc)⁻¹ = (δ : Gamma M)) : Agr S.hc (jw S c hc) (toPt T c (T.jj δ)) := by
  have h1 : Agr S.hc (jw S c hc) (T.jj δ) := jD_agr (hc := S.hc) _ _ hδ
  exact h1.trans_sub (Agr.bc _ _).symm (fun z hz => Or.inr (Or.inl hz))

theorem ballFun_value_mem {T : Setting M} [T.FieldGenerated] (η : T.Gam) (a : Fin 1 → VF M)
    (ha : (η : Gamma M).val < vfValue (a 0)) : Setting.Fun.value T (T.ballFun η) a = 1 := by
  rw [ballFun_eq]
  exact indFun_value_mem _ ⟨rfl, fun _ _ => rfl⟩ a ⟨Fin.elim0, ha⟩

theorem ballFun_value_not_mem {T : Setting M} [T.FieldGenerated] (η : T.Gam) (a : Fin 1 → VF M)
    (ha : ¬ (η : Gamma M).val < vfValue (a 0)) : Setting.Fun.value T (T.ballFun η) a = 0 := by
  rw [ballFun_eq]
  exact indFun_value_not_mem _ a (fun ⟨_, h⟩ => ha h)

/-- **The weighted sphere of radius `v(h)`** over a base containing `h`: its integral is `𝐥`. -/
theorem sphere_k (T : Setting M) [T.FieldGenerated] (h : VF M) (hh0 : h ≠ 0) (hhT : h.val ∈ (T.C.base : Set M)) :
    Setting.Fun.integral T (T.jj (T.valueOf h hh0 hhT)⁻¹ • T.sphereFun (T.valueOf h hh0 hhT)) = T.ell ∧
      ∀ c : Fin 1 → VF M,
        (vfValue (c 0) = vfValue h → ∀ hc : c 0 ≠ 0, Agr S.hc (jw S c hc)
          (Setting.Fun.value T (T.jj (T.valueOf h hh0 hhT)⁻¹ • T.sphereFun (T.valueOf h hh0 hhT)) c)) ∧
        (vfValue (c 0) ≠ vfValue h →
          Setting.Fun.value T (T.jj (T.valueOf h hh0 hhT)⁻¹ • T.sphereFun (T.valueOf h hh0 hhT)) c = 0) := by
  refine ⟨?_, fun c => ⟨fun hv hc => ?_, fun hv => ?_⟩⟩
  · rw [integral_smul, T.integral_sphereFun]
    have h1 := T.aa_mul_value 1 h hh0 hhT
    rw [one_mul, T.aa_one] at h1
    rw [h1, ← mul_assoc, mul_comm (T.jj (T.valueOf h hh0 hhT)⁻¹), T.jj_mul_inv, one_mul]
  · rw [smul_value, sphereFun_value_mem _ c hv, mul_one]
    refine jw_agr T c hc _ ?_
    show (finiteValue (c 0) hc)⁻¹ = (finiteValue h hh0)⁻¹
    rw [show finiteValue (c 0) hc = finiteValue h hh0 from Subtype.ext hv]
  · rw [smul_value, sphereFun_value_not_mem _ c hv, mul_zero]

/-- **The weighted ball `rv⁻¹(rv(h))`** over a base containing `h`: its integral is `𝐪⁻¹`. -/
theorem rv_k (T : Setting M) [T.FieldGenerated] (h : VF M) (hh0 : h ≠ 0) (hhT : h.val ∈ (T.C.base : Set M)) :
    Setting.Fun.integral T (T.jj (T.valueOf h hh0 hhT)⁻¹ •
        Setting.Fun.translate T (cst h) (fun _ => hhT) (T.ballFun (T.valueOf h hh0 hhT))) = T.qqInv ∧
      ∀ c : Fin 1 → VF M,
        (vfValue h < vfValue (c 0 - h) → ∀ hc : c 0 ≠ 0, Agr S.hc (jw S c hc)
          (Setting.Fun.value T (T.jj (T.valueOf h hh0 hhT)⁻¹ •
            Setting.Fun.translate T (cst h) (fun _ => hhT) (T.ballFun (T.valueOf h hh0 hhT))) c)) ∧
        (¬ vfValue h < vfValue (c 0 - h) →
          Setting.Fun.value T (T.jj (T.valueOf h hh0 hhT)⁻¹ •
            Setting.Fun.translate T (cst h) (fun _ => hhT) (T.ballFun (T.valueOf h hh0 hhT))) c = 0) := by
  have etr : ∀ c : Fin 1 → VF M, Agr T.hc
      (Setting.Fun.value T (Setting.Fun.translate T (cst h) (fun _ => hhT) (T.ballFun (T.valueOf h hh0 hhT))) c)
      (Setting.Fun.value T (T.ballFun (T.valueOf h hh0 hhT)) (c - cst h)) :=
    fun c => Setting.Fun.translate_value (S := T) (cst h) (fun _ => hhT) _ c
  refine ⟨?_, fun c => ⟨fun hlt hc => ?_, fun hlt => ?_⟩⟩
  · rw [integral_smul, Setting.Fun.integral_translate, T.integral_ballFun]
    have h1 := T.oo_mul_value 1 h hh0 hhT
    rw [one_mul, T.oo_one] at h1
    rw [h1, ← mul_assoc, mul_comm (T.jj (T.valueOf h hh0 hhT)⁻¹), T.jj_mul_inv, one_mul]
  · have e := etr c
    rw [ballFun_value_mem _ (c - cst h) hlt] at e
    have h1 : Setting.Fun.value T (Setting.Fun.translate T (cst h) (fun _ => hhT)
        (T.ballFun (T.valueOf h hh0 hhT))) c = 1 := Agr.eq_of_def e Agr.one (sub_cst_def hhT c)
    rw [smul_value, h1, mul_one]
    refine jw_agr T c hc _ ?_
    show (finiteValue (c 0) hc)⁻¹ = (finiteValue h hh0)⁻¹
    have hv : vfValue (c 0) = vfValue h := by
      refine (DiamondIntegral.Section7.Lemma720.vfValue_eq_iff modelValued_compatible _ _).mpr ?_
      have hlt' : Valued.v (c 0 - h) < Valued.v h := (vlt_iff h (c 0 - h)).mp hlt
      have e2 : c 0 = (c 0 - h) + h := by ring
      rw [e2]
      exact Valuation.map_add_eq_of_lt_right _ hlt'
    rw [show finiteValue (c 0) hc = finiteValue h hh0 from Subtype.ext hv]
  · have e := etr c
    rw [ballFun_value_not_mem _ (c - cst h) hlt] at e
    have h0 : Setting.Fun.value T (Setting.Fun.translate T (cst h) (fun _ => hhT)
        (T.ballFun (T.valueOf h hh0 hhT))) c = 0 := Agr.eq_of_def e Agr.zero (sub_cst_def hhT c)
    rw [smul_value, h0, mul_zero]

/-- **The fibre of `Z` over `x` is the sphere of radius `v(h)`**, `h ≠ 0` a point of `VF(S⁰⟨x⟩)`: the points coding
the value `φ(x) = v(h)` of a map `φ` to `Γ`. -/
def SphereAt (Z : Set ((Fin 1 → VF M) × (Fin n → VF M))) (x : Fin n → VF M) : Prop :=
  ∃ h : VF M, h ≠ 0 ∧ h.val ∈ ((ext0 S x).C.base : Set M) ∧
    ∀ c : Fin 1 → VF M, (c, x) ∈ Z ↔ vfValue (c 0) = vfValue h

/-- **The fibre of `Z` over `x` is the ball `rv⁻¹(rv(h))`**, `h ≠ 0` a point of `VF(S⁰⟨x⟩)`: the points coding the
value `φ(x) = rv(h)` of a map `φ` to `RV`. -/
def RvAt (Z : Set ((Fin 1 → VF M) × (Fin n → VF M))) (x : Fin n → VF M) : Prop :=
  ∃ h : VF M, h ≠ 0 ∧ h.val ∈ ((ext0 S x).C.base : Set M) ∧
    ∀ c : Fin 1 → VF M, (c, x) ∈ Z ↔ vfValue h < vfValue (c 0 - h)

theorem sphere_cell {Z : Set ((Fin 1 → VF M) × (Fin n → VF M))} {x : Fin n → VF M} (hx : SphereAt (S := S) Z x) :
    Cell Z (S.ell : KR S) x := by
  obtain ⟨h, hh0, hhx, hZ⟩ := hx
  intro d
  have hhT : h.val ∈ ((ext0 S (Fin.append d x)).C.base : Set M) := extendVF_mono_right S.reduce d x hhx
  obtain ⟨h1, h2⟩ := sphere_k (S := S) (ext0 S (Fin.append d x)) h hh0 hhT
  refine ⟨_, h1.trans (bc_ell _).symm, fun c => ⟨fun hc => (h2 c).1 ((hZ c).mp hc), fun hc => (h2 c).2 ?_⟩⟩
  exact fun hv => hc ((hZ c).mpr hv)

theorem rv_cell {Z : Set ((Fin 1 → VF M) × (Fin n → VF M))} {x : Fin n → VF M} (hx : RvAt (S := S) Z x) :
    Cell Z (qInvS S) x := by
  obtain ⟨h, hh0, hhx, hZ⟩ := hx
  intro d
  have hhT : h.val ∈ ((ext0 S (Fin.append d x)).C.base : Set M) := extendVF_mono_right S.reduce d x hhx
  obtain ⟨h1, h2⟩ := rv_k (S := S) (ext0 S (Fin.append d x)) h hh0 hhT
  refine ⟨_, h1.trans (baseChangeKRC_qInvD S.hc _).symm, fun c => ⟨fun hc => (h2 c).1 ((hZ c).mp hc),
    fun hc => (h2 c).2 ?_⟩⟩
  exact fun hv => hc ((hZ c).mpr hv)

/-- **Lemma 3.2 with one parameter in `Γ`, coded by points, up to the factor `𝐥 = 𝐪 - 𝐪⁻¹`.** Let `φ` be a map on
`VFⁿ` with values in `Γ` such that `φ(x) = v(h)` for a point `h ≠ 0` of `VF(S⁰⟨x⟩)`, for every `x` of its domain; `f`
and `g` vanish outside the domain. If the integrals of `f` and `g` over the fibre `φ⁻¹(v(c))` agree over `S⁰⟨c⟩` for
every `c ≠ 0`, then `𝐥 ∫ f = 𝐥 ∫ g`. -/
theorem lemma_3_2_gamma (F G : IRep S n) (𝔉 𝔊 : IRep S (1 + n)) (Z : Set ((Fin 1 → VF M) × (Fin n → VF M)))
    (h𝔉 : Coded Z F.1 𝔉.1) (h𝔊 : Coded Z G.1 𝔊.1) (hZ : ∀ x, SphereAt (S := S) Z x ∨ OutAt Z F.1 G.1 x)
    (h : ∀ c : Fin 1 → VF M, integralIFn (ext0 S c) n (fibreIFn 𝔉 c) = integralIFn (ext0 S c) n (fibreIFn 𝔊 c)) :
    (S.ell : KR S) • integralIFn S n (Submodule.Quotient.mk F) =
      (S.ell : KR S) • integralIFn S n (Submodule.Quotient.mk G) :=
  lemma_3_2_cells (S.ell : KR S) F G 𝔉 𝔊 Z h𝔉 h𝔊 (fun x => (hZ x).imp sphere_cell id) h

/-- The `Γ`-form when `𝐥` is not a zero divisor on `KCC^⋄`: `∫ f = ∫ g`. -/
theorem lemma_3_2_gamma_of_regular (hreg : ∀ z : KCC S, (S.ell : KR S) • z = 0 → z = 0) (F G : IRep S n)
    (𝔉 𝔊 : IRep S (1 + n)) (Z : Set ((Fin 1 → VF M) × (Fin n → VF M)))
    (h𝔉 : Coded Z F.1 𝔉.1) (h𝔊 : Coded Z G.1 𝔊.1) (hZ : ∀ x, SphereAt (S := S) Z x ∨ OutAt Z F.1 G.1 x)
    (h : ∀ c : Fin 1 → VF M, integralIFn (ext0 S c) n (fibreIFn 𝔉 c) = integralIFn (ext0 S c) n (fibreIFn 𝔊 c)) :
    integralIFn S n (Submodule.Quotient.mk F) = integralIFn S n (Submodule.Quotient.mk G) :=
  sub_eq_zero.mp (hreg _ (by rw [smul_sub, lemma_3_2_gamma F G 𝔉 𝔊 Z h𝔉 h𝔊 hZ h, sub_self]))

/-- The `Γ`-form after inverting `𝐥`: `∫ f = ∫ g` in `KCC^⋄[𝐥⁻¹]`. -/
theorem lemma_3_2_gamma_localized (F G : IRep S n) (𝔉 𝔊 : IRep S (1 + n))
    (Z : Set ((Fin 1 → VF M) × (Fin n → VF M)))
    (h𝔉 : Coded Z F.1 𝔉.1) (h𝔊 : Coded Z G.1 𝔊.1) (hZ : ∀ x, SphereAt (S := S) Z x ∨ OutAt Z F.1 G.1 x)
    (h : ∀ c : Fin 1 → VF M, integralIFn (ext0 S c) n (fibreIFn 𝔉 c) = integralIFn (ext0 S c) n (fibreIFn 𝔊 c)) :
    LocalizedModule.mkLinearMap (Submonoid.powers (S.ell : KR S)) (KCC S)
        (integralIFn S n (Submodule.Quotient.mk F)) =
      LocalizedModule.mkLinearMap (Submonoid.powers (S.ell : KR S)) (KCC S)
        (integralIFn S n (Submodule.Quotient.mk G)) := by
  rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq]
  refine ⟨⟨(S.ell : KR S), 1, pow_one _⟩, ?_⟩
  show (S.ell : KR S) • ((1 : KR S) • integralIFn S n (Submodule.Quotient.mk F)) =
    (S.ell : KR S) • ((1 : KR S) • integralIFn S n (Submodule.Quotient.mk G))
  rw [one_smul, one_smul]
  exact lemma_3_2_gamma F G 𝔉 𝔊 Z h𝔉 h𝔊 hZ h

/-- **Lemma 3.2 with one parameter in `RV`, coded by points.** Let `φ` be a map on `VFⁿ` with values in `RV` such
that `φ(x) = rv(h)` for a point `h ≠ 0` of `VF(S⁰⟨x⟩)`, for every `x` of its domain; `f` and `g` vanish outside the
domain. If the integrals of `f` and `g` over the fibre `φ⁻¹(rv(c))` agree over `S⁰⟨c⟩` for every `c ≠ 0`, then
`∫ f = ∫ g`. -/
theorem lemma_3_2_rv (F G : IRep S n) (𝔉 𝔊 : IRep S (1 + n)) (Z : Set ((Fin 1 → VF M) × (Fin n → VF M)))
    (h𝔉 : Coded Z F.1 𝔉.1) (h𝔊 : Coded Z G.1 𝔊.1) (hZ : ∀ x, RvAt (S := S) Z x ∨ OutAt Z F.1 G.1 x)
    (h : ∀ c : Fin 1 → VF M, integralIFn (ext0 S c) n (fibreIFn 𝔉 c) = integralIFn (ext0 S c) n (fibreIFn 𝔊 c)) :
    integralIFn S n (Submodule.Quotient.mk F) = integralIFn S n (Submodule.Quotient.mk G) := by
  have h1 := lemma_3_2_cells (qInvS S) F G 𝔉 𝔊 Z h𝔉 h𝔊 (fun x => (hZ x).imp rv_cell id) h
  have h2 := congrArg (fun z => (qS S) • z) h1
  simp only [smul_smul, Bounded.qD_mul_qInvD, one_smul] at h2
  exact h2

end Forms

end FourierSection3.Bdd
