import FourierSection5.BoundedFourierBall

/-!
# Section 5 over `KRC^⋄`: distributions (Definitions 5.1 and 5.5)

Encoding: a **distribution** `D : Dist S n` is a family
`𝔡_{c,e} ∈ ifn(VFⁿ)` over `S⟨c, e⟩` for `VF`-points `c ≠ 0` (the radius `γ = v(c)`) and `e ≠ 0` (the box
`|a| ≤ |e|`), vanishing off the box (`vanish`), compatible between boxes and codes (`compat`), invariant (`inv`),
coherent (`coh`) and locally uniform (`unif`: on boxes in `(c, a)` with radii values of points of the base, the
`𝔡_{c,e}` are slices of one function over `S`). The ball value `𝔡(a, v(c))` is `Dist.val` (`val_indep`). There is no
separate notion of predistribution.

* `valueKCC_eq_valAt`, `ifn_ext_valAt`, `valueKCC_kccSmul`, `valAt_kccSmul`, `ifnBc_kccSmul`,
  `mulIFn_kccSmul_left`, `kccBc_oPow'`: values, scalars, base change.
* `SData`, `ConstAt`, `SuppIn`, `exists_sdata`: radii of support and of constancy of a function (every function
  has them, from Section 4's `exists_fourierData`).
* **Definition 5.5**: `Dist.funct T hST f = 𝐜_{-v(r)}ⁿ ∫ f 𝔡_{r,e}` over any `T ⊇ S` (`Dist.phi`), independent of the
  box (`phi_box`), of the radius (`phi_radius`: coherence and averaging through `valAt_convIFn_indBall`) and of all
  choices (`phi_indep`, `funct_eq`).
* **`funct_indBall`**: `𝔡'(𝟙_{𝔬(a, v(c))}) = 𝔡(a, v(c))`; **`Dist.ext_funct`**: a distribution is determined by
  its functional.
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

/-- The pair `(c, e)` as a point of `VF²`. -/
abbrev pt2 (c e : VF M) : Fin 2 → VF M := ![c, e]

/-- `S⟨c, e⟩`. -/
abbrev sce (S : Setting M) (c e : VF M) : Setting M := ext0 S (pt2 c e)

theorem sce_le {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {c e : VF M}
    (hc : c.val ∈ (T.C.base : Set M)) (he : e.val ∈ (T.C.base : Set M)) :
    ((sce S c e).C.base : Set M) ⊆ T.C.base :=
  reduce_extendVF_le S T (pt2 c e) hST (fun j => by fin_cases j <;> assumption)

theorem c_mem_sce (S : Setting M) (c e : VF M) : c.val ∈ ((sce S c e).C.base : Set M) :=
  coord_mem_ext0 (S := S) (pt2 c e) 0

theorem e_mem_sce (S : Setting M) (c e : VF M) : e.val ∈ ((sce S c e).C.base : Set M) :=
  coord_mem_ext0 (S := S) (pt2 c e) 1

/-- The box `|a| ≤ |e|`. -/
def InBox {n : ℕ} (e : VF M) (a : Fin n → VF M) : Prop := ∀ i, Valued.v (a i) ≤ Valued.v e

/-! ### Values and scalars -/

section Values

variable {T : Setting M} {n : ℕ}

/-- The value at any point is a value at a point of the base of `T⁰⟨x⟩`. -/
theorem valueKCC_eq_valAt (f : IFn T n) (x : Fin n → VF M) :
    valueKCC f x = valAt (ifnBc (base_subset_ext0 T x) f) x (coord_mem_ext0 (S := T) x) := by
  rw [valAt, valueKCC_ifnBc, kccBc_comp]
  exact (kccBc_refl _).symm

theorem valueKCC_kccSmul (c : KCC T) (f : IFn T n) (x : Fin n → VF M) :
    valueKCC (c • f) x = kccBc (base_subset_ext0 T x) c * valueKCC f x := by
  obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [kcc_smul_mk, valueKCC_mk, valueKCC_mk, kccAt, kccAt, kccBc_mk, ← RingHom.map_mul]
  congr 1
  exact Subtype.ext (lastSlice_convFirst c₀.1 F.1 x)

theorem ifnBc_kccSmul {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (c : KCC T) (f : IFn T n) :
    ifnBc h (c • f) = kccBc h c • ifnBc h f :=
  ifn_ext fun x => by
    rw [valueKCC_ifnBc, valueKCC_kccSmul, RingHom.map_mul, kccBc_comp, valueKCC_kccSmul, kccBc_comp,
      valueKCC_ifnBc]

theorem valAt_kccSmul (c : KCC T) (f : IFn T n) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    valAt (c • f) x hx = c * valAt f x hx := by
  rw [valAt, valueKCC_kccSmul, RingHom.map_mul, kccBc_comp, valAt]
  congr 1
  exact kccBc_refl _

/-- **Extensionality through values at points of the base** of the settings `T⁰⟨x⟩`. -/
theorem ifn_ext_valAt {f g : IFn T n}
    (h : ∀ x, valAt (ifnBc (base_subset_ext0 T x) f) x (coord_mem_ext0 (S := T) x) =
      valAt (ifnBc (base_subset_ext0 T x) g) x (coord_mem_ext0 (S := T) x)) : f = g :=
  ifn_ext fun x => by rw [valueKCC_eq_valAt, valueKCC_eq_valAt]; exact h x

theorem mulIFn_kccSmul_left (c : KCC T) (f g : IFn T n) : mulIFn T n (c • f) g = c • mulIFn T n f g :=
  ifn_ext fun x => by rw [valueKCC_mulIFn, valueKCC_kccSmul, valueKCC_kccSmul, valueKCC_mulIFn, mul_assoc]

theorem volG_bc {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) :
    Bounded.baseChangeKRC T.hc G h (volG false T e he heT) = volG false U e he (h heT) := by
  show Bounded.baseChangeKRC _ G _ (Bounded.toKRC _ G _ (Bounded.oD _ G _)) = Bounded.toKRC _ G _ (Bounded.oD _ G _)
  rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_oD]

theorem kccBc_oPow' {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) :
    kccBc h (toKCC T (oPow' T n e he heT)) = toKCC U (oPow' U n e he (h heT)) := by
  rw [kccBc_toKCC, map_prod]
  simp only [volG_bc]

end Values

variable (S : Setting M) (n : ℕ)

/-- **A distribution on `VFⁿ`** over `KRC^⋄` (Definition 5.1 in the bounded setting). For all `VF`-points `c ≠ 0` (the radius `γ = v(c)`) and `e ≠ 0` (the box `|a| ≤ |e|`),
a function `𝔡_{c,e} ∈ ifn(VFⁿ)` over `S⟨c, e⟩`; the value `𝔡(a, v(c))` is `𝔡_{c,e}(a)` for `|a| ≤ |e|`.
Values are compared over every setting `T` containing the points (`valAt`). -/
structure Dist where
  fam : (c e : VF M) → c ≠ 0 → e ≠ 0 → IFn (sce S c e) n
  /-- `𝔡_{c,e}` vanishes off the box `|a| ≤ |e|`. -/
  vanish : ∀ (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) (x : Fin n → VF M), ¬ InBox e x →
    valueKCC (fam c e hc he) x = 0
  /-- Compatibility between boxes and codes: the values depend on `c` only through `v(c)`. -/
  compat : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c c' e e' : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (he : e ≠ 0) (he' : e' ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) (he'T : e'.val ∈ (T.C.base : Set M)), Valued.v c = Valued.v c' →
    ∀ (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)), InBox e x → InBox e' x →
      valAt (ifnBc (sce_le hST hcT heT) (fam c e hc he)) x hx =
        valAt (ifnBc (sce_le hST hc'T he'T) (fam c' e' hc' he')) x hx
  /-- **Invariance**: `𝔡(x, v(c)) = 𝔡(x', v(c))` if `v(x - x') > v(c)` (both points in the box). -/
  inv : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (x x' : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hx' : ∀ i, (x' i).val ∈ (T.C.base : Set M)),
    InBox e x → InBox e x' → (∀ i, Valued.v (x i - x' i) < Valued.v c) →
      valAt (ifnBc (sce_le hST hcT heT) (fam c e hc he)) x hx = valAt (ifnBc (sce_le hST hcT heT) (fam c e hc he)) x' hx'
  /-- **Coherence**: `𝐨_{v(c')}ⁿ 𝔡(a, v(c)) = ∫_{𝔬(a, v(c))} 𝔡(x, v(c'))` for `v(c') ≥ v(c)`. -/
  coh : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c c' e : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (he : e ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)),
    Valued.v c' ≤ Valued.v c → InBox e a → Valued.v c ≤ Valued.v e →
      toKCC T (oPow' T n c' hc' hc'T) * valAt (ifnBc (sce_le hST hcT heT) (fam c e hc he)) a ha =
        integralIFn T n (mulIFn T n (indBall T a c hc ha hcT) (ifnBc (sce_le hST hc'T heT) (fam c' e hc' he)))
  /-- **Local uniformity** (the bounded counterpart of the definability of `𝔡` on `VFⁿ × Γ`): on every box
  `|a| ≤ |e|`, `|c₂| ≤ |c| ≤ |c₁|` with `e, c₁, c₂` points of the base, the `𝔡_{c,e}` are the slices of one
  function `F ∈ ifn(VF^{1+n})` over `S` (points `(c, x)`). -/
  unif : ∀ (e c₁ c₂ : VF M) (he : e ≠ 0), c₂ ≠ 0 → ∀ (heS : e.val ∈ (S.C.base : Set M)), c₁.val ∈ (S.C.base : Set M) →
    c₂.val ∈ (S.C.base : Set M) → ∃ F : IFn S (1 + n),
      ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c : VF M) (hc : c ≠ 0)
        (hcT : c.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)),
        Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e x →
          valAt (ifnBc hST F) (Fin.append (fun _ => c) x)
              (fun i => Fin.addCases (fun _ => by simpa [Fin.append_left] using hcT)
                (fun j => by simpa [Fin.append_right] using hx j) i) =
            valAt (ifnBc (sce_le hST hcT (hST heS)) (fam c e hc he)) x hx

/-! ### Support and constancy radii of a function -/

section SData

variable {T : Setting M} {n : ℕ}

/-- **Constancy at radius `|r|`**, at the points of every larger base. -/
def ConstAt (r : VF M) (f : IFn T n) : Prop :=
  ∀ (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base) (x x' : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hx' : ∀ i, (x' i).val ∈ (U.C.base : Set M)),
    (∀ i, Valued.v (x i - x' i) < Valued.v r) → valAt (ifnBc hTU f) x hx = valAt (ifnBc hTU f) x' hx'

/-- **Support in `|x| < |e₁|`.** -/
def SuppIn (e₁ : VF M) (f : IFn T n) : Prop :=
  ∀ x : Fin n → VF M, ¬ (∀ i, Valued.v (x i) < Valued.v e₁) → valueKCC f x = 0

/-- Radii of support and of constancy, points of the base (Definition 4.7 with a uniform radius). -/
structure SData (f : IFn T n) where
  e₁ : VF M
  r : VF M
  he₁0 : e₁ ≠ 0
  hr0 : r ≠ 0
  he₁ : e₁.val ∈ (T.C.base : Set M)
  hr : r.val ∈ (T.C.base : Set M)
  supp : SuppIn e₁ f
  const : ConstAt r f

theorem constAt_mk {r : VF M} {F : IRep T n} (h : XConst r F.1) : ConstAt r (Submodule.Quotient.mk F : IFn T n) := by
  intro U hTU x x' hx hx' hxx
  rw [ifnBc_mk, valAt, valAt, valueKCC_mk, valueKCC_mk, kccAt, kccAt, kccBc_mk, kccBc_mk]
  congr 1
  have hc := XConst.funBc hTU h
  refine Subtype.ext (Setting.Fun.ext fun d => Agr.eq ?_)
  show Agr U.hc (Setting.Fun.value U (funBc (ext0 U x) U _ (lastSlice U (funBc T U hTU F.1) x)) d)
    (Setting.Fun.value U (funBc (ext0 U x') U _ (lastSlice U (funBc T U hTU F.1) x')) d)
  rw [funBc_value, funBc_value]
  have e1 := lastSlice_value (funBc T U hTU F.1) x d
  have e3 := lastSlice_value (funBc T U hTU F.1) x' d
  have hxl : ((ext0 U x).C.base : Set M) ⊆ U.C.base := ext0_le_self x hx
  have hxl' : ((ext0 U x').C.base : Set M) ⊆ U.C.base := ext0_le_self x' hx'
  refine ((((Agr.bc _ _).trans_sub e1 ?_).trans_sub (hc d x x' hxx) ?_).trans_sub e3.symm ?_).trans_sub
    (Agr.bc _ _).symm ?_
  · rintro b (hb | hb)
    · exact Or.inl (Or.inl (hxl hb))
    · exact Or.inl (Or.inr hb)
  · rintro b (hb | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hb)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩)
      · exact Or.inl (Or.inl (by simpa [vfValues, Fin.append_right] using hx j))
  · rintro b (hb | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hb)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩)
      · exact Or.inl (Or.inl (by simpa [vfValues, Fin.append_right] using hx' j))
  · rintro b (hb | hb)
    · exact Or.inl (Or.inl (hxl' hb))
    · exact Or.inl (Or.inr hb)

theorem suppIn_mk {e₁ : VF M} {F : IRep T n} (h : XSupp e₁ F.1) : SuppIn e₁ (Submodule.Quotient.mk F : IFn T n) := by
  intro x hx
  rw [valueKCC_mk]
  unfold kccAt
  convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
  exact Subtype.ext (lastSlice_zero_of_value (fun d => h d x hx))

/-- **Every function has radii of support and of constancy in the base** (Section 4's `exists_fourierData`). -/
theorem exists_sdata (f : IFn T n) : Nonempty (SData f) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  obtain ⟨D⟩ := exists_fourierData F.1
  exact ⟨⟨D.e₁, D.r, D.he₁0, D.hr0, D.he₁, D.hr, suppIn_mk D.supp, constAt_mk D.const⟩⟩

end SData

section Points

variable {T : Setting M}

theorem exists_big (u w : VF M) (hu : u ≠ 0) (hw : w ≠ 0) (huT : u.val ∈ (T.C.base : Set M))
    (hwT : w.val ∈ (T.C.base : Set M)) :
    ∃ z : VF M, z ≠ 0 ∧ z.val ∈ (T.C.base : Set M) ∧ Valued.v u ≤ Valued.v z ∧ Valued.v w ≤ Valued.v z := by
  rcases le_total (Valued.v u) (Valued.v w) with h | h
  · exact ⟨w, hw, hwT, h, le_rfl⟩
  · exact ⟨u, hu, huT, le_rfl, h⟩

theorem exists_small (u w : VF M) (hu : u ≠ 0) (hw : w ≠ 0) (huT : u.val ∈ (T.C.base : Set M))
    (hwT : w.val ∈ (T.C.base : Set M)) :
    ∃ z : VF M, z ≠ 0 ∧ z.val ∈ (T.C.base : Set M) ∧ Valued.v z ≤ Valued.v u ∧ Valued.v z ≤ Valued.v w := by
  rcases le_total (Valued.v u) (Valued.v w) with h | h
  · exact ⟨u, hu, huT, le_rfl, h⟩
  · exact ⟨w, hw, hwT, h, le_rfl⟩

end Points

section BallData

variable {T : Setting M} {n : ℕ}

theorem constAt_indBall (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hcT : c.val ∈ (T.C.base : Set M)) : ConstAt c (indBall T a c hc ha hcT) := by
  intro U hTU x x' hx hx' hxx
  rw [ifnBc_indBall]
  have key : ∀ y y' : Fin n → VF M, (∀ i, Valued.v (y i - y' i) < Valued.v c) →
      (∀ i, Valued.v (y i - a i) < Valued.v c) → ∀ i, Valued.v (y' i - a i) < Valued.v c := by
    intro y y' hyy hy i
    have e : y' i - a i = (y i - a i) + (y' i - y i) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (hy i) ?_
    rw [Valuation.map_sub_swap]; exact hyy i
  by_cases h : ∀ i, Valued.v (x i - a i) < Valued.v c
  · rw [valAt_indBall_mem _ _ _ _ _ _ _ h, valAt_indBall_mem _ _ _ _ _ _ _ (key x x' hxx h)]
  · have h' : ¬ ∀ i, Valued.v (x' i - a i) < Valued.v c := fun h' => h (key x' x (fun i => by
      rw [Valuation.map_sub_swap]; exact hxx i) h')
    rw [valAt_indBall_not_mem _ _ _ _ _ _ _ h, valAt_indBall_not_mem _ _ _ _ _ _ _ h']

theorem indBall_supp_box (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (hae : InBox e a) (hce : Valued.v c ≤ Valued.v e) :
    ∀ x, ¬ InBox e x → valueKCC (indBall T a c hc ha hcT) x = 0 := by
  intro x hx
  refine valueKCC_indBall_not_mem _ _ _ _ _ _ (fun h => hx (fun i => ?_))
  have e' : x i = a i + (x i - a i) := by ring
  rw [e']
  exact (Valuation.map_add _ _ _).trans (max_le (hae i) ((le_of_lt (h i)).trans hce))

end BallData

namespace Dist

variable {S : Setting M} {n : ℕ} (D : Dist S n)

/-- **The ball value `𝔡(a, v(c))`** over a setting `T ⊇ S` containing `a`, `c`, read in any box `|a| ≤ |e|`. -/
def val (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) : KCC T :=
  valAt (ifnBc (sce_le hST hcT heT) (D.fam c e hc he)) a ha

/-- The ball value does not depend on the box nor on the code `c` of `v(c)`. -/
theorem val_indep (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c c' : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M)) (hcc : Valued.v c = Valued.v c')
    (e e' : VF M) (he : e ≠ 0) (he' : e' ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (he'T : e'.val ∈ (T.C.base : Set M))
    (hae : InBox e a) (hae' : InBox e' a) :
    D.val T hST a ha c hc hcT e he heT = D.val T hST a ha c' hc' hc'T e' he' he'T :=
  D.compat T hST c c' e e' hc hc' he he' hcT hc'T heT he'T hcc a ha hae hae'

/-- `𝐜_{-v(r)}ⁿ ∫ f 𝔡_{r,e}` over `T`. -/
def phi (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) (r e : VF M) (hr0 : r ≠ 0) (he0 : e ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) : KCC T :=
  toKCC T (cPow T n r hr0 hrT) * integralIFn T n (mulIFn T n f (ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he0)))

/-- **Definition 5.5: the distribution as a functional on `𝒮_n = ifn(VFⁿ)`**, over any setting `T ⊇ S`:
`𝔡'(f) = ∫ f(x) 𝐨_β^{-n} 𝔡(x, β)` with `β = v(r)` for a radius of constancy `r` of `f`, read in a box containing
the support of `f`. -/
def funct (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) : KCC T :=
  let d := Classical.choice (exists_sdata f)
  D.phi T hST f d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁

theorem sce_le_ext0 {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {c e : VF M}
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (x : Fin n → VF M) :
    (sce_le hST hcT heT).trans (base_subset_ext0 T x) =
      sce_le (hST.trans (base_subset_ext0 T x)) (base_subset_ext0 T x hcT) (base_subset_ext0 T x heT) := rfl

/-- **Lemma A: the box does not matter**, if it contains the support of `f`. -/
theorem phi_box (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) (r e e' : VF M) (hr0 : r ≠ 0)
    (he0 : e ≠ 0) (he'0 : e' ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (he'T : e'.val ∈ (T.C.base : Set M)) (hsupp : ∀ x, ¬ InBox e x → valueKCC f x = 0)
    (hee : Valued.v e ≤ Valued.v e') :
    D.phi T hST f r e hr0 he0 hrT heT = D.phi T hST f r e' hr0 he'0 hrT he'T := by
  unfold phi
  congr 2
  refine ifn_ext_valAt fun x => ?_
  set T' := ext0 T x
  have h := base_subset_ext0 T x
  rw [ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_ifnBc, ifnBc_ifnBc]
  by_cases hx : InBox e x
  · congr 1
    exact D.compat T' (hST.trans h) r r e e' hr0 hr0 he0 he'0 (h hrT) (h hrT) (h heT) (h he'T) rfl x
      (coord_mem_ext0 (S := T) x) hx (fun i => (hx i).trans hee)
  · have h0 : valAt (ifnBc h f) x (coord_mem_ext0 (S := T) x) = 0 := by
      rw [← valueKCC_eq_valAt]; exact hsupp x hx
    rw [h0, zero_mul, zero_mul]

/-- **Lemma B: the radius does not matter**: for `f` constant at radius `|r|`, supported in the box `|x| ≤ |e|`,
and `|r'| ≤ |r| ≤ |e|`, the radii `v(r')` and `v(r)` give the same value (coherence and averaging). -/
theorem phi_radius (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) (r r' e : VF M)
    (hr0 : r ≠ 0) (hr'0 : r' ≠ 0) (he0 : e ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (hr'T : r'.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (hc : ConstAt r f)
    (hsupp : ∀ x, ¬ InBox e x → valueKCC f x = 0) (hrr : Valued.v r' ≤ Valued.v r) (hre : Valued.v r ≤ Valued.v e) :
    D.phi T hST f r' e hr'0 he0 hr'T heT = D.phi T hST f r e hr0 he0 hrT heT := by
  set g' := mulIFn T n f (ifnBc (sce_le hST hr'T heT) (D.fam r' e hr'0 he0)) with hg'
  set g := mulIFn T n f (ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he0)) with hg
  have hconv : convIFn T n g' (indBall T 0 r hr0 (fun _ => T.zero_mem_base) hrT) =
      toKCC T (oPow' T n r' hr'0 hr'T) • g := by
    refine ifn_ext_valAt fun x => ?_
    have h := base_subset_ext0 T x
    have hx := coord_mem_ext0 (S := T) x
    set T' := ext0 T x with hT'
    rw [ifnBc_convIFn, ifnBc_indBall, valAt_convIFn_indBall, ifnBc_kccSmul, valAt_kccSmul, kccBc_oPow', hg', hg,
      ifnBc_mulIFn, ifnBc_ifnBc, ifnBc_mulIFn, ifnBc_ifnBc, valAt_mulIFn]
    set c := valAt (ifnBc h f) x hx with hcdef
    have hfB : mulIFn T' n (ifnBc h f) (indBall T' x r hr0 hx (h hrT)) = c • indBall T' x r hr0 hx (h hrT) := by
      refine ifn_ext_valAt fun y => ?_
      have h' := base_subset_ext0 T' y
      have hy := coord_mem_ext0 (S := T') y
      rw [ifnBc_mulIFn, valAt_mulIFn, ifnBc_kccSmul, valAt_kccSmul, ifnBc_indBall]
      by_cases hyx : ∀ i, Valued.v (y i - x i) < Valued.v r
      · rw [valAt_indBall_mem _ _ _ _ _ _ _ hyx, mul_one, mul_one, ifnBc_ifnBc,
          hc (ext0 T' y) (h.trans h') y x hy (fun i => h' (hx i)) hyx, ← ifnBc_ifnBc h h', valAt_ifnBc]
      · rw [valAt_indBall_not_mem _ _ _ _ _ _ _ hyx, mul_zero, mul_zero]
    rw [mulIFn_assoc, mulIFn_comm (ifnBc _ (D.fam r' e hr'0 he0)), ← mulIFn_assoc, hfB, mulIFn_kccSmul_left,
      integralIFn_smul]
    by_cases hxe : InBox e x
    · rw [← D.coh T' (hST.trans h) r r' e hr0 hr'0 he0 (h hrT) (h hr'T) (h heT) x hx hrr hxe hre]
      ring
    · have h0 : c = 0 := by rw [hcdef, ← valueKCC_eq_valAt]; exact hsupp x hxe
      rw [h0, zero_mul, zero_mul, mul_zero]
  have h1 : toKCC T (cPow T n r' hr'0 hr'T) * toKCC T (oPow' T n r' hr'0 hr'T) = 1 := by
    rw [← map_mul, mul_comm, oPow'_mul_cPow, map_one]
  unfold phi
  rw [← hg', ← hg, averaging_ball g' r hr0 hrT, hconv, integralIFn_smul]
  linear_combination (toKCC T (cPow T n r hr0 hrT) * integralIFn T n g) * h1

/-- **Definition 5.5 is well defined**: any radius of constancy and any box containing the support give the
same value. -/
theorem phi_indep (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) (r₁ e₁ r₂ e₂ : VF M)
    (hr₁ : r₁ ≠ 0) (he₁ : e₁ ≠ 0) (hr₂ : r₂ ≠ 0) (he₂ : e₂ ≠ 0) (hr₁T : r₁.val ∈ (T.C.base : Set M))
    (he₁T : e₁.val ∈ (T.C.base : Set M)) (hr₂T : r₂.val ∈ (T.C.base : Set M)) (he₂T : e₂.val ∈ (T.C.base : Set M))
    (hs₁ : ∀ x, ¬ InBox e₁ x → valueKCC f x = 0) (hc₁ : ConstAt r₁ f)
    (hs₂ : ∀ x, ¬ InBox e₂ x → valueKCC f x = 0) (hc₂ : ConstAt r₂ f) :
    D.phi T hST f r₁ e₁ hr₁ he₁ hr₁T he₁T = D.phi T hST f r₂ e₂ hr₂ he₂ hr₂T he₂T := by
  obtain ⟨e₀, he₀, he₀T, h1, h2⟩ := exists_big e₁ e₂ he₁ he₂ he₁T he₂T
  obtain ⟨ρ, hρ, hρT, h3, h4⟩ := exists_big r₁ r₂ hr₁ hr₂ hr₁T hr₂T
  obtain ⟨e, he, heT, h5, h6⟩ := exists_big e₀ ρ he₀ hρ he₀T hρT
  obtain ⟨r, hr, hrT, h7, h8⟩ := exists_small r₁ r₂ hr₁ hr₂ hr₁T hr₂T
  have hs : ∀ (e' : VF M), Valued.v e' ≤ Valued.v e → (∀ x, ¬ InBox e' x → valueKCC f x = 0) →
      ∀ x, ¬ InBox e x → valueKCC f x = 0 := fun e' hle hs' x hx =>
    hs' x (fun hx' => hx (fun i => (hx' i).trans hle))
  rw [D.phi_box T hST f r₁ e₁ e hr₁ he₁ he hr₁T he₁T heT hs₁ (h1.trans h5),
    D.phi_box T hST f r₂ e₂ e hr₂ he₂ he hr₂T he₂T heT hs₂ (h2.trans h5),
    ← D.phi_radius T hST f r₁ r e hr₁ hr he hr₁T hrT heT hc₁ (hs e₁ (h1.trans h5) hs₁) h7 ((h3.trans h6)),
    ← D.phi_radius T hST f r₂ r e hr₂ hr he hr₂T hrT heT hc₂ (hs e₂ (h2.trans h5) hs₂) h8 ((h4.trans h6))]

theorem suppIn_box {T : Setting M} {e : VF M} {f : IFn T n} (h : SuppIn e f) : ∀ x, ¬ InBox e x → valueKCC f x = 0 :=
  fun x hx => h x (fun h' => hx (fun i => le_of_lt (h' i)))

/-- **The functional computed with any admissible radius and box.** -/
theorem funct_eq (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) (r e : VF M) (hr : r ≠ 0)
    (he : e ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (hs : ∀ x, ¬ InBox e x → valueKCC f x = 0) (hc : ConstAt r f) :
    D.funct T hST f = D.phi T hST f r e hr he hrT heT := by
  unfold funct
  set d := Classical.choice (exists_sdata f)
  exact D.phi_indep T hST f _ _ _ _ _ _ _ _ _ _ _ _ (suppIn_box d.supp) d.const hs hc

/-- **`𝔡'(𝟙_{𝔬(a, v(c))}) = 𝔡(a, v(c))`** (the remark after Definition 5.5). -/
theorem funct_indBall (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) (hce : Valued.v c ≤ Valued.v e) :
    D.funct T hST (indBall T a c hc ha hcT) = D.val T hST a ha c hc hcT e he heT := by
  rw [D.funct_eq T hST _ c e hc he hcT heT (indBall_supp_box a c hc ha hcT e hae hce) (constAt_indBall a c hc ha hcT)]
  unfold phi
  rw [← D.coh T hST c c e hc hc he hcT hcT heT a ha le_rfl hae hce, ← mul_assoc, ← map_mul, mul_comm (cPow T n c hc hcT),
    oPow'_mul_cPow, map_one, one_mul]
  rfl

end Dist

/-- **A distribution is determined by its functional**: two distributions with the same `𝔡'` over every
`T ⊇ S` are equal. -/
theorem Dist.ext_funct {S : Setting M} {n : ℕ} {D₁ D₂ : Dist S n}
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n), D₁.funct T hST f = D₂.funct T hST f) :
    D₁ = D₂ := by
  have hfam : ∀ (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0), D₁.fam c e hc he = D₂.fam c e hc he := by
    intro c e hc he
    refine ifn_ext_valAt fun x => ?_
    have h₀ := base_subset_ext0 (sce S c e) x
    have hx := coord_mem_ext0 (S := sce S c e) x
    have hST' : (S.C.base : Set M) ⊆ (ext0 (sce S c e) x).C.base := (base_subset_ext0 S (pt2 c e)).trans h₀
    have hcT := h₀ (c_mem_sce S c e)
    have heT := h₀ (e_mem_sce S c e)
    by_cases hxe : InBox e x
    · obtain ⟨e', he', he'T, h1, h2⟩ := exists_big e c he hc heT hcT
      have v₁ : valAt (ifnBc h₀ (D₁.fam c e hc he)) x hx = D₁.val _ hST' x hx c hc hcT e he heT := rfl
      have v₂ : valAt (ifnBc h₀ (D₂.fam c e hc he)) x hx = D₂.val _ hST' x hx c hc hcT e he heT := rfl
      have hxe' : InBox e' x := fun i => (hxe i).trans h1
      rw [v₁, v₂, D₁.val_indep _ hST' x hx c c hc hc hcT hcT rfl e e' he he' heT he'T hxe hxe',
        D₂.val_indep _ hST' x hx c c hc hc hcT hcT rfl e e' he he' heT he'T hxe hxe',
        ← D₁.funct_indBall _ hST' x hx c hc hcT e' he' he'T hxe' h2,
        ← D₂.funct_indBall _ hST' x hx c hc hcT e' he' he'T hxe' h2, h]
    · rw [← valueKCC_eq_valAt, ← valueKCC_eq_valAt, D₁.vanish c e hc he x hxe, D₂.vanish c e hc he x hxe]
  cases D₁ with
  | mk fam₁ v₁ c₁ i₁ co₁ u₁ =>
    cases D₂ with
    | mk fam₂ v₂ c₂ i₂ co₂ u₂ =>
      have : fam₁ = fam₂ := funext fun c => funext fun e => funext fun hc => funext fun he => hfam c e hc he
      subst this
      rfl

end FourierSection5.Bdd
