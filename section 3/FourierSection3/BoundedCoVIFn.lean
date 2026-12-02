import FourierSection3.BoundedFubiniIFn

/-!
# Section 3 over `KRC^⋄`: change of variables on `ifn(VFⁿ)`

For the morphisms of `μ_Γ VF^⋄` available in the bounded setting (translations, scalings, shears;
compositions give all linear maps with coefficients in `VF(S)` that are products of these):

* `translateIFn w`: `f ↦ f(· - w)`, **`integralIFn_translate`**: `∫ f(x - w) dx = ∫ f`;
* `unaryIFn i j c e`: `f ↦ f ∘ φ⁻¹` for `φ : x ↦ x[i := c xᵢ + e xⱼ]`,
  **`integralIFn_unary`**: `∫ f(φ⁻¹ x) dx = 𝐣_{v(c)} ∫ f`.

Both are read off the slices at `d`, where they are Section 2's change of variables over `S⁰⟨d⟩`.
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

section CoV

variable {S : Setting M} {n : ℕ}

/-! ### Translations -/

/-- The displacement `(0, w)`. -/
abbrev wX (w : Fin n → VF M) : Fin (1 + n) → VF M := Fin.append (cst 0) w

theorem wX_mem {T : Setting M} {w : Fin n → VF M} (hw : ∀ j, (w j).val ∈ (T.C.base : Set M)) :
    ∀ j, (wX w j).val ∈ (T.C.base : Set M) := by
  intro j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · show (Fin.append (cst (0 : VF M)) w (Fin.castAdd n l)).val ∈ _
    rw [Fin.append_left]; exact T.zero_mem_base
  · show (Fin.append (cst (0 : VF M)) w (Fin.natAdd 1 l)).val ∈ _
    rw [Fin.append_right]; exact hw l

theorem append_sub_wX (d : Fin 1 → VF M) (x w : Fin n → VF M) :
    Fin.append d x - wX w = Fin.append d (x - w) := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · show Fin.append d x (Fin.castAdd n l) - Fin.append (cst (0 : VF M)) w (Fin.castAdd n l) =
      Fin.append d (x - w) (Fin.castAdd n l)
    rw [Fin.append_left, Fin.append_left, Fin.append_left, sub_zero]
  · show Fin.append d x (Fin.natAdd 1 l) - Fin.append (cst (0 : VF M)) w (Fin.natAdd 1 l) =
      Fin.append d (x - w) (Fin.natAdd 1 l)
    rw [Fin.append_right, Fin.append_right, Fin.append_right]
    rfl

variable (S)

/-- `F(d, x) ↦ F(d, x - w)`. -/
def translateX (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (F : S.Fun (1 + n)) :
    S.Fun (1 + n) :=
  Setting.Fun.translate S (wX w) (wX_mem hw) F

variable {S}

theorem translateX_value (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (F : S.Fun (1 + n))
    (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (translateX S w hw F) (Fin.append d x))
      (Setting.Fun.value S F (Fin.append d (x - w))) := by
  have h := Setting.Fun.translate_value (S := S) (wX w) (wX_mem hw) F (Fin.append d x)
  rw [append_sub_wX] at h
  exact h

theorem translate_params {T : Setting M} {w : Fin n → VF M} (hw : ∀ j, (w j).val ∈ (T.C.base : Set M))
    {k : ℕ} (p : Fin k → VF M) (q : Fin n → VF M) :
    ∀ b ∈ Bounded.adjoinPt (T.C.base : Set M) (Fin.append p (q - w)),
      (Bounded.adjoinPt (T.C.base : Set M) (Fin.append p q)).Definable₁ LRV {b} := by
  set Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append p q)
  refine adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ (append_closure ?_ ?_)
  · intro i
    exact subset_cl Y (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩)
  · intro i
    exact vf_sub_mem_closure' (subset_cl Y (Or.inr ⟨Fin.natAdd k i, by simp [vfValues, Fin.append_right]⟩))
      (subset_cl Y (Or.inl (hw i)))

theorem firstInv_translateX {W : Set (VF M)} (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M))
    {F : S.Fun (1 + n)} (hF : FirstInv S W F) : FirstInv S W (translateX S w hw F) := by
  intro d d' x h
  exact ((translateX_value w hw F d x).trans (hF d d' (x - w) h)
    (fun b hb => (translate_params hw d x b hb).mono Set.subset_union_left)).trans
    (translateX_value w hw F d' x).symm (fun b hb => (translate_params hw d' x b hb).mono Set.subset_union_right)

theorem leb_translateX (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (F : S.Fun (1 + n)) :
    leb (translateX S w hw F) = leb F := by
  refine pint_eq_of_slices _ _ (fun d => ?_)
  have hwT : ∀ j, (w j).val ∈ ((ext0 S d).C.base : Set M) := fun j => base_subset_ext0 S d (hw j)
  have hsl : Setting.Fun.slice (n := 1) (m := n) S.reduce d (translateX S w hw F) =
      Setting.Fun.translate (ext0 S d) w hwT (Setting.Fun.slice (n := 1) (m := n) S.reduce d F) := by
    refine slice_eq_of_agr _ d _ (fun x => ?_)
    have e1 := translateX_value w hw F d x
    have e2 : Agr S.hc (Setting.Fun.value (ext0 S d) (Setting.Fun.translate (ext0 S d) w hwT
        (Setting.Fun.slice (n := 1) (m := n) S.reduce d F)) x)
        (Setting.Fun.value (ext0 S d) (Setting.Fun.slice (n := 1) (m := n) S.reduce d F) (x - w)) :=
      Setting.Fun.translate_value (S := ext0 S d) w hwT _ x
    have e3 := slice_agr (n := 1) (m := n) F d (x - w)
    have hp : ∀ b ∈ Bounded.adjoinPt ((ext0 S d).C.base : Set M) (x - w),
        (Bounded.adjoinPt ((ext0 S d).C.base : Set M) x).Definable₁ LRV {b} := by
      refine adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ (fun i => ?_)
      exact vf_sub_mem_closure' (subset_cl _ (coord_mem_adjoinPt x i)) (subset_cl _ (Or.inl (hwT i)))
    refine e1.trans (e3.symm.trans e2.symm (fun b hb => (hp b hb).mono Set.subset_union_right))
      (fun b hb => (translate_params hw d x b hb).mono Set.subset_union_left)
  rw [hsl, Setting.Fun.integral_translate]

end CoV

section CoVUnary

variable {S : Setting M} {n : ℕ}

theorem natAdd_inj' {a b : Fin n} (h : (Fin.natAdd 1 a : Fin (1 + n)) = Fin.natAdd 1 b) : a = b :=
  Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega)

theorem natAdd_ne {i j : Fin n} (hij : j ≠ i) : (Fin.natAdd 1 j : Fin (1 + n)) ≠ Fin.natAdd 1 i :=
  fun h => hij (natAdd_inj' h)

theorem unaryPt_X (i j : Fin n) (c e : VF M) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Bounded.unaryPt (Fin.natAdd 1 i) (Fin.natAdd 1 j) c e (Fin.append d x) =
      Fin.append d (Bounded.unaryPt i j c e x) := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · have hne : (Fin.castAdd n l : Fin (1 + n)) ≠ Fin.natAdd 1 i := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [Bounded.unaryPt]
    rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left]
  · simp only [Bounded.unaryPt]
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
      simp only [Fin.append_right, Function.update_self]
    · rw [Function.update_of_ne (fun h => hl (natAdd_inj' h)), Fin.append_right, Fin.append_right,
        Function.update_of_ne hl]

variable (S)

/-- `F(d, x) ↦ F(d, φ⁻¹ x)` for `φ : x ↦ x[i := c xᵢ + e xⱼ]`. -/
def unaryX (i j : Fin n) (hij : j ≠ i) (c e : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) (F : S.Fun (1 + n)) : S.Fun (1 + n) :=
  Setting.Fun.unary S (Fin.natAdd 1 i) (Fin.natAdd 1 j) (natAdd_ne hij) c e hc0 hcS heS F

variable {S}

theorem unaryX_value (i j : Fin n) (hij : j ≠ i) (c e : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (unaryX S i j hij c e hc0 hcS heS F) (Fin.append d x))
      (Setting.Fun.value S F (Fin.append d (Bounded.unaryPt i j c e x))) := by
  have h := Setting.Fun.unary_value (S := S) (Fin.natAdd 1 i) (Fin.natAdd 1 j) (natAdd_ne hij) c e hc0 hcS heS F
    (Fin.append d x)
  rw [unaryPt_X] at h
  exact h

theorem unary_params {T : Setting M} (i j : Fin n) {c e : VF M} (hcS : c.val ∈ (T.C.base : Set M))
    (heS : e.val ∈ (T.C.base : Set M)) {k : ℕ} (p : Fin k → VF M) (q : Fin n → VF M) :
    ∀ b ∈ Bounded.adjoinPt (T.C.base : Set M) (Fin.append p (Bounded.unaryPt i j c e q)),
      (Bounded.adjoinPt (T.C.base : Set M) (Fin.append p q)).Definable₁ LRV {b} := by
  set Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append p q)
  have hq : ∀ l, (q l).val ∈ cl Y := fun l => subset_cl Y (Or.inr ⟨Fin.natAdd k l, by simp [vfValues, Fin.append_right]⟩)
  refine adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ (append_closure ?_ ?_)
  · intro l
    exact subset_cl Y (Or.inr ⟨Fin.castAdd n l, by simp [vfValues, Fin.append_left]⟩)
  · intro l
    simp only [Bounded.unaryPt]
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
      have hci : (c⁻¹).val ∈ cl Y := subset_cl Y (Or.inl (T.inv_mem_base hcS))
      exact vf_mul_mem_closure' hci (vf_sub_mem_closure' (hq l) (vf_mul_mem_closure' (subset_cl Y (Or.inl heS)) (hq j)))
    · rw [Function.update_of_ne hl]; exact hq l

theorem firstInv_unaryX {W : Set (VF M)} (i j : Fin n) (hij : j ≠ i) (c e : VF M) (hc0 : c ≠ 0)
    (hcS : c.val ∈ (S.C.base : Set M)) (heS : e.val ∈ (S.C.base : Set M)) {F : S.Fun (1 + n)}
    (hF : FirstInv S W F) : FirstInv S W (unaryX S i j hij c e hc0 hcS heS F) := by
  intro d d' x h
  exact ((unaryX_value i j hij c e hc0 hcS heS F d x).trans (hF d d' _ h)
    (fun b hb => (unary_params i j hcS heS d x b hb).mono Set.subset_union_left)).trans
    (unaryX_value i j hij c e hc0 hcS heS F d' x).symm
    (fun b hb => (unary_params i j hcS heS d' x b hb).mono Set.subset_union_right)

/-- `𝐣_{v(c)}` is compatible with base change. -/
theorem jac_bc {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (c : VF M) (hc0 : c ≠ 0)
    (hcS : c.val ∈ (S.C.base : Set M)) :
    Bounded.baseChangeKRC S.hc G hST (S.jac c hc0 hcS) = T.jac c hc0 (hST hcS) := by
  show Bounded.toKRC S.hc G _ (Bounded.baseChange S.hc G hST (Bounded.cls S.hc (Bounded.ptObj S.hc _))) =
    Bounded.toKRC T.hc G _ (Bounded.cls T.hc (Bounded.ptObj T.hc _))
  rw [Bounded.baseChange_cls]
  exact congrArg _ (congrArg _ (Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)))

theorem leb_unaryX (i j : Fin n) (hij : j ≠ i) (c e : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) (F : S.Fun (1 + n)) :
    leb (unaryX S i j hij c e hc0 hcS heS F) = S.jac c hc0 hcS • leb F := by
  refine Setting.Fun.ext fun d => Agr.eq ?_
  set T := ext0 S d with hT
  have hcT : c.val ∈ (T.C.base : Set M) := base_subset_ext0 S d hcS
  have heT : e.val ∈ (T.C.base : Set M) := base_subset_ext0 S d heS
  have hsl : Setting.Fun.slice (n := 1) (m := n) S.reduce d (unaryX S i j hij c e hc0 hcS heS F) =
      Setting.Fun.unary T i j hij c e hc0 hcT heT (Setting.Fun.slice (n := 1) (m := n) S.reduce d F) := by
    refine slice_eq_of_agr _ d _ (fun x => ?_)
    have e1 := unaryX_value i j hij c e hc0 hcS heS F d x
    have e2 : Agr S.hc (Setting.Fun.value T (Setting.Fun.unary T i j hij c e hc0 hcT heT
        (Setting.Fun.slice (n := 1) (m := n) S.reduce d F)) x)
        (Setting.Fun.value T (Setting.Fun.slice (n := 1) (m := n) S.reduce d F) (Bounded.unaryPt i j c e x)) :=
      Setting.Fun.unary_value (S := T) i j hij c e hc0 hcT heT _ x
    have e3 := slice_agr (n := 1) (m := n) F d (Bounded.unaryPt i j c e x)
    have hp : ∀ b ∈ Bounded.adjoinPt (T.C.base : Set M) (Bounded.unaryPt i j c e x),
        (Bounded.adjoinPt (T.C.base : Set M) x).Definable₁ LRV {b} := by
      have h0 := unary_params (k := 0) i j hcT heT (Fin.elim0) x
      intro b hb
      have hb' : b ∈ Bounded.adjoinPt (T.C.base : Set M) (Fin.append Fin.elim0 (Bounded.unaryPt i j c e x)) := by
        rcases hb with hb | ⟨l, rfl⟩
        · exact Or.inl hb
        · exact Or.inr ⟨Fin.natAdd 0 l, by simp [vfValues, Fin.append_right]⟩
      refine (h0 b hb').mono ?_
      rintro z (hz | ⟨l, rfl⟩)
      · exact Or.inl hz
      · refine Fin.addCases (fun l' => l'.elim0) (fun l' => ?_) l
        exact Or.inr ⟨l', by simp [vfValues, Fin.append_right]⟩
    refine e1.trans (e3.symm.trans e2.symm (fun b hb => (hp b hb).mono Set.subset_union_right))
      (fun b hb => (unary_params i j hcS heS d x b hb).mono Set.subset_union_left)
  have h1 := pint_agr_slice (n := 1) (m := n) (unaryX S i j hij c e hc0 hcS heS F) d
  rw [hsl, Setting.Fun.integral_unary, ← jac_bc (base_subset_ext0 S d) c hc0 hcS] at h1
  have h2 := pint_agr_slice (n := 1) (m := n) F d
  rw [smul_value]
  refine h1.trans ((Agr.scalar _ _ _).mul h2.symm) (fun b hb => (ext0_definable S d b hb).mono Set.subset_union_left)

end CoVUnary

/-! ### On `ifn(VFⁿ)` -/

section CoVIFn

variable {S : Setting M} {n : ℕ}

theorem translateX_add (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (F F' : S.Fun (1 + n)) :
    translateX S w hw (F + F') = translateX S w hw F + translateX S w hw F' := by
  induction F using Quotient.inductionOn with | _ R => ?_
  induction F' using Quotient.inductionOn with | _ R' => ?_
  refine congrArg (Quotient.mk (Bounded.repSetoid S.hc G (S.C.base : Set M) (1 + n))) ?_
  simp only [Bounded.Rep.push, Bounded.Rep.add, List.map_append]

theorem unaryX_add (i j : Fin n) (hij : j ≠ i) (c e : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) (F F' : S.Fun (1 + n)) :
    unaryX S i j hij c e hc0 hcS heS (F + F') = unaryX S i j hij c e hc0 hcS heS F + unaryX S i j hij c e hc0 hcS heS F' := by
  induction F using Quotient.inductionOn with | _ R => ?_
  induction F' using Quotient.inductionOn with | _ R' => ?_
  refine congrArg (Quotient.mk (Bounded.repSetoid S.hc G (S.C.base : Set M) (1 + n))) ?_
  simp only [Bounded.Rep.push, Bounded.Rep.add, List.map_append]

theorem unaryX_smul (i j : Fin n) (hij : j ≠ i) (c e : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) (r : KR S) (F : S.Fun (1 + n)) :
    unaryX S i j hij c e hc0 hcS heS (r • F) = r • unaryX S i j hij c e hc0 hcS heS F := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, x, rfl⟩ := exists_append p
  refine Agr.eq ?_
  have e1 := unaryX_value i j hij c e hc0 hcS heS (r • F) d x
  rw [smul_value] at e1
  rw [smul_value]
  exact e1.trans ((Agr.scalar _ _ r).mul (unaryX_value i j hij c e hc0 hcS heS F d x).symm)
    (fun b hb => (unary_params i j hcS heS d x b hb).mono Set.subset_union_left)

theorem translateX_smul (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (r : KR S)
    (F : S.Fun (1 + n)) : translateX S w hw (r • F) = r • translateX S w hw F := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, x, rfl⟩ := exists_append p
  refine Agr.eq ?_
  have e1 := translateX_value w hw (r • F) d x
  rw [smul_value] at e1
  rw [smul_value]
  exact e1.trans ((Agr.scalar _ _ r).mul (translateX_value w hw F d x).symm)
    (fun b hb => (translate_params hw d x b hb).mono Set.subset_union_left)

variable (S n)

variable (S : Setting M) (n : ℕ)

/-- **Translation** `f ↦ f(· - w)` on `ifn(VFⁿ)`. -/
def translateIFn (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) : IFn S n →ₗ[KR S] IFn S n :=
  (irepO S n).mapQ (irepO S n)
    { toFun := fun F => ⟨translateX S w hw F.1, firstInv_translateX w hw F.2⟩
      map_add' := fun F F' => Subtype.ext (translateX_add w hw F.1 F'.1)
      map_smul' := fun c F => Subtype.ext (translateX_smul w hw c F.1) }
    (fun _ hF => firstInv_translateX w hw hF)

/-- **Scaling or shear** `f ↦ f ∘ φ⁻¹` on `ifn(VFⁿ)`, `φ : x ↦ x[i := c xᵢ + e xⱼ]`. -/
def unaryIFn (i j : Fin n) (hij : j ≠ i) (c e : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) : IFn S n →ₗ[KR S] IFn S n :=
  (irepO S n).mapQ (irepO S n)
    { toFun := fun F => ⟨unaryX S i j hij c e hc0 hcS heS F.1, firstInv_unaryX i j hij c e hc0 hcS heS F.2⟩
      map_add' := fun F F' => Subtype.ext (unaryX_add i j hij c e hc0 hcS heS F.1 F'.1)
      map_smul' := fun r F => Subtype.ext (unaryX_smul i j hij c e hc0 hcS heS r F.1) }
    (fun _ hF => firstInv_unaryX i j hij c e hc0 hcS heS hF)

variable {S n}

/-- **Change of variables for translations** on `ifn`: `∫ f(x - w) dx = ∫ f`. -/
theorem integralIFn_translate (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (f : IFn S n) :
    integralIFn S n (translateIFn S n w hw f) = integralIFn S n f := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  show integralIFn S n (Submodule.Quotient.mk ⟨translateX S w hw F.1, _⟩) = _
  rw [integralIFn_mk, integralIFn_mk]
  exact congrArg _ (Subtype.ext (leb_translateX w hw F.1))

/-- **Change of variables for scalings and shears** on `ifn`: `∫ f(φ⁻¹ x) dx = 𝐣_{v(c)} ∫ f`. -/
theorem integralIFn_unary (i j : Fin n) (hij : j ≠ i) (c e : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M))
    (heS : e.val ∈ (S.C.base : Set M)) (f : IFn S n) :
    integralIFn S n (unaryIFn S n i j hij c e hc0 hcS heS f) = S.jac c hc0 hcS • integralIFn S n f := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [← LinearMap.map_smul, ← Submodule.Quotient.mk_smul]
  show integralIFn S n (Submodule.Quotient.mk ⟨unaryX S i j hij c e hc0 hcS heS F.1, _⟩) = _
  rw [integralIFn_mk, integralIFn_mk]
  exact congrArg _ (Subtype.ext ((leb_unaryX i j hij c e hc0 hcS heS F.1).trans (leb_smul _ _).symm))

end CoVIFn

end FourierSection3.Bdd
