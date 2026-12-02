import FourierSection3.BoundedLibrary

/-!
# Section 4 over `KRC^⋄`: multiplication by a character, and the transform at a point of the base

Section 4 rebuilt over the bounded coefficient ring `KRC^⋄` (namespace `FourierSection4.Bdd`,
on Section 3's `FourierSection3.Bdd`). A function `f ∈ ifn(VFⁿ)` has a representative `F(d, x)` on
`VF¹⁺ⁿ`, `𝔐`-invariant in `d` (`IRep`). For `b ∈ VF(S)ⁿ`, the product `f · exp_b` is represented by
`F(d - Σ bᵢ xᵢ, x)`: the translation of `d` by `χ_b(x)`. It is the composite of `n` shears
`d ↦ d - bᵢ xᵢ` (`twistL`, `twist`), morphisms of `μ_Γ VF^⋄` with Jacobian `1`.

* `twist_value`: the value of the twisted function at `(d, x)` is the value of `F` at
  `(d - Σ bᵢ xᵢ, x)`.
* `firstInv_twist`: invariance in `d` is preserved; so the twist acts on `ifn(VFⁿ)` (`twistIFn`).
* `twist_integral`: `∫ twist F = ∫ F`.
* **`fourierAt b : ifn(VFⁿ) →ₗ[KRC^⋄] KCC^⋄`**, `f̂(b) = ∫ f exp_b` (Definition 4.1 at a point of the base).
  In the bounded setting every representative has bounded support, so `f exp_b` is integrable
  (Lemma 4.2) and its integral depends only on `f` (Remark 4.3, `KRC^⋄`-linearity).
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

/-! ### `𝐣_{v(1)} = 1` -/

section Jac

theorem finiteValue_one' (h : (1 : VF M) ≠ 0) : finiteValue (1 : VF M) h = 1 := by
  refine Subtype.ext ?_
  show Values.vfValueHom (1 : VF M) = Values.gammaValHom 1
  rw [map_one, map_one]

/-- **`𝐣_{v(1)} = 1`.** -/
theorem jac_one (T : Setting M) : T.jac 1 one_ne_zero T.one_mem_base = 1 := by
  show Bounded.toKRC T.hc G _ (Bounded.cls T.hc (Bounded.ptObj T.hc _)) = 1
  rw [ptObj_of_eq_one T.hc _ (finiteValue_one' _)]
  rw [show (Bounded.cls T.hc (Bounded.pointObject T.hc (T.C.base : Set M)) : Bounded.KD T.hc G _) = 1 from
    ringClass_one G T.hc _, map_one]

end Jac

/-! ### The point map of the twist -/

section TwistPt

variable {n : ℕ}

/-- The index of `d` in `(d, x)`. -/
abbrev dI (n : ℕ) : Fin (1 + n) := Fin.castAdd n 0

/-- The index of `xᵢ` in `(d, x)`. -/
abbrev xI (i : Fin n) : Fin (1 + n) := Fin.natAdd 1 i

theorem xI_ne_dI (i : Fin n) : xI i ≠ dI n := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
  omega

theorem unaryPt_tw (c : VF M) (i : Fin n) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Bounded.unaryPt (dI n) (xI i) (1 : VF M) c (Fin.append d x) = Fin.append (cst (d 0 - c * x i)) x := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · rw [Subsingleton.elim l 0]
    simp only [Bounded.unaryPt, Function.update_self, Fin.append_left, Fin.append_right]
    simp
  · have hne : (Fin.natAdd 1 l : Fin (1 + n)) ≠ dI n := xI_ne_dI l
    simp only [Bounded.unaryPt]
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

/-- The point map of `twistL`. -/
def twPt (b : Fin n → VF M) : List (Fin n) → (Fin (1 + n) → VF M) → Fin (1 + n) → VF M
  | [], y => y
  | i :: l, y => twPt b l (Bounded.unaryPt (dI n) (xI i) (1 : VF M) (b i) y)

theorem twPt_append (b : Fin n → VF M) (l : List (Fin n)) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    twPt b l (Fin.append d x) = Fin.append (cst (d 0 - (l.map fun i => b i * x i).sum)) x := by
  induction l generalizing d with
  | nil =>
    show Fin.append d x = _
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
    simp
  | cons i l ih =>
    show twPt b l (Bounded.unaryPt (dI n) (xI i) (1 : VF M) (b i) (Fin.append d x)) = _
    rw [unaryPt_tw, ih]
    congr 1
    funext j
    simp only [cst, List.map_cons, List.sum_cons]
    ring

theorem sum_finRange_eq (b x : Fin n → VF M) :
    ((List.finRange n).map fun i => b i * x i).sum = ∑ i, b i * x i :=
  (Fin.sum_univ_def _).symm

end TwistPt

/-! ### The twist of a function -/

section Twist

variable (S : Setting M) {n : ℕ} (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S.C.base : Set M))

/-- **The composite of the shears** `d ↦ d - bᵢ xᵢ` for `i` in a list. -/
def twistL : List (Fin n) → S.Fun (1 + n) → S.Fun (1 + n)
  | [], F => F
  | i :: l, F => Setting.Fun.unary S (dI n) (xI i) (xI_ne_dI i) 1 (b i) one_ne_zero S.one_mem_base (hb i)
      (twistL l F)

/-- **The twist** `F(d, x) ↦ F(d - Σ bᵢ xᵢ, x)`: multiplication by `exp_b`. -/
def twist (F : S.Fun (1 + n)) : S.Fun (1 + n) := twistL S b hb (List.finRange n) F

variable {S}

include hb

theorem twPt_cl {Y : Set M} (hB : (S.C.base : Set M) ⊆ cl Y) (l : List (Fin n)) (y : Fin (1 + n) → VF M)
    (hy : ∀ i, (y i).val ∈ cl Y) : ∀ i, (twPt b l y i).val ∈ cl Y := by
  induction l generalizing y with
  | nil => exact hy
  | cons i l ih => exact ih _ (unaryPt_cl 1 (b i) S S.one_mem_base (hb i) hB _ _ y hy)

theorem twPt_params (l : List (Fin n)) (y : Fin (1 + n) → VF M) :
    ∀ c ∈ Bounded.adjoinPt (S.C.base : Set M) (twPt b l y),
      (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {c} :=
  adjoinPt_definable (Bounded.subset_adjoinPt _ y) _
    (twPt_cl b hb (fun c hc => subset_cl _ (Or.inl hc)) l y (fun i => subset_cl _ (coord_mem_adjoinPt y i)))

theorem twistL_value (l : List (Fin n)) (F : S.Fun (1 + n)) (y : Fin (1 + n) → VF M) :
    Agr S.hc (Setting.Fun.value S (twistL S b hb l F) y) (Setting.Fun.value S F (twPt b l y)) := by
  induction l generalizing y with
  | nil => exact Agr.refl _
  | cons i l ih =>
    have h : Agr S.hc (Setting.Fun.value S (twistL S b hb (i :: l) F) y)
        (Setting.Fun.value S (twistL S b hb l F) (Bounded.unaryPt (dI n) (xI i) (1 : VF M) (b i) y)) :=
      Setting.Fun.unary_value (S := S) (dI n) (xI i) (xI_ne_dI i) 1 (b i) one_ne_zero S.one_mem_base (hb i)
        (twistL S b hb l F) y
    refine h.trans (ih _) (fun c hc => ?_)
    refine adjoinPt_definable (fun c hc => Or.inl (Or.inl hc)) _ ?_ c hc
    exact unaryPt_cl 1 (b i) S S.one_mem_base (hb i) (fun c hc => subset_cl _ (Or.inl (Or.inl hc))) _ _ y
      (fun i => subset_cl _ (Or.inl (coord_mem_adjoinPt y i)))

/-- **The value of the twist**: `(f exp_b)(d, x) = F(d - Σ bᵢ xᵢ, x)`. -/
theorem twist_value (F : S.Fun (1 + n)) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (twist S b hb F) (Fin.append d x))
      (Setting.Fun.value S F (Fin.append (cst (d 0 - ∑ i, b i * x i)) x)) := by
  have h := twistL_value b hb (List.finRange n) F (Fin.append d x)
  rwa [twPt_append, sum_finRange_eq] at h

theorem twist_params (d : Fin 1 → VF M) (x : Fin n → VF M) :
    ∀ c ∈ Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst (d 0 - ∑ i, b i * x i)) x),
      (Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x)).Definable₁ LRV {c} := by
  have h := twPt_params b hb (List.finRange n) (Fin.append d x)
  rwa [twPt_append, sum_finRange_eq] at h

theorem twistL_integral (l : List (Fin n)) (F : S.Fun (1 + n)) :
    Setting.Fun.integral S (twistL S b hb l F) = Setting.Fun.integral S F := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    show Setting.Fun.integral S (Setting.Fun.unary S _ _ _ 1 (b i) one_ne_zero S.one_mem_base (hb i)
      (twistL S b hb l F)) = _
    rw [Setting.Fun.integral_unary, ih, jac_one, one_mul]

/-- **The twist preserves the integral** (the shears have Jacobian `1`). -/
theorem twist_integral (F : S.Fun (1 + n)) : Setting.Fun.integral S (twist S b hb F) = Setting.Fun.integral S F :=
  twistL_integral b hb _ F

theorem twist_add (F F' : S.Fun (1 + n)) : twist S b hb (F + F') = twist S b hb F + twist S b hb F' :=
  transform_add _ (twPt b (List.finRange n)) (twPt_params b hb _) (twistL_value b hb _) F F'

theorem twist_smul (r : KR S) (F : S.Fun (1 + n)) : twist S b hb (r • F) = r • twist S b hb F :=
  transform_smul _ (twPt b (List.finRange n)) (twPt_params b hb _) (twistL_value b hb _) r F

theorem twist_zero : twist S b hb (0 : S.Fun (1 + n)) = 0 := by
  have h := twist_smul b hb (0 : KR S) (0 : S.Fun (1 + n))
  rwa [zero_smul, zero_smul] at h

/-- **The twist preserves invariance in `d`.** -/
theorem firstInv_twist {W : Set (VF M)} {F : S.Fun (1 + n)} (hF : FirstInv S W F) :
    FirstInv S W (twist S b hb F) := by
  intro d d' x h
  have e1 := twist_value b hb F d x
  have e2 := twist_value b hb F d' x
  have hmid := hF (cst (d 0 - ∑ i, b i * x i)) (cst (d' 0 - ∑ i, b i * x i)) x (by
    simp only [cst]
    rw [show d 0 - ∑ i, b i * x i - (d' 0 - ∑ i, b i * x i) = d 0 - d' 0 by ring]
    exact h)
  refine (e1.trans hmid (fun c hc => (twist_params b hb d x c hc).mono Set.subset_union_left)).trans e2.symm
    (fun c hc => (twist_params b hb d' x c hc).mono Set.subset_union_right)

/-! ### The twist on `ifn` -/

variable (S)

/-- The twist on representatives. -/
def twistIRep : IRep S n →ₗ[KR S] IRep S n where
  toFun F := ⟨twist S b hb F.1, firstInv_twist b hb F.2⟩
  map_add' F F' := Subtype.ext (twist_add b hb F.1 F'.1)
  map_smul' r F := Subtype.ext (twist_smul b hb r F.1)

/-- **`f ↦ f exp_b`** on `ifn(VFⁿ)`. -/
def twistIFn : IFn S n →ₗ[KR S] IFn S n :=
  (irepO S n).mapQ (irepO S n) (twistIRep S b hb) (fun F hF => firstInv_twist b hb (W := ooSet) hF)

theorem twistIFn_mk (F : IRep S n) :
    twistIFn S b hb (Submodule.Quotient.mk F) = Submodule.Quotient.mk (twistIRep S b hb F) := rfl

/-- **The Fourier transform at a point `b` of the base**: `f̂(b) = ∫ f exp_b ∈ KCC^⋄` (Definition 4.1,
Lemma 4.2, Remark 4.3: well defined on classes and `KRC^⋄`-linear). -/
def fourierAt : IFn S n →ₗ[KR S] KCC S := (integralIFn S n).comp (twistIFn S b hb)

theorem fourierAt_mk (F : IRep S n) :
    fourierAt S b hb (Submodule.Quotient.mk F) =
      Ideal.Quotient.mk (fnVOIdeal S) ⟨leb (twist S b hb F.1), leb_inv (firstInv_twist b hb F.2)⟩ := rfl

end Twist

end FourierSection4.Bdd
