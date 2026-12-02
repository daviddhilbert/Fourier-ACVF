import FourierSection3.BoundedSlice

/-!
# Section 3 over `KRC^⋄`: the substitution `x ↦ w - x` and commutativity of the convolution

* `agr_via`: agreement through a common term closure (all intermediate values are compared over the
  term closure of one set of parameters).
* `jac_neg_one`: `𝐣_{v(-1)} = 1`.
* `integral_reflect`: over any setting, if `h'(x) = h(w - x)` for all `x` (with `w` in the base),
  then `∫ h' = ∫ h`. The proof goes through `VF²`: `(x, z) ↦ h(w - x) 𝟙_𝔐(z)` is obtained from
  `h(x) 𝟙_𝔐(z)` by a scaling by `-1` and a translation.
* `convFun_comm`: **the convolution is commutative.**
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

/-! ### Agreement through a term closure -/

/-- The term closure of a set of parameters. -/
abbrev cl (Y : Set M) : Set M := (Substructure.closure LRV Y : Set M)

theorem subset_cl (Y : Set M) : Y ⊆ cl Y := Substructure.subset_closure

theorem adjoinPt_sub_cl {S₀ Y : Set M} (hS : S₀ ⊆ cl Y) {n : ℕ} (p : Fin n → VF M)
    (hp : ∀ i, (p i).val ∈ cl Y) : Bounded.adjoinPt S₀ p ⊆ cl Y := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact hS hb
  · exact hp i

theorem agr_via {hc : CanonicalStructure.IsCanonical (M := M)} (Y : Set M) {A C : Set M}
    {x : Bounded.KRCD hc G A} {z : Bounded.KRCD hc G C} (hA : A ⊆ cl Y) (hC : C ⊆ cl Y)
    (hY : Y ⊆ A ∪ C) (h : Bounded.baseChangeKRC hc G hA x = Bounded.baseChangeKRC hc G hC z) :
    Agr hc x z :=
  agr_of_bc_eq hA hC (fun b hb => (definable_of_closure hb).mono hY) h

/-- A point `w` of the base as a point of `VF¹`. -/
abbrev cst (w : VF M) : Fin 1 → VF M := fun _ => w

/-! ### `𝐣_{v(-1)} = 1` -/

section Jac

theorem finiteValue_neg_one (h : (-1 : VF M) ≠ 0) : finiteValue (-1 : VF M) h = 1 := by
  refine Subtype.ext ?_
  show Values.vfValueHom (-1 : VF M) = Values.gammaValHom 1
  rw [vfValue_neg, map_one, map_one]

theorem ptObj_of_eq_one (hc : CanonicalStructure.IsCanonical (M := M)) {S : Set M} {γ : Gamma M}
    (hγ : Bounded.GammaNamed S γ) (h1 : γ = 1) : Bounded.ptObj hc hγ = Bounded.pointObject hc S := by
  subst h1
  refine Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun p hA hB => ?_)
  show gammaMapValue (Bounded.pointObject hc S).form ⟨p, hA⟩ * 1 = _
  rw [mul_one]
  rfl

/-- **`𝐣_{v(-1)} = 1`.** -/
theorem jac_neg_one (T : Setting M) :
    T.jac (-1) (neg_ne_zero.mpr one_ne_zero) T.neg_one_mem_base = 1 := by
  show Bounded.toKRC T.hc G _ (Bounded.cls T.hc (Bounded.ptObj T.hc _)) = 1
  rw [ptObj_of_eq_one T.hc _ (finiteValue_neg_one _)]
  rw [show (Bounded.cls T.hc (Bounded.pointObject T.hc (T.C.base : Set M)) : Bounded.KD T.hc G _) = 1 from
    ringClass_one G T.hc _, map_one]

end Jac

/-! ### The substitution `x ↦ w - x` -/

section Reflect

variable {T : Setting M}

theorem idx_ne' : (Fin.castAdd 1 (0 : Fin 1) : Fin (1 + 1)) ≠ Fin.natAdd 1 (0 : Fin 1) := by decide

/-- The scaling `(x, z) ↦ (-x, z)`, acting on functions. -/
def negFun (T : Setting M) (F : T.Fun (1 + 1)) : T.Fun (1 + 1) :=
  Setting.Fun.unary T (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne (-1) 0 (neg_ne_zero.mpr one_ne_zero)
    T.neg_one_mem_base T.zero_mem_base F

theorem unaryPt_neg (u z : Fin 1 → VF M) :
    Bounded.unaryPt (Fin.castAdd 1 0) (Fin.natAdd 1 0) (-1 : VF M) 0 (pt2 u z) = pt2 (-u) z := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · rw [Subsingleton.elim l 0]
    simp only [Bounded.unaryPt, pt2, Function.update_self, Fin.append_left]
    simp
  · rw [Subsingleton.elim l 0]
    simp only [Bounded.unaryPt, pt2]
    rw [Function.update_of_ne idx_ne, Fin.append_right, Fin.append_right]

theorem negFun_value (F : T.Fun (1 + 1)) (u z : Fin 1 → VF M) :
    Agr T.hc (Setting.Fun.value T (negFun T F) (pt2 u z)) (Setting.Fun.value T F (pt2 (-u) z)) := by
  have h := Setting.Fun.unary_value (S := T) (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne (-1) 0
    (neg_ne_zero.mpr one_ne_zero) T.neg_one_mem_base T.zero_mem_base F (pt2 u z)
  rw [unaryPt_neg] at h
  exact h

theorem negFun_integral (F : T.Fun (1 + 1)) : Setting.Fun.integral T (negFun T F) = Setting.Fun.integral T F := by
  rw [negFun, Setting.Fun.integral_unary, jac_neg_one, one_mul]

/-- The displacement `(w, 0)`. -/
abbrev wpad (w : VF M) : Fin (1 + 1) → VF M := pt2 (cst w) (cst 0)

theorem wpad_mem {w : VF M} (hw : w.val ∈ (T.C.base : Set M)) : ∀ j, (wpad w j).val ∈ (T.C.base : Set M) := by
  intro j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · rw [Subsingleton.elim l 0]
    show (Fin.append (cst w) (cst (0 : VF M)) (Fin.castAdd 1 0)).val ∈ _
    rw [Fin.append_left]
    exact hw
  · rw [Subsingleton.elim l 0]
    show (Fin.append (cst w) (cst (0 : VF M)) (Fin.natAdd 1 0)).val ∈ _
    rw [Fin.append_right]
    exact T.zero_mem_base

theorem pt2_sub_wpad (x z : Fin 1 → VF M) (w : VF M) : pt2 x z - wpad w = pt2 (x - cst w) z := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · rw [Subsingleton.elim l 0]
    show Fin.append x z (Fin.castAdd 1 0) - Fin.append (cst w) (cst (0 : VF M)) (Fin.castAdd 1 0) =
      Fin.append (x - cst w) z (Fin.castAdd 1 0)
    rw [Fin.append_left, Fin.append_left, Fin.append_left]
    rfl
  · rw [Subsingleton.elim l 0]
    show Fin.append x z (Fin.natAdd 1 0) - Fin.append (cst w) (cst (0 : VF M)) (Fin.natAdd 1 0) =
      Fin.append (x - cst w) z (Fin.natAdd 1 0)
    rw [Fin.append_right, Fin.append_right, Fin.append_right, sub_zero]

/-- **The substitution `x ↦ w - x`** does not change the integral. -/
theorem integral_reflect (h h' : T.Fun 1) (w : VF M) (hw : w.val ∈ (T.C.base : Set M))
    (hh : ∀ x : Fin 1 → VF M, Agr T.hc (Setting.Fun.value T h' x) (Setting.Fun.value T h (cst w - x))) :
    Setting.Fun.integral T h' = Setting.Fun.integral T h := by
  set P := prodFun T h (mmFun T) with hP
  set P' := prodFun T h' (mmFun T) with hP'
  set R := Setting.Fun.translate T (wpad w) (wpad_mem hw) (negFun T P) with hR
  have hRP : R = P' := by
    refine Setting.Fun.ext fun p => ?_
    obtain ⟨x, z, rfl⟩ := exists_append p
    refine Agr.eq ?_
    set Y := Bounded.adjoinPt (T.C.base : Set M) (pt2 x z) with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hxY : (x 0).val ∈ cl Y := subset_cl Y (mem_adjoinPt_pt2_left x z)
    have hzY : (z 0).val ∈ cl Y := subset_cl Y (mem_adjoinPt_pt2_right x z)
    have hwY : w.val ∈ cl Y := hBY hw
    have hxw : ((x - cst w) 0).val ∈ cl Y := vf_sub_mem_closure' hxY hwY
    have hwx : ((cst w - x) 0).val ∈ cl Y := vf_sub_mem_closure' hwY hxY
    have hnn : ((-(x - cst w)) 0).val ∈ cl Y := vf_neg_mem_closure hxw
    have e1 : Agr T.hc (Setting.Fun.value T R (pt2 x z))
        (Setting.Fun.value T (negFun T P) (pt2 x z - wpad w)) :=
      Setting.Fun.translate_value (S := T) (wpad w) (wpad_mem hw) (negFun T P) (pt2 x z)
    rw [pt2_sub_wpad] at e1
    have e2 := negFun_value P (x - cst w) z
    have hneg : -(x - cst w) = cst w - x := by
      funext i
      simp
    rw [hneg, prodFun_value] at e2
    have e3 := hh x
    rw [prodFun_value]
    have hS1 : Bounded.adjoinPt (T.C.base : Set M) (pt2 x z) ⊆ cl Y := subset_cl Y
    have hS2 : Bounded.adjoinPt (T.C.base : Set M) (pt2 (x - cst w) z) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (pt2_closure hxw hzY)
    have hS3 : Bounded.adjoinPt (T.C.base : Set M) (pt2 (cst w - x) z) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (pt2_closure hwx hzY)
    have hS4 : Bounded.adjoinPt (T.C.base : Set M) x ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (fun i => by rw [Subsingleton.elim i 0]; exact hxY)
    have hS5 : Bounded.adjoinPt (T.C.base : Set M) (cst w - x) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (fun i => by rw [Subsingleton.elim i 0]; exact hwx)
    refine agr_via Y hS1 hS1 (fun b hb => Or.inl hb) ?_
    rw [e1.bc_eq hS1 hS2, e2.bc_eq hS2 hS3, map_mul, map_mul,
      baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC,
      baseChangeKRC_baseChangeKRC]
    congr 1
    exact (e3.bc_eq hS4 hS5).symm
  have hint := congrArg (Setting.Fun.integral T) hRP
  rw [hR, Setting.Fun.integral_translate, negFun_integral, hP, hP', prodFun_integral, prodFun_integral,
    mmFun_integral] at hint
  have hqq : qInvS T * qS T = 1 := by rw [mul_comm]; exact Bounded.qD_mul_qInvD _ _ _
  calc Setting.Fun.integral T h' = Setting.Fun.integral T h' * qInvS T * qS T := by
        rw [mul_assoc, hqq, mul_one]
    _ = Setting.Fun.integral T h * qInvS T * qS T := by rw [hint]
    _ = Setting.Fun.integral T h := by rw [mul_assoc, hqq, mul_one]

end Reflect

/-! ### Commutativity of the convolution -/

section Comm

variable {S : Setting M}

theorem mem_ext0_coord (a : Fin 1 → VF M) : (a 0).val ∈ ((ext0 S a).C.base : Set M) :=
  adjoinPt_subset_ext0 S a (coord_mem_adjoinPt a 0)

/-- **The convolution is commutative.** -/
theorem convFun_comm (f g : S.Fun 1) : convFun S f g = convFun S g f := by
  refine pint_eq_of_slices _ _ (fun a => ?_)
  set T := ext0 S a
  have hw : (a 0).val ∈ (T.C.base : Set M) := mem_ext0_coord a
  have hca : cst (a 0) = a := fin1_ext rfl
  refine (integral_reflect _ _ (a 0) hw (fun x => ?_)).symm
  rw [hca]
  -- values of the two slices
  have e1 := slice_agr (shearFun S (prodFun S g f)) a (a - x)
  have e2 := convIntegrand_value f g a (a - x)
  have e3 := slice_agr (shearFun S (prodFun S f g)) a x
  have e4 := convIntegrand_value g f a x
  have hax : a - (a - x) = x := by funext i; simp
  rw [hax] at e2
  set Y := Bounded.adjoinPt (T.C.base : Set M) x with hY
  have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
  have hB0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S a).trans hBY
  have haY : (a 0).val ∈ cl Y := hBY hw
  have hxY : (x 0).val ∈ cl Y := subset_cl Y (coord_mem_adjoinPt x 0)
  have haxY : ((a - x) 0).val ∈ cl Y := vf_sub_mem_closure' haY hxY
  have h1 : ∀ i, (a i).val ∈ cl Y := fun i => by rw [Subsingleton.elim i 0]; exact haY
  have h2 : ∀ i, (x i).val ∈ cl Y := fun i => by rw [Subsingleton.elim i 0]; exact hxY
  have h3 : ∀ i, ((a - x) i).val ∈ cl Y := fun i => by rw [Subsingleton.elim i 0]; exact haxY
  have hT1 : Bounded.adjoinPt (T.C.base : Set M) x ⊆ cl Y := subset_cl Y
  have hT2 : Bounded.adjoinPt (T.C.base : Set M) (a - x) ⊆ cl Y := adjoinPt_sub_cl hBY _ h3
  have hU1 : Bounded.adjoinPt (S.C.base : Set M) (pt2 a (a - x)) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (pt2_closure haY haxY)
  have hU2 : Bounded.adjoinPt (S.C.base : Set M) (pt2 a x) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (pt2_closure haY hxY)
  have hU3 : Bounded.adjoinPt (S.C.base : Set M) (pt2 x (a - x)) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (pt2_closure hxY haxY)
  have hU4 : Bounded.adjoinPt (S.C.base : Set M) (pt2 (a - x) x) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (pt2_closure haxY hxY)
  have hV1 : Bounded.adjoinPt (S.C.base : Set M) x ⊆ cl Y := adjoinPt_sub_cl hB0 _ h2
  have hV2 : Bounded.adjoinPt (S.C.base : Set M) (a - x) ⊆ cl Y := adjoinPt_sub_cl hB0 _ h3
  refine agr_via Y hT1 hT2 (fun b hb => Or.inl hb) ?_
  rw [e3.bc_eq hT1 hU2, e4.bc_eq hU2 hU4, e1.bc_eq hT2 hU1, e2.bc_eq hU1 hU3, map_mul, map_mul,
    baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC,
    baseChangeKRC_baseChangeKRC]
  rw [mul_comm]

theorem starFun_comm (f g : S.Fun 1) : starFun S f g = starFun S g f := by
  rw [starFun, starFun, convFun_comm]

/-- **`f ⋆ 𝟙_𝔐 = f`** for every `𝔐`-invariant `f`. -/
theorem starFun_mm_right (f : S.Fun 1) (hf : Inv S mmSet f) : starFun S f (mmFun S) = f := by
  rw [starFun_comm, starFun_mm_left f hf]

/-- If `f` is `W`-invariant, so is `f * g`. -/
theorem convFun_inv_left {W : Set (VF M)} (f g : S.Fun 1) (hf : Inv S W f) : Inv S W (convFun S f g) := by
  rw [convFun_comm]
  exact convFun_inv g f hf

end Comm

end FourierSection3.Bdd
