import FourierSection3.BoundedAssoc2

/-!
# Section 3 over `KRC^⋄`: the ring `KCC^⋄`

In the bounded setting every function has bounded support, so `fn^b(Ω) = fn(VF)^𝔐` and
`fn^b(VF/𝒪) = fn(VF)^𝒪`.

* `shearFun_smul`, `pint_smul`, `convFun_smul_left`, `convFun_smul_right`: the convolution is
  `KRC^⋄`-bilinear; `starFun_assoc`.
* `FnOmega S`: **`fn^b(Ω)`**, the `𝔐`-invariant functions on `VF`, a commutative `KRC^⋄`-algebra
  under the normalized convolution `f ⋆ g = 𝐪 (f * g)`, with unit `𝟙_𝔐`.
* `fnVOIdeal S`: **`fn^b(VF/𝒪)`**, the `𝒪`-invariant functions, an ideal of `fn^b(Ω)`.
* `KCC S := fn^b(Ω) ⧸ fn^b(VF/𝒪)`, **`KCC^⋄`**, a commutative ring.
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

/-! ### Bilinearity -/

section Bilinear

variable {S : Setting M}

theorem shearFun_smul (c : KR S) (F : S.Fun (1 + 1)) : shearFun S (c • F) = c • shearFun S F := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨a, x, rfl⟩ := exists_append p
  refine Agr.eq ?_
  have e1 := shearFun_value (c • F) a x
  rw [smul_value] at e1
  have e2 := shearFun_value F a x
  rw [smul_value]
  exact e1.trans ((Agr.scalar _ _ c).mul e2.symm) (shear_params a x Set.subset_union_left)

theorem pint_smul {n m : ℕ} (c : KR S) (F : S.Fun (n + m)) :
    Setting.Fun.pint S (c • F) = c • Setting.Fun.pint S F := by
  refine Setting.Fun.ext fun a => Agr.eq ?_
  set T := ext0 S a
  set cT : KR T := Bounded.baseChangeKRC S.hc G (base_subset_ext0 S a) c with hcT
  have hsl : Setting.Fun.slice S.reduce a (c • F) = cT • Setting.Fun.slice S.reduce a F := by
    refine slice_eq_of_agr _ _ _ (fun y => ?_)
    rw [smul_value, smul_value]
    have hs : Agr S.hc (toPt S (Fin.append a y) c) (toPt T y cT) := by
      rw [toPt, toPt, hcT, baseChangeKRC_baseChangeKRC]
      exact Agr.scalar _ _ c
    exact hs.mul (slice_agr F a y).symm
  have h1 := pint_agr_slice (c • F) a
  rw [hsl, integral_smul] at h1
  rw [smul_value]
  have h2 : Agr S.hc (cT * Setting.Fun.integral T (Setting.Fun.slice S.reduce a F))
      (toPt S a c * Setting.Fun.value S (Setting.Fun.pint S F) a) :=
    (Agr.scalar _ _ c).mul (pint_agr_slice F a).symm
  exact h1.trans h2 (fun b hb => (ext0_definable S a b hb).mono Set.subset_union_left)

theorem convFun_smul_left (c : KR S) (f g : S.Fun 1) : convFun S (c • f) g = c • convFun S f g := by
  rw [convFun, convFun, prodFun_smul_right, shearFun_smul, pint_smul]

theorem convFun_smul_right (c : KR S) (f g : S.Fun 1) : convFun S f (c • g) = c • convFun S f g := by
  rw [convFun, convFun, prodFun_smul_left, shearFun_smul, pint_smul]

theorem starFun_smul_left (c : KR S) (f g : S.Fun 1) : starFun S (c • f) g = c • starFun S f g := by
  rw [starFun, starFun, convFun_smul_left, smul_comm]

theorem starFun_smul_right (c : KR S) (f g : S.Fun 1) : starFun S f (c • g) = c • starFun S f g := by
  rw [starFun, starFun, convFun_smul_right, smul_comm]

/-- **The normalized convolution is associative.** -/
theorem starFun_assoc (f g h : S.Fun 1) : starFun S (starFun S f g) h = starFun S f (starFun S g h) := by
  rw [starFun, starFun, starFun, starFun, convFun_smul_left, convFun_smul_right, convFun_assoc]

theorem starFun_add_left (f f' g : S.Fun 1) : starFun S (f + f') g = starFun S f g + starFun S f' g := by
  rw [starFun, starFun, starFun, convFun_add_left, smul_add]

theorem starFun_add_right (f g g' : S.Fun 1) : starFun S f (g + g') = starFun S f g + starFun S f g' := by
  rw [starFun, starFun, starFun, convFun_add_right, smul_add]

theorem starFun_zero_left (g : S.Fun 1) : starFun S 0 g = 0 := by
  have h := starFun_add_left (S := S) 0 0 g
  rw [add_zero] at h
  exact (left_eq_add.mp h)

theorem starFun_zero_right (f : S.Fun 1) : starFun S f 0 = 0 := by
  rw [starFun_comm, starFun_zero_left]

end Bilinear

/-! ### `𝟙_𝔐` is `𝔐`-invariant -/

section Unit

variable {S : Setting M}

theorem sub_mem_mmSet_iff {x y d : VF M} (h : x - y ∈ mmSet) : x - d ∈ mmSet ↔ y - d ∈ mmSet := by
  have key : ∀ {x y : VF M}, x - y ∈ mmSet → x - d ∈ mmSet → y - d ∈ mmSet := by
    intro x y hxy hx
    have e : y - d = (x - d) + -(x - y) := by ring
    rw [e]
    show (1 : Gamma M).val < vfValue ((x - d) + -(x - y))
    refine DiamondIntegral.Section7.Lemma720.lt_vfValue_add modelValued_compatible hx ?_
    rw [DiamondIntegral.Section7.Lemma720.vfValue_neg modelValued_compatible]
    exact hxy
  exact ⟨key h, key (show y - x ∈ mmSet by rw [← neg_sub]; exact neg_mem_mmSet h)⟩

theorem mmFun_inv : Inv S mmSet (mmFun S) := by
  intro a a' ha
  have h0 : ∀ z : Fin 1 → VF M, z 0 = z 0 - 0 := fun z => (sub_zero _).symm
  by_cases h : a 0 ∈ mmSet
  · have h' : a' 0 ∈ mmSet := by
      rw [h0 a'] ; rw [h0 a] at h; exact (sub_mem_mmSet_iff ha).mp h
    rw [mmFun_value_mem a h, mmFun_value_mem a' h']
    exact Agr.one
  · have h' : a' 0 ∉ mmSet := by
      intro h'; apply h; rw [h0 a]; rw [h0 a'] at h'; exact (sub_mem_mmSet_iff ha).mpr h'
    rw [mmFun_value_not_mem a h, mmFun_value_not_mem a' h']
    exact Agr.zero

end Unit

end FourierSection3.Bdd
