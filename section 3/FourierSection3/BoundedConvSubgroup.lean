import FourierSection3.BoundedCodes

/-!
# Section 3 over `KRC^⋄`: Proposition 3.16 for a subgroup `A ⊆ VFⁿ`

A function on `A` with values in `KCC^⋄` is represented, as in the old formalization, by a representative
`F(d, x)` on `VF^{1+n}` that vanishes unless `x ∈ A` (`VanishOff`). For `A` a subgroup (definability is
not used), these functions form a `KCC^⋄`-submodule `ifnAKCC A` of `ifn(VFⁿ)` (`vanishOff_convFirst`),
closed under the convolution (`vanishOff_ifnConv`: for `x ∉ A` and `y ∈ A`, `x - y ∉ A`). The
convolution over `A` is the restriction of the convolution on `VFⁿ`, since the integrand vanishes off `A`;
so **Proposition 3.16 for `A`**: `convIFnA` is `KCC^⋄`-bilinear, associative and commutative
(`convIFnA_comm`, `convIFnA_assoc`, `convIFnA_smul_left`, `convIFnA_smul_right`), and `ifn^b(A) = ifn(A)`
is a commutative ring without unit (Corollary 3.17).

In the bounded setting functions are locally constant, so this representation is only meaningful when `A`
has nonempty interior (for instance an open subgroup such as `𝒪ⁿ`, `𝔐ⁿ` or a product of discs): if `A` has
empty interior, every function vanishing off `A` is `0`. A subgroup of smaller dimension needs its own
coordinates; that version is not written.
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

section Subgroup

variable {S : Setting M} {n : ℕ}

/-- `F(d, x)` vanishes unless `x ∈ A`. -/
def VanishOff (A : Set (Fin n → VF M)) (F : S.Fun (1 + n)) : Prop :=
  ∀ (d : Fin 1 → VF M) (x : Fin n → VF M), x ∉ A → Setting.Fun.value S F (Fin.append d x) = 0

theorem value_zero_of_lastSlice {F : S.Fun (1 + n)} {x : Fin n → VF M} (h : lastSlice S F x = 0)
    (d : Fin 1 → VF M) : Setting.Fun.value S F (Fin.append d x) = 0 := by
  have e := lastSlice_value F x d
  rw [h, Setting.Fun.value_zero] at e
  refine Agr.eq_of_def e.symm Agr.zero (fun b hb => ?_)
  rcases hb with hb | ⟨i, rfl⟩
  · exact (ext0_definable S x b hb).mono (adjoinPt_append_right d x)
  · exact Bounded.definable₁_of_mem (adjoinPt_append_left d x (coord_mem_adjoinPt d i))

theorem lastSlice_zero_of_value {F : S.Fun (1 + n)} {x : Fin n → VF M}
    (h : ∀ d : Fin 1 → VF M, Setting.Fun.value S F (Fin.append d x) = 0) : lastSlice S F x = 0 :=
  lastSlice_eq_of_agr F x 0 (fun d => by rw [h d, Setting.Fun.value_zero]; exact Agr.zero)

/-- The action of `fn^b(Ω)` (in `d`) preserves vanishing off `A`. -/
theorem vanishOff_convFirst {A : Set (Fin n → VF M)} (c : S.Fun 1) {F : S.Fun (1 + n)} (hF : VanishOff A F) :
    VanishOff A (convFirst S c F) := fun d x hx =>
  value_zero_of_lastSlice (by rw [lastSlice_convFirst, lastSlice_zero_of_value (fun d => hF d x hx),
    starFun_zero_right]) d

/-- **The convolution of two functions vanishing off a subgroup vanishes off it.** -/
theorem vanishOff_ifnConv (A : AddSubgroup (Fin n → VF M)) {F G' : S.Fun (1 + n)}
    (hF : VanishOff (A : Set (Fin n → VF M)) F) (hG : VanishOff (A : Set (Fin n → VF M)) G') :
    VanishOff (A : Set (Fin n → VF M)) (ifnConv S F G') := by
  intro d x hx
  rw [ifnConv, smul_value]
  suffices h : Setting.Fun.value S (convN S F G') (Fin.append d x) = 0 by rw [h, mul_zero]
  have hsl : Setting.Fun.slice S.reduce (Fin.append d x) (shearN S (prodFun S G' F)) = 0 := by
    refine slice_eq_of_agr _ _ _ (fun v => ?_)
    obtain ⟨u, y, rfl⟩ := exists_append v
    have e := convN_integrand F G' (Fin.append d x) (Fin.append u y)
    rw [Setting.Fun.value_zero]
    by_cases hy : y ∈ A
    · have hxy : x - y ∉ A := fun h => hx (by simpa using A.add_mem h hy)
      have h0 : Setting.Fun.value S G' (Fin.append d x - Fin.append u y) = 0 := by
        rw [append_sub_append]; exact hG _ _ hxy
      rw [h0, map_zero, zero_mul] at e
      exact e.trans Agr.zero (shearN_params _ _ Set.subset_union_left)
    · rw [hF _ _ hy, map_zero, mul_zero] at e
      exact e.trans Agr.zero (shearN_params _ _ Set.subset_union_left)
  have h1 := pint_value_agr (shearN S (prodFun S G' F)) (Fin.append d x) 0
    (by rw [hsl, Setting.Fun.integral_zero]; exact Agr.refl _)
  exact Agr.eq_of_def h1 Agr.zero (ext0_definable S _)

variable (S n) in
/-- The representatives vanishing off `A`. -/
def vanishSub (A : Set (Fin n → VF M)) : Submodule (KR S) (IRep S n) where
  carrier := {F | VanishOff A F.1}
  zero_mem' := fun d x _ => Setting.Fun.value_zero _
  add_mem' := fun {F F'} hF hF' d x hx => by
    show Setting.Fun.value S (F.1 + F'.1) _ = 0
    rw [Setting.Fun.value_add, hF d x hx, hF' d x hx, add_zero]
  smul_mem' := fun c F hF d x hx => by
    show Setting.Fun.value S (c • F.1) _ = 0
    rw [smul_value, hF d x hx, mul_zero]

variable (S n) in
/-- **`ifn(A)`**: the classes with a representative vanishing off `A`. -/
def ifnA (A : Set (Fin n → VF M)) : Submodule (KR S) (IFn S n) := (vanishSub S n A).map (irepO S n).mkQ

theorem mem_ifnA {A : Set (Fin n → VF M)} {f : IFn S n} :
    f ∈ ifnA S n A ↔ ∃ F : IRep S n, VanishOff A F.1 ∧ Submodule.Quotient.mk F = f := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, hF, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, hF, rfl⟩

/-- `ifn(A)` is closed under the action of `KCC^⋄`. -/
theorem kcc_smul_mem_ifnA {A : Set (Fin n → VF M)} (c : KCC S) {f : IFn S n} (hf : f ∈ ifnA S n A) :
    c • f ∈ ifnA S n A := by
  obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨F, hF, rfl⟩ := mem_ifnA.mp hf
  exact mem_ifnA.mpr ⟨convFirstLin S n c₀ F, vanishOff_convFirst c₀.1 hF, rfl⟩

/-- **`ifn(A)` is closed under the convolution.** -/
theorem convIFn_mem_ifnA (A : AddSubgroup (Fin n → VF M)) {f g : IFn S n}
    (hf : f ∈ ifnA S n (A : Set (Fin n → VF M))) (hg : g ∈ ifnA S n (A : Set (Fin n → VF M))) :
    convIFn S n f g ∈ ifnA S n (A : Set (Fin n → VF M)) := by
  obtain ⟨F, hF, rfl⟩ := mem_ifnA.mp hf
  obtain ⟨G', hG, rfl⟩ := mem_ifnA.mp hg
  exact mem_ifnA.mpr ⟨convIRepR S n F G', vanishOff_ifnConv A hF hG, rfl⟩

variable (S n) in
/-- `ifn(A)` as a `KCC^⋄`-submodule of `ifn(VFⁿ)`. -/
def ifnAKCC (A : Set (Fin n → VF M)) : Submodule (KCC S) (IFn S n) where
  carrier := ifnA S n A
  zero_mem' := (ifnA S n A).zero_mem
  add_mem' := (ifnA S n A).add_mem
  smul_mem' := fun c _ hf => kcc_smul_mem_ifnA c hf

variable (S n) in
/-- **The convolution over `A`.** -/
def convIFnA (A : AddSubgroup (Fin n → VF M)) (f g : ifnAKCC S n (A : Set (Fin n → VF M))) :
    ifnAKCC S n (A : Set (Fin n → VF M)) :=
  ⟨convIFn S n f.1 g.1, convIFn_mem_ifnA A f.2 g.2⟩

theorem convIFnA_comm (A : AddSubgroup (Fin n → VF M)) (f g : ifnAKCC S n (A : Set (Fin n → VF M))) :
    convIFnA S n A f g = convIFnA S n A g f :=
  Subtype.ext (convIFn_comm f.1 g.1)

theorem convIFnA_assoc (A : AddSubgroup (Fin n → VF M)) (f g h : ifnAKCC S n (A : Set (Fin n → VF M))) :
    convIFnA S n A (convIFnA S n A f g) h = convIFnA S n A f (convIFnA S n A g h) :=
  Subtype.ext (convIFn_assoc f.1 g.1 h.1)

theorem convIFnA_add_left (A : AddSubgroup (Fin n → VF M)) (f f' g : ifnAKCC S n (A : Set (Fin n → VF M))) :
    convIFnA S n A (f + f') g = convIFnA S n A f g + convIFnA S n A f' g :=
  Subtype.ext (by show convIFn S n (f.1 + f'.1) g.1 = _; rw [map_add]; rfl)

theorem convIFnA_add_right (A : AddSubgroup (Fin n → VF M)) (f g g' : ifnAKCC S n (A : Set (Fin n → VF M))) :
    convIFnA S n A f (g + g') = convIFnA S n A f g + convIFnA S n A f g' :=
  Subtype.ext (by show convIFn S n f.1 (g.1 + g'.1) = _; rw [map_add]; rfl)

theorem convIFnA_smul_left (A : AddSubgroup (Fin n → VF M)) (c : KCC S) (f g : ifnAKCC S n (A : Set (Fin n → VF M))) :
    convIFnA S n A (c • f) g = c • convIFnA S n A f g :=
  Subtype.ext (convIFn_smul_left c f.1 g.1)

theorem convIFnA_smul_right (A : AddSubgroup (Fin n → VF M)) (c : KCC S) (f g : ifnAKCC S n (A : Set (Fin n → VF M))) :
    convIFnA S n A f (c • g) = c • convIFnA S n A f g :=
  Subtype.ext (convIFn_smul_right c f.1 g.1)

/-- The integral over `A` of `f ∈ ifn(A)` is its integral over `VFⁿ` (the integrand vanishes off `A`);
`∫_A (f * g) = ∫_A f ∫_A g`. -/
theorem integral_convIFnA (A : AddSubgroup (Fin n → VF M)) (f g : ifnAKCC S n (A : Set (Fin n → VF M))) :
    integralIFn S n (convIFnA S n A f g).1 = integralIFn S n f.1 * integralIFn S n g.1 :=
  integralIFn_convIFn f.1 g.1

end Subgroup

end FourierSection3.Bdd
