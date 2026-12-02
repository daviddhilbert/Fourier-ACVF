import FourierSection3.BoundedKCCAction

/-!
# Section 3 over `KRC^⋄`: `ifn(VFⁿ)` is a `KCC^⋄`-module

The action of `c ∈ fn^b(Ω)` on a representative `F(d, x)` is the normalized convolution in `d`
(`convFirst`). Its laws are read off the last slices (`lastSlice_convFirst`), where they are the
laws of the normalized convolution on `VF` over the bases `S⁰⟨x⟩`.

* `firstInv_convFirst`, `firstInv_convFirst_left`: invariance in `d` is preserved, from `F` or
  from `c`.
* `convFirst_mul`, `convFirst_one`, additivity and `KRC^⋄`-compatibility.
* `ifnEnd S n : fn^b(Ω) →+* Module.End (KRC^⋄) (ifn(VFⁿ))`, which kills `fn^b(VF/𝒪)`, and hence
  **`instance : Module (KCC S) (IFn S n)`**.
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

section Laws

variable {S : Setting M} {n : ℕ}

theorem firstInv_convFirst {W : Set (VF M)} (c : S.Fun 1) {F : S.Fun (1 + n)} (hF : FirstInv S W F) :
    FirstInv S W (convFirst S c F) := by
  rw [firstInv_iff_lastSlice] at hF ⊢
  intro x
  rw [lastSlice_convFirst]
  exact starFun_inv _ _ (hF x)

theorem firstInv_convFirst_left {W : Set (VF M)} {c : S.Fun 1} (hc : Inv S W c) (F : S.Fun (1 + n)) :
    FirstInv S W (convFirst S c F) := by
  rw [firstInv_iff_lastSlice]
  intro x
  rw [lastSlice_convFirst, starFun]
  exact (convFun_inv_left _ _ (funBc_inv _ hc)).smul _

theorem shearD_add (F F' : S.Fun (1 + n + 1)) : shearD S (F + F') = shearD S F + shearD S F' := by
  induction F using Quotient.inductionOn with | _ R => ?_
  induction F' using Quotient.inductionOn with | _ R' => ?_
  refine congrArg (Quotient.mk (Bounded.repSetoid S.hc G (S.C.base : Set M) (1 + n + 1))) ?_
  simp only [Bounded.Rep.push, Bounded.Rep.add, List.map_append]

theorem convFirst_add_left (c c' : S.Fun 1) (F : S.Fun (1 + n)) :
    convFirst S (c + c') F = convFirst S c F + convFirst S c' F := by
  rw [convFirst, convFirst, convFirst, prodFun_add_right, shearD_add, Setting.Fun.pint_add, smul_add]

theorem convFirst_add_right (c : S.Fun 1) (F F' : S.Fun (1 + n)) :
    convFirst S c (F + F') = convFirst S c F + convFirst S c F' := by
  rw [convFirst, convFirst, convFirst, prodFun_add_left, shearD_add, Setting.Fun.pint_add, smul_add]

theorem convFirst_zero_left (F : S.Fun (1 + n)) : convFirst S 0 F = 0 := by
  have h := convFirst_add_left (S := S) 0 0 F
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem convFirst_zero_right (c : S.Fun 1) : convFirst S c (0 : S.Fun (1 + n)) = 0 := by
  have h := convFirst_add_right (S := S) c (0 : S.Fun (1 + n)) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem shearD_params (d u : Fin 1 → VF M) (x : Fin n → VF M) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (d - u) x) u),
      (Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) u)).Definable₁ LRV {b} := by
  set Y := Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) u)
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (Or.inr ⟨Fin.castAdd 1 (Fin.castAdd n i),
    by simp [vfValues, Fin.append_left]⟩)
  have hx : ∀ i, (x i).val ∈ cl Y := fun i => subset_cl Y (Or.inr ⟨Fin.castAdd 1 (Fin.natAdd 1 i),
    by simp [vfValues, Fin.append_left, Fin.append_right]⟩)
  have hu : ∀ i, (u i).val ∈ cl Y := fun i => subset_cl Y (Or.inr ⟨Fin.natAdd (1 + n) i,
    by simp [vfValues, Fin.append_right]⟩)
  have hdu : ∀ i, ((d - u) i).val ∈ cl Y := fun i => vf_sub_mem_closure' (hd i) (hu i)
  refine adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ ?_
  exact append_closure (append_closure hdu hx) hu

theorem shearD_smul (r : KR S) (F : S.Fun (1 + n + 1)) : shearD S (r • F) = r • shearD S F := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨q, u, rfl⟩ := exists_append p
  obtain ⟨d, x, rfl⟩ := exists_append q
  refine Agr.eq ?_
  have e1 := shearD_value (r • F) d u x
  rw [smul_value] at e1
  have e2 := shearD_value F d u x
  rw [smul_value]
  exact e1.trans ((Agr.scalar _ _ r).mul e2.symm) (fun b hb => (shearD_params d u x b hb).mono Set.subset_union_left)

theorem convFirst_smul_left (r : KR S) (c : S.Fun 1) (F : S.Fun (1 + n)) :
    convFirst S (r • c) F = r • convFirst S c F := by
  rw [convFirst, convFirst, prodFun_smul_right, shearD_smul, pint_smul, smul_comm]

theorem convFirst_smul_right (r : KR S) (c : S.Fun 1) (F : S.Fun (1 + n)) :
    convFirst S c (r • F) = r • convFirst S c F := by
  rw [convFirst, convFirst, prodFun_smul_left, shearD_smul, pint_smul, smul_comm]

/-- **`(c ⋆ c') F = c (c' F)`.** -/
theorem convFirst_mul (c c' : S.Fun 1) (F : S.Fun (1 + n)) :
    convFirst S (starFun S c c') F = convFirst S c (convFirst S c' F) := by
  refine lastSlice_ext fun x => ?_
  rw [lastSlice_convFirst, lastSlice_convFirst, lastSlice_convFirst, funBc_starFun, starFun_assoc]

/-- **`𝟙_𝔐 F = F`** for representatives invariant under `𝔐` in `d`. -/
theorem convFirst_one (F : S.Fun (1 + n)) (hF : FirstInv S mmSet F) : convFirst S (mmFun S) F = F := by
  refine lastSlice_ext fun x => ?_
  rw [lastSlice_convFirst, funBc_mmFun]
  exact starFun_mm_left _ ((firstInv_iff_lastSlice mmSet F).mp hF x)

end Laws

/-! ### The module structure -/

section Module

variable (S : Setting M) (n : ℕ)

/-- The action of `c ∈ fn^b(Ω)` on representatives, a `KRC^⋄`-linear map. -/
def convFirstLin (c : FnOmega S) : IRep S n →ₗ[KR S] IRep S n where
  toFun F := ⟨convFirst S c.1 F.1, firstInv_convFirst c.1 F.2⟩
  map_add' F F' := Subtype.ext (convFirst_add_right c.1 F.1 F'.1)
  map_smul' r F := Subtype.ext (convFirst_smul_right r c.1 F.1)

/-- The action on `ifn(VFⁿ)`. -/
def ifnEndMap (c : FnOmega S) : IFn S n →ₗ[KR S] IFn S n :=
  (irepO S n).mapQ (irepO S n) (convFirstLin S n c) (fun F hF => firstInv_convFirst c.1 hF)

theorem ifnEndMap_mk (c : FnOmega S) (F : IRep S n) :
    ifnEndMap S n c (Submodule.Quotient.mk F) = Submodule.Quotient.mk (convFirstLin S n c F) := rfl

/-- **`fn^b(Ω)` acts on `ifn(VFⁿ)`.** -/
def ifnEnd : FnOmega S →+* Module.End (KR S) (IFn S n) where
  toFun := ifnEndMap S n
  map_one' := by
    refine LinearMap.ext fun f => ?_
    induction f using Submodule.Quotient.induction_on with | _ F => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (convFirst_one F.1 F.2))
  map_mul' c c' := by
    refine LinearMap.ext fun f => ?_
    induction f using Submodule.Quotient.induction_on with | _ F => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (convFirst_mul c.1 c'.1 F.1))
  map_zero' := by
    refine LinearMap.ext fun f => ?_
    induction f using Submodule.Quotient.induction_on with | _ F => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (convFirst_zero_left F.1))
  map_add' c c' := by
    refine LinearMap.ext fun f => ?_
    induction f using Submodule.Quotient.induction_on with | _ F => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (convFirst_add_left c.1 c'.1 F.1))

theorem ifnEnd_ker : fnVOIdeal S ≤ RingHom.ker (ifnEnd S n) := by
  intro c hc
  rw [RingHom.mem_ker]
  refine LinearMap.ext fun f => ?_
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  show Submodule.Quotient.mk (convFirstLin S n c F) = (0 : IFn S n)
  exact (Submodule.Quotient.mk_eq_zero _).mpr (firstInv_convFirst_left hc F.1)

/-- **`KCC^⋄` acts on `ifn(VFⁿ)`.** -/
def kccEnd : KCC S →+* Module.End (KR S) (IFn S n) := Ideal.Quotient.lift (fnVOIdeal S) (ifnEnd S n) (ifnEnd_ker S n)

/-- **`ifn(VFⁿ)` is a `KCC^⋄`-module.** -/
instance : Module (KCC S) (IFn S n) := Module.compHom (IFn S n) (kccEnd S n)

theorem kcc_smul_mk (c : FnOmega S) (F : IRep S n) :
    (Ideal.Quotient.mk (fnVOIdeal S) c : KCC S) • (Submodule.Quotient.mk F : IFn S n) =
      Submodule.Quotient.mk (convFirstLin S n c F) := rfl

end Module

end FourierSection3.Bdd
