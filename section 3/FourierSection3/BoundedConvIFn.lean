import FourierSection3.BoundedShearN

/-!
# Section 3 over `KRC^⋄`: the convolution of integrable functions (Proposition 3.16, first part)

For representatives `F`, `G` of functions on `VFⁿ` with values in `KCC^⋄` (functions on `VF^{1+n}`,
`𝔐`-invariant in the first coordinate `d`), the product `f * g` is represented by

  `(F * G)(d, a) = 𝐪 ∫_{(u, y)} G((d, a) - (u, y)) F(u, y)`  (`ifnConv`),

the normalized convolution on `VF^{1+n}`. In the bounded setting every representative has bounded
support, so no integrability condition is needed and `ifn^b(VFⁿ) = ifn(VFⁿ)` (Corollary 3.17 is the
statement for the same ring).

* `firstInv_ifnConv`, `firstInv_ifnConv_left`: `F * G` is `𝔐`-invariant in `d`, and `𝒪`-invariant
  when `F` or `G` is;
* `convIFn : ifn(VFⁿ) →ₗ ifn(VFⁿ) →ₗ ifn(VFⁿ)`, **`KRC^⋄`-bilinear** and **commutative**
  (`convIFn_comm`).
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

section ConvIFn

variable {S : Setting M} {n : ℕ}

variable (S) in
/-- **The representative of the product** `(F * G)(d, a) = 𝐪 ∫ G((d, a) - v) F(v) dv`. -/
def ifnConv (F G' : S.Fun (1 + n)) : S.Fun (1 + n) := qS S • convN S F G'

theorem ifnConv_comm (F G' : S.Fun (1 + n)) : ifnConv S F G' = ifnConv S G' F := by
  rw [ifnConv, ifnConv, convN_comm]

theorem firstInv_ifnConv {W : Set (VF M)} (F : S.Fun (1 + n)) {G' : S.Fun (1 + n)} (hG : FirstInv S W G') :
    FirstInv S W (ifnConv S F G') :=
  (convN_firstInv F G' hG).smul _

theorem firstInv_ifnConv_left {W : Set (VF M)} {F : S.Fun (1 + n)} (hF : FirstInv S W F) (G' : S.Fun (1 + n)) :
    FirstInv S W (ifnConv S F G') := by
  rw [ifnConv_comm]
  exact firstInv_ifnConv G' hF

theorem ifnConv_add_left (F F' G' : S.Fun (1 + n)) :
    ifnConv S (F + F') G' = ifnConv S F G' + ifnConv S F' G' := by
  rw [ifnConv, ifnConv, ifnConv, convN_add_left, smul_add]

theorem ifnConv_add_right (F G' G'' : S.Fun (1 + n)) :
    ifnConv S F (G' + G'') = ifnConv S F G' + ifnConv S F G'' := by
  rw [ifnConv, ifnConv, ifnConv, convN_add_right, smul_add]

theorem ifnConv_smul_left (r : KR S) (F G' : S.Fun (1 + n)) : ifnConv S (r • F) G' = r • ifnConv S F G' := by
  rw [ifnConv, ifnConv, convN_smul_left, smul_comm]

theorem ifnConv_smul_right (r : KR S) (F G' : S.Fun (1 + n)) : ifnConv S F (r • G') = r • ifnConv S F G' := by
  rw [ifnConv, ifnConv, convN_smul_right, smul_comm]

variable (S n)

/-- The convolution of representatives, for a fixed left factor. -/
def convIRepR (F : IRep S n) : IRep S n →ₗ[KR S] IRep S n where
  toFun G' := ⟨ifnConv S F.1 G'.1, firstInv_ifnConv F.1 G'.2⟩
  map_add' G' G'' := Subtype.ext (ifnConv_add_right F.1 G'.1 G''.1)
  map_smul' r G' := Subtype.ext (ifnConv_smul_right r F.1 G'.1)

/-- The convolution with a fixed left factor, on `ifn(VFⁿ)`. -/
def convR (F : IRep S n) : IFn S n →ₗ[KR S] IFn S n :=
  (irepO S n).mapQ (irepO S n) (convIRepR S n F) (fun _ hG => firstInv_ifnConv F.1 hG)

theorem convR_mk (F G' : IRep S n) :
    convR S n F (Submodule.Quotient.mk G') = Submodule.Quotient.mk (convIRepR S n F G') := rfl

/-- The convolution as a `KRC^⋄`-linear map of the left factor. -/
def convL : IRep S n →ₗ[KR S] (IFn S n →ₗ[KR S] IFn S n) where
  toFun := convR S n
  map_add' F F' := by
    refine LinearMap.ext fun g => ?_
    induction g using Submodule.Quotient.induction_on with | _ G' => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (ifnConv_add_left F.1 F'.1 G'.1))
  map_smul' r F := by
    refine LinearMap.ext fun g => ?_
    induction g using Submodule.Quotient.induction_on with | _ G' => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (ifnConv_smul_left r F.1 G'.1))

/-- **The convolution on `ifn(VFⁿ)`**, a `KRC^⋄`-bilinear map. -/
def convIFn : IFn S n →ₗ[KR S] IFn S n →ₗ[KR S] IFn S n :=
  (irepO S n).liftQ (convL S n) (by
    intro F hF
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun g => ?_
    induction g using Submodule.Quotient.induction_on with | _ G' => ?_
    show Submodule.Quotient.mk (convIRepR S n F G') = (0 : IFn S n)
    exact (Submodule.Quotient.mk_eq_zero _).mpr (firstInv_ifnConv_left (S := S) hF G'.1))

variable {S n}

theorem convIFn_mk (F G' : IRep S n) :
    convIFn S n (Submodule.Quotient.mk F) (Submodule.Quotient.mk G') =
      Submodule.Quotient.mk (convIRepR S n F G') := rfl

/-- **The convolution on `ifn(VFⁿ)` is commutative.** -/
theorem convIFn_comm (f g : IFn S n) : convIFn S n f g = convIFn S n g f := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (ifnConv_comm F.1 G'.1))

end ConvIFn

end FourierSection3.Bdd
