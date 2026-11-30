import FourierSection4.Product
import FourierSection3.IfnModule

/-!
# The convolution formula as an identity of functions

`𝓕(f * g) = 𝓕(f) 𝓕(g)`, with the pointwise product of `KCC`-valued functions (`mulRep`):
`fourierRep_convRep_global`. It holds for all representatives, without hypotheses: at every point
`b` the slice of `F̂ * Ĝ` and that of `(F * G)^` are equal as functions (Proposition 4.4 is exact on
representatives, `twistRep_convRep`, `lebIter_convRep`), and the slices are glued by
`lastInv_of_slices`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

theorem headIntegral_baseChange {T : Setting M} (h : S.Le T) {k : ℕ} (K : S.Fn (k+1)) :
    Fn.headIntegral (baseChangeFn h K) = baseChangeFn h (Fn.headIntegral K) :=
  headIntegralIter_baseChange (P := k) (j := 0) h K

/-- The convolution commutes with base change. -/
theorem baseChangeFn_convRep {T : Setting M} (h : S.Le T) {m : ℕ} (F G : S.Fn (m+1)) :
    baseChangeFn h (convRep S F G) = convRep T (baseChangeFn h F) (baseChangeFn h G) := by
  unfold convRep convK
  rw [baseChangeFn_smul', krcExt_q, ← headIntegralIter_baseChange (P := m+1) (j := m+1), baseChangeFn_mul',
    ← baseChangeFn_pull h F (projBY S m) (projBY T m) (fun _ => rfl),
    ← baseChangeFn_pull h G (diffADBY S m) (diffADBY T m) (fun _ => rfl)]

/-- The pointwise product commutes with base change. -/
theorem baseChangeFn_mulRep {T : Setting M} (h : S.Le T) {m : ℕ} (P Q : S.Fn (m+1)) :
    baseChangeFn h (mulRep S P Q) = mulRep T (baseChangeFn h P) (baseChangeFn h Q) := by
  unfold mulRep mulK
  rw [baseChangeFn_smul', krcExt_q, ← headIntegral_baseChange, baseChangeFn_mul',
    ← baseChangeFn_pull h P (pairPM S m) (pairPM T m) (fun _ => rfl),
    ← baseChangeFn_pull h Q (shiftPointMap S m) (shiftPointMap T m) (fun _ => rfl)]

/-- **The convolution formula as an identity of functions**: `(F * G)^` and `F̂ · Ĝ` (pointwise
product in `KCC`) represent the same function, for all representatives `F`, `G`. -/
theorem fourierRep_convRep_global {m : ℕ} (F G : S.Fn (m+1)) :
    LastInv S OOset (fourierRep S (convRep S F G) - mulRep S (fourierRep S F) (fourierRep S G)) := by
  apply lastInv_of_slices
  intro a
  have hST : S.Le (S.extendVF a) := S.le_extendVF a
  have e : valueAt (S.extendVF a) a (S.extendVF_contains a)
      (baseChangeFn hST (fourierRep S (convRep S F G) - mulRep S (fourierRep S F) (fourierRep S G))) = 0 := by
    rw [baseChangeFn_sub', valueAt_sub, ← fourierRep_baseChangeFn hST (convRep S F G), baseChangeFn_convRep,
      baseChangeFn_mulRep, ← fourierRep_baseChangeFn hST F, ← fourierRep_baseChangeFn hST G, valueAt_mulRep,
      valueAt_fourierRep_of_mem, valueAt_fourierRep_of_mem, valueAt_fourierRep_of_mem, twistRep_convRep,
      lebIter_convRep, mulOmegaFn_comm (S := S.extendVF a) (lebIter (m+1) _), sub_self]
  rw [e]
  exact lastInv_zero _

end FourierSection4
