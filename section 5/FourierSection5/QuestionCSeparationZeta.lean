import FourierSection5.QuestionCSeparationZetaCoefficients
import FourierSection5.QuestionCSeparationZetaCharts

/-! The zeta coefficients separate stabilized point weights over the Laurent base. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Filter Topology FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section8
open SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7 DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.PuiseuxValues

namespace FourierSection5.Bdd

/-- The product of the closed and open unit disc classes maps to the annular class
used in the zeta calculation. -/
theorem separationToAnnular_uD_eq_annularU
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (T : Setting M) :
    separationToAnnular T (U T) = annularU (LiftClasses.BT T.C.base) := by
  rw [separationToAnnular_uD]
  simp only [annularU, annularFreeQuotient, RingHom.comp_apply, annularUSymbol, map_mul, map_add]
  rfl

private theorem puiseux_zeta_exponent (P : PuiseuxAmbient) {m : ℕ} (hm : 0 < m) {k : ℤ}
    {γ : Values.Gamma (M := P.N)} (hγ : γ ^ m = puiseuxUniformizer P ^ k) :
    -(m : ℚ) * ratValue (uniformizerValue P) γ = ((-k : ℤ) : ℚ) := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [ratValue_eq (one_lt_uniformizerValue P) hm.ne' hγ, Int.cast_neg]
  field_simp

/-- The coefficient at a positive level of the stabilized class of a weighted point
is the corresponding power of the affine-line class. -/
theorem puiseuxZetaCoeff_stabilized_weight (P : PuiseuxAmbient) (N m : ℕ) (hm : 0 < m)
    (k : ℤ) {γ : Values.Gamma (M := P.N)}
    (hγ : GammaDefinableClosureAtBase (puiseuxLaurentBase P) γ)
    (hpow : γ ^ m = puiseuxUniformizer P ^ k) :
    puiseuxZetaCoeff P m
      (annularU (puiseuxLaurentBase P) ^ N * annularWeight (puiseuxLaurentBase P) hγ) =
      ((puiseuxAffineUnit ^ ((N : ℤ) - k) : Hm.Rlocˣ) : Hm.Rloc) := by
  let B := puiseuxLaurentBase P
  let p := RVBoundedRing.objectClass (RVBoundedCharts.ofRES (RESFibreObjects.point B))
  let t := RVBoundedRing.objectClass (RVBoundedCharts.ofRES (RESFibreObjects.torus B))
  let w := RVBoundedRing.objectClass (RVBoundedCharts.ofRES (weightedRESUnit B γ hγ))
  let x := ((p + t) * p) ^ N * w
  have hq : RelativeAnnularQuotient.quotient B x = annularU B ^ N * annularWeight B hγ := by
    simp only [x, annularU, annularWeight, annularUSymbol, annularFreeQuotient,
      RingHom.comp_apply, map_mul, map_pow, map_add]
    rfl
  let f := Hm.hm P ⟨m, hm⟩
  have hp := puiseuxHm_point P ⟨m, hm⟩
  have ht := puiseuxHm_torus P ⟨m, hm⟩
  have hw := puiseuxHm_weightedUnit P ⟨m, hm⟩ γ hγ
  change f p = AddMonoidAlgebra.single 0 1 at hp
  change f t = AddMonoidAlgebra.single 0 modifiedTorusClass at ht
  change f w = AddMonoidAlgebra.single (-(m : ℚ) * ratValue (uniformizerValue P) γ) 1 at hw
  rw [puiseux_zeta_exponent P hm hpow] at hw
  have hu : f ((p + t) * p) = AddMonoidAlgebra.single 0 modifiedAffineLineClass := by
    rw [map_mul, map_add, hp, ht, ← AddMonoidAlgebra.single_add,
      AddMonoidAlgebra.single_mul_single, add_zero, mul_one,
      modifiedTorusClass, add_comm 1, sub_add_cancel]
  have huN : f ((p + t) * p) ^ N = AddMonoidAlgebra.single 0 (modifiedAffineLineClass ^ N) := by
    rw [hu]
    exact (map_pow (AddMonoidAlgebra.singleZeroRingHom :
      EquivariantVariety.ModifiedRing →+* AddMonoidAlgebra EquivariantVariety.ModifiedRing ℚ) _ N).symm
  have hx : f x = AddMonoidAlgebra.single ((-k : ℤ) : ℚ) (modifiedAffineLineClass ^ N) := by
    change f (((p + t) * p) ^ N * w) = _
    rw [map_mul, map_pow, huN, hw, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [← hq, puiseuxZetaCoeff_quotient_of_hm_single P hm x (-k) _ hx, map_pow]
  change (puiseuxAffineUnit : Hm.Rloc) ^ N * ((puiseuxAffineUnit ^ (-k) : Hm.Rlocˣ) : Hm.Rloc) =
    ((puiseuxAffineUnit ^ ((N : ℤ) - k) : Hm.Rlocˣ) : Hm.Rloc)
  rw [sub_eq_add_neg, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]

/-- Multiplication by a positive power of the disc class product separates the named
point weights over the Laurent base. -/
theorem no_puiseux_collision (P : PuiseuxAmbient) (N : ℕ) (_hN : 0 < N) :
    ¬ Bad (puiseuxLaurentBase P) N := by
  apply no_puiseux_collision_of_coefficient P N (puiseuxZetaCoeff P)
  intro m k γ hγ hm hpow
  exact puiseuxZetaCoeff_stabilized_weight P N m hm k hγ hpow

/-- The concrete Puiseux ambient satisfies the collision exclusion over its Laurent base. -/
theorem no_concrete_puiseux_collision (N : ℕ) (hN : 0 < N) :
    ¬ Bad (puiseuxLaurentBase puiseuxAmbient) N :=
  no_puiseux_collision puiseuxAmbient N hN

/-- Transferring positive-power collisions to the concrete Puiseux ambient suffices
for separation of named Jacobians. -/
theorem namedJacobianSeparatesValues_of_laurent_collision_transfer
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (htransfer : ∀ (T : Setting M) (N : ℕ), 0 < N →
      Bad (LiftClasses.BT T.C.base) N → Bad (puiseuxLaurentBase puiseuxAmbient) N) :
    NamedJacobianSeparatesValues M :=
  namedJacobianSeparatesValues_of_puiseux puiseuxAmbient htransfer no_concrete_puiseux_collision

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.separationToAnnular_uD_eq_annularU
#print axioms FourierSection5.Bdd.puiseuxZetaCoeff_stabilized_weight
#print axioms FourierSection5.Bdd.no_puiseux_collision
#print axioms FourierSection5.Bdd.no_concrete_puiseux_collision
#print axioms FourierSection5.Bdd.namedJacobianSeparatesValues_of_laurent_collision_transfer
