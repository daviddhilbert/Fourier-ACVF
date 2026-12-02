import FourierSection5.BoundedLocal

/-!
# Section 5 over `KRC^⋄`: Lemma 5.2 with a uniform radius

`Dist.eq_of_small_radii`: two distributions whose ball values agree at all radii `|c| ≤ |c₀|` (`c₀` a point of the
base) are equal: for larger radii, coherence with the radius `c₀` writes both values as the same integral, and
`𝐨_{v(c₀)}ⁿ` is a unit. The paper's Lemma 5.2, with a radius depending on the point, needs a compactness argument
(definability of the set where two families agree) and stays open.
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

/-- **Lemma 5.2 with a uniform radius**: two distributions whose ball values agree at all radii `|c| ≤ |c₀|`, with `c₀` a
point of the base, are equal (coherence carries the agreement to all radii). -/
theorem Dist.eq_of_small_radii {S : Setting M} {n : ℕ} {D₁ D₂ : Dist S n} (c₀ : VF M) (hc₀ : c₀ ≠ 0)
    (hc₀S : c₀.val ∈ (S.C.base : Set M))
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
      (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
      (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)), InBox e a → Valued.v c ≤ Valued.v c₀ →
        Valued.v c ≤ Valued.v e → D₁.val T hST a ha c hc hcT e he heT = D₂.val T hST a ha c hc hcT e he heT) :
    D₁ = D₂ := by
  refine Dist.ext_val fun T hST a ha c hc hcT e he heT hae hce => ?_
  by_cases hcc : Valued.v c ≤ Valued.v c₀
  · exact h T hST a ha c hc hcT e he heT hae hcc hce
  push Not at hcc
  have hc₀T := hST hc₀S
  have hfam : ifnBc (sce_le hST hc₀T heT) (D₁.fam c₀ e hc₀ he) = ifnBc (sce_le hST hc₀T heT) (D₂.fam c₀ e hc₀ he) := by
    refine ifn_ext_valAt fun x => ?_
    have h₀ := base_subset_ext0 T x
    have hx := coord_mem_ext0 (S := T) x
    rw [ifnBc_ifnBc, ifnBc_ifnBc]
    by_cases hxe : InBox e x
    · exact h _ (hST.trans h₀) x hx c₀ hc₀ (h₀ hc₀T) e he (h₀ heT) hxe le_rfl (hcc.le.trans hce)
    · rw [valAt, valAt, valueKCC_ifnBc, valueKCC_ifnBc, D₁.vanish c₀ e hc₀ he x hxe, D₂.vanish c₀ e hc₀ he x hxe,
        map_zero, map_zero]
  have e₁ := D₁.coh T hST c c₀ e hc hc₀ he hcT hc₀T heT a ha hcc.le hae hce
  have e₂ := D₂.coh T hST c c₀ e hc hc₀ he hcT hc₀T heT a ha hcc.le hae hce
  rw [hfam, ← e₂] at e₁
  have hu : toKCC T (cPow T n c₀ hc₀ hc₀T) * toKCC T (oPow' T n c₀ hc₀ hc₀T) = 1 := by
    rw [← map_mul, mul_comm, oPow'_mul_cPow, map_one]
  calc D₁.val T hST a ha c hc hcT e he heT
      = toKCC T (cPow T n c₀ hc₀ hc₀T) * (toKCC T (oPow' T n c₀ hc₀ hc₀T) * D₁.val T hST a ha c hc hcT e he heT) := by
        rw [← mul_assoc, hu, one_mul]
    _ = D₂.val T hST a ha c hc hcT e he heT := by
        rw [show toKCC T (oPow' T n c₀ hc₀ hc₀T) * D₁.val T hST a ha c hc hcT e he heT =
          toKCC T (oPow' T n c₀ hc₀ hc₀T) * D₂.val T hST a ha c hc hcT e he heT from e₁, ← mul_assoc, hu, one_mul]

end FourierSection5.Bdd
