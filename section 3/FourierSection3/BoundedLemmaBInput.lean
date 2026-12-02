import FourierSection3.BoundedCoVIFn

/-!
# Section 3 over `KRC^⋄`: the input of Lemma B (uniform local constancy)

In the bounded setting the local constancy needed by Lemma B, by the definable radius `ι_f` and by
Lemma 4.8 holds at one radius named over the base, at every point (not only at generic points), and
with no normalization of representatives:

* `irep_uniform_radius`: a representative `F(d, x)` of a function on `VFⁿ` with values in `KCC^⋄`
  satisfies `F(d, x) = F(d, x')` (over `S ∪ {(d, x)} ∪ {(d, x')}`) for all `d` as soon as
  `v(xᵢ - x'ᵢ) > δ` for all `i`, with `δ` named over the base;
* `irep_uniform_radius_block`: the same for a parameter block: for `F(d, c, a)` with `c ∈ VFˡ`
  (for instance coding `Γ`-parameters `γ = v(c)`) and `a ∈ VFᵐ`, one radius works in `a` for all `c`
  and all `d`.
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

section LemmaBInput

variable {S : Setting M}

theorem congruent_append_right' {p q : ℕ} {δ : Gamma M} (b : Fin p → VF M) {a a' : Fin q → VF M}
    (h : DiamondIntegral.Section6.Congruent (fun _ => δ) a a') :
    DiamondIntegral.Section6.Congruent (fun _ => δ) (Fin.append b a) (Fin.append b a') := by
  intro i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simpa only [Fin.append_left] using DiamondIntegral.Section6.Congruent.refl (fun _ => δ) b l
  · simpa only [Fin.append_right] using h l

/-- **Uniform local constancy in `x`** of a representative `F(d, x)`, at one named radius. -/
theorem irep_uniform_radius {n : ℕ} (F : S.Fun (1 + n)) :
    ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧ 1 ≤ δ ∧
      ∀ (d : Fin 1 → VF M) (x x' : Fin n → VF M), DiamondIntegral.Section6.Congruent (fun _ => δ) x x' →
        Agr S.hc (Setting.Fun.value S F (Fin.append d x)) (Setting.Fun.value S F (Fin.append d x')) := by
  obtain ⟨δ, hδn, hδ1, hδ⟩ := exists_uniform_radius F
  exact ⟨δ, hδn, hδ1, fun d x x' hxx => hδ _ _ (congruent_append_right' d hxx)⟩

/-- **Uniform local constancy in `a`, uniformly in a parameter block `c`.** -/
theorem irep_uniform_radius_block {l m : ℕ} (F : S.Fun (1 + (l + m))) :
    ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧ 1 ≤ δ ∧
      ∀ (d : Fin 1 → VF M) (c : Fin l → VF M) (a a' : Fin m → VF M),
        DiamondIntegral.Section6.Congruent (fun _ => δ) a a' →
        Agr S.hc (Setting.Fun.value S F (Fin.append d (Fin.append c a)))
          (Setting.Fun.value S F (Fin.append d (Fin.append c a'))) := by
  obtain ⟨δ, hδn, hδ1, hδ⟩ := irep_uniform_radius F
  exact ⟨δ, hδn, hδ1, fun d c a a' haa => hδ d _ _ (congruent_append_right' c haa)⟩

end LemmaBInput

end FourierSection3.Bdd
