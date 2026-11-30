import FourierSection3.LinearForms

/-!
# Valuation estimates

`vval x = v(x) ∈ Γ ∪ {∞}` (`∞ = 0` in the multiplicative notation of `GammaTop`, whose order is
the paper's additive order). Ultrametric bounds for sums, products and quotients, and the closure
of `𝔐` and `𝒪` under the ring operations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "Γ∞" => Values.GammaTop (M := M)

theorem vval_eq_hom (x : VFType (M := M)) : vval x = Values.vfValueHom x := rfl

theorem vval_mul (x y : VFType (M := M)) : vval (x * y) = vval x * vval y :=
  map_mul Values.vfValueHom x y

theorem vval_neg (x : VFType (M := M)) : vval (-x) = vval x :=
  SpecialTransformations.Section9.vfValue_neg x

theorem vval_zero : vval (0 : VFType (M := M)) = 0 := Values.vf_value_zero

theorem vval_one : vval (1 : VFType (M := M)) = 1 := Values.vf_value_one

theorem vval_inv (x : VFType (M := M)) : vval x⁻¹ = (vval x)⁻¹ :=
  map_inv₀ Values.vfValueHom x

theorem le_vval_zero (β : Γ∞) : β ≤ vval (0 : VFType (M := M)) := by
  rw [vval_zero, ← Values.infinity_eq_zero]; exact Values.le_infinity _

/-- `v(x + y) ≥ min(v(x), v(y))`. -/
theorem le_vval_add {β : Γ∞} {x y : VFType (M := M)} (hx : β ≤ vval x) (hy : β ≤ vval y) :
    β ≤ vval (x + y) := by
  rcases RVCalc.rv_ultrametric (inferInstance : M ⊨ Axioms.ACVF) x.property y.property with h | h
  · exact le_trans hx ((Values.vrv_le_iff (CanonicalRV.encodedRv x) (CanonicalRV.encodedRv (x + y))).mpr h)
  · exact le_trans hy ((Values.vrv_le_iff (CanonicalRV.encodedRv y) (CanonicalRV.encodedRv (x + y))).mpr h)

theorem lt_vval_add {β : Γ∞} {x y : VFType (M := M)} (hx : β < vval x) (hy : β < vval y) :
    β < vval (x + y) := by
  rcases RVCalc.rv_ultrametric (inferInstance : M ⊨ Axioms.ACVF) x.property y.property with h | h
  · exact lt_of_lt_of_le hx ((Values.vrv_le_iff (CanonicalRV.encodedRv x) (CanonicalRV.encodedRv (x + y))).mpr h)
  · exact lt_of_lt_of_le hy ((Values.vrv_le_iff (CanonicalRV.encodedRv y) (CanonicalRV.encodedRv (x + y))).mpr h)

theorem le_vval_sub {β : Γ∞} {x y : VFType (M := M)} (hx : β ≤ vval x) (hy : β ≤ vval y) :
    β ≤ vval (x - y) := by
  rw [sub_eq_add_neg]; exact le_vval_add hx (by rw [vval_neg]; exact hy)

theorem lt_vval_sub {β : Γ∞} {x y : VFType (M := M)} (hx : β < vval x) (hy : β < vval y) :
    β < vval (x - y) := by
  rw [sub_eq_add_neg]; exact lt_vval_add hx (by rw [vval_neg]; exact hy)

theorem le_vval_sum {β : Γ∞} : ∀ {k : ℕ} (f : Fin k → VFType (M := M)), (∀ i, β ≤ vval (f i)) →
    β ≤ vval (∑ i, f i)
  | 0, _, _ => by rw [Finset.univ_eq_empty, Finset.sum_empty]; exact le_vval_zero β
  | k+1, f, hf => by
    rw [Fin.sum_univ_succ]
    exact le_vval_add (hf 0) (le_vval_sum (fun i => f i.succ) (fun i => hf i.succ))

theorem lt_vval_sum {β : Γ∞} (hβ : β ≠ 0) : ∀ {k : ℕ} (f : Fin k → VFType (M := M)), (∀ i, β < vval (f i)) →
    β < vval (∑ i, f i)
  | 0, _, _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, vval_zero, ← Values.infinity_eq_zero]
    exact lt_of_le_of_ne (Values.le_infinity _) (by rw [Values.infinity_eq_zero]; exact hβ)
  | k+1, f, hf => by
    rw [Fin.sum_univ_succ]
    exact lt_vval_add (hf 0) (lt_vval_sum hβ (fun i => f i.succ) (fun i => hf i.succ))

/-! ### Monotonicity of multiplication in `Γ ∪ {∞}` -/

theorem mul_lt_mul_of_ne_zero {a b c : Γ∞} (h : a < b) (hc : c ≠ 0) : a * c < b * c := by
  rcases lt_or_eq_of_le (mul_le_mul_left (le_of_lt h) c) with h' | h'
  · exact h'
  · exfalso
    have : a = b := by
      have := congrArg (· * c⁻¹) h'
      simpa [mul_assoc, mul_inv_cancel₀ hc] using this
    exact (ne_of_lt h) this

/-! ### `𝔐` and `𝒪` -/

theorem one_ne_zero_top : (1 : Γ∞) ≠ 0 := one_ne_zero

theorem mem_MMset_iff (x : VFType (M := M)) : x ∈ MMset ↔ (1 : Γ∞) < vval x := by
  show (1 : Values.Gamma (M := M)).val < vval x ↔ _
  rw [Values.gamma_val_one]

theorem mem_OOset_iff (x : VFType (M := M)) : x ∈ OOset ↔ (1 : Γ∞) ≤ vval x := by
  show (1 : Values.Gamma (M := M)).val ≤ vval x ↔ _
  rw [Values.gamma_val_one]

theorem MMset_add {x y : VFType (M := M)} (hx : x ∈ MMset) (hy : y ∈ MMset) : x + y ∈ MMset := by
  rw [mem_MMset_iff] at *; exact lt_vval_add hx hy

theorem MMset_sub {x y : VFType (M := M)} (hx : x ∈ MMset) (hy : y ∈ MMset) : x - y ∈ MMset := by
  rw [mem_MMset_iff] at *; exact lt_vval_sub hx hy

theorem OOset_add {x y : VFType (M := M)} (hx : x ∈ OOset) (hy : y ∈ OOset) : x + y ∈ OOset := by
  rw [mem_OOset_iff] at *; exact le_vval_add hx hy

theorem OOset_sub {x y : VFType (M := M)} (hx : x ∈ OOset) (hy : y ∈ OOset) : x - y ∈ OOset := by
  rw [mem_OOset_iff] at *; exact le_vval_sub hx hy

end FourierSection3
