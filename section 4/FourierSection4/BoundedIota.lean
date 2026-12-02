import FourierSection4.BoundedPlancherel

/-!
# Section 4 over `KRC^⋄`: `ι_f` (Definition 4.5), Lemma 4.8 and Lemma 4.9

Let `F` have a support radius `|e₁|` and a radius of constancy `|r|` (`RadiusData`; `e₁, r ∈ VFˣ` stand for
their values, which in the applications lie in `Γ(S)`; every representative has such data with `e₁, r` in the
base, `exists_fourierData`). The function `ι_f` of Definition 4.5 is then given by a formula. In multiplicative notation (`|x| = v(x)` in the value group, `𝔬(a, ρ) = {x : |xᵢ - aᵢ| < ρ}`):

* `ι(a) = min(|r|, |e₁|, 1)` if `|aᵢ| < |e₁|` for all `i`;
* `ι(a) = maxᵢ |aᵢ|` otherwise (this is `v(a)` of the paper, the least `v(aᵢ)` additively).

Proved: `F` is constant on `𝔬(a, ι(a))` (`iota_const`), `ι` is an `𝔬`-partition (`iota_partition`),
`ι(a) = v(a)` outside the support polydisc (`iota_outside`), `ι ≤ μ` multiplicatively, i.e. `h ≥ μ`
(`iota_le_mu`), and **Lemma 4.8**: `ι` is bounded from above additively, by the value of a point of the base
(`lemma_4_8`). The definability of the graph of `ι` over `S` is `iotaGraph_definable`.

**Lemma 4.9**: with `Γ`-valued forms, the constant form `v(a)` contributes the factor `𝐦_{v(a)} = [rv(a)]₀`,
which is `S.jac a` (`= 𝐨_{v(a)} 𝐨₀⁻¹`, `oD_eq`), a scalar of `KRC^⋄`; the lemma is the `KRC^⋄`-linearity of the
integral (`lemma_4_9`).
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
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section Iota

variable {n : ℕ}

/-- `maxᵢ |aᵢ|`. -/
def vmax (a : Fin n → VF M) : G := Finset.univ.sup (fun i => Valued.v (a i))

theorem le_vmax (a : Fin n → VF M) (i : Fin n) : Valued.v (a i) ≤ vmax a :=
  Finset.le_sup (f := fun i => Valued.v (a i)) (Finset.mem_univ i)

theorem v_le_max_sub (x y : VF M) : Valued.v x ≤ max (Valued.v (x - y)) (Valued.v y) := by
  have h := Valuation.map_add (Valued.v : Valuation (VF M) G) (x - y) y
  rwa [sub_add_cancel] at h

theorem v_eq_of_sub_lt {x y : VF M} (h : Valued.v (x - y) < Valued.v y) : Valued.v x = Valued.v y := by
  have h' := Valuation.map_add_eq_of_lt_right (Valued.v : Valuation (VF M) G) h
  rwa [sub_add_cancel] at h'

theorem exists_vmax_attained {a : Fin n → VF M} {e : VF M} (h : ¬ ∀ i, Valued.v (a i) < Valued.v e) :
    ∃ j, Valued.v (a j) = vmax a ∧ Valued.v e ≤ vmax a := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ (fun i => Valued.v (a i))
  exact ⟨j, hj.symm, hi.trans (le_vmax a i)⟩

variable {S : Setting M} {F : S.Fun (1 + n)}

/-- **Radii of a representative**: a support radius `|e₁|` and a radius of constancy `|r|`, given by points
`e₁, r ∈ VF` (not necessarily of the base; their values are what matter). -/
structure RadiusData (F : S.Fun (1 + n)) where
  e₁ : VF M
  r : VF M
  he₁0 : e₁ ≠ 0
  hr0 : r ≠ 0
  supp : XSupp e₁ F
  const : XConst r F

/-- Fourier data give radii. -/
def FourierData.toRadius (D : FourierData F) : RadiusData F := ⟨D.e₁, D.r, D.he₁0, D.hr0, D.supp, D.const⟩

variable (D : RadiusData F)

/-- `min(|r|, |e₁|, 1)`. -/
def RadiusData.iotaIn : G := min (Valued.v D.r) (min (Valued.v D.e₁) 1)

/-- **`ι_f`** (Definition 4.5), from the Fourier data. -/
def RadiusData.iota (a : Fin n → VF M) : G :=
  if ∀ i, Valued.v (a i) < Valued.v D.e₁ then D.iotaIn else vmax a

theorem iotaIn_le_r : D.iotaIn ≤ Valued.v D.r := min_le_left _ _
theorem iotaIn_le_e : D.iotaIn ≤ Valued.v D.e₁ := (min_le_right _ _).trans (min_le_left _ _)
theorem iotaIn_le_one : D.iotaIn ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)

theorem iotaIn_pos : 0 < D.iotaIn :=
  lt_min (v_pos D.hr0) (lt_min (v_pos D.he₁0) zero_lt_one)

/-- The points close to a point outside the box are outside the box, with the same `maxᵢ |aᵢ|`. -/
theorem outside_close {a a' : Fin n → VF M} (ha : ¬ ∀ i, Valued.v (a i) < Valued.v D.e₁)
    (h : ∀ i, Valued.v (a' i - a i) < vmax a) :
    (¬ ∀ i, Valued.v (a' i) < Valued.v D.e₁) ∧ vmax a' = vmax a := by
  obtain ⟨j, hj, hej⟩ := exists_vmax_attained ha
  have haj : Valued.v (a' j) = Valued.v (a j) := v_eq_of_sub_lt (by rw [hj]; exact h j)
  refine ⟨fun h' => absurd (h' j) (not_lt.mpr (by rw [haj, hj]; exact hej)), le_antisymm ?_ ?_⟩
  · refine Finset.sup_le (fun i _ => ?_)
    exact (v_le_max_sub (a' i) (a i)).trans (max_le (h i).le (le_vmax a i))
  · rw [← hj, ← haj]; exact le_vmax a' j

theorem iota_outside (a : Fin n → VF M) (ha : ¬ ∀ i, Valued.v (a i) < Valued.v D.e₁) : D.iota a = vmax a := by
  rw [RadiusData.iota, if_neg ha]

/-- **`F` is constant on `𝔬(a, ι(a))`.** -/
theorem iota_const (a a' a'' : Fin n → VF M) (h' : ∀ i, Valued.v (a' i - a i) < D.iota a)
    (h'' : ∀ i, Valued.v (a'' i - a i) < D.iota a) (d : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S F (Fin.append d a')) (Setting.Fun.value S F (Fin.append d a'')) := by
  by_cases ha : ∀ i, Valued.v (a i) < Valued.v D.e₁
  · rw [RadiusData.iota, if_pos ha] at h' h''
    refine D.const d a' a'' (fun i => ?_)
    have e : a' i - a'' i = (a' i - a i) - (a'' i - a i) := by ring
    rw [e]
    calc Valued.v ((a' i - a i) - (a'' i - a i)) ≤ max (Valued.v (a' i - a i)) (Valued.v (a'' i - a i)) :=
          Valuation.map_sub _ _ _
      _ < D.iotaIn := max_lt (h' i) (h'' i)
      _ ≤ Valued.v D.r := iotaIn_le_r D
  · rw [iota_outside D a ha] at h' h''
    rw [D.supp d a' (outside_close D ha h').1, D.supp d a'' (outside_close D ha h'').1]
    exact Agr.zero

/-- **`ι` is an `𝔬`-partition.** -/
theorem iota_partition (a a' : Fin n → VF M) (h : ∀ i, Valued.v (a' i - a i) < D.iota a) :
    D.iota a' = D.iota a := by
  by_cases ha : ∀ i, Valued.v (a i) < Valued.v D.e₁
  · rw [RadiusData.iota, if_pos ha] at h
    have ha' : ∀ i, Valued.v (a' i) < Valued.v D.e₁ := fun i =>
      (v_le_max_sub (a' i) (a i)).trans_lt (max_lt ((h i).trans_le (iotaIn_le_e D)) (ha i))
    rw [RadiusData.iota, RadiusData.iota, if_pos ha, if_pos ha']
  · rw [iota_outside D a ha] at h
    obtain ⟨ha', hv⟩ := outside_close D ha h
    rw [iota_outside D a ha, iota_outside D a' ha', hv]

/-- **`h ≥ μ`**: `ι(a) ≤ max(maxᵢ |aᵢ|, 1)`, i.e. `ι(a) ≥ min {v(a₁), …, v(aₙ), 0}` additively. -/
theorem iota_le_mu (a : Fin n → VF M) : D.iota a ≤ max (vmax a) 1 := by
  unfold RadiusData.iota
  split_ifs
  · exact (iotaIn_le_one D).trans (le_max_right _ _)
  · exact le_max_left _ _

/-- **Lemma 4.8**: `ι_f(VFⁿ)` is bounded from above (additively): `ι(a) ≥ min(|r|, |e₁|, 1) > 0`, a bound
given by points of the base. -/
theorem lemma_4_8 (a : Fin n → VF M) : D.iotaIn ≤ D.iota a := by
  by_cases ha : ∀ i, Valued.v (a i) < Valued.v D.e₁
  · rw [RadiusData.iota, if_pos ha]
  · rw [iota_outside D a ha]
    obtain ⟨_, _, hej⟩ := exists_vmax_attained ha
    exact (iotaIn_le_e D).trans hej

end Iota

/-! ### Lemma 4.9 -/

section Lemma49

variable {S : Setting M} {n : ℕ}

/-- **Lemma 4.9**: `∫_{(VFⁿ, a)} f = 𝐦_{v(a)}ⁿ ∫ f`, where the constant `Γ`-valued form `v(a)` multiplies the
integrand by `𝐦_{v(a)}ⁿ`, `𝐦_{v(a)} = S.jac a`. -/
theorem lemma_4_9 (a : VF M) (ha : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) (f : IFn S n) :
    integralIFn S n ((S.jac a ha haS) ^ n • f) = (S.jac a ha haS) ^ n • integralIFn S n f :=
  map_smul _ _ _

/-- `𝐦_{v(a)} = 𝐨_{v(a)} 𝐨₀⁻¹`: `S.jac a · 𝐪⁻¹ = 𝐨_{v(a)}` (`𝐪⁻¹ = 𝐨₀ = vol 𝔐`). -/
theorem mFactor_eq (a : VF M) (ha : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) :
    Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (hγe S a ha haS)) = S.jac a ha haS * qInvS S :=
  oD_eq S a ha haS

end Lemma49

/-! ### Lemma B (Section 7) on `VFⁿ`, with `Γ`-parameters -/

section LemmaB

variable {S : Setting M}

/-- **Lemma B on `A = VFⁿ`, with `Γ`-parameters coded by a `VF`-block `c` (`γ = v(c)`).** Every function
`F(d, c, a)` is constant in `a` on the polydiscs of one radius `δ` named over the base, uniformly in `c` and `d`.
So `A' = VFⁿ` (no exceptional set) and `p ≡ δ` is a constant, hence definable, `𝔬`-partition. In the bounded
setting neither integrability nor the `rv`-invariance in `c` of the first version is needed. -/
theorem lemmaB_bounded {l m : ℕ} (F : S.Fun (1 + (l + m))) :
    ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧ 1 ≤ δ ∧
      ∀ (d : Fin 1 → VF M) (c : Fin l → VF M) (a a' : Fin m → VF M),
        DiamondIntegral.Section6.Congruent (fun _ => δ) a a' →
        Agr S.hc (Setting.Fun.value S F (Fin.append d (Fin.append c a)))
          (Setting.Fun.value S F (Fin.append d (Fin.append c a'))) :=
  irep_uniform_radius_block F

end LemmaB

end FourierSection4.Bdd
