import FourierSection5.BoundedPartition

/-!
# Section 5 over `KRC^⋄`: Lemma 5.6, from the stabilization data

The proof of Lemma 5.6 in the paper has two steps. First, from the definability of `𝔡` on `VFⁿ × Γ`, an open definable
`V` with `dim_VF (VFⁿ ∖ V) < n` and a definable `𝔬`-partition `p` of `V` such that `𝔡(·, δ)` is constant on every
`𝔬(a, p(a))`, for all `δ`. Second, by coherence, `f(a) = 𝐨_{p(a)}^{-n} 𝔡(a, p(a))` satisfies `𝔡(𝟙_U) = ∫_U f`.

Here the second step is proved, with the outcome of the first step as data (`Dist.Stab`):

* `Dist.density_stable`: if `𝔡(·, v(c'))` is constant on `𝔬(x, v(c))`, `v(c') ≥ v(c)`, then
  `𝐨_{v(c)}^{-n} 𝔡(x, v(c)) = 𝐨_{v(c')}^{-n} 𝔡(x, v(c'))` (coherence).
* `Dist.Stab.density_eq`: for `x ∈ V` the density `𝐨_γ^{-n} 𝔡(x, γ)` does not depend on the radius `γ ≥ p(x)`;
  `Dist.Stab.val_const`: it is constant on `𝔬(x, p(x))`.
* **`Dist.Stab.lemma_5_6`**: for a test function `φ` supported in `V` and a radius `v(c)` that bounds `p` on its
  support, `𝔡'(φ) = ∫ φ f` with `f = 𝐨_{v(c)}^{-n} 𝔡(·, v(c))`, whatever the radius of constancy of `φ`.

The first step, the existence of `V` and `p` with `dim_VF (VFⁿ ∖ V) < n`, is not proved for an arbitrary distribution:
in the bounded ring the representatives have `VF`-coordinates in their fibres, and the lemma on locally constant
functions (Lemma 8.9 of *Special transformations*) is about fibres in `RV^m`. For a distribution given by one definable
family it is `theoremU_unconditional`, with `VFⁿ ∖ V` a hypersurface.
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

/-! ### Stabilization of the density -/

section Stabilization

variable {S : Setting M} {n : ℕ}

/-- **Stabilization by coherence**: if `𝔡(·, v(c'))` is constant on `𝔬(x, v(c))`, with `v(c') ≥ v(c)`, then
`𝐨_{v(c)}^{-n} 𝔡(x, v(c)) = 𝐨_{v(c')}^{-n} 𝔡(x, v(c'))`. -/
theorem Dist.density_stable (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (c c' : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (hxe : InBox e x) (hc'c : Valued.v c' ≤ Valued.v c)
    (hce : Valued.v c ≤ Valued.v e)
    (hconst : ∀ y ∈ ballV x c,
      D.val (ext0 T y) (hST.trans (base_subset_ext0 T y)) y (coord_mem_ext0 (S := T) y) c' hc'
          (base_subset_ext0 T y hc'T) e he (base_subset_ext0 T y heT) =
        D.val (ext0 T y) (hST.trans (base_subset_ext0 T y)) x (fun i => base_subset_ext0 T y (hx i)) c' hc'
          (base_subset_ext0 T y hc'T) e he (base_subset_ext0 T y heT)) :
    toKCC T (cPow T n c hc hcT) * D.val T hST x hx c hc hcT e he heT =
      toKCC T (cPow T n c' hc' hc'T) * D.val T hST x hx c' hc' hc'T e he heT := by
  have hcoh := D.coh T hST c c' e hc hc' he hcT hc'T heT x hx hc'c hxe hce
  have hmul : mulIFn T n (indBall T x c hc hx hcT) (ifnBc (sce_le hST hc'T heT) (D.fam c' e hc' he)) =
      D.val T hST x hx c' hc' hc'T e he heT • indBall T x c hc hx hcT := by
    refine ifn_ext_valAt fun y => ?_
    have h₀ := base_subset_ext0 T y
    have hy := coord_mem_ext0 (S := T) y
    rw [ifnBc_mulIFn, valAt_mulIFn, ifnBc_kccSmul, valAt_kccSmul, ifnBc_indBall, ifnBc_ifnBc]
    by_cases hyB : y ∈ ballV x c
    · rw [valAt_indBall_mem _ _ _ _ _ _ _ hyB, one_mul, mul_one]
      refine (hconst y hyB).trans ?_
      have h2 := valAt_ifnBc h₀ (ifnBc (sce_le hST hc'T heT) (D.fam c' e hc' he)) x hx
      rw [ifnBc_ifnBc] at h2
      exact h2
    · rw [valAt_indBall_not_mem _ _ _ _ _ _ _ hyB, zero_mul, mul_zero]
  rw [hmul, integralIFn_smul, integral_indBall'] at hcoh
  have hcoh' : toKCC T (oPow' T n c' hc' hc'T) * D.val T hST x hx c hc hcT e he heT =
      D.val T hST x hx c' hc' hc'T e he heT * toKCC T (oPow' T n c hc hcT) := hcoh
  have k1 : toKCC T (oPow' T n c' hc' hc'T) * toKCC T (cPow T n c' hc' hc'T) = 1 := by
    rw [← map_mul, oPow'_mul_cPow, map_one]
  have k2 : toKCC T (oPow' T n c hc hcT) * toKCC T (cPow T n c hc hcT) = 1 := by
    rw [← map_mul, oPow'_mul_cPow, map_one]
  calc toKCC T (cPow T n c hc hcT) * D.val T hST x hx c hc hcT e he heT
      = toKCC T (cPow T n c hc hcT) * (toKCC T (cPow T n c' hc' hc'T) *
          (toKCC T (oPow' T n c' hc' hc'T) * D.val T hST x hx c hc hcT e he heT)) := by
        rw [← mul_assoc (toKCC T (cPow T n c' hc' hc'T)), mul_comm (toKCC T (cPow T n c' hc' hc'T)), k1, one_mul]
    _ = toKCC T (cPow T n c hc hcT) * (toKCC T (cPow T n c' hc' hc'T) *
          (D.val T hST x hx c' hc' hc'T e he heT * toKCC T (oPow' T n c hc hcT))) := by rw [hcoh']
    _ = (toKCC T (oPow' T n c hc hcT) * toKCC T (cPow T n c hc hcT)) *
          (toKCC T (cPow T n c' hc' hc'T) * D.val T hST x hx c' hc' hc'T e he heT) := by ring
    _ = toKCC T (cPow T n c' hc' hc'T) * D.val T hST x hx c' hc' hc'T e he heT := by rw [k2, one_mul]

/-- **The data of the first step of the proof of Lemma 5.6**: an open set `V ⊆ VFⁿ` and an `𝔬`-partition `p` of `V`,
both definable over `S`, such that every `𝔡(·, v(c))` is constant on the polydiscs `𝔬(a, p(a))`, `a ∈ V` (the radius is
the value of a point `c`, as in the definition of a distribution). In the earlier version of the paper
these came from the definability of `𝔡` on `VFⁿ × Γ` (its lemma on locally constant functions), with
`dim_VF (VFⁿ ∖ V) < n`; in the bounded setting the paper takes them as data, and their existence is open for an
arbitrary distribution (`theoremU_unconditional` gives them for a distribution given by one definable family).
The dimension plays no role in what follows. -/
structure Dist.Stab (D : Dist S n) where
  V : Set (Fin n → VF M)
  p : (Fin n → VF M) → Gamma M
  V_def : (S.C.base : Set M).Definable LRV (vfValues '' V)
  V_open : IsOpen V
  p_def : (S.C.base : Set M).Definable LRV (vfGammaGraph V p)
  p_part : IsOpenDiscPartition V p
  ball_sub : ∀ a ∈ V, vfBall a (p a) ⊆ V
  const : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a b : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)), a ∈ V →
    b ∈ vfBall a (p a) → ∀ (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0)
      (heT : e.val ∈ (T.C.base : Set M)), InBox e a → InBox e b → Valued.v c ≤ Valued.v e →
      D.val T hST b hb c hc hcT e he heT = D.val T hST a ha c hc hcT e he heT

namespace Dist.Stab

variable {D : Dist S n} (K : D.Stab)

/-- `𝔡(·, v(c))` is constant on `𝔬(x, p(x))`, for `x ∈ V`. -/
theorem val_const (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (x x' : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hx' : ∀ i, (x' i).val ∈ (T.C.base : Set M)) (hxV : x ∈ K.V)
    (hxx : x' ∈ vfBall x (K.p x)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (hxe : InBox e x) (hx'e : InBox e x') (hce : Valued.v c ≤ Valued.v e) :
    D.val T hST x' hx' c hc hcT e he heT = D.val T hST x hx c hc hcT e he heT :=
  K.const T hST x x' hx hx' hxV hxx c hc hcT e he heT hxe hx'e hce

/-- The same for a radius `δ` that is the value of a point of `T`, in terms of `Dist.ball`. -/
theorem ball_const (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (x x' : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hx' : ∀ i, (x' i).val ∈ (T.C.base : Set M)) (hxV : x ∈ K.V)
    (hxx : x' ∈ vfBall x (K.p x)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (hxe : InBox e x) (hx'e : InBox e x') (hce : Valued.v c ≤ Valued.v e)
    (hδ : Bounded.GammaNamed (T.C.base : Set M) (finiteValue c hc)) :
    D.ball T hST x' hx' (finiteValue c hc) hδ = D.ball T hST x hx (finiteValue c hc) hδ := by
  rw [D.ball_eq_val T hST x' hx' c hc hcT e he heT hx'e hce hδ, D.ball_eq_val T hST x hx c hc hcT e he heT hxe hce hδ]
  exact K.val_const T hST x x' hx hx' hxV hxx c hc hcT e he heT hxe hx'e hce

/-- **The density is independent of the radius**: for `x ∈ V` and radii `v(c') ≥ v(c) ≥ p(x)`,
`𝐨_{v(c)}^{-n} 𝔡(x, v(c)) = 𝐨_{v(c')}^{-n} 𝔡(x, v(c'))`. This common value is `f(x)`. -/
theorem density_eq (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hxV : x ∈ K.V) (c c' : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (hxe : InBox e x) (hpc : (K.p x).val ≤ vfValue c)
    (hc'c : Valued.v c' ≤ Valued.v c) (hce : Valued.v c ≤ Valued.v e) :
    toKCC T (cPow T n c hc hcT) * D.val T hST x hx c hc hcT e he heT =
      toKCC T (cPow T n c' hc' hc'T) * D.val T hST x hx c' hc' hc'T e he heT := by
  refine D.density_stable T hST x hx c c' hc hc' hcT hc'T e he heT hxe hc'c hce (fun y hyB => ?_)
  have h₀ := base_subset_ext0 T y
  exact K.val_const (ext0 T y) (hST.trans h₀) x y (fun i => h₀ (hx i)) (coord_mem_ext0 (S := T) y) hxV
    (fun i => lt_of_le_of_lt hpc ((vlt_iff c _).mpr (hyB i))) c' hc' (h₀ hc'T) e he (h₀ heT) hxe
    (inBox_of_ballV hxe hce hyB) (hc'c.trans hce)

/-- **Lemma 5.6, the formula**: for a test function `φ` supported in `V` (and in the box `|x| ≤ |e|`), and any radius
`v(c)` that bounds `p` on the support of `φ`, `𝔡'(φ) = ∫ φ f` with `f = 𝐨_{v(c)}^{-n} 𝔡(·, v(c))`. The radius of
constancy of `φ` plays no role; by `density_eq` the values of `f` on the support of `φ` do not depend on `c`. -/
theorem lemma_5_6 (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (φ : IFn T n) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (hce : Valued.v c ≤ Valued.v e) (hs : ∀ x, ¬ InBox e x → valueKCC φ x = 0)
    (hV : ∀ x, valueKCC φ x ≠ 0 → x ∈ K.V ∧ (K.p x).val ≤ vfValue c) :
    D.funct T hST φ = integralIFn T n (mulIFn T n φ
      (toKCC T (cPow T n c hc hcT) • ifnBc (sce_le hST hcT heT) (D.fam c e hc he))) := by
  obtain ⟨sd⟩ := exists_sdata φ
  set r := minPt sd.r c with hr
  have hr0 : r ≠ 0 := minPt_ne_zero sd.hr0 hc
  have hrT : r.val ∈ (T.C.base : Set M) := minPt_mem sd.hr hcT
  have hrc : Valued.v r ≤ Valued.v c := minPt_le_right _ _
  have key : mulIFn T n φ (toKCC T (cPow T n r hr0 hrT) • ifnBc (sce_le hST hrT heT) (D.fam r e hr0 he)) =
      mulIFn T n φ (toKCC T (cPow T n c hc hcT) • ifnBc (sce_le hST hcT heT) (D.fam c e hc he)) := by
    refine ifn_ext_valAt fun y => ?_
    have h₀ := base_subset_ext0 T y
    have hy := coord_mem_ext0 (S := T) y
    rw [ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_kccSmul, ifnBc_kccSmul, valAt_kccSmul,
      valAt_kccSmul, ifnBc_ifnBc, ifnBc_ifnBc, kccBc_cPow, kccBc_cPow]
    by_cases hφ : valueKCC φ y = 0
    · rw [← valueKCC_eq_valAt, hφ, zero_mul, zero_mul]
    · obtain ⟨hyV, hpc⟩ := hV y hφ
      have hye : InBox e y := by_contra fun h => hφ (hs y h)
      congr 1
      exact (K.density_eq (ext0 T y) (hST.trans h₀) y hy hyV c r hc hr0 (h₀ hcT) (h₀ hrT) e he (h₀ heT) hye hpc
        hrc hce).symm
  have e1 : ∀ (κ : KCC T) (g : IFn T n),
      κ * integralIFn T n (mulIFn T n φ g) = integralIFn T n (mulIFn T n φ (κ • g)) := fun κ g => by
    rw [mulIFn_comm φ (κ • g), mulIFn_kccSmul_left, integralIFn_smul, mulIFn_comm]
  rw [D.funct_eq T hST φ r e hr0 he hrT heT hs (sd.const.mono (minPt_le_left _ _))]
  unfold Dist.phi
  rw [e1, key]

end Dist.Stab

end Stabilization

end FourierSection5.Bdd
