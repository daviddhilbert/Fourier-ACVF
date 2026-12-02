import FourierSection5.BoundedRegular

/-!
# Section 5 over `KRC^⋄`: distributions given by pieces

A family of **pieces** (`Pieces`) is a function `G_{c,e} ∈ ifn(VFⁿ)` over `S⟨c, e⟩` for all `c, e ≠ 0`, whose
integrals over the balls `𝔬(a, v(c))` (for `a` in the box `|a| ≤ |e|`) depend on `c` only through `v(c)`
and not on the box (`cons_eq`), do not change when `c` is replaced by a smaller radius (`cons_le`), and are,
on a box and a range of radii given by points of the base, the ball integrals of one function over `S` (`unif`).

`Pieces.toDist` is the distribution with family `(G_{c,e} * 𝟙_{𝔬(0, v(c))}) 𝟙_{|x| ≤ |e|}`: its ball values are
`𝔡(a, v(c)) = ∫_{𝔬(a, v(c))} G_{c,e}` (`val_toDist`) and its functional is `𝔡'(f) = ∫ f G_{r,e}` for a radius of
constancy `r` of `f` and a box containing its support (`funct_toDist`). Local uniformity comes from that of the
regular distributions. The Fourier transform of a distribution, the product with a test function and the
tensor product are built this way.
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

section Pieces

variable {S : Setting M} {n : ℕ}

/-- The family `(h * 𝟙_{𝔬(0, v(c))}) 𝟙_{|x| ≤ |e|}` built from a function `h` over `S⟨c, e⟩`. -/
def pieceFam {c e : VF M} (hc : c ≠ 0) (he : e ≠ 0) (h : IFn (sce S c e) n) : IFn (sce S c e) n :=
  mulIFn _ n (convIFn _ n h (indBall _ 0 c hc (fun _ => (sce S c e).zero_mem_base) (c_mem_sce S c e)))
    (cBox _ e he (e_mem_sce S c e))

theorem ifnBc_pieceFam {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {c e : VF M} (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (h : IFn (sce S c e) n) :
    ifnBc (sce_le hST hcT heT) (pieceFam hc he h) =
      mulIFn T n (convIFn T n (ifnBc (sce_le hST hcT heT) h) (indBall T 0 c hc (fun _ => T.zero_mem_base) hcT))
        (cBox T e he heT) := by
  rw [pieceFam, ifnBc_mulIFn, ifnBc_convIFn, ifnBc_indBall, ifnBc_cBox]

theorem valAt_pieceFam {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {c e : VF M} (hc : c ≠ 0) (he : e ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (h : IFn (sce S c e) n)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hbox : InBox e x) :
    valAt (ifnBc (sce_le hST hcT heT) (pieceFam hc he h)) x hx =
      integralIFn T n (mulIFn T n (ifnBc (sce_le hST hcT heT) h) (indBall T x c hc hx hcT)) := by
  rw [ifnBc_pieceFam hST hc he hcT heT, valAt_mulIFn, valAt_cBox_mem _ _ _ _ _ hbox, mul_one, valAt_convIFn_indBall]

end Pieces

/-- **Pieces of a distribution**: functions `G_{c,e}` over `S⟨c, e⟩` whose integrals over the balls `𝔬(a, v(c))` are
consistent; the ball values of the distribution are `∫_{𝔬(a, v(c))} G_{c,e}`. -/
structure Pieces (S : Setting M) (n : ℕ) where
  piece : (c e : VF M) → c ≠ 0 → e ≠ 0 → IFn (sce S c e) n
  /-- The ball integrals depend on `c` only through `v(c)`, and not on the box. -/
  cons_eq : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c c' e e' : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (he : e ≠ 0) (he' : e' ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) (he'T : e'.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)), Valued.v c' = Valued.v c → InBox e a → InBox e' a →
      integralIFn T n (mulIFn T n (ifnBc (sce_le hST hc'T he'T) (piece c' e' hc' he')) (indBall T a c hc ha hcT)) =
        integralIFn T n (mulIFn T n (ifnBc (sce_le hST hcT heT) (piece c e hc he)) (indBall T a c hc ha hcT))
  /-- A smaller radius gives the same ball integrals. -/
  cons_le : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c c' e : VF M) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (he : e ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (hc'T : c'.val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)), Valued.v c' ≤ Valued.v c → Valued.v c ≤ Valued.v e → InBox e a →
      integralIFn T n (mulIFn T n (ifnBc (sce_le hST hc'T heT) (piece c' e hc' he)) (indBall T a c hc ha hcT)) =
        integralIFn T n (mulIFn T n (ifnBc (sce_le hST hcT heT) (piece c e hc he)) (indBall T a c hc ha hcT))
  /-- Local uniformity: on a box and a range of radii given by points of the base, one function over `S`. -/
  unif : ∀ (e c₁ c₂ : VF M) (he : e ≠ 0), c₂ ≠ 0 → ∀ (heS : e.val ∈ (S.C.base : Set M)), c₁.val ∈ (S.C.base : Set M) →
    c₂.val ∈ (S.C.base : Set M) → ∃ g : IFn S n,
      ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c : VF M) (hc : c ≠ 0)
        (hcT : c.val ∈ (T.C.base : Set M)) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)),
        Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e a →
          integralIFn T n (mulIFn T n (ifnBc hST g) (indBall T a c hc ha hcT)) =
            integralIFn T n (mulIFn T n (ifnBc (sce_le hST hcT (hST heS)) (piece c e hc he)) (indBall T a c hc ha hcT))

namespace Pieces

variable {S : Setting M} {n : ℕ} (P : Pieces S n)

/-- **The distribution of a family of pieces.** -/
def toDist : Dist S n where
  fam c e hc he := pieceFam hc he (P.piece c e hc he)
  vanish c e hc he x hx := by
    rw [pieceFam, valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, mul_zero]
  compat T hST c c' e e' hc hc' he he' hcT hc'T heT he'T hv x hx hb hb' := by
    rw [valAt_pieceFam hST hc he hcT heT _ x hx hb, valAt_pieceFam hST hc' he' hc'T he'T _ x hx hb',
      indBall_congr x x c' c hc' hc hx hx hc'T hcT hv.symm
        (fun i => by rw [sub_self, map_zero]; exact (Valuation.pos_iff _).mpr hc'),
      P.cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T x hx hv.symm hb hb']
  inv T hST c e hc he hcT heT x x' hx hx' hb hb' hxx := by
    rw [valAt_pieceFam hST hc he hcT heT _ x hx hb, valAt_pieceFam hST hc he hcT heT _ x' hx' hb',
      indBall_congr x x' c c hc hc hx hx' hcT hcT rfl hxx]
  coh T hST c c' e hc hc' he hcT hc'T heT a ha hcc hbox hce := by
    rw [valAt_pieceFam hST hc he hcT heT _ a ha hbox, ifnBc_pieceFam hST hc' he hc'T heT, mulIFn_comm (convIFn T n _ _),
      ← mulIFn_assoc, mulIFn_indBall_cBox _ _ _ _ _ _ _ _ hbox hce, integral_mul_conv, reflIFn_indBall]
    have h0 : indBall T (-0 : Fin n → VF M) c' hc' (neg_mem_base' (fun _ => T.zero_mem_base)) hc'T =
        indBall T 0 c' hc' (fun _ => T.zero_mem_base) hc'T := by
      congr 1; exact neg_zero
    rw [h0, convIFn_indBall_small _ _ _ _ _ _ _ _ hcc, mulIFn_kccSmul_left, integralIFn_smul,
      mulIFn_comm (indBall T a c hc ha hcT), P.cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc hce hbox]
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    obtain ⟨g, hg⟩ := P.unif e c₁ c₂ he hc₂ heS hc₁S hc₂S
    obtain ⟨F, hF⟩ := regFam_unif g e c₁ c₂ he hc₂ heS hc₁S hc₂S
    refine ⟨F, fun T hST c hc hcT x hx h₂ h₁ hbox => ?_⟩
    rw [hF T hST c hc hcT x hx h₂ h₁ hbox, valAt_regFam g hST c e hc he hcT (hST heS) x hx hbox,
      hg T hST c hc hcT x hx h₂ h₁ hbox]
    exact (valAt_pieceFam hST hc he hcT (hST heS) _ x hx hbox).symm

/-- **The ball values of the distribution of pieces**: `𝔡(a, v(c)) = ∫_{𝔬(a, v(c))} G_{c,e}`. -/
theorem val_toDist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) :
    P.toDist.val T hST a ha c hc hcT e he heT =
      integralIFn T n (mulIFn T n (ifnBc (sce_le hST hcT heT) (P.piece c e hc he)) (indBall T a c hc ha hcT)) :=
  valAt_pieceFam hST hc he hcT heT _ a ha hae

/-- **The functional of the distribution of pieces**: `𝔡'(f) = ∫ f G_{r,e}` for a radius of constancy `r` of `f`
and a box `|x| ≤ |e|` containing its support. -/
theorem funct_toDist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) (r e : VF M) (hr : r ≠ 0)
    (he : e ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))
    (hs : ∀ x, ¬ InBox e x → valueKCC f x = 0) (hcf : ConstAt r f) :
    P.toDist.funct T hST f = integralIFn T n (mulIFn T n f (ifnBc (sce_le hST hrT heT) (P.piece r e hr he))) := by
  rw [Dist.funct_eq _ T hST f r e hr he hrT heT hs hcf]
  unfold Dist.phi
  show toKCC T (cPow T n r hr hrT) * integralIFn T n (mulIFn T n f
    (ifnBc (sce_le hST hrT heT) (pieceFam hr he (P.piece r e hr he)))) = _
  rw [ifnBc_pieceFam hST hr he hrT heT, mulIFn_comm (convIFn T n _ _), ← mulIFn_assoc,
    mulIFn_cBox_of_supp f _ _ _ hs, integral_mul_conv, reflIFn_indBall]
  have h0 : indBall T (-0 : Fin n → VF M) r hr (neg_mem_base' (fun _ => T.zero_mem_base)) hrT =
      indBall T 0 r hr (fun _ => T.zero_mem_base) hrT := by
    congr 1; exact neg_zero
  rw [h0, convIFn_indBall_of_constAt f r hr hrT hcf, mulIFn_kccSmul_left, integralIFn_smul, ← mul_assoc,
    ← map_mul, mul_comm (cPow T n r hr hrT), oPow'_mul_cPow, map_one, one_mul]

end Pieces

end FourierSection5.Bdd
