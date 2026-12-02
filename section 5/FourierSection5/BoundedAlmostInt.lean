import FourierSection5.BoundedVarPartition

/-!
# Section 5 over `KRC^⋄`: almost integrable functions, Lemma 5.14 and Theorem 5.19

**Almost integrable functions** (`AlmostInt`, the paper's `ifn^a_n` in the bounded setting): compatible families of
integrable functions `h_e ∈ ifn(VFⁿ)` over `S⟨e⟩`, one for each box `|x| ≤ |e|`, vanishing off the box. Each `h_e` is
bounded and locally constant at one radius, so `h` is locally constant.

* `AlmostInt.dist`: the distribution `𝔡_h`, with `𝔡_h'(f) = ∫ f h` (`funct_dist`) and `𝔡_h(a, v(c)) = ∫_{𝔬(a, v(c))} h`
  (`val_dist`).
* `AlmostInt.prod`: the product `h 𝔡` (Definition 5.15 for `h ∈ ifn^a_n`), `(h 𝔡)'(f) = 𝔡'(f h)` (`funct_prod`).
* `fourierA`: for `𝔡` supported in the box `|x| ≤ |γ|`, the function `h ∈ ifn^a_n` whose restriction to the box
  `|b| ≤ |ε|` is `𝟙_{|b| ≤ |ε|} ĝ_ε` (`lrHT`); `fourierDist_eq_fourierA`: `𝔡̂ = 𝔡_h` (Lemma 5.14);
  `conv_lrHT`: the identity behind Theorem 5.19.
* `convDist_congr`: the convolution of Definition 5.17 does not depend on the box containing `supp 𝔡₁`.
* `AlmostInt.on_eq_of_dist_eq`: `h` is determined by `𝔡_h` (`valueKCC_eq_zero_of_integrals`: an integrable function is
  determined by its integrals against functions supported in a box, since `𝐨_{v(r)}ⁿ` is a unit); hence `h 𝔡` depends
  only on `𝔡_h` (`prod_congr`). `Dist.IsFn` (`𝔡 = 𝔡_h` for some `h ∈ ifn^a_n`) and the product `Dist.mul`.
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


/-! ### Almost integrable functions -/

/-- The base `S⟨e⟩` of the box `|x| ≤ |e|`. -/
abbrev sbox (S : Setting M) (e : VF M) : Setting M := ext0 S (fun _ : Fin 1 => e)

theorem sbox_le {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {e : VF M} (heT : e.val ∈ (T.C.base : Set M)) :
    ((sbox S e).C.base : Set M) ⊆ T.C.base :=
  reduce_extendVF_le S T _ hST (fun _ => heT)

theorem e_mem_sbox (S : Setting M) (e : VF M) : e.val ∈ ((sbox S e).C.base : Set M) :=
  coord_mem_ext0 (S := S) (fun _ : Fin 1 => e) 0

/-- **An almost integrable function on `VFⁿ`** (`ifn^a_n`) over `KRC^⋄`: its restriction to every box `|x| ≤ |e|`
is an integrable function `h_e` over `S⟨e⟩`, and the restrictions are compatible. Every `h_e` is bounded and locally
constant at one radius, so `h` is locally constant. -/
structure AlmostInt (S : Setting M) (n : ℕ) where
  piece : (e : VF M) → e ≠ 0 → IFn (sbox S e) n
  vanish : ∀ (e : VF M) (he : e ≠ 0) (x : Fin n → VF M), ¬ InBox e x → valueKCC (piece e he) x = 0
  compat : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (e e' : VF M) (he : e ≠ 0) (he' : e' ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (he'T : e'.val ∈ (T.C.base : Set M)) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)), InBox e x → InBox e' x →
      valAt (ifnBc (sbox_le hST heT) (piece e he)) x hx = valAt (ifnBc (sbox_le hST he'T) (piece e' he')) x hx

namespace AlmostInt

variable {S : Setting M} {n : ℕ} (h : AlmostInt S n)

/-- The restriction to the box `|x| ≤ |e|`, over `T ⊇ S⟨e⟩`. -/
def on (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) : IFn T n :=
  ifnBc (sbox_le hST heT) (h.piece e he)

theorem on_vanish (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) : ∀ x, ¬ InBox e x → valueKCC (h.on T hST e he heT) x = 0 :=
  supp_bc _ (h.vanish e he)

/-- **Two restrictions agree on a common box.** -/
theorem mul_on_eq (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (e e' : VF M) (he : e ≠ 0) (he' : e' ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) (he'T : e'.val ∈ (T.C.base : Set M)) (k : IFn T n)
    (hk : ∀ x, ¬ (InBox e x ∧ InBox e' x) → valueKCC k x = 0) :
    mulIFn T n k (h.on T hST e he heT) = mulIFn T n k (h.on T hST e' he' he'T) := by
  refine ifn_ext_valAt fun x => ?_
  have h₀ := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  rw [ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn]
  by_cases hb : InBox e x ∧ InBox e' x
  · congr 1
    rw [on, on, ifnBc_ifnBc, ifnBc_ifnBc]
    exact h.compat _ (hST.trans h₀) e e' he he' (h₀ heT) (h₀ he'T) x hx hb.1 hb.2
  · rw [← valueKCC_eq_valAt, hk x hb, zero_mul, zero_mul]

/-- An integrable function as an almost integrable one. -/
def ofIFn (g : IFn S n) : AlmostInt S n where
  piece e he := mulIFn _ n (ifnBc (base_subset_ext0 S _) g) (cBox _ e he (e_mem_sbox S e))
  vanish e he x hx := by rw [valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, mul_zero]
  compat T hST e e' he he' heT he'T x hx hb hb' := by
    rw [ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_cBox, ifnBc_cBox, valAt_cBox_mem _ _ _ _ _ hb,
      valAt_cBox_mem _ _ _ _ _ hb', ifnBc_ifnBc, ifnBc_ifnBc]

/-! ### The regular distribution of an almost integrable function -/

/-- The pieces of `𝔡_h`: `h` on the box `max(|c|, |e|)`. -/
def regPiece (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) : IFn (sce S c e) n :=
  h.on (sce S c e) (base_subset_ext0 S _) (maxPt c e) (maxPt_ne_zero hc he) (maxPt_mem (c_mem_sce S c e) (e_mem_sce S c e))

theorem ballInBox {a : Fin n → VF M} {c E : VF M} (hae : InBox E a) (hcE : Valued.v c ≤ Valued.v E) :
    ∀ x, ¬ InBox E x → ¬ ∀ i, Valued.v (x i - a i) < Valued.v c := fun x hx h' => hx fun i => by
  have e1 : x i = (x i - a i) + a i := by ring
  rw [e1]; exact Valuation.map_add_le _ ((h' i).le.trans hcE) (hae i)

/-- **Ball integrals of `h` do not depend on the box** containing the ball. -/
theorem integral_on_ball (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (E E' : VF M) (hE : E ≠ 0) (hE' : E' ≠ 0)
    (hET : E.val ∈ (T.C.base : Set M)) (hE'T : E'.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (h1 : InBox E a) (h2 : Valued.v c ≤ Valued.v E) (h1' : InBox E' a) (h2' : Valued.v c ≤ Valued.v E') :
    integralIFn T n (mulIFn T n (h.on T hST E hE hET) (indBall T a c hc ha hcT)) =
      integralIFn T n (mulIFn T n (h.on T hST E' hE' hE'T) (indBall T a c hc ha hcT)) := by
  rw [mulIFn_comm, mulIFn_comm (h.on T hST E' hE' hE'T),
    h.mul_on_eq T hST E E' hE hE' hET hE'T _ (fun x hx => valueKCC_indBall_not_mem _ _ _ _ _ _ (fun hb => hx
      ⟨by_contra fun h0 => ballInBox h1 h2 x h0 hb, by_contra fun h0 => ballInBox h1' h2' x h0 hb⟩))]

theorem ifnBc_on {T U : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (hTU : (T.C.base : Set M) ⊆ U.C.base) (e : VF M)
    (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) :
    ifnBc hTU (h.on T hST e he heT) = h.on U (hST.trans hTU) e he (hTU heT) := by
  rw [on, on, ifnBc_ifnBc]

/-- **The pieces of the regular distribution of an almost integrable function.** -/
def regPieces : Pieces S n where
  piece := h.regPiece
  cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T a ha hv hb hb' := by
    rw [regPiece, regPiece, ifnBc_on, ifnBc_on]
    exact h.integral_on_ball T hST _ _ _ _ _ _ a ha c hc hcT (fun i => (hb' i).trans (le_maxPt_right c' e'))
      (hv.symm.le.trans (le_maxPt_left c' e')) (fun i => (hb i).trans (le_maxPt_right c e)) (le_maxPt_left c e)
  cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc hce hbox := by
    rw [regPiece, regPiece, ifnBc_on, ifnBc_on]
    exact h.integral_on_ball T hST _ _ _ _ _ _ a ha c hc hcT (fun i => (hbox i).trans (le_maxPt_right c' e))
      (hce.trans (le_maxPt_right c' e)) (fun i => (hbox i).trans (le_maxPt_right c e)) (le_maxPt_left c e)
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    by_cases hc₁ : c₁ = 0
    · refine ⟨0, fun T hST c hc hcT a ha h₂ h₁ _ => ?_⟩
      exfalso
      rw [hc₁, map_zero] at h₁
      exact (Valuation.ne_zero_iff _).mpr hc₂ (le_antisymm (h₂.trans h₁) zero_le)
    have hE₀S : (maxPt c₁ e).val ∈ (S.C.base : Set M) := maxPt_mem hc₁S heS
    have hE₀ : maxPt c₁ e ≠ 0 := maxPt_ne_zero hc₁ he
    refine ⟨h.on S subset_rfl (maxPt c₁ e) hE₀ hE₀S, fun T hST c hc hcT a ha h₂ h₁ hbox => ?_⟩
    rw [regPiece, ifnBc_on, ifnBc_on]
    exact h.integral_on_ball T _ _ _ _ _ _ _ a ha c hc hcT (fun i => (hbox i).trans (le_maxPt_right c₁ e))
      (h₁.trans (le_maxPt_left c₁ e)) (fun i => (hbox i).trans (le_maxPt_right c e)) (le_maxPt_left c e)

/-- **The regular distribution `𝔡_h`** of an almost integrable function (Definition 5.1, regular case). -/
def dist : Dist S n := h.regPieces.toDist

/-- **`𝔡_h(a, v(c)) = ∫_{𝔬(a, v(c))} h`.** -/
theorem val_dist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a) :
    h.dist.val T hST a ha c hc hcT e he heT =
      integralIFn T n (mulIFn T n (h.on T hST (maxPt c e) (maxPt_ne_zero hc he) (maxPt_mem hcT heT))
        (indBall T a c hc ha hcT)) := by
  rw [dist, Pieces.val_toDist _ T hST a ha c hc hcT e he heT hae]
  show integralIFn T n (mulIFn T n (ifnBc _ (h.regPiece c e hc he)) _) = _
  rw [regPiece, ifnBc_on]

/-- **`𝔡_h'(f) = ∫ f h`**, computed on any box containing the support of `f`. -/
theorem funct_dist (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) (E : VF M) (hE : E ≠ 0)
    (hET : E.val ∈ (T.C.base : Set M)) (hs : ∀ x, ¬ InBox E x → valueKCC f x = 0) :
    h.dist.funct T hST f = integralIFn T n (mulIFn T n f (h.on T hST E hE hET)) := by
  obtain ⟨sd⟩ := exists_sdata f
  rw [dist, Pieces.funct_toDist _ T hST f sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁ (Dist.suppIn_box sd.supp) sd.const]
  show integralIFn T n (mulIFn T n f (ifnBc _ (h.regPiece sd.r sd.e₁ sd.hr0 sd.he₁0))) = _
  rw [regPiece, ifnBc_on]
  have hk : ∀ x, ¬ (InBox (maxPt sd.r sd.e₁) x ∧ InBox E x) → valueKCC f x = 0 := by
    intro x hx
    by_contra hne
    have h1 : InBox sd.e₁ x := by
      by_contra h'; exact hne (Dist.suppIn_box sd.supp x h')
    have h2 : InBox E x := by
      by_contra h'; exact hne (hs x h')
    exact hx ⟨fun i => (h1 i).trans (le_maxPt_right _ _), h2⟩
  rw [h.mul_on_eq T hST _ E _ hE _ hET f hk]

/-! ### The product `h 𝔡` with an almost integrable function (Definition 5.15) -/

/-- The chosen radii of support and constancy of the restriction of `h` to the box `|x| ≤ |e|`. -/
noncomputable def sdOn (e : VF M) (he : e ≠ 0) : SData (h.piece e he) := Classical.choice (exists_sdata _)

end AlmostInt

/-- **The key identity for products**: `𝐜_{-v(r)}ⁿ ∫ h 𝔡_{r,E} k = 𝔡'(h k)` for `h` supported in `|x| ≤ |E|` and
constant at radius `|r_h| ≥ |r|`, and `k` constant at radius `|r|`. -/
theorem integral_hD' {S : Setting M} {n : ℕ} (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (hT : IFn T n) (E : VF M) (hE : E ≠ 0) (hET : E.val ∈ (T.C.base : Set M))
    (hsupp : ∀ x, ¬ InBox E x → valueKCC hT x = 0) (rh : VF M) (hconst : ConstAt rh hT) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ (T.C.base : Set M)) (hrh : Valued.v r ≤ Valued.v rh) (k : IFn T n) (hk : ConstAt r k) :
    toKCC T (cPow T n r hr hrT) * integralIFn T n (mulIFn T n (mulIFn T n hT
      (ifnBc (sce_le hST hrT hET) (D.fam r E hr hE))) k) = D.funct T hST (mulIFn T n hT k) := by
  rw [D.funct_eq T hST _ r E hr hE hrT hET (supp_mul_left k hsupp) ((hconst.mono hrh).mul hk)]
  unfold Dist.phi
  rw [mulIFn_assoc, mulIFn_comm (ifnBc _ (D.fam r E hr hE)) k, ← mulIFn_assoc]

namespace AlmostInt

variable {S : Setting M} {n : ℕ} (h : AlmostInt S n) (D : Dist S n)

theorem sdOn_r_mem (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) : (h.sdOn e he).r.val ∈ (T.C.base : Set M) := sbox_le hST heT (h.sdOn e he).hr

/-- The pieces of `h 𝔡`: `𝐜_{-v(r)}ⁿ h_E 𝔡_{r,E}` with `E = max(c, e)` and `|r| = min(|c|, |r_{h_E}|)`. -/
def prodPiece (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) : IFn (sce S c e) n :=
  let E := maxPt c e
  let hE : E ≠ 0 := maxPt_ne_zero hc he
  let hEm : E.val ∈ ((sce S c e).C.base : Set M) := maxPt_mem (c_mem_sce S c e) (e_mem_sce S c e)
  let hrm := minPt_mem (c_mem_sce S c e) (h.sdOn_r_mem (sce S c e) (base_subset_ext0 S _) E hE hEm)
  toKCC _ (cPow _ n (minPt c (h.sdOn E hE).r) (minPt_ne_zero hc (h.sdOn E hE).hr0) hrm) •
    mulIFn _ n (h.on _ (base_subset_ext0 S _) E hE hEm)
      (ifnBc (sce_le (base_subset_ext0 S _) hrm hEm) (D.fam (minPt c (h.sdOn E hE).r) E
        (minPt_ne_zero hc (h.sdOn E hE).hr0) hE))

theorem integral_prodPiece (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (c e : VF M) (hc : c ≠ 0)
    (he : e ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) (k : IFn T n)
    (hk : ConstAt (minPt c (h.sdOn (maxPt c e) (maxPt_ne_zero hc he)).r) k) :
    integralIFn T n (mulIFn T n (ifnBc (sce_le hST hcT heT) (h.prodPiece D c e hc he)) k) =
      D.funct T hST (mulIFn T n (h.on T hST (maxPt c e) (maxPt_ne_zero hc he) (maxPt_mem hcT heT)) k) := by
  rw [prodPiece, ifnBc_kccSmul, ifnBc_mulIFn, ifnBc_on, ifnBc_ifnBc, mulIFn_kccSmul_left, integralIFn_smul, kccBc_cPow]
  exact integral_hD' D T hST _ _ _ (maxPt_mem hcT heT) (h.on_vanish T hST _ _ _) _
    ((h.sdOn _ _).const.bc _) _ _ (minPt_mem hcT (h.sdOn_r_mem T hST _ _ (maxPt_mem hcT heT))) (minPt_le_right _ _) k hk

theorem funct_on_ball (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (E E' : VF M) (hE : E ≠ 0) (hE' : E' ≠ 0)
    (hET : E.val ∈ (T.C.base : Set M)) (hE'T : E'.val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    (h1 : InBox E a) (h2 : Valued.v c ≤ Valued.v E) (h1' : InBox E' a) (h2' : Valued.v c ≤ Valued.v E') :
    D.funct T hST (mulIFn T n (h.on T hST E hE hET) (indBall T a c hc ha hcT)) =
      D.funct T hST (mulIFn T n (h.on T hST E' hE' hE'T) (indBall T a c hc ha hcT)) := by
  rw [mulIFn_comm, mulIFn_comm (h.on T hST E' hE' hE'T),
    h.mul_on_eq T hST E E' hE hE' hET hE'T _ (fun x hx => valueKCC_indBall_not_mem _ _ _ _ _ _ (fun hb => hx
      ⟨by_contra fun h0 => ballInBox h1 h2 x h0 hb, by_contra fun h0 => ballInBox h1' h2' x h0 hb⟩))]

/-- **The pieces of `h 𝔡`.** -/
def prodPieces : Pieces S n where
  piece := h.prodPiece D
  cons_eq T hST c c' e e' hc hc' he he' hcT hc'T heT he'T a ha hv hb hb' := by
    rw [h.integral_prodPiece D T hST c' e' hc' he' hc'T he'T _
        ((constAt_indBall a c hc ha hcT).mono ((minPt_le_left _ _).trans hv.le)),
      h.integral_prodPiece D T hST c e hc he hcT heT _ ((constAt_indBall a c hc ha hcT).mono (minPt_le_left _ _))]
    exact h.funct_on_ball D T hST _ _ _ _ _ _ a ha c hc hcT (fun i => (hb' i).trans (le_maxPt_right c' e'))
      (hv.symm.le.trans (le_maxPt_left c' e')) (fun i => (hb i).trans (le_maxPt_right c e)) (le_maxPt_left c e)
  cons_le T hST c c' e hc hc' he hcT hc'T heT a ha hcc hce hbox := by
    rw [h.integral_prodPiece D T hST c' e hc' he hc'T heT _
        ((constAt_indBall a c hc ha hcT).mono ((minPt_le_left _ _).trans hcc)),
      h.integral_prodPiece D T hST c e hc he hcT heT _ ((constAt_indBall a c hc ha hcT).mono (minPt_le_left _ _))]
    exact h.funct_on_ball D T hST _ _ _ _ _ _ a ha c hc hcT (fun i => (hbox i).trans (le_maxPt_right c' e))
      (hce.trans (le_maxPt_right c' e)) (fun i => (hbox i).trans (le_maxPt_right c e)) (le_maxPt_left c e)
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    by_cases hc₁ : c₁ = 0
    · refine ⟨0, fun T hST c hc hcT a ha h₂ h₁ _ => ?_⟩
      exfalso
      rw [hc₁, map_zero] at h₁
      exact (Valuation.ne_zero_iff _).mpr hc₂ (le_antisymm (h₂.trans h₁) zero_le)
    have hE₀S : (maxPt c₁ e).val ∈ (S.C.base : Set M) := maxPt_mem hc₁S heS
    have hE₀ : maxPt c₁ e ≠ 0 := maxPt_ne_zero hc₁ he
    have hr₀S : (minPt c₂ (h.sdOn (maxPt c₁ e) hE₀).r).val ∈ (S.C.base : Set M) :=
      minPt_mem hc₂S (h.sdOn_r_mem S subset_rfl _ _ hE₀S)
    have hr₀ : minPt c₂ (h.sdOn (maxPt c₁ e) hE₀).r ≠ 0 := minPt_ne_zero hc₂ (h.sdOn _ _).hr0
    have hdown : ((sce S (minPt c₂ (h.sdOn (maxPt c₁ e) hE₀).r) (maxPt c₁ e)).C.base : Set M) ⊆ S.C.base :=
      ext0_le_self _ (fun j => by fin_cases j; exacts [hr₀S, hE₀S])
    refine ⟨toKCC S (cPow S n _ hr₀ hr₀S) • mulIFn S n (h.on S subset_rfl (maxPt c₁ e) hE₀ hE₀S)
      (ifnBc hdown (D.fam _ (maxPt c₁ e) hr₀ hE₀)), fun T hST c hc hcT a ha h₂ h₁ hbox => ?_⟩
    rw [h.integral_prodPiece D T hST c e hc he hcT (hST heS) _ ((constAt_indBall a c hc ha hcT).mono (minPt_le_left _ _)),
      ifnBc_kccSmul, ifnBc_mulIFn, ifnBc_on, ifnBc_ifnBc, mulIFn_kccSmul_left, integralIFn_smul, kccBc_cPow,
      integral_hD' D T hST _ _ _ (hST hE₀S) (h.on_vanish T _ _ _ _) _ ((h.sdOn _ _).const.bc _) _ _ (hST hr₀S)
        (minPt_le_right _ _) _ ((constAt_indBall a c hc ha hcT).mono ((minPt_le_left _ _).trans h₂))]
    exact h.funct_on_ball D T _ _ _ _ _ _ _ a ha c hc hcT (fun i => (hbox i).trans (le_maxPt_right c₁ e))
      (h₁.trans (le_maxPt_left c₁ e)) (fun i => (hbox i).trans (le_maxPt_right c e)) (le_maxPt_left c e)

/-- **Definition 5.15: the product `h 𝔡`** of a distribution with a locally constant `h ∈ ifn^a_n`. -/
def prod : Dist S n := (h.prodPieces D).toDist

/-- **`(h 𝔡)'(f) = 𝔡'(f h)`**, with `h` restricted to any box containing the support of `f`. -/
theorem funct_prod (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) (E : VF M) (hE : E ≠ 0)
    (hET : E.val ∈ (T.C.base : Set M)) (hs : ∀ x, ¬ InBox E x → valueKCC f x = 0) :
    (h.prod D).funct T hST f = D.funct T hST (mulIFn T n f (h.on T hST E hE hET)) := by
  obtain ⟨sd⟩ := exists_sdata f
  rw [prod, Pieces.funct_toDist _ T hST f sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁ (Dist.suppIn_box sd.supp) sd.const]
  show integralIFn T n (mulIFn T n f (ifnBc _ (h.prodPiece D sd.r sd.e₁ sd.hr0 sd.he₁0))) = _
  rw [mulIFn_comm, h.integral_prodPiece D T hST sd.r sd.e₁ sd.hr0 sd.he₁0 sd.hr sd.he₁ f
    (sd.const.mono (minPt_le_left _ _)), mulIFn_comm]
  have hk : ∀ x, ¬ (InBox (maxPt sd.r sd.e₁) x ∧ InBox E x) → valueKCC f x = 0 := by
    intro x hx
    by_contra hne
    have h1 : InBox sd.e₁ x := by
      by_contra h'; exact hne (Dist.suppIn_box sd.supp x h')
    have h2 : InBox E x := by
      by_contra h'; exact hne (hs x h')
    exact hx ⟨fun i => (h1 i).trans (le_maxPt_right _ _), h2⟩
  rw [h.mul_on_eq T hST _ E _ hE _ hET f hk]

end AlmostInt

/-! ### The function `h` of Lemma 5.14 -/

section Global

variable {S : Setting M} {n : ℕ} (D : Dist S n) {γ : VF M} (hγ : γ ≠ 0) (hγS : γ.val ∈ (S.C.base : Set M))

/-- `g = 𝐜_{-v(r)}ⁿ 𝟙_{|x| ≤ |γ|} 𝔡_{r,γ}` over `T`, `|r| = min(|ε|⁻¹, |γ|)`. -/
def lrFunT (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (ε : VF M) (hε : ε ≠ 0)
    (hεT : ε.val ∈ (T.C.base : Set M)) : IFn T n :=
  toKCC T (cPow T n (lrRad ε γ) (minPt_ne_zero (inv_ne_zero hε) hγ) (minPt_mem (base_inv hεT) (hST hγS))) •
    mulIFn T n (cBox T γ hγ (hST hγS)) (ifnBc (sce_le hST (minPt_mem (base_inv hεT) (hST hγS)) (hST hγS))
      (D.fam (lrRad ε γ) γ (minPt_ne_zero (inv_ne_zero hε) hγ) hγ))

/-- `h_ε = 𝟙_{|b| ≤ |ε|} ĝ`: the restriction of `𝔡̂` to the box `|b| ≤ |ε|` as a function. -/
def lrHT (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (ε : VF M) (hε : ε ≠ 0)
    (hεT : ε.val ∈ (T.C.base : Set M)) : IFn T n :=
  mulIFn T n (cBox T ε hε hεT) (fourierIFn T n (lrFunT D hγ hγS T hST ε hε hεT))

theorem ifnBc_lrFunT {T U : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (h : (T.C.base : Set M) ⊆ U.C.base)
    (ε : VF M) (hε : ε ≠ 0) (hεT : ε.val ∈ (T.C.base : Set M)) :
    ifnBc h (lrFunT D hγ hγS T hST ε hε hεT) = lrFunT D hγ hγS U (hST.trans h) ε hε (h hεT) := by
  rw [lrFunT, lrFunT, ifnBc_kccSmul, ifnBc_mulIFn, ifnBc_cBox, ifnBc_ifnBc, kccBc_cPow]

theorem ifnBc_lrHT {T U : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (h : (T.C.base : Set M) ⊆ U.C.base)
    (ε : VF M) (hε : ε ≠ 0) (hεT : ε.val ∈ (T.C.base : Set M)) :
    ifnBc h (lrHT D hγ hγS T hST ε hε hεT) = lrHT D hγ hγS U (hST.trans h) ε hε (h hεT) := by
  rw [lrHT, lrHT, ifnBc_mulIFn, ifnBc_cBox, ifnBc_fourierIFn, ifnBc_lrFunT]

theorem supp_lrFunT (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (ε : VF M) (hε : ε ≠ 0)
    (hεT : ε.val ∈ (T.C.base : Set M)) : ∀ x, ¬ InBox γ x → valueKCC (lrFunT D hγ hγS T hST ε hε hεT) x = 0 :=
  fun x hx => by rw [lrFunT, valueKCC_kccSmul, valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, zero_mul, mul_zero]

/-- **`ĝ(b) = 𝔡'(exp_b 𝟙_{|x| ≤ |γ|})`** for `|b| ≤ |ε|`. -/
theorem valAt_fourier_lrFunT (hD : D.VanishOff γ) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (ε : VF M)
    (hε : ε ≠ 0) (hεT : ε.val ∈ (T.C.base : Set M)) (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M))
    (hbε : InBox ε b) :
    valAt (fourierIFn T n (lrFunT D hγ hγS T hST ε hε hεT)) b hb =
      D.funct T hST (twistIFn T b hb (cBox T γ hγ (hST hγS))) := by
  have hr : lrRad ε γ ≠ 0 := minPt_ne_zero (inv_ne_zero hε) hγ
  have hrT : (lrRad ε γ).val ∈ (T.C.base : Set M) := minPt_mem (base_inv hεT) (hST hγS)
  have hrb : ∀ i, Valued.v (lrRad ε γ) * Valued.v (b i) ≤ 1 := fun i =>
    (mul_le_mul_of_nonneg_left (hbε i) zero_le).trans (lrRad_mul_le ε γ hε)
  rw [lrFunT, mulIFn_comm (cBox T γ hγ (hST hγS)),
    mulIFn_cBox_of_supp _ γ hγ (hST hγS) (supp_bc _ (D.vanish _ _ hr hγ))]
  exact valAt_fourier_piece D hγ hγS hD T hST _ γ hr hγ hrT (hST hγS) le_rfl (minPt_le_right _ _) b hb hrb

/-- **`∫ f h_ε = 𝔡'(f̂)`** for `f` supported in `|x| ≤ |ε|` (the computation behind Lemma 5.14). -/
theorem integral_lrHT (hD : D.VanishOff γ) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (ε : VF M)
    (hε : ε ≠ 0) (hεT : ε.val ∈ (T.C.base : Set M)) (f : IFn T n) (hs : ∀ x, ¬ InBox ε x → valueKCC f x = 0) :
    integralIFn T n (mulIFn T n f (lrHT D hγ hγS T hST ε hε hεT)) = D.funct T hST (fourierIFn T n f) := by
  have hr : lrRad ε γ ≠ 0 := minPt_ne_zero (inv_ne_zero hε) hγ
  have hrT : (lrRad ε γ).val ∈ (T.C.base : Set M) := minPt_mem (base_inv hεT) (hST hγS)
  have hcφ : ConstAt (lrRad ε γ) (fourierIFn T n f) := constAt_fourier_of_supp f ε _ hε hs (lrRad_mul_le ε γ hε)
  rw [lrHT, ← mulIFn_assoc, mulIFn_cBox_of_supp f ε hε hεT hs, integral_mul_fourier, lrFunT,
    mulIFn_comm (fourierIFn T n f), mulIFn_kccSmul_left, integralIFn_smul, mulIFn_rot,
    integral_piece_funct D T hST (lrRad ε γ) γ hr hγ hrT (hST hγS) _
      (hcφ.mul (constAt_cBox γ _ hγ (hST hγS) (minPt_le_right _ _))) (minPt_le_right _ _)]
  refine D.funct_eq_of_vanishOff hD T hST _ _ (fun x hx => ?_)
  rw [valueKCC_mulIFn, valueKCC_mulIFn, valueKCC_cBox_mem _ _ _ _ hx, mul_one, mul_one]

/-- **The almost integrable function `ĥ` of a distribution supported in `|x| ≤ |γ|`**: on the box `|b| ≤ |e|`, it is
`h_e(b) = 𝔡'(exp_b 𝟙_{|x| ≤ |γ|})`. -/
def fourierA (hD : D.VanishOff γ) : AlmostInt S n where
  piece e he := lrHT D hγ hγS (sbox S e) (base_subset_ext0 S _) e he (e_mem_sbox S e)
  vanish e he x hx := by rw [lrHT, valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, zero_mul]
  compat T hST e e' he he' heT he'T x hx hb hb' := by
    rw [ifnBc_lrHT, ifnBc_lrHT, lrHT, lrHT, valAt_mulIFn, valAt_mulIFn, valAt_cBox_mem _ _ _ _ _ hb,
      valAt_cBox_mem _ _ _ _ _ hb', one_mul, one_mul, valAt_fourier_lrFunT D hγ hγS hD T _ e he _ x hx hb,
      valAt_fourier_lrFunT D hγ hγS hD T _ e' he' _ x hx hb']

theorem fourierA_on (hD : D.VanishOff γ) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (E : VF M) (hE : E ≠ 0)
    (hET : E.val ∈ (T.C.base : Set M)) :
    (fourierA D hγ hγS hD).on T hST E hE hET = lrHT D hγ hγS T hST E hE hET := by
  show ifnBc _ (lrHT D hγ hγS (sbox S E) _ E hE _) = _
  rw [ifnBc_lrHT]

/-- **The computation behind Theorem 5.19**: `(𝔡₁ * 𝔡₂)'((f 𝟙_{|x| ≤ |ε|})^) = 𝔡₂'((f h_ε)^)`. -/
theorem conv_lrHT (D₂ : Dist S n) (hD : D.VanishOff γ) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (ε : VF M) (hε : ε ≠ 0) (hεT : ε.val ∈ (T.C.base : Set M)) (f : IFn T n) :
    (convDist D D₂ hγ hγS hD).funct T hST (fourierIFn T n (mulIFn T n f (cBox T ε hε hεT))) =
      D₂.funct T hST (fourierIFn T n (mulIFn T n f (lrHT D hγ hγS T hST ε hε hεT))) := by
  obtain ⟨sd⟩ := exists_sdata f
  have hγT := hST hγS
  set ρ := lrRad ε γ with hρdef
  have hρ : ρ ≠ 0 := minPt_ne_zero (inv_ne_zero hε) hγ
  have hρT : ρ.val ∈ (T.C.base : Set M) := minPt_mem (base_inv hεT) hγT
  set rs := minPt (minPt sd.r ε) γ⁻¹ with hrsdef
  have hrs : rs ≠ 0 := minPt_ne_zero (minPt_ne_zero sd.hr0 hε) (inv_ne_zero hγ)
  have hrsT : rs.val ∈ (T.C.base : Set M) := minPt_mem (minPt_mem sd.hr hεT) (base_inv hγT)
  have hrs1 : Valued.v rs ≤ Valued.v sd.r := (minPt_le_left _ _).trans (minPt_le_left _ _)
  have hrs2 : Valued.v rs ≤ Valued.v ε := (minPt_le_left _ _).trans (minPt_le_right _ _)
  have hrs3 : Valued.v rs ≤ Valued.v γ⁻¹ := minPt_le_right _ _
  set e := rs⁻¹ with hedef
  have he : e ≠ 0 := inv_ne_zero hrs
  have heT : e.val ∈ (T.C.base : Set M) := base_inv hrsT
  set k := mulIFn T n f (cBox T ε hε hεT) with hkdef
  set g := lrFunT D hγ hγS T hST ε hε hεT with hgdef
  set H := lrHT D hγ hγS T hST ε hε hεT with hHdef
  set k₂ := mulIFn T n f H with hk₂def
  have hk_supp : ∀ x, ¬ InBox ε x → valueKCC k x = 0 := fun x hx => by
    rw [hkdef, valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, mul_zero]
  have hk₂_supp : ∀ x, ¬ InBox ε x → valueKCC k₂ x = 0 := fun x hx => by
    rw [hk₂def, hHdef, lrHT, valueKCC_mulIFn, valueKCC_mulIFn, valueKCC_cBox_not_mem _ _ _ _ hx, zero_mul, mul_zero]
  have hFg : ConstAt γ⁻¹ (fourierIFn T n g) :=
    constAt_fourier_of_supp g γ γ⁻¹ hγ (supp_lrFunT D hγ hγS T hST ε hε hεT) (v_inv_mul_le_one hγ le_rfl)
  have hk_const : ConstAt rs k := (sd.const.mono hrs1).mul (constAt_cBox ε rs hε hεT hrs2)
  have hk₂_const : ConstAt rs k₂ :=
    (sd.const.mono hrs1).mul ((constAt_cBox ε rs hε hεT hrs2).mul (hFg.mono hrs3))
  have hFk_const : ConstAt ρ (fourierIFn T n k) := constAt_fourier_of_supp k ε ρ hε hk_supp (lrRad_mul_le ε γ hε)
  have hFk₂_const : ConstAt ρ (fourierIFn T n k₂) :=
    constAt_fourier_of_supp k₂ ε ρ hε hk₂_supp (lrRad_mul_le ε γ hε)
  have hFk_supp := supp_fourier_of_constAt k rs hrs hrsT hk_const
  have hFk₂_supp := supp_fourier_of_constAt k₂ rs hrs hrsT hk₂_const
  have hE₁T : (maxPt ρ γ).val ∈ (T.C.base : Set M) := maxPt_mem hρT hγT
  have hE₁ : maxPt ρ γ ≠ 0 := maxPt_ne_zero hρ hγ
  have hE₂T : (bigBox ρ e γ).val ∈ (T.C.base : Set M) := maxPt_mem (maxPt_mem hρT heT) hγT
  have hE₂ : bigBox ρ e γ ≠ 0 := maxPt_ne_zero (maxPt_ne_zero hρ he) hγ
  set G₁ := toKCC T (cPow T n ρ hρ hρT) • ifnBc (sce_le hST hρT hE₁T) (D.fam ρ (maxPt ρ γ) hρ hE₁) with hG₁def
  set G₂ := toKCC T (cPow T n ρ hρ hρT) • ifnBc (sce_le hST hρT hE₂T) (D₂.fam ρ (bigBox ρ e γ) hρ hE₂) with hG₂def
  have hL5 : mulIFn T n (cBox T ε hε hεT) (fourierIFn T n G₁) = H := by
    refine ifn_ext_valAt fun x => ?_
    have h₀ := base_subset_ext0 T x
    have hx := coord_mem_ext0 (S := T) x
    rw [hHdef, lrHT, ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_cBox]
    by_cases hxε : InBox ε x
    · congr 1
      rw [ifnBc_fourierIFn, ifnBc_fourierIFn, hG₁def, ifnBc_kccSmul, ifnBc_ifnBc, kccBc_cPow, ifnBc_lrFunT,
        valAt_fourier_piece D hγ hγS hD _ (hST.trans h₀) ρ (maxPt ρ γ) hρ hE₁ (h₀ hρT) (h₀ hE₁T) (le_maxPt_right ρ γ)
          (le_maxPt_left ρ γ) x hx (fun i => (mul_le_mul_of_nonneg_left (hxε i) zero_le).trans (lrRad_mul_le ε γ hε)),
        valAt_fourier_lrFunT D hγ hγS hD _ (hST.trans h₀) ε hε _ x hx hxε]
    · rw [show valAt (cBox (ext0 T x) ε hε (h₀ hεT)) x hx = 0 by
        rw [valAt, valueKCC_cBox_not_mem _ _ _ _ hxε, map_zero], zero_mul, zero_mul]
  rw [convDist, Pieces.funct_toDist _ T hST _ ρ e hρ he hρT heT hFk_supp hFk_const]
  show integralIFn T n (mulIFn T n _ (ifnBc _ (convPiece D D₂ hγ hγS ρ e hρ he))) = _
  rw [ifnBc_convPiece D D₂ hγ hγS T hST ρ e hρ he hρT heT, ← hG₁def, ← hG₂def, mulIFn_comm, integral_mul_fourier,
    fourierIFn_convIFn]
  have hre : mulIFn T n (mulIFn T n (fourierIFn T n G₁) (fourierIFn T n G₂)) k =
      mulIFn T n (fourierIFn T n G₂) (mulIFn T n f (mulIFn T n (cBox T ε hε hεT) (fourierIFn T n G₁))) :=
    ifn_ext fun x => by simp only [hkdef, valueKCC_mulIFn]; ring
  rw [hre, hL5, ← hk₂def, ← integral_mul_fourier, hG₂def, mulIFn_kccSmul_left, integralIFn_smul,
    integral_piece_funct D₂ T hST ρ _ hρ hE₂ hρT hE₂T _ hFk₂_const (le_bigBox_c ρ e γ),
    mulIFn_cBox_of_supp _ _ hE₂ hE₂T (fun x hx => hFk₂_supp x (fun h => hx (fun i => (h i).trans (le_bigBox_e ρ e γ))))]

end Global

/-! ### The convolution does not depend on the box -/

section ConvCongr

variable {S : Setting M} {n : ℕ}

theorem convDist_congr_le (D₁ D₂ : Dist S n) {γ γ' : VF M} (hγ : γ ≠ 0) (hγS : γ.val ∈ (S.C.base : Set M))
    (hγ' : γ' ≠ 0) (hγ'S : γ'.val ∈ (S.C.base : Set M)) (hV : D₁.VanishOff γ) (hV' : D₁.VanishOff γ')
    (hle : Valued.v γ ≤ Valued.v γ') : convDist D₁ D₂ hγ hγS hV = convDist D₁ D₂ hγ' hγ'S hV' := by
  refine Dist.ext_val fun T hST a ha c hc hcT e he heT hae _ => ?_
  rw [val_convDist _ _ _ _ _ T hST a ha c hc hcT e he heT hae, val_convDist _ _ _ _ _ T hST a ha c hc hcT e he heT hae]
  refine Dist.funct_eq_of_vanishOff hV T hST _ _ (fun x hxγ => ?_)
  have h₀ := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  have hb1 : InBox (bigBox c e γ) (a - x) :=
    inBox_sub (fun i => (hae i).trans (le_bigBox_e c e γ)) (fun i => (hxγ i).trans (le_bigBox_γ c e γ))
  have hb2 : InBox (bigBox c e γ') (a - x) :=
    inBox_sub (fun i => (hae i).trans (le_bigBox_e c e γ')) (fun i => ((hxγ i).trans hle).trans (le_bigBox_γ c e γ'))
  rw [valueKCC_eq_valAt, valueKCC_eq_valAt, ifnBc_kerConv, ifnBc_kerConv,
    valAt_kerConv_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hxγ le_rfl (le_bigBox_c c e γ) hb1,
    valAt_kerConv_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx (fun i => (hxγ i).trans hle) le_rfl (le_bigBox_c c e γ') hb2]
  exact D₂.val_indep _ _ _ _ c c hc hc _ _ rfl _ _ _ _ _ _ hb1 hb2

/-- **The convolution does not depend on the box** containing the support of `𝔡₁`. -/
theorem convDist_congr (D₁ D₂ : Dist S n) {γ γ' : VF M} (hγ : γ ≠ 0) (hγS : γ.val ∈ (S.C.base : Set M))
    (hγ' : γ' ≠ 0) (hγ'S : γ'.val ∈ (S.C.base : Set M)) (hV : D₁.VanishOff γ) (hV' : D₁.VanishOff γ') :
    convDist D₁ D₂ hγ hγS hV = convDist D₁ D₂ hγ' hγ'S hV' := by
  rcases le_total (Valued.v γ) (Valued.v γ') with h | h
  · exact convDist_congr_le D₁ D₂ hγ hγS hγ' hγ'S hV hV' h
  · exact (convDist_congr_le D₁ D₂ hγ' hγ'S hγ hγS hV' hV h).symm

end ConvCongr

/-! ### An almost integrable function is determined by its distribution -/

section Determined

variable {S : Setting M} {n : ℕ}

theorem valueKCC_sub' {T : Setting M} (f g : IFn T n) (x : Fin n → VF M) :
    valueKCC (f - g) x = valueKCC f x - valueKCC g x := by
  rw [eq_sub_iff_add_eq, ← valueKCC_add, sub_add_cancel]

theorem ifnBc_sub' {T U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (f g : IFn T n) :
    ifnBc h (f - g) = ifnBc h f - ifnBc h g := by
  rw [eq_sub_iff_add_eq, ← ifnBc_add', sub_add_cancel]

theorem mulIFn_sub_right' {T : Setting M} (f g g' : IFn T n) :
    mulIFn T n f (g - g') = mulIFn T n f g - mulIFn T n f g' := by
  rw [eq_sub_iff_add_eq, ← mulIFn_add_right, sub_add_cancel]

/-- **An integrable function is determined by its integrals** against the functions supported in a box: if
`∫ f g = 0` for every such `f` over every `T ⊇ S`, then `g` vanishes on the box. -/
theorem valueKCC_eq_zero_of_integrals (g : IFn S n) (E : VF M) (hE : E ≠ 0) (hES : E.val ∈ (S.C.base : Set M))
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n),
      (∀ x, ¬ InBox E x → valueKCC f x = 0) → integralIFn T n (mulIFn T n f (ifnBc hST g)) = 0)
    (x : Fin n → VF M) (hx : InBox E x) : valueKCC g x = 0 := by
  obtain ⟨sd⟩ := exists_sdata g
  set r := minPt sd.r E
  have hr0 : r ≠ 0 := minPt_ne_zero sd.hr0 hE
  have hrS : r.val ∈ (S.C.base : Set M) := minPt_mem sd.hr hES
  have h₀ := base_subset_ext0 S x
  have hxU := coord_mem_ext0 (S := S) x
  have hz := h _ h₀ (indBall (ext0 S x) x r hr0 hxU (h₀ hrS))
    (fun y hy => valueKCC_indBall_not_mem _ _ _ _ _ _ (AlmostInt.ballInBox hx (minPt_le_right _ _) y hy))
  rw [mulIFn_comm, mulIFn_indBall_of_constAt _ r hr0 (h₀ hrS) x hxU ((sd.const.mono (minPt_le_left _ _)).bc h₀),
    integralIFn_smul, integral_indBall'] at hz
  have h1 := congrArg (· * toKCC (ext0 S x) (cPow (ext0 S x) n r hr0 (h₀ hrS))) hz
  rw [mul_assoc, ← map_mul, oPow'_mul_cPow, map_one, mul_one, zero_mul] at h1
  rw [valueKCC_eq_valAt]
  exact h1

namespace AlmostInt

/-- **`h` is determined by `𝔡_h`**: almost integrable functions with the same distribution have the same
restrictions to the boxes. -/
theorem on_eq_of_dist_eq {h h' : AlmostInt S n} (hh : h.dist = h'.dist) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (E : VF M) (hE : E ≠ 0) (hET : E.val ∈ (T.C.base : Set M)) :
    h.on T hST E hE hET = h'.on T hST E hE hET := by
  refine ifn_ext fun x => ?_
  by_cases hx : InBox E x
  · refine sub_eq_zero.mp ?_
    rw [← valueKCC_sub']
    refine valueKCC_eq_zero_of_integrals _ E hE hET (fun U hTU f hf => ?_) x hx
    rw [ifnBc_sub', ifnBc_on, ifnBc_on, mulIFn_sub_right', map_sub, ← h.funct_dist U _ f E hE _ hf,
      ← h'.funct_dist U _ f E hE _ hf, hh, sub_self]
  · rw [h.on_vanish T hST E hE hET x hx, h'.on_vanish T hST E hE hET x hx]

/-- **`h 𝔡` depends only on `𝔡_h`.** -/
theorem prod_congr {h h' : AlmostInt S n} (hh : h.dist = h'.dist) (D : Dist S n) : h.prod D = h'.prod D := by
  refine Dist.ext_funct fun T hST f => ?_
  obtain ⟨sd⟩ := exists_sdata f
  have hs := Dist.suppIn_box sd.supp
  rw [h.funct_prod D T hST f sd.e₁ sd.he₁0 sd.he₁ hs, h'.funct_prod D T hST f sd.e₁ sd.he₁0 sd.he₁ hs,
    on_eq_of_dist_eq hh]

end AlmostInt

/-- **`𝔡` is given by an almost integrable function**: `𝔡 = 𝔡_h` with `h ∈ ifn^a_n` (so `h` is locally constant). -/
def Dist.IsFn (D : Dist S n) : Prop := ∃ h : AlmostInt S n, D = h.dist

/-- **The product `𝔡 𝔡'`** when `𝔡 = 𝔡_h` with `h ∈ ifn^a_n` (Definition 5.15): `h 𝔡'`, which depends only on `𝔡`. -/
noncomputable def Dist.mul (D D' : Dist S n) (hD : D.IsFn) : Dist S n := hD.choose.prod D'

theorem Dist.mul_eq {D : Dist S n} (D' : Dist S n) (hD : D.IsFn) (h : AlmostInt S n) (hh : D = h.dist) :
    D.mul D' hD = h.prod D' :=
  AlmostInt.prod_congr (hD.choose_spec.symm.trans hh) D'

end Determined

theorem fourierDist_eq_fourierA {S : Setting M} {n : ℕ} (D : Dist S n) {γ : VF M} (hγ : γ ≠ 0)
    (hγS : γ.val ∈ (S.C.base : Set M)) (hV : D.VanishOff γ) : fourierDist D = (fourierA D hγ hγS hV).dist := by
  refine Dist.ext_funct fun T hST f => ?_
  obtain ⟨sd⟩ := exists_sdata f
  rw [funct_fourierDist, AlmostInt.funct_dist _ T hST f sd.e₁ sd.he₁0 sd.he₁ (Dist.suppIn_box sd.supp), fourierA_on,
    integral_lrHT D hγ hγS hV T hST _ _ _ f (Dist.suppIn_box sd.supp)]

end FourierSection5.Bdd
