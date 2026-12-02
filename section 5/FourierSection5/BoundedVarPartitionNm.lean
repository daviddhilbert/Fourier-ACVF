import FourierSection5.BoundedLemma53Iota

/-!
# Section 5 over `KRC^⋄`: Lemma 5.3 and Corollary 5.4 with named radii

The variable `𝔬`-partition `p` of `BoundedVarPartition` had values `v(ρ(x))` for points `ρ(x)` of `T⟨x⟩`. Here `p(x)`
is any radius definable over the field part of `T⟨x⟩` (`Bounded.GammaNamed`), i.e. any element of `Γ(T⟨x⟩)`: the
point `ρ(x)` is only a choice of a point of the model with that value (`gPt`), not of the base. The ball indicators
are Section 3's named polydiscs (`gball`, `gcbox`), the volumes are named (`oProdGNm`), and the value at the radius
`p(x)` is `Dist.ball` (Definition 5.5).

* `VPartN`, `VPartN.ofPartition` (bound from Lemma 6.5), `VPartN.dens` with `valAt_G`:
  `G(x) = 𝐜ⁿ_{-p(x)} 𝔡(x, p(x)) = 𝐨^{-n}_{p(x)} 𝔡(x, p(x))` (`Cn_mul_On`);
* **`VPartN.lemma_5_3`**, **`VPartN.cor_5_4`**; **`Dist.lemma_5_3_named`** (Lemma 5.3 with Section 4's `ι_f`, `p` with
  named values).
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

section NamedTools

variable {T : Setting M} {n : ℕ}

theorem finiteValue_inv' (e : VF M) (he : e ≠ 0) : finiteValue e⁻¹ (inv_ne_zero he) = (finiteValue e he)⁻¹ :=
  eq_inv_of_mul_eq_one_left (finiteValue_mul_inv e he)

theorem named_inv_of_fg (U : Setting M) [U.FieldGenerated] {γ : Gamma M}
    (h : Bounded.GammaNamed (U.C.base : Set M) γ) : Bounded.GammaNamed (U.C.base : Set M) γ⁻¹ :=
  U.named ⟨γ⁻¹, U.gammaSubgroup.inv_mem (U.gam_of_named h)⟩

/-- The data of the closed polydisc `𝔠(0, v(r⁻¹))`, a named radius. -/
def gcboxData (r : VF M) (hr : r ≠ 0) (hrN : Bounded.GammaNamed (T.C.base : Set M) (finiteValue r⁻¹ (inv_ne_zero hr))) :
    CharDataGNm T n where
  a := fun _ => 0
  b := fun _ => 0
  e := fun _ => r⁻¹
  he := fun _ => inv_ne_zero hr
  ha := fun _ => T.zero_mem_base
  hb := fun _ => T.zero_mem_base
  heT := fun _ => hrN
  oc := fun _ => true

/-- **The indicator `𝟙_{|w| ≤ |r|⁻¹}`** for a named radius. -/
def gcbox (r : VF M) (hr : r ≠ 0) (hrN : Bounded.GammaNamed (T.C.base : Set M) (finiteValue r⁻¹ (inv_ne_zero hr))) :
    IFn T n :=
  charNGIFnNm (gcboxData r hr hrN) 0 T.zero_mem_base

theorem charCond_gcbox (r : VF M) (hr : r ≠ 0)
    (hrN : Bounded.GammaNamed (T.C.base : Set M) (finiteValue r⁻¹ (inv_ne_zero hr))) (d : Fin 1 → VF M)
    (x : Fin n → VF M) : charCondGNm (gcboxData r hr hrN) 0 d x ↔ d 0 ∈ mmSet ∧ InBox r⁻¹ x := by
  simp [charCondGNm, gcboxData, inD, InBox]

theorem valueKCC_gcbox_mem (r : VF M) (hr : r ≠ 0)
    (hrN : Bounded.GammaNamed (T.C.base : Set M) (finiteValue r⁻¹ (inv_ne_zero hr))) (x : Fin n → VF M)
    (hx : InBox r⁻¹ x) : valueKCC (gcbox r hr hrN) x = 1 := by
  rw [gcbox, charNGIFnNm, valueKCC_mk]
  have hsl : lastSlice T (charNGNm T n (gcboxData r hr hrN) 0 T.zero_mem_base) x = mmFun (ext0 T x) :=
    lastSlice_eq_of_agr _ x _ (fun d => by
      rw [charN_valueGNm]
      by_cases hd : d 0 ∈ mmSet
      · rw [if_pos ((charCond_gcbox r hr hrN d x).mpr ⟨hd, hx⟩), mmFun_value_mem _ hd]; exact Agr.one
      · rw [if_neg (fun h => hd ((charCond_gcbox r hr hrN d x).mp h).1), mmFun_value_not_mem _ hd]
        exact Agr.zero)
  unfold kccAt
  convert map_one (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
  exact Subtype.ext hsl

theorem valueKCC_gcbox_not_mem (r : VF M) (hr : r ≠ 0)
    (hrN : Bounded.GammaNamed (T.C.base : Set M) (finiteValue r⁻¹ (inv_ne_zero hr))) (x : Fin n → VF M)
    (hx : ¬ InBox r⁻¹ x) : valueKCC (gcbox r hr hrN) x = 0 := by
  rw [gcbox, charNGIFnNm, valueKCC_mk]
  have hsl : lastSlice T (charNGNm T n (gcboxData r hr hrN) 0 T.zero_mem_base) x = 0 :=
    lastSlice_zero_of_value (fun d => by
      rw [charN_valueGNm, if_neg (fun h => hx ((charCond_gcbox r hr hrN d x).mp h).2)])
  unfold kccAt
  convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) using 2
  exact Subtype.ext hsl

theorem integral_gcbox (r : VF M) (hr : r ≠ 0)
    (hrN : Bounded.GammaNamed (T.C.base : Set M) (finiteValue r⁻¹ (inv_ne_zero hr))) :
    integralIFn T n (gcbox r hr hrN) = toKCC T (oProdGNm (gcboxData (n := n) r hr hrN)) := by
  rw [gcbox, lemma_3_14G_N_inside_KCCNm _ _ _ (fun i => by
    show (0 : VF M) * r⁻¹ ∈ mmSet
    rw [zero_mul]; exact zero_mem_mmSet)]
  have h0 : (0 : VF M) + ∑ i, (gcboxData (n := n) r hr hrN).a i * (gcboxData (n := n) r hr hrN).b i = 0 := by
    simp [gcboxData]
  rw [kccExp_congr _ h0, kccExp_zero, mul_one]

theorem integral_gball (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (γ : Gamma M)
    (hγ : Bounded.GammaNamed (T.C.base : Set M) γ) :
    integralIFn T n (gball a ha γ hγ) = toKCC T (oProdGNm (gballData a ha γ hγ)) := by
  rw [gball, lemma_3_14G_N_inside_KCCNm _ _ _ (fun i => by
    show (0 : VF M) * gPt γ ∈ ooSet
    rw [zero_mul]; exact zero_mem_ooSet)]
  have h0 : (0 : VF M) + ∑ i, (gballData a ha γ hγ).a i * (gballData a ha γ hγ).b i = 0 := by simp [gballData]
  rw [kccExp_congr _ h0, kccExp_zero, mul_one]

/-- **`𝐜ⁿ_{-γ} 𝐨ⁿ_γ = 1`** for named `γ`, `-γ`. -/
theorem gcbox_gball_vol (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (γ : Gamma M)
    (hγ : Bounded.GammaNamed (T.C.base : Set M) γ) (hγ' : Bounded.GammaNamed (T.C.base : Set M) γ⁻¹)
    (hN : Bounded.GammaNamed (T.C.base : Set M) (finiteValue (gPt γ)⁻¹ (inv_ne_zero (gPt_ne γ)))) :
    oProdGNm (gcboxData (n := n) (gPt γ) (gPt_ne γ) hN) * oProdGNm (gballData a ha γ hγ) = 1 := by
  unfold oProdGNm
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  show Bounded.toKRC T.hc G _ (Bounded.cD T.hc G _) * Bounded.toKRC T.hc G _ (Bounded.oD T.hc G _) = 1
  rw [cD_congr T (show finiteValue (gPt γ)⁻¹ (inv_ne_zero (gPt_ne γ)) = γ⁻¹ by
      rw [finiteValue_inv' (gPt γ) (gPt_ne γ), finiteValue_gPt]) _ hγ',
    oD_congr T (finiteValue_gPt γ) _ hγ, mul_comm]
  exact oD_mul_cD_named T hγ hγ'

theorem constAt_gball (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (γ : Gamma M)
    (hγ : Bounded.GammaNamed (T.C.base : Set M) γ) (r : VF M) (hr : r ≠ 0) (hγr : γ ≤ finiteValue r hr) :
    ConstAt r (gball a ha γ hγ) := by
  intro U hTU x x' hx hx' hxx
  have hg : Valued.v r ≤ Valued.v (gPt γ) :=
    (finiteValue_le_iff (gPt γ) r (gPt_ne γ) hr).mp (by rw [finiteValue_gPt]; exact hγr)
  have key : ∀ y y' : Fin n → VF M, (∀ i, Valued.v (y i - y' i) < Valued.v r) → y ∈ vfBall a γ → y' ∈ vfBall a γ :=
    fun y y' hyy hy i => by
      have h1 := (lt_gPt_iff γ _).mpr (hy i)
      have e1 : y' i - a i = (y i - a i) - (y i - y' i) := by ring
      exact (lt_gPt_iff γ _).mp (by
        rw [e1]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 (lt_of_lt_of_le (hyy i) hg)))
  rw [valAt, valAt, valueKCC_ifnBc, valueKCC_ifnBc]
  by_cases hm : x ∈ vfBall a γ
  · rw [valueKCC_gball_mem _ _ _ _ _ hm, valueKCC_gball_mem _ _ _ _ _ (key x x' hxx hm)]
    simp only [map_one]
  · have hm' : x' ∉ vfBall a γ := fun h => hm (key x' x (fun i => by rw [Valuation.map_sub_swap]; exact hxx i) h)
    rw [valueKCC_gball_not_mem _ _ _ _ _ hm, valueKCC_gball_not_mem _ _ _ _ _ hm']
    simp only [map_zero]

end NamedTools

/-! ### A variable `𝔬`-partition of a polydisc, with named radii -/

/-- **The data of Lemma 5.3 with named radii**: a definable `𝔬`-partition `p` of `B = 𝔬(a, v(c))` (graph definable over
`T`), with `p ≥ v(c)`, bounded by `v(c_β)`, and `p(x)` definable over the field part of `T⟨x⟩` for `x ∈ B`. `E` is a box
containing `B`. -/
structure VPartN (T : Setting M) (n : ℕ) where
  a : Fin n → VF M
  c : VF M
  hc : c ≠ 0
  ha : ∀ i, (a i).val ∈ (T.C.base : Set M)
  hcT : c.val ∈ (T.C.base : Set M)
  p : (Fin n → VF M) → Gamma M
  hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p)
  hpart : IsOpenDiscPartition (ballV a c) p
  hnamed : ∀ x ∈ ballV a c, Bounded.GammaNamed ((ext0 T x).C.base : Set M) (p x)
  hin : ∀ x ∈ ballV a c, Valued.v (gPt (p x)) ≤ Valued.v c
  cβ : VF M
  hcβ : cβ ≠ 0
  hcβT : cβ.val ∈ (T.C.base : Set M)
  hβ : ∀ x ∈ ballV a c, Valued.v cβ ≤ Valued.v (gPt (p x))
  E : VF M
  hE : E ≠ 0
  hET : E.val ∈ (T.C.base : Set M)
  haE : InBox E a
  hcE : Valued.v c ≤ Valued.v E

namespace VPartN

variable {T : Setting M} {n : ℕ} (V : VPartN T n)

/-- A point of the model with value `p(x)` (not a point of the base). -/
def rad (x : Fin n → VF M) : VF M := gPt (V.p x)

theorem hrad0 (x : Fin n → VF M) : V.rad x ≠ 0 := gPt_ne _

theorem hrad (x : Fin n → VF M) (_hx : x ∈ ballV V.a V.c) : finiteValue (V.rad x) (V.hrad0 x) = V.p x :=
  finiteValue_gPt _

theorem mem_pball {x : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (y : Fin n → VF M) :
    y ∈ vfBall x (V.p x) ↔ ∀ i, Valued.v (y i - x i) < Valued.v (V.rad x) := by
  rw [← V.hrad x hx, mem_vfBall_fv]

theorem ball_of_pball {x y : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (hy : y ∈ vfBall x (V.p x)) : y ∈ ballV V.a V.c :=
  fun i => v_sub_lt_trans (lt_of_lt_of_le ((V.mem_pball hx y).mp hy i) (V.hin x hx)) (hx i)

theorem rad_eq {x y : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (hy : y ∈ vfBall x (V.p x)) :
    Valued.v (V.rad y) = Valued.v (V.rad x) := by
  have hyB := V.ball_of_pball hx hy
  have hp := V.hpart x hx y hyB hy
  rw [← V.hrad y hyB, ← V.hrad x hx] at hp
  exact (finiteValue_eq_iff _ _ _ _).mp hp

theorem pball_of_close {x x' : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (h : ∀ i, Valued.v (x' i - x i) < Valued.v V.cβ) :
    x' ∈ vfBall x (V.p x) :=
  (V.mem_pball hx x').mpr fun i => lt_of_lt_of_le (h i) (V.hβ x hx)

theorem pball_symm {x y : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (hy : y ∈ vfBall x (V.p x)) :
    x ∈ vfBall y (V.p y) := by
  have hyB := V.ball_of_pball hx hy
  refine (V.mem_pball hyB x).mpr fun i => ?_
  rw [V.rad_eq hx hy, Valuation.map_sub_swap]
  exact (V.mem_pball hx y).mp hy i

theorem inBox_of_ball {x : Fin n → VF M} (hx : x ∈ ballV V.a V.c) : InBox V.E x := fun i => by
  have e1 : x i = (x i - V.a i) + V.a i := by ring
  rw [e1]; exact Valuation.map_add_le _ ((hx i).le.trans V.hcE) (V.haE i)

/-- The invariance radius `min(1, |c_β|, |c|⁻¹)`. -/
def ρ : VF M := minAbs (minPt V.cβ V.c⁻¹)

theorem ρ_ne : V.ρ ≠ 0 := minAbs_ne_zero (minPt_ne_zero V.hcβ (inv_ne_zero V.hc))
theorem ρ_mem : V.ρ.val ∈ (T.C.base : Set M) := minAbs_mem (minPt_mem V.hcβT (base_inv V.hcT))
theorem ρ_le_one : Valued.v V.ρ ≤ 1 := minAbs_le_one (minPt_ne_zero V.hcβ (inv_ne_zero V.hc))
theorem ρ_le_β : Valued.v V.ρ ≤ Valued.v V.cβ :=
  (minAbs_le (minPt_ne_zero V.hcβ (inv_ne_zero V.hc))).trans (minPt_le_left _ _)
theorem ρ_le_cinv : Valued.v V.ρ ≤ Valued.v V.c⁻¹ :=
  (minAbs_le (minPt_ne_zero V.hcβ (inv_ne_zero V.hc))).trans (minPt_le_right _ _)

/-- The relation of `Q_p`. -/
def RQ : (Fin n → VF M) → (Fin n → VF M) → Prop := fun x y => x ∈ ballV V.a V.c ∧ y ∈ vfBall x (V.p x)

/-- The relation of `W_p`. -/
def RW : (Fin n → VF M) → (Fin n → VF M) → Prop := fun x w => x ∈ ballV V.a V.c ∧
  ∀ i, ∀ u : VF M, (fun _ : Fin 1 => u) ∈ vfBall (fun _ => (0 : VF M)) (V.p x) → Valued.v (w i * u) < 1

theorem RW_iff {x : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (w : Fin n → VF M) :
    V.RW x w ↔ InBox (V.rad x)⁻¹ w := by
  have hball : ∀ u : VF M, (fun _ : Fin 1 => u) ∈ vfBall (fun _ => (0 : VF M)) (V.p x) ↔
      Valued.v u < Valued.v (V.rad x) := fun u => by
    rw [← V.hrad x hx, mem_vfBall_fv]
    exact ⟨fun h => by simpa using h 0, fun h _ => by simpa using h⟩
  have hpos : 0 < Valued.v (V.rad x) := (Valuation.pos_iff _).mpr (V.hrad0 x)
  constructor
  · rintro ⟨-, h⟩ i
    by_contra hw
    push Not at hw
    have hw0 : w i ≠ 0 := fun h0 => by rw [h0, map_zero] at hw; exact absurd hw (not_lt.mpr zero_le)
    have hu : Valued.v (w i)⁻¹ < Valued.v (V.rad x) := by
      rw [map_inv₀] at hw ⊢
      rw [inv_lt_comm₀ ((Valuation.pos_iff _).mpr hw0) hpos]; exact hw
    have := h i (w i)⁻¹ ((hball _).mpr hu)
    rw [mul_inv_cancel₀ hw0, map_one] at this
    exact lt_irrefl _ this
  · intro h
    refine ⟨hx, fun i u hu => ?_⟩
    rw [map_mul]
    have hu' := (hball u).mp hu
    calc Valued.v (w i) * Valued.v u ≤ Valued.v (V.rad x)⁻¹ * Valued.v u := mul_le_mul_of_nonneg_right (h i) zero_le
      _ < Valued.v (V.rad x)⁻¹ * Valued.v (V.rad x) := by
          rw [map_inv₀]; exact mul_lt_mul_of_pos_left hu' (inv_pos.mpr hpos)
      _ = 1 := by rw [map_inv₀, inv_mul_cancel₀ hpos.ne']

theorem close_of_ρ {x x' : Fin n → VF M} (h : ∀ i, Valued.v (x' i - x i) < Valued.v V.ρ) :
    ∀ i, Valued.v (x' i - x i) < Valued.v V.cβ := fun i => lt_of_lt_of_le (h i) V.ρ_le_β

/-- The plain object `Q_p`. -/
def dataQ : RelData V.RQ T where
  hdef := qV_definable T.one_mem_base (ballV V.a V.c) V.p V.hdef
  E := V.E
  ρ := V.ρ
  hE := V.hE
  hρ := V.ρ_ne
  hρT := V.ρ_mem
  hρ1 := V.ρ_le_one
  hb := fun x y ⟨hx, hy⟩ => ⟨V.inBox_of_ball hx, V.inBox_of_ball (V.ball_of_pball hx hy)⟩
  hinv := fun x y x' y' hxx hyy ⟨hx, hy⟩ => by
    have hx'p := V.pball_of_close hx (V.close_of_ρ hxx)
    have hx'B := V.ball_of_pball hx hx'p
    refine ⟨hx'B, (V.mem_pball hx'B y').mpr fun i => ?_⟩
    rw [V.rad_eq hx hx'p]
    have e1 : y' i - x' i = (y' i - y i) + ((y i - x i) - (x' i - x i)) := by ring
    rw [e1]
    have hr := V.hβ x hx
    refine Valuation.map_add_lt _ (lt_of_lt_of_le (hyy i) (V.ρ_le_β.trans hr)) ?_
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ((V.mem_pball hx y).mp hy i)
      (lt_of_lt_of_le (hxx i) (V.ρ_le_β.trans hr)))

/-- The box of `W_p`. -/
def EW : VF M := maxPt V.E V.cβ⁻¹

/-- The plain object `W_p`. -/
def dataW : RelData V.RW T where
  hdef := wV_definable T.zero_mem_base T.one_mem_base (ballV V.a V.c) V.p V.hdef
  E := V.EW
  ρ := V.ρ
  hE := maxPt_ne_zero V.hE (inv_ne_zero V.hcβ)
  hρ := V.ρ_ne
  hρT := V.ρ_mem
  hρ1 := V.ρ_le_one
  hb := fun x w hxw => by
    have hw := (V.RW_iff hxw.1 w).mp hxw
    refine ⟨fun i => (V.inBox_of_ball hxw.1 i).trans (le_maxPt_left _ _), fun i => (hw i).trans ?_⟩
    refine le_trans ?_ (le_maxPt_right _ _)
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ ((Valuation.pos_iff _).mpr V.hcβ) (V.hβ x hxw.1)
  hinv := fun x w x' w' hxx hww hxw => by
    have hx := hxw.1
    have hw := (V.RW_iff hx w).mp hxw
    have hx'p := V.pball_of_close hx (V.close_of_ρ hxx)
    have hx'B := V.ball_of_pball hx hx'p
    refine (V.RW_iff hx'B w').mpr fun i => ?_
    have hrr : Valued.v (V.rad x')⁻¹ = Valued.v (V.rad x)⁻¹ := by rw [map_inv₀, map_inv₀, V.rad_eq hx hx'p]
    rw [hrr]
    have e1 : w' i = w i + (w' i - w i) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (hw i) ((hww i).le.trans (V.ρ_le_cinv.trans ?_))
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ ((Valuation.pos_iff _).mpr (V.hrad0 x)) (V.hin x hx)

variable {S : Setting M} (D : Dist S n) (hST : (S.C.base : Set M) ⊆ T.C.base)

/-- `𝔡_{c_β, E}` over `T`. -/
def Dβ : IFn T n := ifnBc (sce_le hST V.hcβT V.hET) (D.fam V.cβ V.E V.hcβ V.hE)

/-- `H(x, y) = 𝟙_{Q_p}(x, y) 𝟙_{|x| ≤ |E|} 𝔡_{c_β,E}(y)`. -/
def Hf : IFn T (n + n) := mulIFn T (n + n) V.dataQ.ifn (tensorIFn T n n (cBox T V.E V.hE V.hET) (V.Dβ D hST))

/-- `C(x) = ∫ 𝟙_{W_p}(x, w) dw = 𝐜_{-p(x)}ⁿ`. -/
def Cf : IFn T n := innerIFn T n n V.dataW.ifn

/-- **The density** `G(x) = 𝐜_{-v(c_β)}ⁿ C(x) ∫_{𝔬(x, p(x))} 𝔡(y, v(c_β)) dy = 𝐨_{p(x)}^{-n} 𝔡(x, p(x))`. -/
def dens : IFn T n := toKCC T (cPow T n V.cβ V.hcβ V.hcβT) • mulIFn T n V.Cf (innerIFn T n n (V.Hf D hST))

theorem namedU {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    Bounded.GammaNamed (U.C.base : Set M) (V.p x) :=
  (V.hnamed x hxB).mono (reduce_extendVF_le T U x h hx)

theorem namedInvU {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    Bounded.GammaNamed (U.C.base : Set M) (V.p x)⁻¹ :=
  (named_inv_of_fg (ext0 T x) (V.hnamed x hxB)).mono (reduce_extendVF_le T U x h hx)

theorem namedRadInv {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    Bounded.GammaNamed (U.C.base : Set M) (finiteValue (V.rad x)⁻¹ (inv_ne_zero (V.hrad0 x))) := by
  rw [finiteValue_inv' (V.rad x) (V.hrad0 x), V.hrad x hxB]; exact V.namedInvU h x hx hxB

/-- `𝐜ⁿ_{-p(x)} = 𝐨^{-n}_{p(x)}`, the volume of `𝔠(0, -p(x))`. -/
def Cn {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) : KR U :=
  oProdGNm (gcboxData (n := n) (V.rad x) (V.hrad0 x) (V.namedRadInv h x hx hxB))

theorem Cn_mul_On {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    V.Cn h x hx hxB * oProdGNm (gballData x hx (V.p x) (V.namedU h x hx hxB)) = 1 :=
  gcbox_gball_vol x hx (V.p x) (V.namedU h x hx hxB) (V.namedInvU h x hx hxB) _

theorem Cn_congr {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) {x y : Fin n → VF M}
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c)
    (hyB : y ∈ ballV V.a V.c) (hp : V.p x = V.p y) : V.Cn h x hx hxB = V.Cn h y hy hyB := by
  unfold Cn oProdGNm
  refine Finset.prod_congr rfl fun i _ => ?_
  show Bounded.toKRC U.hc G _ (Bounded.cD U.hc G _) = Bounded.toKRC U.hc G _ (Bounded.cD U.hc G _)
  exact cD_congr U (by
    show finiteValue (V.rad x)⁻¹ (inv_ne_zero (V.hrad0 x)) = finiteValue (V.rad y)⁻¹ (inv_ne_zero (V.hrad0 y))
    rw [finiteValue_inv' (V.rad x) (V.hrad0 x), finiteValue_inv' (V.rad y) (V.hrad0 y), V.hrad x hxB, V.hrad y hyB, hp]) _ _

/-- **`C(x) = 𝐜ⁿ_{-p(x)}`.** -/
theorem valAt_Cf {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    valAt (ifnBc h V.Cf) x hx = toKCC U (V.Cn h x hx hxB) := by
  obtain ⟨Wr, hWr⟩ := Submodule.Quotient.mk_surjective _ V.dataW.ifn
  rw [Cf, ← hWr, valAt_innerIFn h Wr x hx]
  have hfib : ifnBc (reduce_extendVF_le T U x h hx) (fibreIFn Wr x) =
      gcbox (V.rad x) (V.hrad0 x) (V.namedRadInv h x hx hxB) := by
    refine ifn_ext_valAt fun w => ?_
    have h₁ := base_subset_ext0 U w
    have hw := coord_mem_ext0 (S := U) w
    rw [ifnBc_ifnBc, valAt_fibreIFn Wr x _ w hw, hWr]
    by_cases hb : InBox (V.rad x)⁻¹ w
    · rw [V.dataW.valAt_mem _ x w ((V.RW_iff hxB w).mpr hb), valAt, valueKCC_ifnBc, valueKCC_gcbox_mem _ _ _ _ hb]
      simp only [map_one]
    · rw [V.dataW.valAt_not_mem _ x w (fun h' => hb ((V.RW_iff hxB w).mp h')), valAt, valueKCC_ifnBc,
        valueKCC_gcbox_not_mem _ _ _ _ hb]
      simp only [map_zero]
  rw [hfib, integral_gcbox]
  rfl

/-- **`∫_{𝔬(x, p(x))} 𝔡(·, v(c_β))`.** -/
theorem valAt_If {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    valAt (ifnBc h (innerIFn T n n (V.Hf D hST))) x hx =
      integralIFn U n (mulIFn U n (ifnBc h (V.Dβ D hST)) (gball x hx (V.p x) (V.namedU h x hx hxB))) := by
  obtain ⟨Hr, hHr⟩ := Submodule.Quotient.mk_surjective _ (V.Hf D hST)
  rw [← hHr, valAt_innerIFn h Hr x hx]
  congr 1
  refine ifn_ext_valAt fun y => ?_
  have h₁ := base_subset_ext0 U y
  have hy := coord_mem_ext0 (S := U) y
  have hxU : ∀ i, (x i).val ∈ ((ext0 U y).C.base : Set M) := fun i => h₁ (hx i)
  rw [ifnBc_ifnBc, valAt_fibreIFn Hr x _ y hy, hHr, Hf, ifnBc_mulIFn, valAt_mulIFn, ifnBc_tensorIFn,
    valAt_tensorIFn _ _ x y hxU hy, ifnBc_cBox, valAt_cBox_mem _ _ _ _ _ (V.inBox_of_ball hxB), one_mul,
    ifnBc_mulIFn, valAt_mulIFn, ifnBc_ifnBc]
  have hgb : ∀ hyp : y ∈ vfBall x (V.p x),
      valAt (ifnBc h₁ (gball x hx (V.p x) (V.namedU h x hx hxB))) y hy = 1 := fun hyp => by
    rw [valAt, valueKCC_ifnBc, valueKCC_gball_mem _ _ _ _ _ hyp]; simp only [map_one]
  have hgb' : ∀ hyp : y ∉ vfBall x (V.p x),
      valAt (ifnBc h₁ (gball x hx (V.p x) (V.namedU h x hx hxB))) y hy = 0 := fun hyp => by
    rw [valAt, valueKCC_ifnBc, valueKCC_gball_not_mem _ _ _ _ _ hyp]; simp only [map_zero]
  by_cases hyx : y ∈ vfBall x (V.p x)
  · rw [V.dataQ.valAt_mem _ x y ⟨hxB, hyx⟩, hgb hyx, one_mul, mul_one]
  · rw [V.dataQ.valAt_not_mem _ x y (fun h' => hyx h'.2), hgb' hyx, zero_mul, mul_zero]

theorem gball_supp_box {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    ∀ y, ¬ InBox V.E y → valueKCC (gball x hx (V.p x) (V.namedU h x hx hxB)) y = 0 := fun y hy =>
  valueKCC_gball_not_mem _ _ _ _ _ (fun hyp => hy (V.inBox_of_ball (V.ball_of_pball hxB hyp)))

/-- **Lemma 5.3, values of the density**: `G(x) = 𝐜ⁿ_{-p(x)} 𝔡(x, p(x)) = 𝐨^{-n}_{p(x)} 𝔡(x, p(x))` for
`x ∈ 𝔬(a, v(c))`, the value at the radius `p(x)` being `Dist.ball` and `𝐜ⁿ_{-p(x)} 𝐨ⁿ_{p(x)} = 1` (`Cn_mul_On`). -/
theorem valAt_G {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    valAt (ifnBc h (V.dens D hST)) x hx =
      toKCC U (V.Cn h x hx hxB) * D.ball U (hST.trans h) x hx (V.p x) (V.namedU h x hx hxB) := by
  have hcβ' : V.p x ≤ finiteValue V.cβ V.hcβ := by
    rw [← V.hrad x hxB]; exact (finiteValue_le_iff _ _ _ _).mpr (V.hβ x hxB)
  rw [dens, ifnBc_kccSmul, valAt_kccSmul, ifnBc_mulIFn, valAt_mulIFn, V.valAt_Cf h x hx hxB, V.valAt_If D hST h x hx hxB,
    kccBc_cPow, Dist.ball, D.funct_eq U (hST.trans h) _ V.cβ V.E V.hcβ V.hE (h V.hcβT) (h V.hET)
      (V.gball_supp_box h x hx hxB) (constAt_gball _ _ _ _ _ V.hcβ hcβ')]
  unfold Dist.phi
  rw [Dβ, ifnBc_ifnBc, mulIFn_comm (gball _ _ _ _)]
  ring

theorem valAt_Cf_out {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∉ ballV V.a V.c) : valAt (ifnBc h V.Cf) x hx = 0 := by
  obtain ⟨Wr, hWr⟩ := Submodule.Quotient.mk_surjective _ V.dataW.ifn
  rw [Cf, ← hWr, valAt_innerIFn h Wr x hx]
  have hfib : ifnBc (reduce_extendVF_le T U x h hx) (fibreIFn Wr x) = 0 := by
    refine ifn_ext_valAt fun w => ?_
    have hw := coord_mem_ext0 (S := U) w
    rw [ifnBc_ifnBc, valAt_fibreIFn Wr x _ w hw, hWr, V.dataW.valAt_not_mem _ x w (fun h' => hxB h'.1), valAt_zero_bc]
  rw [hfib, map_zero]

/-- The density vanishes off the polydisc. -/
theorem dens_supp : mulIFn T n (indBall T V.a V.c V.hc V.ha V.hcT) (V.dens D hST) = V.dens D hST := by
  refine ifn_ext_valAt fun x => ?_
  have h₀ := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  rw [ifnBc_mulIFn, valAt_mulIFn, ifnBc_indBall]
  by_cases hxB : x ∈ ballV V.a V.c
  · rw [valAt_indBall_mem _ _ _ _ _ _ _ hxB, one_mul]
  · rw [valAt_indBall_not_mem _ _ _ _ _ _ _ hxB, zero_mul, dens, ifnBc_kccSmul, valAt_kccSmul, ifnBc_mulIFn,
      valAt_mulIFn, V.valAt_Cf_out h₀ x hx hxB, zero_mul, mul_zero]

/-- A function constant on the polydiscs of the partition. -/
def FConst (f : IFn T n) : Prop :=
  ∀ (U : Setting M) (h : (T.C.base : Set M) ⊆ U.C.base) (x y : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M))
    (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)), x ∈ ballV V.a V.c → y ∈ vfBall x (V.p x) →
      valAt (ifnBc h f) x hx = valAt (ifnBc h f) y hy

theorem constAt_f_ball {f : IFn T n} (hf : V.FConst f) :
    ConstAt V.cβ (mulIFn T n f (indBall T V.a V.c V.hc V.ha V.hcT)) := by
  intro U h x x' hx hx' hxx
  rw [ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_indBall]
  by_cases hxB : x ∈ ballV V.a V.c
  · have hx'p : x' ∈ vfBall x (V.p x) :=
      V.pball_of_close hxB (fun i => by rw [Valuation.map_sub_swap]; exact hxx i)
    have hx'B := V.ball_of_pball hxB hx'p
    rw [hf U h x x' hx hx' hxB hx'p, valAt_indBall_mem _ _ _ _ _ _ _ hxB, valAt_indBall_mem _ _ _ _ _ _ _ hx'B]
  · have hx'B : x' ∉ ballV V.a V.c := fun h' => hxB (V.ball_of_pball h' (V.pball_of_close h' hxx))
    rw [valAt_indBall_not_mem _ _ _ _ _ _ _ hxB, valAt_indBall_not_mem _ _ _ _ _ _ _ hx'B, mul_zero, mul_zero]

theorem hB_Hf : ∀ (U : Setting M) (h : (T.C.base : Set M) ⊆ U.C.base) (x y : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)),
    valAt (ifnBc h (V.Hf D hST)) (Fin.append x y) (append_mem_base hx hy) ≠ 0 →
      valAt (ifnBc h (cBox T V.E V.hE V.hET)) y hy = 1 := by
  intro U h x y hx hy hne
  by_cases hR : V.RQ x y
  · rw [ifnBc_cBox]
    exact valAt_cBox_mem _ _ _ _ _ (V.inBox_of_ball (V.ball_of_pball hR.1 hR.2))
  · exfalso
    apply hne
    rw [Hf, ifnBc_mulIFn, valAt_mulIFn, V.dataQ.valAt_not_mem _ x y hR, zero_mul]

/-- The two-variable integrand `Φ(x, y) = f(x) C(x) 𝟙_{|y| ≤ |E|} H(x, y)`. -/
def Phi (f : IFn T n) : IFn T (n + n) :=
  mulIFn T (n + n) (tensorIFn T n n (mulIFn T n f V.Cf) (cBox T V.E V.hE V.hET)) (V.Hf D hST)

/-- **The other inner integral**: `∫_x Φ(x, y) dx = f(y) 𝟙_B(y) 𝔡(y, v(c_β))`. -/
theorem inner_swap {f : IFn T n} (hf : V.FConst f) :
    innerIFn T n n (permIFn T (n + n) (swapPerm n) (V.Phi D hST f)) =
      mulIFn T n (mulIFn T n f (indBall T V.a V.c V.hc V.ha V.hcT)) (V.Dβ D hST) := by
  refine ifn_ext_valAt fun y => ?_
  have h₀ := base_subset_ext0 T y
  have hy := coord_mem_ext0 (S := T) y
  set U := ext0 T y with hU
  obtain ⟨Pr, hPr⟩ := Submodule.Quotient.mk_surjective _ (permIFn T (n + n) (swapPerm n) (V.Phi D hST f))
  rw [← hPr, valAt_innerIFn h₀ Pr y hy, ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_indBall]
  have hval : ∀ (x : Fin n → VF M) (hxU : ∀ i, (x i).val ∈ ((ext0 U x).C.base : Set M))
      (hyU : ∀ i, (y i).val ∈ ((ext0 U x).C.base : Set M)),
      valAt (ifnBc ((base_subset_ext0 T y).trans ((reduce_extendVF_le T U y h₀ hy).trans (base_subset_ext0 U x)))
          (Submodule.Quotient.mk Pr : IFn T (n + n))) (Fin.append y x) (append_mem_base hyU hxU) =
        valAt (ifnBc (h₀.trans (base_subset_ext0 U x)) (V.Phi D hST f)) (Fin.append x y) (append_mem_base hxU hyU) := by
    intro x hxU hyU
    rw [hPr, valAt_permIFn]
    exact valAt_congr_pt _ (append_comp_swap y x) _ _
  by_cases hyB : y ∈ ballV V.a V.c
  · set sc := valAt (ifnBc h₀ f) y hy * valAt (ifnBc h₀ (V.Dβ D hST)) y hy * toKCC U (V.Cn h₀ y hy hyB) with hsc
    have hfib : ifnBc (reduce_extendVF_le T U y h₀ hy) (fibreIFn Pr y) =
        sc • gball y hy (V.p y) (V.namedU h₀ y hy hyB) := by
      refine ifn_ext_valAt fun x => ?_
      have h₁ := base_subset_ext0 U x
      have hx := coord_mem_ext0 (S := U) x
      have hyU : ∀ i, (y i).val ∈ ((ext0 U x).C.base : Set M) := fun i => h₁ (hy i)
      rw [ifnBc_ifnBc, valAt_fibreIFn Pr y _ x hx, hval x hx hyU, Phi, ifnBc_mulIFn, valAt_mulIFn, ifnBc_tensorIFn,
        valAt_tensorIFn _ _ x y hx hyU, ifnBc_mulIFn, valAt_mulIFn, Hf, ifnBc_mulIFn, valAt_mulIFn, ifnBc_tensorIFn,
        valAt_tensorIFn _ _ x y hx hyU, ifnBc_cBox, valAt_cBox_mem _ _ _ _ _ (V.inBox_of_ball hyB),
        ifnBc_kccSmul, valAt_kccSmul]
      by_cases hxp' : x ∈ vfBall y (V.p y)
      · have hxB := V.ball_of_pball hyB hxp'
        have hpe : V.p x = V.p y := V.hpart y hyB x hxB hxp'
        rw [V.dataQ.valAt_mem _ x y ⟨hxB, V.pball_symm hyB hxp'⟩, valAt_cBox_mem _ _ _ _ _ (V.inBox_of_ball hxB),
          show valAt (ifnBc h₁ (gball y hy (V.p y) (V.namedU h₀ y hy hyB))) x hx = 1 by
            rw [valAt, valueKCC_ifnBc, valueKCC_gball_mem _ _ _ _ _ hxp']; simp only [map_one],
          V.valAt_Cf (h₀.trans h₁) x hx hxB,
          ← hf (ext0 U x) (h₀.trans h₁) y x hyU hx hyB hxp', hsc, map_mul, map_mul, ← valAt_ifnBc h₁ (ifnBc h₀ f) y hy,
          ← valAt_ifnBc h₁ (ifnBc h₀ (V.Dβ D hST)) y hy, ifnBc_ifnBc, ifnBc_ifnBc,
          V.Cn_congr (h₀.trans h₁) hx hyU hxB hyB hpe]
        have hbc : kccBc h₁ (toKCC U (V.Cn h₀ y hy hyB)) = toKCC (ext0 U x) (V.Cn (h₀.trans h₁) y hyU hyB) := by
          rw [kccBc_toKCC]
          unfold Cn oProdGNm
          rw [map_prod]
          refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
          show Bounded.baseChangeKRC _ G _ (Bounded.toKRC _ G _ (Bounded.cD _ G _)) = Bounded.toKRC _ G _ (Bounded.cD _ G _)
          rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cD]
        rw [hbc]
        ring
      · have hR : ¬ V.RQ x y := fun h' => hxp' (V.pball_symm h'.1 h'.2)
        rw [V.dataQ.valAt_not_mem _ x y hR,
          show valAt (ifnBc h₁ (gball y hy (V.p y) (V.namedU h₀ y hy hyB))) x hx = 0 by
            rw [valAt, valueKCC_ifnBc, valueKCC_gball_not_mem _ _ _ _ _ hxp']; simp only [map_zero],
          zero_mul, mul_zero, mul_zero]
    rw [hfib, integralIFn_smul, integral_gball, hsc, valAt_indBall_mem _ _ _ _ _ _ _ hyB, mul_one, mul_assoc,
      ← map_mul, V.Cn_mul_On h₀ y hy hyB, map_one, mul_one]
  · have hfib : ifnBc (reduce_extendVF_le T U y h₀ hy) (fibreIFn Pr y) = 0 := by
      refine ifn_ext_valAt fun x => ?_
      have h₁ := base_subset_ext0 U x
      have hx := coord_mem_ext0 (S := U) x
      have hyU : ∀ i, (y i).val ∈ ((ext0 U x).C.base : Set M) := fun i => h₁ (hy i)
      have hR : ¬ V.RQ x y := fun h' => hyB (V.ball_of_pball h'.1 h'.2)
      rw [ifnBc_ifnBc, valAt_fibreIFn Pr y _ x hx, hval x hx hyU, Phi, ifnBc_mulIFn, valAt_mulIFn, Hf, ifnBc_mulIFn,
        valAt_mulIFn, V.dataQ.valAt_not_mem _ x y hR, zero_mul, mul_zero, valAt_zero_bc]
    rw [hfib, map_zero, valAt_indBall_not_mem _ _ _ _ _ _ _ hyB, mul_zero, zero_mul]

/-- **Lemma 5.3** (variable `𝔬`-partition, bounded form): for `f` constant on the polydiscs `𝔬(x, p(x))`,
`∫ f(x) 𝐨_{p(x)}^{-n} 𝔡(x, p(x)) dx = 𝔡'(f 𝟙_{𝔬(a, v(c))})`, the density being `V.dens D hST` (`valAt_G`). -/
theorem lemma_5_3 {f : IFn T n} (hf : V.FConst f) :
    integralIFn T n (mulIFn T n f (V.dens D hST)) =
      D.funct T hST (mulIFn T n f (indBall T V.a V.c V.hc V.ha V.hcT)) := by
  have hS : integralIFn T n (mulIFn T n f (V.dens D hST)) = toKCC T (cPow T n V.cβ V.hcβ V.hcβT) *
      integralIFn T n (mulIFn T n (mulIFn T n f (indBall T V.a V.c V.hc V.ha V.hcT)) (V.Dβ D hST)) := by
    rw [dens, mulIFn_comm f, mulIFn_kccSmul_left, integralIFn_smul, mulIFn_comm (mulIFn T n V.Cf _) f, ← mulIFn_assoc,
      ← innerIFn_mul_tensor (mulIFn T n f V.Cf) (cBox T V.E V.hE V.hET) (V.Hf D hST) (V.hB_Hf D hST),
      integralIFn_inner, ← integralIFn_perm (swapPerm n), ← integralIFn_inner (n₁ := n) (n₂ := n)]
    show _ * integralIFn T n (innerIFn T n n (permIFn T (n + n) (swapPerm n) (V.Phi D hST f))) = _
    rw [V.inner_swap D hST hf]
  rw [hS, D.funct_eq T hST _ V.cβ V.E V.hcβ V.hE V.hcβT V.hET (fun x hx => by
      rw [valueKCC_mulIFn, indBall_supp_box V.a V.c V.hc V.ha V.hcT V.E V.haE V.hcE x hx, mul_zero])
    (V.constAt_f_ball hf)]
  rfl

/-- **Corollary 5.4** (bounded form): `𝔡(a, v(c)) = ∫_{𝔬(a, v(c))} 𝐨_{p(x)}^{-n} 𝔡(x, p(x)) dx`. -/
theorem cor_5_4 : integralIFn T n (V.dens D hST) = D.val T hST V.a V.ha V.c V.hc V.hcT V.E V.hE V.hET := by
  have hf : V.FConst (indBall T V.a V.c V.hc V.ha V.hcT) := by
    intro U h x y hx hy hxB hyp
    rw [ifnBc_indBall, valAt_indBall_mem _ _ _ _ _ _ _ hxB, valAt_indBall_mem _ _ _ _ _ _ _ (V.ball_of_pball hxB hyp)]
  have h := V.lemma_5_3 D hST hf
  rw [V.dens_supp D hST] at h
  rw [h, ← D.funct_indBall T hST V.a V.ha V.c V.hc V.hcT V.E V.hE V.hET V.haE V.hcE]
  congr 1
  refine ifn_ext fun x => ?_
  rw [valueKCC_mulIFn]
  by_cases hx : ∀ i, Valued.v (x i - V.a i) < Valued.v V.c
  · rw [valueKCC_indBall_mem _ _ _ _ _ _ hx, mul_one]
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hx, mul_zero]

end VPartN

/-- **The data of Lemma 5.3 with named radii from a definable `𝔬`-partition**: `p ≥ v(c)` on `𝔬(a, v(c))`, each `p(x)`
definable over the field part of `T⟨x⟩`; the bound is the one of Lemma 6.5. -/
def VPartN.ofPartition {n : ℕ} (T : Setting M) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M)
    (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (hae : InBox e a) (hce : Valued.v c ≤ Valued.v e) (p : (Fin n → VF M) → Gamma M)
    (hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p))
    (hpart : IsOpenDiscPartition (ballV a c) p)
    (hnamed : ∀ x ∈ ballV a c, Bounded.GammaNamed ((ext0 T x).C.base : Set M) (p x))
    (hin : ∀ x ∈ ballV a c, finiteValue c hc ≤ p x) : VPartN T n where
  a := a
  c := c
  hc := hc
  ha := ha
  hcT := hcT
  p := p
  hdef := hdef
  hpart := hpart
  hnamed := hnamed
  hin := fun x hx => (finiteValue_le_iff c (gPt (p x)) hc (gPt_ne _)).mp (by rw [finiteValue_gPt]; exact hin x hx)
  cβ := (exists_point_bound_ball T a c hc e he hae hce p hdef hpart).choose
  hcβ := (exists_point_bound_ball T a c hc e he hae hce p hdef hpart).choose_spec.1
  hcβT := (exists_point_bound_ball T a c hc e he hae hce p hdef hpart).choose_spec.2.1
  hβ := fun x hx => by
    have h1 := (exists_point_bound_ball T a c hc e he hae hce p hdef hpart).choose_spec.2.2 x hx
    rw [← finiteValue_gPt (p x), finiteValue_val] at h1
    exact ((vlt_iff _ _).mp h1).le
  E := e
  hE := he
  hET := heT
  haE := hae
  hcE := hce

/-! ### Lemma 5.3 with named radii and `ι_f` -/

section NamedIota

variable {T : Setting M} {n : ℕ}

theorem fconst_iotaN (V : VPartN T n) (F : IRep T n) (R : RadiusData F.1)
    (hp : ∀ x ∈ ballV V.a V.c, R.iotaG x ≤ V.p x) : V.FConst (Submodule.Quotient.mk F : IFn T n) := by
  intro U h x y hx hy hxB hyp
  refine valAt_eq_of_agr h hx hy (fun d => iota_const R x x y (iota_self_pos R x) ?_ d)
  refine (mem_vfBall_iotaG R x y).mp fun i => lt_of_le_of_lt ?_ (hyp i)
  exact hp x hxB

/-- **Lemma 5.3** (with `ι_f`, named radii): let `f ∈ 𝒮_n(T)` have the representative `F`, with Section 4's `ι_f`, and let
`p` be an `𝔬`-partition of `𝔬(a, γ)`, definable over `T`, with `p(x)` definable over the field part of `T⟨x⟩` and
`p(x) ≥ ι_f(x) ≥ γ` on `𝔬(a, γ)`, `γ = v(c)`. Then `∫ f(x) 𝐨^{-n}_{p(x)} 𝔡(x, p(x)) = ∫ f(x) 𝐨^{-n}_{ι_f(x)} 𝔡(x, ι_f(x))`,
the integrands being the densities `VPartN.dens` (values `VPartN.valAt_G`). -/
theorem Dist.lemma_5_3_named {S : Setting M} (D : Dist S n) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a)
    (hce : Valued.v c ≤ Valued.v e) (F : IRep T n) (Df : FourierData F.1) (p : (Fin n → VF M) → Gamma M)
    (hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p))
    (hpart : IsOpenDiscPartition (ballV a c) p)
    (hnamed : ∀ x ∈ ballV a c, Bounded.GammaNamed ((ext0 T x).C.base : Set M) (p x))
    (hιc : ∀ x ∈ ballV a c, finiteValue c hc ≤ Df.toRadius.iotaG x)
    (hpι : ∀ x ∈ ballV a c, Df.toRadius.iotaG x ≤ p x) :
    integralIFn T n (mulIFn T n (Submodule.Quotient.mk F)
        ((VPartN.ofPartition T a ha c hc hcT e he heT hae hce p hdef hpart hnamed
          (fun x hx => (hιc x hx).trans (hpι x hx))).dens D hST)) =
      integralIFn T n (mulIFn T n (Submodule.Quotient.mk F)
        ((VPartN.ofPartition T a ha c hc hcT e he heT hae hce Df.toRadius.iotaG
          (graph_restrict_definable (iotaGraph_definable Df.toRadius (T.finiteValue_named_of_mem _ _ Df.he₁)
            (T.finiteValue_named_of_mem _ _ Df.hr) (Bounded.gammaNamed_one T.hc _))
            (by rw [ballV_eq a hc]; exact vfBall_definable a ha (T.finiteValue_named_of_mem c hc hcT)))
          (fun x _ y _ hy => iotaG_partition Df.toRadius x (Set.mem_univ _) y (Set.mem_univ _) hy)
          (fun x _ => (ext0 T x).finiteValue_named_of_mem _ _ (iotaPt_mem Df x)) hιc).dens D hST)) := by
  rw [VPartN.lemma_5_3 _ D hST (fconst_iotaN _ F Df.toRadius hpι),
    VPartN.lemma_5_3 _ D hST (fconst_iotaN _ F Df.toRadius (fun _ _ => le_rfl))]
  rfl

end NamedIota

end FourierSection5.Bdd
