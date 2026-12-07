import FourierSection5.BoundedGenericDefs
import FourierSection5.BoundedVanishRadius

/-!
# Section 5 over `KRC^⋄`: vanishing ball values and the generic piece of a distribution

* `Dist.BallZero`: vanishing of a ball value over every setting containing the centre and radius code.
* `Dist.ballZero_of_vanishesNear`, `Dist.vanishesNear_of_ballZero`: local vanishing in terms of point-coded radii.
* `Dist.exists_infPiece`: a single integrable function detects vanishing of ball values when its extra parameter
  is generic over the centre and radius code, assuming `GenericInjective`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {n : ℕ}

/-- The ball value of `𝔡` at `x` and radius `v(c)` vanishes over every setting containing the points. -/
def Dist.BallZero (D : Dist S n) (c : VF M) (x : Fin n → VF M) : Prop :=
  c ≠ 0 ∧ ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M))
    (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)),
    InBox e x → D.val T hST x hx c hc hcT e he heT = 0

theorem Dist.ballZero_of_vanishesNear (D : Dist S n) {a : Fin n → VF M} {γ : Gamma M} (h : D.VanishesNear a γ)
    {x : Fin n → VF M} (hx : x ∈ vfBall a γ) {c : VF M} (hc : c ≠ 0) (hγc : γ.val ≤ vfValue c) :
    D.BallZero c x := by
  refine ⟨hc, fun T hST hxT hc' hcT e he heT hxe => ?_⟩
  obtain ⟨e', he', he'T, hxe', hce'⟩ := exists_box_pt T x hxT c hc' hcT
  have hv := T.finiteValue_named_of_mem c hc' hcT
  rw [D.val_indep T hST x hxT c c hc' hc' hcT hcT rfl e e' he he' heT he'T hxe hxe',
    ← D.ball_eq_val T hST x hxT c hc' hcT e' he' he'T hxe' hce' hv]
  exact h T hST x hxT hx (finiteValue c hc') hv hγc

theorem Dist.vanishesNear_of_ballZero (D : Dist S n) (a : Fin n → VF M) (γ : Gamma M)
    (h : ∀ x ∈ vfBall a γ, ∀ c : VF M, c ≠ 0 → γ.val ≤ vfValue c → D.BallZero c x) :
    D.VanishesNear a γ := by
  intro T hST b hb hbB δ hδ hγδ
  refine D.ball_eq_zero_of_val T hST b hb δ hδ ?_
  intro T' hST' x hx c hc hcT e he heT hxe _ hxb hδc
  have hγδ' : γ.val ≤ δ.val := hγδ
  exact (h x (vfBall_trans hbB hγδ hxb) c hc (hγδ'.trans hδc)).2 T' hST' hx hc hcT e he heT hxe

private theorem radius_center_mem {T : Setting M} {c : VF M} {x : Fin n → VF M}
    (h : ∀ i, ((Fin.append (fun _ : Fin 1 => c) x) i).val ∈ (T.C.base : Set M)) :
    c.val ∈ (T.C.base : Set M) ∧ ∀ i, (x i).val ∈ (T.C.base : Set M) := by
  refine ⟨?_, fun i => ?_⟩
  · simpa only [Fin.append_left] using h (Fin.castAdd n (0 : Fin 1))
  · simpa only [Fin.append_right] using h (Fin.natAdd 1 i)

private theorem infPiece_bounds {t c : VF M} {x : Fin n → VF M} (hc : c ≠ 0)
    (hgen : GenericOver (ext0 S (Fin.append (fun _ : Fin 1 => c) x)) t) :
    Valued.v t ≤ Valued.v c ∧ Valued.v c ≤ Valued.v t⁻¹ ∧ InBox t⁻¹ x := by
  let p := Fin.append (fun _ : Fin 1 => c) x
  let U := ext0 S p
  obtain ⟨hcU, hxU⟩ := radius_center_mem (coord_mem_ext0 (S := S) p)
  have hlt (q : VF M) (hq : q ≠ 0) (hqU : q.val ∈ (U.C.base : Set M)) :
      Valued.v t < Valued.v q :=
    (vlt_iff q t).mp (hgen.2 (finiteValue q hq) (U.finiteValue_named_of_mem q hq hqU))
  have hle (q : VF M) (hqU : q.val ∈ (U.C.base : Set M)) : Valued.v q ≤ Valued.v t⁻¹ := by
    by_cases hq : q = 0
    · simp [hq]
    have h := (hlt q⁻¹ (inv_ne_zero hq) (U.base_inv_mem q hqU)).le
    rw [map_inv₀] at h ⊢
    exact (le_inv_comm₀ (v_pos hgen.1) (v_pos hq)).mp h
  exact ⟨(hlt c hc hcU).le, hle c hcU, fun i => hle (x i) (hxU i)⟩

/-- Coherence identifies the regular-family evaluation with the ball value times an invertible volume. -/
private theorem Dist.exists_infPiece_eval (D : Dist S n) (t : VF M) (ht : t ≠ 0) :
    ∃ F : IFn (sce S t t⁻¹) (1 + n),
      ∀ (T : Setting M) (hS'T : ((sce S t t⁻¹).C.base : Set M) ⊆ T.C.base)
        (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
        (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)),
        GenericOver (ext0 S (Fin.append (fun _ : Fin 1 => c) x)) t →
          (valAt (ifnBc hS'T F) (Fin.append (fun _ : Fin 1 => c) x)
            (append_mem_base (fun _ => hcT) hx) = 0 ↔
          D.val T ((base_subset_ext0 S (pt2 t t⁻¹)).trans hS'T) x hx c hc hcT t⁻¹
            (inv_ne_zero ht) (hS'T (e_mem_sce S t t⁻¹)) = 0) := by
  have he := inv_ne_zero ht
  have htS := c_mem_sce S t t⁻¹
  have heS := e_mem_sce S t t⁻¹
  obtain ⟨F, hF⟩ := regFam_unif (D.fam t t⁻¹ ht he) t⁻¹ t⁻¹ t he ht heS heS htS
  refine ⟨F, fun T hS'T c hc hcT x hx hgen => ?_⟩
  obtain ⟨htc, hce, hbox⟩ := infPiece_bounds hc hgen
  have htT := hS'T htS
  have heT := hS'T heS
  have hST := (base_subset_ext0 S (pt2 t t⁻¹)).trans hS'T
  have hval := hF T hS'T c hc hcT x hx htc hce hbox
  rw [valAt_regFam _ hS'T c t⁻¹ hc he hcT heT x hx hbox, mulIFn_comm] at hval
  have hcoh := D.coh T hST c t t⁻¹ hc ht he hcT htT heT x hx htc hbox hce
  rw [← hcoh] at hval
  rw [hval]
  let z := D.val T hST x hx c hc hcT t⁻¹ he heT
  change toKCC T (oPow' T n t ht htT) * z = 0 ↔ z = 0
  have hu : IsUnit (toKCC T (oPow' T n t ht htT)) :=
    (IsUnit.of_mul_eq_one _ (oPow'_mul_cPow (T := T) (n := n) t ht htT)).map (toKCC T)
  simpa only [mul_zero] using hu.mul_right_inj (b := z) (c := 0)

theorem Dist.exists_infPiece (hinj : GenericInjective M) (D : Dist S n) (t : VF M) (ht : t ≠ 0) :
    ∃ F : IFn (sce S t t⁻¹) (1 + n), ∀ (c : VF M) (x : Fin n → VF M), c ≠ 0 →
      GenericOver (ext0 S (Fin.append (fun _ : Fin 1 => c) x)) t →
        (valueKCC F (Fin.append (fun _ : Fin 1 => c) x) = 0 ↔ D.BallZero c x) := by
  obtain ⟨F, hF⟩ := D.exists_infPiece_eval t ht
  refine ⟨F, fun c x hc hgen => ?_⟩
  let p := Fin.append (fun _ : Fin 1 => c) x
  let S' := sce S t t⁻¹
  have he := inv_ne_zero ht
  have hbox := (infPiece_bounds hc hgen).2.2
  constructor
  · intro hzero
    let U := ext0 S p
    let T := ext0 U (fun _ : Fin 1 => t)
    have hSU := base_subset_ext0 S p
    have hUT := base_subset_ext0 U (fun _ : Fin 1 => t)
    have hpU := coord_mem_ext0 (S := S) p
    obtain ⟨hcU, hxU⟩ := radius_center_mem hpU
    have htT : t.val ∈ (T.C.base : Set M) := coord_mem_ext0 (S := U) (fun _ : Fin 1 => t) 0
    have hS'T : (S'.C.base : Set M) ⊆ T.C.base := sce_le (hSU.trans hUT) htT (base_inv htT)
    have hvT := (hF T hS'T c hc (hUT hcU) x (fun i => hUT (hxU i)) hgen).mp
      (valAt_ifnBc_of_zero hS'T hzero (fun i => hUT (hpU i)))
    obtain ⟨e, he₀, heU, hxe, _⟩ := exists_box_pt U x hxU c hc hcU
    have hvU : D.val U hSU x hxU c hc hcU e he₀ heU = 0 := by
      apply hinj U t hgen
      rw [← D.val_bc hSU hUT x hxU c hc hcU e he₀ heU]
      exact (D.val_indep T (hSU.trans hUT) x (fun i => hUT (hxU i)) c c hc hc
        (hUT hcU) (hUT hcU) rfl e t⁻¹ he₀ he (hUT heU) (base_inv htT) hxe hbox).trans hvT
    refine ⟨hc, fun V hSV hxV _ hcV e' he' he'V hxe' => ?_⟩
    have hUV := reduce_extendVF_le S V p hSV (append_mem_base (fun _ => hcV) hxV)
    rw [D.val_indep V hSV x hxV c c hc hc hcV hcV rfl e' e he' he₀ he'V (hUV heU) hxe' hxe,
      D.val_bc hSU hUV x hxU c hc hcU e he₀ heU, hvU, map_zero]
  · intro hzero
    let V := ext0 S' p
    have hS'V := base_subset_ext0 S' p
    obtain ⟨hcV, hxV⟩ := radius_center_mem (coord_mem_ext0 (S := S') p)
    rw [valueKCC_eq_valAt]
    exact (hF V hS'V c hc hcV x hxV hgen).mpr
      (hzero.2 V ((base_subset_ext0 S (pt2 t t⁻¹)).trans hS'V) hxV hc hcV t⁻¹ he
        (hS'V (e_mem_sce S t t⁻¹)) hbox)

#print axioms Dist.ballZero_of_vanishesNear
#print axioms Dist.vanishesNear_of_ballZero
#print axioms Dist.exists_infPiece

end FourierSection5.Bdd
