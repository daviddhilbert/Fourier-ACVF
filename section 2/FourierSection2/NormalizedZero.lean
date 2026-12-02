import FourierSection2.KRCZero
import FourierSection2.GammaLibrary

/-!
# `normalize c₀ = 0` in the normalized coefficient ring

The argument of `KRCZero.lean`, run at the level of classes in `𝐊₊ RV` (before any
localization), with the class-level Lemma A (`lemmaA_core`) and the class-level change of
variables (`jacPure`). All representatives are native of degree `1` on `VF³`, with a label
coordinate equal to `1` and the form as a second coordinate:

* `F₀ = τ(x₀) · 1_{𝔐³}`;
* `F₁ = H^jcb 1_{(𝔐∖0) × 𝔐 × 𝔐}`, `H(x, t, w) = (x, xt, w)`;
* `F₂ = U^jcb (τ(u) · 1_{𝒰 × 𝔐* × 𝔐})`, `F₃ = U^jcb (τ(u) · 1_{𝔐 × 𝔐* × 𝔐})`, `U(u, d, w) = (ud, d, w)`.

At every generic point the rows (fibres) of `F₀` and of `F₁ + F₂ + F₃` are equal classes: each row
is empty or a single point of label `1`, whose class is the rescaled point `[({1}, id, r)]`.
Hence, with `∫` the appended integral (a class),

  `∫ F₀ = [pt ⊗ 𝔐 ⊗ 𝔐 ⊗ 𝔐] + [pt ⊗ 𝒰 ⊗ 𝔐 ⊗ 𝔐] + ∫ F₀`

(`F₂` is compared with `H^jcb 1_{𝒰 × 𝔐 × 𝔐}` using `x𝔐 = 𝔐` for `x ∈ 𝒰`). Normalizing
(`[1]₁ ↦ 1`, so `𝐨₀ ↦ 1`) gives `1 + n(𝐚₀) = 0`, i.e. `n(𝐜₀) = n(𝐨₀) + n(𝐚₀) = 0`
(`normalize_c0_eq_zero`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2.Example218 (val)

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### `Γ`-definability of conditions on `rv` of a coordinate -/

theorem gamma_rv_mem {B : Base (M := M)} {N m : ℕ} {A : Set (Point (M := M) 0 1)}
    (hA : GammaSetDefinable B A) (i : Fin N) :
    GammaSetDefinable B {q : Point (M := M) N m |
      ((Fin.elim0, fun _ => SpecialTransformations.Section5.rv (q.1 i)) : Point (M := M) 0 1) ∈ A} := by
  have h := (gammaLogicInput B).image_graph ((gammaLogicInput B).restrict_graph hA
    ((gammaLogicInput B).swap_graph (SpecialTransformations.Section9.GammaLift.gamma_scalar_rv_graph (B := B))))
  have h' : GammaSetDefinable B {z : Point (M := M) 1 0 |
      ((Fin.elim0, fun _ => SpecialTransformations.Section5.rv (z.1 0)) : Point (M := M) 0 1) ∈ A} := by
    convert h using 1
    ext z
    constructor
    · intro hz
      exact ⟨_, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  exact gamma_mixed_coordinate_preimage h' (fun _ : Fin 1 => i) (Fin.elim0 : Fin 0 → Fin m)

namespace Setting

variable (S : Setting M)

/-! ### Component conditions on `Point 3 2` -/

theorem gamma_lab (j : Fin 2) : GammaSetDefinable S.base {q : Point (M := M) (2+1) 2 | q.2 j = 1} := by
  have h := gamma_mixed_coordinate_preimage (gamma_oneRV (S := S.codes) (B := S.base) S.hc)
    (Fin.elim0 : Fin 0 → Fin (2+1)) (fun _ : Fin 1 => j)
  convert h using 1
  ext q
  constructor
  · intro hq
    change (q.2 j).val = iRVOne
    rw [hq]; exact RVOperations.one_val
  · intro hq
    exact Subtype.ext ((hq : (q.2 j).val = iRVOne).trans RVOperations.one_val.symm)

theorem gamma_tauCoord : GammaSetDefinable S.base {q : Point (M := M) (2+1) 2 | q.2 1 = tauFun q.1} :=
  gamma_mixed_coordinate_preimage S.haarForm.gamma (id : Fin (2+1) → Fin (2+1)) (fun _ : Fin 1 => (1 : Fin 2))

theorem gamma_valLt (i : Fin (2+1)) :
    GammaSetDefinable S.base {q : Point (M := M) (2+1) 2 | val (q.1 i) < 1} := by
  have h := gamma_rv_mem (N := 2+1) (m := 2)
    (gamma_actual_blowup_cone (B := S.base) (S := S.codes) S.hc) i
  convert h using 1
  ext q
  change val (q.1 i) < 1 ↔ (fun _ => CanonicalRV.encodedRv (q.1 i)) ∈ (positiveRV S.codes).carrier
  have he : (fun _ : Fin 1 => CanonicalRV.encodedRv (q.1 i)) = ![CanonicalRV.encodedRv (q.1 i)] := by
    funext k; fin_cases k; rfl
  rw [he, mem_positiveRV_rv]

theorem gamma_valEq (i : Fin (2+1)) :
    GammaSetDefinable S.base {q : Point (M := M) (2+1) 2 | val (q.1 i) = 1} := by
  have h := gamma_rv_mem (N := 2+1) (m := 2) (gamma_unitsRV (B := S.base) (S := S.codes) S.hc) i
  convert h using 1
  ext q
  change val (q.1 i) = 1 ↔ (fun _ => CanonicalRV.encodedRv (q.1 i)) ∈ (unitsRV S.codes).carrier
  have he : (fun _ : Fin 1 => CanonicalRV.encodedRv (q.1 i)) = ![CanonicalRV.encodedRv (q.1 i)] := by
    funext k; fin_cases k; rfl
  rw [he, mem_unitsRV_rv]

/-! ### The carriers -/

/-- `F₀`: `(y, (1, τ(y₀)))` for `y ∈ 𝔐³`. -/
def cF0 : Set (Point (M := M) (2+1) 2) :=
  {q | q.2 0 = 1 ∧ q.2 1 = tauFun q.1 ∧ val (q.1 0) < 1 ∧ val (q.1 1) < 1 ∧ val (q.1 2) < 1}

/-- `G`: `(y, (1, 1))` for `y ∈ (𝔐∖0) × 𝔐 × 𝔐`. -/
def cG : Set (Point (M := M) (2+1) 2) :=
  {q | q.2 0 = 1 ∧ q.2 1 = 1 ∧ q.1 0 ≠ 0 ∧ val (q.1 0) < 1 ∧ val (q.1 1) < 1 ∧ val (q.1 2) < 1}

/-- `Gu`: `(y, (1, 1))` for `y ∈ 𝒰 × 𝔐 × 𝔐`. -/
def cGu : Set (Point (M := M) (2+1) 2) :=
  {q | q.2 0 = 1 ∧ q.2 1 = 1 ∧ val (q.1 0) = 1 ∧ val (q.1 1) < 1 ∧ val (q.1 2) < 1}

/-- `K₁`: `(y, (1, τ(y₀)))` for `y ∈ 𝒰 × 𝔐* × 𝔐`. -/
def cK1 : Set (Point (M := M) (2+1) 2) :=
  {q | q.2 0 = 1 ∧ q.2 1 = tauFun q.1 ∧ val (q.1 0) = 1 ∧ q.1 1 ≠ 0 ∧ val (q.1 1) < 1 ∧ val (q.1 2) < 1}

/-- `K₂`: `(y, (1, τ(y₀)))` for `y ∈ 𝔐 × 𝔐* × 𝔐`. -/
def cK2 : Set (Point (M := M) (2+1) 2) :=
  {q | q.2 0 = 1 ∧ q.2 1 = tauFun q.1 ∧ val (q.1 0) < 1 ∧ q.1 1 ≠ 0 ∧ val (q.1 1) < 1 ∧ val (q.1 2) < 1}

theorem cF0_gamma : GammaSetDefinable S.base (cF0 (M := M)) := by
  let L := gammaLogicInput S.base
  exact L.inter (S.gamma_lab 0) (L.inter S.gamma_tauCoord (L.inter (S.gamma_valLt 0)
    (L.inter (S.gamma_valLt 1) (S.gamma_valLt 2))))

theorem cG_gamma : GammaSetDefinable S.base (cG (M := M)) := by
  let L := gammaLogicInput S.base
  exact L.inter (S.gamma_lab 0) (L.inter (S.gamma_lab 1) (L.inter (gamma_coord_ne_zero S.hc 0)
    (L.inter (S.gamma_valLt 0) (L.inter (S.gamma_valLt 1) (S.gamma_valLt 2)))))

theorem cGu_gamma : GammaSetDefinable S.base (cGu (M := M)) := by
  let L := gammaLogicInput S.base
  exact L.inter (S.gamma_lab 0) (L.inter (S.gamma_lab 1) (L.inter (S.gamma_valEq 0)
    (L.inter (S.gamma_valLt 1) (S.gamma_valLt 2))))

theorem cK1_gamma : GammaSetDefinable S.base (cK1 (M := M)) := by
  let L := gammaLogicInput S.base
  exact L.inter (S.gamma_lab 0) (L.inter S.gamma_tauCoord (L.inter (S.gamma_valEq 0)
    (L.inter (gamma_coord_ne_zero S.hc 1) (L.inter (S.gamma_valLt 1) (S.gamma_valLt 2)))))

theorem cK2_gamma : GammaSetDefinable S.base (cK2 (M := M)) := by
  let L := gammaLogicInput S.base
  exact L.inter (S.gamma_lab 0) (L.inter S.gamma_tauCoord (L.inter (S.gamma_valLt 0)
    (L.inter (gamma_coord_ne_zero S.hc 1) (L.inter (S.gamma_valLt 1) (S.gamma_valLt 2)))))

/-! ### Native representatives with a label `1` and a form coordinate -/

variable {S}

theorem point2_finite {K : Set (Point (M := M) (2+1) 2)}
    (hK : ∀ q ∈ K, q.2 0 = 1) (hK' : ∀ q ∈ K, ∀ q' ∈ K, q.1 = q'.1 → q.2 1 = q'.2 1)
    (x : Fin (2+1) → VFType (M := M)) (t : Fin (0+1) → CanonicalRV.RVSort M) :
    {r : Fin 2 → CanonicalRV.RVSort M | ((x, r) : Point (M := M) (2+1) 2) ∈ K ∧ r ∘ ![(0 : Fin 2)] = t}.Finite := by
  apply Set.Subsingleton.finite
  rintro r ⟨hr, _⟩ r' ⟨hr', _⟩
  funext j
  fin_cases j
  · exact (hK _ hr).trans (hK _ hr').symm
  · exact hK' _ hr _ hr' rfl

variable (S)

theorem tauFun_val_ne_zero (x : Fin (2+1) → VFType (M := M)) : (tauFun x).val ≠ iRVZero := fun h =>
  tauFun_ne_zero x (Subtype.ext (h.trans RVOperations.zero_val.symm))

theorem one_val_ne_zero : (1 : CanonicalRV.RVSort M).val ≠ iRVZero := fun h =>
  (one_ne_zero : (1 : CanonicalRV.RVSort M) ≠ 0) (Subtype.ext (h.trans RVOperations.zero_val.symm))

/-- The native representative of `F₀`. -/
def rF0 : S.Rep 2 0 :=
  S.nativeRep (cF0 (M := M)) S.cF0_gamma ![0]
    (point2_finite (fun q hq => hq.1) (fun q hq q' hq' he => hq.2.1.trans (he ▸ hq'.2.1.symm))) 1
    (fun q hq => by rw [hq.2.1]; exact tauFun_val_ne_zero q.1)

def rG : S.Rep 2 0 :=
  S.nativeRep (cG (M := M)) S.cG_gamma ![0]
    (point2_finite (fun q hq => hq.1) (fun q hq q' hq' _ => hq.2.1.trans hq'.2.1.symm)) 1
    (fun q hq => by rw [hq.2.1]; exact (one_val_ne_zero (M := M)))

def rGu : S.Rep 2 0 :=
  S.nativeRep (cGu (M := M)) S.cGu_gamma ![0]
    (point2_finite (fun q hq => hq.1) (fun q hq q' hq' _ => hq.2.1.trans hq'.2.1.symm)) 1
    (fun q hq => by rw [hq.2.1]; exact (one_val_ne_zero (M := M)))

def rK1 : S.Rep 2 0 :=
  S.nativeRep (cK1 (M := M)) S.cK1_gamma ![0]
    (point2_finite (fun q hq => hq.1) (fun q hq q' hq' he => hq.2.1.trans (he ▸ hq'.2.1.symm))) 1
    (fun q hq => by rw [hq.2.1]; exact tauFun_val_ne_zero q.1)

def rK2 : S.Rep 2 0 :=
  S.nativeRep (cK2 (M := M)) S.cK2_gamma ![0]
    (point2_finite (fun q hq => hq.1) (fun q hq q' hq' he => hq.2.1.trans (he ▸ hq'.2.1.symm))) 1
    (fun q hq => by rw [hq.2.1]; exact tauFun_val_ne_zero q.1)

/-! ### Class-level rows -/

/-- An object of `µRV[1]` that is a single point of label `1` and form `r` is the rescaled point. -/
theorem rvClass_point (T : Setting M) (U : T.RVObjects (0+1)) (r : T.RVUnit)
    (s₀ : Fin U.val.underlying.obj.arity → CanonicalRV.RVSort M)
    (hdom : ∀ s, s ∈ U.val.underlying.obj.domain.carrier ↔ s = s₀)
    (hlab : ∀ h, U.val.underlying.obj.value ⟨s₀, h⟩ = fun _ => 1)
    (hform : ∀ h, U.val.form.value ⟨s₀, h⟩ = r.val) :
    T.rvClass U = T.rvClass (T.toObj (T.rescaleObj T.pointCoef r)) := by
  refine rvClass_eq_of_select T U _ (Fin.elim0 : Fin 0 → Fin U.val.underlying.obj.arity)
    (fun s _ => Set.mem_univ _) ?_ ?_ ?_ ?_
  · intro s hs s' hs' _
    rw [(hdom s).mp hs, (hdom s').mp hs']
  · intro t _
    exact ⟨s₀, (hdom s₀).mpr rfl, funext fun i => i.elim0⟩
  · intro s hs
    obtain rfl := (hdom s).mp hs
    rw [hlab hs]
    rfl
  · intro s hs
    obtain rfl := (hdom s).mp hs
    rw [hform hs]
    exact mul_one r.val

/-- A representative with an empty row has class `0` there. -/
theorem rowValue_eq_zero_of_empty {N k : ℕ} (F : S.Rep N k) (y : Fin (N+1) → VFType (M := M))
    (hE : (S.rowObject F y).val.underlying.obj.domain.carrier = ∅) : S.rowValue F y = 0 := by
  have hR : VolumeObjectGamma (S.rowObject F y).val (S.extendVF y).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject F y).property
  let E := GammaVolumeObjects.empty (S.extendVF y).base (S.extCodeContext y).base k
  exact (gammaVolumeBlowupClass_iso S.hc (S.extCodeContext y) (S.extendVF y).base
    (U := ⟨_, hR⟩) (V := E)
    (RVVolumeIso.of_empty S.hc (S.extCodeContext y) _ _ hE rfl)
    (gamma_volume_iso_of_empty _ hE)).trans
    (gammaVolumeBlowupClass_empty S.hc (S.extCodeContext y) (S.extendVF y).base k)

/-- The rescaled point over `S⟨y⟩`. -/
abbrev ptCl (T : Setting M) (r : T.RVUnit) : T.RVClasses (0+1) := T.rvClass (T.toObj (T.rescaleObj T.pointCoef r))

theorem ptCl_congr (T : Setting M) {r r' : T.RVUnit} (h : r.val = r'.val) : ptCl T r = ptCl T r' := by
  rw [RVUnit.ext' h]

/-- The row of a native representative (label `1`, form the second coordinate) at a point
where the carrier has exactly the point `(1, w)`. -/
theorem rowValue_native_point (K : Set (Point (M := M) (2+1) 2)) (hK : GammaSetDefinable S.base K)
    (hfin : ∀ (x : Fin (2+1) → VFType (M := M)) (t : Fin (0+1) → CanonicalRV.RVSort M),
      {r : Fin 2 → CanonicalRV.RVSort M | ((x, r) : Point (M := M) (2+1) 2) ∈ K ∧ r ∘ ![(0 : Fin 2)] = t}.Finite)
    (hδ : ∀ q ∈ K, (q.2 1).val ≠ iRVZero) (x : Fin (2+1) → VFType (M := M)) (w : (S.extendVF x).RVUnit)
    (hx : ∀ s : Fin 2 → CanonicalRV.RVSort M, ((x, s) : Point (M := M) (2+1) 2) ∈ K ↔ s = ![1, w.val]) :
    S.rowValue (S.nativeRep K hK ![0] hfin 1 hδ) x = ptCl (S.extendVF x) w :=
  rvClass_point (S.extendVF x) _ w ![1, w.val] (fun s => hx s)
    (fun _ => funext fun j => by fin_cases j; rfl) (fun _ => rfl)

theorem rowValue_native_empty (K : Set (Point (M := M) (2+1) 2)) (hK : GammaSetDefinable S.base K)
    (hfin : ∀ (x : Fin (2+1) → VFType (M := M)) (t : Fin (0+1) → CanonicalRV.RVSort M),
      {r : Fin 2 → CanonicalRV.RVSort M | ((x, r) : Point (M := M) (2+1) 2) ∈ K ∧ r ∘ ![(0 : Fin 2)] = t}.Finite)
    (hδ : ∀ q ∈ K, (q.2 1).val ≠ iRVZero) (x : Fin (2+1) → VFType (M := M))
    (hx : ∀ s : Fin 2 → CanonicalRV.RVSort M, ((x, s) : Point (M := M) (2+1) 2) ∉ K) :
    S.rowValue (S.nativeRep K hK ![0] hfin 1 hδ) x = 0 :=
  S.rowValue_eq_zero_of_empty _ x (Set.eq_empty_iff_forall_notMem.mpr fun s hs => hx s hs)

/-- **The row of `φ^jcb F` at `y`** is the row of `F` at `φ⁻¹(y)`, its form multiplied by the
Jacobian unit. -/
theorem rowValue_jacPure {n k : ℕ} {X Y : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n}
    (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (F : S.Rep n k)
    (hF : F.SupportedIn S.C S.Ξ S.hΞ X) (y : Y.set) :
    S.rowValue (S.jacPure φ F hF) y.val = (S.extendVF y.val).rvClass
      ((S.extendVF y.val).toObj ((S.extendVF y.val).rescaleObj (S.preimgRow φ F y) (S.jacUnit φ y))) := by
  let S' := S.extendVF y.val
  let W := S.preimgRow φ F y
  have hU := (S'.rescaleObj W (S.jacUnit φ y)).property
  exact (gammaVolumeBlowupClass_iso S.hc (S.extCodeContext y.val) S'.base
    (U := S'.rescaleObj W (S.jacUnit φ y))
    (V := ⟨_, (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (S.jacPure φ F hF) y.val).property⟩)
    (S.jacPureRowIso φ F hF y)
    (gamma_volume_iso_of_label_identity S.hc (S.jacPureRowIso φ F hF y) hU rfl (fun _ => rfl))).symm

/-- **Class-level change of variables.** -/
theorem appendedIntegral_jacPure {n k : ℕ} {X Y : GammaFun.GammaVFSet S.C S.Ξ S.hΞ n}
    (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (F : S.Rep n k)
    (hF : F.SupportedIn S.C S.Ξ S.hΞ X) :
    (S.jacPure φ F hF).appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated =
      F.appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated := by
  have h : (S.jacPure φ F hF).integral S.hc S.C S.Ξ S.hΞ S.generated =
      F.integral S.hc S.C S.Ξ S.hΞ S.generated :=
    (GammaFun.presentation_integral_ae S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 _ _
      (S.jacobian_ae_jacPure φ F hF)).symm.trans
      (GammaFun.presentation_jacobian_integral S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 F φ hF)
  exact GammaFun.presentation_appended_eq_of_integral S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 _ _ h

/-- **Class-level Lemma A**, for appended integrals. -/
theorem appendedIntegral_eq_of_rows {n k : ℕ} (F H : S.Rep n k)
    (h : ∀ x : Fin (n+1) → VFType (M := M),
      AlgebraicIndependent (vfParameterField S.base.real) x → S.rowValue F x = S.rowValue H x) :
    F.appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated = H.appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated :=
  GammaFun.presentation_appended_eq_of_integral S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1 F H
    (S.lemmaA_core F H h)

/-! ### Rows as conditional rescaled points -/

theorem rvClass_eq_zero_of_empty (T : Setting M) {k : ℕ} (U : T.RVObjects (k+1))
    (hE : U.val.underlying.obj.domain.carrier = ∅) : T.rvClass U = 0 := by
  have hR : VolumeObjectGamma U.val T.base := (HK.RVVolumeObject.Gamma.positive_iff _).mp U.property
  let E := GammaVolumeObjects.empty T.base T.codeContext.base k
  exact (gammaVolumeBlowupClass_iso T.hc T.codeContext T.base (U := ⟨_, hR⟩) (V := E)
    (RVVolumeIso.of_empty T.hc T.codeContext _ _ hE rfl) (gamma_volume_iso_of_empty _ hE)).trans
    (gammaVolumeBlowupClass_empty T.hc T.codeContext T.base k)

theorem rowValue_native_cond (K : Set (Point (M := M) (2+1) 2)) (hK : GammaSetDefinable S.base K)
    (hfin : ∀ (x : Fin (2+1) → VFType (M := M)) (t : Fin (0+1) → CanonicalRV.RVSort M),
      {r : Fin 2 → CanonicalRV.RVSort M | ((x, r) : Point (M := M) (2+1) 2) ∈ K ∧ r ∘ ![(0 : Fin 2)] = t}.Finite)
    (hδ : ∀ q ∈ K, (q.2 1).val ≠ iRVZero) (x : Fin (2+1) → VFType (M := M)) (C : Prop) [Decidable C]
    (w : (S.extendVF x).RVUnit)
    (hx : ∀ s : Fin 2 → CanonicalRV.RVSort M, ((x, s) : Point (M := M) (2+1) 2) ∈ K ↔
      (s 0 = 1 ∧ s 1 = w.val) ∧ C) :
    S.rowValue (S.nativeRep K hK ![0] hfin 1 hδ) x = if C then ptCl (S.extendVF x) w else 0 := by
  split_ifs with hC
  · refine S.rowValue_native_point K hK hfin hδ x w (fun s => (hx s).trans ?_)
    constructor
    · rintro ⟨⟨h0, h1⟩, _⟩
      funext j; fin_cases j
      · exact h0
      · exact h1
    · rintro rfl
      exact ⟨⟨rfl, rfl⟩, hC⟩
  · exact S.rowValue_native_empty K hK hfin hδ x (fun s hs => hC ((hx s).mp hs).2)

theorem rowValue_jacPure_native_cond {X Y : GammaFun.GammaVFSet S.C S.Ξ S.hΞ 2}
    (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y)
    (K : Set (Point (M := M) (2+1) 2)) (hK : GammaSetDefinable S.base K)
    (hfin : ∀ (x : Fin (2+1) → VFType (M := M)) (t : Fin (0+1) → CanonicalRV.RVSort M),
      {r : Fin 2 → CanonicalRV.RVSort M | ((x, r) : Point (M := M) (2+1) 2) ∈ K ∧ r ∘ ![(0 : Fin 2)] = t}.Finite)
    (hδ : ∀ q ∈ K, (q.2 1).val ≠ iRVZero)
    (hF : (S.nativeRep K hK ![0] hfin 1 hδ).SupportedIn S.C S.Ξ S.hΞ X) (y : Y.set) (C : Prop) [Decidable C]
    (w : (S.extendVF y.val).RVUnit) (w0 : CanonicalRV.RVSort M)
    (hx : ∀ s : Fin 2 → CanonicalRV.RVSort M,
      (((φ.map.inverse φ.bijective y).val, s) : Point (M := M) (2+1) 2) ∈ K ↔ (s 0 = 1 ∧ s 1 = w0) ∧ C)
    (hw : w.val = (S.jacUnit φ y).val * w0) :
    S.rowValue (S.jacPure φ (S.nativeRep K hK ![0] hfin 1 hδ) hF) y.val =
      if C then ptCl (S.extendVF y.val) w else 0 := by
  rw [S.rowValue_jacPure φ _ hF y]
  split_ifs with hC
  · refine rvClass_point (S.extendVF y.val) _ w ![1, w0] (fun s => (hx s).trans ?_)
      (fun _ => funext fun j => by fin_cases j; rfl) (fun _ => hw.symm)
    constructor
    · rintro ⟨⟨h0, h1⟩, _⟩
      funext j; fin_cases j
      · exact h0
      · exact h1
    · rintro rfl
      exact ⟨⟨rfl, rfl⟩, hC⟩
  · exact rvClass_eq_zero_of_empty _ _ (Set.eq_empty_iff_forall_notMem.mpr fun s hs => hC ((hx s).mp hs).2)

/-- The row of a product lift with forms `1`. -/
theorem rowValue_tri1 (V₁ V₂ V₃ : S.DegOne) (h₁ : ∀ u h, V₁.ω.value ⟨u, h⟩ = 1)
    (h₂ : ∀ u h, V₂.ω.value ⟨u, h⟩ = 1) (h₃ : ∀ u h, V₃.ω.value ⟨u, h⟩ = 1) (x : Fin (2+1) → VFType (M := M)) :
    S.rowValue (S.tri V₁ V₂ V₃).rep x =
      if tupleRV x ∈ (S.tri V₁ V₂ V₃).obj.val.underlying.obj.domain.carrier then
        ptCl (S.extendVF x) (S.oneUnit x) else 0 := by
  let T := S.tri V₁ V₂ V₃
  split_ifs with hA
  · have hr : (S.oneUnit x).val = T.obj.val.form.value ⟨_, hA⟩ := by
      obtain ⟨g₁, g₂, g₃⟩ := (T.mem_dom _).mp hA
      rw [DegTriple.form_value _ _ g₁ g₂ g₃, h₁, h₂, h₃, mul_one, mul_one]
      rfl
    have hR : VolumeObjectGamma (S.rowObject T.rep x).val (S.extendVF x).base :=
      (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject T.rep x).property
    exact gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
      (U := ⟨_, hR⟩) (V := (S.extendVF x).rescaleObj (S.extendVF x).pointCoef (S.oneUnit x))
      (T.rowIso (S.oneUnit x) hA hr)
      (gamma_volume_iso_of_full_map (T.rowIso (S.oneUnit x) hA hr) (T.rowMap x)
        (gamma_essential_volume_domain _ hR.coordinates)
        (gamma_rv_coordinate_map S.hc (T.rowMap x) (Fin.elim0 : Fin 0 → Fin 5) hR.coordinates.domain
          (fun w => funext fun i => i.elim0))
        (fun u => funext fun i => i.elim0))
  · apply S.rowValue_eq_zero_of_empty
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    obtain ⟨hA', h0, _, _⟩ := (T.mem_carrier x u).mp hu
    exact hA (h0 ▸ hA')

/-! ### The transformed representatives -/

theorem rG_supp : S.rG.SupportedIn S.C S.Ξ S.hΞ (S.nzVFSet ({0} : Finset (Fin (2+1)))) := by
  intro p
  have hp : ((p.val.1, p.val.2) : Point (M := M) (2+1) 2) ∈ (cG (M := M)) := p.property
  rw [mem_nzVFSet]
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  exact hp.2.2.1

theorem rGu_supp : S.rGu.SupportedIn S.C S.Ξ S.hΞ (S.nzVFSet ({0} : Finset (Fin (2+1)))) := by
  intro p
  have hp : ((p.val.1, p.val.2) : Point (M := M) (2+1) 2) ∈ (cGu (M := M)) := p.property
  rw [mem_nzVFSet]
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  exact ne_zero_of_val_eq_one hp.2.2.1

theorem rK1_supp : S.rK1.SupportedIn S.C S.Ξ S.hΞ (S.nzVFSet ({1} : Finset (Fin (2+1)))) := by
  intro p
  have hp : ((p.val.1, p.val.2) : Point (M := M) (2+1) 2) ∈ (cK1 (M := M)) := p.property
  rw [mem_nzVFSet]
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  exact hp.2.2.2.1

theorem rK2_supp : S.rK2.SupportedIn S.C S.Ξ S.hΞ (S.nzVFSet ({1} : Finset (Fin (2+1)))) := by
  intro p
  have hp : ((p.val.1, p.val.2) : Point (M := M) (2+1) 2) ∈ (cK2 (M := M)) := p.property
  rw [mem_nzVFSet]
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  exact hp.2.2.2.1

/-- `F₁ = H^jcb G`. -/
def rF1 : S.Rep 2 0 := S.jacPure S.polyH.bij S.rG S.rG_supp
/-- `F₂ = U^jcb K₁`. -/
def rF2 : S.Rep 2 0 := S.jacPure S.polyU.bij S.rK1 S.rK1_supp
/-- `F₃ = U^jcb K₂`. -/
def rF3 : S.Rep 2 0 := S.jacPure S.polyU.bij S.rK2 S.rK2_supp
/-- `E = H^jcb Gu`. -/
def rE : S.Rep 2 0 := S.jacPure S.polyH.bij S.rGu S.rGu_supp

/-! ### Rows at points with nonzero coordinates -/

theorem tauFun_of_ne (x : Fin (2+1) → VFType (M := M)) (h : x 0 ≠ 0) :
    tauFun x = (CanonicalRV.encodedRv (x 0))⁻¹ := by
  rw [tauFun, if_neg h]

theorem row_rF0 (y : Fin (2+1) → VFType (M := M)) (hy0 : y 0 ≠ 0) :
    S.rowValue S.rF0 y = if val (y 0) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1 then
      ptCl (S.extendVF y) (S.rvInvUnit y 0 hy0) else 0 := by
  refine S.rowValue_native_cond _ _ _ _ y _ _ (fun s => ?_)
  show (s 0 = 1 ∧ s 1 = tauFun y ∧ val (y 0) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1) ↔ _
  rw [tauFun_of_ne y hy0]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem row_rK2 (y : Fin (2+1) → VFType (M := M)) (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    S.rowValue S.rK2 y = if val (y 0) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1 then
      ptCl (S.extendVF y) (S.rvInvUnit y 0 hy0) else 0 := by
  refine S.rowValue_native_cond _ _ _ _ y _ _ (fun s => ?_)
  show (s 0 = 1 ∧ s 1 = tauFun y ∧ val (y 0) < 1 ∧ y 1 ≠ 0 ∧ val (y 1) < 1 ∧ val (y 2) < 1) ↔ _
  rw [tauFun_of_ne y hy0]
  exact ⟨fun ⟨a, b, c, _, d⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, hy1, d⟩⟩

theorem row_rK1 (y : Fin (2+1) → VFType (M := M)) (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    S.rowValue S.rK1 y = if val (y 0) = 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1 then
      ptCl (S.extendVF y) (S.rvInvUnit y 0 hy0) else 0 := by
  refine S.rowValue_native_cond _ _ _ _ y _ _ (fun s => ?_)
  show (s 0 = 1 ∧ s 1 = tauFun y ∧ val (y 0) = 1 ∧ y 1 ≠ 0 ∧ val (y 1) < 1 ∧ val (y 2) < 1) ↔ _
  rw [tauFun_of_ne y hy0]
  exact ⟨fun ⟨a, b, c, _, d⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, hy1, d⟩⟩

theorem row_rG (y : Fin (2+1) → VFType (M := M)) (hy0 : y 0 ≠ 0) :
    S.rowValue S.rG y = if val (y 0) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1 then
      ptCl (S.extendVF y) (S.oneUnit y) else 0 := by
  refine S.rowValue_native_cond _ _ _ _ y _ _ (fun s => ?_)
  show (s 0 = 1 ∧ s 1 = 1 ∧ y 0 ≠ 0 ∧ val (y 0) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1) ↔ _
  exact ⟨fun ⟨a, b, _, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, hy0, c⟩⟩

theorem row_rGu (y : Fin (2+1) → VFType (M := M)) :
    S.rowValue S.rGu y = if val (y 0) = 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1 then
      ptCl (S.extendVF y) (S.oneUnit y) else 0 := by
  refine S.rowValue_native_cond _ _ _ _ y _ _ (fun s => ?_)
  show (s 0 = 1 ∧ s 1 = 1 ∧ val (y 0) = 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1) ↔ _
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem row_rF1 (y : Fin (2+1) → VFType (M := M)) (hy0 : y 0 ≠ 0) :
    S.rowValue S.rF1 y = if val (y 0) < 1 ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1 then
      ptCl (S.extendVF y) (S.rvInvUnit y 0 hy0) else 0 := by
  have hyX : y ∈ (S.nzVFSet ({0} : Finset (Fin (2+1)))).set.carrier := by
    rw [mem_nzVFSet]; intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi; exact hy0
  have hinv := S.polyH_inv ⟨y, hyX⟩
  refine S.rowValue_jacPure_native_cond S.polyH.bij _ _ _ _ S.rG_supp ⟨y, hyX⟩ _ _ 1 (fun s => ?_) ?_
  · set p := (S.polyH.bij.map.inverse S.polyH.bij.bijective ⟨y, hyX⟩).val with hpdef
    have hp0 : p 0 = y 0 := congrFun hinv 0
    have hp1 : p 1 = y 1 / y 0 := congrFun hinv 1
    have hp2 : p 2 = y 2 := congrFun hinv 2
    show (s 0 = 1 ∧ s 1 = 1 ∧ p 0 ≠ 0 ∧ val (p 0) < 1 ∧ val (p 1) < 1 ∧ val (p 2) < 1) ↔ _
    rw [hp0, hp1, hp2]
    exact ⟨fun ⟨a, b, _, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, hy0, c⟩⟩
  · rw [S.jacUnit_polyH ⟨y, hyX⟩ hy0]
    exact (mul_one _).symm

theorem row_rE (y : Fin (2+1) → VFType (M := M)) (hy0 : y 0 ≠ 0) :
    S.rowValue S.rE y = if val (y 0) = 1 ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1 then
      ptCl (S.extendVF y) (S.rvInvUnit y 0 hy0) else 0 := by
  have hyX : y ∈ (S.nzVFSet ({0} : Finset (Fin (2+1)))).set.carrier := by
    rw [mem_nzVFSet]; intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi; exact hy0
  have hinv := S.polyH_inv ⟨y, hyX⟩
  refine S.rowValue_jacPure_native_cond S.polyH.bij _ _ _ _ S.rGu_supp ⟨y, hyX⟩ _ _ 1 (fun s => ?_) ?_
  · set p := (S.polyH.bij.map.inverse S.polyH.bij.bijective ⟨y, hyX⟩).val with hpdef
    have hp0 : p 0 = y 0 := congrFun hinv 0
    have hp1 : p 1 = y 1 / y 0 := congrFun hinv 1
    have hp2 : p 2 = y 2 := congrFun hinv 2
    show (s 0 = 1 ∧ s 1 = 1 ∧ val (p 0) = 1 ∧ val (p 1) < 1 ∧ val (p 2) < 1) ↔ _
    rw [hp0, hp1, hp2]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
  · rw [S.jacUnit_polyH ⟨y, hyX⟩ hy0]
    exact (mul_one _).symm

theorem jac_tau_eq (y : Fin (2+1) → VFType (M := M)) (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    (S.rvInvUnit y 0 hy0).val = (S.rvInvUnit y 1 hy1).val * (CanonicalRV.encodedRv (y 0 / y 1))⁻¹ := by
  show (CanonicalRV.encodedRv (y 0))⁻¹ = (CanonicalRV.encodedRv (y 1))⁻¹ * (CanonicalRV.encodedRv (y 0 / y 1))⁻¹
  have hb : CanonicalRV.encodedRv (y 1) ≠ 0 := (RVOperations.rv_ne_zero _).mpr hy1
  rw [encodedRv_div' _ _ hy1, mul_inv, inv_inv, ← mul_assoc, mul_comm (CanonicalRV.encodedRv (y 1))⁻¹,
    mul_assoc, inv_mul_cancel₀ hb, mul_one]

theorem row_rF2 (y : Fin (2+1) → VFType (M := M)) (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    S.rowValue S.rF2 y = if val (y 0 / y 1) = 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1 then
      ptCl (S.extendVF y) (S.rvInvUnit y 0 hy0) else 0 := by
  have hyX : y ∈ (S.nzVFSet ({1} : Finset (Fin (2+1)))).set.carrier := by
    rw [mem_nzVFSet]; intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi; exact hy1
  have hinv := S.polyU_inv ⟨y, hyX⟩
  have hq : y 0 / y 1 ≠ 0 := div_ne_zero hy0 hy1
  refine S.rowValue_jacPure_native_cond S.polyU.bij _ _ _ _ S.rK1_supp ⟨y, hyX⟩ _ _
    (CanonicalRV.encodedRv (y 0 / y 1))⁻¹ (fun s => ?_) ?_
  · set p := (S.polyU.bij.map.inverse S.polyU.bij.bijective ⟨y, hyX⟩).val with hpdef
    have hp0 : p 0 = y 0 / y 1 := congrFun hinv 0
    have hp1 : p 1 = y 1 := congrFun hinv 1
    have hp2 : p 2 = y 2 := congrFun hinv 2
    have hp0' : p 0 ≠ 0 := by rw [hp0]; exact hq
    show (s 0 = 1 ∧ s 1 = tauFun p ∧ val (p 0) = 1 ∧ p 1 ≠ 0 ∧ val (p 1) < 1 ∧ val (p 2) < 1) ↔ _
    rw [tauFun_of_ne p hp0', hp0, hp1, hp2]
    exact ⟨fun ⟨a, b, c, _, d⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, hy1, d⟩⟩
  · rw [S.jacUnit_polyU ⟨y, hyX⟩ hy1]
    exact S.jac_tau_eq y hy0 hy1

theorem row_rF3 (y : Fin (2+1) → VFType (M := M)) (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    S.rowValue S.rF3 y = if val (y 0 / y 1) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1 then
      ptCl (S.extendVF y) (S.rvInvUnit y 0 hy0) else 0 := by
  have hyX : y ∈ (S.nzVFSet ({1} : Finset (Fin (2+1)))).set.carrier := by
    rw [mem_nzVFSet]; intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi; exact hy1
  have hinv := S.polyU_inv ⟨y, hyX⟩
  have hq : y 0 / y 1 ≠ 0 := div_ne_zero hy0 hy1
  refine S.rowValue_jacPure_native_cond S.polyU.bij _ _ _ _ S.rK2_supp ⟨y, hyX⟩ _ _
    (CanonicalRV.encodedRv (y 0 / y 1))⁻¹ (fun s => ?_) ?_
  · set p := (S.polyU.bij.map.inverse S.polyU.bij.bijective ⟨y, hyX⟩).val with hpdef
    have hp0 : p 0 = y 0 / y 1 := congrFun hinv 0
    have hp1 : p 1 = y 1 := congrFun hinv 1
    have hp2 : p 2 = y 2 := congrFun hinv 2
    have hp0' : p 0 ≠ 0 := by rw [hp0]; exact hq
    show (s 0 = 1 ∧ s 1 = tauFun p ∧ val (p 0) < 1 ∧ p 1 ≠ 0 ∧ val (p 1) < 1 ∧ val (p 2) < 1) ↔ _
    rw [tauFun_of_ne p hp0', hp0, hp1, hp2]
    exact ⟨fun ⟨a, b, c, _, d⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, hy1, d⟩⟩
  · rw [S.jacUnit_polyU ⟨y, hyX⟩ hy1]
    exact S.jac_tau_eq y hy0 hy1

/-! ### The generic row identity -/

theorem val_div_eq_one_iff {a b : VFType (M := M)} (hb : b ≠ 0) : val (a / b) = 1 ↔ val a = val b := by
  rw [map_div₀]
  exact div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hb)

theorem rows_main (y : Fin (2+1) → VFType (M := M))
    (hy : AlgebraicIndependent (vfParameterField S.base.real) y) :
    S.rowValue S.rF0 y = S.rowValue ((S.rF1.add S.C S.Ξ S.hΞ S.rF2).add S.C S.Ξ S.hΞ S.rF3) y := by
  have hy0 : y 0 ≠ 0 := hy.ne_zero 0
  have hy1 : y 1 ≠ 0 := hy.ne_zero 1
  rw [rowValue_add, rowValue_add, S.row_rF0 y hy0, S.row_rF1 y hy0, S.row_rF2 y hy0 hy1,
    S.row_rF3 y hy0 hy1]
  by_cases hR : val (y 0) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1
  · obtain ⟨h0, h1, h2⟩ := hR
    have hR' : val (y 0) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1 := ⟨h0, h1, h2⟩
    rcases lt_trichotomy (val (y 1)) (val (y 0)) with h | h | h
    · have c1 : val (y 0) < 1 ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1 :=
        ⟨h0, (val_div_lt_one_iff hy0).mpr h, h2⟩
      have c2 : ¬ (val (y 0 / y 1) = 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1) := fun hc =>
        absurd ((val_div_eq_one_iff hy1).mp hc.1) (ne_of_gt h)
      have c3 : ¬ (val (y 0 / y 1) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1) := fun hc =>
        absurd ((val_div_lt_one_iff hy1).mp hc.1) (not_lt.mpr (le_of_lt h))
      simp only [if_pos hR', if_pos c1, if_neg c2, if_neg c3, add_zero]
    · have c1 : ¬ (val (y 0) < 1 ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1) := fun hc =>
        absurd ((val_div_lt_one_iff hy0).mp hc.2.1) (not_lt.mpr (le_of_eq h.symm))
      have c2 : val (y 0 / y 1) = 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1 :=
        ⟨(val_div_eq_one_iff hy1).mpr h.symm, h1, h2⟩
      have c3 : ¬ (val (y 0 / y 1) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1) := fun hc =>
        absurd ((val_div_lt_one_iff hy1).mp hc.1) (not_lt.mpr (le_of_eq h))
      simp only [if_pos hR', if_neg c1, if_pos c2, if_neg c3, add_zero, zero_add]
    · have c1 : ¬ (val (y 0) < 1 ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1) := fun hc =>
        absurd ((val_div_lt_one_iff hy0).mp hc.2.1) (not_lt.mpr (le_of_lt h))
      have c2 : ¬ (val (y 0 / y 1) = 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1) := fun hc =>
        absurd ((val_div_eq_one_iff hy1).mp hc.1) (ne_of_lt h)
      have c3 : val (y 0 / y 1) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1 :=
        ⟨(val_div_lt_one_iff hy1).mpr h, h1, h2⟩
      simp only [if_pos hR', if_neg c1, if_neg c2, if_pos c3, zero_add]
  · have c1 : ¬ (val (y 0) < 1 ∧ val (y 1 / y 0) < 1 ∧ val (y 2) < 1) := fun hc =>
      hR ⟨hc.1, lt_trans ((val_div_lt_one_iff hy0).mp hc.2.1) hc.1, hc.2.2⟩
    have c2 : ¬ (val (y 0 / y 1) = 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1) := fun hc =>
      hR ⟨((val_div_eq_one_iff hy1).mp hc.1) ▸ hc.2.1, hc.2.1, hc.2.2⟩
    have c3 : ¬ (val (y 0 / y 1) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1) := fun hc =>
      hR ⟨lt_trans ((val_div_lt_one_iff hy1).mp hc.1) hc.2.1, hc.2.1, hc.2.2⟩
    simp only [if_neg hR, if_neg c1, if_neg c2, if_neg c3, add_zero]

/-! ### Comparisons with product lifts -/

theorem rows_G_R (y : Fin (2+1) → VFType (M := M))
    (hy : AlgebraicIndependent (vfParameterField S.base.real) y) :
    S.rowValue S.rG y = S.rowValue (S.tri S.coneD S.coneD S.coneD).rep y := by
  rw [S.row_rG y (hy.ne_zero 0), S.rowValue_tri1 _ _ _ (one_value_eq _) (one_value_eq _) (one_value_eq _)]
  by_cases hc : val (y 0) < 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1
  · have hd : tupleRV y ∈ (S.tri S.coneD S.coneD S.coneD).obj.val.underlying.obj.domain.carrier :=
      ((S.tri S.coneD S.coneD S.coneD).mem_dom _).mpr
        ⟨(S.mem_coneD_rv _).mpr hc.1, (S.mem_coneD_rv _).mpr hc.2.1, (S.mem_coneD_rv _).mpr hc.2.2⟩
    rw [if_pos hc, if_pos hd]
  · have hd : tupleRV y ∉ (S.tri S.coneD S.coneD S.coneD).obj.val.underlying.obj.domain.carrier := fun hd => by
      obtain ⟨g₁, g₂, g₃⟩ := ((S.tri S.coneD S.coneD S.coneD).mem_dom _).mp hd
      exact hc ⟨(S.mem_coneD_rv _).mp g₁, (S.mem_coneD_rv _).mp g₂, (S.mem_coneD_rv _).mp g₃⟩
    rw [if_neg hc, if_neg hd]

theorem rows_Gu_R (y : Fin (2+1) → VFType (M := M)) :
    S.rowValue S.rGu y = S.rowValue (S.tri S.unitsD S.coneD S.coneD).rep y := by
  rw [S.row_rGu y, S.rowValue_tri1 _ _ _ (one_value_eq _) (one_value_eq _) (one_value_eq _)]
  by_cases hc : val (y 0) = 1 ∧ val (y 1) < 1 ∧ val (y 2) < 1
  · have hd : tupleRV y ∈ (S.tri S.unitsD S.coneD S.coneD).obj.val.underlying.obj.domain.carrier :=
      ((S.tri S.unitsD S.coneD S.coneD).mem_dom _).mpr
        ⟨(S.mem_unitsD_rv _).mpr hc.1, (S.mem_coneD_rv _).mpr hc.2.1, (S.mem_coneD_rv _).mpr hc.2.2⟩
    rw [if_pos hc, if_pos hd]
  · have hd : tupleRV y ∉ (S.tri S.unitsD S.coneD S.coneD).obj.val.underlying.obj.domain.carrier := fun hd => by
      obtain ⟨g₁, g₂, g₃⟩ := ((S.tri S.unitsD S.coneD S.coneD).mem_dom _).mp hd
      exact hc ⟨(S.mem_unitsD_rv _).mp g₁, (S.mem_coneD_rv _).mp g₂, (S.mem_coneD_rv _).mp g₃⟩
    rw [if_neg hc, if_neg hd]

theorem rows_K1_E (y : Fin (2+1) → VFType (M := M))
    (hy : AlgebraicIndependent (vfParameterField S.base.real) y) :
    S.rowValue S.rK1 y = S.rowValue S.rE y := by
  have hy0 : y 0 ≠ 0 := hy.ne_zero 0
  rw [S.row_rK1 y hy0 (hy.ne_zero 1), S.row_rE y hy0]
  by_cases h0 : val (y 0) = 1
  · have he : val (y 1 / y 0) = val (y 1) := by rw [map_div₀, h0, div_one]
    simp only [h0, he, true_and]
  · simp only [h0, false_and, if_false]

theorem rows_K2_F0 (y : Fin (2+1) → VFType (M := M))
    (hy : AlgebraicIndependent (vfParameterField S.base.real) y) :
    S.rowValue S.rK2 y = S.rowValue S.rF0 y := by
  rw [S.row_rK2 y (hy.ne_zero 0) (hy.ne_zero 1), S.row_rF0 y (hy.ne_zero 0)]

/-! ### The class identity and `normalize c₀ = 0` -/

/-- The appended integral of a representative. -/
abbrev aI {k : ℕ} (F : S.Rep 2 k) := F.appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated

/-- The type of appended integrals of degree-`1` representatives on `VF³`. -/
abbrev AICls := GammaVolumeBlowupClasses S.hc S.codeContext S.base (appendVolumeDegree (2+1) 0)

/-- The target class `[pt ⊗ V₁ ⊗ V₂ ⊗ V₃]` of a product lift, as an appended-integral class. -/
abbrev tgt (V₁ V₂ V₃ : S.DegOne) : S.AICls :=
  gammaVolumeBlowupClass S.hc S.codeContext S.base (S.tri V₁ V₂ V₃).target

/-- **`∫ F₀ = [pt ⊗ 𝔐³] + [pt ⊗ 𝒰 ⊗ 𝔐²] + ∫ F₀`** in `𝐊₊ RV`. -/
theorem appended_main :
    (S.aI S.rF0 : S.AICls) = S.tgt S.coneD S.coneD S.coneD + S.tgt S.unitsD S.coneD S.coneD + S.aI S.rF0 := by
  have h1 := S.appendedIntegral_eq_of_rows S.rF0 _ S.rows_main
  rw [GammaFun.presentation_appended_integral_add S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1,
    GammaFun.presentation_appended_integral_add S.hc S.C S.Ξ S.hΞ S.generated S.γ S.hγ S.hγ1] at h1
  have hF1 : S.rF1.appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated = S.tgt S.coneD S.coneD S.coneD := by
    rw [rF1, S.appendedIntegral_jacPure, S.appendedIntegral_eq_of_rows _ _ S.rows_G_R]
    exact S.appendedIntegral_eq_of_lift_iso _ _ (S.tri S.coneD S.coneD S.coneD).iso
      (S.tri S.coneD S.coneD S.coneD).iso_gamma
  have hF2 : S.rF2.appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated = S.tgt S.unitsD S.coneD S.coneD := by
    rw [rF2, S.appendedIntegral_jacPure, S.appendedIntegral_eq_of_rows _ _ S.rows_K1_E, rE,
      S.appendedIntegral_jacPure, S.appendedIntegral_eq_of_rows _ _ (fun y _ => S.rows_Gu_R y)]
    exact S.appendedIntegral_eq_of_lift_iso _ _ (S.tri S.unitsD S.coneD S.coneD).iso
      (S.tri S.unitsD S.coneD S.coneD).iso_gamma
  have hF3 : S.rF3.appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated =
      S.rF0.appendedIntegral S.hc S.C S.Ξ S.hΞ S.generated := by
    rw [rF3, S.appendedIntegral_jacPure, S.appendedIntegral_eq_of_rows _ _ S.rows_K2_F0]
  rw [hF1, hF2, hF3] at h1
  exact h1

/-- The normalization of a class of degree `d`. -/
abbrev nC (d : ℕ) (c : S.RVClasses d) : S.NormalizedRing := S.normalize (DirectSum.of S.RVClasses d c)

theorem nC_prod {p q : ℕ} (U : GammaVolumeObjects S.base S.codes p) (W : GammaVolumeObjects S.base S.codes q) :
    S.nC (((p+1)+q)+1) (gammaVolumeBlowupClass S.hc S.codeContext S.base (U.prod S.hc W)) =
      S.nC (p+1) (gammaVolumeBlowupClass S.hc S.codeContext S.base U) *
        S.nC (q+1) (gammaVolumeBlowupClass S.hc S.codeContext S.base W) := by
  rw [nC, nC, nC, ← map_mul, DirectSum.of_mul_of]
  exact congrArg (fun c => S.normalize (DirectSum.of S.RVClasses ((p+1)+(q+1)) c))
    (HK.gammaNamedRVMul_class S.hc S.C S.Ξ S.hΞ
      (⟨U.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr U.property⟩ : S.RVObjects (p+1))
      (⟨W.val, (HK.RVVolumeObject.Gamma.positive_iff _).mpr W.property⟩ : S.RVObjects (q+1))).symm

theorem nC_target (V₁ V₂ V₃ : S.DegOne) :
    S.nC (((0+1)+2)+1) (gammaVolumeBlowupClass S.hc S.codeContext S.base (S.tri V₁ V₂ V₃).target) =
      S.normalize S.point *
        (S.nC (0+1) (gammaVolumeBlowupClass S.hc S.codeContext S.base V₁.obj) *
          S.nC (0+1) (gammaVolumeBlowupClass S.hc S.codeContext S.base V₂.obj) *
          S.nC (0+1) (gammaVolumeBlowupClass S.hc S.codeContext S.base V₃.obj)) := by
  refine (S.nC_prod S.pointCoef (S.tri V₁ V₂ V₃).obj).trans ?_
  congr 1
  exact (S.nC_prod (V₁.obj.prod S.hc V₂.obj) V₃.obj).trans (congrArg (· * _) (S.nC_prod V₁.obj V₂.obj))

/-- **`normalize 𝐚₀ = -1`.** -/
theorem normalize_a0_eq : S.normalize S.a0 = -1 := by
  have h := congrArg (S.nC (appendVolumeDegree (2+1) 0 + 1)) S.appended_main
  simp only [nC, map_add] at h
  have hX : S.nC (appendVolumeDegree (2+1) 0 + 1) (S.tgt S.coneD S.coneD S.coneD) = 1 := by
    refine (S.nC_target S.coneD S.coneD S.coneD).trans ?_
    show S.normalize S.point * (S.normalize S.o0 * S.normalize S.o0 * S.normalize S.o0) = 1
    rw [S.normalize_point, S.normalize_o0]
    ring
  have hY : S.nC (appendVolumeDegree (2+1) 0 + 1) (S.tgt S.unitsD S.coneD S.coneD) = S.normalize S.a0 := by
    refine (S.nC_target S.unitsD S.coneD S.coneD).trans ?_
    show S.normalize S.point * (S.normalize S.a0 * S.normalize S.o0 * S.normalize S.o0) = S.normalize S.a0
    rw [S.normalize_point, S.normalize_o0]
    ring
  simp only [nC] at hX hY
  rw [hX, hY] at h
  linear_combination -h

/-- **`normalize 𝐜₀ = 0`** in the normalized ring. -/
theorem normalize_c0_eq_zero : S.normalize S.c0 = 0 := by
  rw [Setting.c0, map_add, S.normalize_o0, S.normalize_a0_eq]
  ring

/-- `normalize 𝐨₀ · normalize 𝐜₀ = 0`. -/
theorem normalize_o0_mul_c0 : S.normalize S.o0 * S.normalize S.c0 = 0 := by
  rw [S.normalize_c0_eq_zero, mul_zero]

end Setting

end FourierSection2
