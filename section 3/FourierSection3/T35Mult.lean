import FourierSection3.LinearCoV
import FourierSection3.PolydiscVolumes

/-!
# Theorem 3.5: `ρ` is multiplicative

Over `S⟨d⟩` both `ρ(p ⋆ p')(d)` and `(ρ(p) ⋆ ρ(p'))(d)` are `𝐪³` times an integral over `VF³`:
of `K₁(u₀, u₁, y) = p(u₀, u₁) p'(y - u₀, d - y - u₁)`, resp. of
`K₂(a, c, x) = p(a, x - a) p'(c, d - x - c)`. Since `K₂ = K₁ ∘ ψ` with `ψ(a, c, x) = (a, x - a, a + c)`
(an involution of determinant `-1`), the two integrals agree (`integral_K₂_eq`, `LinearCoV`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Pulling back twice is pulling back along the composite. -/
theorem pull_pull_eq {T : Setting M} {k m n : ℕ} (f : T.Fn n) (θ : T.VFPointMap m n)
    (ψ : T.VFPointMap k m) (η : T.VFPointMap k n) (h : ∀ z, θ.toFun (ψ.toFun z) = η.toFun z) :
    (f.pull θ).pull ψ = f.pull η :=
  Fn.ext fun z => (Fn.value_pull ψ _ z).trans ((congrArg _ (Fn.value_pull θ f _)).trans
    ((krcExt_comp _ _ _).trans ((krcExt_value_congr T f (h z) _ _).trans (Fn.value_pull η f z).symm)))

variable (T : Setting M) (d0 : VFType (M := M)) (hd0 : d0.val ∈ T.base.real)

/-- `(u₀, u₁, y) ↦ (u₀, u₁)`. -/
def th1PM : T.VFPointMap 2 1 := tmPointMap T ![VTm.proj 0, VTm.proj 1] (fun i => by fin_cases i <;> exact trivial)

/-- `(u₀, u₁, y) ↦ (y - u₀, d - y - u₁)`. -/
def th2PM : T.VFPointMap 2 1 :=
  tmPointMap T ![VTm.sub (VTm.proj 2) (VTm.proj 0), VTm.sub (VTm.sub (VTm.const d0) (VTm.proj 2)) (VTm.proj 1)]
    (fun i => by fin_cases i; exacts [⟨trivial, trivial⟩, ⟨⟨hd0, trivial⟩, trivial⟩])

/-- `(a, c, x) ↦ (a, x - a)`. -/
def et1PM : T.VFPointMap 2 1 :=
  tmPointMap T ![VTm.proj 0, VTm.sub (VTm.proj 2) (VTm.proj 0)]
    (fun i => by fin_cases i; exacts [trivial, ⟨trivial, trivial⟩])

/-- `(a, c, x) ↦ (c, d - x - c)`. -/
def et2PM : T.VFPointMap 2 1 :=
  tmPointMap T ![VTm.proj 1, VTm.sub (VTm.sub (VTm.const d0) (VTm.proj 2)) (VTm.proj 1)]
    (fun i => by fin_cases i; exacts [trivial, ⟨⟨hd0, trivial⟩, trivial⟩])

/-- The terms of `ψ(z) = (z₀, z₂ - z₀, z₀ + z₁)`. -/
def psiTm : Fin 3 → VTm M 3 :=
  ![VTm.proj 0, VTm.sub (VTm.proj 2) (VTm.proj 0), VTm.sub (VTm.proj 0) (VTm.sub (VTm.const 0) (VTm.proj 1))]

theorem psiTm_base : ∀ i, (psiTm (M := M) i).Base T.base.real := fun i => by
  fin_cases i
  exacts [trivial, ⟨trivial, trivial⟩, ⟨trivial, zero_mem_base T, trivial⟩]

/-- The matrix of `ψ`. -/
def psiMat : Matrix (Fin 3) (Fin 3) (VFType (M := M)) := !![1, 0, 0; -1, 0, 1; 1, 1, 0]

theorem psiTm_eval (z : Fin 3 → VFType (M := M)) (i : Fin 3) :
    (psiTm i).eval z = (Matrix.mulVecLin psiMat) z i := by
  fin_cases i <;>
    simp [psiTm, psiMat, VTm.eval, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> abel

theorem psiTm_inv (z : Fin 3 → VFType (M := M)) (i : Fin 3) :
    (psiTm i).eval (fun j => (psiTm j).eval z) = z i := by
  fin_cases i <;> simp [psiTm, VTm.eval]

theorem psiMat_det_value :
    Values.vrv (CanonicalRV.encodedRv (LinearMap.toMatrix' (Matrix.mulVecLin (psiMat (M := M)))).det) = 1 := by
  rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  have hdet : (psiMat (M := M)).det = -1 := by
    simp [psiMat, Matrix.det_fin_three]
  rw [hdet]
  exact (SpecialTransformations.Section9.vfValue_neg (1 : VFType (M := M))).trans Values.vf_value_one

/-- **`ψ` as a linear change of variables** over `T`. -/
def psiLin : LinTm T 2 where
  tm := psiTm
  tm' := psiTm
  base := psiTm_base T
  base' := psiTm_base T
  L := Matrix.mulVecLin psiMat
  eval := psiTm_eval
  inv := psiTm_inv
  inv' := psiTm_inv
  det := psiMat_det_value

variable (p p' : T.Fn 1)

/-- `K₁(u₀, u₁, y) = p(u₀, u₁) p'(y - u₀, d - y - u₁)`. -/
def K1Fn : T.Fn 2 := p.pull (th1PM T) * p'.pull (th2PM T d0 hd0)

/-- `K₂(a, c, x) = p(a, x - a) p'(c, d - x - c)`. -/
def K2Fn : T.Fn 2 := p.pull (et1PM T) * p'.pull (et2PM T d0 hd0)

theorem K2_eq_pull : K2Fn T d0 hd0 p p' = (K1Fn T d0 hd0 p p').pull ((psiLin T).invPM T) := by
  rw [K1Fn, K2Fn, Fn.pull_mul]
  congr 1
  · refine (pull_pull_eq p _ _ _ (fun z => ?_)).symm
    funext i
    fin_cases i <;> rfl
  · refine (pull_pull_eq p' _ _ _ (fun z => ?_)).symm
    funext i
    fin_cases i
    · show (z 0 - (0 - z 1)) - z 0 = z 1
      abel
    · show (d0 - (z 0 - (0 - z 1))) - (z 2 - z 0) = (d0 - z 2) - z 1
      abel

/-- **`∫ K₂ = ∫ K₁`.** -/
theorem integral_K2_eq : (K2Fn T d0 hd0 p p').integral = (K1Fn T d0 hd0 p p').integral := by
  rw [K2_eq_pull, integral_pull_lin]

/-! ### The integrand of `ρ(conv p p')` -/

theorem krcExt_mul2 {U V S1 S2 : Setting M} (E : U.Le V) (P1 : S1.Le U) (P2 : S2.Le U)
    (Q1 : S1.Le V) (Q2 : S2.Le V) (x1 : S1.KRC) (x2 : S2.KRC) :
    krcExt E (krcExt P1 x1 * krcExt P2 x2) = krcExt Q1 x1 * krcExt Q2 x2 := by
  rw [map_mul, krcExt_comp, krcExt_comp]

variable {S : Setting M}

theorem baseChange_pull_value {T U : Setting M} (h : S.Le T) {m n : ℕ} (f : S.Fn n) (θ : T.VFPointMap m n)
    (z : Fin (m+1) → VFType (M := M)) (E : (T.extendVF z).Le U) (Q : (S.extendVF (θ.toFun z)).Le U) :
    krcExt E (((baseChangeFn h f).pull θ).value z) = krcExt Q (f.value (θ.toFun z)) := by
  rw [Fn.value_pull, krcExt_comp, value_baseChangeFn, krcExt_comp]

/-- **The integrand of `ρ(conv p p')(d)`** is the head integral of `K₁` over `S⟨d⟩`. -/
theorem fibre_rho_conv (p p' : S.Fn 1) (d : Fin (0+1) → VFType (M := M)) :
    ((Fn.conv p p').pull (sigmaPM S)).fibre d =
      Fn.headIntegralIter (p := 0) 2 (K1Fn (S.extendVF d) (d 0) (S.extendVF_contains d 0)
        (baseChangeFn (S.le_extendVF d) p) (baseChangeFn (S.le_extendVF d) p')) := by
  apply Fn.ext
  intro y
  let T := S.extendVF d
  let K1 := K1Fn T (d 0) (S.extendVF_contains d 0) (baseChangeFn (S.le_extendVF d) p)
    (baseChangeFn (S.le_extendVF d) p')
  let CI := Fn.convIntegrand p p'
  let z : Fin (1+1) → VFType (M := M) := Fin.cons (y 0) d
  have E0 : (S.extendVF z).Le (T.extendVF y) := le_of_eq' (S.extendVF_cons d y).symm
  let a := (sigmaPM S).toFun z
  have H : (S.extendVF a).Le (T.extendVF y) := Le.trans' ((sigmaPM S).le z) E0
  have hSU : S.Le (T.extendVF y) := Le.trans' (S.le_extendVF d) (T.le_extendVF y)
  have hya : ∀ i, (a i).val ∈ (T.extendVF y).base.real := fun i => H.real (S.extendVF_contains a i)
  have L6 : baseChangeFn H (fixTail S (P := 1) (j := 1) CI a) = fixTail T (P := 0) (j := 1) K1 y := by
    apply Fn.ext
    intro w
    let Wa := appendPt (appendArity 1 1) w a
    let Wy := appendPt (appendArity 0 1) w y
    have hw : ∀ i, (w i).val ∈ ((T.extendVF y).extendVF w).base.real := (T.extendVF y).extendVF_contains w
    have hSW : S.Le ((T.extendVF y).extendVF w) := Le.trans' hSU ((T.extendVF y).le_extendVF w)
    have h1 : (S.extendVF Wa).Le ((S.extendVF a).extendVF w) :=
      appendPt_le (Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF w)) _ w a
        ((S.extendVF a).extendVF_contains w) (fun i => ((S.extendVF a).le_extendVF w).real (S.extendVF_contains a i))
    have h2 : (T.extendVF Wy).Le ((T.extendVF y).extendVF w) :=
      appendPt_le (Le.trans' (T.le_extendVF y) ((T.extendVF y).le_extendVF w)) _ w y hw
        (fun i => ((T.extendVF y).le_extendVF w).real ((T.extendVF_contains y i)))
    have hA : (S.projFirst 1).toFun Wa = (th1PM T).toFun Wy := by
      funext i; fin_cases i <;> rfl
    have hB : (S.diffMap 1).toFun Wa = (th2PM T (d 0) (S.extendVF_contains d 0)).toFun Wy := by
      funext i; fin_cases i <;> rfl
    have QA : (S.extendVF ((S.projFirst 1).toFun Wa)).Le ((T.extendVF y).extendVF w) :=
      le_extendVF_of_le hSW _ (fun i => by
        rw [hA]; fin_cases i
        · exact hw 0
        · exact hw 1)
    have QB : (S.extendVF ((S.diffMap 1).toFun Wa)).Le ((T.extendVF y).extendVF w) :=
      le_extendVF_of_le hSW _ (fun i => by
        fin_cases i
        · show (a 0 - w 0).val ∈ _
          exact sub_mem_base _ (((T.extendVF y).le_extendVF w).real (hya 0)) (hw 0)
        · show (a 1 - w 1).val ∈ _
          exact sub_mem_base _ (((T.extendVF y).le_extendVF w).real (hya 1)) (hw 1))
    have QA' : (S.extendVF ((th1PM T).toFun Wy)).Le ((T.extendVF y).extendVF w) := by
      rw [← hA]; exact QA
    have QB' : (S.extendVF ((th2PM T (d 0) (S.extendVF_contains d 0)).toFun Wy)).Le
        ((T.extendVF y).extendVF w) := by
      rw [← hB]; exact QB
    calc (baseChangeFn H (fixTail S (P := 1) (j := 1) CI a)).value w
        = krcExt (extendVF_mono H w) ((fixTail S (P := 1) (j := 1) CI a).value w) := value_baseChangeFn _ _ _
      _ = krcExt (extendVF_mono H w) (krcExt h1 (CI.value Wa)) := congrArg _ (fixTail_value (P := 1) (j := 1) CI a w h1)
      _ = krcExt (Le.trans' h1 (extendVF_mono H w)) (CI.value Wa) := krcExt_comp _ _ _
      _ = krcExt QA (p.value ((S.projFirst 1).toFun Wa)) * krcExt QB (p'.value ((S.diffMap 1).toFun Wa)) :=
          (congrArg (krcExt (Le.trans' h1 (extendVF_mono H w))) (Fn.value_convIntegrand p p' Wa)).trans
            (krcExt_mul2 (Le.trans' h1 (extendVF_mono H w)) ((S.projFirst 1).le Wa) ((S.diffMap 1).le Wa) QA QB _ _)
      _ = krcExt h2 ((((baseChangeFn (S.le_extendVF d) p).pull (th1PM T)).value Wy) *
            (((baseChangeFn (S.le_extendVF d) p').pull (th2PM T (d 0) (S.extendVF_contains d 0))).value Wy)) :=
          (congrArg₂ (· * ·)
            ((krcExt_value_congr S p hA QA QA').trans
              (baseChange_pull_value (S.le_extendVF d) p (th1PM T) Wy h2 QA').symm)
            ((krcExt_value_congr S p' hB QB QB').trans
              (baseChange_pull_value (S.le_extendVF d) p' _ Wy h2 QB').symm)).trans (map_mul _ _ _).symm
      _ = krcExt h2 (K1.value Wy) := congrArg _ (Fn.value_mul _ _ Wy).symm
      _ = (fixTail T (P := 0) (j := 1) K1 y).value w := (fixTail_value (P := 0) (j := 1) K1 y w h2).symm
  calc (((Fn.conv p p').pull (sigmaPM S)).fibre d).value y
      = krcExt E0 (((Fn.conv p p').pull (sigmaPM S)).value z) := fibre_value_eq_krcExt _ d y
    _ = krcExt E0 (krcExt ((sigmaPM S).le z) ((Fn.conv p p').value a)) :=
        congrArg _ (Fn.value_pull _ _ z)
    _ = krcExt H ((Fn.conv p p').value a) := krcExt_comp _ _ _
    _ = krcExt H ((fixTail S (P := 1) (j := 1) CI a).integral) :=
        congrArg _ (show (Fn.headIntegralIter (p := 1) 2 CI).value a = _ from headIntegralIter_value (P := 1) 1 CI a)
    _ = (baseChangeFn H (fixTail S (P := 1) (j := 1) CI a)).integral := (integral_baseChangeFn H _).symm
    _ = (fixTail T (P := 0) (j := 1) K1 y).integral := congrArg _ L6
    _ = (Fn.headIntegralIter (p := 0) 2 K1).value y := (headIntegralIter_value (P := 0) 1 K1 y).symm

/-! ### The integrand of `ρ(p) ⋆ ρ(p')` -/

/-- The integrand of `ρ(p)(x)` at `v`, base-changed anywhere. -/
theorem rho_integrand_value (p : S.Fn 1) (x v : Fin (0+1) → VFType (M := M)) {U : Setting M}
    (E : ((S.extendVF x).extendVF v).Le U)
    (Q : (S.extendVF ((sigmaPM S).toFun (Fin.cons (v 0) x))).Le U) :
    krcExt E (((p.pull (sigmaPM S)).fibre x).value v) =
      krcExt Q (p.value ((sigmaPM S).toFun (Fin.cons (v 0) x))) :=
  (congrArg (krcExt E) (fibre_value_eq_krcExt (p.pull (sigmaPM S)) x v)).trans
    ((krcExt_comp _ _ _).trans ((congrArg _ (Fn.value_pull _ _ _)).trans (krcExt_comp _ _ _)))

theorem rhoFn_value' (p : S.Fn 1) (x : Fin (0+1) → VFType (M := M)) :
    (rhoFn S p).value x = (S.extendVF x).q * ((p.pull (sigmaPM S)).fibre x).integral :=
  (rhoFn_value _ x).trans (congrArg₂ (· * ·) (krcExt_q _) (Fn.value_headIntegral _ x))

/-- **The integrand of `(ρ(p) ⋆ ρ(p'))(d)`** is `𝐪²` times the head integral of `K₂` over `S⟨d⟩`. -/
theorem fibre_conv_rho (p p' : S.Fn 1) (d : Fin (0+1) → VFType (M := M)) :
    (Fn.convIntegrand (rhoFn S p) (rhoFn S p')).fibre d =
      ((S.extendVF d).q * (S.extendVF d).q) •
        Fn.headIntegralIter (p := 0) 2 (K2Fn (S.extendVF d) (d 0) (S.extendVF_contains d 0)
          (baseChangeFn (S.le_extendVF d) p) (baseChangeFn (S.le_extendVF d) p')) := by
  apply Fn.ext
  intro x
  let T := S.extendVF d
  let U := T.extendVF x
  let K2 := K2Fn T (d 0) (S.extendVF_contains d 0) (baseChangeFn (S.le_extendVF d) p)
    (baseChangeFn (S.le_extendVF d) p')
  have hSU : S.Le U := Le.trans' (S.le_extendVF d) (T.le_extendVF x)
  have hdU : (d 0).val ∈ U.base.real := (T.le_extendVF x).real (S.extendVF_contains d 0)
  have hxU : (x 0).val ∈ U.base.real := T.extendVF_contains x 0
  let xd : Fin (0+1) → VFType (M := M) := fun _ => d 0 - x 0
  have Q1 : (S.extendVF x).Le U := le_extendVF_of_le hSU x (T.extendVF_contains x)
  have Q2 : (S.extendVF xd).Le U := le_extendVF_of_le hSU xd (fun _ => sub_mem_base _ hdU hxU)
  let g : U.Fn 0 := baseChangeFn Q1 ((p.pull (sigmaPM S)).fibre x)
  let h : U.Fn 0 := baseChangeFn Q2 ((p'.pull (sigmaPM S)).fibre xd)
  have hfix : fixTail T (P := 0) (j := 1) K2 x =
      g.pull (selPointMap U (headBlock 0 0)) * h.pull (selPointMap U (tailBlock 0 0)) := by
    apply Fn.ext
    intro w
    let Wx := appendPt (appendArity 0 1) w x
    have hw : ∀ i, (w i).val ∈ (U.extendVF w).base.real := U.extendVF_contains w
    have hSW : S.Le (U.extendVF w) := Le.trans' hSU (U.le_extendVF w)
    have hxW : (x 0).val ∈ (U.extendVF w).base.real := (U.le_extendVF w).real hxU
    have hdW : (d 0).val ∈ (U.extendVF w).base.real := (U.le_extendVF w).real hdU
    have h2 : (T.extendVF Wx).Le (U.extendVF w) :=
      appendPt_le (Le.trans' (T.le_extendVF x) (U.le_extendVF w)) _ w x hw (fun i => by
        rw [fin1_eq_zero i]; exact hxW)
    let w0 : Fin (0+1) → VFType (M := M) := w ∘ headBlock 0 0
    let w1 : Fin (0+1) → VFType (M := M) := w ∘ tailBlock 0 0
    have hA : (et1PM T).toFun Wx = (sigmaPM S).toFun (Fin.cons (w0 0) x) := by
      funext i; fin_cases i <;> rfl
    have hB : (et2PM T (d 0) (S.extendVF_contains d 0)).toFun Wx = (sigmaPM S).toFun (Fin.cons (w1 0) xd) := by
      funext i; fin_cases i <;> rfl
    have QA : (S.extendVF ((et1PM T).toFun Wx)).Le (U.extendVF w) :=
      le_extendVF_of_le hSW _ (fun i => by
        fin_cases i
        · exact hw 0
        · show (x 0 - w 0).val ∈ _
          exact sub_mem_base _ hxW (hw 0))
    have QB : (S.extendVF ((et2PM T (d 0) (S.extendVF_contains d 0)).toFun Wx)).Le (U.extendVF w) :=
      le_extendVF_of_le hSW _ (fun i => by
        fin_cases i
        · exact hw 1
        · show ((d 0 - x 0) - w 1).val ∈ _
          exact sub_mem_base _ (sub_mem_base _ hdW hxW) (hw 1))
    have QA' : (S.extendVF ((sigmaPM S).toFun (Fin.cons (w0 0) x))).Le (U.extendVF w) := by
      rw [← hA]; exact QA
    have QB' : (S.extendVF ((sigmaPM S).toFun (Fin.cons (w1 0) xd))).Le (U.extendVF w) := by
      rw [← hB]; exact QB
    have Eg : ((S.extendVF x).extendVF w0).Le (U.extendVF w) :=
      Le.trans' (extendVF_mono Q1 w0) ((selPointMap U (headBlock 0 0)).le w)
    have Eh : ((S.extendVF xd).extendVF w1).Le (U.extendVF w) :=
      Le.trans' (extendVF_mono Q2 w1) ((selPointMap U (tailBlock 0 0)).le w)
    have vg : (g.pull (selPointMap U (headBlock 0 0))).value w =
        krcExt QA' (p.value ((sigmaPM S).toFun (Fin.cons (w0 0) x))) :=
      (Fn.value_pull _ _ w).trans ((congrArg _ (value_baseChangeFn _ _ _)).trans
        ((krcExt_comp _ _ _).trans (rho_integrand_value p x w0 Eg QA')))
    have vh : (h.pull (selPointMap U (tailBlock 0 0))).value w =
        krcExt QB' (p'.value ((sigmaPM S).toFun (Fin.cons (w1 0) xd))) :=
      (Fn.value_pull _ _ w).trans ((congrArg _ (value_baseChangeFn _ _ _)).trans
        ((krcExt_comp _ _ _).trans (rho_integrand_value p' xd w1 Eh QB')))
    calc (fixTail T (P := 0) (j := 1) K2 x).value w
        = krcExt h2 (K2.value Wx) := fixTail_value (P := 0) (j := 1) K2 x w h2
      _ = krcExt h2 ((((baseChangeFn (S.le_extendVF d) p).pull (et1PM T)).value Wx) *
            (((baseChangeFn (S.le_extendVF d) p').pull (et2PM T (d 0) (S.extendVF_contains d 0))).value Wx)) :=
          congrArg _ (Fn.value_mul _ _ Wx)
      _ = krcExt h2 (((baseChangeFn (S.le_extendVF d) p).pull (et1PM T)).value Wx) *
            krcExt h2 (((baseChangeFn (S.le_extendVF d) p').pull (et2PM T (d 0) (S.extendVF_contains d 0))).value Wx) :=
          map_mul _ _ _
      _ = krcExt QA' (p.value ((sigmaPM S).toFun (Fin.cons (w0 0) x))) *
            krcExt QB' (p'.value ((sigmaPM S).toFun (Fin.cons (w1 0) xd))) :=
          congrArg₂ (· * ·)
            ((baseChange_pull_value (S.le_extendVF d) p (et1PM T) Wx h2 QA).trans (krcExt_value_congr S p hA QA QA'))
            ((baseChange_pull_value (S.le_extendVF d) p' _ Wx h2 QB).trans (krcExt_value_congr S p' hB QB QB'))
      _ = _ := (congrArg₂ (· * ·) vg vh).symm.trans (Fn.value_mul _ _ w).symm
  have hint : (fixTail T (P := 0) (j := 1) K2 x).integral =
      krcExt Q1 ((p.pull (sigmaPM S)).fibre x).integral * krcExt Q2 ((p'.pull (sigmaPM S)).fibre xd).integral := by
    rw [hfix, integral_prod_blocks (P := 0) (j := 0) g h, integral_baseChangeFn, integral_baseChangeFn]
  have L := conv_fibre_value (rhoFn S p) (rhoFn S p') d x Q1 Q2
  calc ((Fn.convIntegrand (rhoFn S p) (rhoFn S p')).fibre d).value x
      = krcExt Q1 ((rhoFn S p).value x) * krcExt Q2 ((rhoFn S p').value xd) := L
    _ = krcExt Q1 ((S.extendVF x).q * ((p.pull (sigmaPM S)).fibre x).integral) *
          krcExt Q2 ((S.extendVF xd).q * ((p'.pull (sigmaPM S)).fibre xd).integral) :=
        congrArg₂ (· * ·) (congrArg _ (rhoFn_value' p x)) (congrArg _ (rhoFn_value' p' xd))
    _ = (U.q * krcExt Q1 ((p.pull (sigmaPM S)).fibre x).integral) *
          (U.q * krcExt Q2 ((p'.pull (sigmaPM S)).fibre xd).integral) :=
        congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg (· * _) (krcExt_q _)))
          ((map_mul _ _ _).trans (congrArg (· * _) (krcExt_q _)))
    _ = (U.q * U.q) * (fixTail T (P := 0) (j := 1) K2 x).integral :=
        (mul_mul_mul_comm _ _ _ _).trans (congrArg _ hint.symm)
    _ = T.toPoint x (T.q * T.q) * (Fn.headIntegralIter (p := 0) 2 K2).value x :=
        congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) (krcExt_q _) (krcExt_q _))).symm
          (headIntegralIter_value (P := 0) 1 K2 x).symm
    _ = _ := (Fn.value_smul _ _ x).symm

/-! ### Multiplicativity -/

/-- **`ρ(𝐪² (p * p')) = ρ(p) ⋆ ρ(p')`**: `ρ` carries the `𝐪²`-normalized convolution on
`VF²` to the normalized convolution `⋆` on `VF`. -/
theorem rhoFn_conv (p p' : S.Fn 1) :
    rhoFn S ((S.q * S.q) • Fn.conv p p') = mulOmegaFn S (rhoFn S p) (rhoFn S p') := by
  apply Fn.ext
  intro d
  let T := S.extendVF d
  let pd := baseChangeFn (S.le_extendVF d) p
  let p'd := baseChangeFn (S.le_extendVF d) p'
  have hK := integral_K2_eq T (d 0) (S.extendVF_contains d 0) pd p'd
  calc (rhoFn S ((S.q * S.q) • Fn.conv p p')).value d
      = S.toPoint d (S.q * S.q) * (rhoFn S (Fn.conv p p')).value d := by
        rw [rhoFn_smul]; exact Fn.value_smul _ _ d
    _ = (T.q * T.q) * (T.q * (((Fn.conv p p').pull (sigmaPM S)).fibre d).integral) :=
        congrArg₂ (· * ·) ((map_mul _ _ _).trans (congrArg₂ (· * ·) (krcExt_q _) (krcExt_q _)))
          (rhoFn_value' _ d)
    _ = (T.q * T.q) * (T.q * (K1Fn T (d 0) (S.extendVF_contains d 0) pd p'd).integral) :=
        congrArg (fun t => (T.q * T.q) * (T.q * t))
          ((congrArg Fn.integral (fibre_rho_conv p p' d)).trans (Fn.integral_headIntegralIter _ _))
    _ = T.q * (((T.q * T.q) • Fn.headIntegralIter (p := 0) 2
          (K2Fn T (d 0) (S.extendVF_contains d 0) pd p'd)).integral) := by
        rw [Fn.integral_smul, Fn.integral_headIntegralIter, hK]; ring
    _ = T.q * ((Fn.convIntegrand (rhoFn S p) (rhoFn S p')).fibre d).integral :=
        congrArg (fun t => T.q * Fn.integral t) (fibre_conv_rho p p' d).symm
    _ = S.toPoint d S.q * (Fn.conv (rhoFn S p) (rhoFn S p')).value d :=
        congrArg₂ (· * ·) (krcExt_q _).symm (Fn.value_conv _ _ d).symm
    _ = (mulOmegaFn S (rhoFn S p) (rhoFn S p')).value d := (Fn.value_smul _ _ d).symm

end FourierSection3
