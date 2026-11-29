import FourierSection2.PolynomialMaps

/-!
# Example 2.18: the volume of `K̂''`

`K̂'' = {(x, y, z) : x ∈ 𝔪 ∖ {0}, y ∈ 𝒰, z ∈ -y⁻¹ + x𝒪}` is not a product of lifts. Its `τ`-volume
is computed by two changes of variables by polynomial maps (`PolynomialMaps.lean`):

* `G(x, y, t) = (x, y, xyt)` on `{xy ≠ 0}`, Jacobian `xy`: it carries `(𝔪 ∖ 0) × 𝒰 × 𝒪` (form `1`)
  onto `L = {x ∈ 𝔪 ∖ 0, y ∈ 𝒰, v(s) ≥ v(x)}` with the form `rv(xy)⁻¹`;
* `F(x, y, z) = (x, y, yz + 1)` on `{y ≠ 0}`, Jacobian `y`: it carries `K̂''` onto `L`.

This replaces the paper's `φ(x, y, z) = (x, y, (z + y⁻¹)/x)`, whose inverse is not
polynomial; `φ = G⁻¹ ∘ F`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open MvPolynomial
open FourierSection2.Example218 (val)

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M)

/-- The elements of `VF(S)` form a subring of `VF`. -/
def baseSubring : Subring (VFType (M := M)) where
  carrier := {c | c.val ∈ S.base.real}
  zero_mem' := by
    have hcl : (closureBase S.base).real = S.base.real := by rw [S.closureBase_base]
    show (0 : VFType (M := M)).val ∈ S.base.real
    rw [← hcl]
    exact closureBase_real_fun_mem S.hc S.base Fn.vfZero (fun i => i.elim0) (fun i => i.elim0)
  one_mem' := by
    have hcl : (closureBase S.base).real = S.base.real := by rw [S.closureBase_base]
    show (1 : VFType (M := M)).val ∈ S.base.real
    rw [← hcl]
    exact closureBase_real_fun_mem S.hc S.base Fn.vfOne (fun i => i.elim0) (fun i => i.elim0)
  add_mem' := by
    intro a b ha hb
    have hcl : (closureBase S.base).real = S.base.real := by rw [S.closureBase_base]
    change a.val ∈ S.base.real at ha
    change b.val ∈ S.base.real at hb
    show (a + b).val ∈ S.base.real
    rw [← hcl] at ha hb ⊢
    exact closureBase_real_fun_mem S.hc S.base Fn.vfAdd ![a.val, b.val]
      (by intro i; fin_cases i; exacts [ha, hb])
  mul_mem' := by
    intro a b ha hb
    have hcl : (closureBase S.base).real = S.base.real := by rw [S.closureBase_base]
    change a.val ∈ S.base.real at ha
    change b.val ∈ S.base.real at hb
    show (a * b).val ∈ S.base.real
    rw [← hcl] at ha hb ⊢
    exact closureBase_real_fun_mem S.hc S.base Fn.vfMul ![a.val, b.val]
      (by intro i; fin_cases i; exacts [ha, hb])
  neg_mem' := by
    intro a ha
    have hcl : (closureBase S.base).real = S.base.real := by rw [S.closureBase_base]
    change a.val ∈ S.base.real at ha
    show (-a).val ∈ S.base.real
    rw [← hcl] at ha ⊢
    exact closureBase_real_fun_mem S.hc S.base Fn.vfNeg ![a.val] (by intro i; fin_cases i; exact ha)

theorem intCast_mem_base (z : ℤ) : ((z : VFType (M := M))).val ∈ S.base.real :=
  intCast_mem S.baseSubring z

/-- A polynomial with integer coefficients, over `VF`. -/
abbrev zpoly (p : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) (VFType (M := M)) :=
  MvPolynomial.map (Int.castRingHom (VFType (M := M))) p

theorem zpoly_coeff_mem (p : MvPolynomial (Fin 3) ℤ) (d : Fin 3 →₀ ℕ) :
    ((zpoly (M := M) p).coeff d).val ∈ S.base.real := by
  rw [MvPolynomial.coeff_map]
  exact S.intCast_mem_base _

/-- The integer polynomials of `G(x, y, t) = (x, y, xyt)`. -/
def gZ : Fin 3 → MvPolynomial (Fin 3) ℤ := ![X 0, X 1, X 0 * X 1 * X 2]

/-- The integer polynomials of `F(x, y, z) = (x, y, yz + 1)`. -/
def fZ : Fin 3 → MvPolynomial (Fin 3) ℤ := ![X 0, X 1, X 1 * X 2 + 1]

theorem eval_gZ (x : Fin 3 → VFType (M := M)) :
    (fun i => MvPolynomial.eval x (zpoly (gZ i))) = ![x 0, x 1, x 0 * x 1 * x 2] := by
  funext i; fin_cases i <;> simp [gZ, MvPolynomial.eval_map]

theorem eval_fZ (x : Fin 3 → VFType (M := M)) :
    (fun i => MvPolynomial.eval x (zpoly (fZ i))) = ![x 0, x 1, x 1 * x 2 + 1] := by
  funext i; fin_cases i
  · show MvPolynomial.eval x (MvPolynomial.map _ (X 0)) = x 0
    rw [MvPolynomial.map_X, MvPolynomial.eval_X]
  · show MvPolynomial.eval x (MvPolynomial.map _ (X 1)) = x 1
    rw [MvPolynomial.map_X, MvPolynomial.eval_X]
  · show MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (VFType (M := M)))
      ((X 1 * X 2 + 1 : MvPolynomial (Fin 3) ℤ))) = x 1 * x 2 + 1
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_one]

theorem vec3_ext {a b : Fin 3 → VFType (M := M)} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) :
    a = b := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- **`G(x, y, t) = (x, y, xyt)`** on `{xy ≠ 0}`. -/
def polyG : S.PolyMap ({0, 1} : Finset (Fin (2+1))) where
  P i := zpoly (gZ i)
  coeff i d := S.zpoly_coeff_mem _ d
  maps x hx i hi := by
    have h := congrFun (eval_gZ x) i
    rw [h]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hx 0 (by simp)
    · exact hx 1 (by simp)
  inj x x' hx hx' h := by
    rw [eval_gZ, eval_gZ] at h
    have h0 : x 0 = x' 0 := congrFun h 0
    have h1 : x 1 = x' 1 := congrFun h 1
    have h2 : x 0 * x 1 * x 2 = x' 0 * x' 1 * x' 2 := congrFun h 2
    have hx0 := hx 0 (by simp)
    have hx1 := hx 1 (by simp)
    refine vec3_ext h0 h1 ?_
    rw [← h0, ← h1] at h2
    exact mul_left_cancel₀ (mul_ne_zero hx0 hx1) h2
  surj y hy := by
    have hy0 := hy 0 (by simp)
    have hy1 := hy 1 (by simp)
    refine ⟨![y 0, y 1, y 2 / (y 0 * y 1)], ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hy0
      · exact hy1
    · rw [eval_gZ]
      refine vec3_ext rfl rfl ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp

/-- **`F(x, y, z) = (x, y, yz + 1)`** on `{y ≠ 0}`. -/
def polyF : S.PolyMap ({1} : Finset (Fin (2+1))) where
  P i := zpoly (fZ i)
  coeff i d := S.zpoly_coeff_mem _ d
  maps x hx i hi := by
    have h := congrFun (eval_fZ x) i
    rw [h]
    simp only [Finset.mem_singleton] at hi
    subst hi
    exact hx 1 (by simp)
  inj x x' hx hx' h := by
    rw [eval_fZ, eval_fZ] at h
    have h0 : x 0 = x' 0 := congrFun h 0
    have h1 : x 1 = x' 1 := congrFun h 1
    have h2 : x 1 * x 2 + 1 = x' 1 * x' 2 + 1 := congrFun h 2
    have hx1 := hx 1 (by simp)
    refine vec3_ext h0 h1 ?_
    rw [← h1] at h2
    exact mul_left_cancel₀ hx1 (add_right_cancel h2)
  surj y hy := by
    have hy1 := hy 1 (by simp)
    refine ⟨![y 0, y 1, (y 2 - 1) / y 1], ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      exact hy1
    · rw [eval_fZ]
      refine vec3_ext rfl rfl ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp
      ring

theorem polyG_eval (x : Fin 3 → VFType (M := M)) : S.polyG.eval x = ![x 0, x 1, x 0 * x 1 * x 2] :=
  eval_gZ x

theorem polyF_eval (x : Fin 3 → VFType (M := M)) : S.polyF.eval x = ![x 0, x 1, x 1 * x 2 + 1] :=
  eval_fZ x

/-- **The Jacobian of `G` is `xy`.** -/
theorem polyG_det (x : Fin 3 → VFType (M := M)) : (S.polyG.jacMatrix x).det = x 0 * x 1 := by
  rw [Matrix.det_fin_three]
  simp [PolyMap.jacMatrix, polyG, gZ, MvPolynomial.eval_map, MvPolynomial.pderiv_map,
    Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]

/-- **The Jacobian of `F` is `y`.** -/
theorem polyF_det (x : Fin 3 → VFType (M := M)) : (S.polyF.jacMatrix x).det = x 1 := by
  rw [Matrix.det_fin_three]
  simp [PolyMap.jacMatrix, polyF, fZ, MvPolynomial.eval_map, MvPolynomial.pderiv_map,
    Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]

/-! ### The function `1_{(𝔪 ∖ 0) × 𝒰 × 𝒪}` -/

/-- `RV^{>1} ∖ {0}`: its lift is `𝔪 ∖ {0}`. -/
def coneNzSet : SpecialTransformations.DefinableGeometry.DefSet
    (SpecialTransformations.Section4.rawRVSpace (M := M) 1) S.codes :=
  (positiveRV S.codes).sdiff (SpecialTransformations.Section4.zeroLabelsAt S.codes 0)

theorem coneNzSet_gamma : SpecialTransformations.Section5.GammaSetDefinable S.base
    {p : SpecialTransformations.Section5.Point (M := M) 0 1 | p.2 ∈ S.coneNzSet.carrier} := by
  have L := SpecialTransformations.Section5.gammaLogicInput S.base
  have h1 := (VolumeObjectGamma.degreeOneCone (B := S.base) S.hc S.codes).coordinates.domain
  have hN : SpecialTransformations.Section5.GammaSetDefinable S.base
      {p : SpecialTransformations.Section5.Point (M := M) 0 1 |
        p.2 ∈ @SpecialTransformations.DefinableGeometry.DefSet.carrier LRV M
          (@CanonicalStructure.normalize M _) _ S.base.real
          (@SpecialTransformations.Section4.zeroLabelsAt M (@CanonicalStructure.normalize M _)
            S.base.real 0 0)} := gamma_rv_set_of_real _
  have h2 : SpecialTransformations.Section5.GammaSetDefinable S.base
      {p : SpecialTransformations.Section5.Point (M := M) 0 1 |
        p.2 ∈ (SpecialTransformations.Section4.zeroLabelsAt S.codes 0).carrier} := by
    convert hN using 1
    ext p
    change ((p.2 0).val = @iRVZero M _) ↔ ((p.2 0).val = @iRVZero M (@CanonicalStructure.normalize M _))
    rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical S.hc]
  exact L.sdiff h1 h2

/-- The degree-one object `(RV^{>1} ∖ {0}, id, 1)`. -/
def coneNzD : S.DegOne := ⟨S.coneNzSet, VolumeForm.one _, VolumeObjectGamma.idObject S.hc _ S.coneNzSet_gamma⟩

theorem mem_coneNzSet_rv (a : VFType (M := M)) :
    ![CanonicalRV.encodedRv a] ∈ S.coneNzSet.carrier ↔ val a < 1 ∧ a ≠ 0 := by
  show (![CanonicalRV.encodedRv a] ∈ (positiveRV S.codes).carrier ∧
    ![CanonicalRV.encodedRv a] ∉ (SpecialTransformations.Section4.zeroLabelsAt S.codes 0).carrier) ↔ _
  rw [mem_positiveRV_rv]
  apply and_congr Iff.rfl
  show ¬ ((CanonicalRV.encodedRv a).val = iRVZero) ↔ _
  exact not_congr (CanonicalRV.encodedRv_zero_iff a)

/-- `1_{(𝔪 ∖ 0) × 𝒰 × 𝒪}`. -/
def gFn : S.Fn 2 := (S.tri S.coneNzD S.unitsD S.coneD).fn + (S.tri S.coneNzD S.unitsD S.unitsD).fn

/-- `1_{𝔪 × 𝒰 × 𝒪}`. -/
def gConeFn : S.Fn 2 := (S.tri S.coneD S.unitsD S.coneD).fn + (S.tri S.coneD S.unitsD S.unitsD).fn

theorem integral_gConeFn : S.gConeFn.integral = S.q - S.qInv := by
  rw [gConeFn, Fn.integral_add, integral_tri, integral_tri, krcOf_coneD, krcOf_unitsD]
  have h := S.q_mul_qInv
  linear_combination (S.q - S.qInv) * h

/-- **Lemma A for functions.** -/
theorem integral_eq_of_generic_fn {n : ℕ} (f g : S.Fn n)
    (h : ∀ x : Fin (n+1) → VFType (M := M), AlgebraicIndependent (vfParameterField S.base.real) x →
      f.value x = g.value x) : f.integral = g.integral := by
  induction f using Quotient.inductionOn with
  | h P => induction g using Quotient.inductionOn with
    | h Q => exact S.lemmaA_general P Q h

/-- The unit `1 ∈ RV(S⟨x⟩)^×`. -/
abbrev oneUnit {n : ℕ} (x : Fin (n+1) → VFType (M := M)) : (S.extendVF x).RVUnit := RVUnit.one _

theorem tri_value_one (V₁ V₂ V₃ : S.DegOne) (x : Fin (2+1) → VFType (M := M))
    (h₁ : ∀ u h, V₁.ω.value ⟨u, h⟩ = 1) (h₂ : ∀ u h, V₂.ω.value ⟨u, h⟩ = 1) (h₃ : ∀ u h, V₃.ω.value ⟨u, h⟩ = 1)
    (hA : SpecialTransformations.Section4.tupleRV x ∈ (S.tri V₁ V₂ V₃).obj.val.underlying.obj.domain.carrier) :
    (S.tri V₁ V₂ V₃).fn.value x = 1 := by
  rw [(S.tri V₁ V₂ V₃).value_fn_mem (S.oneUnit x) hA, rv0_one']
  obtain ⟨g₁, g₂, g₃⟩ := ((S.tri V₁ V₂ V₃).mem_dom _).mp hA
  rw [DegTriple.form_value _ _ g₁ g₂ g₃, h₁, h₂, h₃, mul_one, mul_one]
  rfl

open Classical in
/-- **The values of `g`**: `1` on `(𝔪 ∖ 0) × 𝒰 × 𝒪`, `0` elsewhere. -/
theorem gFn_value (x : Fin (2+1) → VFType (M := M)) :
    S.gFn.value x = if val (x 0) < 1 ∧ x 0 ≠ 0 ∧ val (x 1) = 1 ∧ val (x 2) ≤ 1 then 1 else 0 := by
  rw [gFn, Fn.value_add]
  split_ifs with hx
  · obtain ⟨h0, h0', h1, h2⟩ := hx
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have hA : SpecialTransformations.Section4.tupleRV x ∈
          (S.tri S.coneNzD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier :=
        ((S.tri S.coneNzD S.unitsD S.coneD).mem_dom _).mpr ⟨(S.mem_coneNzSet_rv _).mpr ⟨h0, h0'⟩, (mem_unitsRV_rv _ _).mpr h1,
          (mem_positiveRV_rv _ _).mpr h2⟩
      have hB : SpecialTransformations.Section4.tupleRV x ∉
          (S.tri S.coneNzD S.unitsD S.unitsD).obj.val.underlying.obj.domain.carrier := by
        rw [DegTriple.mem_dom]; rintro ⟨_, _, hu⟩
        exact absurd ((mem_unitsRV_rv _ _).mp hu) (ne_of_lt h2)
      rw [S.tri_value_one S.coneNzD S.unitsD S.coneD x (one_value_eq _) (one_value_eq _) (one_value_eq _) hA,
        (S.tri S.coneNzD S.unitsD S.unitsD).value_fn_not_mem hB]
      exact add_zero _
    · have hA : SpecialTransformations.Section4.tupleRV x ∈
          (S.tri S.coneNzD S.unitsD S.unitsD).obj.val.underlying.obj.domain.carrier :=
        ((S.tri S.coneNzD S.unitsD S.unitsD).mem_dom _).mpr ⟨(S.mem_coneNzSet_rv _).mpr ⟨h0, h0'⟩, (mem_unitsRV_rv _ _).mpr h1,
          (mem_unitsRV_rv _ _).mpr h2⟩
      have hB : SpecialTransformations.Section4.tupleRV x ∉
          (S.tri S.coneNzD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier := by
        rw [DegTriple.mem_dom]; rintro ⟨_, _, hu⟩
        exact absurd ((mem_positiveRV_rv _ _).mp hu) (by rw [h2]; exact lt_irrefl 1)
      rw [S.tri_value_one S.coneNzD S.unitsD S.unitsD x (one_value_eq _) (one_value_eq _) (one_value_eq _) hA,
        (S.tri S.coneNzD S.unitsD S.coneD).value_fn_not_mem hB]
      exact zero_add _
  · have hA : SpecialTransformations.Section4.tupleRV x ∉
        (S.tri S.coneNzD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier := by
      rw [DegTriple.mem_dom]; rintro ⟨h0, h1, h2⟩
      obtain ⟨h0a, h0b⟩ := (S.mem_coneNzSet_rv _).mp h0
      exact hx ⟨h0a, h0b, (mem_unitsRV_rv _ _).mp h1, ((mem_positiveRV_rv _ _).mp h2).le⟩
    have hB : SpecialTransformations.Section4.tupleRV x ∉
        (S.tri S.coneNzD S.unitsD S.unitsD).obj.val.underlying.obj.domain.carrier := by
      rw [DegTriple.mem_dom]; rintro ⟨h0, h1, h2⟩
      obtain ⟨h0a, h0b⟩ := (S.mem_coneNzSet_rv _).mp h0
      exact hx ⟨h0a, h0b, (mem_unitsRV_rv _ _).mp h1, ((mem_unitsRV_rv _ _).mp h2).le⟩
    rw [(S.tri S.coneNzD S.unitsD S.coneD).value_fn_not_mem hA,
      (S.tri S.coneNzD S.unitsD S.unitsD).value_fn_not_mem hB]
    exact add_zero _

open Classical in
/-- The values of `1_{𝔪 × 𝒰 × 𝒪}`. -/
theorem gConeFn_value (x : Fin (2+1) → VFType (M := M)) :
    S.gConeFn.value x = if val (x 0) < 1 ∧ val (x 1) = 1 ∧ val (x 2) ≤ 1 then 1 else 0 := by
  rw [gConeFn, Fn.value_add]
  split_ifs with hx
  · obtain ⟨h0, h1, h2⟩ := hx
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have hA : SpecialTransformations.Section4.tupleRV x ∈
          (S.tri S.coneD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier :=
        ((S.tri S.coneD S.unitsD S.coneD).mem_dom _).mpr ⟨(mem_positiveRV_rv _ _).mpr h0, (mem_unitsRV_rv _ _).mpr h1,
          (mem_positiveRV_rv _ _).mpr h2⟩
      have hB : SpecialTransformations.Section4.tupleRV x ∉
          (S.tri S.coneD S.unitsD S.unitsD).obj.val.underlying.obj.domain.carrier := by
        rw [DegTriple.mem_dom]; rintro ⟨_, _, hu⟩
        exact absurd ((mem_unitsRV_rv _ _).mp hu) (ne_of_lt h2)
      rw [S.tri_value_one S.coneD S.unitsD S.coneD x (one_value_eq _) (one_value_eq _) (one_value_eq _) hA,
        (S.tri S.coneD S.unitsD S.unitsD).value_fn_not_mem hB]
      exact add_zero _
    · have hA : SpecialTransformations.Section4.tupleRV x ∈
          (S.tri S.coneD S.unitsD S.unitsD).obj.val.underlying.obj.domain.carrier :=
        ((S.tri S.coneD S.unitsD S.unitsD).mem_dom _).mpr ⟨(mem_positiveRV_rv _ _).mpr h0, (mem_unitsRV_rv _ _).mpr h1,
          (mem_unitsRV_rv _ _).mpr h2⟩
      have hB : SpecialTransformations.Section4.tupleRV x ∉
          (S.tri S.coneD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier := by
        rw [DegTriple.mem_dom]; rintro ⟨_, _, hu⟩
        exact absurd ((mem_positiveRV_rv _ _).mp hu) (by rw [h2]; exact lt_irrefl 1)
      rw [S.tri_value_one S.coneD S.unitsD S.unitsD x (one_value_eq _) (one_value_eq _) (one_value_eq _) hA,
        (S.tri S.coneD S.unitsD S.coneD).value_fn_not_mem hB]
      exact zero_add _
  · have hA : SpecialTransformations.Section4.tupleRV x ∉
        (S.tri S.coneD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier := by
      rw [DegTriple.mem_dom]; rintro ⟨h0, h1, h2⟩
      exact hx ⟨(mem_positiveRV_rv _ _).mp h0, (mem_unitsRV_rv _ _).mp h1, ((mem_positiveRV_rv _ _).mp h2).le⟩
    have hB : SpecialTransformations.Section4.tupleRV x ∉
        (S.tri S.coneD S.unitsD S.unitsD).obj.val.underlying.obj.domain.carrier := by
      rw [DegTriple.mem_dom]; rintro ⟨h0, h1, h2⟩
      exact hx ⟨(mem_positiveRV_rv _ _).mp h0, (mem_unitsRV_rv _ _).mp h1, ((mem_unitsRV_rv _ _).mp h2).le⟩
    rw [(S.tri S.coneD S.unitsD S.coneD).value_fn_not_mem hA,
      (S.tri S.coneD S.unitsD S.unitsD).value_fn_not_mem hB]
    exact add_zero _

/-- **`∫ 1_{(𝔪 ∖ 0) × 𝒰 × 𝒪} = 𝐪 - 𝐪⁻¹`**, by Lemma A (the point `0` is not generic). -/
theorem integral_gFn : S.gFn.integral = S.q - S.qInv := by
  rw [← S.integral_gConeFn]
  apply S.integral_eq_of_generic_fn
  intro x hx
  have hx0 : x 0 ≠ 0 := hx.ne_zero 0
  rw [gFn_value, gConeFn_value]
  congr 1
  exact propext ⟨fun ⟨h0, _, h1, h2⟩ => ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ => ⟨h0, hx0, h1, h2⟩⟩

/-! ### `k = G^jcb g` -/

theorem mem_nzVFSet {I : Finset (Fin (2+1))} (y : Fin (2+1) → VFType (M := M)) :
    y ∈ (S.nzVFSet I).set.carrier ↔ ∀ i ∈ I, y i ≠ 0 := mem_nzSet _ _ _

theorem polyG_inv (y : (S.nzVFSet ({0, 1} : Finset (Fin (2+1)))).set) :
    (S.polyG.bij.map.inverse S.polyG.bij.bijective y).val =
      ![y.val 0, y.val 1, y.val 2 / (y.val 0 * y.val 1)] := by
  set x := S.polyG.bij.map.inverse S.polyG.bij.bijective y with hxdef
  have hx : S.polyG.bij.map x = y := SpecialTransformations.DefinableGeometry.Map.apply_inverse _ _ y
  have he : S.polyG.eval x.val = y.val := (S.polyG.raw_val x).symm.trans (congrArg Subtype.val hx)
  rw [polyG_eval] at he
  have hxX := (S.mem_nzVFSet x.val).mp x.property
  have hx0 := hxX 0 (by simp)
  have hx1 := hxX 1 (by simp)
  have h0 : x.val 0 = y.val 0 := congrFun he 0
  have h1 : x.val 1 = y.val 1 := congrFun he 1
  have h2 : x.val 0 * x.val 1 * x.val 2 = y.val 2 := congrFun he 2
  refine vec3_ext h0 h1 ?_
  show x.val 2 = y.val 2 / (y.val 0 * y.val 1)
  rw [← h0, ← h1, ← h2]
  field_simp

/-- `k = G^jcb g`: `[rv(xy)⁻¹]₀ 1_L`. -/
def kFn : S.Fn 2 := Fn.jacobian S.polyG.bij S.gFn

theorem gFn_onSet : S.gFn ∈ Fn.onSet (S.nzVFSet ({0, 1} : Finset (Fin (2+1)))).set.carrier := by
  intro x hx
  rw [gFn_value, if_neg]
  rintro ⟨_, h0, h1, _⟩
  apply hx
  rw [mem_nzVFSet]
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact h0
  · exact ne_zero_of_val_eq_one h1

theorem integral_kFn : S.kFn.integral = S.q - S.qInv := by
  rw [kFn, Fn.integral_jacobian _ _ S.gFn_onSet, integral_gFn]

/-- The unit `rv(y₀ y₁)⁻¹ ∈ RV(S⟨y⟩)^×`. -/
def rvInvUnit2 (y : Fin (2+1) → VFType (M := M)) (h : y 0 * y 1 ≠ 0) : (S.extendVF y).RVUnit :=
  ⟨(CanonicalRV.encodedRv (y 0 * y 1))⁻¹, (S.extendVF y).base_inv_mem (by
      have hm : (y 0 * y 1).val ∈ (S.extendVF y).base.real :=
        ((S.extendVF y).baseSubring).mul_mem (S.extendVF_contains y 0) (S.extendVF_contains y 1)
      exact (S.extendVF y).C.base.fun_mem Fn.rvMap ![(y 0 * y 1).val] (fun j => by fin_cases j; exact hm)),
    inv_ne_zero ((RVOperations.rv_ne_zero _).mpr h)⟩

theorem RVUnit.ext' {T : Setting M} {r r' : T.RVUnit} (h : r.val = r'.val) : r = r' := by
  cases r; cases r'; cases h; rfl

theorem jacUnit_polyG (y : (S.nzVFSet ({0, 1} : Finset (Fin (2+1)))).set) (h : y.val 0 * y.val 1 ≠ 0) :
    S.jacUnit S.polyG.bij y = S.rvInvUnit2 y.val h := by
  apply RVUnit.ext'
  show (S.jacDensity S.polyG.bij y)⁻¹ = (CanonicalRV.encodedRv (y.val 0 * y.val 1))⁻¹
  rw [S.polyG.jacDensity_eq y (by rw [polyG_det, polyG_inv]; exact h), polyG_det, polyG_inv]
  rfl

set_option maxHeartbeats 2000000 in
open Classical in
/-- **The values of `k`** on `{xy ≠ 0}`. -/
theorem kFn_value_mem (y : Fin (2+1) → VFType (M := M)) (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    S.kFn.value y = if val (y 0) < 1 ∧ val (y 1) = 1 ∧ val (y 2 / (y 0 * y 1)) ≤ 1 then
      (S.extendVF y).rv0 (S.rvInvUnit2 y (mul_ne_zero hy0 hy1)) else 0 := by
  have hyX : y ∈ (S.nzVFSet ({0, 1} : Finset (Fin (2+1)))).set.carrier := by
    rw [mem_nzVFSet]; intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hy0
    · exact hy1
  have hv := Fn.value_jacobian_mem S.polyG.bij S.gFn ⟨y, hyX⟩
  have hJ := S.jacUnit_polyG ⟨y, hyX⟩ (mul_ne_zero hy0 hy1)
  set p := (S.polyG.bij.map.inverse S.polyG.bij.bijective ⟨y, hyX⟩).val with hpdef
  have e1 : S.kFn.value y = (S.extendVF y).rv0 (S.rvInvUnit2 y (mul_ne_zero hy0 hy1)) *
      krcExt (S.le_preimg S.polyG.bij ⟨y, hyX⟩) (S.gFn.value p) :=
    hv.trans (congrArg (fun r => (S.extendVF y).rv0 r *
      krcExt (S.le_preimg S.polyG.bij ⟨y, hyX⟩) (S.gFn.value p)) hJ)
  have e2 := congrArg (fun t => (S.extendVF y).rv0 (S.rvInvUnit2 y (mul_ne_zero hy0 hy1)) *
      krcExt (S.le_preimg S.polyG.bij ⟨y, hyX⟩) t) (S.gFn_value p)
  refine e1.trans (e2.trans ?_)
  have hinv := S.polyG_inv ⟨y, hyX⟩
  have hp0 : p 0 = y 0 := congrFun hinv 0
  have hp1 : p 1 = y 1 := congrFun hinv 1
  have hp2 : p 2 = y 2 / (y 0 * y 1) := congrFun hinv 2
  simp only
  by_cases hc : val (y 0) < 1 ∧ val (y 1) = 1 ∧ val (y 2 / (y 0 * y 1)) ≤ 1
  · have hcp : val (p 0) < 1 ∧ p 0 ≠ 0 ∧ val (p 1) = 1 ∧ val (p 2) ≤ 1 := by
      rw [hp0, hp1, hp2]; exact ⟨hc.1, hy0, hc.2.1, hc.2.2⟩
    simp only [if_pos hc, if_pos hcp, map_one, mul_one]
  · have hcp : ¬ (val (p 0) < 1 ∧ p 0 ≠ 0 ∧ val (p 1) = 1 ∧ val (p 2) ≤ 1) := by
      rw [hp0, hp1, hp2]; exact fun h => hc ⟨h.1, h.2.2.1, h.2.2.2⟩
    simp only [if_neg hc, if_neg hcp, map_zero, mul_zero]

theorem kFn_value_not_mem (y : Fin (2+1) → VFType (M := M)) (hy : y 0 = 0 ∨ y 1 = 0) :
    S.kFn.value y = 0 := by
  apply Fn.value_jacobian_not_mem
  rw [mem_nzVFSet]
  intro h
  rcases hy with hy | hy
  · exact h 0 (by simp) hy
  · exact h 1 (by simp) hy

/-! ### The weight `ω(x) = rv(x₁)` and the pullback along `F` -/

theorem encodedRv_mul' (a b : VFType (M := M)) :
    CanonicalRV.encodedRv (a * b) = CanonicalRV.encodedRv a * CanonicalRV.encodedRv b :=
  Subtype.ext ((congrArg Subtype.val (ValuedModelMap.encodedRv_mul a b)).trans (RVOperations.mul_val _ _).symm)

open Classical in
/-- `ω(x) = rv(x₁)` for `x₁ ≠ 0`, `1` otherwise. -/
noncomputable def omegaFun (x : Fin (2+1) → VFType (M := M)) : CanonicalRV.RVSort M :=
  if x 1 = 0 then 1 else CanonicalRV.encodedRv (x 1)

theorem omegaFun_ne_zero (x : Fin (2+1) → VFType (M := M)) : omegaFun x ≠ 0 := by
  unfold omegaFun
  split_ifs with h
  · exact one_ne_zero
  · exact (RVOperations.rv_ne_zero _).mpr h

section OmegaGamma

open SpecialTransformations.Section5

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

/-- `q ↦ (q.2 0, rv(q.1 1))`. -/
def omegaPairMap (S0 : Set M) :
    Map (PresentedSet.univ (pointSpace (M := M) (2+1) 1) S0) (PresentedSet.univ (pointSpace (M := M) 0 2) S0) :=
  Map.ofCodes _
    (fun q => (Fin.elim0, ![q.2 0, CanonicalRV.encodedRv (q.1 1)]))
    (fun z => Sum.elim Fin.elim0 ![z (.inr 0), rvCode (z (.inl 1))])
    (by
      intro i
      cases i with
      | inl i => exact i.elim0
      | inr i =>
        fin_cases i
        · exact rawProj (α := Fin (2+1) ⊕ Fin 1) S0 (Sum.inr 0)
        · exact rvCode_definable (α := Fin (2+1) ⊕ Fin 1) S0 (Sum.inl 1))
    (by
      intro c
      refine ⟨fun i => i.elim0, fun i => ?_⟩
      fin_cases i
      · exact c.property.2 0
      · have hv : iVF (c.val (.inl 1)) := by
          simpa [Function.comp_def, sortEval, iVF] using c.property.1 1
        show iRV (rvCode (c.val (.inl 1)))
        rw [rvCode_eq _ hv]
        exact (CanonicalRV.encodedRv (⟨c.val (.inl 1), hv⟩ : VF (M := M))).property)
    (by
      intro c
      refine Prod.ext (funext fun i => i.elim0) ?_
      funext i
      fin_cases i
      · rfl
      · apply Subtype.ext
        have hv : iVF (c.val (.inl 1)) := by
          simpa [Function.comp_def, sortEval, iVF] using c.property.1 1
        show rvCode (c.val (.inl 1)) = _
        exact rvCode_eq _ hv)

theorem omegaPairMap_value (S0 : Set M) (q : PresentedSet.univ (pointSpace (M := M) (2+1) 1) S0) :
    (omegaPairMap S0 q).val = (Fin.elim0, ![q.val.2 0, CanonicalRV.encodedRv (q.val.1 1)]) := rfl

/-- The diagonal `{(a, b) : a = b}` of `RV²`. -/
def rvDiag (S0 : Set M) : SpecialTransformations.DefinableGeometry.DefSet
    (SpecialTransformations.Section4.rawRVSpace (M := M) 2) S0 :=
  SpecialTransformations.Section4.rvDefSetOfCode S0 {z | z 0 = z 1}
    ((Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV))

end OmegaGamma

theorem omega_gamma : SpecialTransformations.Section5.GammaSetDefinable S.base
    {q : SpecialTransformations.Section5.Point (M := M) (2+1) 1 | q.2 0 = omegaFun q.1} := by
  have L := SpecialTransformations.Section5.gammaLogicInput S.base
  have hnz := gamma_mixed_coordinate_preimage (nzSet_gamma S.hc S.base S.codes ({1} : Finset (Fin (2+1))))
    (id : Fin (2+1) → Fin (2+1)) (Fin.elim0 : Fin 0 → Fin 1)
  have hone := gamma_mixed_coordinate_preimage (gamma_oneRV (S := S.codes) (B := S.base) S.hc)
    (Fin.elim0 : Fin 0 → Fin (2+1)) (id : Fin 1 → Fin 1)
  have hN : SpecialTransformations.Section5.GammaSetDefinable S.base
      {p : SpecialTransformations.Section5.Point (M := M) 0 2 |
        p.2 ∈ @SpecialTransformations.DefinableGeometry.DefSet.carrier LRV M
          (@CanonicalStructure.normalize M _) _ S.base.real
          (@rvDiag M (@CanonicalStructure.normalize M _) S.base.real)} := gamma_rv_set_of_real _
  have hdiag : SpecialTransformations.Section5.GammaSetDefinable S.base
      {p : SpecialTransformations.Section5.Point (M := M) 0 2 | p.2 ∈ (rvDiag S.base.real).carrier} := by
    convert hN using 1
    ext p
    change (p.2 0).val = (p.2 1).val ↔ (p.2 0).val = (p.2 1).val
    exact Iff.rfl
  have hpre := L.preimage_real (omegaPairMap S.base.real) hdiag
  have hA := L.inter hnz hpre
  have hB := L.sdiff hone hnz
  convert L.union hA hB using 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_diff]
  constructor
  · intro hq
    by_cases h1 : q.1 1 = 0
    · right
      refine ⟨?_, ?_⟩
      · show (q.2 0).val = iRVOne
        rw [hq, omegaFun, if_pos h1, RVOperations.one_val]
      · show ¬ (q.1 ∈ (nzSet S.codes ({1} : Finset (Fin (2+1)))).carrier)
        rw [mem_nzSet]
        exact fun h => h 1 (by simp) h1
    · left
      refine ⟨?_, ⟨q, Set.mem_univ _⟩, rfl, ?_⟩
      · show q.1 ∈ (nzSet S.codes ({1} : Finset (Fin (2+1)))).carrier
        rw [mem_nzSet]
        intro i hi
        simp only [Finset.mem_singleton] at hi
        subst hi
        exact h1
      · rw [omegaPairMap_value]
        change ((![q.2 0, CanonicalRV.encodedRv (q.1 1)] : Fin 2 → CanonicalRV.RVSort M) 0).val =
          ((![q.2 0, CanonicalRV.encodedRv (q.1 1)] : Fin 2 → CanonicalRV.RVSort M) 1).val
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [hq, omegaFun, if_neg h1]
  · rintro (⟨hnz', a, ha, hd⟩ | ⟨hone', hnz'⟩)
    · have h1 : q.1 1 ≠ 0 := by
        have := (mem_nzSet _ _ _).mp hnz'
        exact this 1 (by simp)
      subst ha
      rw [omegaPairMap_value] at hd
      have hd' : (a.val.2 0).val = (CanonicalRV.encodedRv (a.val.1 1)).val := hd
      rw [omegaFun, if_neg h1]
      exact Subtype.ext hd'
    · have h1 : q.1 1 = 0 := by
        by_contra h
        apply hnz'
        show q.1 ∈ (nzSet S.codes ({1} : Finset (Fin (2+1)))).carrier
        rw [mem_nzSet]
        intro i hi
        simp only [Finset.mem_singleton] at hi
        subst hi
        exact h
      rw [omegaFun, if_pos h1]
      exact Subtype.ext (hone'.trans RVOperations.one_val.symm)

/-- **The form `ω`.** -/
def omegaForm : S.Form 2 := ⟨omegaFun, omegaFun_ne_zero, S.omega_gamma⟩

/-- **`F` as a `VF` point map.** -/
def fPt : S.VFPointMap 2 2 where
  toFun := S.polyF.eval
  map a := polyPointMap S.base.real S.polyF.P S.polyF.coeff (a := a)
  map_val _ _ := rfl
  mem z i := by
    rw [polyF_eval]
    fin_cases i
    · exact S.extendVF_contains z 0
    · exact S.extendVF_contains z 1
    · exact ((S.extendVF z).baseSubring).add_mem
        (((S.extendVF z).baseSubring).mul_mem (S.extendVF_contains z 1) (S.extendVF_contains z 2))
        ((S.extendVF z).baseSubring).one_mem

/-- **`h = ω · F^* k`.** -/
def kppFn : S.Fn 2 := Fn.withForm S.omegaForm (Fn.pull S.fPt S.kFn)

theorem omegaFun_of_ne (x : Fin (2+1) → VFType (M := M)) (h : x 1 ≠ 0) :
    omegaFun x = CanonicalRV.encodedRv (x 1) := by
  rw [omegaFun, if_neg h]

theorem kppFn_value_eq (x : Fin (2+1) → VFType (M := M)) :
    S.kppFn.value x = (S.extendVF x).rv0 (S.omegaForm.unitAt x) *
      krcExt (S.fPt.le x) (S.kFn.value (S.fPt.toFun x)) :=
  (Fn.value_withForm S.omegaForm (Fn.pull S.fPt S.kFn) x).trans
    (congrArg (fun t => (S.extendVF x).rv0 (S.omegaForm.unitAt x) * t) (Fn.value_pull S.fPt S.kFn x))

theorem fPt_apply (x : Fin (2+1) → VFType (M := M)) : S.fPt.toFun x = ![x 0, x 1, x 1 * x 2 + 1] :=
  S.polyF_eval x

open Classical in
/-- **The values of `h = ω F^* k`** on `{x₀ x₁ ≠ 0}`. -/
theorem kppFn_value_mem (x : Fin (2+1) → VFType (M := M)) (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    S.kppFn.value x = if val (x 0) < 1 ∧ val (x 1) = 1 ∧ val ((x 2 + (x 1)⁻¹) / x 0) ≤ 1 then
      (S.extendVF x).rv0 (S.rvInvUnit x 0 hx0) else 0 := by
  have hyv := S.fPt_apply x
  have hy0 : S.fPt.toFun x 0 ≠ 0 := by rw [hyv]; exact hx0
  have hy1 : S.fPt.toFun x 1 ≠ 0 := by rw [hyv]; exact hx1
  have e3 := congrArg (fun t => (S.extendVF x).rv0 (S.omegaForm.unitAt x) * krcExt (S.fPt.le x) t)
    (S.kFn_value_mem (S.fPt.toFun x) hy0 hy1)
  refine (S.kppFn_value_eq x).trans (e3.trans ?_)
  have hq : S.fPt.toFun x 2 / (S.fPt.toFun x 0 * S.fPt.toFun x 1) = (x 2 + (x 1)⁻¹) / x 0 := by
    rw [hyv]
    show (x 1 * x 2 + 1) / (x 0 * x 1) = (x 2 + (x 1)⁻¹) / x 0
    field_simp
  have hv0 : S.fPt.toFun x 0 = x 0 := by rw [hyv]; rfl
  have hv1 : S.fPt.toFun x 1 = x 1 := by rw [hyv]; rfl
  by_cases hc : val (x 0) < 1 ∧ val (x 1) = 1 ∧ val ((x 2 + (x 1)⁻¹) / x 0) ≤ 1
  · have hcy : val (S.fPt.toFun x 0) < 1 ∧ val (S.fPt.toFun x 1) = 1 ∧
        val (S.fPt.toFun x 2 / (S.fPt.toFun x 0 * S.fPt.toFun x 1)) ≤ 1 := by
      rw [hq, hv0, hv1]; exact hc
    simp only [if_pos hc, if_pos hcy]
    have hr : (S.rvInvUnit2 x (mul_ne_zero hx0 hx1)).val =
        (S.rvInvUnit2 (S.fPt.toFun x) (mul_ne_zero hy0 hy1)).val := by
      show (CanonicalRV.encodedRv (x 0 * x 1))⁻¹ =
        (CanonicalRV.encodedRv (S.fPt.toFun x 0 * S.fPt.toFun x 1))⁻¹
      rw [hv0, hv1]
    rw [krcExt_rv0' (S.fPt.le x) _ (S.rvInvUnit2 x (mul_ne_zero hx0 hx1)) hr]
    refine (S.extendVF x).rv0_mul _ _ _ ?_
    show (CanonicalRV.encodedRv (x 0))⁻¹ = omegaFun x * (CanonicalRV.encodedRv (x 0 * x 1))⁻¹
    rw [omegaFun_of_ne x hx1, encodedRv_mul', mul_inv, mul_left_comm,
      mul_inv_cancel₀ ((RVOperations.rv_ne_zero _).mpr hx1), mul_one]
  · have hcy : ¬ (val (S.fPt.toFun x 0) < 1 ∧ val (S.fPt.toFun x 1) = 1 ∧
        val (S.fPt.toFun x 2 / (S.fPt.toFun x 0 * S.fPt.toFun x 1)) ≤ 1) := by
      rw [hq, hv0, hv1]; exact hc
    simp only [if_neg hc, if_neg hcy, map_zero, mul_zero]

theorem kppFn_value_not_mem (x : Fin (2+1) → VFType (M := M)) (hx : x 0 = 0 ∨ x 1 = 0) :
    S.kppFn.value x = 0 := by
  have hyv := S.fPt_apply x
  have hy : S.fPt.toFun x 0 = 0 ∨ S.fPt.toFun x 1 = 0 := by rw [hyv]; exact hx
  rw [S.kppFn_value_eq x, S.kFn_value_not_mem _ hy, map_zero, mul_zero]

theorem polyF_inv (y : (S.nzVFSet ({1} : Finset (Fin (2+1)))).set) :
    (S.polyF.bij.map.inverse S.polyF.bij.bijective y).val =
      ![y.val 0, y.val 1, (y.val 2 - 1) / y.val 1] := by
  set x := S.polyF.bij.map.inverse S.polyF.bij.bijective y with hxdef
  have hx : S.polyF.bij.map x = y := SpecialTransformations.DefinableGeometry.Map.apply_inverse _ _ y
  have he : S.polyF.eval x.val = y.val := (S.polyF.raw_val x).symm.trans (congrArg Subtype.val hx)
  rw [polyF_eval] at he
  have hxX := (S.mem_nzVFSet x.val).mp x.property
  have hx1 := hxX 1 (by simp)
  have h0 : x.val 0 = y.val 0 := congrFun he 0
  have h1 : x.val 1 = y.val 1 := congrFun he 1
  have h2 : x.val 1 * x.val 2 + 1 = y.val 2 := congrFun he 2
  refine vec3_ext h0 h1 ?_
  show x.val 2 = (y.val 2 - 1) / y.val 1
  rw [← h1, ← h2]
  have e : x.val 1 * x.val 2 + 1 - 1 = x.val 1 * x.val 2 := add_sub_cancel_right _ _
  rw [e]
  exact (mul_div_cancel_left₀ _ hx1).symm

theorem jacUnit_polyF (y : (S.nzVFSet ({1} : Finset (Fin (2+1)))).set) (h : y.val 1 ≠ 0) :
    S.jacUnit S.polyF.bij y = S.rvInvUnit y.val 1 h := by
  apply RVUnit.ext'
  show (S.jacDensity S.polyF.bij y)⁻¹ = (CanonicalRV.encodedRv (y.val 1))⁻¹
  rw [S.polyF.jacDensity_eq y (by rw [polyF_det, polyF_inv]; exact h), polyF_det, polyF_inv]
  rfl

theorem kppFn_onSet : S.kppFn ∈ Fn.onSet (S.nzVFSet ({1} : Finset (Fin (2+1)))).set.carrier := by
  intro x hx
  apply S.kppFn_value_not_mem
  right
  by_contra h
  apply hx
  rw [mem_nzVFSet]
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  exact h

set_option maxHeartbeats 2000000 in
/-- **`F^jcb h = k`.** -/
theorem jacobian_kppFn : Fn.jacobian S.polyF.bij S.kppFn = S.kFn := by
  apply Fn.ext
  intro y
  by_cases hy1 : y 1 = 0
  · have hyX : y ∉ (S.nzVFSet ({1} : Finset (Fin (2+1)))).set.carrier := by
      rw [mem_nzVFSet]; exact fun h => h 1 (by simp) hy1
    rw [Fn.value_jacobian_not_mem _ _ y hyX, S.kFn_value_not_mem y (Or.inr hy1)]
  have hyX : y ∈ (S.nzVFSet ({1} : Finset (Fin (2+1)))).set.carrier := by
    rw [mem_nzVFSet]; intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi; exact hy1
  have hv := Fn.value_jacobian_mem S.polyF.bij S.kppFn ⟨y, hyX⟩
  have hJ := S.jacUnit_polyF ⟨y, hyX⟩ hy1
  set p := (S.polyF.bij.map.inverse S.polyF.bij.bijective ⟨y, hyX⟩).val with hpdef
  have e1 : (Fn.jacobian S.polyF.bij S.kppFn).value y = (S.extendVF y).rv0 (S.rvInvUnit y 1 hy1) *
      krcExt (S.le_preimg S.polyF.bij ⟨y, hyX⟩) (S.kppFn.value p) :=
    hv.trans (congrArg (fun r => (S.extendVF y).rv0 r *
      krcExt (S.le_preimg S.polyF.bij ⟨y, hyX⟩) (S.kppFn.value p)) hJ)
  refine e1.trans ?_
  have hinv := S.polyF_inv ⟨y, hyX⟩
  have hp0 : p 0 = y 0 := congrFun hinv 0
  have hp1 : p 1 = y 1 := congrFun hinv 1
  have hp2 : p 2 = (y 2 - 1) / y 1 := congrFun hinv 2
  by_cases hy0 : y 0 = 0
  · have e2 := congrArg (fun t => (S.extendVF y).rv0 (S.rvInvUnit y 1 hy1) *
      krcExt (S.le_preimg S.polyF.bij ⟨y, hyX⟩) t) (S.kppFn_value_not_mem p (Or.inl (hp0.trans hy0)))
    refine e2.trans ?_
    simp only [map_zero, mul_zero]
    exact (S.kFn_value_not_mem y (Or.inl hy0)).symm
  have hpn0 : p 0 ≠ 0 := by rw [hp0]; exact hy0
  have hpn1 : p 1 ≠ 0 := by rw [hp1]; exact hy1
  have e2 := congrArg (fun t => (S.extendVF y).rv0 (S.rvInvUnit y 1 hy1) *
      krcExt (S.le_preimg S.polyF.bij ⟨y, hyX⟩) t) (S.kppFn_value_mem p hpn0 hpn1)
  refine e2.trans ((S.kFn_value_mem y hy0 hy1).trans ?_).symm
  have hq : (p 2 + (p 1)⁻¹) / p 0 = y 2 / (y 0 * y 1) := by
    rw [hp0, hp1, hp2]
    field_simp
    ring
  by_cases hc : val (y 0) < 1 ∧ val (y 1) = 1 ∧ val (y 2 / (y 0 * y 1)) ≤ 1
  · have hcp : val (p 0) < 1 ∧ val (p 1) = 1 ∧ val ((p 2 + (p 1)⁻¹) / p 0) ≤ 1 := by
      rw [hq, hp0, hp1]; exact hc
    simp only [if_pos hc, if_pos hcp]
    have hr : (S.rvInvUnit y 0 hy0).val = (S.rvInvUnit p 0 hpn0).val := by
      show (CanonicalRV.encodedRv (y 0))⁻¹ = (CanonicalRV.encodedRv (p 0))⁻¹
      rw [hp0]
    rw [krcExt_rv0' (S.le_preimg S.polyF.bij ⟨y, hyX⟩) _ (S.rvInvUnit y 0 hy0) hr]
    refine ((S.extendVF y).rv0_mul _ _ _ ?_).symm
    show (CanonicalRV.encodedRv (y 0 * y 1))⁻¹ =
      (CanonicalRV.encodedRv (y 1))⁻¹ * (CanonicalRV.encodedRv (y 0))⁻¹
    rw [encodedRv_mul', mul_inv, mul_comm]
  · have hcp : ¬ (val (p 0) < 1 ∧ val (p 1) = 1 ∧ val ((p 2 + (p 1)⁻¹) / p 0) ≤ 1) := by
      rw [hq, hp0, hp1]; exact hc
    simp only [if_neg hc, if_neg hcp, map_zero, mul_zero]

/-- **`vol_τ(K̂'') = 𝐪 - 𝐪⁻¹`**: `∫ h = ∫ F^jcb h = ∫ k = ∫ g`. -/
theorem integral_kppFn : S.kppFn.integral = S.q - S.qInv := by
  rw [← Fn.integral_jacobian S.polyF.bij _ S.kppFn_onSet, jacobian_kppFn, integral_kFn]

/-! ### `K̂ = K̂' ⊔ K̂''` -/

theorem mem_coneD_rv (a : VFType (M := M)) :
    ![CanonicalRV.encodedRv a] ∈ S.coneD.A.carrier ↔ val a < 1 := mem_positiveRV_rv _ _

theorem mem_unitsD_rv (a : VFType (M := M)) :
    ![CanonicalRV.encodedRv a] ∈ S.unitsD.A.carrier ↔ val a = 1 := mem_unitsRV_rv _ _

open Classical in
theorem tauTri_value (V₂ V₃ : S.DegOne) (h2 : ∀ u h, V₂.ω.value ⟨u, h⟩ = 1)
    (h3 : ∀ u h, V₃.ω.value ⟨u, h⟩ = 1) (x : Fin (2+1) → VFType (M := M)) (hx : val (x 0) = 1) :
    (S.tri S.tauD V₂ V₃).fn.value x =
      if ![CanonicalRV.encodedRv (x 1)] ∈ V₂.A.carrier ∧ ![CanonicalRV.encodedRv (x 2)] ∈ V₃.A.carrier then
        (S.extendVF x).rv0 (S.rvInvUnit x 0 (ne_zero_of_val_eq_one hx)) else 0 := by
  split_ifs with h
  · exact S.tri_value_mem V₂ V₃ x hx
      (((S.tri S.tauD V₂ V₃).mem_dom _).mpr ⟨(mem_unitsRV_rv _ _).mpr hx, h.1, h.2⟩) h2 h3
  · apply DegTriple.value_fn_not_mem
    rw [DegTriple.mem_dom]
    exact fun h' => h ⟨h'.2.1, h'.2.2⟩

theorem tauTri_value_not_mem (V₂ V₃ : S.DegOne) (x : Fin (2+1) → VFType (M := M)) (hx : val (x 0) ≠ 1) :
    (S.tri S.tauD V₂ V₃).fn.value x = 0 := by
  apply DegTriple.value_fn_not_mem
  rw [DegTriple.mem_dom]
  exact fun h' => hx ((mem_unitsRV_rv _ _).mp h'.1)

/-- **`τ · 1_{K̂'}` on `K̂' = 𝒰 × 𝒪 × 𝒪`** is `[rv(x)⁻¹]₀`. -/
theorem kPrimeFn_value_mem (x : Fin (2+1) → VFType (M := M))
    (hx : val (x 0) = 1 ∧ val (x 1) ≤ 1 ∧ val (x 2) ≤ 1) :
    S.kPrimeFn.value x = (S.extendVF x).rv0 (S.rvInvUnit x 0 (ne_zero_of_val_eq_one hx.1)) := by
  obtain ⟨h0, h1, h2⟩ := hx
  rw [kPrimeFn, Fn.value_add, Fn.value_add, Fn.value_add,
    S.tauTri_value S.coneD S.coneD (one_value_eq _) (one_value_eq _) x h0,
    S.tauTri_value S.unitsD S.coneD (one_value_eq _) (one_value_eq _) x h0,
    S.tauTri_value S.coneD S.unitsD (one_value_eq _) (one_value_eq _) x h0,
    S.tauTri_value S.unitsD S.unitsD (one_value_eq _) (one_value_eq _) x h0]
  simp only [mem_coneD_rv, mem_unitsD_rv]
  rcases lt_or_eq_of_le h1 with h1 | h1 <;> rcases lt_or_eq_of_le h2 with h2 | h2
  · simp only [h1, h2, ne_of_lt h1, ne_of_lt h2, and_self, and_false, false_and, if_true, if_false,
      add_zero]
  · simp only [h1, h2, ne_of_lt h1, lt_self_iff_false, and_self, and_false, false_and, and_true, true_and,
      if_true, if_false, add_zero, zero_add]
  · simp only [h1, h2, ne_of_lt h2, lt_self_iff_false, and_self, and_false, false_and, and_true, true_and,
      if_true, if_false, add_zero, zero_add]
  · simp only [h1, h2, lt_self_iff_false, and_self, and_false, false_and, if_true, if_false, zero_add]

/-- **`τ · 1_{K̂'}` vanishes off `K̂'`.** -/
theorem kPrimeFn_value_not_mem (x : Fin (2+1) → VFType (M := M))
    (hx : ¬ (val (x 0) = 1 ∧ val (x 1) ≤ 1 ∧ val (x 2) ≤ 1)) : S.kPrimeFn.value x = 0 := by
  by_cases h0 : val (x 0) = 1
  · rw [kPrimeFn, Fn.value_add, Fn.value_add, Fn.value_add,
      S.tauTri_value S.coneD S.coneD (one_value_eq _) (one_value_eq _) x h0,
      S.tauTri_value S.unitsD S.coneD (one_value_eq _) (one_value_eq _) x h0,
      S.tauTri_value S.coneD S.unitsD (one_value_eq _) (one_value_eq _) x h0,
      S.tauTri_value S.unitsD S.unitsD (one_value_eq _) (one_value_eq _) x h0]
    simp only [mem_coneD_rv, mem_unitsD_rv]
    have h12 : ¬ (val (x 1) ≤ 1 ∧ val (x 2) ≤ 1) := fun h => hx ⟨h0, h⟩
    have n1 : ¬ (val (x 1) < 1 ∧ val (x 2) < 1) := fun h => h12 ⟨h.1.le, h.2.le⟩
    have n2 : ¬ (val (x 1) = 1 ∧ val (x 2) < 1) := fun h => h12 ⟨h.1.le, h.2.le⟩
    have n3 : ¬ (val (x 1) < 1 ∧ val (x 2) = 1) := fun h => h12 ⟨h.1.le, h.2.le⟩
    have n4 : ¬ (val (x 1) = 1 ∧ val (x 2) = 1) := fun h => h12 ⟨h.1.le, h.2.le⟩
    simp only [n1, n2, n3, n4, if_false, add_zero]
  · have e1 := S.tauTri_value_not_mem S.coneD S.coneD x h0
    have e2 := S.tauTri_value_not_mem S.unitsD S.coneD x h0
    have e3 := S.tauTri_value_not_mem S.coneD S.unitsD x h0
    have e4 := S.tauTri_value_not_mem S.unitsD S.unitsD x h0
    rw [kPrimeFn, Fn.value_add, Fn.value_add, Fn.value_add]
    simp only [e1, e2, e3, e4, add_zero]

/-- **`τ · 1_K` in the coordinates `Ĝ`**: `τ 1_{K̂'} + h`, with `K̂ = K̂' ⊔ K̂''`. -/
def kKFn : S.Fn 2 := S.kPrimeFn + S.kppFn

/-- **`vol_τ(K) = 𝐥𝐪² + 𝐪 - 𝐪⁻¹`** (Example 2.18). -/
theorem integral_kKFn : S.kKFn.integral = S.ell * S.q ^ 2 + (S.q - S.qInv) := by
  rw [kKFn, Fn.integral_add, integral_kPrimeFn, integral_kppFn]

open Classical in
/-- **`τ · 1_K` is the indicator of `K = SL₂(𝒪)` in the coordinates `Ĝ`**, weighted by
`[τ(x)]₀ = [rv(x)⁻¹]₀`: at `(x, y, z)` with `x ≠ 0`, `(x y; z (1 + yz)/x) ∈ K`. -/
theorem kKFn_value (x : Fin (2+1) → VFType (M := M)) (hx0 : x 0 ≠ 0) :
    S.kKFn.value x = if SL2.secSL (x 0) (x 1) (x 2) hx0 ∈ SL2.intSL val then
      (S.extendVF x).rv0 (S.rvInvUnit x 0 hx0) else 0 := by
  rw [kKFn, Fn.value_add]
  rcases lt_trichotomy (val (x 0)) 1 with h0 | h0 | h0
  · rw [S.kPrimeFn_value_not_mem x (fun h => absurd h.1 (ne_of_lt h0))]
    by_cases hx1 : x 1 = 0
    · have hK : SL2.secSL (x 0) (x 1) (x 2) hx0 ∉ SL2.intSL val := by
        intro hK
        have := (SL2.mem_intSL_iff_of_max val _ h0 hx0).mp hK
        rw [show SL2.secSL (x 0) (x 1) (x 2) hx0 0 1 = x 1 from rfl, hx1, map_zero] at this
        exact zero_ne_one this.1
      rw [S.kppFn_value_not_mem x (Or.inr hx1), if_neg hK]
      exact add_zero _
    rw [S.kppFn_value_mem x hx0 hx1]
    have hiff := SL2.mem_intSL_iff_of_max val (SL2.secSL (x 0) (x 1) (x 2) hx0) h0 hx0
    by_cases hc : val (x 0) < 1 ∧ val (x 1) = 1 ∧ val ((x 2 + (x 1)⁻¹) / x 0) ≤ 1
    · rw [if_pos hc, if_pos (hiff.mpr ⟨hc.2.1, hc.2.2⟩)]
      exact zero_add _
    · rw [if_neg hc, if_neg (fun hK => hc ⟨h0, hiff.mp hK⟩)]
      exact zero_add _
  · have hpp : S.kppFn.value x = 0 := by
      by_cases hx1 : x 1 = 0
      · exact S.kppFn_value_not_mem x (Or.inr hx1)
      · rw [S.kppFn_value_mem x hx0 hx1, if_neg (fun h => absurd h.1 (by rw [h0]; exact lt_irrefl 1))]
    rw [hpp]
    have hiff := SL2.mem_intSL_iff_of_unit val (SL2.secSL (x 0) (x 1) (x 2) hx0) h0
    by_cases hc : val (x 1) ≤ 1 ∧ val (x 2) ≤ 1
    · rw [S.kPrimeFn_value_mem x ⟨h0, hc⟩, if_pos (hiff.mpr hc)]
      exact add_zero _
    · rw [S.kPrimeFn_value_not_mem x (fun h => hc h.2), if_neg (fun hK => hc (hiff.mp hK))]
      exact add_zero _
  · have hK : SL2.secSL (x 0) (x 1) (x 2) hx0 ∉ SL2.intSL val := fun hK => absurd (hK 0 0) (not_le.mpr h0)
    have hpp : S.kppFn.value x = 0 := by
      by_cases hx1 : x 1 = 0
      · exact S.kppFn_value_not_mem x (Or.inr hx1)
      · rw [S.kppFn_value_mem x hx0 hx1, if_neg (fun h => absurd h.1 (not_lt.mpr h0.le))]
    rw [S.kPrimeFn_value_not_mem x (fun h => absurd h.1 (ne_of_gt h0)), hpp, if_neg hK]
    exact add_zero _

/-- `τ · 1_K` vanishes on `{x = 0}` (outside the chart `Ĝ`). -/
theorem kKFn_value_zero (x : Fin (2+1) → VFType (M := M)) (hx0 : x 0 = 0) : S.kKFn.value x = 0 := by
  rw [kKFn, Fn.value_add, S.kppFn_value_not_mem x (Or.inl hx0),
    S.kPrimeFn_value_not_mem x (fun h => ne_zero_of_val_eq_one h.1 hx0)]
  exact add_zero _

open Classical in
/-- **`τ · 1_I` is the indicator of the Iwahori subgroup in the coordinates `Ĝ`.** -/
theorem iwahoriFn_value (x : Fin (2+1) → VFType (M := M)) (hx0 : x 0 ≠ 0) :
    S.iwahoriFn.value x = if SL2.secSL (x 0) (x 1) (x 2) hx0 ∈ SL2.iwahoriSL val then
      (S.extendVF x).rv0 (S.rvInvUnit x 0 hx0) else 0 := by
  have hiff := SL2.mem_iwahoriSL_iff val (SL2.secSL (x 0) (x 1) (x 2) hx0)
  by_cases hc : val (x 0) = 1 ∧ val (x 1) ≤ 1 ∧ val (x 2) < 1
  · rw [S.iwahoriFn_value_mem x hc, if_pos (hiff.mpr hc)]
  · rw [S.iwahoriFn_value_not_mem x hc, if_neg (fun hK => hc (hiff.mp hK))]

end Setting

end FourierSection2
