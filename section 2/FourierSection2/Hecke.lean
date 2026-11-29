import FourierSection2.RationalMaps
import FourierSection2.BaseChangeComp

/-!
# The Iwahori–Hecke algebra of Example 2.18: the construction

Example 2.18 lets `C_c(I \ G / I)` be the `KRC[𝐥⁻¹]`-module of the `I`-bi-invariant bounded
functions in `fn^b(G, KRC[𝐥⁻¹])`, with the Haar form `τ` and the normalized convolution

  `(f * g)(a) = 𝐥⁻¹ ∫_{x ∈ G} f(x) g(a x⁻¹)`,

and states that this is a unital associative algebra with unit `1_I`. This file gives the
**construction only**; none of the algebra laws is claimed.

* Functions on `G` are functions on the coordinates `Ĝ ⊆ VF³`, `(x, y, z) ↦ (x y; z (1 + yz)/x)`
  (the complement has dimension `2`).
* The group law in these coordinates is a polynomial in the coordinates and the inverses of the
  corner entries (`mulMap`, `convMap`), a VF point map by `RationalMaps.lean`.
* `haarForm` is `τ(x, y, z) = rv(x)⁻¹` (`1` where `x = 0`).
* `heckeConv f g` is the unnormalized convolution `a ↦ ∫_x f(x) τ(x) g(a x⁻¹)`: the pullback
  along `(x, a) ↦ (x, a x⁻¹)`, with `x` integrated out (Fubini), as for `Fn.conv`. It is
  `KRC`-bilinear (`heckeBilin`); this needs the pullbacks and the head integrals to be
  `KRC`-linear, which rests on the composition of base changes (`BaseChangeComp.lean`).
* Off `Ĝ` the coordinate formulas take junk values (`0⁻¹ = 0`). Functions on `G` are therefore
  taken supported in `Ĝ` (`IsSupportedGhat`), and the product is cut off by `1_Ĝ`
  (`heckeConvG = 1_Ĝ · heckeConv`); otherwise the unit law and associativity would fail on
  `{x₀ = 0}`.
* `GFn = fn(Ĝ, KRC) ⊗ KRC[𝐥⁻¹]` is the localized module at the powers of `𝐥`, and
  `heckeMul (f/s) (g/t) = heckeConvG f g / (𝐥 s t)` is the normalized convolution.
* `heckeModule` is the localization of the submodule of functions supported in `Ĝ` that are
  bounded on `G` (`HasBoundedSupportG`: all four matrix entries bounded) and left and right
  `I`-invariant (`IsLeftIwahoriInv`, `IsRightIwahoriInv`), and `heckeUnit = 1_I`.

Not proved here: that `heckeModule` is closed under `heckeMul`, associativity, that `1_I` is a
unit, and the structure of the algebra.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2.Example218 (val)

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

/-! ### `KRC`-linearity of pullbacks and head integrals -/

theorem castKRC_krcExt {S T T' : Setting M} (h : T = T') (hA : S.Le T) (hB : S.Le T') (a : S.KRC) :
    castKRC h (krcExt hA a) = krcExt hB a := by
  subst h; rfl

namespace Fn

variable {S : Setting M} {m n : ℕ}

theorem pull_smul (θ : S.VFPointMap m n) (c : S.KRC) (f : S.Fn n) : (c • f).pull θ = c • f.pull θ := by
  apply Fn.ext
  intro z
  rw [value_pull, Fn.value_smul, map_mul, Fn.value_smul, value_pull,
    krcExt_krcExt _ _ (S.le_extendVF z)]

theorem pull_zero (θ : S.VFPointMap m n) : (0 : S.Fn n).pull θ = 0 :=
  Fn.ext fun z => by rw [value_pull, Fn.value_zero, map_zero, Fn.value_zero]

theorem fibre_smul (c : S.KRC) (f : S.Fn (n+1)) (x : Fin (n+1) → VFType (M := M)) :
    (c • f).fibre x = (S.toPoint x c) • f.fibre x := by
  apply Fn.ext
  intro y
  apply castKRC_injective (S.extendVF_cons x y)
  have e1 := value_fibre (c • f) x y
  have e2 := Fn.value_smul (S := S) c f (Fin.cons (y 0) x)
  have e3 := Fn.value_smul (S := S.extendVF x) (S.toPoint x c) (f.fibre x) y
  have e4 := value_fibre f x y
  have e5 : castKRC (S.extendVF_cons x y) ((S.extendVF x).toPoint y (S.toPoint x c)) =
      S.toPoint (Fin.cons (y 0) x : Fin (n+1+1) → VFType (M := M)) c :=
    (congrArg (castKRC (S.extendVF_cons x y))
      (krcExt_krcExt (S.le_extendVF x) ((S.extendVF x).le_extendVF y)
        ((S.le_extendVF x).trans' ((S.extendVF x).le_extendVF y)) c)).trans
      (castKRC_krcExt _ _ (S.le_extendVF _) c)
  refine e1.trans (e2.trans ?_)
  refine Eq.symm ((congrArg (castKRC (S.extendVF_cons x y)) e3).trans ?_)
  exact (map_mul (castKRC (S.extendVF_cons x y)) _ _).trans (congrArg₂ (· * ·) e5 e4)

theorem headIntegral_smul (c : S.KRC) (f : S.Fn (n+1)) : headIntegral (c • f) = c • headIntegral f := by
  apply Fn.ext
  intro x
  rw [value_headIntegral, fibre_smul, Fn.integral_smul, Fn.value_smul, value_headIntegral]

theorem headIntegralIter_smul {p : ℕ} : ∀ (j : ℕ) (c : S.KRC) (f : S.Fn (p + j)),
    headIntegralIter j (c • f) = c • headIntegralIter j f
  | 0, _, _ => rfl
  | j+1, c, f => by
    show headIntegralIter j (headIntegral (c • f)) = c • headIntegralIter j (headIntegral f)
    rw [headIntegral_smul, headIntegralIter_smul j]

theorem withForm_add (ω : S.Form n) (f g : S.Fn n) : withForm ω (f + g) = withForm ω f + withForm ω g :=
  mul_add _ _ _

theorem withForm_smul (ω : S.Form n) (c : S.KRC) (f : S.Fn n) : withForm ω (c • f) = c • withForm ω f :=
  mul_smul_comm _ _ _

end Fn

variable (S : Setting M)

/-! ### The group law of `SL₂` in the coordinates `Ĝ` -/

/-- Integer polynomials in `z ∈ VF⁶` and `z⁻¹`. -/
abbrev Z6 := MvPolynomial (Fin ((((2+1)+2)+1) + (((2+1)+2)+1))) ℤ

/-- The coordinate `zᵢ`. -/
def zv (i : Fin (((2+1)+2)+1)) : Z6 := MvPolynomial.X (Fin.castAdd _ i)

/-- The inverse `zᵢ⁻¹`. -/
def zi (i : Fin (((2+1)+2)+1)) : Z6 := MvPolynomial.X (Fin.natAdd _ i)

/-- **`(u, v) ↦ (sec u · sec v)₀₀, ₀₁, ₁₀`** with `sec u = (u₀ u₁; u₂ (1 + u₁u₂)/u₀)`:
`(u₀v₀ + u₁v₂, u₀v₁ + u₁(1 + v₁v₂)/v₀, u₂v₀ + (1 + u₁u₂)v₂/u₀)`. -/
def mulZ : Fin (2+1) → Z6 :=
  ![zv 0 * zv 3 + zv 1 * zv 5, zv 0 * zv 4 + zv 1 * zi 3 * (1 + zv 4 * zv 5),
    zv 2 * zv 3 + zi 0 * (1 + zv 1 * zv 2) * zv 5]

/-- **`(x, a) ↦ (sec a · (sec x)⁻¹)₀₀, ₀₁, ₁₀`**, with `(sec x)⁻¹ = ((1 + x₁x₂)/x₀  -x₁; -x₂  x₀)`. -/
def convZ : Fin (2+1) → Z6 :=
  ![zv 3 * zi 0 * (1 + zv 1 * zv 2) - zv 4 * zv 2, zv 4 * zv 0 - zv 3 * zv 1,
    zv 5 * zi 0 * (1 + zv 1 * zv 2) - zi 3 * (1 + zv 4 * zv 5) * zv 2]

/-- An integer polynomial over `VF`. -/
abbrev intPoly (p : Z6) : MvPolynomial (Fin ((((2+1)+2)+1) + (((2+1)+2)+1))) (VFType (M := M)) :=
  MvPolynomial.map (Int.castRingHom (VFType (M := M))) p

theorem intPoly_coeff_mem (p : Z6) (d) : (((intPoly (M := M) p).coeff d)).val ∈ S.base.real := by
  rw [MvPolynomial.coeff_map]
  exact S.intCast_mem_base _

/-- **The product `(u, v) ↦ u v`** in the coordinates `Ĝ`. -/
def mulMap : S.VFPointMap ((2+1)+2) 2 :=
  S.ratVFPointMap (fun i => intPoly (mulZ i)) (fun i d => S.intPoly_coeff_mem _ d)

/-- **`(x, a) ↦ a x⁻¹`** in the coordinates `Ĝ`. -/
def convMap : S.VFPointMap ((2+1)+2) 2 :=
  S.ratVFPointMap (fun i => intPoly (convZ i)) (fun i d => S.intPoly_coeff_mem _ d)

/-- The projection `(x, a) ↦ a` onto the second block. -/
def projSecond : S.VFPointMap ((2+1)+2) 2 where
  toFun z := z ∘ (Fin.natAdd (2+1) : Fin (2+1) → Fin ((2+1)+(2+1)))
  map _ := mixedCoordinatePointMap (Fin.natAdd (2+1) : Fin (2+1) → Fin ((2+1)+(2+1))) id S.base.real
  map_val _ _ := rfl
  mem z i := S.extendVF_contains z ((Fin.natAdd (2+1) : Fin (2+1) → Fin ((2+1)+(2+1))) i)

/-- The coordinates of `mulMap`. -/
theorem mulMap_apply (z : Fin (((2+1)+2)+1) → VFType (M := M)) :
    S.mulMap.toFun z 0 = z 0 * z 3 + z 1 * z 5 ∧
    S.mulMap.toFun z 1 = z 0 * z 4 + z 1 * (z 3)⁻¹ * (1 + z 4 * z 5) ∧
    S.mulMap.toFun z 2 = z 2 * z 3 + (z 0)⁻¹ * (1 + z 1 * z 2) * z 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [mulMap, ratVFPointMap_apply, mulZ, zv, zi, MvPolynomial.eval_map, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one, Fin.append_left, Fin.append_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
/-- The coordinates of `convMap`. -/
theorem convMap_apply (z : Fin (((2+1)+2)+1) → VFType (M := M)) :
    S.convMap.toFun z 0 = z 3 * (z 0)⁻¹ * (1 + z 1 * z 2) - z 4 * z 2 ∧
    S.convMap.toFun z 1 = z 4 * z 0 - z 3 * z 1 ∧
    S.convMap.toFun z 2 = z 5 * (z 0)⁻¹ * (1 + z 1 * z 2) - (z 3)⁻¹ * (1 + z 4 * z 5) * z 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [convMap, ratVFPointMap_apply, convZ, zv, zi, MvPolynomial.eval_map, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one,
    Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]

/-- **`mulMap` is the product**: on `u₀ v₀ ≠ 0`, `mulMap (u, v)` are the coordinates of
`sec u · sec v`. -/
theorem mulMap_coords (z : Fin (((2+1)+2)+1) → VFType (M := M)) (h0 : z 0 ≠ 0) (h3 : z 3 ≠ 0) :
    SL2.coordsSL (SL2.secSL (z 0) (z 1) (z 2) h0 * SL2.secSL (z 3) (z 4) (z 5) h3) =
      (S.mulMap.toFun z 0, S.mulMap.toFun z 1, S.mulMap.toFun z 2) := by
  obtain ⟨e0, e1, e2⟩ := S.mulMap_apply z
  rw [e0, e1, e2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (SL2.secSL (z 0) (z 1) (z 2) h0 * SL2.secSL (z 3) (z 4) (z 5) h3) 0 0 = _
    rw [SL2.mul_apply']
    rfl
  · show (SL2.secSL (z 0) (z 1) (z 2) h0 * SL2.secSL (z 3) (z 4) (z 5) h3) 0 1 = _
    rw [SL2.mul_apply']
    show z 0 * z 4 + z 1 * ((1 + z 4 * z 5) / z 3) = _
    ring
  · show (SL2.secSL (z 0) (z 1) (z 2) h0 * SL2.secSL (z 3) (z 4) (z 5) h3) 1 0 = _
    rw [SL2.mul_apply']
    show z 2 * z 3 + (1 + z 1 * z 2) / z 0 * z 5 = _
    ring

/-- **`convMap` is `(x, a) ↦ a x⁻¹`**: on `x₀ a₀ ≠ 0`, `convMap (x, a)` are the coordinates of
`sec a · (sec x)⁻¹`. -/
theorem convMap_coords (z : Fin (((2+1)+2)+1) → VFType (M := M)) (h0 : z 0 ≠ 0) (h3 : z 3 ≠ 0) :
    SL2.coordsSL (SL2.secSL (z 3) (z 4) (z 5) h3 * (SL2.secSL (z 0) (z 1) (z 2) h0)⁻¹) =
      (S.convMap.toFun z 0, S.convMap.toFun z 1, S.convMap.toFun z 2) := by
  obtain ⟨e0, e1, e2⟩ := S.convMap_apply z
  rw [e0, e1, e2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (SL2.secSL (z 3) (z 4) (z 5) h3 * (SL2.secSL (z 0) (z 1) (z 2) h0)⁻¹) 0 0 = _
    rw [SL2.mul_apply', SL2.inv_apply_00, SL2.inv_apply_10]
    show z 3 * ((1 + z 1 * z 2) / z 0) + z 4 * -z 2 = _
    ring
  · show (SL2.secSL (z 3) (z 4) (z 5) h3 * (SL2.secSL (z 0) (z 1) (z 2) h0)⁻¹) 0 1 = _
    rw [SL2.mul_apply', SL2.inv_apply_01, SL2.inv_apply_11]
    show z 3 * -z 1 + z 4 * z 0 = _
    ring
  · show (SL2.secSL (z 3) (z 4) (z 5) h3 * (SL2.secSL (z 0) (z 1) (z 2) h0)⁻¹) 1 0 = _
    rw [SL2.mul_apply', SL2.inv_apply_00, SL2.inv_apply_10]
    show z 5 * ((1 + z 1 * z 2) / z 0) + (1 + z 4 * z 5) / z 3 * -z 2 = _
    ring
/-! ### The Haar form `τ(x, y, z) = rv(x)⁻¹` -/

/-- `τ(x, y, z) = rv(x)⁻¹` for `x ≠ 0`, `1` otherwise. -/
def tauFun (x : Fin (2+1) → VFType (M := M)) : CanonicalRV.RVSort M :=
  if x 0 = 0 then 1 else (CanonicalRV.encodedRv (x 0))⁻¹

theorem tauFun_ne_zero (x : Fin (2+1) → VFType (M := M)) : tauFun x ≠ 0 := by
  unfold tauFun
  split_ifs with h
  · exact one_ne_zero
  · exact inv_ne_zero ((RVOperations.rv_ne_zero _).mpr h)

section TauGamma

open SpecialTransformations.Section5

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

/-- `q ↦ (q.2 0, rv(q.1 k))`. -/
def coordPairMap (S0 : Set M) (k : Fin (2+1)) :
    Map (PresentedSet.univ (pointSpace (M := M) (2+1) 1) S0) (PresentedSet.univ (pointSpace (M := M) 0 2) S0) :=
  Map.ofCodes _
    (fun q => (Fin.elim0, ![q.2 0, CanonicalRV.encodedRv (q.1 k)]))
    (fun z => Sum.elim Fin.elim0 ![z (.inr 0), rvCode (z (.inl k))])
    (by
      intro i
      cases i with
      | inl i => exact i.elim0
      | inr i =>
        fin_cases i
        · exact rawProj (α := Fin (2+1) ⊕ Fin 1) S0 (Sum.inr 0)
        · exact rvCode_definable (α := Fin (2+1) ⊕ Fin 1) S0 (Sum.inl k))
    (by
      intro c
      refine ⟨fun i => i.elim0, fun i => ?_⟩
      fin_cases i
      · exact c.property.2 0
      · have hv : iVF (c.val (.inl k)) := by
          simpa [Function.comp_def, sortEval, iVF] using c.property.1 k
        show iRV (rvCode (c.val (.inl k)))
        rw [rvCode_eq _ hv]
        exact (CanonicalRV.encodedRv (⟨c.val (.inl k), hv⟩ : VF (M := M))).property)
    (by
      intro c
      refine Prod.ext (funext fun i => i.elim0) ?_
      funext i
      fin_cases i
      · rfl
      · apply Subtype.ext
        have hv : iVF (c.val (.inl k)) := by
          simpa [Function.comp_def, sortEval, iVF] using c.property.1 k
        show rvCode (c.val (.inl k)) = _
        exact rvCode_eq _ hv)

theorem coordPairMap_value (S0 : Set M) (k : Fin (2+1)) (q : PresentedSet.univ (pointSpace (M := M) (2+1) 1) S0) :
    (coordPairMap S0 k q).val = (Fin.elim0, ![q.val.2 0, CanonicalRV.encodedRv (q.val.1 k)]) := rfl

/-- The graph `{(a, b) : a = b⁻¹}` of the inverse of `RV`. -/
def rvInvGraph (S0 : Set M) : SpecialTransformations.DefinableGeometry.DefSet
    (SpecialTransformations.Section4.rawRVSpace (M := M) 2) S0 :=
  SpecialTransformations.Section4.rvDefSetOfCode S0 {z | z 0 = iRVInvFn (z 1)}
    ((Set.DefinableFun.proj LRV).ofPred_eq
      (((Set.DefinableFun.fun_symbol (L := LRV) (M := M) Fn.rvInv).of_empty (A := S0)).comp
        (g := fun z : Fin 2 → M => ![z 1]) (fun i => by fin_cases i; exact Set.DefinableFun.proj LRV)))

end TauGamma

theorem tau_gamma : SpecialTransformations.Section5.GammaSetDefinable S.base
    {q : SpecialTransformations.Section5.Point (M := M) (2+1) 1 | q.2 0 = tauFun q.1} := by
  have L := SpecialTransformations.Section5.gammaLogicInput S.base
  have hnz := gamma_mixed_coordinate_preimage (nzSet_gamma S.hc S.base S.codes ({0} : Finset (Fin (2+1))))
    (id : Fin (2+1) → Fin (2+1)) (Fin.elim0 : Fin 0 → Fin 1)
  have hone := gamma_mixed_coordinate_preimage (gamma_oneRV (S := S.codes) (B := S.base) S.hc)
    (Fin.elim0 : Fin 0 → Fin (2+1)) (id : Fin 1 → Fin 1)
  have hN : SpecialTransformations.Section5.GammaSetDefinable S.base
      {p : SpecialTransformations.Section5.Point (M := M) 0 2 |
        p.2 ∈ @SpecialTransformations.DefinableGeometry.DefSet.carrier LRV M
          (@CanonicalStructure.normalize M _) _ S.base.real
          (@rvInvGraph M (@CanonicalStructure.normalize M _) S.base.real)} := gamma_rv_set_of_real _
  have hG : SpecialTransformations.Section5.GammaSetDefinable S.base
      {p : SpecialTransformations.Section5.Point (M := M) 0 2 | p.2 ∈ (rvInvGraph S.base.real).carrier} := by
    convert hN using 1
    ext p
    change (p.2 0).val = @iRVInvFn M _ (p.2 1).val ↔
      (p.2 0).val = @iRVInvFn M (@CanonicalStructure.normalize M _) (p.2 1).val
    rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical S.hc]
  have hpre := L.preimage_real (coordPairMap S.base.real 0) hG
  have hA := L.inter hnz hpre
  have hB := L.sdiff hone hnz
  convert L.union hA hB using 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_diff]
  constructor
  · intro hq
    by_cases h0 : q.1 0 = 0
    · right
      refine ⟨?_, ?_⟩
      · show (q.2 0).val = iRVOne
        rw [hq, tauFun, if_pos h0, RVOperations.one_val]
      · show ¬ (q.1 ∈ (nzSet S.codes ({0} : Finset (Fin (2+1)))).carrier)
        rw [mem_nzSet]
        exact fun h => h 0 (by simp) h0
    · left
      refine ⟨?_, ⟨q, Set.mem_univ _⟩, rfl, ?_⟩
      · show q.1 ∈ (nzSet S.codes ({0} : Finset (Fin (2+1)))).carrier
        rw [mem_nzSet]
        intro i hi
        simp only [Finset.mem_singleton] at hi
        subst hi
        exact h0
      · rw [coordPairMap_value]
        change ((![q.2 0, CanonicalRV.encodedRv (q.1 0)] : Fin 2 → CanonicalRV.RVSort M) 0).val =
          iRVInvFn ((![q.2 0, CanonicalRV.encodedRv (q.1 0)] : Fin 2 → CanonicalRV.RVSort M) 1).val
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [hq, tauFun, if_neg h0, RVOperations.inv_val]
  · rintro (⟨hnz', a, ha, hd⟩ | ⟨hone', hnz'⟩)
    · have h0 : q.1 0 ≠ 0 := by
        have := (mem_nzSet _ _ _).mp hnz'
        exact this 0 (by simp)
      subst ha
      rw [coordPairMap_value] at hd
      have hd' : (a.val.2 0).val = iRVInvFn (CanonicalRV.encodedRv (a.val.1 0)).val := hd
      rw [tauFun, if_neg h0]
      exact Subtype.ext (hd'.trans (RVOperations.inv_val _).symm)
    · have h0 : q.1 0 = 0 := by
        by_contra h
        apply hnz'
        show q.1 ∈ (nzSet S.codes ({0} : Finset (Fin (2+1)))).carrier
        rw [mem_nzSet]
        intro i hi
        simp only [Finset.mem_singleton] at hi
        subst hi
        exact h
      rw [tauFun, if_pos h0]
      exact Subtype.ext (hone'.trans RVOperations.one_val.symm)

/-- **The Haar form `τ`** on `Ĝ` (Example 2.18). -/
def haarForm : S.Form 2 := ⟨tauFun, tauFun_ne_zero, S.tau_gamma⟩

/-! ### The chart `Ĝ = {x₀ ≠ 0}` -/

/-- All of `RV`, as a set of codes. -/
def rvUnivSet (S0 : Set M) : SpecialTransformations.DefinableGeometry.DefSet
    (SpecialTransformations.Section4.rawRVSpace (M := M) 1) S0 :=
  SpecialTransformations.Section4.rvDefSetOfCode S0 Set.univ Set.definable_univ

theorem rvUniv_gamma : SpecialTransformations.Section5.GammaSetDefinable S.base
    {p : SpecialTransformations.Section5.Point (M := M) 0 1 | p.2 ∈ (rvUnivSet S.codes).carrier} := by
  have hN : SpecialTransformations.Section5.GammaSetDefinable S.base
      {p : SpecialTransformations.Section5.Point (M := M) 0 1 |
        p.2 ∈ @SpecialTransformations.DefinableGeometry.DefSet.carrier LRV M
          (@CanonicalStructure.normalize M _) _ S.base.real
          (@rvUnivSet M (@CanonicalStructure.normalize M _) S.base.real)} := gamma_rv_set_of_real _
  convert hN using 1
  ext p
  exact ⟨fun _ => trivial, fun _ => trivial⟩

theorem rvNz1_gamma : SpecialTransformations.Section5.GammaSetDefinable S.base
    {p : SpecialTransformations.Section5.Point (M := M) 0 1 |
      p.2 ∈ (rvNonzeroSet S.codes ({0} : Finset (Fin 1))).carrier} := by
  have hN : SpecialTransformations.Section5.GammaSetDefinable S.base
      {p : SpecialTransformations.Section5.Point (M := M) 0 1 |
        p.2 ∈ @SpecialTransformations.DefinableGeometry.DefSet.carrier LRV M
          (@CanonicalStructure.normalize M _) _ S.base.real
          (@rvNonzeroSet M (@CanonicalStructure.normalize M _) S.base.real 1 ({0} : Finset (Fin 1)))} :=
    gamma_rv_set_of_real _
  convert hN using 1
  ext p
  change (∀ i ∈ ({0} : Finset (Fin 1)), (p.2 i).val ≠ @iRVZero M _) ↔
    (∀ i ∈ ({0} : Finset (Fin 1)), (p.2 i).val ≠ @iRVZero M (@CanonicalStructure.normalize M _))
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical S.hc]

/-- `(RV ∖ {0}, id, 1)`: its lift is `VF ∖ {0}`. -/
def nzD : S.DegOne :=
  ⟨rvNonzeroSet S.codes ({0} : Finset (Fin 1)), VolumeForm.one _, VolumeObjectGamma.idObject S.hc _ S.rvNz1_gamma⟩

/-- `(RV, id, 1)`: its lift is `VF`. -/
def allD : S.DegOne := ⟨rvUnivSet S.codes, VolumeForm.one _, VolumeObjectGamma.idObject S.hc _ S.rvUniv_gamma⟩

theorem mem_nzD_rv (a : VFType (M := M)) : ![CanonicalRV.encodedRv a] ∈ S.nzD.A.carrier ↔ a ≠ 0 := by
  show (∀ i ∈ ({0} : Finset (Fin 1)),
    ((![CanonicalRV.encodedRv a] : Fin 1 → CanonicalRV.RVSort M) i).val ≠ iRVZero) ↔ _
  simp only [Finset.mem_singleton, forall_eq, Matrix.cons_val_zero]
  exact not_congr (CanonicalRV.encodedRv_zero_iff a)

theorem mem_allD_rv (a : VFType (M := M)) : ![CanonicalRV.encodedRv a] ∈ S.allD.A.carrier := trivial

/-- **`1_Ĝ`**, the characteristic function of `Ĝ = {x₀ ≠ 0}`. -/
def ghatInd : S.Fn 2 := (S.tri S.nzD S.allD S.allD).fn

open Classical in
theorem ghatInd_value (x : Fin (2+1) → VFType (M := M)) :
    S.ghatInd.value x = if x 0 = 0 then 0 else 1 := by
  split_ifs with h
  · apply DegTriple.value_fn_not_mem
    rw [DegTriple.mem_dom]
    exact fun h' => (S.mem_nzD_rv _).mp h'.1 h
  · exact S.tri_value_one S.nzD S.allD S.allD x (one_value_eq _) (one_value_eq _) (one_value_eq _)
      (((S.tri S.nzD S.allD S.allD).mem_dom _).mpr ⟨(S.mem_nzD_rv _).mpr h, S.mem_allD_rv _, S.mem_allD_rv _⟩)

/-! ### The convolution on `G` -/

/-- **The integrand `(x, a) ↦ f(x) τ(x) g(a x⁻¹)`** on `Ĝ × Ĝ`. -/
def heckeIntegrand (f g : S.Fn 2) : S.Fn ((2+1)+2) :=
  (Fn.withForm S.haarForm f).pull (S.projFirst 2) * g.pull S.convMap

/-- **The convolution `a ↦ ∫_{x ∈ G} f(x) g(a x⁻¹)`** with the Haar form `τ` (unnormalized),
`x` integrated out by Fubini as for `Fn.conv`. -/
def heckeConv (f g : S.Fn 2) : S.Fn 2 :=
  Fn.headIntegral (Fn.headIntegralIter (p := 2+1) 2 (S.heckeIntegrand f g))

theorem value_heckeIntegrand (f g : S.Fn 2) (z : Fin (((2+1)+2)+1) → VFType (M := M)) :
    (S.heckeIntegrand f g).value z =
      krcExt ((S.projFirst 2).le z) ((Fn.withForm S.haarForm f).value ((S.projFirst 2).toFun z)) *
        krcExt (S.convMap.le z) (g.value (S.convMap.toFun z)) :=
  (Fn.value_mul _ _ z).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ z) (Fn.value_pull _ g z))

/-- `(f * g)(a)` is the integral over `S⟨a⟩` of a fibre of the integrand with all but one
coordinate of `x` integrated out. -/
theorem value_heckeConv (f g : S.Fn 2) (a : Fin (2+1) → VFType (M := M)) :
    (S.heckeConv f g).value a =
      ((Fn.headIntegralIter (p := 2+1) 2 (S.heckeIntegrand f g)).fibre a).integral :=
  Fn.value_headIntegral _ a

theorem heckeConv_add_left (f f' g : S.Fn 2) :
    S.heckeConv (f + f') g = S.heckeConv f g + S.heckeConv f' g := by
  rw [heckeConv, heckeIntegrand, Fn.withForm_add, Fn.pull_add, add_mul, Fn.headIntegralIter_add,
    Fn.headIntegral_add]
  rfl

theorem heckeConv_add_right (f g g' : S.Fn 2) :
    S.heckeConv f (g + g') = S.heckeConv f g + S.heckeConv f g' := by
  rw [heckeConv, heckeIntegrand, Fn.pull_add, mul_add, Fn.headIntegralIter_add, Fn.headIntegral_add]
  rfl

theorem heckeConv_smul_left (c : S.KRC) (f g : S.Fn 2) : S.heckeConv (c • f) g = c • S.heckeConv f g := by
  rw [heckeConv, heckeIntegrand, Fn.withForm_smul, Fn.pull_smul, smul_mul_assoc, Fn.headIntegralIter_smul,
    Fn.headIntegral_smul]
  rfl

theorem heckeConv_smul_right (c : S.KRC) (f g : S.Fn 2) : S.heckeConv f (c • g) = c • S.heckeConv f g := by
  rw [heckeConv, heckeIntegrand, Fn.pull_smul, mul_smul_comm, Fn.headIntegralIter_smul, Fn.headIntegral_smul]
  rfl

/-- **The convolution on `G`, cut off to `Ĝ`**: `1_Ĝ · heckeConv f g`. Off `Ĝ` the coordinate
formula for `a x⁻¹` takes junk values, so `heckeConv f g` there is not a convolution on `G`. -/
def heckeConvG (f g : S.Fn 2) : S.Fn 2 := S.ghatInd * S.heckeConv f g

theorem heckeConvG_add_left (f f' g : S.Fn 2) :
    S.heckeConvG (f + f') g = S.heckeConvG f g + S.heckeConvG f' g := by
  rw [heckeConvG, heckeConv_add_left, mul_add]; rfl

theorem heckeConvG_add_right (f g g' : S.Fn 2) :
    S.heckeConvG f (g + g') = S.heckeConvG f g + S.heckeConvG f g' := by
  rw [heckeConvG, heckeConv_add_right, mul_add]; rfl

theorem heckeConvG_smul_left (c : S.KRC) (f g : S.Fn 2) : S.heckeConvG (c • f) g = c • S.heckeConvG f g := by
  rw [heckeConvG, heckeConv_smul_left, mul_smul_comm]; rfl

theorem heckeConvG_smul_right (c : S.KRC) (f g : S.Fn 2) : S.heckeConvG f (c • g) = c • S.heckeConvG f g := by
  rw [heckeConvG, heckeConv_smul_right, mul_smul_comm]; rfl

/-- **The convolution on `G` is `KRC`-bilinear.** -/
def heckeBilin : S.Fn 2 →ₗ[S.KRC] S.Fn 2 →ₗ[S.KRC] S.Fn 2 :=
  LinearMap.mk₂ S.KRC S.heckeConvG S.heckeConvG_add_left S.heckeConvG_smul_left S.heckeConvG_add_right
    S.heckeConvG_smul_right

/-! ### Coefficients in `KRC[𝐥⁻¹]` and the normalized convolution -/

/-- The powers of `𝐥`. -/
abbrev ellPowers : Submonoid S.KRC := Submonoid.powers S.ell

/-- **`KRC[𝐥⁻¹]`**, the localization of `KRC` at `𝐥`. -/
abbrev KRCl := Localization S.ellPowers

/-- **`fn(G, KRC[𝐥⁻¹])`** in the coordinates `Ĝ`: `fn(Ĝ, KRC) ⊗ KRC[𝐥⁻¹]`, the localization of
the `KRC`-module `fn(VF³, KRC)` at the powers of `𝐥`. -/
abbrev GFn := LocalizedModule S.ellPowers (S.Fn 2)

/-- `𝐥` as an element of its powers. -/
def ellElem : S.ellPowers := ⟨S.ell, 1, pow_one _⟩

theorem heckeMul_key (a b x y : S.KRC) (F G : S.Fn 2) :
    (a * b * ((S.ellElem : S.KRC) * x * y)) • S.heckeBilin F G =
      (S.ellElem : S.KRC) • S.heckeBilin ((a * x) • F) ((b * y) • G) := by
  have e1 : a * b * ((S.ellElem : S.KRC) * x * y) = (S.ellElem : S.KRC) * ((a * x) * (b * y)) := by ring
  have e2 : S.heckeBilin ((a * x) • F) ((b * y) • G) = ((a * x) * (b * y)) • S.heckeBilin F G :=
    (LinearMap.map_smul₂ S.heckeBilin (a * x) F ((b * y) • G)).trans
      ((congrArg ((a * x) • ·) (map_smul (S.heckeBilin F) (b * y) G)).trans (smul_smul _ _ _))
  exact ((congrArg (· • S.heckeBilin F G) e1).trans (smul_smul _ _ _).symm).trans
    (congrArg ((S.ellElem : S.KRC) • ·) e2.symm)

theorem heckeMul_wd (p q p' q' : S.Fn 2 × S.ellPowers) (hp : p ≈ p') (hq : q ≈ q') :
    LocalizedModule.mk (S.heckeBilin p.1 q.1) (S.ellElem * p.2 * q.2) =
      LocalizedModule.mk (S.heckeBilin p'.1 q'.1) (S.ellElem * p'.2 * q'.2) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  have hu' : ((u : S.KRC) * p'.2) • p.1 = ((u : S.KRC) * p.2) • p'.1 := by
    simpa only [Submonoid.smul_def, smul_smul] using hu
  have hv' : ((v : S.KRC) * q'.2) • q.1 = ((v : S.KRC) * q.2) • q'.1 := by
    simpa only [Submonoid.smul_def, smul_smul] using hv
  apply LocalizedModule.mk_eq.mpr
  refine ⟨u * v, ?_⟩
  simp only [Submonoid.smul_def, Submonoid.coe_mul, smul_smul]
  exact (S.heckeMul_key _ _ _ _ _ _).trans
    ((congrArg₂ (fun F G => (S.ellElem : S.KRC) • S.heckeBilin F G) hu' hv').trans
      (S.heckeMul_key _ _ _ _ _ _).symm)

/-- **The normalized convolution** `(f/s) * (g/t) = 𝐥⁻¹ (f * g)/(s t)`, that is
`(f * g)(a) = 𝐥⁻¹ ∫_{x ∈ G} f(x) g(a x⁻¹)` with the Haar form. -/
def heckeMul (x y : S.GFn) : S.GFn :=
  LocalizedModule.liftOn₂ x y
    (fun p q => LocalizedModule.mk (S.heckeBilin p.1 q.1) (S.ellElem * p.2 * q.2)) S.heckeMul_wd

theorem heckeMul_mk (f g : S.Fn 2) (s t : S.ellPowers) :
    S.heckeMul (LocalizedModule.mk f s) (LocalizedModule.mk g t) =
      LocalizedModule.mk (S.heckeConvG f g) (S.ellElem * s * t) :=
  LocalizedModule.liftOn₂_mk _ _ _ _ _ _

/-! ### Bounded and `I`-bi-invariant functions -/

/-- **Bounded support on `G`**: the matrices `(x y; z (1 + yz)/x)`, `(x, y, z) ∈ supp f`, have
bounded entries. -/
def HasBoundedSupportG (f : S.Fn 2) : Prop :=
  ∃ β : Values.Gamma (M := M), ∀ x ∈ f.support,
    InClosedPolydisc β x ∧ β.val ≤ Values.vrv (CanonicalRV.encodedRv ((1 + x 1 * x 2) / x 0))

/-- The bounded functions on `G`. -/
def boundedGSubmodule : Submodule S.KRC (S.Fn 2) where
  carrier := {f | S.HasBoundedSupportG f}
  add_mem' := by
    rintro f g ⟨β₁, h₁⟩ ⟨β₂, h₂⟩
    refine ⟨min β₁ β₂, fun x hx => ?_⟩
    have hm₁ : (min β₁ β₂).val ≤ β₁.val := min_le_left β₁ β₂
    have hm₂ : (min β₁ β₂).val ≤ β₂.val := min_le_right β₁ β₂
    by_cases hfx : f.value x = 0
    · have hgx : g.value x ≠ 0 := fun h => hx (by rw [Fn.value_add, hfx, h, add_zero])
      exact ⟨fun i => le_trans hm₂ ((h₂ x hgx).1 i), le_trans hm₂ (h₂ x hgx).2⟩
    · exact ⟨fun i => le_trans hm₁ ((h₁ x hfx).1 i), le_trans hm₁ (h₁ x hfx).2⟩
  zero_mem' := ⟨1, fun x hx => absurd (Fn.value_zero x) hx⟩
  smul_mem' := by
    rintro c f ⟨β, h⟩
    exact ⟨β, fun x hx => h x fun h0 => hx (by rw [Fn.value_smul, h0, mul_zero])⟩

/-- **Right `I`-invariance**: `f(a i) = f(a)` for `a ∈ Ĝ` and `i ∈ I` with `a i ∈ Ĝ`. -/
def IsRightIwahoriInv (f : S.Fn 2) : Prop :=
  ∀ z : Fin (((2+1)+2)+1) → VFType (M := M), z 0 ≠ 0 →
    (∃ h : z 3 ≠ 0, SL2.secSL (z 3) (z 4) (z 5) h ∈ SL2.iwahoriSL val) →
      S.mulMap.toFun z 0 ≠ 0 → (f.pull S.mulMap).value z = (f.pull (S.projFirst 2)).value z

/-- **Left `I`-invariance**: `f(i a) = f(a)` for `i ∈ I` and `a ∈ Ĝ` with `i a ∈ Ĝ`. -/
def IsLeftIwahoriInv (f : S.Fn 2) : Prop :=
  ∀ z : Fin (((2+1)+2)+1) → VFType (M := M), z 3 ≠ 0 →
    (∃ h : z 0 ≠ 0, SL2.secSL (z 0) (z 1) (z 2) h ∈ SL2.iwahoriSL val) →
      S.mulMap.toFun z 0 ≠ 0 → (f.pull S.mulMap).value z = (f.pull S.projSecond).value z

/-- The right `I`-invariant functions. -/
def rightInvSubmodule : Submodule S.KRC (S.Fn 2) where
  carrier := {f | S.IsRightIwahoriInv f}
  add_mem' := fun {f g} hf hg z h0 hi h1 => by
    rw [Fn.pull_add, Fn.pull_add, Fn.value_add, Fn.value_add, hf z h0 hi h1, hg z h0 hi h1]
  zero_mem' := fun z _ _ _ => by rw [Fn.pull_zero, Fn.pull_zero]
  smul_mem' := fun c f hf z h0 hi h1 => by
    rw [Fn.pull_smul, Fn.pull_smul, Fn.value_smul, Fn.value_smul, hf z h0 hi h1]

/-- The left `I`-invariant functions. -/
def leftInvSubmodule : Submodule S.KRC (S.Fn 2) where
  carrier := {f | S.IsLeftIwahoriInv f}
  add_mem' := fun {f g} hf hg z h0 hi h1 => by
    rw [Fn.pull_add, Fn.pull_add, Fn.value_add, Fn.value_add, hf z h0 hi h1, hg z h0 hi h1]
  zero_mem' := fun z _ _ _ => by rw [Fn.pull_zero, Fn.pull_zero]
  smul_mem' := fun c f hf z h0 hi h1 => by
    rw [Fn.pull_smul, Fn.pull_smul, Fn.value_smul, Fn.value_smul, hf z h0 hi h1]

/-- **Supported in `Ĝ`**: `f` vanishes where `x₀ = 0`. A function on `G` is a function on `Ĝ`; this
fixes its values on the rest of `VF³`. -/
def IsSupportedGhat (f : S.Fn 2) : Prop := ∀ x : Fin (2+1) → VFType (M := M), x 0 = 0 → f.value x = 0

/-- The functions supported in `Ĝ`. -/
def ghatSubmodule : Submodule S.KRC (S.Fn 2) where
  carrier := {f | S.IsSupportedGhat f}
  add_mem' := fun {f g} hf hg x hx => by rw [Fn.value_add, hf x hx, hg x hx, add_zero]
  zero_mem' := fun x _ => Fn.value_zero x
  smul_mem' := fun c f hf x hx => by rw [Fn.value_smul, hf x hx, mul_zero]

/-- The bounded `I`-bi-invariant functions on `G`, as functions in `fn(VF³, KRC)` supported in `Ĝ`. -/
def biInvSubmodule : Submodule S.KRC (S.Fn 2) :=
  S.boundedGSubmodule ⊓ S.ghatSubmodule ⊓ S.leftInvSubmodule ⊓ S.rightInvSubmodule

/-- **`C_c(I \ G / I)`** (Example 2.18): the bounded `I`-bi-invariant functions in
`fn(G, KRC[𝐥⁻¹])`, as a `KRC[𝐥⁻¹]`-submodule. Its multiplication is `heckeMul`; that it is
closed under it, associative and unital is not claimed here. -/
abbrev heckeModule : Submodule S.KRCl S.GFn := Submodule.localized S.ellPowers S.biInvSubmodule

/-- **`1_I`**, the characteristic function of `Î = 𝒰 × 𝒪 × 𝔪` (form `1`). -/
def iwahoriInd : S.Fn 2 := (S.tri S.unitsD S.coneD S.coneD).fn + (S.tri S.unitsD S.unitsD S.coneD).fn

/-- **The element `1_I` of `fn(G, KRC[𝐥⁻¹])`**, the unit stated by Example 2.18. -/
def heckeUnit : S.GFn := LocalizedModule.mk S.iwahoriInd 1

/-- `1_I` is the characteristic function of `Î`. -/
theorem iwahoriInd_value (x : Fin (2+1) → VFType (M := M)) :
    S.iwahoriInd.value x = if val (x 0) = 1 ∧ val (x 1) ≤ 1 ∧ val (x 2) < 1 then 1 else 0 := by
  rw [iwahoriInd, Fn.value_add]
  split_ifs with hx
  · obtain ⟨h0, h1, h2⟩ := hx
    rcases lt_or_eq_of_le h1 with h1 | h1
    · have hA : SpecialTransformations.Section4.tupleRV x ∈
          (S.tri S.unitsD S.coneD S.coneD).obj.val.underlying.obj.domain.carrier :=
        ((S.tri S.unitsD S.coneD S.coneD).mem_dom _).mpr ⟨(mem_unitsRV_rv _ _).mpr h0,
          (mem_positiveRV_rv _ _).mpr h1, (mem_positiveRV_rv _ _).mpr h2⟩
      have hB : SpecialTransformations.Section4.tupleRV x ∉
          (S.tri S.unitsD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier := by
        rw [DegTriple.mem_dom]
        rintro ⟨_, hu, _⟩
        exact absurd ((mem_unitsRV_rv _ _).mp hu) (ne_of_lt h1)
      rw [S.tri_value_one S.unitsD S.coneD S.coneD x (one_value_eq _) (one_value_eq _) (one_value_eq _) hA,
        (S.tri S.unitsD S.unitsD S.coneD).value_fn_not_mem hB]
      exact add_zero _
    · have hA : SpecialTransformations.Section4.tupleRV x ∈
          (S.tri S.unitsD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier :=
        ((S.tri S.unitsD S.unitsD S.coneD).mem_dom _).mpr ⟨(mem_unitsRV_rv _ _).mpr h0,
          (mem_unitsRV_rv _ _).mpr h1, (mem_positiveRV_rv _ _).mpr h2⟩
      have hB : SpecialTransformations.Section4.tupleRV x ∉
          (S.tri S.unitsD S.coneD S.coneD).obj.val.underlying.obj.domain.carrier := by
        rw [DegTriple.mem_dom]
        rintro ⟨_, hu, _⟩
        exact absurd ((mem_positiveRV_rv _ _).mp hu) (by rw [h1]; exact lt_irrefl 1)
      rw [S.tri_value_one S.unitsD S.unitsD S.coneD x (one_value_eq _) (one_value_eq _) (one_value_eq _) hA,
        (S.tri S.unitsD S.coneD S.coneD).value_fn_not_mem hB]
      exact zero_add _
  · have hA : SpecialTransformations.Section4.tupleRV x ∉
        (S.tri S.unitsD S.coneD S.coneD).obj.val.underlying.obj.domain.carrier := by
      rw [DegTriple.mem_dom]
      rintro ⟨h0, h1, h2⟩
      exact hx ⟨(mem_unitsRV_rv _ _).mp h0, ((mem_positiveRV_rv _ _).mp h1).le, (mem_positiveRV_rv _ _).mp h2⟩
    have hB : SpecialTransformations.Section4.tupleRV x ∉
        (S.tri S.unitsD S.unitsD S.coneD).obj.val.underlying.obj.domain.carrier := by
      rw [DegTriple.mem_dom]
      rintro ⟨h0, h1, h2⟩
      exact hx ⟨(mem_unitsRV_rv _ _).mp h0, ((mem_unitsRV_rv _ _).mp h1).le, (mem_positiveRV_rv _ _).mp h2⟩
    rw [(S.tri S.unitsD S.coneD S.coneD).value_fn_not_mem hA,
      (S.tri S.unitsD S.unitsD S.coneD).value_fn_not_mem hB]
    exact add_zero _

/-- `1_I` is supported in `Ĝ`. -/
theorem iwahoriInd_mem_ghat : S.iwahoriInd ∈ S.ghatSubmodule := by
  intro x hx
  rw [iwahoriInd_value, if_neg]
  rintro ⟨h0, _, _⟩
  exact ne_zero_of_val_eq_one h0 hx

end Setting

end FourierSection2
