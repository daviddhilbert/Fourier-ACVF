import FourierSection5.Predistribution

/-!
# The kernel of a regular predistribution

For an almost integrable representative `g` over a setting `U` and `γ ∈ Γ(U)`, the function
`a ↦ ∫_{𝔬(a, γ)} g` on `VF^{m+1}` is represented over `U` by `regRep U γ g = ∫_y K(y, -)` with
`K(y, a, d) = 𝟙_{𝔬(0, γ)}(y - a) g(y, d)` (`regK`). Its slice at a point `a` definable over `T ≥ U` is
`restrA T 𝔬(a, γ) g` (`kslice_regK`), so its value at `a` is `∫_{𝔬(a, γ)} g` (`valK_regRep`), and it is an
almost integrable representative (`almostIntRep_regRep`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3 FourierSection4

namespace FourierSection5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {m : ℕ}

/-- The terms of `(y, a, d) ↦ y - a`. -/
def diffTm (m : ℕ) : Fin (m+1) → PTm M ((m+1) + (m+1) + 1) := fun i =>
  PTm.sub (PTm.proj ⟨i.val, by omega⟩) (PTm.proj ⟨m + 1 + i.val, by omega⟩)

variable (U : Setting M)

/-- **`(y, a, d) ↦ y - a`.** -/
def diffPM (m : ℕ) : U.VFPointMap ((m+1) + (m+1)) m :=
  ptmPointMap U (diffTm m) (fun _ => ⟨trivial, trivial⟩)

/-- The indices of `(y, d)` in `(y, a, d)`. -/
def ydIdx (m : ℕ) : Fin (m+1+1) → Fin ((m+1) + (m+1) + 1) :=
  Fin.lastCases (Fin.last _) (fun i => ⟨i.val, by omega⟩)

/-- **`(y, a, d) ↦ (y, d)`.** -/
def selYD (m : ℕ) : U.VFPointMap ((m+1) + (m+1)) (m+1) := selPointMap U (ydIdx m)

/-- **`K(y, a, d) = 𝟙_{𝔬(0, γ)}(y - a) g(y, d)`.** -/
def regK (γ : Values.Gamma (M := M)) (hγ : γ ∈ U.base.gamma) (g : U.Fn (m+1)) : U.Fn ((m+1) + (m+1)) :=
  (ballPoly U γ hγ (m := m)).pull (diffPM U m) * g.pull (selYD U m)

/-- **`a ↦ ∫_{𝔬(a, γ)} g`**, represented over `U`. -/
def regRep (γ : Values.Gamma (M := M)) (hγ : γ ∈ U.base.gamma) (g : U.Fn (m+1)) : U.Fn (m+1) :=
  Fn.headIntegralIter (m+1) (regK U γ hγ g)

variable {U}

theorem diffPM_apply (z : Fin ((m+1) + (m+1) + 1) → VFType (M := M)) (i : Fin (m+1)) :
    (diffPM U m).toFun z i = z ⟨i.val, by omega⟩ - z ⟨m + 1 + i.val, by omega⟩ := rfl

theorem selYD_castSucc (z : Fin ((m+1) + (m+1) + 1) → VFType (M := M)) (i : Fin (m+1)) :
    (selYD U m).toFun z i.castSucc = z ⟨i.val, by omega⟩ := by
  show z (ydIdx m i.castSucc) = _
  rw [ydIdx, Fin.lastCases_castSucc]

theorem selYD_last (z : Fin ((m+1) + (m+1) + 1) → VFType (M := M)) :
    (selYD U m).toFun z (Fin.last _) = z (Fin.last _) := by
  show z (ydIdx m (Fin.last _)) = _
  rw [ydIdx, Fin.lastCases_last]

theorem regK_value (γ : Values.Gamma (M := M)) (hγ : γ ∈ U.base.gamma) (g : U.Fn (m+1))
    (z : Fin ((m+1) + (m+1) + 1) → VFType (M := M)) :
    (regK U γ hγ g).value z = (if InPoly γ ((diffPM U m).toFun z) then 1 else 0) *
      krcExt ((selYD U m).le z) (g.value ((selYD U m).toFun z)) :=
  (Fn.value_mul _ _ z).trans (congrArg₂ (· * ·) (ballPoly_pull_value γ hγ _ z) (Fn.value_pull _ _ z))

/-- **The slice of `K` at `a` is `𝟙_{𝔬(a, γ)} g`.** -/
theorem kslice_regK {T : Setting M} (h : U.Le T) (γ : Values.Gamma (M := M)) (hγ : γ ∈ U.base.gamma)
    (g : U.Fn (m+1)) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) :
    kslice h (regK U γ hγ g) a ha = restrA T (ballT T a ha γ (h.gamma hγ)) (baseChangeFn h g) := by
  apply Fn.ext
  intro w
  have hins : ∀ i, (diffPM U m).toFun ((kinsPM T a ha).toFun w) i - 0 = w i.castSucc - a i := fun i => by
    rw [sub_zero, diffPM_apply, kinsPM, ptmPointMap_apply, ptmPointMap_apply]
    unfold kinsTm
    have h1 : i.val < m+1 := i.isLt
    have h2 : ¬ (m + 1 + i.val < m+1) := by omega
    have h3 : m + 1 + i.val < (m+1) + (m+1) := by omega
    rw [dif_pos h1, dif_neg h2, dif_pos h3]
    have e : (⟨m + 1 + i.val - (m+1), by omega⟩ : Fin (m+1)) = i := Fin.ext (by simp)
    rw [e]
    rfl
  have hsel : (selYD U m).toFun ((kinsPM T a ha).toFun w) = w := by
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [selYD_last, kinsPM, ptmPointMap_apply]
      unfold kinsTm
      have h1 : ¬ ((Fin.last ((m+1) + (m+1))).val < m+1) := by rw [Fin.val_last]; omega
      have h2 : ¬ ((Fin.last ((m+1) + (m+1))).val < (m+1) + (m+1)) := by rw [Fin.val_last]; omega
      rw [dif_neg h1, dif_neg h2]
      rfl
    | cast i =>
      rw [selYD_castSucc, kinsPM, ptmPointMap_apply]
      unfold kinsTm
      have h1 : (⟨i.val, by omega⟩ : Fin ((m+1) + (m+1) + 1)).val < m+1 := i.isLt
      rw [dif_pos h1]
      rfl
  have L : (kslice h (regK U γ hγ g) a ha).value w =
      krcExt (FourierSection3.Le.trans' (extendVF_mono h _) ((kinsPM T a ha).le w))
        ((regK U γ hγ g).value ((kinsPM T a ha).toFun w)) :=
    (Fn.value_pull _ _ w).trans ((congrArg _ (value_baseChangeFn h _ _)).trans (krcExt_comp _ _ _))
  rw [L, regK_value, restrA_value]
  by_cases hw : ∀ i, γ.val < vval (w i.castSucc - a i)
  · have c1 : InPoly γ ((diffPM U m).toFun ((kinsPM T a ha).toFun w)) := fun i => by rw [hins]; exact hw i
    have c2 : (selInit T m).toFun w ∈ (ballT T a ha γ (h.gamma hγ)).carrier := hw
    have e1 : (if InPoly γ ((diffPM U m).toFun ((kinsPM T a ha).toFun w)) then
        (1 : (U.extendVF ((kinsPM T a ha).toFun w)).KRC) else 0) = 1 := if_pos c1
    have e2 : (if (selInit T m).toFun w ∈ (ballT T a ha γ (h.gamma hγ)).carrier then
        (1 : (T.extendVF w).KRC) else 0) = 1 := if_pos c2
    simp only [e1, e2, one_mul]
    exact (krcExt_comp _ _ _).trans ((krcExt_value_congr U g hsel _ _).trans (value_baseChangeFn h g w).symm)
  · have c1 : ¬ InPoly γ ((diffPM U m).toFun ((kinsPM T a ha).toFun w)) := fun hc =>
      hw fun i => by have := hc i; rwa [hins] at this
    have c2 : ¬ (selInit T m).toFun w ∈ (ballT T a ha γ (h.gamma hγ)).carrier := hw
    have e1 : (if InPoly γ ((diffPM U m).toFun ((kinsPM T a ha).toFun w)) then
        (1 : (U.extendVF ((kinsPM T a ha).toFun w)).KRC) else 0) = 0 := if_neg c1
    have e2 : (if (selInit T m).toFun w ∈ (ballT T a ha γ (h.gamma hγ)).carrier then
        (1 : (T.extendVF w).KRC) else 0) = 0 := if_neg c2
    simp only [e1, e2, zero_mul, map_zero]

/-- **`regRep` is an almost integrable representative.** -/
theorem almostIntRep_regRep (γ : Values.Gamma (M := M)) (hγ : γ ∈ U.base.gamma) {g : U.Fn (m+1)}
    (hg : AlmostIntRep U g) : AlmostIntRep U (regRep U γ hγ g) := by
  refine ⟨?_, fun δ => ?_⟩
  · refine LastInv.headIntegralIter (m+1) (LastInv.mul (LastInv.pull_ignoreLast _ (fun x x' hin => ?_) _)
      (LastInv.pull_shift _ (fun x x' e hin hl => ⟨fun i => ?_, ?_⟩) hg.1))
    · funext i
      rw [diffPM_apply, diffPM_apply]
      have e1 := hin ⟨i.val, by omega⟩
      have e2 := hin ⟨m + 1 + i.val, by omega⟩
      simp only [Fin.castSucc_mk] at e1 e2
      rw [e1, e2]
    · rw [selYD_castSucc, selYD_castSucc]
      have e1 := hin ⟨i.val, by omega⟩
      simp only [Fin.castSucc_mk] at e1
      exact e1
    · rw [selYD_last, selYD_last, hl]
  · obtain ⟨ε, hε⟩ := hg.2 (min γ δ)
    refine ⟨ε, fun z hz hl => ?_⟩
    refine Fn.headIntegralIter_vanish (fun t : Fin (m+1+1) → VFType (M := M) =>
      (∀ i : Fin (m+1), δ.val < vval (t i.castSucc)) ∧ ¬ ε.val < vval (t (Fin.last (m+1)))) (m+1)
      (regK U γ hγ g) (fun w hw => ?_) z ⟨hz, hl⟩
    rw [regK_value]
    by_cases hp : InPoly γ ((diffPM U m).toFun w)
    · have hv : g.value ((selYD U m).toFun w) = 0 := by
        apply hε
        · intro i
          rw [selYD_castSucc]
          have hb := hw.1 i
          rw [Fn.tailN_apply] at hb
          have hpi := hp i
          rw [sub_zero, diffPM_apply] at hpi
          have e : w ⟨i.val, by omega⟩ = (w ⟨i.val, by omega⟩ - w ⟨m + 1 + i.val, by omega⟩) +
              w ⟨m + 1 + i.val, by omega⟩ := by ring
          rw [e]
          have e2 : (⟨m + 1 + (i.castSucc : Fin (m+1+1)).val, by omega⟩ : Fin ((m+1) + (m+1) + 1)) =
              ⟨m + 1 + i.val, by omega⟩ := Fin.ext (by simp)
          rw [e2] at hb
          exact lt_vval_add (lt_of_le_of_lt (show (min γ δ).val ≤ γ.val from min_le_left γ δ) hpi)
            (lt_of_le_of_lt (show (min γ δ).val ≤ δ.val from min_le_right γ δ) hb)
        · rw [selYD_last]
          have hb := hw.2
          rw [Fn.tailN_apply] at hb
          have e2 : (⟨m + 1 + (Fin.last (m+1) : Fin (m+1+1)).val, by omega⟩ : Fin ((m+1) + (m+1) + 1)) =
              Fin.last _ := Fin.ext (by simp)
          rw [e2] at hb
          exact hb
      rw [hv, map_zero, mul_zero]
    · rw [if_neg hp, zero_mul]

end FourierSection5
