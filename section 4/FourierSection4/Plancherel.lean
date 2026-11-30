import FourierSection4.SchwartzConv

/-!
# Theorem 4.13 (Plancherel) and its classical form, on `𝒮_n`

The integrals are evaluations at the definable point `0`:

* `valueAt_fourierRep_zero`: `f̂(0) = ∫ f`, exactly on representatives;
* `valueAt_convRep_zero`: `(a * b)(0) = ∫ a(x) b(-x)`, exactly on representatives (the integrand of
  the convolution at `0` is that of `mulRep A (B(-·))` in the same coordinates).

With Corollary 4.12 this gives, for `f, g ∈ 𝒮_n`:

* **Theorem 4.13** (`plancherel`): `∫ f g = ∫ f̂ · ĝ(-·)`, and `ĝ(-·) = (ǧ)^`
  (`fourierRep_pull_negPM`), which is the paper's `∫ f g = ∫ f̂ (ǧ)^`;
* **the classical form** (`plancherel_classical`): `∫ f̂ g = ∫ f ĝ`.

The paper states Theorem 4.13 for `f, f̂, g ∈ ifn^b`; that generality needs Theorem 4.6 almost
everywhere, hence Lemma B; it is proved in `PlancherelGeneral`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

theorem zero_mem' {T : Setting M} {m : ℕ} : ∀ _i : Fin (m+1), (0 : VFType (M := M)).val ∈ T.base.real :=
  fun _ => zero_mem_base T

/-! ### `f̂(0) = ∫ f` -/

theorem twistRep_zero {m : ℕ} (X : S.Fn (m+1)) : twistRep S (fun _ => 0) zero_mem' X = X := by
  refine (pull_pull_eq' X (selPointMap S (id : Fin (m+1+1) → Fin (m+1+1))) (selPointMap S id) (twistPM S _ zero_mem')
    (fun z => ?_)).symm.trans ?_
  · funext k
    cases k using Fin.lastCases with
    | last => rw [twistPM_last]; simp only [mul_zero, Finset.sum_const_zero, sub_zero]; rfl
    | cast i => rw [twistPM_castSucc]; rfl
  · rw [pull_selId, pull_selId]

/-- **`f̂(0) = ∫ f`**, exactly on representatives. -/
theorem valueAt_fourierRep_zero {m : ℕ} (X : S.Fn (m+1)) :
    valueAt S (fun _ => 0) zero_mem' (fourierRep S X) = lebIter (m+1) X := by
  rw [valueAt_fourierRep_of_mem, twistRep_zero]

/-! ### `(a * b)(0) = ∫ a(x) b(-x)` -/

theorem selBY_appendPt_zero {m : ℕ} (z : Fin (m+1+1) → VFType (M := M)) (d : Fin (0+1) → VFType (M := M)) :
    (projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) z
      (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))) =
      (pairPM S m).toFun (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) z (d 0)) := by
  funext k
  show appendPt (appendArity (m+1) (m+1)) z _ (idxBY m k) = _
  cases k using Fin.lastCases with
  | last =>
    rw [idxBY_last, appendPt_lt _ _ _ _ (by simp), pairPM_last]
    exact (Fin.snoc_castSucc (α := fun _ => VFType (M := M)) (p := z) (x := d 0) 0).symm
  | cast i =>
    rw [idxBY_castSucc, appendPt_lt _ _ _ _ (by first | omega | (simp [convN] <;> omega)), pairPM_castSucc, Fin.succ_castSucc,
      Fin.snoc_castSucc]
    rfl

theorem diffADBY_appendPt_zero {m : ℕ} (z : Fin (m+1+1) → VFType (M := M)) (d : Fin (0+1) → VFType (M := M)) :
    (diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) z
      (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))) =
      (negPM S m).toFun ((shiftPointMap S m).toFun (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) z (d 0))) := by
  funext k
  show appendPt (appendArity (m+1) (m+1)) z _ (idxAD m k) - appendPt (appendArity (m+1) (m+1)) z _ (idxBY m k) = _
  cases k using Fin.lastCases with
  | last =>
    rw [idxAD_last, idxBY_last, negPM_last, shiftPointMap_last,
      appendPt_ge _ _ _ _ (by simp [convN]), appendPt_lt _ _ _ _ (by simp)]
    rw [show (⟨(Fin.last (convN m)).val - (m+1+1), by simp [convN]⟩ : Fin (m+1+1)) = Fin.last (m+1) from
      Fin.ext (by simp [convN]), Fin.snoc_last, Fin.snoc_last]
    congr 1
  | cast i =>
    rw [idxAD_castSucc, idxBY_castSucc, negPM_castSucc, shiftPointMap_castSucc,
      appendPt_ge _ _ _ _ (by first | omega | (simp [convN] <;> omega)), appendPt_lt _ _ _ _ (by first | omega | (simp [convN] <;> omega))]
    rw [show (⟨m + 2 + i.val - (m+1+1), by omega⟩ : Fin (m+1+1)) = i.castSucc from Fin.ext (by first | omega | (simp [convN] <;> omega)),
      Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, zero_sub]
    rfl

/-- **`(a * b)(0) = ∫ a(x) b(-x)`**, exactly on representatives. -/
theorem valueAt_convRep_zero {m : ℕ} (A B : S.Fn (m+1)) :
    valueAt S (fun _ => 0) zero_mem' (convRep S A B) = lebIter (m+1) (mulRep S A (B.pull (negPM S m))) := by
  unfold convRep mulRep valueAt
  rw [Fn.pull_smul, lebIter_smul]
  congr 1
  apply Fn.ext
  intro d
  have h1 : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))).Le (S.extendVF d) :=
    S.le_extendVF_of_mem _ _ (snoc_mem' _ _ (fun _ => (S.le_extendVF d).real (zero_mem_base S)) (S.extendVF_contains d 0))
  have hpt : (prependPM S (fun _ => 0) zero_mem').toFun d = (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0)) := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [prependPM_last, Fin.snoc_last]
    | cast i => rw [prependPM_castSucc, Fin.snoc_castSucc]
  have hfib : baseChangeFn h1 (fixTail S (convK S A B) (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))) = fixLast S (mulK S A (B.pull (negPM S m))) d := by
    apply Fn.ext
    intro z
    have Q1 : (S.extendVF (appendPt (appendArity (m+1) (m+1)) z (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0)))).Le ((S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))).extendVF z) :=
      appendPt_le (FourierSection3.Le.trans' (S.le_extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))) ((S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))).le_extendVF z)) _ z (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))
        ((S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))).extendVF_contains z) (fun i => ((S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))).le_extendVF z).real (S.extendVF_contains (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0)) i))
    have P0 : (S.extendVF (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) z (d 0))).Le ((S.extendVF d).extendVF z) :=
      snoc_le (FourierSection3.Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF z)) z (d 0)
        ((S.extendVF d).extendVF_contains z) (((S.extendVF d).le_extendVF z).real (S.extendVF_contains d 0))
    have e1 := selBY_appendPt_zero (S := S) z d
    have e2 := diffADBY_appendPt_zero (S := S) z d
    have L : (baseChangeFn h1 (fixTail S (convK S A B) (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0)))).value z =
        krcExt (FourierSection3.Le.trans' Q1 (extendVF_mono h1 z)) ((convK S A B).value (appendPt (appendArity (m+1) (m+1)) z (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0)))) :=
      (value_baseChangeFn _ _ z).trans ((congrArg _ (fixTail_value _ (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0)) z Q1)).trans (krcExt_comp _ _ _))
    have R : (fixLast S (mulK S A (B.pull (negPM S m))) d).value z =
        krcExt P0 ((mulK S A (B.pull (negPM S m))).value (Fin.snoc z (d 0))) := fixLast_value _ d z P0
    refine L.trans (Eq.trans ?_ R.symm)
    have vK : (convK S A B).value (appendPt (appendArity (m+1) (m+1)) z (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))) =
        krcExt ((projBY S m).le _) (A.value ((projBY S m).toFun (appendPt (appendArity (m+1) (m+1)) z (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))))) *
          krcExt ((diffADBY S m).le _) (B.value ((diffADBY S m).toFun (appendPt (appendArity (m+1) (m+1)) z (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))))) :=
      (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _))
    have vM : (mulK S A (B.pull (negPM S m))).value (Fin.snoc z (d 0)) =
        krcExt ((pairPM S m).le _) (A.value ((pairPM S m).toFun (Fin.snoc z (d 0)))) *
          krcExt ((shiftPointMap S m).le _) (krcExt ((negPM S m).le _)
            (B.value ((negPM S m).toFun ((shiftPointMap S m).toFun (Fin.snoc z (d 0)))))) :=
      (mulK_value _ _ _).trans (congrArg (_ * ·) (congrArg _ (Fn.value_pull _ _ _)))
    refine (congrArg _ vK).trans (Eq.trans ?_ (congrArg _ vM).symm)
    refine (map_mul _ _ _).trans (Eq.trans ?_ (map_mul _ _ _).symm)
    exact congrArg₂ (· * ·) ((krcExt_comp _ _ _).trans ((krcExt_value_congr S A e1 _ _).trans (krcExt_comp _ _ _).symm))
      ((krcExt_comp _ _ _).trans ((krcExt_value_congr S B e2 _ _).trans
        ((krcExt_comp _ _ _).symm.trans (congrArg _ (krcExt_comp _ _ _).symm))))
  calc ((Fn.headIntegralIter ((m+1)+1) (convK S A B)).pull (prependPM S (fun _ => 0) zero_mem')).value d
      = krcExt ((prependPM S (fun _ => 0) zero_mem').le d)
          ((Fn.headIntegralIter ((m+1)+1) (convK S A B)).value ((prependPM S (fun _ => 0) zero_mem').toFun d)) :=
        Fn.value_pull _ _ _
    _ = krcExt h1 ((Fn.headIntegralIter ((m+1)+1) (convK S A B)).value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))) := krcExt_value_congr S _ hpt _ _
    _ = krcExt h1 ((fixTail S (convK S A B) (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0))).integral) := congrArg _ (headIntegralIter_value (m+1) _ (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0)))
    _ = (baseChangeFn h1 (fixTail S (convK S A B) (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (d 0)))).integral := (integral_baseChangeFn h1 _).symm
    _ = (fixLast S (mulK S A (B.pull (negPM S m))) d).integral := congrArg _ hfib
    _ = (lebIter (m+1+1) (mulK S A (B.pull (negPM S m)))).value d := (lebIter_value_eq (m+1) _ d).symm

/-! ### Reflection `x ↦ -x` -/

theorem fixLast_pull_negPM {m : ℕ} (X : S.Fn (m+1)) (d : Fin (0+1) → VFType (M := M)) :
    fixLast S (X.pull (negPM S m)) d =
      (fixLast S X d).pull (affVFPointMap (S.extendVF d) true (fun _ => 0) zero_mem') := by
  apply Fn.ext
  intro z
  have hSz : S.Le ((S.extendVF d).extendVF z) := FourierSection3.Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF z)
  have P := snoc_le hSz z (d 0) ((S.extendVF d).extendVF_contains z)
    (((S.extendVF d).le_extendVF z).real (S.extendVF_contains d 0))
  have hSz' : S.Le ((S.extendVF d).extendVF (fun i => affScalar true 0 (z i))) :=
    FourierSection3.Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF _)
  have P' := snoc_le hSz' (fun i => affScalar true 0 (z i)) (d 0) ((S.extendVF d).extendVF_contains _)
    (((S.extendVF d).le_extendVF _).real (S.extendVF_contains d 0))
  have hpt : (negPM S m).toFun (@Fin.snoc (m+1) (fun _ => VFType (M := M)) z (d 0)) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => affScalar true 0 (z i)) (d 0) := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [negPM_last, Fin.snoc_last, Fin.snoc_last]
    | cast i => rw [negPM_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, affScalar_true, zero_sub]
  calc (fixLast S (X.pull (negPM S m)) d).value z
      = krcExt P ((X.pull (negPM S m)).value (Fin.snoc z (d 0))) := fixLast_value _ d z P
    _ = krcExt P (krcExt ((negPM S m).le _) (X.value ((negPM S m).toFun (Fin.snoc z (d 0))))) :=
        congrArg _ (Fn.value_pull _ _ _)
    _ = krcExt (FourierSection3.Le.trans' P' ((affVFPointMap (S.extendVF d) true (fun _ => 0) zero_mem').le z))
          (X.value (Fin.snoc (fun i => affScalar true 0 (z i)) (d 0))) :=
        (krcExt_comp _ _ _).trans (krcExt_value_congr S X hpt _ _)
    _ = krcExt ((affVFPointMap (S.extendVF d) true (fun _ => 0) zero_mem').le z)
          (krcExt P' (X.value (Fin.snoc (fun i => affScalar true 0 (z i)) (d 0)))) := (krcExt_comp _ _ _).symm
    _ = krcExt ((affVFPointMap (S.extendVF d) true (fun _ => 0) zero_mem').le z)
          ((fixLast S X d).value (fun i => affScalar true 0 (z i))) := congrArg _ (fixLast_value X d _ P').symm
    _ = _ := (Fn.value_pull _ _ z).symm

/-- **`∫` is invariant under `x ↦ -x`**, exactly on representatives. -/
theorem lebIter_pull_negPM {m : ℕ} (X : S.Fn (m+1)) : lebIter (m+1) (X.pull (negPM S m)) = lebIter (m+1) X := by
  apply Fn.ext
  intro d
  rw [lebIter_value_eq, lebIter_value_eq, fixLast_pull_negPM, integral_pull_aff]

theorem twistRep_pull_negPM {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (X : S.Fn (m+1)) :
    twistRep S b hb (X.pull (negPM S m)) = (twistRep S (fun i => -b i) (neg_mem_base' hb) X).pull (negPM S m) :=
  pull_pull_congr X _ _ _ _ (fun z => by
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [negPM_last, twistPM_last, twistPM_last, negPM_last]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [negPM_castSucc]; ring
    | cast i => rw [negPM_castSucc, twistPM_castSucc, twistPM_castSucc, negPM_castSucc])

/-- **`𝓕(ǧ) = ĝ(-·)`**: the transform of `y ↦ g(-y)` and `b ↦ ĝ(-b)` represent the same function. -/
theorem fourierRep_pull_negPM {m : ℕ} (G : S.Fn (m+1)) :
    LastInv S OOset (fourierRep S (G.pull (negPM S m)) - (fourierRep S G).pull (negPM S m)) := by
  apply lastInv_of_slices
  intro b
  have hST : S.Le (S.extendVF b) := S.le_extendVF b
  have e : valueAt (S.extendVF b) b (S.extendVF_contains b)
      (baseChangeFn hST (fourierRep S (G.pull (negPM S m)) - (fourierRep S G).pull (negPM S m))) = 0 := by
    rw [baseChangeFn_sub', valueAt_sub, ← fourierRep_baseChangeFn,
      ← baseChangeFn_pull hST G (negPM S m) (negPM (S.extendVF b) m) (fun _ => rfl),
      ← baseChangeFn_pull hST (fourierRep S G) (negPM S m) (negPM (S.extendVF b) m) (fun _ => rfl),
      valueAt_pull_negPM, ← fourierRep_baseChangeFn, valueAt_fourierRep_of_mem, valueAt_fourierRep_of_mem,
      twistRep_pull_negPM, lebIter_pull_negPM, sub_self]
  rw [e]
  exact lastInv_zero _

/-! ### Theorem 4.13 and the classical form -/

theorem kccMk_eq_of_lastInv {f g : fnbOmega S} (h : LastInv S OOset ((f : S.Fn 0) - (g : S.Fn 0))) :
    kccMk S f = kccMk S g :=
  (kccMk_eq_iff S f g).mpr ⟨h, Submodule.sub_mem _ f.2.2 g.2.2⟩

theorem schwartzRep_fourierCut_of_hat {m : ℕ} {F : S.Fn (m+1)} (hS : SchwartzRep S F) {δ : Values.Gamma (M := M)}
    {hδ : δ ∈ S.base.gamma} (h : HatBounded δ hδ F) : SchwartzRep S (fourierCut S δ hδ F) := by
  obtain ⟨hF, ⟨α, hα, hFX⟩, _⟩ := hS
  obtain ⟨hinv, _⟩ := id hF
  exact ⟨fourierCut_mem hF hFX δ hδ, ⟨δ, hδ, xBound_innerRep δ hδ _⟩, α⁻¹, S.gamma_inv_mem hα,
    UnifConst.congr (unifConst_fourierRep hinv hFX (S.gamma_inv_mem hα)) (fourierRep_sub_fourierCut h)⟩

theorem pull_negPM_mem {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) :
    F.pull (negPM S m) ∈ intRepSubmodule S m := by
  obtain ⟨hinv, γ, hγ⟩ := hF
  refine ⟨LastInv.pull_shift _ negPM_shift hinv, γ, fun z hz => ?_⟩
  refine (Fn.value_pull _ _ _).trans ?_
  rw [hγ _ (by rw [negPM_last]; exact hz), map_zero]

/-- Two cut-offs of `f̂` represent the same function. -/
theorem fourierCut_equiv {m : ℕ} {F : S.Fn (m+1)} {δ δ' : Values.Gamma (M := M)} {hδ : δ ∈ S.base.gamma}
    {hδ' : δ' ∈ S.base.gamma} (h : HatBounded δ hδ F) (h' : HatBounded δ' hδ' F) :
    LastInv S OOset (fourierCut S δ hδ F - fourierCut S δ' hδ' F) := by
  have := (fourierRep_sub_fourierCut h').sub (fourierRep_sub_fourierCut h)
  rwa [sub_sub_sub_cancel_left] at this

/-- Inversion for any cut-off: `𝓕(fourierCut δ G)(-y)` represents `g` whenever `F̂` represents `0`
outside `𝔬(0, δ)`. -/
theorem fourier_inversion_of_hat {m : ℕ} {G : S.Fn (m+1)} (hS : SchwartzRep S G) {δ : Values.Gamma (M := M)}
    {hδ : δ ∈ S.base.gamma} (h : HatBounded δ hδ G) :
    LastInv S OOset ((fourierRep S (fourierCut S δ hδ G)).pull (negPM S m) - G) := by
  obtain ⟨δ₀, hδ₀, hh₀, _, hi₀⟩ := fourier_step hS
  have e1 := LastInv.pull_negPM (LastInv.fourierRep (fourierCut_equiv h hh₀))
  rw [fourierRep_sub, pull_sub'] at e1
  have := e1.add hi₀
  rwa [sub_add_sub_cancel] at this

/-- **Theorem 4.13 (Plancherel formula) on `𝒮_n`**: for `f, g ∈ 𝒮_n` and cut-offs representing `f̂`,
`ĝ`, `∫ f g = ∫ f̂ · ĝ(-·)`. With `fourierRep_pull_negPM` (`ĝ(-·) = (ǧ)^`) this is
`∫ f g = ∫ f̂ (ǧ)^`. -/
theorem plancherel {m : ℕ} {F G : S.Fn (m+1)} (hF : SchwartzRep S F) (hG : SchwartzRep S G)
    {δ₁ : Values.Gamma (M := M)} {hδ₁ : δ₁ ∈ S.base.gamma} (h₁ : HatBounded δ₁ hδ₁ F)
    {δ₂ : Values.Gamma (M := M)} {hδ₂ : δ₂ ∈ S.base.gamma} (h₂ : HatBounded δ₂ hδ₂ G) :
    integralIfn (S := S) m (Submodule.Quotient.mk ⟨mulRep S F G, mulRep_mem hF.1 hG.1⟩) =
      integralIfn (S := S) m (Submodule.Quotient.mk ⟨mulRep S (fourierCut S δ₁ hδ₁ F)
        ((fourierCut S δ₂ hδ₂ G).pull (negPM S m)),
        mulRep_mem (schwartzRep_fourierCut_of_hat hF h₁).1 (pull_negPM_mem (schwartzRep_fourierCut_of_hat hG h₂).1)⟩) := by
  obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, k₁, k₂, k₃, hS₁, hS₂, hS₃, hconv⟩ := fourier_mul_schwartz hF hG
  refine (integralIfn_mk _).trans (Eq.trans ?_ (integralIfn_mk _).symm)
  have hA : LastInv S OOset (mulRep S (fourierCut S e₁ he₁ F) ((fourierCut S e₂ he₂ G).pull (negPM S m)) -
      mulRep S (fourierCut S δ₁ hδ₁ F) ((fourierCut S δ₂ hδ₂ G).pull (negPM S m))) := by
    refine mulRep_congr (fourierCut_equiv k₁ h₁) ?_
    rw [← pull_sub']
    exact LastInv.pull_negPM (fourierCut_equiv k₂ h₂)
  calc kccMk S (lebOmega m ⟨mulRep S F G, mulRep_mem hF.1 hG.1⟩)
      = kccMk S ⟨valueAt S (fun _ => 0) zero_mem' (fourierCut S e₃ he₃ (mulRep S F G)),
          valueAt_mem _ _ hS₃.1⟩ := by
        refine kccMk_eq_of_lastInv ?_
        show LastInv S OOset (lebIter (m+1) (mulRep S F G) - valueAt S (fun _ => 0) zero_mem' _)
        rw [← valueAt_fourierRep_zero, ← valueAt_sub]
        exact LastInv.valueAt _ _ (fourierRep_sub_fourierCut k₃)
    _ = kccMk S ⟨valueAt S (fun _ => 0) zero_mem' (convRep S (fourierCut S e₁ he₁ F) (fourierCut S e₂ he₂ G)),
          valueAt_mem _ _ (convRep_mem hS₁.1 hS₂.1)⟩ := by
        refine kccMk_eq_of_lastInv ?_
        show LastInv S OOset (valueAt S (fun _ => 0) zero_mem' _ - valueAt S (fun _ => 0) zero_mem' _)
        rw [← valueAt_sub]
        exact LastInv.valueAt _ _ hconv
    _ = kccMk S (lebOmega m ⟨mulRep S (fourierCut S e₁ he₁ F) ((fourierCut S e₂ he₂ G).pull (negPM S m)),
          mulRep_mem hS₁.1 (pull_negPM_mem hS₂.1)⟩) :=
        congrArg _ (Subtype.ext (valueAt_convRep_zero _ _))
    _ = _ := by
        refine kccMk_eq_of_lastInv ?_
        show LastInv S OOset (lebIter (m+1) _ - lebIter (m+1) _)
        rw [← lebIter_sub]
        exact hA.lebIter

/-- **The classical form of the Plancherel formula on `𝒮_n`**: `∫ f̂ g = ∫ f ĝ`, with `f̂`, `ĝ`
represented by cut-offs. -/
theorem plancherel_classical {m : ℕ} {F G : S.Fn (m+1)} (hF : SchwartzRep S F) (hG : SchwartzRep S G)
    {δ₁ : Values.Gamma (M := M)} {hδ₁ : δ₁ ∈ S.base.gamma} (h₁ : HatBounded δ₁ hδ₁ F)
    {δ₂ : Values.Gamma (M := M)} {hδ₂ : δ₂ ∈ S.base.gamma} (h₂ : HatBounded δ₂ hδ₂ G) :
    integralIfn (S := S) m (Submodule.Quotient.mk ⟨mulRep S (fourierCut S δ₁ hδ₁ F) G,
        mulRep_mem (schwartzRep_fourierCut_of_hat hF h₁).1 hG.1⟩) =
      integralIfn (S := S) m (Submodule.Quotient.mk ⟨mulRep S F (fourierCut S δ₂ hδ₂ G),
        mulRep_mem hF.1 (schwartzRep_fourierCut_of_hat hG h₂).1⟩) := by
  have hC := schwartzRep_fourierCut_of_hat hG h₂
  obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, k₁, k₂, k₃, hS₁, hS₂, hS₃, hconv⟩ := fourier_mul_schwartz hF hC
  refine (integralIfn_mk _).trans (Eq.trans ?_ (integralIfn_mk _).symm)
  have hinvG := fourier_inversion_of_hat hG h₂
  have hC' : LastInv S OOset ((fourierCut S e₂ he₂ (fourierCut S δ₂ hδ₂ G)).pull (negPM S m) - G) := by
    have e1 := LastInv.pull_negPM (fourierRep_sub_fourierCut k₂)
    rw [pull_sub'] at e1
    have := (hinvG.sub e1)
    rwa [sub_sub_sub_cancel_left] at this
  have hA : LastInv S OOset (mulRep S (fourierCut S e₁ he₁ F)
      ((fourierCut S e₂ he₂ (fourierCut S δ₂ hδ₂ G)).pull (negPM S m)) - mulRep S (fourierCut S δ₁ hδ₁ F) G) :=
    mulRep_congr (fourierCut_equiv k₁ h₁) hC'
  symm
  calc kccMk S (lebOmega m ⟨mulRep S F (fourierCut S δ₂ hδ₂ G), mulRep_mem hF.1 hC.1⟩)
      = kccMk S ⟨valueAt S (fun _ => 0) zero_mem' (fourierCut S e₃ he₃ (mulRep S F (fourierCut S δ₂ hδ₂ G))),
          valueAt_mem _ _ hS₃.1⟩ := by
        refine kccMk_eq_of_lastInv ?_
        show LastInv S OOset (lebIter (m+1) (mulRep S F _) - valueAt S (fun _ => 0) zero_mem' _)
        rw [← valueAt_fourierRep_zero, ← valueAt_sub]
        exact LastInv.valueAt _ _ (fourierRep_sub_fourierCut k₃)
    _ = kccMk S ⟨valueAt S (fun _ => 0) zero_mem'
          (convRep S (fourierCut S e₁ he₁ F) (fourierCut S e₂ he₂ (fourierCut S δ₂ hδ₂ G))),
          valueAt_mem _ _ (convRep_mem hS₁.1 hS₂.1)⟩ := by
        refine kccMk_eq_of_lastInv ?_
        show LastInv S OOset (valueAt S (fun _ => 0) zero_mem' _ - valueAt S (fun _ => 0) zero_mem' _)
        rw [← valueAt_sub]
        exact LastInv.valueAt _ _ hconv
    _ = kccMk S (lebOmega m ⟨mulRep S (fourierCut S e₁ he₁ F)
          ((fourierCut S e₂ he₂ (fourierCut S δ₂ hδ₂ G)).pull (negPM S m)),
          mulRep_mem hS₁.1 (pull_negPM_mem hS₂.1)⟩) :=
        congrArg _ (Subtype.ext (valueAt_convRep_zero _ _))
    _ = _ := by
        refine kccMk_eq_of_lastInv ?_
        show LastInv S OOset (lebIter (m+1) _ - lebIter (m+1) _)
        rw [← lebIter_sub]
        exact hA.lebIter

end FourierSection4
