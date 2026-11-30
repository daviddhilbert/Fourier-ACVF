import FourierSection4.LemmaB
import FourierSection4.PlancherelClassical
import FourierSection3.IfnCoV

/-!
# Theorem 4.13 (Plancherel formula) for `f, f̂, g ∈ ifn^b`

* `GenVFO.lastInv_lebIter`: **the integral only sees values at generic points**: if `y` vanishes in `KCC`
  at every point algebraically independent over the VF points of the base (`GenVFO`), then `∫ y = 0` in
  `KCC`. At `(d, e)` the values of `∫_x y(x, d)` and `∫_x y(x, d - e)` are integrals over `S⟨d, e⟩`
  (`lebIter_value_eq`), which agree by Lemma A over `S⟨d, e⟩` (Section 3's `integral_eq_of_generic`,
  from Section 2's `lemmaA_general`): at `x` generic over `S⟨d, e⟩` (hence over `S`) the two values agree
  by the `𝒪`-invariance of the slice of `y` at `x`.
* `GenVFO.mulRep_left`: the pointwise product respects vanishing at generic points (the slice of a product
  is the product in `KCC` of the slices, `valueAt_mulRep`).
* `plancherel_ifnb`: **Theorem 4.13**: for `f, f̂, g ∈ ifn^b`, `∫ f g = ∫ f̂ (ǧ)^`. Proof as in the paper:
  `∫ f̂ (ǧ)^ = ∫ f̂̂ ǧ` (the classical form `plancherel_classical_ifnb`), `= ∫ f̂̂(-·) g` (reflection),
  `= ∫ f g` (Theorem 4.6 at generic points, `fourier_inversion_ae_slices`, and the first item).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

theorem vfParameterField_mono {T : Setting M} (h : S.Le T) :
    vfParameterField S.base.real ≤ vfParameterField T.base.real :=
  Subfield.closure_mono (fun _ hw => h.real hw)

theorem bc_fixLast_value {m : ℕ} (Y : S.Fn (m+1)) (x : Fin (0+1) → VFType (M := M)) {U : Setting M}
    (h : (S.extendVF x).Le U) (z : Fin (m+1) → VFType (M := M))
    (Q : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) z (x 0))).Le (U.extendVF z)) :
    (baseChangeFn h (fixLast S Y x)).value z = krcExt Q (Y.value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) z (x 0))) := by
  have P : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) z (x 0))).Le ((S.extendVF x).extendVF z) :=
    snoc_le (FourierSection3.Le.trans' (S.le_extendVF x) ((S.extendVF x).le_extendVF z)) z (x 0)
      ((S.extendVF x).extendVF_contains z) (((S.extendVF x).le_extendVF z).real (S.extendVF_contains x 0))
  rw [value_baseChangeFn, fixLast_value _ _ _ P, krcExt_comp]

theorem slice_value_ext {m : ℕ} (Y : S.Fn (m+1)) (z : Fin (m+1) → VFType (M := M)) (x : Fin (0+1) → VFType (M := M))
    {V U : Setting M} (g : ((S.extendVF z).extendVF x).Le V) (u : V.Le U)
    (Q : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) z (x 0))).Le U) :
    krcExt u (krcExt g ((valueAt (S.extendVF z) z (S.extendVF_contains z) (baseChangeFn (S.le_extendVF z) Y)).value x)) =
      krcExt Q (Y.value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) z (x 0))) := by
  rw [valueAt_baseChange_snoc, krcExt_comp, krcExt_comp]

/-- **The integral only sees the values at generic points.** -/
theorem GenVFO.lastInv_lebIter {m : ℕ} {Y : S.Fn (m+1)} (hY : GenVFO S Y) :
    LastInv S OOset (lebIter (m+1) Y) := by
  intro x x' e he _ hl h h'
  rw [lebIter_value_eq, lebIter_value_eq, ← integral_baseChangeFn, ← integral_baseChangeFn]
  apply integral_eq_of_generic
  intro z hz
  have hST : S.Le (S.extendVF (@Fin.snoc (0+1) (fun _ => VFType (M := M)) x e)) := S.le_extendVF _
  have hzS : AlgebraicIndependent (vfParameterField S.base.real) z :=
    algebraicIndependent_of_subfield_le' (vfParameterField_mono hST) z hz
  have g : ((S.extendVF z).extendVF x).Le ((S.extendVF z).extendVF (@Fin.snoc (0+1) (fun _ => VFType (M := M)) x e)) :=
    (S.extendVF z).le_extendVF_of_mem _ _ (snoc_left_mem' x e)
  have g' : ((S.extendVF z).extendVF x').Le ((S.extendVF z).extendVF (@Fin.snoc (0+1) (fun _ => VFType (M := M)) x e)) :=
    (S.extendVF z).le_extendVF_of_mem _ _ (fun j => by
      cases j using Fin.lastCases with
      | last => rw [hl]; exact sub_mem_base _ (snoc_left_mem' x e _) (snoc_right_mem' x e)
      | cast j => exact j.elim0)
  have k := (hY z hzS).1 x x' e he (fun i => i.elim0) hl g g'
  have U : ((S.extendVF z).extendVF (@Fin.snoc (0+1) (fun _ => VFType (M := M)) x e)).Le
      ((S.extendVF (@Fin.snoc (0+1) (fun _ => VFType (M := M)) x e)).extendVF z) :=
    le_extendVF_of_le (extendVF_mono hST z) _ (fun j =>
      ((S.extendVF (@Fin.snoc (0+1) (fun _ => VFType (M := M)) x e)).le_extendVF z).real (S.extendVF_contains _ j))
  have Q : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) z (x 0))).Le
      ((S.extendVF (@Fin.snoc (0+1) (fun _ => VFType (M := M)) x e)).extendVF z) :=
    FourierSection3.Le.trans' (le_snoc_slice z x) (FourierSection3.Le.trans' g U)
  have Q' : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) z (x' 0))).Le
      ((S.extendVF (@Fin.snoc (0+1) (fun _ => VFType (M := M)) x e)).extendVF z) :=
    FourierSection3.Le.trans' (le_snoc_slice z x') (FourierSection3.Le.trans' g' U)
  exact (bc_fixLast_value Y x h z Q).trans ((slice_value_ext Y z x g U Q).symm.trans
    ((congrArg (krcExt U) k).trans ((slice_value_ext Y z x' g' U Q').trans (bc_fixLast_value Y x' h' z Q').symm)))

/-- **The pointwise product respects vanishing at generic points.** -/
theorem GenVFO.mulRep_left {m : ℕ} {P : S.Fn (m+1)} (hP : GenVFO S P) {Q : S.Fn (m+1)}
    (hQ : Q ∈ intRepSubmodule S m) : GenVFO S (mulRep S P Q) := by
  intro a ha
  rw [baseChangeFn_mulRep, valueAt_mulRep]
  exact mulOmegaFn_mem_fnbVFO_left (hP a ha) (valueAt_mem a _ (baseChangeFn_mem _ hQ))

theorem xBound_pull_negPM {m : ℕ} {α : Values.Gamma (M := M)} {G : S.Fn (m+1)} (hG : XBound S α G) :
    XBound S α (G.pull (negPM S m)) := fun z hz => by
  refine (Fn.value_pull _ _ _).trans ((congrArg _ (hG _ fun h => hz fun i => ?_)).trans (map_zero _))
  have := h i
  rwa [negPM_castSucc, vval_neg] at this

/-- **Theorem 4.13 (Plancherel formula) for `f, f̂, g ∈ ifn^b`**: let `F`, `G` be integrable representatives
vanishing outside `𝔬(0, α)` and `𝔬(0, β)` (`β ∈ Γ(S)`), and suppose that `F̂` represents `0` outside
`𝔬(0, δ)`, `δ ∈ Γ(S)`. Then `∫ f g = ∫ f̂ (ǧ)^` in `KCC`, with `f̂` and `(ǧ)^` represented by their cut-offs
at `δ` (`ǧ(x) = g(-x)`). -/
theorem plancherel_ifnb {m : ℕ} {F G : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) {α : Values.Gamma (M := M)}
    (hFX : XBound S α F) {δ : Values.Gamma (M := M)} (hδ : δ ∈ S.base.gamma) (hhat : HatBounded δ hδ F)
    (hG : G ∈ intRepSubmodule S m) {β : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma) (hGX : XBound S β G) :
    integralIfn (S := S) m (Submodule.Quotient.mk ⟨mulRep S F G, mulRep_mem hF hG⟩) =
      integralIfn (S := S) m (Submodule.Quotient.mk ⟨mulRep S (fourierCut S δ hδ F)
        (fourierCut S δ hδ (G.pull (negPM S m))),
        mulRep_mem (fourierCut_mem hF hFX δ hδ) (fourierCut_mem (pull_negPM_mem hG) (xBound_pull_negPM hGX) δ hδ)⟩) := by
  have hH := fourierCut_mem hF hFX δ hδ
  have hHX : XBound S δ (fourierCut S δ hδ F) := xBound_innerRep δ hδ (fourierRep S F)
  have hcl := plancherel_classical_ifnb hH hδ hHX (pull_negPM_mem hG) hβ (xBound_pull_negPM hGX)
  refine Eq.trans ?_ hcl
  refine (integralIfn_mk _).trans (Eq.trans ?_ (integralIfn_mk _).symm)
  refine kccMk_eq_of_lastInv ?_
  show LastInv S OOset (lebIter (m+1) (mulRep S F G) -
    lebIter (m+1) (mulRep S (fourierCut S β hβ (fourierCut S δ hδ F)) (G.pull (negPM S m))))
  have e1 : lebIter (m+1) (mulRep S (fourierCut S β hβ (fourierCut S δ hδ F)) (G.pull (negPM S m))) =
      lebIter (m+1) (mulRep S ((fourierRep S (fourierCut S δ hδ F)).pull (negPM S m)) G) := by
    rw [mulRep_fourierCut_left hβ _ (xBound_pull_negPM hGX), ← lebIter_pull_negPM, mulRep_pull_negPM,
      pull_negPM_negPM]
  rw [e1, ← neg_sub, ← lebIter_sub, ← mulRep_sub_left]
  exact (GenVFO.mulRep_left (fourier_inversion_ae_slices hF hFX δ hδ hhat) hG).lastInv_lebIter.neg

end FourierSection4
