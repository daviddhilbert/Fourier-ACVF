import FourierSection4.UniformRadius
import FourierSection4.GlobalInversion

/-!
# Lemma B (`l = 0`) and Theorem 4.6 almost everywhere

**Meaning of "almost all".** A property of points `a ∈ VF^{m+1}` holds *almost everywhere* here if it
holds at every `a` algebraically independent over the VF points of the base
(`AlgebraicIndependent (vfParameterField S.base.real) a`, "`a` generic over `S`"). This is the form in
which *Special transformations*, Lemma 8.9, is proved upstream: `lemma_8_9_gamma_base` bounds the
`VF`-dimension of the bad set by `vfDim_lt_of_no_independent`, i.e. by showing that the bad set has no
generic point (`rvFibre_locallyConstant_of_independent`). A definable set of `VF`-dimension `< m+1` has
no generic point, and Lemma A (Section 2, `lemmaA_general`) needs exactly the values at generic points.

* `lemmaB`: **Lemma B with `l = 0`**: an integrable function is locally constant at every generic point
  (`LocConstAt`, the paper's constancy in `KCC_{x,x'}` on a polydisc around `a`).
  Proof: a normalized representative (Section 3's `exists_normal_rep`), the uniform radius of code
  constancy (`uniform_codes_generic`, from Lemma 8.9 at generic points and Lemma 7.5), and
  `pairConst_of_codesEq_on`. The uniform normalization used in the paper's proof is not used here (`LemmaBDefinable` follows that proof).
* `LocConstAt.baseChange`, `hatBounded_baseChangeFn`: base change to `S⟨a⟩`.
* `fourier_inversion_ae`: **Theorem 4.6 at every generic point**: for `f, f̂ ∈ ifn^b` and `a` generic over
  `S`, `f̂̂(-a) = f(a)` in `KCC` over `S⟨a⟩`.
* `fourier_inversion_ae_slices`: the same as a statement about the global representatives: the slice at
  every generic `a` of `y ↦ f̂̂(-y) - f(y)` lies in `fn^b(VF/𝒪)` over `S⟨a⟩` (`GenVFO`).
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

/-- **Lemma B with `l = 0`**: an integrable function on `VF^{m+1}` is locally constant at every point
algebraically independent over the VF points of the base. -/
theorem lemmaB {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) (a : Fin (m+1) → VFType (M := M))
    (ha : AlgebraicIndependent (vfParameterField S.base.real) a) : LocConstAt S a F := by
  obtain ⟨P, δ, hδ, hPF, hb, hc⟩ := exists_normal_rep S F hF
  obtain ⟨β, hβ⟩ := uniform_codes_generic S P hc δ hδ a ha
  refine ⟨β, ?_⟩
  rw [← hPF] at hb ⊢
  exact pairConst_of_codesEq_on S P _ δ hb (fun x hx x' hx' d hd => hβ x hx x' hx' d (le_of_lt hd))

/-! ### Base change -/

theorem PairConst.baseChange {T : Setting M} (h : S.Le T) {m : ℕ} {F : S.Fn (m+1)}
    {X : Set (Fin (m+1) → VFType (M := M))} (hc : PairConst S F X) : PairConst T (baseChangeFn h F) X := by
  intro x hx x' hx' d e he U h₁ h₂ h₃ h₄
  have hv : ∀ (p : Fin (m+1+1) → VFType (M := M)) (g : (T.extendVF p).Le U),
      krcExt g ((baseChangeFn h F).value p) = krcExt (FourierSection3.Le.trans' (extendVF_mono h p) g) (F.value p) :=
    fun p g => (congrArg (krcExt g) (value_baseChangeFn h F p)).trans (krcExt_comp _ _ _)
  refine (congrArg₂ (· - ·) (hv _ h₁) (hv _ h₂)).trans (Eq.trans ?_ (congrArg₂ (· - ·) (hv _ h₃) (hv _ h₄)).symm)
  exact hc x hx x' hx' d e he U _ _ _ _

theorem LocConstAt.baseChange {T : Setting M} (h : S.Le T) {m : ℕ} {a : Fin (m+1) → VFType (M := M)}
    {F : S.Fn (m+1)} (hc : LocConstAt S a F) : LocConstAt T a (baseChangeFn h F) :=
  let ⟨γ, hγ⟩ := hc; ⟨γ, PairConst.baseChange h hγ⟩

/-- **Lemma B over `S⟨a⟩`**: at a generic point `a`, the base change of `f` to `S⟨a⟩` is locally constant
at `a`. -/
theorem lemmaB_extend {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) (a : Fin (m+1) → VFType (M := M))
    (ha : AlgebraicIndependent (vfParameterField S.base.real) a) :
    LocConstAt (S.extendVF a) a (baseChangeFn (S.le_extendVF a) F) :=
  (lemmaB hF a ha).baseChange _

theorem baseChangeFn_one' {T : Setting M} (h : S.Le T) {n : ℕ} : baseChangeFn h (1 : S.Fn n) = 1 :=
  Fn.ext fun z => (value_baseChangeFn h 1 z).trans ((congrArg _ (Fn.value_one z)).trans
    ((map_one _).trans (Fn.value_one z).symm))

theorem outerRep_baseChangeFn {T : Setting M} (h : S.Le T) {m : ℕ} (δ : Values.Gamma (M := M))
    (hδ : δ ∈ S.base.gamma) (X : S.Fn (m+1)) :
    baseChangeFn h (outerRep S δ hδ X) = outerRep T δ (h.gamma hδ) (baseChangeFn h X) := by
  unfold outerRep
  rw [pull_sub', pull_sub', Fn.pull_one, Fn.pull_one, baseChangeFn_mul', baseChangeFn_sub', baseChangeFn_one',
    baseChangeFn_ballPoly_pull h δ hδ (selInit S m) (selInit T m) (fun _ => rfl)]

theorem hatBounded_baseChangeFn {T : Setting M} (h : S.Le T) {m : ℕ} {δ : Values.Gamma (M := M)}
    {hδ : δ ∈ S.base.gamma} {F : S.Fn (m+1)} (hhat : HatBounded δ hδ F) :
    HatBounded δ (h.gamma hδ) (baseChangeFn h F) := by
  unfold HatBounded at hhat ⊢
  rw [fourierRep_baseChangeFn, ← outerRep_baseChangeFn h δ hδ]
  exact lastInv_baseChangeFn h hhat

/-! ### Theorem 4.6 almost everywhere -/

/-- **Theorem 4.6 (Fourier inversion) for almost all `a`**: let `F` be an integrable representative
vanishing outside `𝔬(0, α)` such that `F̂` represents `0` outside `𝔬(0, δ)`, `δ ∈ Γ(S)` (`f, f̂ ∈ ifn^b`).
At every `a` algebraically independent over the VF points of the base, `f̂̂(-a) = f(a)` in `KCC` over
`S⟨a⟩`, with `f̂` represented by `fourierCut δ F`. -/
theorem fourier_inversion_ae {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma)
    (hhat : HatBounded δ hδ F) (a : Fin (m+1) → VFType (M := M))
    (ha : AlgebraicIndependent (vfParameterField S.base.real) a) :
    fourierAt (S := S.extendVF a) (fun i => -a i) (neg_mem_base' (S.extendVF_contains a))
        (baseChangeFn_mem (S.le_extendVF a) (fourierCut_mem hF hFX δ hδ))
        (xBound_baseChangeFn (S.le_extendVF a) (xBound_innerRep δ hδ (fourierRep S F))) =
      valueKCC (S := S.extendVF a) a (S.extendVF_contains a) (baseChangeFn_mem (S.le_extendVF a) hF) := by
  have hST : S.Le (S.extendVF a) := S.le_extendVF a
  have hHF : LastInv (S.extendVF a) OOset
      (fourierRep (S.extendVF a) (baseChangeFn hST F) - baseChangeFn hST (fourierCut S δ hδ F)) := by
    rw [fourierRep_baseChangeFn, ← baseChangeFn_sub']
    exact lastInv_baseChangeFn hST (fourierRep_sub_fourierCut hhat)
  exact fourier_inversion_locconst a (S.extendVF_contains a) (baseChangeFn_mem hST hF) (xBound_baseChangeFn hST hFX)
    δ (hST.gamma hδ) (hatBounded_baseChangeFn hST hhat) _ _ hHF (lemmaB_extend hF a ha)

variable (S) in
/-- **`g` vanishes in `KCC` at almost every point**: at every `a` algebraically independent over the VF
points of the base, the slice `d ↦ g(a, d)` over `S⟨a⟩` lies in `fn^b(VF/𝒪)`, i.e. `g(a) = 0` in `KCC`. -/
def GenVFO {m : ℕ} (G : S.Fn (m+1)) : Prop :=
  ∀ a : Fin (m+1) → VFType (M := M), AlgebraicIndependent (vfParameterField S.base.real) a →
    valueAt (S.extendVF a) a (S.extendVF_contains a) (baseChangeFn (S.le_extendVF a) G) ∈ fnbVFO (S.extendVF a)

/-- **Theorem 4.6 almost everywhere, global form**: `y ↦ f̂̂(-y) - f(y)` vanishes in `KCC` at almost every
point, with `f̂` represented by `fourierCut δ F`. -/
theorem fourier_inversion_ae_slices {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma)
    (hhat : HatBounded δ hδ F) :
    GenVFO S ((fourierRep S (fourierCut S δ hδ F)).pull (negPM S m) - F) := by
  intro a ha
  have hST : S.Le (S.extendVF a) := S.le_extendVF a
  have haT : ∀ i, (a i).val ∈ (S.extendVF a).base.real := S.extendVF_contains a
  have key := fourier_inversion_ae hF hFX δ hδ hhat a ha
  unfold fourierAt valueKCC at key
  rw [kccMk_eq_iff] at key
  have e : valueAt (S.extendVF a) a haT
      (baseChangeFn hST ((fourierRep S (fourierCut S δ hδ F)).pull (negPM S m) - F)) =
      lebIter (m+1) (twistRep (S.extendVF a) (fun i => -a i) (neg_mem_base' haT) (baseChangeFn hST (fourierCut S δ hδ F))) -
        valueAt (S.extendVF a) a haT (baseChangeFn hST F) := by
    rw [baseChangeFn_sub', valueAt_sub,
      ← baseChangeFn_pull hST _ (negPM S m) (negPM (S.extendVF a) m) (fun _ => rfl), valueAt_pull_negPM,
      ← fourierRep_baseChangeFn, valueAt_fourierRep_of_mem]
  rw [e]
  exact key

end FourierSection4
