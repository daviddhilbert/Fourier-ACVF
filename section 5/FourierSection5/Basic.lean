import FourierSection4.Library

/-!
# Section 5, basic notions: radii, almost integrable representatives, values, ball integrals

* `extG S γ = S⟨γ⟩` for `γ ∈ Γ` (a `Γ`-parameter, Convention 2.7), and `extG_le`: `S⟨γ⟩ ≤ T` whenever
  `S ≤ T` and `γ ∈ Γ(T)`.
* `AlmostIntRep T G`: `G ∈ fn(VF^{m+1} × VF, KRC)` is `𝔐`-invariant in the last coordinate and, on every
  polydisc `𝔬(0, δ)`, its support in the last coordinate is bounded. This is a representative of an almost
  integrable function (Section 3 of the paper: `f ↾ 𝔬(0, δ)` integrable for every `δ`, with one
  representative for all `δ`).
* `valK T a G`: the value `g(a) ∈ KCC_T` at a point `a` definable over `T`.
* `ballT T a γ`: the open polydisc `𝔬(a, γ)` with all radii `γ`; `intBall T a γ G = ∫_{𝔬(a, γ)} g ∈ KCC_T`.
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

local notation "Γ∞" => Values.GammaTop (M := M)

/-! ### `S⟨γ⟩` -/

/-- **`S⟨γ⟩`** for one `Γ`-parameter `γ`. -/
abbrev extG (S : Setting M) (γ : Values.Gamma (M := M)) : Setting M := S.extendGamma ![γ]

theorem extG_contains (S : Setting M) (γ : Values.Gamma (M := M)) : γ ∈ (extG S γ).base.gamma :=
  S.extendGamma_contains ![γ] 0

theorem le_extG (S : Setting M) (γ : Values.Gamma (M := M)) : S.Le (extG S γ) :=
  S.le_extendGamma ![γ]

/-- **`S⟨γ⟩ ≤ T`** when `S ≤ T` and `γ ∈ Γ(T)`. -/
theorem extG_le {S T : Setting M} (h : S.Le T) {γ : Values.Gamma (M := M)} (hγ : γ ∈ T.base.gamma) :
    (extG S γ).Le T := by
  have hm := closureBase_mono (B := ⟨S.base.real ∪ ∅, S.base.gamma ∪ Set.range ![γ]⟩) (C := T.base)
    (Set.union_subset h.real (Set.empty_subset _))
    (Set.union_subset h.gamma (by
      rintro _ ⟨j, rfl⟩
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact hγ))
  rw [T.closureBase_base] at hm
  exact le_of_subset hm.1 hm.2

/-! ### Almost integrable representatives -/

variable {m : ℕ}

/-- **An almost integrable representative**: `𝔐`-invariant in the last coordinate, and with support in
the last coordinate bounded on every polydisc `𝔬(0, δ)`. -/
def AlmostIntRep (T : Setting M) (G : T.Fn (m+1)) : Prop :=
  LastInv T MMset G ∧ ∀ δ : Values.Gamma (M := M), ∃ ε : Values.Gamma (M := M),
    ∀ z : Fin (m+1+1) → VFType (M := M), (∀ i : Fin (m+1), δ.val < vval (z i.castSucc)) →
      ¬ ε.val < vval (z (Fin.last (m+1))) → G.value z = 0

theorem AlmostIntRep.baseChange {S T : Setting M} (h : S.Le T) {G : S.Fn (m+1)} (hG : AlmostIntRep S G) :
    AlmostIntRep T (baseChangeFn h G) := by
  refine ⟨lastInv_baseChangeFn h hG.1, fun δ => ?_⟩
  obtain ⟨ε, hε⟩ := hG.2 δ
  refine ⟨ε, fun z hz hl => ?_⟩
  rw [value_baseChangeFn, hε z hz hl, map_zero]

theorem almostIntRep_of_mem {T : Setting M} {G : T.Fn (m+1)} (hG : G ∈ intRepSubmodule T m) :
    AlmostIntRep T G := by
  obtain ⟨hinv, γ, hγ⟩ := hG
  exact ⟨hinv, fun _ => ⟨γ, fun z _ hl => hγ z hl⟩⟩

theorem AlmostIntRep.add {T : Setting M} {F G : T.Fn (m+1)} (hF : AlmostIntRep T F) (hG : AlmostIntRep T G) :
    AlmostIntRep T (F + G) := by
  refine ⟨hF.1.add hG.1, fun δ => ?_⟩
  obtain ⟨ε₁, h₁⟩ := hF.2 δ
  obtain ⟨ε₂, h₂⟩ := hG.2 δ
  refine ⟨min ε₁ ε₂, fun z hz hl => ?_⟩
  have hl₁ : ¬ ε₁.val < vval (z (Fin.last (m+1))) := fun h =>
    hl (lt_of_le_of_lt (show (min ε₁ ε₂).val ≤ ε₁.val from min_le_left ε₁ ε₂) h)
  have hl₂ : ¬ ε₂.val < vval (z (Fin.last (m+1))) := fun h =>
    hl (lt_of_le_of_lt (show (min ε₁ ε₂).val ≤ ε₂.val from min_le_right ε₁ ε₂) h)
  have e : (F + G).value z = F.value z + G.value z := Fn.value_add F G z
  rw [e, h₁ z hz hl₁, h₂ z hz hl₂, add_zero]

theorem AlmostIntRep.smul {T : Setting M} {F : T.Fn (m+1)} (hF : AlmostIntRep T F) (c : T.KRC) :
    AlmostIntRep T (c • F) := by
  refine ⟨hF.1.smul c, fun δ => ?_⟩
  obtain ⟨ε, h⟩ := hF.2 δ
  refine ⟨ε, fun z hz hl => ?_⟩
  have e : (c • F).value z = T.toPoint z c * F.value z := Fn.value_smul c F z
  rw [e, h z hz hl, mul_zero]

/-- A finite point lies in some polydisc `𝔬(0, δ)`. -/
theorem exists_delta_lt (T : Setting M) {m' : ℕ} (a : Fin (m'+1) → VFType (M := M)) :
    ∃ δ : Values.Gamma (M := M), ∀ i, δ.val < vval (a i) := by
  obtain ⟨δ, hδ⟩ := FourierSection3.exists_gamma_lt T (Finset.univ.inf' Finset.univ_nonempty (fun i => vval (a i)))
  exact ⟨δ, fun i => lt_of_lt_of_le hδ (Finset.inf'_le _ (Finset.mem_univ i))⟩


/-! ### Values at definable points -/

theorem valueAt_mem_of_almost {T : Setting M} {G : T.Fn (m+1)} (hG : AlmostIntRep T G)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real) :
    valueAt T a ha G ∈ fnbOmega T := by
  obtain ⟨δ, hδ⟩ := exists_delta_lt T a
  obtain ⟨ε, hε⟩ := hG.2 δ
  refine ⟨LastInv.valueAt a ha hG.1, (show LastBound ε (valueAt T a ha G) from fun d hd => ?_).hasBoundedSupport⟩
  show (G.pull (prependPM T a ha)).value d = 0
  rw [Fn.value_pull, hε _ (fun i => by rw [prependPM_castSucc]; exact hδ i)
    (by rw [prependPM_last]; exact hd), map_zero]

/-- **The value `g(a) ∈ KCC_T`** of an almost integrable representative at a point definable over `T`. -/
def valK (T : Setting M) {G : T.Fn (m+1)} (hG : AlmostIntRep T G) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) : KCC T :=
  kccMk T ⟨valueAt T a ha G, valueAt_mem_of_almost hG a ha⟩

/-! ### Open polydiscs with one radius, and integrals over them -/

/-- **`𝔬(a, γ)`**, all radii `γ`. -/
def ballT (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) : VFSet T m :=
  polydisc T a ha (fun _ => γ) (fun _ => hγ)

theorem mem_ballT (T : Setting M) (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (x : Fin (m+1) → VFType (M := M)) :
    x ∈ (ballT T a ha γ hγ).carrier ↔ ∀ i, γ.val < vval (x i - a i) := Iff.rfl

/-- A point of `𝔬(a, γ)` lies in `𝔬(0, min γ δ)` when `a ∈ 𝔬(0, δ)`. -/
theorem lt_vval_of_mem_ball {a x : Fin (m+1) → VFType (M := M)} {γ δ : Values.Gamma (M := M)}
    (hx : ∀ i, γ.val < vval (x i - a i)) (hδ : ∀ i, δ.val < vval (a i)) (i : Fin (m+1)) :
    (min γ δ).val < vval (x i) := by
  have e : x i = (x i - a i) + a i := by ring
  rw [e]
  exact lt_vval_add (lt_of_le_of_lt (show (min γ δ).val ≤ γ.val from min_le_left γ δ) (hx i))
    (lt_of_le_of_lt (show (min γ δ).val ≤ δ.val from min_le_right γ δ) (hδ i))

/-- **The restriction of an almost integrable representative to `𝔬(a, γ)` is integrable.** -/
theorem restrA_ballT_mem {T : Setting M} {G : T.Fn (m+1)} (hG : AlmostIntRep T G)
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ T.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) :
    restrA T (ballT T a ha γ hγ) G ∈ intRepSubmodule T m := by
  obtain ⟨δ, hδ⟩ := exists_delta_lt T a
  obtain ⟨ε, hε⟩ := hG.2 (min γ δ)
  refine ⟨LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) hG.1, ε, fun z hz => ?_⟩
  by_cases hin : (selInit T m).toFun z ∈ (ballT T a ha γ hγ).carrier
  · rw [restrA_value, hε z (fun i => lt_vval_of_mem_ball hin hδ i) hz, mul_zero]
  · exact restrA_value_eq_zero G hin

/-- **`∫_{𝔬(a, γ)} g ∈ KCC_T`.** -/
def intBall (T : Setting M) {G : T.Fn (m+1)} (hG : AlmostIntRep T G) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) : KCC T :=
  integralIfn (S := T) m (Submodule.Quotient.mk ⟨restrA T (ballT T a ha γ hγ) G, restrA_ballT_mem hG a ha γ hγ⟩)

end FourierSection5
