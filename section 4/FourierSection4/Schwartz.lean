import FourierSection4.Inversion

/-!
# Schwartz–Bruhat functions (Definition 4.7, Lemma 4.9, Proposition 4.10)

* **Lemma 4.9** (`lemma_4_9`): for `a ∈ VF(S)^×`, the form `a̲` is the constant `rv(a)^{m+1}`, so it
  multiplies representatives by `𝐦_{v(a)}^{m+1}`, `𝐦_{v(a)} = [rv(a)]₀` (`mFactor`), and
  `∫ a̲ f = 𝐦_{v(a)}^{m+1} ∫ f` by `KRC`-linearity of the integral.
* **Local constancy of `f̂`** (`fourierRep_const`): if `F` vanishes for `x ∉ 𝔬(0, α)`, then
  `F̂(b, d)` and `F̂(b', d)` agree (as values, after base change) whenever `v(bᵢ - b'ᵢ) ≥ -α` for all
  `i`: on the support, `(b - b') · x ∈ 𝔐`. This is the second half of Proposition 4.10; it needs
  neither the averaging formula nor local constancy of `f`.
* **Uniform constancy** (`UnifConst β F`): `f(x + c) = f(x)` for `v(c) > β`, stated as the
  `𝒪`-invariance of `𝟙_{𝔬(0,β)}(c) (F(x + c, d) - F(x, d))`; **Definition 4.7** (`SchwartzRep`):
  integrable representatives with bounded support and a uniform radius of constancy.
  `UnifConst` of `f̂` with `β = -α` (`unifConst_fourierRep`).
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

local notation "Γ∞" => Values.GammaTop (M := M)

variable {S : Setting M}

/-! ### Lemma 4.9 -/

variable (S) in
/-- `rv(a) ∈ RV(S)^×` for `a ∈ VF(S)^×`. -/
def rvUnitDef (a : VFType (M := M)) (ha : a.val ∈ S.base.real) (ha0 : a ≠ 0) : S.RVUnit :=
  ⟨CanonicalRV.encodedRv a, S.C.base.fun_mem Fn.rvMap ![a.val] (fun i => by fin_cases i; exact ha),
    (RVOperations.rv_ne_zero a).mpr ha0⟩

variable (S) in
/-- **`𝐦_{v(a)} = [rv(a)]₀`** for `a ∈ VF(S)^×` (Notation 7.9 as revised). -/
def mFactor (a : VFType (M := M)) (ha : a.val ∈ S.base.real) (ha0 : a ≠ 0) : S.KRC :=
  S.rv0 (rvUnitDef S a ha ha0)

variable (S) in
/-- **`a̲ f`**: the form `a̲ = rv(a)^{m+1}` (Convention 2.17) multiplies representatives by
`[rv(a)]₀^{m+1}`. -/
def formMul {m : ℕ} (a : VFType (M := M)) (ha : a.val ∈ S.base.real) (ha0 : a ≠ 0) (f : Ifn S m) : Ifn S m :=
  mFactor S a ha ha0 ^ (m+1) • f

/-- **Lemma 4.9**: `∫_{(VF^{m+1}, a̲)} f = 𝐦_{v(a)}^{m+1} ∫ f` for `a ∈ VF(S)^×` definable and
`f ∈ ifn(VF^{m+1})`. -/
theorem lemma_4_9 {m : ℕ} (a : VFType (M := M)) (ha : a.val ∈ S.base.real) (ha0 : a ≠ 0) (f : Ifn S m) :
    integralIfn (S := S) m (formMul S a ha ha0 f) = mFactor S a ha ha0 ^ (m+1) • integralIfn (S := S) m f :=
  map_smul _ _ _

/-! ### `f̂` is locally constant -/

/-- **The values of `F̂` at `(b, d)` and `(b', d)` agree** when `F` vanishes for `x ∉ 𝔬(0, α)` and
`v(bᵢ - b'ᵢ) ≥ -α`. -/
theorem fourierRep_const {m : ℕ} {F : S.Fn (m+1)} (hF : LastInv S MMset F) {α : Values.Gamma (M := M)}
    (hFX : XBound S α F) (t t' : Fin (m+1+1) → VFType (M := M)) (hd : t' (Fin.last _) = t (Fin.last _))
    (hb : ∀ i : Fin (m+1), α⁻¹.val ≤ vval (t' i.castSucc - t i.castSucc))
    {U : Setting M} (hU : (S.extendVF t).Le U) (hU' : (S.extendVF t').Le U) :
    krcExt hU ((fourierRep S F).value t) = krcExt hU' ((fourierRep S F).value t') := by
  refine headIntegralIter_value_shift (P := m+1) (j := m) _ _ t t' hU hU' (fun _ => 0) (fun _ => zero_mem_base _) ?_
  intro z h h'
  have hz0 : subVec z (fun _ => 0) = z := by funext i; simp [subVec]
  have cX : ∀ i, appendPt (appendArity (m+1) m) z t (idxX m i) = z i := appendPt_idxX z t
  have cB : ∀ i, appendPt (appendArity (m+1) m) z t (idxB m i) = t i.castSucc := appendPt_idxB z t
  have cL : appendPt (appendArity (m+1) m) z t (Fin.last _) = t (Fin.last _) := appendPt_last z t
  have cX' : ∀ i, appendPt (appendArity (m+1) m) (subVec z (fun _ => 0)) t' (idxX m i) = z i := fun i => by
    rw [appendPt_idxX, hz0]
  have cB' : ∀ i, appendPt (appendArity (m+1) m) (subVec z (fun _ => 0)) t' (idxB m i) = t' i.castSucc :=
    appendPt_idxB _ t'
  have cL' : appendPt (appendArity (m+1) m) (subVec z (fun _ => 0)) t' (Fin.last _) = t' (Fin.last _) :=
    appendPt_last _ t'
  have hzU : ∀ i, (z i).val ∈ (U.extendVF z).base.real := U.extendVF_contains z
  have htU : ∀ i, (t i).val ∈ (U.extendVF z).base.real :=
    fun i => (U.le_extendVF z).real (hU.real (S.extendVF_contains t i))
  have ht'U : ∀ i, (t' i).val ∈ (U.extendVF z).base.real :=
    fun i => (U.le_extendVF z).real (hU'.real (S.extendVF_contains t' i))
  generalize appendPt (appendArity (m+1) m) z t = Q at h cX cB cL ⊢
  generalize appendPt (appendArity (m+1) m) (subVec z (fun _ => 0)) t' = Q' at h' cX' cB' cL' ⊢
  have hwX : ∀ i : Fin (m+1), (twistBig S m).toFun Q i.castSucc = z i := fun i => by
    rw [twistBig_castSucc, cX]
  have hwX' : ∀ i : Fin (m+1), (twistBig S m).toFun Q' i.castSucc = z i := fun i => by
    rw [twistBig_castSucc, cX']
  by_cases hx : ∀ i : Fin (m+1), α.val < vval (z i)
  · let e : VFType (M := M) := ∑ i, z i * (t' i.castSucc - t i.castSucc)
    have he : e ∈ MMset :=
      (mem_MMset_iff _).mpr (lt_vval_sum (one_ne_zero_top (M := M)) _ (fun i => one_lt_vval_prod (hx i) (hb i)))
    have h1 : ∀ i : Fin (m+1), (twistBig S m).toFun Q' i.castSucc = (twistBig S m).toFun Q i.castSucc :=
      fun i => by rw [hwX, hwX']
    have h2 : (twistBig S m).toFun Q' (Fin.last (m+1)) = (twistBig S m).toFun Q (Fin.last (m+1)) - e := by
      rw [twistBig_last, twistBig_last, cL, cL', hd]
      simp only [cX, cX', cB, cB', e, mul_sub, Finset.sum_sub_distrib]
      ring
    have hwU : (S.extendVF (Fin.snoc ((twistBig S m).toFun Q) e)).Le (U.extendVF z) := by
      apply le_extendVF_of_le (FourierSection3.Le.trans' (S.le_extendVF t) (FourierSection3.Le.trans' hU (U.le_extendVF z)))
      intro k
      cases k using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact sum_mem_base _ _ (fun i => mul_mem_base _ (hzU i) (sub_mem_base _ (ht'U _) (htU _)))
      | cast k =>
        rw [Fin.snoc_castSucc]
        exact h.real ((twistBig S m).mem Q k)
    have hh : (S.extendVF ((twistBig S m).toFun Q)).Le (S.extendVF (Fin.snoc ((twistBig S m).toFun Q) e)) :=
      S.le_extendVF_of_mem _ _ (snoc_left_mem' _ e)
    have hh' : (S.extendVF ((twistBig S m).toFun Q')).Le (S.extendVF (Fin.snoc ((twistBig S m).toFun Q) e)) :=
      S.le_extendVF_of_mem _ _ (fun k => by
        cases k using Fin.lastCases with
        | last => rw [h2]; exact sub_mem_base _ (snoc_left_mem' _ e _) (snoc_right_mem' _ e)
        | cast k => rw [h1 k]; exact snoc_left_mem' _ e _)
    have key := hF _ _ e he h1 h2 hh hh'
    calc krcExt h ((fourierKernel S F).value Q)
        = krcExt h (krcExt ((twistBig S m).le Q) (F.value ((twistBig S m).toFun Q))) := congrArg _ (Fn.value_pull _ _ _)
      _ = krcExt hwU (krcExt hh (F.value ((twistBig S m).toFun Q))) :=
          (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
      _ = krcExt hwU (krcExt hh' (F.value ((twistBig S m).toFun Q'))) := congrArg _ key
      _ = krcExt h' (krcExt ((twistBig S m).le Q') (F.value ((twistBig S m).toFun Q'))) :=
          (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
      _ = krcExt h' ((fourierKernel S F).value Q') := congrArg _ (Fn.value_pull _ _ _).symm
  · have h0 : F.value ((twistBig S m).toFun Q) = 0 := hFX _ (fun h => hx fun i => by rw [← hwX]; exact h i)
    have h0' : F.value ((twistBig S m).toFun Q') = 0 := hFX _ (fun h => hx fun i => by rw [← hwX']; exact h i)
    calc krcExt h ((fourierKernel S F).value Q)
        = krcExt h (krcExt ((twistBig S m).le Q) (F.value ((twistBig S m).toFun Q))) := congrArg _ (Fn.value_pull _ _ _)
      _ = 0 := (congrArg (krcExt h) ((congrArg (krcExt _) h0).trans (map_zero _))).trans (map_zero _)
      _ = krcExt h' (krcExt ((twistBig S m).le Q') (F.value ((twistBig S m).toFun Q'))) :=
          ((congrArg (krcExt h') ((congrArg (krcExt _) h0').trans (map_zero _))).trans (map_zero _)).symm
      _ = krcExt h' ((fourierKernel S F).value Q') := congrArg _ (Fn.value_pull _ _ _).symm

/-! ### Uniform constancy and Definition 4.7 -/

/-- The terms of `(x, c, d) ↦ (x + c, d)`. -/
def addTm (m : ℕ) : Fin (m+1+1) → PTm M ((m+1)+(m+1)+1) :=
  Fin.lastCases (PTm.proj (Fin.last _)) (fun i => PTm.add (PTm.proj (idxX m i)) (PTm.proj (idxB m i)))

/-- The terms of `(x, c, d) ↦ (x, d)`. -/
def projXDTm (m : ℕ) : Fin (m+1+1) → PTm M ((m+1)+(m+1)+1) :=
  Fin.lastCases (PTm.proj (Fin.last _)) (fun i => PTm.proj (idxX m i))

variable (S) in
def addPM (m : ℕ) : S.VFPointMap ((m+1)+(m+1)) (m+1) :=
  ptmPointMap S (addTm m) (fun k => by
    cases k using Fin.lastCases with
    | last => rw [addTm, Fin.lastCases_last]; exact trivial
    | cast i => rw [addTm, Fin.lastCases_castSucc]; exact ⟨trivial, trivial⟩)

variable (S) in
def projXDPM (m : ℕ) : S.VFPointMap ((m+1)+(m+1)) (m+1) :=
  ptmPointMap S (projXDTm m) (fun k => by
    cases k using Fin.lastCases with
    | last => rw [projXDTm, Fin.lastCases_last]; exact trivial
    | cast i => rw [projXDTm, Fin.lastCases_castSucc]; exact trivial)

variable (S) in
/-- **Uniform constancy with radius `β`**: `f(x + c) = f(x)` for `v(c) > β`, i.e.
`𝟙_{𝔬(0,β)}(c) (F(x + c, d) - F(x, d))` represents `0` on `(x, c, d)`. -/
def UnifConst {m : ℕ} (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) (F : S.Fn (m+1)) : Prop :=
  LastInv S OOset ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (F.pull (addPM S m) - F.pull (projXDPM S m)))

variable (S) in
/-- **Definition 4.7, with a uniform radius of constancy**: integrable representatives vanishing
outside a polydisc `𝔬(0, α)` with `α ∈ Γ(S)` and uniformly locally constant with a radius in `Γ(S)`. -/
def SchwartzRep {m : ℕ} (F : S.Fn (m+1)) : Prop :=
  F ∈ intRepSubmodule S m ∧ (∃ α : Values.Gamma (M := M), α ∈ S.base.gamma ∧ XBound S α F) ∧
    ∃ (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma), UnifConst S β hβ F

end FourierSection4
