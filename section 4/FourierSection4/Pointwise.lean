import FourierSection4.Fourier

/-!
# Values at definable points

Over a setting `S` (in the paper `S⟨b⟩`) and a point `b ∈ VF(S)^{m+1}`:

* `twistRep b F`: `(x, d) ↦ F(x, d - x · b)`, representing `x ↦ f(x) exp_b(x)`;
* **Lemma 4.2** (`twistRep_mem`): if `F` is an integrable representative vanishing for
  `x ∉ 𝔬(0, α)`, then `twistRep b F` is an integrable representative, so
  `f̂(b) = ∫ f exp_b ∈ KCC` is defined (`fourierAt`); it depends only on the class of `F`
  (`fourierAt_congr`) and is `KRC`-linear;
* `valueAt a F`: `d ↦ F(a, d)`, representing the value `f(a) ∈ KCC` (`valueKCC`).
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

/-! ### `(x, d) ↦ (x, d - x · b)` -/

/-- The terms of `(x, d) ↦ (x, d - x · b)`. -/
def twistTm {m : ℕ} (b : Fin (m+1) → VFType (M := M)) : Fin (m+1+1) → PTm M (m+1+1) :=
  Fin.lastCases
    (PTm.sub (PTm.proj (Fin.last _)) (PTm.dot (m+1) (fun i => PTm.proj i.castSucc) (fun i => PTm.const (b i))))
    (fun i => PTm.proj i.castSucc)

theorem twistTm_base {Sx : Set M} (h0 : (0 : VFType (M := M)).val ∈ Sx) {m : ℕ}
    (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ Sx) : ∀ i, (twistTm b i).Base Sx := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [twistTm, Fin.lastCases_last]
    exact ⟨trivial, PTm.base_dot h0 _ _ _ (fun _ => trivial) hb⟩
  | cast i => rw [twistTm, Fin.lastCases_castSucc]; exact trivial

variable (S : Setting M)

/-- **`(x, d) ↦ (x, d - x · b)`**, `b` definable. -/
def twistPM {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real) :
    S.VFPointMap (m+1) (m+1) :=
  ptmPointMap S (twistTm b) (twistTm_base (zero_mem_base S) b hb)

/-- **`x ↦ f(x) exp_b(x)`**, represented by `(x, d) ↦ F(x, d - x · b)`. -/
def twistRep {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (F : S.Fn (m+1)) : S.Fn (m+1) :=
  F.pull (twistPM S b hb)

variable {S}

theorem twistPM_castSucc {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin (m+1+1) → VFType (M := M)) (i : Fin (m+1)) : (twistPM S b hb).toFun z i.castSucc = z i.castSucc := by
  show (twistTm b i.castSucc).eval z = _
  rw [twistTm, Fin.lastCases_castSucc]; rfl

theorem twistPM_last {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin (m+1+1) → VFType (M := M)) :
    (twistPM S b hb).toFun z (Fin.last (m+1)) = z (Fin.last (m+1)) - ∑ i, z i.castSucc * b i := by
  show (twistTm b (Fin.last (m+1))).eval z = _
  rw [twistTm, Fin.lastCases_last]
  show z (Fin.last _) - (PTm.dot (m+1) _ _).eval z = _
  rw [PTm.eval_dot]; rfl

theorem twistPM_shift {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (x x' : Fin (m+1+1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin (m+1), x' i.castSucc = x i.castSucc) (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    (∀ i : Fin (m+1), (twistPM S b hb).toFun x' i.castSucc = (twistPM S b hb).toFun x i.castSucc) ∧
      (twistPM S b hb).toFun x' (Fin.last (m+1)) = (twistPM S b hb).toFun x (Fin.last (m+1)) - e := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [twistPM_castSucc, twistPM_castSucc, hin]
  · rw [twistPM_last, twistPM_last, hlast]
    simp only [hin]
    ring

theorem LastInv.twistRep {W : Set (VFType (M := M))} {m : ℕ} (b : Fin (m+1) → VFType (M := M))
    (hb : ∀ i, (b i).val ∈ S.base.real) {F : S.Fn (m+1)} (hF : LastInv S W F) :
    LastInv S W (twistRep S b hb F) :=
  LastInv.pull_shift _ (twistPM_shift b hb) hF

theorem twistRep_add {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (F G : S.Fn (m+1)) : twistRep S b hb (F + G) = twistRep S b hb F + twistRep S b hb G :=
  Fn.pull_add _ F G

theorem twistRep_smul {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (c : S.KRC) (F : S.Fn (m+1)) : twistRep S b hb (c • F) = c • twistRep S b hb F :=
  Fn.pull_smul _ c F

theorem twistRep_sub {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (F G : S.Fn (m+1)) : twistRep S b hb (F - G) = twistRep S b hb F - twistRep S b hb G := by
  have h := twistRep_add b hb (F - G) G
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- **Lemma 4.2**: for `F` an integrable representative vanishing for `x ∉ 𝔬(0, α)` and `b`
definable, `x ↦ f(x) exp_b(x)` is integrable. -/
theorem twistRep_mem {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) {α : Values.Gamma (M := M)} (hFX : XBound S α F) :
    twistRep S b hb F ∈ intRepSubmodule S m := by
  obtain ⟨hinv, γ, hγ⟩ := hF
  refine ⟨LastInv.twistRep b hb hinv, ?_⟩
  let t : Fin (m+1) → Γ∞ := fun i => α.val * vval (b i)
  let β : Γ∞ := min γ.val (Finset.univ.inf' Finset.univ_nonempty t)
  obtain ⟨γ₀, hγ₀⟩ := exists_gamma_lt S β
  refine ⟨γ₀, fun (z : Fin (m+1+1) → VFType (M := M)) hz => ?_⟩
  show (F.pull (twistPM S b hb)).value z = 0
  rw [Fn.value_pull]
  suffices h : F.value ((twistPM S b hb).toFun z) = 0 by rw [h, map_zero]
  by_cases hx : ∀ i : Fin (m+1), α.val < vval ((twistPM S b hb).toFun z i.castSucc)
  · apply hγ
    intro hlt
    apply hz
    have hX : ∀ i : Fin (m+1), α.val < vval (z i.castSucc) := fun i => by
      have := hx i; rwa [twistPM_castSucc] at this
    have e : z (Fin.last (m+1)) = (twistPM S b hb).toFun z (Fin.last (m+1)) + ∑ i, z i.castSucc * b i := by
      rw [twistPM_last]; ring
    rw [e]
    refine lt_of_lt_of_le hγ₀ (le_vval_add ?_ ?_)
    · exact le_trans (min_le_left _ _) (le_of_lt hlt)
    · apply le_vval_sum
      intro i
      have hti : β ≤ t i := le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i))
      refine le_trans hti ?_
      rw [vval_mul]
      apply mul_le_mul_left
      exact le_of_lt (hX i)
  · exact hFX _ hx

/-! ### `f̂(b)` -/

/-- The representative of `f̂(b) = ∫ f exp_b` in `fn^b(Ω)`. -/
def fourierAtRep {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) {α : Values.Gamma (M := M)} (hFX : XBound S α F) :
    fnbOmega S :=
  lebOmega m ⟨twistRep S b hb F, twistRep_mem b hb hF hFX⟩

/-- **`f̂(b) = ∫ f(x) exp_b(x) ∈ KCC`** for `b` definable. -/
def fourierAt {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) {α : Values.Gamma (M := M)} (hFX : XBound S α F) :
    KCC S :=
  kccMk S (fourierAtRep b hb hF hFX)

theorem fourierAt_eq_integralIfn {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) {α : Values.Gamma (M := M)} (hFX : XBound S α F) :
    fourierAt b hb hF hFX =
      integralIfn (S := S) m (Submodule.Quotient.mk ⟨twistRep S b hb F, twistRep_mem b hb hF hFX⟩) := rfl

/-- `f̂(b)` depends only on the class of `F`. -/
theorem fourierAt_congr {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    {F G : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) (hG : G ∈ intRepSubmodule S m)
    {α β : Values.Gamma (M := M)} (hFX : XBound S α F) (hGX : XBound S β G)
    (hFG : LastInv S OOset (F - G)) : fourierAt b hb hF hFX = fourierAt b hb hG hGX := by
  unfold fourierAt
  rw [kccMk_eq_iff]
  refine ⟨?_, Submodule.sub_mem _ (fourierAtRep b hb hF hFX).2.2 (fourierAtRep b hb hG hGX).2.2⟩
  show LastInv S OOset (lebIter (m+1) (twistRep S b hb F) - lebIter (m+1) (twistRep S b hb G))
  rw [← lebIter_sub, ← twistRep_sub]
  exact (LastInv.twistRep b hb hFG).lebIter

/-! ### Values at definable points -/

/-- The terms of `d ↦ (a, d)`. -/
def prependTm {m : ℕ} (a : Fin (m+1) → VFType (M := M)) : Fin (m+1+1) → PTm M (0+1) :=
  Fin.lastCases (PTm.proj 0) (fun i => PTm.const (a i))

theorem prependTm_base {Sx : Set M} {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ Sx) :
    ∀ i, (prependTm a i).Base Sx := by
  intro i
  cases i using Fin.lastCases with
  | last => rw [prependTm, Fin.lastCases_last]; exact trivial
  | cast i => rw [prependTm, Fin.lastCases_castSucc]; exact ha i

variable (S) in
/-- **`d ↦ (a, d)`**, `a` definable. -/
def prependPM {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real) :
    S.VFPointMap 0 (m+1) :=
  ptmPointMap S (prependTm a) (prependTm_base a ha)

theorem prependPM_castSucc {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (d : Fin (0+1) → VFType (M := M)) (i : Fin (m+1)) : (prependPM S a ha).toFun d i.castSucc = a i := by
  show (prependTm a i.castSucc).eval d = _
  rw [prependTm, Fin.lastCases_castSucc]; rfl

theorem prependPM_last {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (d : Fin (0+1) → VFType (M := M)) : (prependPM S a ha).toFun d (Fin.last (m+1)) = d 0 := by
  show (prependTm a (Fin.last _)).eval d = _
  rw [prependTm, Fin.lastCases_last]; rfl

variable (S) in
/-- **The value `f(a)`**: `d ↦ F(a, d)`. -/
def valueAt {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real) (F : S.Fn (m+1)) :
    S.Fn 0 :=
  F.pull (prependPM S a ha)

theorem prependPM_shift {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (x x' : Fin (0+1) → VFType (M := M)) (e : VFType (M := M))
    (_hin : ∀ i : Fin 0, x' i.castSucc = x i.castSucc) (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    (∀ i : Fin (m+1), (prependPM S a ha).toFun x' i.castSucc = (prependPM S a ha).toFun x i.castSucc) ∧
      (prependPM S a ha).toFun x' (Fin.last (m+1)) = (prependPM S a ha).toFun x (Fin.last (m+1)) - e := by
  refine ⟨fun i => by rw [prependPM_castSucc, prependPM_castSucc], ?_⟩
  rw [prependPM_last, prependPM_last]
  exact hlast

theorem LastInv.valueAt {W : Set (VFType (M := M))} {m : ℕ} (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ S.base.real) {F : S.Fn (m+1)} (hF : LastInv S W F) :
    LastInv S W (valueAt S a ha F) :=
  LastInv.pull_shift _ (prependPM_shift a ha) hF

theorem LastBound.valueAt {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    {F : S.Fn (m+1)} {γ : Values.Gamma (M := M)} (hF : LastBound γ F) : LastBound γ (valueAt S a ha F) :=
  fun d hd => by
    show (F.pull (prependPM S a ha)).value d = 0
    rw [Fn.value_pull, hF _ (by rw [prependPM_last]; exact hd), map_zero]

theorem valueAt_mem {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) : valueAt S a ha F ∈ fnbOmega S := by
  obtain ⟨hinv, γ, hγ⟩ := hF
  exact ⟨LastInv.valueAt a ha hinv, (LastBound.valueAt a ha hγ).hasBoundedSupport⟩

/-- **`f(a) ∈ KCC`** for `a` definable. -/
def valueKCC {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) : KCC S :=
  kccMk S ⟨valueAt S a ha F, valueAt_mem a ha hF⟩

end FourierSection4
