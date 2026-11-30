import FourierSection3.Uniformize
import FourierSection3.TermMaps
import FourierSection3.KCCAlgebra

/-!
# Constancy of `KCC`-valued functions, as equality of two functions

A function `f ∈ fn(VF^{m+1}, KCC)` is represented by `F ∈ fn(VF^{m+1} × VF, KRC)`, the last
coordinate `d` being the variable of `fn(Ω)`. As in Definition 4.5,
`f` is **constant** on a set `X ⊆ VF^{m+1}` if `f(x) = f(x')` in `KCC_{x,x'}` for all `x, x' ∈ X`,
that is, the difference `F(x, ·) - F(x', ·)` is `𝒪`-invariant:
`F(x, d) - F(x', d) = F(x, d - e) - F(x', d - e)` in `KRC_{x,x',d,e}` for `d ∈ VF` and `e ∈ 𝒪`
(`PairConst`; the equality is required in every base containing the four points, which is the same
as in `KRC_{x,x',d,e}`).

On the space of the tuples `(x, x', d, e)` (`pmk`) these are the values of the two functions
`pairL F = F(x, d) - F(x', d)` and `pairR F = F(x, d - e) - F(x', d - e)`, pullbacks of `F` along
coordinate maps (`pairConst_iff`). Hence the set of tuples where the equality holds is a union of
sets definable over `S` (`pairEq_iff_valid`, from `fn_value_eq_iff_valid`): the equalities are
witnessed by formulas.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Coordinates of the tuples `(x, x', d, e)` -/

section Coords

variable {α : Type} {m : ℕ}

/-- The tuples `(x, x', d, e)` with `x, x' ∈ VF^{m+1}` have `pairDim m + 1` coordinates. -/
abbrev pairDim (m : ℕ) : ℕ := (m+1)+(m+1)+1

/-- The tuple `(x, x', d, e)`. -/
def pmk (x x' : Fin (m+1) → α) (d e : α) : Fin (pairDim m + 1) → α :=
  Fin.snoc (Fin.snoc (Fin.append x x') d) e

/-- The index of `xᵢ`. -/
def iX (i : Fin (m+1)) : Fin (pairDim m + 1) := (Fin.castAdd (m+1) i).castSucc.castSucc
/-- The index of `x'ᵢ`. -/
def iX' (i : Fin (m+1)) : Fin (pairDim m + 1) := (Fin.natAdd (m+1) i).castSucc.castSucc
/-- The index of `d`. -/
def iD : Fin (pairDim m + 1) := (Fin.last ((m+1)+(m+1))).castSucc
/-- The index of `e`. -/
def iE : Fin (pairDim m + 1) := Fin.last ((m+1)+(m+1)+1)

/-- The components of a tuple. -/
def pX (z : Fin (pairDim m + 1) → α) : Fin (m+1) → α := fun i => z (iX i)
def pX' (z : Fin (pairDim m + 1) → α) : Fin (m+1) → α := fun i => z (iX' i)
def pD (z : Fin (pairDim m + 1) → α) : α := z iD
def pE (z : Fin (pairDim m + 1) → α) : α := z iE

@[simp] theorem pmk_iX (x x' : Fin (m+1) → α) (d e : α) (i : Fin (m+1)) : pmk x x' d e (iX i) = x i := by
  simp only [pmk, iX, Fin.snoc_castSucc, Fin.append_left]

@[simp] theorem pmk_iX' (x x' : Fin (m+1) → α) (d e : α) (i : Fin (m+1)) : pmk x x' d e (iX' i) = x' i := by
  simp only [pmk, iX', Fin.snoc_castSucc, Fin.append_right]

@[simp] theorem pmk_iD (x x' : Fin (m+1) → α) (d e : α) : pmk x x' d e iD = d := by
  simp only [pmk, iD, Fin.snoc_castSucc, Fin.snoc_last]

@[simp] theorem pmk_iE (x x' : Fin (m+1) → α) (d e : α) : pmk x x' d e iE = e := by
  simp only [pmk, iE, Fin.snoc_last]

@[simp] theorem pX_pmk (x x' : Fin (m+1) → α) (d e : α) : pX (pmk x x' d e) = x := funext fun i => pmk_iX x x' d e i
@[simp] theorem pX'_pmk (x x' : Fin (m+1) → α) (d e : α) : pX' (pmk x x' d e) = x' := funext fun i => pmk_iX' x x' d e i
@[simp] theorem pD_pmk (x x' : Fin (m+1) → α) (d e : α) : pD (pmk x x' d e) = d := pmk_iD x x' d e
@[simp] theorem pE_pmk (x x' : Fin (m+1) → α) (d e : α) : pE (pmk x x' d e) = e := pmk_iE x x' d e

theorem pmk_eta (z : Fin (pairDim m + 1) → α) : pmk (pX z) (pX' z) (pD z) (pE z) = z := by
  funext k
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · exact pmk_iE _ _ _ _
  · refine Fin.lastCases ?_ (fun k'' => ?_) k'
    · exact pmk_iD _ _ _ _
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k''
      · exact pmk_iX (pX z) (pX' z) (pD z) (pE z) i
      · exact pmk_iX' (pX z) (pX' z) (pD z) (pE z) i

theorem comp_pmk {β : Type} (g : α → β) (x x' : Fin (m+1) → α) (d e : α) :
    g ∘ pmk x x' d e = pmk (g ∘ x) (g ∘ x') (g d) (g e) := by
  rw [← pmk_eta (g ∘ pmk x x' d e)]
  congr 1 <;> first | (funext i; simp [pX, pX', Function.comp_apply]) | simp [pD, pE, Function.comp_apply]

end Coords

/-! ### The coordinate maps -/

variable (S : Setting M) {m : ℕ}

/-- The terms of the map `(x, x', d, e) ↦ (y, last)` with `yᵢ` the coordinate `xs i`. -/
def pairTm (xs : Fin (m+1) → Fin (pairDim m + 1)) (last : VTm M (pairDim m + 1)) :
    Fin (m+1+1) → VTm M (pairDim m + 1) :=
  Fin.lastCases last (fun i => VTm.proj (xs i))

theorem pairTm_base (xs : Fin (m+1) → Fin (pairDim m + 1)) (last : VTm M (pairDim m + 1))
    (hl : last.Base S.base.real) : ∀ i, (pairTm xs last i).Base S.base.real := fun i => by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [pairTm, Fin.lastCases_last]; exact hl
  · simp only [pairTm, Fin.lastCases_castSucc]; trivial

/-- `(x, x', d, e) ↦ (x, d)`. -/
def piXD : S.VFPointMap (pairDim m) (m+1) :=
  tmPointMap S (pairTm iX (VTm.proj iD)) (pairTm_base S _ _ trivial)
/-- `(x, x', d, e) ↦ (x', d)`. -/
def piX'D : S.VFPointMap (pairDim m) (m+1) :=
  tmPointMap S (pairTm iX' (VTm.proj iD)) (pairTm_base S _ _ trivial)
/-- `(x, x', d, e) ↦ (x, d - e)`. -/
def piXDE : S.VFPointMap (pairDim m) (m+1) :=
  tmPointMap S (pairTm iX (VTm.sub (VTm.proj iD) (VTm.proj iE))) (pairTm_base S _ _ ⟨trivial, trivial⟩)
/-- `(x, x', d, e) ↦ (x', d - e)`. -/
def piX'DE : S.VFPointMap (pairDim m) (m+1) :=
  tmPointMap S (pairTm iX' (VTm.sub (VTm.proj iD) (VTm.proj iE))) (pairTm_base S _ _ ⟨trivial, trivial⟩)

variable {S}

theorem pairTm_eval (xs : Fin (m+1) → Fin (pairDim m + 1)) (last : VTm M (pairDim m + 1))
    (z : Fin (pairDim m + 1) → VFType (M := M)) :
    (fun i => (pairTm xs last i).eval z) = Fin.snoc (fun i => z (xs i)) (last.eval z) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [pairTm, Fin.lastCases_last, Fin.snoc_last]
  · simp only [pairTm, Fin.lastCases_castSucc, Fin.snoc_castSucc, VTm.eval]

theorem piXD_apply (z : Fin (pairDim m + 1) → VFType (M := M)) :
    (piXD S).toFun z = Fin.snoc (pX z) (pD z) := pairTm_eval _ _ z
theorem piX'D_apply (z : Fin (pairDim m + 1) → VFType (M := M)) :
    (piX'D S).toFun z = Fin.snoc (pX' z) (pD z) := pairTm_eval _ _ z
theorem piXDE_apply (z : Fin (pairDim m + 1) → VFType (M := M)) :
    (piXDE S).toFun z = Fin.snoc (pX z) (pD z - pE z) := pairTm_eval _ _ z
theorem piX'DE_apply (z : Fin (pairDim m + 1) → VFType (M := M)) :
    (piX'DE S).toFun z = Fin.snoc (pX' z) (pD z - pE z) := pairTm_eval _ _ z

variable (S)

/-- `F(x, d) - F(x', d)` on the tuples `(x, x', d, e)`. -/
def pairL (F : S.Fn (m+1)) : S.Fn (pairDim m) := F.pull (piXD S) - F.pull (piX'D S)

/-- `F(x, d - e) - F(x', d - e)` on the tuples `(x, x', d, e)`. -/
def pairR (F : S.Fn (m+1)) : S.Fn (pairDim m) := F.pull (piXDE S) - F.pull (piX'DE S)

/-! ### Constancy -/

/-- **`f` is constant on `X`**: `f(x) = f(x')` in `KCC_{x,x'}` for all `x, x' ∈ X`, i.e.
`F(x, d) - F(x', d) = F(x, d - e) - F(x', d - e)` for `d ∈ VF`, `e ∈ 𝒪`, in every base containing
the four points. -/
def PairConst (F : S.Fn (m+1)) (X : Set (Fin (m+1) → VFType (M := M))) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, ∀ d e : VFType (M := M), e ∈ OOset → ∀ (T : Setting M)
    (h₁ : (S.extendVF (Fin.snoc x d)).Le T) (h₂ : (S.extendVF (Fin.snoc x' d)).Le T)
    (h₃ : (S.extendVF (Fin.snoc x (d - e))).Le T) (h₄ : (S.extendVF (Fin.snoc x' (d - e))).Le T),
    krcExt h₁ (F.value (Fin.snoc x d)) - krcExt h₂ (F.value (Fin.snoc x' d)) =
      krcExt h₃ (F.value (Fin.snoc x (d - e))) - krcExt h₄ (F.value (Fin.snoc x' (d - e)))

variable {S}

theorem PairConst.mono {F : S.Fn (m+1)} {X Y : Set (Fin (m+1) → VFType (M := M))} (hXY : Y ⊆ X)
    (h : PairConst S F X) : PairConst S F Y :=
  fun x hx x' hx' => h x (hXY hx) x' (hXY hx')

/-- Base change of the value at equal points. -/
theorem krcExt_value_eq_of_eq {n : ℕ} (F : S.Fn n) {p p' : Fin (n+1) → VFType (M := M)} (hp : p = p')
    {T : Setting M} (h : (S.extendVF p).Le T) (h' : (S.extendVF p').Le T) :
    krcExt h (F.value p) = krcExt h' (F.value p') := by
  subst hp; rfl

theorem snoc_le_pair (z : Fin (pairDim m + 1) → VFType (M := M)) (y : Fin (m+1) → VFType (M := M))
    (hy : ∀ i, (y i).val ∈ (S.extendVF z).base.real) (t : VFType (M := M))
    (ht : t.val ∈ (S.extendVF z).base.real) : (S.extendVF (Fin.snoc y t)).Le (S.extendVF z) :=
  S.le_extendVF_of_mem _ _ (fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact ht
    · simp only [Fin.snoc_castSucc]; exact hy j)

theorem pairL_value (F : S.Fn (m+1)) (z : Fin (pairDim m + 1) → VFType (M := M))
    (x x' : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)) (hx : pX z = x) (hx' : pX' z = x')
    (hd : pD z = d) {T : Setting M} (hz : (S.extendVF z).Le T)
    (h₁ : (S.extendVF (Fin.snoc x d)).Le T) (h₂ : (S.extendVF (Fin.snoc x' d)).Le T) :
    krcExt hz ((pairL S F).value z) =
      krcExt h₁ (F.value (Fin.snoc x d)) - krcExt h₂ (F.value (Fin.snoc x' d)) := by
  have A₁ : krcExt hz ((F.pull (piXD S)).value z) = krcExt h₁ (F.value (Fin.snoc x d)) :=
    (congrArg (krcExt hz) (Fn.value_pull _ F z)).trans ((krcExt_comp _ hz _).trans
      (krcExt_value_eq_of_eq F ((piXD_apply z).trans (by rw [hx, hd])) _ h₁))
  have A₂ : krcExt hz ((F.pull (piX'D S)).value z) = krcExt h₂ (F.value (Fin.snoc x' d)) :=
    (congrArg (krcExt hz) (Fn.value_pull _ F z)).trans ((krcExt_comp _ hz _).trans
      (krcExt_value_eq_of_eq F ((piX'D_apply z).trans (by rw [hx', hd])) _ h₂))
  exact (congrArg (krcExt hz) (value_sub' S _ _ z)).trans ((map_sub _ _ _).trans (congrArg₂ (· - ·) A₁ A₂))

theorem pairR_value (F : S.Fn (m+1)) (z : Fin (pairDim m + 1) → VFType (M := M))
    (x x' : Fin (m+1) → VFType (M := M)) (d e : VFType (M := M)) (hx : pX z = x) (hx' : pX' z = x')
    (hd : pD z = d) (he : pE z = e) {T : Setting M} (hz : (S.extendVF z).Le T)
    (h₃ : (S.extendVF (Fin.snoc x (d - e))).Le T) (h₄ : (S.extendVF (Fin.snoc x' (d - e))).Le T) :
    krcExt hz ((pairR S F).value z) =
      krcExt h₃ (F.value (Fin.snoc x (d - e))) - krcExt h₄ (F.value (Fin.snoc x' (d - e))) := by
  have A₁ : krcExt hz ((F.pull (piXDE S)).value z) = krcExt h₃ (F.value (Fin.snoc x (d - e))) :=
    (congrArg (krcExt hz) (Fn.value_pull _ F z)).trans ((krcExt_comp _ hz _).trans
      (krcExt_value_eq_of_eq F ((piXDE_apply z).trans (by rw [hx, hd, he])) _ h₃))
  have A₂ : krcExt hz ((F.pull (piX'DE S)).value z) = krcExt h₄ (F.value (Fin.snoc x' (d - e))) :=
    (congrArg (krcExt hz) (Fn.value_pull _ F z)).trans ((krcExt_comp _ hz _).trans
      (krcExt_value_eq_of_eq F ((piX'DE_apply z).trans (by rw [hx', hd, he])) _ h₄))
  exact (congrArg (krcExt hz) (value_sub' S _ _ z)).trans ((map_sub _ _ _).trans (congrArg₂ (· - ·) A₁ A₂))

/-- **Constancy as equality of two functions.** `f` is constant on `X` iff `pairL F` and `pairR F`
have the same value at every tuple `(x, x', d, e)` with `x, x' ∈ X` and `e ∈ 𝒪`. -/
theorem pairConst_iff (F : S.Fn (m+1)) (X : Set (Fin (m+1) → VFType (M := M))) :
    PairConst S F X ↔ ∀ z : Fin (pairDim m + 1) → VFType (M := M), pX z ∈ X → pX' z ∈ X → pE z ∈ OOset →
      (pairL S F).value z = (pairR S F).value z := by
  constructor
  · intro h z hx hx' he
    have hc : ∀ k, (z k).val ∈ (S.extendVF z).base.real := S.extendVF_contains z
    have hde : (pD z - pE z).val ∈ (S.extendVF z).base.real := sub_mem_base _ (hc _) (hc _)
    let h₁ := snoc_le_pair z (pX z) (fun i => hc _) (pD z) (hc _)
    let h₂ := snoc_le_pair z (pX' z) (fun i => hc _) (pD z) (hc _)
    let h₃ := snoc_le_pair z (pX z) (fun i => hc _) _ hde
    let h₄ := snoc_le_pair z (pX' z) (fun i => hc _) _ hde
    have eq := h _ hx _ hx' _ _ he _ h₁ h₂ h₃ h₄
    have e1 := pairL_value F z (pX z) (pX' z) (pD z) rfl rfl rfl (Le.refl' _) h₁ h₂
    have e2 := pairR_value F z (pX z) (pX' z) (pD z) (pE z) rfl rfl rfl rfl (Le.refl' _) h₃ h₄
    exact (krcExt_refl _ _ _).symm.trans ((e1.trans (eq.trans e2.symm)).trans (krcExt_refl _ _ _))
  · intro h x hx x' hx' d e he T h₁ h₂ h₃ h₄
    let z := pmk x x' d e
    have hdT : d.val ∈ T.base.real := by
      have := h₁.real (S.extendVF_contains (Fin.snoc x d) (Fin.last _))
      simpa only [Fin.snoc_last] using this
    have hdeT : (d - e).val ∈ T.base.real := by
      have := h₃.real (S.extendVF_contains (Fin.snoc x (d - e)) (Fin.last _))
      simpa only [Fin.snoc_last] using this
    have hST : S.Le T := Le.trans' (S.le_extendVF _) h₁
    have hzT : (S.extendVF z).Le T := le_extendVF_of_le hST z (fun k => by
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · have : z (Fin.last _) = e := pmk_iE x x' d e
        rw [this]
        have he' : e = d - (d - e) := (sub_sub_cancel d e).symm
        rw [he']
        exact sub_mem_base _ hdT hdeT
      · refine Fin.lastCases ?_ (fun k'' => ?_) k'
        · have : z (Fin.castSucc (Fin.last _)) = d := pmk_iD x x' d e
          rw [this]; exact hdT
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) k''
          · have : z (Fin.castSucc (Fin.castSucc (Fin.castAdd (m+1) i))) = x i := pmk_iX x x' d e i
            rw [this]
            have := h₁.real (S.extendVF_contains (Fin.snoc x d) i.castSucc)
            simpa only [Fin.snoc_castSucc] using this
          · have : z (Fin.castSucc (Fin.castSucc (Fin.natAdd (m+1) i))) = x' i := pmk_iX' x x' d e i
            rw [this]
            have := h₂.real (S.extendVF_contains (Fin.snoc x' d) i.castSucc)
            simpa only [Fin.snoc_castSucc] using this)
    have hv := congrArg (krcExt hzT) (h z (by simp only [z, pX_pmk]; exact hx)
      (by simp only [z, pX'_pmk]; exact hx') (by simp only [z, pE_pmk]; exact he))
    have e1 := pairL_value F z x x' d (pX_pmk x x' d e) (pX'_pmk x x' d e) (pD_pmk x x' d e) hzT h₁ h₂
    have e2 := pairR_value F z x x' d e (pX_pmk x x' d e) (pX'_pmk x x' d e) (pD_pmk x x' d e)
      (pE_pmk x x' d e) hzT h₃ h₄
    exact e1.symm.trans (hv.trans e2)

/-- **The equalities defining constancy are witnessed by formulas**: the tuples `(x, x', d, e)` at
which `F(x, d) - F(x', d) = F(x, d - e) - F(x', d - e)` holds form a union of sets definable over
`S`. -/
theorem pairEq_iff_valid (F : S.Fn (m+1)) :
    ∃ (I : Type) (valid : I → Set (Fin (pairDim m + 1) → M)),
      (∀ i, DefinableOverBase S.base (fun _ => .vf) (valid i)) ∧
      ∀ z : Fin (pairDim m + 1) → VFType (M := M),
        (pairL S F).value z = (pairR S F).value z ↔ ∃ i, vfValues z ∈ valid i :=
  fn_value_eq_iff_valid (pairL S F) (pairR S F)

end FourierSection3
