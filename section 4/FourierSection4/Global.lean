import FourierSection4.Link
import FourierSection4.Unconditional

/-!
# Global statements from pointwise ones (Proposition 4.10, global form)

* **Base change** (`lastInv_baseChangeFn`, `baseChangeFn_mem`, `xBound_baseChangeFn`,
  `unifConst_baseChangeFn`): the properties of representatives used in this section are preserved by
  the base change `S ≤ T`.
* **Slices** (`lastInv_of_slices`): a representative `G` on `VF^{m+1} × VF` is `W`-invariant in the
  last coordinate as soon as, for every `a ∈ VF^{m+1}`, the function `d ↦ G(a, d)` over `S⟨a⟩` is.
  The values at `(a, d)` and `(a, d - e)` are compared in `S⟨a⟩⟨d, e⟩`, which has the same base as
  `S⟨(a, d), e⟩`.
* **Slices of the transform** (`valueAt_fourierRep`): the slice of `F̂` at `b` is the pointwise
  transform at `b` over `S⟨b⟩` (`fourierRep_value_eq`).
* **Proposition 4.10, bounded support of `f̂`, global form** (`hatBounded_of_unifConst`): if `f` is
  uniformly constant with radius `β`, then `F̂` represents `0` outside `𝔬(0, δ)` for every
  `δ ∈ Γ(S)` with `δ < -β`.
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

/-! ### Base change of representatives -/

/-- Invariance in the last coordinate is preserved by base change. -/
theorem lastInv_baseChangeFn {T : Setting M} (h : S.Le T) {W : Set (VFType (M := M))} {k : ℕ} {f : S.Fn k}
    (hf : LastInv S W f) : LastInv T W (baseChangeFn h f) := by
  intro x x' e he hin hl g g'
  have hS : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem' x e)
  have hS' : (S.extendVF x').Le (S.extendVF (Fin.snoc x e)) := S.le_extendVF_of_mem _ _ (fun j => by
    cases j using Fin.lastCases with
    | last => rw [hl]; exact sub_mem_base _ (snoc_left_mem' x e _) (snoc_right_mem' x e)
    | cast j => rw [hin j]; exact snoc_left_mem' x e _)
  calc krcExt g ((baseChangeFn h f).value x)
      = krcExt g (krcExt (extendVF_mono h x) (f.value x)) := congrArg _ (value_baseChangeFn h f x)
    _ = krcExt (extendVF_mono h (Fin.snoc x e)) (krcExt hS (f.value x)) :=
        (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt (extendVF_mono h (Fin.snoc x e)) (krcExt hS' (f.value x')) :=
        congrArg _ (hf x x' e he hin hl hS hS')
    _ = krcExt g' (krcExt (extendVF_mono h x') (f.value x')) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt g' ((baseChangeFn h f).value x') := congrArg _ (value_baseChangeFn h f x').symm

theorem lastBound_baseChangeFn {T : Setting M} (h : S.Le T) {γ : Values.Gamma (M := M)} {k : ℕ} {f : S.Fn k}
    (hf : LastBound γ f) : LastBound γ (baseChangeFn h f) :=
  fun x hx => (value_baseChangeFn h f x).trans ((congrArg _ (hf x hx)).trans (map_zero _))

theorem xBound_baseChangeFn {T : Setting M} (h : S.Le T) {m : ℕ} {α : Values.Gamma (M := M)} {F : S.Fn (m+1)}
    (hF : XBound S α F) : XBound T α (baseChangeFn h F) :=
  fun z hz => (value_baseChangeFn h F z).trans ((congrArg _ (hF z hz)).trans (map_zero _))

/-- Integrable representatives are preserved by base change. -/
theorem baseChangeFn_mem {T : Setting M} (h : S.Le T) {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) :
    baseChangeFn h F ∈ intRepSubmodule T m := by
  obtain ⟨hinv, γ, hγ⟩ := hF
  exact ⟨lastInv_baseChangeFn h hinv, γ, lastBound_baseChangeFn h hγ⟩

theorem baseChangeFn_mul' {T : Setting M} (h : S.Le T) {n : ℕ} (f g : S.Fn n) :
    baseChangeFn h (f * g) = baseChangeFn h f * baseChangeFn h g :=
  Fn.ext fun z => by
    calc (baseChangeFn h (f * g)).value z = krcExt (extendVF_mono h z) ((f * g).value z) := value_baseChangeFn h _ z
      _ = krcExt (extendVF_mono h z) (f.value z * g.value z) := congrArg _ (Fn.value_mul f g z)
      _ = krcExt (extendVF_mono h z) (f.value z) * krcExt (extendVF_mono h z) (g.value z) := map_mul _ _ _
      _ = (baseChangeFn h f).value z * (baseChangeFn h g).value z :=
          congrArg₂ (· * ·) (value_baseChangeFn h f z).symm (value_baseChangeFn h g z).symm
      _ = (baseChangeFn h f * baseChangeFn h g).value z := (Fn.value_mul _ _ z).symm

theorem baseChangeFn_sub' {T : Setting M} (h : S.Le T) {n : ℕ} (f g : S.Fn n) :
    baseChangeFn h (f - g) = baseChangeFn h f - baseChangeFn h g := by
  have e := baseChangeFn_add h (f - g) g
  rw [sub_add_cancel] at e
  exact eq_sub_of_add_eq e.symm

/-- Pull-back along a point map commutes with base change. -/
theorem baseChangeFn_pull {T : Setting M} (h : S.Le T) {k n : ℕ} (f : S.Fn n) (θ : S.VFPointMap k n)
    (θ' : T.VFPointMap k n) (hθ : ∀ z, θ'.toFun z = θ.toFun z) :
    (baseChangeFn h f).pull θ' = baseChangeFn h (f.pull θ) :=
  Fn.ext fun z => by
    calc ((baseChangeFn h f).pull θ').value z
        = krcExt (θ'.le z) ((baseChangeFn h f).value (θ'.toFun z)) := Fn.value_pull _ _ _
      _ = krcExt (θ'.le z) (krcExt (extendVF_mono h _) (f.value (θ'.toFun z))) :=
          congrArg _ (value_baseChangeFn h f _)
      _ = krcExt (FourierSection3.Le.trans' (extendVF_mono h _) (θ'.le z)) (f.value (θ'.toFun z)) :=
          krcExt_comp _ _ _
      _ = krcExt (FourierSection3.Le.trans' (θ.le z) (extendVF_mono h z)) (f.value (θ.toFun z)) :=
          krcExt_value_congr S f (hθ z) _ _
      _ = krcExt (extendVF_mono h z) (krcExt (θ.le z) (f.value (θ.toFun z))) := (krcExt_comp _ _ _).symm
      _ = krcExt (extendVF_mono h z) ((f.pull θ).value z) := congrArg _ (Fn.value_pull θ f z).symm
      _ = (baseChangeFn h (f.pull θ)).value z := (value_baseChangeFn h _ z).symm

theorem baseChangeFn_ballPoly_pull {T : Setting M} (h : S.Le T) {k m : ℕ} (β : Values.Gamma (M := M))
    (hβ : β ∈ S.base.gamma) (θ : S.VFPointMap k m) (θ' : T.VFPointMap k m) (hθ : ∀ z, θ'.toFun z = θ.toFun z) :
    (ballPoly T β (h.gamma hβ)).pull θ' = baseChangeFn h ((ballPoly S β hβ).pull θ) :=
  Fn.ext fun z => by
    calc ((ballPoly T β (h.gamma hβ)).pull θ').value z = if InPoly β (θ'.toFun z) then 1 else 0 :=
          ballPoly_pull_value β _ θ' z
      _ = if InPoly β (θ.toFun z) then 1 else 0 := by rw [hθ z]
      _ = krcExt (extendVF_mono h z) (if InPoly β (θ.toFun z) then 1 else 0) := (krcExt_ite_one _ _).symm
      _ = krcExt (extendVF_mono h z) (((ballPoly S β hβ).pull θ).value z) :=
          congrArg _ (ballPoly_pull_value β hβ θ z).symm
      _ = (baseChangeFn h ((ballPoly S β hβ).pull θ)).value z := (value_baseChangeFn h _ z).symm

/-- Uniform constancy is preserved by base change. -/
theorem unifConst_baseChangeFn {T : Setting M} (h : S.Le T) {m : ℕ} {β : Values.Gamma (M := M)}
    (hβ : β ∈ S.base.gamma) {F : S.Fn (m+1)} (hU : UnifConst S β hβ F) :
    UnifConst T β (h.gamma hβ) (baseChangeFn h F) := by
  unfold UnifConst at hU ⊢
  rw [baseChangeFn_ballPoly_pull h β hβ (selPointMap S (selXB m)) (selPointMap T (selXB m)) (fun _ => rfl),
    baseChangeFn_pull h F (addPM S m) (addPM T m) (fun _ => rfl),
    baseChangeFn_pull h F (projXDPM S m) (projXDPM T m) (fun _ => rfl), ← baseChangeFn_sub', ← baseChangeFn_mul']
  exact lastInv_baseChangeFn h hU

/-! ### Invariance from the slices -/

/-- The value of the slice `d ↦ G(a, d)` over `S⟨a⟩` at `y`, as a value of `G`. -/
theorem valueAt_baseChange_value {m : ℕ} (G : S.Fn (m+1)) (a : Fin (m+1) → VFType (M := M))
    (y : Fin (0+1) → VFType (M := M)) (z : Fin (m+1+1) → VFType (M := M)) (hz1 : ∀ i, z i.castSucc = a i)
    (hz2 : z (Fin.last _) = y 0) (P : (S.extendVF z).Le ((S.extendVF a).extendVF y)) :
    (valueAt (S.extendVF a) a (S.extendVF_contains a) (baseChangeFn (S.le_extendVF a) G)).value y =
      krcExt P (G.value z) := by
  have hpt : (prependPM (S.extendVF a) a (S.extendVF_contains a)).toFun y = z := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [prependPM_last, hz2]
    | cast i => rw [prependPM_castSucc, hz1]
  exact (Fn.value_pull _ _ _).trans ((congrArg _ (value_baseChangeFn _ _ _)).trans
    ((krcExt_comp _ _ _).trans (krcExt_value_congr S G hpt _ _)))

theorem le_snoc_slice {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (y : Fin (0+1) → VFType (M := M)) :
    (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) a (y 0))).Le ((S.extendVF a).extendVF y) :=
  le_extendVF_of_le (FourierSection3.Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF y)) _ (fun j => by
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact (S.extendVF a).extendVF_contains y 0
    | cast i => rw [Fin.snoc_castSucc]; exact ((S.extendVF a).le_extendVF y).real (S.extendVF_contains a i))

theorem valueAt_baseChange_snoc {m : ℕ} (G : S.Fn (m+1)) (a : Fin (m+1) → VFType (M := M))
    (y : Fin (0+1) → VFType (M := M)) :
    (valueAt (S.extendVF a) a (S.extendVF_contains a) (baseChangeFn (S.le_extendVF a) G)).value y =
      krcExt (le_snoc_slice a y) (G.value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) a (y 0))) :=
  valueAt_baseChange_value G a y _ (fun i => Fin.snoc_castSucc ..) (Fin.snoc_last ..) _

theorem selInit_snoc {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (c : VFType (M := M)) :
    (selInit S m).toFun (@Fin.snoc (m+1) (fun _ => VFType (M := M)) b c) = b :=
  funext fun i => Fin.snoc_castSucc (α := fun _ => VFType (M := M)) ..

/-- A base change with an inverse inclusion is injective. -/
theorem krcExt_inj_of_le {V U : Setting M} (VU : V.Le U) (UV : U.Le V) {y y' : V.KRC}
    (e : krcExt VU y = krcExt VU y') : y = y' := by
  have h := congrArg (krcExt UV) e
  rwa [krcExt_comp, krcExt_comp, krcExt_refl, krcExt_refl] at h

/-- **Invariance in the last coordinate from the slices**: if for every `a ∈ VF^{m+1}` the function
`d ↦ G(a, d)` over `S⟨a⟩` is `W`-invariant, then `G` is `W`-invariant in the last coordinate. -/
theorem lastInv_of_slices {W : Set (VFType (M := M))} {m : ℕ} (G : S.Fn (m+1))
    (hG : ∀ a : Fin (m+1) → VFType (M := M), LastInv (S.extendVF a) W
      (valueAt (S.extendVF a) a (S.extendVF_contains a) (baseChangeFn (S.le_extendVF a) G))) :
    LastInv S W G := by
  intro x x' e he hin hl h h'
  obtain ⟨a, hax⟩ : ∃ a : Fin (m+1) → VFType (M := M), ∀ i, a i = x i.castSucc := ⟨fun i => x i.castSucc, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (0+1) → VFType (M := M), d 0 = x (Fin.last _) := ⟨fun _ => x (Fin.last _), rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d : Fin (0+1) → VFType (M := M), d 0 = x' (Fin.last _) := ⟨fun _ => x' (Fin.last _), rfl⟩
  have aT : ∀ i, (a i).val ∈ (S.extendVF a).base.real := S.extendVF_contains a
  have g : ((S.extendVF a).extendVF d).Le ((S.extendVF a).extendVF (Fin.snoc d e)) :=
    (S.extendVF a).le_extendVF_of_mem _ _ (snoc_left_mem' d e)
  have g' : ((S.extendVF a).extendVF d').Le ((S.extendVF a).extendVF (Fin.snoc d e)) :=
    (S.extendVF a).le_extendVF_of_mem _ _ (fun j => by
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      rw [hd', hl, ← hd]
      exact sub_mem_base _ (snoc_left_mem' d e 0) (snoc_right_mem' d e))
  have hl' : d' (Fin.last 0) = d (Fin.last 0) - e := by
    show d' 0 = d 0 - e
    rw [hd', hd, hl]
  have key := hG a d d' e he (fun i => i.elim0) hl' g g'
  have P : (S.extendVF x).Le ((S.extendVF a).extendVF d) :=
    le_extendVF_of_le (FourierSection3.Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF d)) x (fun j => by
      cases j using Fin.lastCases with
      | last => rw [← hd]; exact (S.extendVF a).extendVF_contains d 0
      | cast i => rw [← hax i]; exact ((S.extendVF a).le_extendVF d).real (aT i))
  have P' : (S.extendVF x').Le ((S.extendVF a).extendVF d') :=
    le_extendVF_of_le (FourierSection3.Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF d')) x' (fun j => by
      cases j using Fin.lastCases with
      | last => rw [← hd']; exact (S.extendVF a).extendVF_contains d' 0
      | cast i => rw [hin i, ← hax i]; exact ((S.extendVF a).le_extendVF d').real (aT i))
  have VU : (S.extendVF (Fin.snoc x e)).Le ((S.extendVF a).extendVF (Fin.snoc d e)) :=
    le_extendVF_of_le (FourierSection3.Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF _)) _ (fun j => by
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact snoc_right_mem' d e
      | cast j =>
        rw [Fin.snoc_castSucc]
        cases j using Fin.lastCases with
        | last => rw [← hd]; exact snoc_left_mem' d e 0
        | cast i => rw [← hax i]; exact ((S.extendVF a).le_extendVF _).real (aT i))
  have UV : ((S.extendVF a).extendVF (Fin.snoc d e)).Le (S.extendVF (Fin.snoc x e)) :=
    le_extendVF_of_le (le_extendVF_of_le (S.le_extendVF _) a (fun i => by rw [hax i]; exact snoc_left_mem' x e _)) _
      (fun j => by
        cases j using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact snoc_right_mem' x e
        | cast j =>
          rw [Fin.snoc_castSucc]
          have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
          subst hj
          rw [hd]; exact snoc_left_mem' x e _)
  have L : krcExt VU (krcExt h (G.value x)) =
      krcExt g ((valueAt (S.extendVF a) a aT (baseChangeFn (S.le_extendVF a) G)).value d) :=
    (krcExt_comp h VU _).trans ((krcExt_comp P g _).symm.trans
      (congrArg (krcExt g) (valueAt_baseChange_value G a d x (fun i => (hax i).symm) hd.symm P).symm))
  have L' : krcExt VU (krcExt h' (G.value x')) =
      krcExt g' ((valueAt (S.extendVF a) a aT (baseChangeFn (S.le_extendVF a) G)).value d') :=
    (krcExt_comp h' VU _).trans ((krcExt_comp P' g' _).symm.trans
      (congrArg (krcExt g') (valueAt_baseChange_value G a d' x' (fun i => by rw [hin i, hax i]) hd'.symm P').symm))
  exact krcExt_inj_of_le VU UV (L.trans (key.trans L'.symm))

/-! ### Slices of the transform -/

/-- **The slice of `F̂` at `b` is the transform at `b` computed over `S⟨b⟩`.** -/
theorem valueAt_fourierRep {m : ℕ} (F : S.Fn (m+1)) (b : Fin (m+1) → VFType (M := M)) :
    valueAt (S.extendVF b) b (S.extendVF_contains b) (baseChangeFn (S.le_extendVF b) (fourierRep S F)) =
      lebIter (m+1) (twistRep (S.extendVF b) b (S.extendVF_contains b) (baseChangeFn (S.le_extendVF b) F)) := by
  apply Fn.ext
  intro y
  have P : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) b (y 0))).Le ((S.extendVF b).extendVF y) :=
    le_extendVF_of_le (FourierSection3.Le.trans' (S.le_extendVF b) ((S.extendVF b).le_extendVF y)) _ (fun j => by
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact (S.extendVF b).extendVF_contains y 0
      | cast i => rw [Fin.snoc_castSucc]; exact ((S.extendVF b).le_extendVF y).real (S.extendVF_contains b i))
  exact (valueAt_baseChange_value (fourierRep S F) b y _ (fun i => Fin.snoc_castSucc ..) (Fin.snoc_last ..) P).trans
    (fourierRep_value_eq F b y P)

/-! ### Proposition 4.10, global form -/

/-- **Proposition 4.10, bounded support of `f̂`, global form**: if `F` is an integrable representative
vanishing outside `𝔬(0, α)` and uniformly constant with radius `β`, then `F̂` represents `0` outside
`𝔬(0, δ)` for every `δ ∈ Γ(S)` with `δ < -β`. -/
theorem hatBounded_of_unifConst {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) {β : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma)
    (hUC : UnifConst S β hβ F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (hδβ : δ < β⁻¹) :
    HatBounded δ hδ F := by
  unfold HatBounded
  apply lastInv_of_slices
  intro b
  have hST : S.Le (S.extendVF b) := S.le_extendVF b
  by_cases hb : InPoly δ b
  · have h0 : valueAt (S.extendVF b) b (S.extendVF_contains b) (baseChangeFn hST (outerRep S δ hδ (fourierRep S F))) = 0 := by
      apply Fn.ext
      intro y
      have hsel : InPoly δ ((selInit S m).toFun (@Fin.snoc (m+1) (fun _ => VFType (M := M)) b (y 0))) := by
        rw [selInit_snoc]; exact hb
      have hv : (outerRep S δ hδ (fourierRep S F)).value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) b (y 0)) = 0 := by
        refine (Fn.value_mul _ _ _).trans ?_
        refine (congrArg (· * _) (one_sub_ballPoly_pull_value δ hδ _ _)).trans ?_
        rw [if_pos hsel, sub_self, zero_mul]
      exact (valueAt_baseChange_snoc _ b y).trans (((congrArg (krcExt _) hv).trans (map_zero _)).trans (Fn.value_zero y).symm)
    rw [h0]
    exact lastInv_zero _
  · obtain ⟨i₀, hi₀⟩ : ∃ i, ¬ δ.val < vval (b i - 0) := by
      by_contra hne
      push_neg at hne
      exact hb hne
    rw [sub_zero, not_lt] at hi₀
    have hi₀' : vval (b i₀) < β⁻¹.val := lt_of_le_of_lt hi₀ (show δ.val < β⁻¹.val from hδβ)
    have e1 : valueAt (S.extendVF b) b (S.extendVF_contains b) (baseChangeFn hST (outerRep S δ hδ (fourierRep S F))) =
        valueAt (S.extendVF b) b (S.extendVF_contains b) (baseChangeFn hST (fourierRep S F)) := by
      apply Fn.ext
      intro y
      have hsel : ¬ InPoly δ ((selInit S m).toFun (@Fin.snoc (m+1) (fun _ => VFType (M := M)) b (y 0))) := by
        rw [selInit_snoc]; exact hb
      have hv : (outerRep S δ hδ (fourierRep S F)).value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) b (y 0)) =
          (fourierRep S F).value (@Fin.snoc (m+1) (fun _ => VFType (M := M)) b (y 0)) := by
        refine (Fn.value_mul _ _ _).trans ?_
        refine (congrArg (· * _) ((one_sub_ballPoly_pull_value δ hδ _ _).trans
          ((congrArg (1 - ·) (if_neg hsel)).trans (sub_zero 1)))).trans (one_mul _)
      exact (valueAt_baseChange_snoc _ b y).trans ((congrArg (krcExt _) hv).trans (valueAt_baseChange_snoc _ b y).symm)
    rw [e1, valueAt_fourierRep]
    have h0 := fourierAt_eq_zero' (S := S.extendVF b) b (S.extendVF_contains b) (baseChangeFn_mem hST hF)
      (xBound_baseChangeFn hST hFX) (hST.gamma hβ) (unifConst_baseChangeFn hST hβ hUC) i₀ hi₀'
    unfold fourierAt at h0
    rw [kccMk_eq_zero_iff] at h0
    exact h0.1

end FourierSection4
