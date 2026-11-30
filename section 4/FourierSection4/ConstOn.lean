import FourierSection4.Unconditional

/-!
# Constancy on a polydisc of any radius, in witness form

`ConstAt S a ρ F` (Theorem 4.6) needs a radius `ρ ∈ Γ(S)`. `ConstOn S a γ F` states the same
constancy for any `γ ∈ Γ`, pointwise: for `w = (y, d, e)` with `y ∈ 𝔬(a, γ)` and `e ∈ 𝒪`, the values
of `D = F - F(a, ·)` at `(y, d)` and `(y, d - e)` agree in `KRC_w`; equivalently two representatives
over `S`, `D(y, d)` and `D(y, d - e)` on `(y, d, e)`, have the same value at `w`.

* `constAt_iff_constOn`: for `ρ ∈ Γ(S)` the two notions agree.

Section 3's `PairConst` (pairwise constancy, `FourierSection3.PairConstancy`) implies it
(`constOn_of_pairConst`, `LocallyConstant.lean`).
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

/-! ### `(y, d, e) ↦ (y, d)` and `(y, d, e) ↦ (y, d - e)` -/

variable (S) in
def dropEPM (m : ℕ) : S.VFPointMap (m+1+1) (m+1) :=
  selPointMap S (Fin.castSucc : Fin (m+1+1) → Fin (m+1+1+1))

/-- The terms of `(y, d, e) ↦ (y, d - e)`. -/
def shiftETm (m : ℕ) : Fin (m+1+1) → PTm M (m+1+1+1) :=
  Fin.lastCases (PTm.sub (PTm.proj (Fin.last (m+1)).castSucc) (PTm.proj (Fin.last _)))
    (fun i => PTm.proj i.castSucc.castSucc)

variable (S) in
def shiftEPM (m : ℕ) : S.VFPointMap (m+1+1) (m+1) :=
  ptmPointMap S (shiftETm m) (fun k => by
    cases k using Fin.lastCases with
    | last => rw [shiftETm, Fin.lastCases_last]; exact ⟨trivial, trivial⟩
    | cast i => rw [shiftETm, Fin.lastCases_castSucc]; exact trivial)

theorem dropEPM_apply {m : ℕ} (w : Fin (m+1+1+1) → VFType (M := M)) (k : Fin (m+1+1)) :
    (dropEPM S m).toFun w k = w k.castSucc := rfl

theorem shiftEPM_castSucc {m : ℕ} (w : Fin (m+1+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    (shiftEPM S m).toFun w i.castSucc = w i.castSucc.castSucc := by
  show (shiftETm m i.castSucc).eval w = _
  rw [shiftETm, Fin.lastCases_castSucc]; rfl

theorem shiftEPM_last {m : ℕ} (w : Fin (m+1+1+1) → VFType (M := M)) :
    (shiftEPM S m).toFun w (Fin.last _) = w (Fin.last (m+1)).castSucc - w (Fin.last _) := by
  show (shiftETm m (Fin.last _)).eval w = _
  rw [shiftETm, Fin.lastCases_last]; rfl

/-! ### Constancy -/

variable (S) in
/-- **`f` is constant on `𝔬(a, γ)` with respect to the centre**, for any `γ ∈ Γ`. -/
def ConstOn {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (γ : Values.Gamma (M := M)) (F : S.Fn (m+1)) : Prop :=
  ∀ w : Fin (m+1+1+1) → VFType (M := M), (∀ i : Fin (m+1), γ.val < vval (w i.castSucc.castSucc - a i)) →
    w (Fin.last _) ∈ OOset →
      ((F - F.pull (constHeadPM S a ha)).pull (dropEPM S m)).value w = ((F - F.pull (constHeadPM S a ha)).pull (shiftEPM S m)).value w

theorem constAt_value {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (ρ : Values.Gamma (M := M)) (hρ : ρ ∈ S.base.gamma) (F : S.Fn (m+1)) (x : Fin (m+1+1) → VFType (M := M)) :
    ((indicator S (polydisc S a ha (fun _ => ρ) (fun _ => hρ))).pull (selInit S m) *
      (F - F.pull (constHeadPM S a ha))).value x =
      (if (selInit S m).toFun x ∈ (polydisc S a ha (fun _ => ρ) (fun _ => hρ)).carrier then 1 else 0) *
        (F - F.pull (constHeadPM S a ha)).value x :=
  (Fn.value_mul _ _ _).trans (congrArg (· * _) (value_pull_ind _ _ x))

/-- **`ConstAt` gives `ConstOn`.** -/
theorem constOn_of_constAt {m : ℕ} {a : Fin (m+1) → VFType (M := M)} {ha : ∀ i, (a i).val ∈ S.base.real}
    {ρ : Values.Gamma (M := M)} {hρ : ρ ∈ S.base.gamma} {F : S.Fn (m+1)} (h : ConstAt S a ha ρ hρ F) :
    ConstOn S a ha ρ F := by
  intro w hw he
  have hin : ∀ i : Fin (m+1), (shiftEPM S m).toFun w i.castSucc = (dropEPM S m).toFun w i.castSucc :=
    fun i => (shiftEPM_castSucc w i).trans (dropEPM_apply w _).symm
  have hl : (shiftEPM S m).toFun w (Fin.last _) = (dropEPM S m).toFun w (Fin.last _) - w (Fin.last _) :=
    shiftEPM_last w
  have hsw : @Fin.snoc (m+1+1) (fun _ => VFType (M := M)) ((dropEPM S m).toFun w) (w (Fin.last _)) = w := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast j => rw [Fin.snoc_castSucc]; rfl
  have h1 : (S.extendVF ((dropEPM S m).toFun w)).Le
      (S.extendVF (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) ((dropEPM S m).toFun w) (w (Fin.last _)))) :=
    S.le_extendVF_of_mem _ _ (snoc_left_mem' _ _)
  have h2 : (S.extendVF ((shiftEPM S m).toFun w)).Le
      (S.extendVF (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) ((dropEPM S m).toFun w) (w (Fin.last _)))) :=
    S.le_extendVF_of_mem _ _ (fun k => by
      cases k using Fin.lastCases with
      | last => rw [hl]; exact sub_mem_base _ (snoc_left_mem' _ _ _) (snoc_right_mem' _ _)
      | cast j => rw [hin j]; exact snoc_left_mem' _ _ _)
  have key := h ((dropEPM S m).toFun w) ((shiftEPM S m).toFun w) (w (Fin.last _)) he hin hl h1 h2
  have hball : (selInit S m).toFun ((dropEPM S m).toFun w) ∈ (polydisc S a ha (fun _ => ρ) (fun _ => hρ)).carrier :=
    fun i => hw i
  have hball' : (selInit S m).toFun ((shiftEPM S m).toFun w) ∈ (polydisc S a ha (fun _ => ρ) (fun _ => hρ)).carrier := by
    rw [selInit_ignoreLast _ _ hin]; exact hball
  have e1 := (constAt_value a ha ρ hρ F _).trans ((congrArg (· * _) (if_pos hball)).trans (one_mul _))
  have e2 := (constAt_value a ha ρ hρ F _).trans ((congrArg (· * _) (if_pos hball')).trans (one_mul _))
  replace key := (congrArg (krcExt h1) e1).symm.trans (key.trans (congrArg (krcExt h2) e2))
  have E : (S.extendVF (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) ((dropEPM S m).toFun w) (w (Fin.last _)))).Le
      (S.extendVF w) := le_of_eq' (congrArg S.extendVF hsw)
  calc ((F - F.pull (constHeadPM S a ha)).pull (dropEPM S m)).value w
      = krcExt ((dropEPM S m).le w) ((F - F.pull (constHeadPM S a ha)).value ((dropEPM S m).toFun w)) := Fn.value_pull _ _ _
    _ = krcExt E (krcExt h1 ((F - F.pull (constHeadPM S a ha)).value ((dropEPM S m).toFun w))) := (krcExt_comp _ _ _).symm
    _ = krcExt E (krcExt h2 ((F - F.pull (constHeadPM S a ha)).value ((shiftEPM S m).toFun w))) := congrArg _ key
    _ = krcExt ((shiftEPM S m).le w) ((F - F.pull (constHeadPM S a ha)).value ((shiftEPM S m).toFun w)) := krcExt_comp _ _ _
    _ = ((F - F.pull (constHeadPM S a ha)).pull (shiftEPM S m)).value w := (Fn.value_pull _ _ _).symm

/-- **`ConstOn` with a base radius gives `ConstAt`.** -/
theorem constAt_of_constOn {m : ℕ} {a : Fin (m+1) → VFType (M := M)} {ha : ∀ i, (a i).val ∈ S.base.real}
    {ρ : Values.Gamma (M := M)} (hρ : ρ ∈ S.base.gamma) {F : S.Fn (m+1)} (h : ConstOn S a ha ρ F) :
    ConstAt S a ha ρ hρ F := by
  intro x x' e he hin hl h1 h2
  by_cases hb : (selInit S m).toFun x ∈ (polydisc S a ha (fun _ => ρ) (fun _ => hρ)).carrier
  · have hb' : (selInit S m).toFun x' ∈ (polydisc S a ha (fun _ => ρ) (fun _ => hρ)).carrier := by
      rw [selInit_ignoreLast _ _ hin]; exact hb
    have e1 := (constAt_value a ha ρ hρ F x).trans ((congrArg (· * _) (if_pos hb)).trans (one_mul _))
    have e2 := (constAt_value a ha ρ hρ F x').trans ((congrArg (· * _) (if_pos hb')).trans (one_mul _))
    refine (congrArg (krcExt h1) e1).trans (Eq.trans ?_ (congrArg (krcExt h2) e2).symm)
    let w : Fin (m+1+1+1) → VFType (M := M) := Fin.snoc x e
    have hw := h w (fun i => by
      show ρ.val < vval ((Fin.snoc x e : Fin (m+1+1+1) → VFType (M := M)) i.castSucc.castSucc - a i)
      rw [Fin.snoc_castSucc]; exact hb i) (by show (Fin.snoc x e : Fin (m+1+1+1) → VFType (M := M)) (Fin.last _) ∈ OOset; rw [Fin.snoc_last]; exact he)
    have hd : x = (dropEPM S m).toFun w := by
      funext k; show x k = (Fin.snoc x e : Fin (m+1+1+1) → VFType (M := M)) k.castSucc; rw [Fin.snoc_castSucc]
    have hs : x' = (shiftEPM S m).toFun w := by
      funext k
      cases k using Fin.lastCases with
      | last =>
        rw [shiftEPM_last, hl]
        show _ = (Fin.snoc x e : Fin (m+1+1+1) → VFType (M := M)) (Fin.last (m+1)).castSucc -
          (Fin.snoc x e : Fin (m+1+1+1) → VFType (M := M)) (Fin.last _)
        rw [Fin.snoc_castSucc, Fin.snoc_last]
      | cast j =>
        rw [shiftEPM_castSucc, hin j]
        show _ = (Fin.snoc x e : Fin (m+1+1+1) → VFType (M := M)) j.castSucc.castSucc
        rw [Fin.snoc_castSucc]
    calc krcExt h1 ((F - F.pull (constHeadPM S a ha)).value x)
        = krcExt ((dropEPM S m).le w) ((F - F.pull (constHeadPM S a ha)).value ((dropEPM S m).toFun w)) :=
          krcExt_value_congr S _ hd _ _
      _ = ((F - F.pull (constHeadPM S a ha)).pull (dropEPM S m)).value w := (Fn.value_pull _ _ _).symm
      _ = ((F - F.pull (constHeadPM S a ha)).pull (shiftEPM S m)).value w := hw
      _ = krcExt ((shiftEPM S m).le w) ((F - F.pull (constHeadPM S a ha)).value ((shiftEPM S m).toFun w)) := Fn.value_pull _ _ _
      _ = krcExt h2 ((F - F.pull (constHeadPM S a ha)).value x') := krcExt_value_congr S _ hs.symm _ _
  · have hb' : (selInit S m).toFun x' ∉ (polydisc S a ha (fun _ => ρ) (fun _ => hρ)).carrier := by
      rw [selInit_ignoreLast _ _ hin]; exact hb
    have e1 := (constAt_value a ha ρ hρ F x).trans ((congrArg (· * _) (if_neg hb)).trans (zero_mul _))
    have e2 := (constAt_value a ha ρ hρ F x').trans ((congrArg (· * _) (if_neg hb')).trans (zero_mul _))
    exact (congrArg (krcExt h1) e1).trans ((map_zero _).trans ((map_zero _).symm.trans (congrArg (krcExt h2) e2).symm))

theorem constAt_iff_constOn {m : ℕ} {a : Fin (m+1) → VFType (M := M)} {ha : ∀ i, (a i).val ∈ S.base.real}
    {ρ : Values.Gamma (M := M)} (hρ : ρ ∈ S.base.gamma) {F : S.Fn (m+1)} :
    ConstAt S a ha ρ hρ F ↔ ConstOn S a ha ρ F :=
  ⟨constOn_of_constAt, constAt_of_constOn hρ⟩

end FourierSection4
