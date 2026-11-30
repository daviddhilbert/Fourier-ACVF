import FourierSection3.Valuations

/-!
# Shift invariance and head integrals

For constants `u ∈ VF(S)^{k+1}`, a function `f` on `VF^{k+1}` is **`(W, u)`-shift invariant**
(`ShiftInv`) if `f(x) = f(x + u e)` in `KRC_{x, e}` for every `e ∈ W`. With `u = (0, …, 0, -1)` this
is invariance in the last coordinate (`LastInv`).

**Head integrals preserve shift invariance** (`ShiftInv.headIntegral`): the head coordinate is
shifted by `u₀ e`, a translation of `VF` over `S⟨x, e⟩`, which does not change the integral
(`integral_pull_aff`); the tail keeps `Fin.tail u`. Iterating (`ShiftInv.lebIter`), `leb(f)` is
invariant under `d ↦ d + u_last e`. This proves the vanishing case of Lemma 3.14 in every
dimension at once: the representative of `exp(χ_b + t)` is invariant under
`(x, d) ↦ (x - (e / bᵢ) εᵢ, d - e)` for `e ∈ 𝒪` when `v(bᵢ) < -γᵢ`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-- **`(W, u)`-shift invariance**: `f(x) = f(x + u e)` in `KRC_{x, e}` for `e ∈ W`. -/
def ShiftInv (W : Set (VFType (M := M))) {k : ℕ} (u : Fin (k+1) → VFType (M := M)) (f : S.Fn k) : Prop :=
  ∀ (x x' : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)), e ∈ W →
    (∀ j, x' j = x j + u j * e) →
    ∀ (h : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)))
      (h' : (S.extendVF x').Le (S.extendVF (Fin.snoc x e))),
      krcExt h (f.value x) = krcExt h' (f.value x')

variable {S}

theorem shifted_mem {k : ℕ} {U : Setting M} (u : Fin (k+1) → VFType (M := M))
    (hu : ∀ j, (u j).val ∈ U.base.real) (x x' : Fin (k+1) → VFType (M := M)) (e : VFType (M := M))
    (hx' : ∀ j, x' j = x j + u j * e) (hx : ∀ j, (x j).val ∈ U.base.real) (he : e.val ∈ U.base.real) :
    ∀ j, (x' j).val ∈ U.base.real := fun j => by
  have h := add_mem_base U (hx j) (mul_mem_base U (hu j) he)
  have hv : (x' j).val = (x j + u j * e).val := congrArg Subtype.val (hx' j)
  exact hv ▸ h

/-- The pointwise step: the fibre at `x`, base-changed to `S⟨x, e⟩`, is the translate of the fibre at
the shifted point. -/
theorem shiftInv_fibre_step {W : Set (VFType (M := M))} {k : ℕ} {u : Fin (k+2) → VFType (M := M)}
    (hu : ∀ j, (u j).val ∈ S.base.real) {f : S.Fn (k+1)} (hf : ShiftInv S W u f)
    (x x' : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)) (he : e ∈ W)
    (hx' : ∀ j, x' j = x j + Fin.tail u j * e)
    (h : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)))
    (h' : (S.extendVF x').Le (S.extendVF (Fin.snoc x e)))
    (hc : ∀ i, ((fun _ : Fin 1 => -(u 0 * e)) i).val ∈ (S.extendVF (Fin.snoc x e)).base.real) :
    baseChangeFn h (f.fibre x) =
      (baseChangeFn h' (f.fibre x')).pull (affVFPointMap _ false (fun _ => -(u 0 * e)) hc) := by
  let T := S.extendVF (Fin.snoc x e)
  let τ := affVFPointMap T false (fun _ : Fin 1 => -(u 0 * e)) hc
  apply Fn.ext
  intro y
  have hT : T.Le (T.extendVF y) := T.le_extendVF y
  have hxT : ∀ i, (x i).val ∈ (T.extendVF y).base.real := fun i => hT.real (snoc_left_mem x e i)
  have heT : e.val ∈ (T.extendVF y).base.real := hT.real (snoc_right_mem x e)
  have huT : ∀ j, (u j).val ∈ (T.extendVF y).base.real :=
    fun j => hT.real ((Le.trans' (S.le_extendVF _) (Le.refl' _)).real (hu j))
  have hyT : (y 0).val ∈ (T.extendVF y).base.real := T.extendVF_contains y 0
  -- the points `z = (y, x)` and `z' = (y + u₀ e, x')`
  have hτ : τ.toFun y 0 = y 0 + u 0 * e := by
    show y 0 - -(u 0 * e) = y 0 + u 0 * e
    rw [sub_neg_eq_add]
  have hz' : ∀ j, (Fin.cons (τ.toFun y 0) x' : Fin (k+2) → VFType (M := M)) j =
      (Fin.cons (y 0) x : Fin (k+2) → VFType (M := M)) j + u j * e := by
    intro j
    cases j using Fin.cases with
    | zero => exact hτ
    | succ j => rw [Fin.cons_succ, Fin.cons_succ]; exact hx' j
  have hzmem : ∀ j, ((Fin.cons (y 0) x : Fin (k+2) → VFType (M := M)) j).val ∈ (T.extendVF y).base.real :=
    cons_mem (y 0) x hyT hxT
  have hh : (S.extendVF (Fin.cons (y 0) x : Fin (k+2) → VFType (M := M))).Le
      (S.extendVF (Fin.snoc (Fin.cons (y 0) x : Fin (k+2) → VFType (M := M)) e)) :=
    S.le_extendVF_of_mem _ _ (snoc_left_mem _ e)
  have hh' : (S.extendVF (Fin.cons (τ.toFun y 0) x' : Fin (k+2) → VFType (M := M))).Le
      (S.extendVF (Fin.snoc (Fin.cons (y 0) x : Fin (k+2) → VFType (M := M)) e)) :=
    S.le_extendVF_of_mem _ _ (shifted_mem u (fun j => (S.le_extendVF _).real (hu j)) _ _ e hz'
      (snoc_left_mem _ e) (snoc_right_mem _ e))
  have hzT : (S.extendVF (Fin.snoc (Fin.cons (y 0) x : Fin (k+2) → VFType (M := M)) e)).Le (T.extendVF y) :=
    le_extendVF_of_le (Le.trans' (S.le_extendVF _) hT) _ (snoc_mem _ e hzmem heT)
  have E1 := le_of_eq' (S.extendVF_cons x y).symm
  have E2 := le_of_eq' (S.extendVF_cons x' (τ.toFun y)).symm
  have key := congrArg (krcExt hzT) (hf _ _ e he hz' hh hh')
  calc (baseChangeFn h (f.fibre x)).value y
      = krcExt (extendVF_mono h y) ((f.fibre x).value y) := value_baseChangeFn h _ y
    _ = krcExt (extendVF_mono h y) (krcExt E1 (f.value (Fin.cons (y 0) x))) :=
        congrArg _ (fibre_value_eq_krcExt f x y)
    _ = krcExt (Le.trans' E1 (extendVF_mono h y)) (f.value (Fin.cons (y 0) x)) :=
        krcExt_comp E1 (extendVF_mono h y) _
    _ = krcExt hzT (krcExt hh (f.value (Fin.cons (y 0) x))) := (krcExt_comp hh hzT _).symm
    _ = krcExt hzT (krcExt hh' (f.value (Fin.cons (τ.toFun y 0) x'))) := key
    _ = krcExt (Le.trans' (Le.trans' E2 (extendVF_mono h' (τ.toFun y))) (τ.le y))
          (f.value (Fin.cons (τ.toFun y 0) x')) := krcExt_comp hh' hzT _
    _ = krcExt (τ.le y) (krcExt (extendVF_mono h' (τ.toFun y))
          (krcExt E2 (f.value (Fin.cons (τ.toFun y 0) x')))) := by
        rw [krcExt_comp E2 (extendVF_mono h' (τ.toFun y)), krcExt_comp]
    _ = krcExt (τ.le y) (krcExt (extendVF_mono h' (τ.toFun y)) ((f.fibre x').value (τ.toFun y))) :=
        congrArg _ (congrArg _ (fibre_value_eq_krcExt f x' (τ.toFun y)).symm)
    _ = krcExt (τ.le y) ((baseChangeFn h' (f.fibre x')).value (τ.toFun y)) :=
        congrArg _ (value_baseChangeFn h' _ _).symm
    _ = ((baseChangeFn h' (f.fibre x')).pull τ).value y := (Fn.value_pull τ _ y).symm

/-- **Head integrals preserve shift invariance.** -/
theorem ShiftInv.headIntegral {W : Set (VFType (M := M))} {k : ℕ} {u : Fin (k+2) → VFType (M := M)}
    (hu : ∀ j, (u j).val ∈ S.base.real) {f : S.Fn (k+1)} (hf : ShiftInv S W u f) :
    ShiftInv S W (Fin.tail u) (Fn.headIntegral f) := by
  intro x x' e he hx' h h'
  have hc : ∀ i, ((fun _ : Fin 1 => -(u 0 * e)) i).val ∈ (S.extendVF (Fin.snoc x e)).base.real :=
    fun _ => neg_mem_base _ (mul_mem_base _ ((S.le_extendVF _).real (hu 0)) (snoc_right_mem x e))
  have hfib := shiftInv_fibre_step hu hf x x' e he hx' h h' hc
  calc krcExt h ((Fn.headIntegral f).value x) = krcExt h ((f.fibre x).integral) :=
        congrArg _ (Fn.value_headIntegral f x)
    _ = (baseChangeFn h (f.fibre x)).integral := (integral_baseChangeFn h _).symm
    _ = ((baseChangeFn h' (f.fibre x')).pull (affVFPointMap _ false _ hc)).integral := congrArg _ hfib
    _ = (baseChangeFn h' (f.fibre x')).integral := integral_pull_aff _ false _ hc _
    _ = krcExt h' ((f.fibre x').integral) := integral_baseChangeFn h' _
    _ = krcExt h' ((Fn.headIntegral f).value x') := congrArg _ (Fn.value_headIntegral f x').symm

/-- **`leb` of a shift-invariant function is invariant under `d ↦ d + u_last e`.** -/
theorem ShiftInv.lebIter {W : Set (VFType (M := M))} : ∀ {m : ℕ} {u : Fin (m+1) → VFType (M := M)},
    (∀ j, (u j).val ∈ S.base.real) → ∀ {f : S.Fn m}, ShiftInv S W u f →
      ShiftInv S W (fun _ : Fin 1 => u (Fin.last m)) (FourierSection3.lebIter m f)
  | 0, u, _, f, hf => by
    intro x x' e he hx' h h'
    exact hf x x' e he (fun j => by
      have hj : j = Fin.last 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      subst hj; exact hx' 0) h h'
  | m+1, u, hu, f, hf => by
    have h1 := ShiftInv.lebIter (m := m) (u := Fin.tail u) (fun j => hu j.succ) (hf.headIntegral hu)
    have e : Fin.tail u (Fin.last m) = u (Fin.last (m+1)) := by rw [Fin.tail, Fin.succ_last]
    rw [e] at h1
    exact h1

/-- Shift invariance with `u = -1` on `VF` is invariance (`IsInvariant`). -/
theorem ShiftInv.isInvariant {W : Set (VFType (M := M))} {f : S.Fn 0}
    (hf : ShiftInv S W (fun _ : Fin 1 => -1) f) : IsInvariant S W f := by
  intro x x' e he _ h2 h h'
  refine hf x x' e he (fun j => ?_) h h'
  have hj : j = Fin.last 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
  subst hj
  rw [h2, neg_one_mul, sub_eq_add_neg]

end FourierSection3
