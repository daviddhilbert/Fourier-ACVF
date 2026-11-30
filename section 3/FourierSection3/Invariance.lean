import FourierSection3.Bases

/-!
# Invariance in the last coordinate

For a set `W ⊆ VF` (a definable subgroup: `𝔐` or `𝒪`), a function `f ∈ fn(VFᵏ⁺¹, KRC)` is
**`W`-invariant in the last coordinate** (`LastInv`) if `f(x) = f(x')` in `KRC_{x, e}` whenever
`e ∈ W` and `x'` is `x` with its last coordinate `d` replaced by `d - e`. Both values are
base-changed to the base `S⟨x, e⟩`, which contains `x'`. For `k = 0` this is the `W`-invariance
defining `fn(Ω)` and `fn(VF/𝒪)` (`IsInvariant`); the paper writes `f(a) = f(ab)` multiplicatively, and `W` is a group,
so `d - e` and `d + e` range over the same coset. For `k > 0` it is the condition on the
representatives of `fn(A, KCC)`: every `f(a, -)` is `W`-invariant (equalities in
`KRC_{a,d,e}`).

**Head integrals preserve invariance in the last coordinate** (`LastInv.headIntegral`): the
values of the head integral at `x` and `x'` are integrals over `S⟨x⟩` and `S⟨x'⟩`; both are
base-changed to `S⟨x, e⟩` (`integral_baseChangeFn`), where the two integrands agree pointwise.
This is the argument in the proof of Proposition 3.9 (Lemma A over `S⟨d, e⟩`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Values and the sets `𝔐`, `𝒪` -/

/-- The value `v(x) = vrv(rv(x))` of `x ∈ VF` (with `v(0) = ∞`). -/
abbrev vval (x : VFType (M := M)) := Values.vrv (CanonicalRV.encodedRv x)

/-- The maximal ideal `𝔐 = {x : v(x) > 0}`. -/
def MMset : Set (VFType (M := M)) := {x | (1 : Values.Gamma (M := M)).val < vval x}

/-- The valuation ring `𝒪 = {x : v(x) ≥ 0}`. -/
def OOset : Set (VFType (M := M)) := {x | (1 : Values.Gamma (M := M)).val ≤ vval x}

theorem MMset_subset_OOset : (MMset : Set (VFType (M := M))) ⊆ OOset := fun _ h =>
  show (1 : Values.Gamma (M := M)).val ≤ _ from le_of_lt h

/-! ### Invariance in the last coordinate -/

variable (S : Setting M)

/-- **`W`-invariance in the last coordinate.** For `e ∈ W` and `x'` equal to `x` except that its last
coordinate is `x_last - e`, `f(x) = f(x')` in `KRC_{x, e}`. The inclusions into `S⟨x, e⟩` are any
proofs (the base change depends only on the two settings). -/
def LastInv (W : Set (VFType (M := M))) {k : ℕ} (f : S.Fn k) : Prop :=
  ∀ (x x' : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)), e ∈ W →
    (∀ i : Fin k, x' i.castSucc = x i.castSucc) → x' (Fin.last k) = x (Fin.last k) - e →
    ∀ (h : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)))
      (h' : (S.extendVF x').Le (S.extendVF (Fin.snoc x e))),
      krcExt h (f.value x) = krcExt h' (f.value x')

/-- **`W`-invariance** of a function on `VF`. -/
abbrev IsInvariant (W : Set (VFType (M := M))) (f : S.Fn 0) : Prop := LastInv S W f

variable {S}

theorem lastInv_zero (W : Set (VFType (M := M))) {k : ℕ} : LastInv S W (0 : S.Fn k) :=
  fun x x' e _ _ _ h h' => by
    have h1 : (0 : S.Fn k).value x = 0 := Fn.value_zero x
    have h2 : (0 : S.Fn k).value x' = 0 := Fn.value_zero x'
    rw [h1, h2, map_zero, map_zero]

theorem LastInv.add {W : Set (VFType (M := M))} {k : ℕ} {f g : S.Fn k} (hf : LastInv S W f)
    (hg : LastInv S W g) : LastInv S W (f + g) := fun x x' e he h1 h2 h h' => by
  have e1 : (f + g).value x = f.value x + g.value x := Fn.value_add f g x
  have e2 : (f + g).value x' = f.value x' + g.value x' := Fn.value_add f g x'
  rw [e1, e2, map_add, map_add]
  exact congrArg₂ (· + ·) (hf x x' e he h1 h2 h h') (hg x x' e he h1 h2 h h')

theorem LastInv.neg {W : Set (VFType (M := M))} {k : ℕ} {f : S.Fn k} (hf : LastInv S W f) :
    LastInv S W (-f) := fun x x' e he h1 h2 h h' => by
  have e1 : (-f).value x = -(f.value x) := Fn.value_neg f x
  have e2 : (-f).value x' = -(f.value x') := Fn.value_neg f x'
  rw [e1, e2, map_neg, map_neg]
  exact congrArg Neg.neg (hf x x' e he h1 h2 h h')

theorem LastInv.sub {W : Set (VFType (M := M))} {k : ℕ} {f g : S.Fn k} (hf : LastInv S W f)
    (hg : LastInv S W g) : LastInv S W (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem LastInv.smul {W : Set (VFType (M := M))} {k : ℕ} {f : S.Fn k} (hf : LastInv S W f)
    (c : S.KRC) : LastInv S W (c • f) := fun x x' e he h1 h2 h h' => by
  have e1 : (c • f).value x = S.toPoint x c * f.value x := Fn.value_smul c f x
  have e2 : (c • f).value x' = S.toPoint x' c * f.value x' := Fn.value_smul c f x'
  have k1 : krcExt h (S.toPoint x c) = krcExt (Le.trans' (S.le_extendVF x) h) c :=
    krcExt_comp (S.le_extendVF x) h c
  have k2 : krcExt h' (S.toPoint x' c) = krcExt (Le.trans' (S.le_extendVF x') h') c :=
    krcExt_comp (S.le_extendVF x') h' c
  calc krcExt h ((c • f).value x) = krcExt h (S.toPoint x c * f.value x) := congrArg _ e1
    _ = krcExt h (S.toPoint x c) * krcExt h (f.value x) := map_mul _ _ _
    _ = krcExt (Le.trans' (S.le_extendVF x') h') c * krcExt h' (f.value x') :=
        congrArg₂ (· * ·) k1 (hf x x' e he h1 h2 h h')
    _ = krcExt h' (S.toPoint x' c) * krcExt h' (f.value x') := congrArg (· * _) k2.symm
    _ = krcExt h' (S.toPoint x' c * f.value x') := (map_mul _ _ _).symm
    _ = krcExt h' ((c • f).value x') := congrArg _ e2.symm

theorem LastInv.mono {W W' : Set (VFType (M := M))} (hWW' : W ⊆ W') {k : ℕ} {f : S.Fn k}
    (hf : LastInv S W' f) : LastInv S W f := fun x x' e he h1 h2 h h' => hf x x' e (hWW' he) h1 h2 h h'

/-- A product of functions invariant in the last coordinate is invariant. -/
theorem LastInv.mul {W : Set (VFType (M := M))} {k : ℕ} {f g : S.Fn k} (hf : LastInv S W f)
    (hg : LastInv S W g) : LastInv S W (f * g) := fun x x' e he h1 h2 h h' => by
  have e1 : (f * g).value x = f.value x * g.value x := Fn.value_mul f g x
  have e2 : (f * g).value x' = f.value x' * g.value x' := Fn.value_mul f g x'
  rw [e1, e2, map_mul, map_mul]
  exact congrArg₂ (· * ·) (hf x x' e he h1 h2 h h') (hg x x' e he h1 h2 h h')

/-! ### Transport of values to a common base -/

/-- The value of the fibre at `y` is the value at `(y, x)`, read in `KRC_{x⟨y⟩}`. -/
theorem fibre_value_eq_krcExt {k : ℕ} (f : S.Fn (k+1)) (x : Fin (k+1) → VFType (M := M))
    (y : Fin (0+1) → VFType (M := M)) :
    (f.fibre x).value y =
      krcExt (le_of_eq' (S.extendVF_cons x y).symm) (f.value (Fin.cons (y 0) x)) := by
  have h := Fn.value_fibre f x y
  rw [← h, castKRC_eq_krcExt, krcExt_comp, krcExt_refl]

/-! ### Tuples -/

omit [M ⊨ Axioms.ACVF] in
theorem cons_castSucc_eq {k : ℕ} (y : VFType (M := M)) (x x' : Fin (k+1) → VFType (M := M))
    (hx : ∀ i : Fin k, x' i.castSucc = x i.castSucc) :
    ∀ i : Fin (k+1), (Fin.cons y x' : Fin (k+2) → VFType (M := M)) i.castSucc =
      (Fin.cons y x : Fin (k+2) → VFType (M := M)) i.castSucc := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    exact hx j

omit [M ⊨ Axioms.ACVF] in
theorem cons_last_eq {k : ℕ} (y : VFType (M := M)) (x : Fin (k+1) → VFType (M := M)) :
    (Fin.cons y x : Fin (k+2) → VFType (M := M)) (Fin.last (k+1)) = x (Fin.last k) := by
  rw [← Fin.succ_last, Fin.cons_succ]

/-- Every coordinate of `snoc x e` lies in a base containing `x` and `e`. -/
theorem snoc_mem {k : ℕ} {U : Setting M} (x : Fin (k+1) → VFType (M := M)) (e : VFType (M := M))
    (hx : ∀ i, (x i).val ∈ U.base.real) (he : e.val ∈ U.base.real) :
    ∀ i, ((Fin.snoc x e : Fin (k+2) → VFType (M := M)) i).val ∈ U.base.real := by
  intro i
  cases i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact he
  | cast j => rw [Fin.snoc_castSucc]; exact hx j

theorem cons_mem {k : ℕ} {U : Setting M} (y : VFType (M := M)) (x : Fin (k+1) → VFType (M := M))
    (hy : y.val ∈ U.base.real) (hx : ∀ i, (x i).val ∈ U.base.real) :
    ∀ i, ((Fin.cons y x : Fin (k+2) → VFType (M := M)) i).val ∈ U.base.real := by
  intro i
  cases i using Fin.cases with
  | zero => exact hy
  | succ j => rw [Fin.cons_succ]; exact hx j

/-- The shifted point lies in every base containing the point and the shift. -/
theorem shift_mem {k : ℕ} {U : Setting M} (x x' : Fin (k+1) → VFType (M := M)) (e : VFType (M := M))
    (h1 : ∀ i : Fin k, x' i.castSucc = x i.castSucc) (h2 : x' (Fin.last k) = x (Fin.last k) - e)
    (hx : ∀ i, (x i).val ∈ U.base.real) (he : e.val ∈ U.base.real) :
    ∀ i, (x' i).val ∈ U.base.real := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    have hs := sub_mem_base U (hx (Fin.last k)) he
    have hv : (x' (Fin.last k)).val = (x (Fin.last k) - e).val := congrArg Subtype.val h2
    exact hv ▸ hs
  | cast j => rw [h1 j]; exact hx _

theorem snoc_left_mem {k : ℕ} (x : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)) :
    ∀ i, (x i).val ∈ (S.extendVF (Fin.snoc x e : Fin (k+2) → VFType (M := M))).base.real := fun i => by
  have := S.extendVF_contains (Fin.snoc x e : Fin (k+2) → VFType (M := M)) i.castSucc
  rwa [Fin.snoc_castSucc] at this

theorem snoc_right_mem {k : ℕ} (x : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)) :
    e.val ∈ (S.extendVF (Fin.snoc x e : Fin (k+2) → VFType (M := M))).base.real := by
  have := S.extendVF_contains (Fin.snoc x e : Fin (k+2) → VFType (M := M)) (Fin.last _)
  rwa [Fin.snoc_last] at this

/-! ### Head integrals preserve invariance in the last coordinate -/

/-- The pointwise step: the fibres at `x` and `x'`, base-changed to `S⟨x, e⟩`, agree at `y`. -/
theorem lastInv_fibre_step {W : Set (VFType (M := M))} {k : ℕ} {f : S.Fn (k+1)}
    (hf : LastInv S W f) (x x' : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)) (he : e ∈ W)
    (h1 : ∀ i : Fin k, x' i.castSucc = x i.castSucc) (h2 : x' (Fin.last k) = x (Fin.last k) - e)
    (h : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)))
    (h' : (S.extendVF x').Le (S.extendVF (Fin.snoc x e))) (y : Fin (0+1) → VFType (M := M)) :
    krcExt (extendVF_mono h y) ((f.fibre x).value y) =
      krcExt (extendVF_mono h' y) ((f.fibre x').value y) := by
  have hT : (S.extendVF (Fin.snoc x e)).Le ((S.extendVF (Fin.snoc x e)).extendVF y) :=
    (S.extendVF (Fin.snoc x e)).le_extendVF y
  have hyT : (y 0).val ∈ ((S.extendVF (Fin.snoc x e)).extendVF y).base.real :=
    (S.extendVF (Fin.snoc x e)).extendVF_contains y 0
  have hz1 := cons_castSucc_eq (y 0) x x' h1
  have hz2 : (Fin.cons (y 0) x' : Fin (k+2) → VFType (M := M)) (Fin.last (k+1)) =
      (Fin.cons (y 0) x : Fin (k+2) → VFType (M := M)) (Fin.last (k+1)) - e := by
    have c1 := cons_last_eq (y 0) x'
    have c2 := cons_last_eq (y 0) x
    rw [c1, c2]; exact h2
  have hh : (S.extendVF (Fin.cons (y 0) x : Fin (k+2) → VFType (M := M))).Le
      (S.extendVF (Fin.snoc (Fin.cons (y 0) x : Fin (k+2) → VFType (M := M)) e)) :=
    S.le_extendVF_of_mem _ _ (snoc_left_mem _ e)
  have hh' : (S.extendVF (Fin.cons (y 0) x' : Fin (k+2) → VFType (M := M))).Le
      (S.extendVF (Fin.snoc (Fin.cons (y 0) x : Fin (k+2) → VFType (M := M)) e)) :=
    S.le_extendVF_of_mem _ _ (shift_mem _ _ e hz1 hz2 (snoc_left_mem _ e) (snoc_right_mem _ e))
  have hzT : (S.extendVF (Fin.snoc (Fin.cons (y 0) x : Fin (k+2) → VFType (M := M)) e)).Le
      ((S.extendVF (Fin.snoc x e)).extendVF y) :=
    le_extendVF_of_le (Le.trans' (S.le_extendVF _) hT) _
      (snoc_mem _ e (cons_mem (y 0) x hyT (fun i => hT.real (snoc_left_mem x e i)))
        (hT.real (snoc_right_mem x e)))
  have E1 := le_of_eq' (S.extendVF_cons x y).symm
  have E2 := le_of_eq' (S.extendVF_cons x' y).symm
  calc krcExt (extendVF_mono h y) ((f.fibre x).value y)
      = krcExt (extendVF_mono h y) (krcExt E1 (f.value (Fin.cons (y 0) x))) :=
        congrArg _ (fibre_value_eq_krcExt f x y)
    _ = krcExt (Le.trans' E1 (extendVF_mono h y)) (f.value (Fin.cons (y 0) x)) :=
        krcExt_comp E1 (extendVF_mono h y) _
    _ = krcExt hzT (krcExt hh (f.value (Fin.cons (y 0) x))) := (krcExt_comp hh hzT _).symm
    _ = krcExt hzT (krcExt hh' (f.value (Fin.cons (y 0) x'))) :=
        congrArg _ (hf _ _ e he hz1 hz2 hh hh')
    _ = krcExt (Le.trans' E2 (extendVF_mono h' y)) (f.value (Fin.cons (y 0) x')) :=
        krcExt_comp hh' hzT _
    _ = krcExt (extendVF_mono h' y) (krcExt E2 (f.value (Fin.cons (y 0) x'))) :=
        (krcExt_comp E2 (extendVF_mono h' y) _).symm
    _ = krcExt (extendVF_mono h' y) ((f.fibre x').value y) :=
        congrArg _ (fibre_value_eq_krcExt f x' y).symm

/-- **Head integrals preserve invariance in the last coordinate**. -/
theorem LastInv.headIntegral {W : Set (VFType (M := M))} {k : ℕ} {f : S.Fn (k+1)}
    (hf : LastInv S W f) : LastInv S W (Fn.headIntegral f) := by
  intro x x' e he h1 h2 h h'
  have hfib : baseChangeFn h (f.fibre x) = baseChangeFn h' (f.fibre x') :=
    Fn.ext fun y => (value_baseChangeFn h _ y).trans
      ((lastInv_fibre_step hf x x' e he h1 h2 h h' y).trans (value_baseChangeFn h' _ y).symm)
  calc krcExt h ((Fn.headIntegral f).value x) = krcExt h ((f.fibre x).integral) :=
        congrArg _ (Fn.value_headIntegral f x)
    _ = (baseChangeFn h (f.fibre x)).integral := (integral_baseChangeFn h _).symm
    _ = (baseChangeFn h' (f.fibre x')).integral := congrArg _ hfib
    _ = krcExt h' ((f.fibre x').integral) := integral_baseChangeFn h' _
    _ = krcExt h' ((Fn.headIntegral f).value x') := congrArg _ (Fn.value_headIntegral f x').symm

end FourierSection3
