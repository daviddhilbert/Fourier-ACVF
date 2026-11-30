import FourierSection3.CosetCenters

/-!
# Theorem 3.5: `fn(K × Ω)`, `fn(K)[Ω]`, `fn¹(K)[Ω]` and `ρ`

Points of `VF²` are written `(t, s)`: `t = x 0` is the `Ω`-coordinate and `s = x 1` the
`K`-coordinate.

* `fn(K × Ω) = fn(𝒪 × VF)^{𝔐 × 𝔐}` (`fnKO`): functions on `VF²` vanishing unless `s ∈ 𝒪`,
  invariant under `𝔐` in each coordinate (`FirstInv`, `LastInv`).
* `fn(K)[Ω]` (`fnKOfin`): those vanishing unless `t ∈ E`, for a set `E` definable over `S` that is
  a finite union of cosets of `𝔐` (`FinMCosets`).
* `fn¹(K)[Ω]` (`fn1`): the `K`-constant ones, whose value at `(t, s)` does not depend on `s ∈ 𝒪`.
* `ρ(p)(d) = 𝐪 ∫_y p(y, d - y)` (`rhoFn`, `rho`), a `KRC`-linear map `fn(K)[Ω] → fn^b(Ω)`;
  it maps `fn¹(K)[Ω]` into `fn^b(VF/𝒪)` (`rho_fn1`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (GammaSetDefinable gammaLogicInput)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-! ### Invariance in the first coordinate -/

/-- **`W`-invariance in the first coordinate** of a function on `VF²`. -/
def FirstInv (W : Set (VFType (M := M))) (p : S.Fn 1) : Prop :=
  ∀ (x x' : Fin (1+1) → VFType (M := M)) (e : VFType (M := M)), e ∈ W → x' 1 = x 1 →
    x' 0 = x 0 - e →
    ∀ (h : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)))
      (h' : (S.extendVF x').Le (S.extendVF (Fin.snoc x e))),
      krcExt h (p.value x) = krcExt h' (p.value x')

variable {S}

theorem firstInv_zero (W : Set (VFType (M := M))) : FirstInv S W 0 :=
  fun x x' e _ _ _ h h' => by
    have h1 : (0 : S.Fn 1).value x = 0 := Fn.value_zero x
    have h2 : (0 : S.Fn 1).value x' = 0 := Fn.value_zero x'
    rw [h1, h2, map_zero, map_zero]

theorem FirstInv.add {W : Set (VFType (M := M))} {f g : S.Fn 1} (hf : FirstInv S W f)
    (hg : FirstInv S W g) : FirstInv S W (f + g) := fun x x' e he h1 h2 h h' => by
  have e1 : (f + g).value x = f.value x + g.value x := Fn.value_add f g x
  have e2 : (f + g).value x' = f.value x' + g.value x' := Fn.value_add f g x'
  rw [e1, e2, map_add, map_add]
  exact congrArg₂ (· + ·) (hf x x' e he h1 h2 h h') (hg x x' e he h1 h2 h h')

theorem FirstInv.smul {W : Set (VFType (M := M))} {f : S.Fn 1} (hf : FirstInv S W f)
    (c : S.KRC) : FirstInv S W (c • f) := fun x x' e he h1 h2 h h' => by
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

/-! ### Sets definable over `S` -/

variable (S)

/-- The empty set. -/
def emptyVF : VFSet S 0 where
  carrier := ∅
  gamma := by
    have h := (gammaLogicInput S.base).sdiff (ooVF S).gamma (ooVF S).gamma
    convert h using 1
    ext p
    constructor
    · intro hp; exact hp.elim
    · rintro ⟨h1, h2⟩; exact absurd h1 h2

/-- The union of two sets. -/
def unionVF (D D' : VFSet S 0) : VFSet S 0 where
  carrier := D.carrier ∪ D'.carrier
  gamma := by
    have h := (gammaLogicInput S.base).union D.gamma D'.gamma
    convert h using 1
    ext p
    exact Iff.rfl

/-- `E` is a finite union of cosets of `𝔐`. -/
def FinMCosets (E : VFSet S 0) : Prop :=
  ∃ Fs : Finset (VFType (M := M)), ∀ x, x ∈ E.carrier ↔ ∃ c ∈ Fs, x 0 - c ∈ MMset

theorem finMCosets_empty : FinMCosets S (emptyVF S) :=
  ⟨∅, fun x => ⟨fun h => h.elim, fun ⟨c, hc, _⟩ => by simp at hc⟩⟩

theorem finMCosets_union {D D' : VFSet S 0} (hD : FinMCosets S D) (hD' : FinMCosets S D') :
    FinMCosets S (unionVF S D D') := by
  classical
  obtain ⟨A, hA⟩ := hD
  obtain ⟨B, hB⟩ := hD'
  refine ⟨A ∪ B, fun x => ⟨?_, ?_⟩⟩
  · rintro (hx | hx)
    · obtain ⟨c, hc, h⟩ := (hA x).mp hx
      exact ⟨c, Finset.mem_union_left _ hc, h⟩
    · obtain ⟨c, hc, h⟩ := (hB x).mp hx
      exact ⟨c, Finset.mem_union_right _ hc, h⟩
  · rintro ⟨c, hc, h⟩
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Or.inl ((hA x).mpr ⟨c, hc, h⟩)
    · exact Or.inr ((hB x).mpr ⟨c, hc, h⟩)

/-! ### `fn(K × Ω)`, `fn(K)[Ω]`, `fn¹(K)[Ω]` -/

/-- **`fn(K × Ω) = fn(𝒪 × VF)^{𝔐 × 𝔐}`**. -/
def fnKO : Submodule S.KRC (S.Fn 1) where
  carrier := {p | (∀ x, x 1 ∉ OOset → p.value x = 0) ∧ FirstInv S MMset p ∧ LastInv S MMset p}
  add_mem' := fun {f g} hf hg => ⟨fun x hx => by rw [Fn.value_add, hf.1 x hx, hg.1 x hx, add_zero],
    hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩
  zero_mem' := ⟨fun x _ => Fn.value_zero x, firstInv_zero _, lastInv_zero _⟩
  smul_mem' := fun c f hf => ⟨fun x hx => by rw [Fn.value_smul, hf.1 x hx, mul_zero],
    hf.2.1.smul c, hf.2.2.smul c⟩

/-- `p` vanishes unless its `Ω`-coordinate lies in `E`. -/
def SuppIn (p : S.Fn 1) (E : VFSet S 0) : Prop := ∀ x, (fun _ => x 0) ∉ E.carrier → p.value x = 0

/-- **`fn(K)[Ω]`**: the functions in `fn(K × Ω)` whose support projects into a finite
definable set of cosets of `𝔐`. -/
def fnKOfin : Submodule S.KRC (S.Fn 1) where
  carrier := {p | p ∈ fnKO S ∧ ∃ E : VFSet S 0, FinMCosets S E ∧ SuppIn S p E}
  add_mem' := fun {f g} hf hg => by
    obtain ⟨hf1, E, hE, hfE⟩ := hf
    obtain ⟨hg1, E', hE', hgE⟩ := hg
    refine ⟨(fnKO S).add_mem hf1 hg1, unionVF S E E', finMCosets_union S hE hE', fun x hx => ?_⟩
    have h1 : (fun _ => x 0) ∉ E.carrier := fun h => hx (Or.inl h)
    have h2 : (fun _ => x 0) ∉ E'.carrier := fun h => hx (Or.inr h)
    rw [Fn.value_add, hfE x h1, hgE x h2, add_zero]
  zero_mem' := ⟨(fnKO S).zero_mem, emptyVF S, finMCosets_empty S, fun x _ => Fn.value_zero x⟩
  smul_mem' := fun c f hf => by
    obtain ⟨hf1, E, hE, hfE⟩ := hf
    exact ⟨(fnKO S).smul_mem c hf1, E, hE, fun x hx => by rw [Fn.value_smul, hfE x hx, mul_zero]⟩

/-- `p` is `K`-constant: its value at `(t, s)` does not depend on `s ∈ 𝒪`. -/
def KConst (p : S.Fn 1) : Prop :=
  ∀ x x' : Fin (1+1) → VFType (M := M), x' 0 = x 0 → x 1 ∈ OOset → x' 1 ∈ OOset →
    ∀ (T : Setting M) (h : (S.extendVF x).Le T) (h' : (S.extendVF x').Le T),
      krcExt h (p.value x) = krcExt h' (p.value x')

/-- **`fn¹(K)[Ω]`**: the `K`-constant functions in `fn(K)[Ω]`. -/
def fn1 : Submodule S.KRC (fnKOfin S) where
  carrier := {p | KConst S p.1}
  add_mem' := fun {f g} hf hg x x' h0 hx hx' T h h' => by
    have e1 : ((f + g : fnKOfin S) : S.Fn 1).value x = (f : S.Fn 1).value x + (g : S.Fn 1).value x :=
      Fn.value_add _ _ x
    have e2 : ((f + g : fnKOfin S) : S.Fn 1).value x' = (f : S.Fn 1).value x' + (g : S.Fn 1).value x' :=
      Fn.value_add _ _ x'
    rw [e1, e2, map_add, map_add]
    exact congrArg₂ (· + ·) (hf x x' h0 hx hx' T h h') (hg x x' h0 hx hx' T h h')
  zero_mem' := fun x x' _ _ _ T h h' => by
    have h1 : ((0 : fnKOfin S) : S.Fn 1).value x = 0 := Fn.value_zero x
    have h2 : ((0 : fnKOfin S) : S.Fn 1).value x' = 0 := Fn.value_zero x'
    rw [h1, h2, map_zero, map_zero]
  smul_mem' := fun c f hf x x' h0 hx hx' T h h' => by
    have e1 : ((c • f : fnKOfin S) : S.Fn 1).value x = S.toPoint x c * (f : S.Fn 1).value x :=
      Fn.value_smul c _ x
    have e2 : ((c • f : fnKOfin S) : S.Fn 1).value x' = S.toPoint x' c * (f : S.Fn 1).value x' :=
      Fn.value_smul c _ x'
    have k1 : krcExt h (S.toPoint x c) = krcExt (Le.trans' (S.le_extendVF x) h) c :=
      krcExt_comp (S.le_extendVF x) h c
    have k2 : krcExt h' (S.toPoint x' c) = krcExt (Le.trans' (S.le_extendVF x') h') c :=
      krcExt_comp (S.le_extendVF x') h' c
    calc krcExt h (((c • f : fnKOfin S) : S.Fn 1).value x)
        = krcExt h (S.toPoint x c * (f : S.Fn 1).value x) := congrArg _ e1
      _ = krcExt h (S.toPoint x c) * krcExt h ((f : S.Fn 1).value x) := map_mul _ _ _
      _ = krcExt (Le.trans' (S.le_extendVF x') h') c * krcExt h' ((f : S.Fn 1).value x') :=
          congrArg₂ (· * ·) k1 (hf x x' h0 hx hx' T h h')
      _ = krcExt h' (S.toPoint x' c) * krcExt h' ((f : S.Fn 1).value x') := congrArg (· * _) k2.symm
      _ = krcExt h' (S.toPoint x' c * (f : S.Fn 1).value x') := (map_mul _ _ _).symm
      _ = krcExt h' (((c • f : fnKOfin S) : S.Fn 1).value x') := congrArg _ e2.symm

/-! ### `ρ` -/

/-- The map `(y, d) ↦ (y, d - y)`. -/
def sigmaPM : S.VFPointMap 1 1 :=
  tmPointMap S ![VTm.proj 0, VTm.sub (VTm.proj 1) (VTm.proj 0)]
    (fun i => by fin_cases i; exacts [trivial, ⟨trivial, trivial⟩])

theorem sigmaPM_apply (z : Fin (1+1) → VFType (M := M)) :
    (sigmaPM S).toFun z = ![z 0, z 1 - z 0] := by
  funext i
  fin_cases i <;> rfl

/-- **`ρ(p)(d) = 𝐪 ∫_y p(y, d - y)`**. -/
def rhoFn (p : S.Fn 1) : S.Fn 0 := S.q • Fn.headIntegral (p.pull (sigmaPM S))

variable {S}

theorem sigmaPM_shift (x x' : Fin (1+1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin 1, x' i.castSucc = x i.castSucc) (hlast : x' (Fin.last 1) = x (Fin.last 1) - e) :
    (∀ i : Fin 1, (sigmaPM S).toFun x' i.castSucc = (sigmaPM S).toFun x i.castSucc) ∧
      (sigmaPM S).toFun x' (Fin.last 1) = (sigmaPM S).toFun x (Fin.last 1) - e := by
  have h0 : x' 0 = x 0 := hin 0
  have h1 : x' 1 = x 1 - e := hlast
  refine ⟨fun i => ?_, ?_⟩
  · rw [fin1_eq_zero i, sigmaPM_apply, sigmaPM_apply]
    show x' 0 = x 0
    exact h0
  · rw [sigmaPM_apply, sigmaPM_apply]
    show x' 1 - x' 0 = (x 1 - x 0) - e
    rw [h0, h1]
    abel

/-- `ρ` preserves invariance under translations (in the `K`-coordinate of `p`, the coordinate of
`ρ(p)`). -/
theorem rhoFn_lastInv {W : Set (VFType (M := M))} {p : S.Fn 1} (hp : LastInv S W p) :
    IsInvariant S W (rhoFn S p) :=
  (LastInv.headIntegral (LastInv.pull_shift (sigmaPM S) sigmaPM_shift hp)).smul S.q

theorem rhoFn_add (p p' : S.Fn 1) : rhoFn S (p + p') = rhoFn S p + rhoFn S p' := by
  rw [rhoFn, rhoFn, rhoFn, Fn.pull_add, Fn.headIntegral_add, smul_add]

theorem rhoFn_smul (c : S.KRC) (p : S.Fn 1) : rhoFn S (c • p) = c • rhoFn S p := by
  rw [rhoFn, rhoFn, Fn.pull_smul, headIntegral_smul, smul_comm]

end FourierSection3
