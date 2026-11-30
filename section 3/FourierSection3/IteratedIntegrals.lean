import FourierSection3.Fubini

/-!
# Iterated integrals and Proposition 3.11

A representative `F` on `VFʲ × VF^{k+1} × VF` (`F : S.Fn ((k+1)+j)`; head coordinates first) is
*iteratively integrable on the last `k+1` coordinates* with bound `γ` (`IterAdm`) if `γ ∈ Γ(S)`,
`γ < 0` (so that `𝔬(0, γ)` is a union of cosets of `𝒪`), `F` is `𝔐`-invariant in `d`, and the inner
integral `G(x, d) = leb_y F(y, x, d)` is `𝒪`-invariant in `d` outside `𝔬(0, γ)`, expressed as the
`𝒪`-invariance of `(1 - 𝟙_{𝔬(0,γ)}(d)) G`. Then `x ↦ 𝟙_{𝔬(0,γ)}(d) G(x, d)` is an integrable
representative of `pr_E(f)` (`prE`), and the iterated integral is `∫ pr_E(f)`.

**Proposition 3.11** (`fubini_iterated`): two iterated integrals of representatives of the same
function, for two orders of the coordinates (a permutation `σ` of the integrated coordinates), agree.
The iterated integral of an integrable function is its integral (`integral_prE_of_integrable`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-- A function of the last coordinate is invariant in the last coordinate if it is invariant. -/
theorem LastInv.pullLast {W : Set (VFType (M := M))} {k : S.Fn 0} (hk : IsInvariant S W k) {m : ℕ} :
    LastInv S W (k.pull (projLast S m)) := by
  intro x x' e he _ hlast h h'
  let u : Fin (0+1) → VFType (M := M) := fun _ => x (Fin.last (m+1))
  let u' : Fin (0+1) → VFType (M := M) := fun _ => x' (Fin.last (m+1))
  have hxe : (x (Fin.last (m+1))).val ∈ (S.extendVF (Fin.snoc x e)).base.real := snoc_left_mem x e _
  have hee : e.val ∈ (S.extendVF (Fin.snoc x e)).base.real := snoc_right_mem x e
  have h1 : (S.extendVF u).Le (S.extendVF (Fin.snoc u e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem u e)
  have h2 : (S.extendVF u').Le (S.extendVF (Fin.snoc u e)) := S.le_extendVF_of_mem _ _ (fun _ => by
    show (x' (Fin.last (m+1))).val ∈ _
    rw [hlast]
    exact sub_mem_base _ (snoc_left_mem u e 0) (snoc_right_mem u e))
  have B : (S.extendVF (Fin.snoc u e)).Le (S.extendVF (Fin.snoc x e)) :=
    S.le_extendVF_of_mem _ _ (snoc_mem u e (fun _ => hxe) hee)
  have key := congrArg (krcExt B) (hk u u' e he (fun i => i.elim0) hlast h1 h2)
  calc krcExt h ((k.pull (projLast S m)).value x)
      = krcExt h (krcExt ((projLast S m).le x) (k.value u)) := congrArg _ (Fn.value_pull _ _ x)
    _ = krcExt B (krcExt h1 (k.value u)) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt B (krcExt h2 (k.value u')) := key
    _ = krcExt h' (krcExt ((projLast S m).le x') (k.value u')) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = _ := congrArg _ (Fn.value_pull _ _ x').symm

theorem LastInv.headIntegralIter {W : Set (VFType (M := M))} {p : ℕ} :
    ∀ (j : ℕ) {f : S.Fn (p + j)}, LastInv S W f → LastInv S W (Fn.headIntegralIter j f)
  | 0, _, hf => hf
  | j+1, f, hf => LastInv.headIntegralIter (p := p) j (f := Fn.headIntegral f) hf.headIntegral

theorem lebIter_headIntegralIter {p : ℕ} :
    ∀ (j : ℕ) (f : S.Fn (p + j)), lebIter (p + j) f = lebIter p (Fn.headIntegralIter j f)
  | 0, _ => rfl
  | j+1, f => lebIter_headIntegralIter (p := p) j (Fn.headIntegral f)

theorem lebIter_sub (m : ℕ) (f g : S.Fn m) : lebIter m (f - g) = lebIter m f - lebIter m g :=
  map_sub (lebLinear (S := S) m) f g

/-! ### The indicator of `𝔬(0, γ)` in the last coordinate -/

variable (S) in
/-- `𝟙_{𝔬(0,γ)}` on `VF`. -/
def ballInd (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) : S.Fn 0 := indicator S (ballVF S γ hγ)

theorem ballInd_value (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (d : Fin (0+1) → VFType (M := M)) :
    (ballInd S γ hγ).value d = if γ.val < vval (d 0) then 1 else 0 := by
  by_cases h : γ.val < vval (d 0)
  · rw [if_pos h]; exact value_indicator_mem S _ d h
  · rw [if_neg h]; exact value_indicator_not_mem S _ d h

theorem ballInd_ooInv (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (h1 : γ.val < 1) :
    IsInvariant S OOset (ballInd S γ hγ) := by
  intro x x' e he _ h2 h h'
  rw [ballInd_value, ballInd_value]
  apply krcExt_ite_congr
  have h2' : x' 0 = x 0 - e := h2
  have he' : γ.val < vval e := lt_of_lt_of_le h1 ((mem_OOset_iff e).mp he)
  rw [h2']
  constructor
  · intro hx; exact lt_vval_sub hx he'
  · intro hx
    have := lt_vval_add hx he'
    rwa [sub_add_cancel] at this

theorem ballInd_mmInv (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (h1 : γ.val < 1) :
    IsInvariant S MMset (ballInd S γ hγ) :=
  LastInv.mono MMset_subset_OOset (ballInd_ooInv γ hγ h1)

theorem ballInd_mul_of_le {γ γ' : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) (hγ' : γ' ∈ S.base.gamma)
    (hle : γ ≤ γ') : ballInd S γ hγ * ballInd S γ' hγ' = ballInd S γ' hγ' := by
  apply Fn.ext
  intro d
  rw [Fn.value_mul, ballInd_value, ballInd_value]
  by_cases h' : γ'.val < vval (d 0)
  · have h : γ.val < vval (d 0) := lt_of_le_of_lt (show γ.val ≤ γ'.val from hle) h'
    rw [if_pos h, if_pos h', one_mul]
  · rw [if_neg h', mul_zero]

theorem lastBound_ballInd_mul (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) {k : ℕ} (G : S.Fn (k+1)) :
    LastBound γ ((ballInd S γ hγ).pull (projLast S k) * G) := fun x hx => by
  rw [Fn.value_mul, Fn.value_pull]
  have e : (ballInd S γ hγ).value ((projLast S k).toFun x) = 0 := by
    rw [ballInd_value]
    exact if_neg hx
  rw [e, map_zero, zero_mul]

theorem lastBound_ballInd_mul0 (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (L : S.Fn 0) :
    LastBound γ (ballInd S γ hγ * L) := fun x hx => by
  rw [Fn.value_mul, ballInd_value]
  have hx' : ¬ γ.val < vval (x 0) := hx
  rw [if_neg hx', zero_mul]

theorem ballL_mem {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) (h1 : γ.val < 1) {L : S.Fn 0}
    (hL : LastInv S MMset L) : ballInd S γ hγ * L ∈ fnbOmega S :=
  ⟨LastInv.mul (ballInd_mmInv γ hγ h1) hL, (lastBound_ballInd_mul0 γ hγ L).hasBoundedSupport⟩

theorem kccMk_eq_of_ooInv (f g : fnbOmega S) (h : LastInv S OOset ((f : S.Fn 0) - (g : S.Fn 0))) :
    kccMk S f = kccMk S g :=
  (kccMk_eq_iff S f g).mpr ⟨h, (f - g).2.2⟩

/-- Changing the radius `γ` of the cut-off does not change the class, when `L` is `𝒪`-invariant
outside the smaller ball. -/
theorem kcc_ball_change {L : S.Fn 0} (hL : LastInv S MMset L) {γ γ' : Values.Gamma (M := M)}
    (hγ : γ ∈ S.base.gamma) (hγ' : γ' ∈ S.base.gamma) (h1 : γ.val < 1) (h1' : γ'.val < 1) (hle : γ ≤ γ')
    (hout : LastInv S OOset ((1 - ballInd S γ' hγ') * L)) :
    kccMk S ⟨ballInd S γ hγ * L, ballL_mem hγ h1 hL⟩ = kccMk S ⟨ballInd S γ' hγ' * L, ballL_mem hγ' h1' hL⟩ := by
  apply kccMk_eq_of_ooInv
  have e : ballInd S γ hγ * L - ballInd S γ' hγ' * L = ballInd S γ hγ * ((1 - ballInd S γ' hγ') * L) := by
    have hm := ballInd_mul_of_le hγ hγ' hle
    calc ballInd S γ hγ * L - ballInd S γ' hγ' * L
        = ballInd S γ hγ * L - (ballInd S γ hγ * ballInd S γ' hγ') * L := by rw [hm]
      _ = _ := by ring
  show LastInv S OOset (ballInd S γ hγ * L - ballInd S γ' hγ' * L)
  rw [e]
  exact LastInv.mul (ballInd_ooInv γ hγ h1) hout

/-! ### Iterated integrals -/

/-- Transport of a function along an equality of arities. -/
def castFn {a b : ℕ} (h : a = b) (F : S.Fn a) : S.Fn b := h ▸ F

theorem lebIter_castFn {a b : ℕ} (h : a = b) (F : S.Fn a) : lebIter b (castFn h F) = lebIter a F := by
  subst h; rfl

theorem castFn_mem {a b : ℕ} (h : a + 1 = b + 1) (F : S.Fn (a+1)) {P : ∀ n : ℕ, S.Fn (n+1) → Prop}
    (hP : P a F) : P b (castFn h F) := by
  have h' : a = b := Nat.succ.inj h
  subst h'; exact hP

/-- **Iterated integrability on the last `k + 1` integrated coordinates, with bound `γ`**
(Definition before Proposition 3.11). -/
structure IterAdm {k j : ℕ} (F : S.Fn ((k+1)+j)) (γ : Values.Gamma (M := M)) : Prop where
  mem : γ ∈ S.base.gamma
  lt_one : γ.val < 1
  mmInv : LastInv S MMset F
  outside : LastInv S OOset ((1 - ballInd S γ mem).pull (projLast S k) * Fn.headIntegralIter j F)

/-- The integrable representative `(x, d) ↦ 𝟙_{𝔬(0,γ)}(d) leb_y F(y, x, d)` of `pr_E(f)`. -/
def prERep {k j : ℕ} (F : S.Fn ((k+1)+j)) {γ : Values.Gamma (M := M)} (h : IterAdm F γ) : S.Fn (k+1) :=
  (ballInd S γ h.mem).pull (projLast S k) * Fn.headIntegralIter j F

theorem prERep_mem {k j : ℕ} (F : S.Fn ((k+1)+j)) {γ : Values.Gamma (M := M)} (h : IterAdm F γ) :
    prERep F h ∈ intRepSubmodule S k :=
  ⟨LastInv.mul (LastInv.pullLast (ballInd_mmInv γ h.mem h.lt_one)) (LastInv.headIntegralIter j h.mmInv),
    γ, lastBound_ballInd_mul γ h.mem _⟩

/-- **`pr_E(f) ∈ ifn(VF^{k+1})`**, the inner integral as an integrable function. -/
def prE {k j : ℕ} (F : S.Fn ((k+1)+j)) {γ : Values.Gamma (M := M)} (h : IterAdm F γ) : Ifn S k :=
  Submodule.Quotient.mk ⟨prERep F h, prERep_mem F h⟩

theorem lebIter_prERep {k j : ℕ} (F : S.Fn ((k+1)+j)) {γ : Values.Gamma (M := M)} (h : IterAdm F γ) :
    lebIter (k+1) (prERep F h) = ballInd S γ h.mem * lebIter ((k+1)+j) F := by
  calc lebIter (k+1) (prERep F h)
      = lebIter (k+1) (Fn.headIntegralIter j F * (ballInd S γ h.mem).pull (projLast S k)) :=
        congrArg _ (mul_comm _ _)
    _ = lebIter (k+1) (Fn.headIntegralIter j F) * ballInd S γ h.mem := lebIter_mul_last _ _
    _ = lebIter ((k+1)+j) F * ballInd S γ h.mem := congrArg (· * _) (lebIter_headIntegralIter j F).symm
    _ = _ := mul_comm _ _

theorem outside_lebIter {k j : ℕ} {F : S.Fn ((k+1)+j)} {γ : Values.Gamma (M := M)} (h : IterAdm F γ) :
    LastInv S OOset ((1 - ballInd S γ h.mem) * lebIter ((k+1)+j) F) := by
  have e : lebIter (k+1) ((1 - ballInd S γ h.mem).pull (projLast S k) * Fn.headIntegralIter j F) =
      (1 - ballInd S γ h.mem) * lebIter ((k+1)+j) F := by
    calc lebIter (k+1) ((1 - ballInd S γ h.mem).pull (projLast S k) * Fn.headIntegralIter j F)
        = lebIter (k+1) (Fn.headIntegralIter j F * (1 - ballInd S γ h.mem).pull (projLast S k)) :=
          congrArg _ (mul_comm _ _)
      _ = lebIter (k+1) (Fn.headIntegralIter j F) * (1 - ballInd S γ h.mem) := lebIter_mul_last _ _
      _ = lebIter ((k+1)+j) F * (1 - ballInd S γ h.mem) := congrArg (· * _) (lebIter_headIntegralIter j F).symm
      _ = _ := mul_comm _ _
  rw [← e]
  exact LastInv.lebIter h.outside

/-- **The iterated integral** `∫_{x} ∫_{y} f(y, x) = [𝟙_{𝔬(0,γ)} leb(F)]`. -/
theorem integral_prE {k j : ℕ} (F : S.Fn ((k+1)+j)) {γ : Values.Gamma (M := M)} (h : IterAdm F γ) :
    integralIfn (S := S) k (prE F h) =
      kccMk S ⟨ballInd S γ h.mem * lebIter ((k+1)+j) F, ballL_mem h.mem h.lt_one (LastInv.lebIter h.mmInv)⟩ :=
  congrArg (kccMk S) (Subtype.ext (lebIter_prERep F h))

theorem min_gamma_mem {γ γ' : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) (hγ' : γ' ∈ S.base.gamma) :
    min γ γ' ∈ S.base.gamma := by
  rcases le_total γ γ' with h | h
  · rw [min_eq_left h]; exact hγ
  · rw [min_eq_right h]; exact hγ'

theorem min_gamma_lt {γ γ' : Values.Gamma (M := M)} (h1 : γ.val < 1) (h1' : γ'.val < 1) :
    (min γ γ').val < 1 := by
  rcases le_total γ γ' with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h1'

/-- **Proposition 3.11 (Fubini for integrable functions)**: if `F₂` and `F₁ ∘ σ`
(`σ` a permutation of the integrated coordinates) represent the same function, then the iterated
integrals of `F₁` (on its last `k₁ + 1` coordinates) and of `F₂` (on its last `k₂ + 1` coordinates)
agree. -/
theorem fubini_iterated {N k₁ j₁ k₂ j₂ : ℕ} (σ : Equiv.Perm (Fin (N+1)))
    (F₁ : S.Fn ((k₁+1)+j₁)) (F₂ : S.Fn ((k₂+1)+j₂)) (e₁ : (k₁+1)+j₁ = N+1) (e₂ : (k₂+1)+j₂ = N+1)
    (hrel : LastInv S OOset (castFn e₂ F₂ - (castFn e₁ F₁).pull (permPointMap S (liftPerm σ))))
    {γ₁ γ₂ : Values.Gamma (M := M)} (h₁ : IterAdm F₁ γ₁) (h₂ : IterAdm F₂ γ₂) :
    integralIfn (S := S) k₁ (prE F₁ h₁) = integralIfn (S := S) k₂ (prE F₂ h₂) := by
  rw [integral_prE, integral_prE]
  have hγ := min_gamma_mem h₁.mem h₂.mem
  have hγ1 := min_gamma_lt h₁.lt_one h₂.lt_one
  have hL₁ : LastInv S MMset (lebIter ((k₁+1)+j₁) F₁) := LastInv.lebIter h₁.mmInv
  have hL₂ : LastInv S MMset (lebIter ((k₂+1)+j₂) F₂) := LastInv.lebIter h₂.mmInv
  have L₁eq : lebIter ((k₁+1)+j₁) F₁ = lebIter (N+1) ((castFn e₁ F₁).pull (permPointMap S (liftPerm σ))) :=
    ((lebIter_pull_perm σ _).trans (lebIter_castFn e₁ F₁)).symm
  have L₂eq : lebIter ((k₂+1)+j₂) F₂ = lebIter (N+1) (castFn e₂ F₂) := (lebIter_castFn e₂ F₂).symm
  have hdiff : LastInv S OOset (lebIter ((k₂+1)+j₂) F₂ - lebIter ((k₁+1)+j₁) F₁) := by
    rw [L₁eq, L₂eq, ← lebIter_sub]
    exact LastInv.lebIter hrel
  calc kccMk S ⟨ballInd S γ₁ h₁.mem * lebIter ((k₁+1)+j₁) F₁, _⟩
      = kccMk S ⟨ballInd S (min γ₁ γ₂) hγ * lebIter ((k₁+1)+j₁) F₁, ballL_mem hγ hγ1 hL₁⟩ :=
        (kcc_ball_change hL₁ hγ h₁.mem hγ1 h₁.lt_one (min_le_left _ _) (outside_lebIter h₁)).symm
    _ = kccMk S ⟨ballInd S (min γ₁ γ₂) hγ * lebIter ((k₂+1)+j₂) F₂, ballL_mem hγ hγ1 hL₂⟩ := by
        apply kccMk_eq_of_ooInv
        show LastInv S OOset (ballInd S (min γ₁ γ₂) hγ * lebIter ((k₁+1)+j₁) F₁ -
          ballInd S (min γ₁ γ₂) hγ * lebIter ((k₂+1)+j₂) F₂)
        rw [← mul_sub, ← neg_sub, mul_neg]
        exact LastInv.neg (LastInv.mul (ballInd_ooInv _ hγ hγ1) hdiff)
    _ = _ := kcc_ball_change hL₂ hγ h₂.mem hγ1 h₂.lt_one (min_le_right _ _) (outside_lebIter h₂)

/-- **The iterated integral of an integrable function is its integral.** -/
theorem integral_prE_of_integrable {m k j : ℕ} (F : S.Fn ((k+1)+j)) (e : (k+1)+j = m+1)
    (hF : castFn e F ∈ intRepSubmodule S m) {γ : Values.Gamma (M := M)} (h : IterAdm F γ) :
    integralIfn (S := S) k (prE F h) = integralIfn (S := S) m (Submodule.Quotient.mk ⟨castFn e F, hF⟩) := by
  rw [integral_prE, integralIfn_mk]
  apply kccMk_eq_of_ooInv
  show LastInv S OOset (ballInd S γ h.mem * lebIter ((k+1)+j) F - lebIter (m+1) (castFn e F))
  rw [lebIter_castFn, show ballInd S γ h.mem * lebIter ((k+1)+j) F - lebIter ((k+1)+j) F =
    -((1 - ballInd S γ h.mem) * lebIter ((k+1)+j) F) by ring]
  exact LastInv.neg (outside_lebIter h)

end FourierSection3
