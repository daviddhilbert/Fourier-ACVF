import FourierSection3.ExceptionalCosets
import Section8.RVFibreGamma

/-!
# Codes of representatives

A homogeneous representative `F` of degree `k + 1` on `VFⁿ⁺¹` is a definable set
`U ⊆ VFⁿ⁺¹ × RVᵃ` with a volume form `ω`. Its **code** at `x` is the fibre over `x` of the density
graph `{(x, r, ω(x, r))}`, a subset of `RV^{a+1}` (`code`). The code is the value at `x` of one
function `VFⁿ⁺¹ → P(RV^{a+1})` whose graph is definable over `S` (`codeGraph`,
`codeGraph_definable`), in the format of *Special transformations*, Lemma 8.9
(`SpecialTransformations.Section8.lemma_8_9_gamma_base`): `rvFibre (codeGraph S F) = code S F`
(`rvFibre_codeGraph`).

**Equal codes give equal values** (`krcExt_krcValue_eq_of_code`): if the codes of `F` at `x` and
`y` coincide, then the values of `F` at `x` and `y` agree in `KRC(T)` for every base `T` containing
`S⟨x⟩` and `S⟨y⟩`. For a representative `P` (a signed list of terms) the code is the list of the
codes of its terms (`CodesEq`, `krcExt_value_eq_of_codesEq`). This is the coding of
representatives by definable functions into `P(RV^m)` used for the uniform local constancy of
`KCC`-valued functions (Lemma B, used for Theorem 4.6).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaPointCode gammaPointSort vfAt)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {n k : ℕ}

/-! ### The code of a term -/

/-- The density graph `{(x, r, ω(x, r))}` of a representative on `VFⁿ⁺¹`. -/
abbrev densGraph (F : S.Rep n k) : Set (Point (M := M) (n+1) (F.arity + 1)) :=
  (volumeDensityGraph F.family.form).carrier

/-- **The code of `F` at `x`**: the fibre over `x` of the density graph. -/
def code (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    Set (Fin (F.arity + 1) → CanonicalRV.RVSort M) :=
  {r | (x, r) ∈ densGraph S F}

/-- The graph of the code, as raw tuples `VFⁿ⁺¹ ⊕ RV^{a+1}`. -/
def codeGraph (F : S.Rep n k) : Set (Fin (n+1) ⊕ Fin (F.arity + 1) → M) :=
  {w | ∃ p ∈ densGraph S F, Sum.elim (vfValues p.1) (rvValues p.2) = w}

omit [M ⊨ Axioms.ACVF] in
theorem sumElim_values_inj {a b : ℕ} {x x' : Fin a → VFType (M := M)}
    {r r' : Fin b → CanonicalRV.RVSort M}
    (h : Sum.elim (vfValues x) (rvValues r) = Sum.elim (vfValues x') (rvValues r')) :
    x = x' ∧ r = r' :=
  ⟨funext fun i => Subtype.ext (congrFun h (Sum.inl i)),
    funext fun j => Subtype.ext (congrFun h (Sum.inr j))⟩

/-- **The code is the fibre of its graph.** -/
theorem rvFibre_codeGraph (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    SpecialTransformations.Section8.rvFibre (codeGraph S F) x = code S F x := by
  ext t
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨h1, h2⟩ := sumElim_values_inj he
    show (x, t) ∈ densGraph S F
    rw [← h1, ← h2]
    exact hp
  · intro h
    exact ⟨(x, t), h, rfl⟩

/-- **The graph of the code is definable over `S`**, in the format of Lemma 8.9 of *Special
transformations*. -/
theorem codeGraph_definable (F : S.Rep n k) :
    DefinableOverBase S.base (SpecialTransformations.Section8.MixedLocal.tupleSort (n+1) (F.arity + 1))
      {z | z ∘ (finSumFinEquiv : Fin (n+1) ⊕ Fin (F.arity + 1) ≃ Fin ((n+1) + (F.arity + 1))) ∈
        codeGraph S F} := by
  have h : DefinableOverBase S.base (gammaPointSort (n+1) (F.arity + 1))
      (gammaPointCode '' densGraph S F) := F.gamma.densityGraph
  have hs : SpecialTransformations.Section8.MixedLocal.tupleSort (n+1) (F.arity + 1) =
      gammaPointSort (n+1) (F.arity + 1) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [SpecialTransformations.Section8.MixedLocal.tupleSort, gammaPointSort]
    · simp [SpecialTransformations.Section8.MixedLocal.tupleSort, gammaPointSort]
  rw [hs]
  convert h using 1
  ext z
  constructor
  · rintro ⟨p, hp, he⟩
    refine ⟨p, hp, ?_⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have := congrFun he (Sum.inl j)
      simp only [Sum.elim_inl, Function.comp_apply, finSumFinEquiv_apply_left] at this
      simp only [gammaPointCode, Fin.append_left, vfAt]
      exact this
    · have := congrFun he (Sum.inr j)
      simp only [Sum.elim_inr, Function.comp_apply, finSumFinEquiv_apply_right] at this
      simp only [gammaPointCode, Fin.append_right]
      exact this
  · rintro ⟨p, hp, he⟩
    refine ⟨p, hp, ?_⟩
    funext i
    cases i with
    | inl j =>
      simp only [Sum.elim_inl, Function.comp_apply, finSumFinEquiv_apply_left, ← he]
      simp only [gammaPointCode, Fin.append_left, vfAt]
      rfl
    | inr j =>
      simp only [Sum.elim_inr, Function.comp_apply, finSumFinEquiv_apply_right, ← he]
      simp only [gammaPointCode, Fin.append_right]
      rfl

/-! ### Equal codes give equal values -/

variable {S}

theorem densGraph_of_dom (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M))
    (r : Fin F.arity → CanonicalRV.RVSort M) (h : (x, r) ∈ F.family.domain.carrier) :
    (x, Fin.append r (fun _ : Fin 1 => F.family.form.value ⟨(x, r), h⟩)) ∈ densGraph S F := by
  refine ⟨⟨(x, r), h⟩, ?_⟩
  have hm : (F.family.form.map ⟨(x, r), h⟩).val = fun _ : Fin 1 => F.family.form.value ⟨(x, r), h⟩ :=
    funext fun i => by fin_cases i; rfl
  change (x, Fin.append r (F.family.form.map ⟨(x, r), h⟩).val) = _
  rw [hm]

theorem dom_of_densGraph (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M))
    (r' : Fin (F.arity + 1) → CanonicalRV.RVSort M) (h : (x, r') ∈ densGraph S F) :
    ∃ (r : Fin F.arity → CanonicalRV.RVSort M) (hr : (x, r) ∈ F.family.domain.carrier),
      r' = Fin.append r (fun _ : Fin 1 => F.family.form.value ⟨(x, r), hr⟩) := by
  obtain ⟨⟨⟨x', r⟩, hr⟩, he⟩ := h
  have he' : (x', Fin.append r (F.family.form.map ⟨(x', r), hr⟩).val) = (x, r') := he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
  refine ⟨r, hr, congrArg (Fin.append r) (funext fun i => ?_)⟩
  fin_cases i
  rfl

/-- One inclusion of codes transports the fibre. -/
theorem fibre_transfer_code (F : S.Rep n k) (x y : Fin (n+1) → VFType (M := M))
    (hc : code S F x ⊆ code S F y)
    (r : Fin F.arity → CanonicalRV.RVSort M) (h : (x, r) ∈ F.family.domain.carrier) :
    ∃ h' : (y, r) ∈ F.family.domain.carrier,
      F.family.form.value ⟨(y, r), h'⟩ = F.family.form.value ⟨(x, r), h⟩ := by
  let r' := Fin.append r (fun _ : Fin 1 => F.family.form.value ⟨(x, r), h⟩)
  have hmem : r' ∈ code S F x := densGraph_of_dom F x r h
  have hd : (y, r') ∈ densGraph S F := hc hmem
  obtain ⟨r3, hr3, he3⟩ := dom_of_densGraph F y r' hd
  have hl : r3 = r := by
    funext i
    have h1 := congrFun he3 (Fin.castAdd 1 i)
    simp only [r', Fin.append_left] at h1
    exact h1.symm
  subst hl
  refine ⟨hr3, ?_⟩
  have h2 := congrFun he3 (Fin.natAdd F.arity 0)
  simp only [r', Fin.append_right] at h2
  exact h2.symm

/-- **Equal codes give equal fibres.** -/
theorem fibre_of_code_eq' (F : S.Rep n k) (x y : Fin (n+1) → VFType (M := M))
    (hc : code S F x = code S F y) :
    (∀ r, (x, r) ∈ F.family.domain.carrier ↔ (y, r) ∈ F.family.domain.carrier) ∧
    (∀ r (h : (x, r) ∈ F.family.domain.carrier) (h' : (y, r) ∈ F.family.domain.carrier),
      F.family.form.value ⟨(x, r), h⟩ = F.family.form.value ⟨(y, r), h'⟩) := by
  refine ⟨fun r => ⟨fun h => (fibre_transfer_code F x y hc.le r h).1,
    fun h => (fibre_transfer_code F y x hc.ge r h).1⟩, fun r h h' => ?_⟩
  obtain ⟨h'', he⟩ := fibre_transfer_code F x y hc.le r h
  exact he.symm

variable (S)

/-- **Equal codes give equal values**, after base change to any base containing `S⟨x⟩` and
`S⟨y⟩`. -/
theorem krcExt_krcValue_eq_of_code (F : S.Rep n k) (x y : Fin (n+1) → VFType (M := M))
    (hc : code S F x = code S F y) {T : Setting M}
    (hx : (S.extendVF x).Le T) (hy : (S.extendVF y).Le T) :
    krcExt hx (S.krcValue F x) = krcExt hy (S.krcValue F y) := by
  obtain ⟨hdom, hω⟩ := fibre_of_code_eq' F x y hc
  exact krcExt_krcValue_eq_of_fibre S F x y hx hy hdom hω

/-! ### Representatives -/

/-- **The codes of `P` at `x` and `y` coincide**: every term of `P` has the same code at `x` and
at `y`. -/
def CodesEq (P : S.FRep n) (x y : Fin (n+1) → VFType (M := M)) : Prop :=
  ∀ F ∈ P.pos ++ P.neg, code S F.2 x = code S F.2 y

variable {S}

theorem CodesEq.refl (P : S.FRep n) (x : Fin (n+1) → VFType (M := M)) : CodesEq S P x x :=
  fun _ _ => rfl

theorem CodesEq.symm {P : S.FRep n} {x y : Fin (n+1) → VFType (M := M)} (h : CodesEq S P x y) :
    CodesEq S P y x := fun F hF => (h F hF).symm

theorem CodesEq.trans {P : S.FRep n} {x y z : Fin (n+1) → VFType (M := M)} (h : CodesEq S P x y)
    (h' : CodesEq S P y z) : CodesEq S P x z := fun F hF => (h F hF).trans (h' F hF)

theorem krcExt_listValue_eq_of_code {T : Setting M} (x y : Fin (n+1) → VFType (M := M))
    (hx : (S.extendVF x).Le T) (hy : (S.extendVF y).Le T) :
    ∀ L : List (S.AnyRep n), (∀ F ∈ L, code S F.2 x = code S F.2 y) →
      krcExt hx (S.listValue L x) = krcExt hy (S.listValue L y)
  | [], _ => by
    simp only [listValue, List.map_nil, List.sum_nil, map_zero]
  | F :: L, h => by
    have ih := krcExt_listValue_eq_of_code x y hx hy L (fun G hG => h G (List.mem_cons_of_mem _ hG))
    have h0 := krcExt_krcValue_eq_of_code S F.2 x y (h F (List.mem_cons_self ..)) hx hy
    simp only [listValue, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [h0, ih]

/-- **Representatives with equal codes have equal values** after base change. -/
theorem krcExt_value_eq_of_codesEq (P : S.FRep n) (x y : Fin (n+1) → VFType (M := M))
    (hc : CodesEq S P x y) {T : Setting M} (hx : (S.extendVF x).Le T) (hy : (S.extendVF y).Le T) :
    krcExt hx (P.value x) = krcExt hy (P.value y) := by
  have hp := krcExt_listValue_eq_of_code x y hx hy P.pos
    (fun F hF => hc F (List.mem_append_left _ hF))
  have hn := krcExt_listValue_eq_of_code x y hx hy P.neg
    (fun F hF => hc F (List.mem_append_right _ hF))
  simp only [FRep.value, map_sub]
  rw [hp, hn]

/-- The values of the class of `P` at points with equal codes. -/
theorem krcExt_fn_value_eq_of_codesEq (P : S.FRep n) (x y : Fin (n+1) → VFType (M := M))
    (hc : CodesEq S P x y) {T : Setting M} (hx : (S.extendVF x).Le T) (hy : (S.extendVF y).Le T) :
    krcExt hx (Fn.value (⟦P⟧ : S.Fn n) x) = krcExt hy (Fn.value (⟦P⟧ : S.Fn n) y) :=
  krcExt_value_eq_of_codesEq P x y hc hx hy

end FourierSection3
