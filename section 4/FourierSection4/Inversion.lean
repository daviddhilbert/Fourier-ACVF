import FourierSection4.InversionBlocks

/-!
# The Fourier inversion formula (Theorem 4.6)

Over a setting `S` (in the paper `S⟨a⟩`) with `a ∈ VF(S)^{m+1}`: let `F` be an integrable
representative of `f` vanishing for `x ∉ 𝔬(0, α)`, suppose `f̂` has bounded support (`F̂` represents
`0` outside `𝔬(0, δ)`, `HatBounded`), and that `f` is constant on `𝔬(a, ρ)` (`ConstAt`) with
`ρ < -δ`. Then, assuming `𝐨_γ 𝐜_{-γ} = 1` (`BallProductHyp`),

  `f̂̂(-a) = f(a)` in `KCC`   (`fourier_inversion`).

Proof (on representatives). By `lebIter_twist_fourierCut`, `f̂̂(-a)` is represented by
`leb_x G(x, d)` with `G(x, d) = ∫_b 𝟙_{𝔬(0,δ)}(b) F(x, d - b · (x - a))`. Split `x` by
`N = 𝔠(a, -δ)`:
* on `N`, `b · (x - a) ∈ 𝔐`, so `G(x, d) = 𝐨_δ^{m+1} F(x, d)` exactly (`near_eq`);
* off `N`, some `v(xᵢ - aᵢ) < -δ`, and the translation `bᵢ ↦ bᵢ - e/(xᵢ - aᵢ)` (which preserves
  `𝔬(0, δ)`) compensates `d ↦ d - e`: `G(x, ·)` is `𝒪`-invariant (`far_ooInv`);
* `N ⊆ 𝔬(a, ρ)`, so `𝟙_N(x) F(x, d) ≡ 𝟙_N(x) F(a, d)`, and `∫ 𝟙_N = 𝐜_{-δ}^{m+1}`.
Hence `f̂̂(-a) ≡ (𝐨_δ 𝐜_{-δ})^{m+1} f(a) = f(a)`.

The hypothesis `ConstAt` is the constancy of `f` on `𝔬(a, ρ)` with respect to the centre `a`
(`f(y) = f(a)` in `KCC_{a, y}` for `y ∈ 𝔬(a, ρ)`), stated as the `𝒪`-invariance of
`𝟙_{𝔬(a,ρ)}(y) (F(y, d) - F(a, d))`. For `f` locally constant at `a` such a `ρ` exists; Lemma B
of Section 7 gives it at almost every `a`.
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

/-! ### Constancy at a point -/

/-- The terms of `(y, d) ↦ (a, d)`. -/
def constHeadTm {m : ℕ} (a : Fin (m+1) → VFType (M := M)) : Fin (m+1+1) → PTm M (m+1+1) :=
  Fin.lastCases (PTm.proj (Fin.last _)) (fun i => PTm.const (a i))

variable (S) in
/-- `(y, d) ↦ (a, d)`. -/
def constHeadPM {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real) :
    S.VFPointMap (m+1) (m+1) :=
  ptmPointMap S (constHeadTm a) (fun k => by
    cases k using Fin.lastCases with
    | last => rw [constHeadTm, Fin.lastCases_last]; exact trivial
    | cast i => rw [constHeadTm, Fin.lastCases_castSucc]; exact ha i)

theorem constHeadPM_castSucc {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin (m+1+1) → VFType (M := M)) (i : Fin (m+1)) : (constHeadPM S a ha).toFun z i.castSucc = a i := by
  show (constHeadTm a i.castSucc).eval z = _
  rw [constHeadTm, Fin.lastCases_castSucc]; rfl

theorem constHeadPM_last {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin (m+1+1) → VFType (M := M)) : (constHeadPM S a ha).toFun z (Fin.last _) = z (Fin.last _) := by
  show (constHeadTm a (Fin.last _)).eval z = _
  rw [constHeadTm, Fin.lastCases_last]; rfl

variable (S) in
/-- **`f` is constant on `𝔬(a, ρ)`** (with respect to the centre `a`): `𝟙_{𝔬(a,ρ)}(y)(F(y, d) - F(a, d))`
represents `0`. -/
def ConstAt {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (ρ : Values.Gamma (M := M)) (hρ : ρ ∈ S.base.gamma) (F : S.Fn (m+1)) : Prop :=
  LastInv S OOset ((indicator S (polydisc S a ha (fun _ => ρ) (fun _ => hρ))).pull (selInit S m) *
    (F - F.pull (constHeadPM S a ha)))

/-- `F(a, d)` as a function of `(y, d)` is `f(a)` pulled back along the last coordinate. -/
theorem pull_constHead {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (F : S.Fn (m+1)) : F.pull (constHeadPM S a ha) = (valueAt S a ha F).pull (projLast S m) := by
  refine (pull_pull_eq' F (prependPM S a ha) (projLast S m) (constHeadPM S a ha) (fun z => ?_)).symm
  funext k
  cases k using Fin.lastCases with
  | last => rw [prependPM_last, constHeadPM_last]; rfl
  | cast i => rw [prependPM_castSucc, constHeadPM_castSucc]

/-! ### Values of the pieces -/

theorem one_sub_pull_value {n k : ℕ} (g : S.Fn n) (θ : S.VFPointMap k n) (z : Fin (k+1) → VFType (M := M)) :
    ((1 - g).pull θ).value z = 1 - (g.pull θ).value z := by
  have e : (1 - g).pull θ = 1 - g.pull θ := by
    have h := Fn.pull_add θ (1 - g) g
    rw [sub_add_cancel, Fn.pull_one] at h
    exact eq_sub_of_add_eq h.symm
  rw [e]
  exact (value_sub' S _ _ z).trans (congrArg (· - _) (Fn.value_one z))

theorem invL2_value {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (F : S.Fn (m+1)) (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (invL2 S a ha δ hδ F).value z =
      krcExt ((psi2PM S a ha).le z) (F.value ((psi2PM S a ha).toFun z)) *
        (if InPoly δ ((selPointMap S (headBlock (m+1) m)).toFun z) then 1 else 0) :=
  (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (ballPoly_pull_value δ hδ _ z))

/-- The `x`-block of `(b, x, d)`. -/
abbrev selXB (m : ℕ) : Fin (m+1) → Fin ((m+1)+(m+1)+1) := shiftIdx (m+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1))

theorem selXB_apply {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (selPointMap S (selXB m)).toFun z i = z (idxB m i) := by
  show z (shiftIdx (m+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1)) i) = _
  congr 1; ext; simp [shiftIdx, idxB]; omega

theorem selHead_apply {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (selPointMap S (headBlock (m+1) m)).toFun z i = z (idxX m i) := by
  show z (headBlock (m+1) m i) = _
  congr 1

/-! ### The near part -/

/-- **On `N = 𝔠(a, -δ)` the phase disappears**: `L₂(b, x, d) 𝟙_N(x) = 𝟙_{𝔬(0,δ)}(b) F(x, d) 𝟙_N(x)`. -/
theorem near_eq {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) {F : S.Fn (m+1)} (hF : LastInv S MMset F) :
    invL2 S a ha δ hδ F * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m)) =
      (ballPoly S δ hδ).pull (selPointMap S (headBlock (m+1) m)) *
        (F * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m)).pull
          (selPointMap S (shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1)))) := by
  apply Fn.ext
  intro z
  let σT := selPointMap S (shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1)))
  have hT : ∀ k : Fin (m+1+1), σT.toFun z k = z ⟨k.val + (m+1), by omega⟩ := fun _ => rfl
  have hTX : ∀ i : Fin (m+1), (selInit S m).toFun (σT.toFun z) i = z (idxB m i) := fun i => by
    show σT.toFun z i.castSucc = _
    rw [hT]; congr 1; ext; simp [idxB]; omega
  have hTL : σT.toFun z (Fin.last (m+1)) = z (Fin.last _) := by
    rw [hT]; congr 1
  -- the values of the pieces
  have hN : ((closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m))).value z =
      if ∀ i, δ⁻¹.val ≤ vval (z (idxB m i) - a i) then 1 else 0 := by
    rw [closedAt_pull_value]; simp only [selXB_apply]
  have hTX' : (∀ i, δ⁻¹.val ≤ vval ((selInit S m).toFun (σT.toFun z) i - a i)) ↔
      (∀ i, δ⁻¹.val ≤ vval (z (idxB m i) - a i)) :=
    ⟨fun h i => by rw [← hTX i]; exact h i, fun h i => by rw [hTX i]; exact h i⟩
  have hK0 : ((F * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m)).pull σT).value z =
      krcExt (σT.le z) (F.value (σT.toFun z)) * (if ∀ i, δ⁻¹.val ≤ vval (z (idxB m i) - a i) then (1 : (S.extendVF z).KRC) else 0) :=
    (Fn.value_pull _ _ _).trans ((congrArg _ (Fn.value_mul _ _ _)).trans ((map_mul _ _ _).trans
      (congrArg (_ * ·) ((congrArg _ (closedAt_pull_value a ha _ _ (selInit S m) _)).trans
        ((krcExt_ite_one _ _).trans (if_congr hTX' rfl rfl))))))
  have hB : ((ballPoly S δ hδ).pull (selPointMap S (headBlock (m+1) m))).value z = (if InPoly δ ((selPointMap S (headBlock (m+1) m)).toFun z) then (1 : (S.extendVF z).KRC) else 0) :=
    ballPoly_pull_value δ hδ _ z
  have core : (krcExt ((psi2PM S a ha).le z) (F.value ((psi2PM S a ha).toFun z)) * (if InPoly δ ((selPointMap S (headBlock (m+1) m)).toFun z) then (1 : (S.extendVF z).KRC) else 0)) * (if ∀ i, δ⁻¹.val ≤ vval (z (idxB m i) - a i) then (1 : (S.extendVF z).KRC) else 0) =
      (if InPoly δ ((selPointMap S (headBlock (m+1) m)).toFun z) then (1 : (S.extendVF z).KRC) else 0) * (krcExt (σT.le z) (F.value (σT.toFun z)) * (if ∀ i, δ⁻¹.val ≤ vval (z (idxB m i) - a i) then (1 : (S.extendVF z).KRC) else 0)) := by
    by_cases hb : InPoly δ ((selPointMap S (headBlock (m+1) m)).toFun z)
    · by_cases hx : ∀ i, δ⁻¹.val ≤ vval (z (idxB m i) - a i)
      · have e1 : (if InPoly δ ((selPointMap S (headBlock (m+1) m)).toFun z) then (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos hb
        have e2 : (if ∀ i, δ⁻¹.val ≤ vval (z (idxB m i) - a i) then (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos hx
        simp only [e1, e2, mul_one, one_mul]
        -- the phase `e = b · (x - a)` lies in `𝔐`
        let e : VFType (M := M) := ∑ i, z (idxX m i) * (z (idxB m i) - a i)
        have he : e ∈ MMset := by
          refine (mem_MMset_iff _).mpr (lt_vval_sum (one_ne_zero_top (M := M)) _ (fun i => ?_))
          have hbi := hb i
          rw [selHead_apply, sub_zero] at hbi
          exact one_lt_vval_prod hbi (hx i)
        have h1 : ∀ i : Fin (m+1), (psi2PM S a ha).toFun z i.castSucc = (σT.toFun z) i.castSucc := fun i => by
          rw [psi2PM_castSucc, ← hTX i]; rfl
        have h2 : (psi2PM S a ha).toFun z (Fin.last (m+1)) = σT.toFun z (Fin.last (m+1)) - e := by
          rw [psi2PM_last', hTL]
        have hU : (S.extendVF (Fin.snoc (σT.toFun z) e)).Le (S.extendVF z) := by
          apply S.le_extendVF_of_mem
          intro k
          cases k using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact sum_mem_base _ _ (fun i => mul_mem_base _ (S.extendVF_contains z _)
              (sub_mem_base _ (S.extendVF_contains z _) ((S.le_extendVF z).real (ha i))))
          | cast k => rw [Fin.snoc_castSucc]; exact σT.mem z k
        have key := hF (σT.toFun z) ((psi2PM S a ha).toFun z) e he h1 h2
          (S.le_extendVF_of_mem _ _ (snoc_left_mem' _ e))
          (S.le_extendVF_of_mem _ _ (fun k => by
            cases k using Fin.lastCases with
            | last => rw [h2]; exact sub_mem_base _ (snoc_left_mem' _ e _) (snoc_right_mem' _ e)
            | cast k => rw [h1 k]; exact snoc_left_mem' _ e _))
        have k2 := congrArg (krcExt hU) key
        rw [krcExt_comp, krcExt_comp] at k2
        exact k2.symm
      · have e2 : (if ∀ i, δ⁻¹.val ≤ vval (z (idxB m i) - a i) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg hx
        simp only [e2, mul_zero]
    · have e1 : (if InPoly δ ((selPointMap S (headBlock (m+1) m)).toFun z) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg hb
      simp only [e1, mul_zero, zero_mul]
  calc (invL2 S a ha δ hδ F * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m))).value z
      = (invL2 S a ha δ hδ F).value z *
          ((closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m))).value z := Fn.value_mul _ _ _
    _ = (krcExt ((psi2PM S a ha).le z) (F.value ((psi2PM S a ha).toFun z)) * (if InPoly δ ((selPointMap S (headBlock (m+1) m)).toFun z) then (1 : (S.extendVF z).KRC) else 0)) * (if ∀ i, δ⁻¹.val ≤ vval (z (idxB m i) - a i) then (1 : (S.extendVF z).KRC) else 0) :=
        congrArg₂ (· * ·) (invL2_value a ha δ hδ F z) hN
    _ = (if InPoly δ ((selPointMap S (headBlock (m+1) m)).toFun z) then (1 : (S.extendVF z).KRC) else 0) * (krcExt (σT.le z) (F.value (σT.toFun z)) * (if ∀ i, δ⁻¹.val ≤ vval (z (idxB m i) - a i) then (1 : (S.extendVF z).KRC) else 0)) := core
    _ = ((ballPoly S δ hδ).pull (selPointMap S (headBlock (m+1) m))).value z *
          ((F * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m)).pull σT).value z :=
        congrArg₂ (· * ·) hB.symm hK0.symm
    _ = _ := (Fn.value_mul _ _ _).symm

/-- `krcExt` of a product of a value and two indicator factors. -/
theorem krcExt_prod3 {T U : Setting M} (h : T.Le U) (x : T.KRC) (P Q : Prop) [Decidable P] [Decidable Q] :
    krcExt h ((x * if P then 1 else 0) * (1 - if Q then 1 else 0)) =
      (krcExt h x * if P then 1 else 0) * (1 - if Q then 1 else 0) := by
  rw [map_mul, map_mul, map_sub, map_one, krcExt_ite_one, krcExt_ite_one]

/-! ### The far part -/

/-- **Off `N` the inner integral represents `0`**: a shift `d ↦ d - e` (`e ∈ 𝒪`) is compensated by the
translation `bᵢ₀ ↦ bᵢ₀ - e/(xᵢ₀ - aᵢ₀)`, where `v(xᵢ₀ - aᵢ₀) < -δ`. -/
theorem far_ooInv {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (F : S.Fn (m+1)) :
    LastInv S OOset (Fn.headIntegralIter (m+1) (invL2 S a ha δ hδ F *
      (1 - closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m)))) := by
  refine LastInv.headIntegralIter_of_shift (P := m+1) (j := m) _ ?_
  intro t t' e he h1 h2
  -- values of the integrand at `(z, t)`
  have hval : ∀ (z : Fin (m+1) → VFType (M := M)) (u : Fin (m+1+1) → VFType (M := M)),
      (invL2 S a ha δ hδ F * (1 - closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m))).value
          (appendPt (appendArity (m+1) m) z u) =
        (krcExt ((psi2PM S a ha).le _) (F.value ((psi2PM S a ha).toFun (appendPt (appendArity (m+1) m) z u))) *
          (if InPoly δ z then 1 else 0)) *
          (1 - if ∀ i, δ⁻¹.val ≤ vval (u i.castSucc - a i) then 1 else 0) := by
    intro z u
    have hH : (selPointMap S (headBlock (m+1) m)).toFun (appendPt (appendArity (m+1) m) z u) = z := by
      funext i; rw [selHead_apply, appendPt_idxX]
    have hX : ∀ i, (selPointMap S (selXB m)).toFun (appendPt (appendArity (m+1) m) z u) i - a i = u i.castSucc - a i :=
      fun i => by rw [selXB_apply, appendPt_idxB]
    refine (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) ((invL2_value a ha δ hδ F _).trans ?_) ?_)
    · exact congrArg (_ * ·) (if_congr (iff_of_eq (congrArg (InPoly δ) hH)) rfl rfl)
    · exact (one_sub_pull_value _ _ _).trans (congrArg (1 - ·) ((closedAt_pull_value a ha _ _ _ _).trans
        (if_congr (forall_congr' fun i => by rw [hX i]) rfl rfl)))
  have hxt : ∀ i : Fin (m+1), t' i.castSucc = t i.castSucc := h1
  by_cases hN : ∀ i, δ⁻¹.val ≤ vval (t i.castSucc - a i)
  · refine ⟨fun _ => 0, fun _ => zero_mem_base _, fun z h h' => ?_⟩
    have hN' : ∀ i, δ⁻¹.val ≤ vval (t' i.castSucc - a i) := fun i => by rw [hxt]; exact hN i
    have e1 : (if ∀ i, δ⁻¹.val ≤ vval (t i.castSucc - a i) then
        (1 : (S.extendVF (appendPt (appendArity (m+1) m) z t)).KRC) else 0) = 1 := if_pos hN
    have e2 : (if ∀ i, δ⁻¹.val ≤ vval (t' i.castSucc - a i) then
        (1 : (S.extendVF (appendPt (appendArity (m+1) m) (subVec z (fun _ => 0)) t')).KRC) else 0) = 1 := if_pos hN'
    refine (congrArg (krcExt h) ((hval z t).trans ((congrArg (_ * ·) ((congrArg (1 - ·) e1).trans (sub_self 1))).trans
      (mul_zero _)))).trans ((map_zero _).trans (Eq.symm ((congrArg (krcExt h') ((hval _ t').trans
      ((congrArg (_ * ·) ((congrArg (1 - ·) e2).trans (sub_self 1))).trans (mul_zero _)))).trans (map_zero _))))
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hN
    have hlt : vval (t i₀.castSucc - a i₀) < δ⁻¹.val := lt_of_not_ge hi₀
    have hu0 : t i₀.castSucc - a i₀ ≠ 0 := by
      intro h0
      rw [h0, vval_zero] at hlt
      exact (not_lt.mpr (le_vval_zero _)) (by rw [← vval_zero (M := M)] at hlt; exact hlt)
    let c : Fin (m+1) → VFType (M := M) := fun j => if j = i₀ then e * (t i₀.castSucc - a i₀)⁻¹ else 0
    have hU : ∀ j, (t j).val ∈ (S.extendVF (Fin.snoc t e)).base.real := snoc_left_mem' t e
    have hc : ∀ j, (c j).val ∈ (S.extendVF (Fin.snoc t e)).base.real := fun j => by
      show (if j = i₀ then e * (t i₀.castSucc - a i₀)⁻¹ else 0).val ∈ _
      split_ifs
      · exact mul_mem_base _ (snoc_right_mem' t e) (inv_mem_base _ (sub_mem_base _ (hU _)
          ((S.le_extendVF _).real (ha i₀))))
      · exact zero_mem_base _
    -- `v(cⱼ) > δ`
    have hcδ : ∀ j, δ.val < vval (c j) := fun j => by
      show δ.val < vval (if j = i₀ then e * (t i₀.castSucc - a i₀)⁻¹ else 0)
      split_ifs
      · rw [vval_mul, vval_inv]
        refine lt_of_lt_of_le (lt_vval_inv hlt) ?_
        have := mul_le_mul_left ((mem_OOset_iff e).mp he) (vval (t i₀.castSucc - a i₀))⁻¹
        rwa [one_mul] at this
      · rw [vval_zero]; exact SpecialTransformations.Section9.value_lt_infinity (gamma_val_ne_zero δ)
    have hce : ∑ j, c j * (t j.castSucc - a j) = e := by
      rw [Finset.sum_eq_single i₀ (fun j _ hj => by simp [c, hj]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [c, if_pos rfl]
      field_simp
    refine ⟨c, hc, fun z h h' => ?_⟩
    refine (congrArg (krcExt h) (hval z t)).trans (Eq.trans ?_ (congrArg (krcExt h') (hval _ t')).symm)
    refine (krcExt_prod3 _ _ _ _).trans (Eq.trans ?_ (krcExt_prod3 _ _ _ _).symm)
    have hpt : (psi2PM S a ha).toFun (appendPt (appendArity (m+1) m) z t) =
        (psi2PM S a ha).toFun (appendPt (appendArity (m+1) m) (subVec z c) t') := by
      funext k
      cases k using Fin.lastCases with
      | last =>
        rw [psi2PM_last', psi2PM_last', appendPt_last, appendPt_last, h2]
        simp only [appendPt_idxX, appendPt_idxB, hxt, subVec, sub_mul, Finset.sum_sub_distrib, hce]
        ring
      | cast k => rw [psi2PM_castSucc, psi2PM_castSucc, appendPt_idxB, appendPt_idxB, hxt]
    have hball : InPoly δ z ↔ InPoly δ (subVec z c) := by
      constructor
      · intro hz j
        have := hz j; rw [sub_zero] at this ⊢
        exact lt_vval_sub this (hcδ j)
      · intro hz j
        have := hz j; rw [sub_zero] at this ⊢
        have e' : z j = subVec z c j + c j := by simp [subVec]
        rw [e']; exact lt_vval_add this (hcδ j)
    have hNt : (∀ i, δ⁻¹.val ≤ vval (t i.castSucc - a i)) ↔ (∀ i, δ⁻¹.val ≤ vval (t' i.castSucc - a i)) := by
      simp only [hxt]
    exact congrArg₂ (· * ·)
      (congrArg₂ (· * ·) ((krcExt_comp _ _ _).trans ((krcExt_value_congr S F hpt _ _).trans (krcExt_comp _ _ _).symm))
        (if_congr hball rfl rfl))
      (congrArg (1 - ·) (if_congr hNt rfl rfl))

/-! ### Theorem 4.6 -/

theorem pull_selId {n : ℕ} (K : S.Fn n) : K.pull (selPointMap S (id : Fin (n+1) → Fin (n+1))) = K :=
  Fn.ext fun t => (Fn.value_pull _ K t).trans (krcExt_refl (S.extendVF t) _ _)

/-- The constancy hypothesis restricted to `N = 𝔠(a, -δ) ⊆ 𝔬(a, ρ)`. -/
theorem constAt_near {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (ρ : Values.Gamma (M := M)) (hρ : ρ ∈ S.base.gamma)
    (hρδ : ρ < δ⁻¹) {F : S.Fn (m+1)} (hc : ConstAt S a ha ρ hρ F) :
    LastInv S OOset ((F - F.pull (constHeadPM S a ha)) *
      (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m)) := by
  have e : (F - F.pull (constHeadPM S a ha)) * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m) =
      ((indicator S (polydisc S a ha (fun _ => ρ) (fun _ => hρ))).pull (selInit S m) *
        (F - F.pull (constHeadPM S a ha))) * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m) := by
    apply Fn.ext
    intro z
    have hC := closedAt_pull_value a ha δ⁻¹ (S.gamma_inv_mem hδ) (selInit S m) z
    have hI := value_pull_ind (selInit S m) (polydisc S a ha (fun _ => ρ) (fun _ => hρ)) z
    rw [Fn.value_mul, Fn.value_mul, Fn.value_mul, hC, hI]
    by_cases hx : ∀ i, δ⁻¹.val ≤ vval ((selInit S m).toFun z i - a i)
    · have hmem : (selInit S m).toFun z ∈ (polydisc S a ha (fun _ => ρ) (fun _ => hρ)).carrier :=
        fun i => lt_of_lt_of_le (show ρ.val < δ⁻¹.val from hρδ) (hx i)
      have e1 : (if (selInit S m).toFun z ∈ (polydisc S a ha (fun _ => ρ) (fun _ => hρ)).carrier then
          (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos hmem
      rw [e1, one_mul]
    · have e2 : (if ∀ i, δ⁻¹.val ≤ vval ((selInit S m).toFun z i - a i) then (1 : (S.extendVF z).KRC) else 0) = 0 :=
        if_neg hx
      rw [e2, mul_zero, mul_zero]
  rw [e]
  exact LastInv.mul hc (LastInv.pull_ignoreLast _ selInit_ignoreLast _)

/-- **The double transform on representatives**:
`f̂̂(-a) = 𝐨_δ^{m+1} ∫_N F(x, ·) + (𝒪-invariant)`, with `N = 𝔠(a, -δ)`. -/
theorem lebIter_double {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) {F : S.Fn (m+1)} (hF : LastInv S MMset F) :
    lebIter (m+1) (twistRep S (fun i => -a i) (neg_mem_base' ha) (fourierCut S δ hδ F)) =
      S.oBall hδ ^ (m+1) • lebIter (m+1) (F * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m)) +
        lebIter (m+1) (Fn.headIntegralIter (m+1) (invL2 S a ha δ hδ F *
          (1 - closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m)))) := by
  have split : invL2 S a ha δ hδ F =
      invL2 S a ha δ hδ F * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m)) +
        invL2 S a ha δ hδ F * (1 - closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m)) := by
    rw [← mul_add, ← Fn.pull_add, add_sub_cancel, Fn.pull_one, mul_one]
  have hnear : Fn.headIntegralIter (m+1)
      (invL2 S a ha δ hδ F * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m))) =
      S.oBall hδ ^ (m+1) • (F * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m)) := by
    rw [near_eq a ha δ hδ hF, headIntegralIter_mul_sel, headIntegralIter_pull_head, pull_selId,
      integral_ballPoly, smul_mul_assoc, one_mul]
  rw [lebIter_twist_fourierCut a ha δ hδ F]
  conv_lhs => rw [split]
  rw [Fn.headIntegralIter_add, hnear, lebIter_add, lebIter_smul]

/-- **Theorem 4.6 (Fourier inversion), at a definable point.** If `f` is constant on `𝔬(a, ρ)` and
`ρ < -δ`, then the transform of the cut-off transform `𝟙_{𝔬(0,δ)} f̂`, at `-a`, is `f(a)`.
Conditional on `𝐨_γ 𝐜_{-γ} = 1` (`BallProductHyp`). -/
theorem fourier_inversion_cut (hR : BallProductHyp M) {m : ℕ} (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ S.base.real) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma)
    (ρ : Values.Gamma (M := M)) (hρ : ρ ∈ S.base.gamma) (hρδ : ρ < δ⁻¹) (hc : ConstAt S a ha ρ hρ F) :
    fourierAt (fun i => -a i) (neg_mem_base' ha) (fourierCut_mem hF hFX δ hδ) (xBound_innerRep δ hδ (fourierRep S F)) =
      valueKCC a ha hF := by
  have hFinv : LastInv S MMset F := hF.1
  have hprod : lebIter (m+1) ((closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m) *
      (valueAt S a ha F).pull (projLast S m)) = S.cBall (S.gamma_inv_mem hδ) ^ (m+1) • valueAt S a ha F := by
    rw [← integral_closedAt a ha δ⁻¹ (S.gamma_inv_mem hδ), ← lebIter_prod m _ (valueAt S a ha F)]
    congr 2
  have hK0 : F * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m) =
      (F - F.pull (constHeadPM S a ha)) * (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m) +
        (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m) * (valueAt S a ha F).pull (projLast S m) := by
    rw [← pull_constHead]; ring
  have hunit : S.oBall hδ ^ (m+1) * S.cBall (S.gamma_inv_mem hδ) ^ (m+1) = 1 := by
    rw [← mul_pow, hR S δ hδ (S.gamma_inv_mem hδ), one_pow]
  have hdiff : lebIter (m+1) (twistRep S (fun i => -a i) (neg_mem_base' ha) (fourierCut S δ hδ F)) -
      valueAt S a ha F =
      S.oBall hδ ^ (m+1) • lebIter (m+1) ((F - F.pull (constHeadPM S a ha)) *
          (closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selInit S m)) +
        lebIter (m+1) (Fn.headIntegralIter (m+1) (invL2 S a ha δ hδ F *
          (1 - closedAt S a ha δ⁻¹ (S.gamma_inv_mem hδ)).pull (selPointMap S (selXB m)))) := by
    rw [lebIter_double a ha δ hδ hFinv, hK0, lebIter_add, hprod, smul_add, smul_smul, hunit, one_smul]
    abel
  unfold fourierAt valueKCC
  rw [kccMk_eq_iff]
  refine ⟨?_, Submodule.sub_mem _ (fourierAtRep _ _ _ _).2.2 (valueAt_mem a ha hF).2⟩
  show LastInv S OOset (lebIter (m+1) (twistRep S (fun i => -a i) (neg_mem_base' ha) (fourierCut S δ hδ F)) -
    valueAt S a ha F)
  rw [hdiff]
  exact LastInv.add ((constAt_near a ha δ hδ ρ hρ hρδ hc).lebIter.smul _) (far_ooInv a ha δ hδ F).lebIter

/-- **Theorem 4.6 (Fourier inversion), at a definable point**, for any integrable representative `H`
of `f̂` with bounded support: if `f̂` has bounded support (`F̂` represents `0` outside `𝔬(0, δ)`),
`H` represents `f̂`, `f` is constant on `𝔬(a, ρ)` and `ρ < -δ`, then `f̂̂(-a) = f(a)`.
Conditional on `𝐨_γ 𝐜_{-γ} = 1` (`BallProductHyp`). -/
theorem fourier_inversion (hR : BallProductHyp M) {m : ℕ} (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ S.base.real) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma)
    (hhat : HatBounded δ hδ F) {H : S.Fn (m+1)} (hH : H ∈ intRepSubmodule S m) {β : Values.Gamma (M := M)}
    (hHX : XBound S β H) (hHF : LastInv S OOset (fourierRep S F - H))
    (ρ : Values.Gamma (M := M)) (hρ : ρ ∈ S.base.gamma) (hρδ : ρ < δ⁻¹) (hc : ConstAt S a ha ρ hρ F) :
    fourierAt (fun i => -a i) (neg_mem_base' ha) hH hHX = valueKCC a ha hF := by
  rw [← fourier_inversion_cut hR a ha hF hFX δ hδ ρ hρ hρδ hc]
  refine fourierAt_congr _ _ hH (fourierCut_mem hF hFX δ hδ) hHX (xBound_innerRep δ hδ (fourierRep S F)) ?_
  have e : H - fourierCut S δ hδ F = (fourierRep S F - fourierCut S δ hδ F) - (fourierRep S F - H) := by abel
  rw [e]
  exact (fourierRep_sub_fourierCut hhat).sub hHF

end FourierSection4
