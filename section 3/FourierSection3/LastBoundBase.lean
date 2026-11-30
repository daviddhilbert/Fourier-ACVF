import FourierSection3.DefinableRadius
import FourierSection3.CodeEquality

/-!
# Supports in the last coordinate: a radius of the base

**Theorem** (`exists_lastBound_base`). If `F ∈ fn(VF^{k+1}, KRC)` vanishes at every point whose last
coordinate has value `≤ γ`, for some `γ ∈ Γ`, then it vanishes at every point whose last coordinate
has value `≤ δ`, for some `δ ∈ Γ(S)`.

Proof, as for the bounded supports of Section 2. The zero set of `F` is a union of sets definable over
`S` (`fn_value_eq_iff_valid`); the points with last coordinate of value `≤ γ` form a set definable
over `S` and a code of `γ`, so finitely many of them cover it (`gamma_finite_witnesses`); let `D` be
their union. The set `T` of the `δ ∈ Γ` such that every point with last coordinate of value `< δ` lies in
`D` is definable over `S`, contains `γ` and is closed downwards. Either `T = Γ`, or by o-minimality
(`gamma_canonical_endpoint_exists`) `T` has a greatest element `c`, definable over `S`
(`greatestCodes_definable_base`), hence in `Γ(S)`; then `δ = c - γ_S` works for a positive
`γ_S ∈ Γ(S)`.

With this, an integrable representative (`intRepSubmodule`) vanishes outside `VF^{m+1} × 𝔬(0, δ)` with
`δ ∈ Γ(S)` (`exists_lastBound_base_of_mem`), so its last coordinate stays in the closed bounded set
`𝔠(0, δ)` definable over `S`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open SpecialTransformations.Section5 (RawFun rawProj rvCode rvCode_eq rvCode_definable)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {k : ℕ}

/-! ### Two sets of codes -/

theorem vval_lt_iff_not_iLe (t : M) (ht : NonzeroRV t) (y : VFType (M := M)) :
    vval y < (cval t ht).val ↔ ¬ iLe t (CanonicalRV.encodedRv y).val := by
  rw [← Values.vrv_le_iff ⟨t, ht.1⟩ (CanonicalRV.encodedRv y), not_le]
  rfl

/-- The pairs of codes `(u, t)` with `u ≤ t`. -/
theorem lePair_definable (B : Base (M := M)) :
    DefinableOverBase B (fun _ : Fin 2 => SortTag.rv) {z : Fin 2 → M | (∀ i, iRV (z i)) ∧ iLe (z 0) (z 1)} := by
  have hNL := real_definableOverBase B _ _ (not_le_pair_definable B.real)
  have hU : DefinableOverBase B (fun _ : Fin 2 => SortTag.rv) (sortedUniverse fun _ => .rv) :=
    real_definableOverBase B _ _ (sortedUniverse_definable B.real _)
  convert hU.sdiff hNL using 1
  ext z
  constructor
  · rintro ⟨hz, hle⟩
    exact ⟨hz, fun h => h.2 hle⟩
  · rintro ⟨hz, hn⟩
    exact ⟨hz, by by_contra h; exact hn ⟨hz, h⟩⟩

/-- The sorts of `(t, z)` with `t ∈ RV` and `z ∈ VF^{k+1}`. -/
abbrev sortTZ (k : ℕ) : Fin (1 + (k+1)) → SortTag :=
  Fin.append (fun _ : Fin 1 => SortTag.rv) (fun _ : Fin (k+1) => SortTag.vf)

/-- `(t, z)` with `v(z_last) ≤ vrv(t)`. -/
def loRaw (k : ℕ) : Set (Fin (1 + (k+1)) → M) :=
  {w | ![rvCode (w (Fin.natAdd 1 (Fin.last k))), w (Fin.castAdd (k+1) 0)] ∈
      {z : Fin 2 → M | (∀ i, iRV (z i)) ∧ iLe (z 0) (z 1)} ∧ w ∈ sortedUniverse (sortTZ k)}

theorem loRaw_definable (B : Base (M := M)) : DefinableOverBase B (sortTZ k) (loRaw (M := M) k) :=
  DefinableOverBase.preimage_real_map (lePair_definable B) (sortTZ k)
    (fun w => ![rvCode (w (Fin.natAdd 1 (Fin.last k))), w (Fin.castAdd (k+1) 0)])
    (fun j => by
      fin_cases j
      · exact rvCode_definable B.real _
      · exact rawProj B.real _)

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_one_left {α : Type} (t : α) (z : Fin (k+1) → α) :
    (Fin.append ![t] z : Fin (1 + (k+1)) → α) (Fin.castAdd (k+1) 0) = t := by
  rw [Fin.append_left]; rfl

theorem mem_fibre_loRaw (t : M) (ht : NonzeroRV t) (x : Fin (k+1) → VFType (M := M)) :
    vfValues x ∈ fibreAt (loRaw k) ![t] ↔ ¬ (cval t ht).val < vval (x (Fin.last k)) := by
  rw [lt_vval_iff_not_iLe t ht, not_not]
  show (_ ∈ _ ∧ _) ↔ _
  rw [Fin.append_right, append_one_left]
  have hc : rvCode (vfValues x (Fin.last k)) = (CanonicalRV.encodedRv (x (Fin.last k))).val :=
    (rvCode_eq _ (x (Fin.last k)).property).trans rfl
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hc] using h
  · intro h
    refine ⟨⟨fun i => ?_, ?_⟩, fun j => ?_⟩
    · fin_cases i
      · show iRV (rvCode (vfValues x (Fin.last k)))
        rw [hc]; exact (CanonicalRV.encodedRv _).property
      · exact ht.1
    · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hc] using h
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [sortTZ, Fin.append_left]; fin_cases i; exact ht.1
      · simp only [sortTZ, Fin.append_right]; exact (x i).property

/-- The codes `t` such that every point whose last coordinate has value `< vrv(t)` lies in `D`. -/
def ttSet (D : Set (Fin (k+1) → M)) : Set (Fin 1 → M) :=
  {s | NonzeroRV (s 0) ∧ ∀ z : Fin (k+1) → M, z ∈ sortedUniverse (fun _ => SortTag.vf) →
    ¬ iLe (s 0) (rvCode (z (Fin.last k))) → z ∈ D}

theorem ttSet_definable (D : Set (Fin (k+1) → M)) (hD : DefinableOverBase S.base (fun _ => .vf) D) :
    DefinableOverBase S.base (fun _ => .rv) (ttSet D) := by
  let s := sortTZ k
  have hNL := real_definableOverBase S.base _ _ (not_le_pair_definable S.base.real)
  have hN : DefinableOverBase S.base s {w | ![w (Fin.castAdd (k+1) 0), rvCode (w (Fin.natAdd 1 (Fin.last k)))] ∈
      {z : Fin 2 → M | (∀ i, iRV (z i)) ∧ ¬ iLe (z 0) (z 1)} ∧ w ∈ sortedUniverse s} :=
    DefinableOverBase.preimage_real_map hNL s _ (fun j => by
      fin_cases j
      · exact rawProj S.base.real _
      · exact rvCode_definable S.base.real _)
  have hDp := hD.preimage_real s (Fin.natAdd 1)
  have hU : DefinableOverBase S.base s (sortedUniverse s) :=
    real_definableOverBase S.base s _ (sortedUniverse_definable S.base.real s)
  have h := forall_block (hU.sdiff (hN.sdiff hDp))
  have hNZ : DefinableAtBase S.base .rv {x | NonzeroRV x} :=
    real_definableAtBase S.base .rv _ (nonzero_rv_sorted_definable S.base.real)
  convert hNZ.inter h using 1
  ext s0
  have hs0 : ∀ z : Fin (k+1) → M, (Fin.append s0 z : Fin (1 + (k+1)) → M) (Fin.castAdd (k+1) 0) = s0 0 :=
    fun z => by rw [Fin.append_left]
  constructor
  · rintro ⟨h0, hall⟩
    refine ⟨h0, fun i => by fin_cases i; exact h0.1, fun z hz => ⟨fun j => ?_, ?_⟩⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [s, sortTZ, Fin.append_left]; fin_cases i; exact h0.1
      · simp only [s, sortTZ, Fin.append_right]; exact hz i
    · rintro ⟨⟨⟨-, hn⟩, -⟩, hnD⟩
      rw [hs0, Fin.append_right] at hn
      apply hnD
      refine ⟨?_, fun j => ?_⟩
      · have : Fin.append s0 z ∘ Fin.natAdd 1 = z := by funext i; simp only [Function.comp_apply, Fin.append_right]
        rw [this]
        exact hall z hz hn
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp only [s, sortTZ, Fin.append_left]; fin_cases i; exact h0.1
        · simp only [s, sortTZ, Fin.append_right]; exact hz i
  · rintro ⟨h0, -, hall⟩
    refine ⟨h0, fun z hz hn => ?_⟩
    obtain ⟨hs, hnot⟩ := hall z hz
    by_contra hzD
    apply hnot
    refine ⟨⟨⟨fun i => ?_, ?_⟩, hs⟩, fun h => hzD ?_⟩
    · fin_cases i
      · show iRV (Fin.append s0 z (Fin.castAdd (k+1) 0))
        rw [hs0]; exact h0.1
      · show iRV (rvCode (Fin.append s0 z (Fin.natAdd 1 (Fin.last k))))
        rw [Fin.append_right, rvCode_eq _ (hz _)]
        exact (CanonicalRV.encodedRv ⟨z (Fin.last k), hz _⟩).property
    · show ¬ iLe (Fin.append s0 z (Fin.castAdd (k+1) 0)) (rvCode (Fin.append s0 z (Fin.natAdd 1 (Fin.last k))))
      rw [hs0, Fin.append_right]; exact hn
    · have := h.1
      have he : Fin.append s0 z ∘ Fin.natAdd 1 = z := by funext i; simp only [Function.comp_apply, Fin.append_right]
      rwa [he] at this

/-! ### The theorem -/

variable {S}

/-- **A support bound in the last coordinate can be taken in `Γ(S)`.** -/
theorem exists_lastBound_base (F : S.Fn k) (γ : Values.Gamma (M := M)) (hF : LastBound γ F) :
    ∃ δ ∈ S.base.gamma, LastBound δ F := by
  obtain ⟨I, valid, hvd, hiff⟩ := fn_value_eq_iff_valid F 0
  have hzero : ∀ x, (∃ i, vfValues x ∈ valid i) → F.value x = 0 := fun x h =>
    ((hiff x).mpr h).trans (Fn.value_zero x)
  -- cover the points with last coordinate of value `≤ γ`
  obtain ⟨tγ, htγ, hvγ⟩ := exists_cval γ
  let B : Base (M := M) := ⟨S.base.real ∪ Set.range ![tγ], S.base.gamma⟩
  let A := fibreAt (loRaw k) ![tγ]
  have hA : DefinableOverBase B (fun _ => .vf) A :=
    fibreAt_definable (loRaw_definable S.base) ![tγ] (fun i => by fin_cases i; exact htγ.1)
  have hsmall : Cardinal.mk B.real < S.C.κ :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt S.C.uncountable.le S.C.small (S.finite_small _))
  have hAvf : ∀ z ∈ A, ∀ i, iVF (z i) := fun z hz i => hA.proper z hz i
  have hcover : ∀ z ∈ A, ∃ i, z ∈ valid i := by
    intro z hz
    let x : Fin (k+1) → VFType (M := M) := fun i => ⟨z i, hAvf z hz i⟩
    have hx : vfValues x = z := rfl
    have hle := (mem_fibre_loRaw tγ htγ x).mp (hx ▸ hz)
    rw [hvγ] at hle
    have h0 := hF x hle
    exact (hiff x).mp (h0.trans (Fn.value_zero x).symm)
  obtain ⟨J, hJ⟩ := gamma_finite_witnesses S.C.uncountable.le S.C.saturated hsmall S.hΞ
    (fun _ => .vf) A hA valid (fun i => (hvd i).mono Set.subset_union_left (subset_refl _)) hcover
  let D := ⋃ i ∈ J, valid i
  have hD : DefinableOverBase S.base (fun _ => .vf) D := DefinableOverBase.finite_iUnion J valid (fun i _ => hvd i)
  have hDzero : ∀ x : Fin (k+1) → VFType (M := M), vfValues x ∈ D → F.value x = 0 := fun x hx => by
    obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.mp hx
    exact hzero x ⟨i, hi⟩
  -- the radii `δ` with `{v(z_last) < δ} ⊆ D`
  let T : Set (Values.Gamma (M := M)) :=
    {δ | ∀ x : Fin (k+1) → VFType (M := M), vval (x (Fin.last k)) < δ.val → vfValues x ∈ D}
  have hTpull : ∀ (t : M) (ht : NonzeroRV t), (![t] ∈ ttSet D ↔ cval t ht ∈ T) := by
    intro t ht
    constructor
    · rintro ⟨-, hall⟩ x hx
      apply hall _ (fun i => (x i).property)
      change ¬ iLe t (rvCode (x (Fin.last k)).val)
      rw [rvCode_eq _ (x (Fin.last k)).property]
      exact (vval_lt_iff_not_iLe t ht (x (Fin.last k))).mp hx
    · intro h
      refine ⟨ht, fun z hz hn => ?_⟩
      let x : Fin (k+1) → VFType (M := M) := fun i => ⟨z i, hz i⟩
      have hx : vfValues x = z := rfl
      rw [← hx]
      apply h
      rw [rvCode_eq _ (hz _)] at hn
      exact (vval_lt_iff_not_iLe t ht (x (Fin.last k))).mpr hn
  have hTdef : GammaDefinableOverBase S.base T := by
    change DefinableOverBase S.base (fun _ : Fin 1 => SortTag.rv) {z | z 0 ∈ Values.gammaPullback T}
    convert ttSet_definable S D hD using 1
    ext s0
    have hs0 : s0 = ![s0 0] := funext fun i => by fin_cases i; rfl
    constructor
    · rintro ⟨hRV, h0, hT⟩
      rw [hs0]; exact (hTpull (s0 0) ⟨hRV, h0⟩).mpr hT
    · intro hs
      have h0 : NonzeroRV (s0 0) := hs.1
      rw [hs0] at hs
      exact ⟨h0.1, h0.2, (hTpull (s0 0) h0).mp hs⟩
  have hdown : ∀ δ ∈ T, ∀ δ' : Values.Gamma (M := M), δ' ≤ δ → δ' ∈ T :=
    fun δ hδ δ' hle x hx => hδ x (lt_of_lt_of_le hx hle)
  have hγT : γ ∈ T := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hJ _ ((mem_fibre_loRaw tγ htγ x).mpr (by rw [hvγ]; exact not_lt.mpr hx.le))
    exact Set.mem_biUnion hi hxi
  by_cases hall : ∀ η : Values.Gamma (M := M), η ∈ T
  · refine ⟨S.γ, S.hγ, fun x hx => hDzero x (hall (S.γ * S.γ) x ?_)⟩
    exact lt_of_le_of_lt (not_lt.mp hx) (lt_mul_of_one_lt_right' S.γ S.hγ1)
  · push Not at hall
    obtain ⟨η, hη⟩ := hall
    obtain ⟨c, hc⟩ := gamma_canonical_endpoint_exists S.C.model00 S.base T hTdef ⟨γ, hγT⟩ ⟨η, hη⟩
    have hnb : ¬ FiniteThresholds.BoundedBelow T := by
      rintro ⟨b, hb⟩
      obtain ⟨b', hb'⟩ := exists_lt b
      exact absurd (hb (min b' γ) (hdown γ hγT _ (min_le_right _ _)))
        (not_le.mpr (lt_of_le_of_lt (min_le_left _ _) hb'))
    have hinf : FiniteThresholds.IsInfimum Tᶜ c := by
      rcases hc with ⟨hb, _⟩ | ⟨_, h⟩
      · exact absurd hb hnb
      · exact h
    -- `c` is the greatest element of `T`
    have hcT : c ∈ T := by
      intro x hx
      obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : Values.Gamma (M := M), vval (x (Fin.last k)) < θ.val ∧ θ < c := by
        have hne : vval (x (Fin.last k)) ≠ Values.infinity := ne_of_lt (lt_of_lt_of_le hx (Values.le_infinity _))
        obtain ⟨θ₀, hθ₀⟩ := (infinity_ne_iff _).mp hne
        have hlt : θ₀ < c := by show θ₀.val < c.val; rw [hθ₀]; exact hx
        obtain ⟨θ, h1, h2⟩ := exists_between hlt
        exact ⟨θ, by rw [← hθ₀]; exact h1, h2⟩
      have hθT : θ ∈ T := by
        by_contra h
        exact absurd (hinf.1 θ h) (not_le.mpr hθ2)
      exact hθT x hθ1
    have hcmax : ∀ δ ∈ T, δ ≤ c := by
      intro δ hδ
      by_contra hlt
      rw [not_le] at hlt
      have hnot : ¬ ∀ y ∈ Tᶜ, δ ≤ y := fun h => absurd (hinf.2 δ h) (not_le.mpr hlt)
      push Not at hnot
      obtain ⟨y, hy, hyδ⟩ := hnot
      exact hy (hdown δ hδ y hyδ.le)
    -- `c ∈ Γ(S)`
    have hcdef : GammaDefinableClosureAtBase S.base c := by
      change DefinableAtBase S.base .rv (Values.gammaPullback {c})
      have hU : DefinableAtBase S.base .rv (Values.gammaPullback T) := hTdef
      have heq : Values.gammaPullback {c} = greatestCodes (Values.gammaPullback T) := by
        ext t
        constructor
        · intro ht
          obtain ⟨h, hv⟩ := mem_gammaPullback_singleton.mp ht
          have htc : Values.gammaOf ⟨t, h.1⟩ h.2 = c := Subtype.ext hv
          refine ⟨⟨h.1, h.2, htc ▸ hcT⟩, fun u hu => ?_⟩
          obtain ⟨huRV, hu0, huT⟩ := hu
          have hle := hcmax _ huT
          rw [← htc] at hle
          exact (Values.vrv_le_iff ⟨u, huRV⟩ ⟨t, h.1⟩).mp hle
        · rintro ⟨⟨hRV, h0, htT⟩, hmax⟩
          apply mem_gammaPullback_singleton.mpr ⟨⟨hRV, h0⟩, ?_⟩
          obtain ⟨u, hu, hv⟩ := exists_code c
          have huc : Values.gammaOf ⟨u, hu.1⟩ hu.2 = c := Subtype.ext hv
          have huT : u ∈ Values.gammaPullback T := ⟨hu.1, hu.2, huc ▸ hcT⟩
          have h1 := (Values.vrv_le_iff ⟨u, hu.1⟩ ⟨t, hRV⟩).mpr (hmax u huT)
          have h2 : (Values.gammaOf ⟨t, hRV⟩ h0).val ≤ c.val := hcmax _ htT
          rw [hv] at h1
          exact le_antisymm h2 h1
      rw [heq]
      exact greatestCodes_definable_base S.base _ hU
    have hcS : c ∈ S.base.gamma := by
      have h : c ∈ (closureBase S.base).gamma := hcdef
      rwa [S.closureBase_base] at h
    refine ⟨c * S.γ⁻¹, S.gamma_mul_mem hcS (S.gamma_inv_mem S.hγ), fun x hx => hDzero x (hcT x ?_)⟩
    exact lt_of_le_of_lt (not_lt.mp hx) (mul_lt_of_lt_one_right' c (inv_lt_one'.mpr S.hγ1))

/-- **An integrable representative vanishes outside `VF^{m+1} × 𝔬(0, δ)` for some `δ ∈ Γ(S)`.** -/
theorem exists_lastBound_base_of_mem {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) :
    ∃ δ ∈ S.base.gamma, LastBound δ F := by
  obtain ⟨-, γ, hγ⟩ := hF
  exact exists_lastBound_base F γ hγ

end FourierSection3
