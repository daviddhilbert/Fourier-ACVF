import FourierSection4.SchwartzPointwise
import FourierSection4.LemmaBGammaFn

/-!
# `ι_f` for functions with bounded support, and Lemma 4.8

Let `f` be locally constant on a definable `A ⊆ VF^{m+1}` and suppose that `f` vanishes (in `KCC`) outside
`𝔬(0, α)`, with `α ∈ Γ(S)`, `α ≤ 0` (`VanishOutside`). As in Definition 4.5:

* for `a ∈ A ∖ 𝔬(0, α)` the polydisc `𝔬(a, μ(a))` does not meet `𝔬(0, α)` (`outside_of_close`), and
  `μ(a) = v(a) = min v(aᵢ)` there; so the radius of constancy may be chosen with `h(a) = μ(a)` on
  `A ∖ 𝔬(0, α)` (`exists_defRadius_normalized`), and then `ι_f(a) = μ(a) = v(a)` for every
  `a ∈ A ∖ 𝔬(0, α)` (`iotaF_eq_mu`);
* **Lemma 4.8** (`lemma_4_8_global`): for `A = VF^{m+1}`, `ι_f(VF^{m+1})` is bounded above, by an element
  of `Γ(S)`: outside `𝔠(0, α)` it is `≤ 0`, and on the closed bounded set `𝔠(0, α)` the `𝔬`-partition
  `ι_f` is bounded by Lemma 7.5;
* `lemma_4_8_schwartz`: the same for every `f ∈ 𝒮_n` (`SchwartzRep`); a uniformly constant function is
  locally constant at every point (`pairConst_of_unifConst`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {m : ℕ}

/-! ### Vanishing outside a polydisc -/

variable (S) in
/-- **`f(x) = 0` in `KCC` for `x ∉ 𝔬(0, α)`**: the slice of `F` at such an `x` is `𝒪`-invariant. -/
def VanishOutside (α : Values.Gamma (M := M)) (F : S.Fn (m+1)) : Prop :=
  ∀ x : Fin (m+1) → VFType (M := M), ¬ (∀ i, α.val < vval (x i)) → ∀ d e : VFType (M := M), e ∈ OOset →
    ∀ (T : Setting M) (h₁ : (S.extendVF (Fin.snoc x d)).Le T) (h₃ : (S.extendVF (Fin.snoc x (d - e))).Le T),
      krcExt h₁ (F.value (Fin.snoc x d)) = krcExt h₃ (F.value (Fin.snoc x (d - e)))

/-- A representative vanishing outside `𝔬(0, α)` represents a function vanishing outside `𝔬(0, α)`. -/
theorem XBound.vanishOutside {α : Values.Gamma (M := M)} {F : S.Fn (m+1)} (h : XBound S α F) :
    VanishOutside S α F := by
  intro x hx d e _ T h₁ h₃
  have z : ∀ t : VFType (M := M), F.value (Fin.snoc x t) = 0 := fun t =>
    h _ (fun hall => hx fun i => by simpa only [Fin.snoc_castSucc] using hall i)
  exact (congrArg (krcExt h₁) (z d)).trans ((map_zero _).trans ((map_zero _).symm.trans
    (congrArg (krcExt h₃) (z (d - e)).symm)))

theorem XBound.anti {α α' : Values.Gamma (M := M)} {F : S.Fn (m+1)} (h : XBound S α F) (hle : α' ≤ α) :
    XBound S α' F :=
  fun z hz => h z (fun hall => hz fun i => lt_of_le_of_lt (show α'.val ≤ α.val from hle) (hall i))

/-- A function vanishing outside `𝔬(0, α)` is constant on every set that does not meet `𝔬(0, α)`. -/
theorem pairConst_of_vanish {α : Values.Gamma (M := M)} {F : S.Fn (m+1)} (hv : VanishOutside S α F)
    (X : Set (Fin (m+1) → VFType (M := M))) (hX : ∀ x ∈ X, ¬ (∀ i, α.val < vval (x i))) : PairConst S F X :=
  fun x hx x' hx' d e he T h₁ h₂ h₃ h₄ =>
    congrArg₂ (· - ·) (hv x (hX x hx) d e he T h₁ h₃) (hv x' (hX x' hx') d e he T h₂ h₄)

/-- For `c ∉ 𝔬(0, α)`, `α ≤ 0`, the polydisc `𝔬(c, μ(c))` does not meet `𝔬(0, α)`. -/
theorem outside_of_close {α : Values.Gamma (M := M)} (hα1 : α ≤ 1) {c : Fin (m+1) → VFType (M := M)}
    (hc : ¬ (∀ i, α.val < vval (c i))) (x : Fin (m+1) → VFType (M := M))
    (hx : ∀ i, (muG c).val < vval (x i - c i)) : ¬ (∀ i, α.val < vval (x i)) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, vval (c i) ≤ α.val := by
    by_contra h; push Not at h; exact hc h
  obtain ⟨i, hiα, hiμ⟩ : ∃ i, vval (c i) ≤ α.val ∧ vval (c i) ≤ (muG c).val := by
    rcases muG_attained c with h1 | ⟨i₁, hi₁⟩
    · exact ⟨i₀, hi₀, by rw [h1]; exact hi₀.trans (show α.val ≤ (1 : Values.Gamma (M := M)).val from hα1)⟩
    · exact ⟨i₁, by rw [hi₁]; exact (muG_le_vval c i₀).trans hi₀, le_of_eq hi₁⟩
  intro hall
  have h1 : vval (c i) < vval (x i) := lt_of_le_of_lt hiα (hall i)
  have h2 : vval (c i) < vval (c i - x i) := by
    rw [FourierSection3.vval_sub_comm]; exact lt_of_le_of_lt hiμ (hx i)
  have h3 := lt_vval_add h1 h2
  have he : x i + (c i - x i) = c i := by ring
  rw [he] at h3
  exact lt_irrefl _ h3

/-! ### The normalized radius -/

section Normalized

variable {F : S.Fn (m+1)} {A : Set (Fin (m+1) → M)}

/-- The open polydisc `𝔬(0, α)`, as raw tuples. -/
def polyRaw (S : Setting M) (m : ℕ) (α : Values.Gamma (M := M)) (hα : α ∈ S.base.gamma) : Set (Fin (m+1) → M) :=
  vfValues '' (polydisc S (fun _ : Fin (m+1) => (0 : VFType (M := M))) (fun _ => zero_mem_base S)
    (fun _ => α) (fun _ => hα)).carrier

theorem polyRaw_definable (α : Values.Gamma (M := M)) (hα : α ∈ S.base.gamma) :
    DefinableOverBase S.base (fun _ => .vf) (polyRaw S m α hα) :=
  vfSet_raw_definable _

theorem mem_polyRaw (α : Values.Gamma (M := M)) (hα : α ∈ S.base.gamma) (c : Fin (m+1) → VFType (M := M)) :
    vfValues c ∈ polyRaw S m α hα ↔ ∀ i, α.val < vval (c i) := by
  constructor
  · rintro ⟨x, hx, hxc⟩
    have hxc' : x = c := SpecialTransformations.Section4.vfValues_injective hxc
    subst hxc'
    intro i
    have := hx i
    rwa [sub_zero] at this
  · intro h
    exact ⟨c, fun i => by rw [sub_zero]; exact h i, rfl⟩

omit [M ⊨ Axioms.ACVF] in
theorem snoc_comp_castSucc (c : Fin (m+1) → VFType (M := M)) (t : M) :
    (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) ∘ Fin.castSucc = vfValues c := by
  funext i; simp only [Function.comp_apply, Fin.snoc_castSucc]

/-- **A definable radius of constancy with `h = μ` outside `𝔬(0, α)`** (Definition 4.5, for a function
that vanishes outside `𝔬(0, α)`, `α ≤ 0`). -/
theorem exists_defRadius_normalized (A : Set (Fin (m+1) → M)) (hA : DefinableOverBase S.base (fun _ => .vf) A)
    (hloc : ∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ A →
      ∃ γ : Values.Gamma (M := M), PairConst S F (Disc c γ A))
    (α : Values.Gamma (M := M)) (hα : α ∈ S.base.gamma) (hα1 : α ≤ 1) (hv : VanishOutside S α F) :
    ∃ R : DefRadius S A F, ∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ A →
      ¬ (∀ i, α.val < vval (c i)) → R.h c = muG c := by
  obtain ⟨R₀⟩ := exists_defRadius (F := F) A hA hloc
  let Pin := polyRaw S m α hα
  have hPin : DefinableOverBase S.base (fun _ => .vf) Pin := polyRaw_definable α hα
  let InSet : Set (Fin (m+1+1) → M) := {u | u ∘ Fin.castSucc ∈ Pin ∧ u ∈ sortedUniverse (sortCT m)}
  let OutSet : Set (Fin (m+1+1) → M) := {u | u ∘ Fin.castSucc ∈ A \ Pin ∧ u ∈ sortedUniverse (sortCT m)}
  have hIn : DefinableOverBase S.base (sortCT m) InSet := hPin.preimage_real (sortCT m) Fin.castSucc
  have hOut : DefinableOverBase S.base (sortCT m) OutSet := (hA.sdiff hPin).preimage_real (sortCT m) Fin.castSucc
  let h : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M) :=
    fun c => if (∀ i, α.val < vval (c i)) then R₀.h c else muG c
  have hpos : ∀ c : Fin (m+1) → VFType (M := M), (∀ i, α.val < vval (c i)) → h c = R₀.h c :=
    fun c hc => if_pos hc
  have hneg : ∀ c : Fin (m+1) → VFType (M := M), ¬ (∀ i, α.val < vval (c i)) → h c = muG c :=
    fun c hc => if_neg hc
  refine ⟨{ h := h, G := (R₀.G ∩ InSet) ∪ (muGraph m ∩ OutSet),
            definable := (R₀.definable.inter hIn).union ((muGraph_definable S m).inter hOut),
            nz := ?_, dom := ?_, graph := ?_, mu_le := ?_, const := ?_ }, fun c _ hc => hneg c hc⟩
  · rintro u (⟨hu, -⟩ | ⟨hu, -⟩)
    · exact R₀.nz u hu
    · exact muGraph_nz u hu
  · rintro u (⟨hu, -⟩ | ⟨-, hu, -⟩)
    · exact R₀.dom u hu
    · exact hu.1
  · intro c hcA t ht
    by_cases hc : ∀ i, α.val < vval (c i)
    · rw [hpos c hc]
      constructor
      · rintro (⟨hu, -⟩ | ⟨-, hu, -⟩)
        · exact (R₀.graph c hcA t ht).mp hu
        · rw [snoc_comp_castSucc] at hu
          exact absurd ((mem_polyRaw α hα c).mpr hc) hu.2
      · intro he
        refine Or.inl ⟨(R₀.graph c hcA t ht).mpr he, ?_, snoc_sorted c t ht⟩
        rw [snoc_comp_castSucc]; exact (mem_polyRaw α hα c).mpr hc
    · rw [hneg c hc]
      constructor
      · rintro (⟨-, hu, -⟩ | ⟨hu, -⟩)
        · rw [snoc_comp_castSucc] at hu
          exact absurd ((mem_polyRaw α hα c).mp hu) hc
        · exact (mem_muGraph c t ht).mp hu
      · intro he
        refine Or.inr ⟨(mem_muGraph c t ht).mpr he, ?_, snoc_sorted c t ht⟩
        rw [snoc_comp_castSucc]
        exact ⟨hcA, fun hp => hc ((mem_polyRaw α hα c).mp hp)⟩
  · intro c hcA
    by_cases hc : ∀ i, α.val < vval (c i)
    · rw [hpos c hc]; exact R₀.mu_le c hcA
    · rw [hneg c hc]
  · intro c hcA
    by_cases hc : ∀ i, α.val < vval (c i)
    · rw [hpos c hc]; exact R₀.const c hcA
    · rw [hneg c hc]
      exact pairConst_of_vanish hv _ (fun x hx => outside_of_close hα1 hc x hx.1)

/-- **`ι_f(a) = μ(a)` (that is, `v(a)`) for `a ∈ A ∖ 𝔬(0, α)`**, for a normalized radius. -/
theorem iotaF_eq_mu (R : DefRadius S A F) {α : Values.Gamma (M := M)}
    (hR : ∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ A → ¬ (∀ i, α.val < vval (c i)) → R.h c = muG c)
    (a : Fin (m+1) → VFType (M := M)) (ha : vfValues a ∈ A) (hout : ¬ (∀ i, α.val < vval (a i))) :
    iotaF R a = muG a :=
  le_antisymm ((iotaF_le R a ha).trans (le_of_eq (hR a ha hout))) (mu_le_iotaF R a ha)

/-- Outside `𝔬(0, α)`, `α ≤ 0`, `μ(a)` is the least of the `v(aᵢ)`. -/
theorem muG_eq_min_of_outside {α : Values.Gamma (M := M)} (hα1 : α ≤ 1) (a : Fin (m+1) → VFType (M := M))
    (hout : ¬ (∀ i, α.val < vval (a i))) :
    (∀ i, (muG a).val ≤ vval (a i)) ∧ ∃ i, vval (a i) = (muG a).val := by
  refine ⟨muG_le_vval a, ?_⟩
  rcases muG_attained a with h1 | h
  · obtain ⟨i₀, hi₀⟩ : ∃ i, vval (a i) ≤ α.val := by
      by_contra h; push Not at h; exact hout h
    refine ⟨i₀, le_antisymm ?_ (muG_le_vval a i₀)⟩
    rw [h1]; exact hi₀.trans (show α.val ≤ (1 : Values.Gamma (M := M)).val from hα1)
  · exact h

end Normalized

/-! ### Lemma 4.8 -/

/-- **Lemma 4.8.** Let `f` be locally constant at every point of `VF^{m+1}` and vanish outside `𝔬(0, α)`,
`α ∈ Γ(S)`, `α ≤ 0`. Then `ι_f` can be taken with `ι_f(a) = μ(a) = v(a)` for `a ∉ 𝔬(0, α)`, and
`ι_f(VF^{m+1})` is bounded above by an element of `Γ(S)`. -/
theorem lemma_4_8_global {F : S.Fn (m+1)} (hloc : ∀ c, LocConstAt S c F) {α : Values.Gamma (M := M)}
    (hα : α ∈ S.base.gamma) (hα1 : α ≤ 1) (hv : VanishOutside S α F) :
    ∃ R : DefRadius S (vfUniv m) F,
      (∀ a : Fin (m+1) → VFType (M := M), ¬ (∀ i, α.val < vval (a i)) → iotaF R a = muG a) ∧
      ∃ B ∈ S.base.gamma, ∀ a : Fin (m+1) → VFType (M := M), iotaF R a ≤ B := by
  obtain ⟨R, hR⟩ := exists_defRadius_normalized (F := F) (vfUniv m) (vfUniv_definable m) (fun c _ => hloc c)
    α hα hα1 hv
  have hι : ∀ a : Fin (m+1) → VFType (M := M), ¬ (∀ i, α.val < vval (a i)) → iotaF R a = muG a :=
    fun a hout => iotaF_eq_mu R hR a (vfValues_mem_vfUniv a) hout
  refine ⟨R, hι, ?_⟩
  obtain ⟨B₀, hB₀⟩ := lemma_4_8 R α hα
  have hA := SpecialTransformations.Section8.gamma_upperBounds_definable_base S.base (iotaF_image_definable R α hα)
  obtain ⟨r, hrA, hrdef⟩ := SpecialTransformations.Section8.gamma_upper_ray_has_definable_radius_base S.C.model00
    S.base hA ⟨B₀, by rintro _ ⟨a, ha, rfl⟩; exact hB₀ a ha⟩
    (fun x hx y hxy => fun γ hγ => (hx hγ).trans hxy)
    (fun x hx => fun γ hγ => by
      by_contra hn
      obtain ⟨y, hxy, hyγ⟩ := exists_between (lt_of_not_ge hn)
      exact absurd (hx y hxy hγ) (not_le.mpr hyγ))
  have hr : r ∈ S.base.gamma := by
    have : r ∈ (closureBase S.base).gamma := hrdef
    rwa [S.closureBase_base] at this
  refine ⟨max r 1, by rcases le_total r 1 with h | h <;> simp [h, hr, S.gamma_one_mem], fun a => ?_⟩
  by_cases ha : a ∈ closedPoly m α
  · exact (hrA ⟨a, ha, rfl⟩).trans (le_max_left _ _)
  · obtain ⟨i, hi⟩ : ∃ i, vval (a i) < α.val := by
      by_contra h; push Not at h; exact ha h
    rw [hι a (fun h => absurd (h i) (not_lt.mpr (le_of_lt hi)))]
    exact (muG_le_one a).trans (le_max_right _ _)

/-! ### Schwartz functions -/

set_option maxHeartbeats 800000 in
/-- **A uniformly constant function is constant on every polydisc of radius `β`** (the converse of
`unifConst_of_pairConst`); in particular it is locally constant at every point. -/
theorem pairConst_of_unifConst {β : Values.Gamma (M := M)} {hβ : β ∈ S.base.gamma} {F : S.Fn (m+1)}
    (hU : UnifConst S β hβ F) (a : Fin (m+1) → VFType (M := M)) : PairConst S F (Disc a β (vfUniv m)) := by
  intro x hx x' hx' d e he T h₁ h₂ h₃ h₄
  obtain ⟨c, hcdef⟩ : ∃ c : Fin (m+1) → VFType (M := M), ∀ i, c i = x i - x' i :=
    ⟨fun i => x i - x' i, fun _ => rfl⟩
  obtain ⟨w, hwX, hwB, hwL⟩ : ∃ w : Fin ((m+1)+(m+1)+1) → VFType (M := M),
      (∀ i, w (idxX m i) = x' i) ∧ (∀ i, w (idxB m i) = c i) ∧ w (Fin.last _) = d := by
    refine ⟨Fin.snoc (Fin.append x' c) d, fun i => ?_, fun i => ?_, ?_⟩
    · rw [show idxX m i = (Fin.castAdd (m+1) i).castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.append_left]
    · rw [show idxB m i = (Fin.natAdd (m+1) i).castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.append_right]
    · rw [Fin.snoc_last]
  obtain ⟨w', hin, hl⟩ : ∃ w' : Fin ((m+1)+(m+1)+1) → VFType (M := M),
      (∀ j : Fin ((m+1)+(m+1)), w' j.castSucc = w j.castSucc) ∧ w' (Fin.last _) = w (Fin.last _) - e := by
    refine ⟨Fin.snoc (fun j => w j.castSucc) (w (Fin.last _) - e), fun j => ?_, ?_⟩
    · rw [Fin.snoc_castSucc]
    · rw [Fin.snoc_last]
  have hX' : ∀ i, w' (idxX m i) = x' i := fun i => by
    rw [← hwX, show idxX m i = (Fin.castAdd (m+1) i).castSucc from Fin.ext rfl]; exact hin _
  have hB' : ∀ i, w' (idxB m i) = c i := fun i => by
    rw [← hwB, show idxB m i = (Fin.natAdd (m+1) i).castSucc from Fin.ext rfl]; exact hin _
  have hsel : (selPointMap S (selXB m)).toFun w = c := (selXB_eq w).trans (funext hwB)
  have hsel' : (selPointMap S (selXB m)).toFun w' = c := (selXB_eq w').trans (funext hB')
  have hxc : ∀ i, x' i + c i = x i := fun i => by rw [hcdef]; ring
  have hadd : (addPM S m).toFun w = Fin.snoc x d := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [addPM_last, Fin.snoc_last, hwL]
    | cast i => rw [addPM_castSucc, Fin.snoc_castSucc, hwX, hwB, hxc]
  have hadd' : (addPM S m).toFun w' = Fin.snoc x (d - e) := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [addPM_last, Fin.snoc_last, hl, hwL]
    | cast i => rw [addPM_castSucc, Fin.snoc_castSucc, hX', hB', hxc]
  have hproj : (projXDPM S m).toFun w = Fin.snoc x' d := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [projXDPM_last, Fin.snoc_last, hwL]
    | cast i => rw [projXDPM_castSucc, Fin.snoc_castSucc, hwX]
  have hproj' : (projXDPM S m).toFun w' = Fin.snoc x' (d - e) := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [projXDPM_last, Fin.snoc_last, hl, hwL]
    | cast i => rw [projXDPM_castSucc, Fin.snoc_castSucc, hX']
  have hc : InPoly β c := fun i => by
    show β.val < vval (c i - 0)
    have he' : c i - 0 = (x i - a i) + (a i - x' i) := by rw [hcdef]; ring
    rw [he']
    exact lt_vval_add (hx.1 i) (by rw [FourierSection3.vval_sub_comm]; exact hx'.1 i)
  -- the points lie over `T`
  have hxT : ∀ i, (x i).val ∈ T.base.real := fun i => by
    have := h₁.real (S.extendVF_contains (Fin.snoc x d) i.castSucc); rwa [Fin.snoc_castSucc] at this
  have hx'T : ∀ i, (x' i).val ∈ T.base.real := fun i => by
    have := h₂.real (S.extendVF_contains (Fin.snoc x' d) i.castSucc); rwa [Fin.snoc_castSucc] at this
  have hdT : d.val ∈ T.base.real := by
    have := h₁.real (S.extendVF_contains (Fin.snoc x d) (Fin.last _)); rwa [Fin.snoc_last] at this
  have hdeT : (d - e).val ∈ T.base.real := by
    have := h₃.real (S.extendVF_contains (Fin.snoc x (d - e)) (Fin.last _)); rwa [Fin.snoc_last] at this
  have hwT : ∀ k, (w k).val ∈ T.base.real := fun k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [hwL]; exact hdT
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [show (Fin.castAdd (m+1) i).castSucc = idxX m i from Fin.ext rfl, hwX]; exact hx'T i
      · rw [show (Fin.natAdd (m+1) i).castSucc = idxB m i from Fin.ext rfl, hwB, hcdef]
        exact sub_mem_base T (hxT i) (hx'T i)
  have hw'T : ∀ k, (w' k).val ∈ T.base.real := fun k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [hl, hwL]; exact hdeT
    · rw [hin]; exact hwT _
  have hST : S.Le T := FourierSection3.Le.trans' (S.le_extendVF (Fin.snoc x d)) h₁
  have gw : (S.extendVF w).Le T := le_extendVF_of_le hST w hwT
  have gw' : (S.extendVF w').Le T := le_extendVF_of_le hST w' hw'T
  have key := lastInv_transfer hU w w' e he hin hl gw gw'
  have hval : ∀ z : Fin ((m+1)+(m+1)+1) → VFType (M := M),
      ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (F.pull (addPM S m) - F.pull (projXDPM S m))).value z =
        (if InPoly β ((selPointMap S (selXB m)).toFun z) then 1 else 0) *
          (krcExt ((addPM S m).le z) (F.value ((addPM S m).toFun z)) -
            krcExt ((projXDPM S m).le z) (F.value ((projXDPM S m).toFun z))) := fun z =>
    (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (ballPoly_pull_value _ _ _ _)
      ((value_sub' S _ _ z).trans (congrArg₂ (· - ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _))))
  have L : krcExt gw (((ballPoly S β hβ).pull (selPointMap S (selXB m)) *
      (F.pull (addPM S m) - F.pull (projXDPM S m))).value w) =
      krcExt h₁ (F.value (Fin.snoc x d)) - krcExt h₂ (F.value (Fin.snoc x' d)) := by
    have hc' : InPoly β ((selPointMap S (selXB m)).toFun w) := by rw [hsel]; exact hc
    calc _ = krcExt gw ((if InPoly β ((selPointMap S (selXB m)).toFun w) then 1 else 0) *
            (krcExt ((addPM S m).le w) (F.value ((addPM S m).toFun w)) -
              krcExt ((projXDPM S m).le w) (F.value ((projXDPM S m).toFun w)))) := congrArg _ (hval w)
      _ = krcExt gw (krcExt ((addPM S m).le w) (F.value ((addPM S m).toFun w)) -
              krcExt ((projXDPM S m).le w) (F.value ((projXDPM S m).toFun w))) :=
          congrArg (krcExt gw) ((congrArg (· * _) (if_pos hc')).trans (one_mul _))
      _ = _ := (map_sub _ _ _).trans (congrArg₂ (· - ·)
          ((krcExt_comp _ _ _).trans (krcExt_value_congr S F hadd _ _))
          ((krcExt_comp _ _ _).trans (krcExt_value_congr S F hproj _ _)))
  have R : krcExt gw' (((ballPoly S β hβ).pull (selPointMap S (selXB m)) *
      (F.pull (addPM S m) - F.pull (projXDPM S m))).value w') =
      krcExt h₃ (F.value (Fin.snoc x (d - e))) - krcExt h₄ (F.value (Fin.snoc x' (d - e))) := by
    have hc' : InPoly β ((selPointMap S (selXB m)).toFun w') := by rw [hsel']; exact hc
    calc _ = krcExt gw' ((if InPoly β ((selPointMap S (selXB m)).toFun w') then 1 else 0) *
            (krcExt ((addPM S m).le w') (F.value ((addPM S m).toFun w')) -
              krcExt ((projXDPM S m).le w') (F.value ((projXDPM S m).toFun w')))) := congrArg _ (hval w')
      _ = krcExt gw' (krcExt ((addPM S m).le w') (F.value ((addPM S m).toFun w')) -
              krcExt ((projXDPM S m).le w') (F.value ((projXDPM S m).toFun w'))) :=
          congrArg (krcExt gw') ((congrArg (· * _) (if_pos hc')).trans (one_mul _))
      _ = _ := (map_sub _ _ _).trans (congrArg₂ (· - ·)
          ((krcExt_comp _ _ _).trans (krcExt_value_congr S F hadd' _ _))
          ((krcExt_comp _ _ _).trans (krcExt_value_congr S F hproj' _ _)))
  exact L.symm.trans (key.trans R)

/-- A Schwartz function is locally constant at every point of `VF^{m+1}`: the accepted definition of
`𝒮_n` (uniform radius) is contained in the paper's (and conversely, `schwartzRep_of_locConst`). -/
theorem SchwartzRep.locConstAt {F : S.Fn (m+1)} (hF : SchwartzRep S F) (c : Fin (m+1) → VFType (M := M)) :
    LocConstAt S c F := by
  obtain ⟨-, -, β, hβ, hU⟩ := hF
  exact ⟨β, pairConst_of_unifConst hU c⟩

/-- **Lemma 4.8**: for `f ∈ 𝒮_n`, `ι_f(VF^n)` is bounded above (by an element of `Γ(S)`), where `ι_f` is taken
with `ι_f(a) = μ(a) = v(a)` outside a polydisc `𝔬(0, α)`, `α ∈ Γ(S)`, `α ≤ 0`, that contains the support of
`f`. -/
theorem lemma_4_8_schwartz {F : S.Fn (m+1)} (hF : SchwartzRep S F) :
    ∃ (α : Values.Gamma (M := M)) (R : DefRadius S (vfUniv m) F), α ∈ S.base.gamma ∧ α ≤ 1 ∧ XBound S α F ∧
      (∀ a : Fin (m+1) → VFType (M := M), ¬ (∀ i, α.val < vval (a i)) → iotaF R a = muG a) ∧
      ∃ B ∈ S.base.gamma, ∀ a : Fin (m+1) → VFType (M := M), iotaF R a ≤ B := by
  obtain ⟨α₀, hα₀, hFX₀⟩ := hF.2.1
  have hα : min α₀ 1 ∈ S.base.gamma := min_gamma_mem hα₀ S.gamma_one_mem
  have hFX : XBound S (min α₀ 1) F := hFX₀.anti (min_le_left _ _)
  obtain ⟨R, hι, hB⟩ := lemma_4_8_global (fun c => hF.locConstAt c) hα (min_le_right _ _) hFX.vanishOutside
  exact ⟨min α₀ 1, R, hα, min_le_right _ _, hFX, hι, hB⟩

end FourierSection4
