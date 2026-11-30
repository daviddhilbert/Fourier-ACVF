import FourierSection4.MuPartition

/-!
# The function `ι_f` (Definition 4.5) and Lemma 4.8

Let `A ⊆ VF^{m+1}` be definable over `S` and let `f` be locally constant on `A`: for every `c ∈ A`, `f` is
constant on `𝔬(c, γ) ∩ A` for some `γ`. A **definable radius of constancy** (`DefRadius S A F`) is a function
`h : A → Γ` with graph definable over `S`, `h ≥ μ` (`μ(a) = min {v(aᵢ), 0}`, `MuPartition`), such that `f` is
constant on `𝔬(c, h(c)) ∩ A` for every `c ∈ A`; one exists by Section 3's `exists_definable_radius`
(`exists_defRadius`). As in Definition 4.5,
`ι_f(a) = inf {h(b) : b ∈ A, a ∈ 𝔬(b, h(b))}` (`iotaF`).

* `exists_inf_cover`: the infimum exists: the set is definable over `S⟨a⟩`, nonempty, and bounded below by
  `μ(a)`, since a polydisc `𝔬(b, h(b))` containing `a` lies in `𝔬(b, μ(b))`, so `μ(b) = μ(a)`
  (`mu_le_of_mem_cover`); o-minimality of `Γ` (`gamma_canonical_endpoint_exists`).
* `iotaF_le`, `mu_le_iotaF`: `μ ≤ ι_f ≤ h` on `A`.
* `pairConst_iotaF`: `f` is constant on `𝔬(a, ι_f(a)) ∩ A` (two points of it lie in a common `𝔬(b, h(b))`).
* `iotaF_partition`: `ι_f` is an `𝔬`-partition of `A`: `ι_f(a') = ι_f(a)` for `a' ∈ 𝔬(a, ι_f(a)) ∩ A`.
* `iotaGraph`, `mem_iotaGraph`, `iotaGraph_definable`: the graph of `ι_f` on `A` is definable over `S`
  (Section 3's `infSet`).
* `lemma_4_8`: `ι_f` is bounded above on every closed polydisc `𝔠(0, γ)`, `γ ∈ Γ(S)`, for `A = VF^{m+1}`
  (Lemma 7.5: Forey–Yin, Lemma 2.53). Lemma 4.8 itself (the bound on all of `VF^{m+1}`, for the normalized
  radius) is `lemma_4_8_global` in `IotaNormalized`.
* `uniform_const_of_locConst`: if moreover `f` vanishes outside `𝔬(0, α)`, then `f` is constant on
  `𝔬(a, β)` for every `a`, with one `β`.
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

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

variable (S) in
/-- **A definable radius of constancy** of `f` on a set `A ⊆ VF^{m+1}` (Definition 4.5): a function
`h : A → Γ` with graph definable over `S`, `h ≥ μ`, such that `f` is constant on `𝔬(c, h(c)) ∩ A` for every
`c ∈ A`. -/
structure DefRadius {m : ℕ} (A : Set (Fin (m+1) → M)) (F : S.Fn (m+1)) where
  /-- The radius. -/
  h : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)
  /-- Its graph over `A`, coded by `RV` codes of the radii. -/
  G : Set (Fin (m+1+1) → M)
  definable : DefinableOverBase S.base (sortCT m) G
  nz : ∀ u ∈ G, NonzeroRV (u (Fin.last _))
  dom : ∀ u ∈ G, (fun i => u i.castSucc) ∈ A
  graph : ∀ (c : Fin (m+1) → VFType (M := M)), vfValues c ∈ A → ∀ (t : M) (ht : NonzeroRV t),
    Fin.snoc (vfValues c) t ∈ G ↔ cval t ht = h c
  mu_le : ∀ c, vfValues c ∈ A → muG c ≤ h c
  const : ∀ c, vfValues c ∈ A → PairConst S F (Disc c (h c) A)

/-- A function on `A` that is locally constant (at every point of `A`) has a definable radius of constancy
(Section 3's `exists_definable_radius`; its radius is `≥ 0 ≥ μ`). -/
theorem exists_defRadius {m : ℕ} {F : S.Fn (m+1)} (A : Set (Fin (m+1) → M))
    (hA : DefinableOverBase S.base (fun _ => .vf) A)
    (hloc : ∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ A →
      ∃ γ : Values.Gamma (M := M), PairConst S F (Disc c γ A)) :
    Nonempty (DefRadius S A F) := by
  obtain ⟨h, G, hG, hGsub, hgraph, h1, hconst⟩ := exists_definable_radius S F A A hA hA hloc
  exact ⟨⟨h, G, hG, fun u hu => (hGsub u hu).2, fun u hu => (hGsub u hu).1, hgraph,
    fun c hc => (muG_le_one c).trans (h1 c hc), hconst⟩⟩

/-- The case `A = VF^{m+1}`. -/
theorem exists_defRadius_univ {m : ℕ} {F : S.Fn (m+1)} (hloc : ∀ c, LocConstAt S c F) :
    Nonempty (DefRadius S (vfUniv m) F) :=
  exists_defRadius (vfUniv m) (vfUniv_definable m) (fun c _ => hloc c)

/-! ### The polydiscs `𝔬(b, h(b))` containing a point -/

/-- `(c, t, x, x', d, e) ↦ (x, t)`. -/
def coverIdx (m : ℕ) : Fin (m+1+1) → Fin ((m+1+1) + (pairDim m + 1)) :=
  Fin.lastCases wT (fun i => wZ (iX i))

variable {m : ℕ} {F : S.Fn (m+1)} {A : Set (Fin (m+1) → M)}

/-- The pairs `(a, t)` such that `a ∈ 𝔬(b, h(b))` for some `b ∈ A` with `h(b) = vrv t`. -/
def coverSet (R : DefRadius S A F) : Set (Fin (m+1+1) → M) :=
  (fun w => w ∘ coverIdx m) ''
    (discW (vfUniv m) ∩ {w | w ∘ Fin.castAdd (pairDim m + 1) ∈ R.G ∧ w ∈ sortedUniverse (sortW m)})

omit [M ⊨ Axioms.ACVF] in
theorem sortW_coverIdx (m : ℕ) : sortW m ∘ coverIdx m = sortCT m := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [coverIdx, sortW, sortCT, wT]
  · simp [coverIdx, sortW, sortCT, wZ]

theorem coverSet_definable (R : DefRadius S A F) : DefinableOverBase S.base (sortCT m) (coverSet R) := by
  have hQ := (discW_definable S (vfUniv m) (vfUniv_definable m)).inter
    (R.definable.preimage_real (sortW m) (Fin.castAdd (pairDim m + 1)))
  have h := hQ.image_real (coverIdx m)
  rw [sortW_coverIdx] at h
  exact h

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem wmk_castAdd (c : Fin (m+1) → M) (t : M) (z : Fin (pairDim m + 1) → M) :
    wmk c t z ∘ Fin.castAdd (pairDim m + 1) = Fin.snoc c t := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Function.comp_apply, wmk, Fin.append_left, Fin.snoc_last]
  · simp only [Function.comp_apply, wmk, Fin.append_left, Fin.snoc_castSucc]

theorem mem_coverSet (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t) :
    Fin.snoc (vfValues a) t ∈ coverSet R ↔
      ∃ b : Fin (m+1) → VFType (M := M), vfValues b ∈ A ∧ R.h b = cval t ht ∧
        a ∈ Disc b (cval t ht) (vfUniv m) := by
  constructor
  · rintro ⟨w, ⟨hwW, hwG, hws⟩, hwπ⟩
    have hcv : ∀ j, iVF (w (wC j)) := fun j => by
      have := hws (wC j); simp only [sortW, sortCT, wC, Fin.append_left, Fin.snoc_castSucc] at this
      exact this
    have hzv : ∀ k, iVF (w (wZ k)) := fun k => by
      have := hws (wZ k); simp only [sortW, wZ, Fin.append_right] at this; exact this
    let c : Fin (m+1) → VFType (M := M) := fun j => ⟨w (wC j), hcv j⟩
    let z : Fin (pairDim m + 1) → VFType (M := M) := fun k => ⟨w (wZ k), hzv k⟩
    have hT : w wT = t := by
      have := congrFun hwπ (Fin.last _); simpa [coverIdx] using this
    have hX : ∀ i, w (wZ (iX i)) = (a i).val := fun i => by
      have := congrFun hwπ i.castSucc; simpa [coverIdx, vfValues] using this
    have hw : w = wmk (vfValues c) t (vfValues z) := by rw [← hT]; exact (wmk_eta w).symm
    rw [hw] at hwW hwG
    rw [wmk_castAdd] at hwG
    obtain ⟨h1, -, -⟩ := (mem_discW (vfUniv m) c t ht z).mp hwW
    have hpz : pX z = a := funext fun i => Subtype.ext (hX i)
    rw [hpz] at h1
    have hcA : vfValues c ∈ A := by
      have hd := R.dom _ hwG
      have he : (fun i : Fin (m+1) => (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) i.castSucc) = vfValues c := by
        funext i; simp only [Fin.snoc_castSucc]
      rwa [he] at hd
    exact ⟨c, hcA, ((R.graph c hcA t ht).mp hwG).symm, h1⟩
  · rintro ⟨b, hbA, hb, ha⟩
    refine ⟨wmk (vfValues b) t (vfValues (pmk a a 0 0)), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (mem_discW (vfUniv m) b t ht _).mpr ⟨by rwa [pX_pmk], by rwa [pX'_pmk],
        by rw [pE_pmk]; exact zero_mem_OOset⟩
    · rw [wmk_castAdd]; exact (R.graph b hbA t ht).mpr hb.symm
    · intro k
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [sortW, sortCT, wmk, Fin.append_left, Fin.snoc_last]; exact ht.1
        · simp only [sortW, sortCT, wmk, Fin.append_left, Fin.snoc_castSucc]; exact (b i).property
      · simp only [sortW, wmk, Fin.append_right]; exact (pmk a a 0 0 j).property
    · funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [coverIdx, wmk_wT]
      · simp [coverIdx, wmk_wZ, vfValues]

theorem coverSet_nz (R : DefRadius S A F) : ∀ u ∈ coverSet R, NonzeroRV (u (Fin.last _)) := by
  rintro u ⟨w, ⟨hwW, -, -⟩, rfl⟩
  have := hwW.2.1
  simpa [coverIdx] using this

/-- The radii `h(b)` of the polydiscs `𝔬(b, h(b))`, `b ∈ A`, containing `a`. -/
theorem mem_radiiAt_cover (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) (γ : Values.Gamma (M := M)) :
    γ ∈ radiiAt (coverSet R) a ↔
      ∃ b : Fin (m+1) → VFType (M := M), vfValues b ∈ A ∧ R.h b = γ ∧ a ∈ Disc b γ (vfUniv m) := by
  constructor
  · rintro ⟨t, ht, rfl, h⟩
    exact (mem_coverSet R a t ht).mp h
  · rintro ⟨b, hbA, hb, ha⟩
    obtain ⟨t, ht, rfl⟩ := exists_cval γ
    exact ⟨t, ht, rfl, (mem_coverSet R a t ht).mpr ⟨b, hbA, hb, ha⟩⟩

theorem radiiAt_cover_definable (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) :
    GammaDefinableOverBase (S.extendVF a).base (radiiAt (coverSet R) a) := by
  change DefinableOverBase (S.extendVF a).base (fun _ : Fin 1 => SortTag.rv)
    {z | z 0 ∈ Values.gammaPullback (radiiAt (coverSet R) a)}
  have hR' : DefinableOverBase S.base
      (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 1 => SortTag.rv)) (coverSet R) := by
    rw [sortCT_eq_append]; exact coverSet_definable R
  convert fibreAt_definable_extend S hR' a using 1
  ext z
  show z 0 ∈ Values.gammaPullback (radiiAt (coverSet R) a) ↔ Fin.append (vfValues a) z ∈ coverSet R
  rw [append_one_eq_snoc]
  constructor
  · rintro ⟨hRV, h0, t', ht', hv, ht'R⟩
    have hz0 : NonzeroRV (z 0) := ⟨hRV, h0⟩
    have hv' : cval t' ht' = cval (z 0) hz0 := hv
    rw [mem_coverSet R a t' ht'] at ht'R
    rw [mem_coverSet R a (z 0) hz0, ← hv']
    exact ht'R
  · intro hzR
    have hz0 : NonzeroRV (z 0) := by
      have := coverSet_nz R _ hzR; simpa only [Fin.snoc_last] using this
    exact ⟨hz0.1, hz0.2, z 0, hz0, rfl, hzR⟩

theorem mem_disc_self (a : Fin (m+1) → VFType (M := M)) (γ : Values.Gamma (M := M)) :
    a ∈ Disc a γ (vfUniv m) :=
  ⟨fun i => by rw [sub_self]; exact gamma_lt_vval_zero γ, vfValues_mem_vfUniv a⟩

/-- A polydisc `𝔬(b, h(b))` that contains `a` is contained in `𝔬(b, μ(b))`, so `h(b) ≥ μ(b) = μ(a)`. -/
theorem mu_le_of_mem_cover (R : DefRadius S A F) {a : Fin (m+1) → VFType (M := M)} {γ : Values.Gamma (M := M)}
    (h : γ ∈ radiiAt (coverSet R) a) : muG a ≤ γ := by
  obtain ⟨b, hbA, rfl, hab⟩ := (mem_radiiAt_cover R a γ).mp h
  have hμ : muG a = muG b := muG_eq_of_close a b (fun i =>
    lt_of_le_of_lt (show (muG b).val ≤ (R.h b).val from R.mu_le b hbA) (hab.1 i))
  rw [hμ]; exact R.mu_le b hbA

theorem self_mem_cover (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) (ha : vfValues a ∈ A) :
    R.h a ∈ radiiAt (coverSet R) a :=
  (mem_radiiAt_cover R a _).mpr ⟨a, ha, rfl, mem_disc_self a _⟩

/-- **The infimum defining `ι_f(a)` exists**: the set is definable over `S⟨a⟩`, nonempty and bounded below
by `μ(a)`. -/
theorem exists_inf_cover (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M))
    (hne : (radiiAt (coverSet R) a).Nonempty) :
    ∃ γ₀, FiniteThresholds.IsInfimum (radiiAt (coverSet R) a) γ₀ := by
  obtain ⟨δ, hδ⟩ := exists_lt (muG a)
  have hδn : δ ∉ radiiAt (coverSet R) a := fun h => absurd (mu_le_of_mem_cover R h) (not_le.mpr hδ)
  obtain ⟨c₀, hc₀⟩ := gamma_canonical_endpoint_exists S.C.model00 (S.extendVF a).base _
    (radiiAt_cover_definable R a) hne ⟨δ, hδn⟩
  rcases hc₀ with ⟨_, h⟩ | ⟨hnb, _⟩
  · exact ⟨c₀, h⟩
  · exact absurd ⟨muG a, fun γ hγ => mu_le_of_mem_cover R hγ⟩ hnb

/-- **`ι_f`** (Definition 4.5): `ι_f(a) = inf {h(b) : b ∈ A, a ∈ 𝔬(b, h(b))}`. -/
def iotaF (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) : Values.Gamma (M := M) :=
  if h : ∃ γ₀, FiniteThresholds.IsInfimum (radiiAt (coverSet R) a) γ₀ then h.choose else 1

theorem iotaF_spec (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) (ha : vfValues a ∈ A) :
    FiniteThresholds.IsInfimum (radiiAt (coverSet R) a) (iotaF R a) := by
  have h := exists_inf_cover R a ⟨_, self_mem_cover R a ha⟩
  simp only [iotaF, dite_eq_left h]
  exact h.choose_spec

theorem iotaF_le (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) (ha : vfValues a ∈ A) :
    iotaF R a ≤ R.h a :=
  (iotaF_spec R a ha).1 _ (self_mem_cover R a ha)

theorem mu_le_iotaF (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) (ha : vfValues a ∈ A) :
    muG a ≤ iotaF R a :=
  (iotaF_spec R a ha).2 _ (fun _ hγ => mu_le_of_mem_cover R hγ)

/-- Below a value `> ι_f(a)` there is a polydisc `𝔬(b, h(b))`, `b ∈ A`, containing `a`. -/
theorem exists_cover_lt (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) (ha : vfValues a ∈ A)
    {v : Values.GammaTop (M := M)} (hv : (iotaF R a).val < v) :
    ∃ b : Fin (m+1) → VFType (M := M), vfValues b ∈ A ∧ (R.h b).val < v ∧ a ∈ Disc b (R.h b) (vfUniv m) := by
  by_cases hinfty : v = Values.infinity
  · exact ⟨a, ha, by rw [hinfty]; exact gamma_val_lt_infinity _, mem_disc_self a _⟩
  · let δ : Values.Gamma (M := M) := ⟨v, hinfty⟩
    have hδ : iotaF R a < δ := hv
    by_contra hno
    push Not at hno
    have hlb : ∀ γ ∈ radiiAt (coverSet R) a, δ ≤ γ := by
      intro γ hγ
      obtain ⟨b, hbA, rfl, hb⟩ := (mem_radiiAt_cover R a γ).mp hγ
      exact le_of_not_gt (fun hlt => hno b hbA hlt hb)
    exact absurd ((iotaF_spec R a ha).2 δ hlb) (not_le.mpr hδ)

/-- The minimum over the coordinates of `min (v(xᵢ - aᵢ), v(x'ᵢ - aᵢ))`. -/
theorem exists_vmin (a x x' : Fin (m+1) → VFType (M := M)) :
    ∃ v : Values.GammaTop (M := M), (∀ i, v ≤ vval (x i - a i) ∧ v ≤ vval (x' i - a i)) ∧
      ∀ γ : Values.Gamma (M := M), (∀ i, γ.val < vval (x i - a i)) → (∀ i, γ.val < vval (x' i - a i)) → γ.val < v := by
  let w : Fin (m+1) → Values.GammaTop (M := M) := fun i => min (vval (x i - a i)) (vval (x' i - a i))
  refine ⟨Finset.univ.inf' Finset.univ_nonempty w, fun i => ⟨(Finset.inf'_le w (Finset.mem_univ i)).trans
    (min_le_left _ _), (Finset.inf'_le w (Finset.mem_univ i)).trans (min_le_right _ _)⟩, fun γ h h' =>
    (Finset.lt_inf'_iff _).mpr fun i _ => lt_min (h i) (h' i)⟩

/-- **`f` is constant on `𝔬(a, ι_f(a)) ∩ A`.** -/
theorem pairConst_iotaF (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) (ha : vfValues a ∈ A) :
    PairConst S F (Disc a (iotaF R a) A) := by
  intro x hx x' hx'
  obtain ⟨v, hv, hlt⟩ := exists_vmin a x x'
  obtain ⟨b, hbA, hbv, hab⟩ := exists_cover_lt R a ha (hlt _ hx.1 hx'.1)
  have hin : ∀ y : Fin (m+1) → VFType (M := M), (∀ i, v ≤ vval (y i - a i)) → vfValues y ∈ A →
      y ∈ Disc b (R.h b) A :=
    fun y hy hyA => ⟨fun i => by
      have he : y i - b i = (y i - a i) + (a i - b i) := by ring
      rw [he]; exact lt_vval_add (lt_of_lt_of_le hbv (hy i)) (hab.1 i), hyA⟩
  exact R.const b hbA x (hin x (fun i => (hv i).1) hx.2) x' (hin x' (fun i => (hv i).2) hx'.2)

/-- **`ι_f` is an `𝔬`-partition of `A`.** -/
theorem iotaF_partition (R : DefRadius S A F) (a a' : Fin (m+1) → VFType (M := M)) (ha : vfValues a ∈ A)
    (ha'A : vfValues a' ∈ A) (ha' : ∀ i, (iotaF R a).val < vval (a' i - a i)) : iotaF R a' = iotaF R a := by
  obtain ⟨r, hr, hrlt⟩ := exists_vmin a a' a'
  have hιr : (iotaF R a).val < r := hrlt _ ha' ha'
  -- a polydisc of radius below `r` contains `a` iff it contains `a'`
  have hswap : ∀ (b : Fin (m+1) → VFType (M := M)) (y y' : Fin (m+1) → VFType (M := M)),
      (∀ i, r ≤ vval (y' i - y i)) → (R.h b).val < r → y ∈ Disc b (R.h b) (vfUniv m) →
        y' ∈ Disc b (R.h b) (vfUniv m) := fun b y y' hyy hbr hy =>
    ⟨fun i => by
      have he : y' i - b i = (y' i - y i) + (y i - b i) := by ring
      rw [he]; exact lt_vval_add (lt_of_lt_of_le hbr (hyy i)) (hy.1 i), vfValues_mem_vfUniv y'⟩
  have haa : ∀ i, r ≤ vval (a' i - a i) := fun i => (hr i).1
  have ha'a : ∀ i, r ≤ vval (a i - a' i) := fun i => by rw [FourierSection3.vval_sub_comm]; exact (hr i).1
  obtain ⟨b₀, hb₀A, hb₀r, hab₀⟩ := exists_cover_lt R a ha hιr
  have hι'r : (iotaF R a').val < r := lt_of_le_of_lt
    (show (iotaF R a').val ≤ (R.h b₀).val from (iotaF_spec R a' ha'A).1 _
      ((mem_radiiAt_cover R a' _).mpr ⟨b₀, hb₀A, rfl, hswap b₀ a a' haa hb₀r hab₀⟩)) hb₀r
  apply le_antisymm
  · refine (iotaF_spec R a ha).2 _ (fun γ hγ => ?_)
    obtain ⟨b, hbA, rfl, hb⟩ := (mem_radiiAt_cover R a γ).mp hγ
    by_cases hbr : (R.h b).val < r
    · exact (iotaF_spec R a' ha'A).1 _ ((mem_radiiAt_cover R a' _).mpr ⟨b, hbA, rfl, hswap b a a' haa hbr hb⟩)
    · exact le_of_lt (show (iotaF R a').val < (R.h b).val from lt_of_lt_of_le hι'r (not_lt.mp hbr))
  · refine (iotaF_spec R a' ha'A).2 _ (fun γ hγ => ?_)
    obtain ⟨b, hbA, rfl, hb⟩ := (mem_radiiAt_cover R a' γ).mp hγ
    by_cases hbr : (R.h b).val < r
    · exact (iotaF_spec R a ha).1 _ ((mem_radiiAt_cover R a _).mpr ⟨b, hbA, rfl, hswap b a' a ha'a hbr hb⟩)
    · exact le_of_lt (show (iotaF R a).val < (R.h b).val from lt_of_lt_of_le hιr (not_lt.mp hbr))

/-- **The graph of `ι_f` is definable over `S`**: over `A` it is Section 3's `infSet` of `coverSet`. -/
theorem mem_infSet_cover (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) (ha : vfValues a ∈ A) (t : M)
    (ht : NonzeroRV t) : Fin.snoc (vfValues a) t ∈ infSet (coverSet R) ↔ cval t ht = iotaF R a := by
  rw [mem_infSet _ (coverSet_nz R) a t ht]
  exact ⟨fun h => FiniteThresholds.infimum_unique h (iotaF_spec R a ha), fun h => h ▸ iotaF_spec R a ha⟩

/-- The graph of `ι_f` on `A`. -/
def iotaGraph (R : DefRadius S A F) : Set (Fin (m+1+1) → M) :=
  infSet (coverSet R) ∩ {u | u ∘ Fin.castSucc ∈ A ∧ u ∈ sortedUniverse (sortCT m)}

theorem iotaGraph_definable (R : DefRadius S A F) (hA : DefinableOverBase S.base (fun _ => .vf) A) :
    DefinableOverBase S.base (sortCT m) (iotaGraph R) :=
  (infSet_definable S (coverSet R) (coverSet_definable R)).inter (hA.preimage_real (sortCT m) Fin.castSucc)

theorem mem_iotaGraph (R : DefRadius S A F) (a : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t) :
    Fin.snoc (vfValues a) t ∈ iotaGraph R ↔ vfValues a ∈ A ∧ cval t ht = iotaF R a := by
  have he : (Fin.snoc (vfValues a) t : Fin (m+1+1) → M) ∘ Fin.castSucc = vfValues a := by
    funext i; simp only [Function.comp_apply, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hinf, hA', -⟩
    rw [he] at hA'
    exact ⟨hA', (mem_infSet_cover R a hA' t ht).mp hinf⟩
  · rintro ⟨hA', hv⟩
    refine ⟨(mem_infSet_cover R a hA' t ht).mpr hv, by rw [he]; exact hA', fun k => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [sortCT, Fin.snoc_last]; exact ht.1
    · simp only [sortCT, Fin.snoc_castSucc]; exact (a i).property

/-! ### Lemma 4.8 -/

/-- The closed polydisc `𝔠(0, γ)`. -/
def closedPoly (m : ℕ) (γ : Values.Gamma (M := M)) : Set (Fin (m+1) → VFType (M := M)) :=
  {a | ∀ i, γ.val ≤ vval (a i)}

theorem closedPoly_raw_definable (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) :
    DefinableOverBase S.base (fun _ => .vf) (vfValues '' closedPoly m γ) := by
  have h1 := vfSet_raw_definable (closedVF S γ hγ)
  have h := DefinableOverBase.finite_iInter (B := S.base) (sn := fun _ : Fin (m+1) => SortTag.vf)
    (Finset.univ : Finset (Fin (m+1)))
    (fun i => {r : Fin (m+1) → M | r ∘ (fun _ : Fin 1 => i) ∈ vfValues '' (closedVF S γ hγ).carrier ∧
      r ∈ sortedUniverse (fun _ => SortTag.vf)})
    (fun i _ => h1.preimage_real (fun _ => SortTag.vf) (fun _ : Fin 1 => i))
  convert h using 1
  ext r
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨vfValues_mem_vfUniv a, fun i _ => ⟨⟨fun _ => a i, (mem_closedVF γ hγ _).mpr (ha i), rfl⟩,
      vfValues_mem_vfUniv a⟩⟩
  · rintro ⟨hr, hall⟩
    let a : Fin (m+1) → VFType (M := M) := fun i => ⟨r i, hr i⟩
    refine ⟨a, fun i => ?_, rfl⟩
    obtain ⟨⟨y, hy, hye⟩, -⟩ := hall i (Finset.mem_univ _)
    have hy0 : y 0 = a i := Subtype.ext (congrFun hye 0)
    have := (mem_closedVF γ hγ y).mp hy
    rwa [hy0] at this

theorem isClosed_closedPoly {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VFType (M := M)) G]
    (hv : ∀ x y : VFType (M := M), VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) (γ : Values.Gamma (M := M)) :
    IsClosed (closedPoly m γ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  refine Filter.mem_of_superset (DiamondIntegral.Section2.vfBall_mem_nhds hv y γ) (fun z hz hzA => hy fun i => ?_)
  have he : y i = z i - (z i - y i) := by ring
  rw [he]
  exact le_vval_sub (hzA i) (le_of_lt (hz i))

omit [M ⊨ Axioms.ACVF] in
theorem comp_finSumFinEquiv_symm {α : Type} {n : ℕ} (z : Fin n ⊕ Fin 1 → α) :
    z ∘ (finSumFinEquiv.symm : Fin (n+1) ≃ Fin n ⊕ Fin 1) = Fin.snoc (z ∘ Sum.inl) (z (.inr 0)) := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [Fin.snoc_last]
  · simp only [Function.comp_apply, Fin.snoc_castSucc]
    exact congrArg z (finSumFinEquiv_symm_apply_castAdd i)

theorem vfGammaGraph_iotaF (R : DefRadius S (vfUniv m) F) (A : Set (Fin (m+1) → VFType (M := M))) :
    DiamondIntegral.Section2.vfGammaGraph A (iotaF R) = (fun z => z ∘ finSumFinEquiv.symm) ⁻¹'
      (infSet (coverSet R) ∩ {u | u ∘ Fin.castSucc ∈ vfValues '' A ∧ u ∈ sortedUniverse (sortCT m)}) := by
  ext z
  simp only [Set.mem_preimage, comp_finSumFinEquiv_symm]
  constructor
  · rintro ⟨ht, x, hxA, hx, hv⟩
    rw [← hx]
    refine ⟨(mem_infSet_cover R x (vfValues_mem_vfUniv x) _ ht).mpr (by rw [← codeValue_eq_cval, hv]), ⟨x, hxA, ?_⟩, fun k => ?_⟩
    · funext i; simp [Fin.snoc_castSucc]
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [sortCT, Fin.snoc_last]; exact ht.1
      · simp only [sortCT, Fin.snoc_castSucc]; exact (x i).property
  · rintro ⟨hinf, ⟨x, hxA, hx⟩, -⟩
    have hxz : vfValues x = z ∘ Sum.inl := by
      rw [hx]; funext i; simp [Fin.snoc_castSucc]
    have ht : NonzeroRV (z (.inr 0)) := by
      have := hinf.1.2.1; simpa only [Fin.snoc_last] using this
    rw [← hxz] at hinf
    exact ⟨ht, x, hxA, hxz, by rw [codeValue_eq_cval _ ht]; exact (mem_infSet_cover R x (vfValues_mem_vfUniv x) _ ht).mp hinf⟩

/-- **Lemma 4.8** (local form): `ι_f` is bounded above on every closed polydisc `𝔠(0, γ)`, `γ ∈ Γ(S)`. -/
theorem lemma_4_8 (R : DefRadius S (vfUniv m) F) (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) :
    ∃ B : Values.Gamma (M := M), ∀ a ∈ closedPoly m γ, iotaF R a ≤ B := by
  letI : Valued (VFType (M := M)) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  obtain ⟨T₁, hT₁⟩ := exists_raw_definable (closedPoly_raw_definable (m := m) γ hγ)
  obtain ⟨T₂, hT₂⟩ := exists_raw_definable ((infSet_definable S (coverSet R) (coverSet_definable R)).inter
    ((closedPoly_raw_definable (m := m) γ hγ).preimage_real (sortCT m) Fin.castSucc))
  have hgraph : (T₁ ∪ T₂).Definable LRV (DiamondIntegral.Section2.vfGammaGraph (closedPoly m γ) (iotaF R)) := by
    rw [vfGammaGraph_iotaF]
    exact (hT₂.mono Set.subset_union_right).preimage_comp finSumFinEquiv.symm
  obtain ⟨-, B, hB⟩ := DiamondIntegral.Section2.lemma_2_53_vf S.C.model00 S.hc S.C.uncountable S.C.saturated
    Values.presentation_compatible (closedPoly m γ) (hT₁.mono Set.subset_union_left)
    (isClosed_closedPoly Values.presentation_compatible γ) ⟨γ, fun x hx i => hx i⟩ (iotaF R)
    (fun a _ x _ hx => iotaF_partition R a x (vfValues_mem_vfUniv a) (vfValues_mem_vfUniv x) hx) hgraph
  exact ⟨B, fun a ha => hB ⟨a, ha, rfl⟩⟩

/-- **The use of Lemma 4.8**: a function locally constant at every point and vanishing outside `𝔬(0, α)`,
`α ∈ Γ(S)`, is constant on `𝔬(a, β)` for every `a`, with one `β ∈ Γ`. -/
theorem uniform_const_of_locConst (hloc : ∀ c, LocConstAt S c F) {α : Values.Gamma (M := M)}
    (hα : α ∈ S.base.gamma) (hFX : XBound S α F) :
    ∃ β : Values.Gamma (M := M), ∀ a, PairConst S F (Disc a β (vfUniv m)) := by
  let R := (exists_defRadius_univ hloc).some
  obtain ⟨B, hB⟩ := lemma_4_8 R α hα
  refine ⟨max B α, fun a => ?_⟩
  by_cases ha : a ∈ closedPoly m α
  · exact PairConst.mono (Disc.anti ((hB a ha).trans (le_max_left _ _))) (pairConst_iotaF R a (vfValues_mem_vfUniv a))
  · obtain ⟨i, hi⟩ : ∃ i, vval (a i) < α.val := by
      by_contra h; push Not at h; exact ha h
    have hzero : ∀ x ∈ Disc a (max B α) (vfUniv m), ∀ d, F.value (Fin.snoc x d) = 0 := by
      intro x hx d
      apply hFX
      intro hall
      have h1 : α.val < vval (x i) := by simpa only [Fin.snoc_castSucc] using hall i
      have h2 : α.val < vval (x i - a i) :=
        lt_of_le_of_lt (show α.val ≤ (max B α).val from le_max_right B α) (hx.1 i)
      have he : a i = x i - (x i - a i) := by ring
      have : α.val ≤ vval (a i) := by rw [he]; exact le_vval_sub (le_of_lt h1) (le_of_lt h2)
      exact absurd hi (not_lt.mpr this)
    have k : ∀ y ∈ Disc a (max B α) (vfUniv m), ∀ (c : VFType (M := M)) (U : Setting M)
        (g : (S.extendVF (Fin.snoc y c)).Le U), krcExt g (F.value (Fin.snoc y c)) = 0 :=
      fun y hy c U g => (congrArg (krcExt g) (hzero y hy c)).trans (map_zero _)
    intro x hx x' hx' d e _ T h₁ h₂ h₃ h₄
    calc _ = (0 : T.KRC) - 0 := congrArg₂ (· - ·) (k x hx d T h₁) (k x' hx' d T h₂)
      _ = _ := (congrArg₂ (· - ·) (k x hx (d - e) T h₃) (k x' hx' (d - e) T h₄)).symm

end FourierSection4
