import FourierSection4.UniformRadiusRel

/-!
# The `𝔬`-partition `μ` of Definition 4.5

`μ(a) = min {v(a₁), …, v(aₙ), 0}` for `a ∈ VFⁿ` (`muG`). It is an `𝔬`-partition of `VFⁿ`
(`muG_eq_of_close`: `μ(a) = μ(b)` for `a ∈ 𝔬(b, μ(b))`), and its graph is definable over `S` (`muGraph`,
`muGraph_definable`, `mem_muGraph`). In Definition 4.5 a radius of constancy `h` is taken with `h ≥ μ`, which
bounds from below the radii of the polydiscs `𝔬(b, h(b))` containing a given point.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open SpecialTransformations.Section5 (rvCode rvCode_eq rvCode_definable rawProj)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {m : ℕ}

/-! ### The function `μ` -/

/-- `μ(a) = min {v(a₁), …, v(aₙ), 0}`. -/
def muG (a : Fin (m+1) → VFType (M := M)) : Values.Gamma (M := M) :=
  ⟨Finset.univ.inf' Finset.univ_nonempty (fun i => min (vval (a i)) (1 : Values.Gamma (M := M)).val),
    ne_of_lt (lt_of_le_of_lt ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin (m+1)))).trans (min_le_right _ _))
      (gamma_val_lt_infinity 1))⟩

theorem muG_le_one (a : Fin (m+1) → VFType (M := M)) : muG a ≤ 1 :=
  show (muG a).val ≤ (1 : Values.Gamma (M := M)).val from
    (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (m+1)))).trans (min_le_right _ _)

theorem muG_le_vval (a : Fin (m+1) → VFType (M := M)) (i : Fin (m+1)) : (muG a).val ≤ vval (a i) :=
  (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _)

theorem le_muG {a : Fin (m+1) → VFType (M := M)} {γ : Values.Gamma (M := M)} (h1 : γ ≤ 1)
    (h : ∀ i, γ.val ≤ vval (a i)) : γ ≤ muG a :=
  show γ.val ≤ (muG a).val from (Finset.le_inf'_iff Finset.univ_nonempty
    (fun i => min (vval (a i)) (1 : Values.Gamma (M := M)).val)).mpr fun i _ => le_min (h i) h1

/-- `μ(a)` is `0` or one of the `v(aᵢ)`. -/
theorem muG_attained (a : Fin (m+1) → VFType (M := M)) : muG a = 1 ∨ ∃ i, vval (a i) = (muG a).val := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => min (vval (a i)) (1 : Values.Gamma (M := M)).val)
  have hi' : (muG a).val = min (vval (a i)) (1 : Values.Gamma (M := M)).val := hi
  rcases min_choice (vval (a i)) (1 : Values.Gamma (M := M)).val with h | h
  · exact Or.inr ⟨i, (hi'.trans h).symm⟩
  · exact Or.inl (Subtype.ext (hi'.trans h))

/-- **`μ` is an `𝔬`-partition of `VFⁿ`.** -/
theorem muG_eq_of_close (a b : Fin (m+1) → VFType (M := M)) (h : ∀ i, (muG b).val < vval (a i - b i)) :
    muG a = muG b := by
  apply le_antisymm
  · rcases muG_attained b with h1 | ⟨i, hi⟩
    · rw [h1]; exact muG_le_one a
    · have hle : vval (a i) ≤ (muG b).val := by
        by_contra hlt
        have hlt' : (muG b).val < vval (a i) := lt_of_not_ge hlt
        have h2 : (muG b).val < vval (b i - a i) := by rw [FourierSection3.vval_sub_comm]; exact h i
        have h3 := lt_vval_add hlt' h2
        have he : a i + (b i - a i) = b i := by ring
        rw [he, hi] at h3
        exact lt_irrefl _ h3
      exact show (muG a).val ≤ (muG b).val from (muG_le_vval a i).trans hle
  · refine le_muG (muG_le_one b) (fun i => ?_)
    have he : a i = b i + (a i - b i) := by ring
    have := le_vval_add (muG_le_vval b i) (le_of_lt (h i))
    rwa [← he] at this

/-! ### Codes of radii `≤ 0`, and comparison of `v(x)` with a code -/

/-- The nonzero codes `t` with `vrv(t) ≤ 0`. -/
def leOneCodes : Set M :=
  {t | NonzeroRV t ∧ t ∉ badLower (Values.gammaPullback {(1 : Values.Gamma (M := M))})}

theorem mem_leOneCodes (t : M) (ht : NonzeroRV t) : t ∈ leOneCodes ↔ cval t ht ≤ 1 := by
  obtain ⟨u, hu, hu1⟩ := exists_cval (1 : Values.Gamma (M := M))
  constructor
  · rintro ⟨-, hn⟩
    by_contra hlt
    apply hn
    refine ⟨ht.1, u, mem_gammaPullback_singleton.mpr ⟨hu, congrArg Subtype.val hu1⟩, ?_⟩
    intro hle
    apply hlt
    rw [← hu1]
    exact (cval_le_iff t u ht hu).mpr hle
  · intro h1
    refine ⟨ht, ?_⟩
    rintro ⟨-, s, hs, hn⟩
    obtain ⟨hs', hsv⟩ := mem_gammaPullback_singleton.mp hs
    apply hn
    have hs1 : cval s hs' = 1 := Subtype.ext hsv
    refine (cval_le_iff t s ht hs').mp ?_
    rw [hs1]; exact h1

variable (S) in
theorem leOneCodes_definable : DefinableAtBase S.base .rv (leOneCodes (M := M)) := by
  have hNZ : DefinableAtBase S.base .rv {x | NonzeroRV x} :=
    real_definableAtBase S.base .rv _ (nonzero_rv_sorted_definable S.base.real)
  have hB := badLower_definable_base S.base _ (gamma_name_definable S.base 1 S.gamma_one_mem)
  have h := DefinableOverBase.sdiff hNZ hB
  change DefinableOverBase S.base (fun _ : Fin 1 => SortTag.rv) {z | z 0 ∈ leOneCodes}
  convert h using 1
  ext z
  exact Iff.rfl

/-- The pairs `(t, x)` with `rv(x) ≤ t`, i.e. `v(x) ≤ vrv t`. -/
def leCodeRaw : Set (Fin (1 + 1) → M) :=
  {w | ![rvCode (w (Fin.natAdd 1 0)), w (Fin.castAdd 1 0)] ∈
      {z : Fin 2 → M | (∀ i, iRV (z i)) ∧ iLe (z 0) (z 1)} ∧
    w ∈ sortedUniverse (Fin.append (fun _ : Fin 1 => SortTag.rv) (fun _ : Fin 1 => SortTag.vf))}

theorem leCodeRaw_definable : DefinableOverBase S.base
    (Fin.append (fun _ : Fin 1 => SortTag.rv) (fun _ : Fin 1 => SortTag.vf)) (leCodeRaw (M := M)) :=
  DefinableOverBase.preimage_real_map (lePair_definable S.base) _
    (fun w => ![rvCode (w (Fin.natAdd 1 0)), w (Fin.castAdd 1 0)])
    (fun j => by
      fin_cases j
      · exact rvCode_definable S.base.real _
      · exact rawProj S.base.real _)

/-- The pair `(t, x)`. -/
abbrev tx1 (t : M) (x : VFType (M := M)) : Fin (1 + 1) → M :=
  Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => x.val)

omit [M ⊨ Axioms.ACVF] in
theorem tx1_sorted (t : M) (ht : NonzeroRV t) (x : VFType (M := M)) :
    tx1 t x ∈ sortedUniverse (Fin.append (fun _ : Fin 1 => SortTag.rv) (fun _ : Fin 1 => SortTag.vf)) := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [tx1, Fin.append_left]; exact ht.1
  · simp only [tx1, Fin.append_right]; exact x.property

theorem mem_geCodeRaw (t : M) (ht : NonzeroRV t) (x : VFType (M := M)) :
    tx1 t x ∈ geCodeRaw ↔ (cval t ht).val ≤ vval x := by
  have hle : (cval t ht).val ≤ vval x ↔ iLe t (CanonicalRV.encodedRv x).val :=
    not_lt.symm.trans ((vval_lt_iff_not_iLe t ht x).not.trans not_not)
  rw [hle]
  have e0 : tx1 t x (Fin.castAdd 1 0) = t := by simp only [tx1, Fin.append_left]
  have e1 : rvCode (tx1 t x (Fin.natAdd 1 0)) = (CanonicalRV.encodedRv x).val := by
    simp only [tx1, Fin.append_right]; exact rvCode_eq _ x.property
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    change iLe (tx1 t x (Fin.castAdd 1 0)) (rvCode (tx1 t x (Fin.natAdd 1 0))) at h
    rwa [e0, e1] at h
  · intro h
    refine ⟨⟨fun i => ?_, ?_⟩, tx1_sorted t ht x⟩
    · fin_cases i
      · show iRV (tx1 t x (Fin.castAdd 1 0)); rw [e0]; exact ht.1
      · show iRV (rvCode (tx1 t x (Fin.natAdd 1 0))); rw [e1]; exact (CanonicalRV.encodedRv x).property
    · show iLe (tx1 t x (Fin.castAdd 1 0)) (rvCode (tx1 t x (Fin.natAdd 1 0)))
      rw [e0, e1]; exact h

theorem mem_leCodeRaw (t : M) (ht : NonzeroRV t) (x : VFType (M := M)) :
    tx1 t x ∈ leCodeRaw ↔ vval x ≤ (cval t ht).val := by
  have hle : vval x ≤ (cval t ht).val ↔ iLe (CanonicalRV.encodedRv x).val t :=
    not_lt.symm.trans ((lt_vval_iff_not_iLe t ht x).not.trans not_not)
  rw [hle]
  have e0 : tx1 t x (Fin.castAdd 1 0) = t := by simp only [tx1, Fin.append_left]
  have e1 : rvCode (tx1 t x (Fin.natAdd 1 0)) = (CanonicalRV.encodedRv x).val := by
    simp only [tx1, Fin.append_right]; exact rvCode_eq _ x.property
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    change iLe (rvCode (tx1 t x (Fin.natAdd 1 0))) (tx1 t x (Fin.castAdd 1 0)) at h
    rwa [e0, e1] at h
  · intro h
    refine ⟨⟨fun i => ?_, ?_⟩, tx1_sorted t ht x⟩
    · fin_cases i
      · show iRV (rvCode (tx1 t x (Fin.natAdd 1 0))); rw [e1]; exact (CanonicalRV.encodedRv x).property
      · show iRV (tx1 t x (Fin.castAdd 1 0)); rw [e0]; exact ht.1
    · show iLe (rvCode (tx1 t x (Fin.natAdd 1 0))) (tx1 t x (Fin.castAdd 1 0))
      rw [e0, e1]; exact h

/-! ### The graph of `μ` -/

/-- `(a, t) ↦ (t, aᵢ)`, on indices. -/
def txIdx (i : Fin (m+1)) : Fin (1 + 1) → Fin (m+1+1) :=
  Fin.append (fun _ : Fin 1 => Fin.last (m+1)) (fun _ : Fin 1 => i.castSucc)

omit [M ⊨ Axioms.ACVF] in
theorem snoc_comp_txIdx (a : Fin (m+1) → VFType (M := M)) (t : M) (i : Fin (m+1)) :
    (Fin.snoc (vfValues a) t : Fin (m+1+1) → M) ∘ txIdx i = tx1 t (a i) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [Function.comp_apply, txIdx, tx1, Fin.append_left, Fin.snoc_last]
  · simp only [Function.comp_apply, txIdx, tx1, Fin.append_right, Fin.snoc_castSucc, vfValues]

/-- The pairs `(a, t)` with `vrv t ≤ v(aᵢ)`. -/
def geAt (i : Fin (m+1)) : Set (Fin (m+1+1) → M) :=
  {u | u ∘ txIdx i ∈ geCodeRaw ∧ u ∈ sortedUniverse (sortCT m)}

/-- The pairs `(a, t)` with `v(aᵢ) ≤ vrv t`. -/
def leAt (i : Fin (m+1)) : Set (Fin (m+1+1) → M) :=
  {u | u ∘ txIdx i ∈ leCodeRaw ∧ u ∈ sortedUniverse (sortCT m)}

/-- The pairs `(a, t)` with `vrv t ≤ 0`. -/
def leOneAt (m : ℕ) : Set (Fin (m+1+1) → M) :=
  {u | u ∘ (fun _ : Fin 1 => Fin.last (m+1)) ∈ {z : Fin 1 → M | z 0 ∈ leOneCodes} ∧ u ∈ sortedUniverse (sortCT m)}

/-- The pairs `(a, t)` with `vrv t ≥ 0`. -/
def geOneAt (m : ℕ) : Set (Fin (m+1+1) → M) :=
  {u | u ∘ (fun _ : Fin 1 => Fin.last (m+1)) ∈ {z : Fin 1 → M | z 0 ∈ geOneCodes} ∧ u ∈ sortedUniverse (sortCT m)}

/-- **The graph of `μ`**: the pairs `(a, t)` with `vrv t = μ(a)`. -/
def muGraph (m : ℕ) : Set (Fin (m+1+1) → M) :=
  ({u | u ∈ sortedUniverse (sortCT m) ∧ ∀ i ∈ (Finset.univ : Finset (Fin (m+1))), u ∈ geAt i} ∩ leOneAt m) ∩
    (geOneAt m ∪ ⋃ i ∈ (Finset.univ : Finset (Fin (m+1))), leAt i)

variable (S) in
theorem muGraph_definable (m : ℕ) : DefinableOverBase S.base (sortCT m) (muGraph (M := M) m) := by
  have h1 := DefinableOverBase.finite_iInter (B := S.base) (sn := sortCT m)
    (Finset.univ : Finset (Fin (m+1))) (fun i => geAt (M := M) i)
    (fun i _ => (geCodeRaw_definable (S := S)).preimage_real (sortCT m) (txIdx i))
  have h2 : DefinableOverBase S.base (sortCT m) (leOneAt (M := M) m) :=
    (leOneCodes_definable S).preimage_real (sortCT m) (fun _ : Fin 1 => Fin.last (m+1))
  have h3 : DefinableOverBase S.base (sortCT m) (geOneAt (M := M) m) :=
    (geOneCodes_definable S).preimage_real (sortCT m) (fun _ : Fin 1 => Fin.last (m+1))
  have h4 := DefinableOverBase.finite_iUnion (B := S.base) (sn := sortCT m)
    (Finset.univ : Finset (Fin (m+1))) (fun i => leAt (M := M) i)
    (fun i _ => (leCodeRaw_definable (S := S)).preimage_real (sortCT m) (txIdx i))
  exact (h1.inter h2).inter (h3.union h4)

omit [M ⊨ Axioms.ACVF] in
theorem snoc_sorted (a : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t) :
    (Fin.snoc (vfValues a) t : Fin (m+1+1) → M) ∈ sortedUniverse (sortCT m) := by
  intro k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [sortCT, Fin.snoc_last]; exact ht.1
  · simp only [sortCT, Fin.snoc_castSucc]; exact (a i).property

theorem mem_muGraph (a : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t) :
    Fin.snoc (vfValues a) t ∈ muGraph m ↔ cval t ht = muG a := by
  have hs := snoc_sorted a t ht
  have hlast : ((Fin.snoc (vfValues a) t : Fin (m+1+1) → M) ∘ (fun _ : Fin 1 => Fin.last (m+1))) 0 = t := by
    simp only [Function.comp_apply, Fin.snoc_last]
  have hge : ∀ i, (Fin.snoc (vfValues a) t : Fin (m+1+1) → M) ∈ geAt i ↔ (cval t ht).val ≤ vval (a i) := fun i => by
    show (_ ∘ txIdx i ∈ geCodeRaw ∧ _) ↔ _
    rw [snoc_comp_txIdx, mem_geCodeRaw t ht]
    exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
  have hle : ∀ i, (Fin.snoc (vfValues a) t : Fin (m+1+1) → M) ∈ leAt i ↔ vval (a i) ≤ (cval t ht).val := fun i => by
    show (_ ∘ txIdx i ∈ leCodeRaw ∧ _) ↔ _
    rw [snoc_comp_txIdx, mem_leCodeRaw t ht]
    exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
  have hle1 : (Fin.snoc (vfValues a) t : Fin (m+1+1) → M) ∈ leOneAt m ↔ cval t ht ≤ 1 := by
    show (((Fin.snoc (vfValues a) t : Fin (m+1+1) → M) ∘ (fun _ : Fin 1 => Fin.last (m+1))) 0 ∈ leOneCodes ∧ _) ↔ _
    rw [hlast, mem_leOneCodes t ht]
    exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
  have hge1 : (Fin.snoc (vfValues a) t : Fin (m+1+1) → M) ∈ geOneAt m ↔ 1 ≤ cval t ht := by
    show (((Fin.snoc (vfValues a) t : Fin (m+1+1) → M) ∘ (fun _ : Fin 1 => Fin.last (m+1))) 0 ∈ geOneCodes ∧ _) ↔ _
    rw [hlast, mem_geOneCodes t ht]
    exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
  constructor
  · rintro ⟨⟨⟨-, hall⟩, h1⟩, h3⟩
    have hall' : ∀ i, (cval t ht).val ≤ vval (a i) := fun i => (hge i).mp (hall i (Finset.mem_univ i))
    have h1' := hle1.mp h1
    apply le_antisymm (le_muG h1' hall')
    rcases h3 with h3 | h3
    · exact (muG_le_one a).trans (hge1.mp h3)
    · obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.mp h3
      exact show (muG a).val ≤ (cval t ht).val from (muG_le_vval a i).trans ((hle i).mp hi)
  · intro he
    refine ⟨⟨⟨hs, fun i _ => (hge i).mpr (by rw [he]; exact muG_le_vval a i)⟩,
      hle1.mpr (by rw [he]; exact muG_le_one a)⟩, ?_⟩
    rcases muG_attained a with h | ⟨i, hi⟩
    · exact Or.inl (hge1.mpr (by rw [he, h]))
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, (hle i).mpr (by rw [he, hi])⟩)

theorem muGraph_nz : ∀ u ∈ muGraph (M := M) m, NonzeroRV (u (Fin.last _)) := by
  rintro u ⟨⟨-, h1⟩, -⟩
  exact h1.1.1

end FourierSection4
