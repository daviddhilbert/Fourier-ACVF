import FourierSection3.DiscFamilies
import Section3.GammaThresholdGeometry

/-!
# A definable radius of constancy

**Theorem** (`exists_definable_radius`; the definable radius of constancy of Definition 4.5, with
constancy meaning `f(x) = f(x')` in `KCC_{x,x'}`, `PairConst`). Let `F` represent
`f ∈ fn(VF^{m+1}, KCC)` and let `A, C ⊆ VF^{m+1}` be definable over `S`. If for every `c ∈ C` the
function `f` is constant on `𝔬(c, γ) ∩ A` for some `γ ∈ Γ`, then there is a function `h : C → Γ` whose
graph is definable over `S` such that `f` is constant on `𝔬(c, h(c)) ∩ A` for every `c ∈ C`.

Proof.
1. The tuples `(x, x', d, e)` at which the equality defining constancy holds form a union of sets
   `valid i` definable over `S` (`pairEq_iff_valid`).
2. For `c ∈ C` with radius `γ`, the tuples over `𝔬(c, γ) ∩ A` form a set definable over `S`, `c` and a
   code of `γ`; by compactness (`gamma_finite_witnesses`) finitely many `valid i` cover it.
3. For a finite union `E` of the `valid i`, the pairs `(c, t)` such that all tuples over
   `𝔬(c, vrv t) ∩ A` lie in `E` form a set definable over `S` (`radSet_definable`). By compactness over
   `C`, one finite union `E*` serves all `c ∈ C`.
4. For `c ∈ C` the set `R_c` of radii `ρ ≥ 0` such that all tuples over `𝔬(c, ρ) ∩ A` lie in `E*` is
   nonempty, closed upwards and definable over `S⟨c⟩`. By o-minimality of `Γ`
   (`gamma_canonical_endpoint_exists`) it has an infimum `h(c) ∈ Γ`, and the graph of `c ↦ inf R_c`
   is definable over `S` (`infSet_definable`). Two points of `𝔬(c, h(c)) ∩ A` lie in a common
   `𝔬(c, ρ)` with `ρ ∈ R_c`, so `f` is constant on `𝔬(c, h(c)) ∩ A`.

**Corollary** (`exists_base_radius`). If `a ∈ VF(S)^{m+1}` and `f` is constant on `𝔬(a, γ₀) ∩ A` for
some `γ₀ ∈ Γ`, then `f` is constant on `𝔬(a, ρ) ∩ A` for some `ρ ∈ Γ(S)`: apply the theorem to
`C = {a}`; `h(a)` is definable over `S`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {m : ℕ}

/-! ### Codes of radii `≥ 0` -/

/-- The nonzero codes `t` with `vrv(t) ≥ 0`. -/
def geOneCodes : Set M :=
  {t | NonzeroRV t ∧ t ∉ badUpper (Values.gammaPullback {(1 : Values.Gamma (M := M))})}

theorem mem_geOneCodes (t : M) (ht : NonzeroRV t) : t ∈ geOneCodes ↔ 1 ≤ cval t ht := by
  obtain ⟨u, hu, hu1⟩ := exists_cval (1 : Values.Gamma (M := M))
  constructor
  · rintro ⟨-, hn⟩
    by_contra hlt
    apply hn
    refine ⟨ht.1, u, ?_, ?_⟩
    · exact mem_gammaPullback_singleton.mpr ⟨hu, congrArg Subtype.val hu1⟩
    · intro hle
      exact hlt (hu1 ▸ (cval_le_iff u t hu ht).mpr hle)
  · intro h1
    refine ⟨ht, ?_⟩
    rintro ⟨-, s, hs, hn⟩
    obtain ⟨hs', hsv⟩ := mem_gammaPullback_singleton.mp hs
    apply hn
    have hs1 : cval s hs' = 1 := Subtype.ext hsv
    exact (cval_le_iff s t hs' ht).mp (hs1 ▸ h1)

variable (S : Setting M)

theorem geOneCodes_definable : DefinableAtBase S.base .rv (geOneCodes (M := M)) := by
  have hNZ : DefinableAtBase S.base .rv {x | NonzeroRV x} :=
    real_definableAtBase S.base .rv _ (nonzero_rv_sorted_definable S.base.real)
  have hB := badUpper_definable_base S.base _ (gamma_name_definable S.base 1 S.gamma_one_mem)
  have h := DefinableOverBase.sdiff hNZ hB
  change DefinableOverBase S.base (fun _ : Fin 1 => SortTag.rv) {z | z 0 ∈ geOneCodes}
  convert h using 1
  ext z
  exact Iff.rfl

/-! ### Lower bounds and infima of families of radii -/

/-- The sorts of `(c, s, t)`. -/
abbrev sortCST (m : ℕ) : Fin (m+1+1+1) → SortTag := Fin.snoc (sortCT m) SortTag.rv

/-- `(c, s, t) ↦ (c, t)`. -/
def dropMid (m : ℕ) : Fin (m+1+1) → Fin (m+1+1+1) := Fin.lastCases (Fin.last _) (fun i => i.castSucc.castSucc)

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_dropMid (y : Fin (m+1+1+1) → M) :
    y ∘ dropMid m = Fin.snoc (fun i => y i.castSucc.castSucc) (y (Fin.last _)) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Function.comp_apply, dropMid, Fin.lastCases_last, Fin.snoc_last]
  · simp only [Function.comp_apply, dropMid, Fin.lastCases_castSucc, Fin.snoc_castSucc]

/-- The pairs `(c, s)` with `s` a nonzero code of a lower bound of `{vrv t : (c, t) ∈ R}`. -/
def lbSet (R : Set (Fin (m+1+1) → M)) : Set (Fin (m+1+1) → M) :=
  {u | u ∈ sortedUniverse (sortCT m) ∧ NonzeroRV (u (Fin.last _)) ∧
    ∀ t, iRV t → Fin.snoc (fun i => u i.castSucc) t ∈ R → iLe (u (Fin.last _)) t}

/-- The pairs `(c, s)` with `s` a nonzero code of the infimum of `{vrv t : (c, t) ∈ R}`. -/
def infSet (R : Set (Fin (m+1+1) → M)) : Set (Fin (m+1+1) → M) :=
  {u | u ∈ lbSet R ∧ ∀ s, iRV s → Fin.snoc (fun i => u i.castSucc) s ∈ lbSet R → iLe s (u (Fin.last _))}

/-- The universal closure over a last `RV` coordinate of the condition `(c, t) ∈ R → P(s, t)`. -/
theorem forall_last_imp (R : Set (Fin (m+1+1) → M)) (hR : DefinableOverBase S.base (sortCT m) R)
    (Q : Set (Fin 2 → M)) (hQ : DefinableOverBase S.base (fun _ => .rv) Q) :
    DefinableOverBase S.base (sortCT m) {u | u ∈ sortedUniverse (sortCT m) ∧
      ∀ t, iRV t → Fin.snoc (fun i => u i.castSucc) t ∈ R → ![u (Fin.last _), t] ∈ Q} := by
  let sA := sortCST m
  have hR' := hR.preimage_real sA (dropMid m)
  have hQc := hQ.compl.preimage_real sA ![Fin.castSucc (Fin.last (m+1)), Fin.last (m+1+1)]
  have hU : DefinableOverBase S.base sA (sortedUniverse sA) :=
    real_definableOverBase S.base sA _ (sortedUniverse_definable S.base.real sA)
  have hA := (hU.sdiff (hR'.inter hQc)).forall_last
  have hs1 : sA ∘ Fin.castSucc = sortCT m := by
    funext j; simp only [sA, sortCST, Function.comp_apply, Fin.snoc_castSucc]
  have hs2 : sA (Fin.last _) = SortTag.rv := by simp only [sA, sortCST, Fin.snoc_last]
  rw [hs1] at hA
  convert hA using 1
  ext u
  have hsn : ∀ t, (Fin.snoc u t : Fin (m+1+1+1) → M) ∘ dropMid m = Fin.snoc (fun i => u i.castSucc) t := by
    intro t; rw [comp_dropMid]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hpair : ∀ t, (Fin.snoc u t : Fin (m+1+1+1) → M) ∘ ![Fin.castSucc (Fin.last (m+1)), Fin.last (m+1+1)] =
      ![u (Fin.last _), t] := by
    intro t; funext k; fin_cases k <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨hu, hall⟩
    refine ⟨hu, fun t ht => ?_⟩
    rw [hs2] at ht
    have hsorted : (Fin.snoc u t : Fin (m+1+1+1) → M) ∈ sortedUniverse sA := by
      intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [sA, sortCST, Fin.snoc_last]; exact ht
      · simp only [sA, sortCST, Fin.snoc_castSucc]; exact hu i
    refine ⟨hsorted, ?_⟩
    rintro ⟨⟨hRm, -⟩, ⟨⟨-, hQn⟩, -⟩⟩
    rw [hsn] at hRm
    rw [hpair] at hQn
    exact hQn (hall t ht hRm)
  · rintro ⟨hu, hall⟩
    refine ⟨hu, fun t ht hRt => ?_⟩
    have h := hall t (by rw [hs2]; exact ht)
    by_contra hQ'
    apply h.2
    have hsorted := h.1
    refine ⟨⟨by rw [hsn]; exact hRt, hsorted⟩, ⟨⟨?_, by rw [hpair]; exact hQ'⟩, hsorted⟩⟩
    rw [hpair]
    intro k
    fin_cases k
    · have := hu (Fin.last _)
      simp only [sortCT, Fin.snoc_last] at this
      exact this
    · exact ht

theorem lbSet_definable (R : Set (Fin (m+1+1) → M)) (hR : DefinableOverBase S.base (sortCT m) R) :
    DefinableOverBase S.base (sortCT m) (lbSet R) := by
  have hLe : DefinableOverBase S.base (fun _ : Fin 2 => SortTag.rv)
      {z : Fin 2 → M | (∀ i, iRV (z i)) ∧ iLe (z 0) (z 1)} := by
    have hNL := real_definableOverBase S.base _ _ (not_le_pair_definable S.base.real)
    have hU : DefinableOverBase S.base (fun _ : Fin 2 => SortTag.rv) (sortedUniverse fun _ => .rv) :=
      real_definableOverBase S.base _ _ (sortedUniverse_definable S.base.real _)
    convert hU.sdiff hNL using 1
    ext z
    constructor
    · rintro ⟨hz, hle⟩
      exact ⟨hz, fun h => h.2 hle⟩
    · rintro ⟨hz, hn⟩
      exact ⟨hz, by by_contra h; exact hn ⟨hz, h⟩⟩
  have h1 := forall_last_imp S R hR _ hLe
  have hNZ : DefinableAtBase S.base .rv {x | NonzeroRV x} :=
    real_definableAtBase S.base .rv _ (nonzero_rv_sorted_definable S.base.real)
  have h2 := DefinableOverBase.preimage_real hNZ (sortCT m) (fun _ : Fin 1 => Fin.last (m+1))
  convert h1.inter h2 using 1
  ext u
  constructor
  · rintro ⟨hu, h0, hall⟩
    refine ⟨⟨hu, fun t ht hRt => ⟨fun k => ?_, ?_⟩⟩, ⟨h0, hu⟩⟩
    · fin_cases k
      · exact h0.1
      · exact ht
    · exact hall t ht hRt
  · rintro ⟨⟨hu, hall⟩, ⟨h0, -⟩⟩
    exact ⟨hu, h0, fun t ht hRt => (hall t ht hRt).2⟩

theorem infSet_definable (R : Set (Fin (m+1+1) → M)) (hR : DefinableOverBase S.base (sortCT m) R) :
    DefinableOverBase S.base (sortCT m) (infSet R) := by
  have hLB := lbSet_definable S R hR
  have hGe : DefinableOverBase S.base (fun _ : Fin 2 => SortTag.rv)
      {z : Fin 2 → M | (∀ i, iRV (z i)) ∧ iLe (z 1) (z 0)} := by
    have hNL := (real_definableOverBase S.base _ _ (not_le_pair_definable S.base.real)).preimage_real
      (fun _ : Fin 2 => SortTag.rv) ![1, 0]
    have hU : DefinableOverBase S.base (fun _ : Fin 2 => SortTag.rv) (sortedUniverse fun _ => .rv) :=
      real_definableOverBase S.base _ _ (sortedUniverse_definable S.base.real _)
    convert hU.sdiff hNL using 1
    ext z
    constructor
    · rintro ⟨hz, hle⟩
      refine ⟨hz, fun h => h.1.2 ?_⟩
      simpa using hle
    · rintro ⟨hz, hn⟩
      refine ⟨hz, ?_⟩
      by_contra h
      refine hn ⟨⟨fun i => ?_, h⟩, hz⟩
      fin_cases i
      · exact hz 1
      · exact hz 0
  have h1 := forall_last_imp S (lbSet R) hLB _ hGe
  convert hLB.inter h1 using 1
  ext u
  constructor
  · rintro ⟨hu, hall⟩
    refine ⟨hu, hu.1, fun s hs hsR => ⟨fun k => ?_, ?_⟩⟩
    · fin_cases k
      · exact hu.2.1.1
      · exact hs
    · exact hall s hs hsR
  · rintro ⟨hu, -, hall⟩
    exact ⟨hu, fun s hs hsR => (hall s hs hsR).2⟩

/-! ### Semantics of the infimum -/

variable {S}

/-- The radii `{vrv t : (c, t) ∈ R}` at `c`. -/
def radiiAt (R : Set (Fin (m+1+1) → M)) (c : Fin (m+1) → VFType (M := M)) : Set (Values.Gamma (M := M)) :=
  {γ | ∃ (t : M) (ht : NonzeroRV t), cval t ht = γ ∧ Fin.snoc (vfValues c) t ∈ R}

theorem mem_lbSet (R : Set (Fin (m+1+1) → M)) (hRnz : ∀ u ∈ R, NonzeroRV (u (Fin.last _)))
    (c : Fin (m+1) → VFType (M := M)) (s : M) (hs : NonzeroRV s) :
    Fin.snoc (vfValues c) s ∈ lbSet R ↔ ∀ γ ∈ radiiAt R c, cval s hs ≤ γ := by
  have hc : (fun i => (Fin.snoc (vfValues c) s : Fin (m+1+1) → M) i.castSucc) = vfValues c := by
    funext i; simp only [Fin.snoc_castSucc]
  have hl : (Fin.snoc (vfValues c) s : Fin (m+1+1) → M) (Fin.last _) = s := by simp only [Fin.snoc_last]
  simp only [lbSet, Set.mem_ofPred_eq, hc, hl]
  constructor
  · rintro ⟨-, -, hall⟩ γ ⟨t, ht, rfl, htR⟩
    exact (cval_le_iff s t hs ht).mpr (hall t ht.1 htR)
  · intro h
    refine ⟨fun k => ?_, hs, fun t _ htR => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [sortCT, Fin.snoc_last]; exact hs.1
      · simp only [sortCT, Fin.snoc_castSucc]; exact (c i).property
    · have ht : NonzeroRV t := by
        have := hRnz _ htR; simpa only [Fin.snoc_last] using this
      exact (cval_le_iff s t hs ht).mp (h _ ⟨t, ht, rfl, htR⟩)

theorem mem_infSet (R : Set (Fin (m+1+1) → M)) (hRnz : ∀ u ∈ R, NonzeroRV (u (Fin.last _)))
    (c : Fin (m+1) → VFType (M := M)) (s : M) (hs : NonzeroRV s) :
    Fin.snoc (vfValues c) s ∈ infSet R ↔ FiniteThresholds.IsInfimum (radiiAt R c) (cval s hs) := by
  have hc : (fun i => (Fin.snoc (vfValues c) s : Fin (m+1+1) → M) i.castSucc) = vfValues c := by
    funext i; simp only [Fin.snoc_castSucc]
  have hl : (Fin.snoc (vfValues c) s : Fin (m+1+1) → M) (Fin.last _) = s := by simp only [Fin.snoc_last]
  constructor
  · rintro ⟨hlb, hgr⟩
    refine ⟨(mem_lbSet R hRnz c s hs).mp hlb, fun b hb => ?_⟩
    obtain ⟨s', hs', rfl⟩ := exists_cval b
    have h1 := hgr s' hs'.1 (by rw [hc]; exact (mem_lbSet R hRnz c s' hs').mpr hb)
    rw [hl] at h1
    exact (cval_le_iff s' s hs' hs).mpr h1
  · rintro ⟨hlb, hgr⟩
    refine ⟨(mem_lbSet R hRnz c s hs).mpr hlb, fun s' _ hs'lb => ?_⟩
    rw [hc] at hs'lb
    have hs' : NonzeroRV s' := by
      have := hs'lb.2.1; simpa only [Fin.snoc_last] using this
    have h1 := hgr _ ((mem_lbSet R hRnz c s' hs').mp hs'lb)
    rw [hl]
    exact (cval_le_iff s' s hs' hs).mp h1

/-! ### Helpers -/

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_one_eq_snoc {p : ℕ} (c : Fin p → M) (z : Fin 1 → M) : Fin.append c z = Fin.snoc c (z 0) := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · show Fin.append c z (Fin.natAdd p 0) = _
    rw [Fin.append_right, Fin.snoc_last]
  · show Fin.append c z (Fin.castAdd 1 i) = _
    rw [Fin.append_left, Fin.snoc_castSucc]

theorem sortCT_eq_append (m : ℕ) :
    Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 1 => SortTag.rv) = sortCT m := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · show Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 1 => SortTag.rv) (Fin.natAdd (m+1) 0) = _
    rw [Fin.append_right, sortCT, Fin.snoc_last]
  · show Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 1 => SortTag.rv) (Fin.castAdd 1 i) = _
    rw [Fin.append_left, sortCT, Fin.snoc_castSucc]

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem snoc_comp_castSucc {p : ℕ} (c : Fin p → M) (t : M) :
    (fun i => (Fin.snoc c t : Fin (p+1) → M) i.castSucc) = c := by
  funext i; simp only [Fin.snoc_castSucc]

theorem infinity_ne_iff (x : Values.GammaTop (M := M)) : x ≠ Values.infinity ↔ ∃ γ : Values.Gamma (M := M), γ.val = x :=
  ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨γ, hγ⟩ => hγ ▸ γ.property⟩

theorem gamma_val_lt_infinity (γ : Values.Gamma (M := M)) : γ.val < Values.infinity :=
  lt_of_le_of_ne (Values.le_infinity _) γ.property

/-! ### The theorem -/

variable (S)

/-- **A definable radius of constancy.** If for every centre `c ∈ C` the function represented by `F`
is constant on `𝔬(c, γ) ∩ A` for some `γ ∈ Γ`, then there is `h : C → Γ`, `h ≥ 0`, with graph
`G` definable over `S`, such that it is constant on `𝔬(c, h(c)) ∩ A` for every `c ∈ C`. -/
theorem exists_definable_radius (F : S.Fn (m+1)) (A C : Set (Fin (m+1) → M))
    (hA : DefinableOverBase S.base (fun _ => .vf) A) (hC : DefinableOverBase S.base (fun _ => .vf) C)
    (hloc : ∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ C →
      ∃ γ : Values.Gamma (M := M), PairConst S F (Disc c γ A)) :
    ∃ (h : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)) (G : Set (Fin (m+1+1) → M)),
      DefinableOverBase S.base (sortCT m) G ∧
      (∀ u ∈ G, (fun i => u i.castSucc) ∈ C ∧ NonzeroRV (u (Fin.last _))) ∧
      (∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ C → ∀ (t : M) (ht : NonzeroRV t),
        Fin.snoc (vfValues c) t ∈ G ↔ cval t ht = h c) ∧
      (∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ C → 1 ≤ h c) ∧
      ∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ C → PairConst S F (Disc c (h c) A) := by
  obtain ⟨I, valid, hvd, hiff⟩ := pairEq_iff_valid F
  let E : Finset I → Set (Fin (pairDim m + 1) → M) := fun J => ⋃ i ∈ J, valid i
  have hE : ∀ J, DefinableOverBase S.base (fun _ => .vf) (E J) :=
    fun J => DefinableOverBase.finite_iUnion J valid (fun i _ => hvd i)
  -- the tuples over a polydisc are VF points
  have hvf : ∀ (u : Fin (m+1+1) → M) (z : Fin (pairDim m + 1) → M), Fin.append u z ∈ discW A →
      ∀ k, iVF (z k) := fun u z hz k => by
    have := discW_sorted A hz (wZ k)
    simp only [sortW, wZ, Fin.append_right] at this
    exact this
  -- Step 2: at each centre, finitely many witnesses
  have hstep2 : ∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ C →
      ∃ (J : Finset I) (t : M) (ht : NonzeroRV t), Fin.snoc (vfValues c) t ∈ radSet A (E J) := by
    intro c hc
    obtain ⟨γ, hγ⟩ := hloc c hc
    obtain ⟨t, ht, rfl⟩ := exists_cval γ
    let u : Fin (m+1+1) → M := Fin.snoc (vfValues c) t
    let Z := fibreAt (discW A) u
    have hu : ∀ k, sortEval (sortCT m k) (u k) := fun k => by
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [u, sortCT, Fin.snoc_last]; exact ht.1
      · simp only [u, sortCT, Fin.snoc_castSucc]; exact (c i).property
    have hZ : DefinableOverBase ⟨S.base.real ∪ Set.range u, S.base.gamma⟩ (fun _ => .vf) Z :=
      fibreAt_definable (discW_definable S A hA) u hu
    have hsmall : Cardinal.mk (S.base.real ∪ Set.range u : Set M) < S.C.κ :=
      (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt S.C.uncountable.le S.C.small (S.finite_small u))
    have hcover : ∀ z ∈ Z, ∃ i, z ∈ valid i := by
      intro z hz
      let z' : Fin (pairDim m + 1) → VFType (M := M) := fun k => ⟨z k, hvf u z hz k⟩
      have hz' : vfValues z' = z := rfl
      have hm : wmk (vfValues c) t (vfValues z') ∈ discW A := hz
      obtain ⟨h1, h2, h3⟩ := (mem_discW A c t ht z').mp hm
      exact (hiff z').mp ((pairConst_iff F _).mp hγ z' h1 h2 h3)
    obtain ⟨J, hJ⟩ := gamma_finite_witnesses S.C.uncountable.le S.C.saturated hsmall S.hΞ
      (fun _ => .vf) Z hZ valid (fun i => (hvd i).mono Set.subset_union_left (subset_refl _)) hcover
    refine ⟨J, t, ht, (mem_radSet A (E J) c t ht).mpr ?_⟩
    intro z h1 h2 h3
    have hz : vfValues z ∈ Z := (mem_discW A c t ht z).mpr ⟨h1, h2, h3⟩
    obtain ⟨i, hi, hzi⟩ := hJ _ hz
    exact Set.mem_biUnion hi hzi
  -- Step 3: one finite union for all centres
  let P : Finset I → Set (Fin (m+1) → M) := fun J => (fun u => u ∘ Fin.castSucc) '' radSet A (E J)
  have hP : ∀ J, DefinableOverBase S.base (fun _ => .vf) (P J) := fun J => by
    have h := (radSet_definable S A hA (E J) (hE J)).image_real (Fin.castSucc : Fin (m+1) → Fin (m+1+1))
    have hs : sortCT m ∘ Fin.castSucc = fun _ => SortTag.vf := by
      funext i; simp only [sortCT, Function.comp_apply, Fin.snoc_castSucc]
    rw [hs] at h
    exact h
  have hcov : ∀ c ∈ C, ∃ J, c ∈ P J := by
    intro c hc
    let c' : Fin (m+1) → VFType (M := M) := fun i => ⟨c i, hC.proper c hc i⟩
    obtain ⟨J, t, -, hmem⟩ := hstep2 c' hc
    exact ⟨J, _, hmem, snoc_comp_castSucc (vfValues c') t⟩
  obtain ⟨Js₀, hJs₀⟩ := gamma_finite_witnesses S.C.uncountable.le S.C.saturated S.C.small S.hΞ
    (fun _ => .vf) C hC P hP hcov
  let Js : Finset I := Js₀.biUnion id
  let Es := E Js
  have hEJ : ∀ J ∈ Js₀, E J ⊆ Es := fun J hJ z hz => by
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨J, hJ, hi⟩, hzi⟩
  -- Step 4: radii `≥ 0` that work with `Es`
  let R : Set (Fin (m+1+1) → M) := radSet A Es ∩
    {u | u ∘ (fun _ : Fin 1 => Fin.last (m+1)) ∈ {z | z 0 ∈ geOneCodes} ∧ u ∈ sortedUniverse (sortCT m)}
  have hRdef : DefinableOverBase S.base (sortCT m) R :=
    (radSet_definable S A hA Es (hE Js)).inter
      ((geOneCodes_definable S).preimage_real (sortCT m) (fun _ : Fin 1 => Fin.last (m+1)))
  have hRnz : ∀ u ∈ R, NonzeroRV (u (Fin.last _)) := fun u hu => hu.1.2.1
  have memR : ∀ (c : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t),
      Fin.snoc (vfValues c) t ∈ R ↔ (∀ z : Fin (pairDim m + 1) → VFType (M := M),
        pX z ∈ Disc c (cval t ht) A → pX' z ∈ Disc c (cval t ht) A → pE z ∈ OOset → vfValues z ∈ Es) ∧
        1 ≤ cval t ht := by
    intro c t ht
    rw [← mem_radSet A Es c t ht, ← mem_geOneCodes t ht]
    constructor
    · rintro ⟨h1, h2, -⟩
      refine ⟨h1, ?_⟩
      have h2' : (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) (Fin.last (m+1)) ∈ geOneCodes := h2
      rw [Fin.snoc_last] at h2'
      exact h2'
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, h1.1⟩
      show (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) (Fin.last (m+1)) ∈ geOneCodes
      rw [Fin.snoc_last]
      exact h2
  have hRc : ∀ c : Fin (m+1) → VFType (M := M),
      GammaDefinableOverBase (S.extendVF c).base (radiiAt R c) := by
    intro c
    change DefinableOverBase (S.extendVF c).base (fun _ : Fin 1 => SortTag.rv)
      {z | z 0 ∈ Values.gammaPullback (radiiAt R c)}
    have hR' : DefinableOverBase S.base
        (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 1 => SortTag.rv)) R := by
      rw [sortCT_eq_append]; exact hRdef
    convert fibreAt_definable_extend S hR' c using 1
    ext z
    show z 0 ∈ Values.gammaPullback (radiiAt R c) ↔ Fin.append (vfValues c) z ∈ R
    rw [append_one_eq_snoc]
    constructor
    · rintro ⟨hRV, h0, t', ht', hv, ht'R⟩
      have hz0 : NonzeroRV (z 0) := ⟨hRV, h0⟩
      have hv' : cval t' ht' = cval (z 0) hz0 := hv
      rw [memR c t' ht'] at ht'R
      rw [memR c (z 0) hz0, ← hv']
      exact ht'R
    · intro hzR
      have hz0 : NonzeroRV (z 0) := by
        have := hRnz _ hzR; simpa only [Fin.snoc_last] using this
      exact ⟨hz0.1, hz0.2, z 0, hz0, rfl, hzR⟩
  -- the radii at a centre: nonempty, `≥ 1`
  have hne : ∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ C → (radiiAt R c).Nonempty := by
    intro c hc
    obtain ⟨J, hJ, u, hu, huc⟩ := hJs₀ _ hc
    have hu' : u = Fin.snoc (vfValues c) (u (Fin.last _)) := by
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]; exact (congrFun huc i).symm ▸ rfl
    have ht₀ : NonzeroRV (u (Fin.last _)) := hu.2.1
    have hmem : Fin.snoc (vfValues c) (u (Fin.last _)) ∈ radSet A Es := hu' ▸ radSet_mono A (hEJ J hJ) hu
    obtain ⟨t₁, ht₁, hv₁⟩ := exists_cval (max (cval _ ht₀) 1)
    refine ⟨max (cval _ ht₀) 1, t₁, ht₁, hv₁, (memR c t₁ ht₁).mpr ⟨fun z h1 h2 h3 => ?_, hv₁ ▸ le_max_right _ _⟩⟩
    have hle : cval _ ht₀ ≤ cval t₁ ht₁ := hv₁ ▸ le_max_left _ _
    exact (mem_radSet A Es c _ ht₀).mp hmem z (Disc.anti hle h1) (Disc.anti hle h2) h3
  have hge : ∀ c : Fin (m+1) → VFType (M := M), ∀ γ ∈ radiiAt R c, 1 ≤ γ := by
    rintro c γ ⟨t, ht, rfl, htR⟩
    exact ((memR c t ht).mp htR).2
  have hinf : ∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ C →
      ∃ γ, FiniteThresholds.IsInfimum (radiiAt R c) γ := by
    intro c hc
    obtain ⟨δ, hδ⟩ := exists_lt (1 : Values.Gamma (M := M))
    have hδn : δ ∉ radiiAt R c := fun h => absurd (hge c δ h) (not_le.mpr hδ)
    obtain ⟨c₀, hc₀⟩ := gamma_canonical_endpoint_exists S.C.model00 (S.extendVF c).base _ (hRc c)
      (hne c hc) ⟨δ, hδn⟩
    rcases hc₀ with ⟨_, h⟩ | ⟨hnb, _⟩
    · exact ⟨c₀, h⟩
    · exact absurd ⟨1, hge c⟩ hnb
  let h : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M) := fun c =>
    if hc : vfValues c ∈ C then Classical.choose (hinf c hc) else 1
  have hh : ∀ c (hc : vfValues c ∈ C), FiniteThresholds.IsInfimum (radiiAt R c) (h c) := fun c hc => by
    simp only [h, dif_pos hc]; exact Classical.choose_spec (hinf c hc)
  let G : Set (Fin (m+1+1) → M) := infSet R ∩ {u | u ∘ Fin.castSucc ∈ C ∧ u ∈ sortedUniverse (sortCT m)}
  refine ⟨h, G, (infSet_definable S R hRdef).inter (hC.preimage_real (sortCT m) Fin.castSucc),
    fun u hu => ⟨hu.2.1, hu.1.1.2.1⟩, fun c hc t ht => ?_, fun c hc => (hh c hc).2 1 (hge c), fun c hc => ?_⟩
  · -- the graph
    constructor
    · rintro ⟨hinfm, -⟩
      exact FiniteThresholds.infimum_unique ((mem_infSet R hRnz c t ht).mp hinfm) (hh c hc)
    · intro hv
      refine ⟨(mem_infSet R hRnz c t ht).mpr (hv ▸ hh c hc), ?_, fun k => ?_⟩
      · show (fun i => (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) i.castSucc) ∈ C
        rw [snoc_comp_castSucc]; exact hc
      · refine Fin.lastCases ?_ (fun i => ?_) k
        · simp only [sortCT, Fin.snoc_last]; exact ht.1
        · simp only [sortCT, Fin.snoc_castSucc]; exact (c i).property
  · -- constancy on `𝔬(c, h(c)) ∩ A`
    rw [pairConst_iff]
    intro z hx hx' he
    let v : Fin (m+1) → Values.GammaTop (M := M) := fun i => min (vval (pX z i - c i)) (vval (pX' z i - c i))
    let vmin := Finset.univ.inf' Finset.univ_nonempty v
    have hvmin : ∀ i, vmin ≤ vval (pX z i - c i) ∧ vmin ≤ vval (pX' z i - c i) := fun i =>
      ⟨(Finset.inf'_le v (Finset.mem_univ i)).trans (min_le_left _ _),
        (Finset.inf'_le v (Finset.mem_univ i)).trans (min_le_right _ _)⟩
    have hlt : (h c).val < vmin := (Finset.lt_inf'_iff _).mpr fun i _ => lt_min (hx.1 i) (hx'.1 i)
    obtain ⟨ρ, hρR, hρv⟩ : ∃ ρ ∈ radiiAt R c, ρ.val < vmin := by
      by_cases hinfty : vmin = Values.infinity
      · obtain ⟨ρ, hρ⟩ := hne c hc
        exact ⟨ρ, hρ, by rw [hinfty]; exact gamma_val_lt_infinity ρ⟩
      · let δ : Values.Gamma (M := M) := ⟨vmin, hinfty⟩
        have hδ : h c < δ := hlt
        by_contra hno
        push Not at hno
        have hlb : ∀ γ ∈ radiiAt R c, δ ≤ γ := fun γ hγ => hno γ hγ
        exact absurd ((hh c hc).2 δ hlb) (not_le.mpr hδ)
    obtain ⟨t, ht, rfl, htR⟩ := hρR
    have hzE : vfValues z ∈ Es := ((memR c t ht).mp htR).1 z
      ⟨fun i => lt_of_lt_of_le hρv (hvmin i).1, hx.2⟩ ⟨fun i => lt_of_lt_of_le hρv (hvmin i).2, hx'.2⟩ he
    obtain ⟨i, -, hzi⟩ := Set.mem_iUnion₂.mp hzE
    exact (hiff z).mpr ⟨i, hzi⟩

/-- **The radius at a definable point is a radius of the base.** If `a ∈ VF(S)^{m+1}` and the function
represented by `F` is constant on `𝔬(a, γ₀) ∩ A` for some `γ₀ ∈ Γ`, then it is constant on
`𝔬(a, ρ) ∩ A` for some `ρ ∈ Γ(S)` with `ρ ≥ 0`. -/
theorem exists_base_radius (F : S.Fn (m+1)) (A : Set (Fin (m+1) → M))
    (hA : DefinableOverBase S.base (fun _ => .vf) A) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ S.base.real) (γ₀ : Values.Gamma (M := M)) (h₀ : PairConst S F (Disc a γ₀ A)) :
    ∃ ρ ∈ S.base.gamma, 1 ≤ ρ ∧ PairConst S F (Disc a ρ A) := by
  have hC : DefinableOverBase S.base (fun _ => .vf) {vfValues a} :=
    tuple_singleton_definable_base S.base _ _ (fun i => definableClosure_of_mem_real S.base (ha i) (a i).property)
  have hloc : ∀ c : Fin (m+1) → VFType (M := M), vfValues c ∈ ({vfValues a} : Set (Fin (m+1) → M)) →
      ∃ γ : Values.Gamma (M := M), PairConst S F (Disc c γ A) := by
    intro c hc
    have hca : c = a := funext fun i => Subtype.ext (congrFun (Set.mem_singleton_iff.mp hc) i)
    subst hca
    exact ⟨γ₀, h₀⟩
  obtain ⟨h, G, hG, hGsub, hgraph, h1, hconst⟩ := exists_definable_radius S F A {vfValues a} hA hC hloc
  refine ⟨h a, ?_, h1 a rfl, hconst a rfl⟩
  have hG' : DefinableOverBase S.base
      (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 1 => SortTag.rv)) G := by
    rw [sortCT_eq_append]; exact hG
  have hfib := fibreAt_definable hG' (vfValues a) (fun i => (a i).property)
  have hreal : S.base.real ∪ Set.range (vfValues a) = S.base.real :=
    Set.union_eq_left.mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
  have hbase : (⟨S.base.real ∪ Set.range (vfValues a), S.base.gamma⟩ : Base (M := M)) = S.base := by
    rw [hreal]
  rw [hbase] at hfib
  have hdef : GammaDefinableClosureAtBase S.base (h a) := by
    change DefinableOverBase S.base (fun _ : Fin 1 => SortTag.rv) {z | z 0 ∈ Values.gammaPullback {h a}}
    convert hfib using 1
    ext z
    show z 0 ∈ Values.gammaPullback {h a} ↔ Fin.append (vfValues a) z ∈ G
    rw [append_one_eq_snoc]
    constructor
    · rintro ⟨hRV, h0, hv⟩
      exact (hgraph a rfl (z 0) ⟨hRV, h0⟩).mpr (Set.mem_singleton_iff.mp hv)
    · intro hzG
      have hz0 : NonzeroRV (z 0) := by
        have := (hGsub _ hzG).2; simpa only [Fin.snoc_last] using this
      exact ⟨hz0.1, hz0.2, Set.mem_singleton_iff.mpr ((hgraph a rfl (z 0) hz0).mp hzG)⟩
  have : h a ∈ (closureBase S.base).gamma := hdef
  rwa [S.closureBase_base] at this

end FourierSection3
