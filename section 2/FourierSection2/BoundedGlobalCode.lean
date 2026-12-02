import FourierSection2.BoundedGlobalRep
import Section8.RVFibreGeneric

/-!
# From a code in `(c, x)` to constancy in `x`, uniformly in the radius

Let `R` be a global representative in a radius variable `c` and `n` space variables `x`, symmetric
in the radius (`GRep.VSymm`) and proper at every point `(c, x)` with `c ≠ 0`.

A *code* of `R` (`GRep.Code`) is a function `K(c, x)` with values sets of `RV`-tuples, with graph
definable over `S`, such that `K(c, a) = K(c, b)` implies that the values of `R` at `(c, a)` and
`(c, b)` agree. **The existence of a code is not proved here**: on a bounded family it comes from a
relative contraction (`Setting.exists_rv_code`, one parameter variable), and for a family that is
proper only on blocks it is an open statement of this formalization.

Given a code, this module proves the statement of Lemma B in global form:

* `unifGraph K`: the graph of the function `x ↦ {(ρ, t) : t ∈ K(c, x) for every c with rv(c) = ρ}`,
  a function of `x` alone with values sets of `RV`-tuples; `unifGraph_definable`.
* `GRep.Code.uniform`: if this function takes the same value at `a` and `b`, then for **every**
  `c ≠ 0` the values of `R` at `(c, a)` and `(c, b)` agree.

  Proof. For fixed `x`, `c ↦ K(c, x)` is constant on all but finitely many of the balls `rv⁻¹(ρ)` of
  the sphere of `c` (Lemma 3.18 of *Special transformations*, for the subgroup `{v > v(c)}`). The
  points `j c`, `j = 1, 2, …`, lie in different balls of that sphere (residue characteristic `0`), so
  for some `j` the code is constant on the ball of `c' = j c`, at `a` and at `b`. Then
  `K(c', a) = K(c', b)`, so the values at `(c', a)` and `(c', b)` agree; the values at `(c, ·)` and
  `(c', ·)` agree by the symmetry in the radius; and `c'` is definable over `c`, so the equality
  descends to the base without `c'`.
* `GRep.Code.lemmaB`: with Lemma 8.9 of *Special transformations* (`lemma_8_9_canonical`): there is
  a set `U ⊆ VFⁿ`, definable over `S`, open, with complement of dimension `< n`, such that every
  `a ∈ U` has an open neighbourhood on which, for every `c ≠ 0`, the value at `(c, ·)` is that at
  `(c, a)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### Values of integers, and the balls `rv⁻¹(ρ)` -/

/-- A nonzero integer has value `1` (residue characteristic `0`). -/
theorem vfValue_natCast (h00 : M ⊨ Axioms.ACVF00) (k : ℕ) (hk : k ≠ 0) :
    vfValue ((k : VF M)) = (1 : Gamma M).val := by
  refine le_antisymm ?_ ((one_le_value_iff _).mpr (Average.le_one_natCast k))
  have h := Values.vrv_le_iff (rv M (k : VF M)) (1 : CanonicalRV.RVSort M)
  rw [RVOperations.vrv_one, RVOperations.one_val] at h
  exact h.mpr (Average.nat_unit h00 k hk)

theorem vfValue_natCast_mul (h00 : M ⊨ Axioms.ACVF00) (k : ℕ) (hk : k ≠ 0) (c : VF M) :
    vfValue ((k : VF M) * c) = vfValue c := by
  rw [← valueHom_eq_value, map_mul, valueHom_eq_value, valueHom_eq_value, vfValue_natCast h00 k hk,
    Values.gamma_val_one, one_mul]

/-- `rv(x) = rv(c)` exactly when `x` lies in the open ball of radius `v(c)` around `c`. -/
theorem iRv_eq_iff_close (x c : VF M) (hc0 : c ≠ 0) :
    iRv x.val = iRv c.val ↔ vfValue c < vfValue (x - c) := by
  rw [CanonicalRV.encoded_eq_iff_close x.property c.property (fun h => hc0 (Subtype.ext h))]
  have h := Values.vrv_le_iff (rv M (x - c)) (rv M c)
  exact (not_congr h.symm).trans not_le

/-- `rv(c)`, as an element of the sort `RV`. -/
def rvOf (c : VF M) : CanonicalRV.RVSort M := rv M c

theorem rvOf_val (c : VF M) : (rvOf c).val = iRv c.val := rfl

/-- The open disc `𝔬(0, γ)` as an additive subgroup of `VF`. -/
def gtSubgroup (γ : Gamma M) : AddSubgroup (VF M) where
  carrier := {x | γ.val < vfValue x}
  add_mem' := fun {a b} ha hb => (lt_min ha hb).trans_le (min_le_value_add a b)
  zero_mem' := gamma_lt_value_zero γ
  neg_mem' := fun {a} ha => by
    have h := vfValue_sub_comm (0 : VF M) a
    rw [zero_sub, sub_zero] at h
    exact lt_of_lt_of_eq ha h.symm

theorem mk_gtSubgroup_eq_iff (γ : Gamma M) (a b : VF M) :
    QuotientAddGroup.mk' (gtSubgroup γ) a = QuotientAddGroup.mk' (gtSubgroup γ) b ↔
      γ.val < vfValue (b - a) := by
  show ((a : VF M ⧸ gtSubgroup γ) = b) ↔ _
  rw [QuotientAddGroup.eq, neg_add_eq_sub]
  exact Iff.rfl

/-- `𝔬(0, γ)` is definable over a base that names `γ`. -/
theorem gtSubgroup_definable (hc : CanonicalStructure.IsCanonical (M := M)) {T : Set M} {γ : Gamma M}
    (hγ : GammaNamed T γ) :
    DefinableAtBase (⟨T, ∅⟩ : GammaParameters.Base (M := M)) .vf
      (Subtype.val '' ((gtSubgroup γ : AddSubgroup (VF M)) : Set (VF M))) := by
  refine (DiamondIntegral.Section7.RealBase.real_base_iff hc).mpr ⟨?_, ?_⟩
  · have h := openDiscSet_definable (S := T) hγ
    convert h using 1
    ext z
    constructor
    · rintro ⟨x, hx, e⟩
      refine ⟨fun _ => x, hx, funext fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      exact e
    · rintro ⟨a, ha, e⟩
      exact ⟨a 0, ha, congrFun e 0⟩
  · rintro z ⟨x, -, e⟩ i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    show iVF (z 0)
    rw [← e]
    exact x.property

/-- **A good multiple.** For two functions on `VF` with values sets of `RV`-tuples and graphs
definable over `T`, and a nonzero point `c` of `T`, some multiple `c' = (j + 1) c` is such that
both functions are constant on the ball `rv⁻¹(rv(c'))`. -/
theorem exists_good_multiple (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
    {T : Set M} {m₁ m₂ : ℕ} (f₁ : VF M → Set (Fin m₁ → M)) (f₂ : VF M → Set (Fin m₂ → M))
    (hf₁ : ∀ x ys, ys ∈ f₁ x → ∀ i, iRV (ys i)) (hf₂ : ∀ x ys, ys ∈ f₂ x → ∀ i, iRV (ys i))
    (hg₁ : T.Definable LRV (BallFibreConstancy.graph f₁)) (hg₂ : T.Definable LRV (BallFibreConstancy.graph f₂))
    (c : VF M) (hc0 : c ≠ 0) (hcT : c.val ∈ T) :
    ∃ j : ℕ, ∀ x : VF M, iRv x.val = iRv (((j + 1 : ℕ) : VF M) * c).val →
      f₁ x = f₁ (((j + 1 : ℕ) : VF M) * c) ∧ f₂ x = f₂ (((j + 1 : ℕ) : VF M) * c) := by
  set γ : Gamma M := finiteValue c hc0 with hγdef
  have hγ : GammaNamed T γ := finiteValue_named c hc0 (definable₁_of_mem hcT)
  have hsort : ∀ {m : ℕ} (f : VF M → Set (Fin m → M)), (∀ x ys, ys ∈ f x → ∀ i, iRV (ys i)) →
      T.Definable LRV (BallFibreConstancy.graph f) →
      DefinableOverBase (⟨T, ∅⟩ : GammaParameters.Base (M := M)) MixedPolynomialSyntax.contextSort
        (BallFibreConstancy.graph f) := by
    intro m f hf hg
    refine (DiamondIntegral.Section7.RealBase.real_base_iff hc).mpr ⟨hg, fun z hz i => ?_⟩
    obtain ⟨x, hx0, hmem⟩ := hz
    refine Fin.cases ?_ (fun j => ?_) i
    · show iVF (z 0)
      rw [← hx0]
      exact x.property
    · exact hf x _ hmem j
  have hfin₁ := lemma_3_18_1_gamma_base h00 (⟨T, ∅⟩ : GammaParameters.Base (M := M)) (gtSubgroup γ)
    (gtSubgroup_definable hc hγ) f₁ hf₁ (hsort f₁ hf₁ hg₁)
  have hfin₂ := lemma_3_18_1_gamma_base h00 (⟨T, ∅⟩ : GammaParameters.Base (M := M)) (gtSubgroup γ)
    (gtSubgroup_definable hc hγ) f₂ hf₂ (hsort f₂ hf₂ hg₂)
  let pt : ℕ → VF M := fun j => ((j + 1 : ℕ) : VF M) * c
  have hptv : ∀ j, vfValue (pt j) = γ.val := fun j => vfValue_natCast_mul h00 (j + 1) (Nat.succ_ne_zero j) c
  have hdiff : ∀ j j' : ℕ, j < j' → vfValue (pt j' - pt j) = γ.val := by
    intro j j' hlt
    have he : pt j' - pt j = ((j' - j : ℕ) : VF M) * c := by
      show ((j' + 1 : ℕ) : VF M) * c - ((j + 1 : ℕ) : VF M) * c = ((j' - j : ℕ) : VF M) * c
      rw [← sub_mul, Nat.cast_sub hlt.le]
      push_cast
      ring
    rw [he]
    exact vfValue_natCast_mul h00 (j' - j) (Nat.sub_ne_zero_of_lt hlt) c
  let q : ℕ → VF M ⧸ gtSubgroup γ := fun j => QuotientAddGroup.mk' (gtSubgroup γ) (pt j)
  have hinj : Function.Injective q := by
    intro j j' hqq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h := (mk_gtSubgroup_eq_iff γ (pt j) (pt j')).mp hqq
      rw [hdiff j j' hlt] at h
      exact lt_irrefl _ h
    · have h := (mk_gtSubgroup_eq_iff γ (pt j) (pt j')).mp hqq
      have h' : γ.val < vfValue (pt j - pt j') := lt_of_lt_of_eq h (vfValue_sub_comm (pt j') (pt j))
      rw [hdiff j' j hlt] at h'
      exact lt_irrefl _ h'
  obtain ⟨d, ⟨j, rfl⟩, hd⟩ := ((Set.infinite_range_of_injective hinj).diff (hfin₁.union hfin₂)).nonempty
  refine ⟨j, fun x hx => ?_⟩
  have hpt0 : pt j ≠ 0 := mul_ne_zero (Barycentre.natCast_ne_zero h00 (j + 1) (Nat.succ_ne_zero j)) hc0
  have hclose := (iRv_eq_iff_close x (pt j) hpt0).mp hx
  rw [hptv j] at hclose
  have hmk : QuotientAddGroup.mk' (gtSubgroup γ) x = q j :=
    ((mk_gtSubgroup_eq_iff γ (pt j) x).mpr hclose).symm
  constructor
  · by_contra hne
    exact hd (Or.inl ⟨x, pt j, hmk, rfl, hne⟩)
  · by_contra hne
    exact hd (Or.inr ⟨x, pt j, hmk, rfl, hne⟩)

/-- The multiples `(j + 1) c` are in the closure of every set that contains `c`. -/
theorem natCast_succ_mul_mem_closure {Y : Set M} {c : VF M} (hcY : c.val ∈ Substructure.closure LRV Y) :
    ∀ j : ℕ, (((j + 1 : ℕ) : VF M) * c).val ∈ Substructure.closure LRV Y
  | 0 => by
    have he : ((0 + 1 : ℕ) : VF M) * c = c := by
      push_cast
      ring
    rw [he]
    exact hcY
  | j + 1 => by
    have h := natCast_succ_mul_mem_closure hcY j
    have hadd : (((j + 1 : ℕ) : VF M) * c + c).val ∈ Substructure.closure LRV Y :=
      (Substructure.closure LRV Y).fun_mem Fn.vfAdd ![(((j + 1 : ℕ) : VF M) * c).val, c.val] (by
        intro l
        fin_cases l
        · exact h
        · exact hcY)
    have he : ((j + 1 + 1 : ℕ) : VF M) * c = ((j + 1 : ℕ) : VF M) * c + c := by
      push_cast
      ring
    rw [he]
    exact hadd

/-! ### Codes and their graphs -/

section Graphs

variable {n m : ℕ}

omit hM in
theorem vfValues_radPt (c : VF M) (x : Fin n → VF M) :
    vfValues (radPt c x) = Fin.append (fun _ : Fin 1 => c.val) (vfValues x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [vfValues, radPt]
  · simp [vfValues, radPt]

/-- **The graph of a code** `K(c, x)`: the tuples `((c, x), t)` with `t ∈ K(c, x)`. -/
def codeGraph (K : VF M → (Fin n → VF M) → Set (Fin m → M)) : Set (Fin (1 + n) ⊕ Fin m → M) :=
  {g | ∃ (c : VF M) (x : Fin n → VF M), vfValues (radPt c x) = g ∘ Sum.inl ∧ g ∘ Sum.inr ∈ K c x}

omit hM in
theorem radPt_injective {c c' : VF M} {x x' : Fin n → VF M} (h : radPt c x = radPt c' x') :
    c = c' ∧ x = x' := by
  refine ⟨?_, funext fun i => ?_⟩
  · have := congrFun h (Fin.castAdd n 0)
    simpa using this
  · have := congrFun h (Fin.natAdd 1 i)
    simpa using this

omit hM in
theorem mem_codeGraph (K : VF M → (Fin n → VF M) → Set (Fin m → M)) (c : VF M) (x : Fin n → VF M)
    (ys : Fin m → M) : Sum.elim (vfValues (radPt c x)) ys ∈ codeGraph K ↔ ys ∈ K c x := by
  constructor
  · rintro ⟨c', x', he, hmem⟩
    have he' : vfValues (radPt c' x') = vfValues (radPt c x) := he
    obtain ⟨rfl, rfl⟩ := radPt_injective (vfValues_injective he')
    exact hmem
  · intro h
    exact ⟨c, x, rfl, h⟩

omit hM in
/-- The graph of `c ↦ K(c, x)` is definable over a base that contains `x`. -/
theorem graph_section_definable {S T : Set M} (hST : S ⊆ T) (K : VF M → (Fin n → VF M) → Set (Fin m → M))
    (hK : S.Definable LRV (codeGraph K)) (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ T) :
    T.Definable LRV (BallFibreConstancy.graph (fun c => K c x)) := by
  let μ : (Fin (m + 1) → M) → (Fin (1 + n) ⊕ Fin m → M) :=
    fun z => Sum.elim (Fin.append (fun _ : Fin 1 => z 0) (vfValues x)) (Fin.tail z)
  have hμ : T.DefinableMap LRV μ := by
    rintro (i | j)
    · refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
      · have he : (fun z : Fin (m + 1) → M => μ z (.inl (Fin.castAdd n i'))) = fun z => z 0 := by
          funext z
          simp [μ]
        rw [he]
        exact Set.DefinableFun.proj LRV
      · have he : (fun z : Fin (m + 1) → M => μ z (.inl (Fin.natAdd 1 i'))) = fun _ => (x i').val := by
          funext z
          simp [μ, vfValues]
        rw [he]
        exact LRV.definableFun_const _ (hx i')
    · exact Set.DefinableFun.proj LRV
  have h := (hK.mono hST).preimage_map hμ
  convert h using 1
  ext z
  have hμz : ∀ c : VF M, c.val = z 0 → μ z = Sum.elim (vfValues (radPt c x)) (Fin.tail z) := by
    intro c hcz
    show Sum.elim (Fin.append (fun _ : Fin 1 => z 0) (vfValues x)) (Fin.tail z) = _
    rw [vfValues_radPt, hcz]
  constructor
  · rintro ⟨c, hcz, hmem⟩
    show μ z ∈ codeGraph K
    rw [hμz c hcz]
    exact (mem_codeGraph K c x _).mpr hmem
  · intro hz
    have hz' : μ z ∈ codeGraph K := hz
    have hz0 : iVF (z 0) := by
      obtain ⟨c, x', he, -⟩ := hz'
      have h0 := congrFun he (Fin.castAdd n 0)
      have h1 : μ z (Sum.inl (Fin.castAdd n 0)) = z 0 := by simp [μ]
      have h2 : (μ z ∘ Sum.inl) (Fin.castAdd n 0) = z 0 := h1
      rw [h2] at h0
      rw [← h0]
      exact (radPt c x' (Fin.castAdd n 0)).property
    rw [hμz ⟨z 0, hz0⟩ rfl] at hz'
    exact ⟨⟨z 0, hz0⟩, rfl, (mem_codeGraph K _ x _).mp hz'⟩

/-- **The graph of the uniform code**: the tuples `(x, (ρ, t))` such that `t ∈ K(c, x)` for every
`c` with `rv(c) = ρ`. -/
def unifGraph (K : VF M → (Fin n → VF M) → Set (Fin m → M)) : Set (Fin n ⊕ Fin (1 + m) → M) :=
  {g | ∀ c : VF M, iRv c.val = g (Sum.inr (Fin.castAdd m 0)) →
    Sum.elim (Fin.append (fun _ : Fin 1 => c.val) (g ∘ Sum.inl))
      (fun j => g (Sum.inr (Fin.natAdd 1 j))) ∈ codeGraph K}

/-- The coordinates of `((c, x), t)` among those of `(c, (x, (ρ, t)))`. -/
def unifIdx (n m : ℕ) : Fin (1 + n) ⊕ Fin m → Fin 1 ⊕ (Fin n ⊕ Fin (1 + m)) :=
  Sum.elim (Fin.addCases (fun _ => Sum.inl 0) (fun i => Sum.inr (Sum.inl i)))
    (fun j => Sum.inr (Sum.inr (Fin.natAdd 1 j)))

omit hM in
omit [LRV.Structure M] in
theorem comp_unifIdx (h : Fin 1 ⊕ (Fin n ⊕ Fin (1 + m)) → M) :
    h ∘ unifIdx n m = Sum.elim (Fin.append (fun _ : Fin 1 => h (.inl 0)) ((h ∘ Sum.inr) ∘ Sum.inl))
      (fun j => (h ∘ Sum.inr) (Sum.inr (Fin.natAdd 1 j))) := by
  funext i
  rcases i with i | j
  · refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
    · simp [unifIdx]
    · simp [unifIdx]
  · rfl

omit hM in
/-- The graph of the uniform code is definable over the base of the code. -/
theorem unifGraph_definable {S : Set M} (K : VF M → (Fin n → VF M) → Set (Fin m → M))
    (hK : S.Definable LRV (codeGraph K)) : S.Definable LRV (unifGraph K) := by
  have h1 : S.Definable LRV {h : Fin 1 ⊕ (Fin n ⊕ Fin (1 + m)) → M | iVF (h (.inl 0))} := by
    have h := (SpecialTransformations.Section8.vfRawUniverse_definable S 1).preimage_comp
      (fun _ : Fin 1 => (Sum.inl 0 : Fin 1 ⊕ (Fin n ⊕ Fin (1 + m))))
    convert h using 1
    ext h
    constructor
    · intro hh i
      exact hh
    · intro hh
      exact hh 0
  have hrv : S.DefinableFun LRV (fun h : Fin 1 ⊕ (Fin n ⊕ Fin (1 + m)) → M => iRv (h (.inl 0))) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
      (show S.DefinableMap LRV (fun h : Fin 1 ⊕ (Fin n ⊕ Fin (1 + m)) → M => ![h (.inl 0)]) from by
        intro i
        fin_cases i
        exact Set.DefinableFun.proj LRV)
  have h2 : S.Definable LRV {h : Fin 1 ⊕ (Fin n ⊕ Fin (1 + m)) → M |
      iRv (h (.inl 0)) = h (.inr (.inr (Fin.castAdd m 0)))} :=
    hrv.ofPred_eq (Set.DefinableFun.proj LRV)
  have h3 := (hK.preimage_comp (unifIdx n m)).compl
  have hB := ((h1.inter h2).inter h3).image_comp
    (Sum.inr : Fin n ⊕ Fin (1 + m) → Fin 1 ⊕ (Fin n ⊕ Fin (1 + m)))
  convert hB.compl using 1
  ext g
  constructor
  · rintro hg ⟨h, ⟨⟨hVF, hrvh⟩, hnot⟩, rfl⟩
    apply hnot
    show h ∘ unifIdx n m ∈ codeGraph K
    rw [comp_unifIdx]
    exact hg ⟨h (.inl 0), hVF⟩ hrvh
  · intro hg c hcg
    by_contra hnot
    refine hg ⟨Sum.elim (fun _ => c.val) g, ⟨⟨c.property, hcg⟩, ?_⟩, rfl⟩
    show ¬ (Sum.elim (fun _ => c.val) g ∘ unifIdx n m ∈ codeGraph K)
    rw [comp_unifIdx]
    exact hnot

omit hM in
/-- The fibre of the uniform code at `a`. -/
theorem mem_rvFibre_unifGraph (K : VF M → (Fin n → VF M) → Set (Fin m → M)) (a : Fin n → VF M)
    (t : Fin (1 + m) → CanonicalRV.RVSort M) :
    t ∈ SpecialTransformations.Section8.rvFibre (unifGraph K) a ↔
      ∀ c : VF M, iRv c.val = (t (Fin.castAdd m 0)).val → (fun j => (t (Fin.natAdd 1 j)).val) ∈ K c a := by
  show (∀ c : VF M, iRv c.val = (t (Fin.castAdd m 0)).val →
    Sum.elim (Fin.append (fun _ : Fin 1 => c.val) (vfValues a)) (fun j => (t (Fin.natAdd 1 j)).val) ∈ codeGraph K) ↔ _
  refine forall_congr' fun c => imp_congr Iff.rfl ?_
  rw [← vfValues_radPt]
  exact mem_codeGraph K c a _

end Graphs

/-! ### The reduction -/

section Reduction

variable {S : Set M} {n : ℕ}
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- **A code** of a global representative in the variables `(c, x)`: a function `K(c, x)` with
values sets of `RV`-tuples and graph definable over `S`, such that `K(c, a) = K(c, b)` implies that
the values at `(c, a)` and `(c, b)` have the same image over the union of the two bases. -/
structure GRep.Code (R : GRep (M := M) S (1 + n)) where
  m : ℕ
  K : VF M → (Fin n → VF M) → Set (Fin m → M)
  rv : ∀ c x ys, ys ∈ K c x → ∀ i, iRV (ys i)
  definable : S.Definable LRV (codeGraph K)
  sound : ∀ (c : VF M) (a b : Fin n → VF M), c ≠ 0 → K c a = K c b →
    baseChangeKRC hc G (Set.subset_union_left (t := adjoinPt S (radPt c b))) (R.value hc G (radPt c a)) =
      baseChangeKRC hc G (Set.subset_union_right (s := adjoinPt S (radPt c a))) (R.value hc G (radPt c b))

variable {hc G}

/-- **The uniform code decides the values at every radius.** If `x ↦ {(ρ, t) : t ∈ K(c, x) for all
c with rv(c) = ρ}` takes the same value at `a` and `b`, then for every `c ≠ 0` the values of `R` at
`(c, a)` and `(c, b)` have the same image over the union of the two bases. -/
theorem GRep.Code.uniform (h00 : M ⊨ Axioms.ACVF00) {R : GRep (M := M) S (1 + n)} (C : R.Code hc G)
    (hR : R.VSymm) (hP : ∀ c : VF M, c ≠ 0 → ∀ x : Fin n → VF M, R.ProperAt (radPt c x))
    (a b : Fin n → VF M)
    (hab : SpecialTransformations.Section8.rvFibre (unifGraph C.K) a =
      SpecialTransformations.Section8.rvFibre (unifGraph C.K) b)
    (c : VF M) (hc0 : c ≠ 0) :
    baseChangeKRC hc G (Set.subset_union_left (t := adjoinPt S (radPt c b))) (R.value hc G (radPt c a)) =
      baseChangeKRC hc G (Set.subset_union_right (s := adjoinPt S (radPt c a))) (R.value hc G (radPt c b)) := by
  -- a base that contains `a`, `b` and `c`
  set U₁ : Set M := adjoinPt S (radPt c a) with hU₁
  set U₂ : Set M := adjoinPt S (radPt c b) with hU₂
  have hcU₁ : c.val ∈ U₁ := Or.inr ⟨Fin.castAdd n 0, by simp [vfValues]⟩
  have haU₁ : ∀ i, (a i).val ∈ U₁ := fun i => Or.inr ⟨Fin.natAdd 1 i, by simp [vfValues]⟩
  have hbU₂ : ∀ i, (b i).val ∈ U₂ := fun i => Or.inr ⟨Fin.natAdd 1 i, by simp [vfValues]⟩
  have hSU : S ⊆ U₁ ∪ U₂ := fun s hs => Or.inl (Or.inl hs)
  obtain ⟨j, hj⟩ := exists_good_multiple hc h00 (T := U₁ ∪ U₂) (fun c' => C.K c' a) (fun c' => C.K c' b)
    (fun c' ys h => C.rv c' a ys h) (fun c' ys h => C.rv c' b ys h)
    (graph_section_definable hSU C.K C.definable a (fun i => Or.inl (haU₁ i)))
    (graph_section_definable hSU C.K C.definable b (fun i => Or.inr (hbU₂ i)))
    c hc0 (Or.inl hcU₁)
  set c' : VF M := ((j + 1 : ℕ) : VF M) * c with hc'
  have hc'0 : c' ≠ 0 := mul_ne_zero (Barycentre.natCast_ne_zero h00 (j + 1) (Nat.succ_ne_zero j)) hc0
  have hvc' : vfValue c = vfValue c' := (vfValue_natCast_mul h00 (j + 1) (Nat.succ_ne_zero j) c).symm
  -- the code at `c'` is the same at `a` and at `b`
  have hsub : ∀ a₁ a₂ : Fin n → VF M,
      SpecialTransformations.Section8.rvFibre (unifGraph C.K) a₁ =
        SpecialTransformations.Section8.rvFibre (unifGraph C.K) a₂ →
      (∀ x : VF M, iRv x.val = iRv c'.val → C.K x a₁ = C.K c' a₁) → C.K c' a₁ ⊆ C.K c' a₂ := by
    intro a₁ a₂ h12 hconst ys hys
    let t : Fin (1 + C.m) → CanonicalRV.RVSort M :=
      Fin.append (fun _ : Fin 1 => rvOf c') (fun i => ⟨ys i, C.rv c' a₁ ys hys i⟩)
    have ht0 : (t (Fin.castAdd C.m 0)).val = iRv c'.val := by
      show (Fin.append (fun _ : Fin 1 => rvOf c') _ (Fin.castAdd C.m 0)).val = _
      rw [Fin.append_left]
      rfl
    have ht1 : (fun i => (t (Fin.natAdd 1 i)).val) = ys := by
      funext i
      show (Fin.append (fun _ : Fin 1 => rvOf c') _ (Fin.natAdd 1 i)).val = _
      rw [Fin.append_right]
    have hmem : t ∈ SpecialTransformations.Section8.rvFibre (unifGraph C.K) a₁ := by
      rw [mem_rvFibre_unifGraph]
      intro x hx
      rw [ht1, hconst x (hx.trans ht0)]
      exact hys
    rw [h12, mem_rvFibre_unifGraph] at hmem
    have h := hmem c' ht0.symm
    rwa [ht1] at h
  have hK : C.K c' a = C.K c' b :=
    Set.Subset.antisymm (hsub a b hab (fun x hx => (hj x hx).1)) (hsub b a hab.symm (fun x hx => (hj x hx).2))
  -- the three equalities of values
  set V₁ : Set M := adjoinPt S (radPt c' a) with hV₁
  set V₂ : Set M := adjoinPt S (radPt c' b) with hV₂
  have e₁ := R.value_vsymm hc G hR hvc' a (hP c hc0 a) (hP c' hc'0 a)
  have e₂ := C.sound c' a b hc'0 hK
  have e₃ := R.value_vsymm hc G hR hvc' b (hP c hc0 b) (hP c' hc'0 b)
  set W : Set M := (U₁ ∪ U₂) ∪ (V₁ ∪ V₂) with hW
  have i₁ : U₁ ∪ V₁ ⊆ W := Set.union_subset (fun s hs => Or.inl (Or.inl hs)) (fun s hs => Or.inr (Or.inl hs))
  have i₂ : V₁ ∪ V₂ ⊆ W := Set.subset_union_right
  have i₃ : U₂ ∪ V₂ ⊆ W := Set.union_subset (fun s hs => Or.inl (Or.inr hs)) (fun s hs => Or.inr (Or.inr hs))
  have i₀ : U₁ ∪ U₂ ⊆ W := Set.subset_union_left
  have f₁ := congrArg (baseChangeKRC hc G i₁) e₁
  have f₂ := congrArg (baseChangeKRC hc G i₂) e₂
  have f₃ := congrArg (baseChangeKRC hc G i₃) e₃
  rw [baseChangeKRC_comp, baseChangeKRC_comp] at f₁ f₂ f₃
  have hW' : baseChangeKRC hc G i₀
        (baseChangeKRC hc G (Set.subset_union_left (t := U₂)) (R.value hc G (radPt c a))) =
      baseChangeKRC hc G i₀
        (baseChangeKRC hc G (Set.subset_union_right (s := U₁)) (R.value hc G (radPt c b))) := by
    rw [baseChangeKRC_comp, baseChangeKRC_comp]
    exact f₁.trans (f₂.trans f₃.symm)
  -- descent: `c'` is definable over `c`
  have hdef : ∀ w ∈ W, (U₁ ∪ U₂).Definable₁ LRV {w} := by
    have hcl : c.val ∈ Substructure.closure LRV (U₁ ∪ U₂) :=
      Substructure.subset_closure (show c.val ∈ U₁ ∪ U₂ from Or.inl hcU₁)
    have hc'def : (U₁ ∪ U₂).Definable₁ LRV {c'.val} :=
      IntegrationInACVF.Section7.definable_singleton_mem_termClosure (natCast_succ_mul_mem_closure hcl j)
    have hpt : ∀ (x : Fin n → VF M), (∀ i, (U₁ ∪ U₂).Definable₁ LRV {(x i).val}) →
        ∀ w ∈ adjoinPt S (radPt c' x), (U₁ ∪ U₂).Definable₁ LRV {w} := by
      rintro x hx w (hw | ⟨i, rfl⟩)
      · exact definable₁_of_mem (hSU hw)
      · refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
        · have he : vfValues (radPt c' x) (Fin.castAdd n i') = c'.val := by
            have hi : i' = 0 := Subsingleton.elim _ _
            simp [vfValues, hi]
          rw [he]
          exact hc'def
        · have he : vfValues (radPt c' x) (Fin.natAdd 1 i') = (x i').val := by simp [vfValues]
          rw [he]
          exact hx i'
    rintro w (hw | hw | hw)
    · exact definable₁_of_mem hw
    · exact hpt a (fun i => definable₁_of_mem (Or.inl (haU₁ i))) w hw
    · exact hpt b (fun i => definable₁_of_mem (Or.inr (hbU₂ i))) w hw
  exact baseChangeKRC_injective_of_definable hdef G hc i₀ hW'

variable {κ : Cardinal} (hs : Saturated M κ) (hsmall : Cardinal.mk S < κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hs hsmall hv in
/-- **Lemma B in global form, from a code.** There is a set `U ⊆ VFⁿ`, definable over `S`, open and
with complement of dimension `< n`, such that every `a ∈ U` has an open neighbourhood `V` with: for
every `b ∈ V` and every `c ≠ 0`, the values of `R` at `(c, a)` and `(c, b)` have the same image over
the union of the two bases. -/
theorem GRep.Code.lemmaB (h00 : M ⊨ Axioms.ACVF00) {R : GRep (M := M) S (1 + n)} (C : R.Code hc G)
    (hR : R.VSymm) (hP : ∀ c : VF M, c ≠ 0 → ∀ x : Fin n → VF M, R.ProperAt (radPt c x)) (hn : 0 < n) :
    ∃ U : Set (Fin n → M), ∃ hU : S.Definable LRV U,
      U ⊆ SpecialTransformations.Section8.vfRawUniverse n ∧
      vfDim (rawRVSpace (M := M) 1)
        (SpecialTransformations.Section8.vfObjectOfRaw
          ((SpecialTransformations.Section8.vfRawUniverse_definable S n).inter hU.compl)) < n ∧
      IsOpen {a : Fin n → VF M | vfValues a ∈ U} ∧
      ∀ a : Fin n → VF M, vfValues a ∈ U → ∃ V : Set (Fin n → VF M), IsOpen V ∧ a ∈ V ∧
        ∀ b ∈ V, ∀ c : VF M, c ≠ 0 →
          baseChangeKRC hc G (Set.subset_union_left (t := adjoinPt S (radPt c b))) (R.value hc G (radPt c a)) =
            baseChangeKRC hc G (Set.subset_union_right (s := adjoinPt S (radPt c a)))
              (R.value hc G (radPt c b)) := by
  obtain ⟨U, hU, hsub, hdim, hopen, hloc⟩ := SpecialTransformations.Section8.lemma_8_9_canonical hc hs hsmall hn hv
    (unifGraph_definable C.K C.definable)
  refine ⟨U, hU, hsub, hdim, hopen, fun a ha => ?_⟩
  obtain ⟨V, hV, haV, hVc⟩ := hloc a ha
  exact ⟨V, hV, haV, fun b hb c hc0 => C.uniform h00 hR hP a b (hVc b hb).symm c hc0⟩

end Reduction

end FourierSection2.Bounded
