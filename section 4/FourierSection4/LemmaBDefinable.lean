import FourierSection4.Normalization
import FourierSection3.IfnCoV

/-!
# Lemma B: the definable set `A'` and the definable `𝔬`-partition `p`

**Lemma B.** Let `A ⊆ VF^{m+1}` be definable and open, `l ≥ 0` and `f ∈ fn(A × Γ^l, KCC)`. There are a
definable open `A' ⊆ A` with `dim_VF (A ∖ A') < m+1` and a definable `𝔬`-partition `p` of `A'` such that
`𝔬(a, p(a)) ⊆ A'` and `f(a', γ) = f(a, γ)` for all `a ∈ A'`, `a' ∈ 𝔬(a, p(a))` and `γ ∈ Γ^l`
(`lemmaB_gamma_definable`; for `l = 0`, `lemmaB_definable`).

Representation, as in `LemmaBGamma`: `f` is given on `VF^l × VF^{m+1} × VF` (points `(c, a, d)`, `γ = v(c)`)
by `F`, `𝔐`-invariant in `d`, with a representative whose codes depend on `c` only through `rv(c)`; the
conclusion holds for every `c`. No bound of the supports is assumed.

Proof.
1. `exists_normalized`: a representative `P` of `f` with codes constant on the cosets of `𝔐` in `d`,
   depending on `c` only through `rv(c)`, and empty outside finitely many cosets of `𝒪`, uniformly in `c`.
2. The relation `a ~ a'`: "`a, a' ∈ A` and `P` has the same codes at `(c, a, d)` and `(c, a', d)` for all
   `c`, `d`" has definable pair tuples (`aRel`). So the pairs `(a, t)` such that `~` holds on `𝔬(a, vrv t)`,
   `vrv t ≥ 0`, form a set definable over `S` (`radRel`), and `A'` is its projection (`accSet`).
3. `p(a)` is the least such radius (`leastRadT`); it is attained, `𝔬(a, p(a)) ⊆ A'`, and `p` is an
   `𝔬`-partition of `A'` with graph `infSet (radRel _)`, definable over `S`.
4. Every point of `A` generic over `S` lies in `A'` (`lemmaB_gamma_codes`: Lemma 8.9 for the functions `Φ`
   and for the support bound, a generic translate in a coset of `𝔐`, and Lemma 7.5). A set definable over
   `S` without generic points has dimension `< m+1` (`vfLocus_dim_lt`).
5. Equal codes give equal values (`pairConst_of_codesEq`), and constancy passes to `F`
   (`pairConst_of_lastInv_sub`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (rawVFSpace rawRVSpace vfValues rvValues vfDim)
open SpecialTransformations.DefinableGeometry (DefSet)
open IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

/-! ### Sets of `VF`-tuples definable over `S`, and their dimension -/

variable (S) in
/-- A set of `VF`-tuples definable over `S`, as a definable set over the code context of `S`. -/
def vfLocus {n : ℕ} (R : Set (Fin n → M)) (hR : DefinableOverBase S.base (fun _ => .vf) R) :
    DefSet (rawVFSpace (M := M) n) S.codes :=
  pureVFFormulaLocus R (hR.common_names.mono (gamma_named_code_context_names S.C S.Ξ S.hΞ))

theorem mem_vfLocus {n : ℕ} (R : Set (Fin n → M)) (hR : DefinableOverBase S.base (fun _ => .vf) R)
    (x : Fin n → VFType (M := M)) : x ∈ (vfLocus S R hR).carrier ↔ vfValues x ∈ R := Iff.rfl

/-- **A set definable over `S` without points generic over `S` has dimension `< n`.** -/
theorem vfLocus_dim_lt {n : ℕ} (hn : 0 < n) (R : Set (Fin n → M))
    (hR : DefinableOverBase S.base (fun _ => .vf) R)
    (hno : ∀ a : Fin n → VFType (M := M), vfValues a ∈ R →
      ¬ AlgebraicIndependent (vfParameterField S.base.real) a) :
    vfDim (rawRVSpace (M := M) 1) (vfLocus S R hR) < n := by
  apply pure_vf_dimension_lt_of_no_independent S.hc (gammaNamedCodeContext S.C S.Ξ S.hΞ) hn
  intro p hp
  exact hno p.val p.property
    (algebraicIndependent_of_larger_base (gamma_named_code_context_base S.C S.Ξ S.hΞ) p.val hp)

/-- **A set of dimension `< n` has no point generic over `S`.** -/
theorem vfLocus_no_generic {n : ℕ} (R : Set (Fin n → M)) (hR : DefinableOverBase S.base (fun _ => .vf) R)
    (hdim : vfDim (rawRVSpace (M := M) 1) (vfLocus S R hR) < n) (a : Fin n → VFType (M := M))
    (ha : vfValues a ∈ R) : ¬ AlgebraicIndependent (vfParameterField S.base.real) a := fun hind =>
  pure_vf_small_has_no_independent S.hc (vfLocus S R hR) hdim ⟨a, ha⟩
    (gamma_named_code_context_generic S.C S.Ξ S.hΞ S.hc a hind)

/-! ### The least radius of a definable relation -/

section Least

variable {m : ℕ}

/-- The least radius `≥ 0` on which the relation holds (`1` where there is none). -/
def leastRadT (R : PairRel S m) (a : Fin (m+1) → VFType (M := M)) : Values.Gamma (M := M) :=
  if h : ∃ γ₀, FiniteThresholds.IsInfimum (radiiAt (radRel R) a) γ₀ then h.choose else 1

theorem leastRadT_spec (R : PairRel S m) (a : Fin (m+1) → VFType (M := M)) (hne : ∃ γ, ConstRR R a γ) :
    FiniteThresholds.IsInfimum (radiiAt (radRel R) a) (leastRadT R a) := by
  have h := exists_inf_radRel R a hne
  simp only [leastRadT, dite_eq_left h]
  exact h.choose_spec

/-- The least radius is attained. -/
theorem constRR_leastRadT (R : PairRel S m) (a : Fin (m+1) → VFType (M := M)) (hne : ∃ γ, ConstRR R a γ) :
    ConstRR R a (leastRadT R a) :=
  constRR_of_inf R a (leastRadT_spec R a hne) hne

/-- **The least radius is an `𝔬`-partition** of the set of the points that have a radius. -/
theorem leastRadT_eq_of_close (R : PairRel S m) (a a' : Fin (m+1) → VFType (M := M))
    (hne : ∃ γ, ConstRR R a γ) (h : ∀ i, (leastRadT R a).val < vval (a' i - a i)) :
    (∃ γ, ConstRR R a' γ) ∧ leastRadT R a' = leastRadT R a := by
  have hi := leastRadT_spec R a hne
  have hc := constRR_leastRadT R a hne
  have hc' : ConstRR R a' (leastRadT R a) := (constRR_iff_of_close h).mp hc
  have hne' : ∃ γ, ConstRR R a' γ := ⟨_, hc'⟩
  have hi' := leastRadT_spec R a' hne'
  have h1 : leastRadT R a' ≤ leastRadT R a := hi'.1 _ ((mem_radiiAt_radRel R a' _).mpr hc')
  have h0' : ∀ i, (leastRadT R a').val < vval (a i - a' i) := fun i => by
    rw [FourierSection3.vval_sub_comm]
    exact lt_of_le_of_lt (show (leastRadT R a').val ≤ (leastRadT R a).val from h1) (h i)
  have hc'' : ConstRR R a (leastRadT R a') := (constRR_iff_of_close h0').mp (constRR_leastRadT R a' hne')
  exact ⟨hne', le_antisymm h1 (hi.1 _ ((mem_radiiAt_radRel R a _).mpr hc''))⟩

/-- **The graph of the least radius** is `infSet (radRel R)`. -/
theorem mem_infSet_radRel (R : PairRel S m) (a : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t) :
    Fin.snoc (vfValues a) t ∈ infSet (radRel R) ↔ (∃ γ, ConstRR R a γ) ∧ cval t ht = leastRadT R a := by
  rw [mem_infSet _ (radRel_nz R) a t ht]
  constructor
  · intro hinf
    have hne : ∃ γ, ConstRR R a γ := by
      by_contra hno
      obtain ⟨b, hb⟩ := exists_gt (cval t ht)
      exact absurd (hinf.2 b (fun γ hγ => absurd ⟨γ, (mem_radiiAt_radRel R a γ).mp hγ⟩ hno)) (not_le.mpr hb)
    exact ⟨hne, FiniteThresholds.infimum_unique hinf (leastRadT_spec R a hne)⟩
  · rintro ⟨hne, he⟩
    rw [he]
    exact leastRadT_spec R a hne

/-- The points that have a radius: the projection of `radRel R`. -/
def accSet (R : PairRel S m) : Set (Fin (m+1) → M) := (fun w => w ∘ Fin.castSucc) '' radRel R

theorem accSet_definable (R : PairRel S m) : DefinableOverBase S.base (fun _ => .vf) (accSet R) := by
  have h := (radRel_definable R).image_real (Fin.castSucc : Fin (m+1) → Fin (m+1+1))
  have hs : sortCT m ∘ (Fin.castSucc : Fin (m+1) → Fin (m+1+1)) = fun _ => SortTag.vf := by
    funext i; simp only [sortCT, Function.comp_apply, Fin.snoc_castSucc]
  rw [hs] at h
  exact h

theorem accSet_vf (R : PairRel S m) {u : Fin (m+1) → M} (hu : u ∈ accSet R) (i : Fin (m+1)) : iVF (u i) := by
  obtain ⟨w, hw, rfl⟩ := hu
  have := hw.2.2 i.castSucc
  simp only [sortCT, Fin.snoc_castSucc] at this
  exact this

theorem mem_accSet (R : PairRel S m) (a : Fin (m+1) → VFType (M := M)) :
    vfValues a ∈ accSet R ↔ ∃ γ, ConstRR R a γ := by
  constructor
  · rintro ⟨w, hw, hwa⟩
    have ht : NonzeroRV (w (Fin.last _)) := radRel_nz R w hw
    have he : w = Fin.snoc (vfValues a) (w (Fin.last _)) := by
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; exact congrFun hwa i
    rw [he] at hw
    exact ⟨_, (mem_radRel R a _ ht).mp hw⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨t, ht, rfl⟩ := exists_cval γ
    refine ⟨_, (mem_radRel R a t ht).mpr hγ, ?_⟩
    funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]

end Least

theorem disc_self_mem {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (γ : Values.Gamma (M := M)) :
    a ∈ Disc a γ (vfUniv m) :=
  ⟨fun i => by rw [sub_self]; exact gamma_lt_vval_zero γ, vfValues_mem_vfUniv a⟩

/-! ### Local constancy data -/

variable (S) in
/-- **The conclusion of Lemma B** for a property `K a ρ` ("`f` is constant on `𝔬(a, ρ)`"): a set `A' ⊆ A`
definable over `S` with `dim_VF (A ∖ A') < m+1`, and an `𝔬`-partition `p ≥ 0` of `A'` with graph definable
over `S`, such that `𝔬(a, p(a)) ⊆ A'` and `K a (p a)` for every `a ∈ A'`. -/
structure LocConstData (m : ℕ) (A : Set (Fin (m+1) → M))
    (K : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M) → Prop) where
  /-- The set `A'`. -/
  A' : Set (Fin (m+1) → M)
  definable : DefinableOverBase S.base (fun _ => .vf) A'
  sub : A' ⊆ A
  bad_definable : DefinableOverBase S.base (fun _ => .vf) (A \ A')
  /-- `dim_VF (A ∖ A') < m+1`. -/
  dim_lt : vfDim (rawRVSpace (M := M) 1) (vfLocus S (A \ A') bad_definable) < m+1
  /-- The partition `p`. -/
  p : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)
  /-- The graph of `p` on `A'`, the radii coded in `RV`. -/
  G : Set (Fin (m+1+1) → M)
  G_definable : DefinableOverBase S.base (sortCT m) G
  graph : ∀ (a : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t),
    Fin.snoc (vfValues a) t ∈ G ↔ vfValues a ∈ A' ∧ cval t ht = p a
  one_le : ∀ a, vfValues a ∈ A' → 1 ≤ p a
  /-- `𝔬(a, p(a)) ⊆ A'`: in particular `A'` is open. -/
  disc_sub : ∀ a, vfValues a ∈ A' → ∀ a' ∈ Disc a (p a) (vfUniv m), vfValues a' ∈ A'
  /-- `p` is an `𝔬`-partition of `A'`. -/
  partition : ∀ a, vfValues a ∈ A' → ∀ a' ∈ Disc a (p a) (vfUniv m), p a' = p a
  const : ∀ a, vfValues a ∈ A' → K a (p a)

/-- Weakening of the property. -/
def LocConstData.imp {m : ℕ} {A : Set (Fin (m+1) → M)}
    {K K' : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M) → Prop} (D : LocConstData S m A K)
    (h : ∀ a ρ, K a ρ → K' a ρ) : LocConstData S m A K' :=
  { D with const := fun a ha => h a _ (D.const a ha) }

/-- **Every point of `A` generic over `S` lies in `A'`.** -/
theorem LocConstData.generic_mem {m : ℕ} {A : Set (Fin (m+1) → M)}
    {K : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M) → Prop} (D : LocConstData S m A K)
    (a : Fin (m+1) → VFType (M := M)) (haA : vfValues a ∈ A)
    (ha : AlgebraicIndependent (vfParameterField S.base.real) a) : vfValues a ∈ D.A' := by
  by_contra hn
  exact vfLocus_no_generic _ D.bad_definable D.dim_lt a ⟨haA, hn⟩ ha

/-- **Local constancy data from a definable relation**: if every point of `A` generic over `S` has a radius
on which the relation holds, and the relation is only between points of `A`. -/
def locConstData_of_rel {m : ℕ} (R : PairRel S m) (A : Set (Fin (m+1) → M))
    (hA : DefinableOverBase S.base (fun _ => .vf) A)
    (hRA : ∀ a a', R.rel a a' → vfValues a ∈ A)
    (hgen : ∀ a : Fin (m+1) → VFType (M := M), vfValues a ∈ A →
      AlgebraicIndependent (vfParameterField S.base.real) a → ∃ γ, ConstRR R a γ) :
    LocConstData S m A (fun a ρ => ∀ x ∈ Disc a ρ (vfUniv m), ∀ x' ∈ Disc a ρ (vfUniv m), R.rel x x') where
  A' := accSet R
  definable := accSet_definable R
  sub := by
    intro u hu
    let a : Fin (m+1) → VFType (M := M) := fun i => ⟨u i, accSet_vf R hu i⟩
    have hua : u = vfValues a := rfl
    rw [hua] at hu ⊢
    obtain ⟨γ, hγ⟩ := (mem_accSet R a).mp hu
    exact hRA a a (hγ.1 a (disc_self_mem a γ) a (disc_self_mem a γ))
  bad_definable := hA.sdiff (accSet_definable R)
  dim_lt := vfLocus_dim_lt (Nat.succ_pos m) _ _ (fun a ha hind =>
    ha.2 ((mem_accSet R a).mpr (hgen a ha.1 hind)))
  p := leastRadT R
  G := infSet (radRel R)
  G_definable := infSet_definable S (radRel R) (radRel_definable R)
  graph := fun a t ht => by rw [mem_infSet_radRel R a t ht, mem_accSet]
  one_le := fun a ha => (constRR_leastRadT R a ((mem_accSet R a).mp ha)).2
  disc_sub := fun a ha a' ha' =>
    (mem_accSet R a').mpr (leastRadT_eq_of_close R a a' ((mem_accSet R a).mp ha) ha'.1).1
  partition := fun a ha a' ha' => (leastRadT_eq_of_close R a a' ((mem_accSet R a).mp ha) ha'.1).2
  const := fun a ha => (constRR_leastRadT R a ((mem_accSet R a).mp ha)).1

/-! ### Lemma B at the level of codes, at generic points -/

variable {l m : ℕ}

/-- **Uniform code constancy at a generic point**: for `a` generic over `S` there is `ρ` such that `P` has
the same codes at `(c, a₁, d)` and `(c, a₂, d)` for all `a₁, a₂ ∈ 𝔬(a, ρ)`, all `d` and all `c`. -/
theorem lemmaB_gamma_codes (P : S.FRep (l+m+1)) (h1 : CodesMM S P) (h2 : CodesRV S P) (h3 : CodesSupp S P)
    (a : Fin (m+1) → VFType (M := M)) (ha : AlgebraicIndependent (vfParameterField S.base.real) a) :
    ∃ ρ : Values.Gamma (M := M), ∀ a₁ ∈ Disc a ρ (vfUniv m), ∀ a₂ ∈ Disc a ρ (vfUniv m),
      ∀ (d : VFType (M := M)) (c : Fin l → VFType (M := M)),
        CodesEq S P (gpt c (Fin.snoc a₁ d)) (gpt c (Fin.snoc a₂ d)) := by
  obtain ⟨β, ρ₁, hsupp⟩ := gsupport_near_generic S P h3 a ha
  obtain ⟨s, hs, hsβ⟩ := exists_cval β
  have hne : ∀ d : Fin 1 → VFType (M := M), ∃ γ, ConstRR (gRel S P) (fibrePt a d) γ := by
    intro d
    obtain ⟨γ, hγ⟩ := gcodes_near_generic S P h1 h2 a ha (d 0)
    refine ⟨max γ 1, fun x hx x' hx' c => ?_, le_max_right _ _⟩
    have hb : ∀ y ∈ Disc (fibrePt a d) (max γ 1) (vfUniv (m+1)), y ∈ vBall (fibrePt a d) γ :=
      fun y hy i => lt_of_le_of_lt (show γ.val ≤ (max γ 1).val from le_max_left _ _) (hy.1 i)
    exact (hγ x (hb x hx) c).trans (hγ x' (hb x' hx') c).symm
  obtain ⟨β₂, hβ₂⟩ := uniform_rel (gRel S P) a s hs hne
  refine ⟨max β₂ ρ₁, fun a₁ ha₁ a₂ ha₂ d c => ?_⟩
  by_cases hd : (cval s hs).val ≤ vval d
  · exact hβ₂ a₁ (Disc.anti (le_max_left _ _) ha₁) a₂ (Disc.anti (le_max_left _ _) ha₂) d hd c
  · have hd' : vval d < β.val := by rw [← hsβ]; exact lt_of_not_ge hd
    have hb : ∀ y ∈ Disc a (max β₂ ρ₁) (vfUniv m), y ∈ vBall a ρ₁ :=
      fun y hy i => lt_of_le_of_lt (show ρ₁.val ≤ (max β₂ ρ₁).val from le_max_right _ _) (hy.1 i)
    intro G hG
    rw [hsupp a₁ (hb a₁ ha₁) c d hd' G hG, hsupp a₂ (hb a₂ ha₂) c d hd' G hG]

/-! ### The relation "same codes at `(c, a, d)` and `(c, a', d)` for all `c`, `d`, and `a, a' ∈ A`" -/

section Rel

variable {α : Type}

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_pmk' {ι : Type} {k : ℕ} (w : ι → α) (X X' : Fin (k+1) → ι) (D E : ι) :
    w ∘ pmk X X' D E = pmk (w ∘ X) (w ∘ X') (w D) (w E) := by
  funext j
  refine Fin.lastCases ?_ (fun j₁ => ?_) j
  · simp only [Function.comp_apply, pmk, Fin.snoc_last]
  · refine Fin.lastCases ?_ (fun j₂ => ?_) j₁
    · simp only [Function.comp_apply, pmk, Fin.snoc_castSucc, Fin.snoc_last]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j₂
      · simp only [Function.comp_apply, pmk, Fin.snoc_castSucc, Fin.append_left]
      · simp only [Function.comp_apply, pmk, Fin.snoc_castSucc, Fin.append_right]

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_snoc' {ι : Type} {k : ℕ} (w : ι → α) (X : Fin k → ι) (L : ι) :
    w ∘ (Fin.snoc X L : Fin (k+1) → ι) = Fin.snoc (w ∘ X) (w L) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Function.comp_apply, Fin.snoc_last]
  · simp only [Function.comp_apply, Fin.snoc_castSucc]

/-- `((x, x', d, e), d₀) ↦ ((x, d₀), (x', d₀), d₀, d₀)`, on indices. -/
def tauIdx (m : ℕ) : Fin (pairDim (m+1) + 1) → Fin (pairDim m + 1 + 1) :=
  pmk (Fin.snoc (fun i : Fin (m+1) => (iX i).castSucc) (Fin.last _))
    (Fin.snoc (fun i : Fin (m+1) => (iX' i).castSucc) (Fin.last _)) (Fin.last _) (Fin.last _)

omit [M ⊨ Axioms.ACVF] in
theorem snoc_comp_tauIdx (z : Fin (pairDim m + 1) → VFType (M := M)) (d : VFType (M := M)) :
    (Fin.snoc (vfValues z) d.val : Fin (pairDim m + 1 + 1) → M) ∘ tauIdx m =
      vfValues (pmk (Fin.snoc (pX z) d) (Fin.snoc (pX' z) d) d d) := by
  have hv : ∀ {k : ℕ} (y : Fin k → VFType (M := M)), vfValues y = Subtype.val ∘ y := fun _ => rfl
  rw [tauIdx, comp_pmk', comp_snoc', comp_snoc', hv (pmk _ _ d d), comp_pmk', comp_snoc', comp_snoc']
  have e1 : (Fin.snoc (vfValues z) d.val : Fin (pairDim m + 1 + 1) → M) ∘ (fun i : Fin (m+1) => (iX i).castSucc) =
      Subtype.val ∘ pX z := by
    funext i; simp only [Function.comp_apply, Fin.snoc_castSucc, vfValues, pX]
  have e2 : (Fin.snoc (vfValues z) d.val : Fin (pairDim m + 1 + 1) → M) ∘ (fun i : Fin (m+1) => (iX' i).castSucc) =
      Subtype.val ∘ pX' z := by
    funext i; simp only [Function.comp_apply, Fin.snoc_castSucc, vfValues, pX']
  rw [e1, e2, Fin.snoc_last]

variable (S) in
/-- The tuples `((x, x', d, e), d₀)` with equal codes at `(c, x, d₀)` and `(c, x', d₀)` for every `c`. -/
def aPhi (P : S.FRep (l+m+1)) : Set (Fin (pairDim m + 1 + 1) → M) :=
  {w | w ∘ tauIdx m ∈ gPairs S P ∧ w ∈ sortedUniverse (fun _ => SortTag.vf)}

variable (S) in
/-- The pair tuples `(x, x', d, e)` with `x, x' ∈ A` and equal codes at `(c, x, d₀)`, `(c, x', d₀)` for all
`c`, `d₀`. -/
def aPairs (P : S.FRep (l+m+1)) (A : Set (Fin (m+1) → M)) : Set (Fin (pairDim m + 1) → M) :=
  ({z | z ∘ (fun i : Fin (m+1) => iX i) ∈ A ∧ z ∈ sortedUniverse (fun _ => SortTag.vf)} ∩
    {z | z ∘ (fun i : Fin (m+1) => iX' i) ∈ A ∧ z ∈ sortedUniverse (fun _ => SortTag.vf)}) ∩
  {z | z ∈ sortedUniverse (fun _ => SortTag.vf) ∧ ∀ x, sortEval SortTag.vf x → Fin.snoc z x ∈ aPhi S P}

theorem aPairs_definable (P : S.FRep (l+m+1)) (A : Set (Fin (m+1) → M))
    (hA : DefinableOverBase S.base (fun _ => .vf) A) :
    DefinableOverBase S.base (fun _ => .vf) (aPairs S P A) := by
  have h1 := hA.preimage_real (fun _ : Fin (pairDim m + 1) => SortTag.vf) (fun i : Fin (m+1) => iX i)
  have h2 := hA.preimage_real (fun _ : Fin (pairDim m + 1) => SortTag.vf) (fun i : Fin (m+1) => iX' i)
  have hΦ : DefinableOverBase S.base (fun _ : Fin (pairDim m + 1 + 1) => SortTag.vf) (aPhi S P) :=
    (gPairs_definable P).preimage_real _ (tauIdx m)
  have h3 := hΦ.forall_last
  exact (h1.inter h2).inter h3

theorem mem_aPairs (P : S.FRep (l+m+1)) (A : Set (Fin (m+1) → M)) (z : Fin (pairDim m + 1) → VFType (M := M)) :
    vfValues z ∈ aPairs S P A ↔ vfValues (pX z) ∈ A ∧ vfValues (pX' z) ∈ A ∧
      ∀ (d : VFType (M := M)) (c : Fin l → VFType (M := M)),
        CodesEq S P (gpt c (Fin.snoc (pX z) d)) (gpt c (Fin.snoc (pX' z) d)) := by
  have hz : vfValues z ∈ sortedUniverse (fun _ : Fin (pairDim m + 1) => SortTag.vf) := fun k => (z k).property
  have key : ∀ d : VFType (M := M), (Fin.snoc (vfValues z) d.val : Fin (pairDim m + 1 + 1) → M) ∈ aPhi S P ↔
      ∀ c : Fin l → VFType (M := M), CodesEq S P (gpt c (Fin.snoc (pX z) d)) (gpt c (Fin.snoc (pX' z) d)) := by
    intro d
    constructor
    · rintro ⟨h, -⟩
      rw [snoc_comp_tauIdx, mem_gPairs, pX_pmk, pX'_pmk] at h
      exact h
    · intro h
      refine ⟨?_, fun k => ?_⟩
      · rw [snoc_comp_tauIdx, mem_gPairs, pX_pmk, pX'_pmk]; exact h
      · refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [Fin.snoc_last]; exact d.property
        · rw [Fin.snoc_castSucc]; exact (z i).property
  constructor
  · rintro ⟨⟨⟨hA1, -⟩, ⟨hA2, -⟩⟩, -, hall⟩
    exact ⟨hA1, hA2, fun d c => (key d).mp (hall d.val d.property) c⟩
  · rintro ⟨hA1, hA2, hall⟩
    exact ⟨⟨⟨hA1, hz⟩, ⟨hA2, hz⟩⟩, hz, fun x hx => (key ⟨x, hx⟩).mpr (hall ⟨x, hx⟩)⟩

variable (S) in
/-- The relation "`a, a' ∈ A`, and `P` has the same codes at `(c, a, d)` and `(c, a', d)` for all `c`, `d`". -/
def aRel (P : S.FRep (l+m+1)) (A : Set (Fin (m+1) → M)) (hA : DefinableOverBase S.base (fun _ => .vf) A) :
    PairRel S m where
  rel a a' := vfValues a ∈ A ∧ vfValues a' ∈ A ∧ ∀ (d : VFType (M := M)) (c : Fin l → VFType (M := M)),
    CodesEq S P (gpt c (Fin.snoc a d)) (gpt c (Fin.snoc a' d))
  E := aPairs S P A
  definable := aPairs_definable P A hA
  mem := mem_aPairs P A

end Rel

/-! ### Lemma B -/

/-- **`A` is open.** -/
def IsOpenVF {m : ℕ} (A : Set (Fin (m+1) → M)) : Prop :=
  ∀ a : Fin (m+1) → VFType (M := M), vfValues a ∈ A →
    ∃ ρ : Values.Gamma (M := M), ∀ x ∈ Disc a ρ (vfUniv m), vfValues x ∈ A

/-- **Lemma B at the level of codes**: for a representative `P` with (H1)–(H3) and a definable open `A`,
the set `A'` and the `𝔬`-partition `p`, with `P` having the same codes at `(c, x, d)` and `(c, x', d)` for
all `x, x' ∈ 𝔬(a, p(a))`, `a ∈ A'`, and all `c`, `d`. -/
def lemmaB_codes_data (P : S.FRep (l+m+1)) (h1 : CodesMM S P) (h2 : CodesRV S P) (h3 : CodesSupp S P)
    (A : Set (Fin (m+1) → M)) (hA : DefinableOverBase S.base (fun _ => .vf) A) (hopen : IsOpenVF A) :
    LocConstData S m A (fun a ρ => ∀ x ∈ Disc a ρ (vfUniv m), ∀ x' ∈ Disc a ρ (vfUniv m),
      ∀ (d : VFType (M := M)) (c : Fin l → VFType (M := M)),
        CodesEq S P (gpt c (Fin.snoc x d)) (gpt c (Fin.snoc x' d))) :=
  (locConstData_of_rel (aRel S P A hA) A hA (fun _ _ h => h.1) (fun a haA ha => by
    obtain ⟨ρ, hρ⟩ := lemmaB_gamma_codes P h1 h2 h3 a ha
    obtain ⟨ρ₀, hρ₀⟩ := hopen a haA
    refine ⟨max (max ρ ρ₀) 1, fun x hx x' hx' => ?_, le_max_right _ _⟩
    have hx1 : x ∈ Disc a ρ (vfUniv m) := Disc.anti ((le_max_left ρ ρ₀).trans (le_max_left _ _)) hx
    have hx1' : x' ∈ Disc a ρ (vfUniv m) := Disc.anti ((le_max_left ρ ρ₀).trans (le_max_left _ _)) hx'
    have hx0 : x ∈ Disc a ρ₀ (vfUniv m) := Disc.anti ((le_max_right ρ ρ₀).trans (le_max_left _ _)) hx
    have hx0' : x' ∈ Disc a ρ₀ (vfUniv m) := Disc.anti ((le_max_right ρ ρ₀).trans (le_max_left _ _)) hx'
    exact ⟨hρ₀ x hx0, hρ₀ x' hx0', fun d c => hρ x hx1 x' hx1' d c⟩)).imp
    (fun _ _ h x hx x' hx' => (h x hx x' hx').2.2)

/-- **Lemma B** (with `Γ`-parameters). Let `F` on `VF^l × VF^{m+1} × VF` be `𝔐`-invariant in the last
coordinate, with a representative whose codes depend on the block `c ∈ VF^l` only through `rv(c)`, and let
`A ⊆ VF^{m+1}` be open and definable over `S`. There are `A' ⊆ A` definable over `S` with
`dim_VF (A ∖ A') < m+1` and an `𝔬`-partition `p` of `A'` with graph definable over `S` such that
`𝔬(a, p(a)) ⊆ A'` and, for every `a ∈ A'` and every `c` (every `γ = v(c) ∈ Γ^l`), `f(-, c)` is constant on
`𝔬(a, p(a))`: `f(a', c) = f(a'', c)` in `KCC_{a', a'', c}`. -/
theorem lemmaB_gamma_definable (F : S.Fn (l+m+1)) (hF : LastInv S MMset F) (Q : S.FRep (l+m+1))
    (hQ : (⟦Q⟧ : S.Fn (l+m+1)) = F) (hinv : RvInv S Q)
    (A : Set (Fin (m+1) → M)) (hA : DefinableOverBase S.base (fun _ => .vf) A) (hopen : IsOpenVF A) :
    Nonempty (LocConstData S m A (fun a ρ => ∀ c : Fin l → VFType (M := M),
      PairConst S F {x | ∃ a' ∈ Disc a ρ (vfUniv m), x = gx c a'})) := by
  obtain ⟨P, hO, h1, h2, h3⟩ := exists_normalized F hF Q hQ hinv
  refine ⟨(lemmaB_codes_data P h1 h2 h3 A hA hopen).imp (fun a ρ h c => ?_)⟩
  refine pairConst_of_lastInv_sub (pairConst_of_codesEq S P _ ?_) hO
  rintro x ⟨a₁, ha₁, rfl⟩ x' ⟨a₂, ha₂, rfl⟩ d
  rw [snoc_append_eq, snoc_append_eq]
  exact h a₁ ha₁ a₂ ha₂ d c

end FourierSection4
