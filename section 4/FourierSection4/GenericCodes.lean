import FourierSection4.LocallyConstant
import FourierSection3.OODecomposition
import «section 2».PartitionBoundedVF
import Section8.RVFibreGamma
import Integration7.GenericRVPolydiscs

/-!
# Codes at generic points (first part of Lemma B)

Let `P` be a representative of an integrable function on `VF^{m+1} × VF` whose codes are constant on
the cosets of `𝔐` in the last coordinate (Section 3's `exists_normal_rep`).

* `codeGraph_raw`: the graph of the code of a term is definable over a set of real parameters whose VF
  points are those of the base (the `Γ`-parameters of the base are named by `RV` codes).
* `code_const_near_generic` (**Lemma 8.9 at generic points**, *Special transformations*,
  `rvFibre_locallyConstant_of_independent`): at a point algebraically independent over the VF points of
  the base, the code of a term is constant on a polydisc around it.
* `exists_generic_shift`: if `a` is generic over the base, every `d` has a translate `d'` by an element
  of `𝔐` with `(a, d')` generic (a point of `1 + 𝔐` transcendental over `S⟨a, d⟩`, by saturation:
  `exists_independent_in_nonzero_rv_polydisc` of *Integration in ACVF*).
* `codesEq_near_generic`: **for `a` generic over the base and every `d`, the codes of `P` are constant on
  a polydisc around `(a, d)`** (translate to `(a, d')` and use the `𝔐`-invariance of the codes).

This is the form in which Lemma 8.9 is used: its statement upstream (`lemma_8_9_gamma_base`) bounds the
`VF`-dimension of the bad set, and that bound is proved there exactly as "no point of the bad set is
algebraically independent over the base" (`vfDim_lt_of_no_independent`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues tupleRV)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

/-- Codes of the base are not VF points. -/
theorem vf_not_mem_codes {k : ℕ} (t : Fin k → GammaParameters.Code (M := M)) (x : VFType (M := M))
    (hx : x.val ∈ Set.range (GammaParameters.rawTuple t)) : False := by
  obtain ⟨i, hi⟩ := hx
  have h1 : sortEval SortTag.rv (GammaParameters.rawTuple t i) := GammaParameters.raw_rv (t i)
  have h2 : sortEval SortTag.vf (GammaParameters.rawTuple t i) := hi ▸ x.property
  exact absurd (CanonicalStructure.sort_unique (inferInstance : M ⊨ Axioms.ACVF) h2 h1) (by decide)

variable (S) in
/-- **The graph of a code is definable over a set of real parameters with the VF points of the
base.** -/
theorem codeGraph_raw {n k : ℕ} (G : S.Rep n k) :
    ∃ A : Set M, vfParameterField A = vfParameterField S.base.real ∧ A.Definable LRV (codeGraph S G) := by
  obtain ⟨k', t, h⟩ := (codeGraph_definable S G).specialize
  refine ⟨S.base.real ∪ Set.range (GammaParameters.rawTuple t), ?_, ?_⟩
  · unfold vfParameterField
    congr 1
    ext x
    exact ⟨fun hx => hx.resolve_right (fun h => (vf_not_mem_codes t x h).elim), Or.inl⟩
  · let e : Fin (n+1) ⊕ Fin (G.arity + 1) ≃ Fin ((n+1) + (G.arity + 1)) := finSumFinEquiv
    convert h.raw_definable.preimage_comp e.symm using 1
    ext z
    change z ∈ codeGraph S G ↔ (z ∘ e.symm) ∘ e ∈ codeGraph S G
    have he : (z ∘ e.symm) ∘ e = z := funext (fun i => congrArg z (e.symm_apply_apply i))
    rw [he]


/-- The ball of radius `γ` around `c` in `VF^n`, in the form of Section 3's discs. -/
def vBall {n : ℕ} (c : Fin n → VFType (M := M)) (γ : Values.Gamma (M := M)) : Set (Fin n → VFType (M := M)) :=
  {x | ∀ i, γ.val < vval (x i - c i)}

variable (S) in
/-- **Lemma 8.9 at generic points for codes**: at a point `y` algebraically independent over the
VF points of the base, the code of a term is constant on a polydisc around `y`. -/
theorem code_const_near_generic {n k : ℕ} (G : S.Rep n k) (y : Fin (n+1) → VFType (M := M))
    (hy : AlgebraicIndependent (vfParameterField S.base.real) y) :
    ∃ γ : Values.Gamma (M := M), ∀ z ∈ vBall y γ, code S G z = code S G y := by
  letI : Valued (VFType (M := M)) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  obtain ⟨A, hA, hdef⟩ := codeGraph_raw S G
  rw [← hA] at hy
  obtain ⟨U, hU, hyU, hUc⟩ := SpecialTransformations.Section8.rvFibre_locallyConstant_of_independent
    S.hc Values.presentation_compatible hdef y hy
  obtain ⟨γ, hγ⟩ := DiamondIntegral.Section2.exists_vfBall_subset_nhds Values.presentation_compatible y
    (hU.mem_nhds hyU)
  refine ⟨γ, fun z hz => ?_⟩
  have := hUc z (hγ hz)
  rwa [rvFibre_codeGraph, rvFibre_codeGraph] at this


theorem sub_one_mem_MMset_of_rv (x : VFType (M := M))
    (h : CanonicalRV.encodedRv x = CanonicalRV.encodedRv (1 : VFType (M := M))) : x - 1 ∈ MMset := by
  have h1 : (1 : VFType (M := M)).val ≠ iVFZero := by
    intro h0
    have : (1 : VFType (M := M)) = 0 := Subtype.ext h0
    exact (one_ne_zero : (1 : VFType (M := M)) ≠ 0) this
  have hc := (CanonicalRV.encoded_eq_iff_close x.property (1 : VFType (M := M)).property h1).mp
    (congrArg Subtype.val h)
  have ht : NonzeroRV (CanonicalRV.encodedRv (1 : VFType (M := M))).val := by
    refine ⟨(CanonicalRV.encodedRv (1 : VFType (M := M))).property, fun h0 => ?_⟩
    exact (one_ne_zero : (1 : VFType (M := M)) ≠ 0) ((CanonicalRV.encodedRv_zero_iff (1 : VFType (M := M))).mp h0)
  have hv := (lt_vval_iff_not_iLe _ ht (x - 1)).mpr hc
  have h1v : (cval _ ht) = 1 := Subtype.ext vval_one
  rw [h1v] at hv
  exact hv


/-! ### Field theory -/


theorem transcendental_add_mem {K : Type} [Field K] (F : Subfield K) {x c : K} (hc : c ∈ F)
    (hx : Transcendental F x) : Transcendental F (x + c) := by
  intro ⟨p, hp0, hp⟩
  apply hx
  refine ⟨p.comp (Polynomial.X + Polynomial.C ⟨c, hc⟩), fun h => hp0 ((Polynomial.comp_X_add_C_eq_zero_iff).mp h), ?_⟩
  rw [Polynomial.aeval_comp]
  have : (algebraMap (↥F) K) ⟨c, hc⟩ = c := rfl
  simpa [this] using hp

theorem algebraicIndependent_of_subfield_le' {K ι : Type} [Field K]
    {E F : Subfield K} (hEF : E ≤ F) (x : ι → K) (hx : AlgebraicIndependent F x) :
    AlgebraicIndependent E x := by
  let : Algebra E F := (Subfield.inclusion hEF).toAlgebra
  let : IsScalarTower E F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.restrictScalars (algebraMap E F).injective

theorem transcendental_of_adjoin_le {K ι : Type} [Field K] (E F : Subfield K) (hEF : E ≤ F)
    (a : ι → K) (ha : ∀ i, a i ∈ F) {y : K} (hy : Transcendental F y) :
    Transcendental (Algebra.adjoin E (Set.range a)) y := by
  have hle : (Algebra.adjoin E (Set.range a)).toSubring ≤ F.toSubring := by
    intro z hz
    refine Algebra.adjoin_induction (hx := hz) (fun w hw => ?_) (fun r => hEF r.property)
      (fun _ _ _ _ h1 h2 => F.add_mem h1 h2) (fun _ _ _ _ h1 h2 => F.mul_mem h1 h2)
    obtain ⟨i, rfl⟩ := hw
    exact ha i
  let : Algebra (Algebra.adjoin E (Set.range a)) F := (Subring.inclusion hle).toAlgebra
  let : IsScalarTower (Algebra.adjoin E (Set.range a)) F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine hy.restrictScalars ?_
  intro u v h
  have h' : ((algebraMap (Algebra.adjoin E (Set.range a)) F u : F) : K) = ((algebraMap (Algebra.adjoin E (Set.range a)) F v : F) : K) := by rw [h]
  exact Subtype.ext h'

theorem indep_snoc {K : Type} [Field K] (E F : Subfield K) (hEF : E ≤ F) {n : ℕ} (a : Fin n → K)
    (ha : AlgebraicIndependent E a) (haF : ∀ i, a i ∈ F) {y : K} (hy : Transcendental F y) :
    AlgebraicIndependent E (Fin.snoc a y : Fin (n+1) → K) := by
  have h := (ha.option_iff_transcendental y).mpr (transcendental_of_adjoin_le E F hEF a haF hy)
  have he : (Fin.snoc a y : Fin (n+1) → K) = (fun o : Option (Fin n) => o.elim y a) ∘ finSuccEquivLast := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [he]
  exact h.comp _ finSuccEquivLast.injective


/-- **A generic shift inside a coset of `𝔐`.** If `a` is algebraically independent over the VF points
of the base, every `d` has a translate `d'` by an element of `𝔐` such that `(a, d')` is algebraically
independent over the base. -/
theorem exists_generic_shift {m : ℕ} (a : Fin (m+1) → VFType (M := M))
    (ha : AlgebraicIndependent (vfParameterField S.base.real) a) (d : VFType (M := M)) :
    ∃ d' : VFType (M := M), d' - d ∈ MMset ∧
      AlgebraicIndependent (vfParameterField S.base.real) (Fin.snoc a d' : Fin (m+1+1) → VFType (M := M)) := by
  let Sb : Set M := S.base.real ∪ Set.range (vfValues (Fin.snoc a d : Fin (m+1+1) → VFType (M := M)))
  have hsmall : Cardinal.mk Sb < S.C.κ := small_union_range S.C.uncountable.le _ S.C.small _
  let t : Fin 1 → CanonicalRV.RVSort M := fun _ => CanonicalRV.encodedRv (1 : VFType (M := M))
  have ht : ∀ i, (t i).val ≠ iRVZero := fun _ h0 =>
    (one_ne_zero : (1 : VFType (M := M)) ≠ 0) ((CanonicalRV.encodedRv_zero_iff (1 : VFType (M := M))).mp h0)
  obtain ⟨x, hxt, hxi⟩ := IntegrationInACVF.Section7.exists_independent_in_nonzero_rv_polydisc S.hc
    S.C.uncountable.le S.C.saturated Sb hsmall t ht
  let F := vfParameterField Sb
  have hEF : vfParameterField S.base.real ≤ F := Subfield.closure_mono (fun z hz => Or.inl hz)
  have hmem : ∀ k, (Fin.snoc a d : Fin (m+1+1) → VFType (M := M)) k ∈ F := fun k =>
    Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
  have haF : ∀ i, a i ∈ F := fun i => by simpa only [Fin.snoc_castSucc] using hmem i.castSucc
  have hdF : d ∈ F := by simpa only [Fin.snoc_last] using hmem (Fin.last _)
  have hx0 : Transcendental F (x 0) := (algebraicIndependent_singleton_iff 0).mp hxi
  refine ⟨x 0 + (d - 1), ?_, indep_snoc _ F hEF a ha haF
    (transcendental_add_mem F (F.sub_mem hdF F.one_mem) hx0)⟩
  have hx1 := sub_one_mem_MMset_of_rv (x 0) (congrFun hxt 0)
  have he : x 0 + (d - 1) - d = x 0 - 1 := by ring
  rw [he]; exact hx1


theorem exists_radius_list {α : Type} (Q : α → Values.Gamma (M := M) → Prop)
    (hmono : ∀ F γ γ', γ ≤ γ' → Q F γ → Q F γ') :
    ∀ L : List α, (∀ F ∈ L, ∃ γ, Q F γ) → ∃ γ, ∀ F ∈ L, Q F γ
  | [], _ => ⟨1, fun _ h => absurd h (List.not_mem_nil)⟩
  | F :: L, h => by
    obtain ⟨γ₁, h₁⟩ := h F (List.mem_cons_self ..)
    obtain ⟨γ₂, h₂⟩ := exists_radius_list Q hmono L (fun G hG => h G (List.mem_cons_of_mem _ hG))
    refine ⟨max γ₁ γ₂, fun G hG => ?_⟩
    rcases List.mem_cons.mp hG with rfl | hG
    · exact hmono _ _ _ (le_max_left _ _) h₁
    · exact hmono _ _ _ (le_max_right _ _) (h₂ G hG)

theorem vBall_anti {n : ℕ} {c : Fin n → VFType (M := M)} {γ γ' : Values.Gamma (M := M)} (h : γ ≤ γ') :
    vBall c γ' ⊆ vBall c γ :=
  fun _ hx i => lt_of_le_of_lt (show γ.val ≤ γ'.val from h) (hx i)

theorem neg_mem_MMset {x : VFType (M := M)} (hx : x ∈ MMset) : -x ∈ MMset := by
  rw [mem_MMset_iff, vval_neg]; exact (mem_MMset_iff x).mp hx

variable (S) in
/-- **Codes are locally constant at `(a, d)` for generic `a` and every `d`** (normalized
representatives). -/
theorem codesEq_near_generic {m : ℕ} (P : S.FRep (m+1))
    (hP : ∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
      CodesEq S P (Fin.snoc a d) (Fin.snoc a d'))
    (a : Fin (m+1) → VFType (M := M)) (ha : AlgebraicIndependent (vfParameterField S.base.real) a)
    (d : VFType (M := M)) :
    ∃ γ : Values.Gamma (M := M), ∀ z ∈ vBall (Fin.snoc a d : Fin (m+1+1) → VFType (M := M)) γ,
      CodesEq S P z (Fin.snoc a d) := by
  obtain ⟨d', hdd', hy⟩ := exists_generic_shift (S := S) a ha d
  let y' : Fin (m+1+1) → VFType (M := M) := Fin.snoc a d'
  obtain ⟨γ, hγ⟩ := exists_radius_list (fun (F : S.AnyRep (m+1)) γ =>
      ∀ z ∈ vBall y' γ, code S F.2 z = code S F.2 y')
    (fun F γ γ' hle h z hz => h z (vBall_anti hle hz)) (P.pos ++ P.neg)
    (fun F _ => code_const_near_generic S F.2 y' hy)
  refine ⟨γ, fun z hz F hF => ?_⟩
  let z' : Fin (m+1+1) → VFType (M := M) := Fin.snoc (Fin.init z) (z (Fin.last _) + (d' - d))
  have hz' : z' ∈ vBall y' γ := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have := hz (Fin.last _)
      simp only [z', y', Fin.snoc_last] at this ⊢
      have he : z (Fin.last (m+1)) + (d' - d) - d' = z (Fin.last (m+1)) - d := by ring
      rw [he]; exact this
    · have := hz j.castSucc
      simp only [z', y', Fin.snoc_castSucc, Fin.init] at this ⊢
      exact this
  have h1 : code S F.2 z = code S F.2 z' := by
    have hm : z (Fin.last _) - (z (Fin.last _) + (d' - d)) ∈ MMset := by
      have he : z (Fin.last (m+1)) - (z (Fin.last (m+1)) + (d' - d)) = -(d' - d) := by ring
      rw [he]; exact neg_mem_MMset hdd'
    have := hP (Fin.init z) _ _ hm F hF
    rwa [Fin.snoc_init_self] at this
  have h3 : code S F.2 y' = code S F.2 (Fin.snoc a d) := hP a d' d hdd' F hF
  exact h1.trans ((hγ F hF z' hz').trans h3)

end FourierSection4
