import FourierSection4.GenericCodes

/-!
# Families of codes with hidden coordinates (for Lemma B with `Γ`-parameters)

Let `G` be a term of a representative on `VF^{N+1}`, and let `σ : Fin (N+1) → Fin (q + p)` place the
coordinates of a point as coordinates of a pair `(y, x) ∈ VF^q × VF^p` (`hidPt σ y x`). The family
`x ↦ {(rv(y), u) : u ∈ code(G, hidPt σ y x)}` of subsets of `RV^{q + K}` hides `y` and keeps only its
`rv`. Its graph is definable over `S` (`hidFam_definable`), so *Special transformations*, Lemma 8.9,
applies at points `x` generic over the base (`hidFibre_const_near_generic`).

This is the device of the proof of Lemma B with `Γ`-parameters: a parameter `γ ∈ Γ^l` is coded by
`c ∈ VF^l` with `γ = v(c)`. If the codes depend on `c` only through `rv(c)`, local constancy of the
family with `c` hidden is local constancy of the codes, uniformly in `c`.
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

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

/-- The diagonal of `RV²` is definable over any base. -/
theorem rvDiag_definable (B : Base (M := M)) :
    DefinableOverBase B (fun _ : Fin 2 => SortTag.rv) {z | z 0 = z 1 ∧ z ∈ sortedUniverse fun _ => .rv} := by
  apply real_definableOverBase
  apply (definableOver_iff_normalized_raw B.real _ _).mpr
  have hU := ((definableOver_iff_normalized_raw B.real _ _).mp
    (sortedUniverse_definable B.real (fun _ : Fin 2 => SortTag.rv))).1
  exact ⟨@Set.Definable.inter M B.real LRV (CanonicalStructure.normalize (M := M)) (Fin 2) _ _
    (eqRaw_definable B.real) hU, fun z hz => hz.2⟩

variable {N k q p : ℕ}

omit [M ⊨ Axioms.ACVF] in
/-- The point with coordinates `(y, x)_{σ j}`. -/
def hidPt (σ : Fin (N+1) → Fin (q + p)) (y : Fin q → VFType (M := M)) (x : Fin p → VFType (M := M)) :
    Fin (N+1) → VFType (M := M) :=
  fun j => Fin.append y x (σ j)

/-- The sorts of the flat tuples `(x, t, u, y)`. -/
abbrev hidSort (p q K : ℕ) : Fin ((p + (q + K)) + q) → SortTag :=
  Fin.append (Fin.append (fun _ : Fin p => SortTag.vf) (fun _ : Fin (q + K) => SortTag.rv))
    (fun _ : Fin q => SortTag.vf)

def hidX {K : ℕ} (i : Fin p) : Fin ((p + (q + K)) + q) := Fin.castAdd q (Fin.castAdd (q + K) i)
def hidT {K : ℕ} (i : Fin q) : Fin ((p + (q + K)) + q) := Fin.castAdd q (Fin.natAdd p (Fin.castAdd K i))
def hidU {K : ℕ} (j : Fin K) : Fin ((p + (q + K)) + q) := Fin.castAdd q (Fin.natAdd p (Fin.natAdd q j))
def hidY {K : ℕ} (i : Fin q) : Fin ((p + (q + K)) + q) := Fin.natAdd (p + (q + K)) i

/-- The coordinates of the code tuple `(point, u)` inside the flat tuple. -/
def hidCG {K : ℕ} (σ : Fin (N+1) → Fin (q + p)) : Fin ((N+1) + K) → Fin ((p + (q + K)) + q) :=
  Fin.addCases (fun j => Fin.addCases (fun i => hidY (K := K) i) (fun i => hidX (K := K) i) (σ j))
    (fun j => hidU j)

variable (S) in
/-- The flat tuples `(x, t, u, y)` with `t = rv(y)` and `u ∈ code(G, hidPt σ y x)`. -/
def hidFlat (G : S.Rep N k) (σ : Fin (N+1) → Fin (q + p)) : Set (Fin ((p + (q + (G.arity + 1))) + q) → M) :=
  {z | z ∘ hidCG σ ∈ codeTuples S G ∧ z ∈ sortedUniverse (hidSort p q (G.arity + 1))} ∩
    {z | z ∈ sortedUniverse (hidSort p q (G.arity + 1)) ∧ ∀ i ∈ (Finset.univ : Finset (Fin q)),
      z ∈ {z | ![z (hidT i), rvCode (z (hidY i))] ∈ {w : Fin 2 → M | w 0 = w 1 ∧ w ∈ sortedUniverse fun _ => .rv} ∧
        z ∈ sortedUniverse (hidSort p q (G.arity + 1))}}

variable (S) in
/-- The family with `y` hidden, as flat tuples `(x, t, u)`. -/
def hidFam (G : S.Rep N k) (σ : Fin (N+1) → Fin (q + p)) : Set (Fin (p + (q + (G.arity + 1))) → M) :=
  (fun z => z ∘ Fin.castAdd q) '' hidFlat S G σ

theorem hidFam_definable (G : S.Rep N k) (σ : Fin (N+1) → Fin (q + p)) :
    DefinableOverBase S.base (Fin.append (fun _ : Fin p => SortTag.vf) (fun _ : Fin (q + (G.arity + 1)) => SortTag.rv))
      (hidFam S G σ) := by
  have h1 := (codeTuples_definable S G).preimage_real (hidSort p q (G.arity + 1)) (hidCG σ)
  have h2 := DefinableOverBase.finite_iInter (B := S.base) (sn := hidSort p q (G.arity + 1))
    (Finset.univ : Finset (Fin q))
    (fun i => {z | ![z (hidT i), rvCode (z (hidY i))] ∈ {w : Fin 2 → M | w 0 = w 1 ∧ w ∈ sortedUniverse fun _ => .rv} ∧
        z ∈ sortedUniverse (hidSort p q (G.arity + 1))})
    (fun i _ => DefinableOverBase.preimage_real_map (rvDiag_definable S.base) _
      (fun z => ![z (hidT i), rvCode (z (hidY i))])
      (fun j => by
        fin_cases j
        · exact rawProj S.base.real _
        · exact rvCode_definable S.base.real _))
  have h := (h1.inter h2).image_real (Fin.castAdd q)
  have hs : hidSort p q (G.arity + 1) ∘ Fin.castAdd q =
      Fin.append (fun _ : Fin p => SortTag.vf) (fun _ : Fin (q + (G.arity + 1)) => SortTag.rv) := by
    funext i; simp [hidSort]
  rw [hs] at h
  exact h

variable (S) in
/-- The graph of the family, in the format of Lemma 8.9. -/
def hidGraph (G : S.Rep N k) (σ : Fin (N+1) → Fin (q + p)) : Set (Fin p ⊕ Fin (q + (G.arity + 1)) → M) :=
  {w | w ∘ (finSumFinEquiv.symm : Fin (p + (q + (G.arity + 1))) ≃ _) ∈ hidFam S G σ}

theorem hidGraph_raw (G : S.Rep N k) (σ : Fin (N+1) → Fin (q + p)) :
    ∃ A : Set M, vfParameterField A = vfParameterField S.base.real ∧ A.Definable LRV (hidGraph S G σ) := by
  have hd := hidFam_definable G σ
  rw [← tupleSort_eq_append] at hd
  obtain ⟨k', t, h⟩ := hd.specialize
  refine ⟨S.base.real ∪ Set.range (GammaParameters.rawTuple t), ?_, ?_⟩
  · unfold vfParameterField
    congr 1
    ext x
    exact ⟨fun hx => hx.resolve_right (fun h => (vf_not_mem_codes t x h).elim), Or.inl⟩
  · let e : Fin p ⊕ Fin (q + (G.arity + 1)) ≃ Fin (p + (q + (G.arity + 1))) := finSumFinEquiv
    convert h.raw_definable.preimage_comp e.symm using 1
    rfl

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem sumElim_comp_symm {α : Type} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) :
    Sum.elim f g ∘ (finSumFinEquiv.symm : Fin (a + b) ≃ Fin a ⊕ Fin b) = Fin.append f g := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simp

omit [M ⊨ Axioms.ACVF] in
theorem flat_hidPt {K : ℕ} (z : Fin ((p + (q + K)) + q) → M) (y : Fin q → VFType (M := M))
    (x : Fin p → VFType (M := M)) (hy : ∀ i, z (hidY (K := K) i) = (y i).val) (hx : ∀ i, z (hidX (K := K) i) = (x i).val)
    (j : Fin (q + p)) :
    z (Fin.addCases (fun i => hidY (K := K) i) (fun i => hidX (K := K) i) j) = (Fin.append y x j).val := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.addCases_left, Fin.append_left]; exact hy i
  · simp only [Fin.addCases_right, Fin.append_right]; exact hx i

/-- **Membership in the family**: `(t, u)` lies over `x` iff `u ∈ code(G, hidPt σ y x)` for some `y` with
`rv(y) = t`. -/
theorem mem_rvFibre_hidGraph (G : S.Rep N k) (σ : Fin (N+1) → Fin (q + p)) (x : Fin p → VFType (M := M))
    (r : Fin (q + (G.arity + 1)) → CanonicalRV.RVSort M) :
    r ∈ SpecialTransformations.Section8.rvFibre (hidGraph S G σ) x ↔
      ∃ y : Fin q → VFType (M := M), (∀ i, CanonicalRV.encodedRv (y i) = r (Fin.castAdd _ i)) ∧
        (fun j => r (Fin.natAdd q j)) ∈ code S G (hidPt σ y x) := by
  show Sum.elim (vfValues x) (rvValues r) ∘ finSumFinEquiv.symm ∈ hidFam S G σ ↔ _
  rw [sumElim_comp_symm]
  have hcg : ∀ (z : Fin ((p + (q + (G.arity + 1))) + q) → M) (y : Fin q → VFType (M := M)),
      z ∘ Fin.castAdd q = Fin.append (vfValues x) (rvValues r) → (∀ i, z (hidY i) = (y i).val) →
      z ∘ hidCG σ = Fin.append (vfValues (hidPt σ y x)) (rvValues (fun j => r (Fin.natAdd q j))) := by
    intro z y hz hy
    have hx : ∀ i, z (hidX (K := G.arity + 1) i) = (x i).val := fun i => by
      have := congrFun hz (Fin.castAdd _ i); simpa [hidX, vfValues] using this
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Function.comp_apply, hidCG, Fin.addCases_left, Fin.append_left]
      exact flat_hidPt z y x hy hx (σ i)
    · simp only [Function.comp_apply, hidCG, Fin.addCases_right, Fin.append_right]
      have := congrFun hz (Fin.natAdd p (Fin.natAdd q i)); simpa [hidU, rvValues] using this
  constructor
  · rintro ⟨z, ⟨⟨hcode, hs⟩, ⟨-, hrv⟩⟩, hz⟩
    have hyv : ∀ i, iVF (z (hidY (K := G.arity + 1) i)) := fun i => by
      have h0 : sortEval SortTag.vf (z (hidY (K := G.arity + 1) i)) := by
        have := hs (hidY i); simpa [hidSort, hidY] using this
      exact h0
    let y : Fin q → VFType (M := M) := fun i => ⟨z (hidY i), hyv i⟩
    refine ⟨y, fun i => ?_, ?_⟩
    · obtain ⟨⟨heq, -⟩, -⟩ := hrv i (Finset.mem_univ _)
      have hT : z (hidT (K := G.arity + 1) i) = (r (Fin.castAdd _ i)).val := by
        have := congrFun hz (Fin.natAdd p (Fin.castAdd _ i)); simpa [hidT, rvValues] using this
      apply Subtype.ext
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      rw [← hT, heq]
      exact (rvCode_eq _ (hyv i)).symm
    · rw [← mem_codeTuples, ← hcg z y hz (fun _ => rfl)]
      exact hcode
  · rintro ⟨y, hy, hu⟩
    let z : Fin ((p + (q + (G.arity + 1))) + q) → M := Fin.append (Fin.append (vfValues x) (rvValues r)) (vfValues y)
    have hz : z ∘ Fin.castAdd q = Fin.append (vfValues x) (rvValues r) := by
      funext i; simp [z]
    have hzy : ∀ i, z (hidY i) = (y i).val := fun i => by simp [z, hidY, vfValues]
    have hs : z ∈ sortedUniverse (hidSort p q (G.arity + 1)) := fun j => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
        · simp [z, hidSort, vfValues]; exact (x i').property
        · simp [z, hidSort, rvValues]; exact (r i').property
      · simp [z, hidSort, vfValues]; exact (y i).property
    refine ⟨z, ⟨⟨?_, hs⟩, ⟨hs, fun i _ => ⟨⟨?_, fun j => ?_⟩, hs⟩⟩⟩, hz⟩
    · rw [hcg z y hz hzy, mem_codeTuples]; exact hu
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hT : z (hidT (K := G.arity + 1) i) = (r (Fin.castAdd _ i)).val := by simp [z, hidT, rvValues]
      rw [hT, hzy, rvCode_eq _ (y i).property, ← hy i]
      rfl
    · fin_cases j
      · simp [z, hidT, rvValues]; exact (r _).property
      · simp only [Matrix.cons_val_one]
        rw [hzy, rvCode_eq _ (y i).property]; exact (CanonicalRV.encodedRv (y i)).property

variable (S) in
/-- **Lemma 8.9 for a family with hidden coordinates**, at a point generic over the base. -/
theorem hidFibre_const_near_generic (G : S.Rep N k) (σ : Fin (N+1) → Fin (q + p)) (x : Fin p → VFType (M := M))
    (hx : AlgebraicIndependent (vfParameterField S.base.real) x) :
    ∃ γ : Values.Gamma (M := M), ∀ x' ∈ vBall x γ,
      SpecialTransformations.Section8.rvFibre (hidGraph S G σ) x' =
        SpecialTransformations.Section8.rvFibre (hidGraph S G σ) x := by
  letI : Valued (VFType (M := M)) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  obtain ⟨A, hA, hdef⟩ := hidGraph_raw G σ
  rw [← hA] at hx
  obtain ⟨U, hU, hxU, hUc⟩ := SpecialTransformations.Section8.rvFibre_locallyConstant_of_independent
    S.hc Values.presentation_compatible hdef x hx
  obtain ⟨γ, hγ⟩ := DiamondIntegral.Section2.exists_vfBall_subset_nhds Values.presentation_compatible x
    (hU.mem_nhds hxU)
  exact ⟨γ, fun x' hx' => hUc x' (hγ hx')⟩

/-- **Transfer of codes through equal hidden families.** -/
theorem hid_code_transfer (G : S.Rep N k) (σ : Fin (N+1) → Fin (q + p)) {x x' : Fin p → VFType (M := M)}
    (h : SpecialTransformations.Section8.rvFibre (hidGraph S G σ) x' =
      SpecialTransformations.Section8.rvFibre (hidGraph S G σ) x)
    (y : Fin q → VFType (M := M)) (u : Fin (G.arity + 1) → CanonicalRV.RVSort M)
    (hu : u ∈ code S G (hidPt σ y x')) :
    ∃ y' : Fin q → VFType (M := M), (∀ i, CanonicalRV.encodedRv (y' i) = CanonicalRV.encodedRv (y i)) ∧
      u ∈ code S G (hidPt σ y' x) := by
  let r : Fin (q + (G.arity + 1)) → CanonicalRV.RVSort M := Fin.append (fun i => CanonicalRV.encodedRv (y i)) u
  have hr : r ∈ SpecialTransformations.Section8.rvFibre (hidGraph S G σ) x' :=
    (mem_rvFibre_hidGraph G σ x' r).mpr ⟨y, fun i => by simp [r], by simpa [r] using hu⟩
  rw [h] at hr
  obtain ⟨y', hy', hu'⟩ := (mem_rvFibre_hidGraph G σ x r).mp hr
  exact ⟨y', fun i => by simpa [r] using hy' i, by simpa [r] using hu'⟩

end FourierSection4
