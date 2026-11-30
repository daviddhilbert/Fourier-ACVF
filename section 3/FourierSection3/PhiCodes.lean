import FourierSection3.CentresGeneric
import FourierSection3.OODecompositionCodes

/-!
# The functions `Φ` of the proof of Lemma B

Let a term `G` live on `VF^l × VF^{m+1} × VF`, with points `(c, a, d)`; the block `c` codes
`Γ`-parameters (`γ = v(c)`). For a fixed `a`, the function
`g_{G,a}(d) = {(rv(c), r) : r ∈ code_G(c, a, d)} ⊆ RV^{l} × RV^{k}`
has a graph definable over `S⟨a⟩` (`phiFun`, a `CodeFun` over `S⟨a⟩`). This is the function `Φ` of the
proof of Lemma B, with `rv(c)` in place of the code of `γ`.

If the codes of `G` depend on `c` only through `rv(c)` (`RvInv`), then a coset of `𝔐` on which the code
of `G` at `(c, a, ·)` is not constant, for some `c`, is a coset on which `g_{G,a}` is not constant
(`phi_bad_of_bad`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.CosetBallFamilies
open SpecialTransformations.Section4 (vfValues rvValues)
open SpecialTransformations.Section5 (RawFun rawProj rvCode rvCode_eq rvCode_definable)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {l m k : ℕ}

/-- The value `rv(x)` of a VF point, as a raw element. -/
abbrev rvRaw (x : VFType (M := M)) : M := (CanonicalRV.encodedRv x).val

/-- The point `(c, a)` of `VF^{l+m+1}`. -/
abbrev cat (c : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) : Fin (l + m + 1) → VFType (M := M) :=
  Fin.append (m := l) (n := m+1) c a

omit [M ⊨ Axioms.ACVF] in
theorem vfValues_cat (c : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) :
    vfValues (cat c a) = Fin.append (m := l) (n := m+1) (vfValues c) (vfValues a) := by
  funext p
  refine Fin.addCases (m := l) (n := m+1) (fun i => ?_) (fun j => ?_) p
  · simp only [vfValues, cat, Fin.append_left]
  · simp only [vfValues, cat, Fin.append_right]

/-! ### Invariance of codes under `rv` in the parameter block -/

/-- **The codes of `P` depend on the block `c` only through `rv(c)`.** -/
def RvInv (P : S.FRep (l + m + 1)) : Prop :=
  ∀ (c c' : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)),
    (∀ i, rvRaw (c i) = rvRaw (c' i)) → CodesEq S P (Fin.snoc (cat c a) d) (Fin.snoc (cat c' a) d)

/-! ### The function `Φ` -/

/-- `g_{G,a}(d) = {(rv(c), r) : r ∈ code_G(c, a, d)}`. -/
def phi (a : Fin (m+1) → VFType (M := M)) (G : S.Rep (l + m + 1) k) (d : VFType (M := M)) :
    Set (Fin (l + (G.arity + 1)) → M) :=
  {z | ∃ (c : Fin l → VFType (M := M)) (r : Fin (G.arity + 1) → CanonicalRV.RVSort M),
    z = Fin.append (fun i => rvRaw (c i)) (rvValues r) ∧ r ∈ code S G (Fin.snoc (cat c a) d)}

theorem phi_rv (a : Fin (m+1) → VFType (M := M)) (G : S.Rep (l + m + 1) k) (d : VFType (M := M))
    (ys : Fin (l + (G.arity + 1)) → M) (h : ys ∈ phi S a G d) (i : Fin (l + (G.arity + 1))) : iRV (ys i) := by
  obtain ⟨c, r, rfl, -⟩ := h
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact (CanonicalRV.encodedRv (c j)).property
  · simp only [Fin.append_right]; exact (r j).property

/-! ### Coordinates -/

variable (l m)

/-- The coordinates `(a, y, c)` with `y = (d, t, r)` a point of the graph of `Φ`. -/
abbrev bigDim (K : ℕ) : ℕ := ((m+1) + ((l + K) + 1)) + l

variable {l m}

def iA {K : ℕ} (j : Fin (m+1)) : Fin (bigDim l m K) := Fin.castAdd l (Fin.castAdd ((l + K) + 1) j)
def iY {K : ℕ} (q : Fin ((l + K) + 1)) : Fin (bigDim l m K) := Fin.castAdd l (Fin.natAdd (m+1) q)
def iC {K : ℕ} (i : Fin l) : Fin (bigDim l m K) := Fin.natAdd ((m+1) + ((l + K) + 1)) i

/-- `(a, y, c) ↦ ((c, a, d), r)`, the coordinates of a code tuple. -/
def piCode (K : ℕ) : Fin ((l + (m+1) + 1) + K) → Fin (bigDim l m K) :=
  Fin.addCases (fun p => Fin.lastCases (iY 0) (Fin.addCases (fun i => iC i) (fun j => iA j)) p)
    (fun j => iY (Fin.succ (Fin.natAdd l j)))

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_piCode {K : ℕ} (v : Fin (bigDim l m K) → M) :
    v ∘ piCode (m := m) K = Fin.append (Fin.snoc (Fin.append (fun i => v (iC i)) (fun j => v (iA j))) (v (iY 0)))
      (fun j => v (iY (Fin.succ (Fin.natAdd l j)))) := by
  funext q
  refine Fin.addCases (fun p => ?_) (fun j => ?_) q
  · simp only [Function.comp_apply, piCode, Fin.addCases_left, Fin.append_left]
    refine Fin.lastCases ?_ (fun p' => ?_) p
    · simp only [Fin.lastCases_last, Fin.snoc_last]
    · simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p'
      · simp only [Fin.addCases_left, Fin.append_left]
      · simp only [Fin.addCases_right, Fin.append_right]
  · simp only [Function.comp_apply, piCode, Fin.addCases_right, Fin.append_right]

/-- The sorts of `(a, y, c)`. -/
abbrev bigSort (l m K : ℕ) : Fin (bigDim l m K) → SortTag :=
  Fin.append (Fin.append (fun _ : Fin (m+1) => SortTag.vf)
    (MixedPolynomialSyntax.contextSort (m := l + K))) (fun _ : Fin l => SortTag.vf)

/-- The equality of two `RV` coordinates. -/
theorem eqRV_definable (B : Base (M := M)) :
    DefinableOverBase B (fun _ : Fin 2 => SortTag.rv) {z | z 0 = z 1 ∧ z ∈ sortedUniverse fun _ => .rv} := by
  apply real_definableOverBase
  apply (definableOver_iff_normalized_raw B.real _ _).mpr
  have hU := ((definableOver_iff_normalized_raw B.real _ _).mp
    (sortedUniverse_definable B.real (fun _ : Fin 2 => SortTag.rv))).1
  exact ⟨@Set.Definable.inter M B.real LRV (CanonicalStructure.normalize (M := M)) (Fin 2) _ _
    (eqRaw_definable B.real) hU, fun z hz => hz.2⟩

/-- The tuples `(a, y, c)` with `y = (d, rv(c), r)` and `r ∈ code_G(c, a, d)`. -/
def phiZ (G : S.Rep (l + m + 1) k) : Set (Fin (bigDim l m (G.arity + 1)) → M) :=
  {v | v ∘ piCode (m := m) (G.arity + 1) ∈ codeTuples S G ∧ v ∈ sortedUniverse (bigSort l m (G.arity + 1))} ∩
    {v | v ∈ sortedUniverse (bigSort l m (G.arity + 1)) ∧ ∀ i ∈ (Finset.univ : Finset (Fin l)),
      v ∈ {v | ![v (iY (Fin.succ (Fin.castAdd (G.arity + 1) i))), rvCode (v (iC i))] ∈
        {z : Fin 2 → M | z 0 = z 1 ∧ z ∈ sortedUniverse fun _ => .rv} ∧
        v ∈ sortedUniverse (bigSort l m (G.arity + 1))}}

theorem phiZ_definable (G : S.Rep (l + m + 1) k) :
    DefinableOverBase S.base (bigSort l m (G.arity + 1)) (phiZ S G) := by
  have h1 : DefinableOverBase S.base (bigSort l m (G.arity + 1))
      {v | v ∘ piCode (m := m) (G.arity + 1) ∈ codeTuples S G ∧ v ∈ sortedUniverse (bigSort l m (G.arity + 1))} :=
    (codeTuples_definable S G).preimage_real _ _
  have h2 := DefinableOverBase.finite_iInter (B := S.base) (sn := bigSort l m (G.arity + 1)) Finset.univ
    (fun i : Fin l => {v | ![v (iY (Fin.succ (Fin.castAdd (G.arity + 1) i))), rvCode (v (iC i))] ∈
        {z : Fin 2 → M | z 0 = z 1 ∧ z ∈ sortedUniverse fun _ => .rv} ∧
        v ∈ sortedUniverse (bigSort l m (G.arity + 1))})
    (fun i _ => DefinableOverBase.preimage_real_map (eqRV_definable S.base) _ _ (fun j => by
      fin_cases j
      · exact rawProj S.base.real _
      · exact rvCode_definable S.base.real _))
  exact h1.inter h2

/-- The graph of `Φ`, as a family over `a`. -/
def phiY (G : S.Rep (l + m + 1) k) : Set (Fin ((m+1) + ((l + (G.arity + 1)) + 1)) → M) :=
  (fun v => v ∘ Fin.castAdd l) '' phiZ S G

theorem phiY_definable (G : S.Rep (l + m + 1) k) :
    DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf)
      (MixedPolynomialSyntax.contextSort (m := l + (G.arity + 1)))) (phiY S G) := by
  have h := (phiZ_definable S G).image_real (Fin.castAdd l)
  have hs : bigSort l m (G.arity + 1) ∘ Fin.castAdd l = Fin.append (fun _ : Fin (m+1) => SortTag.vf)
      (MixedPolynomialSyntax.contextSort (m := l + (G.arity + 1))) := by
    funext i; simp only [bigSort, Function.comp_apply, Fin.append_left]
  rw [hs] at h
  exact h

variable {S}

theorem contextSort_zero (K : ℕ) : (MixedPolynomialSyntax.contextSort (m := K)) 0 = SortTag.vf := rfl
theorem contextSort_succ (K : ℕ) (q : Fin K) :
    (MixedPolynomialSyntax.contextSort (m := K)) (Fin.succ q) = SortTag.rv := rfl

/-- **The graph of `Φ` at `a` is the fibre of `phiY` at `a`.** -/
theorem fibre_phiY (a : Fin (m+1) → VFType (M := M)) (G : S.Rep (l + m + 1) k) :
    fibreAt (phiY S G) (vfValues a) = BallFibreConstancy.graph (phi S a G) := by
  ext z
  constructor
  · rintro ⟨v, ⟨⟨hcode, hs⟩, ⟨-, heq⟩⟩, hvz⟩
    have hvz' : ∀ q, v (Fin.castAdd l q) = Fin.append (vfValues a) z q := fun q => congrFun hvz q
    have hzA : ∀ j, v (iA j) = (a j).val := fun j => by
      have := hvz' (Fin.castAdd _ j); simp only [Fin.append_left] at this; exact this
    have hzY : ∀ q, v (iY q) = z q := fun q => by
      have := hvz' (Fin.natAdd (m+1) q); simp only [Fin.append_right] at this; exact this
    have hvC : ∀ i, iVF (v (iC i)) := fun i => by
      have := hs (iC i); simp only [bigSort, iC, Fin.append_right] at this; exact this
    have hz0 : iVF (z 0) := by
      have := hs (iY 0); simp only [bigSort, iY, Fin.append_left, Fin.append_right] at this
      rw [← hzY 0]; exact this
    let c : Fin l → VFType (M := M) := fun i => ⟨v (iC i), hvC i⟩
    let d : VFType (M := M) := ⟨z 0, hz0⟩
    have hrv : ∀ j, iRV (v (iY (Fin.succ (Fin.natAdd l j)))) := fun j => by
      have := hs (iY (Fin.succ (Fin.natAdd l j)))
      simp only [bigSort, iY, Fin.append_left, Fin.append_right, contextSort_succ] at this; exact this
    let r : Fin (G.arity + 1) → CanonicalRV.RVSort M := fun j => ⟨v (iY (Fin.succ (Fin.natAdd l j))), hrv j⟩
    refine ⟨d, rfl, c, r, ?_, ?_⟩
    · funext q
      refine Fin.addCases (fun i => ?_) (fun j => ?_) q
      · simp only [Fin.tail, Fin.append_left]
        rw [← hzY]
        have := (heq i (Finset.mem_univ _)).1.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
        rw [this, rvCode_eq _ (hvC i)]
        rfl
      · simp only [Fin.tail, Fin.append_right]
        rw [← hzY]; rfl
    · rw [comp_piCode] at hcode
      have he : Fin.append (Fin.snoc (Fin.append (fun i => v (iC i)) (fun j => v (iA j))) (v (iY 0)))
          (fun j => v (iY (Fin.succ (Fin.natAdd l j)))) =
          Fin.append (vfValues (Fin.snoc (cat c a) d)) (rvValues r) := by
        congr 1
        rw [vfValues_snoc, vfValues_cat]
        congr 1
        · funext p
          refine Fin.addCases (m := l) (n := m+1) (fun i => ?_) (fun j => ?_) p
          · simp only [Fin.append_left, vfValues]; rfl
          · simp only [Fin.append_right, vfValues, hzA]
        · exact hzY 0
      rw [he] at hcode
      exact (mem_codeTuples S G _ r).mp hcode
  · rintro ⟨d, hd0, c, r, hz, hr⟩
    let v : Fin (bigDim l m (G.arity + 1)) → M := Fin.append (Fin.append (vfValues a) z) (vfValues c)
    have hvA : ∀ j, v (iA j) = (a j).val := fun j => by simp only [v, iA, Fin.append_left]; rfl
    have hvY : ∀ q, v (iY q) = z q := fun q => by simp only [v, iY, Fin.append_left, Fin.append_right]
    have hvC : ∀ i, v (iC i) = (c i).val := fun i => by simp only [v, iC, Fin.append_right]; rfl
    have hzt : Fin.tail z = Fin.append (fun i => rvRaw (c i)) (rvValues r) := hz
    have hzq : ∀ q : Fin (l + (G.arity + 1)), z (Fin.succ q) = Fin.append (fun i => rvRaw (c i)) (rvValues r) q :=
      fun q => congrFun hzt q
    have hs : v ∈ sortedUniverse (bigSort l m (G.arity + 1)) := fun p => by
      refine Fin.addCases (fun p' => ?_) (fun i => ?_) p
      · refine Fin.addCases (fun j => ?_) (fun q => ?_) p'
        · simp only [bigSort, Fin.append_left]; rw [show v (Fin.castAdd l (Fin.castAdd _ j)) = (a j).val from hvA j]
          exact (a j).property
        · simp only [bigSort, Fin.append_left, Fin.append_right]
          rw [show v (Fin.castAdd l (Fin.natAdd (m+1) q)) = z q from hvY q]
          refine Fin.cases ?_ (fun q' => ?_) q
          · rw [← hd0]; exact d.property
          · rw [contextSort_succ, hzq q']
            exact phi_rv S a G d _ ⟨c, r, rfl, hr⟩ q'
      · simp only [bigSort, Fin.append_right]; rw [show v (Fin.natAdd _ i) = (c i).val from hvC i]
        exact (c i).property
    refine ⟨v, ⟨⟨?_, hs⟩, ⟨hs, fun i _ => ⟨⟨?_, fun j => ?_⟩, hs⟩⟩⟩, ?_⟩
    · rw [comp_piCode]
      have he : Fin.append (Fin.snoc (Fin.append (fun i => v (iC i)) (fun j => v (iA j))) (v (iY 0)))
          (fun j => v (iY (Fin.succ (Fin.natAdd l j)))) =
          Fin.append (vfValues (Fin.snoc (cat c a) d)) (rvValues r) := by
        rw [vfValues_snoc, vfValues_cat]
        congr 1
        · congr 1
          · funext p
            refine Fin.addCases (m := l) (n := m+1) (fun i => ?_) (fun j => ?_) p
            · simp only [Fin.append_left, vfValues, hvC]
            · simp only [Fin.append_right, vfValues, hvA]
          · rw [hvY 0, hd0]
        · funext j
          rw [hvY, hzq]
          simp only [Fin.append_right]
      rw [he]
      exact (mem_codeTuples S G _ r).mpr hr
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hvY, hzq, hvC, rvCode_eq _ (c i).property]
      simp only [Fin.append_left]; rfl
    · fin_cases j
      · show iRV (v (iY (Fin.succ (Fin.castAdd (G.arity + 1) i))))
        rw [hvY, hzq]; simp only [Fin.append_left]; exact (CanonicalRV.encodedRv (c i)).property
      · show iRV (rvCode (v (iC i)))
        rw [hvC, rvCode_eq _ (c i).property]; exact (CanonicalRV.encodedRv (c i)).property
    · funext q; simp only [Function.comp_apply, v, Fin.append_left]

variable (S)

/-- **`Φ` at `a`, as a code function over `S⟨a⟩`.** -/
def phiFun (a : Fin (m+1) → VFType (M := M)) (G : S.Rep (l + m + 1) k) : CodeFun (S.extendVF a) where
  k := l + (G.arity + 1)
  f := phi S a G
  rv := phi_rv S a G
  defn := by
    have h := fibreAt_definable_extend S (phiY_definable S G) a
    rw [fibre_phiY] at h
    exact h

/-! ### Exceptional cosets -/

variable {S}

/-- **Under `rv`-invariance, an exceptional coset of a code at `(c, a, ·)` is exceptional for `Φ`.** -/
theorem phi_bad_of_bad {P : S.FRep (l + m + 1)} (hP : RvInv S P) (a : Fin (m+1) → VFType (M := M))
    (c : Fin l → VFType (M := M)) (G : S.AnyRep (l + m + 1)) (hG : G ∈ P.pos ++ P.neg) (d d' : VFType (M := M))
    (hne : code S G.2 (Fin.snoc (cat c a) d) ≠ code S G.2 (Fin.snoc (cat c a) d')) :
    phi S a G.2 d ≠ phi S a G.2 d' := by
  intro he
  apply hne
  have key : ∀ e e' : VFType (M := M), phi S a G.2 e = phi S a G.2 e' →
      code S G.2 (Fin.snoc (cat c a) e) ⊆ code S G.2 (Fin.snoc (cat c a) e') := by
    intro e e' hee r hr
    have hm : Fin.append (fun i => rvRaw (c i)) (rvValues r) ∈ phi S a G.2 e' := hee ▸ ⟨c, r, rfl, hr⟩
    obtain ⟨c', r', hz, hr'⟩ := hm
    have hc : ∀ i, rvRaw (c' i) = rvRaw (c i) := fun i => by
      have := congrFun hz (Fin.castAdd _ i); simp only [Fin.append_left] at this; exact this.symm
    have hrr : r' = r := funext fun j => Subtype.ext (by
      have := congrFun hz (Fin.natAdd l j); simp only [Fin.append_right] at this; exact this.symm)
    rw [hrr] at hr'
    have := hP c' c a e' hc G hG
    rw [this] at hr'
    exact hr'
  exact Set.Subset.antisymm (key d d' he) (key d' d he.symm)

end FourierSection3
