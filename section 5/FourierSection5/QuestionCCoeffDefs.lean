import FourierSection5.QuestionCPolyTube

/-!
# Question C: polynomials with variable coefficients

The second part of Question C asks that the distribution, the exceptional set and the
density be chosen definable over `S⟨c⟩` and depending definably on the coefficient tuple `c`
of `G`. The polynomials are those of a fixed monomial template `m`: the polynomial with
coefficient tuple `c` is `∑ i, c i • X^(m i)`. Coefficients may vanish, so every polynomial
whose support lies in the template occurs.

A `JointTube` is a tube retraction for all the polynomials of a template at once, with one
domain and one graph definable over the base `S` in the coefficients and the points.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open scoped BigOperators

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k n : ℕ}

/-- The polynomial with coefficient tuple `c` on the monomial template `m`. -/
def coeffPoly (m : Fin k → (Fin n →₀ ℕ)) (c : Fin k → VF M) : MvPolynomial (Fin n) (VF M) :=
  ∑ i, MvPolynomial.monomial (m i) (c i)

/-- The coefficients of `coeffPoly m c` are named over `S⟨c⟩`. -/
theorem coeffPoly_over (S : Setting M) (m : Fin k → (Fin n →₀ ℕ)) (c : Fin k → VF M) :
    OverBase (ext0 S c) (coeffPoly m c) := by
  intro d
  rw [coeffPoly, MvPolynomial.coeff_sum]
  apply mem_ext0_of_closure S c
  refine vf_sum_mem_closure _ _ (mem_closure_of_mem (Or.inl S.zero_mem_base)) ?_
  intro i _
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact mem_closure_of_mem (coord_mem_adjoinPt c i)
  · exact mem_closure_of_mem (Or.inl S.zero_mem_base)

/-- The fibre of a set of parameter-point pairs over the parameter tuple `c`. -/
def coeffFibre (W : Set (Fin (k + n) → VF M)) (c : Fin k → VF M) : Set (Fin n → VF M) :=
  {x | Fin.append c x ∈ W}

/-- A tube retraction onto the zero sets of all polynomials `G c` of a family, given by one
domain and one graph definable over the base in the parameters and the points, with the tube
conditions on every parameter fibre. Only fibrewise clopenness and continuity are asked for. -/
structure JointTube (S : Setting M) (G : (Fin k → VF M) → MvPolynomial (Fin n) (VF M)) where
  W : Set (Fin (k + n) → VF M)
  r : (Fin (k + n) → VF M) → Fin n → VF M
  W_def : (S.C.base : Set M).Definable LRV (vfValues '' W)
  graph_def : (S.C.base : Set M).Definable LRV (vfCorrespondenceGraph W (fun p => {r p}))
  clopen : ∀ c, IsClopen (coeffFibre W c)
  cont : ∀ c, ContinuousOn (fun x => r (Fin.append c x)) (coeffFibre W c)
  fixes : ∀ c x, MvPolynomial.eval x (G c) = 0 → Fin.append c x ∈ W ∧ r (Fin.append c x) = x
  lands : ∀ c x, Fin.append c x ∈ W → MvPolynomial.eval (r (Fin.append c x)) (G c) = 0
  small : ∀ c x, Fin.append c x ∈ W → ∀ i, Valued.v (x i - r (Fin.append c x) i) < 1

namespace JointTube

variable {S : Setting M} {G : (Fin k → VF M) → MvPolynomial (Fin n) (VF M)}

/-- The tube of the polynomial `G c`, over `S⟨c⟩`. -/
def fibre (J : JointTube S G) (c : Fin k → VF M) : PolyTube (ext0 S c) (G c) where
  W := coeffFibre J.W c
  r := fun x => J.r (Fin.append c x)
  W_def := by
    let D : DefSet (rawMixedSpace (M := M) (k + n) 0) (S.C.base : Set M) :=
      ⟨{q | q.1 ∈ J.W}, Bounded.mixed_vf_definable J.W_def⟩
    let C := Bounded.fibreSet D c
    have h := properInvariant_fibre_definable C.carrier C.definable (Fin.elim0 : Fin 0 → RVInfinity M)
    rw [Set.range_eq_empty _, Set.union_empty] at h
    exact h.mono (adjoinPt_subset_ext0 S c)
  graph_def := by
    let A : Set M := (ext0 S c).C.base
    let fill (z : Fin n ⊕ Fin n → M) :=
      Sum.elim (Fin.append (vfValues c) (z ∘ Sum.inl)) (z ∘ Sum.inr)
    have hfill : A.DefinableMap LRV fill := by
      rintro (i | i)
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [A, fill, Sum.elim_inl, Fin.append_left, vfValues] using
            (LRV.definableFun_const (Fin n ⊕ Fin n)
              (adjoinPt_subset_ext0 S c (coord_mem_adjoinPt c j)))
        · have hj : A.DefinableFun LRV (fun z : Fin n ⊕ Fin n → M => z (Sum.inl j)) :=
            Set.DefinableFun.proj LRV
          simpa only [fill, Sum.elim_inl, Fin.append_right, Function.comp_apply] using hj
      · exact Set.DefinableFun.proj LRV
    have h := (J.graph_def.mono (base_subset_ext0 S c)).preimage_map hfill
    convert h using 1
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨Fin.append c x, hx, y, hy, ?_⟩
      funext i
      cases i with
      | inl i =>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [fill, vfValues]
        · simp [fill, vfValues]
      | inr _ => rfl
    · rintro ⟨p, hp, y, hy, he⟩
      let x : Fin n → VF M := p ∘ Fin.natAdd k
      have hpc : p ∘ Fin.castAdd n = c := by
        funext i
        apply Subtype.ext
        simpa only [fill, Sum.elim_inl, Fin.append_left, vfValues, Function.comp_apply] using
          congrFun he (Sum.inl (Fin.castAdd n i))
      have hpx : p = Fin.append c x := by
        rw [← hpc]
        exact Fin.append_castAdd_natAdd.symm
      have hx : x ∈ coeffFibre J.W c := by
        change Fin.append c x ∈ J.W
        rwa [← hpx]
      refine ⟨x, hx, y, ?_, ?_⟩
      · change y ∈ {J.r (Fin.append c x)}
        rwa [← hpx]
      · funext i
        cases i with
        | inl i =>
          simpa only [x, fill, Sum.elim_inl, Fin.append_right, vfValues, Function.comp_apply] using
            congrFun he (Sum.inl (Fin.natAdd k i))
        | inr i => exact congrFun he (Sum.inr i)
  clopen := J.clopen c
  cont := J.cont c
  fixes := fun x hx => J.fixes c x hx
  lands := fun x hx => J.lands c x hx
  small := fun x hx => J.small c x hx

/-- The renormalized distribution of `G c`, over `S⟨c⟩`. -/
def dist (J : JointTube S G) (hG : ∀ c, OverBase (ext0 S c) (G c)) (c : Fin k → VF M) :
    Dist (ext0 S c) n :=
  ((J.fibre c).pieces (hG c)).toDist

end JointTube

/-- Parameter tuples followed by two nonzero radius codes. -/
def coeffRadii (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] (k : ℕ) :
    Set (Fin (k + 2) → VF M) :=
  {p | p (Fin.natAdd k 0) ≠ 0 ∧ p (Fin.natAdd k 1) ≠ 0}

/-- The point `(c, r, e)` of `coeffRadii`. -/
def coeffRadiiPt (c : Fin k → VF M) (r e : VF M) (hr : r ≠ 0) (he : e ≠ 0) :
    coeffRadii M k :=
  ⟨Fin.append c (pt2 r e), by
    simp only [coeffRadii, Set.mem_ofPred_eq, Fin.append_right]
    exact ⟨hr, he⟩⟩

/-- **Definable dependence on the parameters.** `D c` is a distribution over `S⟨c⟩` for every
parameter tuple `c`, and one finite signed family of representatives, definable over the base
`S` in the parameters and the two radius codes, presents every slice `(D c).fam r e` over
`S⟨c⟩⟨r, e⟩`. Freezing `c` gives `(D c).Uniform`. -/
def JointSlices (S : Setting M) (D : ∀ c : Fin k → VF M, Dist (ext0 S c) n) : Prop :=
  ∃ R : RepFam S (coeffRadii M k) n,
    ∀ (c : Fin k → VF M) (r e : VF M) (hr : r ≠ 0) (he : e ≠ 0),
      ∃ h : ((ext0 S (Fin.append c (pt2 r e))).C.base : Set M) ⊆ (sce (ext0 S c) r e).C.base,
        R.Presents (coeffRadiiPt c r e hr he) (sce (ext0 S c) r e) h ((D c).fam r e hr he)

end FourierSection5.Bdd

set_option pp.fullNames true
#print axioms FourierSection5.Bdd.coeffPoly_over
#print axioms FourierSection5.Bdd.JointTube.fibre
