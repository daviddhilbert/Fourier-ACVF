import FourierSection5.QuestionCCoeffFull
import FourierSection5.QuestionCLemma810Proof
import FourierSection5.QuestionCU1Proof

/-! # Theorem U and Question C using Lemmas U1 and 8.10 -/

set_option autoImplicit false

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : Setting M} {l k n : ℕ} {W : Set (Fin l → VF M)}

/-- A uniform distribution admits a stabilization off a nonzero named polynomial. -/
theorem theoremU_unconditional (D : Dist S n) (hD : D.Uniform) :
    ∃ P : MvPolynomial (Fin n) (VF M), P ≠ 0 ∧ OverBase S P ∧
      ∃ K : D.Stab, K.V = {x | MvPolynomial.eval x P ≠ 0} :=
  theoremU lemmaU1_holds SpecHK.specHK_lemma810 D hD

/-- The Fourier transform of a uniform distribution admits a stabilization off a nonzero
named polynomial. -/
theorem theoremU_fourier_unconditional (D : Dist S n) (hD : D.Uniform) :
    ∃ P : MvPolynomial (Fin n) (VF M), P ≠ 0 ∧ OverBase S P ∧
      ∃ K : (fourierDist D).Stab, K.V = {x | MvPolynomial.eval x P ≠ 0} :=
  theoremU_fourier lemmaU1_holds SpecHK.specHK_lemma810 D hD

/-- A distribution agreeing with the absolute polynomial has a locally constant Fourier density
off a proper named hypersurface. -/
theorem questionC_poly_unconditional
    (G : MvPolynomial (Fin n) (VF M)) (hG : OverBase S G) (hG0 : G ≠ 0) :
    ∃ D : Dist S n, D.AgreesWithAbsPoly G hG ∧
      ∃ (P : MvPolynomial (Fin n) (VF M)) (Z : Set (Fin n → VF M)),
        P ≠ 0 ∧ OverBase S P ∧
          Z = {x | MvPolynomial.eval x P = 0} ∧ Z ≠ Set.univ ∧
          ∃ f : LocIntFn S Zᶜ, f.LocallyConstant ∧ f.Represents (fourierDist D) :=
  questionC_poly lemmaU1_holds SpecHK.specHK_lemma810 G hG hG0

/-- A jointly presented family has fibrewise stabilizations with jointly definable exceptional
sets and a jointly definable bound on the stabilization radii. -/
theorem theoremU_coeff_unconditional (S : Setting M)
    (D' : ∀ c : Fin k → VF M, Dist (ext0 S c) n) (hD' : JointSlices S D') :
    ∃ (P : (Fin k → VF M) → MvPolynomial (Fin n) (VF M)) (K : ∀ c, (D' c).Stab)
      (ρ : Bounded.PullMap (S.C.base : Set M) (k + n) 1),
      (∀ c, P c ≠ 0 ∧ OverBase (ext0 S c) (P c)) ∧
      (∀ c, (K c).V = {x | MvPolynomial.eval x (P c) ≠ 0}) ∧
      (S.C.base : Set M).Definable LRV (vfValues '' {p : Fin (k + n) → VF M |
        MvPolynomial.eval (p ∘ Fin.natAdd k) (P (p ∘ Fin.castAdd n)) = 0}) ∧
      ∀ c x, x ∈ (K c).V → ρ.θ (Fin.append c x) 0 ≠ 0 ∧
        ((K c).p x).val ≤ vfValue (ρ.θ (Fin.append c x) 0) :=
  theoremU_coeff lemmaU1_holds SpecHK.specHK_lemma810 S D' hD'

/-- The renormalized distributions form a joint family in the coefficients. On each nonzero
fibre the Fourier transform has a locally constant density off a proper named hypersurface. -/
theorem questionC_poly_coeff_slices_unconditional
    (S : Setting M) (m : Fin k → (Fin n →₀ ℕ)) :
    ∃ D : ∀ c : Fin k → VF M, Dist (ext0 S c) n, JointSlices S D ∧
      ∀ c, coeffPoly m c ≠ 0 →
        (D c).AgreesWithAbsPoly (coeffPoly m c) (coeffPoly_over S m c) ∧
        ∃ (P : MvPolynomial (Fin n) (VF M)) (Z : Set (Fin n → VF M)),
          P ≠ 0 ∧ OverBase (ext0 S c) P ∧ Z = {x | MvPolynomial.eval x P = 0} ∧ Z ≠ Set.univ ∧
          ∃ f : LocIntFn (ext0 S c) Zᶜ, f.LocallyConstant ∧ f.Represents (fourierDist (D c)) :=
  questionC_poly_coeff_slices lemmaU1_holds SpecHK.specHK_lemma810 S m

/-- The renormalized distribution, exceptional set, and locally constant Fourier density form
joint families in the coefficients of a fixed polynomial template. -/
theorem questionC_poly_coeff_unconditional
    (S : Setting M) (m : Fin k → (Fin n →₀ ℕ)) :
    ∃ (D : ∀ c : Fin k → VF M, Dist (ext0 S c) n) (Z : (Fin k → VF M) → Set (Fin n → VF M))
      (f : ∀ c, LocIntFn (ext0 S c) (Z c)ᶜ),
      JointSlices S D ∧ JointDef S Z ∧ JointDensity S (fun c => (Z c)ᶜ) f ∧
      ∀ c, coeffPoly m c ≠ 0 →
        (D c).AgreesWithAbsPoly (coeffPoly m c) (coeffPoly_over S m c) ∧
        (∃ P : MvPolynomial (Fin n) (VF M), P ≠ 0 ∧ OverBase (ext0 S c) P ∧
          Z c = {x | MvPolynomial.eval x P = 0}) ∧ Z c ≠ Set.univ ∧
        (f c).LocallyConstant ∧ (f c).Represents (fourierDist (D c)) :=
  questionC_poly_coeff lemmaU1_holds SpecHK.specHK_lemma810 S m

/-- The signed tube distribution agrees with admissible witnesses on regular tests and has a
locally constant Fourier density off a proper named hypersurface. -/
theorem questionC_definable_on_regular_unconditional
    (G : (Fin n → VF M) → VF M) (hG : GraphOver S G) :
    ∃ D : Dist S n,
      (∀ (T : Setting M) (hST : qcBase S ⊆ qcBase T) (U : Set (Fin n → VF M))
        (hd : qcDef T U) (hc : IsClopen U) (hb : qcBdd U),
        U ⊆ regularVal G → ∀ g : IFn T n,
          (∀ x, valueKCC g x = absDefValue hG hST U x) →
          D.funct T hST (clopenIndicator T U hd hc hb) = integralIFn T n g) ∧
      ∃ (P : MvPolynomial (Fin n) (VF M)) (Z : Set (Fin n → VF M)), P ≠ 0 ∧ OverBase S P ∧
        Z = {x | MvPolynomial.eval x P = 0} ∧ Z ≠ Set.univ ∧
        ∃ f : LocIntFn S Zᶜ, f.LocallyConstant ∧ f.Represents (fourierDist D) :=
  questionC_definable_on_regular lemmaU1_holds SpecHK.specHK_lemma810 G hG

/-- Separation of named Jacobian classes gives agreement with the absolute definable function
and a locally constant Fourier density off a proper named hypersurface. -/
theorem questionC_definable_of_weight_separation_noU1 (hsep : NamedJacobianSeparatesValues M)
    (G : (Fin n → VF M) → VF M) (hG : GraphOver S G) :
    ∃ D : Dist S n, D.AgreesWithAbsDef hG ∧
      ∃ (P : MvPolynomial (Fin n) (VF M)) (Z : Set (Fin n → VF M)), P ≠ 0 ∧ OverBase S P ∧
        Z = {x | MvPolynomial.eval x P = 0} ∧ Z ≠ Set.univ ∧
        ∃ f : LocIntFn S Zᶜ, f.LocallyConstant ∧ f.Represents (fourierDist D) :=
  questionC_definable_of_weight_separation lemmaU1_holds SpecHK.specHK_lemma810 hsep G hG

/-- On each chosen ball, the normalized distribution values agree at any two named points and
finer named radii over a common setting. -/
theorem theoremU_localConst_pairwise_unconditional (D : Dist S n) (hUniform : D.Uniform) :
    ∃ P : MvPolynomial (Fin n) (VF M), P ≠ 0 ∧ OverBase S P ∧
      let V : Set (Fin n → VF M) := {a | MvPolynomial.eval a P ≠ 0}
      ∃ e : V → {q : VF M // q ≠ 0},
        (S.C.base : Set M).Definable LRV
          (Set.range fun z : V => Fin.snoc (vfValues z.val) (e z).val.val) ∧
        ∀ z : V,
          let B := vfBall z.val (finiteValue (e z).val (e z).property)
          B ⊆ V ∧
          ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ (T.C.base : Set M))
            (a b : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M))
            (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)),
            a ∈ B → b ∈ B →
            ∀ (r p : VF M) (hr : r ≠ 0) (hp : p ≠ 0)
              (hrT : r.val ∈ (T.C.base : Set M)) (hpT : p.val ∈ (T.C.base : Set M)),
              Valued.v r ≤ Valued.v (e z).val → Valued.v p ≤ Valued.v (e z).val →
              toKCC T (cPow T n r hr hrT) *
                D.ball T hST b hb (finiteValue r hr) (T.finiteValue_named_of_mem r hr hrT) =
              toKCC T (cPow T n p hp hpT) *
                D.ball T hST a ha (finiteValue p hp) (T.finiteValue_named_of_mem p hp hpT) :=
  theoremU_localConst_pairwise D hUniform lemmaU1KR_holds SpecHK.specHK_lemma810

/-- On each chosen ball, the normalized distribution value at a named point and finer named
radius agrees with the value at the center and the chosen radius. -/
theorem theoremU_localConst_unconditional (D : Dist S n) (hUniform : D.Uniform) :
    ∃ P : MvPolynomial (Fin n) (VF M), P ≠ 0 ∧ OverBase S P ∧
      let V : Set (Fin n → VF M) := {a | MvPolynomial.eval a P ≠ 0}
      ∃ e : V → {q : VF M // q ≠ 0},
        (S.C.base : Set M).Definable LRV
          (Set.range fun a : V => Fin.snoc (vfValues a.val) (e a).val.val) ∧
        ∀ a : V,
          let q := (e a).val
          let hq := (e a).property
          let B := vfBall a.val (finiteValue q hq)
          B ⊆ V ∧
          ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ (T.C.base : Set M)) (b : Fin n → VF M)
            (ha : ∀ i, (a.val i).val ∈ (T.C.base : Set M))
            (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)),
            b ∈ B → ∀ (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)),
              finiteValue q hq ≤ finiteValue r hr →
              ∃ hqT : q.val ∈ (T.C.base : Set M),
                toKCC T (cPow T n r hr hrT) *
                  D.ball T hST b hb (finiteValue r hr) (T.finiteValue_named_of_mem r hr hrT) =
                toKCC T (cPow T n q hq hqT) *
                  D.ball T hST a.val ha (finiteValue q hq) (T.finiteValue_named_of_mem q hq hqT) :=
  theoremU_localConst D hUniform lemmaU1KR_holds SpecHK.specHK_lemma810

/-- One list of polynomials controls the pointwise values of a signed family over every
setting containing the base and both parameter tuples. -/
theorem RepFam.pointValue_rvControlled_unconditional (R : RepFam S W n)
    (hW : (S.C.base : Set M).Definable LRV (vfValues '' W)) :
    RVControlled S (fibreParams W (1 + n)) (fun a b =>
      ∀ (T : Setting M) (hT : ((joint S a.val b.val).C.base : Set M) ⊆ (T.C.base : Set M)),
        R.pointValue a T ((ext0_left_le (S := S) a.val b.val).trans hT) =
          R.pointValue b T ((ext0_right_le (S := S) a.val b.val).trans hT)) :=
  R.pointValue_rvControlled lemmaU1KR_holds hW

/-- Lemma U1 holds at the level of classes in the coefficient ring. -/
theorem lemmaU1KR_of_iso_unconditional : LemmaU1KR M :=
  lemmaU1KR_of_iso lemmaU1_holds

end FourierSection5.Bdd

namespace FourierSection5.SpecHK

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- A nonzero element of the valued field has a singleton definable over the real base. -/
theorem lemma810_sanity_unconditional (S : Setting M) (pi : VF M)
    (hpiS : pi.val ∈ (S.C.base : Set M)) (hpi : pi ≠ 0) (hpos : Valued.v pi < 1) :
    ∃ r : VF M, r ≠ 0 ∧
      (S.C.base : Set M).Definable LRV {x : Fin 1 → M | x 0 = r.val} :=
  lemma810_sanity specHK_lemma810 S pi hpiS hpi hpos

end FourierSection5.SpecHK

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.theoremU_unconditional
#print axioms FourierSection5.Bdd.theoremU_fourier_unconditional
#print axioms FourierSection5.Bdd.questionC_poly_unconditional
#print axioms FourierSection5.Bdd.theoremU_coeff_unconditional
#print axioms FourierSection5.Bdd.questionC_poly_coeff_slices_unconditional
#print axioms FourierSection5.Bdd.questionC_poly_coeff_unconditional
#print axioms FourierSection5.Bdd.questionC_definable_on_regular_unconditional
#print axioms FourierSection5.Bdd.questionC_definable_of_weight_separation_noU1
#print axioms FourierSection5.Bdd.theoremU_localConst_pairwise_unconditional
#print axioms FourierSection5.Bdd.theoremU_localConst_unconditional
#print axioms FourierSection5.Bdd.RepFam.pointValue_rvControlled_unconditional
#print axioms FourierSection5.Bdd.lemmaU1KR_of_iso_unconditional
#print axioms FourierSection5.SpecHK.lemma810_sanity_unconditional
