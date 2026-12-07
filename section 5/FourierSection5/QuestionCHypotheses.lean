import FourierSection5.BoundedLibrary
import Mathlib.Algebra.MvPolynomial.Equiv

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section9
open DiamondIntegral.Section2 FourierSection2
open scoped BigOperators

namespace FourierSection5.SpecHK

/-- Lemma 8.10 of *Specialization of the Hrushovski–Kazhdan integral to local fields*
(`daviddhilbert/specializing-HK`, commit `b5bcd1b`). It was first taken as an explicit
hypothesis, a proposition passed as an argument; it is proved in `QuestionCLemma810Proof`
(`SpecHK.specHK_lemma810`).

The last variable is `z`. The graph of the nonzero VF radius representative `e` is
coded by appending its VF coordinate to the VF coordinates of the input. All points
range over the ambient model, and the graph is definable over the real base `S.C.base`.
The ball uses the radius `v(e(a))`; its membership inequality in Mathlib's valuation
order is `Valued.v (u i - a i) < Valued.v (e a).val` in each coordinate. -/
def Lemma810 (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] : Prop :=
  ∀ (S : Setting M) (n m : ℕ) (pi : VF M),
    pi.val ∈ (S.C.base : Set M) → pi ≠ 0 → Valued.v pi < 1 →
    ∀ Q : Fin m → MvPolynomial (Fin (n + 1)) (VF M),
      (∀ j, Q j ≠ 0) → (∀ j d, ((Q j).coeff d).val ∈ (S.C.base : Set M)) →
      let Qz := fun j => MvPolynomial.optionEquivLeft (VF M) (Fin n)
        (MvPolynomial.rename finSuccEquivLast (Q j))
      let D := ∑ j, (Qz j).natDegree
      let V : Set (Fin n → VF M) :=
        {a | (∏ j, MvPolynomial.eval a (Qz j).leadingCoeff) ≠ 0}
      ∃ e : V → {r : VF M // r ≠ 0},
        (S.C.base : Set M).Definable LRV
          (Set.range fun a : V => Fin.snoc (vfValues a.val) (e a).val.val) ∧
        ∀ a : V,
          let B := vfBall a.val (finiteValue (e a).val (e a).property)
          B ⊆ V ∧
          ∀ z₀ : VF M, ∃ i : ℤ, 0 ≤ i ∧ i ≤ (D : ℤ) ∧
            let z := z₀ + (i : VF M) * pi
            let evalAt := fun j (u : Fin n → VF M) => MvPolynomial.eval (Fin.snoc u z) (Q j)
            ∀ u ∈ B, ∀ j,
              SpecialTransformations.Section5.rv (evalAt j u) =
                SpecialTransformations.Section5.rv (evalAt j a.val) ∧ evalAt j a.val ≠ 0

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Applying the hypothesis to an empty tuple and an empty family gives a
nonzero VF point whose singleton is definable over the real base. -/
theorem lemma810_sanity (h : Lemma810 M) (S : Setting M) (pi : VF M)
    (hpiS : pi.val ∈ (S.C.base : Set M)) (hpi : pi ≠ 0) (hpos : Valued.v pi < 1) :
    ∃ r : VF M, r ≠ 0 ∧
      (S.C.base : Set M).Definable LRV {x : Fin 1 → M | x 0 = r.val} := by
  have hEmpty := h S 0 0 pi hpiS hpi hpos (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0)
  simp only [Fin.prod_univ_zero] at hEmpty
  obtain ⟨e, he, _⟩ := hEmpty
  have hOne : (1 : VF M) ≠ 0 := by
    intro hz
    have hv := congrArg (fun x : VF M => Valued.v x) hz
    rw [map_one, map_zero] at hv
    exact one_ne_zero hv
  let a : {a : Fin 0 → VF M // (1 : VF M) ≠ 0} := ⟨Fin.elim0, hOne⟩
  refine ⟨(e a).val, (e a).property, ?_⟩
  convert he using 1
  ext x
  constructor
  · intro hx
    refine ⟨a, ?_⟩
    funext i
    have hi : i = Fin.last 0 := Fin.eq_of_val_eq (by
      have := i.isLt
      omega)
    subst i
    exact (Fin.snoc_last _ _).trans hx.symm
  · rintro ⟨b, rfl⟩
    have hb : b = a := Subtype.ext (funext fun i => i.elim0)
    subst b
    exact Fin.snoc_last _ _

end FourierSection5.SpecHK

#print axioms FourierSection5.SpecHK.Lemma810
#print axioms FourierSection5.SpecHK.lemma810_sanity
