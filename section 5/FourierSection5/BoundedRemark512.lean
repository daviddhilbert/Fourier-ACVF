import FourierSection5.BoundedSupportDefinable
import FourierSection5.PropertyF

/-!
# Section 5 over `KRC^⋄`: Remark 5.12 in full

The two statements that Remark 5.12 left open in the bounded setting, for every distribution, with no hypothesis.

* **Property (F)** (`propertyF_holds`, modules `PropertyF*`): for every setting `U` and every `f ∈ ifn(VFⁿ)` over `U`,
  the set of points at which `f` vanishes is a union of sets definable over `U`. An equality of values at a point is
  witnessed by a finite identity in the presentation of the ring of Forey and Yin; its generators and relations are
  promoted to families definable over `U` (the promotions of Lemma U1), so the equality holds on a definable set of
  parameters; compactness over the cosets of `𝒪` gives the zero set.
* **Lemma E at every point of value above `Γ(T)`** (`genericInjective_holds`): the base change `KCC(T) → KCC(T⟨t⟩)` is
  injective for every `t` generic over `T` (from (F), Lemma E and the completeness of the generic type at `0`,
  `BoundedGenericType`).
* **One piece computes the ball values** (`Dist.exists_infPiece`, `BoundedInfPiece`): for `t ≠ 0` the single function
  `(c, x) ↦ 𝐨_{v(t)}^{-n} ∫_{𝔬(x, v(c))} 𝔡_{t, t⁻¹}` over `S⟨t⟩` vanishes at `(c, x)` exactly when `𝔡(x, v(c)) = 0`,
  whenever `t` is generic over `S⟨c, x⟩`.
* **The set of inessential points is a union of open `S`-definable sets** (`Dist.exists_open_definable_inessential_nbhd`,
  `Dist.isOpen_inessential`; module `BoundedSupportDefinable`). So the set of essential points is closed and
  type-definable over `S`.
* **`ι_𝔡` on every definable set without essential points** (`Dist.exists_iota_definable`,
  `Dist.exists_iota_definable_bounded`): such a set lies in an open `S`-definable set without essential points
  (`Dist.exists_open_definable_superset_inessential`), to which the construction on open sets applies.
* **Bounded support for every bound** (`Dist.hasBoundedSupport_of_inessential_outside_cBall`): if no point outside
  `𝔠(0, γ₀)` is essential, for any `γ₀ ∈ Γ` (in particular below every element of `Γ(S)`), then `𝔡` has bounded support,
  with a radius in `Γ(S)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {n : ℕ}

/-- **Lemma E at every generic point**: `KCC(T) → KCC(T⟨t⟩)` is injective for every `t` of value above `Γ(T)`. -/
theorem genericInjective_holds : GenericInjective M :=
  genericInjective_of_propertyF propertyF_holds

/-- **Every inessential point has an open `S`-definable neighbourhood of inessential points.** -/
theorem Dist.exists_open_definable_inessential_nbhd (D : Dist S n) (a : Fin n → VF M)
    (ha : ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ O : Set (Fin n → VF M), (S.C.base : Set M).Definable LRV (vfValues '' O) ∧ IsOpen O ∧ a ∈ O ∧
      ∀ b ∈ O, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S b).C.base : Set M) γ ∧ D.VanishesNear b γ :=
  D.exists_open_definable_inessential propertyF_holds a ha

/-- **The set of inessential points is open** (so the support, the set of essential points, is closed). -/
theorem Dist.isOpen_inessential (D : Dist S n) :
    IsOpen {a : Fin n → VF M | ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧
      D.VanishesNear a γ} := by
  refine isOpen_iff_forall_mem_open.mpr fun a ha => ?_
  obtain ⟨O, -, hO, haO, hOI⟩ := D.exists_open_definable_inessential_nbhd a ha
  exact ⟨O, fun b hb => hOI b hb, hO, haO⟩

/-- **A definable set without essential points lies in an open `S`-definable set without essential points.** -/
theorem Dist.exists_open_definable_superset_inessential (D : Dist S n) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (A : Set (Fin n → VF M))
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A))
    (h : ∀ a ∈ A, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ A' : Set (Fin n → VF M), (S.C.base : Set M).Definable LRV (vfValues '' A') ∧ IsOpen A' ∧ A ⊆ A' ∧
      ∀ b ∈ A', ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S b).C.base : Set M) γ ∧ D.VanishesNear b γ :=
  D.exists_open_definable_superset propertyF_holds T hST A hA h

/-- **`ι_𝔡` on a definable set without essential points** (Remark 5.12): a definable `𝔬`-partition `p` of `A` such that
`𝔡` vanishes near every `a ∈ A` with the radius `p(a)`. -/
theorem Dist.exists_iota_definable (D : Dist S n) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (A : Set (Fin n → VF M))
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A))
    (h : ∀ a ∈ A, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ p : (Fin n → VF M) → Gamma M,
      (T.C.base : Set M).Definable LRV (vfGammaGraph A p) ∧ IsOpenDiscPartition A p ∧
      ∀ a ∈ A, D.VanishesNear a (p a) :=
  D.exists_iota_of_definable propertyF_holds T hST A hA h

/-- **`ι_𝔡` on a closed bounded definable set without essential points**, bounded above by a radius definable over
the parameters. -/
theorem Dist.exists_iota_definable_bounded (D : Dist S n) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (A : Set (Fin n → VF M))
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A)) (hcl : IsClosed A)
    (hbd : ∃ γ : Gamma M, ∀ x ∈ A, ∀ i, γ.val ≤ vfValue (x i))
    (h : ∀ a ∈ A, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ p : (Fin n → VF M) → Gamma M,
      (T.C.base : Set M).Definable LRV (vfGammaGraph A p) ∧ IsOpenDiscPartition A p ∧
      (∀ a ∈ A, D.VanishesNear a (p a)) ∧
      ∃ β : Gamma M, Bounded.GammaNamed (T.C.base : Set M) β ∧ ∀ a ∈ A, p a ≤ β :=
  D.exists_iota_of_definable_bounded propertyF_holds T hST A hA hcl hbd h

/-- **Bounded support for every bound** (Remark 5.12): if no point outside `𝔠(0, γ₀)` is an essential point of `𝔡`,
for any `γ₀ ∈ Γ`, then `𝔡` has bounded support (with a radius in `Γ(S)`). -/
theorem Dist.hasBoundedSupport_of_inessential_outside_cBall [S.FieldGenerated] (D : Dist S n) (γ₀ : Gamma M)
    (h : ∀ a : Fin n → VF M, a ∉ cBall0 γ₀ →
      ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    D.HasBoundedSupport :=
  D.hasBoundedSupport_of_inessential_outside propertyF_holds γ₀ h

end FourierSection5.Bdd
