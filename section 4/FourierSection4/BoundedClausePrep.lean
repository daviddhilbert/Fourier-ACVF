import FourierSection4.BoundedPaper

/-!
# Section 4 over `KRC^⋄`: preparations for the global-representative clause (Stage 2 of the plan)

* **`twistIFn_eq_mulIFn`**: the twist `f exp_b` is the product of `f` with the restriction of
  `x ↦ exp(⟨b, x⟩)` to a box containing the support of `f` (`charNIFn` with frequency `b`). This is the pointwise
  form of S4.2. With the frequency `b` as a variable, `f̂(b) = ∫_x f(x) exp(⟨b, x⟩)` becomes a product followed by an
  integral over a block of variables.
* **`exists_opartition_of_good`**: the selection step (iv) of Lemma B in global form. Take a definable family of
  "good" radii that is closed upward, closed at its infimum, determined by the ball (`γ ∈ Good(a)` iff
  `γ ∈ Good(x)` whenever `x ∈ 𝔬(a, γ)`), nonempty and bounded below on `D`. Its least element is an `𝔬`-partition
  of `D` with graph definable over `T`. `lemmaB_open` is the instance "`γ ≥ δ` and `𝔬(a, γ) ⊆ A`".
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section TwistProduct

variable {S : Setting M} {n : ℕ}

/-- The data of `x ↦ 𝟙_{|x| < |e|} exp(⟨b, x⟩)`. -/
def expBoxData (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S.C.base : Set M)) (e : VF M) (he : e ≠ 0)
    (heS : e.val ∈ (S.C.base : Set M)) : CharData S n :=
  ⟨0, b, fun _ => e, fun _ => he, fun _ => S.zero_mem_base, hb, fun _ => heS⟩

/-- **The twist is the product with the exponential on a box**: if `f` vanishes outside `|x| < |e|`, then
`f exp_b = f · (𝟙_{|x| < |e|} exp(⟨b, ·⟩))` in `ifn(VFⁿ)`. -/
theorem twistIFn_eq_mulIFn (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S.C.base : Set M)) {e : VF M} (he : e ≠ 0)
    (heS : e.val ∈ (S.C.base : Set M)) (F : IRep S n) (hsupp : XSupp e F.1) :
    twistIFn S b hb (Submodule.Quotient.mk F) =
      mulIFn S n (Submodule.Quotient.mk F) (charNIFn (expBoxData b hb e he heS) 0 S.zero_mem_base) := by
  refine ifn_ext fun x => ?_
  rw [twistIFn_mk, charNIFn, valueKCC_mulIFn, valueKCC_mk, valueKCC_mk, valueKCC_mk, kccAt, kccAt, kccAt,
    ← RingHom.map_mul]
  congr 1
  refine Subtype.ext ?_
  show lastSlice S (twist S b hb F.1) x =
    starFun (ext0 S x) (lastSlice S F.1 x) (lastSlice S (charN S n (expBoxData b hb e he heS) 0 S.zero_mem_base) x)
  rw [lastSlice_twist b hb F.1 F.2 x]
  set T := ext0 S x with hT
  by_cases hx : ∀ i, Valued.v (x i) < Valued.v e
  · have hE : lastSlice S (charN S n (expBoxData b hb e he heS) 0 S.zero_mem_base) x =
        ecFun T (∑ i, b i * x i) (chi_mem_ext0 b hb x) := by
      refine lastSlice_eq_of_agr _ x _ (fun d => ?_)
      rw [charN_value]
      by_cases hd : d 0 - ∑ i, b i * x i ∈ mmSet
      · rw [ecFun_value_mem _ _ d hd, if_pos]
        · exact Agr.one
        · exact ⟨by simpa [expBoxData] using hd, fun i => by simpa [expBoxData] using hx i⟩
      · rw [ecFun_value_not_mem _ _ d hd, if_neg]
        · exact Agr.zero
        · rintro ⟨h1, _⟩
          exact hd (by simpa [expBoxData] using h1)
    rw [hE, starFun_comm]
  · have h0 : lastSlice S F.1 x = 0 := lastSlice_zero_of_value (fun d => hsupp d x hx)
    have hE : lastSlice S (charN S n (expBoxData b hb e he heS) 0 S.zero_mem_base) x = 0 :=
      lastSlice_zero_of_value (fun d => by
        rw [charN_value, if_neg]
        rintro ⟨_, h2⟩
        exact hx (fun i => by simpa [expBoxData] using h2 i))
    rw [h0, hE, starFun_zero_right, starFun_zero_right]

end TwistProduct

section Selection

variable {m : ℕ}

/-- **Least good radii form a definable `𝔬`-partition.** -/
theorem exists_opartition_of_good (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
    {T : Set M} (D : Set (Fin m → VF M)) (Good : (Fin m → VF M) → Set (Gamma M))
    (hP : T.Definable LRV (vfGammaFamilyCodes D Good))
    (hne : ∀ a ∈ D, (Good a).Nonempty) (hbdd : ∀ a ∈ D, BddBelow (Good a))
    (hup : ∀ a ∈ D, ∀ x ∈ Good a, ∀ y, x ≤ y → y ∈ Good a)
    (hclosed : ∀ a ∈ D, ∀ x, (∀ y, x < y → y ∈ Good a) → x ∈ Good a)
    (hball : ∀ a ∈ D, ∀ x ∈ D, ∀ γ, x ∈ vfBall a γ → (γ ∈ Good a ↔ γ ∈ Good x)) :
    ∃ p : (Fin m → VF M) → Gamma M,
      (∀ a ∈ D, IsLeast (Good a) (p a)) ∧ T.Definable LRV (vfGammaGraph D p) ∧ IsOpenDiscPartition D p := by
  obtain ⟨p, hp, hgr⟩ := exists_least_closed_upper_ray_family h00 hc D Good hP hne hbdd hup hclosed
  refine ⟨p, hp, hgr, fun a ha x hx hxa => ?_⟩
  have hpx : p x ≤ p a := (hp x hx).2 ((hball a ha x hx (p a) hxa).mp (hp a ha).1)
  refine le_antisymm hpx ((hp a ha).2 ?_)
  have hax : a ∈ vfBall x (p x) := vfBall_anti hpx (vfBall_symm hxa)
  exact (hball x hx a ha (p x) hax).mp (hp x hx).1

end Selection

end FourierSection4.Bdd
