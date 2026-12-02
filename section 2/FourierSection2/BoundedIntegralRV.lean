import FourierSection2.BoundedStable
import FourierSection2.BoundedNonzero
import FourierSection2.BoundedSettingFieldBase
import «section 7».Proposition724

/-!
# Classes in the Grothendieck group and the bounded integral (second half)

* `clsHom : K μ_Γ VF^⋄[k] → K μ_Γ VF^⋄[*]`, `[A] ↦ [A]`; so equal classes in the Grothendieck group
  of degree `k` give equal classes in the ring (`cls_eq_of_gcl_eq`; the converse is
  `gcl_eq_of_cls_eq`).
* `gcl_eq_of_cancel`: `[A] + c = [B] + c` in `K₊` gives `[A] = [B]` in the group.
* Over a substructure `T` with a `VF`-generated field base, diamond's bounded integral
  `∫⁺ : K₊ μ_Γ VF^⋄[n + 1] → K₊ μ_Γ RV^db[n + 1] / μIsp^db` is bijective (Theorem 7.26). Hence
  `gcl_eq_iff_integral`: `[A] = [B]` in the group if and only if `∫⁺[A] + q = ∫⁺[B] + q` for some
  `q`.
* `nontrivialGamma_of_point`: a substructure with a nonzero `VF`-point of value `≠ 0` has a
  nontrivial definable value. `Setting.nontrivialGamma`: so does the base of a setting.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing
open DiamondIntegral.Section7.LiftClasses DiamondIntegral.Section7.Proposition724

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-! ### From the Grothendieck group of one degree to the ring -/

section ClassHom

variable {S : Set M} {k : ℕ}

/-- The class in the ring, as an invariant of the scissor presentation of degree `k`. -/
def clsInv : SpecialTransformations.Section4.PositiveAdditiveGrothendieck.Invariant
    (presentation (S := S) G hc k) (A := KD hc G S) where
  toFun A := cls hc A
  iso h := ringClass_iso G hc _ h
  empty := ringClass_empty G hc _ k
  scissor := by
    rintro a b c d ⟨U, X, hX, hP, rfl, rfl, rfl, rfl⟩
    show cls hc (restrictObject c X hX hP) + cls hc (complObject c X hP) =
      cls hc c + cls hc (emptyObject (S := S) hc k)
    rw [show cls hc (emptyObject (S := S) hc k) = (0 : KD hc G S) from ringClass_empty G hc _ k, add_zero]
    exact ringClass_scissor G hc _ _ _ _ _

/-- `K μ_Γ VF^⋄[k] → K μ_Γ VF^⋄[*]`. -/
def clsHom : KGroup S G hc k →+ KD hc G S :=
  DiamondIntegral.Section3.groupUniversalEquiv (presentation (S := S) G hc k) (clsInv hc G)

theorem clsHom_gcl (A : VFObject (M := M) S k) : clsHom hc G (gcl hc G A) = cls hc A :=
  DiamondIntegral.Section3.groupUniversalEquiv_class _ _ A

/-- Equal classes in the Grothendieck group of degree `k` give equal classes in the ring. -/
theorem cls_eq_of_gcl_eq {A B : VFObject (M := M) S k} (h : gcl hc G A = gcl hc G B) :
    (cls hc A : KD hc G S) = cls hc B := by
  rw [← clsHom_gcl hc G A, ← clsHom_gcl hc G B, h]

/-- `[A] + c = [B] + c` in the positive semigroup gives `[A] = [B]` in the group. -/
theorem gcl_eq_of_cancel {A B : VFObject (M := M) S k} {c : KPlus S G hc k}
    (h : vfClass G hc A + c = vfClass G hc B + c) : gcl hc G A = gcl hc G B := by
  have h' := congrArg (Algebra.GrothendieckAddGroup.of (M := KPlus S G hc k)) h
  rw [map_add, map_add] at h'
  exact add_right_cancel h'

end ClassHom

/-! ### A nontrivial definable value -/

section Gamma

variable {G}

include hc in
/-- A substructure with a nonzero `VF`-point whose value is not `0` has a nontrivial definable
value. -/
theorem nontrivialGamma_of_point (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (T : LRV.Substructure M) (ε : VF M) (hεT : ε.val ∈ (T : Set M)) (hε0 : ε ≠ 0)
    (hε : Valued.v ε ≠ 1) : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M) := by
  let t : M := (rv M ε).val
  have ht : GammaParameters.NonzeroRV t :=
    ⟨(rv M ε).property, fun h0 => hε0 ((CanonicalRV.encodedRv_zero_iff _).mp h0)⟩
  have htC : t ∈ (T : Set M) := by
    have h := T.fun_mem Fn.rvMap ![ε.val] (by
      intro i
      fin_cases i
      exact hεT)
    exact h
  have hδ : GammaParameters.GammaDefinableClosureAtBase (⟨(T : Set M), ∅⟩ : ParameterBase M)
      (GammaParameters.codeValue t) :=
    (gamma_real_codes_iff hc (T : Set M) {GammaParameters.codeValue t}).mpr
      (gamma_codeValue_named (T : Set M) t ht htC)
  refine ⟨GammaParameters.codeValue t, 1, hδ,
    DiamondIntegral.Section4.GammaGroupNames.one_definable_base _, ?_⟩
  intro h1
  have hval : vfValue ε = vfValue (1 : VF M) := by
    have h := congrArg Subtype.val h1
    rw [GammaParameters.codeValue, dif_pos ht] at h
    exact h.trans vfValue_one.symm
  have hv1 := (vfValue_eq_iff Valued.v hv ε 1).mp hval
  rw [map_one] at hv1
  exact hε hv1

end Gamma

/-! ### The bounded integral over a field base -/

section FieldBase

variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable {T : LRV.Substructure M} (V : Set M) (hV : ∀ x ∈ V, iVF x) (hVT : V ⊆ (T : Set M))
variable (hTV : (T : Set M) ⊆ algebraicClosureSet V)
variable (hnt : ∃ x : vfAlgebraicClosureField V, x ≠ 0 ∧ Valued.v x.val ≠ 1)
variable (hsmall : Cardinal.mk (T : Set M) < κ)
variable (hΓ : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M))
variable (B₀ : VFGeneratedFieldBase T) (hntB : ∃ x : B₀.field, x ≠ 0 ∧ Valued.v x.val ≠ 1)
variable {n : ℕ}

include B₀ hntB in
/-- **Equality in the Grothendieck group of `μ_Γ VF^⋄[n + 1]` is stable equality of the bounded
integrals**, over a base with a `VF`-generated field base. -/
theorem gcl_eq_iff_integral (A B : VFObject (M := M) (T : Set M) (n + 1)) :
    gcl hc G A = gcl hc G B ↔
      ∃ q : IspQuot (BT T) n,
        integralOf h00 hc hκ hs hv V hV hVT hTV hnt hsmall hΓ (vfClass G hc A) + q =
          integralOf h00 hc hκ hs hv V hV hVT hTV hnt hsmall hΓ (vfClass G hc B) + q := by
  have hbij := integral_bijective h00 hc hκ hs hv V hV hVT hTV hnt hsmall hΓ B₀ hntB (n := n)
  constructor
  · intro h
    obtain ⟨c, hc'⟩ := exists_cancel_of_gcl_eq hc G A B h
    refine ⟨integralOf h00 hc hκ hs hv V hV hVT hTV hnt hsmall hΓ c, ?_⟩
    rw [← map_add, ← map_add, hc']
  · rintro ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := hbij.2 q
    rw [← map_add, ← map_add] at hq
    exact gcl_eq_of_cancel hc G (hbij.1 hq)

end FieldBase

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : Setting M)

/-- The base of a setting has a nontrivial definable value. -/
theorem nontrivialGamma : NontrivialDefinableGamma (⟨(S.C.base : Set M), ∅⟩ : ParameterBase M) := by
  obtain ⟨x, hx0, hx1⟩ := S.fieldBase_nontrivial
  exact Bounded.nontrivialGamma_of_point S.hc modelValued_compatible S.C.base x.val x.property
    (fun h => hx0 (Subtype.ext h)) hx1

end FourierSection2.Setting
