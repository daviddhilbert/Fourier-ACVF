import FourierSection3.BoundedLibrary

/-!
# Section 3 over `KRC^⋄`: Lemma 3.2 through affine changes of variables

The parameter lemma of the paper (Lemma 3.12 of the original text; `lemma_3_2` is its case of a coordinate
projection) compares integrals through the fibres of a definable map `φ`. A fibre of `φ : VFⁿ → VF^{n₁}` has
dimension `n₂ = n - n₁` and is integrated as a subset of `VF^{n₂}` through a parametrization. Here `φ = pr_{≤ n₁} ∘ T`
with `T` an **affine bijection over `VF(S)`**, a composite of translations by points of `VF(S)ⁿ`, permutations of the
coordinates and the maps `x ↦ x[i := c xᵢ + e xⱼ]` (`c, e ∈ VF(S)`, `c ≠ 0`, `j ≠ i`): the change of variables of
Section 3 (`translateIFn`, `permIFn`, `unaryIFn`). For `n ≥ 2` these generate all affine bijections over `VF(S)`
(Gaussian elimination), so every surjective affine map `φ` over `VF(S)` is of this form; this generation is not
formalized here. The fibre `φ⁻¹(x₁) = T⁻¹({x₁} × VF^{n₂})` is parametrized by
`y ↦ T⁻¹(x₁, y)`.

* `AffCoV S n`: the composites; `AffCoV.ptInv` (`T⁻¹` on points), `AffCoV.act` (`f ↦ f ∘ T⁻¹` on `ifn(VFⁿ)`),
  `AffCoV.actRep_value` (the values: `(f ∘ T⁻¹)(y) = f(T⁻¹ y)`), `AffCoV.integral_act` (`∫ f ∘ T⁻¹ = 𝐣_T ∫ f`, `𝐣_T` a
  unit, `isUnit_jac`).
* `fibreIntegral T f x₁ = ∫_{φ⁻¹(x₁)} f`, read through the parametrization (`fibreIntegral_rep_value`).
* **`lemma_3_2_affine`**: if `∫_{φ⁻¹(x₁)} f = ∫_{φ⁻¹(x₁)} g` in `KCC^⋄` over `S⁰⟨x₁⟩` for every `x₁`, then `∫ f = ∫ g`.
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
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section Lemma32CoV

/-- **An affine bijection of `VFⁿ` over `VF(S)`**, as a composite of translations by points of `VF(S)ⁿ`, permutations
of the coordinates and the maps `x ↦ x[i := c xᵢ + e xⱼ]` (`c, e ∈ VF(S)`, `c ≠ 0`, `j ≠ i`). -/
inductive AffCoV (S : Setting M) (n : ℕ) : Type
  | translate (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M))
  | perm (σ : Equiv.Perm (Fin n))
  | unary (i j : Fin n) (hij : j ≠ i) (c e : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M))
      (heS : e.val ∈ (S.C.base : Set M))
  | comp (T₁ T₂ : AffCoV S n)

variable {S : Setting M} {n : ℕ}

namespace AffCoV

/-- **`T⁻¹`** on points: `translate w ↦ (y ↦ y - w)`, `perm σ ↦ (y ↦ y ∘ σ)`, `unary ↦ φ⁻¹`, and
`(T₁ ∘ T₂)⁻¹ = T₂⁻¹ ∘ T₁⁻¹`. -/
def ptInv : AffCoV S n → (Fin n → VF M) → (Fin n → VF M)
  | translate w _ => fun y => y - w
  | perm σ => fun y => y ∘ σ
  | unary i j _ c e _ _ _ => fun y => Bounded.unaryPt i j c e y
  | comp T₁ T₂ => fun y => T₂.ptInv (T₁.ptInv y)

/-- `F(d, y) ↦ F(d, T⁻¹ y)` on representatives. -/
def actRep : AffCoV S n → (IRep S n →ₗ[KR S] IRep S n)
  | translate w hw =>
    { toFun := fun F => ⟨translateX S w hw F.1, firstInv_translateX w hw F.2⟩
      map_add' := fun F F' => Subtype.ext (translateX_add w hw F.1 F'.1)
      map_smul' := fun c F => Subtype.ext (translateX_smul w hw c F.1) }
  | perm σ => permIRep S n σ
  | unary i j hij c e hc0 hcS heS =>
    { toFun := fun F => ⟨unaryX S i j hij c e hc0 hcS heS F.1, firstInv_unaryX i j hij c e hc0 hcS heS F.2⟩
      map_add' := fun F F' => Subtype.ext (unaryX_add i j hij c e hc0 hcS heS F.1 F'.1)
      map_smul' := fun r F => Subtype.ext (unaryX_smul i j hij c e hc0 hcS heS r F.1) }
  | comp T₁ T₂ => T₁.actRep.comp T₂.actRep

/-- **`f ↦ f ∘ T⁻¹`** on `ifn(VFⁿ)`. -/
def act : AffCoV S n → (IFn S n →ₗ[KR S] IFn S n)
  | translate w hw => translateIFn S n w hw
  | perm σ => permIFn S n σ
  | unary i j hij c e hc0 hcS heS => unaryIFn S n i j hij c e hc0 hcS heS
  | comp T₁ T₂ => T₁.act.comp T₂.act

/-- **The Jacobian factor** `𝐣_T`: `1` for translations and permutations, `𝐣_{v(c)}` for `x ↦ x[i := c xᵢ + e xⱼ]`. -/
def jac : AffCoV S n → KR S
  | translate _ _ => 1
  | perm _ => 1
  | unary _ _ _ c _ hc0 hcS _ => S.jac c hc0 hcS
  | comp T₁ T₂ => T₁.jac * T₂.jac

theorem act_mk (T : AffCoV S n) (F : IRep S n) :
    T.act (Submodule.Quotient.mk F) = Submodule.Quotient.mk (T.actRep F) := by
  induction T generalizing F with
  | translate w hw => rfl
  | perm σ => rfl
  | unary i j hij c e hc0 hcS heS => rfl
  | comp T₁ T₂ ih₁ ih₂ =>
    show T₁.act (T₂.act (Submodule.Quotient.mk F)) = Submodule.Quotient.mk (T₁.actRep (T₂.actRep F))
    rw [ih₂, ih₁]

/-- **Change of variables**: `∫ f ∘ T⁻¹ = 𝐣_T ∫ f`. -/
theorem integral_act (T : AffCoV S n) (f : IFn S n) : integralIFn S n (T.act f) = T.jac • integralIFn S n f := by
  induction T generalizing f with
  | translate w hw => rw [jac, one_smul]; exact integralIFn_translate w hw f
  | perm σ => rw [jac, one_smul]; exact integralIFn_perm σ f
  | unary i j hij c e hc0 hcS heS => exact integralIFn_unary i j hij c e hc0 hcS heS f
  | comp T₁ T₂ ih₁ ih₂ =>
    show integralIFn S n (T₁.act (T₂.act f)) = (T₁.jac * T₂.jac) • integralIFn S n f
    rw [ih₁, ih₂, smul_smul]

theorem isUnit_jac (T : AffCoV S n) : IsUnit T.jac := by
  induction T with
  | translate w hw => exact isUnit_one
  | perm σ => exact isUnit_one
  | unary i j hij c e hc0 hcS heS =>
    exact ⟨⟨_, _, jac_mul_inv S c hc0 hcS, (mul_comm _ _).trans (jac_mul_inv S c hc0 hcS)⟩, rfl⟩
  | comp T₁ T₂ ih₁ ih₂ => exact ih₁.mul ih₂

/-- The coordinates of `T⁻¹ y` are terms in those of `y` and the base. -/
theorem ptInv_cl (T : AffCoV S n) {Y : Set M} (hB : (S.C.base : Set M) ⊆ cl Y) {y : Fin n → VF M}
    (hy : ∀ i, (y i).val ∈ cl Y) : ∀ i, (T.ptInv y i).val ∈ cl Y := by
  induction T generalizing y with
  | translate w hw => exact fun i => vf_sub_mem_closure' (hy i) (hB (hw i))
  | perm σ => exact fun i => hy (σ i)
  | unary i j hij c e hc0 hcS heS =>
    intro l
    show (Bounded.unaryPt i j c e y l).val ∈ cl Y
    simp only [Bounded.unaryPt]
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
      exact vf_mul_mem_closure' (hB (S.inv_mem_base hcS)) (vf_sub_mem_closure' (hy l)
        (vf_mul_mem_closure' (hB heS) (hy j)))
    · rw [Function.update_of_ne hl]; exact hy l
  | comp T₁ T₂ ih₁ ih₂ => exact ih₂ (ih₁ hy)

/-- **The values of `f ∘ T⁻¹`**: `(f ∘ T⁻¹)(d, y) = f(d, T⁻¹ y)`. -/
theorem actRep_value (T : AffCoV S n) (F : IRep S n) (d : Fin 1 → VF M) (y : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (T.actRep F).1 (Fin.append d y))
      (Setting.Fun.value S F.1 (Fin.append d (T.ptInv y))) := by
  induction T generalizing F y with
  | translate w hw => exact translateX_value w hw F.1 d y
  | perm σ =>
    have e := reindexFun_value (S := S) (liftX σ) F.1 (Fin.append d y)
    rw [append_liftX] at e
    exact e
  | unary i j hij c e hc0 hcS heS => exact unaryX_value i j hij c e hc0 hcS heS F.1 d y
  | comp T₁ T₂ ih₁ ih₂ =>
    set Y := Bounded.adjoinPt (S.C.base : Set M) (Fin.append d y) with hY
    have hB : (S.C.base : Set M) ⊆ cl Y := fun z hz => subset_cl Y (Or.inl hz)
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (Or.inr ⟨Fin.natAdd 1 i, by simp [vfValues, Fin.append_right]⟩)
    exact (ih₁ (T₂.actRep F) y).trans_cl (ih₂ F (T₁.ptInv y))
      (adjoinPt_sub_cl hB _ (append_closure hd (T₁.ptInv_cl hB hy)))

end AffCoV

variable {n₁ n₂ : ℕ}

/-- **The integral of `f` over the fibre `φ⁻¹(x₁)` of `φ = pr_{≤ n₁} ∘ T`**, through the parametrization
`y ↦ T⁻¹(x₁, y)`: the integral over `VF^{n₂}` of the fibre at `x₁` of `f ∘ T⁻¹`, in `KCC^⋄` over `S⁰⟨x₁⟩`. -/
def fibreIntegral (T : AffCoV S (n₁ + n₂)) (F : IRep S (n₁ + n₂)) (x₁ : Fin n₁ → VF M) : KCC (ext0 S x₁) :=
  integralIFn (ext0 S x₁) n₂ (fibreIFn (T.actRep F) x₁)

/-- The function integrated in `fibreIntegral` is `y ↦ f(T⁻¹(x₁, y))`. -/
theorem fibreIntegral_rep_value (T : AffCoV S (n₁ + n₂)) (F : IRep S (n₁ + n₂)) (x₁ : Fin n₁ → VF M)
    (d : Fin 1 → VF M) (y : Fin n₂ → VF M) :
    Agr S.hc (Setting.Fun.value (ext0 S x₁) (fibreRep S (T.actRep F).1 x₁) (Fin.append d y))
      (Setting.Fun.value S F.1 (Fin.append d (T.ptInv (Fin.append x₁ y)))) := by
  have e1 := fibreRep_value (T.actRep F).1 x₁ d y
  have e2 := T.actRep_value F d (Fin.append x₁ y)
  exact e1.trans e2 (fun b hb => Bounded.definable₁_of_mem (Or.inl (adjoinPt_fibre_sub x₁ d y hb)))

/-- **Lemma 3.2 through a transport.** Let `τ` be a transport of representatives on `VF^{n₁ + n₂}` (a change of variables
`f ↦ φ^jcb f`) that multiplies integrals by a unit `u`. If the fibres at `x₁ ∈ VF^{n₁}` of `τ f` and `τ g` have the
same integral for every `x₁`, then `∫ f = ∫ g`. With `τ` the transport along a definable bijection `T` (and its
Jacobian), the fibres of `τ f` are those of `f` over `pr_{≤ n₁} ∘ T`. -/
theorem lemma_3_2_transport (τ : IRep S (n₁ + n₂) → IRep S (n₁ + n₂)) (u : KR S) (hu : IsUnit u)
    (hτ : ∀ F, integralIFn S (n₁ + n₂) (Submodule.Quotient.mk (τ F)) =
      u • integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F))
    (F F' : IRep S (n₁ + n₂))
    (h : ∀ x₁ : Fin n₁ → VF M, integralIFn (ext0 S x₁) n₂ (fibreIFn (τ F) x₁) =
      integralIFn (ext0 S x₁) n₂ (fibreIFn (τ F') x₁)) :
    integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F) = integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F') := by
  have h1 := lemma_3_2 (τ F) (τ F') h
  rw [hτ, hτ] at h1
  obtain ⟨v, hv⟩ := hu
  have h2 := congrArg (fun z => (↑v⁻¹ : KR S) • z) h1
  simp only [← hv, smul_smul, Units.inv_mul, one_smul] at h2
  exact h2

/-- **Lemma 3.2 through an affine change of variables.** Let `φ = pr_{≤ n₁} ∘ T` with `T` an affine bijection of
`VF^{n₁ + n₂}` over `VF(S)`. If `∫_{φ⁻¹(x₁)} f = ∫_{φ⁻¹(x₁)} g` in `KCC^⋄` over `S⁰⟨x₁⟩` for every `x₁ ∈ VF^{n₁}`, then
`∫ f = ∫ g`. -/
theorem lemma_3_2_affine (T : AffCoV S (n₁ + n₂)) (F F' : IRep S (n₁ + n₂))
    (h : ∀ x₁ : Fin n₁ → VF M, fibreIntegral T F x₁ = fibreIntegral T F' x₁) :
    integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F) = integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F') :=
  lemma_3_2_transport T.actRep T.jac T.isUnit_jac (fun Q => by rw [← T.act_mk, T.integral_act]) F F' h

end Lemma32CoV

end FourierSection3.Bdd
