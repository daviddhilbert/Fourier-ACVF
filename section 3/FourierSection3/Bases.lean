import FourierSection3.BaseChangeFn

/-!
# Calculus of base changes

The base change `krcExt h : KRC_S → KRC_T` depends only on `S` and `T` (`S ≤ T` is a
proposition). This file proves that base changes compose (`krcExt_comp`), that the identity is a
base change (`krcExt_refl`), and that the transport `castKRC` along an equality of settings is a
base change (`castKRC_eq_krcExt`). With these, two values at different points are compared by
mapping both to a common base, and every route gives the same element.

It also collects inclusions of the bases `S⟨x⟩` (`le_extendVF_of_le`) and closure of `S⟨x⟩` under
the field operations of `VF`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Composition of base changes -/

theorem classExt_comp {S T U : Setting M} (h₁ : S.Le T) (h₂ : T.Le U) :
    ∀ (d : ℕ) (a : S.RVClasses d), classExt h₂ d (classExt h₁ d a) = classExt (Le.trans' h₁ h₂) d a
  | 0, a => by
    induction a using Quotient.inductionOn with
    | h W => rfl
  | _+1, a => by
    induction a using Quotient.inductionOn with
    | h W => rfl

/-- **Base changes compose.** -/
theorem krcExt_comp {S T U : Setting M} (h₁ : S.Le T) (h₂ : T.Le U) (x : S.KRC) :
    krcExt h₂ (krcExt h₁ x) = krcExt (Le.trans' h₁ h₂) x := by
  have hR : RingHom.eqLocus ((krcExt h₂).comp (krcExt h₁)) (krcExt (Le.trans' h₁ h₂)) = ⊤ := by
    apply S.subring_eq_top
    intro p a
    show krcExt h₂ (krcExt h₁ (S.krcOf (p+1) a)) = krcExt (Le.trans' h₁ h₂) (S.krcOf (p+1) a)
    rw [krcExt_krcOf, krcExt_krcOf, krcExt_krcOf, classExt_comp]
  have hx : x ∈ RingHom.eqLocus ((krcExt h₂).comp (krcExt h₁)) (krcExt (Le.trans' h₁ h₂)) :=
    hR ▸ Subring.mem_top x
  exact hx

theorem classExt_refl (S : Setting M) :
    ∀ (d : ℕ) (a : S.RVClasses d), classExt (Le.refl' S) d a = a
  | 0, a => by
    induction a using Quotient.inductionOn with
    | h W => rfl
  | _+1, a => by
    induction a using Quotient.inductionOn with
    | h W => rfl

/-- **The base change along `S ≤ S` is the identity.** -/
theorem krcExt_refl (S : Setting M) (h : S.Le S) (x : S.KRC) : krcExt h x = x := by
  have hR : RingHom.eqLocus (krcExt h) (RingHom.id S.KRC) = ⊤ := by
    apply S.subring_eq_top
    intro p a
    show krcExt h (S.krcOf (p+1) a) = S.krcOf (p+1) a
    rw [krcExt_krcOf, classExt_refl]
  have hx : x ∈ RingHom.eqLocus (krcExt h) (RingHom.id S.KRC) := hR ▸ Subring.mem_top x
  exact hx

theorem le_of_eq' {S T : Setting M} (e : S = T) : S.Le T := e ▸ Le.refl' S

/-- **The transport along an equality of settings is a base change.** -/
theorem castKRC_eq_krcExt {S T : Setting M} (e : S = T) (x : S.KRC) :
    castKRC e x = krcExt (le_of_eq' e) x := by
  subst e
  exact (krcExt_refl S _ x).symm

/-- Two routes of base change agree. -/
theorem krcExt_congr {S T U V W : Setting M} (h₁ : S.Le T) (h₂ : T.Le W) (h₃ : S.Le U) (h₄ : U.Le W)
    (x : S.KRC) : krcExt h₂ (krcExt h₁ x) = krcExt h₄ (krcExt h₃ x) := by
  rw [krcExt_comp, krcExt_comp]

/-! ### Inclusions of bases -/

/-- `T⟨y⟩ ≤ U` if `T ≤ U` and the coordinates of `y` lie in `U`. -/
theorem le_extendVF_of_le {T U : Setting M} (h : T.Le U) {q : ℕ} (y : Fin q → VFType (M := M))
    (hy : ∀ i, (y i).val ∈ U.base.real) : (T.extendVF y).Le U := by
  have hmono := closureBase_mono (B := ⟨T.base.real ∪ Set.range (fun j => (y j).val), T.base.gamma ∪ ∅⟩)
    (C := U.base)
    (Set.union_subset h.real (by rintro z ⟨i, rfl⟩; exact hy i))
    (Set.union_subset h.gamma (Set.empty_subset _))
  rw [U.closureBase_base] at hmono
  exact le_of_subset hmono.1 hmono.2

theorem extendVF_mem {T : Setting M} {q : ℕ} (y : Fin q → VFType (M := M)) (i : Fin q) :
    (y i).val ∈ (T.extendVF y).base.real :=
  T.extendVF_contains y i

theorem mem_of_le {T U : Setting M} (h : T.Le U) {z : M} (hz : z ∈ T.base.real) : z ∈ U.base.real :=
  h.real hz

/-- `S⟨x⟩` is closed under addition in `VF`. -/
theorem add_mem_base (T : Setting M) {x y : VFType (M := M)} (hx : x.val ∈ T.base.real)
    (hy : y.val ∈ T.base.real) : (x + y).val ∈ T.base.real := by
  have hcl : (closureBase T.base).real = T.base.real := by rw [T.closureBase_base]
  rw [← hcl] at hx hy ⊢
  exact closureBase_real_fun_mem T.hc T.base Fn.vfAdd ![x.val, y.val]
    (by intro i; fin_cases i; exacts [hx, hy])

/-- `S⟨x⟩` is closed under negation in `VF`. -/
theorem neg_mem_base (T : Setting M) {x : VFType (M := M)} (hx : x.val ∈ T.base.real) :
    (-x).val ∈ T.base.real := by
  have hcl : (closureBase T.base).real = T.base.real := by rw [T.closureBase_base]
  rw [← hcl] at hx ⊢
  exact closureBase_real_fun_mem T.hc T.base Fn.vfNeg ![x.val] (by intro i; fin_cases i; exact hx)

/-- `S⟨x⟩` is closed under multiplication in `VF`. -/
theorem mul_mem_base (T : Setting M) {x y : VFType (M := M)} (hx : x.val ∈ T.base.real)
    (hy : y.val ∈ T.base.real) : (x * y).val ∈ T.base.real := by
  have hcl : (closureBase T.base).real = T.base.real := by rw [T.closureBase_base]
  rw [← hcl] at hx hy ⊢
  exact closureBase_real_fun_mem T.hc T.base Fn.vfMul ![x.val, y.val]
    (by intro i; fin_cases i; exacts [hx, hy])

end FourierSection3
