import FourierSection2.BoundedFunOn
import FourierSection2.Example218Groups

/-!
# Notation 2.15 and Example 2.18 in the bounded setting: the remaining facts

* **The decomposition `KRC = T₀ ⊕ T₋₁ √u`**, in the presentation `KRC^⋄ = K μ_Γ VF^⋄[*] / (u - 1)`:
  every element of `KRC^⋄` is the sum of the image of a homogeneous element of even degree and the
  image of a homogeneous element of odd degree (`Bounded.toKRC_parity_exists`), and the two parts
  are unique (`Bounded.toKRC_parity_unique`).
* **`𝐨_{γ + η} = [η]_0 𝐨_γ`**, and the same for `𝐜_γ` and `𝐚_γ`, for `γ ∈ Γ(S)` and `η = v(a)`,
  `a ∈ VF(S)^×` (`Setting.oo_mul_value`, `Setting.cc_mul_value`, `Setting.aa_mul_value`; the group `Γ`
  is written multiplicatively in Lean).
* **The coordinates on `SL₂` in Example 2.18**: a matrix with `x ≠ 0` is determined by `(x, y, z)`, and
  one with `y ≠ 0` by `(x, y, w)`, and every such triple occurs (`SL2.chart_xyz_injective`,
  `SL2.chart_xyz_surjective`, `SL2.chart_xyw_injective`, `SL2.chart_xyw_surjective`). The Iwahori
  subgroup is `𝒰 × 𝒪 × 𝔐` in the chart `(x, y, z)` (`SL2.mem_iwahoriSL_iff_chart`), the part `K'` of `K`
  with `x ∈ 𝒰` is `𝒰 × 𝒪 × 𝒪` there (`SL2.mem_intSL_unit_iff`), and the part `K''` with `x ∈ 𝔐` is
  `𝔐 × 𝒰 × 𝒪` in the chart `(x, y, w)` (`SL2.mem_intSL_small_iff`). Over `VF`, these are the points of
  the objects `iwahoriObj`, `k1Obj`, `k2Obj` whose classes are the volumes of Example 2.18
  (`Bounded.iwahori_chart`, `Bounded.k1_chart`, `Bounded.k2_chart`).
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
open DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing
open scoped MatrixGroups

/-! ### The parity decomposition of `KRC^⋄` -/

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] {S : Set M}

theorem toKRC_uD_pow_mul (N : ℕ) (x : KD hc G S) : toKRC hc G S (uD hc G S ^ N * x) = toKRC hc G S x := by
  have hu : toKRC hc G S (uD hc G S) = 1 := dehom_u _
  rw [map_mul, map_pow, hu, one_pow, one_mul]

/-- **Every element of `KRC^⋄` is the image of an even part plus the image of an odd part.** -/
theorem toKRC_parity_exists (z : KRCD hc G S) :
    ∃ (N : ℕ) (e o : KD hc G S), IsHomogeneous hc G (2 * N) e ∧ IsHomogeneous hc G (2 * N + 1) o ∧
      z = toKRC hc G S e + toKRC hc G S o := by
  obtain ⟨x, rfl⟩ := dehom_surjective _ z
  refine AddSubgroup.closure_induction
    (p := fun x _ => ∃ (N : ℕ) (e o : KD hc G S), IsHomogeneous hc G (2 * N) e ∧
      IsHomogeneous hc G (2 * N + 1) o ∧ toKRC hc G S x = toKRC hc G S e + toKRC hc G S o)
    ?_ ?_ ?_ ?_ (mem_closure_classSet hc G x)
  · rintro _ ⟨d, U, rfl⟩
    rcases Nat.even_or_odd d with ⟨N, hN⟩ | ⟨N, hN⟩
    · subst hN
      refine ⟨N, cls hc U, 0, ?_, isHomogeneous_zero hc G _, by rw [map_zero, add_zero]⟩
      rw [two_mul]
      exact isHomogeneous_cls hc G U
    · subst hN
      exact ⟨N, 0, cls hc U, isHomogeneous_zero hc G _, isHomogeneous_cls hc G U, by rw [map_zero, zero_add]⟩
  · exact ⟨0, 0, 0, isHomogeneous_zero hc G _, isHomogeneous_zero hc G _, by simp⟩
  · rintro x y _ _ ⟨N₁, e₁, o₁, he₁, ho₁, h₁⟩ ⟨N₂, e₂, o₂, he₂, ho₂, h₂⟩
    refine ⟨N₁ + N₂, uD hc G S ^ N₂ * e₁ + uD hc G S ^ N₁ * e₂, uD hc G S ^ N₂ * o₁ + uD hc G S ^ N₁ * o₂,
      ?_, ?_, ?_⟩
    · have a₁ := he₁.uD_pow_mul hc G N₂
      have a₂ := he₂.uD_pow_mul hc G N₁
      rw [show 2 * N₂ + 2 * N₁ = 2 * (N₁ + N₂) by ring] at a₁
      rw [show 2 * N₁ + 2 * N₂ = 2 * (N₁ + N₂) by ring] at a₂
      exact a₁.add hc G a₂
    · have a₁ := ho₁.uD_pow_mul hc G N₂
      have a₂ := ho₂.uD_pow_mul hc G N₁
      rw [show 2 * N₂ + (2 * N₁ + 1) = 2 * (N₁ + N₂) + 1 by ring] at a₁
      rw [show 2 * N₁ + (2 * N₂ + 1) = 2 * (N₁ + N₂) + 1 by ring] at a₂
      exact a₁.add hc G a₂
    · rw [map_add, h₁, h₂, map_add, map_add, toKRC_uD_pow_mul, toKRC_uD_pow_mul, toKRC_uD_pow_mul,
        toKRC_uD_pow_mul]
      abel
  · rintro x _ ⟨N, e, o, he, ho, h⟩
    exact ⟨N, -e, -o, he.neg hc G, ho.neg hc G, by rw [map_neg, h, map_neg, map_neg, neg_add]⟩

/-- **The even and odd parts are unique**: `T₀ ∩ T₋₁ √u = 0` in `KRC^⋄`. -/
theorem toKRC_parity_unique {N N' : ℕ} {e e' o o' : KD hc G S} (he : IsHomogeneous hc G (2 * N) e)
    (he' : IsHomogeneous hc G (2 * N') e') (ho : IsHomogeneous hc G (2 * N + 1) o)
    (ho' : IsHomogeneous hc G (2 * N' + 1) o')
    (h : toKRC hc G S e + toKRC hc G S o = toKRC hc G S e' + toKRC hc G S o') :
    toKRC hc G S e = toKRC hc G S e' ∧ toKRC hc G S o = toKRC hc G S o' := by
  set E := uD hc G S ^ N' * e - uD hc G S ^ N * e' with hE
  set O := uD hc G S ^ N' * o - uD hc G S ^ N * o' with hO
  have hEh : IsHomogeneous hc G (2 * (N + N')) E := by
    have a₁ := he.uD_pow_mul hc G N'
    have a₂ := he'.uD_pow_mul hc G N
    rw [show 2 * N' + 2 * N = 2 * (N + N') by ring] at a₁
    rw [show 2 * N + 2 * N' = 2 * (N + N') by ring] at a₂
    exact a₁.sub hc G a₂
  have hOh : IsHomogeneous hc G (2 * (N + N') + 1) O := by
    have a₁ := ho.uD_pow_mul hc G N'
    have a₂ := ho'.uD_pow_mul hc G N
    rw [show 2 * N' + (2 * N + 1) = 2 * (N + N') + 1 by ring] at a₁
    rw [show 2 * N + (2 * N' + 1) = 2 * (N + N') + 1 by ring] at a₂
    exact a₁.sub hc G a₂
  have hz : toKRC hc G S (E + O) = 0 := by
    rw [hE, hO, map_add, map_sub, map_sub, toKRC_uD_pow_mul, toKRC_uD_pow_mul, toKRC_uD_pow_mul,
      toKRC_uD_pow_mul]
    linear_combination h
  obtain ⟨h1, h2⟩ := toKRC_parity hc G hEh hOh hz
  rw [hE, map_sub, toKRC_uD_pow_mul, toKRC_uD_pow_mul, sub_eq_zero] at h1
  rw [hO, map_sub, toKRC_uD_pow_mul, toKRC_uD_pow_mul, sub_eq_zero] at h2
  exact ⟨h1, h2⟩

/-! ### Transports of objects of degree `0` over the variables -/

/-- The points of a transported term, in terms of the points of the term. -/
theorem Transport.mem_push_iff {n : ℕ} (τ : Transport (M := M) S n) {k : ℕ} (X : VFObject (M := M) S (n + k))
    (y : Fin n → VF M) (z : Fin k → VF M) (t : Fin (τ.push k X).labels → RVInfinity M) :
    (Fin.append y z, t) ∈ (τ.push k X).carrier.carrier ↔
      (Fin.append (τ.pt y) z, t ∘ Fin.cast (congrArg VFObject.labels (τ.fibre k X y)).symm) ∈ X.carrier.carrier :=
  obj_eq_carrier (τ.fibre k X y) (z, t)

/-- The form of a transported term, in terms of the form of the term. -/
theorem Transport.form_push {n : ℕ} (τ : Transport (M := M) S n) {k : ℕ} (X : VFObject (M := M) S (n + k))
    (y : Fin n → VF M) (z : Fin k → VF M) (t : Fin (τ.push k X).labels → RVInfinity M)
    (h : (Fin.append y z, t) ∈ (τ.push k X).carrier.carrier)
    (h' : (Fin.append (τ.pt y) z, t ∘ Fin.cast (congrArg VFObject.labels (τ.fibre k X y)).symm) ∈ X.carrier.carrier) :
    gammaMapValue (τ.push k X).form ⟨(Fin.append y z, t), h⟩ =
      gammaMapValue X.form ⟨(Fin.append (τ.pt y) z, t ∘ Fin.cast (congrArg VFObject.labels (τ.fibre k X y)).symm), h'⟩ :=
  obj_eq_form (τ.fibre k X y) (z, t) h h'

omit [M ⊨ Axioms.ACVF] in
theorem append_elim0_eq {n : ℕ} (y : Fin n → VF M) : Fin.append y (Fin.elim0 : Fin 0 → VF M) = y := by
  rw [Fin.append_elim0]
  rfl

end FourierSection2.Bounded

/-! ### `𝐨_{γ + η} = [η]_0 𝐨_γ` -/

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

section OrderFacts

variable {α : Type*} [CommGroupWithZero α] [LinearOrder α] [IsOrderedMonoid α]

theorem le_iff_mul_le_of_ne (u z : α) {g : α} (hg : g ≠ 0) : u ≤ z ↔ u * g ≤ g * z := by
  constructor
  · intro h
    rw [mul_comm]
    exact mul_le_mul_right h g
  · intro h
    have h' := mul_le_mul_right h g⁻¹
    rwa [mul_comm u g, inv_mul_cancel_left₀ hg, inv_mul_cancel_left₀ hg] at h'

theorem lt_iff_mul_lt_of_ne (u z : α) {g : α} (hg : g ≠ 0) : u < z ↔ u * g < g * z := by
  rw [lt_iff_not_ge, lt_iff_not_ge, le_iff_mul_le_of_ne z u hg, mul_comm z g, mul_comm g u]

theorem eq_iff_mul_eq_of_ne (u z : α) {g : α} (hg : g ≠ 0) : u = z ↔ u * g = g * z := by
  rw [le_antisymm_iff, le_antisymm_iff, le_iff_mul_le_of_ne u z hg, le_iff_mul_le_of_ne z u hg, mul_comm z g,
    mul_comm g u]

end OrderFacts

variable (S : Setting M) [S.FieldGenerated]

/-- The scaling `x ↦ a x` of `VF`, as a transport over the base. -/
abbrev scaleTransport (a : VF M) (ha0 : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) :
    Bounded.Transport (M := M) (S.C.base : Set M) 1 :=
  S.unaryTransportG (0 : Fin 1) 0 a 0 (Or.inr rfl) ha0 haS S.zero_mem_base

omit [S.FieldGenerated] in
theorem scaleTransport_pt (a : VF M) (ha0 : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) (y : Fin 1 → VF M) :
    (S.scaleTransport a ha0 haS).pt y 0 = a⁻¹ * y 0 := by
  show Function.update y 0 (a⁻¹ * (y 0 - 0 * y 0)) 0 = a⁻¹ * y 0
  rw [Function.update_self, zero_mul, sub_zero]

theorem vfValue_ne_zero' {a : VF M} (ha0 : a ≠ 0) : vfValue a ≠ 0 := fun h =>
  ha0 ((vfValue_eq_infinity_iff a).mp (h.trans Values.infinity_eq_zero.symm))

/-- `v(y) = v(a) v(a⁻¹ y)`. -/
theorem vfValue_eq_mul_inv {a : VF M} (ha0 : a ≠ 0) (y : VF M) :
    vfValue y = vfValue a * vfValue (a⁻¹ * y) := by
  rw [← vfValue_mul_eq, mul_inv_cancel_left₀ ha0]

theorem form_congr {T : Set M} {n : ℕ} (X : VFObject (M := M) T n) (q q' : Mixed M n X.labels)
    (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier) (h : q = q') :
    gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
  subst h
  rfl

omit [S.FieldGenerated] in
/-- The scaling of `x ↦ a x` carries a point of `VF` with `v(a⁻¹ y) ∈ P` to the condition on `y`. -/
theorem push_scale_eq (a : VF M) (ha0 : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M))
    (X Y : VFObject (M := M) (S.C.base : Set M) 1)
    (hl : ((S.scaleTransport a ha0 haS).push 0 X).labels = Y.labels)
    (hmem : ∀ (y : Fin 1 → VF M) (t : Fin ((S.scaleTransport a ha0 haS).push 0 X).labels → RVInfinity M),
      (Fin.append ((S.scaleTransport a ha0 haS).pt y) (Fin.elim0 : Fin 0 → VF M),
          t ∘ Fin.cast (congrArg VFObject.labels ((S.scaleTransport a ha0 haS).fibre 0 X y)).symm) ∈ X.carrier.carrier ↔
        (y, t ∘ Fin.cast hl.symm) ∈ Y.carrier.carrier)
    (hX : ∀ p (h : p ∈ X.carrier.carrier), gammaMapValue X.form ⟨p, h⟩ = 1)
    (hY : ∀ p (h : p ∈ Y.carrier.carrier), gammaMapValue Y.form ⟨p, h⟩ = 1) :
    (S.scaleTransport a ha0 haS).push 0 X = Y := by
  refine Bounded.obj_ext hl (fun p => ?_) (fun p hA hB => ?_)
  · have h1 := Bounded.Transport.mem_push_iff (S.scaleTransport a ha0 haS) X p.1 Fin.elim0 p.2
    rw [Bounded.append_elim0_eq] at h1
    exact h1.trans (hmem p.1 p.2)
  · have hA' : (Fin.append p.1 (Fin.elim0 : Fin 0 → VF M), p.2) ∈
        ((S.scaleTransport a ha0 haS).push 0 X).carrier.carrier := by
      rw [Bounded.append_elim0_eq]
      exact hA
    have hX' := (Bounded.Transport.mem_push_iff (S.scaleTransport a ha0 haS) X p.1 Fin.elim0 p.2).mp hA'
    have h1 := Bounded.Transport.form_push (S.scaleTransport a ha0 haS) X p.1 Fin.elim0 p.2 hA' hX'
    rw [hY, form_congr _ p _ hA hA' (by rw [Bounded.append_elim0_eq]), h1, hX]

theorem push_openDisc (γ : S.Gam) (a : VF M) (ha0 : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) :
    (S.scaleTransport a ha0 haS).push 0 (Bounded.openDiscObject S.hc (S.named γ)) =
      Bounded.openDiscObject S.hc (S.named (γ * S.valueOf a ha0 haS)) := by
  refine S.push_scale_eq a ha0 haS _ _ rfl (fun y t => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Bounded.append_elim0_eq]
  show (γ : Gamma M).val < vfValue ((S.scaleTransport a ha0 haS).pt y 0) ↔
    ((γ : Gamma M) * finiteValue a ha0).val < vfValue (y 0)
  rw [S.scaleTransport_pt, vfValue_eq_mul_inv ha0 (y 0)]
  exact lt_iff_mul_lt_of_ne _ _ (vfValue_ne_zero' ha0)

theorem push_closedDisc (γ : S.Gam) (a : VF M) (ha0 : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) :
    (S.scaleTransport a ha0 haS).push 0 (Bounded.closedDiscObject S.hc (S.named γ)) =
      Bounded.closedDiscObject S.hc (S.named (γ * S.valueOf a ha0 haS)) := by
  refine S.push_scale_eq a ha0 haS _ _ rfl (fun y t => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Bounded.append_elim0_eq]
  show (γ : Gamma M).val ≤ vfValue ((S.scaleTransport a ha0 haS).pt y 0) ↔
    ((γ : Gamma M) * finiteValue a ha0).val ≤ vfValue (y 0)
  rw [S.scaleTransport_pt, vfValue_eq_mul_inv ha0 (y 0)]
  exact le_iff_mul_le_of_ne _ _ (vfValue_ne_zero' ha0)

theorem push_sphere (γ : S.Gam) (a : VF M) (ha0 : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) :
    (S.scaleTransport a ha0 haS).push 0 (Bounded.sphereObject S.hc (S.named γ)) =
      Bounded.sphereObject S.hc (S.named (γ * S.valueOf a ha0 haS)) := by
  refine S.push_scale_eq a ha0 haS _ _ rfl (fun y t => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Bounded.append_elim0_eq]
  show vfValue ((S.scaleTransport a ha0 haS).pt y 0) = (γ : Gamma M).val ↔
    vfValue (y 0) = ((γ : Gamma M) * finiteValue a ha0).val
  rw [S.scaleTransport_pt, vfValue_eq_mul_inv ha0 (y 0),
    eq_iff_mul_eq_of_ne (vfValue (a⁻¹ * y 0)) (γ : Gamma M).val (vfValue_ne_zero' ha0),
    mul_comm (vfValue (a⁻¹ * y 0)) (vfValue a), mul_comm (vfValue a) ((γ : Gamma M).val)]
  exact Iff.rfl

/-- **`𝐨_{γ + v(a)} = [v(a)]_0 𝐨_γ`** for `a ∈ VF(S)^×` (multiplicative notation for `Γ`). -/
theorem oo_mul_value (γ : S.Gam) (a : VF M) (ha0 : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) :
    S.oo (γ * S.valueOf a ha0 haS) = S.jj (S.valueOf a ha0 haS) * S.oo γ := by
  have h := S.unaryTransportG_integral (0 : Fin 1) 0 a 0 (Or.inr rfl) ha0 haS S.zero_mem_base 0
    (Bounded.openDiscObject S.hc (S.named γ))
  rw [show S.unaryTransportG (0 : Fin 1) 0 a 0 (Or.inr rfl) ha0 haS S.zero_mem_base = S.scaleTransport a ha0 haS
    from rfl, S.push_openDisc] at h
  exact h

/-- **`𝐜_{γ + v(a)} = [v(a)]_0 𝐜_γ`.** -/
theorem cc_mul_value (γ : S.Gam) (a : VF M) (ha0 : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) :
    S.cc (γ * S.valueOf a ha0 haS) = S.jj (S.valueOf a ha0 haS) * S.cc γ := by
  have h := S.unaryTransportG_integral (0 : Fin 1) 0 a 0 (Or.inr rfl) ha0 haS S.zero_mem_base 0
    (Bounded.closedDiscObject S.hc (S.named γ))
  rw [show S.unaryTransportG (0 : Fin 1) 0 a 0 (Or.inr rfl) ha0 haS S.zero_mem_base = S.scaleTransport a ha0 haS
    from rfl, S.push_closedDisc] at h
  exact h

/-- **`𝐚_{γ + v(a)} = [v(a)]_0 𝐚_γ`.** -/
theorem aa_mul_value (γ : S.Gam) (a : VF M) (ha0 : a ≠ 0) (haS : a.val ∈ (S.C.base : Set M)) :
    S.aa (γ * S.valueOf a ha0 haS) = S.jj (S.valueOf a ha0 haS) * S.aa γ := by
  have h := S.unaryTransportG_integral (0 : Fin 1) 0 a 0 (Or.inr rfl) ha0 haS S.zero_mem_base 0
    (Bounded.sphereObject S.hc (S.named γ))
  rw [show S.unaryTransportG (0 : Fin 1) 0 a 0 (Or.inr rfl) ha0 haS S.zero_mem_base = S.scaleTransport a ha0 haS
    from rfl, S.push_sphere] at h
  exact h

end FourierSection2.Setting

/-! ### The coordinates on `SL₂` in Example 2.18 -/

namespace FourierSection2.SL2

open Matrix

variable {K : Type*} [Field K]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- **A matrix of `SL₂` with `x ≠ 0` is determined by `(x, y, z)`**, since `w = (1 + y z) / x`. -/
theorem chart_xyz_injective {g h : SL(2, K)} (hx : g 0 0 ≠ 0) (h0 : g 0 0 = h 0 0) (h1 : g 0 1 = h 0 1)
    (h2 : g 1 0 = h 1 0) : g = h := by
  have dg := det_eq g
  have dh := det_eq h
  rw [← h0, ← h1, ← h2] at dh
  exact ext_iff'.mpr ⟨h0, h1, h2, mul_left_cancel₀ hx (by linear_combination dg - dh)⟩

/-- **Every `(x, y, z)` with `x ≠ 0` occurs.** -/
theorem chart_xyz_surjective (x y z : K) (hx : x ≠ 0) : ∃ g : SL(2, K), g 0 0 = x ∧ g 0 1 = y ∧ g 1 0 = z :=
  ⟨mk x y z ((1 + y * z) / x) (by field_simp; ring), rfl, rfl, rfl⟩

/-- **A matrix of `SL₂` with `y ≠ 0` is determined by `(x, y, w)`**, since `z = (x w - 1) / y`. -/
theorem chart_xyw_injective {g h : SL(2, K)} (hy : g 0 1 ≠ 0) (h0 : g 0 0 = h 0 0) (h1 : g 0 1 = h 0 1)
    (h3 : g 1 1 = h 1 1) : g = h := by
  have dg := det_eq g
  have dh := det_eq h
  rw [← h0, ← h1, ← h3] at dh
  exact ext_iff'.mpr ⟨h0, h1, mul_left_cancel₀ hy (by linear_combination dh - dg), h3⟩

/-- **Every `(x, y, w)` with `y ≠ 0` occurs.** -/
theorem chart_xyw_surjective (x y w : K) (hy : y ≠ 0) : ∃ g : SL(2, K), g 0 0 = x ∧ g 0 1 = y ∧ g 1 1 = w :=
  ⟨mk x y ((x * w - 1) / y) w (by field_simp; ring), rfl, rfl, rfl⟩

/-- **The Iwahori subgroup in the chart `(x, y, z)`**: `x ∈ 𝒰`, `y ∈ 𝒪`, `z ∈ 𝔐`. -/
theorem mem_iwahoriSL_iff_chart (g : SL(2, K)) :
    g ∈ iwahoriSL v ↔ v (g 0 0) = 1 ∧ v (g 0 1) ≤ 1 ∧ v (g 1 0) < 1 := by
  have hxw : g 0 0 * g 1 1 = 1 + g 0 1 * g 1 0 := by linear_combination det_eq g
  constructor
  · rintro ⟨hg, hz⟩
    refine ⟨?_, hg 0 1, hz⟩
    have h1 : v (g 0 0 * g 1 1) = 1 := by
      rw [hxw]
      exact v_one_add_eq_one v (v_mul_lt_one_right v (hg 0 1) hz)
    exact v_eq_one_of_mul v (hg 0 0) (hg 1 1) h1
  · rintro ⟨hx, hy, hz⟩
    have hw : v (g 1 1) ≤ 1 := by
      have h1 : v (g 0 0 * g 1 1) = 1 := by
        rw [hxw]
        exact v_one_add_eq_one v (v_mul_lt_one_right v hy hz)
      rw [map_mul, hx, one_mul] at h1
      exact h1.le
    refine ⟨fun i j => ?_, hz⟩
    fin_cases i <;> fin_cases j
    · exact hx.le
    · exact hy
    · exact hz.le
    · exact hw

/-- **The part `K'` of `K` with `x ∈ 𝒰`, in the chart `(x, y, z)`**: `y ∈ 𝒪`, `z ∈ 𝒪`. -/
theorem mem_intSL_unit_iff (g : SL(2, K)) (hx : v (g 0 0) = 1) :
    g ∈ intSL v ↔ v (g 0 1) ≤ 1 ∧ v (g 1 0) ≤ 1 := by
  constructor
  · intro hg
    exact ⟨hg 0 1, hg 1 0⟩
  · rintro ⟨hy, hz⟩
    have hxw : g 0 0 * g 1 1 = 1 + g 0 1 * g 1 0 := by linear_combination det_eq g
    have h1 : v (g 0 0 * g 1 1) ≤ 1 := by
      rw [hxw]
      exact v_add_le_one v (by rw [map_one]) (v_mul_le_one v hy hz)
    have hw : v (g 1 1) ≤ 1 := by
      rw [map_mul, hx, one_mul] at h1
      exact h1
    intro i j
    fin_cases i <;> fin_cases j
    · exact hx.le
    · exact hy
    · exact hz
    · exact hw

end FourierSection2.SL2

namespace FourierSection2.Bounded

open FourierSection2.Example218

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M)) (S : Set M)

theorem val_lt_one_iff' (x : VF M) : val x < 1 ↔ (1 : Gamma M).val < vfValue x := by
  have h := val_le_iff (M := M) 1 x
  rw [map_one, map_one] at h
  rw [lt_iff_not_ge, h, not_le]
  rfl

theorem val_le_one_iff' (x : VF M) : val x ≤ 1 ↔ (1 : Gamma M).val ≤ vfValue x :=
  val_le_one_iff (M := M) x

theorem val_eq_one_iff' (x : VF M) : val x = 1 ↔ vfValue x = (1 : Gamma M).val :=
  val_eq_one_iff (M := M) x

/-- **The Iwahori subgroup is the object `iwahoriObj = 𝒰 × 𝒪 × 𝔐` in the chart `(x, y, z)`.** -/
theorem iwahori_chart (g : SL(2, VF M)) (t : Fin (0 + 0 + 0) → RVInfinity M) :
    g ∈ SL2.iwahoriSL (val (M := M)) ↔ (![g 0 0, g 0 1, g 1 0], t) ∈ (iwahoriObj hc S).carrier.carrier := by
  rw [SL2.mem_iwahoriSL_iff_chart, mem_iwahoriObj, val_eq_one_iff', val_le_one_iff', val_lt_one_iff']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact and_assoc.symm

/-- **The part `K'` of `K` with `x ∈ 𝒰` is the object `k1Obj = 𝒰 × 𝒪 × 𝒪` in the chart `(x, y, z)`.** -/
theorem k1_chart (g : SL(2, VF M)) (t : Fin (0 + 0 + 0) → RVInfinity M) :
    (g ∈ SL2.intSL (val (M := M)) ∧ val (g 0 0) = 1) ↔ (![g 0 0, g 0 1, g 1 0], t) ∈ (k1Obj hc S).carrier.carrier := by
  rw [mem_k1Obj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  constructor
  · rintro ⟨hg, hx⟩
    obtain ⟨hy, hz⟩ := (SL2.mem_intSL_unit_iff val g hx).mp hg
    exact ⟨⟨(val_eq_one_iff' _).mp hx, (val_le_one_iff' _).mp hy⟩, (val_le_one_iff' _).mp hz⟩
  · rintro ⟨⟨hx, hy⟩, hz⟩
    have hx' := (val_eq_one_iff' _).mpr hx
    exact ⟨(SL2.mem_intSL_unit_iff val g hx').mpr ⟨(val_le_one_iff' _).mpr hy, (val_le_one_iff' _).mpr hz⟩, hx'⟩

/-- **The part `K''` of `K` with `x ∈ 𝔐` is the object `k2Obj = 𝔐 × 𝒰 × 𝒪` in the chart `(x, y, w)`.** -/
theorem k2_chart (g : SL(2, VF M)) (t : Fin (0 + 0 + 0) → RVInfinity M) :
    (g ∈ SL2.intSL (val (M := M)) ∧ val (g 0 0) < 1) ↔ (![g 0 0, g 0 1, g 1 1], t) ∈ (k2Obj hc S).carrier.carrier := by
  rw [mem_k2Obj]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  constructor
  · rintro ⟨hg, hx⟩
    obtain ⟨hy, hw⟩ := (SL2.mem_intSL_small_iff val g hx).mp hg
    exact ⟨⟨(val_lt_one_iff' _).mp hx, (val_eq_one_iff' _).mp hy⟩, (val_le_one_iff' _).mp hw⟩
  · rintro ⟨⟨hx, hy⟩, hw⟩
    have hx' := (val_lt_one_iff' _).mpr hx
    exact ⟨(SL2.mem_intSL_small_iff val g hx').mpr ⟨(val_eq_one_iff' _).mpr hy, (val_le_one_iff' _).mpr hw⟩, hx'⟩

end FourierSection2.Bounded
