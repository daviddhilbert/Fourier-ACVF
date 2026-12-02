import FourierSection2.BoundedUniformRadius

/-!
# The indicator of an open polydisc: values, base change, translates, affine images

* `Bounded.valueAt_polyDisc`, `Setting.polyBallFun_value`: the value of `𝟙_{𝔬(0, γ)ⁿ}` at `u` is `1` if
  `v(uᵢ) > γ` for all `i`, and `0` otherwise.
* `Setting.gamLift`, `Setting.Fun.bc_polyBallFun`: base change of the indicator to a larger setting.
* `Setting.boxInv_mul`: for `e ∈ VF(S)^×` the volume `𝐨_{v(e)}ⁿ` of the polydisc of radius `v(e)` is a unit of
  `KRC^⋄`, with inverse `(𝐣_{-v(e)} 𝐪)ⁿ`.
* `Setting.Fun.translate_polyBall_value`, `Setting.Fun.affine_polyBall_value`: the translate by `w` is the indicator
  of `w + 𝔬(0, γ)ⁿ`; the image under `u ↦ L u + w` is the indicator of `w + L 𝔬(0, γ)ⁿ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct DiamondIntegral.Section6.DiamondGrothendieck
open DiamondIntegral.Section7.DiamondRing
open scoped Matrix

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M)) {S : Set M} {γ : Gamma M} (hγ : GammaNamed S γ)

/-- The open polydisc has no labels. -/
theorem polyDisc_labels : ∀ n : ℕ, (polyDiscObject hc hγ n).labels = 0
  | 0 => rfl
  | n + 1 => polyDisc_labels n

/-- The form of the open polydisc is `1`. -/
theorem polyDisc_form : ∀ (n : ℕ) (p : Mixed M n (polyDiscObject hc hγ n).labels)
    (hp : p ∈ (polyDiscObject hc hγ n).carrier.carrier),
    gammaMapValue (polyDiscObject hc hγ n).form ⟨p, hp⟩ = 1
  | 0, _, _ => rfl
  | n + 1, p, hp => by
    obtain ⟨x, t⟩ := p
    show gammaMapValue (productForm hc (polyDiscObject hc hγ n) (openDiscObject hc hγ)) ⟨(x, t), hp⟩ = 1
    rw [productForm_value, polyDisc_form n]
    exact mul_one 1

theorem fibre_polyDisc_mem (n : ℕ) (u : Fin n → VF M) (hu : ∀ i, γ.val < vfValue (u i)) :
    fibreObject (n := n) (k := 0) (polyDiscObject hc hγ n) u = pointObject hc (adjoinPt S u) := by
  refine obj_ext (polyDisc_labels hc hγ n) (fun p => ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩) (fun p hA hB => ?_)
  · have e : (@Fin.append n 0 (VF M) u p.1) = u := funext fun i => Fin.append_left u p.1 i
    have h := (mem_polyDiscObject hc hγ n u p.2).mpr hu
    rw [← e] at h
    exact h
  · exact polyDisc_form hc hγ n _ _

theorem fibre_polyDisc_not_mem (n : ℕ) (u : Fin n → VF M) (hu : ¬ ∀ i, γ.val < vfValue (u i)) :
    (fibreObject (n := n) (k := 0) (polyDiscObject hc hγ n) u).carrier.carrier = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => hu ?_
  have h : ((@Fin.append n 0 (VF M) u p.1, p.2) : Mixed M n (polyDiscObject hc hγ n).labels) ∈
      (polyDiscObject hc hγ n).carrier.carrier := hp
  have e : (@Fin.append n 0 (VF M) u p.1) = u := funext fun i => Fin.append_left u p.1 i
  rw [e] at h
  exact (mem_polyDiscObject hc hγ n u p.2).mp h

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- **The value of the open polydisc at `u`** is `1` if `u` lies in it and `0` otherwise. -/
theorem valueAt_polyDisc (n : ℕ) (u : Fin n → VF M) :
    valueAt hc G (n := n) (k := 0) (polyDiscObject hc hγ n) u = if ∀ i, γ.val < vfValue (u i) then 1 else 0 := by
  split_ifs with hu
  · show toKRC hc G _ (cls hc (fibreObject (n := n) (k := 0) (polyDiscObject hc hγ n) u)) = 1
    rw [fibre_polyDisc_mem hc hγ n u hu,
      show (cls hc (pointObject hc (adjoinPt S u)) : KD hc G _) = 1 from ringClass_one G hc _, map_one]
  · exact valueAt_eq_zero_of_empty hc G _ u (fibre_polyDisc_not_mem hc hγ n u hu)

end FourierSection2.Bounded

namespace FourierSection2.Setting

open Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

section Values

variable {S : Setting M} [S.FieldGenerated] {n : ℕ}

/-- **The value of `𝟙_{𝔬(0, γ)ⁿ}` at `u`.** -/
theorem polyBallFun_value (γ : S.Gam) (u : Fin n → VF M) :
    Fun.value S (S.polyBallFun γ n) u = if ∀ i, (γ : Gamma M).val < vfValue (u i) then 1 else 0 := by
  show ([valueAt S.hc (ModelValueGroup M) (n := n) (k := 0) (polyDiscObject S.hc (S.named γ) n) u].sum -
      ([] : List (Bounded.KRCD S.hc (ModelValueGroup M) _)).sum) = _
  rw [List.sum_singleton, List.sum_nil, sub_zero, valueAt_polyDisc]

end Values

/-- An element of `Γ(S)` as an element of `Γ(T)`, for a setting `T` whose base contains the base of `S`. -/
def gamLift {S T : Setting M} [S.FieldGenerated] (h : (S.C.base : Set M) ⊆ (T.C.base : Set M)) (γ : S.Gam) : T.Gam :=
  ⟨(γ : Gamma M), T.gam_of_named ((S.named γ).mono h)⟩

@[simp] theorem gamLift_coe {S T : Setting M} [S.FieldGenerated] (h : (S.C.base : Set M) ⊆ (T.C.base : Set M))
    (γ : S.Gam) : ((gamLift h γ : T.Gam) : Gamma M) = (γ : Gamma M) := rfl

/-- **Base change of the indicator of a polydisc.** -/
theorem Fun.bc_polyBallFun {S T : Setting M} [S.FieldGenerated] [T.FieldGenerated]
    (h : (S.C.base : Set M) ⊆ (T.C.base : Set M)) (γ : S.Gam) (n : ℕ) :
    Fun.bc h (S.polyBallFun γ n) = T.polyBallFun (gamLift h γ) n := by
  apply Fun.ext
  intro u
  rw [Fun.bc_value, polyBallFun_value]
  by_cases hu : ∀ i, (γ : Gamma M).val < vfValue (u i)
  · rw [if_pos hu, map_one]
    exact ((polyBallFun_value (gamLift h γ) u).trans (if_pos hu)).symm
  · rw [if_neg hu, map_zero]
    exact ((polyBallFun_value (gamLift h γ) u).trans (if_neg hu)).symm

/-- **The volume of a polydisc under base change.** -/
theorem baseChange_oo_pow {S T : Setting M} [S.FieldGenerated] [T.FieldGenerated]
    (h : (S.C.base : Set M) ⊆ (T.C.base : Set M)) (γ : S.Gam) (n : ℕ) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) h (S.oo γ ^ n) = T.oo (gamLift h γ) ^ n := by
  rw [← S.integral_polyBallFun γ n, ← Fun.integral_bc h, Fun.bc_polyBallFun, T.integral_polyBallFun]

section Units

variable (S : Setting M) [S.FieldGenerated]

/-- **`𝐨_{v(e)} = 𝐣_{v(e)} 𝐪⁻¹`** for `e ∈ VF(S)^×`. -/
theorem oo_valueOf (e : VF M) (he0 : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M)) :
    S.oo (S.valueOf e he0 heS) = S.jj (S.valueOf e he0 heS) * S.qqInv := by
  have h := S.oo_mul_value 1 e he0 heS
  rw [one_mul, S.oo_one] at h
  exact h

/-- The inverse of the volume of the polydisc of radius `v(e)`. -/
def boxInv (e : VF M) (he0 : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M)) (n : ℕ) : S.KRCDiamond :=
  (S.jj (S.valueOf e he0 heS)⁻¹ * S.qq) ^ n

/-- **The volume `𝐨_{v(e)}ⁿ` of a polydisc is a unit** of `KRC^⋄`. -/
theorem boxInv_mul (e : VF M) (he0 : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M)) (n : ℕ) :
    S.boxInv e he0 heS n * S.oo (S.valueOf e he0 heS) ^ n = 1 := by
  have h1 : S.jj (S.valueOf e he0 heS)⁻¹ * S.qq * (S.jj (S.valueOf e he0 heS) * S.qqInv) = 1 := by
    calc S.jj (S.valueOf e he0 heS)⁻¹ * S.qq * (S.jj (S.valueOf e he0 heS) * S.qqInv)
        = (S.jj (S.valueOf e he0 heS) * S.jj (S.valueOf e he0 heS)⁻¹) * (S.qq * S.qqInv) := by ring
      _ = 1 := by rw [S.jj_mul_inv, S.qq_mul_qqInv, one_mul]
  rw [boxInv, ← mul_pow, S.oo_valueOf, h1, one_pow]

end Units

section Push

variable {S : Setting M} {n : ℕ}

/-- The value of a transported function at `y`, when the value of the function at the preimage is `1` or `0`. -/
theorem push_value_ite (τ : Bounded.Transport (M := M) (S.C.base : Set M) n) (f : S.Fun n) (y : Fin n → VF M)
    (c : Prop) [Decidable c] (h : Fun.value S f (τ.pt y) = if c then 1 else 0) :
    Fun.value S (Bounded.Fn.push S.hc (ModelValueGroup M) τ f) y = if c then 1 else 0 := by
  apply Bounded.baseChangeKRC_injective_of_definable (τ.params y) (ModelValueGroup M) S.hc
    (Bounded.subset_pairBase_left _ y (τ.pt y))
  have hp := Bounded.Fn.push_value S.hc (ModelValueGroup M) τ f y
  refine hp.trans ?_
  have h' : Bounded.Fn.value S.hc (ModelValueGroup M) f (τ.pt y) = if c then 1 else 0 := h
  rw [h']
  split_ifs
  · rw [map_one, map_one]
  · rw [map_zero, map_zero]

variable [S.FieldGenerated]

/-- **The translate of the indicator of a polydisc** is the indicator of the translated polydisc. -/
theorem Fun.translate_polyBall_value (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (γ : S.Gam)
    (y : Fin n → VF M) :
    Fun.value S (Fun.translate S w hw (S.polyBallFun γ n)) y =
      if ∀ i, (γ : Gamma M).val < vfValue (y i - w i) then 1 else 0 :=
  push_value_ite (S.translation w hw) (S.polyBallFun γ n) y _ (polyBallFun_value γ (y - w))

/-- **The affine image of the indicator of a polydisc** is the indicator of the image `w + L 𝔬(0, γ)ⁿ`. -/
theorem Fun.affine_polyBall_value (L : Matrix (Fin n) (Fin n) (VF M)) (hL : ∀ a b, (L a b).val ∈ (S.C.base : Set M))
    (hdet : L.det ≠ 0) (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (γ : S.Gam)
    (x : Fin n → VF M) :
    Fun.value S (Fun.affine S L hL hdet w hw (S.polyBallFun γ n)) x =
      if ∃ u : Fin n → VF M, (∀ i, (γ : Gamma M).val < vfValue (u i)) ∧ L *ᵥ u + w = x then 1 else 0 := by
  have hpt := S.affineTransport_pt L hL hdet w hw x
  have hiff : (∀ i, (γ : Gamma M).val < vfValue ((S.affineTransport L hL hdet w hw).pt x i)) ↔
      ∃ u : Fin n → VF M, (∀ i, (γ : Gamma M).val < vfValue (u i)) ∧ L *ᵥ u + w = x := by
    constructor
    · intro h
      exact ⟨_, h, hpt⟩
    · rintro ⟨u, hu, hux⟩
      have hinj : Function.Injective L.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hdet))
      have e : (S.affineTransport L hL hdet w hw).pt x = u := hinj (add_right_cancel (hpt.trans hux.symm))
      rw [e]
      exact hu
  have h := push_value_ite (S.affineTransport L hL hdet w hw) (S.polyBallFun γ n) x _
    (polyBallFun_value γ ((S.affineTransport L hL hdet w hw).pt x))
  refine (show Fun.value S (Fun.affine S L hL hdet w hw (S.polyBallFun γ n)) x = _ from h).trans ?_
  by_cases hx : ∃ u : Fin n → VF M, (∀ i, (γ : Gamma M).val < vfValue (u i)) ∧ L *ᵥ u + w = x
  · rw [if_pos hx, if_pos (hiff.mpr hx)]
  · rw [if_neg hx, if_neg (fun h' => hx (hiff.mp h'))]

end Push

end FourierSection2.Setting
