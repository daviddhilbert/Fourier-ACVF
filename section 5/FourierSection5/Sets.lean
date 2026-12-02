import FourierSection5.RegularKernel

/-!
# Definable sets and ball volumes used in Section 5

* `krcExt_oBall`, `krcExt_cBall`: base change of `𝐨_γ`, `𝐜_γ`.
* `VFSet.pre θ D`: the preimage of a definable set under a VF point map; `VFSet.inter`.
* `avgConst`: the data of the averaging formula (Lemma 3.15) for a definable `A` and a constant radius
  `γ'` with `𝔬(x, γ') ⊆ A` for `x ∈ A`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (PresentedSet pointSpace GammaSetDefinable gammaLogicInput)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3 FourierSection4

namespace FourierSection5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem krcExt_oBall {S T : Setting M} (h : S.Le T) {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) :
    krcExt h (S.oBall hγ) = T.oBall (h.gamma hγ) := by
  rw [oBall, oBall, krcExt_krcOf, classExt_rvClass]
  rfl

theorem krcExt_aBall {S T : Setting M} (h : S.Le T) {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) :
    krcExt h (S.aBall hγ) = T.aBall (h.gamma hγ) := by
  rw [aBall, aBall, krcExt_krcOf, classExt_rvClass]
  rfl

theorem krcExt_cBall {S T : Setting M} (h : S.Le T) {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) :
    krcExt h (S.cBall hγ) = T.cBall (h.gamma hγ) := by
  rw [cBall, cBall, map_add, krcExt_oBall, krcExt_aBall]

/-- **`𝐨_γ 𝐜_{-γ} = 1`** (Section 3's `ballProductHyp`). -/
theorem oBall_mul_cBall (T : Setting M) {γ : Values.Gamma (M := M)} (hγ : γ ∈ T.base.gamma) :
    T.oBall hγ * T.cBall (T.gamma_inv_mem hγ) = 1 :=
  ballProductHyp T γ hγ (T.gamma_inv_mem hγ)

variable {S : Setting M}

/-- **The preimage of a definable set under a VF point map.** -/
def VFSet.pre {k n : ℕ} (θ : S.VFPointMap k n) (D : VFSet S n) : VFSet S k where
  carrier := {z | θ.toFun z ∈ D.carrier}
  gamma := by
    have h := (gammaLogicInput S.base).preimage_real (θ.map 0) D.gamma
    convert h using 1
    ext p
    constructor
    · intro hp
      refine ⟨⟨p, Set.mem_univ _⟩, rfl, ?_⟩
      show ((θ.map 0) ⟨p, Set.mem_univ _⟩).val.1 ∈ D.carrier
      rw [θ.map_val]
      exact hp
    · rintro ⟨q, rfl, hq⟩
      change ((θ.map 0) q).val.1 ∈ D.carrier at hq
      rw [θ.map_val] at hq
      exact hq

theorem VFSet.mem_pre {k n : ℕ} (θ : S.VFPointMap k n) (D : VFSet S n) (z : Fin (k+1) → VFType (M := M)) :
    z ∈ (VFSet.pre θ D).carrier ↔ θ.toFun z ∈ D.carrier := Iff.rfl

/-- **The intersection of two definable sets.** -/
def VFSet.inter {n : ℕ} (D D' : VFSet S n) : VFSet S n where
  carrier := D.carrier ∩ D'.carrier
  gamma := by
    have h := (gammaLogicInput S.base).inter D.gamma D'.gamma
    convert h using 1
    ext p
    exact Iff.rfl

theorem VFSet.mem_inter {n : ℕ} (D D' : VFSet S n) (z : Fin (n+1) → VFType (M := M)) :
    z ∈ (VFSet.inter D D').carrier ↔ z ∈ D.carrier ∧ z ∈ D'.carrier := Iff.rfl

/-! ### The averaging data for a constant radius -/

variable {m : ℕ}

/-- The indices of `x` in `(z, y, x)`. -/
def xIdx (m : ℕ) : Fin (m+1) → Fin (avgK m + 1) := fun i => ⟨2 * (m+1) + i.val, by simp only [avgK, avgJ]; omega⟩
/-- The indices of `z` in `(z, y, x)`. -/
def zIdx (m : ℕ) : Fin (m+1) → Fin (avgK m + 1) := fun i => ⟨i.val, by simp only [avgK, avgJ]; omega⟩

/-- The terms of `(z, y, x) ↦ y - x`. -/
def yxTm (m : ℕ) : Fin (m+1) → PTm M (avgK m + 1) := fun i =>
  PTm.sub (PTm.proj ⟨m + 1 + i.val, by simp only [avgK, avgJ]; omega⟩)
    (PTm.proj ⟨2 * (m+1) + i.val, by simp only [avgK, avgJ]; omega⟩)

variable (S) in
/-- **`W = {(z, y, x) : x ∈ A, z ∈ 𝔠(0, -γ'), y ∈ 𝔬(x, γ')}`.** -/
def wConst (A : VFSet S m) (γ' : Values.Gamma (M := M)) (hγ' : γ' ∈ S.base.gamma) : VFSet S (avgK m) :=
  VFSet.inter (VFSet.pre (selPointMap S (xIdx m)) A)
    (VFSet.inter (VFSet.pre (selPointMap S (zIdx m))
        (polydiscG S (fun _ => 0) (fun _ => zero_mem_base S) (fun _ => γ'⁻¹) (fun _ => S.gamma_inv_mem hγ')
          (fun _ => false)))
      (VFSet.pre (ptmPointMap S (yxTm m) (fun _ => ⟨trivial, trivial⟩))
        (polydisc S (fun _ => 0) (fun _ => zero_mem_base S) (fun _ => γ') (fun _ => hγ'))))

variable (S) in
/-- **The data of the averaging formula for `A` and the constant radius `γ'`**, when `𝔬(x, γ') ⊆ A` for
`x ∈ A`. -/
def avgConst (A : VFSet S m) (γ' : Values.Gamma (M := M)) (hγ' : γ' ∈ S.base.gamma)
    (hsub : ∀ x ∈ A.carrier, ∀ y, (∀ i, γ'.val < vval (y i - x i)) → y ∈ A.carrier) : AvgData S m where
  A := A
  p := fun _ => γ'
  hp x := (S.le_extendVF x).gamma hγ'
  hp' x := (S.le_extendVF x).gamma (S.gamma_inv_mem hγ')
  part _ _ _ _ _ := rfl
  sub := hsub
  W := wConst S A γ' hγ'
  memW u := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun i => ?_, fun i => ?_⟩
      · have := (mem_discVF false (S.gamma_inv_mem hγ') _).mp (h2 i)
        change γ'⁻¹.val ≤ vval (u (zIdx m i) - 0) at this
        rw [sub_zero] at this
        exact this
      · have := h3 i
        rw [sub_zero] at this
        exact this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun i => ?_, fun i => ?_⟩
      · refine (mem_discVF false (S.gamma_inv_mem hγ') _).mpr ?_
        show γ'⁻¹.val ≤ vval (u (zIdx m i) - 0)
        rw [sub_zero]
        exact h2 i
      · show γ'.val < vval ((yxTm m i).eval u - 0)
        rw [sub_zero]
        exact h3 i

end FourierSection5
