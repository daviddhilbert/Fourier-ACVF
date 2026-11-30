import FourierSection3.ProductFubini

/-!
# Open polydiscs as definable sets

`polydisc S a γ = 𝔬(a, γ) = {x ∈ VF^{m+1} : v(xᵢ - aᵢ) > γᵢ for all i}` for a centre `a` and radii
`γᵢ ∈ Γ(S)` definable over the base: the intersection of the preimages of the balls
`{v(y) > γᵢ}` under the maps `x ↦ xᵢ - aᵢ`. Its volume is `vol(𝔟) = ∫ 𝟙_𝔟` (`polydiscVol`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput PresentedSet pointSpace)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem gamma_univ (B : Base (M := M)) {n m : ℕ} : GammaSetDefinable B (Set.univ : Set (Point (M := M) n m)) := by
  have h := (gammaLogicInput B).real_set _
    (SpecialTransformations.Section5.setDefinable
      (PresentedSet.univ (pointSpace (M := M) n m) B.real))
  convert h using 1
  ext p
  exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩

theorem gamma_forall_fin (B : Base (M := M)) {n m : ℕ} : ∀ (r : ℕ) (A : Fin r → Set (Point (M := M) n m)),
    (∀ i, GammaSetDefinable B (A i)) → GammaSetDefinable B {p | ∀ i, p ∈ A i}
  | 0, A, _ => by
    convert gamma_univ B (n := n) (m := m) using 1
    ext p; simp
  | r+1, A, hA => by
    have h := (gammaLogicInput B).inter (hA 0) (gamma_forall_fin B r (fun i => A i.succ) (fun i => hA i.succ))
    convert h using 1
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Fin.forall_fin_succ]

variable (S : Setting M)

/-- `x ↦ xᵢ - aᵢ` from `VF^{m+1}` to `VF`, a real-definable map. -/
def polyMap {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real) (i : Fin (m+1)) :
    SpecialTransformations.Section5.Map
      (PresentedSet.univ (pointSpace (M := M) (m+1) 0) S.base.real)
      (PresentedSet.univ (pointSpace (M := M) 1 0) S.base.real) :=
  SpecialTransformations.Section5.Map.comp
    (affPointMap false (fun _ : Fin 1 => a i) S.base.real (fun _ => ha i))
    (mixedCoordinatePointMap (fun _ : Fin 1 => i) (id : Fin 0 → Fin 0) S.base.real)

theorem polyMap_value {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (i : Fin (m+1)) (q) :
    (polyMap S a ha i q).val.1 0 = (show VFType (M := M) from q.val.1 i) - a i := rfl

/-- **The open polydisc `𝔬(a, γ)`** with centre `a` and radii `γᵢ`, definable over the base. -/
def polydisc {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (γ : Fin (m+1) → Values.Gamma (M := M)) (hγ : ∀ i, γ i ∈ S.base.gamma) : VFSet S m where
  carrier := {x | ∀ i, (γ i).val < vval (x i - a i)}
  gamma := by
    have h := gamma_forall_fin S.base (m+1)
      (fun i => {p : Point (M := M) (m+1) 0 | ∃ q : PresentedSet.univ (pointSpace (M := M) (m+1) 0) S.base.real,
        q.val = p ∧ (polyMap S a ha i q).val ∈ {p' : Point (M := M) 1 0 | p'.1 ∈ (ballVF S (γ i) (hγ i)).carrier}})
      (fun i => (gammaLogicInput S.base).preimage_real (polyMap S a ha i) (ballVF S (γ i) (hγ i)).gamma)
    convert h using 1
    ext p
    constructor
    · intro hp i
      exact ⟨⟨p, Set.mem_univ _⟩, rfl, hp i⟩
    · intro hp i
      obtain ⟨q, rfl, hq⟩ := hp i
      exact hq

theorem mem_polydisc {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (γ : Fin (m+1) → Values.Gamma (M := M)) (hγ : ∀ i, γ i ∈ S.base.gamma) (x : Fin (m+1) → VFType (M := M)) :
    x ∈ (polydisc S a ha γ hγ).carrier ↔ ∀ i, (γ i).val < vval (x i - a i) := Iff.rfl

/-- **`vol(𝔬(a, γ)) = ∫ 𝟙_{𝔬(a,γ)}`.** -/
def polydiscVol {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (γ : Fin (m+1) → Values.Gamma (M := M)) (hγ : ∀ i, γ i ∈ S.base.gamma) : S.KRC :=
  (indicator S (polydisc S a ha γ hγ)).integral

/-- `𝔐 = {v(x) > 0}` as a definable subset of `VF`. -/
def mmVF : VFSet S 0 := ballVF S 1 S.gamma_one_mem

theorem mem_mmVF (x : Fin 1 → VFType (M := M)) : x ∈ (mmVF S).carrier ↔ x 0 ∈ MMset := Iff.rfl

end FourierSection3
