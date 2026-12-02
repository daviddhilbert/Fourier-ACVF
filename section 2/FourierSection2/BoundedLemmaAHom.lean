import FourierSection2.BoundedLemmaAOne

/-!
# Lemma A for a homogeneous pair, in any positive number of variables

* `fibre_fibre`: for `X` of degree `(1 + m) + k`, the fibre of `X` at `(a₁, b)` is the fibre at `b`
  of the fibre at `a₁` of `X` read in degree `1 + (m + k)`.
* `homLemmaA_step`: Lemma A for homogeneous pairs in `m` variables, over all settings, gives it in
  `1 + m` variables (Fubini pointwise, the induction hypothesis over `S⟨a₁⟩`, and the one-variable
  case).
* `homLemmaA`: **Lemma A for a homogeneous pair in `n + 1` variables**, over any setting.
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

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **The fibre at `(a₁, b)` is the fibre at `b` of the fibre at `a₁`.** -/
theorem fibre_fibre {T T' : Set M} {m k : ℕ} (X : VFObject (M := M) T ((1 + m) + k)) (a₁ : Fin 1 → VF M)
    (b : Fin m → VF M) (h₁ : adjoinPt T a₁ ⊆ T')
    (hsub : adjoinPt T (Fin.append a₁ b) ⊆ adjoinPt T' b) :
    extObj hsub (fibreObject X (Fin.append a₁ b)) =
      fibreObject (extObj h₁ (fibreObject (permObj (finCongr (Nat.add_assoc 1 m k)) X) a₁)) b := by
  have e : ∀ y : Fin k → VF M, Fin.append a₁ (Fin.append b y) ∘ (finCongr (Nat.add_assoc 1 m k)) =
      Fin.append (Fin.append a₁ b) y := fun y => (Fin.append_assoc a₁ b y).symm
  have key : ∀ (q q' : Mixed M ((1 + m) + k) X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
      q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  refine obj_ext rfl ?_ ?_
  · rintro ⟨y, t⟩
    show (Fin.append (Fin.append a₁ b) y, t) ∈ X.carrier.carrier ↔
      (Fin.append a₁ (Fin.append b y) ∘ (finCongr (Nat.add_assoc 1 m k)), t) ∈ X.carrier.carrier
    rw [e y]
  · rintro ⟨y, t⟩ hA hB
    have hB' : (Fin.append a₁ (Fin.append b y) ∘ (finCongr (Nat.add_assoc 1 m k)), t) ∈ X.carrier.carrier := hB
    show gammaMapValue X.form ⟨(Fin.append (Fin.append a₁ b) y, t), hA⟩ =
      gammaMapValue X.form ⟨(Fin.append a₁ (Fin.append b y) ∘ (finCongr (Nat.add_assoc 1 m k)), t), hB'⟩
    exact key _ _ _ _ (Prod.ext (e y).symm rfl)

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

variable (M) in
/-- Lemma A for homogeneous pairs in `n` variables, over all settings. -/
def HomLemmaA (n : ℕ) : Prop :=
  ∀ (S : Setting M) (k : ℕ) (X Y : VFObject (M := M) (S.C.base : Set M) (n + k)),
    (∀ a : Fin n → VF M,
      Bounded.valueAt S.hc (ModelValueGroup M) X a = Bounded.valueAt S.hc (ModelValueGroup M) Y a) →
    Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) X =
      Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) Y

theorem homLemmaA_one : HomLemmaA M 1 := fun S _ X Y h => S.lemmaA_hom_one X Y h

/-- **From `m` variables to `1 + m` variables.** -/
theorem homLemmaA_step (m : ℕ) (hm : HomLemmaA M m) : HomLemmaA M (1 + m) := by
  intro S k X Y h
  rw [← Bounded.integral_assoc S.hc (ModelValueGroup M) (n := 1) (m := m) (k := k) X,
    ← Bounded.integral_assoc S.hc (ModelValueGroup M) (n := 1) (m := m) (k := k) Y,
    ← Bounded.permObj_finCongr, ← Bounded.permObj_finCongr]
  refine S.reduce.fibrewise_one (fun a => S.reduce_transfer a) _ _ (fun a₁ => ?_)
  refine hm (S.reduce.extendVF a₁) k _ _ (fun b => ?_)
  have hsub : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a₁ b) ⊆
      Bounded.adjoinPt ((S.reduce.extendVF a₁).C.base : Set M) b := by
    rintro x (hx | ⟨i, rfl⟩)
    · exact Or.inl ((S.reduce.base_le_extendVF a₁).1 hx)
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · refine Or.inl ?_
        have := S.reduce.extendVF_contains a₁ l
        simpa [vfValues, Fin.append_left] using this
      · refine Or.inr ⟨l, ?_⟩
        simp [vfValues, Fin.append_right]
  obtain ⟨N, hN⟩ := (Bounded.valueAt_eq_iff S.hc (ModelValueGroup M) X Y (Fin.append a₁ b)).mp
    (h (Fin.append a₁ b))
  have hb := congrArg (Bounded.baseChange S.hc (ModelValueGroup M) hsub) hN
  rw [map_mul, map_mul, map_pow, Bounded.baseChange_uD, Bounded.baseChange_cls, Bounded.baseChange_cls,
    Bounded.fibre_fibre X a₁ b (S.reduce.adjoinPt_subset_extendVF a₁) hsub,
    Bounded.fibre_fibre Y a₁ b (S.reduce.adjoinPt_subset_extendVF a₁) hsub] at hb
  exact (Bounded.valueAt_eq_iff (S.reduce.extendVF a₁).hc (ModelValueGroup M) _ _ b).mpr ⟨N, hb⟩

/-- **Lemma A for a homogeneous pair in `n + 1` variables.** -/
theorem homLemmaA : ∀ n : ℕ, HomLemmaA M (n + 1)
  | 0 => homLemmaA_one
  | n + 1 => by
    have h := homLemmaA_step (n + 1) (homLemmaA n)
    rwa [Nat.add_comm] at h

end FourierSection2.Setting
