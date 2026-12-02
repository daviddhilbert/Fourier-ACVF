import FourierSection2.BoundedFubini
import FourierSection2.BoundedTranslations

/-!
# Change of variables for functions

A **transport** (`Transport S n`) is an operation `push` on the terms of representatives on `VFⁿ`
together with a map `pt` of `VFⁿ` such that `pt y` is definable over `S ∪ {y}` and the fibre of
`push X` at `y` is the fibre of `X` at `pt y` (as objects over `S ∪ {y} ∪ {pt y}`).

* `Rep.push_equivalent`: the transport of a representative depends only on its values, so the
  transport is defined on functions (`Fn.push`), with `Fn.push_value`: the value of the transported
  function at `y` is the value of the function at `pt y`.
* `Rep.integral_push`: if the integral of every term is multiplied by `J`, so is the integral of
  every representative.
* `translation w`: the transport by the translation `x ↦ x + w`, for `w` with coordinates in `S`;
  `integral_translation`: it does not change the integral of a term.
* Over the base of a setting: `Setting.Fun.translate w f`, the function `y ↦ f(y - w)`, with
  `Setting.Fun.translate_value` and
  **`Setting.Fun.integral_translate : ∫ f(y - w) dy = ∫ f`**.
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

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Transports -/

/-- The base `S ∪ {y} ∪ {x}`. -/
def pairBase (S : Set M) {n : ℕ} (y x : Fin n → VF M) : Set M := adjoinPt S y ∪ adjoinPt S x

theorem subset_pairBase_left (S : Set M) {n : ℕ} (y x : Fin n → VF M) : adjoinPt S y ⊆ pairBase S y x :=
  Set.subset_union_left

theorem subset_pairBase_right (S : Set M) {n : ℕ} (y x : Fin n → VF M) : adjoinPt S x ⊆ pairBase S y x :=
  Set.subset_union_right

/-- **A transport** of the terms of representatives on `VFⁿ` along a map of `VFⁿ`. -/
structure Transport (S : Set M) (n : ℕ) where
  /-- The operation on terms. -/
  push : ∀ k : ℕ, VFObject (M := M) S (n + k) → VFObject (M := M) S (n + k)
  /-- The map of `VFⁿ`: the fibre of `push X` at `y` is the fibre of `X` at `pt y`. -/
  pt : (Fin n → VF M) → (Fin n → VF M)
  definable : ∀ (y : Fin n → VF M), ∀ c ∈ adjoinPt S (pt y), (adjoinPt S y).Definable₁ LRV {c}
  fibre : ∀ (k : ℕ) (X : VFObject (M := M) S (n + k)) (y : Fin n → VF M),
    extObj (subset_pairBase_left S y (pt y)) (fibreObject (push k X) y) =
      extObj (subset_pairBase_right S y (pt y)) (fibreObject X (pt y))

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n : ℕ} (τ : Transport (M := M) S n)

theorem Transport.params (y : Fin n → VF M) :
    ∀ b ∈ pairBase S y (τ.pt y), (adjoinPt S y).Definable₁ LRV {b} := by
  rintro b (hb | hb)
  · exact definable₁_of_mem hb
  · exact τ.definable y b hb

/-- The transport of a term. -/
def HomRep.push (X : HomRep (M := M) S n) : HomRep (M := M) S n := ⟨X.1, τ.push X.1 X.2⟩

/-- The transport of a representative. -/
def Rep.push (R : Rep (M := M) S n) : Rep (M := M) S n :=
  ⟨R.pos.map (HomRep.push τ), R.neg.map (HomRep.push τ)⟩

theorem HomRep.value_push (X : HomRep (M := M) S n) (y : Fin n → VF M) :
    baseChangeKRC hc G (subset_pairBase_left S y (τ.pt y)) (valueAt hc G (HomRep.push τ X).2 y) =
      baseChangeKRC hc G (subset_pairBase_right S y (τ.pt y)) (valueAt hc G X.2 (τ.pt y)) := by
  show toKRC hc G _ (baseChange hc G (subset_pairBase_left S y (τ.pt y))
      (cls hc (fibreObject (τ.push X.1 X.2) y))) =
    toKRC hc G _ (baseChange hc G (subset_pairBase_right S y (τ.pt y)) (cls hc (fibreObject X.2 (τ.pt y))))
  rw [baseChange_cls, baseChange_cls, τ.fibre]

/-- **The value of the transported representative at `y` is the value at `pt y`.** -/
theorem Rep.value_push (R : Rep (M := M) S n) (y : Fin n → VF M) :
    baseChangeKRC hc G (subset_pairBase_left S y (τ.pt y)) ((Rep.push τ R).value hc G y) =
      baseChangeKRC hc G (subset_pairBase_right S y (τ.pt y)) (R.value hc G (τ.pt y)) := by
  have e : ∀ L : List (HomRep (M := M) S n),
      baseChangeKRC hc G (subset_pairBase_left S y (τ.pt y))
          ((L.map (HomRep.push τ)).map fun X => valueAt hc G X.2 y).sum =
        baseChangeKRC hc G (subset_pairBase_right S y (τ.pt y))
          (L.map fun X => valueAt hc G X.2 (τ.pt y)).sum := by
    intro L
    rw [map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => HomRep.value_push hc G τ X y))
  show baseChangeKRC hc G _ (((R.pos.map (HomRep.push τ)).map fun X => valueAt hc G X.2 y).sum -
      ((R.neg.map (HomRep.push τ)).map fun X => valueAt hc G X.2 y).sum) =
    baseChangeKRC hc G _ ((R.pos.map fun X => valueAt hc G X.2 (τ.pt y)).sum -
      (R.neg.map fun X => valueAt hc G X.2 (τ.pt y)).sum)
  rw [map_sub, map_sub, e, e]

/-- **The transport of a representative depends only on its values.** -/
theorem Rep.push_equivalent (R R' : Rep (M := M) S n) (h : R.Equivalent hc G R') :
    (Rep.push τ R).Equivalent hc G (Rep.push τ R') := fun y =>
  baseChangeKRC_injective_of_definable (τ.params y) G hc (subset_pairBase_left S y (τ.pt y))
    (by rw [Rep.value_push, Rep.value_push, h (τ.pt y)])

/-- **The transport of a function.** -/
def Fn.push (f : Fn hc G S n) : Fn hc G S n :=
  Quotient.map (Rep.push τ) (fun R R' h => Rep.push_equivalent hc G τ R R' h) f

/-- **The value of the transported function at `y` is the value of the function at `pt y`**, over
`S ∪ {y} ∪ {pt y}`. -/
theorem Fn.push_value (f : Fn hc G S n) (y : Fin n → VF M) :
    baseChangeKRC hc G (subset_pairBase_left S y (τ.pt y)) (Fn.value hc G (Fn.push hc G τ f) y) =
      baseChangeKRC hc G (subset_pairBase_right S y (τ.pt y)) (Fn.value hc G f (τ.pt y)) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact Rep.value_push hc G τ R y

/-- If the transport multiplies the integral of every term by `J`, it multiplies the integral of
every representative by `J`. -/
theorem Rep.integral_push (J : KRCD hc G S)
    (hJ : ∀ (k : ℕ) (X : VFObject (M := M) S (n + k)),
      Bounded.integral hc G (n := n) (k := k) (τ.push k X) = J * Bounded.integral hc G (n := n) (k := k) X)
    (R : Rep (M := M) S n) :
    (Rep.push τ R).integral hc G = J * R.integral hc G := by
  have e : ∀ L : List (HomRep (M := M) S n),
      ((L.map (HomRep.push τ)).map fun X => Bounded.integral hc G X.2).sum =
        J * (L.map fun X => Bounded.integral hc G X.2).sum := by
    intro L
    rw [← List.sum_map_mul_left, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => hJ X.1 X.2))
  show ((R.pos.map (HomRep.push τ)).map fun X => Bounded.integral hc G X.2).sum -
      ((R.neg.map (HomRep.push τ)).map fun X => Bounded.integral hc G X.2).sum =
    J * ((R.pos.map fun X => Bounded.integral hc G X.2).sum -
      (R.neg.map fun X => Bounded.integral hc G X.2).sum)
  rw [e, e, mul_sub]

/-! ### Translations -/

section Translation

variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (h0 : (0 : VF M).val ∈ S) (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ S)

/-- The displacement `(w, 0)` of `VFⁿ⁺ᵏ`. -/
def padShift (k : ℕ) : Fin (n + k) → VF M := Fin.append w (fun _ => 0)

include h0 hw in
theorem padShift_mem (k : ℕ) : ∀ j, (padShift w k j).val ∈ S := by
  intro j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simpa only [padShift, Fin.append_left] using hw l
  · simpa only [padShift, Fin.append_right] using h0

theorem append_sub_padShift {k : ℕ} (y : Fin n → VF M) (z : Fin k → VF M) :
    Fin.append y z - padShift w k = Fin.append (y - w) z := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp [padShift, Fin.append_left]
  · simp [padShift, Fin.append_right]

theorem vf_sub_mem_closure {Y : Set M} {x v : VF M} (hx : x.val ∈ Substructure.closure LRV Y)
    (hv' : v.val ∈ Substructure.closure LRV Y) : (x - v).val ∈ Substructure.closure LRV Y := by
  have hn : (-v).val ∈ Substructure.closure LRV Y :=
    (Substructure.closure LRV Y).fun_mem Fn.vfNeg ![v.val] (by
      intro i
      fin_cases i
      exact hv')
  have h : (x + -v).val ∈ Substructure.closure LRV Y :=
    (Substructure.closure LRV Y).fun_mem Fn.vfAdd ![x.val, (-v).val] (by
      intro i
      fin_cases i
      · exact hx
      · exact hn)
  rw [sub_eq_add_neg]
  exact h

/-- **The transport by the translation `x ↦ x + w`.** -/
def translation : Transport (M := M) S n where
  push k X := translate G h00 hc hκ hs hv X (padShift w k) (padShift_mem h0 w hw k)
  pt y := y - w
  definable y c hc' := by
    apply IntegrationInACVF.Section7.definable_singleton_mem_termClosure
    rcases hc' with hcS | ⟨i, rfl⟩
    · exact Substructure.subset_closure (Or.inl hcS)
    · exact vf_sub_mem_closure (Substructure.subset_closure (Or.inr ⟨i, rfl⟩))
        (Substructure.subset_closure (Or.inl (hw i)))
  fibre k X y := by
    have key : ∀ (q q' : Mixed M (n + k) X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
        q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
      rintro q q' hq hq' rfl
      rfl
    refine obj_ext rfl ?_ ?_
    · rintro ⟨z, t⟩
      show (Fin.append y z, t) ∈ (translateSet X (padShift w k) (padShift_mem h0 w hw k)).carrier ↔
        (Fin.append (y - w) z, t) ∈ X.carrier.carrier
      rw [mem_translateSet]
      show (Fin.append y z - padShift w k, t) ∈ X.carrier.carrier ↔ _
      rw [append_sub_padShift]
    · rintro ⟨z, t⟩ hA hB
      have hA' : (Fin.append y z, t) ∈ (translateSet X (padShift w k) (padShift_mem h0 w hw k)).carrier := hA
      have hB' : (Fin.append (y - w) z, t) ∈ X.carrier.carrier := hB
      show gammaMapValue (translateForm X (padShift w k) (padShift_mem h0 w hw k)) ⟨(Fin.append y z, t), hA'⟩ =
        gammaMapValue X.form ⟨(Fin.append (y - w) z, t), hB'⟩
      rw [translateForm_value']
      exact key _ _ _ _ (Prod.ext (append_sub_padShift w y z) rfl)

variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include hsmall hΓ in
/-- A translation does not change the integral of a term. -/
theorem integral_translation (k : ℕ) (X : VFObject (M := M) S (n + k)) :
    Bounded.integral hc G (n := n) (k := k) ((translation hc G h00 hκ hs hv h0 w hw).push k X) =
      Bounded.integral hc G (n := n) (k := k) X :=
  integral_translate G h00 hc hκ hs hv hsmall hΓ X h0 (padShift w k) (padShift_mem h0 w hw k)

end Translation

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : Setting M) {n : ℕ}

/-- The transport by the translation `x ↦ x + w`, over the base of a setting. -/
def translation (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) :
    Bounded.Transport (M := M) (S.C.base : Set M) n :=
  Bounded.translation S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
    modelValued_compatible S.zero_mem_base w hw

/-- **The translate** `y ↦ f(y - w)` of a function, for `w` with coordinates in the base. -/
def Fun.translate (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (f : S.Fun n) : S.Fun n :=
  Bounded.Fn.push S.hc (ModelValueGroup M) (S.translation w hw) f

variable {S}

/-- **The value of the translate at `y` is the value of the function at `y - w`**, over
`S ∪ {y} ∪ {y - w}`. -/
theorem Fun.translate_value (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (f : S.Fun n)
    (y : Fin n → VF M) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_left (S.C.base : Set M) y (y - w))
        (Fun.value S (Fun.translate S w hw f) y) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        (Bounded.subset_pairBase_right (S.C.base : Set M) y (y - w)) (Fun.value S f (y - w)) :=
  Bounded.Fn.push_value S.hc (ModelValueGroup M) (S.translation w hw) f y

/-- **Translation invariance of the integral**: `∫ f(y - w) dy = ∫ f`. -/
theorem Fun.integral_translate (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (f : S.Fun n) :
    Fun.integral S (Fun.translate S w hw f) = Fun.integral S f := by
  induction f using Quotient.inductionOn with | _ R => ?_
  have h := Bounded.Rep.integral_push S.hc (ModelValueGroup M) (S.translation w hw) 1
    (fun k X => by
      rw [one_mul]
      exact Bounded.integral_translation S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
        modelValued_compatible S.zero_mem_base w hw S.C.small S.nontrivialGamma k X) R
  rw [one_mul] at h
  exact h

end FourierSection2.Setting
