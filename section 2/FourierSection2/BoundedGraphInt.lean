import FourierSection2.BoundedGraphFun

/-!
# The thickened graph as a function

* `Setting.GraphData S n`: a continuous definable map `φ` on a clopen definable set `A ⊆ VFⁿ`, bounded on `A`.
* **`Setting.Fun.graphInt D δ f`**, a function on `VFⁿ × VFⁿ`, with
  **`Setting.Fun.graphInt_value`**: its value at `(x, y)` is `f(x)` if `x ∈ A` and `v(yᵢ - φ(x)ᵢ) > δ` for all `i`,
  and `0` otherwise.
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

namespace FourierSection2.Bounded.Graph

open FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n : ℕ}
variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (A : Set (Fin n → VF M)) (hA : S.Definable LRV (vfValues '' A)) (hAc : IsClopen A)
variable (φ : (Fin n → VF M) → (Fin n → VF M)) (code : (Fin n → M) → (Fin n → M))
variable (hcode : S.DefinableMap LRV code) (hcode_eq : ∀ x : Fin n → VF M, code (vfValues x) = vfValues (φ x))
variable (hcont : ContinuousOn φ A) {β : Gamma M} (hβ : ∀ x ∈ A, ∀ i, β.val ≤ vfValue (φ x i))
variable {δ : Gamma M} (hδ : GammaNamed S δ)

/-- The thickened graph of a term, restricted to `A`. -/
def graphHom (X : HomRep (M := M) S n) : HomRep (M := M) S (n + n) :=
  ⟨X.1, graphObj (G := G) hc A φ code hcode hcode_eq hδ (restrictTo (G := G) h00 hc hκ hs hv A hA hAc X.2) hAc hcont
    hβ (restrictTo_inside h00 hc hκ hs hv A hA hAc X.2) h00 hκ hs hv⟩

theorem value_graphHom (X : HomRep (M := M) S n) (x y : Fin n → VF M) :
    baseChangeKRC hc G (gBase_left φ S x y)
        (valueAt hc G (n := n + n) (graphHom hc G h00 hκ hs hv A hA hAc φ code hcode hcode_eq hcont hβ hδ X).2
          (Fin.append x y)) =
      baseChangeKRC hc G (gBase_x φ S x y) (if x ∈ A then valueAt hc G X.2 x else 0) *
        (if ∀ i, δ.val < vfValue (y i - φ x i) then 1 else 0) := by
  rw [← valueAt_restrictTo hc G h00 hκ hs hv A hA hAc X.2 x]
  exact valueAt_graphObj G hc A φ code hcode hcode_eq hδ _ hAc hcont hβ
    (restrictTo_inside h00 hc hκ hs hv A hA hAc X.2) h00 hκ hs hv x y

/-- The thickened graph of a representative. -/
def graphRep (R : Rep (M := M) S n) : Rep (M := M) S (n + n) :=
  ⟨R.pos.map (graphHom hc G h00 hκ hs hv A hA hAc φ code hcode hcode_eq hcont hβ hδ),
    R.neg.map (graphHom hc G h00 hκ hs hv A hA hAc φ code hcode hcode_eq hcont hβ hδ)⟩

theorem sum_graphList (L : List (HomRep (M := M) S n)) (x y : Fin n → VF M) :
    baseChangeKRC hc G (gBase_left φ S x y)
        ((L.map (graphHom hc G h00 hκ hs hv A hA hAc φ code hcode hcode_eq hcont hβ hδ)).map fun Z =>
          valueAt hc G Z.2 (Fin.append x y)).sum =
      baseChangeKRC hc G (gBase_x φ S x y) (if x ∈ A then (L.map fun X => valueAt hc G X.2 x).sum else 0) *
        (if ∀ i, δ.val < vfValue (y i - φ x i) then 1 else 0) := by
  induction L with
  | nil => simp
  | cons X L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, map_add, ih, value_graphHom, ← add_mul, ← map_add]
    congr 2
    split_ifs
    · rw [List.map_cons, List.sum_cons]
    · rw [add_zero]

/-- **The value of the thickened graph at `(x, y)`**, over `S ∪ {(x, y)} ∪ {y - φ(x)}`. -/
theorem value_graphRep (R : Rep (M := M) S n) (x y : Fin n → VF M) :
    baseChangeKRC hc G (gBase_left φ S x y)
        ((graphRep hc G h00 hκ hs hv A hA hAc φ code hcode hcode_eq hcont hβ hδ R).value hc G (Fin.append x y)) =
      if x ∈ A ∧ ∀ i, δ.val < vfValue (y i - φ x i) then
        baseChangeKRC hc G (gBase_x φ S x y) (R.value hc G x) else 0 := by
  show baseChangeKRC hc G _
    (((R.pos.map (graphHom hc G h00 hκ hs hv A hA hAc φ code hcode hcode_eq hcont hβ hδ)).map fun Z =>
        valueAt hc G Z.2 (Fin.append x y)).sum -
      ((R.neg.map (graphHom hc G h00 hκ hs hv A hA hAc φ code hcode hcode_eq hcont hβ hδ)).map fun Z =>
        valueAt hc G Z.2 (Fin.append x y)).sum) = _
  rw [map_sub, sum_graphList, sum_graphList, ← sub_mul, ← map_sub]
  by_cases hx : x ∈ A
  · by_cases hD : ∀ i, δ.val < vfValue (y i - φ x i)
    · rw [if_pos hD, mul_one, if_pos hx, if_pos hx]
      exact (if_pos (And.intro hx hD)).symm
    · rw [if_neg hD, mul_zero]
      exact (if_neg (fun h : x ∈ A ∧ ∀ i, δ.val < vfValue (y i - φ x i) => hD h.2)).symm
  · rw [if_neg hx, if_neg hx, sub_zero, map_zero, zero_mul]
    exact (if_neg (fun h : x ∈ A ∧ ∀ i, δ.val < vfValue (y i - φ x i) => hx h.1)).symm

include hcode hcode_eq in
/-- The base `S ∪ {(x, y)} ∪ {y - φ(x)}` is definable over `S ∪ {(x, y)}`. -/
theorem gBase_params (x y : Fin n → VF M) :
    ∀ b ∈ gBase S φ x y, (adjoinPt S (Fin.append x y)).Definable₁ LRV {b} := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact definable₁_of_mem hb
  · have hx : ∀ j, (x j).val ∈ adjoinPt S (Fin.append x y) := fun j =>
      adjoinPt_left_sub S x y (Or.inr ⟨j, rfl⟩)
    have hy : (y i).val ∈ adjoinPt S (Fin.append x y) := Or.inr ⟨Fin.natAdd n i, by
      show (Fin.append x y (Fin.natAdd n i)).val = (y i).val
      rw [Fin.append_right]⟩
    have hF : (adjoinPt S (Fin.append x y)).DefinableFun LRV
        (fun _ : Fin 1 → M => iVFAdd (y i).val (iVFNeg (code (vfValues x) i))) :=
      scalarAddCode_definable (LRV.definableFun_const _ hy)
        (scalarNegCode_definable ((((hcode i).mono (subset_adjoinPt S (Fin.append x y))).comp
          (g := fun _ : Fin 1 → M => vfValues x) (fun j => LRV.definableFun_const _ (hx j)))))
    have h := (Set.DefinableFun.proj LRV (A := adjoinPt S (Fin.append x y)) (i := (0 : Fin 1))).ofPred_eq hF
    rw [hcode_eq] at h
    have e : vfValues (fun i => y i - φ x i) i = iVFAdd (y i).val (iVFNeg (vfValues (φ x) i)) := by
      show (y i - φ x i).val = _
      rw [sub_eq_add_neg]
      rfl
    rw [e]
    exact h

/-- **The thickened graph respects equivalence of representatives.** -/
theorem graphRep_equivalent {R R' : Rep (M := M) S n} (h : R.Equivalent hc G R') :
    (graphRep hc G h00 hκ hs hv A hA hAc φ code hcode hcode_eq hcont hβ hδ R).Equivalent hc G
      (graphRep hc G h00 hκ hs hv A hA hAc φ code hcode hcode_eq hcont hβ hδ R') := by
  intro e
  have he : Fin.append (fun j => e (Fin.castAdd n j)) (fun j => e (Fin.natAdd n j)) = e := Fin.append_castAdd_natAdd
  rw [← he]
  refine baseChangeKRC_injective_of_definable (gBase_params φ code hcode hcode_eq _ _) G hc
    (gBase_left φ S _ _) ?_
  rw [value_graphRep, value_graphRep, h _]

end FourierSection2.Bounded.Graph

namespace FourierSection2.Setting

open Bounded Bounded.Graph

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- **A continuous definable map on a clopen definable set**, bounded on it: the data for a thickened graph. -/
structure GraphData (S : Setting M) (n : ℕ) where
  /-- The domain. -/
  A : Set (Fin n → VF M)
  A_clopen : IsClopen A
  A_def : (S.C.base : Set M).Definable LRV (vfValues '' A)
  /-- The map. -/
  φ : (Fin n → VF M) → (Fin n → VF M)
  /-- Its code. -/
  code : (Fin n → M) → (Fin n → M)
  code_def : (S.C.base : Set M).DefinableMap LRV code
  code_eq : ∀ x : Fin n → VF M, code (vfValues x) = vfValues (φ x)
  cont : ContinuousOn φ A
  /-- A lower bound for the values of the coordinates of `φ` on `A`. -/
  bd : Gamma M
  bdd : ∀ x ∈ A, ∀ i, bd.val ≤ vfValue (φ x i)

variable {S : Setting M} [S.FieldGenerated] {n : ℕ}

/-- **The function `f` spread over the `δ`-neighbourhood of the graph of `φ`**: a function on `VFⁿ × VFⁿ`. -/
def Fun.graphInt (D : S.GraphData n) (δ : S.Gam) (f : S.Fun n) : S.Fun (n + n) :=
  Quotient.map (graphRep S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
      D.A D.A_def D.A_clopen D.φ D.code D.code_def D.code_eq D.cont D.bdd (S.named δ))
    (fun _ _ h => graphRep_equivalent S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
      modelValued_compatible D.A D.A_def D.A_clopen D.φ D.code D.code_def D.code_eq D.cont D.bdd (S.named δ) h) f

/-- **The value of the thickened graph function**: at `(x, y)` it is `f(x)` if `x ∈ A` and `v(yᵢ - φ(x)ᵢ) > δ` for
all `i`, and `0` otherwise. -/
theorem Fun.graphInt_value (D : S.GraphData n) (δ : S.Gam) (f : S.Fun n) (x y : Fin n → VF M) :
    Fun.value S (Fun.graphInt D δ f) (Fin.append x y) =
      if x ∈ D.A ∧ ∀ i, (δ : Gamma M).val < vfValue (y i - D.φ x i) then
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (adjoinPt_left_sub (S.C.base : Set M) x y) (Fun.value S f x)
      else 0 := by
  apply Bounded.baseChangeKRC_injective_of_definable
    (gBase_params D.φ D.code D.code_def D.code_eq x y) (ModelValueGroup M) S.hc
    (gBase_left D.φ (S.C.base : Set M) x y)
  induction f using Quotient.inductionOn with | _ R => ?_
  refine (value_graphRep S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    D.A D.A_def D.A_clopen D.φ D.code D.code_def D.code_eq D.cont D.bdd (S.named δ) R x y).trans ?_
  split_ifs
  · rw [Bounded.baseChangeKRC_comp]
    rfl
  · rw [map_zero]

end FourierSection2.Setting
