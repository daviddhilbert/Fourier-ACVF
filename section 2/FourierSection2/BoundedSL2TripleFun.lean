import FourierSection2.BoundedSL2Triple

/-!
# The three-factor integrand as a function

* `SL2Psi.tripleRep R R'`: the integrand `(a, y, x) ↦ F_{N₁}(y, x) h_{N₂}(a y⁻¹)` for representatives `R` of `F`
  (on `VF⁶`) and `R'` of `h` (on `VF³`); `value_tripleRep`, `tripleRep_equivalent`.
* **`Setting.Fun.tripleInt N₁ N₂ F h`**, with **`Fun.tripleInt_value`**: its value at `(a, y, x)` is
  `F_{N₁}(y, x) h_{N₂}(a y⁻¹)` over `S ∪ {(a, y, x)} ∪ {a y⁻¹}`, where `F_{N₁}(y, x) = F(y, x)` for `y ∈ G_{N₁}` and
  `0` otherwise.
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

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M}
variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

section TripleRep

variable {N₁ N₂ : Gamma M} (hN₁ : GammaNamed S N₁) (hN₂ : GammaNamed S N₂)

/-- A term restricted to `G_N × VF³`. -/
def resL {N : Gamma M} (hN : GammaNamed S N) {k : ℕ} (X : VFObject (M := M) S ((3 + 3) + k)) :
    VFObject (M := M) S ((3 + 3) + k) :=
  restrictTo (G := G) h00 hc hκ hs hv (GDomL 3 N) (gDomL_definable hN 3) (gDomL_clopen hv 3 N) X

theorem valueAt_resL {N : Gamma M} (hN : GammaNamed S N) {k : ℕ} (X : VFObject (M := M) S ((3 + 3) + k))
    (yx : Fin (3 + 3) → VF M) :
    valueAt hc G (resL hc G h00 hκ hs hv hN X) yx = if yx ∈ GDomL 3 N then valueAt hc G X yx else 0 :=
  valueAt_restrictTo hc G h00 hκ hs hv _ _ _ X yx

/-- The integrand of a pair of terms. -/
def tripleHom (X : HomRep (M := M) S (3 + 3)) (Y : HomRep (M := M) S 3) : HomRep (M := M) S (3 + (3 + 3)) :=
  ⟨X.1 + Y.1, tripleObj hc N₁ N₂ (resL hc G h00 hκ hs hv hN₁ X.2) (resG hc G h00 hκ hs hv hN₂ Y.2)
    (restrictTo_inside h00 hc hκ hs hv _ _ _ _) (restrictTo_inside h00 hc hκ hs hv _ _ _ _) hv h00 hκ hs⟩

/-- `F_N(y, x)`: the value at `(y, x)` if `y ∈ G_N`, `0` otherwise. -/
def rvL (N : Gamma M) {k : ℕ} (X : VFObject (M := M) S ((3 + 3) + k)) (yx : Fin (3 + 3) → VF M) :
    KRCD hc G (adjoinPt S yx) :=
  if yx ∈ GDomL 3 N then valueAt hc G X yx else 0

theorem value_tripleHom (X : HomRep (M := M) S (3 + 3)) (Y : HomRep (M := M) S 3) (a y x : Fin 3 → VF M) :
    baseChangeKRC hc G (tripleBase_left S a y x)
        (valueAt hc G (n := 3 + (3 + 3)) (tripleHom hc G h00 hκ hs hv hN₁ hN₂ X Y).2
          (Fin.append a (Fin.append y x))) =
      baseChangeKRC hc G (tripleBase_yx S a y x) (rvL hc G N₁ X.2 (Fin.append y x)) *
        baseChangeKRC hc G (tripleBase_mu S a y x) (rvG hc G N₂ Y.2 (mu a y)) := by
  rw [rvL, rvG, ← valueAt_resL hc G h00 hκ hs hv hN₁, ← valueAt_resG hc G h00 hκ hs hv hN₂]
  exact valueAt_tripleObj G hc N₁ N₂ _ _ (restrictTo_inside h00 hc hκ hs hv _ _ _ _)
    (restrictTo_inside h00 hc hκ hs hv _ _ _ _) hv h00 hκ hs a y x

/-- All integrands of a term of `L` with a term of `L'`. -/
def tripleList (L : List (HomRep (M := M) S (3 + 3))) (L' : List (HomRep (M := M) S 3)) :
    List (HomRep (M := M) S (3 + (3 + 3))) :=
  L.flatMap (fun X => L'.map (fun Y => tripleHom hc G h00 hκ hs hv hN₁ hN₂ X Y))

theorem sum_tripleList (L : List (HomRep (M := M) S (3 + 3))) (L' : List (HomRep (M := M) S 3))
    (a y x : Fin 3 → VF M) :
    baseChangeKRC hc G (tripleBase_left S a y x)
        ((tripleList hc G h00 hκ hs hv hN₁ hN₂ L L').map fun Z =>
          valueAt hc G Z.2 (Fin.append a (Fin.append y x))).sum =
      baseChangeKRC hc G (tripleBase_yx S a y x) ((L.map fun X => rvL hc G N₁ X.2 (Fin.append y x)).sum) *
        baseChangeKRC hc G (tripleBase_mu S a y x) ((L'.map fun Y => rvG hc G N₂ Y.2 (mu a y)).sum) := by
  induction L with
  | nil => simp [tripleList]
  | cons X L ih =>
    have e : tripleList hc G h00 hκ hs hv hN₁ hN₂ (X :: L) L' =
        L'.map (fun Y => tripleHom hc G h00 hκ hs hv hN₁ hN₂ X Y) ++ tripleList hc G h00 hκ hs hv hN₁ hN₂ L L' := by
      simp [tripleList]
    rw [e, List.map_append, List.sum_append, map_add, ih, List.map_cons, List.sum_cons, map_add, add_mul]
    congr 1
    rw [List.map_map, map_list_sum, map_list_sum, List.map_map, List.map_map, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left (fun Y _ => value_tripleHom hc G h00 hκ hs hv hN₁ hN₂ X Y a y x))

/-- **The three-factor integrand** for representatives `R` (on `VF⁶`), `R'` (on `VF³`). -/
def tripleRep (R : Rep (M := M) S (3 + 3)) (R' : Rep (M := M) S 3) : Rep (M := M) S (3 + (3 + 3)) :=
  ⟨tripleList hc G h00 hκ hs hv hN₁ hN₂ R.pos R'.pos ++ tripleList hc G h00 hκ hs hv hN₁ hN₂ R.neg R'.neg,
    tripleList hc G h00 hκ hs hv hN₁ hN₂ R.pos R'.neg ++ tripleList hc G h00 hκ hs hv hN₁ hN₂ R.neg R'.pos⟩

/-- `F_N(y, x)` for a representative. -/
def rvLRep (N : Gamma M) (R : Rep (M := M) S (3 + 3)) (yx : Fin (3 + 3) → VF M) : KRCD hc G (adjoinPt S yx) :=
  if yx ∈ GDomL 3 N then R.value hc G yx else 0

theorem rvLRep_eq (N : Gamma M) (R : Rep (M := M) S (3 + 3)) (yx : Fin (3 + 3) → VF M) :
    rvLRep hc G N R yx =
      (R.pos.map fun X => rvL hc G N X.2 yx).sum - (R.neg.map fun X => rvL hc G N X.2 yx).sum := by
  unfold rvLRep rvL
  split_ifs
  · rfl
  · simp

/-- **The value of the integrand at `(a, y, x)` is `F_{N₁}(y, x) h_{N₂}(a y⁻¹)`.** -/
theorem value_tripleRep (R : Rep (M := M) S (3 + 3)) (R' : Rep (M := M) S 3) (a y x : Fin 3 → VF M) :
    baseChangeKRC hc G (tripleBase_left S a y x)
        ((tripleRep hc G h00 hκ hs hv hN₁ hN₂ R R').value hc G (Fin.append a (Fin.append y x))) =
      baseChangeKRC hc G (tripleBase_yx S a y x) (rvLRep hc G N₁ R (Fin.append y x)) *
        baseChangeKRC hc G (tripleBase_mu S a y x) (rvRep hc G N₂ R' (mu a y)) := by
  rw [rvLRep_eq, rvRep_eq]
  show baseChangeKRC hc G _ (((tripleList hc G h00 hκ hs hv hN₁ hN₂ R.pos R'.pos ++
      tripleList hc G h00 hκ hs hv hN₁ hN₂ R.neg R'.neg).map fun Z =>
        valueAt hc G Z.2 (Fin.append a (Fin.append y x))).sum -
    ((tripleList hc G h00 hκ hs hv hN₁ hN₂ R.pos R'.neg ++
      tripleList hc G h00 hκ hs hv hN₁ hN₂ R.neg R'.pos).map fun Z =>
        valueAt hc G Z.2 (Fin.append a (Fin.append y x))).sum) = _
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, map_sub, map_add, map_add,
    sum_tripleList, sum_tripleList, sum_tripleList, sum_tripleList, map_sub, map_sub]
  ring

end TripleRep

/-! ### Invariance under equivalence -/

section Equiv

variable {N₁ N₂ : Gamma M} (hN₁ : GammaNamed S N₁) (hN₂ : GammaNamed S N₂)

omit [M ⊨ Axioms.ACVF] in
theorem adjoinPt_ay_sub (a y x : Fin 3 → VF M) :
    adjoinPt S (Fin.append a y) ⊆ adjoinPt S (Fin.append a (Fin.append y x)) := by
  rintro b (hb | ⟨j, rfl⟩)
  · exact Or.inl hb
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Or.inr ⟨Fin.castAdd (3 + 3) i, ?_⟩
      show (Fin.append a (Fin.append y x) (Fin.castAdd (3 + 3) i)).val = (Fin.append a y (Fin.castAdd 3 i)).val
      rw [Fin.append_left, Fin.append_left]
    · refine Or.inr ⟨Fin.natAdd 3 (Fin.castAdd 3 i), ?_⟩
      show (Fin.append a (Fin.append y x) (Fin.natAdd 3 (Fin.castAdd 3 i))).val = (Fin.append a y (Fin.natAdd 3 i)).val
      rw [Fin.append_right, Fin.append_left, Fin.append_right]

/-- The base `S ∪ {(a, y, x)} ∪ {a y⁻¹}` is definable over `S ∪ {(a, y, x)}`. -/
theorem tripleBase_params (a y x : Fin 3 → VF M) :
    ∀ b ∈ tripleBase S a y x, (adjoinPt S (Fin.append a (Fin.append y x))).Definable₁ LRV {b} := by
  rintro b (hb | hb)
  · exact definable₁_of_mem hb
  · exact (convBase_params (S := S) a y b (Or.inr hb)).mono (adjoinPt_ay_sub a y x)

theorem rvLRep_congr (N : Gamma M) {R R' : Rep (M := M) S (3 + 3)} (h : R.Equivalent hc G R')
    (yx : Fin (3 + 3) → VF M) : rvLRep hc G N R yx = rvLRep hc G N R' yx := by
  unfold rvLRep
  rw [h yx]

/-- **The integrand respects equivalence of representatives.** -/
theorem tripleRep_equivalent {R₁ R₂ : Rep (M := M) S (3 + 3)} {R₁' R₂' : Rep (M := M) S 3}
    (h : R₁.Equivalent hc G R₂) (h' : R₁'.Equivalent hc G R₂') :
    (tripleRep hc G h00 hκ hs hv hN₁ hN₂ R₁ R₁').Equivalent hc G (tripleRep hc G h00 hκ hs hv hN₁ hN₂ R₂ R₂') := by
  intro e
  have he : Fin.append (fun j => e (Fin.castAdd (3 + 3) j)) (fun j => e (Fin.natAdd 3 j)) = e :=
    Fin.append_castAdd_natAdd
  have he' : Fin.append (fun j => e (Fin.natAdd 3 (Fin.castAdd 3 j))) (fun j => e (Fin.natAdd 3 (Fin.natAdd 3 j))) =
      (fun j => e (Fin.natAdd 3 j)) := Fin.append_castAdd_natAdd (f := fun j => e (Fin.natAdd 3 j))
  rw [← he, ← he']
  refine baseChangeKRC_injective_of_definable (tripleBase_params _ _ _) G hc (tripleBase_left S _ _ _) ?_
  rw [value_tripleRep, value_tripleRep, rvLRep_congr hc G N₁ h, rvRep_congr hc G N₂ h']

end Equiv

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : Setting M) [S.FieldGenerated]

/-- **The three-factor integrand** `(a, y, x) ↦ F_{N₁}(y, x) h_{N₂}(a y⁻¹)`, a function on `VF⁹ = G × G × G`. -/
def Fun.tripleInt (N₁ N₂ : S.Gam) (F : S.Fun (3 + 3)) (h : S.Fun 3) : S.Fun (3 + (3 + 3)) :=
  Quotient.map₂ (tripleRep S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
      (S.named N₁) (S.named N₂))
    (fun _ _ h _ _ h' => tripleRep_equivalent S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
      modelValued_compatible (S.named N₁) (S.named N₂) h h') F h

variable {S}

/-- `F_N(y, x)`: the value of `F` at `(y, x)` if `y ∈ G_N`, `0` otherwise. -/
def Fun.rvL (N : S.Gam) (F : S.Fun (3 + 3)) (yx : Fin (3 + 3) → VF M) :
    Bounded.KRCD S.hc (ModelValueGroup M) (Bounded.adjoinPt (S.C.base : Set M) yx) :=
  if yx ∈ GDomL 3 (N : Gamma M) then Fun.value S F yx else 0

/-- **The value of the three-factor integrand at `(a, y, x)` is `F_{N₁}(y, x) h_{N₂}(a y⁻¹)`.** -/
theorem Fun.tripleInt_value (N₁ N₂ : S.Gam) (F : S.Fun (3 + 3)) (h : S.Fun 3) (a y x : Fin 3 → VF M) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (tripleBase_left (S.C.base : Set M) a y x)
        (Fun.value S (Fun.tripleInt S N₁ N₂ F h) (Fin.append a (Fin.append y x))) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (tripleBase_yx (S.C.base : Set M) a y x)
          (Fun.rvL N₁ F (Fin.append y x)) *
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (tripleBase_mu (S.C.base : Set M) a y x)
          (Fun.rv N₂ h (mu a y)) := by
  induction F using Quotient.inductionOn with | _ R => ?_
  induction h using Quotient.inductionOn with | _ R' => ?_
  exact value_tripleRep S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.named N₁) (S.named N₂) R R' a y x

end FourierSection2.Setting
