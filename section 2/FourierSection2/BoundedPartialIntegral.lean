import FourierSection2.BoundedLemmaAFull

/-!
# Partial integrals of representatives, and Fubini

For a representative `R` on `VFⁿ⁺ᵐ`, the partial integral over the last `m` variables is the same
family of objects, read as a representative on `VFⁿ` (`Rep.pint`): a term of degree `k` becomes a
term of degree `m + k`.

* `Rep.integral_pint`: **Fubini**, `∫_{VFⁿ} (∫_{VFᵐ} R) = ∫_{VFⁿ⁺ᵐ} R`.
* `fibre_fibre_gen`: the fibre at `(a, b)` is the fibre at `b` of the fibre at `a`.
* `Setting.sliceRep R a`: the fibre of `R` at `a ∈ VFⁿ`, a representative on `VFᵐ` over the base of
  the setting `S⟨a⟩`; its values are the values of `R` at the points `(a, b)`
  (`Setting.sliceRep_value`) and its integral is the value at `a` of the partial integral
  (`Setting.sliceRep_integral`), both after base change.
* `Setting.pint_value_congr`: **the partial integral depends only on the values**, after base change
  to the base of the setting `S⟨a⟩`: if `R` and `R'` have the same value at every point of `VFⁿ⁺ᵐ`,
  then for every `a` the values at `a` of their partial integrals have the same image over the
  base of `S⟨a⟩`. (By Lemma A over `S⟨a⟩`.)

The partial integral on classes of functions is defined in `BoundedFubini` (`Setting.Fun.pint`),
through the injectivity of the base change of `KRC^⋄` from `S ∪ {a}` to the base of the reduced
setting `S.reduce⟨a⟩` (`Setting.baseChangeKRC_extendVF_injective`). For a field-generated base the
base of `S⟨a⟩` is the same (`Setting.extendVF_base_eq_reduce`, module `BoundedSliceBase`).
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

/-- **The fibre at `(a, b)` is the fibre at `b` of the fibre at `a`.** -/
theorem fibre_fibre_gen {T T' : Set M} {n m k : ℕ} (X : VFObject (M := M) T ((n + m) + k))
    (a : Fin n → VF M) (b : Fin m → VF M) (h₁ : adjoinPt T a ⊆ T')
    (hsub : adjoinPt T (Fin.append a b) ⊆ adjoinPt T' b) :
    extObj hsub (fibreObject X (Fin.append a b)) =
      fibreObject (extObj h₁ (fibreObject (permObj (finCongr (Nat.add_assoc n m k)) X) a)) b := by
  have e : ∀ y : Fin k → VF M, Fin.append a (Fin.append b y) ∘ (finCongr (Nat.add_assoc n m k)) =
      Fin.append (Fin.append a b) y := fun y => (Fin.append_assoc a b y).symm
  have key : ∀ (q q' : Mixed M ((n + m) + k) X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
      q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  refine obj_ext rfl ?_ ?_
  · rintro ⟨y, t⟩
    show (Fin.append (Fin.append a b) y, t) ∈ X.carrier.carrier ↔
      (Fin.append a (Fin.append b y) ∘ (finCongr (Nat.add_assoc n m k)), t) ∈ X.carrier.carrier
    rw [e y]
  · rintro ⟨y, t⟩ hA hB
    have hB' : (Fin.append a (Fin.append b y) ∘ (finCongr (Nat.add_assoc n m k)), t) ∈ X.carrier.carrier := hB
    show gammaMapValue X.form ⟨(Fin.append (Fin.append a b) y, t), hA⟩ =
      gammaMapValue X.form ⟨(Fin.append a (Fin.append b y) ∘ (finCongr (Nat.add_assoc n m k)), t), hB'⟩
    exact key _ _ _ _ (Prod.ext (e y).symm rfl)

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n m : ℕ}

/-- A term of degree `k` on `VFⁿ⁺ᵐ`, read as a term of degree `m + k` on `VFⁿ`. -/
def HomRep.pint (X : HomRep (M := M) S (n + m)) : HomRep (M := M) S n :=
  ⟨m + X.1, permObj (finCongr (Nat.add_assoc n m X.1)) X.2⟩

/-- **The partial integral** of a representative over the last `m` variables. -/
def Rep.pint (R : Rep (M := M) S (n + m)) : Rep (M := M) S n :=
  ⟨R.pos.map HomRep.pint, R.neg.map HomRep.pint⟩

theorem HomRep.integral_pint (X : HomRep (M := M) S (n + m)) :
    integral hc G (HomRep.pint X).2 = integral hc G X.2 := by
  show integral hc G (n := n) (k := m + X.1) (permObj (finCongr (Nat.add_assoc n m X.1)) X.2) = _
  rw [permObj_finCongr]
  exact integral_assoc hc G X.2

/-- **Fubini for representatives.** -/
theorem Rep.integral_pint (R : Rep (M := M) S (n + m)) :
    (Rep.pint R).integral hc G = R.integral hc G := by
  have e : ∀ L : List (HomRep (M := M) S (n + m)),
      ((L.map HomRep.pint).map fun X => Bounded.integral hc G X.2) =
        L.map fun X => Bounded.integral hc G X.2 := by
    intro L
    rw [List.map_map]
    exact List.map_congr_left (fun X _ => HomRep.integral_pint hc G X)
  show ((R.pos.map HomRep.pint).map fun X => Bounded.integral hc G X.2).sum -
      ((R.neg.map HomRep.pint).map fun X => Bounded.integral hc G X.2).sum = _
  rw [e, e]
  rfl

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : Setting M) {n m : ℕ}

/-- The base of `S` with the point `(a, b)` lies in the base of `S⟨a⟩` with the point `b`. -/
theorem adjoinPt_append_subset (a : Fin n → VF M) (b : Fin m → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) (Fin.append a b) ⊆
      Bounded.adjoinPt ((S.extendVF a).C.base : Set M) b := by
  rintro x (hx | ⟨i, rfl⟩)
  · exact Or.inl ((S.base_le_extendVF a).1 hx)
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Or.inl ?_
      have := S.extendVF_contains a l
      simpa [vfValues, Fin.append_left] using this
    · refine Or.inr ⟨l, ?_⟩
      simp [vfValues, Fin.append_right]

/-- The fibre at `a` of a term on `VFⁿ⁺ᵐ`: a term on `VFᵐ` over the base of `S⟨a⟩`. -/
def sliceHom (a : Fin n → VF M) (X : Bounded.HomRep (M := M) (S.C.base : Set M) (n + m)) :
    Bounded.HomRep (M := M) ((S.extendVF a).C.base : Set M) m :=
  ⟨X.1, Bounded.extObj (S.adjoinPt_subset_extendVF a)
    (Bounded.fibreObject (Bounded.permObj (finCongr (Nat.add_assoc n m X.1)) X.2) a)⟩

/-- The fibre at `a` of a representative on `VFⁿ⁺ᵐ`. -/
def sliceRep (a : Fin n → VF M) (R : Bounded.Rep (M := M) (S.C.base : Set M) (n + m)) :
    Bounded.Rep (M := M) ((S.extendVF a).C.base : Set M) m :=
  ⟨R.pos.map (S.sliceHom a), R.neg.map (S.sliceHom a)⟩

theorem sliceHom_value (a : Fin n → VF M) (b : Fin m → VF M)
    (X : Bounded.HomRep (M := M) (S.C.base : Set M) (n + m)) :
    Bounded.valueAt S.hc (ModelValueGroup M) (S.sliceHom a X).2 b =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_append_subset a b)
        (Bounded.valueAt S.hc (ModelValueGroup M) X.2 (Fin.append a b)) := by
  show Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.cls S.hc (Bounded.fibreObject
      (Bounded.extObj (S.adjoinPt_subset_extendVF a)
        (Bounded.fibreObject (Bounded.permObj (finCongr (Nat.add_assoc n m X.1)) X.2) a)) b)) =
    Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.baseChange S.hc (ModelValueGroup M)
      (S.adjoinPt_append_subset a b) (Bounded.cls S.hc (Bounded.fibreObject X.2 (Fin.append a b))))
  rw [Bounded.baseChange_cls,
    Bounded.fibre_fibre_gen X.2 a b (S.adjoinPt_subset_extendVF a) (S.adjoinPt_append_subset a b)]

theorem sliceHom_integral (a : Fin n → VF M) (X : Bounded.HomRep (M := M) (S.C.base : Set M) (n + m)) :
    Bounded.integral S.hc (ModelValueGroup M) (S.sliceHom a X).2 =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)
        (Bounded.valueAt S.hc (ModelValueGroup M) (Bounded.HomRep.pint X).2 a) := by
  show Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.cls S.hc
      (Bounded.extObj (S.adjoinPt_subset_extendVF a)
        (Bounded.fibreObject (Bounded.permObj (finCongr (Nat.add_assoc n m X.1)) X.2) a))) =
    Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.baseChange S.hc (ModelValueGroup M)
      (S.adjoinPt_subset_extendVF a) (Bounded.cls S.hc
        (Bounded.fibreObject (Bounded.permObj (finCongr (Nat.add_assoc n m X.1)) X.2) a)))
  rw [Bounded.baseChange_cls]

/-- **The values of the fibre at `a`** are the values of `R` at the points `(a, b)`. -/
theorem sliceRep_value (a : Fin n → VF M) (b : Fin m → VF M)
    (R : Bounded.Rep (M := M) (S.C.base : Set M) (n + m)) :
    (S.sliceRep a R).value S.hc (ModelValueGroup M) b =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_append_subset a b)
        (R.value S.hc (ModelValueGroup M) (Fin.append a b)) := by
  have e : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) (n + m)),
      ((L.map (S.sliceHom a)).map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 b).sum =
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_append_subset a b)
          (L.map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 (Fin.append a b)).sum := by
    intro L
    rw [map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => S.sliceHom_value a b X))
  show ((R.pos.map (S.sliceHom a)).map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 b).sum -
      ((R.neg.map (S.sliceHom a)).map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 b).sum = _
  rw [e, e, ← map_sub]
  rfl

/-- **The integral of the fibre at `a`** is the value at `a` of the partial integral. -/
theorem sliceRep_integral (a : Fin n → VF M) (R : Bounded.Rep (M := M) (S.C.base : Set M) (n + m)) :
    (S.sliceRep a R).integral S.hc (ModelValueGroup M) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)
        ((Bounded.Rep.pint R).value S.hc (ModelValueGroup M) a) := by
  have e : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) (n + m)),
      ((L.map (S.sliceHom a)).map fun X => Bounded.integral S.hc (ModelValueGroup M) X.2).sum =
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)
          ((L.map Bounded.HomRep.pint).map fun X => Bounded.valueAt S.hc (ModelValueGroup M) X.2 a).sum := by
    intro L
    rw [map_list_sum, List.map_map, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X _ => S.sliceHom_integral a X))
  show ((R.pos.map (S.sliceHom a)).map fun X => Bounded.integral S.hc (ModelValueGroup M) X.2).sum -
      ((R.neg.map (S.sliceHom a)).map fun X => Bounded.integral S.hc (ModelValueGroup M) X.2).sum = _
  rw [e, e, ← map_sub]
  rfl

/-- **The partial integral depends only on the values**, after base change to the base of the
setting `S⟨a⟩`. -/
theorem pint_value_congr (R R' : Bounded.Rep (M := M) (S.C.base : Set M) (n + m))
    (h : R.Equivalent S.hc (ModelValueGroup M) R') (a : Fin n → VF M) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)
        ((Bounded.Rep.pint R).value S.hc (ModelValueGroup M) a) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)
        ((Bounded.Rep.pint R').value S.hc (ModelValueGroup M) a) := by
  rw [← S.sliceRep_integral a R, ← S.sliceRep_integral a R']
  refine (S.extendVF a).lemmaA m _ _ (fun b => ?_)
  rw [S.sliceRep_value a b R, S.sliceRep_value a b R', h (Fin.append a b)]

/-- **Fubini**: the integral over `VFⁿ` of the partial integral is the integral over `VFⁿ⁺ᵐ`. -/
theorem integral_pint (R : Bounded.Rep (M := M) (S.C.base : Set M) (n + m)) :
    (Bounded.Rep.pint R).integral S.hc (ModelValueGroup M) = R.integral S.hc (ModelValueGroup M) :=
  Bounded.Rep.integral_pint S.hc (ModelValueGroup M) R

end FourierSection2.Setting
