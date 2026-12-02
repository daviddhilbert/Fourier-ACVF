import FourierSection3.BoundedBase

/-!
# Section 3 over `KRC^⋄`: external products of functions

For representatives `X` on `VFⁿ` (an object of `μ_Γ VF^⋄[n + k]`) and `Y` on `VFᵐ` (degree `l`),
the product `X × Y`, with its coordinates reordered by `shuffle` from `(a, u, b, v)` to `(a, b, u, v)`,
is a representative on `VFⁿ⁺ᵐ` of degree `k + l` (`prodObj`). Its fibre at `(a, b)` is `X_a × Y_b`
(`fibreObject_prodObj`).

Over a setting: `prodFun f g : S.Fun (n + m)`, the function `(a, b) ↦ f(a) g(b)`
(`prodFun_value`), with `∫ f ⊠ g = (∫ f)(∫ g)` (`prodFun_integral`).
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
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Reordering blocks of coordinates -/

/-- The reordering `(a, u, b, v) ↦ (a, b, u, v)` of four blocks of coordinates. -/
def shuffle (n k m l : ℕ) : Fin ((n + k) + (m + l)) ≃ Fin ((n + m) + (k + l)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm (Fin n) (Fin k) (Fin m) (Fin l)).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)))

theorem append_shuffle {α : Type*} {n k m l : ℕ} (a : Fin n → α) (b : Fin m → α) (u : Fin k → α)
    (v : Fin l → α) :
    Fin.append (Fin.append a b) (Fin.append u v) ∘ shuffle n k m l =
      Fin.append (Fin.append a u) (Fin.append b v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [shuffle, Fin.append_left, Fin.append_right]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [shuffle, Fin.append_left, Fin.append_right]

theorem shuffle_left {α : Type*} {n k m l : ℕ} (a : Fin n → α) (b : Fin m → α) (z : Fin (k + l) → α) :
    (Fin.append (Fin.append a b) z ∘ shuffle n k m l) ∘ Fin.castAdd (m + l) =
      Fin.append a (z ∘ Fin.castAdd l) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := z)]
  rw [append_shuffle]
  funext i
  simp only [Function.comp_apply, Fin.append_left]
  rfl

theorem shuffle_right {α : Type*} {n k m l : ℕ} (a : Fin n → α) (b : Fin m → α) (z : Fin (k + l) → α) :
    (Fin.append (Fin.append a b) z ∘ shuffle n k m l) ∘ Fin.natAdd (n + k) =
      Fin.append b (z ∘ Fin.natAdd k) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := z)]
  rw [append_shuffle]
  funext i
  simp only [Function.comp_apply, Fin.append_right]
  rfl

/-! ### The product of two representatives -/

section ProdObj

variable (hc : CanonicalStructure.IsCanonical (M := M)) {S : Set M} {n k m l : ℕ}

/-- **The external product** of representatives `X` on `VFⁿ` and `Y` on `VFᵐ`: a representative on
`VFⁿ⁺ᵐ` of degree `k + l`. -/
def prodObj (X : VFObject (M := M) S (n + k)) (Y : VFObject (M := M) S (m + l)) :
    VFObject (M := M) S ((n + m) + (k + l)) :=
  Bounded.permObj (shuffle n k m l) (VFObject.product hc X Y)

theorem adjoinPt_append_left (a : Fin n → VF M) (b : Fin m → VF M) :
    Bounded.adjoinPt S a ⊆ Bounded.adjoinPt S (Fin.append a b) := by
  rintro x (hx | ⟨i, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨Fin.castAdd m i, by simp [vfValues, Fin.append_left]⟩

theorem adjoinPt_append_right (a : Fin n → VF M) (b : Fin m → VF M) :
    Bounded.adjoinPt S b ⊆ Bounded.adjoinPt S (Fin.append a b) := by
  rintro x (hx | ⟨i, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨Fin.natAdd n i, by simp [vfValues, Fin.append_right]⟩

/-- **The fibre of the external product** at `(a, b)` is `X_a × Y_b`. -/
theorem fibreObject_prodObj (X : VFObject (M := M) S (n + k)) (Y : VFObject (M := M) S (m + l))
    (a : Fin n → VF M) (b : Fin m → VF M) :
    Bounded.fibreObject (prodObj hc X Y) (Fin.append a b) =
      VFObject.product hc (Bounded.extObj (adjoinPt_append_left a b) (Bounded.fibreObject X a))
        (Bounded.extObj (adjoinPt_append_right a b) (Bounded.fibreObject Y b)) := by
  have keyX : ∀ (q q' : Mixed M (n + k) X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
      q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  have keyY : ∀ (q q' : Mixed M (m + l) Y.labels) (hq : q ∈ Y.carrier.carrier) (hq' : q' ∈ Y.carrier.carrier),
      q = q' → gammaMapValue Y.form ⟨q, hq⟩ = gammaMapValue Y.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  refine Bounded.obj_ext rfl ?_ ?_
  · rintro ⟨z, t⟩
    show (Fin.append (Fin.append a b) z ∘ shuffle n k m l, t) ∈
        (mixedProductDomain X.carrier Y.carrier).carrier ↔
      (z, t) ∈ (mixedProductDomain (Bounded.extObj (adjoinPt_append_left a b) (Bounded.fibreObject X a)).carrier
        (Bounded.extObj (adjoinPt_append_right a b) (Bounded.fibreObject Y b)).carrier).carrier
    rw [mem_mixedProductDomain, mem_mixedProductDomain]
    show ((Fin.append (Fin.append a b) z ∘ shuffle n k m l) ∘ Fin.castAdd (m + l), t ∘ Fin.castAdd Y.labels) ∈
          X.carrier.carrier ∧
        ((Fin.append (Fin.append a b) z ∘ shuffle n k m l) ∘ Fin.natAdd (n + k), t ∘ Fin.natAdd X.labels) ∈
          Y.carrier.carrier ↔
      (Fin.append a (z ∘ Fin.castAdd l), t ∘ Fin.castAdd Y.labels) ∈ X.carrier.carrier ∧
        (Fin.append b (z ∘ Fin.natAdd k), t ∘ Fin.natAdd X.labels) ∈ Y.carrier.carrier
    rw [shuffle_left, shuffle_right]
  · rintro ⟨z, t⟩ hA hB
    have hA' : (Fin.append (Fin.append a b) z ∘ shuffle n k m l, t) ∈
        (mixedProductDomain X.carrier Y.carrier).carrier := hA
    have hB' : (z, t) ∈ (mixedProductDomain
        (Bounded.extObj (adjoinPt_append_left a b) (Bounded.fibreObject X a)).carrier
        (Bounded.extObj (adjoinPt_append_right a b) (Bounded.fibreObject Y b)).carrier).carrier := hB
    have e1 := productForm_value hc X Y (Fin.append (Fin.append a b) z ∘ shuffle n k m l) t hA'
    have e2 := productForm_value hc (Bounded.extObj (adjoinPt_append_left a b) (Bounded.fibreObject X a))
      (Bounded.extObj (adjoinPt_append_right a b) (Bounded.fibreObject Y b)) z t hB'
    refine e1.trans (Eq.trans ?_ e2.symm)
    congr 1
    · exact keyX _ _ _ _ (Prod.ext (shuffle_left a b z) rfl)
    · exact keyY _ _ _ _ (Prod.ext (shuffle_right a b z) rfl)

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- **The value of the external product** at `(a, b)` is the product of the values. -/
theorem valueAt_prodObj (X : VFObject (M := M) S (n + k)) (Y : VFObject (M := M) S (m + l))
    (a : Fin n → VF M) (b : Fin m → VF M) :
    Bounded.valueAt hc G (prodObj hc X Y) (Fin.append a b) =
      Bounded.baseChangeKRC hc G (adjoinPt_append_left a b) (Bounded.valueAt hc G X a) *
        Bounded.baseChangeKRC hc G (adjoinPt_append_right a b) (Bounded.valueAt hc G Y b) := by
  show Bounded.toKRC hc G _ (Bounded.cls hc (Bounded.fibreObject (prodObj hc X Y) (Fin.append a b))) =
    Bounded.toKRC hc G _ (Bounded.baseChange hc G _ (Bounded.cls hc (Bounded.fibreObject X a))) *
      Bounded.toKRC hc G _ (Bounded.baseChange hc G _ (Bounded.cls hc (Bounded.fibreObject Y b)))
  rw [Bounded.baseChange_cls, Bounded.baseChange_cls, ← map_mul, fibreObject_prodObj]
  exact congrArg _ (ringClass_product G hc _ _ _)

end ProdObj

/-! ### Over a setting -/

section Settings

variable (S : Setting M) {n m : ℕ}

local notation "G" => ModelValueGroup M

/-- The class of the external product is the product of the classes. -/
theorem integral_prodObj {k l : ℕ} (X : VFObject (M := M) (S.C.base : Set M) (n + k))
    (Y : VFObject (M := M) (S.C.base : Set M) (m + l)) :
    Bounded.integral S.hc G (n := n + m) (k := k + l) (prodObj S.hc X Y) =
      Bounded.integral S.hc G (n := n) (k := k) X * Bounded.integral S.hc G (n := m) (k := l) Y := by
  have hiso := Bounded.permObj_iso_cast S.one_mem_base S.neg_one_mem_base S.zero_mem_base G S.C.model00
    S.hc S.C.uncountable S.C.saturated modelValued_compatible S.C.small S.nontrivialGamma
    (shuffle n k m l) (by omega) (VFObject.product S.hc X Y)
  show Bounded.toKRC S.hc G _ (Bounded.cls S.hc (prodObj S.hc X Y)) =
    Bounded.toKRC S.hc G _ (Bounded.cls S.hc X) * Bounded.toKRC S.hc G _ (Bounded.cls S.hc Y)
  rw [← map_mul]
  refine congrArg _ ?_
  show ringClass G S.hc _ (Bounded.permObj (shuffle n k m l) (VFObject.product S.hc X Y)) = _
  rw [← ringClass_iso G S.hc _ hiso, ringClass_cast]
  exact ringClass_product G S.hc _ _ _

/-- The product of two terms. -/
def prodHom (X : Bounded.HomRep (M := M) (S.C.base : Set M) n) (Y : Bounded.HomRep (M := M) (S.C.base : Set M) m) :
    Bounded.HomRep (M := M) (S.C.base : Set M) (n + m) :=
  ⟨X.1 + Y.1, prodObj S.hc X.2 Y.2⟩

/-- All products of a term of `L` with a term of `L'`. -/
def prodList (L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n))
    (L' : List (Bounded.HomRep (M := M) (S.C.base : Set M) m)) :
    List (Bounded.HomRep (M := M) (S.C.base : Set M) (n + m)) :=
  L.flatMap (fun X => L'.map (fun Y => prodHom S X Y))

theorem prodList_value (L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n))
    (L' : List (Bounded.HomRep (M := M) (S.C.base : Set M) m)) (a : Fin n → VF M) (b : Fin m → VF M) :
    ((prodList S L L').map fun Z => Bounded.valueAt S.hc G Z.2 (Fin.append a b)).sum =
      Bounded.baseChangeKRC S.hc G (adjoinPt_append_left a b) (L.map fun X => Bounded.valueAt S.hc G X.2 a).sum *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right a b)
          (L'.map fun Y => Bounded.valueAt S.hc G Y.2 b).sum := by
  induction L with
  | nil => simp [prodList]
  | cons X L ih =>
    have e : prodList S (X :: L) L' = L'.map (fun Y => prodHom S X Y) ++ prodList S L L' := by
      simp [prodList]
    rw [e, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, map_add, add_mul]
    congr 1
    rw [map_list_sum, List.map_map, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun Y _ => ?_)
    exact valueAt_prodObj S.hc G X.2 Y.2 a b

theorem prodList_integral (L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n))
    (L' : List (Bounded.HomRep (M := M) (S.C.base : Set M) m)) :
    ((prodList S L L').map fun Z => Bounded.integral S.hc G Z.2).sum =
      (L.map fun X => Bounded.integral S.hc G X.2).sum * (L'.map fun Y => Bounded.integral S.hc G Y.2).sum := by
  induction L with
  | nil => simp [prodList]
  | cons X L ih =>
    have e : prodList S (X :: L) L' = L'.map (fun Y => prodHom S X Y) ++ prodList S L L' := by
      simp [prodList]
    rw [e, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, add_mul]
    congr 1
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun Y _ => ?_)
    exact integral_prodObj S X.2 Y.2

/-- The external product of two representatives. -/
def prodRep (R : Bounded.Rep (M := M) (S.C.base : Set M) n) (R' : Bounded.Rep (M := M) (S.C.base : Set M) m) :
    Bounded.Rep (M := M) (S.C.base : Set M) (n + m) :=
  ⟨prodList S R.pos R'.pos ++ prodList S R.neg R'.neg, prodList S R.pos R'.neg ++ prodList S R.neg R'.pos⟩

theorem prodRep_value (R : Bounded.Rep (M := M) (S.C.base : Set M) n) (R' : Bounded.Rep (M := M) (S.C.base : Set M) m)
    (a : Fin n → VF M) (b : Fin m → VF M) :
    (prodRep S R R').value S.hc G (Fin.append a b) =
      Bounded.baseChangeKRC S.hc G (adjoinPt_append_left a b) (R.value S.hc G a) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right a b) (R'.value S.hc G b) := by
  show ((prodList S R.pos R'.pos ++ prodList S R.neg R'.neg).map
        fun Z => Bounded.valueAt S.hc G Z.2 (Fin.append a b)).sum -
      ((prodList S R.pos R'.neg ++ prodList S R.neg R'.pos).map
        fun Z => Bounded.valueAt S.hc G Z.2 (Fin.append a b)).sum =
    Bounded.baseChangeKRC S.hc G _ ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 a).sum -
        (R.neg.map fun X => Bounded.valueAt S.hc G X.2 a).sum) *
      Bounded.baseChangeKRC S.hc G _ ((R'.pos.map fun X => Bounded.valueAt S.hc G X.2 b).sum -
        (R'.neg.map fun X => Bounded.valueAt S.hc G X.2 b).sum)
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, prodList_value, prodList_value,
    prodList_value, prodList_value, map_sub, map_sub]
  ring

theorem prodRep_integral (R : Bounded.Rep (M := M) (S.C.base : Set M) n)
    (R' : Bounded.Rep (M := M) (S.C.base : Set M) m) :
    (prodRep S R R').integral S.hc G = R.integral S.hc G * R'.integral S.hc G := by
  show ((prodList S R.pos R'.pos ++ prodList S R.neg R'.neg).map fun Z => Bounded.integral S.hc G Z.2).sum -
      ((prodList S R.pos R'.neg ++ prodList S R.neg R'.pos).map fun Z => Bounded.integral S.hc G Z.2).sum =
    ((R.pos.map fun X => Bounded.integral S.hc G X.2).sum - (R.neg.map fun X => Bounded.integral S.hc G X.2).sum) *
      ((R'.pos.map fun X => Bounded.integral S.hc G X.2).sum - (R'.neg.map fun X => Bounded.integral S.hc G X.2).sum)
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, prodList_integral, prodList_integral,
    prodList_integral, prodList_integral]
  ring

/-- Every point of `VFⁿ⁺ᵐ` is a concatenation. -/
theorem exists_append (p : Fin (n + m) → VF M) : ∃ (a : Fin n → VF M) (b : Fin m → VF M), p = Fin.append a b :=
  ⟨p ∘ Fin.castAdd m, p ∘ Fin.natAdd n, (Fin.append_castAdd_natAdd (f := p)).symm⟩

/-- **The external product** `(a, b) ↦ f(a) g(b)` of two functions. -/
def prodFun (f : S.Fun n) (g : S.Fun m) : S.Fun (n + m) :=
  Quotient.map₂ (prodRep S) (fun R₁ R₂ h R₁' R₂' h' p => by
    obtain ⟨a, b, rfl⟩ := exists_append p
    show (prodRep S R₁ R₁').value S.hc G (Fin.append a b) = (prodRep S R₂ R₂').value S.hc G (Fin.append a b)
    rw [prodRep_value, prodRep_value, h a, h' b]) f g

variable {S}

/-- **The value of the external product** at `(a, b)`. -/
theorem prodFun_value (f : S.Fun n) (g : S.Fun m) (a : Fin n → VF M) (b : Fin m → VF M) :
    Setting.Fun.value S (prodFun S f g) (Fin.append a b) =
      Bounded.baseChangeKRC S.hc G (adjoinPt_append_left a b) (Setting.Fun.value S f a) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right a b) (Setting.Fun.value S g b) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  induction g using Quotient.inductionOn with | _ R' => ?_
  exact prodRep_value S R R' a b

/-- **Fubini for products**: `∫ f(a) g(b) = (∫ f)(∫ g)`. -/
theorem prodFun_integral (f : S.Fun n) (g : S.Fun m) :
    Setting.Fun.integral S (prodFun S f g) = Setting.Fun.integral S f * Setting.Fun.integral S g := by
  induction f using Quotient.inductionOn with | _ R => ?_
  induction g using Quotient.inductionOn with | _ R' => ?_
  exact prodRep_integral S R R'

theorem prodFun_add_left (f f' : S.Fun n) (g : S.Fun m) :
    prodFun S (f + f') g = prodFun S f g + prodFun S f' g := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨a, b, rfl⟩ := exists_append p
  rw [Setting.Fun.value_add, prodFun_value, prodFun_value, prodFun_value, Setting.Fun.value_add, map_add, add_mul]

theorem prodFun_add_right (f : S.Fun n) (g g' : S.Fun m) :
    prodFun S f (g + g') = prodFun S f g + prodFun S f g' := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨a, b, rfl⟩ := exists_append p
  rw [Setting.Fun.value_add, prodFun_value, prodFun_value, prodFun_value, Setting.Fun.value_add, map_add, mul_add]

end Settings

end FourierSection3.Bdd
