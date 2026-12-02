import FourierSection2.BoundedFieldGenerated
import FourierSection2.BoundedCosetCentres

/-!
# Global representatives

A bounded representative is a proper invariant set, so it cannot describe a family on all of `VFⁿ`,
or a family in a radius `c ≠ 0`. A *global* representative is a definable set with a `Γ`-form and no
condition of properness; only its truncations to suitable domains of the parameters are objects of
`μ_Γ VF^⋄`.

* `GObj S n`: a definable subset of `VFⁿ × RVˡ` over `S` with a definable `Γ`-form.
* `X.ProperOn hST B hB`: for `X : GObj S (n + k)`, a base `T ⊇ S` and a set `B ⊆ VFⁿ` definable over
  `T`, the part of `X` over `B` is an object over `T`; `X.trunc hc hST B hB` is that object (the
  empty object when `X` is not proper on `B`).
* `X.ProperAt a`: the fibre of `X` at `a ∈ VFⁿ` is an object over `S⟨a⟩`; `X.valueAt hc G a` is its
  class in `KRC^⋄_a` (`0` when the fibre is not an object).
* `GObj.valueAt_trunc`: at a point of `B` the value of the truncation is the base change of the
  value of `X`; `GObj.valueAt_trunc_of_not_mem`: off `B` it is `0`. So the value of a truncation at a
  point does not depend on the domain, and commutes with base change.
* `GRep S n`: finite formal sums of global objects with signs; `GRep.trunc`, `GRep.value`, with
  `GRep.value_trunc`, `GRep.value_trunc_of_not_mem`, `GRep.value_trunc_indep`,
  `GRep.value_trunc_base`.
* `GObj.VSymm`, `GRep.VSymm`: for a family in the variables `(c, x)`, the set and the form depend on
  the radius variable `c` only through `v(c)`; `GRep.value_vsymm`: then the values at `(c, x)` and
  `(c', x)` with `v(c) = v(c')` have the same image over the union of the two bases.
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
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section6.TransportedForms
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Global objects -/

/-- **A global object**: a definable subset of `VFⁿ × RVˡ` over `S` with a definable `Γ`-form. -/
structure GObj (S : Set M) (n : ℕ) where
  labels : ℕ
  carrier : DefSet (rawMixedSpace (M := M) n labels) S
  form : Map carrier (DefSet.univ (rawGammaPresentation (M := M)) S)

/-- An object of `μ_Γ VF^⋄`, as a global object. -/
def GObj.ofObj {S : Set M} {n : ℕ} (A : VFObject (M := M) S n) : GObj (M := M) S n :=
  ⟨A.labels, A.carrier, A.form⟩

section Params

variable {S T : Set M} {n k r : ℕ}

/-- The first `n` coordinates of a point of `VF^{n+k}`: the parameters. -/
def paramPart (p : Fin (n + k) → VF M) : Fin n → VF M := fun i => p (Fin.castAdd k i)

omit [M ⊨ Axioms.ACVF] in
theorem paramPart_append (a : Fin n → VF M) (y : Fin k → VF M) : paramPart (Fin.append a y) = a :=
  funext fun i => Fin.append_left a y i

omit [M ⊨ Axioms.ACVF] in
/-- The set of the points whose parameters lie in a definable set is definable. -/
theorem mixed_params_definable {B : Set (Fin n → VF M)} (h : T.Definable LRV (vfValues '' B)) :
    (rawMixedSpace (M := M) (n + k) r).Definable T {p | paramPart p.1 ∈ B} := by
  have h' := h.preimage_comp (fun i : Fin n => (Sum.inl (Fin.castAdd k i) : Fin (n + k) ⊕ Fin r))
  have hu : T.Definable LRV ((rawMixedSpace (M := M) (n + k) r).preimage Set.univ) :=
    (DefSet.univ (rawMixedSpace (M := M) (n + k) r) T).definable
  have he : (rawMixedSpace (M := M) (n + k) r).preimage {p | paramPart p.1 ∈ B} =
      (rawMixedSpace (M := M) (n + k) r).preimage Set.univ ∩
        (fun g : Fin (n + k) ⊕ Fin r → M =>
          g ∘ fun i : Fin n => (Sum.inl (Fin.castAdd k i) : Fin (n + k) ⊕ Fin r)) ⁻¹' (vfValues '' B) := by
    ext z
    constructor
    · rintro ⟨hz, hp⟩
      refine ⟨⟨hz, Set.mem_univ _⟩, _, hp, ?_⟩
      have he := mixedValues_decode (M := M) ⟨z, hz⟩
      funext i
      exact congrFun he (Sum.inl (Fin.castAdd k i))
    · rintro ⟨⟨hz, -⟩, x, hx, hxz⟩
      refine ⟨hz, ?_⟩
      have he := mixedValues_decode (M := M) ⟨z, hz⟩
      have hpx : paramPart ((rawMixedSpace (M := M) (n + k) r).decode ⟨z, hz⟩).1 = x := by
        funext i
        apply Subtype.ext
        exact (congrFun he (Sum.inl (Fin.castAdd k i))).trans (congrFun hxz i).symm
      show paramPart _ ∈ B
      rw [hpx]
      exact hx
  change T.Definable LRV ((rawMixedSpace (M := M) (n + k) r).preimage _)
  rw [he]
  exact hu.inter h'

end Params

/-! ### Truncations -/

section Trunc

variable {S T : Set M} {n k : ℕ}

/-- The part of a global object over a definable set `B` of parameters, over a base `T ⊇ S`. -/
def GObj.truncSet (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) : DefSet (rawMixedSpace (M := M) (n + k) X.labels) T :=
  ⟨{p | p ∈ X.carrier.carrier ∧ paramPart p.1 ∈ B},
    (X.carrier.definable.mono _ hST).inter _ (mixed_params_definable hB)⟩

/-- The form on the truncation. -/
def GObj.truncForm (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) :
    Map (X.truncSet hST B hB) (DefSet.univ (rawGammaPresentation (M := M)) T) :=
  (extendMapBase hST X.form).comp (Map.inclusion (fun p (h : p ∈ (X.truncSet hST B hB).carrier) => h.1))

theorem GObj.truncForm_value (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) (p : Mixed M (n + k) X.labels)
    (hp : p ∈ (X.truncSet hST B hB).carrier) :
    gammaMapValue (X.truncForm hST B hB) ⟨p, hp⟩ = gammaMapValue X.form ⟨p, hp.1⟩ := rfl

/-- **`X` is proper on `B`** over `T`: the part of `X` over `B` is an object of `μ_Γ VF^⋄` over `T`. -/
structure GObj.ProperOn (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) : Prop where
  proper : ProperInvariant T (X.truncSet hST B hB).carrier
  formCovariant : ∀ t : Fin X.labels → RVInfinity M, ∃ α : Fin (n + k) → Gamma M, NamedRadii T t α ∧
    ∀ x y (hx : (x, t) ∈ (X.truncSet hST B hB).carrier) (hy : (y, t) ∈ (X.truncSet hST B hB).carrier),
      DiamondIntegral.Section6.Congruent α x y →
        gammaMapValue (X.truncForm hST B hB) ⟨(x, t), hx⟩ = gammaMapValue (X.truncForm hST B hB) ⟨(y, t), hy⟩
  finiteRV : ∀ x : Fin (n + k) → VF M, {t | (x, t) ∈ (X.truncSet hST B hB).carrier}.Finite

/-- The truncation of `X` to `B`, when `X` is proper on `B`. -/
def GObj.truncOf (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) (h : X.ProperOn hST B hB) : VFObject (M := M) T (n + k) where
  labels := X.labels
  carrier := X.truncSet hST B hB
  form := X.truncForm hST B hB
  proper := h.proper
  formCovariant := h.formCovariant
  finiteRV := h.finiteRV

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- **The truncation** of `X` to `B` over `T`: an object of `μ_Γ VF^⋄[n + k]` over `T` (the empty
object when `X` is not proper on `B`). -/
def GObj.trunc (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) : VFObject (M := M) T (n + k) :=
  if h : X.ProperOn hST B hB then X.truncOf hST B hB h else emptyObject (S := T) hc (n + k)

theorem GObj.trunc_eq (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) (h : X.ProperOn hST B hB) :
    X.trunc hc hST B hB = X.truncOf hST B hB h := dif_pos h

/-- Properness on `B` passes to a larger base. -/
theorem GObj.ProperOn.mono {X : GObj (M := M) S (n + k)} {hST : S ⊆ T} {B : Set (Fin n → VF M)}
    {hB : T.Definable LRV (vfValues '' B)} (h : X.ProperOn hST B hB) {T' : Set M} (hTT' : T ⊆ T') :
    X.ProperOn (hST.trans hTT') B (hB.mono hTT') :=
  ⟨h.proper.base_mono hTT', fun t => by
    obtain ⟨α, hα, hcov⟩ := h.formCovariant t
    exact ⟨α, fun i => (hα i).mono (Set.union_subset_union hTT' subset_rfl), hcov⟩, h.finiteRV⟩

/-- The truncation over a larger base is the base change of the truncation. -/
theorem GObj.extObj_truncOf (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) (h : X.ProperOn hST B hB) {T' : Set M} (hTT' : T ⊆ T') :
    extObj hTT' (X.truncOf hST B hB h) = X.truncOf (hST.trans hTT') B (hB.mono hTT') (h.mono hTT') :=
  obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)

end Trunc

/-! ### Fibres and values at points -/

section Fibre

variable {S T : Set M} {n k : ℕ}

/-- The form on the fibre of a global object at a point. -/
def GObj.fibreForm (X : GObj (M := M) S (n + k)) (a : Fin n → VF M) :
    Map (fibreSet X.carrier a) (DefSet.univ (rawGammaPresentation (M := M)) (adjoinPt S a)) :=
  (extendMapBase (subset_adjoinPt S a) X.form).comp (fibreLift X.carrier a)

theorem GObj.fibreForm_value (X : GObj (M := M) S (n + k)) (a : Fin n → VF M) (y : Fin k → VF M)
    (t : Fin X.labels → RVInfinity M) (h : (y, t) ∈ (fibreSet X.carrier a).carrier) :
    gammaMapValue (X.fibreForm a) ⟨(y, t), h⟩ = gammaMapValue X.form ⟨(Fin.append a y, t), h⟩ := rfl

/-- **`X` is proper at `a`**: the fibre of `X` at `a` is an object of `μ_Γ VF^⋄[k]` over `S⟨a⟩`. -/
structure GObj.ProperAt (X : GObj (M := M) S (n + k)) (a : Fin n → VF M) : Prop where
  proper : ProperInvariant (adjoinPt S a) (fibreSet X.carrier a).carrier
  formCovariant : ∀ t : Fin X.labels → RVInfinity M, ∃ α : Fin k → Gamma M, NamedRadii (adjoinPt S a) t α ∧
    ∀ x y (hx : (x, t) ∈ (fibreSet X.carrier a).carrier) (hy : (y, t) ∈ (fibreSet X.carrier a).carrier),
      DiamondIntegral.Section6.Congruent α x y →
        gammaMapValue (X.fibreForm a) ⟨(x, t), hx⟩ = gammaMapValue (X.fibreForm a) ⟨(y, t), hy⟩
  finiteRV : ∀ y : Fin k → VF M, {t | (y, t) ∈ (fibreSet X.carrier a).carrier}.Finite

/-- The fibre of `X` at `a`, an object over `S⟨a⟩`. -/
def GObj.fibre (X : GObj (M := M) S (n + k)) (a : Fin n → VF M) (h : X.ProperAt a) :
    VFObject (M := M) (adjoinPt S a) k where
  labels := X.labels
  carrier := fibreSet X.carrier a
  form := X.fibreForm a
  proper := h.proper
  formCovariant := h.formCovariant
  finiteRV := h.finiteRV

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- **The value of a global object at a point** `a`: the class of the fibre in `KRC^⋄_a` (`0` when
the fibre is not an object). -/
def GObj.valueAt (X : GObj (M := M) S (n + k)) (a : Fin n → VF M) : KRCD hc G (adjoinPt S a) :=
  if h : X.ProperAt a then toKRC hc G _ (cls hc (X.fibre a h)) else 0

theorem GObj.valueAt_eq (X : GObj (M := M) S (n + k)) (a : Fin n → VF M) (h : X.ProperAt a) :
    X.valueAt hc G a = toKRC hc G _ (cls hc (X.fibre a h)) := dif_pos h

omit [M ⊨ Axioms.ACVF] in
theorem adjoinPt_mono (hST : S ⊆ T) (a : Fin n → VF M) : adjoinPt S a ⊆ adjoinPt T a :=
  Set.union_subset_union_left _ hST

/-- The fibre of a truncation at a point of the domain is the base change of the fibre. -/
theorem GObj.fibreObject_truncOf (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) (h : X.ProperOn hST B hB) {a : Fin n → VF M} (ha : a ∈ B)
    (hat : X.ProperAt a) :
    fibreObject (X.truncOf hST B hB h) a = extObj (adjoinPt_mono hST a) (X.fibre a hat) :=
  obj_ext rfl (fun p => by
    show (_ ∧ paramPart (Fin.append a p.1) ∈ B) ↔ _
    rw [paramPart_append]
    exact ⟨fun h => h.1, fun h => ⟨h, ha⟩⟩) (fun _ _ _ => rfl)

variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hc hκ hs hv in
/-- A global object that is proper on `B` is proper at every point of `B`. -/
theorem GObj.ProperOn.properAt {X : GObj (M := M) S (n + k)} {hST : S ⊆ T} {B : Set (Fin n → VF M)}
    {hB : T.Definable LRV (vfValues '' B)} (h : X.ProperOn hST B hB) {a : Fin n → VF M} (ha : a ∈ B) :
    X.ProperAt a := by
  have hmem : ∀ (y : Fin k → VF M) (t : Fin X.labels → RVInfinity M),
      (y, t) ∈ (fibreSet X.carrier a).carrier → (Fin.append a y, t) ∈ (X.truncSet hST B hB).carrier :=
    fun y t hy => ⟨hy, by rw [paramPart_append]; exact ha⟩
  have hset : (fibreSet (X.truncSet hST B hB) a).carrier = (fibreSet X.carrier a).carrier := by
    ext p
    exact ⟨fun hp => hp.1, fun hp => hmem p.1 p.2 hp⟩
  have hp := fibre_proper h.proper a
  rw [hset] at hp
  have hprop : ProperInvariant (adjoinPt S a) (fibreSet X.carrier a).carrier :=
    (lemma_6_5 h00 hc hκ hs hv _ (fibreSet X.carrier a).definable hp.vfBounded hp.rvBounded).mpr
      (fun t => hp.clopen_fibres hv t)
  refine ⟨hprop, covariant_of_locallyConstant h00 hc hκ hs hv (fibreSet X.carrier a) hprop (X.fibreForm a)
    (fun t x hx => ?_), fun y => ?_⟩
  · obtain ⟨α, -, hcov⟩ := h.formCovariant t
    obtain ⟨d, hd⟩ := (Set.finite_range α).bddAbove
    refine ⟨d, fun y hy hxy => ?_⟩
    rw [X.fibreForm_value a x t hx, X.fibreForm_value a y t hy]
    refine (X.truncForm_value hST B hB _ (hmem x t hx)).symm.trans (Eq.trans ?_ (X.truncForm_value hST B hB _ (hmem y t hy)))
    exact hcov (Fin.append a x) (Fin.append a y) (hmem x t hx) (hmem y t hy) (fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using
          DiamondIntegral.Section6.Congruent.refl α (Fin.append a x) (Fin.castAdd k j)
      · simpa only [Fin.append_right] using
          lt_of_le_of_lt (show (α (Fin.natAdd n j)).val ≤ d.val from hd (Set.mem_range_self _)) (hxy j))
  · exact (h.finiteRV (Fin.append a y)).subset (fun t ht => hmem y t ht)

include h00 hκ hs hv in
/-- **The value of a truncation at a point of the domain** is the base change of the value of the
global object. -/
theorem GObj.valueAt_trunc (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) (h : X.ProperOn hST B hB) {a : Fin n → VF M} (ha : a ∈ B) :
    Bounded.valueAt hc G (X.trunc hc hST B hB) a = baseChangeKRC hc G (adjoinPt_mono hST a) (X.valueAt hc G a) := by
  have hat := h.properAt hc G h00 hκ hs hv ha
  rw [X.trunc_eq hc hST B hB h, X.valueAt_eq hc G a hat, baseChangeKRC_toKRC, baseChange_cls,
    ← X.fibreObject_truncOf hST B hB h ha hat]
  rfl

/-- **The value of a truncation off the domain** is `0`. -/
theorem GObj.valueAt_trunc_of_not_mem (X : GObj (M := M) S (n + k)) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) {a : Fin n → VF M} (ha : a ∉ B) :
    Bounded.valueAt hc G (X.trunc hc hST B hB) a = 0 := by
  by_cases h : X.ProperOn hST B hB
  · rw [X.trunc_eq hc hST B hB h]
    show toKRC hc G _ (cls hc (fibreObject (X.truncOf hST B hB h) a)) = 0
    have hE : (fibreObject (X.truncOf hST B hB h) a).carrier.carrier = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun p hp => ha (by
        have h2 : paramPart (Fin.append a p.1) ∈ B := hp.2
        rwa [paramPart_append] at h2))
    rw [cls_of_empty hc G _ hE, map_zero]
  · rw [GObj.trunc, dif_neg h]
    exact valueAt_empty hc G a

end Fibre

/-! ### Global representatives -/

/-- A homogeneous global representative on `VFⁿ` over `S`: a degree `k` and a global object in
`n + k` coordinates. -/
abbrev GHomRep (S : Set M) (n : ℕ) := Σ k, GObj (M := M) S (n + k)

/-- **A global representative**: a finite formal sum of homogeneous global representatives with
signs. -/
structure GRep (S : Set M) (n : ℕ) where
  pos : List (GHomRep (M := M) S n)
  neg : List (GHomRep (M := M) S n)

section GRepBasic

variable {S T : Set M} {n : ℕ}

/-- A representative, as a global representative. -/
def GRep.ofRep (R : Rep (M := M) S n) : GRep (M := M) S n :=
  ⟨R.pos.map fun X => ⟨X.1, GObj.ofObj X.2⟩, R.neg.map fun X => ⟨X.1, GObj.ofObj X.2⟩⟩

/-- The sum of two global representatives. -/
def GRep.add (R R' : GRep (M := M) S n) : GRep (M := M) S n := ⟨R.pos ++ R'.pos, R.neg ++ R'.neg⟩

/-- The opposite of a global representative. -/
def GRep.opp (R : GRep (M := M) S n) : GRep (M := M) S n := ⟨R.neg, R.pos⟩

/-- `R` is proper on `B` over `T`. -/
def GRep.ProperOn (R : GRep (M := M) S n) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) : Prop :=
  (∀ X ∈ R.pos, X.2.ProperOn hST B hB) ∧ ∀ X ∈ R.neg, X.2.ProperOn hST B hB

/-- `R` is proper at the point `a`. -/
def GRep.ProperAt (R : GRep (M := M) S n) (a : Fin n → VF M) : Prop :=
  (∀ X ∈ R.pos, X.2.ProperAt a) ∧ ∀ X ∈ R.neg, X.2.ProperAt a

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- **The truncation** of a global representative to `B` over `T`. -/
def GRep.trunc (R : GRep (M := M) S n) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) : Rep (M := M) T n :=
  ⟨R.pos.map fun X => ⟨X.1, X.2.trunc hc hST B hB⟩, R.neg.map fun X => ⟨X.1, X.2.trunc hc hST B hB⟩⟩

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- **The value of a global representative at a point.** -/
def GRep.value (R : GRep (M := M) S n) (a : Fin n → VF M) : KRCD hc G (adjoinPt S a) :=
  (R.pos.map fun X => X.2.valueAt hc G a).sum - (R.neg.map fun X => X.2.valueAt hc G a).sum

theorem GRep.value_add (R R' : GRep (M := M) S n) (a : Fin n → VF M) :
    (R.add R').value hc G a = R.value hc G a + R'.value hc G a := by
  simp only [GRep.value, GRep.add, List.map_append, List.sum_append]
  abel

theorem GRep.value_opp (R : GRep (M := M) S n) (a : Fin n → VF M) :
    R.opp.value hc G a = -R.value hc G a := by
  simp only [GRep.value, GRep.opp, neg_sub]

omit [M ⊨ Axioms.ACVF] in
/-- Sums of two lists of terms that correspond under two ring homomorphisms. -/
theorem sum_map_hom₂ {α A A₁ A₂ : Type} [NonAssocSemiring A] [NonAssocSemiring A₁] [NonAssocSemiring A₂]
    (φ₁ : A₁ →+* A) (φ₂ : A₂ →+* A) (l : List α) (g₁ : α → A₁) (g₂ : α → A₂)
    (h : ∀ x ∈ l, φ₁ (g₁ x) = φ₂ (g₂ x)) : φ₁ (l.map g₁).sum = φ₂ (l.map g₂).sum := by
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left h)

variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hκ hs hv in
/-- **The value of a truncation at a point of the domain** is the base change of the value of the
global representative. -/
theorem GRep.value_trunc (R : GRep (M := M) S n) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) (h : R.ProperOn hST B hB) {a : Fin n → VF M} (ha : a ∈ B) :
    (R.trunc hc hST B hB).value hc G a = baseChangeKRC hc G (adjoinPt_mono hST a) (R.value hc G a) := by
  have key : ∀ l : List (GHomRep (M := M) S n), (∀ X ∈ l, X.2.ProperOn hST B hB) →
      ((l.map fun X => (⟨X.1, X.2.trunc hc hST B hB⟩ : HomRep (M := M) T n)).map
          fun X => Bounded.valueAt hc G X.2 a).sum =
        baseChangeKRC hc G (adjoinPt_mono hST a) (l.map fun X => X.2.valueAt hc G a).sum := by
    intro l hl
    rw [map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left
      (fun X hX => X.2.valueAt_trunc hc G h00 hκ hs hv hST B hB (hl X hX) ha))
  rw [GRep.value, map_sub, ← key R.pos h.1, ← key R.neg h.2]
  rfl

/-- **The value of a truncation off the domain** is `0`. -/
theorem GRep.value_trunc_of_not_mem (R : GRep (M := M) S n) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) {a : Fin n → VF M} (ha : a ∉ B) :
    (R.trunc hc hST B hB).value hc G a = 0 := by
  have key : ∀ l : List (GHomRep (M := M) S n),
      ((l.map fun X => (⟨X.1, X.2.trunc hc hST B hB⟩ : HomRep (M := M) T n)).map
          fun X => Bounded.valueAt hc G X.2 a).sum = 0 := by
    intro l
    rw [List.map_map]
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨X, -, rfl⟩ := List.mem_map.mp hx
    exact X.2.valueAt_trunc_of_not_mem hc G hST B hB ha
  show ((R.pos.map fun X => (⟨X.1, X.2.trunc hc hST B hB⟩ : HomRep (M := M) T n)).map
        fun X => Bounded.valueAt hc G X.2 a).sum -
      ((R.neg.map fun X => (⟨X.1, X.2.trunc hc hST B hB⟩ : HomRep (M := M) T n)).map
        fun X => Bounded.valueAt hc G X.2 a).sum = 0
  rw [key R.pos, key R.neg, sub_zero]

include h00 hκ hs hv in
/-- **The value of a truncation at a point does not depend on the domain.** -/
theorem GRep.value_trunc_indep (R : GRep (M := M) S n) (hST : S ⊆ T) (B B' : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) (hB' : T.Definable LRV (vfValues '' B'))
    (h : R.ProperOn hST B hB) (h' : R.ProperOn hST B' hB') {a : Fin n → VF M} (ha : a ∈ B) (ha' : a ∈ B') :
    (R.trunc hc hST B hB).value hc G a = (R.trunc hc hST B' hB').value hc G a := by
  rw [R.value_trunc hc G h00 hκ hs hv hST B hB h ha, R.value_trunc hc G h00 hκ hs hv hST B' hB' h' ha']

theorem GRep.ProperOn.mono {R : GRep (M := M) S n} {hST : S ⊆ T} {B : Set (Fin n → VF M)}
    {hB : T.Definable LRV (vfValues '' B)} (h : R.ProperOn hST B hB) {T' : Set M} (hTT' : T ⊆ T') :
    R.ProperOn (hST.trans hTT') B (hB.mono hTT') :=
  ⟨fun X hX => (h.1 X hX).mono hTT', fun X hX => (h.2 X hX).mono hTT'⟩

include h00 hκ hs hv in
/-- **Truncation commutes with base change**, at the level of values. -/
theorem GRep.value_trunc_base (R : GRep (M := M) S n) (hST : S ⊆ T) (B : Set (Fin n → VF M))
    (hB : T.Definable LRV (vfValues '' B)) (h : R.ProperOn hST B hB) {T' : Set M} (hTT' : T ⊆ T')
    (a : Fin n → VF M) :
    (R.trunc hc (hST.trans hTT') B (hB.mono hTT')).value hc G a =
      baseChangeKRC hc G (adjoinPt_mono hTT' a) ((R.trunc hc hST B hB).value hc G a) := by
  by_cases ha : a ∈ B
  · rw [R.value_trunc hc G h00 hκ hs hv hST B hB h ha,
      R.value_trunc hc G h00 hκ hs hv (hST.trans hTT') B (hB.mono hTT') (h.mono hTT') ha, baseChangeKRC_comp]
  · rw [R.value_trunc_of_not_mem hc G hST B hB ha,
      R.value_trunc_of_not_mem hc G (hST.trans hTT') B (hB.mono hTT') ha, map_zero]

end GRepBasic

/-! ### Symmetry in a radius variable -/

section VSymm

variable {S : Set M} {n k : ℕ}

/-- The point `(c, x)` of `VF^{1+n}`: a radius variable and `n` space variables. -/
def radPt (c : VF M) (x : Fin n → VF M) : Fin (1 + n) → VF M := Fin.append (fun _ : Fin 1 => c) x

omit [M ⊨ Axioms.ACVF] in
@[simp] theorem radPt_zero (c : VF M) (x : Fin n → VF M) : radPt c x (Fin.castAdd n 0) = c :=
  Fin.append_left _ _ _

omit [M ⊨ Axioms.ACVF] in
@[simp] theorem radPt_succ (c : VF M) (x : Fin n → VF M) (i : Fin n) : radPt c x (Fin.natAdd 1 i) = x i :=
  Fin.append_right _ _ _

/-- **Symmetry in the radius variable**: the set and the form of a family in the variables `(c, x)`
depend on `c` only through `v(c)`. -/
def GObj.VSymm (X : GObj (M := M) S (1 + n + k)) : Prop :=
  ∀ (c c' : VF M), vfValue c = vfValue c' → ∀ (x : Fin n → VF M) (y : Fin k → VF M)
    (t : Fin X.labels → RVInfinity M),
    ((Fin.append (radPt c x) y, t) ∈ X.carrier.carrier ↔ (Fin.append (radPt c' x) y, t) ∈ X.carrier.carrier) ∧
    ∀ (h : (Fin.append (radPt c x) y, t) ∈ X.carrier.carrier)
      (h' : (Fin.append (radPt c' x) y, t) ∈ X.carrier.carrier),
      gammaMapValue X.form ⟨_, h⟩ = gammaMapValue X.form ⟨_, h'⟩

/-- Symmetry in the radius variable, for a global representative. -/
def GRep.VSymm (R : GRep (M := M) S (1 + n)) : Prop :=
  (∀ X ∈ R.pos, X.2.VSymm) ∧ ∀ X ∈ R.neg, X.2.VSymm

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- For a family that is symmetric in the radius, the values at `(c, x)` and `(c', x)` with
`v(c) = v(c')` have the same image over the union of the two bases. -/
theorem GObj.valueAt_vsymm (X : GObj (M := M) S (1 + n + k)) (hX : X.VSymm) {c c' : VF M}
    (hcc : vfValue c = vfValue c') (x : Fin n → VF M) (h : X.ProperAt (radPt c x))
    (h' : X.ProperAt (radPt c' x)) :
    baseChangeKRC hc G (Set.subset_union_left (t := adjoinPt S (radPt c' x))) (X.valueAt hc G (radPt c x)) =
      baseChangeKRC hc G (Set.subset_union_right (s := adjoinPt S (radPt c x))) (X.valueAt hc G (radPt c' x)) := by
  rw [X.valueAt_eq hc G _ h, X.valueAt_eq hc G _ h', baseChangeKRC_toKRC, baseChangeKRC_toKRC, baseChange_cls,
    baseChange_cls]
  have he : extObj (Set.subset_union_left (t := adjoinPt S (radPt c' x))) (X.fibre (radPt c x) h) =
      extObj (Set.subset_union_right (s := adjoinPt S (radPt c x))) (X.fibre (radPt c' x) h') :=
    obj_ext rfl (fun p => (hX c c' hcc x p.1 p.2).1) (fun p hA hB => (hX c c' hcc x p.1 p.2).2 hA hB)
  rw [he]

/-- For a global representative that is symmetric in the radius and proper at both points, the
values at `(c, x)` and `(c', x)` with `v(c) = v(c')` have the same image over the union of the two
bases. -/
theorem GRep.value_vsymm (R : GRep (M := M) S (1 + n)) (hR : R.VSymm) {c c' : VF M}
    (hcc : vfValue c = vfValue c') (x : Fin n → VF M) (h : R.ProperAt (radPt c x))
    (h' : R.ProperAt (radPt c' x)) :
    baseChangeKRC hc G (Set.subset_union_left (t := adjoinPt S (radPt c' x))) (R.value hc G (radPt c x)) =
      baseChangeKRC hc G (Set.subset_union_right (s := adjoinPt S (radPt c x))) (R.value hc G (radPt c' x)) := by
  rw [GRep.value, GRep.value, map_sub, map_sub,
    sum_map_hom₂ _ _ R.pos _ _ (fun X hX => X.2.valueAt_vsymm hc G (hR.1 X hX) hcc x (h.1 X hX) (h'.1 X hX)),
    sum_map_hom₂ _ _ R.neg _ _ (fun X hX => X.2.valueAt_vsymm hc G (hR.2 X hX) hcc x (h.2 X hX) (h'.2 X hX))]

end VSymm

end FourierSection2.Bounded
