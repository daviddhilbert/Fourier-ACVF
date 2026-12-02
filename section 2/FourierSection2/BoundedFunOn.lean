import FourierSection2.BoundedAffine
import FubiniTheorems.Prerequisites.Definability.GammaSuprema

/-!
# Functions on a definable set, and the bound of the support

* `HomRep.Inside A X`, `Rep.Inside A R`: the fibres of the terms of `R` at the points outside
  `A ⊆ VFⁿ` are empty, that is, the representative lies over `A`. Then `R` vanishes outside `A`
  (`Rep.value_eq_zero_of_inside`). Sums, opposites, products, products with objects, transports and
  partial integrals keep representatives inside the corresponding sets.
* Over the base of a setting: `Setting.funOn A`, **the functions on `A`**: the `KRC^⋄`-submodule of
  the functions on `VFⁿ` that have a representative over `A`; it is closed under products
  (`Setting.Fun.InsideOn.mul`). `Setting.lemmaA_on`: **Lemma A on `A`** (representatives over `A`
  with the same values at the points of `A` have the same integral), and the integral
  `Setting.Fun.integralOn A`, a homomorphism of `KRC^⋄`-modules.
* `Setting.Fun.InsideOn.affine`, `Setting.Fun.InsideOn.jcb`: the transport along `φ(x) = L x + w`
  maps functions on `A` to functions on `φ(A)`; `Setting.Fun.InsideOn.pint`: the partial integral maps
  functions on `A` to functions on the projection of `A`.
* `Bounded.exists_named_lower_bound`: the `VF`-coordinates of an object have a lower bound
  definable over the base. Hence **`Setting.Fun.exists_support_bound`: every function vanishes
  outside `𝔬(0, γ)ⁿ` for some `γ ∈ Γ(S)`.**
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
open DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing
open scoped Matrix

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Representatives over a set -/

section Inside

variable {T : Set M} {n : ℕ}

/-- **The term `X` lies over `A`**: its fibres at the points outside `A` are empty. -/
def HomRep.Inside (A : Set (Fin n → VF M)) (X : HomRep (M := M) T n) : Prop :=
  ∀ a, a ∉ A → (fibreObject X.2 a).carrier.carrier = ∅

/-- **The representative `R` lies over `A`.** -/
def Rep.Inside (A : Set (Fin n → VF M)) (R : Rep (M := M) T n) : Prop :=
  (∀ X ∈ R.pos, X.Inside A) ∧ ∀ X ∈ R.neg, X.Inside A

theorem HomRep.Inside.mono {A B : Set (Fin n → VF M)} (hAB : A ⊆ B) {X : HomRep (M := M) T n}
    (h : X.Inside A) : X.Inside B := fun a ha => h a (fun h' => ha (hAB h'))

theorem Rep.Inside.mono {A B : Set (Fin n → VF M)} (hAB : A ⊆ B) {R : Rep (M := M) T n} (h : R.Inside A) :
    R.Inside B :=
  ⟨fun X hX => (h.1 X hX).mono hAB, fun X hX => (h.2 X hX).mono hAB⟩

theorem Rep.inside_zero (A : Set (Fin n → VF M)) : (Rep.zero : Rep (M := M) T n).Inside A :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem Rep.Inside.add {A : Set (Fin n → VF M)} {R R' : Rep (M := M) T n} (h : R.Inside A) (h' : R'.Inside A) :
    (R.add R').Inside A :=
  ⟨fun X hX => (List.mem_append.mp hX).elim (h.1 X) (h'.1 X),
    fun X hX => (List.mem_append.mp hX).elim (h.2 X) (h'.2 X)⟩

theorem Rep.Inside.opp {A : Set (Fin n → VF M)} {R : Rep (M := M) T n} (h : R.Inside A) : R.opp.Inside A :=
  ⟨h.2, h.1⟩

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

theorem valueAt_eq_zero_of_empty {k : ℕ} (X : VFObject (M := M) T (n + k)) (a : Fin n → VF M)
    (h : (fibreObject X a).carrier.carrier = ∅) : valueAt hc G X a = 0 := by
  show toKRC hc G _ (cls hc (fibreObject X a)) = 0
  rw [cls_of_empty hc G _ h, map_zero]

/-- **A representative over `A` vanishes outside `A`.** -/
theorem Rep.value_eq_zero_of_inside {A : Set (Fin n → VF M)} {R : Rep (M := M) T n} (hR : R.Inside A)
    (a : Fin n → VF M) (ha : a ∉ A) : R.value hc G a = 0 := by
  have e : ∀ L : List (HomRep (M := M) T n), (∀ X ∈ L, HomRep.Inside A X) →
      (L.map fun X => valueAt hc G X.2 a).sum = 0 := by
    intro L hL
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hx
    exact valueAt_eq_zero_of_empty hc G X.2 a (hL X hX a ha)
  rw [Rep.value, e _ hR.1, e _ hR.2, sub_zero]

/-- If every term has an empty fibre at `a`, the value at `a` is `0`. -/
theorem Rep.value_eq_zero_of_fibres_empty {R : Rep (M := M) T n} (a : Fin n → VF M)
    (h : ∀ X ∈ R.pos ++ R.neg, (fibreObject X.2 a).carrier.carrier = ∅) : R.value hc G a = 0 := by
  have e : ∀ L : List (HomRep (M := M) T n), (∀ X ∈ L, (fibreObject X.2 a).carrier.carrier = ∅) →
      (L.map fun X => valueAt hc G X.2 a).sum = 0 := by
    intro L hL
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hx
    exact valueAt_eq_zero_of_empty hc G X.2 a (hL X hX)
  rw [Rep.value, e _ (fun X hX => h X (List.mem_append_left _ hX)),
    e _ (fun X hX => h X (List.mem_append_right _ hX)), sub_zero]

/-- Products with an object stay over `A`. -/
theorem HomRep.Inside.mulObj {A : Set (Fin n → VF M)} {d : ℕ} (U : VFObject (M := M) T d)
    {X : HomRep (M := M) T n} (h : X.Inside A) : (HomRep.mulObj hc U X).Inside A := by
  intro a ha
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  have e : fibreObject (Bounded.mulObj hc X.2 U) a = permObj (finCongr (rfl : X.1 + d = X.1 + d))
      (VFObject.product hc (fibreObject X.2 a) (extObj (subset_adjoinPt T a) U)) :=
    fibreObject_product hc X.2 U (Nat.add_assoc n X.1 d) rfl a
  have hp' := (obj_eq_carrier e p).mp hp
  have hp'' : ((p.1 ∘ finCongr (rfl : X.1 + d = X.1 + d), p.2 ∘ Fin.cast (congrArg VFObject.labels e).symm) :
      Mixed M (X.1 + d) _) ∈ (mixedProductDomain (fibreObject X.2 a).carrier
        (extObj (subset_adjoinPt T a) U).carrier).carrier := hp'
  rw [mem_mixedProductDomain] at hp''
  have h0 := h a ha
  rw [h0] at hp''
  exact hp''.1

theorem Rep.Inside.mulObj {A : Set (Fin n → VF M)} {d : ℕ} (U : VFObject (M := M) T d) {R : Rep (M := M) T n}
    (h : R.Inside A) : (Rep.mulObj hc U R).Inside A := by
  refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    exact (h.1 X hX).mulObj hc U
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    exact (h.2 X hX).mulObj hc U

/-- Partial integrals of terms over `A` lie over the projection of `A`. -/
theorem HomRep.Inside.pint {m : ℕ} {A : Set (Fin (n + m) → VF M)} {X : HomRep (M := M) T (n + m)}
    (h : X.Inside A) : (HomRep.pint X).Inside {a | ∃ b : Fin m → VF M, Fin.append a b ∈ A} := by
  intro a ha
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  have hp' : ((Fin.append a p.1 ∘ finCongr (Nat.add_assoc n m X.1), p.2) : Mixed M ((n + m) + X.1) X.2.labels) ∈
      X.2.carrier.carrier := hp
  have e : Fin.append a p.1 ∘ finCongr (Nat.add_assoc n m X.1) =
      Fin.append (Fin.append a (p.1 ∘ Fin.castAdd X.1)) (p.1 ∘ Fin.natAdd m) := by
    conv_lhs => rw [← Fin.append_castAdd_natAdd (f := p.1)]
    exact (Fin.append_assoc a _ _).symm
  rw [e] at hp'
  have hnot : Fin.append a (p.1 ∘ Fin.castAdd X.1) ∉ A := fun hA => ha ⟨_, hA⟩
  have h0 := h _ hnot
  have hmem : ((p.1 ∘ Fin.natAdd m, p.2) : Mixed M X.1 X.2.labels) ∈
      (fibreObject X.2 (Fin.append a (p.1 ∘ Fin.castAdd X.1))).carrier.carrier := hp'
  rw [h0] at hmem
  exact hmem

theorem Rep.Inside.pint {m : ℕ} {A : Set (Fin (n + m) → VF M)} {R : Rep (M := M) T (n + m)} (h : R.Inside A) :
    (Rep.pint R).Inside {a | ∃ b : Fin m → VF M, Fin.append a b ∈ A} := by
  refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    exact (h.1 X hX).pint
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    exact (h.2 X hX).pint

/-- Transported terms over `A` lie over `{y | pt y ∈ A}`. -/
theorem HomRep.Inside.push (τ : Transport (M := M) T n) {A : Set (Fin n → VF M)} {X : HomRep (M := M) T n}
    (h : X.Inside A) : (HomRep.push τ X).Inside {y | τ.pt y ∈ A} := by
  intro y hy
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  have hp' := (obj_eq_carrier (τ.fibre X.1 X.2 y) p).mp hp
  have hmem : ((p.1, p.2 ∘ Fin.cast (congrArg VFObject.labels (τ.fibre X.1 X.2 y)).symm) : Mixed M X.1 X.2.labels) ∈
      (fibreObject X.2 (τ.pt y)).carrier.carrier := hp'
  rw [h _ hy] at hmem
  exact hmem

theorem Rep.Inside.push (τ : Transport (M := M) T n) {A : Set (Fin n → VF M)} {R : Rep (M := M) T n}
    (h : R.Inside A) : (Rep.push τ R).Inside {y | τ.pt y ∈ A} := by
  refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    exact (h.1 X hX).push τ
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    exact (h.2 X hX).push τ

variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- Fibre products of terms over `A` lie over `A`. -/
theorem HomRep.Inside.mul {A : Set (Fin n → VF M)} {X Y : HomRep (M := M) T n} (h : X.Inside A) :
    (HomRep.mul hc G h00 hκ hs hv X Y).Inside A := by
  intro a ha
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  have e := fibreObject_fprod h00 hc hκ hs hv X.2 Y.2 a
  have hp' := (obj_eq_carrier e p).mp hp
  have hp'' : ((p.1, p.2 ∘ Fin.cast (congrArg VFObject.labels e).symm) : Mixed M (X.1 + Y.1) _) ∈
      (mixedProductDomain (fibreObject X.2 a).carrier (fibreObject Y.2 a).carrier).carrier := hp'
  rw [mem_mixedProductDomain, h a ha] at hp''
  exact hp''.1

theorem Rep.Inside.mul {A : Set (Fin n → VF M)} {R R' : Rep (M := M) T n} (h : R.Inside A) :
    (Rep.mul hc G h00 hκ hs hv R R').Inside A := by
  have key : ∀ L L' : List (HomRep (M := M) T n), (∀ X ∈ L, X.Inside A) →
      ∀ Z ∈ mulList hc G h00 hκ hs hv L L', Z.Inside A := by
    intro L L' hL Z hZ
    obtain ⟨X, hX, hZX⟩ := List.mem_flatMap.mp hZ
    obtain ⟨Y, -, rfl⟩ := List.mem_map.mp hZX
    exact (hL X hX).mul hc G h00 hκ hs hv
  refine ⟨fun Z hZ => ?_, fun Z hZ => ?_⟩
  · rcases List.mem_append.mp hZ with hZ | hZ
    · exact key _ _ h.1 Z hZ
    · exact key _ _ h.2 Z hZ
  · rcases List.mem_append.mp hZ with hZ | hZ
    · exact key _ _ h.1 Z hZ
    · exact key _ _ h.2 Z hZ

end Inside

/-! ### A lower bound of the `VF`-coordinates definable over the base -/

section LowerBound

variable {T : Set M} {N : ℕ}

/-- The lower bounds in `Γ` of the valuations of the `VF`-coordinates of `X`. -/
def lowerBounds' (X : VFObject (M := M) T N) : Set (Gamma M) :=
  {γ | ∀ p ∈ X.carrier.carrier, ∀ i, γ.val ≤ vfValue (p.1 i)}

/-- The codes of the points of `X` together with a code `t` of `RV` and a coordinate at which `t`
is not below `rv`. -/
def badCodes (X : VFObject (M := M) T N) : Set (Fin 1 ⊕ (Fin N ⊕ Fin X.labels) → M) :=
  {u | u ∘ Sum.inr ∈ (rawMixedSpace (M := M) N X.labels).preimage X.carrier.carrier ∧
    ∃ i : Fin N, ¬ iLe (u (Sum.inl 0)) (iRv (u (Sum.inr (Sum.inl i))))}

theorem badCodes_definable (X : VFObject (M := M) T N) : T.Definable LRV (badCodes X) := by
  have h1 : T.Definable LRV {u : Fin 1 ⊕ (Fin N ⊕ Fin X.labels) → M |
      u ∘ Sum.inr ∈ (rawMixedSpace (M := M) N X.labels).preimage X.carrier.carrier} :=
    (show T.Definable LRV ((rawMixedSpace (M := M) N X.labels).preimage X.carrier.carrier) from
      X.carrier.definable).preimage_comp Sum.inr
  have h2 : T.Definable LRV {u : Fin 1 ⊕ (Fin N ⊕ Fin X.labels) → M |
      ∃ i : Fin N, ¬ iLe (u (Sum.inl 0)) (iRv (u (Sum.inr (Sum.inl i))))} := by
    have he : {u : Fin 1 ⊕ (Fin N ⊕ Fin X.labels) → M |
        ∃ i : Fin N, ¬ iLe (u (Sum.inl 0)) (iRv (u (Sum.inr (Sum.inl i))))} =
        ⋃ i : Fin N, {u | iLe (u (Sum.inl 0)) (iRv (u (Sum.inr (Sum.inl i))))}ᶜ := by
      ext u
      simp
    rw [he]
    exact Set.definable_iUnion_of_finite (fun i =>
      (rvCode_compare_definable (Set.DefinableFun.proj LRV)
        (rv_scalarCode_definable (Set.DefinableFun.proj LRV))).compl)
  exact h1.inter h2

variable (hc : CanonicalStructure.IsCanonical (M := M))

include hc in
theorem lowerBounds'_definable (X : VFObject (M := M) T N) :
    GammaParameters.GammaDefinableOverBase (⟨T, ∅⟩ : GammaParameters.Base (M := M)) (lowerBounds' X) := by
  refine (gamma_real_codes_iff hc T _).mpr ?_
  have hN : T.Definable LRV {z : Fin 1 → M | z 0 ∈ {x : M | GammaParameters.NonzeroRV x}} :=
    GammaParameters.nonzero_rv_definable T
  have h := hN.inter ((badCodes_definable X).image_comp (Sum.inl : Fin 1 → Fin 1 ⊕ (Fin N ⊕ Fin X.labels))).compl
  convert h using 1
  ext z
  constructor
  · rintro ⟨hRV, h0, hL⟩
    refine ⟨⟨hRV, h0⟩, ?_⟩
    rintro ⟨u, ⟨hu, i, hi⟩, rfl⟩
    obtain ⟨hdom, hp⟩ := hu
    let p := (rawMixedSpace (M := M) N X.labels).decode ⟨u ∘ Sum.inr, hdom⟩
    have hval : (p.1 i).val = u (Sum.inr (Sum.inl i)) :=
      congrFun (mixedValues_decode (M := M) ⟨u ∘ Sum.inr, hdom⟩) (Sum.inl i)
    have hle := hL p hp i
    apply hi
    have h3 := (Values.vrv_le_iff ⟨u (Sum.inl 0), hRV⟩ (rv M (p.1 i))).mp hle
    rwa [← hval]
  · rintro ⟨⟨hRV, h0⟩, hbad⟩
    refine ⟨hRV, h0, fun p hp i => ?_⟩
    show Values.vrv ⟨z 0, hRV⟩ ≤ Values.vrv (rv M (p.1 i))
    refine (Values.vrv_le_iff ⟨z 0, hRV⟩ (rv M (p.1 i))).mpr ?_
    by_contra hn
    refine hbad ⟨Sum.elim z (mixedValues p), ⟨⟨mixedValues_mem_domain p, ?_⟩, i, ?_⟩, rfl⟩
    · show (rawMixedSpace (M := M) N X.labels).decode ⟨mixedValues p, mixedValues_mem_domain p⟩ ∈ X.carrier.carrier
      rw [decode_mixedValues]
      exact hp
    · exact hn

variable (h00 : M ⊨ Axioms.ACVF00)

include hc h00 in
/-- **A lower bound of the `VF`-coordinates of an object, definable over the base**, given one
definable value `γ₀`. -/
theorem exists_named_lower_bound (X : VFObject (M := M) T N) {γ₀ : Gamma M} (hγ₀ : GammaNamed T γ₀) :
    ∃ c : Gamma M, GammaNamed T c ∧ ∀ p ∈ X.carrier.carrier, ∀ i, c.val ≤ vfValue (p.1 i) := by
  by_cases hz : ∃ p ∈ X.carrier.carrier, ∃ i, p.1 i ≠ 0
  · obtain ⟨p₀, hp₀, i₀, hi₀⟩ := hz
    obtain ⟨γ, hγ⟩ := X.proper.vfBounded
    have hne : (lowerBounds' X).Nonempty := ⟨γ, fun p hp i => hγ p hp i⟩
    have hbdd : BddAbove (lowerBounds' X) := ⟨finiteValue (p₀.1 i₀) hi₀, fun δ hδ => hδ p₀ hp₀ i₀⟩
    obtain ⟨c, hc', hcdef⟩ := gamma_definable_supremum h00 _ _ (lowerBounds'_definable hc X) hne hbdd
    refine ⟨c, (gamma_real_codes_iff hc T _).mp hcdef, fun p hp i => ?_⟩
    by_cases hpi : p.1 i = 0
    · rw [hpi]
      exact (gamma_lt_value_zero c).le
    · exact hc'.2 (fun δ hδ => (show δ.val ≤ (finiteValue (p.1 i) hpi).val from hδ p hp i))
  · simp only [not_exists, not_and, ne_eq, not_not] at hz
    refine ⟨γ₀, hγ₀, fun p hp i => ?_⟩
    rw [hz p hp i]
    exact (gamma_lt_value_zero γ₀).le

end LowerBound

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : Setting M) {n : ℕ}

/-! ### Functions on a set -/

/-- **`f` is a function on `A`**: it has a representative over `A`. -/
def Fun.InsideOn (A : Set (Fin n → VF M)) (f : S.Fun n) : Prop :=
  ∃ R : Bounded.Rep (M := M) (S.C.base : Set M) n, R.Inside A ∧
    Quotient.mk (Bounded.repSetoid S.hc (ModelValueGroup M) (S.C.base : Set M) n) R = f

variable {S}

/-- **A function on `A` vanishes outside `A`.** -/
theorem Fun.InsideOn.value_eq_zero {A : Set (Fin n → VF M)} {f : S.Fun n} (h : Fun.InsideOn S A f)
    (a : Fin n → VF M) (ha : a ∉ A) : Fun.value S f a = 0 := by
  obtain ⟨R, hR, rfl⟩ := h
  exact Bounded.Rep.value_eq_zero_of_inside S.hc (ModelValueGroup M) hR a ha

theorem Fun.InsideOn.mono {A B : Set (Fin n → VF M)} (hAB : A ⊆ B) {f : S.Fun n} (h : Fun.InsideOn S A f) :
    Fun.InsideOn S B f := by
  obtain ⟨R, hR, rfl⟩ := h
  exact ⟨R, hR.mono hAB, rfl⟩

theorem Fun.insideOn_zero (A : Set (Fin n → VF M)) : Fun.InsideOn S A 0 :=
  ⟨Bounded.Rep.zero, Bounded.Rep.inside_zero A, rfl⟩

theorem Fun.InsideOn.add {A : Set (Fin n → VF M)} {f g : S.Fun n} (hf : Fun.InsideOn S A f)
    (hg : Fun.InsideOn S A g) : Fun.InsideOn S A (f + g) := by
  obtain ⟨R, hR, rfl⟩ := hf
  obtain ⟨R', hR', rfl⟩ := hg
  refine ⟨R.add R', hR.add hR', Fun.ext fun a => ?_⟩
  rw [Fun.value_add]
  exact Bounded.Rep.value_add S.hc (ModelValueGroup M) R R' a

theorem Fun.InsideOn.neg {A : Set (Fin n → VF M)} {f : S.Fun n} (hf : Fun.InsideOn S A f) :
    Fun.InsideOn S A (-f) := by
  obtain ⟨R, hR, rfl⟩ := hf
  refine ⟨R.opp, hR.opp, Fun.ext fun a => ?_⟩
  rw [Fun.value_neg]
  exact Bounded.Rep.value_neg S.hc (ModelValueGroup M) R a

theorem Fun.InsideOn.smul {A : Set (Fin n → VF M)} (c : S.KRCDiamond) {f : S.Fun n} (hf : Fun.InsideOn S A f) :
    Fun.InsideOn S A (c • f) := by
  obtain ⟨x, rfl⟩ := Bounded.dehom_surjective _ c
  suffices key : ∀ f : S.Fun n, Fun.InsideOn S A f →
      Fun.InsideOn S A (Bounded.toKRC S.hc (ModelValueGroup M) _ x • f) from key f hf
  refine AddSubgroup.closure_induction
    (p := fun x _ => ∀ f : S.Fun n, Fun.InsideOn S A f →
      Fun.InsideOn S A (Bounded.toKRC S.hc (ModelValueGroup M) _ x • f))
    ?_ ?_ ?_ ?_ (Bounded.mem_closure_classSet S.hc (ModelValueGroup M) x)
  · rintro _ ⟨d, U, rfl⟩ f ⟨R, hR, rfl⟩
    refine ⟨Bounded.Rep.mulObj S.hc U R, hR.mulObj S.hc U, Fun.ext fun a => ?_⟩
    rw [Fun.smul_value]
    show (Bounded.Rep.mulObj S.hc U R).value S.hc (ModelValueGroup M) a = _
    rw [Bounded.Rep.value_mulObj, mul_comm]
    rfl
  · intro f _
    rw [map_zero, zero_smul]
    exact Fun.insideOn_zero A
  · intro x y _ _ hx hy f hf
    rw [map_add, add_smul]
    exact (hx f hf).add (hy f hf)
  · intro x _ hx f hf
    rw [map_neg, neg_smul]
    exact (hx f hf).neg

/-- **Functions on `A` are closed under products.** -/
theorem Fun.InsideOn.mul {A : Set (Fin n → VF M)} {f : S.Fun n} (hf : Fun.InsideOn S A f) (g : S.Fun n) :
    Fun.InsideOn S A (f * g) := by
  obtain ⟨R, hR, rfl⟩ := hf
  induction g using Quotient.inductionOn with | _ R' => ?_
  refine ⟨Bounded.Rep.mul S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
    modelValued_compatible R R', hR.mul S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
    modelValued_compatible, Fun.ext fun a => ?_⟩
  rw [Fun.value_mul]
  exact Bounded.Rep.value_mul S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
    modelValued_compatible R R' a

variable (S)

/-- **The functions on `A`**, a `KRC^⋄`-submodule of the functions on `VFⁿ`. -/
def funOn (A : Set (Fin n → VF M)) : Submodule S.KRCDiamond (S.Fun n) where
  carrier := {f | Fun.InsideOn S A f}
  zero_mem' := Fun.insideOn_zero A
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c _ hf => hf.smul c

/-- **The integral on `A`**, a homomorphism of `KRC^⋄`-modules. -/
def Fun.integralOn (A : Set (Fin n → VF M)) : S.funOn A →ₗ[S.KRCDiamond] S.KRCDiamond :=
  (Fun.integralLinear S n).comp (S.funOn A).subtype

/-- **Lemma A on `A`**: two representatives over `A` with the same value at every point of `A` have the
same integral. -/
theorem lemmaA_on (A : Set (Fin n → VF M)) (R R' : Bounded.Rep (M := M) (S.C.base : Set M) n)
    (hR : R.Inside A) (hR' : R'.Inside A)
    (h : ∀ a ∈ A, R.value S.hc (ModelValueGroup M) a = R'.value S.hc (ModelValueGroup M) a) :
    R.integral S.hc (ModelValueGroup M) = R'.integral S.hc (ModelValueGroup M) :=
  S.lemmaA n R R' (fun a => by
    by_cases ha : a ∈ A
    · exact h a ha
    · rw [Bounded.Rep.value_eq_zero_of_inside S.hc (ModelValueGroup M) hR a ha,
        Bounded.Rep.value_eq_zero_of_inside S.hc (ModelValueGroup M) hR' a ha])

variable {S}

/-- **The change of variables maps functions on `A` to functions on `φ(A)`**, for `φ(x) = L x + w`. -/
theorem Fun.InsideOn.affine {A : Set (Fin n → VF M)} {f : S.Fun n} (hf : Fun.InsideOn S A f)
    (L : Matrix (Fin n) (Fin n) (VF M)) (hL : ∀ a b, (L a b).val ∈ (S.C.base : Set M)) (hdet : L.det ≠ 0)
    (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) :
    Fun.InsideOn S {y | ∃ x ∈ A, L *ᵥ x + w = y} (Fun.affine S L hL hdet w hw f) := by
  obtain ⟨R, hR, rfl⟩ := hf
  refine ⟨Bounded.Rep.push (S.affineTransport L hL hdet w hw) R,
    (hR.push (S.affineTransport L hL hdet w hw)).mono ?_, rfl⟩
  intro y hy
  exact ⟨_, hy, S.affineTransport_pt L hL hdet w hw y⟩

/-- **The Jacobian transformation maps functions on `A` to functions on `φ(A)`.** -/
theorem Fun.InsideOn.jcb {A : Set (Fin n → VF M)} {f : S.Fun n} (hf : Fun.InsideOn S A f)
    (L : Matrix (Fin n) (Fin n) (VF M)) (hL : ∀ a b, (L a b).val ∈ (S.C.base : Set M)) (hdet : L.det ≠ 0)
    (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) :
    Fun.InsideOn S {y | ∃ x ∈ A, L *ᵥ x + w = y} (Fun.jcb S L hL hdet w hw f) :=
  (hf.affine L hL hdet w hw).smul _

/-- **The partial integral of a function on `A` is a function on the projection of `A`.** -/
theorem Fun.InsideOn.pint {m : ℕ} {A : Set (Fin (n + m) → VF M)} {f : S.Fun (n + m)} (hf : Fun.InsideOn S A f) :
    Fun.InsideOn S {a | ∃ b : Fin m → VF M, Fin.append a b ∈ A} (Fun.pint S f) := by
  obtain ⟨R, hR, rfl⟩ := hf
  exact ⟨Bounded.Rep.pint R, hR.pint, rfl⟩

/-! ### The support of a function is bounded by an element of `Γ(S)` -/

/-- Every representative has a lower bound for the `VF`-coordinates of all its terms, definable over
the base. -/
theorem exists_rep_lower_bound (R : Bounded.Rep (M := M) (S.C.base : Set M) n) :
    ∃ c : Gamma M, Bounded.GammaNamed (S.C.base : Set M) c ∧
      ∀ X ∈ R.pos ++ R.neg, ∀ p ∈ X.2.carrier.carrier, ∀ i, c.val ≤ vfValue (p.1 i) := by
  have key : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n),
      ∃ c : Gamma M, Bounded.GammaNamed (S.C.base : Set M) c ∧
        ∀ X ∈ L, ∀ p ∈ X.2.carrier.carrier, ∀ i, c.val ≤ vfValue (p.1 i) := by
    intro L
    induction L with
    | nil => exact ⟨finiteValue S.posPoint S.posPoint_ne, S.value_named S.posPoint S.posPoint_ne S.posPoint_mem,
        fun X hX => by simp at hX⟩
    | cons X L ih =>
      obtain ⟨c, hc, hcL⟩ := ih
      obtain ⟨c', hc', hcX⟩ := Bounded.exists_named_lower_bound S.hc S.C.model00 X.2 hc
      refine ⟨min c c', ?_, fun Y hY p hp i => ?_⟩
      · rcases min_choice c c' with h | h <;> rw [h]
        · exact hc
        · exact hc'
      · rcases List.mem_cons.mp hY with rfl | hY
        · exact (show (min c c').val ≤ c'.val from min_le_right c c').trans (hcX p hp i)
        · exact (show (min c c').val ≤ c.val from min_le_left c c').trans (hcL Y hY p hp i)
  exact key _

/-- **Every function vanishes outside `𝔬(0, γ)ⁿ` for some `γ ∈ Γ(S)`.** -/
theorem Fun.exists_support_bound (f : S.Fun n) :
    ∃ γ : S.Gam, ∀ a : Fin n → VF M, (∃ i, ¬ (γ : Gamma M).val < vfValue (a i)) → Fun.value S f a = 0 := by
  induction f using Quotient.inductionOn with | _ R => ?_
  obtain ⟨c, hc, hcR⟩ := S.exists_rep_lower_bound R
  let γ : S.Gam := ⟨c, S.gam_of_named hc⟩ * (⟨S.γ, S.hγ⟩ : S.Gam)⁻¹
  have hγc : (γ : Gamma M) < c := by
    show c * S.γ⁻¹ < c
    exact mul_lt_of_lt_one_right' c (inv_lt_one'.mpr S.hγ1)
  refine ⟨γ, fun a ⟨i, hi⟩ => ?_⟩
  refine Bounded.Rep.value_eq_zero_of_fibres_empty S.hc (ModelValueGroup M) a (fun X hX => ?_)
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => hi ?_
  have hp' : ((Fin.append a p.1, p.2) : Mixed M (n + X.1) X.2.labels) ∈ X.2.carrier.carrier := hp
  have h1 : c.val ≤ vfValue (Fin.append a p.1 (Fin.castAdd X.1 i)) := hcR X hX _ hp' (Fin.castAdd X.1 i)
  rw [Fin.append_left] at h1
  exact lt_of_lt_of_le (show (γ : Gamma M).val < c.val from hγc) h1

end FourierSection2.Setting
