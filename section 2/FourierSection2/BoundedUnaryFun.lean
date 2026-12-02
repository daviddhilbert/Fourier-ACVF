import FourierSection2.BoundedUnaryMaps
import FourierSection2.BoundedVFInv
import FourierSection2.BoundedSupplementLibrary

/-!
# The change of variables along a unary map, for functions

Let `φ : UnaryMap S n` be a relatively unary definable bijection of a clopen set `U ⊆ VFⁿ` with inverse
`ψ` and partial derivative `d = ∂φᵢ/∂xᵢ`.

* `UnaryMap.pushT X`: every term `X` of a representative on `VFⁿ` is first restricted to the points over
  `U` (`restrictU`), then transported along `φ` (`UnaryMap.push`). For `y ∈ U` the fibre of `pushT X` at
  `y` is the fibre of `X` at `ψ(y)` with the form multiplied by `v(d(ψ(y)))⁻¹` (`fibre_pushT`), so
  **`(φ^jcb f)(y) = 𝐣_{v(d(ψ y))}⁻¹ f(ψ(y))`** (`value_pushT`, `Fn.value_pushT`); off `U` the transport
  vanishes.
* `Rep.pushT_equivalent`: the transport respects equivalence, so it is defined on functions
  (`Fn.pushT`).
* **`Rep.integral_pushT`**: for a representative over `U`, `∫ φ^jcb R = ∫ R`; over a setting,
  **`Setting.Fun.integral_pushT`**: `∫ φ^jcb f = ∫ f` for every function on `U`. Written with
  `f = φ^jcb g`: `∫_{φ(A)} f = ∫_A (f ∘ φ) · 𝐣_{v(d)}`, the change of variables with the
  `Γ`-valued Jacobian `v(d)`.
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
open DiamondIntegral.Section6.DiamondGrothendieck
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded.UnaryMap

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M} {n : ℕ} (φ : UnaryMap (M := M) (G := G) S n)

/-! ### Points -/

omit [M ⊨ Axioms.ACVF] in
theorem proj_append {k : ℕ} (x : Fin n → VF M) (z : Fin k → VF M) : proj (Fin.append x z) = x := by
  funext j
  simp [proj, Fin.append_left]

omit [M ⊨ Axioms.ACVF] in
theorem update_append {k : ℕ} (x : Fin n → VF M) (z : Fin k → VF M) (i : Fin n) (c : VF M) :
    Function.update (Fin.append x z) (Fin.castAdd k i) c = Fin.append (Function.update x i c) z := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · by_cases hl : l = i
    · subst hl
      simp
    · have hl' : Fin.castAdd k l ≠ Fin.castAdd k i := fun h => hl (Fin.castAdd_inj.mp h)
      simp [Function.update_of_ne hl', Function.update_of_ne hl]
  · have hl' : Fin.natAdd n l ≠ Fin.castAdd k i := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [Function.update_of_ne hl']

theorem Fe_append {k : ℕ} (x : Fin n → VF M) (z : Fin k → VF M) :
    φ.Fe (Fin.append x z) = Fin.append (φ.F x) z := by
  rw [Fe, proj_append, update_append]
  rfl

theorem Feinv_append {k : ℕ} (y : Fin n → VF M) (z : Fin k → VF M) :
    φ.Feinv (Fin.append y z) = Fin.append (φ.Finv y) z := by
  rw [Feinv, proj_append, update_append]
  rfl

/-- The inverse of a point of `U` is definable over the point. -/
theorem ginv_definable (y : Fin n → VF M) : (adjoinPt S y).Definable₁ LRV {(φ.ginv y).val} := by
  have hF : (adjoinPt S y).DefinableFun LRV (fun _ : Fin 1 → M => φ.ginvcode (vfValues y)) :=
    (φ.ginvcode_def.mono (subset_adjoinPt S y)).comp
      (fun j => LRV.definableFun_const _ (Or.inr ⟨j, rfl⟩))
  have h := (Set.DefinableFun.proj LRV (A := adjoinPt S y) (i := (0 : Fin 1))).ofPred_eq hF
  rw [φ.ginvcode_eq] at h
  exact h

/-- The inverse of the derivative at a point is definable over the point. -/
theorem dinv_definable (x : Fin n → VF M) : (adjoinPt S x).Definable₁ LRV {((φ.d x)⁻¹).val} := by
  have hF : (adjoinPt S x).DefinableFun LRV (fun _ : Fin 1 → M => invCode (φ.dcode (vfValues x))) := by
    have h1 : (adjoinPt S x).DefinableFun LRV (fun _ : Fin 1 → M => φ.dcode (vfValues x)) :=
      (φ.dcode_def.mono (subset_adjoinPt S x)).comp
        (fun j => LRV.definableFun_const _ (Or.inr ⟨j, rfl⟩))
    have h2 := (invCode_definableFun (adjoinPt S x) (0 : Fin 1)).comp
      (g := fun w : Fin 1 → M => ![φ.dcode (vfValues x)]) (fun i => by fin_cases i; exact h1)
    exact h2
  have h := (Set.DefinableFun.proj LRV (A := adjoinPt S x) (i := (0 : Fin 1))).ofPred_eq hF
  rw [φ.dcode_eq, invCode_vf] at h
  exact h

/-- The base `S ∪ {y} ∪ {ψ(y)}` is definable over `S ∪ {y}`. -/
theorem params (y : Fin n → VF M) :
    ∀ b ∈ pairBase S y (φ.Finv y), (adjoinPt S y).Definable₁ LRV {b} := by
  rintro b (hb | hb | ⟨j, rfl⟩)
  · exact definable₁_of_mem hb
  · exact definable₁_of_mem (Set.subset_union_left hb)
  · by_cases hj : j = φ.coord
    · subst hj
      show (adjoinPt S y).Definable₁ LRV {(φ.Finv y φ.coord).val}
      simp only [Finv, Function.update_self]
      exact φ.ginv_definable y
    · show (adjoinPt S y).Definable₁ LRV {(φ.Finv y j).val}
      simp only [Finv, Function.update_of_ne hj]
      exact definable₁_of_mem (Or.inr ⟨j, rfl⟩)

/-! ### Restriction of a term to the points over `U` -/

section Restrict

variable {k : ℕ}

theorem mixed_U_definable (r : ℕ) :
    (rawMixedSpace (M := M) (n + k) r).Definable S {q : Mixed M (n + k) r | proj q.1 ∈ φ.U} := by
  have h := φ.U_def.preimage_comp (fun j : Fin n => (Sum.inl (Fin.castAdd k j) : Fin (n + k) ⊕ Fin r))
  have hd := (rawMixedSpace (M := M) (n + k) r).definable_domain S
  show S.Definable LRV ((rawMixedSpace (M := M) (n + k) r).preimage _)
  convert hd.inter h using 1
  ext z
  constructor
  · rintro ⟨hz, hp⟩
    refine ⟨hz, proj ((rawMixedSpace (M := M) (n + k) r).decode ⟨z, hz⟩).1, hp, ?_⟩
    have he := mixedValues_decode (M := M) ⟨z, hz⟩
    funext j
    exact congrFun he (Sum.inl (Fin.castAdd k j))
  · rintro ⟨hz, x, hx, hxz⟩
    refine ⟨hz, ?_⟩
    have he := mixedValues_decode (M := M) ⟨z, hz⟩
    have hp : proj ((rawMixedSpace (M := M) (n + k) r).decode ⟨z, hz⟩).1 = x := by
      apply vfValues_injective
      rw [hxz]
      funext j
      exact congrFun he (Sum.inl (Fin.castAdd k j))
    show proj ((rawMixedSpace (M := M) (n + k) r).decode ⟨z, hz⟩).1 ∈ φ.U
    rw [hp]
    exact hx

/-- The points of a term over `U`. -/
def restrictSet (X : VFObject (M := M) S (n + k)) : DefSet (rawMixedSpace (M := M) (n + k) X.labels) S :=
  ⟨X.carrier.carrier ∩ {q | proj q.1 ∈ φ.U},
    Space.Definable.inter _ X.carrier.definable (φ.mixed_U_definable X.labels)⟩

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include h00 hc hκ hs hv in
theorem restrictSet_proper (X : VFObject (M := M) S (n + k)) : ProperInvariant S (φ.restrictSet X).carrier := by
  obtain ⟨γ, hγ⟩ := X.proper.vfBounded
  obtain ⟨δ, hδ⟩ := X.proper.rvBounded
  refine (lemma_6_5 h00 hc hκ hs hv _ (φ.restrictSet X).definable ⟨γ, fun q hq => hγ q hq.1⟩
    ⟨δ, fun q hq => hδ q hq.1⟩).mpr (fun t => ?_)
  have he : vfFibre (φ.restrictSet X).carrier t = vfFibre X.carrier.carrier t ∩ proj ⁻¹' φ.U := rfl
  rw [he]
  exact (X.proper.clopen_fibres hv t).inter φ.isClopen_proj_preimage

/-- **The restriction of a term** to the points over `U`. -/
def restrictU (X : VFObject (M := M) S (n + k)) : VFObject (M := M) S (n + k) :=
  restrictObject X (φ.restrictSet X) Set.inter_subset_left (φ.restrictSet_proper h00 hc hκ hs hv X)

theorem restrictU_inside (X : VFObject (M := M) S (n + k)) :
    ∀ q ∈ (φ.restrictU h00 hc hκ hs hv X).carrier.carrier, proj q.1 ∈ φ.U := fun _ hq => hq.2

/-- The restriction does not change the class of a term over `U`. -/
theorem cls_restrictU (X : VFObject (M := M) S (n + k)) (hX : ∀ q ∈ X.carrier.carrier, proj q.1 ∈ φ.U) :
    (cls hc (φ.restrictU h00 hc hκ hs hv X) : KD hc G S) = cls hc X := by
  have h := ringClass_scissor G hc (pointObject hc S) X (φ.restrictSet X) Set.inter_subset_left
    (φ.restrictSet_proper h00 hc hκ hs hv X)
  have he : (cls hc (complObject X (φ.restrictSet X) (φ.restrictSet_proper h00 hc hκ hs hv X)) :
      KD hc G S) = 0 :=
    cls_of_empty hc G _ (Set.eq_empty_of_forall_notMem (fun q hq => hq.2 ⟨hq.1, hX q hq.1⟩))
  show cls hc (φ.restrictU h00 hc hκ hs hv X) = cls hc X
  rw [← add_zero (cls hc (φ.restrictU h00 hc hκ hs hv X)), ← he]
  exact h

/-- **The transport of a term along `φ`**: restrict to the points over `U`, then transport. -/
def pushT (X : VFObject (M := M) S (n + k)) : VFObject (M := M) S (n + k) :=
  φ.push (φ.restrictU h00 hc hκ hs hv X) (φ.restrictU_inside h00 hc hκ hs hv X) hv h00 hc hκ hs hsmall hΓ

theorem cls_pushT (X : VFObject (M := M) S (n + k)) (hX : ∀ q ∈ X.carrier.carrier, proj q.1 ∈ φ.U) :
    (cls hc (φ.pushT h00 hc hκ hs hv hsmall hΓ X) : KD hc G S) = cls hc X :=
  (φ.cls_push (G := G) _ (φ.restrictU_inside h00 hc hκ hs hv X) hv h00 hc hκ hs hsmall hΓ).trans
    (φ.cls_restrictU h00 hc hκ hs hv X hX)

/-! ### Fibres of the transport -/

theorem mem_pushT (X : VFObject (M := M) S (n + k)) (y : Fin n → VF M) (z : Fin k → VF M)
    (t : Fin X.labels → RVInfinity M) :
    (Fin.append y z, t) ∈ (φ.pushT h00 hc hκ hs hv hsmall hΓ X).carrier.carrier ↔
      y ∈ φ.U ∧ (Fin.append (φ.Finv y) z, t) ∈ X.carrier.carrier := by
  show (Fin.append y z, t) ∈ (φ.image (φ.restrictU h00 hc hκ hs hv X)).carrier ↔ _
  rw [φ.mem_image _ (φ.restrictU_inside h00 hc hκ hs hv X), proj_append, φ.Feinv_append]
  constructor
  · rintro ⟨hy, hx, -⟩
    exact ⟨hy, hx⟩
  · rintro ⟨hy, hx⟩
    refine ⟨hy, hx, ?_⟩
    show proj (Fin.append (φ.Finv y) z) ∈ φ.U
    rw [proj_append]
    exact φ.inv_maps_to y hy

theorem fibre_pushT_empty (X : VFObject (M := M) S (n + k)) (y : Fin n → VF M) (hy : y ∉ φ.U) :
    (fibreObject (φ.pushT h00 hc hκ hs hv hsmall hΓ X) y).carrier.carrier = ∅ :=
  Set.eq_empty_of_forall_notMem (fun p hp => hy ((φ.mem_pushT h00 hc hκ hs hv hsmall hΓ X y p.1 p.2).mp hp).1)

/-- The value `v(d(ψ y))⁻¹`, named over `S ∪ {y} ∪ {ψ(y)}`. -/
def jinv (y : Fin n → VF M) (hy : y ∈ φ.U) : Gamma M :=
  finiteValue (φ.d (φ.Finv y))⁻¹ (inv_ne_zero (φ.d_ne _ (φ.inv_maps_to y hy)))

theorem jinv_named (y : Fin n → VF M) (hy : y ∈ φ.U) : GammaNamed (pairBase S y (φ.Finv y)) (φ.jinv y hy) :=
  (finiteValue_named _ _ (φ.dinv_definable (φ.Finv y))).mono (subset_pairBase_right S y (φ.Finv y))

theorem jinv_mul (y : Fin n → VF M) (hy : y ∈ φ.U) (j : Gamma M) (hj : j.val = vfValue (φ.d (φ.Finv y))) :
    j⁻¹ = φ.jinv y hy := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  have h1 : (j * φ.jinv y hy).val = j.val * vfValue (φ.d (φ.Finv y))⁻¹ := rfl
  have hne : φ.d (φ.Finv y) ≠ 0 := φ.d_ne _ (φ.inv_maps_to y hy)
  rw [h1, hj, ← vfValue_mul_eq, mul_inv_cancel₀ hne]
  exact Values.vf_value_one

/-- **The fibre of the transport at `y ∈ U`** is the fibre of `X` at `ψ(y)` with the form multiplied by
`v(d(ψ y))⁻¹`. -/
theorem fibre_pushT (X : VFObject (M := M) S (n + k)) (y : Fin n → VF M) (hy : y ∈ φ.U) :
    extObj (subset_pairBase_left S y (φ.Finv y)) (fibreObject (φ.pushT h00 hc hκ hs hv hsmall hΓ X) y) =
      scaleObj hc (φ.jinv_named y hy)
        (extObj (subset_pairBase_right S y (φ.Finv y)) (fibreObject X (φ.Finv y))) := by
  refine obj_ext rfl (fun p => ⟨fun h => ((φ.mem_pushT h00 hc hκ hs hv hsmall hΓ X y p.1 p.2).mp h).2,
    fun h => (φ.mem_pushT h00 hc hκ hs hv hsmall hΓ X y p.1 p.2).mpr ⟨hy, h⟩⟩) ?_
  rintro ⟨z, t⟩ hA hB
  have hA' : (Fin.append y z, t) ∈ (φ.pushT h00 hc hκ hs hv hsmall hΓ X).carrier.carrier := hA
  have hB' : (Fin.append (φ.Finv y) z, t) ∈ X.carrier.carrier := hB
  have hR : (Fin.append (φ.Finv y) z, t) ∈ (φ.restrictU h00 hc hκ hs hv X).carrier.carrier := by
    refine ⟨hB', ?_⟩
    show proj (Fin.append (φ.Finv y) z) ∈ φ.U
    rw [proj_append]
    exact φ.inv_maps_to y hy
  have hmap : φ.map (φ.restrictU h00 hc hκ hs hv X) ⟨(Fin.append (φ.Finv y) z, t), hR⟩ =
      ⟨(Fin.append y z, t), hA'⟩ := by
    apply Subtype.ext
    rw [map_val]
    show ((φ.Fe (Fin.append (φ.Finv y) z), t) : Mixed M (n + k) X.labels) = (Fin.append y z, t)
    rw [φ.Fe_append, φ.F_Finv hy]
  show gammaMapValue (φ.pushT h00 hc hκ hs hv hsmall hΓ X).form ⟨(Fin.append y z, t), hA'⟩ =
    gammaMapValue X.form ⟨(Fin.append (φ.Finv y) z, t), hB'⟩ * φ.jinv y hy
  rw [← hmap]
  have hf := φ.push_form (G := G) (φ.restrictU h00 hc hκ hs hv X) (φ.restrictU_inside h00 hc hκ hs hv X) hv
    h00 hc hκ hs hsmall hΓ ⟨(Fin.append (φ.Finv y) z, t), hR⟩
  refine hf.trans ?_
  rw [div_eq_mul_inv]
  congr 1
  apply φ.jinv_mul y hy
  rw [φ.jac_value _ (φ.restrictU_inside h00 hc hκ hs hv X)]
  show vfValue (φ.d (proj (Fin.append (φ.Finv y) z))) = _
  rw [proj_append]

variable (G) in
/-- **The value of the transport at `y ∈ U`** is the value of `X` at `ψ(y)` times `𝐣_{v(d(ψ y))}⁻¹`. -/
theorem value_pushT (X : VFObject (M := M) S (n + k)) (y : Fin n → VF M) (hy : y ∈ φ.U) :
    baseChangeKRC hc G (subset_pairBase_left S y (φ.Finv y))
        (valueAt hc G (φ.pushT h00 hc hκ hs hv hsmall hΓ X) y) =
      baseChangeKRC hc G (subset_pairBase_right S y (φ.Finv y)) (valueAt hc G X (φ.Finv y)) *
        toKRC hc G _ (jD hc (φ.jinv_named y hy) G) := by
  show toKRC hc G _ (baseChange hc G (subset_pairBase_left S y (φ.Finv y))
      (cls hc (fibreObject (φ.pushT h00 hc hκ hs hv hsmall hΓ X) y))) =
    toKRC hc G _ (baseChange hc G (subset_pairBase_right S y (φ.Finv y)) (cls hc (fibreObject X (φ.Finv y)))) *
      toKRC hc G _ (jD hc (φ.jinv_named y hy) G)
  rw [baseChange_cls, baseChange_cls, φ.fibre_pushT h00 hc hκ hs hv hsmall hΓ X y hy, cls_scaleObj, map_mul]

variable (G) in
theorem value_pushT_of_not_mem (X : VFObject (M := M) S (n + k)) (y : Fin n → VF M) (hy : y ∉ φ.U) :
    valueAt hc G (φ.pushT h00 hc hκ hs hv hsmall hΓ X) y = 0 :=
  valueAt_eq_zero_of_empty hc G _ y (φ.fibre_pushT_empty h00 hc hκ hs hv hsmall hΓ X y hy)

end Restrict

/-! ### Representatives and functions -/

section Reps

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

/-- The transport of a term. -/
def pushHom (X : HomRep (M := M) S n) : HomRep (M := M) S n := ⟨X.1, φ.pushT h00 hc hκ hs hv hsmall hΓ X.2⟩

/-- **The transport of a representative** (the Jacobian transformation `φ^jcb`). -/
def pushRep (R : Rep (M := M) S n) : Rep (M := M) S n :=
  ⟨R.pos.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ), R.neg.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ)⟩

variable (G) in
/-- **The value of `φ^jcb R` at `y ∈ U`** is the value of `R` at `ψ(y)` times `𝐣_{v(d(ψ y))}⁻¹`. -/
theorem value_pushRep (R : Rep (M := M) S n) (y : Fin n → VF M) (hy : y ∈ φ.U) :
    baseChangeKRC hc G (subset_pairBase_left S y (φ.Finv y))
        ((φ.pushRep h00 hc hκ hs hv hsmall hΓ R).value hc G y) =
      baseChangeKRC hc G (subset_pairBase_right S y (φ.Finv y)) (R.value hc G (φ.Finv y)) *
        toKRC hc G _ (jD hc (φ.jinv_named y hy) G) := by
  have e : ∀ L : List (HomRep (M := M) S n),
      baseChangeKRC hc G (subset_pairBase_left S y (φ.Finv y))
          ((L.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ)).map fun X => valueAt hc G X.2 y).sum =
        baseChangeKRC hc G (subset_pairBase_right S y (φ.Finv y))
          (L.map fun X => valueAt hc G X.2 (φ.Finv y)).sum * toKRC hc G _ (jD hc (φ.jinv_named y hy) G) := by
    intro L
    rw [map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map, ← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left (fun X _ =>
      φ.value_pushT G h00 hc hκ hs hv hsmall hΓ X.2 y hy))
  show baseChangeKRC hc G _ ((((R.pos.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ)).map
      fun X => valueAt hc G X.2 y).sum -
      ((R.neg.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ)).map fun X => valueAt hc G X.2 y).sum)) =
    baseChangeKRC hc G _ ((R.pos.map fun X => valueAt hc G X.2 (φ.Finv y)).sum -
      (R.neg.map fun X => valueAt hc G X.2 (φ.Finv y)).sum) * _
  rw [map_sub, map_sub, e, e, sub_mul]

variable (G) in
theorem value_pushRep_of_not_mem (R : Rep (M := M) S n) (y : Fin n → VF M) (hy : y ∉ φ.U) :
    (φ.pushRep h00 hc hκ hs hv hsmall hΓ R).value hc G y = 0 := by
  have e : ∀ L : List (HomRep (M := M) S n),
      ((L.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ)).map fun X => valueAt hc G X.2 y).sum = 0 := by
    intro L
    rw [List.map_map]
    exact List.sum_eq_zero (fun c hc' => by
      obtain ⟨X, -, rfl⟩ := List.mem_map.mp hc'
      exact φ.value_pushT_of_not_mem G h00 hc hκ hs hv hsmall hΓ X.2 y hy)
  show ((R.pos.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ)).map fun X => valueAt hc G X.2 y).sum -
      ((R.neg.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ)).map fun X => valueAt hc G X.2 y).sum = 0
  rw [e, e, sub_zero]

variable (G) in
/-- **The transport respects equivalence.** -/
theorem pushRep_equivalent (R R' : Rep (M := M) S n) (h : R.Equivalent hc G R') :
    (φ.pushRep h00 hc hκ hs hv hsmall hΓ R).Equivalent hc G (φ.pushRep h00 hc hκ hs hv hsmall hΓ R') := by
  intro y
  by_cases hy : y ∈ φ.U
  · exact baseChangeKRC_injective_of_definable (φ.params y) G hc (subset_pairBase_left S y (φ.Finv y))
      (by rw [φ.value_pushRep G h00 hc hκ hs hv hsmall hΓ R y hy,
        φ.value_pushRep G h00 hc hκ hs hv hsmall hΓ R' y hy, h (φ.Finv y)])
  · rw [φ.value_pushRep_of_not_mem G h00 hc hκ hs hv hsmall hΓ R y hy,
      φ.value_pushRep_of_not_mem G h00 hc hκ hs hv hsmall hΓ R' y hy]

theorem proj_mem_of_inside {X : HomRep (M := M) S n} (hX : X.Inside φ.U) :
    ∀ q ∈ X.2.carrier.carrier, proj q.1 ∈ φ.U := by
  intro q hq
  by_contra hne
  have hq' : ((fun j => q.1 (Fin.natAdd n j)), q.2) ∈ (fibreObject X.2 (proj q.1)).carrier.carrier := by
    show (Fin.append (proj q.1) (fun j => q.1 (Fin.natAdd n j)), q.2) ∈ X.2.carrier.carrier
    have he : Fin.append (proj q.1) (fun j => q.1 (Fin.natAdd n j)) = q.1 := Fin.append_castAdd_natAdd
    rw [he]
    exact hq
  rw [hX (proj q.1) hne] at hq'
  exact hq'

variable (G) in
/-- **Change of variables for representatives over `U`**: `∫ φ^jcb R = ∫ R`. -/
theorem integral_pushRep (R : Rep (M := M) S n) (hR : R.Inside φ.U) :
    (φ.pushRep h00 hc hκ hs hv hsmall hΓ R).integral hc G = R.integral hc G := by
  have e : ∀ L : List (HomRep (M := M) S n), (∀ X ∈ L, X.Inside φ.U) →
      ((L.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ)).map fun X => integral hc G X.2).sum =
        (L.map fun X => integral hc G X.2).sum := by
    intro L hL
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun X hX => by
      show toKRC hc G S (cls hc (φ.pushT h00 hc hκ hs hv hsmall hΓ X.2)) = toKRC hc G S (cls hc X.2)
      rw [φ.cls_pushT h00 hc hκ hs hv hsmall hΓ X.2 (φ.proj_mem_of_inside (hL X hX))]))
  show ((R.pos.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ)).map fun X => integral hc G X.2).sum -
      ((R.neg.map (φ.pushHom h00 hc hκ hs hv hsmall hΓ)).map fun X => integral hc G X.2).sum =
    (R.pos.map fun X => integral hc G X.2).sum - (R.neg.map fun X => integral hc G X.2).sum
  rw [e _ hR.1, e _ hR.2]

/-- **The Jacobian transformation `φ^jcb` on functions.** -/
def Fn.pushT (f : Fn hc G S n) : Fn hc G S n :=
  Quotient.map (φ.pushRep h00 hc hκ hs hv hsmall hΓ)
    (fun R R' h => φ.pushRep_equivalent G h00 hc hκ hs hv hsmall hΓ R R' h) f

variable (G) in
/-- **`(φ^jcb f)(y) = 𝐣_{v(d(ψ y))}⁻¹ f(ψ(y))`** for `y ∈ U`, over `S ∪ {y} ∪ {ψ(y)}`. -/
theorem Fn.value_pushT (f : Fn hc G S n) (y : Fin n → VF M) (hy : y ∈ φ.U) :
    baseChangeKRC hc G (subset_pairBase_left S y (φ.Finv y))
        (Fn.value hc G (Fn.pushT φ h00 hc hκ hs hv hsmall hΓ f) y) =
      baseChangeKRC hc G (subset_pairBase_right S y (φ.Finv y)) (Fn.value hc G f (φ.Finv y)) *
        toKRC hc G _ (jD hc (φ.jinv_named y hy) G) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact φ.value_pushRep G h00 hc hκ hs hv hsmall hΓ R y hy

variable (G) in
theorem Fn.value_pushT_of_not_mem (f : Fn hc G S n) (y : Fin n → VF M) (hy : y ∉ φ.U) :
    Fn.value hc G (Fn.pushT φ h00 hc hκ hs hv hsmall hΓ f) y = 0 := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact φ.value_pushRep_of_not_mem G h00 hc hκ hs hv hsmall hΓ R y hy

end Reps

end FourierSection2.Bounded.UnaryMap

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : Setting M) {n : ℕ}

/-- **The Jacobian transformation along a unary map**, on the functions over the base of a setting. -/
def Fun.pushT (φ : Bounded.UnaryMap (M := M) (G := ModelValueGroup M) (S.C.base : Set M) n) (f : S.Fun n) :
    S.Fun n :=
  Bounded.UnaryMap.Fn.pushT φ S.C.model00 S.hc S.C.uncountable S.C.saturated modelValued_compatible S.C.small
    S.nontrivialGamma f

variable {S}

/-- **The value of the transported function at `y ∈ U`** is `𝐣_{v(d(ψ y))}⁻¹ f(ψ(y))`. -/
theorem Fun.value_pushT (φ : Bounded.UnaryMap (M := M) (G := ModelValueGroup M) (S.C.base : Set M) n)
    (f : S.Fun n) (y : Fin n → VF M) (hy : y ∈ φ.U) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_left (S.C.base : Set M) y (φ.Finv y))
        (Fun.value S (Fun.pushT S φ f) y) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          (Bounded.subset_pairBase_right (S.C.base : Set M) y (φ.Finv y)) (Fun.value S f (φ.Finv y)) *
        Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.jD S.hc (φ.jinv_named y hy) (ModelValueGroup M)) :=
  Bounded.UnaryMap.Fn.value_pushT (G := ModelValueGroup M) φ S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible S.C.small S.nontrivialGamma f y hy

theorem Fun.value_pushT_of_not_mem (φ : Bounded.UnaryMap (M := M) (G := ModelValueGroup M) (S.C.base : Set M) n)
    (f : S.Fun n) (y : Fin n → VF M) (hy : y ∉ φ.U) : Fun.value S (Fun.pushT S φ f) y = 0 :=
  Bounded.UnaryMap.Fn.value_pushT_of_not_mem (G := ModelValueGroup M) φ S.C.model00 S.hc S.C.uncountable
    S.C.saturated modelValued_compatible S.C.small S.nontrivialGamma f y hy

/-- **Change of variables along a unary map**: `∫ φ^jcb f = ∫ f` for every function `f` on `U`. -/
theorem Fun.integral_pushT (φ : Bounded.UnaryMap (M := M) (G := ModelValueGroup M) (S.C.base : Set M) n)
    (f : S.Fun n) (hf : Fun.InsideOn S φ.U f) : Fun.integral S (Fun.pushT S φ f) = Fun.integral S f := by
  obtain ⟨R, hR, rfl⟩ := hf
  exact Bounded.UnaryMap.integral_pushRep (G := ModelValueGroup M) φ S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible S.C.small S.nontrivialGamma R hR

end FourierSection2.Setting
