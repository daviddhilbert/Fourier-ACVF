import FourierSection2.BoundedPolyBall

/-!
# The thickened graph of a continuous definable map

For a continuous definable map `φ` on a clopen definable set `A ⊆ VFⁿ`, bounded on `A`, a radius `δ` named over the
base and a term `X` of a function `f` on `VFⁿ`, **`graphObj`** is the object of the points `(x, y, z, t)` with
`(x, z, t) ∈ X`, `x ∈ A` and `y - φ(x) ∈ 𝔬(0, δ)ⁿ`: the pull-back of `X × 𝔬(0, δ)ⁿ` along
`(x, y, z) ↦ ((x, z), y - φ(x))` (`PullMap.pullObj`). Its fibre at `(x, y)` is `X_x × (𝔬(0, δ)ⁿ)_{y - φ(x)}`.

**`Setting.Fun.graphInt D δ f`** is the function on `VFⁿ × VFⁿ` with value `f(x)` at `(x, y)` if `x ∈ A` and
`v(yᵢ - φ(x)ᵢ) > δ` for all `i`, and `0` otherwise (`Setting.Fun.graphInt_value`): the function `f` spread over the
`δ`-neighbourhood of the graph of `φ`.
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
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-! ### The pull map -/

section Integrand

variable {S : Set M} {n k : ℕ}

omit [M ⊨ Axioms.ACVF] in
/-- `x`, `y`, `z` in a point `(x, y, z)` of `VF^{n + n + k}`. -/
def xG (w : Fin ((n + n) + k) → VF M) : Fin n → VF M := fun i => w (Fin.castAdd k (Fin.castAdd n i))
omit [M ⊨ Axioms.ACVF] in
def yG (w : Fin ((n + n) + k) → VF M) : Fin n → VF M := fun i => w (Fin.castAdd k (Fin.natAdd n i))
omit [M ⊨ Axioms.ACVF] in
def zG (w : Fin ((n + n) + k) → VF M) : Fin k → VF M := fun i => w (Fin.natAdd (n + n) i)

variable (φ : (Fin n → VF M) → (Fin n → VF M)) (code : (Fin n → M) → (Fin n → M))

/-- **The map `(x, y, z) ↦ ((x, z), y - φ(x))`.** -/
def thetaG (w : Fin ((n + n) + k) → VF M) : Fin ((n + k) + n) → VF M :=
  Fin.append (Fin.append (xG w) (zG w)) (fun i => yG w i - φ (xG w) i)

/-- Its codes. -/
def thetaGCodes (z : Fin ((n + n) + k) → M) : Fin ((n + k) + n) → M :=
  Fin.append (Fin.append (fun i => z (Fin.castAdd k (Fin.castAdd n i))) (fun i => z (Fin.natAdd (n + n) i)))
    (fun i => iVFAdd (z (Fin.castAdd k (Fin.natAdd n i)))
      (iVFNeg (code (fun j => z (Fin.castAdd k (Fin.castAdd n j))) i)))

theorem thetaGCodes_def (hcode : S.DefinableMap LRV code) :
    S.DefinableMap LRV (thetaGCodes (M := M) (k := k) code) := by
  intro j
  refine Fin.addCases (fun j1 => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j1
    · simp only [thetaGCodes, Fin.append_left]
      exact Set.DefinableFun.proj LRV
    · simp only [thetaGCodes, Fin.append_left, Fin.append_right]
      exact Set.DefinableFun.proj LRV
  · simp only [thetaGCodes, Fin.append_right]
    exact scalarAddCode_definable (Set.DefinableFun.proj LRV)
      (scalarNegCode_definable ((hcode i).comp
        (g := fun z : Fin ((n + n) + k) → M => fun j => z (Fin.castAdd k (Fin.castAdd n j)))
        (fun _ => Set.DefinableFun.proj LRV)))

theorem thetaGCodes_eq (hcode_eq : ∀ x : Fin n → VF M, code (vfValues x) = vfValues (φ x))
    (w : Fin ((n + n) + k) → VF M) : thetaGCodes code (vfValues w) = vfValues (thetaG φ w) := by
  funext j
  refine Fin.addCases (fun j1 => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j1
    · simp only [thetaGCodes, thetaG, Fin.append_left, vfValues, xG]
    · simp only [thetaGCodes, thetaG, Fin.append_left, Fin.append_right, vfValues, zG]
  · have e : (fun j => vfValues w (Fin.castAdd k (Fin.castAdd n j))) = vfValues (xG w) := rfl
    show thetaGCodes code (vfValues w) (Fin.natAdd (n + k) i) = (thetaG φ w (Fin.natAdd (n + k) i)).val
    simp only [thetaGCodes, thetaG, Fin.append_right]
    rw [e, hcode_eq, sub_eq_add_neg]
    rfl

/-- **The pull map of the thickened graph.** -/
def graphPull (S : Set M) (k : ℕ) (hcode : S.DefinableMap LRV code)
    (hcode_eq : ∀ x : Fin n → VF M, code (vfValues x) = vfValues (φ x)) :
    PullMap (M := M) S ((n + n) + k) ((n + k) + n) where
  θ := thetaG φ
  codes := thetaGCodes code
  codes_def := thetaGCodes_def code hcode
  codes_eq := thetaGCodes_eq φ code hcode_eq

theorem thetaG_left (w : Fin ((n + n) + k) → VF M) :
    (fun j => thetaG φ w (Fin.castAdd n j)) = Fin.append (xG w) (zG w) := by
  funext j
  simp only [thetaG, Fin.append_left]

theorem thetaG_right (w : Fin ((n + n) + k) → VF M) :
    (fun j => thetaG φ w (Fin.natAdd (n + k) j)) = fun i => yG w i - φ (xG w) i := by
  funext j
  simp only [thetaG, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem xG_append (x y : Fin n → VF M) (zz : Fin k → VF M) : xG (Fin.append (Fin.append x y) zz) = x := by
  funext i
  simp only [xG, Fin.append_left]

omit [M ⊨ Axioms.ACVF] in
theorem yG_append (x y : Fin n → VF M) (zz : Fin k → VF M) : yG (Fin.append (Fin.append x y) zz) = y := by
  funext i
  simp only [yG, Fin.append_left, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem zG_append (x y : Fin n → VF M) (zz : Fin k → VF M) : zG (Fin.append (Fin.append x y) zz) = zz := by
  funext i
  simp only [zG, Fin.append_right]

theorem continuousOn_thetaG {A : Set (Fin n → VF M)} (hcont : ContinuousOn φ A) :
    ContinuousOn (thetaG (k := k) φ) {w | xG w ∈ A} := by
  have hx : Continuous (xG (M := M) (n := n) (k := k)) := continuous_pi (fun _ => continuous_apply _)
  have hφ : ContinuousOn (fun w : Fin ((n + n) + k) → VF M => φ (xG w)) {w | xG w ∈ A} :=
    hcont.comp hx.continuousOn (fun w hw => hw)
  refine continuousOn_pi.mpr (fun j => ?_)
  refine Fin.addCases (fun j1 => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j1
    · simp only [thetaG, Fin.append_left]
      exact (continuous_apply _).continuousOn
    · simp only [thetaG, Fin.append_left, Fin.append_right]
      exact (continuous_apply _).continuousOn
  · simp only [thetaG, Fin.append_right]
    exact (continuous_apply _).continuousOn.sub ((continuous_apply i).comp_continuousOn hφ)

end Integrand

/-! ### The object -/

section Object

variable {S : Set M} {n k : ℕ}
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (A : Set (Fin n → VF M)) (φ : (Fin n → VF M) → (Fin n → VF M)) (code : (Fin n → M) → (Fin n → M))
variable (hcode : S.DefinableMap LRV code) (hcode_eq : ∀ x : Fin n → VF M, code (vfValues x) = vfValues (φ x))
variable {δ : Gamma M} (hδ : GammaNamed S δ)
variable (X : VFObject (M := M) S (n + k))

theorem mem_prod_graph (w : Fin ((n + n) + k) → VF M)
    (t : Fin (X.labels + (polyDiscObject hc hδ n).labels) → RVInfinity M) :
    ((thetaG φ w, t) : Mixed M ((n + k) + n) (X.labels + (polyDiscObject hc hδ n).labels)) ∈
        (VFObject.product hc X (polyDiscObject hc hδ n)).carrier.carrier ↔
      ((Fin.append (xG w) (zG w), t ∘ Fin.castAdd (polyDiscObject hc hδ n).labels) : Mixed M (n + k) X.labels) ∈
          X.carrier.carrier ∧ ∀ i, δ.val < vfValue (yG w i - φ (xG w) i) := by
  show ((thetaG φ w, t) : Mixed M ((n + k) + n) (X.labels + (polyDiscObject hc hδ n).labels)) ∈
    (mixedProductDomain X.carrier (polyDiscObject hc hδ n).carrier).carrier ↔ _
  rw [mem_mixedProductDomain]
  have e1 : thetaG φ w ∘ Fin.castAdd n = Fin.append (xG w) (zG w) := thetaG_left φ w
  have e2 : thetaG φ w ∘ Fin.natAdd (n + k) = fun i => yG w i - φ (xG w) i := thetaG_right φ w
  simp only [e1, e2]
  rw [mem_polyDiscObject]

variable (hAc : IsClopen A) (hcont : ContinuousOn φ A) {β : Gamma M} (hβ : ∀ x ∈ A, ∀ i, β.val ≤ vfValue (φ x i))
variable (hX : ∀ q ∈ X.carrier.carrier, headPt q.1 ∈ A)

include hAc hcont hβ hX in
/-- **The thickened graph is a bounded clopen set on which the pull map is continuous.** -/
theorem graph_good :
    (graphPull φ code S k hcode hcode_eq).Good (G := G) (VFObject.product hc X (polyDiscObject hc hδ n)) := by
  refine ⟨⟨{w | xG w ∈ A}, ?_, ?_, ?_⟩, ?_⟩
  · exact hAc.preimage (continuous_pi (fun _ => continuous_apply _))
  · exact continuousOn_thetaG φ hcont
  · intro w t h
    have h1 := ((mem_prod_graph hc φ hδ X w t).mp h).1
    have := hX _ h1
    rwa [headPt_append] at this
  · refine ⟨min (lowB X) (min δ β), fun p hp j => ?_⟩
    have hp' : ((thetaG φ p.1, p.2) : Mixed M ((n + k) + n) (X.labels + (polyDiscObject hc hδ n).labels)) ∈
        (VFObject.product hc X (polyDiscObject hc hδ n)).carrier.carrier := hp
    obtain ⟨hxX, hD⟩ := (mem_prod_graph hc φ hδ X p.1 p.2).mp hp'
    have hxA : xG p.1 ∈ A := by
      have := hX _ hxX
      rwa [headPt_append] at this
    refine Fin.addCases (fun j1 => ?_) (fun i => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j1
      · have := lowB_spec X _ hxX (Fin.castAdd k i)
        simp only [Fin.append_left] at this
        exact lb_mono (min_le_left _ _) this
      · have h1 : (min δ β).val ≤ vfValue (yG p.1 i - φ (xG p.1) i) := lb_mono (min_le_left δ β) (hD i).le
        have h2 : (min δ β).val ≤ vfValue (φ (xG p.1) i) := lb_mono (min_le_right δ β) (hβ _ hxA i)
        have h3 := lb_add h1 h2
        rw [sub_add_cancel] at h3
        exact lb_mono (min_le_right _ _) h3
    · have := lowB_spec X _ hxX (Fin.natAdd n i)
      simp only [Fin.append_right] at this
      exact lb_mono (min_le_left _ _) this

variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- **The thickened graph object**: the points `(x, y, z, t)` with `(x, z, t) ∈ X` and `y - φ(x) ∈ 𝔬(0, δ)ⁿ`. -/
def graphObj : VFObject (M := M) S ((n + n) + k) :=
  (graphPull φ code S k hcode hcode_eq).pullObj h00 hc hκ hs hv (VFObject.product hc X (polyDiscObject hc hδ n))
    (graph_good (G := G) hc A φ code hcode hcode_eq hδ X hAc hcont hβ hX)

/-- The base `S ∪ {(x, y)} ∪ {y - φ(x)}`. -/
def gBase (S : Set M) (φ : (Fin n → VF M) → (Fin n → VF M)) (x y : Fin n → VF M) : Set M :=
  adjoinPt S (Fin.append x y) ∪ Set.range (vfValues (fun i => y i - φ x i))

omit [M ⊨ Axioms.ACVF] in
theorem adjoinPt_left_sub (S : Set M) (x y : Fin n → VF M) : adjoinPt S x ⊆ adjoinPt S (Fin.append x y) := by
  rintro b (hb | ⟨j, rfl⟩)
  · exact Or.inl hb
  · refine Or.inr ⟨Fin.castAdd n j, ?_⟩
    show (Fin.append x y (Fin.castAdd n j)).val = (x j).val
    rw [Fin.append_left]

theorem gBase_left (S : Set M) (x y : Fin n → VF M) : adjoinPt S (Fin.append x y) ⊆ gBase S φ x y :=
  Set.subset_union_left

theorem gBase_x (S : Set M) (x y : Fin n → VF M) : adjoinPt S x ⊆ gBase S φ x y :=
  (adjoinPt_left_sub S x y).trans Set.subset_union_left

theorem gBase_u (S : Set M) (x y : Fin n → VF M) : adjoinPt S (fun i => y i - φ x i) ⊆ gBase S φ x y := by
  rintro b (hb | hb)
  · exact Or.inl (Or.inl hb)
  · exact Or.inr hb

/-- **The fibre of the thickened graph at `(x, y)` is `X_x × (𝔬(0, δ)ⁿ)_{y - φ(x)}`.** -/
theorem fibre_graphObj (x y : Fin n → VF M) :
    extObj (gBase_left φ S x y)
        (fibreObject (graphObj (G := G) hc A φ code hcode hcode_eq hδ X hAc hcont hβ hX h00 hκ hs hv)
          (Fin.append x y)) =
      VFObject.product hc (extObj (gBase_x φ S x y) (fibreObject X x))
        (extObj (gBase_u φ S x y)
          (fibreObject (n := n) (k := 0) (polyDiscObject hc hδ n) (fun i => y i - φ x i))) := by
  have key : ∀ (zz : Fin k → VF M),
      thetaG φ (Fin.append (Fin.append x y) zz) = Fin.append (Fin.append x zz) (fun i => y i - φ x i) := by
    intro zz
    rw [thetaG, xG_append, yG_append, zG_append]
  have eu : ∀ (e' : Fin 0 → VF M), (@Fin.append n 0 (VF M) (fun i => y i - φ x i) e') = fun i => y i - φ x i :=
    fun e' => funext fun i => Fin.append_left _ _ i
  refine obj_ext rfl (fun p => ?_) ?_
  · show ((thetaG φ (Fin.append (Fin.append x y) p.1), p.2) :
          Mixed M ((n + k) + n) (X.labels + (polyDiscObject hc hδ n).labels)) ∈
        (VFObject.product hc X (polyDiscObject hc hδ n)).carrier.carrier ↔
      (p.1, p.2) ∈ (mixedProductDomain (extObj (gBase_x φ S x y) (fibreObject X x)).carrier
        (extObj (gBase_u φ S x y)
          (fibreObject (n := n) (k := 0) (polyDiscObject hc hδ n) (fun i => y i - φ x i))).carrier).carrier
    rw [mem_prod_graph, mem_mixedProductDomain, xG_append, yG_append, zG_append]
    refine and_congr Iff.rfl ?_
    show _ ↔ ((@Fin.append n 0 (VF M) (fun i => y i - φ x i) (p.1 ∘ Fin.natAdd k), p.2 ∘ Fin.natAdd X.labels) :
      Mixed M n (polyDiscObject hc hδ n).labels) ∈ (polyDiscObject hc hδ n).carrier.carrier
    rw [eu, mem_polyDiscObject]
  · rintro ⟨zz, t⟩ hA hB
    have hA' : ((thetaG φ (Fin.append (Fin.append x y) zz), t) :
        Mixed M ((n + k) + n) (X.labels + (polyDiscObject hc hδ n).labels)) ∈
        (VFObject.product hc X (polyDiscObject hc hδ n)).carrier.carrier := hA
    have hB' : (zz, t) ∈ (mixedProductDomain (extObj (gBase_x φ S x y) (fibreObject X x)).carrier
        (extObj (gBase_u φ S x y)
          (fibreObject (n := n) (k := 0) (polyDiscObject hc hδ n) (fun i => y i - φ x i))).carrier).carrier := hB
    show gammaMapValue (productForm hc X (polyDiscObject hc hδ n))
        ⟨(thetaG φ (Fin.append (Fin.append x y) zz), t), hA'⟩ =
      gammaMapValue (productForm hc (extObj (gBase_x φ S x y) (fibreObject X x))
        (extObj (gBase_u φ S x y)
          (fibreObject (n := n) (k := 0) (polyDiscObject hc hδ n) (fun i => y i - φ x i)))) ⟨(zz, t), hB'⟩
    rw [productForm_value, productForm_value]
    congr 1
    · refine gammaMapValue_congr X.form _ _ ?_
      show ((thetaG φ (Fin.append (Fin.append x y) zz) ∘ Fin.castAdd n,
          t ∘ Fin.castAdd (polyDiscObject hc hδ n).labels) : Mixed M (n + k) X.labels) =
        (Fin.append x (zz ∘ Fin.castAdd 0), t ∘ Fin.castAdd (polyDiscObject hc hδ n).labels)
      rw [key zz]
      refine Prod.ext ?_ rfl
      funext j
      simp only [Function.comp_apply, Fin.append_left]
      rfl
    · exact (polyDisc_form hc hδ n _ _).trans (polyDisc_form hc hδ n _ _).symm

variable (G) in
/-- **The value of the thickened graph at `(x, y)`**: the value of `X` at `x` if `y - φ(x) ∈ 𝔬(0, δ)ⁿ`, and `0`
otherwise. -/
theorem valueAt_graphObj (x y : Fin n → VF M) :
    baseChangeKRC hc G (gBase_left φ S x y)
        (valueAt hc G (n := n + n) (k := k)
          (graphObj (G := G) hc A φ code hcode hcode_eq hδ X hAc hcont hβ hX h00 hκ hs hv) (Fin.append x y)) =
      baseChangeKRC hc G (gBase_x φ S x y) (valueAt hc G (n := n) (k := k) X x) *
        (if ∀ i, δ.val < vfValue (y i - φ x i) then 1 else 0) := by
  have e2 : toKRC hc G _ (cls hc (extObj (gBase_u φ S x y)
      (fibreObject (n := n) (k := 0) (polyDiscObject hc hδ n) (fun i => y i - φ x i)))) =
      if ∀ i, δ.val < vfValue (y i - φ x i) then 1 else 0 := by
    have h := congrArg (baseChangeKRC hc G (gBase_u φ S x y)) (valueAt_polyDisc hc hδ G n (fun i => y i - φ x i))
    have h' : baseChangeKRC hc G (gBase_u φ S x y)
        (valueAt hc G (n := n) (k := 0) (polyDiscObject hc hδ n) (fun i => y i - φ x i)) =
        toKRC hc G _ (cls hc (extObj (gBase_u φ S x y)
          (fibreObject (n := n) (k := 0) (polyDiscObject hc hδ n) (fun i => y i - φ x i)))) := by
      show toKRC hc G _ (baseChange hc G _
        (cls hc (fibreObject (n := n) (k := 0) (polyDiscObject hc hδ n) (fun i => y i - φ x i)))) = _
      rw [baseChange_cls]
    rw [← h', h]
    split_ifs
    · exact map_one _
    · exact map_zero _
  show toKRC hc G _ (baseChange hc G (gBase_left φ S x y)
      (cls hc (fibreObject (graphObj (G := G) hc A φ code hcode hcode_eq hδ X hAc hcont hβ hX h00 hκ hs hv)
        (Fin.append x y)))) =
    toKRC hc G _ (baseChange hc G (gBase_x φ S x y) (cls hc (fibreObject X x))) * _
  rw [baseChange_cls, baseChange_cls, fibre_graphObj, ← e2, ← map_mul]
  exact congrArg _ (ringClass_product G hc _ _ _)

end Object

end FourierSection2.Bounded.Graph
