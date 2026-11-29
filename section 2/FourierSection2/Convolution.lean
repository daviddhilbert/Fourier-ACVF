import FourierSection2.ChangeOfVariables
import Integration7.GammaRelativeTranslations
import Integration7.GammaFunLemma75
import Integration7.SelectedDensityGraphRowMaps
import Integration7.GammaFunHeadPositiveLinearity
import Integration7.HeadFibreDensityGraphs

/-!
# Convolution on `fn(VFⁿ⁺¹, KRC)`

Convention 2.17 defines `(f * g)(a) = ∫_x f(x) g(a - x) ∈ KRC_a` on the additive group `VFⁿ⁺¹`: the
function `(x, a) ↦ f(x) g(a - x)` is a pullback of the product of `f` and `g`, and its integral
over `x` is a function of `a` by the Fubini property.

* **Pullbacks.** For a real-definable map `θ : VF^{m+1} → VF^{n+1}` whose values are definable
  over the point (`VFPointMap`), the pullback of a representative keeps its fibres: the
  representative is reindexed along `θ` through its density graph (a native presentation on
  `{(z, r, ω) : (θ z, r, ω) ∈ Γ(ω)}`), and needs no Jacobian. Its value at `z` is the value
  at `θ z`, base-changed from `S⟨θ z⟩ ≤ S⟨z⟩` (`krcValue_pullRep`). On functions this gives
  `Fn.pull` with `(θ^* f)(z) = f(θ z)` (`Fn.value_pull`).
* **The maps.** The projection `(x, a) ↦ x` and the difference `(x, a) ↦ a - x` on
  `VF^{(n+1)+(n+1)}` (`diffPointMap`, built from `L_RV` terms like upstream `subtractMap`).
* **The convolution.** `conv f g` integrates the first block of coordinates out of
  `(x, a) ↦ f(x) g(a - x)` by iterated head integrals; the last step is a single head integral,
  so `(f * g)(a)` is the integral, over `S⟨a⟩`, of a function in `fn(VF, KRC)` over `S⟨a⟩`
  (`Fn.value_conv`), and `∫ f * g = ∫_{(x,a)} f(x) g(a - x)` (`Fn.integral_conv`). For `n = 0` the
  fibre is explicit: its value at `x` is `f(x) g(a - x)`, base-changed to `S⟨x, a⟩`
  (`Fn.value_conv_fibre`). A form `ω` on the group gives `f *_ω g = (ω f) * g`
  (`Fn.convWith`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier
  PresentedSet pointSpace)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Real point maps -/

section PointMaps

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

variable {N p a : ℕ}

/-- The codes of `(z, r) ↦ (z ∘ τ - z ∘ σ, r)`. -/
def diffCodes (σ τ : Fin p → Fin N) (z : Fin N ⊕ Fin a → M) : Fin p ⊕ Fin a → M :=
  Sum.elim (fun i => subCode (z (.inl (τ i))) (z (.inl (σ i)))) (fun l => z (.inr l))

/-- **`(z, r) ↦ (z ∘ τ - z ∘ σ, r)`**, a real-definable map (from the `L_RV` term `u - v`, as
upstream `subtractMap`). -/
def diffPointMap (σ τ : Fin p → Fin N) (S : Set M) :
    Map (PresentedSet.univ (pointSpace (M := M) N a) S) (PresentedSet.univ (pointSpace (M := M) p a) S) :=
  Map.ofCodes _
    (fun q => (fun i => (show VF (M := M) from q.1 (τ i)) - (show VF (M := M) from q.1 (σ i)), q.2))
    (diffCodes σ τ)
    (by
      intro i
      cases i with
      | inl i =>
        have h := subCode_definable (α := Fin N ⊕ Fin a) S (Sum.inl (τ i)) (Sum.inl (σ i))
        exact h
      | inr i =>
        have h := rawProj (α := Fin N ⊕ Fin a) S (Sum.inr i)
        exact h)
    (by
      intro c
      refine ⟨fun i => ?_, fun i => c.property.2 i⟩
      simp only [diffCodes, Sum.elim_inl, Function.comp_apply]
      let x : VF (M := M) := ⟨c.val (.inl (τ i)), by
        simpa [Function.comp_def, sortEval, iVF] using c.property.1 (τ i)⟩
      let y : VF (M := M) := ⟨c.val (.inl (σ i)), by
        simpa [Function.comp_def, sortEval, iVF] using c.property.1 (σ i)⟩
      have hs : subCode (c.val (.inl (τ i))) (c.val (.inl (σ i))) = (x - y).val := subCode_eq x y
      rw [hs]
      exact (x - y).property)
    (by
      intro c
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      simpa [diffCodes] using
        (subCode_eq (⟨c.val (.inl (τ i)), c.property.1 (τ i)⟩ : VF (M := M))
          (⟨c.val (.inl (σ i)), c.property.1 (σ i)⟩ : VF (M := M))))

theorem diffPointMap_value (σ τ : Fin p → Fin N) (S : Set M)
    (q : PresentedSet.univ (pointSpace (M := M) N a) S) :
    (diffPointMap σ τ S q).val =
      (fun i => (show VF (M := M) from q.val.1 (τ i)) - (show VF (M := M) from q.val.1 (σ i)), q.val.2) := rfl

end PointMaps

namespace Setting

variable (S : Setting M) {m n k : ℕ}

/-- **A VF point map** `θ : VF^{m+1} → VF^{n+1}`: real-definable over `S` on every
`VF^{m+1} × RVᵃ` as `(z, r) ↦ (θ z, r)`, with `θ z` definable over `S⟨z⟩`. -/
structure VFPointMap (S : Setting M) (m n : ℕ) where
  toFun : (Fin (m+1) → VFType (M := M)) → Fin (n+1) → VFType (M := M)
  map : ∀ a : ℕ, SpecialTransformations.Section5.Map
    (PresentedSet.univ (pointSpace (M := M) (m+1) a) S.base.real)
    (PresentedSet.univ (pointSpace (M := M) (n+1) a) S.base.real)
  map_val : ∀ a q, (map a q).val = (toFun q.val.1, q.val.2)
  mem : ∀ z i, (toFun z i).val ∈ (S.extendVF z).base.real

variable {S}

/-- `S⟨θ z⟩ ≤ S⟨z⟩`. -/
theorem VFPointMap.le (θ : S.VFPointMap m n) (z : Fin (m+1) → VFType (M := M)) :
    (S.extendVF (θ.toFun z)).Le (S.extendVF z) :=
  S.le_extendVF_of_mem _ _ (θ.mem z)

variable (S)

/-! ### Pullback of a representative -/

/-- The density graph of `F`, pulled back along `θ`. -/
def pullCarrier (θ : S.VFPointMap m n) (F : S.Rep n k) : Set (Point (M := M) (m+1) (F.arity+1)) :=
  {q | (θ.toFun q.1, q.2) ∈ F.family.densityGraph.domain.carrier}

theorem pullCarrier_gamma (θ : S.VFPointMap m n) (F : S.Rep n k) :
    GammaSetDefinable S.base (S.pullCarrier θ F) := by
  have h := (gammaLogicInput S.base).preimage_real (θ.map (F.arity+1)) F.gamma.densityGraph
  convert h using 1
  ext q
  constructor
  · intro hq
    refine ⟨⟨q, Set.mem_univ _⟩, rfl, ?_⟩
    rw [θ.map_val]
    exact hq
  · rintro ⟨p, rfl, hp⟩
    rw [θ.map_val] at hp
    exact hp

/-- The pulled-back density graph as a native set over the code context. -/
def pullDefSet (θ : S.VFPointMap m n) (F : S.Rep n k) :
    SpecialTransformations.Section5.DefSet (M := M) S.codes (m+1) (F.arity+1) :=
  SpecialTransformations.Section5.PresentedSet.mk (S.pullCarrier θ F)
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names (S.pullCarrier_gamma θ F))
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

/-- **The pullback `θ^* F`** of a representative: the native presentation on the pulled-back
density graph, with the labels of `F` and the last coordinate as its form. -/
def pullRep (θ : S.VFPointMap m n) (F : S.Rep n k) : S.Rep m k :=
  GammaFun.Presentation.ofNative S.hc S.C S.Ξ S.hΞ (S.pullDefSet θ F) (S.pullCarrier_gamma θ F)
    F.family.densityGraph.selected
    (fun z t => F.family.densityGraph.finite_selected (θ.toFun z) t)
    (Fin.last F.arity)
    (fun q hq => F.family.densityGraph_label_nonzero (θ.toFun q.1, q.2) hq)

variable (θ : S.VFPointMap m n) (F : S.Rep n k)

/-- The Γ-base of the row of `F` at `θ z` is dominated by the base of `S⟨z⟩`. -/
theorem pull_dominated (z : Fin (m+1) → VFType (M := M)) :
    GammaBaseDominated (S.rowBase (θ.toFun z)) (S.extendVF z).base :=
  GammaBaseDominated.of_subset ((S.rowBase_real_subset _).trans (θ.le z).real)
    ((S.rowBase_gamma_subset _).trans (θ.le z).gamma)

/-- The row of the density graph of `F` at `θ z`, as an object over `S⟨z⟩`. -/
def pullGraphRow (z : Fin (m+1) → VFType (M := M)) :
    GammaVolumeObjects (S.extendVF z).base (S.extendVF z).codes k :=
  ⟨((F.family.densityGraph.rowInContext (θ.toFun z)).extend (S.rowContext_subset _)).extend (θ.le z).codes,
    (((F.gamma.densityGraph_row S.hc (θ.toFun z)).extend (S.rowContext_subset _)).extend
      (θ.le z).codes).changeBase (S.pull_dominated θ z)⟩

/-- The density-graph row of `F` at `θ z` is the row of `θ^* F` at `z`: same carrier, labels
and form. -/
def pullRowIso (z : Fin (m+1) → VFType (M := M)) :
    RVVolumeIso (S.pullGraphRow θ F z).val
      (((S.pullRep θ F).family.rowInContext z).extend (S.rowContext_subset z)) := by
  let U := (S.pullGraphRow θ F z).val
  let V := ((S.pullRep θ F).family.rowInContext z).extend (S.rowContext_subset z)
  have hUV : U.underlying.obj.domain.carrier = V.underlying.obj.domain.carrier := rfl
  let e : U.underlying ≅ V.underlying := SpecialTransformations.Section4.rvFiniteIsoOfAmbient
    (U := U.underlying) (V := V.underlying) (SpecialTransformations.Section4.rvIsoOfCarrierEq
      U.underlying.obj.domain V.underlying.obj.domain U.underlying.obj.volume V.underlying.obj.volume
      hUV (fun _ => rfl))
  apply RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext z) e (fun _ => rfl)
  intro r
  exact (F.family.densityGraph_form_last ⟨(θ.toFun z, r.val), r.property⟩).symm

set_option maxHeartbeats 1000000 in
/-- **The value of a pullback**: `(θ^* F)(z) = F(θ z)`, base-changed from `S⟨θ z⟩ ≤ S⟨z⟩`. -/
theorem krcValue_pullRep (z : Fin (m+1) → VFType (M := M)) :
    S.krcValue (S.pullRep θ F) z = krcExt (θ.le z) (S.krcValue F (θ.toFun z)) := by
  let S' := S.extendVF z
  let x := θ.toFun z
  let U₀ := objExt (θ.le z) (S.rowObject F x)
  let W₀ := S.pullGraphRow θ F z
  let V₀ := S.rowObject (S.pullRep θ F) z
  let e1 := ((F.family.densityGraphRowIso S.hc x).extend (S.rowContext_subset x)).extend (θ.le z).codes
  have he1 : e1.GammaDefinable S'.base :=
    (((F.gamma.densityGraphRowIso S.hc x).extend (S.rowContext_subset x)).extend (θ.le z).codes).baseMono
      ((S.rowBase_real_subset _).trans (θ.le z).real) ((S.rowBase_gamma_subset _).trans (θ.le z).gamma)
  have h1 := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext z) S'.base
    (U := ⟨U₀.val, (HK.RVVolumeObject.Gamma.positive_iff _).mp U₀.property⟩) (V := W₀) e1 he1
  have h2 := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext z) S'.base
    (U := W₀) (V := ⟨V₀.val, (HK.RVVolumeObject.Gamma.positive_iff _).mp V₀.property⟩)
    (S.pullRowIso θ F z) (gamma_volume_iso_of_label_identity S.hc _ W₀.property rfl (fun _ => rfl))
  rw [krcValue, krcValue, krcExt_krcOf, rowValue, rowValue, classExt_rvClass]
  exact congrArg (S'.krcOf (k+1)) (h1.trans h2).symm

/-! ### The projection and the difference -/

/-- `S⟨z⟩` is closed under subtraction in `VF`. -/
theorem sub_mem_base (T : Setting M) {x y : VFType (M := M)} (hx : x.val ∈ T.base.real)
    (hy : y.val ∈ T.base.real) : (x - y).val ∈ T.base.real := by
  have hcl : (closureBase T.base).real = T.base.real := by rw [T.closureBase_base]
  rw [← hcl] at hx hy ⊢
  have hneg := closureBase_real_fun_mem T.hc T.base Fn.vfNeg ![y.val]
    (by intro i; fin_cases i; exact hy)
  have h := closureBase_real_fun_mem T.hc T.base Fn.vfAdd
    ![x.val, Structure.funMap (L := LRV) Fn.vfNeg ![y.val] ]
    (by intro i; fin_cases i; exacts [hx, hneg])
  exact h

/-- **The projection `(x, a) ↦ x`** of `VF^{(n+1)+(n+1)}` onto its first block. -/
def projFirst (n : ℕ) : S.VFPointMap ((n+1)+n) n where
  toFun z := z ∘ Fin.castAdd (n+1)
  map _ := mixedCoordinatePointMap (Fin.castAdd (n+1)) id S.base.real
  map_val _ _ := rfl
  mem z i := S.extendVF_contains z (Fin.castAdd (n+1) i)

/-- **The difference `(x, a) ↦ a - x`** on `VF^{(n+1)+(n+1)}`. -/
def diffMap (n : ℕ) : S.VFPointMap ((n+1)+n) n where
  toFun z i := z (Fin.natAdd (n+1) i) - z (Fin.castAdd (n+1) i)
  map _ := diffPointMap (Fin.castAdd (n+1)) (Fin.natAdd (n+1)) S.base.real
  map_val _ _ := rfl
  mem z _ := sub_mem_base _ (S.extendVF_contains z _) (S.extendVF_contains z _)

/-! ### Pullback of functions -/

namespace FRep

variable {S}

/-- The pullback of a signed sum of representatives. -/
def pull (θ : S.VFPointMap m n) (P : S.FRep n) : S.FRep m :=
  ⟨P.pos.map (fun F => ⟨F.1, S.pullRep θ F.2⟩), P.neg.map (fun F => ⟨F.1, S.pullRep θ F.2⟩)⟩

theorem value_pull (θ : S.VFPointMap m n) (P : S.FRep n) (z : Fin (m+1) → VFType (M := M)) :
    (P.pull θ).value z = krcExt (θ.le z) (P.value (θ.toFun z)) := by
  simp only [value, pull, listValue, List.map_map, Function.comp_def, map_sub, map_list_sum,
    krcValue_pullRep]

end FRep

namespace Fn

variable {S}

/-- **The pullback `θ^* f`** of `f ∈ fn(VFⁿ⁺¹, KRC)` along a VF point map (a pullback
reindexes the family of a representative and needs no Jacobian). -/
def pull (θ : S.VFPointMap m n) (f : S.Fn n) : S.Fn m :=
  Quotient.map (FRep.pull θ) (fun P Q (h : ∀ x, P.value x = Q.value x) z => by
    rw [FRep.value_pull, FRep.value_pull, h]) f

/-- **`(θ^* f)(z) = f(θ z)`**, base-changed from `S⟨θ z⟩ ≤ S⟨z⟩`. -/
theorem value_pull (θ : S.VFPointMap m n) (f : S.Fn n) (z : Fin (m+1) → VFType (M := M)) :
    (f.pull θ).value z = krcExt (θ.le z) (f.value (θ.toFun z)) := by
  induction f using Quotient.inductionOn with
  | h P => exact FRep.value_pull θ P z

theorem pull_add (θ : S.VFPointMap m n) (f g : S.Fn n) : (f + g).pull θ = f.pull θ + g.pull θ :=
  Fn.ext fun z => by rw [value_pull, Fn.value_add, Fn.value_add, value_pull, value_pull, map_add]

theorem pull_mul (θ : S.VFPointMap m n) (f g : S.Fn n) : (f * g).pull θ = f.pull θ * g.pull θ :=
  Fn.ext fun z => by rw [value_pull, Fn.value_mul, Fn.value_mul, value_pull, value_pull, map_mul]

theorem pull_one (θ : S.VFPointMap m n) : (1 : S.Fn n).pull θ = 1 :=
  Fn.ext fun z => by rw [value_pull, Fn.value_one, Fn.value_one, map_one]

/-! ### Iterated head integrals -/

/-- Integrating out the first `j` coordinates, one head coordinate at a time. -/
def headIntegralIter {p : ℕ} : (j : ℕ) → S.Fn (p + j) → S.Fn p
  | 0, f => f
  | j+1, f => headIntegralIter j (headIntegral f)

theorem integral_headIntegralIter {p : ℕ} : ∀ (j : ℕ) (f : S.Fn (p + j)),
    (headIntegralIter j f).integral = f.integral
  | 0, _ => rfl
  | j+1, f => (integral_headIntegralIter j (headIntegral f)).trans (integral_headIntegral f)

theorem headIntegralIter_add {p : ℕ} : ∀ (j : ℕ) (f g : S.Fn (p + j)),
    headIntegralIter j (f + g) = headIntegralIter j f + headIntegralIter j g
  | 0, _, _ => rfl
  | j+1, f, g => by
    show headIntegralIter j (headIntegral (f + g)) = headIntegralIter j (headIntegral f) + headIntegralIter j (headIntegral g)
    rw [headIntegral_add, headIntegralIter_add j]

/-! ### The convolution -/

/-- **The function `(x, a) ↦ f(x) g(a - x)`** on `VF^{(n+1)+(n+1)}`, the pullback of the
product of `f` and `g` along `(x, a) ↦ (x, a - x)`. -/
def convIntegrand (f g : S.Fn n) : S.Fn ((n+1)+n) :=
  f.pull (S.projFirst n) * g.pull (S.diffMap n)

theorem value_convIntegrand (f g : S.Fn n) (z : Fin ((n+1)+(n+1)) → VFType (M := M)) :
    (convIntegrand f g).value z =
      krcExt ((S.projFirst n).le z) (f.value ((S.projFirst n).toFun z)) *
        krcExt ((S.diffMap n).le z) (g.value ((S.diffMap n).toFun z)) :=
  (Fn.value_mul _ _ z).trans (congrArg₂ (· * ·) (value_pull _ f z) (value_pull _ g z))

theorem projFirst_toFun (z : Fin ((n+1)+(n+1)) → VFType (M := M)) :
    (S.projFirst n).toFun z = z ∘ Fin.castAdd (n+1) := rfl

theorem diffMap_toFun (z : Fin ((n+1)+(n+1)) → VFType (M := M)) :
    (S.diffMap n).toFun z = fun i => z (Fin.natAdd (n+1) i) - z (Fin.castAdd (n+1) i) := rfl

/-- **The convolution `f * g`** on the additive group `VFⁿ⁺¹`: `(x, a) ↦ f(x) g(a - x)`
with the first block `x` integrated out (the Fubini property with `E` the coordinates of `a`). -/
def conv (f g : S.Fn n) : S.Fn n :=
  headIntegral (headIntegralIter (p := n+1) n (convIntegrand f g))

/-- **`(f * g)(a) ∈ KRC_a` is an integral over `S⟨a⟩`**: the integral of the fibre at
`a` of the function obtained by integrating out all but the last coordinate of `x`. -/
theorem value_conv (f g : S.Fn n) (a : Fin (n+1) → VFType (M := M)) :
    (conv f g).value a = ((headIntegralIter (p := n+1) n (convIntegrand f g)).fibre a).integral :=
  value_headIntegral _ a

/-- **`∫ f * g = ∫_{(x, a)} f(x) g(a - x)`** (Fubini). -/
theorem integral_conv (f g : S.Fn n) : (conv f g).integral = (convIntegrand f g).integral := by
  rw [conv, integral_headIntegral, integral_headIntegralIter]

/-- **On `VF`**: the fibre of the integrand at `a`, at `x`, is `f(θ₁(x, a)) g(θ₂(x, a))`,
base-changed to `S⟨x, a⟩`, where `θ₁(x, a) = x` (`projFirst_cons`) and `θ₂(x, a) = a - x`
(`diffMap_cons`). With `value_conv`, `(f * g)(a) = ∫_{x ∈ VF} f(x) g(a - x)` over `S⟨a⟩`. -/
theorem value_conv_fibre (f g : S.Fn 0) (a x : Fin (0+1) → VFType (M := M)) :
    castKRC (S.extendVF_cons a x) (((headIntegralIter (p := 0+1) 0 (convIntegrand f g)).fibre a).value x) =
      krcExt ((S.projFirst 0).le _) (f.value ((S.projFirst 0).toFun (Fin.cons (x 0) a))) *
        krcExt ((S.diffMap 0).le _) (g.value ((S.diffMap 0).toFun (Fin.cons (x 0) a))) :=
  (value_fibre _ a x).trans (value_convIntegrand f g _)

theorem projFirst_cons (x a : Fin (0+1) → VFType (M := M)) :
    (S.projFirst 0).toFun (Fin.cons (x 0) a) = x := by
  funext i
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  subst hi
  rfl

theorem diffMap_cons (x a : Fin (0+1) → VFType (M := M)) :
    (S.diffMap 0).toFun (Fin.cons (x 0) a) = fun i => a i - x i := by
  funext i
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  subst hi
  rfl

theorem conv_add_left (f f' g : S.Fn n) : conv (f + f') g = conv f g + conv f' g := by
  rw [conv, conv, conv, convIntegrand, convIntegrand, convIntegrand]
  rw [pull_add, add_mul, headIntegralIter_add, headIntegral_add]

theorem conv_add_right (f g g' : S.Fn n) : conv f (g + g') = conv f g + conv f g' := by
  rw [conv, conv, conv, convIntegrand, convIntegrand, convIntegrand]
  rw [pull_add, mul_add, headIntegralIter_add, headIntegral_add]

/-- **The convolution with respect to a form `ω`**: `f *_ω g = (ω f) * g`, i.e.
`(f *_ω g)(a) = ∫_{(x, ω)} f(x) g(a - x)`. -/
def convWith (ω : S.Form n) (f g : S.Fn n) : S.Fn n := conv (withForm ω f) g

end Fn

end Setting

end FourierSection2
