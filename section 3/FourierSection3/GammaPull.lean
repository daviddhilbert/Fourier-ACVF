import FourierSection3.Decomposition

/-!
# Pullback along maps with a `Γ`-definable graph

Section 2 pulls a representative back along a point map `θ` that is definable over the real part
of the base (`VFPointMap`, `pullRep`, `krcValue_pullRep`). The construction uses the real
definability of `θ` only to show that the pulled-back density graph is definable over `S`. Here
`θ` is any map such that preimages of `Γ`-definable sets are `Γ`-definable and `θ(z)` is definable
over `S⟨z⟩` (`GPointMap`); the rest of the construction and the value formula
`(θ^* F)(z) = F(θ z)` are those of Section 2 (`krcValue_gPullRep`, `value_frepGPull`).
This is used for the map that moves each point of an exceptional coset to the chosen centre of the
coset (Lemma 3.3).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier
  PresentedSet pointSpace)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **A point map with `Γ`-definable preimages.** `θ : VF^{m+1} → VF^{n+1}` pulls `Γ`-definable sets
(with any number of further `RV` coordinates) back to `Γ`-definable sets, and `θ(z)` is definable
over `S⟨z⟩`. -/
structure GPointMap (S : Setting M) (m n : ℕ) where
  toFun : (Fin (m+1) → VFType (M := M)) → Fin (n+1) → VFType (M := M)
  pre : ∀ (a : ℕ) (A : Set (Point (M := M) (n+1) a)), GammaSetDefinable S.base A →
    GammaSetDefinable S.base {q : Point (M := M) (m+1) a | (toFun q.1, q.2) ∈ A}
  mem : ∀ z i, (toFun z i).val ∈ (S.extendVF z).base.real

variable {S : Setting M} {m n k : ℕ}

/-- `S⟨θ z⟩ ≤ S⟨z⟩`. -/
theorem GPointMap.le (θ : GPointMap S m n) (z : Fin (m+1) → VFType (M := M)) :
    (S.extendVF (θ.toFun z)).Le (S.extendVF z) :=
  S.le_extendVF_of_mem _ _ (θ.mem z)

variable (S)

/-- The density graph of `F`, pulled back along `θ`. -/
def gPullCarrier (θ : GPointMap S m n) (F : S.Rep n k) : Set (Point (M := M) (m+1) (F.arity+1)) :=
  {q | (θ.toFun q.1, q.2) ∈ F.family.densityGraph.domain.carrier}

theorem gPullCarrier_gamma (θ : GPointMap S m n) (F : S.Rep n k) :
    GammaSetDefinable S.base (gPullCarrier S θ F) :=
  θ.pre (F.arity+1) _ F.gamma.densityGraph

/-- The pulled-back density graph as a native set over the code context. -/
def gPullDefSet (θ : GPointMap S m n) (F : S.Rep n k) :
    SpecialTransformations.Section5.DefSet (M := M) S.codes (m+1) (F.arity+1) :=
  SpecialTransformations.Section5.PresentedSet.mk (gPullCarrier S θ F)
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names (gPullCarrier_gamma S θ F))
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

/-- **The pullback `θ^* F`** of a representative along a `GPointMap`. -/
def gPullRep (θ : GPointMap S m n) (F : S.Rep n k) : S.Rep m k :=
  GammaFun.Presentation.ofNative S.hc S.C S.Ξ S.hΞ (gPullDefSet S θ F) (gPullCarrier_gamma S θ F)
    F.family.densityGraph.selected
    (fun z t => F.family.densityGraph.finite_selected (θ.toFun z) t)
    (Fin.last F.arity)
    (fun q hq => F.family.densityGraph_label_nonzero (θ.toFun q.1, q.2) hq)

variable (θ : GPointMap S m n) (F : S.Rep n k)

theorem gPull_dominated (z : Fin (m+1) → VFType (M := M)) :
    GammaBaseDominated (S.rowBase (θ.toFun z)) (S.extendVF z).base :=
  GammaBaseDominated.of_subset ((S.rowBase_real_subset _).trans (θ.le z).real)
    ((S.rowBase_gamma_subset _).trans (θ.le z).gamma)

/-- The row of the density graph of `F` at `θ z`, as an object over `S⟨z⟩`. -/
def gPullGraphRow (z : Fin (m+1) → VFType (M := M)) :
    GammaVolumeObjects (S.extendVF z).base (S.extendVF z).codes k :=
  ⟨((F.family.densityGraph.rowInContext (θ.toFun z)).extend (S.rowContext_subset _)).extend (θ.le z).codes,
    (((F.gamma.densityGraph_row S.hc (θ.toFun z)).extend (S.rowContext_subset _)).extend
      (θ.le z).codes).changeBase (gPull_dominated S θ z)⟩

/-- The density-graph row of `F` at `θ z` is the row of `θ^* F` at `z`. -/
def gPullRowIso (z : Fin (m+1) → VFType (M := M)) :
    RVVolumeIso (gPullGraphRow S θ F z).val
      (((gPullRep S θ F).family.rowInContext z).extend (S.rowContext_subset z)) := by
  let U := (gPullGraphRow S θ F z).val
  let V := ((gPullRep S θ F).family.rowInContext z).extend (S.rowContext_subset z)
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
theorem krcValue_gPullRep (z : Fin (m+1) → VFType (M := M)) :
    S.krcValue (gPullRep S θ F) z = krcExt (θ.le z) (S.krcValue F (θ.toFun z)) := by
  let S' := S.extendVF z
  let x := θ.toFun z
  let U₀ := objExt (θ.le z) (S.rowObject F x)
  let W₀ := gPullGraphRow S θ F z
  let V₀ := S.rowObject (gPullRep S θ F) z
  let e1 := ((F.family.densityGraphRowIso S.hc x).extend (S.rowContext_subset x)).extend (θ.le z).codes
  have he1 : e1.GammaDefinable S'.base :=
    (((F.gamma.densityGraphRowIso S.hc x).extend (S.rowContext_subset x)).extend (θ.le z).codes).baseMono
      ((S.rowBase_real_subset _).trans (θ.le z).real) ((S.rowBase_gamma_subset _).trans (θ.le z).gamma)
  have h1 := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext z) S'.base
    (U := ⟨U₀.val, (HK.RVVolumeObject.Gamma.positive_iff _).mp U₀.property⟩) (V := W₀) e1 he1
  have h2 := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext z) S'.base
    (U := W₀) (V := ⟨V₀.val, (HK.RVVolumeObject.Gamma.positive_iff _).mp V₀.property⟩)
    (gPullRowIso S θ F z) (gamma_volume_iso_of_label_identity S.hc _ W₀.property rfl (fun _ => rfl))
  rw [krcValue, krcValue, krcExt_krcOf, rowValue, rowValue, classExt_rvClass]
  exact congrArg (S'.krcOf (k+1)) (h1.trans h2).symm

variable {S}

/-- The pullback of a signed sum of representatives. -/
def frepGPull (θ : GPointMap S m n) (P : S.FRep n) : S.FRep m :=
  ⟨P.pos.map (fun F => ⟨F.1, gPullRep S θ F.2⟩), P.neg.map (fun F => ⟨F.1, gPullRep S θ F.2⟩)⟩

theorem value_frepGPull (θ : GPointMap S m n) (P : S.FRep n) (z : Fin (m+1) → VFType (M := M)) :
    (frepGPull θ P).value z = krcExt (θ.le z) (P.value (θ.toFun z)) := by
  simp only [FRep.value, frepGPull, listValue, List.map_map, Function.comp_def, map_sub, map_list_sum,
    krcValue_gPullRep]

end FourierSection3
