import FourierSection3.OODecomposition

/-!
# Restriction of representatives, with codes

For a set `D ⊆ VFⁿ⁺¹` definable over `S` and a term `F`, the **restricted term** `resRep S D F` has
as domain the density graph of `F` over `D`, with the density read off its last coordinate (the
construction of the pullback `GammaPull`, with the identity map and the carrier cut down to `D`).

* Its value is `F(x)` for `x ∈ D` (`krcValue_resRep_mem`) and `0` for `x ∉ D`
  (`krcValue_resRep_not_mem`), so for a representative `P` the class of `resFRep S D P` is
  `restrictFn S D ⟦P⟧` (`mk_resFRep`).
* Its code is **empty off `D`** (`code_resRep_not_mem`), and on `D` two points have the same code
  when `F` has the same code at them (`code_resRep_eq`).

`Fn.restrictFn` (`Indicator`) multiplies by the indicator; the product representative does not
keep track of codes, which this construction does.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier
  PresentedSet pointSpace)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {n k : ℕ}

/-! ### The identity as a `GPointMap` -/

/-- The identity of `VFⁿ⁺¹` as a point map with `Γ`-definable preimages. -/
def idGPointMap : GPointMap S n n where
  toFun := id
  pre := fun _ A hA => by convert hA using 1; ext q; exact Iff.rfl
  mem := fun z i => S.extendVF_contains z i

/-! ### The restricted term -/

/-- The density graph of `F` over `D`. -/
def resCarrier (D : VFSet S n) (F : S.Rep n k) : Set (Point (M := M) (n+1) (F.arity+1)) :=
  {q | q.1 ∈ D.carrier ∧ q ∈ F.family.densityGraph.domain.carrier}

theorem resCarrier_gamma (D : VFSet S n) (F : S.Rep n k) : GammaSetDefinable S.base (resCarrier S D F) := by
  have h1 := gamma_mixed_coordinate_preimage D.gamma (id : Fin (n+1) → Fin (n+1))
    (Fin.elim0 : Fin 0 → Fin (F.arity+1))
  have h := (gammaLogicInput S.base).inter h1 F.gamma.densityGraph
  convert h using 1
  ext q
  exact Iff.rfl

/-- The restricted density graph as a native set over the code context. -/
def resDefSet (D : VFSet S n) (F : S.Rep n k) :
    SpecialTransformations.Section5.DefSet (M := M) S.codes (n+1) (F.arity+1) :=
  SpecialTransformations.Section5.PresentedSet.mk (resCarrier S D F)
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names (resCarrier_gamma S D F))
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

/-- **The restriction of a term to `D`.** -/
def resRep (D : VFSet S n) (F : S.Rep n k) : S.Rep n k :=
  GammaFun.Presentation.ofNative S.hc S.C S.Ξ S.hΞ (resDefSet S D F) (resCarrier_gamma S D F)
    F.family.densityGraph.selected
    (fun z t => (F.family.densityGraph.finite_selected z t).subset (fun _ hr => ⟨hr.1.2, hr.2⟩))
    (Fin.last F.arity)
    (fun q hq => F.family.densityGraph_label_nonzero q hq.2)

variable (D : VFSet S n) (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M))

/-- Over `D`, the density-graph row of `F` at `x` is the row of the restriction. -/
def resRowIso (hx : x ∈ D.carrier) :
    RVVolumeIso (gPullGraphRow S (idGPointMap S) F x).val
      (((resRep S D F).family.rowInContext x).extend (S.rowContext_subset x)) := by
  let U := (gPullGraphRow S (idGPointMap S) F x).val
  let V := ((resRep S D F).family.rowInContext x).extend (S.rowContext_subset x)
  have hUV : U.underlying.obj.domain.carrier = V.underlying.obj.domain.carrier := by
    ext r
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  let e : U.underlying ≅ V.underlying := SpecialTransformations.Section4.rvFiniteIsoOfAmbient
    (U := U.underlying) (V := V.underlying) (SpecialTransformations.Section4.rvIsoOfCarrierEq
      U.underlying.obj.domain V.underlying.obj.domain U.underlying.obj.volume V.underlying.obj.volume
      hUV (fun _ => rfl))
  apply RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext x) e (fun _ => rfl)
  intro r
  exact (F.family.densityGraph_form_last ⟨(x, r.val), r.property⟩).symm

set_option maxHeartbeats 1000000 in
/-- **On `D`, the restriction has the value of `F`.** -/
theorem krcValue_resRep_mem (hx : x ∈ D.carrier) : S.krcValue (resRep S D F) x = S.krcValue F x := by
  let θ := idGPointMap S (n := n)
  let S' := S.extendVF x
  let U₀ := objExt (θ.le x) (S.rowObject F (θ.toFun x))
  let W₀ := gPullGraphRow S θ F x
  let V₀ := S.rowObject (resRep S D F) x
  let e1 := ((F.family.densityGraphRowIso S.hc (θ.toFun x)).extend (S.rowContext_subset _)).extend (θ.le x).codes
  have he1 : e1.GammaDefinable S'.base :=
    (((F.gamma.densityGraphRowIso S.hc (θ.toFun x)).extend (S.rowContext_subset _)).extend (θ.le x).codes).baseMono
      ((S.rowBase_real_subset _).trans (θ.le x).real) ((S.rowBase_gamma_subset _).trans (θ.le x).gamma)
  have h1 := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) S'.base
    (U := ⟨U₀.val, (HK.RVVolumeObject.Gamma.positive_iff _).mp U₀.property⟩) (V := W₀) e1 he1
  have h2 := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) S'.base
    (U := W₀) (V := ⟨V₀.val, (HK.RVVolumeObject.Gamma.positive_iff _).mp V₀.property⟩)
    (resRowIso S D F x hx) (gamma_volume_iso_of_label_identity S.hc _ W₀.property rfl (fun _ => rfl))
  have hval : S.krcValue (resRep S D F) x = krcExt (θ.le x) (S.krcValue F (θ.toFun x)) := by
    rw [krcValue, krcValue, krcExt_krcOf, rowValue, rowValue, classExt_rvClass]
    exact congrArg (S'.krcOf (k+1)) (h1.trans h2).symm
  exact hval.trans (krcExt_refl _ _ _)

/-- **Off `D`, the restriction vanishes.** -/
theorem krcValue_resRep_not_mem (hx : x ∉ D.carrier) : S.krcValue (resRep S D F) x = 0 := by
  have hR : VolumeObjectGamma (S.rowObject (resRep S D F) x).val (S.extendVF x).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (resRep S D F) x).property
  have hE : (S.rowObject (resRep S D F) x).val.underlying.obj.domain.carrier = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun r hr => hx (show (x, r) ∈ resCarrier S D F from hr).1
  let E := GammaVolumeObjects.empty (S.extendVF x).base (S.extCodeContext x).base k
  have h := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
    (U := ⟨_, hR⟩) (V := E)
    (RVVolumeIso.of_empty S.hc (S.extCodeContext x) _ _ hE rfl)
    (gamma_volume_iso_of_empty _ hE)
  have h0 : S.rowValue (resRep S D F) x = 0 :=
    h.trans (gammaVolumeBlowupClass_empty S.hc (S.extCodeContext x) (S.extendVF x).base k)
  rw [krcValue, h0]
  simp [krcOf, KRCRing.ofDegree_zero]

/-! ### Codes of the restricted term -/

variable {S D F}

/-- **Off `D`, the code of the restriction is empty.** -/
theorem code_resRep_not_mem {x : Fin (n+1) → VFType (M := M)} (hx : x ∉ D.carrier) :
    code S (resRep S D F) x = ∅ := by
  ext r'
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hr'
  obtain ⟨r, hr, -⟩ := dom_of_densGraph (resRep S D F) x r' hr'
  exact hx (show (x, r) ∈ resCarrier S D F from hr).1

/-- **On `D`, the code of the restriction is determined by the code of the term.** -/
theorem code_resRep_eq {x y : Fin (n+1) → VFType (M := M)} (hxy : x ∈ D.carrier ↔ y ∈ D.carrier)
    (hc : x ∈ D.carrier → code S F x = code S F y) :
    code S (resRep S D F) x = code S (resRep S D F) y := by
  apply code_eq_of_fibre (resRep S D F) x y _ (fun r _ _ => rfl)
  intro r
  show x ∈ D.carrier ∧ (x, r) ∈ densGraph S F ↔ y ∈ D.carrier ∧ (y, r) ∈ densGraph S F
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hxy.mp hx, show r ∈ code S F y from hc hx ▸ h⟩
  · rintro ⟨hy, h⟩
    have hx := hxy.mpr hy
    exact ⟨hx, show r ∈ code S F x from (hc hx).symm ▸ h⟩

/-! ### Restricted representatives -/

variable (S D)

/-- The restriction of a representative to `D`. -/
def resFRep {n : ℕ} (D : VFSet S n) (P : S.FRep n) : S.FRep n :=
  ⟨P.pos.map (fun F => ⟨F.1, resRep S D F.2⟩), P.neg.map (fun F => ⟨F.1, resRep S D F.2⟩)⟩

variable {S D}

theorem listValue_res_mem {x : Fin (n+1) → VFType (M := M)} (hx : x ∈ D.carrier) :
    ∀ L : List (S.AnyRep n), S.listValue (L.map (fun F => ⟨F.1, resRep S D F.2⟩)) x = S.listValue L x
  | [] => rfl
  | F :: L => by
    simp only [listValue, List.map_cons, List.sum_cons] at listValue_res_mem ⊢
    rw [krcValue_resRep_mem S D F.2 x hx]
    congr 1
    exact listValue_res_mem hx L

theorem listValue_res_not_mem {x : Fin (n+1) → VFType (M := M)} (hx : x ∉ D.carrier) :
    ∀ L : List (S.AnyRep n), S.listValue (L.map (fun F => ⟨F.1, resRep S D F.2⟩)) x = 0
  | [] => rfl
  | F :: L => by
    simp only [listValue, List.map_cons, List.sum_cons] at listValue_res_not_mem ⊢
    rw [krcValue_resRep_not_mem S D F.2 x hx, zero_add]
    exact listValue_res_not_mem hx L

theorem value_resFRep_mem (P : S.FRep n) {x : Fin (n+1) → VFType (M := M)} (hx : x ∈ D.carrier) :
    (resFRep S D P).value x = P.value x := by
  exact congrArg₂ (· - ·) (listValue_res_mem hx P.pos) (listValue_res_mem hx P.neg)

theorem value_resFRep_not_mem (P : S.FRep n) {x : Fin (n+1) → VFType (M := M)} (hx : x ∉ D.carrier) :
    (resFRep S D P).value x = 0 := by
  exact (congrArg₂ (· - ·) (listValue_res_not_mem hx P.pos) (listValue_res_not_mem hx P.neg)).trans (sub_zero 0)

/-- **The class of the restricted representative is the restriction of the class.** -/
theorem mk_resFRep (P : S.FRep n) : (⟦resFRep S D P⟧ : S.Fn n) = restrictFn S D ⟦P⟧ := by
  apply Fn.ext
  intro x
  by_cases hx : x ∈ D.carrier
  · exact (value_resFRep_mem P hx).trans (value_restrictFn_mem S D x ⟦P⟧ hx).symm
  · exact (value_resFRep_not_mem P hx).trans (value_restrictFn_not_mem S D x ⟦P⟧ hx).symm

theorem mem_resFRep_terms {P : S.FRep n} {G : S.AnyRep n} (hG : G ∈ (resFRep S D P).pos ++ (resFRep S D P).neg) :
    ∃ F ∈ P.pos ++ P.neg, G = ⟨F.1, resRep S D F.2⟩ := by
  rcases List.mem_append.mp hG with h | h
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp h
    exact ⟨F, List.mem_append.mpr (Or.inl hF), rfl⟩
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp h
    exact ⟨F, List.mem_append.mpr (Or.inr hF), rfl⟩

/-- **Off `D`, every term of the restricted representative has empty code.** -/
theorem code_resFRep_not_mem (P : S.FRep n) {x : Fin (n+1) → VFType (M := M)} (hx : x ∉ D.carrier) :
    ∀ G ∈ (resFRep S D P).pos ++ (resFRep S D P).neg, code S G.2 x = ∅ := by
  intro G hG
  obtain ⟨F, -, rfl⟩ := mem_resFRep_terms hG
  exact code_resRep_not_mem hx

/-- **Codes of the restricted representative.** -/
theorem codesEq_resFRep (P : S.FRep n) {x y : Fin (n+1) → VFType (M := M)}
    (hxy : x ∈ D.carrier ↔ y ∈ D.carrier) (hc : x ∈ D.carrier → CodesEq S P x y) :
    CodesEq S (resFRep S D P) x y := by
  intro G hG
  obtain ⟨F, hF, rfl⟩ := mem_resFRep_terms hG
  exact code_resRep_eq hxy (fun hx => hc hx F hF)

end FourierSection3
