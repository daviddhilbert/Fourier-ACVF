import FourierSection3.IfnJacobian

/-!
# Change of variables on `ifn` for a definable bijection

For a `Γ`-definable bijection `φ : X → Y` (`X, Y ⊆ VF^{m+1}`) and `f ∈ ifn(X)`,
`∫_X f = ∫_Y φ^jcb(f)` (`integralIfn_jacIfn`), with `φ^jcb` the transform of `IfnJacobian`.

Over `T = S⟨d⟩` the bijection `φ` is a `Γ`-definable bijection `φ_T` with the same map (`bcBij`),
and the slice of `φ^jcb(F)` at `d` is `φ_T^jcb` of the slice of `F` at every point `y` that is
algebraically independent over `VF(T)` (`fixLast_jacRep_generic`): at such a point the Jacobian
values of `φ` chosen over `S` and over `T` agree. Indeed, at an independent point of `X` both are
the determinant of the derivative of `φ` (upstream `mixed_differentiability_almost_everywhere`), so
the points of `X` where they differ form a definable set without independent points, of dimension
`< m+1`, and so does its image under `φ`, which therefore contains no independent point. By
Lemma A (`lemmaA_general`, values at independent points only) and the change of variables over
`T` (`Fn.integral_jacobian`), `leb(φ^jcb F)(d) = leb(F)(d)` for every `d`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (rawVFSpace rawRVSpace rawMixedSpace vfValues vfDim)
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput PresentedSet pointSpace)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S T : Setting M} {m : ℕ}

/-! ### Base change of `Γ`-definable sets and bijections -/

/-- A `Γ`-definable subset of `VF^{m+1}` over `S`, seen over `T ≥ S`. -/
def bcSet (h : S.Le T) (X : GammaFun.GammaVFSet S.C S.Ξ S.hΞ m) : GammaFun.GammaVFSet T.C T.Ξ T.hΞ m :=
  ⟨⟨X.set.carrier, Set.Definable.mono X.set.definable h.codes⟩,
    (show DefinableOverBase S.base _ _ from X.gamma).mono h.real h.gamma⟩

variable {X Y : GammaFun.GammaVFSet S.C S.Ξ S.hΞ m}

/-- A `Γ`-definable bijection over `S`, seen over `T ≥ S`. -/
def bcBij (h : S.Le T) (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) :
    GammaFun.GammaVFBijection T.C T.Ξ T.hΞ (bcSet h X) (bcSet h Y) where
  map := ⟨fun a => ⟨(φ.map ⟨a.val, a.property⟩).val, (φ.map ⟨a.val, a.property⟩).property⟩,
    Set.Definable.mono φ.map.graph_definable h.codes⟩
  bijective := ⟨fun a b hab => Subtype.ext (congrArg Subtype.val (φ.bijective.1
      (Subtype.ext (congrArg Subtype.val hab) : φ.map ⟨a.val, a.property⟩ = φ.map ⟨b.val, b.property⟩))),
    fun b => by
      obtain ⟨a, ha⟩ := φ.bijective.2 ⟨b.val, b.property⟩
      exact ⟨⟨a.val, a.property⟩, Subtype.ext (congrArg Subtype.val ha)⟩⟩
  gamma := (show DefinableOverBase S.base _ _ from φ.gamma).mono h.real h.gamma

theorem bcBij_map_val (h : S.Le T) (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (a : (bcSet h X).set) :
    ((bcBij h φ).map a).val = (φ.map ⟨a.val, a.property⟩).val := rfl

theorem bcBij_inverse_val (h : S.Le T) (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y) (y : (bcSet h Y).set) :
    ((bcBij h φ).map.inverse (bcBij h φ).bijective y).val =
      (φ.map.inverse φ.bijective ⟨y.val, y.property⟩).val := by
  have e : (bcBij h φ).map ⟨(φ.map.inverse φ.bijective ⟨y.val, y.property⟩).val,
      (φ.map.inverse φ.bijective ⟨y.val, y.property⟩).property⟩ = y := by
    apply Subtype.ext
    rw [bcBij_map_val]
    exact congrArg Subtype.val (Map.apply_inverse φ.map φ.bijective ⟨y.val, y.property⟩)
  have key : (bcBij h φ).map.inverse (bcBij h φ).bijective y =
      ⟨(φ.map.inverse φ.bijective ⟨y.val, y.property⟩).val, (φ.map.inverse φ.bijective ⟨y.val, y.property⟩).property⟩ := by
    apply (bcBij h φ).bijective.1
    rw [Map.apply_inverse]
    exact e.symm
  exact congrArg Subtype.val key

end FourierSection3

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S T : Setting M} {m : ℕ} {X Y : GammaFun.GammaVFSet S.C S.Ξ S.hΞ m}
variable (h : S.Le T) (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y)

/-! ### The Jacobian value map of `φ`, chosen over `S`, seen over `T` -/

/-- `φ`'s Jacobian value map (chosen over `S`), seen over `T`. -/
def jacBC : Map ((bcSet h X).set.prod (DefSet.univ (rawRVSpace (M := M) 0) T.codes))
    (DefSet.univ (rawVFSpace (M := M) 1) T.codes) :=
  ⟨fun u => ⟨(φ.pureJacobian S.hc S.C S.Ξ S.hΞ ⟨u.val, u.property⟩).val, Set.mem_univ _⟩,
    Set.Definable.mono (φ.pureJacobian S.hc S.C S.Ξ S.hΞ).graph_definable h.codes⟩

theorem jacBC_spec : IsJacobianValueMap (pureVFMixedMap (bcBij h φ).map) (jacBC h φ) := by
  intro p L hL
  exact (φ.pureJacobian_spec S.hc S.C S.Ξ S.hΞ) ⟨p.val, p.property⟩ L hL

/-- **At an independent point the two Jacobian value maps agree**: both are the determinant of
the derivative. -/
theorem jac_agree (p : (bcSet h X).set.prod (DefSet.univ (rawRVSpace (M := M) 0) T.codes))
    (hp : AlgebraicIndependent (vfParameterField T.codes) p.val.1) :
    (((bcBij h φ).pureJacobian T.hc T.C T.Ξ T.hΞ) p).val 0 = (jacBC h φ p).val 0 := by
  obtain ⟨K, hK⟩ := (mixed_differentiability_almost_everywhere T.hc (gammaNamedCodeContext T.C T.Ξ T.hΞ)
    (Nat.zero_lt_succ m) (pureVFMixedMap (bcBij h φ).map)).at_independent T.hc p hp
  exact (((bcBij h φ).pureJacobian_spec T.hc T.C T.Ξ T.hΞ) p K hK).trans ((jacBC_spec h φ) p K hK).symm

theorem jacBC_gamma :
    GammaGraphDefinable T.base (fun (p : Point (M := M) (m+1) 0) (z : Point (M := M) 1 0) =>
      ∃ u : (bcSet h X).set.prod (DefSet.univ (rawRVSpace (M := M) 0) T.codes), u.val = p ∧ (jacBC h φ u).val = z.1) :=
  (show DefinableOverBase S.base _ _ from φ.pureJacobian_gamma S.hc S.C S.Ξ S.hΞ).mono h.real h.gamma

/-- The points of `X` where the two Jacobian value maps differ. -/
def badPts : Set (Point (M := M) (m+1) 0) :=
  {q | ∃ u : (bcSet h X).set.prod (DefSet.univ (rawRVSpace (M := M) 0) T.codes), u.val = q ∧
    (((bcBij h φ).pureJacobian T.hc T.C T.Ξ T.hΞ) u).val 0 ≠ (jacBC h φ u).val 0}

theorem badPts_gamma : GammaSetDefinable T.base (badPts h φ) := by
  let L := gammaLogicInput T.base
  have hJ1 := (bcBij h φ).pureJacobian_gamma T.hc T.C T.Ξ T.hΞ
  have hJ2 := jacBC_gamma h φ
  have hAgree := L.image_graph (L.swap_graph (hJ1.inter hJ2))
  have hDisc := L.sdiff (bcSet h X).gamma hAgree
  convert hDisc using 1
  ext q
  constructor
  · rintro ⟨u, rfl, hne⟩
    refine ⟨u.property.1, ?_⟩
    rintro ⟨z, ⟨u1, hu1, hz1⟩, ⟨u2, hu2, hz2⟩⟩
    have e1 : u1 = u := Subtype.ext hu1
    have e2 : u2 = u := Subtype.ext hu2
    subst e1 e2
    exact hne (congrFun (hz1.trans hz2.symm) 0)
  · rintro ⟨hq, hna⟩
    let u : (bcSet h X).set.prod (DefSet.univ (rawRVSpace (M := M) 0) T.codes) := ⟨q, hq, Set.mem_univ _⟩
    refine ⟨u, rfl, fun he => hna ⟨((((bcBij h φ).pureJacobian T.hc T.C T.Ξ T.hΞ) u).val, Fin.elim0),
      ⟨u, rfl, rfl⟩, ⟨u, rfl, ?_⟩⟩⟩
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact he.symm

/-- `badPts` as a set of `VF`-tuples definable over the codes of `T`. -/
def badSet : DefSet (rawVFSpace (M := M) (m+1)) T.codes :=
  let R : Set (Fin (m+1) → M) := (fun q => fun j => (q.1 j).val) '' badPts h φ
  have hR : DefinableOverBase T.base (fun _ : Fin (m+1) => SortTag.vf) R := by
    have hb := badPts_gamma h φ
    unfold SpecialTransformations.Section5.GammaSetDefinable at hb
    rw [gammaPointSort_vf_zero] at hb
    convert hb using 1
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, gammaPointCode_vf_zero q⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (gammaPointCode_vf_zero q).symm⟩
  pureVFFormulaLocus R (hR.common_names.mono (gamma_named_code_context_names T.C T.Ξ T.hΞ))

theorem mem_badSet (x : Fin (m+1) → VFType (M := M)) : x ∈ (badSet h φ).carrier ↔ (x, Fin.elim0) ∈ badPts h φ := by
  constructor
  · rintro ⟨q, hq, he⟩
    have hx : q.1 = x := SpecialTransformations.Section4.vfValues_injective he
    have hq' : q = (x, Fin.elim0) := Prod.ext hx (funext fun i => i.elim0)
    rw [← hq']
    exact hq
  · intro hx
    exact ⟨(x, Fin.elim0), hx, rfl⟩

theorem badSet_sub : (badSet h φ).carrier ⊆ (bcSet h X).set.carrier := fun x hx => by
  obtain ⟨u, hu, -⟩ := (mem_badSet h φ x).mp hx
  have := u.property.1
  rw [hu] at this
  exact this

theorem badSet_dim : vfDim (rawRVSpace (M := M) 1) (badSet h φ) < m+1 := by
  apply pure_vf_dimension_lt_of_no_independent T.hc (gammaNamedCodeContext T.C T.Ξ T.hΞ) (Nat.zero_lt_succ m)
  intro p hp
  obtain ⟨u, hu, hne⟩ := (mem_badSet h φ p.val).mp p.property
  apply hne
  apply jac_agree h φ u
  rw [hu]
  exact hp

/-- **At a point `y` independent over `VF(T)` the Jacobian densities of `φ` over `S` and over `T`
agree.** -/
theorem jacDensity_bc (y : (bcSet h Y).set)
    (hy : AlgebraicIndependent (vfParameterField T.base.real) y.val) :
    T.jacDensity (bcBij h φ) y = S.jacDensity φ ⟨y.val, y.property⟩ := by
  let f := (bcBij h φ).map.restrict (A' := badSet h φ) (badSet_sub h φ)
  have hf : Function.Bijective f.toImage := by
    constructor
    · intro u v huv
      apply Subtype.ext
      have hval : ((bcBij h φ).map ⟨u.val, badSet_sub h φ u.property⟩).val =
          ((bcBij h φ).map ⟨v.val, badSet_sub h φ v.property⟩).val :=
        congrArg (fun w : f.image => w.val) huv
      exact congrArg (fun z : (bcSet h X).set => z.val) ((bcBij h φ).bijective.1 (Subtype.ext hval))
    · rintro ⟨v, u, hu⟩
      exact ⟨u, Subtype.ext hu⟩
  have hdim : vfDim (rawRVSpace (M := M) 1) f.image < m+1 := by
    rw [pure_vf_dimension_eq_of_bijective f.toImage hf]
    exact badSet_dim h φ
  have hyc : AlgebraicIndependent (vfParameterField T.codes) y.val :=
    gamma_named_code_context_generic T.C T.Ξ T.hΞ T.hc y.val hy
  let x := (bcBij h φ).map.inverse (bcBij h φ).bijective y
  have hxD : x.val ∉ (badSet h φ).carrier := by
    intro hx
    have hyim : y.val ∈ f.image.carrier := by
      refine ⟨⟨x.val, hx⟩, ?_⟩
      change ((bcBij h φ).map ⟨x.val, badSet_sub h φ hx⟩).val = y.val
      rw [show (⟨x.val, badSet_sub h φ hx⟩ : (bcSet h X).set) = x from rfl, Map.apply_inverse]
    exact pure_vf_small_has_no_independent T.hc f.image hdim ⟨y.val, hyim⟩ hyc
  have hnot : (x.val, Fin.elim0) ∉ badPts h φ := fun hb => hxD ((mem_badSet h φ x.val).mpr hb)
  let u := pureVFEmptyGraphMap (bcSet h X).set x
  have hu : (((bcBij h φ).pureJacobian T.hc T.C T.Ξ T.hΞ) u).val 0 = (jacBC h φ u).val 0 := by
    by_contra hne
    exact hnot ⟨u, pure_vf_empty_graph_map_value _ x, hne⟩
  have h1 := jacobian_value_density_congr _ _ u u hu
  refine h1.trans ?_
  have hx' : x.val = (φ.map.inverse φ.bijective ⟨y.val, y.property⟩).val := bcBij_inverse_val h φ y
  have e : (⟨u.val, u.property⟩ : X.set.prod (DefSet.univ (rawRVSpace (M := M) 0) S.codes)) =
      pureVFEmptyGraphMap X.set (φ.map.inverse φ.bijective ⟨y.val, y.property⟩) := by
    apply Subtype.ext
    rw [pure_vf_empty_graph_map_value, pure_vf_empty_graph_map_value]
    exact Prod.ext hx' rfl
  show (jacobianValueDensityForm (jacBC h φ)).value u =
    (jacobianValueDensityForm (φ.pureJacobian S.hc S.C S.Ξ S.hΞ)).value
      (pureVFEmptyGraphMap X.set (φ.map.inverse φ.bijective ⟨y.val, y.property⟩))
  rw [← e]
  rfl

end FourierSection3

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M} {m : ℕ} {X Y : GammaFun.GammaVFSet S.C S.Ξ S.hΞ m}
variable (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y)

/-- **Lemma A for functions**: two functions whose values agree at the points algebraically
independent over `VF(T)` have the same integral. -/
theorem integral_eq_of_generic {T : Setting M} {n : ℕ} (f g : T.Fn n)
    (hfg : ∀ x : Fin (n+1) → VFType (M := M), AlgebraicIndependent (vfParameterField T.base.real) x →
      f.value x = g.value x) :
    f.integral = g.integral := by
  induction f using Quotient.inductionOn with
  | h P =>
    induction g using Quotient.inductionOn with
    | h Q => exact T.lemmaA_general P Q hfg

/-- **The slice of `φ^jcb(F)` at `d` is `φ_{S⟨d⟩}^jcb` of the slice of `F`**, at every point
independent over `VF(S⟨d⟩)`. -/
theorem fixLast_jacRep_generic (F : S.Fn (m+1)) (d : Fin (0+1) → VFType (M := M))
    (y : Fin (m+1) → VFType (M := M)) (hy : AlgebraicIndependent (vfParameterField (S.extendVF d).base.real) y) :
    (fixLast S (jacRep φ F) d).value y =
      (Fn.jacobian (bcBij (S.le_extendVF d) φ) (fixLast S F d)).value y := by
  let T := S.extendVF d
  have hT : S.Le T := S.le_extendVF d
  let z : Fin (m+1+1) → VFType (M := M) := Fin.snoc y (d 0)
  have hSU : S.Le (T.extendVF y) := Le.trans' hT (T.le_extendVF y)
  have hdU : (d 0).val ∈ (T.extendVF y).base.real := (T.le_extendVF y).real (S.extendVF_contains d 0)
  have hz : (S.extendVF z).Le (T.extendVF y) := snoc_le hSU y (d 0) (T.extendVF_contains y) hdU
  have hsel : (selInit S m).toFun z = y := initPt_snoc y (d 0)
  have L1 := fixLast_value (jacRep φ F) d y hz
  have L2 : (jacRep φ F).value z =
      krcExt ((selInit S m).le z) ((jacFactor φ).value ((selInit S m).toFun z)) *
        krcExt ((psiMap φ).le z) (F.value (psiFun φ z)) :=
    (Fn.value_mul _ _ z).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ z) (value_gpullFn _ _ z))
  refine L1.trans ((congrArg (krcExt hz) L2).trans ((map_mul _ _ _).trans ?_))
  by_cases hY : y ∈ Y.set.carrier
  · let y' : (bcSet hT Y).set := ⟨y, hY⟩
    have R := Fn.value_jacobian_mem (bcBij hT φ) (fixLast S F d) y'
    refine Eq.trans ?_ R.symm
    have hy0 : y ∈ Y.set.carrier := hY
    -- the Jacobian factors
    have hyS : (S.extendVF y).Le (T.extendVF y) := le_extendVF_of_le hSU y (T.extendVF_contains y)
    have A1 : krcExt hz (krcExt ((selInit S m).le z) ((jacFactor φ).value ((selInit S m).toFun z))) =
        krcExt hyS ((jacFactor φ).value y) :=
      (krcExt_comp _ _ _).trans (krcExt_value_congr S (jacFactor φ) hsel _ _)
    have hJ : (jacFactor φ).value y = (S.extendVF y).rv0 (S.jacUnit φ ⟨y, hy0⟩) := jacFactor_value_mem φ ⟨y, hy0⟩
    have hden : T.jacDensity (bcBij hT φ) y' = S.jacDensity φ ⟨y, hy0⟩ := jacDensity_bc hT φ y' hy
    have A2 : krcExt hyS ((S.extendVF y).rv0 (S.jacUnit φ ⟨y, hy0⟩)) = (T.extendVF y).rv0 (T.jacUnit (bcBij hT φ) y') :=
      krcExt_rv0' hyS _ _ (by show (T.jacDensity (bcBij hT φ) y')⁻¹ = (S.jacDensity φ ⟨y, hy0⟩)⁻¹; rw [hden])
    -- the values of `F`
    have hinv : ((bcBij hT φ).map.inverse (bcBij hT φ).bijective y').val =
        (φ.map.inverse φ.bijective ⟨y, hy0⟩).val := bcBij_inverse_val hT φ y'
    have hpsi : psiFun φ z = Fin.snoc ((bcBij hT φ).map.inverse (bcBij hT φ).bijective y').val (d 0) := by
      have hiz : initPt z ∈ Y.set.carrier := by rw [initPt_snoc]; exact hy0
      rw [psiFun_of_mem φ hiz, hinv]
      have e : (⟨initPt z, hiz⟩ : Y.set) = ⟨y, hy0⟩ := Subtype.ext (initPt_snoc y (d 0))
      rw [e]
      exact congrArg _ (Fin.snoc_last (α := fun _ => VFType (M := M)) _ _)
    let x' := ((bcBij hT φ).map.inverse (bcBij hT φ).bijective y').val
    have hx'U : ∀ i, (x' i).val ∈ (T.extendVF x').base.real := T.extendVF_contains x'
    have hdx : (d 0).val ∈ (T.extendVF x').base.real := (T.le_extendVF x').real (S.extendVF_contains d 0)
    have hz' : (S.extendVF (Fin.snoc x' (d 0))).Le (T.extendVF x') :=
      snoc_le (Le.trans' hT (T.le_extendVF x')) x' (d 0) hx'U hdx
    have B2 := fixLast_value F d x' hz'
    have B1 : krcExt hz (krcExt ((psiMap φ).le z) (F.value (psiFun φ z))) =
        krcExt (T.le_preimg (bcBij hT φ) y') ((fixLast S F d).value x') :=
      (krcExt_comp _ _ _).trans ((krcExt_value_congr S F hpsi _ _).trans
        ((krcExt_comp hz' (T.le_preimg (bcBij hT φ) y') _).symm.trans (congrArg _ B2.symm)))
    exact congrArg₂ (· * ·) (A1.trans ((congrArg (krcExt hyS) hJ).trans A2)) B1
  · have hY' : y ∉ (bcSet hT Y).set.carrier := hY
    refine Eq.trans ?_ (Fn.value_jacobian_not_mem (bcBij hT φ) (fixLast S F d) y hY').symm
    have hJ0 : (jacFactor φ).value ((selInit S m).toFun z) = 0 :=
      jacFactor_value_not_mem φ _ (by rw [hsel]; exact hY)
    have e1 : krcExt ((selInit S m).le z) ((jacFactor φ).value ((selInit S m).toFun z)) = 0 :=
      (congrArg _ hJ0).trans (RingHom.map_zero _)
    have e2 : krcExt hz (krcExt ((selInit S m).le z) ((jacFactor φ).value ((selInit S m).toFun z))) = 0 :=
      (congrArg _ e1).trans (RingHom.map_zero _)
    exact (congrArg (· * _) e2).trans (zero_mul _)

/-- **`leb(φ^jcb F) = leb(F)`** for `F` vanishing off `X`. -/
theorem lebIter_jacRep {F : S.Fn (m+1)} (hF : restrA S (xVF (X := X)) F = F) :
    lebIter (m+1) (jacRep φ F) = lebIter (m+1) F := by
  apply Fn.ext
  intro d
  rw [lebIter_value_eq, lebIter_value_eq]
  have hg : fixLast S F d ∈ Fn.onSet (bcSet (S.le_extendVF d) X).set.carrier := by
    intro x hx
    let T := S.extendVF d
    have hdU : (d 0).val ∈ (T.extendVF x).base.real := (T.le_extendVF x).real (S.extendVF_contains d 0)
    have hz : (S.extendVF (Fin.snoc x (d 0))).Le (T.extendVF x) :=
      snoc_le (Le.trans' (S.le_extendVF d) (T.le_extendVF x)) x (d 0) (T.extendVF_contains x) hdU
    rw [fixLast_value F d x hz]
    have h0 : F.value (Fin.snoc x (d 0)) = 0 := by
      rw [← hF]
      exact restrA_value_eq_zero F (by
        show initPt (Fin.snoc x (d 0)) ∉ X.set.carrier
        rw [initPt_snoc]; exact hx)
    exact (congrArg _ h0).trans (RingHom.map_zero _)
  calc (fixLast S (jacRep φ F) d).integral
      = (Fn.jacobian (bcBij (S.le_extendVF d) φ) (fixLast S F d)).integral :=
        integral_eq_of_generic _ _ (fun y hy => fixLast_jacRep_generic φ F d y hy)
    _ = (fixLast S F d).integral := Fn.integral_jacobian _ _ hg

/-- **Change of variables on `ifn`** (Proposition 3.9 and the paragraph after Proposition 3.10):
for a `Γ`-definable bijection `φ : X → Y` and `f ∈ ifn(X)`, `∫_X f = ∫_Y φ^jcb(f)`. -/
theorem integralIfn_jacIfn (f : Ifn S m) (hf : f ∈ ifnA S (xVF (X := X))) :
    integralIfn (S := S) m (jacIfn φ f) = integralIfn (S := S) m f := by
  obtain ⟨F, rfl, hF⟩ := hf
  exact congrArg (kccMk S) (Subtype.ext (lebIter_jacRep φ hF))

/-- **`φ^jcb(f) ∈ ifn(Y)`.** -/
theorem jacIfn_mem_ifnA (f : Ifn S m) : jacIfn φ f ∈ ifnA S (xVF (X := Y)) := by
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  refine ⟨⟨jacRep φ (F : S.Fn (m+1)), jacRep_mem φ F.2⟩, rfl, ?_⟩
  show restrA S (xVF (X := Y)) (jacRep φ (F : S.Fn (m+1))) = jacRep φ (F : S.Fn (m+1))
  apply Fn.ext
  intro z
  rw [restrA_value]
  by_cases hz : (selInit S m).toFun z ∈ (xVF (X := Y)).carrier
  · rw [if_pos hz, one_mul]
  · rw [if_neg hz, zero_mul]
    have hJ0 : (jacFactor φ).value ((selInit S m).toFun z) = 0 := jacFactor_value_not_mem φ _ hz
    have L2 := (Fn.value_mul ((jacFactor φ).pull (selInit S m)) (gpullFn (psiMap φ) (F : S.Fn (m+1))) z).trans
      (congrArg (· * _) (Fn.value_pull _ _ z))
    show 0 = ((jacFactor φ).pull (selInit S m) * gpullFn (psiMap φ) (F : S.Fn (m+1))).value z
    refine Eq.symm (L2.trans ?_)
    have e1 : krcExt ((selInit S m).le z) ((jacFactor φ).value ((selInit S m).toFun z)) = 0 :=
      (congrArg _ hJ0).trans (RingHom.map_zero _)
    exact (congrArg (· * _) e1).trans (zero_mul _)

end FourierSection3
