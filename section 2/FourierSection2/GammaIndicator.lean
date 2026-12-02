import FourierSection2.GammaAlgebra

/-!
# Indicators of definable subsets of `VFⁿ⁺¹ × Γˡ`

A set `W ⊆ VFⁿ⁺¹ × Γˡ` is definable over `S` when its code `{(x, t) : (x, vrv(t)) ∈ W}`
(`gammaCode W`, with `t ∈ RVˡ`) is `Γ`-definable over `S`. Examples are
`{(y, a, γ) : v(yᵢ - aᵢ) > γ}` and `{(x, γ) : v(xᵢ) ≥ -γ}`.

`indGRep W` is the native representative with fibre the point `({1}, id, 1)` over the points
`(c, x)` with `(x, v(c)) ∈ W`, empty elsewhere; its value at `(x, γ)` is `𝐪⁻¹` on `W` and `0` off
`W`. The **indicator** `GFun.indicator W = 𝐪 · indGRep W` has value `1` on `W` and `0` off `W`
(`GFun.value_indicator_mem`, `GFun.value_indicator_not_mem`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

theorem ne_zero_of_hasVal {l : ℕ} {c : Fin l → VFType (M := M)} {γ : Fin l → Values.Gamma (M := M)}
    (hc : GHasVal c γ) (i : Fin l) : c i ≠ 0 := by
  intro h0
  have := hc i
  rw [gv, h0] at this
  exact (γ i).property (this.symm.trans
    ((Values.vrv_eq_infinity_iff _).mpr ((CanonicalRV.encodedRv_zero_iff (0 : VFType (M := M))).mpr rfl)))

theorem gamma_eq_of_hasVal {l : ℕ} {c : Fin l → VFType (M := M)} {γ γ' : Fin l → Values.Gamma (M := M)}
    (h : GHasVal c γ) (h' : GHasVal c γ') : γ = γ' :=
  funext fun i => Subtype.ext ((h i).symm.trans (h' i))

namespace Setting

variable {S : Setting M} {n l : ℕ}

/-- The code of `W ⊆ VFⁿ⁺¹ × Γˡ`: `{(x, t) ∈ VFⁿ⁺¹ × RVˡ : (x, vrv(t)) ∈ W}`. -/
def gammaCode (W : Set ((Fin (n+1) → VFType (M := M)) × (Fin l → Values.Gamma (M := M)))) :
    Set (Point (M := M) (n+1) l) :=
  {q | ∃ γ : Fin l → Values.Gamma (M := M), (∀ i, Values.vrv (q.2 i) = (γ i).val) ∧ (q.1, γ) ∈ W}

/-- The carrier `{(c, x, 1) : (x, v(c)) ∈ W}`. -/
def indCarrierG (W : Set ((Fin (n+1) → VFType (M := M)) × (Fin l → Values.Gamma (M := M)))) :
    Set (Point (M := M) (l + n + 1) 1) :=
  {q | q.2 0 = 1 ∧ ∃ γ : Fin l → Values.Gamma (M := M), GHasVal (q.1 ∘ Fin.castAdd (n+1)) γ ∧
    (q.1 ∘ Fin.natAdd l, γ) ∈ W}

theorem indCarrierG_gamma (W : Set ((Fin (n+1) → VFType (M := M)) × (Fin l → Values.Gamma (M := M))))
    (hW : GammaSetDefinable S.base (gammaCode W)) : GammaSetDefinable S.base (indCarrierG W) := by
  let L := gammaLogicInput S.base
  have h1 : GammaSetDefinable S.base {q : Point (M := M) (l + (n+1)) (l + 1) | ∀ i : Fin l,
      q.2 (Fin.castAdd 1 i) = SpecialTransformations.Section5.rv (q.1 (Fin.castAdd (n+1) i))} :=
    gamma_rv_block
  have h2 := gamma_mixed_coordinate_preimage (gamma_oneRV (S := S.codes) (B := S.base) S.hc)
    (Fin.elim0 : Fin 0 → Fin (l + n + 1)) (fun _ : Fin 1 => (Fin.natAdd l (0 : Fin 1) : Fin (l + 1)))
  have h3 := gamma_mixed_coordinate_preimage hW
    (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) (Fin.castAdd 1 : Fin l → Fin (l + 1))
  have h := L.image_real
    (mixedCoordinatePointMap (id : Fin (l + n + 1) → Fin (l + n + 1))
      (Fin.natAdd l : Fin 1 → Fin (l + 1)) S.base.real)
    (L.inter (L.inter h1 h2) h3)
  convert h using 1
  ext q
  constructor
  · rintro ⟨hq1, γ, hγ, hW'⟩
    let t : Fin l → CanonicalRV.RVSort M := fun i => CanonicalRV.encodedRv (q.1 (Fin.castAdd (n+1) i))
    refine ⟨⟨(q.1, Fin.append t q.2), Set.mem_univ _⟩, ⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
    · change Fin.append t q.2 (Fin.castAdd 1 i) = _
      rw [Fin.append_left]
      rfl
    · change (Fin.append t q.2 (Fin.natAdd l (0 : Fin 1))).val = iRVOne
      rw [Fin.append_right, hq1]
      exact RVOperations.one_val
    · refine ⟨γ, fun i => ?_, hW'⟩
      change Values.vrv (Fin.append t q.2 (Fin.castAdd 1 i)) = (γ i).val
      rw [Fin.append_left]
      exact hγ i
    · change ((q.1 ∘ id, Fin.append t q.2 ∘ Fin.natAdd l) : Point (M := M) (l + n + 1) 1) = q
      exact Prod.ext rfl (funext fun j => Fin.append_right t q.2 j)
  · rintro ⟨a, ⟨⟨hA1, hA2⟩, γ, hγ, hW'⟩, rfl⟩
    refine ⟨?_, γ, fun i => ?_, hW'⟩
    · show (a.val.2 ∘ (Fin.natAdd l : Fin 1 → Fin (l + 1))) 0 = (1 : CanonicalRV.RVSort M)
      exact Subtype.ext (hA2.trans RVOperations.one_val.symm)
    · have h1i : a.val.2 (Fin.castAdd 1 i) =
          SpecialTransformations.Section5.rv (a.val.1 (Fin.castAdd (n+1) i)) := hA1 i
      have h3i : Values.vrv (a.val.2 (Fin.castAdd 1 i)) = (γ i).val := hγ i
      rw [h1i] at h3i
      exact h3i

/-- **The representative with fibre the point `({1}, id, 1)` over `W`.** -/
def indGRep (W : Set ((Fin (n+1) → VFType (M := M)) × (Fin l → Values.Gamma (M := M))))
    (hW : GammaSetDefinable S.base (gammaCode W)) : S.GRep n l 0 where
  rep := S.nativeRep (indCarrierG W) (indCarrierG_gamma W hW) (id : Fin 1 → Fin 1)
    (fun y t => (Set.finite_singleton t).subset (fun r hr => hr.2)) 0
    (fun q hq => by
      rw [hq.1]
      exact fun h => (one_ne_zero : (1 : CanonicalRV.RVSort M) ≠ 0)
        (Subtype.ext (h.trans RVOperations.zero_val.symm)))
  inv := by
    intro c c' hcc x s
    rw [mem_gDens_nativeRep, mem_gDens_nativeRep]
    have hx : gcat c x ∘ (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) =
        gcat c' x ∘ (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) :=
      funext fun j => (gcat_right c x j).trans (gcat_right c' x j).symm
    have hc : gcat c x ∘ (Fin.castAdd (n+1) : Fin l → Fin (l + (n+1))) = c := funext fun i => gcat_left c x i
    have hc' : gcat c' x ∘ (Fin.castAdd (n+1) : Fin l → Fin (l + (n+1))) = c' :=
      funext fun i => gcat_left c' x i
    constructor
    · rintro ⟨⟨h1, γ, hγ, hW'⟩, h3⟩
      refine ⟨⟨h1, γ, ?_, ?_⟩, h3⟩
      · change GHasVal (gcat c' x ∘ Fin.castAdd (n+1)) γ
        rw [hc']
        change GHasVal (gcat c x ∘ Fin.castAdd (n+1)) γ at hγ
        rw [hc] at hγ
        exact hasVal_of_gv_eq hγ hcc
      · change (gcat c' x ∘ Fin.natAdd l, γ) ∈ W
        rw [← hx]; exact hW'
    · rintro ⟨⟨h1, γ, hγ, hW'⟩, h3⟩
      refine ⟨⟨h1, γ, ?_, ?_⟩, h3⟩
      · change GHasVal (gcat c x ∘ Fin.castAdd (n+1)) γ
        rw [hc]
        change GHasVal (gcat c' x ∘ Fin.castAdd (n+1)) γ at hγ
        rw [hc'] at hγ
        exact hasVal_of_gv_eq hγ (fun i => (hcc i).symm)
      · change (gcat c x ∘ Fin.natAdd l, γ) ∈ W
        rw [hx]; exact hW'
  supp := by
    intro y s hs i
    obtain ⟨⟨_, γ, hγ, _⟩, _⟩ := (mem_gDens_nativeRep _ _ _ _ _ _ _ y s).mp hs
    exact ne_zero_of_hasVal hγ i

set_option maxHeartbeats 1600000 in
theorem indGRep_row_iff (W : Set ((Fin (n+1) → VFType (M := M)) × (Fin l → Values.Gamma (M := M))))
    (hW : GammaSetDefinable S.base (gammaCode W)) (γ : Fin l → Values.Gamma (M := M))
    (x : Fin (n+1) → VFType (M := M)) (s : Fin (0 + 1 + 1) → CanonicalRV.RVSort M) :
    s ∈ ((S.extendGamma γ).rowObject ((indGRep W hW).fibreRep γ) x).val.underlying.obj.domain.carrier ↔
      s = (fun _ => 1) ∧ (x, γ) ∈ W := by
  obtain ⟨c, hc⟩ := exists_hasVal γ
  refine (mem_fibreCarrier_iff (indGRep W hW).inv hc x s).trans ?_
  refine (mem_gDens_nativeRep S (indCarrierG W) (indCarrierG_gamma W hW) _ _ _ _ (gcat c x) s).trans ?_
  have hxx : gcat c x ∘ (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) = x := funext fun j => gcat_right c x j
  have hcc : gcat c x ∘ (Fin.castAdd (n+1) : Fin l → Fin (l + (n+1))) = c := funext fun i => gcat_left c x i
  constructor
  · rintro ⟨⟨h1, γ', hγ', hW'⟩, h3⟩
    change GHasVal (gcat c x ∘ Fin.castAdd (n+1)) γ' at hγ'
    rw [hcc] at hγ'
    have he := gamma_eq_of_hasVal hγ' hc
    subst he
    change (gcat c x ∘ Fin.natAdd l, γ') ∈ W at hW'
    rw [hxx] at hW'
    refine ⟨funext fun j => ?_, hW'⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [h3]; exact h1
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact h1
  · rintro ⟨rfl, hW'⟩
    refine ⟨⟨rfl, γ, ?_, ?_⟩, rfl⟩
    · change GHasVal (gcat c x ∘ Fin.castAdd (n+1)) γ
      rw [hcc]; exact hc
    · change (gcat c x ∘ Fin.natAdd l, γ) ∈ W
      rw [hxx]; exact hW'

set_option maxHeartbeats 1600000 in
/-- **Over `W` the value of `indGRep W` is `𝐪⁻¹`.** -/
theorem krcValue_indGRep_mem (W : Set ((Fin (n+1) → VFType (M := M)) × (Fin l → Values.Gamma (M := M))))
    (hW : GammaSetDefinable S.base (gammaCode W)) {γ : Fin l → Values.Gamma (M := M)}
    {x : Fin (n+1) → VFType (M := M)} (hx : (x, γ) ∈ W) :
    (S.extendGamma γ).krcValue ((indGRep W hW).fibreRep γ) x = ((S.extendGamma γ).extendVF x).qInv := by
  let T := (S.extendGamma γ).extendVF x
  have h : (S.extendGamma γ).rowValue ((indGRep W hW).fibreRep γ) x =
      T.rvClass (HK.gammaPoint T.hc T.C T.Ξ T.hΞ) := by
    refine rvClass_eq_of_select T _ _ (Fin.elim0 : Fin 0 → Fin 2) (fun s _ => Set.mem_univ _) ?_ ?_ ?_ ?_
    · intro s hs s' hs' _
      rw [((indGRep_row_iff W hW γ x s).mp hs).1, ((indGRep_row_iff W hW γ x s').mp hs').1]
    · intro t _
      exact ⟨fun _ => 1, (indGRep_row_iff W hW γ x _).mpr ⟨rfl, hx⟩, funext fun i => i.elim0⟩
    · intro s hs
      have := ((indGRep_row_iff W hW γ x s).mp hs).1
      subst this
      rfl
    · intro s hs
      have := ((indGRep_row_iff W hW γ x s).mp hs).1
      subst this
      rfl
  rw [krcValue, h]
  show KRCRing.ofDegree _ _ _ 1 (T.normalize T.point) = KRCRing.ofDegree _ _ _ 1 (T.normalize T.o0)
  rw [T.o0_eq_point]

/-- **Off `W` the value of `indGRep W` is `0`.** -/
theorem krcValue_indGRep_not_mem (W : Set ((Fin (n+1) → VFType (M := M)) × (Fin l → Values.Gamma (M := M))))
    (hW : GammaSetDefinable S.base (gammaCode W)) {γ : Fin l → Values.Gamma (M := M)}
    {x : Fin (n+1) → VFType (M := M)} (hx : (x, γ) ∉ W) :
    (S.extendGamma γ).krcValue ((indGRep W hW).fibreRep γ) x = 0 :=
  krcValue_eq_zero_of_empty _ x (Set.eq_empty_iff_forall_notMem.mpr fun s hs =>
    hx ((indGRep_row_iff W hW γ x s).mp hs).2)

namespace GFun

/-- **The indicator `𝟙_W` of a definable `W ⊆ VFⁿ⁺¹ × Γˡ`.** -/
def indicator (W : Set ((Fin (n+1) → VFType (M := M)) × (Fin l → Values.Gamma (M := M))))
    (hW : GammaSetDefinable S.base (gammaCode W)) : S.GFun n l :=
  S.q • ofGRep (indGRep W hW)

theorem value_indicator_mem (W : Set ((Fin (n+1) → VFType (M := M)) × (Fin l → Values.Gamma (M := M))))
    (hW : GammaSetDefinable S.base (gammaCode W)) {γ : Fin l → Values.Gamma (M := M)}
    {x : Fin (n+1) → VFType (M := M)} (hx : (x, γ) ∈ W) : (indicator W hW).value x γ = 1 := by
  rw [indicator, value_smul, value_ofGRep, krcValue_indGRep_mem W hW hx, toGammaPoint, krcExt_q,
    q_mul_qInv]

theorem value_indicator_not_mem (W : Set ((Fin (n+1) → VFType (M := M)) × (Fin l → Values.Gamma (M := M))))
    (hW : GammaSetDefinable S.base (gammaCode W)) {γ : Fin l → Values.Gamma (M := M)}
    {x : Fin (n+1) → VFType (M := M)} (hx : (x, γ) ∉ W) : (indicator W hW).value x γ = 0 := by
  rw [indicator, value_smul, value_ofGRep, krcValue_indGRep_not_mem W hW hx, mul_zero]

end GFun

end Setting

end FourierSection2
