import FourierSection2.DegreeZero
import FourierSection2.LabelScaling
import Section3.GammaFiniteOrder
import Section3.GammaClosureLaws

/-!
# The volumes `𝐨_γ`, `𝐜_γ`, `𝐚_γ` (Notation 2.15)

For `γ ∈ Γ(S)` let `r ∈ RV` be any element of value `γ` (here the representative of `γ` among
the codes). The open ball `𝔬(0, γ)` lifts the RV set `{s : ¬ s ≤ r}` (the elements of value
`> γ`, the absorbing element included), and the annulus `v⁻¹(γ)` lifts `{s : s ≤ r ≤ s}`. With
the identity label and the form `1` these are objects of `µRV[1]` over `S`; their sets depend
only on `γ`, and they are Γ-definable over `⟨C.base, Ξ⟩` through upstream `gamma_name_definable`
(the Γ-point `γ` is definable from its name) and `badLower_definable_base`. So

* `𝐨_γ = [({s : ¬ s ≤ r}, id, 1)] √u⁻¹`, `𝐚_γ = [({s : s ≤ r ≤ s}, id, 1)] √u⁻¹`,
  `𝐜_γ = 𝐨_γ + 𝐚_γ` (the closed ball is the disjoint union), in `KRC`;
* for `c ∈ RV(S)^×` of value `η`, `𝐨_{γ+η} = [c]₀ 𝐨_γ`, `𝐚_{γ+η} = [c]₀ 𝐚_γ`,
  `𝐜_{γ+η} = [c]₀ 𝐜_γ` (`oBall_scale`, …). The isomorphism is `s ↦ c s`, a label-scaling
  isomorphism with Jacobian `c` (`LabelScaling.RVVolumeIso.of_scaled_label`); with `rv(a) = c`
  this is the change of variables `x ↦ a x` of the paper;
* for `γ = vrv(c)` the comparison with the standard cone and units gives
  `𝐨_γ = [c]₀ 𝐪⁻¹`, `𝐜_γ = [c]₀ 𝐪`, which are units of `KRC`.

(Mathlib's multiplicative notation: the paper's `γ + η` is `γ * η`.)
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaPointCode gammaPointSort)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

section Sets

variable {M : Type} [sM : LRV.Structure M]

/-- `{s ∈ RV : ¬ s ≤ r}`; for `r` of value `γ`, the RV image of `𝔬(0, γ)`. -/
def openConeRV (S0 : Set M) (r : M) (hr : r ∈ S0) : DefSet (rawRVSpace (M := M) 1) S0 where
  carrier := {s | ¬ iLe (s 0).val r}
  definable := by
    have hc : S0.DefinableFun LRV (fun _ : Fin 1 → M => r) := LRV.definableFun_const (Fin 1) hr
    have hm : S0.DefinableMap LRV (fun z : Fin 1 → M => ![z 0, r]) := by
      intro i; fin_cases i
      · exact Set.DefinableFun.proj LRV
      · exact hc
    have hr' : S0.Definable LRV {z : Fin 1 → M | ¬ iLe (z (0 : Fin 1)) r} :=
      ((SpecialTransformations.Section3.GammaParameters.raw_le_definable S0).preimage_map hm).compl
    have hd := (rawRVSpace (M := M) 1).definable_domain S0
    change S0.Definable LRV _
    convert hd.inter hr' using 1
    ext z
    constructor
    · rintro ⟨hz, hs⟩
      refine ⟨hz, ?_⟩
      change ¬ iLe (z (0 : Fin 1)) r
      change ¬ iLe (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val r at hs
      have he := congrFun (rvValues_decode ⟨z,hz⟩) 0
      change (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val = z (0 : Fin 1) at he
      rwa [he] at hs
    · rintro ⟨hz, hs⟩
      refine ⟨hz, ?_⟩
      change ¬ iLe (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val r
      have he := congrFun (rvValues_decode ⟨z,hz⟩) 0
      change (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val = z (0 : Fin 1) at he
      rwa [he]

/-- `{s ∈ RV : s ≤ r ≤ s}`; for `r` of value `γ`, the RV image of `v⁻¹(γ)`. -/
def sphereRV (S0 : Set M) (r : M) (hr : r ∈ S0) : DefSet (rawRVSpace (M := M) 1) S0 where
  carrier := {s | iLe (s 0).val r ∧ iLe r (s 0).val}
  definable := by
    have hc : S0.DefinableFun LRV (fun _ : Fin 1 → M => r) := LRV.definableFun_const (Fin 1) hr
    have hm1 : S0.DefinableMap LRV (fun z : Fin 1 → M => ![z 0, r]) := by
      intro i; fin_cases i
      · exact Set.DefinableFun.proj LRV
      · exact hc
    have hm2 : S0.DefinableMap LRV (fun z : Fin 1 → M => ![r, z 0]) := by
      intro i; fin_cases i
      · exact hc
      · exact Set.DefinableFun.proj LRV
    have hr' : S0.Definable LRV {z : Fin 1 → M | iLe (z (0 : Fin 1)) r ∧ iLe r (z (0 : Fin 1))} :=
      ((SpecialTransformations.Section3.GammaParameters.raw_le_definable S0).preimage_map hm1).inter
        ((SpecialTransformations.Section3.GammaParameters.raw_le_definable S0).preimage_map hm2)
    have hd := (rawRVSpace (M := M) 1).definable_domain S0
    change S0.Definable LRV _
    convert hd.inter hr' using 1
    ext z
    constructor
    · rintro ⟨hz, hs⟩
      refine ⟨hz, ?_⟩
      change iLe (z (0 : Fin 1)) r ∧ iLe r (z (0 : Fin 1))
      change iLe (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val r ∧
        iLe r (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val at hs
      have he := congrFun (rvValues_decode ⟨z,hz⟩) 0
      change (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val = z (0 : Fin 1) at he
      rwa [he] at hs
    · rintro ⟨hz, hs⟩
      refine ⟨hz, ?_⟩
      change iLe (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val r ∧
        iLe r (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val
      have he := congrFun (rvValues_decode ⟨z,hz⟩) 0
      change (((rawRVSpace (M := M) 1).decode ⟨z,hz⟩) 0).val = z (0 : Fin 1) at he
      rwa [he]

/-- The finite RV object `(A, id)` for `A ⊆ RV`. -/
def idRVObject {S0 : Set M} (A : DefSet (rawRVSpace (M := M) 1) S0) : RVFiniteObject (M := M) S0 1 :=
  ⟨RVObject.mk 1 A (selectRVTuple id A),
    @SpecialTransformations.DefinableGeometry.Map.finiteFibres_of_injective LRV M sM _ _ S0 _ _ _
      (fun _ _ h => Subtype.ext (congrArg
        (fun q : @SpecialTransformations.DefinableGeometry.DefSet.univ LRV M sM
          (@SpecialTransformations.Section4.rawRVSpace M sM 1) S0 => q.val) h))⟩

end Sets

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The degree-one object `(A, id, 1)` for `A ⊆ RV`. -/
def idObject {S0 : Set M} (A : DefSet (rawRVSpace (M := M) 1) S0) : PositiveRVVolumeObject (M := M) S0 0 :=
  ⟨idRVObject A, VolumeForm.one _⟩

/-! ### Γ-definability through the name of `γ` -/

section Gamma

variable {B : SpecialTransformations.Section3.GammaParameters.Base (M := M)}

omit [M ⊨ Axioms.ACVF] in
theorem gammaPointCode_zero_one (p : Point (M := M) 0 1) : gammaPointCode p 0 = (p.2 0).val := rfl

theorem gammaPointSort_zero_one : gammaPointSort 0 1 = fun _ : Fin (0+1) => SortTag.rv := by
  funext i
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  subst hi
  rfl

/-- A set of RV points defined by a condition on the raw value that is `DefinableAtBase`. -/
theorem gamma_rv_set_of_base (X : Set M) (hX : DefinableAtBase B .rv X) (hXrv : ∀ x ∈ X, iRV x)
    (A : Set (Point (M := M) 0 1)) (hA : ∀ p : Point (M := M) 0 1, p ∈ A ↔ (p.2 0).val ∈ X) :
    GammaSetDefinable B A := by
  have hset : gammaPointCode '' A = {z : Fin (0+1) → M | z 0 ∈ X} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hA p).mp hp
    · intro hz
      refine ⟨(Fin.elim0, fun _ => ⟨z 0, hXrv _ hz⟩), (hA _).mpr hz, ?_⟩
      funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      rfl
  show DefinableOverBase B (gammaPointSort 0 1) (gammaPointCode '' A)
  rw [gammaPointSort_zero_one, hset]
  exact hX

/-- An RV element of value `γ`. -/
theorem mem_gammaPullback (r : CanonicalRV.RVSort M) (hr0 : r ≠ 0) :
    r.val ∈ Values.gammaPullback {Values.gammaOf r (fun h => hr0 (Subtype.ext (h.trans RVOperations.zero_val.symm)))} :=
  ⟨r.property, fun h => hr0 (Subtype.ext (h.trans RVOperations.zero_val.symm)), rfl⟩

theorem vrv_eq_of_mem_gammaPullback {γ : Values.Gamma (M := M)} {u : M}
    (hu : u ∈ Values.gammaPullback {γ}) : ∃ hu' : iRV u, Values.vrv ⟨u, hu'⟩ = γ.val := by
  obtain ⟨hRV, h0, hγ⟩ := hu
  exact ⟨hRV, congrArg Subtype.val (Set.mem_singleton_iff.mp hγ)⟩

theorem gamma_openConeRV (γ : Values.Gamma (M := M)) (hγ : γ ∈ B.gamma)
    {S0 : Set M} (r : CanonicalRV.RVSort M) (hr : r.val ∈ S0) (hrγ : Values.vrv r = γ.val) :
    GammaSetDefinable B {p : Point (M := M) 0 1 | p.2 ∈ (openConeRV S0 r.val hr).carrier} := by
  have hX := badLower_definable_base B _ (gamma_name_definable B γ hγ)
  refine gamma_rv_set_of_base _ hX (fun x hx => hx.1) _ (fun p => ?_)
  change ¬ iLe (p.2 0).val r.val ↔ iRV (p.2 0).val ∧ ∃ u ∈ Values.gammaPullback {γ}, ¬ iLe (p.2 0).val u
  have hr0 : r.val ≠ iRVZero := by
    intro h
    have : Values.vrv r = Values.vrv (0 : CanonicalRV.RVSort M) :=
      congrArg Values.vrv (Subtype.ext (h.trans RVOperations.zero_val.symm))
    exact γ.property (hrγ.symm.trans (this.trans (by
      rw [show (0 : CanonicalRV.RVSort M) = ⟨iRVZero, rv_zero_mem inferInstance⟩ from
        Subtype.ext RVOperations.zero_val]; rfl)))
  constructor
  · intro h
    refine ⟨(p.2 0).property, r.val, ⟨r.property, hr0, ?_⟩, h⟩
    exact Set.mem_singleton_iff.mpr (Subtype.ext hrγ)
  · rintro ⟨_, u, hu, hnle⟩ hle
    obtain ⟨hu', hvu⟩ := vrv_eq_of_mem_gammaPullback hu
    apply hnle
    have h1 : Values.vrv (p.2 0) ≤ Values.vrv r := (Values.vrv_le_iff _ _).mpr hle
    have h2 : Values.vrv (p.2 0) ≤ Values.vrv ⟨u, hu'⟩ := h1.trans (hrγ.trans hvu.symm).le
    exact (Values.vrv_le_iff _ _).mp h2

theorem val_ne_zero_of_vrv {γ : Values.Gamma (M := M)} {t : CanonicalRV.RVSort M}
    (h : Values.vrv t = γ.val) : t.val ≠ iRVZero := by
  intro h0
  have : Values.vrv t = Values.vrv (0 : CanonicalRV.RVSort M) :=
    congrArg Values.vrv (Subtype.ext (h0.trans RVOperations.zero_val.symm))
  exact γ.property (h.symm.trans (this.trans (by
    rw [show (0 : CanonicalRV.RVSort M) = ⟨iRVZero, rv_zero_mem inferInstance⟩ from
      Subtype.ext RVOperations.zero_val]; rfl)))

theorem gamma_sphereRV (γ : Values.Gamma (M := M)) (hγ : γ ∈ B.gamma)
    {S0 : Set M} (r : CanonicalRV.RVSort M) (hr : r.val ∈ S0) (hrγ : Values.vrv r = γ.val) :
    GammaSetDefinable B {p : Point (M := M) 0 1 | p.2 ∈ (sphereRV S0 r.val hr).carrier} := by
  have hX : DefinableAtBase B .rv (Values.gammaPullback {γ}) := gamma_name_definable B γ hγ
  refine gamma_rv_set_of_base _ hX (fun x hx => hx.1) _ (fun p => ?_)
  change iLe (p.2 0).val r.val ∧ iLe r.val (p.2 0).val ↔ (p.2 0).val ∈ Values.gammaPullback {γ}
  constructor
  · rintro ⟨h1, h2⟩
    have he : Values.vrv (p.2 0) = Values.vrv r :=
      le_antisymm ((Values.vrv_le_iff _ _).mpr h1) ((Values.vrv_le_iff _ _).mpr h2)
    exact ⟨(p.2 0).property, val_ne_zero_of_vrv (he.trans hrγ),
      Set.mem_singleton_iff.mpr (Subtype.ext (he.trans hrγ))⟩
  · intro hp
    obtain ⟨hu', hvu⟩ := vrv_eq_of_mem_gammaPullback hp
    have he : Values.vrv (p.2 0) = Values.vrv r := hvu.trans hrγ.symm
    exact ⟨(Values.vrv_le_iff _ _).mp he.le, (Values.vrv_le_iff _ _).mp he.ge⟩

theorem VolumeObjectGamma.idObject (hc : CanonicalStructure.IsCanonical (M := M)) {S0 : Set M}
    (A : DefSet (rawRVSpace (M := M) 1) S0)
    (hA : GammaSetDefinable B {p : Point (M := M) 0 1 | p.2 ∈ A.carrier}) :
    VolumeObjectGamma (idObject A) B :=
  ⟨gamma_rv_coordinate_map hc _ id hA (fun _ => rfl), RVMapGamma.scalarOne hc _ hA⟩

end Gamma

/-! ### Scaling by `c ∈ RV(S)^×` -/

section Scaling

theorem gammaTop_mul_le_mul_iff {a x y : Values.GammaTop (M := M)} (ha : a ≠ 0) :
    a * x ≤ a * y ↔ x ≤ y := by
  constructor
  · intro h
    have h' := mul_le_mul_right h a⁻¹
    rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h'
  · intro h
    exact mul_le_mul_right h a

theorem vrv_ne_zero_of_ne {c : CanonicalRV.RVSort M} (hc0 : c ≠ 0) : Values.vrv c ≠ 0 := by
  intro h
  apply hc0
  apply Subtype.ext
  rw [RVOperations.zero_val]
  exact (Values.vrv_eq_infinity_iff c).mp (h.trans Values.infinity_eq_zero.symm)

variable (hc : CanonicalStructure.IsCanonical (M := M)) (C : BaseContext M)

/-- Multiplication by `c` from `A₁` to `A₂`. -/
def scaleMap (A₁ A₂ : DefSet (rawRVSpace (M := M) 1) (C.base : Set M)) (c : CanonicalRV.RVSort M)
    (hcS : c.val ∈ (C.base : Set M)) (hmem : ∀ a : A₁, (fun _ : Fin 1 => c * a.val 0) ∈ A₂.carrier) :
    Map A₁ A₂ :=
  (rvScalarMul (rvScalarConstant A₁ c hcS) (selectRVTuple id A₁)).corestrict (fun a => by
    have h : (rvScalarMul (rvScalarConstant A₁ c hcS) (selectRVTuple id A₁) a).val =
        fun _ : Fin 1 => c * a.val 0 := by
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rfl
    rw [h]
    exact hmem a)

theorem scaleMap_val (A₁ A₂ : DefSet (rawRVSpace (M := M) 1) (C.base : Set M)) (c : CanonicalRV.RVSort M)
    (hcS : c.val ∈ (C.base : Set M)) (hmem : ∀ a : A₁, (fun _ : Fin 1 => c * a.val 0) ∈ A₂.carrier)
    (a : A₁) : (scaleMap C A₁ A₂ c hcS hmem a).val = fun _ => c * a.val 0 := by
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rfl

theorem scaleMap_bijective (A₁ A₂ : DefSet (rawRVSpace (M := M) 1) (C.base : Set M)) (c : CanonicalRV.RVSort M)
    (hcS : c.val ∈ (C.base : Set M)) (hc0 : c ≠ 0)
    (hmem : ∀ a : A₁, (fun _ : Fin 1 => c * a.val 0) ∈ A₂.carrier)
    (hsurj : ∀ t : A₂, (fun _ : Fin 1 => c⁻¹ * t.val 0) ∈ A₁.carrier) :
    Function.Bijective (scaleMap C A₁ A₂ c hcS hmem) := by
  constructor
  · intro a b h
    have h' := congrArg (fun z : A₂ => z.val 0) h
    simp only [scaleMap_val] at h'
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact mul_left_cancel₀ hc0 h'
  · intro t
    refine ⟨⟨_, hsurj t⟩, Subtype.ext ?_⟩
    rw [scaleMap_val]
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change c * (c⁻¹ * t.val 0) = t.val 0
    rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

/-- **The scaling isomorphism** `((A₁, id, c) ≅ (A₂, id, 1))`, `s ↦ c s`. -/
def scaleIso (A₁ A₂ : DefSet (rawRVSpace (M := M) 1) (C.base : Set M)) (c : CanonicalRV.RVSort M)
    (hcS : c.val ∈ (C.base : Set M)) (hc0 : c ≠ 0)
    (hmem : ∀ a : A₁, (fun _ : Fin 1 => c * a.val 0) ∈ A₂.carrier)
    (hsurj : ∀ t : A₂, (fun _ : Fin 1 => c⁻¹ * t.val 0) ∈ A₁.carrier) :
    RVVolumeIso ((idObject A₁).rescale c hcS hc0) (idObject A₂) :=
  LabelScaling.RVVolumeIso.of_scaled_label hc C
    (rvFiniteIsoOfAmbient (LabelScaling.rvIsoOfScaling (scaleMap C A₁ A₂ c hcS hmem)
      (scaleMap_bijective C A₁ A₂ c hcS hc0 hmem hsurj) c hc0 (fun u => by
        funext i
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        subst hi
        change (scaleMap C A₁ A₂ c hcS hmem u).val 0 = (show Fin 1 → CanonicalRV.RVSort M from u.val) 0 * c
        rw [scaleMap_val, mul_comm])))
    c hc0
    (fun u => by
      funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      change (scaleMap C A₁ A₂ c hcS hmem u).val 0 = (show Fin 1 → CanonicalRV.RVSort M from u.val) 0 * c
      rw [scaleMap_val, mul_comm])
    (fun u => by
      change c * 1 = 1 * c
      rw [mul_one, one_mul])

theorem gamma_scaleIso {B : SpecialTransformations.Section3.GammaParameters.Base (M := M)}
    (A₁ A₂ : DefSet (rawRVSpace (M := M) 1) (C.base : Set M)) (c : CanonicalRV.RVSort M)
    (hcS : c.val ∈ (C.base : Set M)) (hcB : c.val ∈ B.real) (hc0 : c ≠ 0)
    (hmem : ∀ a : A₁, (fun _ : Fin 1 => c * a.val 0) ∈ A₂.carrier)
    (hsurj : ∀ t : A₂, (fun _ : Fin 1 => c⁻¹ * t.val 0) ∈ A₁.carrier)
    (hA : GammaSetDefinable B {p : Point (M := M) 0 1 | p.2 ∈ A₁.carrier})
    (hU : VolumeObjectGamma ((idObject A₁).rescale c hcS hc0) B) :
    (scaleIso hc C A₁ A₂ c hcS hc0 hmem hsurj).GammaDefinable B :=
  gamma_volume_iso_of_full_map _ (scaleMap C A₁ A₂ c hcS hmem)
    (gamma_essential_volume_domain _ hU.coordinates)
    (gamma_real_rv_map_graph hc B (scaleMap C A₁ A₂ c hcS hmem)
      (rvScalarMul (rvScalarConstant (DefSet.univ (rawRVSpace (M := M) 1) B.real) c hcB)
        (selectRVTuple id (DefSet.univ (rawRVSpace (M := M) 1) B.real))) hA
      (fun u => by
        rw [scaleMap_val]
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rfl))
    (fun _ => rfl)

end Scaling

/-! ### `𝐨_γ`, `𝐚_γ`, `𝐜_γ` over a setting -/

namespace Setting

variable (S : Setting M)

/-- The representative of `γ` among the codes (any element of value `γ` would do). -/
def gammaRep (γ : Values.Gamma (M := M)) : CanonicalRV.RVSort M := (representative γ).val

theorem gammaRep_vrv (γ : Values.Gamma (M := M)) : Values.vrv (gammaRep γ) = γ.val :=
  congrArg Subtype.val (representative_value γ)

theorem gammaRep_mem {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) : (gammaRep γ).val ∈ S.codes :=
  gamma_names_containing_volume_context_contains S.C S.base (Set.Subset.refl _) S.hΞ
    (Or.inr (Or.inr ⟨γ, hγ, rfl⟩))

theorem one_mem_codes : (1 : CanonicalRV.RVSort M).val ∈ S.codes := by
  rw [RVOperations.one_val]
  exact (gammaNamedCodeContext S.C S.Ξ S.hΞ).base.fun_mem Fn.rvOne (fun i => i.elim0) (fun i => i.elim0)

/-- The RV image of `𝔬(0, γ)`. -/
def ballSet {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) : DefSet (rawRVSpace (M := M) 1) S.codes :=
  openConeRV S.codes (gammaRep γ).val (S.gammaRep_mem hγ)

/-- The RV image of `v⁻¹(γ)`. -/
def annulusSet {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) : DefSet (rawRVSpace (M := M) 1) S.codes :=
  sphereRV S.codes (gammaRep γ).val (S.gammaRep_mem hγ)

/-- The open ball as a positive object. -/
def ballCoef {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) : GammaVolumeObjects S.base S.codes 0 :=
  ⟨idObject (S.ballSet hγ), VolumeObjectGamma.idObject S.hc _
    (gamma_openConeRV γ hγ (gammaRep γ) (S.gammaRep_mem hγ) (gammaRep_vrv γ))⟩

/-- The annulus as a positive object. -/
def annulusCoef {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) : GammaVolumeObjects S.base S.codes 0 :=
  ⟨idObject (S.annulusSet hγ), VolumeObjectGamma.idObject S.hc _
    (gamma_sphereRV γ hγ (gammaRep γ) (S.gammaRep_mem hγ) (gammaRep_vrv γ))⟩

/-- **`𝐨_γ = ∫[(𝔬(0, γ), 1)] √u⁻¹`** in `KRC` (Notation 2.15). -/
def oBall {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) : S.KRC :=
  S.krcOf (0+1) (S.rvClass (S.toObj (S.ballCoef hγ)))

/-- **`𝐚_γ = ∫[(v⁻¹(γ), 1)] √u⁻¹`**. -/
def aBall {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) : S.KRC :=
  S.krcOf (0+1) (S.rvClass (S.toObj (S.annulusCoef hγ)))

/-- **`𝐜_γ = 𝐨_γ + 𝐚_γ`**: the closed ball `𝔠(0, γ)` is the disjoint union of `𝔬(0, γ)` and
`v⁻¹(γ)`. -/
def cBall {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) : S.KRC := S.oBall hγ + S.aBall hγ

/-- The class of a scaled object `(A₂, id, 1)` is `[c]₀` times that of `(A₁, id, 1)`. -/
theorem krcOf_scale (c : S.RVUnit) (A₁ A₂ : DefSet (rawRVSpace (M := M) 1) S.codes)
    (hA₁ : GammaSetDefinable S.base {p : Point (M := M) 0 1 | p.2 ∈ A₁.carrier})
    (hA₂ : GammaSetDefinable S.base {p : Point (M := M) 0 1 | p.2 ∈ A₂.carrier})
    (hmem : ∀ a : A₁, (fun _ : Fin 1 => c.val * a.val 0) ∈ A₂.carrier)
    (hsurj : ∀ t : A₂, (fun _ : Fin 1 => c.val⁻¹ * t.val 0) ∈ A₁.carrier) :
    S.krcOf (0+1) (S.rvClass (S.toObj ⟨idObject A₂, VolumeObjectGamma.idObject S.hc _ hA₂⟩)) =
      S.rv0 c * S.krcOf (0+1) (S.rvClass (S.toObj ⟨idObject A₁, VolumeObjectGamma.idObject S.hc _ hA₁⟩)) := by
  let V₁ : GammaVolumeObjects S.base S.codes 0 := ⟨idObject A₁, VolumeObjectGamma.idObject S.hc _ hA₁⟩
  have hU := (S.rescaleObj V₁ c).property
  have hiso := gammaVolumeBlowupClass_iso S.hc S.codeContext S.base
    (U := S.rescaleObj V₁ c) (V := ⟨idObject A₂, VolumeObjectGamma.idObject S.hc _ hA₂⟩)
    (scaleIso S.hc S.codeContext A₁ A₂ c.val c.mem_codes c.ne_zero hmem hsurj)
    (gamma_scaleIso S.hc S.codeContext A₁ A₂ c.val c.mem_codes c.mem c.ne_zero hmem hsurj hA₁ hU)
  rw [← S.krcOf_rescale V₁ c]
  exact congrArg (S.krcOf (0+1)) hiso.symm

theorem cone_hmem (c : CanonicalRV.RVSort M) (hc0 : c ≠ 0) (r₁ r₂ : CanonicalRV.RVSort M)
    (h : Values.vrv r₂ = Values.vrv c * Values.vrv r₁) {S0 : Set M} (h₁ : r₁.val ∈ S0) (h₂ : r₂.val ∈ S0) :
    (∀ a : openConeRV S0 r₁.val h₁, (fun _ : Fin 1 => c * a.val 0) ∈ (openConeRV S0 r₂.val h₂).carrier) ∧
      ∀ t : openConeRV S0 r₂.val h₂, (fun _ : Fin 1 => c⁻¹ * t.val 0) ∈ (openConeRV S0 r₁.val h₁).carrier := by
  have hc' := vrv_ne_zero_of_ne hc0
  constructor
  · intro a hle
    apply a.property
    change iLe (c * a.val 0).val r₂.val at hle
    change iLe (a.val 0).val r₁.val
    rw [← Values.vrv_le_iff] at hle ⊢
    rw [RVOperations.vrv_mul, h] at hle
    exact (gammaTop_mul_le_mul_iff hc').mp hle
  · intro t hle
    apply t.property
    change iLe (c⁻¹ * t.val 0).val r₁.val at hle
    change iLe (t.val 0).val r₂.val
    rw [← Values.vrv_le_iff] at hle ⊢
    have ht : t.val 0 = c * (c⁻¹ * t.val 0) := by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    rw [ht, RVOperations.vrv_mul, h]
    exact (gammaTop_mul_le_mul_iff hc').mpr hle

theorem sphere_hmem (c : CanonicalRV.RVSort M) (hc0 : c ≠ 0) (r₁ r₂ : CanonicalRV.RVSort M)
    (h : Values.vrv r₂ = Values.vrv c * Values.vrv r₁) {S0 : Set M} (h₁ : r₁.val ∈ S0) (h₂ : r₂.val ∈ S0) :
    (∀ a : sphereRV S0 r₁.val h₁, (fun _ : Fin 1 => c * a.val 0) ∈ (sphereRV S0 r₂.val h₂).carrier) ∧
      ∀ t : sphereRV S0 r₂.val h₂, (fun _ : Fin 1 => c⁻¹ * t.val 0) ∈ (sphereRV S0 r₁.val h₁).carrier := by
  have hc' := vrv_ne_zero_of_ne hc0
  have key : ∀ x : CanonicalRV.RVSort M,
      (iLe x.val r₁.val ∧ iLe r₁.val x.val) ↔ (iLe (c * x).val r₂.val ∧ iLe r₂.val (c * x).val) := by
    intro x
    rw [← Values.vrv_le_iff, ← Values.vrv_le_iff, ← Values.vrv_le_iff, ← Values.vrv_le_iff,
      RVOperations.vrv_mul, h, gammaTop_mul_le_mul_iff hc', gammaTop_mul_le_mul_iff hc']
  constructor
  · intro a
    exact (key (a.val 0)).mp a.property
  · intro t
    refine (key (c⁻¹ * t.val 0)).mpr ?_
    rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    exact t.property

/-- **`𝐨_{γ+η} = [c]₀ 𝐨_γ`** for `c ∈ RV(S)^×` of value `η` (paper: `c = rv(a)`). -/
theorem oBall_scale (c : S.RVUnit) {γ γ' : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma)
    (hγ' : γ' ∈ S.base.gamma) (h : γ'.val = Values.vrv c.val * γ.val) :
    S.oBall hγ' = S.rv0 c * S.oBall hγ := by
  have hr : Values.vrv (gammaRep γ') = Values.vrv c.val * Values.vrv (gammaRep γ) := by
    rw [gammaRep_vrv, gammaRep_vrv, h]
  obtain ⟨hmem, hsurj⟩ := cone_hmem c.val c.ne_zero _ _ hr (S.gammaRep_mem hγ) (S.gammaRep_mem hγ')
  exact S.krcOf_scale c _ _ (gamma_openConeRV γ hγ (gammaRep γ) (S.gammaRep_mem hγ) (gammaRep_vrv γ))
    (gamma_openConeRV γ' hγ' (gammaRep γ') (S.gammaRep_mem hγ') (gammaRep_vrv γ')) hmem hsurj

/-- **`𝐚_{γ+η} = [c]₀ 𝐚_γ`.** -/
theorem aBall_scale (c : S.RVUnit) {γ γ' : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma)
    (hγ' : γ' ∈ S.base.gamma) (h : γ'.val = Values.vrv c.val * γ.val) :
    S.aBall hγ' = S.rv0 c * S.aBall hγ := by
  have hr : Values.vrv (gammaRep γ') = Values.vrv c.val * Values.vrv (gammaRep γ) := by
    rw [gammaRep_vrv, gammaRep_vrv, h]
  obtain ⟨hmem, hsurj⟩ := sphere_hmem c.val c.ne_zero _ _ hr (S.gammaRep_mem hγ) (S.gammaRep_mem hγ')
  exact S.krcOf_scale c _ _ (gamma_sphereRV γ hγ (gammaRep γ) (S.gammaRep_mem hγ) (gammaRep_vrv γ))
    (gamma_sphereRV γ' hγ' (gammaRep γ') (S.gammaRep_mem hγ') (gammaRep_vrv γ')) hmem hsurj

/-- **`𝐜_{γ+η} = [c]₀ 𝐜_γ`.** -/
theorem cBall_scale (c : S.RVUnit) {γ γ' : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma)
    (hγ' : γ' ∈ S.base.gamma) (h : γ'.val = Values.vrv c.val * γ.val) :
    S.cBall hγ' = S.rv0 c * S.cBall hγ := by
  rw [cBall, cBall, S.oBall_scale c hγ hγ' h, S.aBall_scale c hγ hγ' h, mul_add]

/-! ### Radii that are values of `RV(S)^×` -/

/-- `1 ∈ RV`, as the raw constant. -/
def rvOneRaw : CanonicalRV.RVSort M := ⟨iRVOne, rv_one_mem inferInstance⟩

theorem vrv_rvOneRaw : Values.vrv (rvOneRaw (M := M)) = 1 := by
  rw [show (rvOneRaw (M := M)) = 1 from Subtype.ext RVOperations.one_val.symm, RVOperations.vrv_one]

theorem iRVOne_mem_codes : (iRVOne : M) ∈ S.codes :=
  (gammaNamedCodeContext S.C S.Ξ S.hΞ).base.fun_mem Fn.rvOne (fun i => i.elim0) (fun i => i.elim0)

/-- **`𝐨_γ = [c]₀ 𝐪⁻¹`** for `γ = vrv(c)`, `c ∈ RV(S)^×` (from `𝐨₀ = 𝐪⁻¹`). -/
theorem oBall_of_unit (c : S.RVUnit) {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma)
    (h : γ.val = Values.vrv c.val) : S.oBall hγ = S.rv0 c * S.qInv := by
  have hr : Values.vrv (gammaRep γ) = Values.vrv c.val * Values.vrv (rvOneRaw (M := M)) := by
    rw [gammaRep_vrv, vrv_rvOneRaw, mul_one, h]
  obtain ⟨hmem, hsurj⟩ := cone_hmem c.val c.ne_zero _ _ hr (S.iRVOne_mem_codes) (S.gammaRep_mem hγ)
  have h1 : GammaSetDefinable S.base {p : Point (M := M) 0 1 |
      p.2 ∈ (openConeRV S.codes (rvOneRaw (M := M)).val S.iRVOne_mem_codes).carrier} :=
    (VolumeObjectGamma.degreeOneCone S.hc S.codes).coordinates.domain
  have e := S.krcOf_scale c _ _ h1
    (gamma_openConeRV γ hγ (gammaRep γ) (S.gammaRep_mem hγ) (gammaRep_vrv γ)) hmem hsurj
  refine e.trans ?_
  congr 1

/-- **`𝐚_γ = [c]₀ (𝐪 - 𝐪⁻¹)`** for `γ = vrv(c)`. -/
theorem aBall_of_unit (c : S.RVUnit) {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma)
    (h : γ.val = Values.vrv c.val) : S.aBall hγ = S.rv0 c * (S.q - S.qInv) := by
  have hr : Values.vrv (gammaRep γ) = Values.vrv c.val * Values.vrv (rvOneRaw (M := M)) := by
    rw [gammaRep_vrv, vrv_rvOneRaw, mul_one, h]
  obtain ⟨hmem, hsurj⟩ := sphere_hmem c.val c.ne_zero _ _ hr (S.iRVOne_mem_codes) (S.gammaRep_mem hγ)
  have h1 : GammaSetDefinable S.base {p : Point (M := M) 0 1 |
      p.2 ∈ (sphereRV S.codes (rvOneRaw (M := M)).val S.iRVOne_mem_codes).carrier} :=
    gamma_unitsRV S.hc
  have e := S.krcOf_scale c _ _ h1
    (gamma_sphereRV γ hγ (gammaRep γ) (S.gammaRep_mem hγ) (gammaRep_vrv γ)) hmem hsurj
  refine e.trans ?_
  congr 1
  exact S.krcOf_a0

/-- **`𝐜_γ = [c]₀ 𝐪`** for `γ = vrv(c)`. -/
theorem cBall_of_unit (c : S.RVUnit) {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma)
    (h : γ.val = Values.vrv c.val) : S.cBall hγ = S.rv0 c * S.q := by
  rw [cBall, S.oBall_of_unit c hγ h, S.aBall_of_unit c hγ h]
  ring

theorem base_inv_mem {x : CanonicalRV.RVSort M} (hx : x.val ∈ (S.C.base : Set M)) :
    (x⁻¹).val ∈ (S.C.base : Set M) := by
  rw [RVOperations.inv_val]
  exact S.C.base.fun_mem Fn.rvInv ![x.val] (fun i => by fin_cases i; exact hx)

/-- The inverse in `RV(S)^×`. -/
def RVUnit.inv {S : Setting M} (c : S.RVUnit) : S.RVUnit := ⟨c.val⁻¹, S.base_inv_mem c.mem, inv_ne_zero c.ne_zero⟩

theorem rv0_isUnit (c : S.RVUnit) : IsUnit (S.rv0 c) := by
  have h1 : (RVUnit.one S).val = c.val * c.inv.val := by
    change (1 : CanonicalRV.RVSort M) = c.val * c.val⁻¹
    rw [mul_inv_cancel₀ c.ne_zero]
  have h2 : S.rv0 c * S.rv0 c.inv = 1 := by rw [S.rv0_mul c c.inv (RVUnit.one S) h1, S.rv0_one']
  exact IsUnit.of_mul_eq_one _ h2

/-- `𝐨_γ` and `𝐜_γ` are units of `KRC` for `γ = vrv(c)`, `c ∈ RV(S)^×` (the general case is
a corollary in Section 7 of the paper). -/
theorem oBall_isUnit (c : S.RVUnit) {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma)
    (h : γ.val = Values.vrv c.val) : IsUnit (S.oBall hγ) := by
  rw [S.oBall_of_unit c hγ h]
  exact (S.rv0_isUnit c).mul (Units.isUnit ((KRCRing.qUnit _ _ _)⁻¹))

theorem cBall_isUnit (c : S.RVUnit) {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma)
    (h : γ.val = Values.vrv c.val) : IsUnit (S.cBall hγ) := by
  rw [S.cBall_of_unit c hγ h]
  exact (S.rv0_isUnit c).mul S.q_isUnit

end Setting

end FourierSection2
