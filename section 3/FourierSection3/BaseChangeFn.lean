import FourierSection3.Indicator
import Integration7.ContractionParameterExtension
import IntegrationSection6.ProgramEqualityTransport

/-!
# Base change of functions and of integrals

For `S ≤ T` (`Setting.Le`), a representative over `S` is a representative over `T` with the same
family, its context enlarged (`extRep`). Its value at `x` is the value over `S` base-changed along
`S⟨x⟩ ≤ T⟨x⟩` (`krcValue_extRep`), and its integral over `T` is the integral over `S` base-changed
along `KRC → KRC_T` (`integralKRC_extRep`). The latter transports the chosen contraction of the
family over `S` to `T` (upstream `StandardContraction.extendBase`): a contraction definable over
`S` is one over `T`, with the same target and the same volume coordinates.

On functions this gives `baseChangeFn h : S.Fn n → T.Fn n` with `value_baseChangeFn` and
`integral_baseChangeFn`. This is the statement used in the proof of Proposition 3.9: the integral over `S⟨d⟩` maps to
the integral over `S⟨d, e⟩` under base change.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput carrier VF RV)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Comparison of settings -/

theorem commonRealNames_mono {B B' : Base (M := M)} (hr : B.real ⊆ B'.real) (hg : B.gamma ⊆ B'.gamma) :
    commonRealNames B ⊆ commonRealNames B' := by
  rintro y (hy | ⟨δ, hδ, rfl⟩)
  · exact Or.inl (hr hy)
  · exact Or.inr ⟨δ, hg hδ, rfl⟩

/-- The code context is monotone in the base. -/
theorem codes_mono {S T : Setting M} (hr : S.base.real ⊆ T.base.real) (hg : S.base.gamma ⊆ T.base.gamma) :
    S.codes ⊆ T.codes := by
  have h : (S.C.base : Set M) ∪ commonRealNames S.base ⊆ (T.C.base : Set M) ∪ commonRealNames T.base :=
    Set.union_subset_union hr (commonRealNames_mono hr hg)
  exact Substructure.closure_mono h

/-- `S ≤ T` from the inclusion of the bases. -/
theorem le_of_subset {S T : Setting M} (hr : S.base.real ⊆ T.base.real) (hg : S.base.gamma ⊆ T.base.gamma) :
    S.Le T :=
  ⟨hr, hg, codes_mono hr hg⟩

theorem Le.refl' (S : Setting M) : S.Le S := ⟨subset_rfl, subset_rfl, subset_rfl⟩

theorem Le.trans' {S T U : Setting M} (h₁ : S.Le T) (h₂ : T.Le U) : S.Le U :=
  ⟨h₁.real.trans h₂.real, h₁.gamma.trans h₂.gamma, h₁.codes.trans h₂.codes⟩

/-- `S ≤ T` gives `S⟨x⟩ ≤ T⟨x⟩`. -/
theorem extendVF_mono {S T : Setting M} (h : S.Le T) {p : ℕ} (x : Fin p → VFType (M := M)) :
    (S.extendVF x).Le (T.extendVF x) := by
  have hm := closureBase_mono (B := ⟨S.base.real ∪ Set.range (fun j => (x j).val), S.base.gamma ∪ ∅⟩)
    (C := ⟨T.base.real ∪ Set.range (fun j => (x j).val), T.base.gamma ∪ ∅⟩)
    (Set.union_subset_union_left _ h.real) (Set.union_subset_union_left _ h.gamma)
  exact le_of_subset hm.1 hm.2

/-! ### Representatives over a larger base -/

variable {S T : Setting M} {n : ℕ}

/-- **A representative over `S` as a representative over `T`**: the same family, the context
enlarged. -/
def extRep (h : S.Le T) {k : ℕ} (F : S.Rep n k) : T.Rep n k where
  arity := F.arity
  family := F.family.extendContext h.codes
  gamma := ⟨h.dom.set F.gamma.domain, h.dom.set F.gamma.densityGraph⟩

/-- The row of `F` at `x`, over `S⟨x⟩` and then over `T⟨x⟩`, is the row of `extRep h F`. -/
def extRowIso (h : S.Le T) {k : ℕ} (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    RVVolumeIso (objExt (extendVF_mono h x) (S.rowObject F x)).val (T.rowObject (extRep h F) x).val := by
  let U := (objExt (extendVF_mono h x) (S.rowObject F x)).val
  let V := (T.rowObject (extRep h F) x).val
  have hUV : U.underlying.obj.domain.carrier = V.underlying.obj.domain.carrier := rfl
  let e : U.underlying ≅ V.underlying := rvFiniteIsoOfAmbient (U := U.underlying) (V := V.underlying)
    (rvIsoOfCarrierEq U.underlying.obj.domain V.underlying.obj.domain U.underlying.obj.volume
      V.underlying.obj.volume hUV (fun _ => rfl))
  exact RVVolumeIso.of_preserving_coordinates_full T.hc (T.extCodeContext x) e (fun _ => rfl)
    (fun _ => rfl)

/-- **The value of a base-changed representative** is the base change of the value. -/
theorem krcValue_extRep (h : S.Le T) {k : ℕ} (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    T.krcValue (extRep h F) x = krcExt (extendVF_mono h x) (S.krcValue F x) := by
  let U₀ := objExt (extendVF_mono h x) (S.rowObject F x)
  have hU : VolumeObjectGamma U₀.val (T.extendVF x).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp U₀.property
  have hV : VolumeObjectGamma (T.rowObject (extRep h F) x).val (T.extendVF x).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (T.rowObject (extRep h F) x).property
  have h1 := gammaVolumeBlowupClass_iso T.hc (T.extCodeContext x) (T.extendVF x).base
    (U := ⟨U₀.val, hU⟩) (V := ⟨_, hV⟩) (extRowIso h F x)
    (gamma_volume_iso_of_label_identity T.hc _ hU rfl (fun _ => rfl))
  rw [krcValue, krcValue, krcExt_krcOf, rowValue, rowValue, classExt_rvClass]
  exact congrArg ((T.extendVF x).krcOf (k+1)) h1.symm

end FourierSection3

/-! ### Transport of contractions -/

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

section Programs

variable {Sx Rx : Set M}

theorem orderedAppendVolumeIndex_extendBase (hSR : Sx ⊆ Rx) {m a l : ℕ}
    {U : SpecialTransformations.Section5.DefSet (M := M) Sx m a}
    {V : SpecialTransformations.Section5.DefSet (M := M) Sx 0 l}
    (P : OrderedContractionProgram Sx U V) {k : ℕ} (ρ : Fin (k+1) → Fin a) :
    orderedAppendVolumeIndex (P.extendBase hSR) ρ = orderedAppendVolumeIndex P ρ := by
  induction P generalizing k with
  | zero U => rfl
  | step T tail ih => exact ih _

theorem orderedAppendDensityIndex_extendBase (hSR : Sx ⊆ Rx) {m a l : ℕ}
    {U : SpecialTransformations.Section5.DefSet (M := M) Sx m a}
    {V : SpecialTransformations.Section5.DefSet (M := M) Sx 0 l}
    (P : OrderedContractionProgram Sx U V) (δ : Fin a) :
    orderedAppendDensityIndex (P.extendBase hSR) δ = orderedAppendDensityIndex P δ := by
  induction P with
  | zero U => rfl
  | step T tail ih => exact ih _

theorem orderedAppendVolumeIndex_castSource {m a l : ℕ}
    {U U' : SpecialTransformations.Section5.DefSet (M := M) Sx m a}
    {V : SpecialTransformations.Section5.DefSet (M := M) Sx 0 l}
    (P : OrderedContractionProgram Sx U V) (e : U = U') {k : ℕ} (ρ : Fin (k+1) → Fin a) :
    orderedAppendVolumeIndex (orderedCastSource P e) ρ = orderedAppendVolumeIndex P ρ := by
  cases e; rfl

theorem orderedAppendDensityIndex_castSource {m a l : ℕ}
    {U U' : SpecialTransformations.Section5.DefSet (M := M) Sx m a}
    {V : SpecialTransformations.Section5.DefSet (M := M) Sx 0 l}
    (P : OrderedContractionProgram Sx U V) (e : U = U') (δ : Fin a) :
    orderedAppendDensityIndex (orderedCastSource P e) δ = orderedAppendDensityIndex P δ := by
  cases e; rfl

end Programs

variable {S T : Setting M} {n : ℕ}

/-- The density domain of `extRep h F` is that of `F` with the base enlarged. -/
theorem extRep_density_source (h : S.Le T) {k : ℕ} (F : S.Rep n k) :
    SpecialTransformations.Section5.extendBase
        (nativeMixedVolumeDomain S.hc F.family.densityGraph.domain) h.codes =
      nativeMixedVolumeDomain T.hc (extRep h F).family.densityGraph.domain := by
  apply SpecialTransformations.Section5.PresentedSet.eq_of_carrier_eq
  rfl

theorem extRep_program_source (h : S.Le T) {k : ℕ} (F : S.Rep n k) :
    SpecialTransformations.Section5.extendBase
        (vfPermutationImage (nativeMixedVolumeDomain S.hc F.family.densityGraph.domain) (Equiv.refl _))
        h.codes =
      vfPermutationImage (nativeMixedVolumeDomain T.hc (extRep h F).family.densityGraph.domain)
        (Equiv.refl _) := by
  apply SpecialTransformations.Section5.PresentedSet.eq_of_carrier_eq
  rfl

/-- **The contraction of `F` over `S`, transported to `T`.** -/
def extContraction (h : S.Le T) {k : ℕ} (F : S.Rep n k) :
    StandardContraction (nativeMixedVolumeDomain T.hc (extRep h F).family.densityGraph.domain)
      (Equiv.refl _) :=
  let R := (F.contraction S.hc S.C S.Ξ S.hΞ S.generated).extendBase h.codes
  { arity := R.arity
    target := R.target
    program := orderedCastSource R.program (extRep_program_source h F) }

theorem extContraction_gamma (h : S.Le T) {k : ℕ} (F : S.Rep n k) :
    GammaProgramDefinable T.base (extContraction h F).program :=
  gamma_orderedCastSource _ (extRep_program_source h F) (OrderedContractionProgram.extendBase_gamma h.codes _
    (gammaProgram_changeBase h.dom _ (F.contraction_gamma S.hc S.C S.Ξ S.hΞ S.generated)))

/-- The appended object of `extRep h F` for the transported contraction is the appended object of
`F` over `S`, with the context enlarged. -/
def extAppendIso (h : S.Le T) {k : ℕ} (F : S.Rep n k) :
    RVVolumeIso
      ((F.family.standardAppendObject S.hc S.Ξ (F.contraction S.hc S.C S.Ξ S.hΞ S.generated)).extend h.codes)
      ((extRep h F).family.standardAppendObject T.hc T.Ξ (extContraction h F)) := by
  let U := (F.family.standardAppendObject S.hc S.Ξ (F.contraction S.hc S.C S.Ξ S.hΞ S.generated)).extend h.codes
  let V := (extRep h F).family.standardAppendObject T.hc T.Ξ (extContraction h F)
  have hUV : U.underlying.obj.domain.carrier = V.underlying.obj.domain.carrier := rfl
  have hcoord (u : U.underlying.obj.domain) :
      V.underlying.obj.value ⟨u.val, hUV.le u.property⟩ = U.underlying.obj.value u := by
    change u.val ∘ orderedAppendVolumeIndex (extContraction h F).program _ =
      u.val ∘ orderedAppendVolumeIndex (F.contraction S.hc S.C S.Ξ S.hΞ S.generated).program _
    rw [show (extContraction h F).program = orderedCastSource
        ((F.contraction S.hc S.C S.Ξ S.hΞ S.generated).program.extendBase h.codes)
        (extRep_program_source h F) from rfl, orderedAppendVolumeIndex_castSource,
      orderedAppendVolumeIndex_extendBase]
    rfl
  let e : U.underlying ≅ V.underlying := rvFiniteIsoOfAmbient (U := U.underlying) (V := V.underlying)
    (rvIsoOfCarrierEq U.underlying.obj.domain V.underlying.obj.domain U.underlying.obj.volume
      V.underlying.obj.volume hUV hcoord)
  apply RVVolumeIso.of_preserving_coordinates_full T.hc T.codeContext e hcoord
  intro u
  change u.val (orderedAppendDensityIndex (extContraction h F).program _) =
    u.val (orderedAppendDensityIndex (F.contraction S.hc S.C S.Ξ S.hΞ S.generated).program _)
  rw [show (extContraction h F).program = orderedCastSource
      ((F.contraction S.hc S.C S.Ξ S.hΞ S.generated).program.extendBase h.codes)
      (extRep_program_source h F) from rfl, orderedAppendDensityIndex_castSource,
    orderedAppendDensityIndex_extendBase]
  rfl

/-- **The integral over `T` of a representative over `S` is the base change of its integral.** -/
theorem integralKRC_extRep (h : S.Le T) {k : ℕ} (F : S.Rep n k) :
    T.integralKRC (extRep h F) = krcExt h (S.integralKRC F) := by
  rw [integralKRC, integralKRC, krcExt_krcOf]
  congr 1
  rw [GammaFun.presentation_appended_integral_eq T.hc T.C T.Ξ T.hΞ T.generated T.γ T.hγ T.hγ1
    (extRep h F) (extContraction h F) (extContraction_gamma h F)]
  let W := F.appendedObject S.hc S.C S.Ξ S.hΞ (F.contraction S.hc S.C S.Ξ S.hΞ S.generated)
    (F.contraction_gamma S.hc S.C S.Ξ S.hΞ S.generated)
  have hW : VolumeObjectGamma (W.val.extend h.codes) T.base :=
    (W.property.extend h.codes).changeBase h.dom
  have h1 := gammaVolumeBlowupClass_iso T.hc T.codeContext T.base
    (U := ⟨W.val.extend h.codes, hW⟩)
    (V := (extRep h F).appendedObject T.hc T.C T.Ξ T.hΞ (extContraction h F) (extContraction_gamma h F))
    (extAppendIso h F) (gamma_volume_iso_of_label_identity T.hc _ hW rfl (fun _ => rfl))
  exact h1.symm

end FourierSection3

/-! ### Base change of functions -/

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S T : Setting M} {n : ℕ}

/-- A signed sum of representatives over `S` as one over `T`. -/
def extFRep (h : S.Le T) (P : S.FRep n) : T.FRep n :=
  ⟨P.pos.map (fun F => ⟨F.1, extRep h F.2⟩), P.neg.map (fun F => ⟨F.1, extRep h F.2⟩)⟩

theorem value_extFRep (h : S.Le T) (P : S.FRep n) (x : Fin (n+1) → VFType (M := M)) :
    (extFRep h P).value x = krcExt (extendVF_mono h x) (P.value x) := by
  simp only [FRep.value, extFRep, listValue, List.map_map, Function.comp_def, map_sub, map_list_sum,
    krcValue_extRep]

theorem integral_extFRep (h : S.Le T) (P : S.FRep n) :
    (extFRep h P).integral = krcExt h P.integral := by
  simp only [FRep.integral, extFRep, listIntegral, List.map_map, Function.comp_def, map_sub,
    map_list_sum, integralKRC_extRep]

/-- **Base change of functions** `fn(VFⁿ⁺¹, KRC)` over `S` to `fn(VFⁿ⁺¹, KRC)` over `T`. -/
def baseChangeFn (h : S.Le T) (f : S.Fn n) : T.Fn n :=
  Quotient.map (extFRep h) (fun P Q (hPQ : ∀ x, P.value x = Q.value x) x => by
    rw [value_extFRep, value_extFRep, hPQ]) f

theorem value_baseChangeFn (h : S.Le T) (f : S.Fn n) (x : Fin (n+1) → VFType (M := M)) :
    (baseChangeFn h f).value x = krcExt (extendVF_mono h x) (f.value x) := by
  induction f using Quotient.inductionOn with
  | h P => exact value_extFRep h P x

/-- **The integral commutes with base change**. -/
theorem integral_baseChangeFn (h : S.Le T) (f : S.Fn n) :
    (baseChangeFn h f).integral = krcExt h f.integral := by
  induction f using Quotient.inductionOn with
  | h P => exact integral_extFRep h P

theorem baseChangeFn_add (h : S.Le T) (f g : S.Fn n) :
    baseChangeFn h (f + g) = baseChangeFn h f + baseChangeFn h g :=
  Fn.ext fun x => by
    rw [value_baseChangeFn, Fn.value_add, Fn.value_add, value_baseChangeFn, value_baseChangeFn, map_add]

end FourierSection3
