import FourierSection2.Fubini
import Integration7.SelectedHeadFibreRows

/-!
# Fibres of functions and the head integral on `fn(VFⁿ⁺², KRC)`

For `f ∈ fn(VFⁿ⁺², KRC)` and `x ∈ VFⁿ⁺¹`, the fibre `f(-, x)` is a function on `VF` over
`S⟨x⟩` (`Fn.fibre`), and the head integral `pr(f) : x ↦ ∫ f(-, x) ∈ KRC_x` is again a function,
on `VFⁿ⁺¹` (`Fn.headIntegral`), with `∫ pr(f) = ∫ f` (`Fn.integral_headIntegral`). This is the
Fubini property for `E` the tail coordinates; any other set of retained coordinates is
reached by permuting coordinates first.

Comparing the value of the fibre at `y` with the value of `f` at `(y, x)` needs the two bases to
be identified: `S⟨x⟩⟨y⟩ = S⟨(y, x)⟩` as settings (`extendVF_cons`); values are then transported
along this equality (`castKRC`). Both well-definedness statements use Lemma A over `S⟨x⟩`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Iterated closures -/

theorem closureBase_extend_extend (A X Y : Set M) (G D E : Set (Values.Gamma (M := M))) :
    closureBase (⟨(closureBase ⟨A ∪ X, G ∪ D⟩).real ∪ Y, (closureBase ⟨A ∪ X, G ∪ D⟩).gamma ∪ E⟩ :
        Base (M := M)) =
      closureBase ⟨A ∪ (X ∪ Y), G ∪ (D ∪ E)⟩ := by
  let B0 : Base (M := M) := ⟨A ∪ X, G ∪ D⟩
  let B2 : Base (M := M) := ⟨A ∪ (X ∪ Y), G ∪ (D ∪ E)⟩
  have h02 := closureBase_mono (B := B0) (C := B2)
    (Set.union_subset_union_right _ Set.subset_union_left)
    (Set.union_subset_union_right _ Set.subset_union_left)
  have hfwd := closureBase_mono
    (B := ⟨(closureBase B0).real ∪ Y, (closureBase B0).gamma ∪ E⟩) (C := closureBase B2)
    (Set.union_subset h02.1 (fun y hy => (subset_closureBase B2).1 (Or.inr (Or.inr hy))))
    (Set.union_subset h02.2 (fun y hy => (subset_closureBase B2).2 (Or.inr (Or.inr hy))))
  rw [closureBase_idempotent] at hfwd
  have hback := closureBase_mono (B := B2)
    (C := ⟨(closureBase B0).real ∪ Y, (closureBase B0).gamma ∪ E⟩)
    (by
      rintro y (hy | hy | hy)
      · exact Or.inl ((subset_closureBase B0).1 (Or.inl hy))
      · exact Or.inl ((subset_closureBase B0).1 (Or.inr hy))
      · exact Or.inr hy)
    (by
      rintro y (hy | hy | hy)
      · exact Or.inl ((subset_closureBase B0).2 (Or.inl hy))
      · exact Or.inl ((subset_closureBase B0).2 (Or.inr hy))
      · exact Or.inr hy)
  exact gammaBase_eq_of_components (Set.Subset.antisymm hfwd.1 hback.1)
    (Set.Subset.antisymm hfwd.2 hback.2)

omit [M ⊨ Axioms.ACVF] in
theorem baseContext_eq {C D : BaseContext M} (hκ : C.κ = D.κ) (hb : C.base = D.base) : C = D := by
  cases C; cases D; cases hκ; cases hb; rfl

omit [M ⊨ Axioms.ACVF] in
theorem range_cons_val {n : ℕ} (x : Fin n → VFType (M := M)) (y : Fin (0+1) → VFType (M := M)) :
    Set.range (fun j => ((Fin.cons (y 0) x : Fin (n+1) → VFType (M := M)) j).val) =
      Set.range (fun j => (x j).val) ∪ Set.range (fun j => (y j).val) := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    cases j using Fin.cases with
    | zero => exact Or.inr ⟨0, rfl⟩
    | succ i => exact Or.inl ⟨i, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i.succ, by simp⟩
    · have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      exact ⟨0, by simp⟩

namespace Setting

variable (S : Setting M) {n : ℕ}

theorem closureBaseSubstructure_congr (hc : CanonicalStructure.IsCanonical (M := M)) {B₁ B₂ : Base (M := M)}
    (h : closureBase B₁ = closureBase B₂) : closureBaseSubstructure hc B₁ = closureBaseSubstructure hc B₂ :=
  Substructure.ext fun z => by
    show z ∈ (closureBase B₁).real ↔ z ∈ (closureBase B₂).real
    rw [h]

theorem eq_of_C {S T : Setting M} (hC : S.C = T.C) (hΞ : S.Ξ = T.Ξ) (hγ : S.γ = T.γ) : S = T := by
  cases S; cases T; cases hC; cases hΞ; cases hγ; rfl

/-- **`S⟨x⟩⟨y⟩ = S⟨(y, x)⟩`** as settings. -/
theorem extendVF_cons (x : Fin n → VFType (M := M)) (y : Fin (0+1) → VFType (M := M)) :
    (S.extendVF x).extendVF y = S.extendVF (Fin.cons (y 0) x : Fin (n+1) → VFType (M := M)) := by
  have hB := closureBase_extend_extend S.base.real (Set.range fun j => (x j).val)
    (Set.range fun j => (y j).val) S.base.gamma ∅ ∅
  rw [← range_cons_val, Set.empty_union] at hB
  exact eq_of_C (baseContext_eq rfl (closureBaseSubstructure_congr S.hc hB))
    (congrArg Base.gamma hB) rfl

/-! ### Transport along an equality of settings -/

/-- Classes transported along an equality of settings. -/
def castClass {S T : Setting M} (h : S = T) {d : ℕ} (a : S.RVClasses d) : T.RVClasses d := h ▸ a

/-- `KRC` transported along an equality of settings. -/
def castKRC {S T : Setting M} (h : S = T) : S.KRC →+* T.KRC := by
  subst h; exact RingHom.id _

theorem castKRC_krcOf {S T : Setting M} (h : S = T) (d : ℕ) (a : S.RVClasses d) :
    castKRC h (S.krcOf d a) = T.krcOf d (castClass h a) := by
  subst h; rfl

theorem castKRC_injective {S T : Setting M} (h : S = T) : Function.Injective (castKRC h) := by
  subst h; exact fun _ _ e => e

theorem castClass_extend {S T : Setting M} (h : S = T) {D : BaseContext M} {k : ℕ}
    (W : PositiveRVVolumeObject (M := M) (D.base : Set M) k)
    (hS : (D.base : Set M) ⊆ S.codes) (hT : (D.base : Set M) ⊆ T.codes)
    (gS : VolumeObjectGamma (W.extend hS) S.base) (gT : VolumeObjectGamma (W.extend hT) T.base) :
    castClass h (S.rvClass ⟨W.extend hS, (HK.RVVolumeObject.Gamma.positive_iff _).mpr gS⟩) =
      T.rvClass ⟨W.extend hT, (HK.RVVolumeObject.Gamma.positive_iff _).mpr gT⟩ := by
  subst h; rfl

theorem rvClass_extend_extend (T : Setting M) {D D' : Set M} {k : ℕ}
    (W : PositiveRVVolumeObject (M := M) D k) (h1 : D ⊆ D') (h2 : D' ⊆ T.codes)
    (g1 : VolumeObjectGamma ((W.extend h1).extend h2) T.base)
    (g2 : VolumeObjectGamma (W.extend (h1.trans h2)) T.base) :
    T.rvClass ⟨(W.extend h1).extend h2, (HK.RVVolumeObject.Gamma.positive_iff _).mpr g1⟩ =
      T.rvClass ⟨W.extend (h1.trans h2), (HK.RVVolumeObject.Gamma.positive_iff _).mpr g2⟩ := rfl

/-! ### The value of a fibre -/

/-- **The value of the fibre at `y` is the value at `(y, x)`.** -/
theorem rowValue_fibreRep {k : ℕ} (F : S.Rep (n+1) k) (x : Fin (n+1) → VFType (M := M))
    (y : Fin (0+1) → VFType (M := M)) :
    castClass (S.extendVF_cons x y) ((S.extendVF x).rowValue (S.fibreRep F x) y) =
      S.rowValue F (Fin.cons (y 0) x) := by
  let S' := S.extendVF x
  let S1 := S'.extendVF y
  have h : S1 = S.extendVF (Fin.cons (y 0) x) := S.extendVF_cons x y
  let z : Fin (n+2) → VFType (M := M) := Fin.cons (y 0) x
  have hD := S.rowContext_subset x
  let e := selectedHeadFibreRowIso S.hc S.codeContext S'.codeContext F.family x hD y
  have hy := S'.rowContext_subset y
  have hreal : (S.rowBase z).real ⊆ S1.base.real := by
    rw [h]; exact S.rowBase_real_subset z
  have hgamma : (S.rowBase z).gamma ⊆ S1.base.gamma := by
    rw [h]; exact S.rowBase_gamma_subset z
  have hcc := head_fibre_row_context_contains S.codeContext S'.codeContext x hD y
  have gU : VolumeObjectGamma (((F.family.rowInContext z).extend hcc).extend hy) S1.base :=
    (((F.gamma.row S.hc z).extend hcc).extend hy).changeBase (GammaBaseDominated.of_subset hreal hgamma)
  have gV : VolumeObjectGamma ((((S.fibreRep F x).family).rowInContext y).extend hy) S1.base :=
    (((S.fibreRep F x).gamma.row S'.hc y).extend hy).changeBase
      (GammaBaseDominated.of_subset (S'.rowBase_real_subset y) (S'.rowBase_gamma_subset y))
  have hiso := gammaVolumeBlowupClass_iso S.hc S1.codeContext S1.base
    (U := ⟨_, gU⟩) (V := ⟨_, gV⟩) (e.extend hy)
    (gamma_volume_iso_of_label_identity S.hc (e.extend hy) gU rfl (fun _ => rfl))
  have h1 : S'.rowValue (S.fibreRep F x) y =
      S1.rvClass ⟨((F.family.rowInContext z).extend hcc).extend hy,
        (HK.RVVolumeObject.Gamma.positive_iff _).mpr gU⟩ := hiso.symm
  rw [h1]
  have hT : ((S'.rowContext y).base : Set M) ⊆ (S.extendVF (Fin.cons (y 0) x)).codes := by
    rw [← h]; exact hy
  have gT : VolumeObjectGamma (((F.family.rowInContext z).extend hcc).extend hT)
      (S.extendVF (Fin.cons (y 0) x)).base :=
    (((F.gamma.row S.hc z).extend hcc).extend hT).changeBase
      (GammaBaseDominated.of_subset (S.rowBase_real_subset z) (S.rowBase_gamma_subset z))
  have gT' : VolumeObjectGamma ((F.family.rowInContext z).extend (hcc.trans hT))
      (S.extendVF (Fin.cons (y 0) x)).base :=
    ((F.gamma.row S.hc z).extend (hcc.trans hT)).changeBase
      (GammaBaseDominated.of_subset (S.rowBase_real_subset z) (S.rowBase_gamma_subset z))
  exact (castClass_extend h ((F.family.rowInContext z).extend hcc) hy hT gU gT).trans
    (rvClass_extend_extend _ (F.family.rowInContext z) hcc hT gT gT')

theorem krcValue_fibreRep {k : ℕ} (F : S.Rep (n+1) k) (x : Fin (n+1) → VFType (M := M))
    (y : Fin (0+1) → VFType (M := M)) :
    castKRC (S.extendVF_cons x y) ((S.extendVF x).krcValue (S.fibreRep F x) y) =
      S.krcValue F (Fin.cons (y 0) x) := by
  rw [krcValue, krcValue, castKRC_krcOf, rowValue_fibreRep]

/-! ### Fibres and head integrals of representatives -/

namespace FRep

variable {S}

/-- The fibre at `x` of a representative, over `S⟨x⟩`. -/
def fibre (P : S.FRep (n+1)) (x : Fin (n+1) → VFType (M := M)) : (S.extendVF x).FRep 0 :=
  ⟨P.pos.map (fun F => ⟨F.1, S.fibreRep F.2 x⟩), P.neg.map (fun F => ⟨F.1, S.fibreRep F.2 x⟩)⟩

/-- The head integral of a representative. -/
def headIntegral (P : S.FRep (n+1)) : S.FRep n :=
  ⟨P.pos.map (fun F => ⟨F.1 + 1, S.headIntegral F.2⟩),
    P.neg.map (fun F => ⟨F.1 + 1, S.headIntegral F.2⟩)⟩

theorem value_fibre (P : S.FRep (n+1)) (x : Fin (n+1) → VFType (M := M))
    (y : Fin (0+1) → VFType (M := M)) :
    castKRC (S.extendVF_cons x y) ((P.fibre x).value y) = P.value (Fin.cons (y 0) x) := by
  simp only [value, fibre, listValue, List.map_map, Function.comp_def, map_sub, map_list_sum,
    krcValue_fibreRep]

theorem value_headIntegral (P : S.FRep (n+1)) (x : Fin (n+1) → VFType (M := M)) :
    P.headIntegral.value x = (P.fibre x).integral := by
  simp only [value, integral, headIntegral, fibre, listValue, listIntegral, List.map_map,
    Function.comp_def, krcValue_headIntegral]

theorem integral_headIntegral (P : S.FRep (n+1)) : P.headIntegral.integral = P.integral := by
  simp only [integral, headIntegral, listIntegral, List.map_map, Function.comp_def,
    integralKRC_headIntegral]

end FRep

/-! ### Fibres and head integrals of functions -/

namespace Fn

variable {S}

/-- **The fibre `f(-, x)`** of `f ∈ fn(VFⁿ⁺², KRC)`, a function on `VF` over `S⟨x⟩`. -/
def fibre (f : S.Fn (n+1)) (x : Fin (n+1) → VFType (M := M)) : (S.extendVF x).Fn 0 :=
  Quotient.map (fun P => P.fibre x) (fun P Q (h : ∀ z, P.value z = Q.value z) y =>
    castKRC_injective (S.extendVF_cons x y) (by
      rw [FRep.value_fibre, FRep.value_fibre]; exact h _)) f

theorem value_fibre (f : S.Fn (n+1)) (x : Fin (n+1) → VFType (M := M))
    (y : Fin (0+1) → VFType (M := M)) :
    castKRC (S.extendVF_cons x y) ((f.fibre x).value y) = f.value (Fin.cons (y 0) x) := by
  induction f using Quotient.inductionOn with
  | h P => exact FRep.value_fibre P x y

/-- **The head integral** `pr(f) : x ↦ ∫ f(-, x)` of `f ∈ fn(VFⁿ⁺², KRC)`. Well defined
by Lemma A over each `S⟨x⟩`. -/
def headIntegral (f : S.Fn (n+1)) : S.Fn n :=
  Quotient.map FRep.headIntegral (fun P Q (h : ∀ z, P.value z = Q.value z) x => by
    rw [FRep.value_headIntegral, FRep.value_headIntegral]
    refine (S.extendVF x).lemmaA_general _ _ (fun y _ => ?_)
    apply castKRC_injective (S.extendVF_cons x y)
    rw [FRep.value_fibre, FRep.value_fibre]
    exact h _) f

/-- **Fubini, pointwise**: `pr(f)(x) = ∫_{VF} f(-, x) ∈ KRC_x`. -/
theorem value_headIntegral (f : S.Fn (n+1)) (x : Fin (n+1) → VFType (M := M)) :
    (headIntegral f).value x = (f.fibre x).integral := by
  induction f using Quotient.inductionOn with
  | h P => exact FRep.value_headIntegral P x

/-- **Fubini**: `∫ pr(f) = ∫ f`. -/
theorem integral_headIntegral (f : S.Fn (n+1)) : (headIntegral f).integral = f.integral := by
  induction f using Quotient.inductionOn with
  | h P => exact FRep.integral_headIntegral P

set_option maxHeartbeats 400000 in
theorem fibre_add (f g : S.Fn (n+1)) (x : Fin (n+1) → VFType (M := M)) :
    (f + g).fibre x = f.fibre x + g.fibre x := by
  induction f using Quotient.inductionOn with
  | h P => induction g using Quotient.inductionOn with
    | h Q =>
      apply Fn.ext
      intro y
      apply castKRC_injective (S.extendVF_cons x y)
      show castKRC _ (((P + Q).fibre x).value y) = castKRC _ (((P.fibre x) + (Q.fibre x)).value y)
      rw [FRep.value_fibre, FRep.value_add, FRep.value_add, map_add, FRep.value_fibre,
        FRep.value_fibre]

theorem fibre_zero (x : Fin (n+1) → VFType (M := M)) : (0 : S.Fn (n+1)).fibre x = 0 := by
  apply Fn.ext
  intro y
  apply castKRC_injective (S.extendVF_cons x y)
  rw [value_fibre, Fn.value_zero, Fn.value_zero, map_zero]

theorem headIntegral_add (f g : S.Fn (n+1)) :
    headIntegral (f + g) = headIntegral f + headIntegral g := by
  apply Fn.ext
  intro x
  rw [Fn.value_add, value_headIntegral, value_headIntegral, value_headIntegral, fibre_add,
    Fn.integral_add]

/-- The head integral as an additive map. -/
def headIntegralHom : S.Fn (n+1) →+ S.Fn n where
  toFun := headIntegral
  map_zero' := by
    apply Fn.ext
    intro x
    rw [value_headIntegral, Fn.value_zero, fibre_zero]
    exact FRep.integral_zero
  map_add' := headIntegral_add

end Fn

end Setting

end FourierSection2
