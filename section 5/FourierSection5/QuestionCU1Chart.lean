import FourierSection5.QuestionCU1Control
import «section 7».Lemma714Cover

/-!
# Chart presentations of fibres

A fibre has a bounded RV chart over the parameter setting. The chart can be
presented at that parameter by a schema over the original setting.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section7.Lemma714Schema DiamondIntegral.Section7.LiftClasses

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "VGroup" => ModelValueGroup M

/-- Definability over the parameter setting descends to the original base
together with the coordinates of the parameter. -/
theorem u1_promotable_ext0 (S : Setting M) {l : ℕ} (a : Fin l → VF M) :
    Promotable (BT S.C.base) (BT (ext0 S a).C.base) (vfValues a) := by
  intro n sn D hD
  obtain ⟨hD, hsort⟩ := (DiamondIntegral.Section7.RealBase.real_base_iff S.hc).mp hD
  exact (DiamondIntegral.Section7.RealBase.real_base_iff S.hc).mpr
    ⟨definable_finite_index_parameter_descent D hD (ext0_definable S a), hsort⟩

private abbrev liftedChart (T : Setting M) {k : ℕ}
    (C : DiamondIntegral.Section7.BoundedClasses.Obj (BT T.C.base) k) :
    VFObject (M := M) (T.C.base : Set M) k :=
  DiamondIntegral.Section7.Theorem726.liftOf VGroup T.C.model00 T.hc T.C.uncountable
    T.C.saturated modelValued_compatible T.C.base T.C.small T.nontrivialGamma C

private theorem liftedChart_iso (T : Setting M) {k : ℕ}
    {C D : DiamondIntegral.Section7.BoundedClasses.Obj (BT T.C.base) k}
    (h : Iso C.toChart D.toChart) : Isomorphic VGroup (liftedChart T C) (liftedChart T D) := by
  have hRV := dbObj_iso T.hc T.C.model00 T.C.uncountable T.C.saturated T.C.base
    T.C.small T.nontrivialGamma h
  obtain ⟨e⟩ := hRV
  obtain ⟨f, -⟩ := DiamondIntegral.Section6.DiamondLiftHomomorphism.lemma_6_33_diamond
    T.C.model00 T.hc lin T.C.uncountable T.C.saturated modelValued_compatible
    T.C.base T.fieldBase T.C.small T.nontrivialGamma T.fieldBase_nontrivial e
    (dbObj T.hc T.C.model00 T.C.uncountable T.C.saturated T.C.base T.C.small T.nontrivialGamma C).2
    (dbObj T.hc T.C.model00 T.C.uncountable T.C.saturated T.C.base T.C.small T.nontrivialGamma D).2
    (measuredRVLift_properInvariant (G := VGroup) T.C.model00 T.hc T.C.uncountable T.C.saturated
      modelValued_compatible _ (dbObj T.hc T.C.model00 T.C.uncountable T.C.saturated
        T.C.base T.C.small T.nontrivialGamma C).2)
    (measuredRVLift_properInvariant (G := VGroup) T.C.model00 T.hc T.C.uncountable T.C.saturated
      modelValued_compatible _ (dbObj T.hc T.C.model00 T.C.uncountable T.C.saturated
        T.C.base T.C.small T.nontrivialGamma D).2)
  exact ⟨f⟩

/-- At each parameter, a chart schema over the original base has a valid
row whose lift is isomorphic to the given fibre. -/
theorem exists_chart_schema_iso_at (S : Setting M) {l k : ℕ}
    {W : Set (Fin l → VF M)} (F : ObjFam S W k) (a : W) :
    ∃ (C : ChartSchema (BT S.C.base) (vfs l) k) (ha : C.Valid (vfValues a.val)),
      Isomorphic VGroup (F.obj a) (rowLift S C a.val ha) := by
  let T := ext0 S a.val
  obtain ⟨D, hD⟩ := DiamondIntegral.Section7.Theorem726.exists_chart_lift VGroup T.C.model00 T.hc
    T.C.uncountable T.C.saturated modelValued_compatible T.C.base T.C.small T.nontrivialGamma
    T.fieldBase T.fieldBase_nontrivial (F.obj a)
  have hsort : ∀ i, sortEval (vfs l i) (vfValues a.val i) := fun i => (a.val i).property
  have hProm : Promotable (BT S.C.base) (BT T.C.base) (vfValues a.val) :=
    u1_promotable_ext0 S a.val
  have hReal := small_baseAt_real S.C.uncountable S.C.small a.val
  have hGamma := small_baseAt_gamma (M := M) S.C.uncountable (S.C.base : Set M) (vfValues a.val)
  let C := promoteObj hsort hProm S.C.uncountable.le S.C.saturated hReal hGamma D
  have ha : C.Valid (vfValues a.val) :=
    promoteObj_valid hsort hProm S.C.uncountable.le S.C.saturated hReal hGamma D
  have hIso := promoteChart_iso (B := BT S.C.base) (z := vfValues a.val)
    (C := BT T.C.base) (adjoinPt_subset_ext0 S a.val) (Set.Subset.rfl)
    hsort hProm D.toChart _ ha
  exact ⟨C, ha, (DiamondGroupoid.isomorphic_equivalence (G := VGroup) T.C.model00 T.hc
    T.C.uncountable.le T.C.saturated T.C.small modelValued_compatible).trans hD
      (liftedChart_iso T hIso)⟩


/-- A family of objects on a definable parameter domain. -/
structure U1DefinableObjectFamily (S : Setting M) (l k : ℕ) where
  domain : Set (Fin l → VF M)
  definable : (S.C.base : Set M).Definable LRV (vfValues '' domain)
  family : ObjFam S domain k

variable (S : Setting M) {l k : ℕ}

local notation "Point" => Fin l → VF M
private abbrev ObjAt (k : ℕ) (a : Point) := VFObject (M := M) ((ext0 S a).C.base : Set M) k

/-- An object over a parameter setting has a presentation over a definable
set containing that parameter. -/
def U1ObjectPromotion : Prop :=
  ∀ (a : Point) (X : ObjAt S k a),
    ∃ (D : U1DefinableObjectFamily S l k) (h : a ∈ D.domain), D.family.obj ⟨a, h⟩ = X

/-- A measured step between two family fibres extends to a definable
parameter locus where the corresponding fibres are isomorphic. -/
def U1StepPromotion : Prop :=
  ∀ (a : Point) (D E : U1DefinableObjectFamily S l k)
    (ha : a ∈ D.domain) (hb : a ∈ E.domain)
    (f : Map (D.family.obj ⟨a, ha⟩).carrier (E.family.obj ⟨a, hb⟩).carrier),
    IsStep VGroup (D.family.obj ⟨a, ha⟩) (E.family.obj ⟨a, hb⟩) f →
    ∃ U : Set Point, (S.C.base : Set M).Definable LRV (vfValues '' U) ∧ a ∈ U ∧
      ∀ (b : Point), b ∈ U → ∀ (hd : b ∈ D.domain) (he : b ∈ E.domain),
        Isomorphic VGroup (D.family.obj ⟨b, hd⟩) (E.family.obj ⟨b, he⟩)

/-- The lifts of the valid rows of a chart schema form a definable family. -/
def U1ChartLiftFamilies : Prop :=
  ∀ C : ChartSchema (BT S.C.base) (vfs l) k,
    ∃ D : U1DefinableObjectFamily S l k,
      (∀ (a : Point), C.Valid (vfValues a) → a ∈ D.domain) ∧
      ∀ a : D.domain, ∃ ha : C.Valid (vfValues a.val),
        D.family.obj a = rowLift S C a.val ha

omit [M ⊨ Axioms.ACVF] in
private theorem vfImage_inter (U V : Set Point) :
    vfValues '' (U ∩ V) = vfValues '' U ∩ vfValues '' V :=
  Set.image_inter vfValues_injective

private theorem identity_isStep {a : Point} (X : ObjAt S k a) :
    IsStep VGroup X X (Map.id X.carrier) := by
  let T := ext0 S a
  let f := Morphism.id (G := VGroup) X
  refine ⟨identity_properHomeomorphism (G := VGroup) T.C.model00 T.hc lin
    T.C.uncountable T.C.saturated modelValued_compatible T.C.small T.nontrivialGamma X.proper,
    ?_, ⟨f.bad, f.bad_subset, f.bad_small, f.measure⟩⟩
  rcases Nat.eq_zero_or_pos k with hz | hk
  · exact Or.inl hz
  · exact Or.inr ⟨⟨0, hk⟩, fun _ _ _ => rfl⟩

private theorem exists_isStep_of_eq {a : Point}
    {A B X Y : ObjAt S k a} (hX : A = X) (hY : B = Y)
    (f : Map X.carrier Y.carrier) (hf : IsStep VGroup X Y f) :
    ∃ g : Map A.carrier B.carrier, IsStep VGroup A B g := by
  subst X
  subst Y
  exact ⟨f, hf⟩

/-- Specializing each step of a measured factorization on a definable
parameter locus specializes the entire chain on their intersection. -/
theorem u1_local_iso_of_factorization
    (hObject : U1ObjectPromotion (l := l) (k := k) S)
    (hStep : U1StepPromotion (l := l) (k := k) S)
    {a : Point} {X Y : ObjAt S k a} {f : Map X.carrier Y.carrier}
    (h : ObjectFactorization VGroup X Y f)
    (D E : U1DefinableObjectFamily S l k) (ha : a ∈ D.domain) (hb : a ∈ E.domain)
    (hX : D.family.obj ⟨a, ha⟩ = X) (hY : E.family.obj ⟨a, hb⟩ = Y) :
    ∃ U : Set Point, (S.C.base : Set M).Definable LRV (vfValues '' U) ∧ a ∈ U ∧
      ∀ (b : Point), b ∈ U → ∀ (hd : b ∈ D.domain) (he : b ∈ E.domain),
        Isomorphic VGroup (D.family.obj ⟨b, hd⟩) (E.family.obj ⟨b, he⟩) := by
  induction h generalizing D E with
  | id X =>
    obtain ⟨f, hf⟩ := exists_isStep_of_eq S hX hY _ (identity_isStep S X)
    exact hStep a D E ha hb f hf
  | step hf =>
    obtain ⟨f, hf⟩ := exists_isStep_of_eq S hX hY _ hf
    exact hStep a D E ha hb f hf
  | @comp A B C f g hAB hBC ihAB ihBC =>
    obtain ⟨I, hi, hI⟩ := hObject a B
    obtain ⟨U, hU, haU, hUI⟩ := ihAB D I ha hi hX hI
    obtain ⟨V, hV, haV, hIE⟩ := ihBC I E hi hb hI hY
    refine ⟨(U ∩ V) ∩ I.domain, ?_, ⟨⟨haU, haV⟩, hi⟩, ?_⟩
    · rw [vfImage_inter, vfImage_inter]
      exact (hU.inter hV).inter I.definable
    · intro b hb hd he
      let T := ext0 S b
      obtain ⟨f⟩ := hUI b hb.1.1 hd hb.2
      obtain ⟨g⟩ := hIE b hb.1.2 hb.2 he
      exact DiamondGroupoid.Morphism.comp_nonempty T.C.model00 T.hc T.C.saturated T.C.small f g

/-- Presentations of the intermediate objects and of the measured steps,
together with the family of chart lifts, give local chart presentations. -/
theorem localChartPresentation_iso_of_promotion
    (hObject : U1ObjectPromotion (l := l) (k := k) S)
    (hStep : U1StepPromotion (l := l) (k := k) S)
    (hLift : U1ChartLiftFamilies (l := l) (k := k) S)
    {W : Set Point} (hW : (S.C.base : Set M).Definable LRV (vfValues '' W)) (F : ObjFam S W k) :
    LocalChartPresentation (fun _ X Y => Isomorphic VGroup X Y) F := by
  intro a
  obtain ⟨C, hC, ⟨f⟩⟩ := exists_chart_schema_iso_at S F a
  obtain ⟨D, hdom, hD⟩ := hLift C
  let E : U1DefinableObjectFamily S l k := ⟨W, hW, F⟩
  have ha := hdom a.val hC
  obtain ⟨_, he⟩ := hD ⟨a.val, ha⟩
  obtain ⟨U, hU, haU, hIso⟩ :=
    u1_local_iso_of_factorization S hObject hStep f.chain E D a.property ha rfl he
  refine ⟨U ∩ D.domain, C, ?_, ⟨haU, ha⟩, fun b hb => ?_⟩
  · rw [vfImage_inter]
    exact hU.inter D.definable
  · obtain ⟨hvalid, he⟩ := hD ⟨b.val, hb.2⟩
    exact ⟨hvalid, he ▸ hIso b.val hb.1 b.property hb.2⟩

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.u1_promotable_ext0
#print axioms FourierSection5.Bdd.exists_chart_schema_iso_at
#print axioms FourierSection5.Bdd.u1_local_iso_of_factorization
#print axioms FourierSection5.Bdd.localChartPresentation_iso_of_promotion
