import FourierSection5.QuestionCU1StepProof
import FourierSection5.QuestionCFourierUniform
import «section 6».RawParameterRelations

/-!
# Section 5 over `KRC^⋄`: definable loci for geometric relations

The relations of the bounded Grothendieck ring specialize on definable
parameter loci. Isomorphisms specialize by measured factorization, and
scissor decompositions specialize by comparing the raw carrier and form
rows of the three families.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd.PropertyFProof

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

abbrev Base (S : Setting M) : Set M := S.C.base
abbrev Pt (M : Type) [LRV.Structure M] (l : ℕ) := Fin l → VF M

/-- The predicate holds on a definable set containing the given parameter. -/
def OnLocus (S : Setting M) {l : ℕ} (a : Pt M l)
    (P : Pt M l → Prop) : Prop :=
  ∃ V : Set (Pt M l), (Base S).Definable LRV (vfValues '' V) ∧
    a ∈ V ∧ ∀ b ∈ V, P b

variable {S : Setting M} {l k d : ℕ}

omit [M ⊨ Axioms.ACVF] in
theorem univ_definable (A : Set M) (l : ℕ) :
    A.Definable LRV (vfValues '' (Set.univ : Set (Pt M l))) := by
  convert SpecialTransformations.Section8.vfRawUniverse_definable A l using 1
  ext z
  exact ⟨fun ⟨x, _, hx⟩ i => hx ▸ (x i).property,
    fun hz => ⟨fun i => ⟨z i, hz i⟩, Set.mem_univ _, rfl⟩⟩

theorem OnLocus.univ {a : Pt M l} {P : Pt M l → Prop} (h : ∀ b, P b) :
    OnLocus S a P :=
  ⟨Set.univ, univ_definable (Base S) l, Set.mem_univ _, fun b _ => h b⟩

theorem OnLocus.mono {a : Pt M l} {P Q : Pt M l → Prop}
    (hP : OnLocus S a P) (h : ∀ b, P b → Q b) : OnLocus S a Q := by
  obtain ⟨V, hVD, ha, hV⟩ := hP
  exact ⟨V, hVD, ha, fun b hb => h b (hV b hb)⟩

theorem OnLocus.inter {a : Pt M l} {P Q : Pt M l → Prop}
    (hP : OnLocus S a P) (hQ : OnLocus S a Q) :
    OnLocus S a (fun b => P b ∧ Q b) := by
  obtain ⟨V, hVD, ha, hV⟩ := hP
  obtain ⟨W, hWD, ha', hW⟩ := hQ
  refine ⟨V ∩ W, ?_, ⟨ha, ha'⟩, fun b hb => ⟨hV b hb.1, hW b hb.2⟩⟩
  rw [Set.image_inter vfValues_injective]
  exact hVD.inter hWD

private def dropParams (S : Setting M) (l k : ℕ) :
    Bounded.PullMap (Base S) (l + k) k where
  θ w := w ∘ Fin.natAdd l
  codes w := w ∘ Fin.natAdd l
  codes_def _ := Set.DefinableFun.proj LRV
  codes_eq _ := rfl

private def constGObj (S : Setting M) (l : ℕ) {k : ℕ}
    (A : VFObject (M := M) (Base S) k) : Bounded.GObj (Base S) (l + k) :=
  ⟨A.labels, (dropParams S l k).pullSet A.carrier,
    A.form.comp ((dropParams S l k).pullLift A.carrier)⟩

omit [M ⊨ Axioms.ACVF] in
private theorem drop_append (b : Pt M l) (y : Pt M k) :
    Fin.append b y ∘ Fin.natAdd l = y :=
  funext fun i => Fin.append_right b y i

private theorem constGObj_carrier (S : Setting M) (l : ℕ) {k : ℕ}
    (A : VFObject (M := M) (Base S) k) (b : Pt M l) :
    (Bounded.fibreSet (constGObj S l A).carrier b).carrier = A.carrier.carrier := by
  refine Set.ext fun (p : Mixed M k A.labels) => ?_
  change (Fin.append b p.1 ∘ Fin.natAdd l, p.2) ∈ A.carrier.carrier ↔
    p ∈ A.carrier.carrier
  rw [drop_append]

private theorem constGObj_form (S : Setting M) (l : ℕ) {k : ℕ}
    (A : VFObject (M := M) (Base S) k) (b : Pt M l) (p : Mixed M k A.labels)
    (hp : p ∈ (Bounded.fibreSet (constGObj S l A).carrier b).carrier)
    (hA : p ∈ A.carrier.carrier) :
    gammaMapValue ((constGObj S l A).fibreForm b) ⟨p, hp⟩ =
      gammaMapValue A.form ⟨p, hA⟩ := by
  apply congrArg (gammaMapValue A.form)
  apply Subtype.ext
  change (Fin.append b p.1 ∘ Fin.natAdd l, p.2) = p
  exact Prod.ext (drop_append b p.1) rfl

/-- The family obtained by ignoring the parameter coordinates. -/
def constFamily (S : Setting M) (l : ℕ) {k : ℕ}
    (A : VFObject (M := M) (Base S) k) : U1DefinableObjectFamily S l k where
  domain := Set.univ
  definable := univ_definable (Base S) l
  family := ⟨constGObj S l A, fun b => by
    let B := Bounded.extObj (Bounded.subset_adjoinPt (Base S) b.val) A
    have hC := constGObj_carrier S l A b.val
    refine ⟨hC.symm ▸ B.proper, fun t => ?_, fun y => ?_⟩
    · obtain ⟨α, hα, hcov⟩ := B.formCovariant t
      exact ⟨α, hα, fun y z hy hz hyz =>
        (constGObj_form S l A b.val (y, t) hy (hC ▸ hy)).trans
          ((hcov y z (hC ▸ hy) (hC ▸ hz) hyz).trans
            (constGObj_form S l A b.val (z, t) hz (hC ▸ hz)).symm)⟩
    · change {t | (y, t) ∈ (Bounded.fibreSet (constGObj S l A).carrier b.val).carrier}.Finite
      rw [hC]
      exact B.finiteRV y⟩

theorem constFamily_obj (S : Setting M) (l : ℕ) {k : ℕ}
    (A : VFObject (M := M) (Base S) k)
    (a : (constFamily S l A).domain) :
    (constFamily S l A).family.obj a =
      Bounded.extObj (base_subset_ext0 S a.val) A := by
  refine Bounded.obj_ext rfl (fun p => ?_) (fun p hp hA => ?_)
  · change p ∈ (Bounded.fibreSet (constGObj S l A).carrier a.val).carrier ↔ p ∈ A.carrier.carrier
    rw [constGObj_carrier]
  · exact constGObj_form S l A a.val p hp hA

private def restrictFamily {V W : Set (Pt M l)} (F : ObjFam S W k) (h : V ⊆ W) :
    ObjFam S V k :=
  ⟨F.X, fun b => F.ok ⟨b.val, h b.property⟩⟩

/-- The product of the families on their common domain. -/
def productFamily (D : U1DefinableObjectFamily S l k) (E : U1DefinableObjectFamily S l d) :
    U1DefinableObjectFamily S l (k + d) where
  domain := D.domain ∩ E.domain
  definable := by
    rw [Set.image_inter vfValues_injective]
    exact D.definable.inter E.definable
  family := (restrictFamily D.family Set.inter_subset_left).product
    (restrictFamily E.family Set.inter_subset_right)

theorem productFamily_obj (D : U1DefinableObjectFamily S l k)
    (E : U1DefinableObjectFamily S l d) (a : (productFamily D E).domain) :
    (productFamily D E).family.obj a =
      VFObject.product S.hc (D.family.obj ⟨a.val, a.property.1⟩)
        (E.family.obj ⟨a.val, a.property.2⟩) :=
  ObjFam.product_over (restrictFamily D.family Set.inter_subset_left)
    (restrictFamily E.family Set.inter_subset_right) a (ext0 S a.val) Set.Subset.rfl

/-- An isomorphism between two fibres specializes on a definable locus. -/
theorem iso_on_locus (D E : U1DefinableObjectFamily S l k) (a : Pt M l)
    (ha : a ∈ D.domain) (he : a ∈ E.domain)
    (h : Isomorphic (ModelValueGroup M) (D.family.obj ⟨a, ha⟩) (E.family.obj ⟨a, he⟩)) :
    OnLocus S a (fun b =>
      ∃ hb : b ∈ D.domain, ∃ hc : b ∈ E.domain,
        Isomorphic (ModelValueGroup M) (D.family.obj ⟨b, hb⟩) (E.family.obj ⟨b, hc⟩)) := by
  have hObject : U1ObjectPromotion (l := l) (k := k) S := by
    intro b X
    obtain ⟨W, F, hb, hW, hX⟩ := exists_proper_gobj_presentation S b X
    exact ⟨⟨W, hW, F⟩, hb, hX⟩
  obtain ⟨f⟩ := h
  obtain ⟨V, hV, haV, hIso⟩ :=
    u1_local_iso_of_factorization S hObject (u1_stepPromotion S) f.chain D E ha he rfl rfl
  refine ⟨(V ∩ D.domain) ∩ E.domain, ?_, ⟨⟨haV, ha⟩, he⟩, fun b hb =>
    ⟨hb.1.2, hb.2, hIso b hb.1.1 hb.1.2 hb.2⟩⟩
  rw [Set.image_inter vfValues_injective, Set.image_inter vfValues_injective]
  exact (hV.inter D.definable).inter E.definable

theorem eq_iso_on_locus (D E : U1DefinableObjectFamily S l k) (a : Pt M l)
    (ha : a ∈ D.domain) (he : a ∈ E.domain)
    (h : D.family.obj ⟨a, ha⟩ = E.family.obj ⟨a, he⟩) :
    OnLocus S a (fun b =>
      ∃ hb : b ∈ D.domain, ∃ hc : b ∈ E.domain,
        Isomorphic (ModelValueGroup M) (D.family.obj ⟨b, hb⟩) (E.family.obj ⟨b, hc⟩)) :=
  iso_on_locus D E a ha he (h ▸ (⟨Morphism.id _⟩ :
    Isomorphic (ModelValueGroup M) (D.family.obj ⟨a, ha⟩) (D.family.obj ⟨a, ha⟩)))

section Scissor

open U1Step

variable {T : Set M} {r : ℕ}
local notation "P" => rawMixedSpace (M := M) k r
local notation "Q" => rawGammaPresentation (M := M)

private abbrev RawRows (M : Type) [LRV.Structure M] (k r : ℕ) :=
  Set (Fin k ⊕ Fin r → M) × Set ((Fin k ⊕ Fin r) ⊕ Fin 1 → M)

private def rawRows (A : VFObject (M := M) T k) : RawRows M k A.labels :=
  ((rawMixedSpace k A.labels).preimage A.carrier.carrier,
    (rawMixedSpace k A.labels).relation Q A.form.graph)

private theorem rawRows_fibre {W : Set (Pt M l)} (F : ObjFam S W k) (b : W) :
    rawRows (F.obj b) =
      (row (carrierFamily F.X.carrier) (vfValues b.val),
        row (formFamily F.X) (vfValues b.val)) :=
  Prod.ext (carrierFamily_at F.X.carrier b.val).symm
    (formFamily_fibre_ext0 S F.X b.val (F.ok b)).symm

private theorem rawRows_heq {A B : VFObject (M := M) T k} (h : A = B) :
    HEq (rawRows A) (rawRows B) := by
  cases h
  rfl

omit [M ⊨ Axioms.ACVF] in
private theorem rawCarrier_sdiff (C D : Set (Mixed M k r)) :
    (P).preimage (C \ D) = (P).preimage C \ (P).preimage D := by
  ext z
  constructor
  · rintro ⟨hz, hC, hD⟩
    exact ⟨⟨hz, hC⟩, fun ⟨_, hd⟩ => hD hd⟩
  · rintro ⟨⟨hz, hC⟩, hD⟩
    exact ⟨hz, hC, fun hd => hD ⟨hz, hd⟩⟩

private theorem restrict_form_subset {C D : DefSet P T}
    (f : Map C (DefSet.univ Q T)) (h : D.carrier ⊆ C.carrier) :
    (P).relation Q (f.restrict h).graph ⊆ (P).relation Q f.graph := by
  rintro z ⟨hz, hγ, p, hp, hf⟩
  exact ⟨hz, hγ, ⟨p.val, h p.property⟩, hp, hf⟩

private theorem form_eq_of_raw_subset {C D : DefSet P T}
    (f : Map C (DefSet.univ Q T)) (g : Map D (DefSet.univ Q T))
    (h : (P).relation Q f.graph ⊆ (P).relation Q g.graph)
    (p : Mixed M k r) (hp : p ∈ C.carrier) (hq : p ∈ D.carrier) :
    gammaMapValue f ⟨p, hp⟩ = gammaMapValue g ⟨p, hq⟩ := by
  let x : (P).domain := ⟨mixedValues p, mixedValues_mem_domain p⟩
  have hx : (P).decode x = p := decode_mixedValues p
  obtain ⟨z, hz⟩ := (Q).onto (gammaMapValue f ⟨p, hp⟩)
  have hf : Sum.elim x.val z.val ∈ (P).relation Q f.graph := by
    rw [(P).relation_decode, hx]
    exact ⟨⟨p, hp⟩, rfl, hz.symm⟩
  have hg := ((P).relation_decode Q g.graph x z).mp (h hf)
  rw [hx] at hg
  exact hz.symm.trans ((g.graph_apply ⟨p, hq⟩ _).mp hg).symm

omit [M ⊨ Axioms.ACVF] in
private theorem rawCarrier_mem (C : Set (Mixed M k r)) (p : Mixed M k r) :
    mixedValues p ∈ (P).preimage C ↔ p ∈ C := by
  have h := (P).preimage_decode C ⟨mixedValues p, mixedValues_mem_domain p⟩
  simpa only [decode_mixedValues] using h

/-- The three fibres of a scissor relation satisfy the same class identity on a
definable locus. Carrier inclusion and difference specify the two pieces,
and inclusion of the two form graphs identifies their restricted forms. -/
theorem scissor_on_locus
    (A B U : U1DefinableObjectFamily S l k) (a : Pt M l)
    (ha : a ∈ A.domain) (hb : a ∈ B.domain) (hu : a ∈ U.domain)
    (Z : VFObject (M := M) (Base (ext0 S a)) k)
    (X : DefSet (rawMixedSpace (M := M) k Z.labels) (Base (ext0 S a)))
    (hX : X.carrier ⊆ Z.carrier.carrier)
    (hP : ProperInvariant (Base (ext0 S a)) X.carrier)
    (hA : A.family.obj ⟨a, ha⟩ = restrictObject Z X hX hP)
    (hB : B.family.obj ⟨a, hb⟩ = complObject Z X hP)
    (hU : U.family.obj ⟨a, hu⟩ = Z) :
    OnLocus S a (fun b =>
      ∃ h₁ : b ∈ A.domain, ∃ h₂ : b ∈ B.domain, ∃ h₃ : b ∈ U.domain,
        classKR (ext0 S b) (A.family.obj ⟨b, h₁⟩) +
          classKR (ext0 S b) (B.family.obj ⟨b, h₂⟩) =
        classKR (ext0 S b) (U.family.obj ⟨b, h₃⟩)) := by
  obtain ⟨WA, hWA, ⟨⟨rA, CA, FA⟩, okA⟩⟩ := A
  obtain ⟨WB, hWB, ⟨⟨rB, CB, FB⟩, okB⟩⟩ := B
  obtain ⟨WU, hWU, ⟨⟨rU, CU, FU⟩, okU⟩⟩ := U
  have eA : rA = Z.labels := congrArg VFObject.labels hA
  have eB : rB = Z.labels := congrArg VFObject.labels hB
  have eU : rU = Z.labels := congrArg VFObject.labels hU
  subst rA rB rU
  let A : ObjFam S WA k := ⟨⟨Z.labels, CA, FA⟩, okA⟩
  let B : ObjFam S WB k := ⟨⟨Z.labels, CB, FB⟩, okB⟩
  let U : ObjFam S WU k := ⟨⟨Z.labels, CU, FU⟩, okU⟩
  let cA := carrierFamily A.X.carrier
  let cB := carrierFamily B.X.carrier
  let cU := carrierFamily U.X.carrier
  let fA := formFamily A.X
  let fB := formFamily B.X
  let fU := formFamily U.X
  let V := (rawRowSubsetParameterLocus cA cU ∩ rawRowEqualParameterLocus cB (cU \ cA)) ∩
    (rawRowSubsetParameterLocus fA fU ∩ rawRowSubsetParameterLocus fB fU)
  have hV : (Base S).Definable LRV V :=
    ((rawRowSubsetParameterLocus_definable _ _ (carrierFamily_definable _)
      (carrierFamily_definable _)).inter
      (rawRowEqualParameterLocus_definable _ _ (carrierFamily_definable _)
        ((carrierFamily_definable _).sdiff (carrierFamily_definable _)))).inter
    ((rawRowSubsetParameterLocus_definable fA fU (formFamily_definable A.X) (formFamily_definable U.X)).inter
      (rawRowSubsetParameterLocus_definable fB fU (formFamily_definable B.X) (formFamily_definable U.X)))
  have checks (b : Pt M l) : vfValues b ∈ V ↔
      (row cA (vfValues b) ⊆ row cU (vfValues b) ∧
        row cB (vfValues b) = row cU (vfValues b) \ row cA (vfValues b)) ∧
      (row fA (vfValues b) ⊆ row fU (vfValues b) ∧ row fB (vfValues b) ⊆ row fU (vfValues b)) :=
    and_congr (and_congr (rawRowSubsetParameterLocus_at _ _ _) (rawRowEqualParameterLocus_at _ _ _))
      (and_congr (rawRowSubsetParameterLocus_at _ _ _) (rawRowSubsetParameterLocus_at _ _ _))
  refine ⟨(vfValues ⁻¹' V ∩ (WA ∩ WB)) ∩ WU, ?_, ⟨⟨?_, ha, hb⟩, hu⟩, ?_⟩
  · rw [Set.image_inter vfValues_injective, Set.image_inter vfValues_injective,
      Set.image_inter vfValues_injective, Set.image_preimage_eq_inter_range, ← Set.image_univ]
    exact ((hV.inter (univ_definable (Base S) l)).inter (hWA.inter hWB)).inter hWU
  · have hRa : (row cA (vfValues a), row fA (vfValues a)) = rawRows (restrictObject Z X hX hP) :=
      (rawRows_fibre A ⟨a, ha⟩).symm.trans (eq_of_heq (rawRows_heq hA))
    have hRb : (row cB (vfValues a), row fB (vfValues a)) = rawRows (complObject Z X hP) :=
      (rawRows_fibre B ⟨a, hb⟩).symm.trans (eq_of_heq (rawRows_heq hB))
    have hRu : (row cU (vfValues a), row fU (vfValues a)) = rawRows Z :=
      (rawRows_fibre U ⟨a, hu⟩).symm.trans (eq_of_heq (rawRows_heq hU))
    apply (checks a).mpr
    rw [show row cA (vfValues a) = _ from congrArg Prod.fst hRa,
      show row cB (vfValues a) = _ from congrArg Prod.fst hRb,
      show row cU (vfValues a) = _ from congrArg Prod.fst hRu,
      show row fA (vfValues a) = _ from congrArg Prod.snd hRa,
      show row fB (vfValues a) = _ from congrArg Prod.snd hRb,
      show row fU (vfValues a) = _ from congrArg Prod.snd hRu]
    exact ⟨⟨fun z ⟨hz, hx⟩ => ⟨hz, hX hx⟩, rawCarrier_sdiff _ _⟩,
      restrict_form_subset Z.form hX,
      restrict_form_subset (D := Z.carrier.sdiff X) Z.form (fun _ h => h.1)⟩
  · rintro b ⟨⟨hVb, hba, hbb⟩, hbu⟩
    refine ⟨hba, hbb, hbu, ?_⟩
    let T := ext0 S b
    let Y₁ := A.obj ⟨b, hba⟩
    let Y₂ := B.obj ⟨b, hbb⟩
    let Y := U.obj ⟨b, hbu⟩
    have hRa := rawRows_fibre A ⟨b, hba⟩
    have hRb := rawRows_fibre B ⟨b, hbb⟩
    have hRu := rawRows_fibre U ⟨b, hbu⟩
    have h := (checks b).mp hVb
    rw [← show _ = row cA (vfValues b) from congrArg Prod.fst hRa,
      ← show _ = row cB (vfValues b) from congrArg Prod.fst hRb,
      ← show _ = row cU (vfValues b) from congrArg Prod.fst hRu,
      ← show _ = row fA (vfValues b) from congrArg Prod.snd hRa,
      ← show _ = row fB (vfValues b) from congrArg Prod.snd hRb,
      ← show _ = row fU (vfValues b) from congrArg Prod.snd hRu] at h
    have hs : Y₁.carrier.carrier ⊆ Y.carrier.carrier := fun p hp =>
      (rawCarrier_mem _ p).mp (h.1.1 ((rawCarrier_mem _ p).mpr hp))
    have hd : Y₂.carrier.carrier = Y.carrier.carrier \ Y₁.carrier.carrier := by
      apply (rawMixedSpace k Z.labels).preimage_injective
      rw [rawCarrier_sdiff]
      exact h.1.2
    have e₁ : Y₁ = restrictObject Y Y₁.carrier hs Y₁.proper :=
      Bounded.obj_ext rfl (fun _ => Iff.rfl)
        (fun p hp _ => form_eq_of_raw_subset Y₁.form Y.form h.2.1 p hp (hs hp))
    have e₂ : Y₂ = complObject Y Y₁.carrier Y₁.proper :=
      Bounded.obj_ext rfl (fun p => Set.ext_iff.mp hd p)
        (fun p hp hq => form_eq_of_raw_subset Y₂.form Y.form h.2.2 p hp hq.1)
    change classKR T Y₁ + classKR T Y₂ = classKR T Y
    refine (congrArg₂ (· + ·) (congrArg (classKR T) e₁) (congrArg (classKR T) e₂)).trans ?_
    have e := congrArg (Bounded.toKRC T.hc (ModelValueGroup M) (Base T))
      (ringClass_scissor (ModelValueGroup M) T.hc (Bounded.pointObject T.hc (Base T))
        Y Y₁.carrier hs Y₁.proper)
    simpa only [classKR, Bounded.cls, map_add] using e

end Scissor

end FourierSection5.Bdd.PropertyFProof
