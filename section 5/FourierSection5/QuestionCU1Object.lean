import FourierSection5.QuestionCUniform
import FourierSection5.QuestionCU1Geometry
import FourierSection2.BoundedDescent
import «section 6».MeasuredCentripetalProgramTemplates

/-! Promotion of a measured object to a definable family with the specified fibre. -/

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

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {l k n r : ℕ}

private abbrev Q (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] := rawGammaPresentation (M := M)

private def gammaRow (R : Set ((Fin n ⊕ Fin r) ⊕ Fin 1 → M)) (p : Mixed M n r)
    (γ : Gamma M) : Prop :=
  ∀ z : (Q M).domain, Sum.elim (mixedValues p) z.val ∈ R ↔ (Q M).decode z = γ

private theorem gammaRow_unique (R : Set ((Fin n ⊕ Fin r) ⊕ Fin 1 → M))
    {p : Mixed M n r} {γ δ : Gamma M} (hγ : gammaRow R p γ) (hδ : gammaRow R p δ) : γ = δ := by
  obtain ⟨c, rfl⟩ := (Q M).onto γ
  exact (hδ c).mp ((hγ c).mpr rfl)

private theorem gammaRow_definable {A : Set M}
    (R : Set ((Fin n ⊕ Fin r) ⊕ Fin 1 → M)) (hR : A.Definable LRV R) :
    (rawMixedSpace (M := M) n r).RelationDefinable (Q M) A (gammaRow R) := by
  let P := rawMixedSpace (M := M) n r
  let I := (Fin n ⊕ Fin r) ⊕ Fin 1
  let pz : I → I ⊕ Fin 1 := Sum.elim (fun i => .inl (.inl i)) Sum.inr
  let zg : Fin 1 ⊕ Fin 1 → I ⊕ Fin 1 := Sum.elim Sum.inr (fun i => .inl (.inr i))
  have hL := hR.preimage_comp pz
  have hE := ((Q M).relation_eq_definable A).preimage_comp zg
  have hV := ((Q M).definable_domain A).preimage_comp (Sum.inr : Fin 1 → I ⊕ Fin 1)
  have hCheck := (hV.compl.union ((hL.inter hE).union (hL.compl.inter hE.compl))).forall_of_finite
  change A.Definable LRV (P.relation (Q M) (gammaRow R))
  convert (((P.definable_domain A).preimage_comp (Sum.inl : P.Index → I)).inter
    (((Q M).definable_domain A).preimage_comp (Sum.inr : Fin 1 → I))).inter hCheck using 1 <;> try rfl
  ext z
  change (∃ hp : z ∘ Sum.inl ∈ P.domain, ∃ hq : z ∘ Sum.inr ∈ (Q M).domain,
      gammaRow R (P.decode ⟨z ∘ Sum.inl, hp⟩) ((Q M).decode ⟨z ∘ Sum.inr, hq⟩)) ↔ _
  have htest (w : Fin 1 → M) : (Sum.elim z w ∘ pz) = Sum.elim (z ∘ Sum.inl) w := by
    funext i
    cases i <;> rfl
  have hdiag (w : Fin 1 → M) : (Sum.elim z w ∘ zg) = Sum.elim w (z ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  constructor
  · rintro ⟨hp, hq, h⟩
    refine ⟨⟨hp, hq⟩, fun w => ?_⟩
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, htest, hdiag]
    by_cases hw : w ∈ (Q M).domain
    · refine Or.inr ?_
      have hh := h ⟨w, hw⟩
      dsimp only [gammaRow] at hh
      rw [mixedValues_decode] at hh
      have he := (Q M).relation_decode (Q M) Eq ⟨w, hw⟩ ⟨z ∘ Sum.inr, hq⟩
      by_cases hm : Sum.elim (z ∘ Sum.inl) w ∈ R
      · exact Or.inl ⟨hm, he.mpr (hh.mp hm)⟩
      · exact Or.inr ⟨hm, fun hu => hm (hh.mpr (he.mp hu))⟩
    · exact Or.inl hw
  · rintro ⟨⟨hp, hq⟩, h⟩
    refine ⟨hp, hq, fun w => ?_⟩
    rw [mixedValues_decode]
    have he := (Q M).relation_decode (Q M) Eq w ⟨z ∘ Sum.inr, hq⟩
    have hc := h w.val
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, htest, hdiag] at hc
    rcases hc.resolve_left (fun hn => hn w.property) with hc | hc
    · exact iff_of_true hc.1 (he.mp hc.2)
    · exact iff_of_false hc.1 (fun hm => hc.2 (he.mpr hm))

private def measuredGraphObject {A : Set M}
    (R : Set ((Fin n ⊕ Fin r) ⊕ Fin 1 → M)) (hR : A.Definable LRV R) : Bounded.GObj (M := M) A n := by
  let P := rawMixedSpace (M := M) n r
  let h := gammaRow_definable R hR
  let D : DefSet P A := ⟨{p | ∃ γ, gammaRow R p γ}, h.exists_right P (Q M)⟩
  refine ⟨r, D, ⟨fun p => ⟨p.property.choose, Set.mem_univ _⟩, ?_⟩⟩
  apply h.congr P (Q M)
  intro p γ
  constructor
  · intro hγ
    let x : D := ⟨p, ⟨γ, hγ⟩⟩
    exact ⟨x, rfl, gammaRow_unique R x.property.choose_spec hγ⟩
  · rintro ⟨x, rfl, rfl⟩
    exact x.property.choose_spec

private theorem gammaRow_measure (S : Setting M) (a : Fin l → VF M)
    (Y : VFObject (M := M) ((ext0 S a).C.base : Set M) k) :
    ∃ (R : Set ((Fin (l + k) ⊕ Fin Y.labels) ⊕ Fin 1 → M))
      (_ : (S.C.base : Set M).Definable LRV R),
    ∀ (p : Mixed M k Y.labels) (γ : Gamma M),
      gammaRow R (Fin.append a p.1, p.2) γ ↔
        ∃ h : p ∈ Y.carrier.carrier, gammaMapValue Y.form ⟨p, h⟩ = γ := by
  let Y' := Bounded.descObj (ext0_definable S a) Y
  obtain ⟨G, hG⟩ := exists_promoted_gamma_form_template (vfValues a) Y'.form
  let join : Fin l ⊕ ((Fin k ⊕ Fin Y.labels) ⊕ Fin 1) → (Fin (l + k) ⊕ Fin Y.labels) ⊕ Fin 1 :=
    Sum.elim (fun i => .inl (.inl (Fin.castAdd k i)))
      (Sum.elim (Sum.elim (fun i => .inl (.inl (Fin.natAdd l i))) (fun i => .inl (.inr i))) Sum.inr)
  let R := (fun z => z ∘ join) ⁻¹' G.graph
  refine ⟨R, G.definable.preimage_comp join, fun p γ => ?_⟩
  have hcode (z : (Q M).domain) :
      Sum.elim (mixedValues ((Fin.append a p.1, p.2) : Mixed M (l + k) Y.labels)) z.val ∘ join =
        Sum.elim (vfValues a) (Sum.elim (mixedValues p) z.val) := by
    funext i
    rcases i with i | ((i | i) | i) <;> simp [join, mixedValues, vfValues]
  have hm (z : (Q M).domain) :
      Sum.elim (mixedValues ((Fin.append a p.1, p.2) : Mixed M (l + k) Y.labels)) z.val ∈ R ↔
        ∃ h : p ∈ Y.carrier.carrier, gammaMapValue Y.form ⟨p, h⟩ = (Q M).decode z := by
    change _ ∘ join ∈ G.graph ↔ _
    rw [hcode]
    have h0 := Set.ext_iff.mp hG (Sum.elim (mixedValues p) z.val)
    have h1 := (rawMixedSpace (M := M) k Y.labels).relation_decode (Q M) Y'.form.graph
      ⟨mixedValues p, mixedValues_mem_domain p⟩ z
    rw [decode_mixedValues] at h1
    exact h0.trans (h1.trans ⟨by rintro ⟨q, rfl, h⟩; exact ⟨q.property, h⟩,
      by rintro ⟨h, hγ⟩; exact ⟨⟨p, h⟩, rfl, hγ⟩⟩)
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (Q M).onto γ
    obtain ⟨hp, hpγ⟩ := (hm z).mp ((h z).mpr hz)
    exact ⟨hp, hpγ.trans hz⟩
  · rintro ⟨hp, hγ⟩ z
    rw [hm]
    exact ⟨fun ⟨_, he⟩ => he.symm.trans hγ, fun he => ⟨hp, hγ.trans he.symm⟩⟩

/-- Every measured object over the parameter setting is the fibre of a global family. -/
theorem exists_promoted_gobj (S : Setting M) (a : Fin l → VF M)
    (Y : VFObject (M := M) ((ext0 S a).C.base : Set M) k) :
    ∃ (X : Bounded.GObj (M := M) (S.C.base : Set M) (l + k)) (ha : X.ProperAt a),
      Bounded.extObj (adjoinPt_subset_ext0 S a) (X.fibre a ha) = Y := by
  let Y' := Bounded.descObj (ext0_definable S a) Y
  obtain ⟨R, hR, hspec⟩ := gammaRow_measure S a Y
  let X := measuredGraphObject R hR
  have hMem (p : Mixed M k Y.labels) :
      p ∈ (Bounded.fibreSet X.carrier a).carrier ↔ p ∈ Y'.carrier.carrier := by
    change (∃ γ, gammaRow R (Fin.append a p.1, p.2) γ) ↔ _
    exact ⟨fun ⟨γ, h⟩ => ((hspec p γ).mp h).choose,
      fun h => ⟨gammaMapValue Y.form ⟨p, h⟩, (hspec p _).mpr ⟨h, rfl⟩⟩⟩
  have hForm (p : Mixed M k Y.labels) (hp : p ∈ (Bounded.fibreSet X.carrier a).carrier)
      (hy : p ∈ Y'.carrier.carrier) :
      gammaMapValue (X.fibreForm a) ⟨p, hp⟩ = gammaMapValue Y'.form ⟨p, hy⟩ := by
    change (Exists.choose (p := fun γ => gammaRow R (Fin.append a p.1, p.2) γ) hp) = _
    exact ((hspec p _).mp hp.choose_spec).choose_spec.symm
  have hC : (Bounded.fibreSet X.carrier a).carrier = Y'.carrier.carrier := Set.ext hMem
  have ha : X.ProperAt a := by
    refine ⟨hC.symm ▸ Y'.proper, fun t => ?_, fun x => ?_⟩
    · obtain ⟨α, hn, hα⟩ := Y'.formCovariant t
      exact ⟨α, hn, fun x y hx hy hxy => (hForm (x, t) hx _).trans
        ((hα x y ((hMem (x, t)).mp hx) ((hMem (y, t)).mp hy) hxy).trans (hForm (y, t) hy _).symm)⟩
    · rw [hC]
      exact Y'.finiteRV x
  refine ⟨X, ha, Bounded.obj_ext rfl (fun p => hMem p) (fun p hp hy => hForm p hp hy)⟩

/-- A measured object over a parameter setting has a family presentation on a definable
parameter locus containing that parameter. -/
theorem exists_proper_gobj_presentation (S : Setting M) (a : Fin l → VF M)
    (Y : VFObject (M := M) ((ext0 S a).C.base : Set M) k) :
    ∃ (U : Set (Fin l → VF M)) (F : ObjFam S U k) (ha : a ∈ U),
      (S.C.base : Set M).Definable LRV (vfValues '' U) ∧ F.obj ⟨a, ha⟩ = Y := by
  obtain ⟨X, hX, hY⟩ := exists_promoted_gobj S a Y
  obtain ⟨U, hU, ha, hProper⟩ := exists_properAt_locus S X a hX
  let F : ObjFam S U k := ⟨X, fun b => hProper b.val b.property⟩
  exact ⟨U, F, ha, hU, hY⟩

private def formFamilyIndex (l k r : ℕ) :
    (Fin (l + k) ⊕ Fin r) ⊕ Fin 1 → Fin l ⊕ ((Fin k ⊕ Fin r) ⊕ Fin 1)
  | .inl (.inl i) => Fin.addCases Sum.inl (fun j => .inr (.inl (.inl j))) i
  | .inl (.inr i) => .inr (.inl (.inr i))
  | .inr i => .inr (.inr i)

/-- The measure graph of a global object with its parameters set apart from the fibre codes. -/
def formFamily {A : Set M} (X : Bounded.GObj (M := M) A (l + k)) :
    Set (Fin l ⊕ ((Fin k ⊕ Fin X.labels) ⊕ Fin 1) → M) :=
  (fun w => w ∘ formFamilyIndex l k X.labels) ⁻¹'
    (rawMixedSpace (M := M) (l + k) X.labels).relation (Q M) X.form.graph

theorem formFamily_definable {A : Set M} (X : Bounded.GObj (M := M) A (l + k)) :
    A.Definable LRV (formFamily X) := X.form.graph_definable.preimage_comp _

/-- Fixing the parameter coordinates of the measure graph gives the measure graph of the
fibre. -/
theorem formFamily_fibre {A : Set M} (X : Bounded.GObj (M := M) A (l + k)) (a : Fin l → VF M) :
    {z | Sum.elim (vfValues a) z ∈ formFamily X} =
      (rawMixedSpace (M := M) k X.labels).relation (Q M) (X.fibreForm a).graph := by
  let P := rawMixedSpace (M := M) k X.labels
  let T := rawMixedSpace (M := M) (l + k) X.labels
  ext z
  let w := Sum.elim (vfValues a) z ∘ formFamilyIndex l k X.labels
  have hsrc : w ∘ Sum.inl = Bounded.appendCodes a (z ∘ Sum.inl) := by
    funext i
    rcases i with i | i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [w, formFamilyIndex, Bounded.appendCodes]
      · simp [w, formFamilyIndex, Bounded.appendCodes]
    · rfl
  have htgt : w ∘ Sum.inr = z ∘ Sum.inr := rfl
  have hdom : w ∘ Sum.inl ∈ T.domain ↔ z ∘ Sum.inl ∈ P.domain := by
    constructor
    · intro hw
      let p := T.decode ⟨w ∘ Sum.inl, hw⟩
      let q : Mixed M k X.labels := (p.1 ∘ Fin.natAdd l, p.2)
      have he : mixedValues q = z ∘ Sum.inl := by
        funext i
        cases i with
        | inl j =>
          have hj := congrFun (mixedValues_decode (M := M) ⟨w ∘ Sum.inl, hw⟩) (.inl (Fin.natAdd l j))
          change (p.1 (Fin.natAdd l j)).val = (w ∘ Sum.inl) (.inl (Fin.natAdd l j)) at hj
          rw [hsrc] at hj
          change (p.1 (Fin.natAdd l j)).val = z (.inl (.inl j))
          simpa only [Bounded.appendCodes, Sum.elim_inl, Fin.append_right, Function.comp_apply] using hj
        | inr j => exact congrFun (mixedValues_decode (M := M) ⟨w ∘ Sum.inl, hw⟩) (.inr j)
      rw [← he]
      exact mixedValues_mem_domain q
    · intro hz
      rw [hsrc, Bounded.appendCodes_decode a ⟨z ∘ Sum.inl, hz⟩]
      exact mixedValues_mem_domain _
  change w ∈ T.relation (Q M) X.form.graph ↔ z ∈ P.relation (Q M) (X.fibreForm a).graph
  by_cases hz : z ∘ Sum.inl ∈ P.domain
  · let p := P.decode ⟨z ∘ Sum.inl, hz⟩
    let q : Mixed M (l + k) X.labels := (Fin.append a p.1, p.2)
    have hq : T.decode ⟨w ∘ Sum.inl, hdom.mpr hz⟩ = q := by
      apply mixedValues_injective
      exact (mixedValues_decode (M := M) ⟨w ∘ Sum.inl, hdom.mpr hz⟩).trans
        (hsrc.trans (Bounded.appendCodes_decode a ⟨z ∘ Sum.inl, hz⟩))
    constructor
    · rintro ⟨hw, hv, x, hx, hγ⟩
      have hxp : x.val = q := hx.trans hq
      have hp : p ∈ (Bounded.fibreSet X.carrier a).carrier := show q ∈ X.carrier.carrier from hxp ▸ x.property
      refine ⟨hz, htgt ▸ hv, ⟨p, hp⟩, rfl, ?_⟩
      have he : x = ⟨q, hp⟩ := Subtype.ext hxp
      have hg : (⟨w ∘ Sum.inr, hv⟩ : (Q M).domain) = ⟨z ∘ Sum.inr, htgt ▸ hv⟩ := Subtype.ext htgt
      change (X.form ⟨q, hp⟩).val = _
      rwa [← he, ← hg]
    · rintro ⟨hz', hv, x, hx, hγ⟩
      have hx' : x.val = p := hx
      have hp : p ∈ (Bounded.fibreSet X.carrier a).carrier := hx' ▸ x.property
      have hxp : x = ⟨p, hp⟩ := Subtype.ext hx'
      let y : X.carrier := ⟨q, hp⟩
      refine ⟨hdom.mpr hz, htgt ▸ hv, y, hq.symm, ?_⟩
      have hg : (⟨w ∘ Sum.inr, htgt ▸ hv⟩ : (Q M).domain) = ⟨z ∘ Sum.inr, hv⟩ := Subtype.ext htgt
      rw [hg]
      rw [hxp] at hγ
      exact hγ
  · exact iff_of_false (fun h => hz (hdom.mp h.choose)) (fun h => hz h.choose)

/-- Extension of the base of a fibre leaves its specialized measure graph unchanged. -/
theorem formFamily_fibre_ext0 (S : Setting M) (X : Bounded.GObj (M := M) (S.C.base : Set M) (l + k))
    (a : Fin l → VF M) (h : X.ProperAt a) :
    {z | Sum.elim (vfValues a) z ∈ formFamily X} =
      (rawMixedSpace (M := M) k X.labels).relation (Q M)
        (Bounded.extObj (adjoinPt_subset_ext0 S a) (X.fibre a h)).form.graph :=
  formFamily_fibre X a

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.exists_promoted_gobj
#print axioms FourierSection5.Bdd.exists_proper_gobj_presentation
#print axioms FourierSection5.Bdd.formFamily_definable
#print axioms FourierSection5.Bdd.formFamily_fibre
#print axioms FourierSection5.Bdd.formFamily_fibre_ext0
