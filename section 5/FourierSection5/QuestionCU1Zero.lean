import FourierSection5.QuestionCU1Control

/-!
# Lemma U1 in degree zero

The RV rows of the volume graph determine the whole measured fibre in degree zero.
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

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : Setting M} {l : ℕ} {W : Set (Fin l → VF M)}

private def zeroFormIndex (l r : ℕ) : (Fin l ⊕ Fin r) ⊕ Fin 1 → Fin l ⊕ Fin (r + 1)
  | .inl (.inl i) => .inl i
  | .inl (.inr i) => .inr (Fin.castAdd 1 i)
  | .inr i => .inr (Fin.natAdd r i)

private def zeroFormRows (X : Bounded.GObj (M := M) (S.C.base : Set M) l) :
    Set (Fin l ⊕ Fin (X.labels + 1) → M) :=
  (fun z => z ∘ zeroFormIndex l X.labels) ⁻¹'
    sumMixedGammaGraph X.carrier.carrier (gammaFormExtension X.form)

private theorem zeroFormRows_definable (X : Bounded.GObj (M := M) (S.C.base : Set M) l) :
    (S.C.base : Set M).Definable LRV (zeroFormRows X) :=
  (sumMixedGammaGraph_definable _ _ (gammaFormExtension_graph_definable X.form)).preimage_comp _

private theorem mem_zeroFormRow (X : Bounded.GObj (M := M) (S.C.base : Set M) l)
    (a : Fin l → VF M) (t : Fin X.labels → RVInfinity M) (u : RVInfinity M) :
    Fin.append t (fun _ : Fin 1 => u) ∈ SpecialTransformations.Section8.rvFibre (zeroFormRows X) a ↔
      GammaParameters.NonzeroRV u.val ∧ ∃ h : (a, t) ∈ X.carrier.carrier,
        GammaParameters.codeValue u.val = gammaMapValue X.form ⟨(a, t), h⟩ := by
  let z := Sum.elim (vfValues a) (rvValues (Fin.append t (fun _ : Fin 1 => u))) ∘
    zeroFormIndex l X.labels
  have hsource : z ∘ Sum.inl = mixedValues (a, t) := by
    funext i
    cases i <;> simp [z, zeroFormIndex, mixedValues, rvValues]
  have hcode : z (Sum.inr 0) = u.val := by
    simp [z, zeroFormIndex, rvValues]
  change (GammaParameters.NonzeroRV (z (Sum.inr 0)) ∧ ∃ p ∈ X.carrier.carrier,
    mixedValues p = z ∘ Sum.inl ∧ GammaParameters.codeValue (z (Sum.inr 0)) =
      gammaFormExtension X.form p) ↔ _
  rw [hsource, hcode]
  constructor
  · rintro ⟨hu, p, hp, he, hγ⟩
    have hp' : p = (a, t) := mixedValues_injective he
    subst p
    rw [gammaFormExtension_at X.form ⟨(a, t), hp⟩] at hγ
    exact ⟨hu, hp, hγ⟩
  · rintro ⟨hu, ht, hγ⟩
    refine ⟨hu, (a, t), ht, rfl, ?_⟩
    rw [gammaFormExtension_at X.form ⟨(a, t), ht⟩]
    exact hγ

private theorem zeroFormRows_agree (F : ObjFam S W 0) (a b : W)
    (h : SpecialTransformations.Section8.rvFibre (zeroFormRows F.X) a.val =
      SpecialTransformations.Section8.rvFibre (zeroFormRows F.X) b.val) :
    F.over a (joint S a.val b.val) (ext0_left_le (S := S) a.val b.val) =
      F.over b (joint S a.val b.val) (ext0_right_le (S := S) a.val b.val) := by
  have happend (c : Fin l → VF M) (x : Fin 0 → VF M) : Fin.append c x = c := by
    funext i
    simpa only [Fin.castAdd_zero, Fin.cast_refl, id_eq] using Fin.append_left c x i
  have htransfer (c d : W)
      (hcd : SpecialTransformations.Section8.rvFibre (zeroFormRows F.X) c.val =
        SpecialTransformations.Section8.rvFibre (zeroFormRows F.X) d.val)
      (t : Fin F.X.labels → RVInfinity M) (hc : (c.val, t) ∈ F.X.carrier.carrier) :
      ∃ hd : (d.val, t) ∈ F.X.carrier.carrier,
        gammaMapValue F.X.form ⟨(c.val, t), hc⟩ = gammaMapValue F.X.form ⟨(d.val, t), hd⟩ := by
    obtain ⟨v, hv, hvγ⟩ := GammaParameters.EndpointLogic.codeValue_surjective
      (gammaMapValue F.X.form ⟨(c.val, t), hc⟩)
    let u : RVInfinity M := ⟨v, hv.1⟩
    have hu := (mem_zeroFormRow F.X c.val t u).mpr ⟨hv, hc, hvγ⟩
    rw [hcd] at hu
    obtain ⟨_, hd, hγ⟩ := (mem_zeroFormRow F.X d.val t u).mp hu
    exact ⟨hd, hvγ.symm.trans hγ⟩
  refine Bounded.obj_ext rfl (fun p => ?_) (fun p hp hq => ?_)
  · change (Fin.append a.val p.1, p.2) ∈ F.X.carrier.carrier ↔
      (Fin.append b.val p.1, p.2) ∈ F.X.carrier.carrier
    rw [happend, happend]
    exact ⟨fun ha => (htransfer a b h p.2 ha).choose,
      fun hb => (htransfer b a h.symm p.2 hb).choose⟩
  · change gammaMapValue F.X.form ⟨(Fin.append a.val p.1, p.2), hp⟩ =
      gammaMapValue F.X.form ⟨(Fin.append b.val p.1, p.2), hq⟩
    have ha : (a.val, p.2) ∈ F.X.carrier.carrier := by
      change (Fin.append a.val p.1, p.2) ∈ F.X.carrier.carrier at hp
      simpa only [happend] using hp
    have hb : (b.val, p.2) ∈ F.X.carrier.carrier := by
      change (Fin.append b.val p.1, p.2) ∈ F.X.carrier.carrier at hq
      simpa only [happend] using hq
    calc
      _ = gammaMapValue F.X.form ⟨(a.val, p.2), ha⟩ := by
        congr 1
        exact Subtype.ext (congrArg (fun x => (x, p.2)) (happend a.val p.1))
      _ = gammaMapValue F.X.form ⟨(b.val, p.2), hb⟩ := (htransfer a b h p.2 ha).choose_spec
      _ = _ := by
        congr 1
        exact Subtype.ext (congrArg (fun x => (x, p.2)) (happend b.val p.1).symm)

/-- In degree zero, polynomial RV values control literal equality of the measured fibres
over the joint setting. -/
theorem lemmaU1_zero_eq (F : ObjFam S W 0) :
    RVControlled S W (fun a b =>
      F.over a (joint S a.val b.val) (ext0_left_le (S := S) a.val b.val) =
        F.over b (joint S a.val b.val) (ext0_right_le (S := S) a.val b.val)) := by
  obtain ⟨N, P, hP, h⟩ := rvControlled_rvFibre S W _ (zeroFormRows_definable F.X)
  exact ⟨N, P, hP, fun a b hab => zeroFormRows_agree F a b (h a b hab)⟩

/-- The isomorphism form of Lemma U1 in degree zero, for any number of parameters. -/
theorem lemmaU1_zero_holds (F : ObjFam S W 0) :
    RVControlled S W (fun a b => Isomorphic (ModelValueGroup M)
      (F.over a (joint S a.val b.val) (ext0_left_le (S := S) a.val b.val))
      (F.over b (joint S a.val b.val) (ext0_right_le (S := S) a.val b.val))) := by
  obtain ⟨N, P, hP, h⟩ := lemmaU1_zero_eq F
  refine ⟨N, P, hP, fun a b hab => ?_⟩
  change Isomorphic (ModelValueGroup M) _ _
  rw [h a b hab]
  exact Isomorphic.refl _

/-- The class form of Lemma U1 in degree zero, for any number of parameters. -/
theorem lemmaU1KR_zero_holds (F : ObjFam S W 0) :
    RVControlled S W (fun a b =>
      let T := joint S a.val b.val
      classKR T (F.over a T (ext0_left_le (S := S) a.val b.val)) =
        classKR T (F.over b T (ext0_right_le (S := S) a.val b.val))) := by
  obtain ⟨N, P, hP, h⟩ := lemmaU1_zero_eq F
  exact ⟨N, P, hP, fun a b hab => congrArg (classKR (joint S a.val b.val)) (h a b hab)⟩

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.lemmaU1_zero_eq
#print axioms FourierSection5.Bdd.lemmaU1_zero_holds
#print axioms FourierSection5.Bdd.lemmaU1KR_zero_holds
