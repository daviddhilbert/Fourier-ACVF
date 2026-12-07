import FourierSection5.QuestionCU1Jacobian
import «section 6».GammaMapArithmetic
import «section 6».ContractedApertures

/-!
# Definable measure identities for families of mixed maps
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd.U1Measure

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S T : Set M} {l n r s : ℕ}

private abbrev PtCode (n r : ℕ) := Fin n ⊕ Fin r
private abbrev PairCode (n r s : ℕ) := PtCode n r ⊕ PtCode n s
private abbrev FormCode (l n r : ℕ) := Fin l ⊕ (PtCode n r ⊕ Fin 1)

private def jacobianCodes (R : Set (Fin l ⊕ PairCode n r s → M)) : Set (FormCode l n r → M) :=
  if n = 0 then {z | z (.inr (.inr 0)) = iVFOne} else U1Jacobian.familyMixedJacobianCodes R

private theorem jacobianCodes_definable {R : Set (Fin l ⊕ PairCode n r s → M)}
    (hR : S.Definable LRV R) : S.Definable LRV (jacobianCodes R) := by
  unfold jacobianCodes
  split
  · have hOne : S.DefinableFun LRV (fun _ : FormCode l n r → M => iVFOne) :=
      (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfOne)).comp
        (show S.DefinableMap LRV (fun _ : FormCode l n r → M => (Fin.elim0 : Fin 0 → M)) from fun j => j.elim0)
    exact (Set.DefinableFun.proj LRV).ofPred_eq hOne
  · exact U1Jacobian.familyMixedJacobianCodes_definable hR

private abbrev TestIndex (l n r s : ℕ) := (Fin l ⊕ PairCode n r s) ⊕ Fin 3

private def sourceIndex : FormCode l n r → TestIndex l n r s :=
  Sum.elim (Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) (fun _ => .inr 1))

private def targetIndex : FormCode l n s → TestIndex l n r s :=
  Sum.elim (Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inr) (fun _ => .inr 2))

private def jacobianIndex : FormCode l n r → TestIndex l n r s :=
  Sum.elim (Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) (fun _ => .inr 0))

private def sourceProjection : Fin l ⊕ PtCode n r → Fin l ⊕ PairCode n r s :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

private def gammaInputs (z : TestIndex l n r s → M) : Fin 3 → M :=
  ![iRv (z (.inr 0)), z (.inr 2), z (.inr 1)]

private def gammaProduct (g : Fin 3 → M) : Prop :=
  GammaSyntax.Proper g ∧ codeValue (g 0) * codeValue (g 1) = codeValue (g 2)

private theorem gammaProduct_definable (hc : CanonicalStructure.IsCanonical (M := M)) :
    S.Definable LRV {g : Fin 3 → M | gammaProduct g} := by
  have h := GammaSyntax.mul_definable (M := M) S (0 : Fin 3) 1 2
  change @Set.Definable M S LRV (CanonicalStructure.normalize (M := M)) _ {g | gammaProduct g} at h
  rwa [SpecialTransformations.Section8.normalize_eq_of_isCanonical hc] at h

private def measureTest (R : Set (Fin l ⊕ PairCode n r s → M))
    (X : Set (FormCode l n r → M)) (Y : Set (FormCode l n s → M))
    (z : TestIndex l n r s → M) : Prop :=
  z ∘ sourceIndex ∈ X ∧ z ∘ targetIndex ∈ Y ∧
    z ∘ jacobianIndex ∈ jacobianCodes R ∧ gammaProduct (gammaInputs z)

/-- At every graph point outside the exceptional row the determinant has the source form
divided by the target form as its value. -/
def measureLocus (R : Set (Fin l ⊕ PairCode n r s → M))
    (X : Set (FormCode l n r → M)) (Y : Set (FormCode l n s → M))
    (bad : Set (Fin l ⊕ PtCode n r → M)) : Set (Fin l → M) :=
  {a | ∀ w : PairCode n r s → M, Sum.elim a w ∈ R → Sum.elim a w ∘ sourceProjection ∉ bad →
    ∃ v : Fin 3 → M, measureTest R X Y (Sum.elim (Sum.elim a w) v)}

/-- The measure condition is definable over the base of the raw relations. -/
theorem measureLocus_definable (hc : CanonicalStructure.IsCanonical (M := M))
    {R : Set (Fin l ⊕ PairCode n r s → M)} {X : Set (FormCode l n r → M)} {Y : Set (FormCode l n s → M)}
    {bad : Set (Fin l ⊕ PtCode n r → M)} (hR : S.Definable LRV R) (hX : S.Definable LRV X)
    (hY : S.Definable LRV Y) (hbad : S.Definable LRV bad) : S.Definable LRV (measureLocus R X Y bad) := by
  have hInput : S.DefinableMap LRV (gammaInputs (M := M) (l := l) (n := n) (r := r) (s := s)) := by
    intro i
    fin_cases i
    · exact (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
        (show S.DefinableMap LRV (fun z : TestIndex l n r s → M => ![z (.inr 0)]) from by
          intro j
          fin_cases j
          exact Set.DefinableFun.proj LRV)
    · exact Set.DefinableFun.proj LRV
    · exact Set.DefinableFun.proj LRV
  have hTest : S.Definable LRV {z | measureTest R X Y z} :=
    (hX.preimage_comp sourceIndex).inter ((hY.preimage_comp targetIndex).inter
      (((jacobianCodes_definable hR).preimage_comp jacobianIndex).inter
        ((gammaProduct_definable hc).preimage_map hInput)))
  exact (hR.himp ((hbad.preimage_comp sourceProjection).compl.himp hTest.exists_of_finite)).forall_of_finite

private theorem jacobianCodes_at_point {A : DefSet (rawMixedSpace (M := M) n r) T}
    {B : DefSet (rawMixedSpace (M := M) n s) T} (R : Set (Fin l ⊕ PairCode n r s → M))
    (a : Fin l → M) (f : Map A B)
    (hR : {z | Sum.elim a z ∈ R} = (rawMixedSpace n r).relation (rawMixedSpace n s) f.graph)
    (p : A) (d : M) :
    Sum.elim a (Sum.elim (mixedValues p.val) ![d]) ∈ jacobianCodes R ↔
      ∃ L, HasMixedVFDerivativeAt f p L ∧ (LinearMap.toMatrix' L).det.val = d := by
  by_cases h : n = 0
  · subst n
    change _ ∈ jacobianCodes R ↔ _
    rw [jacobianCodes, ite_eq_left rfl]
    change d = iVFOne ↔ _
    constructor
    · rintro rfl
      obtain ⟨F, hF, -⟩ := hasMixedVFJacobianAt_zero_arity f p
      refine ⟨0, ⟨F, hF, fun ε => ⟨ε, fun b hb _ => False.elim (hb (Subsingleton.elim b 0))⟩⟩, ?_⟩
      rw [Matrix.det_isEmpty]
      rfl
    · rintro ⟨L, _, hL⟩
      rw [Matrix.det_isEmpty] at hL
      exact hL.symm
  · rw [jacobianCodes, ite_eq_right h]
    have he := U1Jacobian.familyMixedJacobianCodes_at R a f (Nat.pos_of_ne_zero h) hR
    change Sum.elim (mixedValues p.val) ![d] ∈ {z | Sum.elim a z ∈ U1Jacobian.familyMixedJacobianCodes R} ↔ _
    rw [he]
    constructor
    · rintro ⟨q, hq, L, hL, hd⟩
      have eq : q = p := Subtype.ext (mixedValues_injective hq)
      subst q
      exact ⟨L, hL, hd⟩
    · rintro ⟨L, hL, hd⟩
      exact ⟨p, rfl, L, hL, hd⟩

private theorem formCode_iff {A : DefSet (rawMixedSpace (M := M) n r) T}
    (ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) T)) (p : A) (c : M) :
    Sum.elim (mixedValues p.val) ![c] ∈ (rawMixedSpace n r).relation rawGammaPresentation ω.graph ↔
      NonzeroRV c ∧ codeValue c = gammaMapValue ω p := by
  constructor
  · rintro ⟨hx, hc, q, hq, he⟩
    have eq : q = p := Subtype.ext (hq.trans (decode_mixedValues p.val))
    subst q
    exact ⟨hc, he.symm⟩
  · rintro ⟨hc, he⟩
    exact ⟨mixedValues_mem_domain _, hc, p, (decode_mixedValues p.val).symm, he.symm⟩

omit [M ⊨ Axioms.ACVF] in
private theorem graphCode_mem {A : DefSet (rawMixedSpace (M := M) n r) T}
    {B : DefSet (rawMixedSpace (M := M) n s) T} (f : Map A B) (p : A) :
    Sum.elim (mixedValues p.val) (mixedValues (f p).val) ∈
      (rawMixedSpace n r).relation (rawMixedSpace n s) f.graph :=
  ⟨mixedValues_mem_domain _, mixedValues_mem_domain _, p, (decode_mixedValues _).symm, (decode_mixedValues _).symm⟩

omit [M ⊨ Axioms.ACVF] in
private theorem graphCode_exists {A : DefSet (rawMixedSpace (M := M) n r) T}
    {B : DefSet (rawMixedSpace (M := M) n s) T} (f : Map A B)
    {w : PairCode n r s → M}
    (hw : w ∈ (rawMixedSpace n r).relation (rawMixedSpace n s) f.graph) :
    ∃ p : A, w = Sum.elim (mixedValues p.val) (mixedValues (f p).val) := by
  obtain ⟨hx, hy, p, hpx, hpy⟩ := hw
  refine ⟨p, funext fun i => ?_⟩
  rcases i with i | i
  · exact (congrFun ((congrArg mixedValues hpx).trans (mixedValues_decode ⟨_, hx⟩)) i).symm
  · exact (congrFun ((congrArg mixedValues hpy).trans (mixedValues_decode ⟨_, hy⟩)) i).symm

omit [M ⊨ Axioms.ACVF] in
private theorem badCode_iff {A : DefSet (rawMixedSpace (M := M) n r) T}
    (bad : DefSet (rawMixedSpace (M := M) n r) T) (p : A) :
    mixedValues p.val ∈ (rawMixedSpace n r).preimage bad.carrier ↔ p.val ∈ bad.carrier := by
  constructor
  · rintro ⟨_, h⟩
    simpa only [decode_mixedValues] using h
  · intro h
    exact ⟨mixedValues_mem_domain _, by simpa only [decode_mixedValues] using h⟩

private theorem measureTest_at_point (R : Set (Fin l ⊕ PairCode n r s → M))
    (X : Set (FormCode l n r → M)) (Y : Set (FormCode l n s → M)) (a : Fin l → M)
    {A : DefSet (rawMixedSpace (M := M) n r) T} {B : DefSet (rawMixedSpace (M := M) n s) T}
    (f : Map A B) (ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) T))
    (σ : Map B (DefSet.univ (rawGammaPresentation (M := M)) T))
    (hR : {z | Sum.elim a z ∈ R} = (rawMixedSpace n r).relation (rawMixedSpace n s) f.graph)
    (hX : {z | Sum.elim a z ∈ X} = (rawMixedSpace n r).relation rawGammaPresentation ω.graph)
    (hY : {z | Sum.elim a z ∈ Y} = (rawMixedSpace n s).relation rawGammaPresentation σ.graph)
    (p : A) :
    (∃ v : Fin 3 → M, measureTest R X Y
      (Sum.elim (Sum.elim a (Sum.elim (mixedValues p.val) (mixedValues (f p).val))) v)) ↔
      ∃ L, HasMixedVFDerivativeAt f p L ∧
        vfValue (LinearMap.toMatrix' L).det = (gammaMapValue ω p / gammaMapValue σ (f p)).val := by
  let w := Sum.elim (mixedValues p.val) (mixedValues (f p).val)
  have hTest (v : Fin 3 → M) : measureTest R X Y (Sum.elim (Sum.elim a w) v) ↔
      (NonzeroRV (v 1) ∧ codeValue (v 1) = gammaMapValue ω p) ∧
      (NonzeroRV (v 2) ∧ codeValue (v 2) = gammaMapValue σ (f p)) ∧
      (∃ L, HasMixedVFDerivativeAt f p L ∧ (LinearMap.toMatrix' L).det.val = v 0) ∧
      gammaProduct (gammaInputs (Sum.elim (Sum.elim a w) v)) := by
    have hsource : Sum.elim (Sum.elim a w) v ∘ sourceIndex =
        Sum.elim a (Sum.elim (mixedValues p.val) ![v 1]) := by
      funext i; rcases i with i | i | i <;> first | rfl | (fin_cases i; rfl)
    have htarget : Sum.elim (Sum.elim a w) v ∘ targetIndex =
        Sum.elim a (Sum.elim (mixedValues (f p).val) ![v 2]) := by
      funext i; rcases i with i | i | i <;> first | rfl | (fin_cases i; rfl)
    have hjacobian : Sum.elim (Sum.elim a w) v ∘ jacobianIndex =
        Sum.elim a (Sum.elim (mixedValues p.val) ![v 0]) := by
      funext i; rcases i with i | i | i <;> first | rfl | (fin_cases i; rfl)
    unfold measureTest
    rw [hsource, htarget, hjacobian]
    change (Sum.elim (mixedValues p.val) ![v 1] ∈ {z | Sum.elim a z ∈ X}) ∧
      (Sum.elim (mixedValues (f p).val) ![v 2] ∈ {z | Sum.elim a z ∈ Y}) ∧ _ ↔ _
    rw [hX, hY, formCode_iff, formCode_iff, jacobianCodes_at_point R a f hR]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨⟨_, hω⟩, ⟨_, hσ⟩, ⟨L, hL, hd⟩, hprod⟩ := (hTest v).mp hv
    have hproper : NonzeroRV (iRv (LinearMap.toMatrix' L).det.val) := by
      rw [hd]
      exact hprod.1 0
    have hne : (LinearMap.toMatrix' L).det ≠ 0 := fun hz =>
      hproper.2 ((CanonicalRV.encodedRv_zero_iff _).mpr hz)
    have hm : codeValue (iRv (v 0)) * codeValue (v 2) = codeValue (v 1) := hprod.2
    rw [hω, hσ, ← hd] at hm
    have he : codeValue (iRv (LinearMap.toMatrix' L).det.val) =
        gammaMapValue ω p / gammaMapValue σ (f p) := ((div_eq_iff_eq_mul).mpr hm.symm).symm
    exact ⟨L, hL, (codeValue_iRv_val hne).symm.trans (congrArg Subtype.val he)⟩
  · rintro ⟨L, hL, hdet⟩
    let d := (LinearMap.toMatrix' L).det
    have hne : d ≠ 0 := fun h =>
      (gammaMapValue ω p / gammaMapValue σ (f p)).property
        (hdet.symm.trans ((vfValue_eq_infinity_iff d).mpr h))
    obtain ⟨x, hx, hω⟩ := EndpointLogic.codeValue_surjective (gammaMapValue ω p)
    obtain ⟨y, hy, hσ⟩ := EndpointLogic.codeValue_surjective (gammaMapValue σ (f p))
    refine ⟨![d.val, x, y], (hTest _).mpr ⟨⟨hx, hω⟩, ⟨hy, hσ⟩, ⟨L, hL, rfl⟩, ?_⟩⟩
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨(CanonicalRV.encodedRv d).property, fun h => hne ((CanonicalRV.encodedRv_zero_iff d).mp h)⟩
      · exact hy
      · exact hx
    · change codeValue (iRv d.val) * codeValue y = codeValue x
      rw [hσ, hω]
      have hEq : codeValue (iRv d.val) = gammaMapValue ω p / gammaMapValue σ (f p) :=
        Subtype.ext ((codeValue_iRv_val hne).trans hdet)
      exact ((div_eq_iff_eq_mul).mp hEq.symm).symm

/-- On a row that represents a mixed map, its two forms and its exceptional set, the raw
measure test is equivalent to the derivative identity required of a measured step. -/
theorem measureLocus_at (A B : VFObject (M := M) T n)
    (R : Set (Fin l ⊕ PairCode n A.labels B.labels → M))
    (X : Set (FormCode l n A.labels → M)) (Y : Set (FormCode l n B.labels → M))
    (bad : Set (Fin l ⊕ PtCode n A.labels → M)) (a : Fin l → M) (f : Map A.carrier B.carrier)
    (E : DefSet (rawMixedSpace (M := M) n A.labels) T)
    (hR : {z | Sum.elim a z ∈ R} = (rawMixedSpace n A.labels).relation (rawMixedSpace n B.labels) f.graph)
    (hX : {z | Sum.elim a z ∈ X} = (rawMixedSpace n A.labels).relation rawGammaPresentation A.form.graph)
    (hY : {z | Sum.elim a z ∈ Y} = (rawMixedSpace n B.labels).relation rawGammaPresentation B.form.graph)
    (hE : {z | Sum.elim a z ∈ bad} = (rawMixedSpace n A.labels).preimage E.carrier) :
    a ∈ measureLocus R X Y bad ↔
      ∀ p : A.carrier, p.val ∉ E.carrier →
        ∃ L, HasMixedVFDerivativeAt f p L ∧
          vfValue (LinearMap.toMatrix' L).det = (gammaMapValue A.form p / gammaMapValue B.form (f p)).val := by
  have hp (p : A.carrier) :
      (Sum.elim a (Sum.elim (mixedValues p.val) (mixedValues (f p).val)) ∘ sourceProjection) ∈ bad ↔
        p.val ∈ E.carrier := by
    have he : Sum.elim a (Sum.elim (mixedValues p.val) (mixedValues (f p).val)) ∘ sourceProjection =
        Sum.elim a (mixedValues p.val) := funext fun i => by cases i <;> rfl
    rw [he]
    change mixedValues p.val ∈ {z | Sum.elim a z ∈ bad} ↔ _
    rw [hE, badCode_iff]
  constructor
  · intro h p hbad
    have hgraph : Sum.elim (mixedValues p.val) (mixedValues (f p).val) ∈ {z | Sum.elim a z ∈ R} :=
      hR.symm ▸ graphCode_mem f p
    exact (measureTest_at_point R X Y a f A.form B.form hR hX hY p).mp
      (h _ hgraph (fun he => hbad ((hp p).mp he)))
  · intro h w hw hbad
    have hw' : w ∈ {z | Sum.elim a z ∈ R} := hw
    obtain ⟨p, rfl⟩ := graphCode_exists f (hR ▸ hw')
    exact (measureTest_at_point R X Y a f A.form B.form hR hX hY p).mpr
      (h p (fun he => hbad ((hp p).mpr he)))

end FourierSection5.Bdd.U1Measure

#print axioms FourierSection5.Bdd.U1Measure.measureLocus_definable
#print axioms FourierSection5.Bdd.U1Measure.measureLocus_at
