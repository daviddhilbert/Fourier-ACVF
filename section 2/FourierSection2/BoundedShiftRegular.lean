import FourierSection2.BoundedShiftFam
import «section 6».GammaFormMaps

/-!
# The shifted family is proper invariant, with a form of open levels

Let `Z` be a family over `T` whose underlying set is `VF`-bounded. There is a finite `T`-definable
`C₀ ⊆ VF` such that for every finite `T`-definable `C ⊇ C₀` and every nonzero point `e` of `T`
whose value is named and is not the distance between two distinct points of `C`, the shift of `Z`
on `Bad = ⋃_{c ∈ C} 𝔬(c, v(e))` by `e` has a proper invariant underlying set, and the level sets of
its form are open (`Fam.exists_shift_regular`).

The proper invariance is `exists_shift_regularization_rows`. For the levels, the form is read as
one more label: `levelSet Z = {(a, (u, c)) | (a, u) ∈ Z, v(c) = ω(a, u)}` is definable, so its
label fibres, which are the level sets, are clopen off a finite set (`fibres_clopen_off_finite`),
and the shift makes them clopen.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.KernelBaseChange

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {T : LRV.Substructure M} {k : ℕ}

/-- A label of bounded value is not zero. -/
theorem nonzero_of_le_gamma {t : RVInfinity M} {γ : Gamma M} (h : Values.vrv t ≤ γ.val) : t.val ≠ iRVZero := by
  intro h0
  have ht : t = CanonicalRV.encodedRv (0 : VF M) :=
    Subtype.ext (h0.trans ((CanonicalRV.encodedRv_zero_iff (0 : VF M)).mpr rfl).symm)
  rw [ht] at h
  exact absurd h (not_le.mpr (gamma_lt_value_zero γ))

namespace Fam

variable (Z : Fam (M := M) T k)

/-- The family with its form as one more label. -/
def levelSet : Set (Mixed M 1 (Z.r + 1)) :=
  {q | GammaParameters.NonzeroRV (q.2 (Fin.last Z.r)).val ∧
    ∃ h : (q.1, Fin.init q.2) ∈ Z.A.carrier,
      GammaParameters.codeValue (q.2 (Fin.last Z.r)).val = (Z.ω ⟨(q.1, Fin.init q.2), h⟩).val}

/-- The index map from the graph layout to the label layout. -/
def levelIdx (r : ℕ) : (Fin 1 ⊕ Fin r) ⊕ Fin 1 → Fin 1 ⊕ Fin (r + 1) :=
  Sum.elim (Sum.elim Sum.inl (fun j => Sum.inr j.castSucc)) (fun _ => Sum.inr (Fin.last r))

theorem levelSet_definable : (rawMixedSpace (M := M) 1 (Z.r + 1)).Definable (T : Set M) Z.levelSet := by
  have h : (T : Set M).Definable LRV ((rawMixedSpace (M := M) 1 Z.r).relation rawGammaPresentation
    (fun x γ => ∃ p : Z.A, p.val = x ∧ (Z.ω p).val = γ)) := Z.ω.graph_definable
  rw [sumMixedGammaGraph_eq_relation Z.A Z.ω (gammaFormExtension Z.ω)
    (fun p => (gammaFormExtension_at Z.ω p).symm)] at h
  have huniv : (T : Set M).Definable LRV ((rawMixedSpace (M := M) 1 (Z.r + 1)).preimage Set.univ) :=
    (DefSet.univ (rawMixedSpace (M := M) 1 (Z.r + 1)) (T : Set M)).definable
  have hg := huniv.inter (h.preimage_comp (levelIdx Z.r))
  show (T : Set M).Definable LRV ((rawMixedSpace (M := M) 1 (Z.r + 1)).preimage Z.levelSet)
  convert hg using 1
  ext z
  constructor
  · rintro ⟨hz, hnz, hmem, hcode⟩
    have hd := mixedValues_decode (M := M) (n := 1) (r := Z.r + 1) ⟨z, hz⟩
    have e1 : (((rawMixedSpace (M := M) 1 (Z.r + 1)).decode ⟨z, hz⟩).2 (Fin.last Z.r)).val =
        z (Sum.inr (Fin.last Z.r) : Fin 1 ⊕ Fin (Z.r + 1)) := congrFun hd (.inr (Fin.last Z.r))
    refine ⟨⟨hz, Set.mem_univ _⟩, ?_, _, hmem, ?_, ?_⟩
    · show GammaParameters.NonzeroRV (z (Sum.inr (Fin.last Z.r) : Fin 1 ⊕ Fin (Z.r + 1)))
      rw [← e1]
      exact hnz
    · funext x
      rcases x with i | j
      · exact congrFun hd (.inl i)
      · exact congrFun hd (.inr j.castSucc)
    · show GammaParameters.codeValue (z (Sum.inr (Fin.last Z.r) : Fin 1 ⊕ Fin (Z.r + 1))) = _
      rw [← e1, gammaFormExtension, dite_eq_left hmem]
      exact hcode
  · rintro ⟨⟨hz, -⟩, hnz, p, hp, hpc, hγ⟩
    have hd := mixedValues_decode (M := M) (n := 1) (r := Z.r + 1) ⟨z, hz⟩
    have hpq : p = (((rawMixedSpace (M := M) 1 (Z.r + 1)).decode ⟨z, hz⟩).1,
        Fin.init ((rawMixedSpace (M := M) 1 (Z.r + 1)).decode ⟨z, hz⟩).2) := by
      apply mixedValues_injective
      rw [hpc]
      funext x
      rcases x with i | j
      · exact (congrFun hd (.inl i)).symm
      · exact (congrFun hd (.inr j.castSucc)).symm
    have e1 : (((rawMixedSpace (M := M) 1 (Z.r + 1)).decode ⟨z, hz⟩).2 (Fin.last Z.r)).val =
        z (Sum.inr (Fin.last Z.r) : Fin 1 ⊕ Fin (Z.r + 1)) := congrFun hd (.inr (Fin.last Z.r))
    have hnz' : GammaParameters.NonzeroRV (z (Sum.inr (Fin.last Z.r) : Fin 1 ⊕ Fin (Z.r + 1))) := hnz
    have hγ' : GammaParameters.codeValue (z (Sum.inr (Fin.last Z.r) : Fin 1 ⊕ Fin (Z.r + 1))) =
        gammaFormExtension Z.ω p := hγ
    rw [← e1] at hnz' hγ'
    rw [hpq] at hp hγ'
    refine ⟨hz, hnz', hp, ?_⟩
    rw [gammaFormExtension, dite_eq_left hp] at hγ'
    exact hγ'

theorem levelSet_nonzero (p : Mixed M 1 (Z.r + 1)) (hp : p ∈ Z.levelSet) (i : Fin (Z.r + 1)) :
    (p.2 i).val ≠ iRVZero := by
  obtain ⟨hnz, hmem, -⟩ := hp
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hnz.2
  · obtain ⟨γ, hγ⟩ := Z.rvb p.1
    exact nonzero_of_le_gamma (hγ _ hmem j).2

theorem levelSet_iff (a : Fin 1 → VF M) (v : Fin (Z.r + 1) → RVInfinity M) (u : Fin Z.r → RVInfinity M)
    (t : RVInfinity M) (hu : Fin.init v = u) (ht : v (Fin.last Z.r) = t) :
    (a, v) ∈ Z.levelSet ↔ GammaParameters.NonzeroRV t.val ∧ (a, u) ∈ Z.A.carrier ∧
      gammaFormExtension Z.ω (a, u) = GammaParameters.codeValue t.val := by
  subst hu ht
  constructor
  · rintro ⟨hnz, hmem, hcode⟩
    refine ⟨hnz, hmem, ?_⟩
    rw [gammaFormExtension, dite_eq_left hmem]
    exact hcode.symm
  · rintro ⟨hnz, hmem, hval⟩
    refine ⟨hnz, hmem, ?_⟩
    rw [gammaFormExtension, dite_eq_left hmem] at hval
    exact hval.symm

/-- A level set of the form is a label fibre of `levelSet`. -/
theorem level_eq_fibre (u : Fin Z.r → RVInfinity M) (y : VF M) (hy : y ≠ 0) (a : Fin 1 → VF M) :
    (a, (Fin.snoc u (rv M y) : Fin (Z.r + 1) → RVInfinity M)) ∈ Z.levelSet ↔
      ((a, u) ∈ Z.A.carrier ∧ gammaFormExtension Z.ω (a, u) = finiteValue y hy) := by
  have hnz : GammaParameters.NonzeroRV (rv M y).val :=
    ⟨(rv M y).property, fun h => hy ((CanonicalRV.encodedRv_zero_iff y).mp h)⟩
  have hcv : GammaParameters.codeValue (rv M y).val = finiteValue y hy := codeValue_rv_finite y hy
  rw [Z.levelSet_iff a _ u (rv M y) (Fin.init_snoc _ _) (Fin.snoc_last _ _), hcv]
  exact and_iff_right hnz

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hc hκ hs hv in
/-- **The shift of a `VF`-bounded family is proper invariant, and its form has open levels.** -/
theorem exists_shift_regular (hVF : VFBounded Z.A.carrier) :
    ∃ C₀ : Set (Fin 1 → VF M), C₀.Finite ∧ (T : Set M).Definable LRV (vfValues '' C₀) ∧
      ∀ (C : Set (Fin 1 → VF M)), C.Finite → ∀ hC : (T : Set M).Definable LRV (vfValues '' C), C₀ ⊆ C →
      ∀ (e : VF M) (he0 : e ≠ 0) (he : e.val ∈ (T : Set M)) (hγ : GammaNamed (T : Set M) (finiteValue e he0)),
        (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → vfValue (c 0 - c' 0) ≠ vfValue e) →
        ProperInvariant (T : Set M) (Z.shift (badSet C (finiteValue e he0)) (badSet_definable hC hγ) e he).A.carrier ∧
        ∀ (u : Fin Z.r → RVInfinity M) (γ : Gamma M),
          IsOpen {a : Fin 1 → VF M | (a, u) ∈ (Z.shift (badSet C (finiteValue e he0))
              (badSet_definable hC hγ) e he).A.carrier ∧
            gammaFormExtension (Z.shift (badSet C (finiteValue e he0)) (badSet_definable hC hγ) e he).ω (a, u) = γ} := by
  have hrvb : ∀ p ∈ Z.A.carrier, ∀ i, (p.2 i).val ≠ iRVZero := by
    intro p hp i
    obtain ⟨γ, hγ⟩ := Z.rvb p.1
    exact nonzero_of_le_gamma (hγ p.2 hp i).2
  obtain ⟨C₁, hC₁f, hC₁def, hC₁⟩ := exists_shift_regularization_rows h00 hc hκ hs hv Z.A.carrier Z.A.definable
    hrvb hVF Z.rvb
  obtain ⟨C₂, hC₂f, hC₂def, hC₂⟩ := fibres_clopen_off_finite h00 hc hκ hs hv Z.levelSet Z.levelSet_definable
    Z.levelSet_nonzero
  have hC₀def : (T : Set M).Definable LRV (vfValues '' (C₁ ∪ C₂)) := by
    rw [Set.image_union]
    exact hC₁def.union hC₂def
  refine ⟨C₁ ∪ C₂, hC₁f.union hC₂f, hC₀def, fun C hCf hC hCC e he0 he hγ hsep => ⟨?_, fun u γ => ?_⟩⟩
  · show ProperInvariant (T : Set M) (Z.shiftA (badSet C (finiteValue e he0)) (badSet_definable hC hγ) e he).carrier
    rw [shiftA_carrier]
    exact hC₁ C hCf hC (fun _ h => hCC (Or.inl h)) e he0 he hγ hsep
  · obtain ⟨y, hy⟩ := vfValue_surjective (M := M) γ.val
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact absurd hy (ne_of_gt (gamma_lt_value_zero _))
    have hγy : finiteValue y hy0 = γ := Subtype.ext hy
    have hBad := badSet_isClopen hv hCf e he0
    have hmiss := badSet_add_not_mem_badSet e he0 hsep
    have hcl := shiftSet_fibre_isClopen (W := Z.levelSet) hBad (subset_badSet C _)
      (fun a ha haC => hmiss a ha (subset_badSet _ _ haC))
      (Fin.snoc u (rv M y) : Fin (Z.r + 1) → RVInfinity M)
      (clopen_off_mono (hC₂ _) (fun _ h => hCC (Or.inr h)) hCf)
    convert hcl.isOpen using 1
    ext a
    have hs1 := shiftSet_mem Z.levelSet (badSet C (finiteValue e he0)) (fun _ => e) a
      (Fin.snoc u (rv M y) : Fin (Z.r + 1) → RVInfinity M)
    have key : ∀ a' : Fin 1 → VF M, (a', (Fin.snoc u (rv M y) : Fin (Z.r + 1) → RVInfinity M)) ∈ Z.levelSet ↔
        ((a', u) ∈ Z.A.carrier ∧ gammaFormExtension Z.ω (a', u) = γ) := by
      intro a'
      rw [Z.level_eq_fibre u y hy0 a', hγy]
    have hpt : (if a ∈ badSet C (finiteValue e he0) then
          (a + (fun _ => e : Fin 1 → VF M), (Fin.snoc u (rv M y) : Fin (Z.r + 1) → RVInfinity M)) ∈ Z.levelSet
        else (a, (Fin.snoc u (rv M y) : Fin (Z.r + 1) → RVInfinity M)) ∈ Z.levelSet) ↔
        (shiftPt (badSet C (finiteValue e he0)) e a, (Fin.snoc u (rv M y) : Fin (Z.r + 1) → RVInfinity M)) ∈
          Z.levelSet := by
      unfold shiftPt
      split_ifs <;> rfl
    show ((a, u) ∈ (Z.shift (badSet C (finiteValue e he0)) (badSet_definable hC hγ) e he).A.carrier ∧ gammaFormExtension (Z.shift (badSet C (finiteValue e he0)) (badSet_definable hC hγ) e he).ω (a, u) = γ) ↔
      (a, (Fin.snoc u (rv M y) : Fin (Z.r + 1) → RVInfinity M)) ∈ shiftSet Z.levelSet _ (fun _ => e)
    rw [hs1, hpt, key]
    constructor
    · rintro ⟨hm, hval⟩
      have hm' := (Z.mem_shift (badSet C (finiteValue e he0)) (badSet_definable hC hγ) e he a u).mp hm
      refine ⟨hm', ?_⟩
      rw [gammaFormExtension, dite_eq_left hm] at hval
      rw [gammaFormExtension, dite_eq_left hm', ← hval]
      exact (Z.shift_form (badSet C (finiteValue e he0)) (badSet_definable hC hγ) e he a u hm).symm
    · rintro ⟨hm', hval⟩
      have hm := (Z.mem_shift (badSet C (finiteValue e he0)) (badSet_definable hC hγ) e he a u).mpr hm'
      refine ⟨hm, ?_⟩
      rw [gammaFormExtension, dite_eq_left hm'] at hval
      rw [gammaFormExtension, dite_eq_left hm, ← hval]
      exact Z.shift_form (badSet C (finiteValue e he0)) (badSet_definable hC hγ) e he a u hm

end Fam

end FourierSection2.Bounded
