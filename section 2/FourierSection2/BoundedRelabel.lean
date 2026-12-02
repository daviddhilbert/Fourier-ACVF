import FourierSection2.BoundedFamilies

/-!
# Relabelling a family

`Fam.relabel X ι c κ π'`: the family with labels `v_j = u_i` if `ι j = some i` and `v_j = c_j` (a
constant of the base) if `ι j = none`. Here `κ` is a section of `ι` (`ι (κ i) = some i`) and `π'`
carries the head-start labels (`ι (π' j) = some (π j)`). The fibre classes are unchanged
(`Fam.fibreCls_relabel`).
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
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.Lemma714Reduce
open DiamondIntegral.Section7.FibreObjects DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.Lemma714Schema

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Set M} {r R : ℕ}

section Lab

variable (ι : Fin R → Option (Fin r)) (c : Fin R → RVInfinity M)

/-- The new labels. -/
def labFun (u : Fin r → RVInfinity M) : Fin R → RVInfinity M := fun j => (ι j).elim (c j) u

/-- The new labels, on codes. -/
def labCodes (z : Fin 1 ⊕ Fin r → M) : Fin 1 ⊕ Fin R → M :=
  Sum.elim (fun i => z (.inl i)) (fun j => (ι j).elim (c j).val (fun i => z (.inr i)))

omit hM in
theorem labCodes_definable (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin 1 ⊕ Fin r → M => (c j).val)) : S.DefinableMap LRV (labCodes ι c) := by
  rintro (i | j)
  · exact Set.DefinableFun.proj LRV
  · rcases hj : ι j with _ | i
    · have he : (fun z : Fin 1 ⊕ Fin r → M => labCodes ι c z (.inr j)) = fun _ => (c j).val := by
        funext z
        simp [labCodes, hj]
      rw [he]
      exact hcS j
    · have he : (fun z : Fin 1 ⊕ Fin r → M => labCodes ι c z (.inr j)) = fun z => z (.inr i) := by
        funext z
        simp [labCodes, hj]
      rw [he]
      exact Set.DefinableFun.proj LRV

omit hM in
theorem labCodes_mixedValues (p : Mixed M 1 r) :
    labCodes ι c (mixedValues p) = mixedValues ((p.1, labFun ι c p.2) : Mixed M 1 R) := by
  funext i
  rcases i with i | j
  · rfl
  · show (ι j).elim (c j).val (fun i => (p.2 i).val) = ((ι j).elim (c j) p.2).val
    rcases ι j with _ | i <;> rfl

omit hM in
theorem labCodes_decode (cd : (rawMixedSpace (M := M) 1 r).domain) :
    labCodes ι c cd.val = mixedValues
      ((((rawMixedSpace (M := M) 1 r).decode cd).1, labFun ι c ((rawMixedSpace (M := M) 1 r).decode cd).2) :
        Mixed M 1 R) := by
  rw [← labCodes_mixedValues, mixedValues_decode]

/-- The relabelling map. -/
def labMap (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin 1 ⊕ Fin r → M => (c j).val)) :
    Map (DefSet.univ (rawMixedSpace (M := M) 1 r) S) (DefSet.univ (rawMixedSpace (M := M) 1 R) S) :=
  Map.ofCodes _ (fun p : Mixed M 1 r => ((p.1, labFun ι c p.2) : Mixed M 1 R))
    (labCodes ι c) (labCodes_definable ι c hcS)
    (fun cd => (labCodes_decode ι c cd) ▸ mixedValues_mem_domain _)
    (fun cd => mixedValues_injective ((mixedValues_decode _).trans (labCodes_decode ι c cd)))

/-- The relabelled set. -/
def relabelSet (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin 1 ⊕ Fin r → M => (c j).val)) (A : DefSet (rawMixedSpace (M := M) 1 r) S) :
    DefSet (rawMixedSpace (M := M) 1 R) S :=
  ((labMap ι c hcS).comp (Map.inclusion (fun _ _ => Set.mem_univ _ : A.carrier ⊆ Set.univ))).image

theorem mem_relabelSet (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin 1 ⊕ Fin r → M => (c j).val)) (A : DefSet (rawMixedSpace (M := M) 1 r) S) (q : Mixed M 1 R) :
    q ∈ (relabelSet ι c hcS A).carrier ↔ ∃ p ∈ A.carrier, ((p.1, labFun ι c p.2) : Mixed M 1 R) = q := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.val, p.property, hp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

variable (κ : Fin r → Fin R) (hκ : ∀ i, ι (κ i) = some i)

include hκ in
omit hM in
theorem labFun_comp (u : Fin r → RVInfinity M) : labFun ι c u ∘ κ = u := by
  funext i
  show (ι (κ i)).elim (c (κ i)) u = u i
  rw [hκ i]
  rfl

include hκ in
theorem mem_relabelSet_iff (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin 1 ⊕ Fin r → M => (c j).val)) (A : DefSet (rawMixedSpace (M := M) 1 r) S) (a : Fin 1 → VF M)
    (v : Fin R → RVInfinity M) :
    (a, v) ∈ (relabelSet ι c hcS A).carrier ↔ (a, v ∘ κ) ∈ A.carrier ∧ v = labFun ι c (v ∘ κ) := by
  rw [mem_relabelSet]
  constructor
  · rintro ⟨p, hp, he⟩
    have h1 : p.1 = a := congrArg Prod.fst he
    have h2 : labFun ι c p.2 = v := congrArg Prod.snd he
    have h3 : v ∘ κ = p.2 := by rw [← h2, labFun_comp ι c κ hκ]
    refine ⟨?_, ?_⟩
    · rw [h3, ← h1]
      exact hp
    · rw [h3, h2]
  · rintro ⟨hA, hv⟩
    exact ⟨(a, v ∘ κ), hA, Prod.ext rfl hv.symm⟩

end Lab

/-! ### Selecting labels -/

section Sel

variable (κ : Fin r → Fin R)

/-- `(a, v) ↦ (a, v ∘ κ)` on codes. -/
def selCodes (z : Fin 1 ⊕ Fin R → M) : Fin 1 ⊕ Fin r → M :=
  Sum.elim (fun i => z (.inl i)) (fun i => z (.inr (κ i)))

omit hM in
theorem selCodes_definable (S : Set M) : S.DefinableMap LRV (selCodes (M := M) κ) := by
  rintro (i | i)
  · exact Set.DefinableFun.proj LRV
  · exact Set.DefinableFun.proj LRV

omit hM in
theorem selCodes_decode (cd : (rawMixedSpace (M := M) 1 R).domain) :
    selCodes κ cd.val = mixedValues
      ((((rawMixedSpace (M := M) 1 R).decode cd).1, ((rawMixedSpace (M := M) 1 R).decode cd).2 ∘ κ) : Mixed M 1 r) := by
  have hd := mixedValues_decode (M := M) (n := 1) (r := R) cd
  funext i
  rcases i with i | i
  · exact (congrFun hd (.inl i)).symm
  · exact (congrFun hd (.inr (κ i))).symm

/-- The selection map. -/
def selMap (S : Set M) :
    Map (DefSet.univ (rawMixedSpace (M := M) 1 R) S) (DefSet.univ (rawMixedSpace (M := M) 1 r) S) :=
  Map.ofCodes _ (fun q : Mixed M 1 R => ((q.1, q.2 ∘ κ) : Mixed M 1 r))
    (selCodes κ) (selCodes_definable κ S)
    (fun cd => (selCodes_decode κ cd) ▸ mixedValues_mem_domain _)
    (fun cd => mixedValues_injective ((mixedValues_decode _).trans (selCodes_decode κ cd)))

end Sel

section Form

variable (ι : Fin R → Option (Fin r)) (c : Fin R → RVInfinity M) (κ : Fin r → Fin R) (hκ : ∀ i, ι (κ i) = some i)
variable (hcS : ∀ j, S.DefinableFun LRV (fun _ : Fin 1 ⊕ Fin r → M => (c j).val)) (A : DefSet (rawMixedSpace (M := M) 1 r) S)
variable (ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) S))

/-- The form on the relabelled set. -/
def relabelForm : Map (relabelSet ι c hcS A) (DefSet.univ (rawGammaPresentation (M := M)) S) :=
  ω.comp (((selMap κ S).comp (Map.inclusion (fun _ _ => Set.mem_univ _ :
    (relabelSet ι c hcS A).carrier ⊆ Set.univ))).corestrict
      (fun q => ((mem_relabelSet_iff ι c κ hκ hcS A q.val.1 q.val.2).mp q.property).1))

theorem relabelForm_val (a : Fin 1 → VF M) (v : Fin R → RVInfinity M)
    (h : (a, v) ∈ (relabelSet ι c hcS A).carrier) :
    (relabelForm ι c κ hκ hcS A ω ⟨(a, v), h⟩).val =
      (ω ⟨(a, v ∘ κ), ((mem_relabelSet_iff ι c κ hκ hcS A a v).mp h).1⟩).val := rfl

end Form

/-! ### Relabelled families -/

variable {T : LRV.Substructure M} {k : ℕ}

namespace Fam

/-- **The relabelled family.** -/
def relabel (X : Fam (M := M) T k) (R : ℕ) (ι : Fin R → Option (Fin X.r)) (c : Fin R → RVInfinity M)
    (hcT : ∀ j, (T : Set M).DefinableFun LRV (fun _ : Fin 1 ⊕ Fin X.r → M => (c j).val)) (hcb : ∀ j, Values.vrv (c j) = (1 : Gamma M).val)
    (κ : Fin X.r → Fin R) (hκ : ∀ i, ι (κ i) = some i)
    (π' : Fin k → Fin R) (hπ' : ∀ j, ι (π' j) = some (X.π j)) : Fam (M := M) T k where
  r := R
  A := relabelSet ι c hcT X.A
  ω := relabelForm ι c κ hκ hcT X.A X.ω
  π := π'
  fin := fun a t => ((X.fin a t).image (labFun ι c)).subset (by
    rintro v ⟨hv, ht⟩
    obtain ⟨hA, hlab⟩ := (mem_relabelSet_iff ι c κ hκ hcT X.A a v).mp hv
    refine ⟨v ∘ κ, ⟨hA, ?_⟩, hlab.symm⟩
    rw [← ht]
    funext j
    show v (κ (X.π j)) = v (π' j)
    conv_rhs => rw [hlab]
    show _ = (ι (π' j)).elim (c (π' j)) (v ∘ κ)
    rw [hπ' j]
    rfl)
  nz := by
    intro q hq j
    obtain ⟨hA, hlab⟩ := (mem_relabelSet_iff ι c κ hκ hcT X.A q.1 q.2).mp hq
    have h := X.nz _ hA j
    have e : q.2 (π' j) = q.2 (κ (X.π j)) := by
      conv_lhs => rw [hlab]
      show (ι (π' j)).elim (c (π' j)) (q.2 ∘ κ) = _
      rw [hπ' j]
      rfl
    rw [e]
    exact h
  rvb := by
    intro a
    obtain ⟨γ, hγ⟩ := X.rvb a
    have e1 : (max γ 1)⁻¹ ≤ γ⁻¹ := inv_le_inv_iff.mpr (le_max_left _ _)
    have e2 : (max γ 1)⁻¹ ≤ (1 : Gamma M) := by
      have := inv_le_inv_iff.mpr (le_max_right γ (1 : Gamma M))
      rwa [inv_one] at this
    refine ⟨max γ 1, fun v hq j => ?_⟩
    obtain ⟨hA, hlab⟩ := (mem_relabelSet_iff ι c κ hκ hcT X.A a v).mp hq
    have hq2 : v j = (ι j).elim (c j) (v ∘ κ) := congrFun hlab j
    rcases hj : ι j with _ | i
    · rw [hq2, hj]
      show ((max γ 1)⁻¹).val ≤ Values.vrv (c j) ∧ Values.vrv (c j) ≤ (max γ 1).val
      rw [hcb j]
      exact ⟨e2, le_max_right γ (1 : Gamma M)⟩
    · rw [hq2, hj]
      have h := hγ _ hA i
      exact ⟨(show ((max γ 1)⁻¹).val ≤ (γ⁻¹).val from e1).trans h.1,
        h.2.trans (show γ.val ≤ (max γ 1).val from le_max_left _ _)⟩

end Fam

namespace Fam

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- **Relabelling does not change the fibre classes.** -/
theorem fibreCls_relabel (X : Fam (M := M) T k) (R : ℕ) (ι : Fin R → Option (Fin X.r)) (c : Fin R → RVInfinity M)
    (hcT : ∀ j, (T : Set M).DefinableFun LRV (fun _ : Fin 1 ⊕ Fin X.r → M => (c j).val)) (hcb : ∀ j, Values.vrv (c j) = (1 : Gamma M).val)
    (κ : Fin X.r → Fin R) (hκ : ∀ i, ι (κ i) = some i)
    (π' : Fin k → Fin R) (hπ' : ∀ j, ι (π' j) = some (X.π j)) (a : Fin 1 → VF M) :
    (X.relabel R ι c hcT hcb κ hκ π' hπ').fibreCls hc a = X.fibreCls hc a := by
  set Y := X.relabel R ι c hcT hcb κ hκ π' hπ' with hY
  let O' := FibreObjects.fibreObject T Y.A Y.ω a Y.π (Y.fin a) Y.nz
  let O := FibreObjects.fibreObject T X.A X.ω a X.π (X.fin a) X.nz
  show BoundedClasses.cls (objOf hc (adjoin T a) O' (Y.fibre_bounded a)) =
    BoundedClasses.cls (objOf hc (adjoin T a) O (X.fibre_bounded a))
  apply cls_eq_of_iso
  refine isoOfMap _ _ (fun v => v ∘ κ)
    (DiamondIntegral.Section4.RVCoordinateMaps.coordinate_graph_definable _ _ (chartOf hc O').domain_definable κ) ?_ ?_
  · change Set.BijOn (fun v : Fin R → M => v ∘ κ) (rawDom O') (rawDom O)
    rw [fibre_rawDom, fibre_rawDom]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t ∘ κ, ((mem_relabelSet_iff ι c κ hκ hcT X.A a t).mp ht).1, rfl⟩
    · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ he
      have h1 := ((mem_relabelSet_iff ι c κ hκ hcT X.A a t₁).mp ht₁).2
      have h2 := ((mem_relabelSet_iff ι c κ hκ hcT X.A a t₂).mp ht₂).2
      have he' : t₁ ∘ κ = t₂ ∘ κ := by
        funext i
        exact Subtype.ext (congrFun he i)
      rw [h1, h2, he']
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨rvValues (labFun ι c u), ⟨labFun ι c u, (mem_relabelSet ι c hcT X.A _).mpr ⟨(a, u), hu, rfl⟩, rfl⟩, ?_⟩
      show rvValues (labFun ι c u ∘ κ) = rvValues u
      rw [labFun_comp ι c κ hκ]
  · intro w hw
    change w ∈ rawDom O' at hw
    rw [fibre_rawDom] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    obtain ⟨hA, hlab⟩ := (mem_relabelSet_iff ι c κ hκ hcT X.A a t).mp ht
    change rawVol O' (rvValues t) * ∏ i, GammaParameters.codeValue (rawCoord O' (rvValues t) i) =
      rawVol O (rvValues (t ∘ κ)) * ∏ i, GammaParameters.codeValue (rawCoord O (rvValues (t ∘ κ)) i)
    rw [fibre_rawVol Y.A Y.ω Y.π a (Y.fin a) Y.nz t ht, fibre_rawVol X.A X.ω X.π a (X.fin a) X.nz (t ∘ κ) hA,
      fibre_rawCoord Y.A Y.ω Y.π a (Y.fin a) Y.nz t ht, fibre_rawCoord X.A X.ω X.π a (X.fin a) X.nz (t ∘ κ) hA]
    have hcoord : (fun i => rvValues t (π' i)) = fun i => rvValues (t ∘ κ) (X.π i) := by
      funext i
      show (t (π' i)).val = (t (κ (X.π i))).val
      conv_lhs => rw [hlab]
      show ((ι (π' i)).elim (c (π' i)) (t ∘ κ)).val = _
      rw [hπ' i]
      rfl
    rw [show (fun i => rvValues t (Y.π i)) = fun i => rvValues t (π' i) from rfl, hcoord]
    rfl

end Fam

end FourierSection2.Bounded
