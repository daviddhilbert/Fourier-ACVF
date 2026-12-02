import FourierSection2.BoundedCancelGlobal
import «section 7».MeasuredRVBounds

/-!
# The family of a chart schema (promotion of cancelling classes)

For a chart schema `Ω` over `T` with one parameter of sort `VF`, of degree `k`, the set

`{(z, (u, y)) | Ω is valid at z, no label of the row at z is zero, y is the value of the structural map at u}`

is definable over `T` (`ofSchemaSet_definable`). Its rows are the graphs of the structural maps of
the rows of `Ω`, on the locus `schemaLocus Ω` where `Ω` is valid and has no zero label.

* `Fam.ofSchema Ω`: this set as a family, with the volume of the row as its form and the values of
  the structural map as head-start labels. The values are bounded at each point by
  `MeasuredRVBounds.values_doublyBounded`.
* `Fam.ofSchema_fibreCls`: at a point of the locus, its fibre class is the class of the row of `Ω`.
* `exists_fam_of_class`: every class over `T⟨a⟩` is the fibre class at `a` of a family definable
  over `T` (strict form of a representative, then `promoteObj`).
* `cancel_fibrewise_cls`: **Lemma 7.14 with cancellation, in one variable**, the cancelling
  elements being arbitrary classes over `T⟨a⟩`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.Lemma714Schema DiamondIntegral.Section7.RealBase
open IntegrationInACVF.Section6

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {T : LRV.Substructure M} {k : ℕ}

omit hM in
/-- A sorted tuple is the tuple of a mixed point. -/
theorem exists_mixedTuple_eq {m r : ℕ} (w : Fin (m + r) → M)
    (hw : w ∈ sortedUniverse (Fin.append (vfs m) (rvs r))) : ∃ x : Mixed M m r, mixedTuple x = w := by
  refine ⟨(fun i => ⟨w (Fin.castAdd r i), by have := hw (Fin.castAdd r i); rwa [Fin.append_left] at this⟩,
    fun j => ⟨w (Fin.natAdd m j), by have := hw (Fin.natAdd m j); rwa [Fin.append_right] at this⟩), ?_⟩
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [mixedTuple, Fin.append_left]
    rfl
  · simp only [mixedTuple, Fin.append_right]
    rfl

variable (Ω : ChartSchema (BT T) (vfs 1) k)

/-- The points where the schema is valid and its row has no zero label. -/
def schemaLocus : Set (Fin 1 → M) :=
  {z | Ω.Valid z ∧ ∀ u : Fin Ω.arity → M, Fin.append z u ∈ Ω.domain → Proper u}

theorem schemaLocus_definable : DefinableOverBase (BT T) (vfs 1) (schemaLocus Ω) := by
  have hC := ChartSchema.proper_set_definable (B := BT T) (1 + Ω.arity) Ω.arity (Fin.append (vfs 1) (rvs Ω.arity))
    (Fin.natAdd 1)
  have h := Ω.valid_definable.inter
    (gamma_family_row_subset_definable (vfs 1) (rvs Ω.arity) Ω.domain_definable hC)
  convert h using 1
  ext z
  constructor
  · rintro ⟨hv, hnz⟩
    refine ⟨hv, hv.sorted, fun u hu => ⟨?_, Ω.domain_definable.proper _ hu⟩⟩
    show Proper (Fin.append z u ∘ Fin.natAdd 1)
    rw [ChartSchema.append_comp_natAdd]
    exact hnz u hu
  · rintro ⟨hv, -, hall⟩
    refine ⟨hv, fun u hu => ?_⟩
    have h1 : Proper (Fin.append z u ∘ Fin.natAdd 1) := (hall u hu).1
    rwa [ChartSchema.append_comp_natAdd] at h1

/-- The sorts of the labelled tuples. -/
abbrev ofSchemaSorts : Fin (1 + (Ω.arity + k)) → SortTag := Fin.append (vfs 1) (rvs (Ω.arity + k))

/-- The raw set of the family. -/
def ofSchemaRaw : Set (Fin (1 + (Ω.arity + k)) → M) :=
  {w | w ∘ Fin.castAdd (Ω.arity + k) ∈ schemaLocus Ω ∧ w ∈ sortedUniverse (ofSchemaSorts Ω)} ∩
    {w | w ∘ Fin.cast (Nat.add_assoc 1 Ω.arity k) ∈ Ω.coord ∧ w ∈ sortedUniverse (ofSchemaSorts Ω)}

theorem ofSchemaRaw_definable : DefinableOverBase (BT T) (ofSchemaSorts Ω) (ofSchemaRaw Ω) :=
  ((schemaLocus_definable Ω).preimage_real (ofSchemaSorts Ω) (Fin.castAdd (Ω.arity + k))).inter
    (Ω.coord_definable.preimage_real (ofSchemaSorts Ω) (Fin.cast (Nat.add_assoc 1 Ω.arity k)))

/-- The underlying set of the family of a chart schema. -/
def ofSchemaSet : Set (Mixed M 1 (Ω.arity + k)) := {x | mixedTuple x ∈ ofSchemaRaw Ω}

variable (hc : CanonicalStructure.IsCanonical (M := M))

include hc in
theorem ofSchemaSet_definable : (rawMixedSpace (M := M) 1 (Ω.arity + k)).Definable (T : Set M) (ofSchemaSet Ω) := by
  apply (mixedTuple_image_definable_iff _).mp
  have h := ((real_base_iff hc).mp (ofSchemaRaw_definable Ω)).1
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hw
    obtain ⟨x, rfl⟩ := exists_mixedTuple_eq w hw.1.2
    exact ⟨x, hw, rfl⟩

/-- The `u`-part of a label. -/
def uPart (v : Fin (Ω.arity + k) → RVInfinity M) : Fin Ω.arity → M := fun i => (v (Fin.castAdd k i)).val

/-- The `y`-part of a label. -/
def yPart (v : Fin (Ω.arity + k) → RVInfinity M) : Fin k → M := fun j => (v (Fin.natAdd Ω.arity j)).val

theorem rvValues_parts (v : Fin (Ω.arity + k) → RVInfinity M) :
    rvValues v = Fin.append (uPart Ω v) (yPart Ω v) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

theorem mem_ofSchemaSet (a : Fin 1 → VF M) (v : Fin (Ω.arity + k) → RVInfinity M) :
    (a, v) ∈ ofSchemaSet Ω ↔ vfValues a ∈ schemaLocus Ω ∧ Ω.coordRow (vfValues a) (uPart Ω v) (yPart Ω v) := by
  have e1 : mixedTuple ((a, v) : Mixed M 1 (Ω.arity + k)) ∘ Fin.castAdd (Ω.arity + k) = vfValues a :=
    ChartSchema.append_comp_castAdd _ _
  have e2 : mixedTuple ((a, v) : Mixed M 1 (Ω.arity + k)) ∘ Fin.cast (Nat.add_assoc 1 Ω.arity k) =
      Fin.append (Fin.append (vfValues a) (uPart Ω v)) (yPart Ω v) := by
    show Fin.append (vfValues a) (rvValues v) ∘ Fin.cast (Nat.add_assoc 1 Ω.arity k) = _
    rw [rvValues_parts]
    exact (Fin.append_assoc _ _ _).symm
  have hs : mixedTuple ((a, v) : Mixed M 1 (Ω.arity + k)) ∈ sortedUniverse (ofSchemaSorts Ω) :=
    mixedTuple_sorted (a, v)
  show (mixedTuple ((a, v) : Mixed M 1 (Ω.arity + k)) ∘ Fin.castAdd (Ω.arity + k) ∈ schemaLocus Ω ∧ _) ∧
    (mixedTuple ((a, v) : Mixed M 1 (Ω.arity + k)) ∘ Fin.cast (Nat.add_assoc 1 Ω.arity k) ∈ Ω.coord ∧ _) ↔ _
  rw [e1, e2]
  exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, hs⟩, ⟨h.2, hs⟩⟩⟩

theorem mixedTuple_cast (a : Fin 1 → VF M) (v : Fin (Ω.arity + k) → RVInfinity M) :
    mixedTuple ((a, v) : Mixed M 1 (Ω.arity + k)) ∘ Fin.cast (Nat.add_assoc 1 Ω.arity k) =
      Fin.append (Fin.append (vfValues a) (uPart Ω v)) (yPart Ω v) := by
  show Fin.append (vfValues a) (rvValues v) ∘ Fin.cast (Nat.add_assoc 1 Ω.arity k) = _
  rw [rvValues_parts]
  exact (Fin.append_assoc _ _ _).symm

/-! ### The form -/

/-- The index map reading `(z, u, c)` off a point of the graph of the form. -/
def volIdx : Fin ((1 + Ω.arity) + 1) → Fin (1 + (Ω.arity + k)) ⊕ Fin 1 :=
  Fin.append (fun i => Sum.inl (Fin.cast (Nat.add_assoc 1 Ω.arity k) (Fin.castAdd k i))) (fun _ => Sum.inr 0)

theorem volIdx_comp (z : Fin (1 + (Ω.arity + k)) ⊕ Fin 1 → M) (a : Fin 1 → VF M)
    (v : Fin (Ω.arity + k) → RVInfinity M)
    (hxe : mixedTuple ((a, v) : Mixed M 1 (Ω.arity + k)) = z ∘ Sum.inl) :
    z ∘ volIdx Ω = Fin.append (Fin.append (vfValues a) (uPart Ω v)) (fun _ : Fin 1 => z (Sum.inr 0)) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · have h1 := congrFun (mixedTuple_cast Ω a v) (Fin.castAdd k l)
    rw [Fin.append_left] at h1
    simp only [Function.comp_apply, volIdx, Fin.append_left]
    rw [← h1]
    exact (congrFun hxe _).symm
  · simp only [Function.comp_apply, volIdx, Fin.append_right]

/-- The form of the family: the volume of the row. -/
def ofSchemaForm (x : Mixed M 1 (Ω.arity + k)) : Gamma M := Ω.volAt (vfValues x.1) (uPart Ω x.2)

include hc in
theorem ofSchemaForm_definable :
    (T : Set M).Definable LRV (mixedGammaGraph (ofSchemaSet Ω) (ofSchemaForm Ω)) := by
  have hX := ((real_base_iff hc).mp (ofSchemaRaw_definable Ω)).1
  have hV := ((real_base_iff hc).mp Ω.volume_definable).1
  have h := (hX.preimage_comp (Sum.inl : Fin (1 + (Ω.arity + k)) → Fin (1 + (Ω.arity + k)) ⊕ Fin 1)).inter
    (hV.preimage_comp (volIdx Ω))
  convert h using 1
  ext z
  constructor
  · rintro ⟨hnz, ⟨a, v⟩, hx, hxe, hcode⟩
    have hm := (mem_ofSchemaSet Ω a v).mp hx
    refine ⟨?_, ?_⟩
    · show z ∘ Sum.inl ∈ ofSchemaRaw Ω
      rw [← hxe]
      exact hx
    · show z ∘ volIdx Ω ∈ Ω.volume
      rw [volIdx_comp Ω z a v hxe]
      exact (ChartSchema.volRow_iff hm.1.1 _ _).mpr ⟨hm.1.1.coord_dom hm.2, hnz, hcode⟩
  · rintro ⟨hraw, hvol⟩
    have hraw' : z ∘ Sum.inl ∈ ofSchemaRaw Ω := hraw
    obtain ⟨⟨a, v⟩, hxe⟩ := exists_mixedTuple_eq (z ∘ Sum.inl) hraw'.1.2
    have hx : (a, v) ∈ ofSchemaSet Ω := by
      show mixedTuple ((a, v) : Mixed M 1 (Ω.arity + k)) ∈ ofSchemaRaw Ω
      rw [hxe]
      exact hraw'
    have hm := (mem_ofSchemaSet Ω a v).mp hx
    have hvol' : z ∘ volIdx Ω ∈ Ω.volume := hvol
    rw [volIdx_comp Ω z a v hxe] at hvol'
    obtain ⟨-, hnz, hcode⟩ := (ChartSchema.volRow_iff hm.1.1 _ _).mp hvol'
    exact ⟨hnz, (a, v), hx, hxe, hcode⟩

/-! ### The family -/

theorem ofSchema_label_ext {v v' : Fin (Ω.arity + k) → RVInfinity M} (hu : uPart Ω v = uPart Ω v')
    (hy : yPart Ω v = yPart Ω v') : v = v' := by
  funext i
  apply Subtype.ext
  have h := rvValues_parts Ω v
  have h' := rvValues_parts Ω v'
  rw [hu, hy] at h
  exact congrFun (h.trans h'.symm) i

theorem ofSchema_fin (a : Fin 1 → VF M) (t : Fin k → RVInfinity M) :
    {v : Fin (Ω.arity + k) → RVInfinity M | (a, v) ∈ ofSchemaSet Ω ∧ v ∘ Fin.natAdd Ω.arity = t}.Finite := by
  by_cases hz : vfValues a ∈ schemaLocus Ω
  · refine Set.Finite.of_finite_image
      ((ChartSchema.coordAt_finite_fibres hz.1 (rvValues t)).subset ?_) ?_ (f := uPart Ω)
    · rintro _ ⟨v, ⟨hv, ht⟩, rfl⟩
      have hm := (mem_ofSchemaSet Ω a v).mp hv
      have hy : yPart Ω v = rvValues t := by
        funext j
        exact congrArg Subtype.val (congrFun ht j)
      rw [hy] at hm
      exact (ChartSchema.coordRow_iff hz.1 _ _).mp hm.2
    · rintro v ⟨-, ht⟩ v' ⟨-, ht'⟩ hu
      refine ofSchema_label_ext Ω hu ?_
      funext j
      exact congrArg Subtype.val ((congrFun ht j).trans (congrFun ht' j).symm)
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro v ⟨hv, -⟩
    exact (hz ((mem_ofSchemaSet Ω a v).mp hv).1).elim

theorem ofSchema_nz (q : Mixed M 1 (Ω.arity + k)) (hq : q ∈ ofSchemaSet Ω) (j : Fin k) :
    (q.2 (Fin.natAdd Ω.arity j)).val ≠ iRVZero := by
  obtain ⟨a, v⟩ := q
  have hm := (mem_ofSchemaSet Ω a v).mp hq
  exact (hm.1.1.proper _ _ hm.2 j).2

variable (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hsmall : Cardinal.mk (T : Set M) < κ)
variable (hΓ : NontrivialDefinableGamma (⟨(T : Set M), ∅⟩ : ParameterBase M))

include hc h00 hκ hs hsmall hΓ in
theorem ofSchema_rvb (a : Fin 1 → VF M) :
    ∃ γ : Gamma M, ∀ v : Fin (Ω.arity + k) → RVInfinity M, (a, v) ∈ ofSchemaSet Ω → ∀ i,
      (γ⁻¹).val ≤ Values.vrv (v i) ∧ Values.vrv (v i) ≤ γ.val := by
  by_cases hz : vfValues a ∈ schemaLocus Ω
  · obtain ⟨hval, hnz⟩ := hz
    obtain ⟨lo, hi, hb⟩ := hval.bounded
    have hbd := ChartSchema.toChart_domainBounded hval
    have hΓz : NontrivialDefinableGamma (⟨(T : Set M) ∪ Set.range (vfValues a), ∅⟩ : ParameterBase M) :=
      hΓ.mono Set.subset_union_left (Set.Subset.refl _)
    obtain ⟨β, hβ⟩ := MeasuredRVBounds.values_doublyBounded hc h00 lin hκ.le hs
      (small_baseAt_real hκ hsmall a) hΓz (Ω.toChart (vfValues a) hval) hbd
      (fun x hx i => hnz x hx i)
    refine ⟨max (max hi lo⁻¹) β, fun v hv i => ?_⟩
    have hm := (mem_ofSchemaSet Ω a v).mp hv
    have hrow : uPart Ω v ∈ Ω.row (vfValues a) := hval.coord_dom hm.2
    have key : ∀ (δ : Gamma M), δ ≤ max (max hi lo⁻¹) β → ∀ c : Values.GammaTop (M := M),
        (δ⁻¹).val ≤ c ∧ c ≤ δ.val → ((max (max hi lo⁻¹) β)⁻¹).val ≤ c ∧ c ≤ (max (max hi lo⁻¹) β).val :=
      fun δ hδ c hc' => ⟨(show ((max (max hi lo⁻¹) β)⁻¹).val ≤ (δ⁻¹).val from inv_le_inv_iff.mpr hδ).trans hc'.1,
        hc'.2.trans (show δ.val ≤ (max (max hi lo⁻¹) β).val from hδ)⟩
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · have hn : NonzeroRV (uPart Ω v l) := hnz _ hrow l
      obtain ⟨h1, h2⟩ := hb _ hrow l hn
      have hne : v (Fin.castAdd k l) ≠ rvZero M := fun h => hn.2 (congrArg Subtype.val h)
      have hcv := nonzero_rv_codeValue_val (v (Fin.castAdd k l)) hne
      refine key (max hi lo⁻¹) (le_max_left _ _) _ ?_
      rw [← hcv]
      constructor
      · have e1 : (max hi lo⁻¹)⁻¹ ≤ lo := by
          calc (max hi lo⁻¹)⁻¹ ≤ (lo⁻¹)⁻¹ := inv_le_inv_iff.mpr (le_max_right _ _)
            _ = lo := inv_inv lo
        exact e1.trans h1
      · exact h2.trans (le_max_left _ _)
    · have hy : Ω.coordAt (vfValues a) (uPart Ω v) = yPart Ω v := ((ChartSchema.coordRow_iff hval _ _).mp hm.2).2
      let x : (MeasuredRVBridge.toObject hc (Ω.toChart (vfValues a) hval)).domain :=
        ⟨fun i => v (Fin.castAdd k i), hrow⟩
      have hx := MeasuredRVBridge.toObject_value hc (Ω.toChart (vfValues a) hval) x
      have hxv : (MeasuredRVBridge.toObject hc (Ω.toChart (vfValues a) hval)).value x l = v (Fin.natAdd Ω.arity l) := by
        apply Subtype.ext
        have h1 := congrFun hx l
        have h2 := congrFun hy l
        exact h1.trans h2
      have hb2 := hβ _ ⟨x, rfl⟩ l
      rw [hxv] at hb2
      exact key β (le_max_right _ _) _ hb2
  · exact ⟨1, fun v hv => (hz ((mem_ofSchemaSet Ω a v).mp hv).1).elim⟩

/-- **The family of a chart schema.** -/
def Fam.ofSchema : Fam (M := M) T k where
  r := Ω.arity + k
  A := ⟨ofSchemaSet Ω, ofSchemaSet_definable Ω hc⟩
  ω := gammaFormMap ⟨ofSchemaSet Ω, ofSchemaSet_definable Ω hc⟩ (ofSchemaForm Ω) (ofSchemaForm_definable Ω hc)
  π := Fin.natAdd Ω.arity
  fin := ofSchema_fin Ω
  nz := ofSchema_nz Ω
  rvb := ofSchema_rvb Ω hc h00 hκ hs hsmall hΓ

/-! ### The fibre class -/

include hc h00 hκ hs hsmall hΓ in
/-- **The fibre class of the family of a chart schema** at a point of the locus is the class of
the row of the schema. -/
theorem Fam.ofSchema_fibreCls (a : Fin 1 → VF M) (hz : vfValues a ∈ schemaLocus Ω) :
    (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).fibreCls hc a =
      BoundedClasses.cls (Lemma714Schema.extObj (C := BT (adjoin T a)) (baseAt_adjoin_real a)
        (baseAt_adjoin_gamma a) Ω hz.1) := by
  obtain ⟨hval, hnz⟩ := hz
  apply cls_eq_of_iso
  refine isoOfMap _ _ (fun w : Fin (Ω.arity + k) → M => fun i => w (Fin.castAdd k i))
    (DiamondIntegral.Section4.RVCoordinateMaps.coordinate_graph_definable _ _
      (chartOf hc (FibreObjects.fibreObject T (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).A
        (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).ω a (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).π
        ((Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).fin a) (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).nz)).domain_definable
      (Fin.castAdd k)) ?_ ?_
  · change Set.BijOn (fun w : Fin (Ω.arity + k) → M => fun i => w (Fin.castAdd k i))
      (rawDom (FibreObjects.fibreObject T (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).A
        (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).ω a (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).π
        ((Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).fin a) (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).nz))
      (Ω.row (vfValues a))
    rw [fibre_rawDom]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hval.coord_dom ((mem_ofSchemaSet Ω a t).mp ht).2
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ he
      have hu : uPart Ω t = uPart Ω t' := he
      have h1 := ((ChartSchema.coordRow_iff hval _ _).mp ((mem_ofSchemaSet Ω a t).mp ht).2).2
      have h2 := ((ChartSchema.coordRow_iff hval _ _).mp ((mem_ofSchemaSet Ω a t').mp ht').2).2
      have hy : yPart Ω t = yPart Ω t' := by rw [← h1, ← h2, hu]
      exact congrArg rvValues (ofSchema_label_ext Ω hu hy)
    · intro u hu
      have hco := ChartSchema.coordRow_coordAt hval hu
      have hprop := hval.proper _ _ hco
      have hsort : ∀ i, iRV (Fin.append u (Ω.coordAt (vfValues a) u) i) := by
        intro i
        refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · rw [Fin.append_left]
          exact ChartSchema.row_rv hu l
        · rw [Fin.append_right]
          exact (hprop l).1
      let t : Fin (Ω.arity + k) → RVInfinity M := fun i => ⟨Fin.append u (Ω.coordAt (vfValues a) u) i, hsort i⟩
      have hut : uPart Ω t = u := funext fun l => by
        show Fin.append u (Ω.coordAt (vfValues a) u) (Fin.castAdd k l) = u l
        rw [Fin.append_left]
      have hyt : yPart Ω t = Ω.coordAt (vfValues a) u := funext fun l => by
        show Fin.append u (Ω.coordAt (vfValues a) u) (Fin.natAdd Ω.arity l) = _
        rw [Fin.append_right]
      refine ⟨rvValues t, ⟨t, (mem_ofSchemaSet Ω a t).mpr ⟨⟨hval, hnz⟩, by rw [hut, hyt]; exact hco⟩, rfl⟩, hut⟩
  · intro w hw
    have hw' : w ∈ rawDom (FibreObjects.fibreObject T (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).A
        (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).ω a (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).π
        ((Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).fin a) (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).nz) := hw
    rw [fibre_rawDom] at hw'
    obtain ⟨t, ht, rfl⟩ := hw'
    change rawVol (FibreObjects.fibreObject T (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).A
          (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).ω a (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).π
          ((Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).fin a) (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).nz) (rvValues t) *
        ∏ i, GammaParameters.codeValue (rawCoord (FibreObjects.fibreObject T (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).A
          (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).ω a (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).π
          ((Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).fin a) (Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ).nz) (rvValues t) i) =
      (extChart (C := BT (adjoin T a)) (baseAt_adjoin_real a) (baseAt_adjoin_gamma a) Ω hval).correctedWeight
        (uPart Ω t)
    rw [fibre_rawVol _ _ _ a _ _ t ht, fibre_rawCoord _ _ _ a _ _ t ht, extChart_weight]
    have hy := ((ChartSchema.coordRow_iff hval _ _).mp ((mem_ofSchemaSet Ω a t).mp ht).2).2
    show Ω.volAt (vfValues a) (uPart Ω t) * ∏ i, GammaParameters.codeValue (yPart Ω t i) =
      Ω.volAt (vfValues a) (uPart Ω t) * ∏ i, GammaParameters.codeValue (Ω.coordAt (vfValues a) (uPart Ω t) i)
    rw [hy]

omit Ω in
include hc h00 hκ hs hsmall hΓ in
/-- **Promotion of a class.** Every class of `μRV^db[k]` over `T⟨a⟩` is the fibre class at `a` of a
family that is definable over `T`. -/
theorem exists_fam_of_class (a : Fin 1 → VF M) (w : Cls (BT (adjoin T a)) k) :
    ∃ U : Fam (M := M) T k, U.fibreCls hc a = w := by
  obtain ⟨c, rfl⟩ := cls_surjective w
  have hza : ∀ i, sortEval (vfs 1 i) (vfValues a i) := fun i => (a i).property
  have hreal := small_baseAt_real hκ hsmall a
  have hgamma := small_baseAt_gamma (M := M) hκ (T : Set M) (vfValues a)
  let Ω : ChartSchema (BT T) (vfs 1) k :=
    promoteObj hza (promotable_adjoin hc T a) hκ.le hs hreal hgamma (StrictCharts.strictObj h00 c)
  have hval : Ω.Valid (vfValues a) :=
    promoteObj_valid hza (promotable_adjoin hc T a) hκ.le hs hreal hgamma (StrictCharts.strictObj h00 c)
  have hrow : Ω.row (vfValues a) = (StrictCharts.strictChart h00 c.toChart).domain :=
    promoteChart_row hza (promotable_adjoin hc T a) _ _
  have hloc : vfValues a ∈ schemaLocus Ω := by
    refine ⟨hval, fun u hu => ?_⟩
    have hu' : u ∈ Ω.row (vfValues a) := hu
    rw [hrow] at hu'
    exact fun i => StrictCharts.strictChart_infinityFree h00 c.toChart u hu' i
  refine ⟨Fam.ofSchema Ω hc h00 hκ hs hsmall hΓ, ?_⟩
  rw [Fam.ofSchema_fibreCls Ω hc h00 hκ hs hsmall hΓ a hloc, ← StrictCharts.cls_strictObj h00 c]
  exact (cls_eq_of_iso (promoteChart_iso (baseAt_adjoin_real a) (baseAt_adjoin_gamma a) hza
    (promotable_adjoin hc T a) (StrictCharts.strictChart h00 c.toChart) _ hval)).symm

/-! ### Lemma 7.14 with cancellation, with classes as cancelling elements -/

section Classes

variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (sp : Supp (G := G) T κ) {j : ℕ}

include hc h00 hκ hs hv sp in
/-- **Lemma 7.14 with cancellation, in one variable.** Let `Xb`, `Yb` be head-start families in one
variable, of degree `1 + j`, over `T`. Suppose that for every point `a` the classes of the fibres
`[Xb_a]` and `[Yb_a]` are `μIsp^db`-related over `T⟨a⟩` after adding one class. If `T` has points of
value above any named value, then the contraction classes of `Xb` and `Yb` are `μIsp^db`-related
over `T` after adding one class. -/
theorem cancel_fibrewise_cls (Xb Yb : HS (G := G) T 0 (1 + j))
    (h : ∀ a : Fin 1 → VF M, ∃ w : Cls (BT (adjoin T a)) (1 + j),
      IspRel (Xb.fibreCls hc a + w) (Yb.fibreCls hc a + w))
    (hpt : ∀ γ : Gamma M, GammaNamed (T : Set M) γ →
      ∃ (e : VF M) (_ : e ≠ 0), e.val ∈ (T : Set M) ∧ γ.val < vfValue e) :
    ∃ Wc : Cls (BT T) (0 + 1 + (1 + j)), ∀ (FX : NormalizedMeasuredContraction (G := G) Xb.A Xb.ω 1)
      (FY : NormalizedMeasuredContraction (G := G) Yb.A Yb.ω 1),
      IspRel (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ FX Xb.π Xb.fin + Wc)
        (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ FY Yb.π Yb.fin + Wc) := by
  refine cancel_fibrewise hc h00 hκ hs hv sp Xb Yb (fun a => ?_) hpt
  obtain ⟨w, hw⟩ := h a
  obtain ⟨U, rfl⟩ := exists_fam_of_class hc h00 hκ hs sp.hsmall sp.hΓ a w
  exact ⟨U, hw⟩

end Classes

end FourierSection2.Bounded
