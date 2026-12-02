import FourierSection5.BoundedNested
import FourierSection2.BoundedScalar

/-!
# Section 5 over `KRC^⋄`: injectivity of the base change under a point of large value; Lemma 5.2 in the paper's form

**The escape property of `KCC^⋄`** (`Escape.kccEscape`): over every setting `T`, a nonzero element of `KCC^⋄(T)`
stays nonzero after adjoining some point `ε` whose value lies above every radius definable over `T`. With
`BoundedNested` this gives Lemma 5.2 in the paper's form over every base.

The argument for `KRC^⋄` (`Escape.krc_escape`). If `[P] = [Q]` in `KRC^⋄` over `U⟨ε⟩` for every nonzero `ε` of value above
`Γ(U)`, consider the objects `𝔐 × P` and `𝔐 × Q` over `U`: their fibres agree at every point of that type. Section 2's
proof of Lemma A turns an equality of fibres at a point into a witness schema valid at that point, and the set where a
schema is valid is definable over `U`. Compactness over the type of the point (`Escape.type_cover`) gives finitely many
conditions `|a| < |t|`, `t` in `U`, under which a schema is valid; a nonzero point `e` of `U` below these `t` satisfies
them, so the fibres agree at `e` (`Escape.fibrewise_type`), and the base change to `U⟨e⟩ = U` is injective.
For `KCC^⋄ = fn^b(Ω) ⧸ fn^b(VF/𝒪)` (`Escape.kccEscape`): a nonzero class is a function `f` with `f(d) ≠ f(d')` for some
`d - d' ∈ 𝒪`; the values split into an even and an odd part (`exists_parts`, `toKRC_parity`), and `krc_escape` applies
over `T⟨d, d'⟩` to the part that does not vanish.

* `Escape.type_cover`, **`Escape.fibrewise_type`**, `Escape.valueAt_openDisc_mem`, **`Escape.krc_escape`**,
  `Escape.krc_escape_sum`, **`Escape.kccEscape`**.
* **`Dist.val_eq_of_ball_paper`** (Lemma 5.2 on a polydisc), **`Dist.lemma_5_2_paper`** (Lemma 5.2 in the paper's form),
  **`Dist.lemma_5_13_essential_paper`** (Lemma 5.13, second assertion, in the paper's form),
  **`Dist.supportIn_of_vanish_paper`** (a radius `γ ∈ Γ(S)` outside of which every point is inessential bounds the
  support in the sense of Definition 5.11).

The hypotheses are equalities of values `𝔡₁(b, δ) = 𝔡₂(b, δ)` over every setting containing `S`, the point `b` and a
name of `δ` (the points that occur in the equation), as in the statements of `BoundedPartition`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondStandardContraction DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.Lemma714Reduce
open DiamondIntegral.Section7.FibreObjects DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.Lemma714Schema DiamondIntegral.Section7.RealBase
open DiamondIntegral.Section7.StageBaseChange DiamondIntegral.Section7.DiamondRing
open IntegrationInACVF.Section6
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd.Escape

variable {M : Type} [LRV.Structure M]

/-- **Compactness for a cover of a type.** If every tuple satisfying all the sets `D j` (definable over a small set `P`)
lies in one of the sets `V i` (definable over `P`), then every tuple satisfying finitely many of the `D j` lies in one of
the `V i`. -/
theorem type_cover {κ : Cardinal} (hs : Saturated M κ) (P : Set M) (hP : Cardinal.mk P < κ) {n : ℕ} {ι I : Type}
    (D : ι → Set (Fin n → M)) (hD : ∀ j, P.Definable LRV (D j)) (V : I → Set (Fin n → M))
    (hV : ∀ i, P.Definable LRV (V i)) (hcov : ∀ z, (∀ j, z ∈ D j) → ∃ i, z ∈ V i) :
    ∃ J₀ : Finset ι, ∀ z, (∀ j ∈ J₀, z ∈ D j) → ∃ i, z ∈ V i := by
  choose θ hθ using fun j => raw_definable_formula_tuple (hD j)
  choose ψ hψ using fun i => raw_definable_formula_tuple (hV i)
  let p : Set (LRV.BoundedFormula P n) := Set.range θ ∪ Set.range fun i => (ψ i).not
  have hp : ¬ ∃ z : Fin n → M, ∀ φ ∈ p, φ.Realize Subtype.val z := by
    rintro ⟨z, hz⟩
    obtain ⟨i, hi⟩ := hcov z fun j => (hθ j z).mp (hz (θ j) (Or.inl ⟨j, rfl⟩))
    exact (BoundedFormula.realize_not.mp (hz (ψ i).not (Or.inr ⟨i, rfl⟩))) ((hψ i z).mpr hi)
  obtain ⟨l, hl, hbad⟩ := hs.finite_inconsistent Subtype.val hP p hp
  let jOf : LRV.BoundedFormula P n → Option ι := fun φ => if h : ∃ j, θ j = φ then some (Classical.choose h) else none
  refine ⟨(l.filterMap jOf).toFinset, fun z hz => ?_⟩
  by_contra hno
  push Not at hno
  apply hbad
  refine ⟨z, fun φ hφ => ?_⟩
  rcases hl φ hφ with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · have hex : ∃ j', θ j' = θ j := ⟨j, rfl⟩
    have hj' : Classical.choose hex ∈ (l.filterMap jOf).toFinset :=
      List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨θ j, hφ, by simp only [jOf, hex, dite_true]⟩)
    rw [← Classical.choose_spec hex, hθ]
    exact hz _ hj'
  · rw [BoundedFormula.realize_not, hψ]
    exact hno i

variable [M ⊨ Axioms.ACVF]

/-- **The fibrewise principle near `0`.** Let `X`, `Y` be objects of degree `1 + k` over a setting `S` whose bases at
points transfer to `S⟨a⟩`. If the fibres `X_a` and `Y_a` have the same class in `KRC^⋄` over `S⟨a⟩` for every nonzero
point `a` of value above `Γ(S)`, then for some nonzero point `e` of the base, below a given one, the fibres at `e` have
the same class, up to a power of `u`. Proof: the type-version of Section 2's covering argument for Lemma A (witness
schemas, whose validity sets are definable over the base, and compactness over the type of `a`). -/
theorem fibrewise_type (S : Setting M)
    (htr : ∀ a : Fin 1 → VF M, Transfer (BT (S.extendVF a).C.base) (BT (adjoin S.C.base a)))
    {k : ℕ} (X Y : VFObject (M := M) (S.C.base : Set M) (1 + k))
    (h : ∀ a : Fin 1 → VF M, a 0 ≠ 0 →
      (∀ t : VF M, t ≠ 0 → t.val ∈ (S.C.base : Set M) → Valued.v (a 0) < Valued.v t) →
      Bounded.toKRC S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) (Bounded.cls S.hc (S.fibreAt X a)) =
        Bounded.toKRC S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) (Bounded.cls S.hc (S.fibreAt Y a)))
    (t₀ : VF M) (ht₀ : t₀ ≠ 0) (ht₀S : t₀.val ∈ (S.C.base : Set M)) :
    ∃ e : VF M, e ≠ 0 ∧ e.val ∈ (S.C.base : Set M) ∧ Valued.v e < Valued.v t₀ ∧ ∃ N : ℕ,
      (Bounded.cls S.hc (S.fibreAt X (fun _ : Fin 1 => e)) :
          Bounded.KD S.hc (ModelValueGroup M) ((S.extendVF (fun _ : Fin 1 => e)).C.base : Set M)) *
          Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF (fun _ : Fin 1 => e)).C.base : Set M) ^ (N + 1) =
        Bounded.cls S.hc (S.fibreAt Y (fun _ : Fin 1 => e)) *
          Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF (fun _ : Fin 1 => e)).C.base : Set M) ^ (N + 1) := by
  have hE : ∀ (N : ℕ) (a : Fin 1 → VF M),
      Bounded.SliceCancel S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp
          (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj X N))
          (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj Y N))
          a ↔
        (Bounded.cls S.hc (S.fibreAt X a) : Bounded.KD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M)) *
            Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) ^ (N + 1) =
          Bounded.cls S.hc (S.fibreAt Y a) *
            Bounded.uD S.hc (ModelValueGroup M) ((S.extendVF a).C.base : Set M) ^ (N + 1) := by
    intro N a
    rw [Bounded.hsVF_sliceCancel_iff, S.vfSliceCancel_iff _ _ a (htr a), S.cls_sliceAt_stabObj X N a,
      S.cls_sliceAt_stabObj Y N a]
  choose Y₁ Y₂ hY using fun N => Bounded.relContr_pair S.hc S.C.model00 S.C.uncountable S.C.saturated
    modelValued_compatible S.supp S.hdcl
    (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj X N))
    (Bounded.hsVF S.hc S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible S.supp (S.stabObj Y N))
  have hsmall := S.supp.hsmall
  let jj : ℕ → ℕ := fun N => ((1 + k) + Bounded.uDeg 0 N) + 0
  let FX : ∀ N, Bounded.Fam (M := M) S.C.base (1 + jj N) := fun N => (Y₁ N).toFam
  let FY : ∀ N, Bounded.Fam (M := M) S.C.base (1 + jj N) := fun N => (Y₂ N).toFam
  let SX : ∀ N, Bounded.Fam (M := M) S.C.base (1 + jj N) → ChartSchema (BT S.C.base) (vfs 1) (1 + jj N) :=
    fun N U => ((FX N).tunion U S.C.model00).schema S.hc S.C.uncountable S.C.saturated hsmall
  let SY : ∀ N, Bounded.Fam (M := M) S.C.base (1 + jj N) → ChartSchema (BT S.C.base) (vfs 1) (1 + jj N) :=
    fun N U => ((FY N).tunion U S.C.model00).schema S.hc S.C.uncountable S.C.saturated hsmall
  let I := Σ N, Σ U : Bounded.Fam (M := M) S.C.base (1 + jj N), WitnessSchema (SX N U) (SY N U)
  have hrel : ∀ (N : ℕ) (U : Bounded.Fam (M := M) S.C.base (1 + jj N)) (a : Fin 1 → VF M),
      IspRel ((FX N).fibreCls S.hc a + U.fibreCls S.hc a) ((FY N).fibreCls S.hc a + U.fibreCls S.hc a) ↔
        IspRel (BoundedClasses.cls (Lemma714Schema.extObj (C := BT (adjoin S.C.base a)) (baseAt_adjoin_real a)
            (baseAt_adjoin_gamma a) (SX N U)
            (((FX N).tunion U S.C.model00).schema_valid S.hc S.C.uncountable S.C.saturated hsmall a)))
          (BoundedClasses.cls (Lemma714Schema.extObj (C := BT (adjoin S.C.base a)) (baseAt_adjoin_real a)
            (baseAt_adjoin_gamma a) (SY N U)
            (((FY N).tunion U S.C.model00).schema_valid S.hc S.C.uncountable S.C.saturated hsmall a))) := by
    intro N U a
    rw [← Bounded.Fam.fibreCls_tunion (FX N) U S.C.model00 S.hc a,
      ← Bounded.Fam.fibreCls_tunion (FY N) U S.C.model00 S.hc a,
      Bounded.Fam.fibreCls_eq S.hc S.C.uncountable S.C.saturated hsmall ((FX N).tunion U S.C.model00) a,
      Bounded.Fam.fibreCls_eq S.hc S.C.uncountable S.C.saturated hsmall ((FY N).tunion U S.C.model00) a]
  -- the type of the nonzero points of value above `Γ(S)`
  let ιt := {t : VF M // t ≠ 0 ∧ t.val ∈ (S.C.base : Set M)}
  let D : ιt → Set (Fin 1 → M) := fun t =>
    vfValues '' ballV (fun _ : Fin 1 => (0 : VF M)) t.1 ∩ {z | z 0 ≠ (0 : VF M).val}
  have hD : ∀ t, (S.C.base : Set M).Definable LRV (D t) := by
    intro t
    refine Set.Definable.inter ?_ ?_
    · rw [ballV_eq _ t.2.1]
      exact vfBall_definable _ (fun _ => S.zero_mem_base) (S.finiteValue_named_of_mem t.1 t.2.1 t.2.2)
    · have h0 : (S.C.base : Set M).Definable LRV {z : Fin 1 → M | z 0 = (0 : VF M).val} :=
        Bounded.definable₁_of_mem S.zero_mem_base
      exact h0.compl
  let Vs : I → Set (Fin 1 → M) := fun i => {z | i.2.2.Valid z}
  have hVs : ∀ i, (S.C.base : Set M).Definable LRV (Vs i) := fun i =>
    ((real_base_iff S.hc).mp i.2.2.valid_definable).1
  have hcov : ∀ z, (∀ t, z ∈ D t) → ∃ i, z ∈ Vs i := by
    intro z hz
    obtain ⟨⟨a, -, rfl⟩, hz0⟩ := hz ⟨1, one_ne_zero, S.one_mem_base⟩
    have ha0 : a 0 ≠ 0 := fun h0 => hz0 (by show (a 0).val = (0 : VF M).val; rw [h0])
    have hp : ∀ t : VF M, t ≠ 0 → t.val ∈ (S.C.base : Set M) → Valued.v (a 0) < Valued.v t := by
      intro t ht0 htS
      obtain ⟨⟨a', ha', hav⟩, -⟩ := hz ⟨t, ht0, htS⟩
      have e := vfValues_injective hav
      subst e
      simpa using ha' 0
    obtain ⟨N, hN⟩ := (Bounded.toKRC_cls_eq_iff S.hc (ModelValueGroup M) _ _).mp (h a ha0 hp)
    have hSC := (hE N a).mpr (by
      rw [pow_succ, ← mul_assoc, ← mul_assoc, mul_comm _ (_ ^ N), hN, mul_comm (_ ^ N)])
    obtain ⟨w', hw'⟩ := (hY N a).mp hSC
    obtain ⟨U, rfl⟩ := Bounded.exists_fam_of_class S.hc S.C.model00 S.C.uncountable S.C.saturated hsmall
      S.supp.hΓ a w'
    obtain ⟨W, hW⟩ := promoteWitness (baseAt_adjoin_real a) (baseAt_adjoin_gamma a)
      (show ∀ l, sortEval (vfs 1 l) (vfValues a l) from fun l => (a l).property)
      (promotable_adjoin S.hc S.C.base a) S.C.uncountable.le S.C.saturated
      (small_baseAt_real S.C.uncountable hsmall a) (small_baseAt_gamma S.C.uncountable _ _)
      (((FX N).tunion U S.C.model00).schema_valid S.hc S.C.uncountable S.C.saturated hsmall a)
      (((FY N).tunion U S.C.model00).schema_valid S.hc S.C.uncountable S.C.saturated hsmall a)
      ((hrel N U a).mp hw')
    exact ⟨⟨N, U, W⟩, hW⟩
  obtain ⟨J₀, hJ₀⟩ := type_cover S.C.saturated (S.C.base : Set M) S.C.small D hD Vs hVs hcov
  obtain ⟨e, he0, heS, -, heZ⟩ := Nested.exists_pt_below S 1 (Bounded.gammaNamed_one S.hc _)
    (insert t₀ (J₀.image Subtype.val)) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨ht₀, ht₀S⟩
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
        exact t.2)
  have hmem : ∀ t ∈ J₀, vfValues (fun _ : Fin 1 => e) ∈ D t := fun t ht =>
    ⟨⟨fun _ => e, fun _ => by
        rw [sub_zero]; exact heZ t.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)), rfl⟩,
      fun h0 => he0 (Subtype.ext h0)⟩
  obtain ⟨⟨N, U, W⟩, hW⟩ := hJ₀ _ hmem
  refine ⟨e, he0, heS, heZ t₀ (Finset.mem_insert_self _ _), N, ?_⟩
  have hIsp := (hrel N U (fun _ => e)).mpr
    (FourierSection2.Realize.ispRel_extObj (baseAt_adjoin_real _) (baseAt_adjoin_gamma _) W hW _ _)
  exact (hE N _).mp ((hY N _).mpr ⟨_, hIsp⟩)

local notation "G" => ModelValueGroup M

/-- The fibre of the open disc `𝔬(0, γ)` at a point of the disc is the point, so its value is `1`. -/
theorem valueAt_openDisc_mem {S : Set M} (hc : CanonicalStructure.IsCanonical (M := M)) {γ : Gamma M}
    (hγ : Bounded.GammaNamed S γ) (a : Fin 1 → VF M) (ha : γ.val < vfValue (a 0)) :
    Bounded.valueAt hc G (n := 1) (k := 0) (Bounded.openDiscObject hc hγ) a = 1 := by
  have e : Bounded.fibreObject (n := 1) (k := 0) (Bounded.openDiscObject hc hγ) a =
      Bounded.pointObject hc (Bounded.adjoinPt S a) := by
    refine Bounded.obj_ext rfl (fun p => ?_) (fun p _ _ => rfl)
    show γ.val < vfValue (Fin.append a p.1 0) ↔ _
    have h0 : Fin.append a p.1 (0 : Fin (1 + 0)) = a 0 := rfl
    rw [h0]
    exact ⟨fun _ => Set.mem_univ _, fun _ => ha⟩
  show Bounded.toKRC hc G _ (Bounded.cls hc (Bounded.fibreObject (n := 1) (k := 0) (Bounded.openDiscObject hc hγ) a)) = 1
  rw [e]
  show Bounded.toKRC hc G _ (ringClass G hc _ _) = 1
  rw [ringClass_one, map_one]

/-- **Escape in `KRC^⋄`.** Let `P`, `Q` be objects of one degree over a setting `U`. If `[P] = [Q]` in `KRC^⋄` over
`U⟨ε⟩` for every nonzero point `ε` of value above `Γ(U)`, then `[P] = [Q]` in `KRC^⋄` over `U`. Proof: the fibres of
`𝔐 × P` and `𝔐 × Q` at such points have equal classes; by `fibrewise_type` the fibres at some nonzero point `e` of the
base agree, and the base change to `U⟨e⟩` is injective since `e ∈ U`. -/
theorem krc_escape (U : Setting M) {d : ℕ} (P Q : VFObject (M := M) (U.C.base : Set M) d)
    (h : ∀ ε : VF M, ε ≠ 0 → (∀ t : VF M, t ≠ 0 → t.val ∈ (U.C.base : Set M) → Valued.v ε < Valued.v t) →
      Bounded.baseChangeKRC U.hc G (base_subset_ext0 U (fun _ : Fin 1 => ε))
          (Bounded.toKRC U.hc G (U.C.base : Set M) (Bounded.cls U.hc P)) =
        Bounded.baseChangeKRC U.hc G (base_subset_ext0 U (fun _ : Fin 1 => ε))
          (Bounded.toKRC U.hc G (U.C.base : Set M) (Bounded.cls U.hc Q))) :
    Bounded.toKRC U.hc G (U.C.base : Set M) (Bounded.cls U.hc P) =
      Bounded.toKRC U.hc G (U.C.base : Set M) (Bounded.cls U.hc Q) := by
  let B : VFObject (M := M) (U.C.base : Set M) (1 + 0) :=
    Bounded.openDiscObject U.hc (Bounded.gammaNamed_one U.hc (U.C.base : Set M))
  have hval : ∀ (Z : VFObject (M := M) (U.C.base : Set M) d) (a : Fin 1 → VF M), Valued.v (a 0) < 1 →
      Bounded.toKRC U.hc G ((U.reduce.extendVF a).C.base : Set M)
          (Bounded.cls U.hc (U.reduce.fibreAt (Bounded.mulObj U.hc (n := 1) (k := 0) B Z) a)) =
        Bounded.baseChangeKRC U.hc G (base_subset_ext0 U a)
          (Bounded.toKRC U.hc G (U.C.base : Set M) (Bounded.cls U.hc Z)) := by
    intro Z a ha
    have ha' : (1 : Gamma M).val < vfValue (a 0) := by
      rw [← vfValue_one']; exact (vlt_iff 1 _).mpr (by rwa [map_one])
    unfold Setting.fibreAt
    rw [← Bounded.baseChange_cls, ← Bounded.baseChangeKRC_toKRC]
    change Bounded.baseChangeKRC _ _ _ (Bounded.valueAt U.hc G (Bounded.mulObj U.hc (n := 1) (k := 0) B Z) a) = _
    rw [Bounded.valueAt_mulObj, valueAt_openDisc_mem U.hc _ a ha', one_mul, baseChangeKRC_baseChangeKRC]
  obtain ⟨e, he0, heS, he1, N, hN⟩ := fibrewise_type U.reduce (fun a => U.reduce_transfer a)
    (Bounded.mulObj U.hc (n := 1) (k := 0) B P) (Bounded.mulObj U.hc (n := 1) (k := 0) B Q)
    (fun a ha0 hp => by
      have ha1 : Valued.v (a 0) < 1 := by simpa using hp 1 one_ne_zero U.one_mem_base
      rw [hval P a ha1, hval Q a ha1]
      have hfa : a = fun _ : Fin 1 => a 0 := funext fun i => by rw [Subsingleton.elim i 0]
      have := h (a 0) ha0 hp
      rw [hfa]
      exact this) 1 one_ne_zero U.one_mem_base
  have he1' : Valued.v e < 1 := by simpa using he1
  have hk : Bounded.toKRC U.hc G ((U.reduce.extendVF (fun _ : Fin 1 => e)).C.base : Set M)
        (Bounded.cls U.hc (U.reduce.fibreAt (Bounded.mulObj U.hc (n := 1) (k := 0) B P) (fun _ : Fin 1 => e))) =
      Bounded.toKRC U.hc G ((U.reduce.extendVF (fun _ : Fin 1 => e)).C.base : Set M)
        (Bounded.cls U.hc (U.reduce.fibreAt (Bounded.mulObj U.hc (n := 1) (k := 0) B Q) (fun _ : Fin 1 => e))) :=
    (Bounded.toKRC_cls_eq_iff U.hc G _ _).mpr ⟨N + 1, by rw [mul_comm, hN, mul_comm]⟩
  rw [hval P _ he1', hval Q _ he1'] at hk
  refine Bounded.baseChangeKRC_injective_of_definable (fun b hb => ?_) G U.hc _ hk
  refine (U.extendVF_definable (fun _ : Fin 1 => e) b hb).mono ?_
  refine Set.union_subset subset_rfl ?_
  rintro _ ⟨j, rfl⟩
  exact heS

/-- The base change of a value is the class of the base-changed fibre. -/
theorem bc_valueAt (hc : CanonicalStructure.IsCanonical (M := M)) {S W : Set M} {n k : ℕ}
    (X : VFObject (M := M) S (n + k)) (a : Fin n → VF M) (h : Bounded.adjoinPt S a ⊆ W) :
    Bounded.baseChangeKRC hc G h (Bounded.valueAt hc G X a) =
      Bounded.toKRC hc G W (Bounded.cls hc (Bounded.extObj h (Bounded.fibreObject X a))) := by
  unfold Bounded.valueAt
  rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]

/-- **Escape for a difference of two sums of classes of one degree.** -/
theorem krc_escape_sum (V : Setting M) {K : ℕ} (A₁ B₁ A₂ B₂ : VFObject (M := M) (V.C.base : Set M) K)
    (hne : Bounded.toKRC V.hc G (V.C.base : Set M)
      (Bounded.cls V.hc A₁ + Bounded.cls V.hc B₁ - Bounded.cls V.hc A₂ - Bounded.cls V.hc B₂) ≠ 0) :
    ∃ ε : VF M, ε ≠ 0 ∧ (∀ t : VF M, t ≠ 0 → t.val ∈ (V.C.base : Set M) → Valued.v ε < Valued.v t) ∧
      Bounded.baseChangeKRC V.hc G (base_subset_ext0 V (fun _ : Fin 1 => ε)) (Bounded.toKRC V.hc G (V.C.base : Set M)
        (Bounded.cls V.hc A₁ + Bounded.cls V.hc B₁ - Bounded.cls V.hc A₂ - Bounded.cls V.hc B₂)) ≠ 0 := by
  let P := Bounded.SumObj.sumObj V.C.model00 V.hc V.C.uncountable V.C.saturated modelValued_compatible A₁ B₁
  let Q := Bounded.SumObj.sumObj V.C.model00 V.hc V.C.uncountable V.C.saturated modelValued_compatible A₂ B₂
  have hP : (Bounded.cls V.hc P : Bounded.KD V.hc G (V.C.base : Set M)) = Bounded.cls V.hc A₁ + Bounded.cls V.hc B₁ :=
    Bounded.SumObj.cls_sumObj G V.C.model00 V.hc V.C.uncountable V.C.saturated modelValued_compatible V.C.small
      V.nontrivialGamma A₁ B₁
  have hQ : (Bounded.cls V.hc Q : Bounded.KD V.hc G (V.C.base : Set M)) = Bounded.cls V.hc A₂ + Bounded.cls V.hc B₂ :=
    Bounded.SumObj.cls_sumObj G V.C.model00 V.hc V.C.uncountable V.C.saturated modelValued_compatible V.C.small
      V.nontrivialGamma A₂ B₂
  have he : Bounded.cls V.hc A₁ + Bounded.cls V.hc B₁ - Bounded.cls V.hc A₂ - Bounded.cls V.hc B₂ =
      (Bounded.cls V.hc P - Bounded.cls V.hc Q : Bounded.KD V.hc G (V.C.base : Set M)) := by
    rw [hP, hQ]; ring
  rw [he] at hne ⊢
  by_contra hall
  push Not at hall
  apply hne
  rw [map_sub, sub_eq_zero]
  refine krc_escape V P Q fun ε hε0 hεt => ?_
  have := hall ε hε0 hεt
  rw [map_sub, map_sub, sub_eq_zero] at this
  exact this

/-- **The escape property of `KCC^⋄`**, for every setting: every nonzero element of `KCC^⋄(T)` stays nonzero after
adjoining some point `ε` whose value lies above every radius definable over `T`. Proof: a nonzero element is the class
of a function `f` that is not `𝒪`-invariant, so `f(d) ≠ f(d')` for some `d - d' ∈ 𝒪`; the values split into an even
and an odd part (`exists_parts`, `toKRC_parity`); `krc_escape` applies to the part that does not vanish, over
`T⟨d, d'⟩`. -/
theorem kccEscape (T : Setting M) : KCCEscape T := by
  intro u hu
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  have hf : ¬ FourierSection3.Bdd.Inv T ooSet f.1 := fun hinv =>
    hu (Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_fnVOIdeal f).mpr hinv))
  unfold FourierSection3.Bdd.Inv at hf
  push Not at hf
  obtain ⟨d, d', hdd', hagr⟩ := hf
  -- a representative and its even and odd parts
  have hex : ∃ R : Bounded.Rep (M := M) (T.C.base : Set M) 1,
      (Quotient.mk (Bounded.repSetoid T.hc G (T.C.base : Set M) 1) R : Bounded.Fn T.hc G (T.C.base : Set M) 1) =
        f.1 := Quotient.exists_rep _
  obtain ⟨R, hR⟩ := hex
  have hval : ∀ a, Setting.Fun.value T f.1 a = R.value T.hc G a := fun a => by
    rw [Setting.Fun.value, ← hR]
    rfl
  obtain ⟨J, hJ⟩ := Bounded.exists_degree_bound (R.pos ++ R.neg)
  have hJ' : ∀ X ∈ R.pos ++ R.neg, X.1 ≤ 2 * J + 1 := fun X hX => (hJ X hX).trans (by omega)
  obtain ⟨Ep, Op, hPv, -⟩ := Bounded.exists_parts T.hc G T.C.model00 T.C.uncountable T.C.saturated
    modelValued_compatible T.C.small T.nontrivialGamma J R.pos (fun X hX => hJ' X (List.mem_append_left _ hX))
  obtain ⟨En, On, hNv, -⟩ := Bounded.exists_parts T.hc G T.C.model00 T.C.uncountable T.C.saturated
    modelValued_compatible T.C.small T.nontrivialGamma J R.neg (fun X hX => hJ' X (List.mem_append_right _ hX))
  have hRv : ∀ a, R.value T.hc G a = (Bounded.valueAt T.hc G Ep a + Bounded.valueAt T.hc G Op a) -
      (Bounded.valueAt T.hc G En a + Bounded.valueAt T.hc G On a) := fun a => by
    rw [Bounded.Rep.value, hPv a, hNv a]
  -- the even and odd parts at the two points, over a base containing both
  let ev : ∀ (W : Set M) (hd : Bounded.adjoinPt (T.C.base : Set M) d ⊆ W)
      (hd' : Bounded.adjoinPt (T.C.base : Set M) d' ⊆ W), Bounded.KD T.hc G W := fun W hd hd' =>
    Bounded.cls T.hc (Bounded.extObj hd (Bounded.fibreObject Ep d)) +
      Bounded.cls T.hc (Bounded.extObj hd' (Bounded.fibreObject En d')) -
      Bounded.cls T.hc (Bounded.extObj hd (Bounded.fibreObject En d)) -
      Bounded.cls T.hc (Bounded.extObj hd' (Bounded.fibreObject Ep d'))
  let od : ∀ (W : Set M) (hd : Bounded.adjoinPt (T.C.base : Set M) d ⊆ W)
      (hd' : Bounded.adjoinPt (T.C.base : Set M) d' ⊆ W), Bounded.KD T.hc G W := fun W hd hd' =>
    Bounded.cls T.hc (Bounded.extObj hd (Bounded.fibreObject Op d)) +
      Bounded.cls T.hc (Bounded.extObj hd' (Bounded.fibreObject On d')) -
      Bounded.cls T.hc (Bounded.extObj hd (Bounded.fibreObject On d)) -
      Bounded.cls T.hc (Bounded.extObj hd' (Bounded.fibreObject Op d'))
  have hsplit : ∀ (W : Set M) (hd : Bounded.adjoinPt (T.C.base : Set M) d ⊆ W)
      (hd' : Bounded.adjoinPt (T.C.base : Set M) d' ⊆ W),
      Bounded.baseChangeKRC T.hc G hd (Setting.Fun.value T f.1 d) -
          Bounded.baseChangeKRC T.hc G hd' (Setting.Fun.value T f.1 d') =
        Bounded.toKRC T.hc G W (ev W hd hd' + od W hd hd') := by
    intro W hd hd'
    rw [hval, hval, hRv, hRv]
    simp only [map_add, map_sub, bc_valueAt, ev, od]
    ring
  have hhom : ∀ (W : Set M) (hd : Bounded.adjoinPt (T.C.base : Set M) d ⊆ W)
      (hd' : Bounded.adjoinPt (T.C.base : Set M) d' ⊆ W),
      Bounded.IsHomogeneous T.hc G (2 * J) (ev W hd hd') ∧ Bounded.IsHomogeneous T.hc G (2 * J + 1) (od W hd hd') :=
    fun W hd hd' => ⟨(((Bounded.isHomogeneous_cls T.hc G _).add T.hc G (Bounded.isHomogeneous_cls T.hc G _)).sub T.hc G
        (Bounded.isHomogeneous_cls T.hc G _)).sub T.hc G (Bounded.isHomogeneous_cls T.hc G _),
      (((Bounded.isHomogeneous_cls T.hc G _).add T.hc G (Bounded.isHomogeneous_cls T.hc G _)).sub T.hc G
        (Bounded.isHomogeneous_cls T.hc G _)).sub T.hc G (Bounded.isHomogeneous_cls T.hc G _)⟩
  -- the setting `V = T⟨d, d'⟩`
  let p2 : Fin 2 → VF M := ![d 0, d' 0]
  have hTV : (T.C.base : Set M) ⊆ ((ext0 T p2).C.base : Set M) := base_subset_ext0 T p2
  have hdV : Bounded.adjoinPt (T.C.base : Set M) d ⊆ ((ext0 T p2).C.base : Set M) := by
    rintro x (hx | ⟨j, rfl⟩)
    · exact hTV hx
    · rw [Subsingleton.elim j 0]; exact coord_mem_ext0 (S := T) p2 0
  have hd'V : Bounded.adjoinPt (T.C.base : Set M) d' ⊆ ((ext0 T p2).C.base : Set M) := by
    rintro x (hx | ⟨j, rfl⟩)
    · exact hTV hx
    · rw [Subsingleton.elim j 0]; exact coord_mem_ext0 (S := T) p2 1
  -- the values differ over `V`
  have hneV : Bounded.toKRC T.hc G ((ext0 T p2).C.base : Set M)
      (ev _ hdV hd'V + od _ hdV hd'V) ≠ 0 := by
    rw [← hsplit, sub_ne_zero]
    intro heq
    refine hagr (agr_of_bc_eq hdV hd'V (fun b hb => ?_) heq)
    refine (T.extendVF_definable p2 b hb).mono ?_
    rintro x (hx | ⟨j, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · fin_cases j
      · exact Or.inl (Or.inr ⟨0, rfl⟩)
      · exact Or.inr (Or.inr ⟨0, rfl⟩)
  -- over `V⟨ε⟩`, the parts are the base changes of the parts over `V`
  have hbcW : ∀ ε : VF M,
      Bounded.baseChangeKRC T.hc G (base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε))
          (Bounded.toKRC T.hc G _ (ev _ hdV hd'V)) =
        Bounded.toKRC T.hc G _ (ev _ (hdV.trans (base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε)))
          (hd'V.trans (base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε)))) ∧
      Bounded.baseChangeKRC T.hc G (base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε))
          (Bounded.toKRC T.hc G _ (od _ hdV hd'V)) =
        Bounded.toKRC T.hc G _ (od _ (hdV.trans (base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε)))
          (hd'V.trans (base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε)))) := fun ε => by
    constructor <;>
    · rw [Bounded.baseChangeKRC_toKRC]
      simp only [ev, od, map_add, map_sub, Bounded.baseChange_cls, extObj_extObj]
  -- an escaping point for the part that does not vanish
  suffices hsuff : ∃ ε : VF M, ε ≠ 0 ∧
      (∀ t : VF M, t ≠ 0 → t.val ∈ ((ext0 T p2).C.base : Set M) → Valued.v ε < Valued.v t) ∧
      ¬ (Bounded.toKRC T.hc G _ (ev _ (hdV.trans (base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε)))
            (hd'V.trans (base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε)))) = 0 ∧
          Bounded.toKRC T.hc G _ (od _ (hdV.trans (base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε)))
            (hd'V.trans (base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε)))) = 0) by
    obtain ⟨ε, hε0, hεt, hpar⟩ := hsuff
    refine ⟨ε, hε0, fun γ hγ => ?_, fun h0 => hpar ?_⟩
    · obtain ⟨t, ht0, htV, -, hlt⟩ := (ext0 T p2).exists_point_above γ (hγ.mono hTV)
      exact hlt.trans ((vlt_iff t ε).mpr (hεt t ht0 htV))
    · set W : Set M := ((ext0 (ext0 T p2) (fun _ : Fin 1 => ε)).C.base : Set M) with hWdef
      have hVW : ((ext0 T p2).C.base : Set M) ⊆ W := base_subset_ext0 (ext0 T p2) (fun _ : Fin 1 => ε)
      have hT'W : ((ext0 T (fun _ : Fin 1 => ε)).C.base : Set M) ⊆ W := ext0_le_of_le hTV (fun _ : Fin 1 => ε)
      have hdW : Bounded.adjoinPt ((ext0 T (fun _ : Fin 1 => ε)).C.base : Set M) d ⊆ W := by
        rintro x (hx | hx)
        · exact hT'W hx
        · exact hVW (hdV (Or.inr hx))
      have hd'W : Bounded.adjoinPt ((ext0 T (fun _ : Fin 1 => ε)).C.base : Set M) d' ⊆ W := by
        rintro x (hx | hx)
        · exact hT'W hx
        · exact hVW (hd'V (Or.inr hx))
      -- the base-changed function is `𝒪`-invariant
      rw [kccBc_mk] at h0
      have hinv := (mem_fnVOIdeal _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hag := hinv d d' hdd'
      have heq := hag.bc_eq hdW hd'W
      change Bounded.baseChangeKRC T.hc G hdW
          (Setting.Fun.value _ (funBc T _ (base_subset_ext0 T (fun _ : Fin 1 => ε)) f.1) d) =
        Bounded.baseChangeKRC T.hc G hd'W
          (Setting.Fun.value _ (funBc T _ (base_subset_ext0 T (fun _ : Fin 1 => ε)) f.1) d') at heq
      rw [funBc_value, funBc_value, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC] at heq
      have h1 := hsplit W (hdV.trans hVW) (hd'V.trans hVW)
      have heq' : Bounded.baseChangeKRC T.hc G (hdV.trans hVW) (Setting.Fun.value T f.1 d) =
          Bounded.baseChangeKRC T.hc G (hd'V.trans hVW) (Setting.Fun.value T f.1 d') := heq
      rw [heq', sub_self] at h1
      exact Bounded.toKRC_parity T.hc G (hhom W _ _).1 (hhom W _ _).2 h1.symm
  by_cases hev : Bounded.toKRC T.hc G ((ext0 T p2).C.base : Set M) (ev _ hdV hd'V) = 0
  · have hod : Bounded.toKRC T.hc G ((ext0 T p2).C.base : Set M) (od _ hdV hd'V) ≠ 0 := by
      intro h0
      apply hneV
      rw [map_add, hev, h0, add_zero]
    obtain ⟨ε, hε0, hεt, hεne⟩ := krc_escape_sum (ext0 T p2) (Bounded.extObj hdV (Bounded.fibreObject Op d))
      (Bounded.extObj hd'V (Bounded.fibreObject On d')) (Bounded.extObj hdV (Bounded.fibreObject On d))
      (Bounded.extObj hd'V (Bounded.fibreObject Op d')) hod
    refine ⟨ε, hε0, hεt, fun hboth => hεne ?_⟩
    rw [show Bounded.cls T.hc (Bounded.extObj hdV (Bounded.fibreObject Op d)) +
        Bounded.cls T.hc (Bounded.extObj hd'V (Bounded.fibreObject On d')) -
        Bounded.cls T.hc (Bounded.extObj hdV (Bounded.fibreObject On d)) -
        Bounded.cls T.hc (Bounded.extObj hd'V (Bounded.fibreObject Op d')) = od _ hdV hd'V from rfl,
      (hbcW ε).2]
    exact hboth.2
  · obtain ⟨ε, hε0, hεt, hεne⟩ := krc_escape_sum (ext0 T p2) (Bounded.extObj hdV (Bounded.fibreObject Ep d))
      (Bounded.extObj hd'V (Bounded.fibreObject En d')) (Bounded.extObj hdV (Bounded.fibreObject En d))
      (Bounded.extObj hd'V (Bounded.fibreObject Ep d')) hev
    refine ⟨ε, hε0, hεt, fun hboth => hεne ?_⟩
    rw [show Bounded.cls T.hc (Bounded.extObj hdV (Bounded.fibreObject Ep d)) +
        Bounded.cls T.hc (Bounded.extObj hd'V (Bounded.fibreObject En d')) -
        Bounded.cls T.hc (Bounded.extObj hdV (Bounded.fibreObject En d)) -
        Bounded.cls T.hc (Bounded.extObj hd'V (Bounded.fibreObject Ep d')) = ev _ hdV hd'V from rfl,
      (hbcW ε).1]
    exact hboth.1

end FourierSection5.Bdd.Escape

namespace FourierSection5.Bdd

open Escape

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {n : ℕ}

namespace Dist

/-- **Lemma 5.2 on a polydisc, in the paper's form**: if every point `a` of `𝔬(x, v(c))` has a radius `γ_a`, definable
over `S⟨a⟩`, with `𝔡₁(b, δ) = 𝔡₂(b, δ)` for every `b ∈ 𝔬(a, γ_a)` and every `δ ≥ γ_a`, then
`𝔡₁(x, v(c)) = 𝔡₂(x, v(c))`. -/
theorem val_eq_of_ball_paper {D₁ D₂ : Dist S n} (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (hxe : InBox e x) (hce : Valued.v c ≤ Valued.v e)
    (h : ∀ a ∈ ballV x c, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧
      ∀ (T' : Setting M) (hST' : (S.C.base : Set M) ⊆ T'.C.base) (b : Fin n → VF M)
        (hb : ∀ i, (b i).val ∈ (T'.C.base : Set M)), b ∈ vfBall a γ →
        ∀ (δ : Gamma M) (hδ : Bounded.GammaNamed (T'.C.base : Set M) δ), γ ≤ δ →
          D₁.ball T' hST' b hb δ hδ = D₂.ball T' hST' b hb δ hδ) :
    D₁.val T hST x hx c hc hcT e he heT = D₂.val T hST x hx c hc hcT e he heT :=
  val_eq_of_ball_of_escape (fun T _ => kccEscape T) T hST x hx c hc hcT e he heT hxe hce h

/-- **Lemma 5.2 in the paper's form.** Let `𝔡₁`, `𝔡₂` be distributions. Suppose that for every point `a` there is a
radius `γ_a`, definable over `S⟨a⟩`, such that `𝔡₁(b, δ) = 𝔡₂(b, δ)` for every `b ∈ 𝔬(a, γ_a)` and every `δ ≥ γ_a`.
Then `𝔡₁ = 𝔡₂`. No `𝔬`-partition and no hypothesis on the base. -/
theorem lemma_5_2_paper {D₁ D₂ : Dist S n}
    (h : ∀ a : Fin n → VF M, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧
      ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (b : Fin n → VF M)
        (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)), b ∈ vfBall a γ →
        ∀ (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ), γ ≤ δ →
          D₁.ball T hST b hb δ hδ = D₂.ball T hST b hb δ hδ) : D₁ = D₂ :=
  lemma_5_2_of_escape (fun T _ => kccEscape T) h

/-- **Lemma 5.13 on a polydisc, in the paper's form**: if every point `a` of `𝔬(x, v(c))` is not an essential point
of `𝔡`, with a vanishing radius `γ_a` definable over `S⟨a⟩`, then `𝔡(x, v(c)) = 0`. -/
theorem val_eq_zero_of_ball_paper {D : Dist S n} (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (hxe : InBox e x) (hce : Valued.v c ≤ Valued.v e)
    (h : ∀ a ∈ ballV x c, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧
      ∀ (T' : Setting M) (hST' : (S.C.base : Set M) ⊆ T'.C.base) (b : Fin n → VF M)
        (hb : ∀ i, (b i).val ∈ (T'.C.base : Set M)), b ∈ vfBall a γ →
        ∀ (δ : Gamma M) (hδ : Bounded.GammaNamed (T'.C.base : Set M) δ), γ ≤ δ → D.ball T' hST' b hb δ hδ = 0) :
    D.val T hST x hx c hc hcT e he heT = 0 := by
  have h' := val_eq_of_ball_paper (D₁ := D) (D₂ := regDist 0) T hST x hx c hc hcT e he heT hxe hce
    (fun a ha => by
      obtain ⟨γ, hγ, hv⟩ := h a ha
      exact ⟨γ, hγ, fun T' hST' b hb hbB δ hδ hγδ => by rw [hv T' hST' b hb hbB δ hδ hγδ, Dist.ball_regDist_zero]⟩)
  rw [h', ← (regDist (0 : IFn S n)).ball_eq_val T hST x hx c hc hcT e he heT hxe hce
    (T.finiteValue_named_of_mem c hc hcT), Dist.ball_regDist_zero]

/-- **Lemma 5.13, second assertion, in the paper's form**: `𝔡` has no essential point (every point `a` has a vanishing
radius `γ_a` definable over `S⟨a⟩`) if and only if `𝔡 = 0`. -/
theorem lemma_5_13_essential_paper (D : Dist S n) :
    (∀ a : Fin n → VF M, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧
      ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (b : Fin n → VF M)
        (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)), b ∈ vfBall a γ →
        ∀ (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ), γ ≤ δ → D.ball T hST b hb δ hδ = 0) ↔
      D = regDist 0 := by
  constructor
  · intro h
    refine lemma_5_2_paper fun a => ?_
    obtain ⟨γ, hγ, hv⟩ := h a
    exact ⟨γ, hγ, fun T hST b hb hbB δ hδ hγδ => by rw [hv T hST b hb hbB δ hδ hγδ, Dist.ball_regDist_zero]⟩
  · rintro rfl a
    exact ⟨1, Bounded.gammaNamed_one (ext0 S a).hc _, fun T hST b hb _ δ hδ _ => Dist.ball_regDist_zero T hST b hb δ hδ⟩

/-- **Bounded support from inessential points** (the case of Remark 5.12 with a radius in `Γ(S)`): if every point `a`
outside `𝔠(0, γ)`, `γ ∈ Γ(S)`, is not an essential point of `𝔡`, with a vanishing radius definable over `S⟨a⟩`, then
`𝔠(0, γ)` contains the support of `𝔡` in the sense of Definition 5.11. -/
theorem supportIn_of_vanish_paper [S.FieldGenerated] {D : Dist S n} (γ : S.Gam)
    (h : ∀ a : Fin n → VF M, a ∉ cBall0 (γ : Gamma M) →
      ∃ γa : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γa ∧
        ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (b : Fin n → VF M)
          (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)), b ∈ vfBall a γa →
          ∀ (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ), γa ≤ δ → D.ball T hST b hb δ hδ = 0) :
    D.SupportIn γ := by
  refine Dist.supportIn_of_val γ fun T hST a ha c hc hcT e he heT hae hce hmiss => ?_
  refine val_eq_zero_of_ball_paper T hST a ha c hc hcT e he heT hae hce fun a' ha' => h a' fun hc' => ?_
  exact Set.disjoint_left.mp hmiss ((mem_vfBall_iff hc a a').mpr ha') hc'

end Dist

end FourierSection5.Bdd
