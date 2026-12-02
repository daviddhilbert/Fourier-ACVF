import FourierSection5.GammaRegular

/-!
# A definable `𝔬`-partition of a polydisc is bounded in `Γ(S)` (Lemma 7.5)

* `gammaSet01_iff`, `gamma_rv_nonzero`: `Γ`-definable sets of single `RV`-points and sets of codes.
* `ubSet`, `minSet`: the `RV`-points coding the upper bounds and the least upper bound of `p(A)`, `Γ`-definable
  over `S` when `A` and the graph of `p` are (`gamma_ubSet`, `gamma_minSet`).
* `exists_base_sup`: **if `p(A)` is bounded above, its supremum lies in `Γ(S)`** (the infimum of the upper bounds
  exists by `gamma_canonical_endpoint_exists`, and its codes form a definable set).
* `exists_base_bound_ball`: **a definable `𝔬`-partition of `𝔬(a, γ)`, `a`, `γ` over `S`, is bounded by some
  `β ∈ Γ(S)`** (Lemma 7.5, `DiamondIntegral.Section2.lemma_2_53_vf`, on the polydisc, which is closed:
  `isClosed_openPoly`). This is the bound used in Lemmas 5.2 and 5.3.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier)
open FourierSection2 FourierSection2.Setting
open FourierSection3 FourierSection4
open SpecialTransformations.Section4 (vfValues)

namespace FourierSection5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem fin_append_zero' {α : Type} {k : ℕ} (u : Fin 0 → α) (v : Fin k → α) (j : Fin (0+k)) :
    Fin.append u v j = v ⟨j.val, by omega⟩ := by
  have hu : u = Fin.elim0 := funext fun i => i.elim0
  subst hu
  rw [Fin.elim0_append]
  rfl

/-- **`Γ`-definable sets of single `RV`-points are definable sets of codes.** -/
theorem gammaSet01_iff {B : Base (M := M)} (X : Set (Point (M := M) 0 1)) :
    GammaSetDefinable B X ↔ DefinableAtBase B .rv
      {t | ∃ h : iRV t, ((Fin.elim0, fun _ => ⟨t, h⟩) : Point (M := M) 0 1) ∈ X} := by
  unfold GammaSetDefinable DefinableAtBase
  have hs : SpecialTransformations.Section5.gammaPointSort 0 1 = fun _ : Fin 1 => SortTag.rv := by
    funext j
    unfold SpecialTransformations.Section5.gammaPointSort
    rw [fin_append_zero']
  rw [hs]
  have he : SpecialTransformations.Section5.gammaPointCode '' X =
      {z : Fin 1 → M | z 0 ∈ {t | ∃ h : iRV t, ((Fin.elim0, fun _ => ⟨t, h⟩) : Point (M := M) 0 1) ∈ X}} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hz : SpecialTransformations.Section5.gammaPointCode p 0 = (p.2 0).val := by
        unfold SpecialTransformations.Section5.gammaPointCode
        rw [fin_append_zero']
      refine ⟨by rw [hz]; exact (p.2 0).property, ?_⟩
      have hpe : ((Fin.elim0, fun _ => ⟨SpecialTransformations.Section5.gammaPointCode p 0, by rw [hz]; exact (p.2 0).property⟩) :
          Point (M := M) 0 1) = p := by
        refine Prod.ext (funext fun i => i.elim0) (funext fun i => ?_)
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        exact Subtype.ext hz
      rw [hpe]; exact hp
    · rintro ⟨h, hX⟩
      refine ⟨_, hX, funext fun j => ?_⟩
      unfold SpecialTransformations.Section5.gammaPointCode
      rw [fin_append_zero']
      have hj : (⟨j.val, by omega⟩ : Fin 1) = 0 := Fin.ext (by have := j.isLt; omega)
      have hj' : j = 0 := Fin.ext (by have := j.isLt; omega)
      rw [hj, hj']
  rw [he]

/-- `{t ∈ RV : t ≠ 0}` as a `Γ`-definable set. -/
theorem gamma_rv_nonzero {B : Base (M := M)} :
    GammaSetDefinable B {z : Point (M := M) 0 1 | (z.2 0).val ≠ iRVZero} := by
  rw [gammaSet01_iff]
  have h := real_definableAtBase B .rv _ (nonzero_rv_sorted_definable B.real)
  convert h using 2
  ext t
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

variable {S : Setting M} {m : ℕ}

/-- The graph `{(x, t) : vrv(t) = p(x)}` of a function into `Γ`. -/
def graphG (p : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)) : Set (Point (M := M) (m+1) 1) :=
  {q | Values.vrv (q.2 0) = (p q.1).val}

/-- The `RV`-points coding upper bounds of `p(A)`. -/
def ubSet (A : Set (Fin (m+1) → VFType (M := M))) (p : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)) :
    Set (Point (M := M) 0 1) :=
  {z | ∀ x ∈ A, (p x).val ≤ Values.vrv (z.2 0)}

theorem gamma_ubSet (A : Set (Fin (m+1) → VFType (M := M)))
    (hA : GammaSetDefinable S.base {q : Point (M := M) (m+1) 0 | q.1 ∈ A})
    (p : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)) (hp : GammaSetDefinable S.base (graphG p)) :
    GammaSetDefinable S.base (ubSet A p) := by
  let L := gammaLogicInput S.base
  have hE := L.inter (gamma_mixed_coordinate_preimage hA (id : Fin (m+1) → Fin (m+1)) (Fin.elim0 : Fin 0 → Fin 2))
    (L.inter (gamma_mixed_coordinate_preimage hp (id : Fin (m+1) → Fin (m+1)) (fun _ : Fin 1 => (0 : Fin 2)))
      (gamma_mixed_coordinate_preimage (gamma_not_le_pair (B := S.base)) (Fin.elim0 : Fin 0 → Fin (m+1))
        (id : Fin 2 → Fin 2)))
  have hN := L.image_real (mixedCoordinatePointMap (Fin.elim0 : Fin 0 → Fin (m+1)) (fun _ : Fin 1 => (1 : Fin 2))
    S.base.real) hE
  have h := L.sdiff gamma_univ_point hN
  refine Eq.mpr (congrArg (GammaSetDefinable S.base) (Set.ext fun z => ?_)) h
  constructor
  · intro hz
    refine ⟨trivial, ?_⟩
    rintro ⟨a, ⟨haA, hap, hle⟩, hz'⟩
    apply hle
    have h1 : a.val.2 1 = z.2 0 := congrArg (fun w : Point (M := M) 0 1 => w.2 0) hz'
    show iLe (a.val.2 0).val (a.val.2 1).val
    rw [← Values.vrv_le_iff, h1]
    have hap' : Values.vrv (a.val.2 0) = (p a.val.1).val := hap
    rw [hap']
    exact hz _ haA
  · rintro ⟨-, hN⟩ x hx
    by_contra hlt
    apply hN
    refine ⟨⟨(x, ![Setting.gammaRep (p x), z.2 0]), Set.mem_univ _⟩, ⟨hx, Setting.gammaRep_vrv (p x), ?_⟩, ?_⟩
    · show ¬ iLe (Setting.gammaRep (p x)).val (z.2 0).val
      rw [← Values.vrv_le_iff, Setting.gammaRep_vrv]
      exact hlt
    · exact Prod.ext (funext fun i => i.elim0) (funext fun i => by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl)

/-- The `RV`-points coding the least upper bound of `p(A)`. -/
def minSet (A : Set (Fin (m+1) → VFType (M := M))) (p : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)) :
    Set (Point (M := M) 0 1) :=
  {z | z ∈ ubSet A p ∧ (z.2 0).val ≠ iRVZero ∧ ∀ z' ∈ ubSet A p, (z'.2 0).val ≠ iRVZero → iLe (z.2 0).val (z'.2 0).val}

theorem gamma_minSet (A : Set (Fin (m+1) → VFType (M := M)))
    (hA : GammaSetDefinable S.base {q : Point (M := M) (m+1) 0 | q.1 ∈ A})
    (p : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)) (hp : GammaSetDefinable S.base (graphG p)) :
    GammaSetDefinable S.base (minSet A p) := by
  let L := gammaLogicInput S.base
  have hU := gamma_ubSet A hA p hp
  have hE := L.inter (gamma_mixed_coordinate_preimage hU (Fin.elim0 : Fin 0 → Fin 0) (fun _ : Fin 1 => (1 : Fin 2)))
    (L.inter (gamma_mixed_coordinate_preimage (gamma_rv_nonzero (B := S.base)) (Fin.elim0 : Fin 0 → Fin 0)
      (fun _ : Fin 1 => (1 : Fin 2))) (gamma_not_le_pair (B := S.base)))
  have hN := L.image_real (mixedCoordinatePointMap (Fin.elim0 : Fin 0 → Fin 0) (fun _ : Fin 1 => (0 : Fin 2))
    S.base.real) hE
  have h := L.sdiff (L.inter hU (gamma_rv_nonzero (B := S.base))) hN
  refine Eq.mpr (congrArg (GammaSetDefinable S.base) (Set.ext fun z => ?_)) h
  constructor
  · rintro ⟨hz, hz0, hmin⟩
    refine ⟨⟨hz, hz0⟩, ?_⟩
    rintro ⟨a, ⟨haU, ha0, hle⟩, hz'⟩
    have h1 : a.val.2 0 = z.2 0 := congrArg (fun w : Point (M := M) 0 1 => w.2 0) hz'
    apply hle
    show iLe (a.val.2 0).val (a.val.2 1).val
    rw [h1]
    exact hmin _ haU ha0
  · rintro ⟨⟨hz, hz0⟩, hN⟩
    refine ⟨hz, hz0, fun z' hz' hz'0 => ?_⟩
    by_contra hle
    apply hN
    refine ⟨⟨(Fin.elim0, ![z.2 0, z'.2 0]), Set.mem_univ _⟩, ⟨?_, hz'0, hle⟩, ?_⟩
    · have he : ((Fin.elim0 ∘ Fin.elim0, ![z.2 0, z'.2 0] ∘ fun _ : Fin 1 => (1 : Fin 2)) : Point (M := M) 0 1) = z' :=
        Prod.ext (funext fun i => i.elim0) (funext fun i => by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; rfl)
      show ((Fin.elim0 ∘ Fin.elim0, ![z.2 0, z'.2 0] ∘ fun _ : Fin 1 => (1 : Fin 2)) : Point (M := M) 0 1) ∈ ubSet A p
      rw [he]; exact hz'
    · exact Prod.ext (funext fun i => i.elim0) (funext fun i => by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl)

/-- **A definable function into `Γ` whose image of a definable set is bounded above has its supremum in
`Γ(S)`.** -/
theorem exists_base_sup (A : Set (Fin (m+1) → VFType (M := M)))
    (hA : GammaSetDefinable S.base {q : Point (M := M) (m+1) 0 | q.1 ∈ A})
    (p : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)) (hp : GammaSetDefinable S.base (graphG p))
    (hne : A.Nonempty) (hbdd : BddAbove (p '' A)) :
    ∃ β ∈ S.base.gamma, ∀ x ∈ A, p x ≤ β := by
  let Up : Set (Values.Gamma (M := M)) := {δ | ∀ x ∈ A, p x ≤ δ}
  have hcodes : ∀ (t : M) (h : iRV t) (h0 : t ≠ iRVZero),
      ((Fin.elim0, fun _ => ⟨t, h⟩) : Point (M := M) 0 1) ∈ ubSet A p ↔ Values.gammaOf ⟨t, h⟩ h0 ∈ Up :=
    fun t h h0 => Iff.rfl
  have hUp : GammaDefinableOverBase S.base Up := by
    have h := (gammaSet01_iff _).mp ((gammaLogicInput S.base).inter (gamma_ubSet A hA p hp) (gamma_rv_nonzero (B := S.base)))
    unfold GammaDefinableOverBase
    convert h using 2
    ext t
    constructor
    · rintro ⟨hRV, h0, hU⟩
      exact ⟨hRV, (hcodes t hRV h0).mpr hU, h0⟩
    · rintro ⟨hRV, hU, h0⟩
      exact ⟨hRV, h0, (hcodes t hRV h0).mp hU⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨B, hB⟩ := hbdd
  have hBU : B ∈ Up := fun x hx => hB ⟨x, hx, rfl⟩
  obtain ⟨δ, hδ⟩ := exists_lt (p x₀)
  have hδU : δ ∉ Up := fun h => absurd (h x₀ hx₀) (not_le.mpr hδ)
  have hbb : FiniteThresholds.BoundedBelow Up := ⟨p x₀, fun y hy => hy x₀ hx₀⟩
  obtain ⟨c, hc⟩ := gamma_canonical_endpoint_exists S.C.model00 S.base Up hUp ⟨B, hBU⟩ ⟨δ, hδU⟩
  have hinf : FiniteThresholds.IsInfimum Up c := by
    rcases hc with ⟨_, h⟩ | ⟨hnb, _⟩
    · exact h
    · exact absurd hbb hnb
  have hcU : ∀ x ∈ A, p x ≤ c := fun x hx => hinf.2 (p x) (fun y hy => hy x hx)
  refine ⟨c, ?_, hcU⟩
  have hdef : GammaDefinableClosureAtBase S.base c := by
    have h := (gammaSet01_iff _).mp (gamma_minSet A hA p hp)
    unfold GammaDefinableClosureAtBase GammaDefinableOverBase
    convert h using 2
    ext t
    constructor
    · rintro ⟨hRV, h0, hc'⟩
      have hc'' : Values.gammaOf ⟨t, hRV⟩ h0 = c := hc'
      refine ⟨hRV, ?_, h0, fun z' hz' hz'0 => ?_⟩
      · exact (hcodes t hRV h0).mpr (hc'' ▸ hcU)
      · show iLe t (z'.2 0).val
        have hle : c ≤ Values.gammaOf (z'.2 0) hz'0 := hinf.1 _ hz'
        rw [← hc''] at hle
        exact (Values.vrv_le_iff ⟨t, hRV⟩ (z'.2 0)).mp hle
    · rintro ⟨hRV, hU, h0, hmin⟩
      refine ⟨hRV, h0, ?_⟩
      show Values.gammaOf ⟨t, hRV⟩ h0 = c
      apply FiniteThresholds.infimum_unique _ hinf
      refine ⟨fun y hy => ?_, fun b hb => hb _ ((hcodes t hRV h0).mp hU)⟩
      have hy' : ((Fin.elim0, fun _ => Setting.gammaRep y) : Point (M := M) 0 1) ∈ ubSet A p := by
        intro x hx
        show (p x).val ≤ Values.vrv (Setting.gammaRep y)
        rw [Setting.gammaRep_vrv]; exact hy x hx
      have hy0 : (Setting.gammaRep y).val ≠ iRVZero := fun h0' => by
        have := Setting.gammaRep_vrv y
        rw [(Values.vrv_eq_infinity_iff _).mpr h0'] at this
        exact y.property this.symm
      have h1 := hmin _ hy' hy0
      have h2 : Values.vrv ⟨t, hRV⟩ ≤ Values.vrv (Setting.gammaRep y) := (Values.vrv_le_iff _ _).mpr h1
      rw [Setting.gammaRep_vrv] at h2
      exact h2
  have h' : c ∈ (closureBase S.base).gamma := hdef
  rwa [S.closureBase_base] at h'

theorem isClosed_openPoly {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VFType (M := M)) G]
    (hv : ∀ x y : VFType (M := M), VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (a : Fin (m+1) → VFType (M := M)) (γ : Values.Gamma (M := M)) :
    IsClosed {x : Fin (m+1) → VFType (M := M) | ∀ i, γ.val < vval (x i - a i)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  refine Filter.mem_of_superset (DiamondIntegral.Section2.vfBall_mem_nhds hv y γ) (fun z hz hzA => hy fun i => ?_)
  have he : y i - a i = (z i - a i) - (z i - y i) := by ring
  rw [he]
  exact lt_vval_sub (hzA i) (hz i)

/-- The codes of the graph of `p` over `A`. -/
theorem vfGammaGraph_eq (A : Set (Fin (m+1) → VFType (M := M)))
    (p : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)) :
    DiamondIntegral.Section2.vfGammaGraph A p = (fun z => z ∘ finSumFinEquiv.symm) ⁻¹'
      (SpecialTransformations.Section5.gammaPointCode '' (graphG p ∩ {q : Point (M := M) (m+1) 1 | q.1 ∈ A})) := by
  ext z
  simp only [Set.mem_preimage, comp_finSumFinEquiv_symm]
  constructor
  · rintro ⟨ht, x, hxA, hx, hv⟩
    refine ⟨(x, fun _ => ⟨z (.inr 0), ht.1⟩), ⟨?_, hxA⟩, ?_⟩
    · show Values.vrv ⟨z (.inr 0), ht.1⟩ = (p x).val
      rw [← hv, codeValue_eq_cval _ ht]; rfl
    · funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · unfold SpecialTransformations.Section5.gammaPointCode
        rw [Fin.snoc_last]
        exact Fin.append_right _ _ 0
      · unfold SpecialTransformations.Section5.gammaPointCode
        rw [Fin.snoc_castSucc, ← hx]
        exact Fin.append_left _ _ i
  · rintro ⟨q, ⟨hq, hqA⟩, he⟩
    have h1 : z (.inr 0) = (q.2 0).val := by
      have := congrFun he (Fin.last _)
      rw [Fin.snoc_last] at this
      rw [← this]
      unfold SpecialTransformations.Section5.gammaPointCode
      exact Fin.append_right _ _ 0
    have h2 : z ∘ Sum.inl = vfValues q.1 := by
      funext i
      have := congrFun he (Fin.castSucc i)
      rw [Fin.snoc_castSucc] at this
      rw [← this]
      unfold SpecialTransformations.Section5.gammaPointCode
      exact Fin.append_left _ _ i
    have hnz : NonzeroRV (z (.inr 0)) := by
      rw [h1]
      refine ⟨(q.2 0).property, fun h0 => ?_⟩
      have := (Values.vrv_eq_infinity_iff (q.2 0)).mpr h0
      have hq' : Values.vrv (q.2 0) = (p q.1).val := hq
      rw [hq'] at this
      exact (p q.1).property this
    refine ⟨hnz, q.1, hqA, h2.symm, ?_⟩
    rw [codeValue_eq_cval _ hnz]
    apply Subtype.ext
    show Values.vrv ⟨z (.inr 0), hnz.1⟩ = (p q.1).val
    have hq' : Values.vrv (q.2 0) = (p q.1).val := hq
    rw [← hq']
    congr 1
    exact Subtype.ext h1

/-- **A definable `𝔬`-partition of `𝔬(a, γ)`, `a`, `γ` over `S`, is bounded by an element of `Γ(S)`**
(Lemma 7.5, `DiamondIntegral.Section2.lemma_2_53_vf`, and definable completeness of `Γ`). -/
theorem exists_base_bound_ball (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma)
    (p : (Fin (m+1) → VFType (M := M)) → Values.Gamma (M := M)) (hp : GammaSetDefinable S.base (graphG p))
    (hpart : ∀ x ∈ (ballT S a ha γ hγ).carrier, ∀ y ∈ (ballT S a ha γ hγ).carrier,
      (∀ i, (p x).val < vval (y i - x i)) → p y = p x) :
    ∃ β ∈ S.base.gamma, ∀ x ∈ (ballT S a ha γ hγ).carrier, p x ≤ β := by
  let _ : Valued (VFType (M := M)) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  let A := (ballT S a ha γ hγ).carrier
  have hAeq : A = {x : Fin (m+1) → VFType (M := M) | ∀ i, γ.val < vval (x i - a i)} := rfl
  obtain ⟨T₁, hT₁⟩ := exists_raw_definable (vfSet_raw_definable (ballT S a ha γ hγ))
  have hY : GammaSetDefinable S.base (graphG p ∩ {q : Point (M := M) (m+1) 1 | q.1 ∈ A}) :=
    (gammaLogicInput S.base).inter hp
      (gamma_mixed_coordinate_preimage (ballT S a ha γ hγ).gamma (id : Fin (m+1) → Fin (m+1)) (Fin.elim0 : Fin 0 → Fin 1))
  obtain ⟨T₂, hT₂⟩ := exists_raw_definable hY
  have hgraph : (T₁ ∪ T₂).Definable LRV (DiamondIntegral.Section2.vfGammaGraph A p) := by
    rw [vfGammaGraph_eq]
    exact (hT₂.mono Set.subset_union_right).preimage_comp finSumFinEquiv.symm
  -- a lower bound of the coordinates on `𝔬(a, γ)`
  let lb : Fin (m+1) → Values.Gamma (M := M) := fun i =>
    if h : a i = 0 then γ else min γ (gvGamma (a i) (fun h' => h ((CanonicalRV.encodedRv_zero_iff (a i)).mp h')))
  let γ₀ : Values.Gamma (M := M) := Finset.univ.inf' Finset.univ_nonempty lb
  have hlb : ∀ x ∈ A, ∀ i, γ₀.val ≤ vval (x i) := by
    intro x hx i
    have h0 : γ₀ ≤ lb i := Finset.inf'_le _ (Finset.mem_univ i)
    have hxi : γ.val < vval (x i - a i) := hx i
    have he : x i = a i + (x i - a i) := by ring
    by_cases hai : a i = 0
    · have h1 : γ₀ ≤ γ := by simpa only [lb, dif_pos hai] using h0
      have hxi' := hxi
      rw [hai] at hxi'
      rw [he, hai, zero_add]
      exact le_of_lt (lt_of_le_of_lt (show γ₀.val ≤ γ.val from h1) hxi')
    · have h1 : γ₀ ≤ min γ (gvGamma (a i) (fun h' => hai ((CanonicalRV.encodedRv_zero_iff (a i)).mp h'))) := by
        simpa only [lb, dif_neg hai] using h0
      rw [he]
      exact le_vval_add (show γ₀.val ≤ vval (a i) from (h1.trans (min_le_right _ _)))
        (le_of_lt (lt_of_le_of_lt (show γ₀.val ≤ γ.val from h1.trans (min_le_left _ _)) hxi))
  obtain ⟨-, hbdd⟩ := DiamondIntegral.Section2.lemma_2_53_vf S.C.model00 S.hc S.C.uncountable S.C.saturated
    Values.presentation_compatible A (hT₁.mono Set.subset_union_left)
    (by rw [hAeq]; exact isClosed_openPoly Values.presentation_compatible a γ) ⟨γ₀, hlb⟩ p
    (fun x hx y hy hxy => hpart x hx y hy hxy) hgraph
  have hcen : a ∈ A := fun i => by rw [sub_self]; exact gamma_lt_vval_zero γ
  exact exists_base_sup A (ballT S a ha γ hγ).gamma p hp ⟨a, hcen⟩ hbdd

end FourierSection5
