import FourierSection2.GammaCoordinates

/-!
# Functions on `VFⁿ⁺¹ × Γˡ`

The revised Section 2 defines `fn(A, KRC)` for `A ⊆ VFⁿ × Γˡ`: a homogeneous representative of
degree `k` is a definable `(U, f, ω)` with `U ⊆ A × RVᵐ` whose fibre over `a ∈ A` is an object
of `µRV[k]` over `S⟨a⟩`; its value at `a` lies in `KRC_a`.

Here a `Γ`-coordinate is coded by a block `c ∈ VFˡ` through `γ = v(c)`. A **homogeneous
representative on `VFⁿ⁺¹ × Γˡ`** (`GRep`) is a representative on `VFˡ × VFⁿ⁺¹` (points
`(c, x)`, `c` first) whose density graph is invariant under `c ↦ c'` with `v(c) = v(c')`
(`GInv`). This is the same datum as `U`: from `U` take
`{(c, x, r) : (x, v(c), r) ∈ U}`, and conversely `{(x, γ, r) : ∃ c, v(c) = γ, (c, x, r) ∈ ·}`.

* `GRep.fibreRep F γ` is the fibre over `γ`, a representative over `S⟨γ⟩` (native, on the
  set `{(x, r) : ∃ c, v(c) = γ, (c, x, r) in the density graph}`, which is `Γ`-definable over
  `S⟨γ⟩`). The **value** of `F` at `(x, γ)` is the value of the fibre at `x`, in
  `KRC_{S⟨γ⟩⟨x⟩}`.
* `krcExt_value_fibreRep`: for `v(c) = γ`, the value at `(x, γ)` maps to the value of the
  underlying representative at `(c, x)` under `KRC_{S⟨γ⟩⟨x⟩} → KRC_{S⟨c, x⟩}`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- The point `(c, x) ∈ VFˡ × VFⁿ⁺¹ = VF^{l+n+1}`. -/
abbrev gcat {l n : ℕ} (c : Fin l → VFType (M := M)) (x : Fin (n+1) → VFType (M := M)) :
    Fin (l + n + 1) → VFType (M := M) :=
  Fin.append (m := l) (n := n+1) c x

omit hM in
theorem gcat_left {l n : ℕ} (c : Fin l → VFType (M := M)) (x : Fin (n+1) → VFType (M := M)) (i : Fin l) :
    gcat c x (Fin.castAdd (n+1) i) = c i := Fin.append_left c x i

omit hM in
theorem gcat_right {l n : ℕ} (c : Fin l → VFType (M := M)) (x : Fin (n+1) → VFType (M := M))
    (j : Fin (n+1)) : gcat c x (Fin.natAdd l j) = x j := Fin.append_right c x j

/-! ### Density graphs -/

theorem mem_densGraph_iff {N a : ℕ} {S0 : Set M} {A : DefSet (rawMixedSpace (M := M) N a) S0}
    (ω : VolumeForm A) (y : Fin N → VFType (M := M)) (r : Fin (a+1) → CanonicalRV.RVSort M) :
    ((y, r) : Point (M := M) N (a+1)) ∈ (volumeDensityGraph ω).carrier ↔
      ∃ h : ((y, r ∘ Fin.castAdd 1) : Point (M := M) N a) ∈ A.carrier,
        r (Fin.last a) = ω.value ⟨(y, r ∘ Fin.castAdd 1), h⟩ := by
  rw [mem_volumeDensityGraph_iff]
  constructor
  · rintro ⟨h, he⟩
    refine ⟨h, ?_⟩
    have hl := congrArg (fun q : Point (M := M) N (a+1) => q.2 (Fin.last a)) he
    simp only [appendDensityMap_value] at hl
    rw [hl]
    have hi : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
    rw [hi, Fin.append_right]
    rfl
  · rintro ⟨h, hl⟩
    refine ⟨h, ?_⟩
    rw [appendDensityMap_value]
    refine Prod.ext rfl ?_
    show r = Fin.append (r ∘ Fin.castAdd 1) (ω.map ⟨(y, r ∘ Fin.castAdd 1), h⟩).val
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hi : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
      rw [hi, Fin.append_right]
      exact hl
    · rw [show (Fin.castSucc i : Fin (a+1)) = Fin.castAdd 1 i from rfl, Fin.append_left]
      rfl

theorem densGraph_last_ne_zero {N a : ℕ} {S0 : Set M} {A : DefSet (rawMixedSpace (M := M) N a) S0}
    (ω : VolumeForm A) (q : Point (M := M) N (a+1)) (hq : q ∈ (volumeDensityGraph ω).carrier) :
    (q.2 (Fin.last a)).val ≠ iRVZero := by
  obtain ⟨h, hl⟩ := (mem_densGraph_iff ω q.1 q.2).mp hq
  intro h0
  apply ω.nonzero ⟨(q.1, q.2 ∘ Fin.castAdd 1), h⟩
  apply Subtype.ext
  exact (congrArg Subtype.val hl.symm).trans (h0.trans RVOperations.zero_val.symm)

namespace Setting

variable (S : Setting M) {n l : ℕ}

/-- The density graph `{(y, r, ω(y, r))}` of a representative. -/
abbrev gDens {N k : ℕ} (F : S.Rep N k) : Set (Point (M := M) (N+1) (F.arity + 1)) :=
  (volumeDensityGraph F.family.form).carrier

/-- **Invariance in the `Γ`-block**: the density graph at `(c, x)` depends on `c` only through
`v(c)`. -/
def GInv {k : ℕ} (F : S.Rep (l + n) k) : Prop :=
  ∀ (c c' : Fin l → VFType (M := M)), (∀ i, gv (c i) = gv (c' i)) →
    ∀ (x : Fin (n+1) → VFType (M := M)) (r : Fin (F.arity + 1) → CanonicalRV.RVSort M),
      ((gcat c x, r) : Point (M := M) (l + n + 1) (F.arity + 1)) ∈ S.gDens F ↔
        ((gcat c' x, r) : Point (M := M) (l + n + 1) (F.arity + 1)) ∈ S.gDens F

/-- **A homogeneous representative of degree `k + 1` on `VFⁿ⁺¹ × Γˡ`**: a representative on
`VFˡ × VFⁿ⁺¹`, invariant in the `Γ`-block and supported where the block has no zero coordinate
(where `v(c)` is a point of `Γˡ`). -/
structure GRep (n l k : ℕ) where
  rep : S.Rep (l + n) k
  inv : S.GInv rep
  supp : ∀ (y : Fin (l + n + 1) → VFType (M := M)) (r : Fin (rep.arity + 1) → CanonicalRV.RVSort M),
    ((y, r) : Point (M := M) (l + n + 1) (rep.arity + 1)) ∈ S.gDens rep →
      ∀ i : Fin l, y (Fin.castAdd (n+1) i) ≠ 0

variable {S}

/-- The fibre carrier over `γ`: `{(x, r) : ∃ c, v(c) = γ, (c, x, r) ∈ density graph}`. -/
def fibreCarrier {k : ℕ} (F : S.Rep (l + n) k) (γ : Fin l → Values.Gamma (M := M)) :
    Set (Point (M := M) (n+1) (F.arity + 1)) :=
  {q | ∃ c : Fin l → VFType (M := M), GHasVal c γ ∧
    ((gcat c q.1, q.2) : Point (M := M) (l + n + 1) (F.arity + 1)) ∈ S.gDens F}

theorem fibreCarrier_gamma {k : ℕ} (F : S.Rep (l + n) k) (γ : Fin l → Values.Gamma (M := M)) :
    GammaSetDefinable (S.extendGamma γ).base (fibreCarrier F γ) := by
  let T := S.extendGamma γ
  have hD : GammaSetDefinable T.base (S.gDens F) := (S.le_extendGamma γ).dom.set F.gamma.densityGraph
  have hV : GammaSetDefinable T.base {q : Point (M := M) (l + n + 1) (F.arity + 1) |
      GHasVal (q.1 ∘ (Fin.castAdd (n+1) : Fin l → Fin (l + (n+1)))) γ} :=
    gamma_hasVal _ γ (fun i => S.extendGamma_contains γ i)
  have h := (gammaLogicInput T.base).image_real
    (mixedCoordinatePointMap (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1)))
      (id : Fin (F.arity + 1) → Fin (F.arity + 1)) T.base.real)
    ((gammaLogicInput T.base).inter hD hV)
  convert h using 1
  ext q
  constructor
  · rintro ⟨c, hc, hq⟩
    refine ⟨⟨(gcat c q.1, q.2), Set.mem_univ _⟩, ⟨hq, ?_⟩, ?_⟩
    · intro i
      change gv (gcat c q.1 (Fin.castAdd (n+1) i)) = (γ i).val
      rw [gcat_left]
      exact hc i
    · change ((gcat c q.1) ∘ Fin.natAdd l, q.2 ∘ id) = q
      refine Prod.ext ?_ rfl
      funext j
      exact gcat_right c q.1 j
  · rintro ⟨a, ⟨hD', hV'⟩, rfl⟩
    refine ⟨a.val.1 ∘ Fin.castAdd (n+1), hV', ?_⟩
    change ((gcat (a.val.1 ∘ Fin.castAdd (n+1)) (a.val.1 ∘ Fin.natAdd l), a.val.2 ∘ id) :
      Point (M := M) (l + n + 1) (F.arity + 1)) ∈ S.gDens F
    have he : gcat (a.val.1 ∘ Fin.castAdd (n+1)) (a.val.1 ∘ Fin.natAdd l) = a.val.1 :=
      Fin.append_castAdd_natAdd
    rw [he]
    exact hD'

/-- The fibre carrier as a native set over the code context of `S⟨γ⟩`. -/
def fibreDefSet {k : ℕ} (F : S.Rep (l + n) k) (γ : Fin l → Values.Gamma (M := M)) :
    SpecialTransformations.Section5.DefSet (M := M) (S.extendGamma γ).codes (n+1) (F.arity + 1) :=
  SpecialTransformations.Section5.PresentedSet.mk (fibreCarrier F γ)
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names (fibreCarrier_gamma F γ))
      (gamma_named_code_context_names (S.extendGamma γ).C (S.extendGamma γ).Ξ (S.extendGamma γ).hΞ))

theorem mem_fibreCarrier_iff {k : ℕ} {F : S.Rep (l + n) k} (hF : S.GInv F)
    {γ : Fin l → Values.Gamma (M := M)} {c : Fin l → VFType (M := M)} (hc : GHasVal c γ)
    (x : Fin (n+1) → VFType (M := M)) (r : Fin (F.arity + 1) → CanonicalRV.RVSort M) :
    ((x, r) : Point (M := M) (n+1) (F.arity + 1)) ∈ fibreCarrier F γ ↔
      ((gcat c x, r) : Point (M := M) (l + n + 1) (F.arity + 1)) ∈ S.gDens F := by
  constructor
  · rintro ⟨c', hc', hq⟩
    exact (hF c' c (gv_eq_of_hasVal hc' hc) x r).mp hq
  · intro h
    exact ⟨c, hc, h⟩

theorem fibreCarrier_finite {k : ℕ} {F : S.Rep (l + n) k} (hF : S.GInv F)
    (γ : Fin l → Values.Gamma (M := M)) (x : Fin (n+1) → VFType (M := M))
    (t : Fin (k+1) → CanonicalRV.RVSort M) :
    {r : Fin (F.arity + 1) → CanonicalRV.RVSort M |
      ((x, r) : Point (M := M) (n+1) (F.arity + 1)) ∈ fibreCarrier F γ ∧
        r ∘ (Fin.castAdd 1 ∘ F.family.selected) = t}.Finite := by
  obtain ⟨c, hc⟩ := exists_hasVal γ
  apply (F.family.densityGraph.finite_selected (gcat c x) t).subset
  rintro r ⟨hr, ht⟩
  exact ⟨(mem_fibreCarrier_iff hF hc x r).mp hr, ht⟩

theorem fibreCarrier_density {k : ℕ} (F : S.Rep (l + n) k) (γ : Fin l → Values.Gamma (M := M)) :
    ∀ q ∈ carrier (fibreDefSet F γ), (q.2 (Fin.last F.arity)).val ≠ iRVZero := by
  rintro q ⟨c, _, hq⟩
  exact densGraph_last_ne_zero F.family.form _ hq

/-- **The fibre of a representative over `γ ∈ Γˡ`**, a representative on `VFⁿ⁺¹` over
`S⟨γ⟩`. -/
def GRep.fibreRep {k : ℕ} (F : S.GRep n l k) (γ : Fin l → Values.Gamma (M := M)) :
    (S.extendGamma γ).Rep n k :=
  GammaFun.Presentation.ofNative (S.extendGamma γ).hc (S.extendGamma γ).C (S.extendGamma γ).Ξ
    (S.extendGamma γ).hΞ (fibreDefSet F.rep γ) (fibreCarrier_gamma F.rep γ)
    (Fin.castAdd 1 ∘ F.rep.family.selected) (fibreCarrier_finite F.inv γ) (Fin.last _)
    (fibreCarrier_density F.rep γ)

/-! ### Comparing rows by deleting coordinates -/

set_option maxHeartbeats 1600000 in
/-- **Two objects of `µRV[k+1]` over `T` have the same class if deleting coordinates (`s ↦ s ∘ σ`)
is a bijection from the first to the second that preserves the volume coordinates and the
forms.** -/
theorem rvClass_eq_of_select (T : Setting M) {k : ℕ} (U V : T.RVObjects (k+1))
    (σ : Fin V.val.underlying.obj.arity → Fin U.val.underlying.obj.arity)
    (hmap : ∀ s ∈ U.val.underlying.obj.domain.carrier, s ∘ σ ∈ V.val.underlying.obj.domain.carrier)
    (hinj : ∀ s ∈ U.val.underlying.obj.domain.carrier, ∀ s' ∈ U.val.underlying.obj.domain.carrier,
      s ∘ σ = s' ∘ σ → s = s')
    (hsurj : ∀ t ∈ V.val.underlying.obj.domain.carrier, ∃ s ∈ U.val.underlying.obj.domain.carrier, s ∘ σ = t)
    (hcoord : ∀ (s : Fin U.val.underlying.obj.arity → CanonicalRV.RVSort M)
      (hs : s ∈ U.val.underlying.obj.domain.carrier),
      V.val.underlying.obj.value ⟨s ∘ σ, hmap s hs⟩ = U.val.underlying.obj.value ⟨s, hs⟩)
    (hform : ∀ (s : Fin U.val.underlying.obj.arity → CanonicalRV.RVSort M)
      (hs : s ∈ U.val.underlying.obj.domain.carrier),
      V.val.form.value ⟨s ∘ σ, hmap s hs⟩ = U.val.form.value ⟨s, hs⟩) :
    T.rvClass U = T.rvClass V := by
  let f : Map U.val.underlying.obj.domain V.val.underlying.obj.domain :=
    ((rvCoordinateSelectMap T.codes σ).comp
      (SpecialTransformations.DefinableGeometry.Map.inclusion (fun _ _ => Set.mem_univ _))).corestrict
      (fun s => hmap s.val s.property)
  have hfv : ∀ s, (f s).val = s.val ∘ σ := fun _ => rfl
  have hf : Function.Bijective f := by
    constructor
    · intro s s' he
      exact Subtype.ext (hinj s.val s.property s'.val s'.property
        ((hfv s).symm.trans ((congrArg Subtype.val he).trans (hfv s'))))
    · intro t
      obtain ⟨s, hs, hst⟩ := hsurj t.val t.property
      exact ⟨⟨s, hs⟩, Subtype.ext hst⟩
  have hCoord : ∀ s, V.val.underlying.obj.value (f s) = U.val.underlying.obj.value s :=
    fun s => hcoord s.val s.property
  have hForm : ∀ s, V.val.form.value (f s) = U.val.form.value s := fun s => hform s.val s.property
  have hU : VolumeObjectGamma U.val T.base := (HK.RVVolumeObject.Gamma.positive_iff _).mp U.property
  have hV : VolumeObjectGamma V.val T.base := (HK.RVVolumeObject.Gamma.positive_iff _).mp V.property
  let e : RVVolumeIso U.val V.val :=
    RVVolumeIso.of_preserving_coordinates_full T.hc T.codeContext
      (SpecialTransformations.Section4.rvFiniteIsoOfAmbient
        (SpecialTransformations.Section4.rvIsoOfVolumePreservingBijection f hf hCoord)) hCoord hForm
  exact gammaVolumeBlowupClass_iso T.hc T.codeContext T.base (U := ⟨U.val, hU⟩) (V := ⟨V.val, hV⟩) e
    (gamma_volume_iso_of_full_map e f (gamma_essential_volume_domain _ hU.coordinates)
      (gamma_rv_coordinate_map T.hc f σ hU.domain_graph (fun _ => rfl)) (fun _ => rfl))

/-! ### Values at `(x, γ)` and the comparison with `(c, x)` -/

set_option maxHeartbeats 1600000 in
/-- **The value of the fibre over `γ` at `x`, base-changed to `S⟨c, x⟩` for `v(c) = γ`, is the
value of the underlying representative at `(c, x)`.** The rows correspond by deleting the
density coordinate. -/
theorem krcExt_krcValue_fibreRep {k : ℕ} (F : S.GRep n l k) {γ : Fin l → Values.Gamma (M := M)}
    {c : Fin l → VFType (M := M)} (hc : GHasVal c γ) (x : Fin (n+1) → VFType (M := M)) :
    krcExt (S.extendGamma_extendVF_le_append hc x) ((S.extendGamma γ).krcValue (F.fibreRep γ) x) =
      S.krcValue F.rep (gcat c x) := by
  let T := S.extendGamma γ
  let Y : Fin (l + n + 1) → VFType (M := M) := gcat c x
  let T' := S.extendVF Y
  let h : (T.extendVF x).Le T' := S.extendGamma_extendVF_le_append hc x
  let U₀ := objExt h (T.rowObject (F.fibreRep γ) x)
  let V := S.rowObject F.rep Y
  have hmem : ∀ s : Fin (F.rep.arity + 1) → CanonicalRV.RVSort M,
      s ∈ U₀.val.underlying.obj.domain.carrier ↔
        ((Y, s) : Point (M := M) (l + n + 1) (F.rep.arity + 1)) ∈ S.gDens F.rep := fun s =>
    mem_fibreCarrier_iff F.inv hc x s
  have hmap : ∀ s : U₀.val.underlying.obj.domain,
      s.val ∘ Fin.castAdd 1 ∈ V.val.underlying.obj.domain.carrier := by
    intro s
    obtain ⟨h', _⟩ := (mem_densGraph_iff F.rep.family.form Y s.val).mp ((hmem s.val).mp s.property)
    exact h'
  let f : Map U₀.val.underlying.obj.domain V.val.underlying.obj.domain :=
    ((rvCoordinateSelectMap T'.codes (Fin.castAdd 1 : Fin F.rep.arity → Fin (F.rep.arity + 1))).comp
      (SpecialTransformations.DefinableGeometry.Map.inclusion (fun _ _ => Set.mem_univ _))).corestrict
      (fun s => hmap s)
  have hfv : ∀ s, (f s).val = s.val ∘ Fin.castAdd 1 := fun _ => rfl
  have hlast : ∀ s : U₀.val.underlying.obj.domain,
      s.val (Fin.last _) = F.rep.family.form.value ⟨(Y, s.val ∘ Fin.castAdd 1), hmap s⟩ := by
    intro s
    obtain ⟨h', hl⟩ := (mem_densGraph_iff F.rep.family.form Y s.val).mp ((hmem s.val).mp s.property)
    exact hl
  have hf : Function.Bijective f := by
    constructor
    · intro s s' he
      have he' : s.val ∘ Fin.castAdd 1 = s'.val ∘ Fin.castAdd 1 :=
        (hfv s).symm.trans ((congrArg Subtype.val he).trans (hfv s'))
      apply Subtype.ext
      funext j
      refine Fin.lastCases ?_ (fun i => congrFun he' i) j
      rw [hlast s, hlast s']
      congr 2
      exact Prod.ext rfl he'
    · intro r
      let w := F.rep.family.form.value ⟨(Y, r.val), r.property⟩
      let s : Fin (F.rep.arity + 1) → CanonicalRV.RVSort M := Fin.snoc (α := fun _ => CanonicalRV.RVSort M) r.val w
      have hs1 : s ∘ Fin.castAdd 1 = r.val := funext fun i => Fin.snoc_castSucc (α := fun _ => _) w r.val i
      have hs : s ∈ U₀.val.underlying.obj.domain.carrier := by
        refine (hmem s).mpr ((mem_densGraph_iff F.rep.family.form Y s).mpr ⟨?_, ?_⟩)
        · rw [hs1]; exact r.property
        · change Fin.snoc (α := fun _ => CanonicalRV.RVSort M) r.val w (Fin.last _) = _
          rw [Fin.snoc_last]
          exact congrArg F.rep.family.form.value (Subtype.ext (Prod.ext rfl hs1.symm))
      exact ⟨⟨s, hs⟩, Subtype.ext hs1⟩
  have hCoord : ∀ s, V.val.underlying.obj.value (f s) = U₀.val.underlying.obj.value s := fun _ => rfl
  have hForm : ∀ s, V.val.form.value (f s) = U₀.val.form.value s := by
    intro s
    change F.rep.family.form.value ⟨(Y, s.val ∘ Fin.castAdd 1), hmap s⟩ = s.val (Fin.last _)
    exact (hlast s).symm
  have hU : VolumeObjectGamma U₀.val T'.base := (HK.RVVolumeObject.Gamma.positive_iff _).mp U₀.property
  have hV : VolumeObjectGamma V.val T'.base := (HK.RVVolumeObject.Gamma.positive_iff _).mp V.property
  let e : RVVolumeIso U₀.val V.val :=
    RVVolumeIso.of_preserving_coordinates_full T'.hc (S.extCodeContext Y)
      (SpecialTransformations.Section4.rvFiniteIsoOfAmbient
        (SpecialTransformations.Section4.rvIsoOfVolumePreservingBijection f hf hCoord)) hCoord hForm
  have h1 := gammaVolumeBlowupClass_iso T'.hc (S.extCodeContext Y) T'.base
    (U := ⟨U₀.val, hU⟩) (V := ⟨V.val, hV⟩) e
    (gamma_volume_iso_of_full_map e f (gamma_essential_volume_domain _ hU.coordinates)
      (gamma_rv_coordinate_map T'.hc f (Fin.castAdd 1) hU.domain_graph (fun _ => rfl)) (fun _ => rfl))
  rw [krcValue, krcValue, krcExt_krcOf, rowValue, rowValue, classExt_rvClass]
  exact congrArg (T'.krcOf (k+1)) h1

end Setting

end FourierSection2
