import FourierSection5.BoundedPaper

/-!
# Section 5 over `KRC^⋄`: Lemmas 5.2 and 5.13 with the radius given by a definable `𝔬`-partition

In Lemma 5.2 and in the first two assertions of Lemma 5.13, the radius `γ_a` attached to a
point `a` is given as a definable `𝔬`-partition `p` (in the paper it is obtained from the definability of the set where
two distributions agree, which is not available for values in `KCC^⋄`).

* `exists_named_bound`: **definable completeness of `Γ`**: if `p(A)` is bounded above, for `p : A → Γ` with a graph
  definable over a set `T` of parameters, then its supremum is definable over `T` (the canonical endpoint of the set of
  upper bounds, and the definability of the order on codes).
* `exists_gamma_bound_ball`: **Lemma 6.5 with a bound in `Γ` of the base**: a definable `𝔬`-partition of a polydisc
  `𝔬(a, v(c))` is bounded above by a radius definable over the field part of the base
  (`DiamondIntegral.Section2.lemma_2_53_vf` on the polydisc, which is closed and bounded; then `exists_named_bound`).
  `exists_point_bound_ball`: hence by the value of a point of the base (`Setting.exists_point_above`).
* `VPart.ofPartition`: the data of Lemma 5.3 and Corollary 5.4 (`BoundedVarPartition`) from a definable `𝔬`-partition,
  with the bound of Lemma 6.5 instead of a bound given as a datum; `Dist.cor_5_4_partition`: Corollary 5.4 in that form.
* `Dist.val_eq_of_ball_partition`: **Lemma 5.2 on a polydisc** (the proof of the paper: coherence at a radius above
  the bound). `Dist.val_eq_zero_of_ball_partition`: **Lemma 5.13, first assertion** (on a polydisc).
* **`Dist.lemma_5_2`**: for an `𝔬`-partition `p` of `VFⁿ` definable over `S`, if `𝔡₁(x, δ) = 𝔡₂(x, δ)` for all `x` and
  all `δ ≥ p(x)`, then `𝔡₁ = 𝔡₂`. **`Dist.lemma_5_13_essential`**: if `𝔡(x, δ) = 0` for all `x` and all `δ ≥ p(x)`,
  then `𝔡 = 0` (the regular distribution of `0`).

No hypothesis on the base beyond those of `Setting` is used here.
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
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

/-! ### A definable function into `Γ` that is bounded above has a definable bound -/

section NamedBound

variable {n : ℕ}

theorem codeValue_le_iff_iLe (a b : M) (ha : GammaParameters.NonzeroRV a) (hb : GammaParameters.NonzeroRV b) :
    GammaParameters.codeValue a ≤ GammaParameters.codeValue b ↔ iLe a b := by
  have hva : (GammaParameters.codeValue a).val = Values.vrv (⟨a, ha.1⟩ : RVInfinity M) := by
    rw [GammaParameters.codeValue, dif_pos ha]; rfl
  have hvb : (GammaParameters.codeValue b).val = Values.vrv (⟨b, hb.1⟩ : RVInfinity M) := by
    rw [GammaParameters.codeValue, dif_pos hb]; rfl
  rw [← Values.vrv_le_iff ⟨a, ha.1⟩ ⟨b, hb.1⟩, ← hva, ← hvb]
  exact Iff.rfl

theorem nonzero_of_pullback {Y : Set (Gamma M)} {t : M} (h : t ∈ Values.gammaPullback Y) :
    GammaParameters.NonzeroRV t := ⟨h.choose, h.choose_spec.choose⟩

/-- The upper bounds of `p(A)`. -/
def ubSet (A : Set (Fin n → VF M)) (p : (Fin n → VF M) → Gamma M) : Set (Gamma M) := {δ | ∀ x ∈ A, p x ≤ δ}

theorem imageCodes_definable {T : Set M} {A : Set (Fin n → VF M)} {p : (Fin n → VF M) → Gamma M}
    (hdef : T.Definable LRV (vfGammaGraph A p)) :
    T.Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback (p '' A)} := by
  rw [← vfGammaGraph_image_codes]
  exact hdef.image_comp _

theorem ubCodes_definable {T : Set M} {A : Set (Fin n → VF M)} {p : (Fin n → VF M) → Gamma M}
    (hdef : T.Definable LRV (vfGammaGraph A p)) :
    T.Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback (ubSet A p)} := by
  have hI := imageCodes_definable hdef
  have hcmp : T.Definable LRV {w : Fin 1 ⊕ Fin 1 → M | iLe (w (.inr 0)) (w (.inl 0))} :=
    rvCode_compare_definable (Set.DefinableFun.proj LRV (A := T) (i := (Sum.inr 0 : Fin 1 ⊕ Fin 1)))
      (Set.DefinableFun.proj LRV (A := T) (i := (Sum.inl 0 : Fin 1 ⊕ Fin 1)))
  have hE := ((hI.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin 1 ⊕ Fin 1))).inter hcmp.compl).exists_of_finite
  have hNZ : T.Definable LRV {z : Fin 1 → M | GammaParameters.NonzeroRV (z 0)} := GammaParameters.nonzero_rv_definable T
  convert hNZ.inter hE.compl using 1
  ext z
  constructor
  · intro hz
    have hz' : z 0 ∈ Values.gammaPullback (ubSet A p) := hz
    have hnz := nonzero_of_pullback hz'
    have hU : ∀ x ∈ A, p x ≤ GammaParameters.codeValue (z 0) :=
      (GammaParameters.gammaPullback_mem_codeValue_iff _ _ hnz).mp hz'
    refine ⟨hnz, ?_⟩
    rintro ⟨t, ht1, ht2⟩
    have ht1' : t 0 ∈ Values.gammaPullback (p '' A) := ht1
    have ht2' : ¬ iLe (t 0) (z 0) := ht2
    have htn := nonzero_of_pullback ht1'
    obtain ⟨x, hx, hpx⟩ := (GammaParameters.gammaPullback_mem_codeValue_iff _ _ htn).mp ht1'
    exact ht2' ((codeValue_le_iff_iLe _ _ htn hnz).mp (by rw [← hpx]; exact hU x hx))
  · rintro ⟨hnz, hno⟩
    have hnz' : GammaParameters.NonzeroRV (z 0) := hnz
    show z 0 ∈ Values.gammaPullback (ubSet A p)
    refine (GammaParameters.gammaPullback_mem_codeValue_iff _ _ hnz').mpr (fun x hx => ?_)
    obtain ⟨t₀, ht₀, hv⟩ := GammaParameters.EndpointLogic.codeValue_surjective (p x)
    by_contra hlt
    refine hno ⟨fun _ => t₀, ?_, ?_⟩
    · show t₀ ∈ Values.gammaPullback (p '' A)
      exact (GammaParameters.gammaPullback_mem_codeValue_iff _ _ ht₀).mpr ⟨x, hx, hv.symm⟩
    · show ¬ iLe t₀ (z 0)
      intro hle
      exact hlt (by rw [← hv]; exact (codeValue_le_iff_iLe _ _ ht₀ hnz').mpr hle)

/-- **Definable completeness of `Γ`**: if the image `p(A)` of a function into `Γ` with a `T`-definable graph is
bounded above, then its supremum is definable over `T`. -/
theorem exists_named_bound (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M)) {T : Set M}
    {A : Set (Fin n → VF M)} {p : (Fin n → VF M) → Gamma M} (hdef : T.Definable LRV (vfGammaGraph A p))
    (hne : A.Nonempty) (hbdd : BddAbove (p '' A)) :
    ∃ β : Gamma M, Bounded.GammaNamed T β ∧ ∀ x ∈ A, p x ≤ β := by
  have hU1 := ubCodes_definable hdef
  have hUb : GammaParameters.GammaDefinableOverBase (⟨T, ∅⟩ : ParameterBase M) (ubSet A p) :=
    (gamma_real_codes_iff hc T _).mpr hU1
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨B, hB⟩ := hbdd
  have hBU : B ∈ ubSet A p := fun x hx => hB ⟨x, hx, rfl⟩
  obtain ⟨δ, hδ⟩ := exists_lt (p x₀)
  have hδU : δ ∉ ubSet A p := fun h => absurd (h x₀ hx₀) (not_le.mpr hδ)
  have hbb : FiniteThresholds.BoundedBelow (ubSet A p) := ⟨p x₀, fun y hy => hy x₀ hx₀⟩
  obtain ⟨c, hcE⟩ := GammaParameters.gamma_canonical_endpoint_exists h00 _ (ubSet A p) hUb ⟨B, hBU⟩ ⟨δ, hδU⟩
  have hinf : FiniteThresholds.IsInfimum (ubSet A p) c := by
    rcases hcE with ⟨_, h⟩ | ⟨hnb, _⟩
    · exact h
    · exact absurd hbb hnb
  have hcU : c ∈ ubSet A p := fun x hx => hinf.2 (p x) (fun y hy => hy x hx)
  refine ⟨c, ?_, hcU⟩
  have hcmp : T.Definable LRV {w : Fin 1 ⊕ Fin 1 → M | iLe (w (.inl 0)) (w (.inr 0))} :=
    rvCode_compare_definable (Set.DefinableFun.proj LRV (A := T) (i := (Sum.inl 0 : Fin 1 ⊕ Fin 1)))
      (Set.DefinableFun.proj LRV (A := T) (i := (Sum.inr 0 : Fin 1 ⊕ Fin 1)))
  have hE := ((hU1.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin 1 ⊕ Fin 1))).inter hcmp.compl).exists_of_finite
  show T.Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {c}}
  convert hU1.inter hE.compl using 1
  ext z
  constructor
  · intro hz
    have hz' : z 0 ∈ Values.gammaPullback {c} := hz
    have hnz := nonzero_of_pullback hz'
    have hzc : GammaParameters.codeValue (z 0) = c := (GammaParameters.gammaPullback_mem_codeValue_iff _ _ hnz).mp hz'
    refine ⟨?_, ?_⟩
    · show z 0 ∈ Values.gammaPullback (ubSet A p)
      exact (GammaParameters.gammaPullback_mem_codeValue_iff _ _ hnz).mpr (by rw [hzc]; exact hcU)
    · rintro ⟨t, ht1, ht2⟩
      have ht1' : t 0 ∈ Values.gammaPullback (ubSet A p) := ht1
      have ht2' : ¬ iLe (z 0) (t 0) := ht2
      have htn := nonzero_of_pullback ht1'
      have htU := (GammaParameters.gammaPullback_mem_codeValue_iff _ _ htn).mp ht1'
      exact ht2' ((codeValue_le_iff_iLe _ _ hnz htn).mp (by rw [hzc]; exact hinf.1 _ htU))
  · rintro ⟨hzU, hno⟩
    have hzU' : z 0 ∈ Values.gammaPullback (ubSet A p) := hzU
    have hnz := nonzero_of_pullback hzU'
    have hzUb := (GammaParameters.gammaPullback_mem_codeValue_iff _ _ hnz).mp hzU'
    show z 0 ∈ Values.gammaPullback {c}
    refine (GammaParameters.gammaPullback_mem_codeValue_iff _ _ hnz).mpr ?_
    show GammaParameters.codeValue (z 0) = c
    refine le_antisymm ?_ (hinf.1 _ hzUb)
    obtain ⟨t₀, ht₀, hv⟩ := GammaParameters.EndpointLogic.codeValue_surjective c
    by_contra hlt
    refine hno ⟨fun _ => t₀, ?_, ?_⟩
    · show t₀ ∈ Values.gammaPullback (ubSet A p)
      exact (GammaParameters.gammaPullback_mem_codeValue_iff _ _ ht₀).mpr (by rw [hv]; exact hcU)
    · show ¬ iLe (z 0) t₀
      intro hle
      exact hlt (by rw [← hv]; exact (codeValue_le_iff_iLe _ _ hnz ht₀).mpr hle)

end NamedBound

/-! ### A definable `𝔬`-partition of a polydisc is bounded by the value of a point of the base -/

section BallBound

variable {n : ℕ}

/-- The domain of a function with a definable graph is definable. -/
theorem domain_definable {T : Set M} {A : Set (Fin n → VF M)} {p : (Fin n → VF M) → Gamma M}
    (hdef : T.Definable LRV (vfGammaGraph A p)) : T.Definable LRV (vfValues '' A) := by
  have h := hdef.image_comp (Sum.inl : Fin n → Fin n ⊕ Fin 1)
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t₀, ht₀, hv⟩ := GammaParameters.EndpointLogic.codeValue_surjective (p x)
    exact ⟨Sum.elim (vfValues x) (fun _ => t₀), ⟨ht₀, x, hx, rfl, hv⟩, rfl⟩
  · rintro ⟨w, ⟨-, x, hx, hxw, -⟩, rfl⟩
    exact ⟨x, hx, hxw⟩

/-- The graph of the restriction of `p` to a definable set. -/
theorem vfGammaGraph_restrict (A : Set (Fin n → VF M)) (p : (Fin n → VF M) → Gamma M) :
    vfGammaGraph A p = vfGammaGraph Set.univ p ∩ {z | z ∘ Sum.inl ∈ vfValues '' A} := by
  ext z
  constructor
  · rintro ⟨hnz, x, hx, hxz, hv⟩
    exact ⟨⟨hnz, x, Set.mem_univ _, hxz, hv⟩, x, hx, hxz⟩
  · rintro ⟨⟨hnz, x, -, hxz, hv⟩, x', hx', hx'z⟩
    have hxx : x' = x := vfValues_injective (hx'z.trans hxz.symm)
    exact ⟨hnz, x, hxx ▸ hx', hxz, hv⟩

theorem graph_restrict_definable {T : Set M} {A : Set (Fin n → VF M)} {p : (Fin n → VF M) → Gamma M}
    (hp : T.Definable LRV (vfGammaGraph Set.univ p)) (hA : T.Definable LRV (vfValues '' A)) :
    T.Definable LRV (vfGammaGraph A p) := by
  rw [vfGammaGraph_restrict]
  exact hp.inter (hA.preimage_comp Sum.inl)

/-- The raw points of the polydisc `𝔬(a, γ)`. -/
def ballRaw (a : Fin n → VF M) (γ : Gamma M) : Set (Fin n → M) :=
  {z | (∀ k, iVF (z k)) ∧ ∃ t : Fin 1 → M, t 0 ∈ Values.gammaPullback {γ} ∧
    Sum.elim (Sum.elim (fun i => (a i).val) z) t ∈ rawGammaBallRelation n}

theorem vfValues_vfBall (a : Fin n → VF M) (γ : Gamma M) : vfValues '' vfBall a γ = ballRaw a γ := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t₀, ht₀, hv⟩ := GammaParameters.EndpointLogic.codeValue_surjective γ
    exact ⟨fun k => (x k).property, fun _ => t₀,
      (GammaParameters.gammaPullback_mem_codeValue_iff _ t₀ ht₀).mpr hv,
      (rawGammaBallRelation_iff a x t₀ ht₀).mpr (hv ▸ hx)⟩
  · rintro ⟨hvf, t, ht, hball⟩
    have hu := nonzero_of_pullback ht
    have hv : GammaParameters.codeValue (t 0) = γ := (GammaParameters.gammaPullback_mem_codeValue_iff _ (t 0) hu).mp ht
    let x : Fin n → VF M := fun k => ⟨z k, hvf k⟩
    have hxz : vfValues x = z := rfl
    have ht' : t = fun _ => t 0 := funext fun j => by rw [Subsingleton.elim j 0]
    refine ⟨x, ?_, hxz⟩
    rw [ht'] at hball
    have h := (rawGammaBallRelation_iff a x (t 0) hu).mp hball
    rwa [hv] at h

/-- **The polydisc `𝔬(a, γ)` is definable** over a set containing `a` over which `γ` is definable. -/
theorem vfBall_definable {T : Set M} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ T) {γ : Gamma M}
    (hγ : Bounded.GammaNamed T γ) : T.Definable LRV (vfValues '' vfBall a γ) := by
  rw [vfValues_vfBall]
  have hU := SpecialTransformations.Section8.vfRawUniverse_definable T n
  have hg : T.DefinableMap LRV (fun w : Fin n ⊕ Fin 1 → M =>
      Sum.elim (Sum.elim (fun i => (a i).val) (fun i => w (.inl i))) (fun j => w (.inr j))) := by
    rintro ((j | j) | j)
    · exact LRV.definableFun_const _ (ha j)
    · exact Set.DefinableFun.proj LRV
    · exact Set.DefinableFun.proj LRV
  have hA := ((hγ.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin n ⊕ Fin 1))).inter
    ((rawGammaBallRelation_definable T n).preimage_map hg)).exists_of_finite
  convert hU.inter hA using 1
  ext z
  simp only [ballRaw, Set.mem_setOf_eq, Set.mem_inter_iff]
  exact and_congr Iff.rfl (exists_congr fun t => and_congr Iff.rfl Iff.rfl)

theorem ballV_eq (a : Fin n → VF M) {c : VF M} (hc : c ≠ 0) : ballV a c = vfBall a (finiteValue c hc) :=
  Set.ext fun x => (mem_vfBall_iff hc a x).symm

theorem isClosed_ballV (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0) : IsClosed (ballV a c) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  refine Filter.mem_of_superset (vfBall_mem_nhds modelValued_compatible y (finiteValue c hc))
    (fun z hz hzA => hy fun i => ?_)
  have hz' := (mem_vfBall_iff hc y z).mp hz
  have he : y i - a i = (z i - a i) - (z i - y i) := by ring
  rw [he]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hzA i) (hz' i))

theorem inBox_of_ballV {a x : Fin n → VF M} {c e : VF M} (hae : InBox e a) (hce : Valued.v c ≤ Valued.v e)
    (hx : x ∈ ballV a c) : InBox e x := fun i => by
  have e1 : x i = (x i - a i) + a i := by ring
  rw [e1]; exact Valuation.map_add_le _ ((hx i).le.trans hce) (hae i)

/-- **Lemma 6.5 with a bound in `Γ` of the base**: a definable `𝔬`-partition `p` of the polydisc `𝔬(a, v(c))`, with the
graph of `p` over `T`, is bounded above by a radius `β` definable over the field part of `T`. -/
theorem exists_gamma_bound_ball (T : Setting M) (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0) (e : VF M) (he : e ≠ 0)
    (hae : InBox e a) (hce : Valued.v c ≤ Valued.v e) (p : (Fin n → VF M) → Gamma M)
    (hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p))
    (hpart : IsOpenDiscPartition (ballV a c) p) :
    ∃ β : Gamma M, Bounded.GammaNamed (T.C.base : Set M) β ∧ ∀ x ∈ ballV a c, p x ≤ β := by
  have hbdd := (lemma_2_53_vf T.C.model00 T.hc T.C.uncountable T.C.saturated modelValued_compatible (ballV a c)
    (domain_definable hdef) (isClosed_ballV a c hc) ⟨finiteValue e he, fun x hx i => by
      rw [finiteValue_val, vle_iff]; exact inBox_of_ballV hae hce hx i⟩ p hpart hdef).2
  have hne : (ballV a c).Nonempty := ⟨a, fun i => by rw [sub_self, map_zero]; exact v_pos hc⟩
  exact exists_named_bound T.C.model00 T.hc hdef hne hbdd

/-- **Lemma 6.5 with a bound in the base**, as the value of a point: the bound of `exists_gamma_bound_ball` is below
the value of a point of `T`. -/
theorem exists_point_bound_ball (T : Setting M) (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0) (e : VF M) (he : e ≠ 0)
    (hae : InBox e a) (hce : Valued.v c ≤ Valued.v e) (p : (Fin n → VF M) → Gamma M)
    (hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p))
    (hpart : IsOpenDiscPartition (ballV a c) p) :
    ∃ r : VF M, r ≠ 0 ∧ r.val ∈ (T.C.base : Set M) ∧ ∀ x ∈ ballV a c, (p x).val < vfValue r := by
  obtain ⟨β, hβ, hpβ⟩ := exists_gamma_bound_ball T a c hc e he hae hce p hdef hpart
  obtain ⟨r, hr0, hrT, -, hlt⟩ := T.exists_point_above β hβ
  exact ⟨r, hr0, hrT, fun x hx => lt_of_le_of_lt (show (p x).val ≤ β.val from hpβ x hx) hlt⟩

/-- **The data of Lemma 5.3 and Corollary 5.4 from a definable `𝔬`-partition**: the bound of the partition is the one of
Lemma 6.5, not a datum. The radii `p(x) ≥ v(c)` are values of points `ρ(x)` of `T⟨x⟩`. -/
def VPart.ofPartition (T : Setting M) (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M)
    (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
    (hae : InBox e a) (hce : Valued.v c ≤ Valued.v e) (p : (Fin n → VF M) → Gamma M)
    (hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p))
    (hpart : IsOpenDiscPartition (ballV a c) p) (rad : (Fin n → VF M) → VF M) (hrad0 : ∀ x, rad x ≠ 0)
    (hradT : ∀ x, (rad x).val ∈ ((ext0 T x).C.base : Set M))
    (hrad : ∀ x ∈ ballV a c, finiteValue (rad x) (hrad0 x) = p x)
    (hin : ∀ x ∈ ballV a c, Valued.v (rad x) ≤ Valued.v c) : VPart T n where
  a := a
  c := c
  hc := hc
  ha := ha
  hcT := hcT
  p := p
  hdef := hdef
  hpart := hpart
  rad := rad
  hrad0 := hrad0
  hradT := hradT
  hrad := hrad
  hin := hin
  cβ := (exists_point_bound_ball T a c hc e he hae hce p hdef hpart).choose
  hcβ := (exists_point_bound_ball T a c hc e he hae hce p hdef hpart).choose_spec.1
  hcβT := (exists_point_bound_ball T a c hc e he hae hce p hdef hpart).choose_spec.2.1
  hβ := fun x hx => by
    have h1 := (exists_point_bound_ball T a c hc e he hae hce p hdef hpart).choose_spec.2.2 x hx
    rw [← hrad x hx, finiteValue_val] at h1
    exact ((vlt_iff _ _).mp h1).le
  E := e
  hE := he
  hET := heT
  haE := hae
  hcE := hce

end BallBound

/-! ### Lemmas 5.2 and 5.13 with the radius given by a definable `𝔬`-partition -/

section Partition

variable {S : Setting M} {n : ℕ}

/-- **Lemma 5.2 on a polydisc**: let `p` be an `𝔬`-partition of `𝔬(a, v(c))` definable over `T`. If
`𝔡₁(x, δ) = 𝔡₂(x, δ)` for every `x ∈ 𝔬(a, v(c))` and every radius `δ ≥ p(x)`, then `𝔡₁(a, v(c)) = 𝔡₂(a, v(c))`.
Proof of the paper: `p` is bounded by a radius `β` of the base (Lemma 6.5), and both values are the integral over the
polydisc of the common density at the radius `β` (coherence). -/
theorem Dist.val_eq_of_ball_partition {D₁ D₂ : Dist S n} (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a)
    (hce : Valued.v c ≤ Valued.v e) (p : (Fin n → VF M) → Gamma M)
    (hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p)) (hpart : IsOpenDiscPartition (ballV a c) p)
    (h : ∀ x ∈ ballV a c, ∀ (δ : Gamma M) (hδ : Bounded.GammaNamed ((ext0 T x).C.base : Set M) δ), p x ≤ δ →
      D₁.ball (ext0 T x) (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 (S := T) x) δ hδ =
        D₂.ball (ext0 T x) (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 (S := T) x) δ hδ) :
    D₁.val T hST a ha c hc hcT e he heT = D₂.val T hST a ha c hc hcT e he heT := by
  obtain ⟨r₀, hr₀0, hr₀T, hpr⟩ := exists_point_bound_ball T a c hc e he hae hce p hdef hpart
  set r := minPt r₀ c with hr
  have hr0 : r ≠ 0 := minPt_ne_zero hr₀0 hc
  have hrT : r.val ∈ (T.C.base : Set M) := minPt_mem hr₀T hcT
  have hrc : Valued.v r ≤ Valued.v c := minPt_le_right _ _
  have hfam : mulIFn T n (indBall T a c hc ha hcT) (ifnBc (sce_le hST hrT heT) (D₁.fam r e hr0 he)) =
      mulIFn T n (indBall T a c hc ha hcT) (ifnBc (sce_le hST hrT heT) (D₂.fam r e hr0 he)) := by
    refine ifn_ext_valAt fun x => ?_
    have h₀ := base_subset_ext0 T x
    have hx := coord_mem_ext0 (S := T) x
    rw [ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_indBall]
    by_cases hxB : x ∈ ballV a c
    · congr 1
      rw [ifnBc_ifnBc, ifnBc_ifnBc]
      have hxe : InBox e x := inBox_of_ballV hae hce hxB
      have hδ := (ext0 T x).finiteValue_named_of_mem r hr0 (h₀ hrT)
      have hlt : (p x).val < vfValue r :=
        lt_of_lt_of_le (hpr x hxB) ((vle_iff r₀ r).mpr (minPt_le_left _ _))
      have hle : p x ≤ finiteValue r hr0 := le_of_lt (show p x < finiteValue r hr0 from hlt)
      have h1 := D₁.ball_eq_val (ext0 T x) (hST.trans h₀) x hx r hr0 (h₀ hrT) e he (h₀ heT) hxe (hrc.trans hce) hδ
      have h2 := D₂.ball_eq_val (ext0 T x) (hST.trans h₀) x hx r hr0 (h₀ hrT) e he (h₀ heT) hxe (hrc.trans hce) hδ
      exact h1.symm.trans ((h x hxB _ hδ hle).trans h2)
    · rw [valAt_indBall_not_mem _ _ _ _ _ _ _ hxB, zero_mul, zero_mul]
  have c1 := D₁.coh T hST c r e hc hr0 he hcT hrT heT a ha hrc hae hce
  have c2 := D₂.coh T hST c r e hc hr0 he hcT hrT heT a ha hrc hae hce
  rw [hfam] at c1
  have h3 := c1.trans c2.symm
  have key : ∀ v : KCC T, toKCC T (cPow T n r hr0 hrT) * (toKCC T (oPow' T n r hr0 hrT) * v) = v := fun v => by
    rw [← mul_assoc, ← map_mul, mul_comm (cPow T n r hr0 hrT), oPow'_mul_cPow, map_one, one_mul]
  calc D₁.val T hST a ha c hc hcT e he heT
      = toKCC T (cPow T n r hr0 hrT) * (toKCC T (oPow' T n r hr0 hrT) * D₁.val T hST a ha c hc hcT e he heT) :=
        (key _).symm
    _ = toKCC T (cPow T n r hr0 hrT) * (toKCC T (oPow' T n r hr0 hrT) * D₂.val T hST a ha c hc hcT e he heT) :=
        congrArg (toKCC T (cPow T n r hr0 hrT) * ·) h3
    _ = D₂.val T hST a ha c hc hcT e he heT := key _

/-- **Corollary 5.4** for a definable `𝔬`-partition `p` of `𝔬(a, v(c))` with `p ≥ v(c)` (no bound of `p` is assumed):
`𝔡(a, v(c)) = ∫_{x ∈ 𝔬(a, v(c))} 𝐨_{p(x)}^{-n} 𝔡(x, p(x))`, the integrand being the density `VPart.dens` (its values:
`VPart.valAt_G`). -/
theorem Dist.cor_5_4_partition (D : Dist S n) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a)
    (hce : Valued.v c ≤ Valued.v e) (p : (Fin n → VF M) → Gamma M)
    (hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p)) (hpart : IsOpenDiscPartition (ballV a c) p)
    (rad : (Fin n → VF M) → VF M) (hrad0 : ∀ x, rad x ≠ 0) (hradT : ∀ x, (rad x).val ∈ ((ext0 T x).C.base : Set M))
    (hrad : ∀ x ∈ ballV a c, finiteValue (rad x) (hrad0 x) = p x)
    (hin : ∀ x ∈ ballV a c, Valued.v (rad x) ≤ Valued.v c) :
    integralIFn T n ((VPart.ofPartition T a ha c hc hcT e he heT hae hce p hdef hpart rad hrad0 hradT hrad hin).dens D hST) =
      D.val T hST a ha c hc hcT e he heT :=
  VPart.cor_5_4 _ D hST

/-- The zero distribution has the values `0`. -/
theorem Dist.ball_regDist_zero (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ) :
    (regDist (0 : IFn S n)).ball T hST a ha δ hδ = 0 := by
  rw [Dist.ball_regDist]
  have hz : mulIFn T n (ifnBc hST (0 : IFn S n)) (gball a ha δ hδ) = 0 := ifn_ext fun x => by
    rw [valueKCC_mulIFn, valueKCC_ifnBc, valueKCC_zero', map_zero, zero_mul, valueKCC_zero']
  rw [hz, map_zero]

/-- **Lemma 5.13 on a polydisc**: let `p` be an `𝔬`-partition of `𝔬(a, v(c))` definable over `T`. If `𝔡(x, δ) = 0`
for every `x ∈ 𝔬(a, v(c))` and every radius `δ ≥ p(x)` (the points of the polydisc are not essential points of `𝔡`, with
the vanishing radius `p`), then `𝔡(a, v(c)) = 0`. -/
theorem Dist.val_eq_zero_of_ball_partition {D : Dist S n} (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a)
    (hce : Valued.v c ≤ Valued.v e) (p : (Fin n → VF M) → Gamma M)
    (hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p)) (hpart : IsOpenDiscPartition (ballV a c) p)
    (h : ∀ x ∈ ballV a c, ∀ (δ : Gamma M) (hδ : Bounded.GammaNamed ((ext0 T x).C.base : Set M) δ), p x ≤ δ →
      D.ball (ext0 T x) (hST.trans (base_subset_ext0 T x)) x (coord_mem_ext0 (S := T) x) δ hδ = 0) :
    D.val T hST a ha c hc hcT e he heT = 0 := by
  have h' := Dist.val_eq_of_ball_partition (D₁ := D) (D₂ := regDist 0) T hST a ha c hc hcT e he heT hae hce p hdef
    hpart (fun x hx δ hδ hle => by rw [h x hx δ hδ hle, Dist.ball_regDist_zero])
  rw [h', ← (regDist (0 : IFn S n)).ball_eq_val T hST a ha c hc hcT e he heT hae hce
    (T.finiteValue_named_of_mem c hc hcT), Dist.ball_regDist_zero]

namespace Dist

/-- **Lemma 5.2**, with the radius given by a definable `𝔬`-partition: let `p : VFⁿ → Γ` be an `𝔬`-partition of `VFⁿ`
definable over `S`. If `𝔡₁(x, δ) = 𝔡₂(x, δ)` for every point `x` and every radius `δ ≥ p(x)`, then `𝔡₁ = 𝔡₂`. -/
theorem lemma_5_2 {D₁ D₂ : Dist S n} (p : (Fin n → VF M) → Gamma M)
    (hdef : (S.C.base : Set M).Definable LRV (vfGammaGraph Set.univ p)) (hpart : IsOpenDiscPartition Set.univ p)
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (x : Fin n → VF M)
      (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ),
        p x ≤ δ → D₁.ball T hST x hx δ hδ = D₂.ball T hST x hx δ hδ) : D₁ = D₂ := by
  refine Dist.ext_val fun T hST a ha c hc hcT e he heT hae hce => ?_
  refine Dist.val_eq_of_ball_partition T hST a ha c hc hcT e he heT hae hce p ?_
    (fun x _ y _ hy => hpart x (Set.mem_univ _) y (Set.mem_univ _) hy) (fun x _ δ hδ hle => h _ _ x _ δ hδ hle)
  exact graph_restrict_definable (hdef.mono hST)
    (by rw [ballV_eq a hc]; exact vfBall_definable a ha (T.finiteValue_named_of_mem c hc hcT))

/-- **Lemma 5.13, second assertion**: if no point is an essential point of `𝔡`, the vanishing radius being a definable
`𝔬`-partition `p` of `VFⁿ` (`𝔡(x, δ) = 0` for every point `x` and every radius `δ ≥ p(x)`), then `𝔡 = 0`. -/
theorem lemma_5_13_essential {D : Dist S n} (p : (Fin n → VF M) → Gamma M)
    (hdef : (S.C.base : Set M).Definable LRV (vfGammaGraph Set.univ p)) (hpart : IsOpenDiscPartition Set.univ p)
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (x : Fin n → VF M)
      (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (δ : Gamma M) (hδ : Bounded.GammaNamed (T.C.base : Set M) δ),
        p x ≤ δ → D.ball T hST x hx δ hδ = 0) : D = regDist 0 :=
  lemma_5_2 p hdef hpart (fun T hST x hx δ hδ hle => by rw [h T hST x hx δ hδ hle, Dist.ball_regDist_zero])

end Dist

end Partition

end FourierSection5.Bdd
