import FourierSection5.QuestionCClosedTube
import FubiniTheorems.Comparison.PuiseuxModels.PuiseuxMonsterAmbient
import Section6.NativeAmalgamation
import ConcreteACVF
import ConcreteExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Filter Topology FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section8
open SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

open HahnSeries DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal

private local instance : LRV.Structure Carrier := canonicalInterpret
private local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

private def separationScale {n : ℕ} (_hn : 0 < n) : ℚ →+ ℚ where
  toFun q := (n : ℚ) * q
  map_zero' := mul_zero _
  map_add' q r := mul_add _ q r

private theorem separationScale_le {n : ℕ} (hn : 0 < n) (q r : ℚ) :
    separationScale hn q ≤ separationScale hn r ↔ q ≤ r :=
  mul_le_mul_iff_right₀ (by exact_mod_cast hn)

private theorem separationScale_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (separationScale hn) := by
  intro q r h
  exact le_antisymm ((separationScale_le hn _ _).mp h.le) ((separationScale_le hn _ _).mp h.ge)

private def separationScaleHahn {n : ℕ} (hn : 0 < n) : HahnSeries ℚ ℂ →+* HahnSeries ℚ ℂ :=
  embDomainRingHom (separationScale hn) (separationScale_injective hn) (separationScale_le hn)

private theorem separationScaleHahn_laurent {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (f : HahnSeries ℤ ℂ) :
    separationScaleHahn hn (laurentToRational hm f) = laurentToRational hm (laurentScale hn f) := by
  change embDomain _ (embDomain _ f) = embDomain _ (embDomain _ f)
  rw [hahnEmbDomain_comp, hahnEmbDomain_comp]
  congr 1
  ext z
  change (n : ℚ) * ((z : ℚ) / m) = ((n : ℤ) * z : ℤ) / (m : ℚ)
  push_cast
  ring

private def separationScalePuiseux {n : ℕ} (hn : 0 < n) : DiamondIntegral.Section5.PuiseuxSeries ℂ →+* DiamondIntegral.Section5.PuiseuxSeries ℂ :=
  ((separationScaleHahn hn).comp (puiseuxSubfield ℂ).subtype).codRestrict (puiseuxSubfield ℂ) (by
    intro f
    obtain ⟨m, hm, g, hg⟩ := puiseuxSeries_finite_level f
    change ∃ (k : ℕ) (hk : 0 < k), separationScaleHahn hn (f : HahnSeries ℚ ℂ) ∈
      (laurentToRational (k := ℂ) hk).fieldRange
    refine ⟨m, hm, ⟨laurentScale hn g, ?_⟩⟩
    rw [← hg, separationScaleHahn_laurent])

private theorem separationScalePuiseux_base {n : ℕ} (hn : 0 < n) (f : DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (hf : (f : HahnSeries ℚ ℂ) ∈ (laurentToRational (k := ℂ) hn).fieldRange) :
    separationScalePuiseux hn f ∈ puiseuxBaseSubfield ℂ := by
  obtain ⟨g, hg⟩ := hf
  change ∃ g : HahnSeries ℤ ℂ, laurentToPuiseux (by omega : 0 < 1) g = separationScalePuiseux hn f
  refine ⟨g, Subtype.ext ?_⟩
  change laurentToRational (by omega : 0 < 1) g = separationScaleHahn hn (f : HahnSeries ℚ ℂ)
  rw [← hg, separationScaleHahn_laurent, laurentToRational_scale]

private theorem separationScalePuiseux_valuation {n : ℕ} (hn : 0 < n) (f g : DiamondIntegral.Section5.PuiseuxSeries ℂ) :
    puiseuxValuation ℂ (separationScalePuiseux hn f) ≤
      puiseuxValuation ℂ (separationScalePuiseux hn g) ↔ puiseuxValuation ℂ f ≤ puiseuxValuation ℂ g := by
  let e : ℚ ↪o ℚ := ⟨⟨separationScale hn, separationScale_injective hn⟩, separationScale_le hn _ _⟩
  change (embDomain e (g : HahnSeries ℚ ℂ)).orderTop ≤ (embDomain e (f : HahnSeries ℚ ℂ)).orderTop ↔
    (g : HahnSeries ℚ ℂ).orderTop ≤ (f : HahnSeries ℚ ℂ).orderTop
  rw [orderTop_embDomain, orderTop_embDomain]
  exact (OrderEmbedding.withTopMap e).le_iff_le

private def separationScaleVF {n : ℕ} (hn : 0 < n) :
    VFType (M := Carrier) →+* VFType (M := Carrier) :=
  taggedFieldEquiv.symm.toRingHom.comp ((separationScalePuiseux hn).comp taggedFieldEquiv.toRingHom)

private theorem separationScaleVF_valuation {n : ℕ} (hn : 0 < n) (a b : VFType (M := Carrier)) :
    VFValued.predV (separationScaleVF hn a) (separationScaleVF hn b) ↔ VFValued.predV a b := by
  simp only [taggedFieldEquiv_valuation, separationScaleVF, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  exact separationScalePuiseux_valuation hn _ _

private def separationScaleEmbedding {n : ℕ} (hn : 0 < n) : Carrier ↪ₑ[LRV] Carrier :=
  SpecialTransformations.Section6.NativeAmalgamation.elementaryEmbedding_of_fullQE LocalAssembly.fullQE
    (CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨canonical_model_ACVF, canonicalInterpret_isCanonical⟩)
    (CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨canonical_model_ACVF, canonicalInterpret_isCanonical⟩)
    ((ValuedModelMap.toSortedEmbedding (separationScaleVF hn) (separationScaleVF_valuation hn)).toLRVEmbedding
      canonical_model_ACVF canonical_model_ACVF canonicalInterpret_isCanonical canonicalInterpret_isCanonical)

private theorem separationScaleEmbedding_vf {n : ℕ} (hn : 0 < n) (x : VFType (M := Carrier)) :
    separationScaleEmbedding hn x.val = (separationScaleVF hn x).val :=
  TypedModelMap.Components.carrierMap_vf _ x.property

private theorem separationScaleEmbedding_rv {n : ℕ} (hn : 0 < n) (x : VFType (M := Carrier)) :
    separationScaleEmbedding hn (CanonicalRV.encodedRv x).val = (CanonicalRV.encodedRv (separationScaleVF hn x)).val := by
  rw [show separationScaleEmbedding hn (CanonicalRV.encodedRv x).val =
    (ValuedModelMap.rvMap (separationScaleVF hn) (CanonicalRV.encodedRv x)).val from
      TypedModelMap.Components.carrierMap_rv _ (CanonicalRV.encodedRv x).property,
    ValuedModelMap.rvMap_encodedRv _ (separationScaleVF_valuation hn)]

private theorem separationTuple_level {n : ℕ} (f : Fin n → DiamondIntegral.Section5.PuiseuxSeries ℂ) :
    ∃ (m : ℕ) (hm : 0 < m), ∀ i,
      (f i : HahnSeries ℚ ℂ) ∈ (laurentToRational (k := ℂ) hm).fieldRange := by
  choose level pos laurent h using fun i => puiseuxSeries_finite_level (f i)
  let m := ∏ i, level i
  have hm : 0 < m := Finset.prod_pos fun i _ => pos i
  refine ⟨m, hm, fun i => laurentToRational_level_mono (pos i) hm ?_ ⟨laurent i, h i⟩⟩
  exact Finset.dvd_prod_of_mem level (Finset.mem_univ i)

private theorem separationVF_rv_representative (x : Carrier) :
    ∃ a : VFType (M := Carrier), x = a.val ∨ x = (CanonicalRV.encodedRv a).val := by
  rcases TypedModelMap.sort_cover x with h | h
  · exact ⟨⟨x, h⟩, Or.inl rfl⟩
  · obtain ⟨a, ha⟩ := CanonicalRV.encodedRv_surjective ⟨x, h⟩
    exact ⟨a, Or.inr (congrArg Subtype.val ha.symm)⟩

private theorem separationScaleEmbedding_base {n : ℕ} (hn : 0 < n) {x : Carrier}
    (a : VFType (M := Carrier)) (ha : x = a.val ∨ x = (CanonicalRV.encodedRv a).val)
    (hf : (taggedFieldEquiv a : HahnSeries ℚ ℂ) ∈ (laurentToRational (k := ℂ) hn).fieldRange) :
    baseCarrier (separationScaleEmbedding hn x) := by
  have hb := separationScalePuiseux_base hn (taggedFieldEquiv a) hf
  rcases ha with rfl | rfl
  · rw [separationScaleEmbedding_vf]
    exact hb
  · rw [separationScaleEmbedding_rv]
    let f := separationScalePuiseux hn (taggedFieldEquiv a)
    change baseCarrier ((CanonicalRV.encodedRv (taggedFieldEquiv.symm f)).val)
    have hr : (CanonicalRV.encodedRv (taggedFieldEquiv.symm f)).val = Sum.inr (rvOfField f) := by
      change (if ∀ i : Fin 1, @sortEval Carrier interpret .vf
        ((![Sum.inl f] : Fin 1 → Carrier) i) then Sum.inr (rvOfField f) else _) = _
      exact ite_eq_left (by intro i; fin_cases i; trivial)
    rw [hr]
    exact (baseCarrier_rv_iff _).mpr ⟨f, hb, rfl⟩

/-- A formula realized in the concrete Puiseux model has a realization over the Laurent base
of every Puiseux ambient. -/
theorem realize_over_puiseux_base (P : PuiseuxAmbient) {n : ℕ} (φ : LRV.Formula (Fin n))
    (h : ∃ a : Fin n → Carrier, φ.Realize a) :
    ∃ a : Fin n → P.N, (∀ i, a i ∈ P.G.real) ∧ φ.Realize a := by
  obtain ⟨a, ha⟩ := h
  choose f hf using fun i => separationVF_rv_representative (a i)
  obtain ⟨m, hm, hlevel⟩ := separationTuple_level (taggedFieldEquiv ∘ f)
  refine ⟨P.e ∘ separationScaleEmbedding hm ∘ a, ?_, ?_⟩
  · intro i
    have hbase := separationScaleEmbedding_base hm (f i) (hf i) (hlevel i)
    change P.e (separationScaleEmbedding hm (a i)) ∈ (P.G.real : Set P.N)
    rw [show (P.G.real : Set P.N) = P.G.base.real from rfl, P.hB]
    exact ⟨⟨_, hbase⟩, rfl⟩
  · exact (P.e.map_formula φ _).mpr ((separationScaleEmbedding hm).map_formula φ _ |>.mpr ha)

private def separationRationalValuation : Valuation ℚ (WithZero (Multiplicative ℤ)) where
  toFun q := if q = 0 then 0 else 1
  map_zero' := ite_eq_left rfl
  map_one' := ite_eq_right one_ne_zero
  map_mul' q r := by by_cases hq : q = 0 <;> by_cases hr : r = 0 <;> simp [hq, hr]
  map_add_le_max' q r := by
    by_cases hq : q = 0
    · subst q
      simp
    · rw [ite_eq_right hq]
      have hle : (if q + r = 0 then 0 else 1 : WithZero (Multiplicative ℤ)) ≤ 1 := by
        split <;> simp
      exact hle.trans (le_max_left _ _)

private local instance : LRV.Structure (ACVFQE.Models.ConcreteValued.Carrier separationRationalValuation) :=
  ACVFQE.Models.ConcreteValued.nativeStructure separationRationalValuation

open ACVFQE.Models.ConcreteValued in
private def separationRationalEmbedding {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00) :
    @FirstOrder.Language.Embedding LRV (ACVFQE.Models.ConcreteValued.Carrier separationRationalValuation)
      M (nativeStructure separationRationalValuation) inferInstance := by
  let V := Values.presentationValuation (M := M)
  letI : CharZero (VF M) := charZero_of_inj_zero (fun k hk => by
    by_contra hn
    exact Barycentre.natCast_ne_zero h00 k hn hk)
  have hvq (q : ℚ) (hq : q ≠ 0) : V (q : VF M) = 1 := by
    have hvz (z : ℤ) (hz : z ≠ 0) : V (z : VF M) = 1 := by
      rcases z with z | z
      · exact Barycentre.natCast_value_one V Values.presentation_compatible h00 z
          (fun h => hz (by simp [h]))
      · simpa only [Int.cast_negSucc, Valuation.map_neg] using
          Barycentre.natCast_value_one V Values.presentation_compatible h00 (z + 1) (Nat.succ_ne_zero z)
    rw [Rat.cast_def, Valuation.map_div, hvz _ (Rat.num_ne_zero.mpr hq),
      Barycentre.natCast_value_one V Values.presentation_compatible h00 _ q.den_ne_zero, div_one]
  letI : separationRationalValuation.HasExtension V := ⟨by
    intro q r
    change (if q = 0 then 0 else 1) ≤ (if r = 0 then 0 else 1) ↔ V (q : VF M) ≤ V (r : VF M)
    by_cases hq : q = 0 <;> by_cases hr : r = 0
    · simp [hq, hr]
    · simp [hq, hr, hvq r hr]
    · simp [hq, hr, hvq q hq]
    · simp [hq, hr, hvq q hq, hvq r hr]⟩
  have hnt : ∃ a : VF M, a ≠ 0 ∧ V a < 1 := by
    obtain ⟨a, ha, hv⟩ := ValuedFieldExtension.exists_nontrivial_predV (M := M)
    refine ⟨a, ha, lt_of_not_ge ?_⟩
    simpa only [Values.presentation_compatible, map_one] using hv
  letI : IsAlgClosed (VF M) := VFAlgClosed.isAlgClosed_vfType
  letI := nativeStructure V
  letI hCV := model_ACVF V hnt
  let g := (fieldEquiv V).symm.toRingHom
  have hg (a b : VF (ACVFQE.Models.ConcreteValued.Carrier V)) :
      VFValued.predV (g a) (g b) ↔ VFValued.predV a b :=
    (Values.presentation_compatible (g a) (g b)).trans (fieldEquiv_valuation V a b).symm
  let e := (ValuedModelMap.toSortedEmbedding g hg).toLRVEmbedding hCV inferInstance (canonical V) hc
  exact e.comp (extension separationRationalValuation V)

private theorem separationSentence_iff {M N : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    [LRV.Structure N] [N ⊨ Axioms.ACVF] (hcM : CanonicalStructure.IsCanonical (M := M))
    (hcN : CanonicalStructure.IsCanonical (M := N)) (hM : M ⊨ Axioms.ACVF00)
    (hN : N ⊨ Axioms.ACVF00) (φ : LRV.Sentence) : M ⊨ φ ↔ N ⊨ φ := by
  obtain ⟨ψ, hψ, heq⟩ := LocalAssembly.fullQE Empty 0 φ
  let v : Empty → ACVFQE.Models.ConcreteValued.Carrier separationRationalValuation := Empty.elim
  have hMC := CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hcM⟩
  have hNC := CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hcN⟩
  let eM := separationRationalEmbedding hcM hM
  let eN := separationRationalEmbedding hcN hN
  have hψM := QESaturatedExtension.embedding_realize_formula_isQF eM hψ v
  have hψN := QESaturatedExtension.embedding_realize_formula_isQF eN hψ v
  have hm : (fun i => eM (v i)) = (default : Empty → M) := Subsingleton.elim _ _
  have hn : (fun i => eN (v i)) = (default : Empty → N) := Subsingleton.elim _ _
  rw [hm] at hψM
  rw [hn] at hψN
  exact (heq M hMC _ _).trans (hψM.trans (hψN.symm.trans (heq N hNC _ _).symm))

/-- A formula with a realization in a canonical model of equicharacteristic-zero ACVF
has a realization over the Laurent base of every Puiseux ambient. -/
theorem realize_over_puiseux_base_of_acvf {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
    (P : PuiseuxAmbient) {n : ℕ} (φ : LRV.Formula (Fin n))
    (h : ∃ a : Fin n → M, φ.Realize a) :
    ∃ a : Fin n → P.N, (∀ i, a i ∈ P.G.real) ∧ φ.Realize a := by
  let ψ := φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)
  have hsentence (N : Type) [LRV.Structure N] :
      N ⊨ ψ.iExs (Fin n) ↔ ∃ a : Fin n → N, φ.Realize a := by
    change (ψ.iExs (Fin n)).Realize (default : Empty → N) ↔ _
    simp only [Formula.realize_iExs, ψ, Formula.realize_relabel]
    rfl
  apply realize_over_puiseux_base P φ
  exact (hsentence Carrier).mp ((separationSentence_iff hc canonicalInterpret_isCanonical h00
    canonical_model_ACVF00 _).mp ((hsentence M).mpr h))

open scoped ENat

open SpecialTransformations.Section3.GammaParameters DiamondIntegral.Section4
open DiamondIntegral.Section4.FiniteTupleBlocks

/-- A bounded chart over the real part of a setting has a uniform bound on its coordinate fibres. -/
theorem separation_chart_fibre_bound {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : Setting M) {k : ℕ} (A : RVBoundedCharts.BoundedChart ⟨qcBase T, ∅⟩ k) :
    ∃ N : ℕ, ∀ y : Fin k → M, {x | x ∈ A.domain ∧ A.coordinate x = y}.ncard ≤ N := by
  let R (j : Fin A.arity) : Set ((Fin k → M) × M) :=
    {p | ∃ x ∈ A.domain, A.coordinate x = p.1 ∧ x j = p.2}
  have hdef : (qcBase T).Definable LRV (RVMeasuredCharts.graphOn A.domain A.coordinate) :=
    ((base_empty_iff _ _ _).mp A.coordinate_definable).raw_definable
  have hR (j : Fin A.arity) : RawClosure.Tuple.RelationDefinable (qcBase T) (R j) := by
    let p : Fin k ⊕ Fin 1 → Fin (k + A.arity) :=
      Sum.elim (tailIndex k A.arity) (fun _ => headIndex k A.arity j)
    change (qcBase T).Definable LRV {x : Fin k ⊕ Fin 1 → M | (x ∘ Sum.inl, x (Sum.inr 0)) ∈ R j}
    suffices he : {x : Fin k ⊕ Fin 1 → M | (x ∘ Sum.inl, x (Sum.inr 0)) ∈ R j} =
        (fun g => g ∘ p) '' RVMeasuredCharts.graphOn A.domain A.coordinate by
      rw [he]
      exact hdef.image_comp p
    ext z
    constructor
    · rintro ⟨x, hx, hxy, hxj⟩
      refine ⟨join k A.arity x (z ∘ Sum.inl), ?_, ?_⟩
      · change _ ∧ _
        have hhead : join k A.arity x (z ∘ Sum.inl) ∘ headIndex k A.arity = x :=
          funext fun _ => join_head _ _ _ _ _
        have htail : join k A.arity x (z ∘ Sum.inl) ∘ tailIndex k A.arity = z ∘ Sum.inl :=
          funext fun _ => join_tail _ _ _ _ _
        rw [hhead, htail]
        exact ⟨hx, hxy⟩
      · funext i
        cases i with
        | inl i => simp [p]
        | inr i => fin_cases i; simpa [p] using hxj
    · rintro ⟨w, hw, hz⟩
      refine ⟨w ∘ headIndex k A.arity, hw.1, ?_, ?_⟩
      · rw [hw.2]
        exact funext fun i => congrFun hz (Sum.inl i)
      · exact congrFun hz (Sum.inr 0)
  have hf (j : Fin A.arity) (y : Fin k → M) : {x | (y, x) ∈ R j}.Finite := by
    have he : {x | (y, x) ∈ R j} = (fun x => x j) '' {x | x ∈ A.domain ∧ A.coordinate x = y} := by
      ext x
      constructor
      · rintro ⟨v, hv, hy, rfl⟩
        exact ⟨v, ⟨hv, hy⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hy⟩, rfl⟩
        exact ⟨v, hv, hy, rfl⟩
    rw [he]
    exact (A.finite_fibres y).image _
  choose N hN using fun j => uniform_finite_fibre_bound T.C.saturated (qcBase T) T.C.small (R j) (hR j) (hf j)
  refine ⟨∏ j, N j, fun y => ?_⟩
  let C : Set (Fin A.arity → M) := {x | ∀ j, (y, x j) ∈ R j}
  have hC : C.Finite := Set.Finite.pi' fun j => hf j y
  have hsub : {x | x ∈ A.domain ∧ A.coordinate x = y} ⊆ C :=
    fun x hx j => ⟨x, hx.1, hx.2, rfl⟩
  refine (Set.ncard_le_ncard hsub hC).trans ?_
  let e : C ≃ (∀ j : Fin A.arity, {x : M // (y, x) ∈ R j}) :=
    ⟨fun x j => ⟨x.val j, x.property j⟩, fun x => ⟨fun j => (x j).val, fun j => (x j).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  change Nat.card C ≤ _
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_le_prod fun j _ => hN j y

/-- A formula saying that the input fibre of a graph has at most `N` points over each output. -/
def separationFiniteFibresFormula {I : Type} {m k : ℕ} (N : ℕ)
    (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin k))) : LRV.Formula I :=
  let graphAt (i : Fin (N+1)) := G.relabel
    (Sum.map id (Sum.map (fun j => (i,j)) id))
  let eqAt (i j : Fin (N+1)) : LRV.Formula (I ⊕ ((Fin (N+1) × Fin m) ⊕ Fin k)) :=
    Formula.iInf fun t : Fin m =>
      (Term.var (.inr (.inl (i,t)))).equal (Term.var (.inr (.inl (j,t))))
  let distinct := Formula.iInf fun ij : {p : Fin (N+1) × Fin (N+1) // p.1 ≠ p.2} =>
    (eqAt ij.val.1 ij.val.2).not
  (((Formula.iInf graphAt) ⊓ distinct).iExs ((Fin (N+1) × Fin m) ⊕ Fin k)).not

private theorem separation_no_inj_iff {X : Type} (s : Set X) (N : ℕ) :
    (¬ ∃ f : Fin (N + 1) → X, Function.Injective f ∧ ∀ i, f i ∈ s) ↔
      s.Finite ∧ s.ncard ≤ N := by
  have hi := Set.le_encard_iff_exists_fin_injective s (N + 1)
  rw [← Set.encard_le_coe_iff_finite_ncard_le]
  constructor
  · intro h
    have hl : s.encard < (↑(N + 1) : ℕ∞) := lt_of_not_ge fun hc => by
      obtain ⟨f, hf, hf'⟩ := hi.mp hc
      exact h ⟨f, hf', hf⟩
    have hf := Set.finite_of_encard_le_coe hl.le
    rw [← hf.cast_ncard_eq] at hl ⊢
    exact_mod_cast Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hl)
  · intro h
    rintro ⟨f, hf, hf'⟩
    have hge := hi.mpr ⟨f, hf', hf⟩
    exact (not_le_of_gt (ENat.natCast_lt_succ (n := N))) (hge.trans h)

/-- The finite-fibre formula expresses a uniform cardinal bound, including finiteness. -/
theorem separationFiniteFibresFormula_realize {M I : Type} [LRV.Structure M]
    {m k : ℕ} (N : ℕ) (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin k))) (p : I → M) :
    (separationFiniteFibresFormula N G).Realize p ↔ ∀ y : Fin k → M,
      let F : Set (Fin m → M) := {x | G.Realize (Sum.elim p (Sum.elim x y))}
      F.Finite ∧ F.ncard ≤ N := by
  simp only [separationFiniteFibresFormula, Formula.realize_not, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  have hgraph (z : (Fin (N+1) × Fin m) ⊕ Fin k → M) (i : Fin (N+1)) :
      Sum.elim p z ∘ Sum.map id (Sum.map (fun j => (i,j)) id) =
        Sum.elim p (Sum.elim (fun t => z (.inl (i,t))) (fun t => z (.inr t))) := by
    funext t
    rcases t with t | (t | t) <;> rfl
  simp only [hgraph, ← funext_iff]
  constructor
  · intro h y
    apply (separation_no_inj_iff _ N).mp
    rintro ⟨f, hf, hF⟩
    refine h ⟨Sum.elim (fun ij => f ij.1 ij.2) y, hF, fun ij he => ij.property (hf he)⟩
  · intro h
    rintro ⟨z, hG, hne⟩
    apply (separation_no_inj_iff _ N).mpr (h (fun t => z (.inr t)))
    refine ⟨fun i t => z (.inl (i,t)), ?_, hG⟩
    intro i j he
    by_contra hij
    exact hne ⟨(i,j), hij⟩ he

private def separationRVFormula {I : Type} (i : I) : LRV.Formula I :=
  Relations.formula (L := LRV) Rel.memRV ![Term.var i]

private theorem separationRVFormula_realize {M I : Type} [LRV.Structure M] (i : I) (a : I → M) :
    (separationRVFormula i).Realize a ↔ iRV (a i) := by
  rw [separationRVFormula, Formula.realize_rel]
  change Structure.RelMap (L := LRV) Rel.memRV (fun j => (![Term.var i] j).realize a) ↔
    Structure.RelMap (L := LRV) Rel.memRV ![a i]
  have he : (fun j => (![Term.var i] j : LRV.Term I).realize a) = ![a i] := by
    funext j
    fin_cases j
    rfl
  rw [he]

private def separationRVNonzeroFormula {I : Type} (i : I) : LRV.Formula I :=
  separationRVFormula i ⊓ ((Term.var i).equal (Term.func Fn.rvZero Fin.elim0)).not

/-- A formula for a total, proper finite-to-one coordinate graph on a sorted domain. -/
def separationChartCoordinateFormula {I : Type} {m k : ℕ} (N : ℕ)
    (D : LRV.Formula (I ⊕ Fin m)) (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin k))) : LRV.Formula I :=
  let sorted := (D.imp (Formula.iInf (fun j : Fin m => separationRVFormula (.inr j)))).iAlls (Fin m)
  let dPair := D.relabel (Sum.map id Sum.inl)
  let range := Formula.iInf (fun j : Fin k => separationRVNonzeroFormula (.inr (.inr j)))
  let proper := (G.imp (dPair ⊓ range)).iAlls (Fin m ⊕ Fin k)
  let Gtotal := G.relabel (Equiv.sumAssoc I (Fin m) (Fin k)).symm
  let total := (D.imp (Gtotal.iExs (Fin k))).iAlls (Fin m)
  let first := G.relabel (Sum.map id (Sum.map id Sum.inl))
  let second := G.relabel (Sum.map id (Sum.map id Sum.inr))
  let equal := Formula.iInf fun j : Fin k =>
    (Term.var (.inr (.inr (.inl j)))).equal (Term.var (.inr (.inr (.inr j))))
  let functional := ((first ⊓ second).imp equal).iAlls (Fin m ⊕ (Fin k ⊕ Fin k))
  sorted ⊓ proper ⊓ total ⊓ functional ⊓ separationFiniteFibresFormula N G

/-- The coordinate formula states the graph conditions used by a measured chart. -/
theorem separationChartCoordinateFormula_realize {M I : Type} [LRV.Structure M]
    {m k : ℕ} (N : ℕ) (D : LRV.Formula (I ⊕ Fin m))
    (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin k))) (p : I → M) :
    (separationChartCoordinateFormula N D G).Realize p ↔
      let dom (x : Fin m → M) := D.Realize (Sum.elim p x)
      let gr (x : Fin m → M) (y : Fin k → M) := G.Realize (Sum.elim p (Sum.elim x y))
      (∀ x, dom x → ∀ i, iRV (x i)) ∧
      (∀ x y, gr x y → dom x ∧ ∀ j, NonzeroRV (y j)) ∧
      (∀ x, dom x → ∃! y, gr x y) ∧
      (∀ y, {x | gr x y}.Finite ∧ {x | gr x y}.ncard ≤ N) := by
  simp only [separationChartCoordinateFormula, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_iInf, separationFiniteFibresFormula_realize]
  have h0 (x : Fin m → M) (i : Fin m) :
      (separationRVFormula (.inr i)).Realize (Sum.elim p x) ↔ iRV (x i) := by
    exact separationRVFormula_realize _ _
  have h1 (z : Fin m ⊕ Fin k → M) (j : Fin k) :
      (separationRVNonzeroFormula (.inr (.inr j))).Realize (Sum.elim p z) ↔ NonzeroRV (z (.inr j)) := by
    have hv : (Term.func Fn.rvZero Fin.elim0 : LRV.Term (I ⊕ (Fin m ⊕ Fin k))).realize
        (Sum.elim p z) = iRVZero := by
      rw [Term.realize_func]
      exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)
    simp only [separationRVNonzeroFormula, Formula.realize_inf, separationRVFormula_realize,
      Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inr, hv, NonzeroRV]
  have h2 (z : Fin m ⊕ Fin k → M) :
      Sum.elim p z ∘ Sum.map id Sum.inl = Sum.elim p (z ∘ Sum.inl) := by
    funext t
    cases t <;> rfl
  have h3 (x : Fin m → M) (y : Fin k → M) :
      Sum.elim (Sum.elim p x) y ∘ (Equiv.sumAssoc I (Fin m) (Fin k)).symm =
        Sum.elim p (Sum.elim x y) := by
    funext t
    rcases t with t | (t | t) <;> rfl
  have h4 (z : Fin m ⊕ (Fin k ⊕ Fin k) → M) :
      Sum.elim p z ∘ Sum.map id (Sum.map id (Sum.inl : Fin k → Fin k ⊕ Fin k)) =
        Sum.elim p (Sum.elim (z ∘ Sum.inl) (fun j => z (.inr (.inl j)))) := by
    funext t
    rcases t with t | (t | t) <;> rfl
  have h5 (z : Fin m ⊕ (Fin k ⊕ Fin k) → M) :
      Sum.elim p z ∘ Sum.map id (Sum.map id (Sum.inr : Fin k → Fin k ⊕ Fin k)) =
        Sum.elim p (Sum.elim (z ∘ Sum.inl) (fun j => z (.inr (.inr j)))) := by
    funext t
    rcases t with t | (t | t) <;> rfl
  simp only [h0, h1, Formula.realize_relabel, h2, h3, h4, h5, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨⟨⟨⟨hs, hp⟩, ht⟩, hf⟩, hb⟩
    refine ⟨hs, fun x y h => hp (Sum.elim x y) h, ?_, hb⟩
    intro x hx
    obtain ⟨y, hy⟩ := ht x hx
    refine ⟨y, hy, fun y' hy' => ?_⟩
    exact funext (hf (Sum.elim x (Sum.elim y' y)) ⟨hy', hy⟩)
  · rintro ⟨hs, hp, ht, hb⟩
    refine ⟨⟨⟨⟨hs, ?_⟩, fun x hx => (ht x hx).exists⟩, ?_⟩, hb⟩
    · intro z hz
      exact hp (z ∘ Sum.inl) (z ∘ Sum.inr) (by simpa only [Sum.elim_comp_inl_inr] using hz)
    · rintro z ⟨hy, hz⟩ j
      obtain ⟨_, _, hunique⟩ := ht (z ∘ Sum.inl) (hp _ _ hy).1
      exact congrFun ((hunique _ hy).trans (hunique _ hz).symm) j

/-- A realization of the coordinate formula gives the actual coordinate function with finite fibres. -/
theorem separation_reconstruct_coordinate {M I : Type} [LRV.Structure M] {m k : ℕ}
    (N : ℕ) (D : LRV.Formula (I ⊕ Fin m)) (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin k))) (p : I → M)
    (h : (separationChartCoordinateFormula N D G).Realize p) :
    let dom : Set (Fin m → M) := {x | D.Realize (Sum.elim p x)}
    ∃ f : (Fin m → M) → (Fin k → M),
      (∀ x y, G.Realize (Sum.elim p (Sum.elim x y)) ↔ x ∈ dom ∧ f x = y) ∧
      (∀ x ∈ dom, ∀ j, iRV (x j)) ∧ (∀ x ∈ dom, ∀ j, NonzeroRV (f x j)) ∧
      (∀ y, {x | x ∈ dom ∧ f x = y}.Finite ∧ {x | x ∈ dom ∧ f x = y}.ncard ≤ N) := by
  obtain ⟨hs, hp, ht, hb⟩ := (separationChartCoordinateFormula_realize N D G p).mp h
  let dom : Set (Fin m → M) := {x | D.Realize (Sum.elim p x)}
  let f (x : Fin m → M) : Fin k → M := if hx : x ∈ dom then (ht x hx).exists.choose else fun _ => iRVOne
  have hf (x : Fin m → M) (hx : x ∈ dom) : G.Realize (Sum.elim p (Sum.elim x (f x))) := by
    rw [show f x = (ht x hx).exists.choose from dite_eq_left hx]
    exact (ht x hx).exists.choose_spec
  have he (x : Fin m → M) (y : Fin k → M) :
      G.Realize (Sum.elim p (Sum.elim x y)) ↔ x ∈ dom ∧ f x = y := by
    constructor
    · intro hy
      have hx := (hp x y hy).1
      obtain ⟨_, _, hunique⟩ := ht x hx
      exact ⟨hx, (hunique _ (hf x hx)).trans (hunique _ hy).symm⟩
    · rintro ⟨hx, rfl⟩
      exact hf x hx
  refine ⟨f, he, hs, fun x hx => (hp _ _ (hf x hx)).2, fun y => ?_⟩
  have hs' : {x | x ∈ dom ∧ f x = y} = {x | G.Realize (Sum.elim p (Sum.elim x y))} :=
    Set.ext fun x => (he x y).symm
  rw [hs']
  exact hb y

private theorem separation_join_comp {X Y : Type} (k m : ℕ) (f : X → Y)
    (x : Fin m → X) (y : Fin k → X) :
    f ∘ join k m x y = join k m (f ∘ x) (f ∘ y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (Fin.tail x)) j

/-- The domain and coordinate graph of a bounded chart admit formulas over a common finite tuple.
The same formulas give a valid coordinate graph for a tuple of Laurent-base parameters. -/
theorem separation_transfer_coordinate {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (T : Setting M) {k : ℕ} (A : RVBoundedCharts.BoundedChart ⟨qcBase T, ∅⟩ k)
    (P : PuiseuxAmbient) :
    ∃ (n N : ℕ) (D : LRV.Formula (Fin n ⊕ Fin A.arity))
      (G : LRV.Formula (Fin n ⊕ (Fin A.arity ⊕ Fin k)))
      (p : Fin n → M) (q : Fin n → P.N),
      (∀ i, p i ∈ qcBase T) ∧ (∀ i, q i ∈ P.G.real) ∧
      (∀ x, D.Realize (Sum.elim p x) ↔ x ∈ A.domain) ∧
      (∀ x y, G.Realize (Sum.elim p (Sum.elim x y)) ↔ x ∈ A.domain ∧ A.coordinate x = y) ∧
      (separationChartCoordinateFormula N D G).Realize q := by
  obtain ⟨N, hN⟩ := separation_chart_fibre_bound T A
  have hD := ((base_empty_iff _ _ _).mp A.domain_definable).raw_definable
  have hG := ((base_empty_iff _ _ _).mp A.coordinate_definable).raw_definable
  obtain ⟨C, hC, hd⟩ := Set.definable_iff_finitely_definable.mp hD
  obtain ⟨E, hE, hg⟩ := Set.definable_iff_finitely_definable.mp hG
  let F := C ∪ E
  have hF : (F : Set M) ⊆ qcBase T := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (fun h => hC h) (fun h => hE h)
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp
    (hd.mono (show (C : Set M) ⊆ F from fun _ h => Finset.mem_union_left _ h))
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp
    (hg.mono (show (E : Set M) ⊆ F from fun _ h => Finset.mem_union_right _ h))
  let e := Fintype.equivFin ↥(F : Set M)
  let p := fun i => (e.symm i).val
  let D := φ.relabel (Sum.map e id)
  let G := ψ.relabel (Sum.map e (join k A.arity Sum.inl Sum.inr))
  have hremap {X : Type} (z : X → M) :
      Sum.elim p z ∘ Sum.map e id = Sum.elim Subtype.val z := by
    funext i
    cases i <;> simp [p]
  have hdreal (x : Fin A.arity → M) : D.Realize (Sum.elim p x) ↔ x ∈ A.domain := by
    dsimp only [D]
    rw [Formula.realize_relabel, hremap, hφ]
    rfl
  have hgreal (x : Fin A.arity → M) (y : Fin k → M) :
      G.Realize (Sum.elim p (Sum.elim x y)) ↔ x ∈ A.domain ∧ A.coordinate x = y := by
    dsimp only [G]
    rw [Formula.realize_relabel]
    have he : Sum.elim p (Sum.elim x y) ∘ Sum.map e (join k A.arity Sum.inl Sum.inr) =
        Sum.elim Subtype.val (join k A.arity x y) := by
      funext j
      cases j with
      | inl j => simp [p]
      | inr j => exact congrFun (separation_join_comp k A.arity (Sum.elim x y) Sum.inl Sum.inr) j
    rw [he]
    change join k A.arity x y ∈ {z | ψ.Realize (Sum.elim Subtype.val z)} ↔ _
    rw [← hψ]
    change (join k A.arity x y ∘ headIndex k A.arity ∈ A.domain ∧ _ = _) ↔ _
    rw [show join k A.arity x y ∘ headIndex k A.arity = x from funext (join_head _ _ _ _),
        show join k A.arity x y ∘ tailIndex k A.arity = y from funext (join_tail _ _ _ _)]
  have hsource : (separationChartCoordinateFormula N D G).Realize p := by
    apply (separationChartCoordinateFormula_realize N D G p).mpr
    simp only [hdreal, hgreal]
    refine ⟨A.domain_definable.proper, fun x y ⟨hx, he⟩ => ⟨hx, he ▸ A.coordinate_proper x hx⟩, ?_,
      fun y => ⟨A.finite_fibres y, hN y⟩⟩
    exact fun x hx => ⟨A.coordinate x, ⟨hx, rfl⟩, fun _ h => h.2.symm⟩
  obtain ⟨q, hq, hvalid⟩ := realize_over_puiseux_base_of_acvf T.hc T.C.model00 P _ ⟨p, hsource⟩
  exact ⟨_, N, D, G, p, q, fun i => hF (e.symm i).property, hq, hdreal, hgreal, hvalid⟩

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.realize_over_puiseux_base
#print axioms FourierSection5.Bdd.realize_over_puiseux_base_of_acvf
#print axioms FourierSection5.Bdd.separation_chart_fibre_bound
#print axioms FourierSection5.Bdd.separationFiniteFibresFormula_realize
#print axioms FourierSection5.Bdd.separationChartCoordinateFormula_realize
#print axioms FourierSection5.Bdd.separation_reconstruct_coordinate
#print axioms FourierSection5.Bdd.separation_transfer_coordinate
