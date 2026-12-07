import FourierSection5.QuestionCSeparationReduce
import FourierSection5.QuestionCSeparationPowers
import «section 4».RelativeAnnularConverse

/-! Finite witnesses for equality in the relative annular quotient and a coefficient
criterion for separating weighted points over the Puiseux base. -/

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
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4 RVMeasuredCharts
open DiamondIntegral.Section7

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

section Annular

variable (B : Base (M := M))

abbrev AnnularFreeRing := FreeCommRing (RVBoundedRing.Generator B)

private abbrev resSymbol {k : ℕ} (A : RESChart B k) : AnnularFreeRing B :=
  RVBoundedRing.symbol (RVBoundedCharts.ofRES A)

/-- The polynomial for the product of the unit disc classes. -/
def annularUSymbol : AnnularFreeRing B :=
  (resSymbol B (RESFibreObjects.point B) + resSymbol B (RESFibreObjects.torus B)) *
    resSymbol B (RESFibreObjects.point B)

/-- The free-ring generator for a weighted degree-zero point. -/
abbrev weightSymbol {γ : Values.Gamma (M := M)} (hγ : GammaDefinableClosureAtBase B γ) :
    AnnularFreeRing B :=
  resSymbol B (weightedRESUnit B γ hγ)

/-- The quotient of the free ring on bounded charts by the chart and annular relations. -/
def annularFreeQuotient : AnnularFreeRing B →+* RelativeAnnularQuotient.Ring B :=
  (RelativeAnnularQuotient.quotient B).comp (Ideal.Quotient.mk (RVBoundedRing.relationIdeal B))

/-- The product of the closed and open unit disc classes in the annular quotient. -/
def annularU : RelativeAnnularQuotient.Ring B :=
  annularFreeQuotient B (annularUSymbol B)

/-- The degree-zero point class with a named weight in the annular quotient. -/
def annularWeight {γ : Values.Gamma (M := M)} (hγ : GammaDefinableClosureAtBase B γ) :
    RelativeAnnularQuotient.Ring B :=
  annularFreeQuotient B (weightSymbol B hγ)

/-- A collision between two distinct named weights after multiplication by the indicated
power of the disc class product. -/
def Bad (N : ℕ) : Prop :=
  ∃ (γ δ : Values.Gamma (M := M)) (hγ : GammaDefinableClosureAtBase B γ)
    (hδ : GammaDefinableClosureAtBase B δ), γ ≠ δ ∧
    annularU B ^ N * annularWeight B hγ = annularU B ^ N * annularWeight B hδ

/-- An index for either a bounded chart relation or an annular blowup datum. -/
abbrev AnnularRelationIndex :=
  {r : AnnularFreeRing B // RVBoundedRing.Relation B r} ⊕
    (Σ k, RelativeAnnularGenerators.AnnularDatum B k)

/-- A defining relation in the free ring on bounded charts. -/
def annularRelation : AnnularRelationIndex B → AnnularFreeRing B
  | .inl r => r.val
  | .inr ⟨_, D⟩ => RVBoundedRing.symbol D.annularObject - RVBoundedRing.symbol D.source

private theorem annularIdeal_eq_comap :
    Ideal.span (Set.range (annularRelation B)) =
      (FunctionalApertureCompatibility.ideal B).comap (Ideal.Quotient.mk (RVBoundedRing.relationIdeal B)) := by
  let q := Ideal.Quotient.mk (RVBoundedRing.relationIdeal B)
  have hmap : (Ideal.span (Set.range (annularRelation B))).map q =
      RelativeAnnularGenerators.manuscriptIdeal B := by
    rw [Ideal.map_span, RelativeAnnularGenerators.manuscriptIdeal]
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
      cases r with
      | inl hd =>
        change q hd.val ∈ _
        rw [RVBoundedRing.relation_zero B hd.val hd.property]
        exact zero_mem _
      | inr D =>
        rcases D with ⟨k, D⟩
        change q (RVBoundedRing.symbol D.annularObject - RVBoundedRing.symbol D.source) ∈ _
        rw [map_sub q]
        exact Ideal.subset_span ⟨k, D, rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨k, D, rfl⟩
      apply Ideal.subset_span
      refine ⟨annularRelation B (.inr ⟨k, D⟩), ⟨_, rfl⟩, ?_⟩
      change q (RVBoundedRing.symbol D.annularObject - RVBoundedRing.symbol D.source) = D.generator
      rw [map_sub q]
      rfl
  rw [RelativeAnnularConverse.ideal_eq_manuscriptIdeal, ← hmap,
    Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective]
  change _ = _ ⊔ RingHom.ker (Ideal.Quotient.mk (RVBoundedRing.relationIdeal B))
  rw [Ideal.mk_ker]
  symm
  apply sup_eq_left.mpr
  apply Ideal.span_le.mpr
  intro r hr
  exact Ideal.subset_span ⟨.inl ⟨r, hr⟩, rfl⟩

/-- Equality in the annular quotient is equivalent to a finite linear combination
of bounded chart relations and annular blowup relations in the free ring. -/
theorem annular_eq_iff_finite_relations (x y : AnnularFreeRing B) :
    annularFreeQuotient B x = annularFreeQuotient B y ↔
      ∃ c : AnnularRelationIndex B →₀ AnnularFreeRing B,
        (c.sum fun i a => a * annularRelation B i) = x - y := by
  rw [← Finsupp.mem_ideal_span_range_iff_exists_finsupp, annularIdeal_eq_comap]
  change Ideal.Quotient.mk (FunctionalApertureCompatibility.ideal B) _ =
      Ideal.Quotient.mk (FunctionalApertureCompatibility.ideal B) _ ↔ _
  rw [Ideal.Quotient.eq, Ideal.mem_comap]
  exact iff_of_eq (congrArg (fun z : RVBoundedRing.Ring B =>
    z ∈ FunctionalApertureCompatibility.ideal B)
    (map_sub (Ideal.Quotient.mk (RVBoundedRing.relationIdeal B)) x y).symm)

/-- Every collision has a finite witness in the free ring on bounded charts. -/
theorem annular_bad_iff_finite_relations (N : ℕ) :
    Bad B N ↔
      ∃ (γ δ : Values.Gamma (M := M)) (hγ : GammaDefinableClosureAtBase B γ)
        (hδ : GammaDefinableClosureAtBase B δ), γ ≠ δ ∧
        ∃ c : AnnularRelationIndex B →₀ AnnularFreeRing B,
          (c.sum fun i a => a * annularRelation B i) =
            annularUSymbol B ^ N * weightSymbol B hγ - annularUSymbol B ^ N * weightSymbol B hδ := by
  unfold Bad
  refine exists_congr fun γ => exists_congr fun δ => exists_congr fun hγ =>
    exists_congr fun hδ => and_congr_right fun _ => ?_
  simpa only [map_mul, map_pow, annularU, annularWeight] using
    annular_eq_iff_finite_relations B (annularUSymbol B ^ N * weightSymbol B hγ)
      (annularUSymbol B ^ N * weightSymbol B hδ)

end Annular

/-- A collision of normalized named Jacobians induces a positive-power collision
in the annular quotient over the same real base. -/
theorem annular_collision_of_namedJac_collision (T : Setting M) (a b : VF M)
    (ha : a.val ∈ qcBase T) (hb : b.val ∈ qcBase T) (ha₀ : a ≠ 0) (hb₀ : b ≠ 0)
    (hne : vfValue a ≠ vfValue b)
    (h : toKCC T (T.jac a ha₀ ha) = toKCC T (T.jac b hb₀ hb)) :
    ∃ N : ℕ, 0 < N ∧ Bad (LiftClasses.BT T.C.base) N := by
  obtain ⟨N, hN⟩ := (namedJac_eq_iff_stabilized T a b ha hb ha₀ hb₀).mp h
  have hn : 0 < N := by
    by_contra! H
    have hz : N = 0 := Nat.eq_zero_of_le_zero H
    have hJ : V T a ha₀ ha = V T b hb₀ hb := by
      simpa only [hz, pow_zero, one_mul] using hN
    exact hne (congrArg Subtype.val (rawWeight_injective T (T.value_named a ha₀ ha)
      (T.value_named b hb₀ hb) hJ))
  refine ⟨N, hn, ⟨_, _, separationGammaName T (T.value_named a ha₀ ha),
    separationGammaName T (T.value_named b hb₀ hb), fun hv => hne (congrArg Subtype.val hv), ?_⟩⟩
  have hU : separationToAnnular T (U T) = annularU (LiftClasses.BT T.C.base) := by
    rw [separationToAnnular_uD]
    simp only [annularU, annularFreeQuotient, RingHom.comp_apply, annularUSymbol, map_mul, map_add]
    rfl
  have he := congrArg (separationToAnnular T) hN
  change separationToAnnular T (U T ^ N * J T (T.value_named a ha₀ ha)) =
    separationToAnnular T (U T ^ N * J T (T.value_named b hb₀ hb)) at he
  simp only [map_mul, map_pow, hU, separationToAnnular_rawWeight] at he
  exact he

/-- Excluding positive-power annular collisions over setting bases suffices for named
Jacobian separation. -/
theorem namedJacobianSeparatesValues_of_no_annular_collision
    (h : ∀ (T : Setting M) (N : ℕ), 0 < N → ¬ Bad (LiftClasses.BT T.C.base) N) :
    NamedJacobianSeparatesValues M := by
  intro T a b ha hb ha₀ hb₀ hab
  by_contra hne
  obtain ⟨N, hN, hbad⟩ := annular_collision_of_namedJac_collision T a b ha hb ha₀ hb₀ hne hab
  exact h T N hN hbad

section Puiseux

open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal HahnSeries

local notation "PuiseuxField" => DiamondIntegral.Section5.PuiseuxSeries ℂ

private local instance : LRV.Structure Carrier := canonicalInterpret
private local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

variable (P : PuiseuxAmbient)

/-- The real Laurent base without imaginary names. -/
abbrev puiseuxLaurentBase : Base (M := P.N) := ⟨(P.G.real : Set P.N), ∅⟩

private def puiseuxUnitValue : (PuiseuxField)ˣ →* Values.Gamma (M := P.N) where
  toFun u := GammaThresholdGeometry.vfGamma (ambientPuiseuxFieldHom P.e u)
    ((map_ne_zero _).mpr u.ne_zero)
  map_one' := Subtype.ext (by
    change Values.vfValueHom (ambientPuiseuxFieldHom P.e 1) = 1
    rw [map_one, map_one])
  map_mul' u v := Subtype.ext (by
    change Values.vfValueHom (ambientPuiseuxFieldHom P.e ((u : PuiseuxField) * v)) =
      Values.vfValueHom (ambientPuiseuxFieldHom P.e u) * Values.vfValueHom (ambientPuiseuxFieldHom P.e v)
    rw [map_mul, map_mul])

private def uniformizerUnit : (PuiseuxField)ˣ :=
  Units.mk0 (puiseuxBaseUniformizer (k := ℂ)).val (puiseuxRoot_ne_zero 1)

/-- The value of the Laurent uniformizer in the ambient model. -/
def puiseuxUniformizer : Values.Gamma (M := P.N) :=
  puiseuxUnitValue P uniformizerUnit

private theorem value_eq_of_puiseux_valuation_eq (f g : PuiseuxField)
    (h : puiseuxValuation ℂ f = puiseuxValuation ℂ g) :
    Values.vfValueHom (ambientPuiseuxFieldHom P.e f) =
      Values.vfValueHom (ambientPuiseuxFieldHom P.e g) := by
  have he (a : VFType (M := Carrier)) :
      Values.vfValueHom (elementaryVFFieldHom P.e a) =
        elementaryGammaTopMap P.e (Values.vfValueHom a) := by
    change Values.vrv (CanonicalRV.encodedRv _) = Values.vrv (elementaryRVMap P.e _)
    rw [elementaryVFFieldHom_rv]
  change Values.vfValueHom (elementaryVFFieldHom P.e (taggedFieldEquiv.symm f)) =
    Values.vfValueHom (elementaryVFFieldHom P.e (taggedFieldEquiv.symm g))
  rw [he, he]
  congr 1
  apply le_antisymm <;>
    rw [← Values.vf_pred_iff_gamma_le, taggedFieldEquiv_valuation,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, h]

private theorem puiseuxUnitValue_pow (u : (PuiseuxField)ˣ) :
    ∃ (m : ℕ) (k : ℤ), 0 < m ∧ puiseuxUnitValue P u ^ m = puiseuxUniformizer P ^ k := by
  let order : (PuiseuxField)ˣ →* Multiplicative ℚ :=
    (MonoidHom.fst (Multiplicative ℚ) ℂˣ).comp puiseuxUnitLeadingTerm
  let q := ((u : PuiseuxField) : HahnSeries ℚ ℂ).order
  have ht : (((uniformizerUnit : (PuiseuxField)ˣ) : PuiseuxField) : HahnSeries ℚ ℂ) =
      HahnSeries.single (1 : ℚ) 1 := by
    change (puiseuxRoot (k := ℂ) 1 : HahnSeries ℚ ℂ) = _
    norm_num [puiseuxRoot_coe]
  have htOrder : order uniformizerUnit = Multiplicative.ofAdd (1 : ℚ) := by
    change Multiplicative.ofAdd (HahnSeries.order _) = _
    rw [ht, HahnSeries.order_single one_ne_zero]
  refine ⟨q.den, q.num, q.den_pos, ?_⟩
  rw [puiseuxUniformizer, ← map_pow, ← map_zpow]
  have horder : order (u ^ q.den) = order (uniformizerUnit ^ q.num) := by
    rw [map_pow, map_zpow, htOrder]
    change Multiplicative.ofAdd q ^ q.den = Multiplicative.ofAdd (1 : ℚ) ^ q.num
    rw [← ofAdd_nsmul, ← ofAdd_zsmul]
    congr 1
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, Rat.den_mul_eq_num]
  apply Subtype.ext
  apply value_eq_of_puiseux_valuation_eq P
  let f := (u ^ q.den : (PuiseuxField)ˣ)
  let g := (uniformizerUnit ^ q.num : (PuiseuxField)ˣ)
  have hn (v : (PuiseuxField)ˣ) : ((v : PuiseuxField) : HahnSeries ℚ ℂ) ≠ 0 :=
    fun h => v.ne_zero (Subtype.ext h)
  change Multiplicative.ofAdd (OrderDual.toDual (HahnSeries.addVal ℚ ℂ ((f : PuiseuxField) : HahnSeries ℚ ℂ))) =
    Multiplicative.ofAdd (OrderDual.toDual (HahnSeries.addVal ℚ ℂ ((g : PuiseuxField) : HahnSeries ℚ ℂ)))
  rw [HahnSeries.addVal_apply, HahnSeries.addVal_apply,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (hn f),
    ← HahnSeries.order_eq_orderTop_of_ne_zero (hn g)]
  exact congrArg (fun r : Multiplicative ℚ =>
    Multiplicative.ofAdd (OrderDual.toDual (r.toAdd : WithTop ℚ))) horder

private theorem puiseux_named_value_lift {γ : Values.Gamma (M := P.N)}
    (hγ : GammaDefinableClosureAtBase (puiseuxLaurentBase P) γ) :
    ∃ u : (PuiseuxField)ˣ, puiseuxUnitValue P u = γ := by
  let A : Set (Fin 1 → P.N) := {z | z 0 ∈ Values.gammaPullback {γ}}
  have hA : (P.G.real : Set P.N).Definable LRV A :=
    (RealBase.real_base_iff P.hc).mp hγ |>.1
  have hbase : (P.G.real : Set P.N) ⊆ Set.range (P.e ∘ (id : Carrier → Carrier)) := by
    change P.G.base.real ⊆ _
    rw [P.hB]
    rintro _ ⟨i, rfl⟩
    exact ⟨laurentCoefficientEnumeration i, rfl⟩
  obtain ⟨φ, hφ⟩ := namedDefinable_iff_actual.mpr (hA.mono hbase)
  obtain ⟨t, ht, htγ⟩ := Values.gamma_has_nonzero_representative γ
  have htA : (fun _ => t.val) ∈ A := ⟨t.property, ht, Subtype.ext htγ⟩
  rw [hφ] at htA
  have hex : (φ.iExs (Fin 1)).Realize (P.e ∘ (id : Carrier → Carrier)) :=
    Formula.realize_iExs.mpr ⟨fun _ => t.val, htA⟩
  obtain ⟨z, hz⟩ := Formula.realize_iExs.mp ((P.e.map_formula (φ.iExs (Fin 1)) id).mp hex)
  have hzA : P.e ∘ z ∈ A := by
    rw [hφ]
    exact (elementary_namedFormula_mem P.e id φ z).mpr hz
  obtain ⟨hs, hz0, hval⟩ := hzA
  have hs' : iRV (z 0) := by
    have h := P.e.map_rel Rel.memRV ![z 0]
    have htuple : P.e ∘ (![z 0] : Fin 1 → Carrier) = ![P.e (z 0)] := by
      funext i
      fin_cases i
      rfl
    rw [htuple] at h
    exact h.mp hs
  obtain ⟨x, hx⟩ := CanonicalRV.encodedRv_surjective (⟨z 0, hs'⟩ : CanonicalRV.RVSort Carrier)
  have hxN : (CanonicalRV.encodedRv (elementaryVFFieldHom P.e x)).val = P.e (z 0) := by
    rw [← elementaryVFFieldHom_rv, hx]
    rfl
  have hx0 : x ≠ 0 := by
    intro h
    apply hz0
    change P.e (z 0) = iRVZero
    rw [← hxN, h, map_zero]
    exact (CanonicalRV.encodedRv_zero_iff _).mpr rfl
  let u := Units.mk0 (taggedFieldEquiv x) ((map_ne_zero _).mpr hx0)
  refine ⟨u, Subtype.ext ?_⟩
  have hu : ambientPuiseuxFieldHom P.e (u : PuiseuxField) = elementaryVFFieldHom P.e x := by
    change elementaryVFFieldHom P.e (taggedFieldEquiv.symm (taggedFieldEquiv x)) = _
    rw [RingEquiv.symm_apply_apply]
  change Values.vfValueHom (ambientPuiseuxFieldHom P.e u) = γ.val
  rw [hu]
  exact (congrArg Values.vrv (Subtype.ext hxN)).trans (congrArg Subtype.val (Set.mem_singleton_iff.mp hval))

/-- Every named value over the Laurent base has a positive power equal to an integer
power of the uniformizer value. -/
theorem puiseux_named_value_power {γ : Values.Gamma (M := P.N)}
    (hγ : GammaDefinableClosureAtBase (puiseuxLaurentBase P) γ) :
    ∃ (m : ℕ) (k : ℤ), 0 < m ∧ γ ^ m = puiseuxUniformizer P ^ k := by
  obtain ⟨u, rfl⟩ := puiseux_named_value_lift P hγ
  exact puiseuxUnitValue_pow P u

local notation "Rloc" => Localization.Away modifiedAffineLineClass

/-- A coefficient with the indicated values on stabilized points excludes Puiseux
collisions at the given power of the disc class product. -/
theorem no_puiseux_collision_of_coefficient (N : ℕ)
    (coeff : ℕ → RelativeAnnularQuotient.Ring (puiseuxLaurentBase P) → Rloc)
    (hcoeff : ∀ (m : ℕ) (k : ℤ) {γ : Values.Gamma (M := P.N)}
      (hγ : GammaDefinableClosureAtBase (puiseuxLaurentBase P) γ), 0 < m →
      γ ^ m = puiseuxUniformizer P ^ k →
      coeff m (annularU (puiseuxLaurentBase P) ^ N * annularWeight (puiseuxLaurentBase P) hγ) =
        ((puiseuxAffineUnit ^ ((N : ℤ) - k) : Rlocˣ) : Rloc)) :
    ¬ Bad (puiseuxLaurentBase P) N := by
  rintro ⟨γ, δ, hγ, hδ, hne, he⟩
  obtain ⟨m, r, hm, hr⟩ := puiseux_named_value_power P hγ
  obtain ⟨n, s, hn, hs⟩ := puiseux_named_value_power P hδ
  have hmp := Nat.mul_pos hm hn
  have hr' : γ ^ (m * n) = puiseuxUniformizer P ^ (r * (n : ℤ)) := by
    rw [pow_mul, hr, zpow_mul, zpow_natCast]
  have hs' : δ ^ (m * n) = puiseuxUniformizer P ^ (s * (m : ℤ)) := by
    rw [Nat.mul_comm, pow_mul, hs, zpow_mul, zpow_natCast]
  have h := congrArg (coeff (m * n)) he
  rw [hcoeff _ _ hγ hmp hr', hcoeff _ _ hδ hmp hs'] at h
  have hexp := puiseuxAffine_zpow_injective P h
  have hmul : r * (n : ℤ) = s * (m : ℤ) := sub_right_inj.mp hexp
  apply hne
  rw [hmul] at hr'
  exact HasUniqueRoots.pow_left_injective hmp.ne' (hr'.trans hs'.symm)

/-- Transfer of positive-power collisions to the Laurent base reduces named Jacobian
separation to their exclusion over that base. -/
theorem namedJacobianSeparatesValues_of_puiseux
    (htransfer : ∀ (T : Setting M) (N : ℕ), 0 < N →
      Bad (LiftClasses.BT T.C.base) N → Bad (puiseuxLaurentBase P) N)
    (hpuiseux : ∀ N : ℕ, 0 < N → ¬ Bad (puiseuxLaurentBase P) N) :
    NamedJacobianSeparatesValues M :=
  namedJacobianSeparatesValues_of_no_annular_collision fun T N hn hbad =>
    hpuiseux N hn (htransfer T N hn hbad)

end Puiseux

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.annular_eq_iff_finite_relations
#print axioms FourierSection5.Bdd.annular_bad_iff_finite_relations
#print axioms FourierSection5.Bdd.annular_collision_of_namedJac_collision
#print axioms FourierSection5.Bdd.namedJacobianSeparatesValues_of_no_annular_collision
#print axioms FourierSection5.Bdd.puiseux_named_value_power
#print axioms FourierSection5.Bdd.no_puiseux_collision_of_coefficient
#print axioms FourierSection5.Bdd.namedJacobianSeparatesValues_of_puiseux
