import FourierSection5.BoundedLemma56

/-!
# Section 5 over `KRC^⋄`: Lemma 5.6 in the cases where `V` and `p` can be written down

`Dist.Stab` (`BoundedLemma56`) is the outcome of the first step of the proof of Lemma 5.6: an open definable `V` and a
definable `𝔬`-partition `p` of `V` with `𝔡(·, v(c))` constant on every `𝔬(a, p(a))`. For a general distribution its
existence is open, and it is a datum of Lemma 5.6. Here it is constructed in three cases, so
that Lemma 5.6 (`Dist.Stab.lemma_5_6`, `Dist.Stab.density_eq`) holds for them without hypothesis:

* `Dist.Stab.ofUniform`: `V = VFⁿ` and a constant radius `v(r₀)`, `r₀` a point of the base, when `𝔡(·, v(c))` is
  constant on the polydiscs of radius `v(r₀)` for `v(c) > v(r₀)` (for the other radii this is the invariance of `𝔡`).
* `regDist_stab`: a regular distribution `𝔡_g`, with `p` a radius of constancy of `g`.
* `fourierDist_stab_of_vanishOff`, `fourierDist_stab`: the Fourier transform of a distribution with bounded support
  (`𝔡̂ = 𝔡_h`, Lemma 5.14), with `p = -v(γ)` for `supp 𝔡 ⊆ 𝔠(0, v(γ))`.
* `dirac_stab`: `δ₀`, with `V = VFⁿ ∖ {0}` and `p(a) = minᵢ v(aᵢ)` (`vminG`; its graph is definable,
  `vminGraph_eq`, `vminRaw_definable`).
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

/-! ### Stabilization data with a uniform radius -/

section Uniform

variable {S : Setting M} {n : ℕ}

omit [M ⊨ Axioms.ACVF] in
theorem vfValues_image_univ' : vfValues '' (Set.univ : Set (Fin n → VF M)) = SpecialTransformations.Section8.vfRawUniverse n := by
  ext z
  exact ⟨fun ⟨x, _, hx⟩ k => hx ▸ (x k).property, fun hz => ⟨fun k => ⟨z k, hz k⟩, trivial, rfl⟩⟩

/-- The graph of a constant function with a named value is definable. -/
theorem constGraph_definable {T : Set M} {γ : Gamma M} (hγ : Bounded.GammaNamed T γ) :
    T.Definable LRV (vfGammaGraph (Set.univ : Set (Fin n → VF M)) (fun _ => γ)) := by
  have h1 := (SpecialTransformations.Section8.vfRawUniverse_definable T n).preimage_comp (Sum.inl : Fin n → Fin n ⊕ Fin 1)
  have h2 := hγ.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin n ⊕ Fin 1))
  convert h1.inter h2 using 1
  ext z
  constructor
  · rintro ⟨hnz, x, -, hxz, hv⟩
    refine ⟨fun k => ?_, (GammaParameters.gammaPullback_mem_codeValue_iff _ _ hnz).mpr hv⟩
    have hk : z (Sum.inl k) = (x k).val := (congrFun hxz k).symm
    show iVF (z (Sum.inl k))
    rw [hk]; exact (x k).property
  · rintro ⟨hvf, hpb⟩
    have hpb' : z (Sum.inr 0) ∈ Values.gammaPullback {γ} := hpb
    have hnz := nonzero_of_pullback hpb'
    exact ⟨hnz, fun k => ⟨z (Sum.inl k), hvf k⟩, trivial, rfl,
      (GammaParameters.gammaPullback_mem_codeValue_iff _ _ hnz).mp hpb'⟩

/-- **Stabilization data with `V = VFⁿ` and a constant radius `v(r₀)`**, `r₀` a point of the base: it is enough that
`𝔡(·, v(c))` is constant on the polydiscs of radius `v(r₀)` for the radii `v(c) > v(r₀)`; for the other radii this is
the invariance of `𝔡`. -/
def Dist.Stab.ofUniform (D : Dist S n) (r₀ : VF M) (hr₀ : r₀ ≠ 0) (hr₀S : r₀.val ∈ (S.C.base : Set M))
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a b : Fin n → VF M)
      (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)),
      (∀ i, Valued.v (b i - a i) < Valued.v r₀) → ∀ (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
        (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)), InBox e a → InBox e b →
        Valued.v c ≤ Valued.v e → Valued.v c < Valued.v r₀ →
        D.val T hST b hb c hc hcT e he heT = D.val T hST a ha c hc hcT e he heT) : D.Stab where
  V := Set.univ
  p := fun _ => finiteValue r₀ hr₀
  V_def := by rw [vfValues_image_univ']; exact SpecialTransformations.Section8.vfRawUniverse_definable _ n
  V_open := isOpen_univ
  p_def := constGraph_definable (S.finiteValue_named_of_mem r₀ hr₀ hr₀S)
  p_part := fun _ _ _ _ _ => rfl
  ball_sub := fun _ _ => Set.subset_univ _
  const := fun T hST a b ha hb _ hab c hc hcT e he heT hae hbe hce => by
    have hab' : ∀ i, Valued.v (b i - a i) < Valued.v r₀ := (mem_vfBall_iff hr₀ a b).mp hab
    by_cases hcr : Valued.v c < Valued.v r₀
    · exact h T hST a b ha hb hab' c hc hcT e he heT hae hbe hce hcr
    · push Not at hcr
      exact D.inv T hST c e hc he hcT heT b a hb ha hbe hae (fun i => lt_of_lt_of_le (hab' i) hcr)

/-- **Lemma 5.6 for a regular distribution**: `V = VFⁿ` and `p` is a radius of constancy of `g`. -/
def regDist_stab (g : IFn S n) : (regDist g).Stab :=
  Dist.Stab.ofUniform (regDist g) (sdOf g).r (sdOf g).hr0 (sdOf g).hr
    (fun T hST a b ha hb hab c hc hcT e he heT hae hbe _ hcr => by
      rw [val_regDist g T hST b hb c hc hcT e he heT hbe, val_regDist g T hST a ha c hc hcT e he heT hae,
        mulIFn_indBall_of_constAt _ c hc hcT b hb (((sdOf g).const.bc hST).mono hcr.le),
        mulIFn_indBall_of_constAt _ c hc hcT a ha (((sdOf g).const.bc hST).mono hcr.le), integralIFn_smul,
        integralIFn_smul, integral_indBall', integral_indBall']
      congr 1
      exact (sdOf g).const T hST b a hb ha hab)

/-- **Lemma 5.6 for the Fourier transform of a distribution with support in a box**: `V = VFⁿ` and `p = -v(γ)`. -/
def fourierDist_stab_of_vanishOff (D : Dist S n) {γ : VF M} (hγ : γ ≠ 0) (hγS : γ.val ∈ (S.C.base : Set M))
    (hV : D.VanishOff γ) : (fourierDist D).Stab :=
  Dist.Stab.ofUniform (fourierDist D) γ⁻¹ (inv_ne_zero hγ) (base_inv hγS)
    (fun T hST a b ha hb hab c hc hcT e he heT hae hbe _ _ => by
      rw [val_fourierDist D T hST b hb c hc hcT e he heT hbe, val_fourierDist D T hST a ha c hc hcT e he heT hae]
      refine Dist.funct_eq_of_vanishOff hV T hST _ _ (fun x hxγ => ?_)
      rw [valueKCC_fourierIFn, valueKCC_fourierIFn, ifnBc_indBall, ifnBc_indBall]
      by_cases hin : ∀ i, x i * c ∈ ooSet
      · rw [fourierAt_indBall_in _ _ _ _ _ _ _ hin, fourierAt_indBall_in _ _ _ _ _ _ _ hin]
        congr 1
        refine kccExp_eq_of_sub_mem _ _ ((mem_mmSet_iff_v _).mpr ?_)
        have e1 : (0 + ∑ i, b i * x i) - (0 + ∑ i, a i * x i) = ∑ i, (b i - a i) * x i := by
          rw [zero_add, zero_add, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [e1]
        refine Valuation.map_sum_lt _ one_ne_zero (fun i _ => ?_)
        rw [map_mul]
        have hpos : 0 < Valued.v γ := (Valuation.pos_iff _).mpr hγ
        have h1 : Valued.v (b i - a i) * Valued.v γ < 1 := by
          have h2 := mul_lt_mul_of_pos_right (hab i) hpos
          rwa [map_inv₀, inv_mul_cancel₀ hpos.ne'] at h2
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hxγ i) zero_le) h1
      · rw [fourierAt_indBall_out _ _ _ _ _ _ _ hin, fourierAt_indBall_out _ _ _ _ _ _ _ hin])

/-- **Lemma 5.6 for the Fourier transform of a distribution with bounded support** (`𝔡̂ = 𝔡_h` by Lemma 5.14):
`V = VFⁿ` and a constant `p`. -/
def fourierDist_stab [S.FieldGenerated] (D : Dist S n) (hD : D.HasBoundedSupport) : (fourierDist D).Stab :=
  fourierDist_stab_of_vanishOff D (D.hasBoundedSupport_iff.mp hD).choose_spec.1
    (D.hasBoundedSupport_iff.mp hD).choose_spec.2.1 (D.hasBoundedSupport_iff.mp hD).choose_spec.2.2

end Uniform

/-! ### The Dirac distribution -/

section DiracStab

variable {S : Setting M} {n : ℕ}

theorem exists_max_coord {a : Fin n → VF M} (ha : a ≠ 0) :
    ∃ j, a j ≠ 0 ∧ ∀ i, Valued.v (a i) ≤ Valued.v (a j) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => Valued.v (a i)) ⟨i₀, Finset.mem_univ _⟩
  refine ⟨j, fun h0 => ?_, fun i => hj i (Finset.mem_univ _)⟩
  have h1 := hj i₀ (Finset.mem_univ _)
  rw [h0, map_zero] at h1
  exact hi₀ ((Valuation.zero_iff _).mp (le_antisymm h1 zero_le))

/-- `p(a) = minᵢ v(aᵢ)` for `a ≠ 0` (the value of a coordinate of largest absolute value). -/
def vminG (a : Fin n → VF M) : Gamma M :=
  if h : a ≠ 0 then finiteValue (a (exists_max_coord h).choose) (exists_max_coord h).choose_spec.1 else 1

theorem vminG_eq {a : Fin n → VF M} {j : Fin n} (hj : a j ≠ 0) (hmax : ∀ i, Valued.v (a i) ≤ Valued.v (a j)) :
    vminG a = finiteValue (a j) hj := by
  have ha : a ≠ 0 := fun h => hj (by rw [h]; rfl)
  rw [vminG, dif_pos ha]
  exact (finiteValue_eq_iff _ _ _ _).mpr (le_antisymm (hmax _) ((exists_max_coord ha).choose_spec.2 j))

/-- On `𝔬(a, p(a))` the largest absolute value of the coordinates is that of `a`. -/
theorem ball_vmin {a b : Fin n → VF M} {j : Fin n} (hj : a j ≠ 0) (hmax : ∀ i, Valued.v (a i) ≤ Valued.v (a j))
    (hb : b ∈ vfBall a (vminG a)) :
    Valued.v (b j) = Valued.v (a j) ∧ (∀ i, Valued.v (b i) ≤ Valued.v (a j)) ∧ b j ≠ 0 := by
  rw [vminG_eq hj hmax, mem_vfBall_iff] at hb
  have hbj : Valued.v (b j) = Valued.v (a j) := by
    have e1 : b j = a j + (b j - a j) := by ring
    rw [e1]
    exact Valuation.map_add_eq_of_lt_left _ (hb j)
  refine ⟨hbj, fun i => ?_, fun h0 => ?_⟩
  · have e1 : b i = a i + (b i - a i) := by ring
    rw [e1]
    exact (Valuation.map_add _ _ _).trans (max_le (hmax i) (hb i).le)
  · rw [h0, map_zero] at hbj
    exact hj ((Valuation.zero_iff _).mp hbj.symm)

theorem zero_mem_ball_iff {x : Fin n → VF M} {j : Fin n} {m : G} (hxj : Valued.v (x j) = m)
    (hx : ∀ i, Valued.v (x i) ≤ m) {c : VF M} (hc : c ≠ 0) :
    (0 : Fin n → VF M) ∈ vfBall x (finiteValue c hc) ↔ m < Valued.v c := by
  rw [mem_vfBall_iff]
  have e : ∀ i, Valued.v ((0 : Fin n → VF M) i - x i) = Valued.v (x i) := fun i => by
    show Valued.v (0 - x i) = _
    rw [zero_sub, Valuation.map_neg]
  constructor
  · intro h
    have := h j
    rwa [e, hxj] at this
  · intro h i
    rw [e]
    exact lt_of_le_of_lt (hx i) h

theorem code_le_vf (t : M) (ht : GammaParameters.NonzeroRV t) (x : VF M) :
    iLe t (iRv x.val) ↔ (GammaParameters.codeValue t).val ≤ vfValue x := by
  have hva : (GammaParameters.codeValue t).val = Values.vrv (⟨t, ht.1⟩ : RVInfinity M) := by
    rw [GammaParameters.codeValue, dif_pos ht]; rfl
  rw [hva]
  exact (Values.vrv_le_iff (⟨t, ht.1⟩ : RVInfinity M) (rv M x)).symm

theorem vf_le_code (t : M) (ht : GammaParameters.NonzeroRV t) (x : VF M) :
    iLe (iRv x.val) t ↔ vfValue x ≤ (GammaParameters.codeValue t).val := by
  have hva : (GammaParameters.codeValue t).val = Values.vrv (⟨t, ht.1⟩ : RVInfinity M) := by
    rw [GammaParameters.codeValue, dif_pos ht]; rfl
  rw [hva]
  exact (Values.vrv_le_iff (rv M x) (⟨t, ht.1⟩ : RVInfinity M)).symm

/-- The raw graph of `p` on `VFⁿ ∖ {0}`. -/
def vminRaw (n : ℕ) : Set (Fin n ⊕ Fin 1 → M) :=
  {z | (∀ k, iVF (z (.inl k))) ∧ GammaParameters.NonzeroRV (z (.inr 0)) ∧
    (∃ j, z (.inl j) ≠ (0 : VF M).val ∧ iLe (iRv (z (.inl j))) (z (.inr 0)) ∧ iLe (z (.inr 0)) (iRv (z (.inl j)))) ∧
    ∀ i, iLe (z (.inr 0)) (iRv (z (.inl i)))}

theorem vminGraph_eq : vfGammaGraph {x : Fin n → VF M | x ≠ 0} vminG = vminRaw n := by
  ext z
  constructor
  · rintro ⟨hnz, x, hx, hxz, hv⟩
    obtain ⟨j, hj, hmax⟩ := exists_max_coord (show x ≠ 0 from hx)
    have hk : ∀ k, z (.inl k) = (x k).val := fun k => (congrFun hxz k).symm
    have hval : (GammaParameters.codeValue (z (.inr 0))).val = vfValue (x j) := by
      rw [hv, vminG_eq hj hmax, finiteValue_val]
    refine ⟨fun k => by rw [hk]; exact (x k).property, hnz, ⟨j, ?_, ?_, ?_⟩, fun i => ?_⟩
    · rw [hk]; exact fun h => hj (Subtype.ext h)
    · rw [hk, vf_le_code _ hnz, hval]
    · rw [hk, code_le_vf _ hnz, hval]
    · rw [hk, code_le_vf _ hnz, hval]
      exact (vle_iff (x j) (x i)).mpr (hmax i)
  · rintro ⟨hvf, hnz, ⟨j, hj0, h1, h2⟩, hall⟩
    let x : Fin n → VF M := fun k => ⟨z (.inl k), hvf k⟩
    have hxj : x j ≠ 0 := fun h => hj0 (congrArg Subtype.val h)
    have hval : (GammaParameters.codeValue (z (.inr 0))).val = vfValue (x j) :=
      le_antisymm ((code_le_vf _ hnz (x j)).mp h2) ((vf_le_code _ hnz (x j)).mp h1)
    have hmax : ∀ i, Valued.v (x i) ≤ Valued.v (x j) := fun i =>
      (vle_iff (x j) (x i)).mp (hval ▸ (code_le_vf _ hnz (x i)).mp (hall i))
    refine ⟨hnz, x, fun h => hxj (by rw [h]; rfl), rfl, ?_⟩
    rw [vminG_eq hxj hmax]
    exact Subtype.ext (by rw [hval, finiteValue_val])

theorem vminRaw_definable (T : Set M) (h0 : (0 : VF M).val ∈ T) : T.Definable LRV (vminRaw (M := M) n) := by
  have hproj : ∀ k : Fin n ⊕ Fin 1, T.DefinableFun LRV (fun z : Fin n ⊕ Fin 1 → M => z k) :=
    fun k => Set.DefinableFun.proj LRV
  have hU := (SpecialTransformations.Section8.vfRawUniverse_definable T n).preimage_comp (Sum.inl : Fin n → Fin n ⊕ Fin 1)
  have hNZ : T.Definable LRV {z : Fin n ⊕ Fin 1 → M | GammaParameters.NonzeroRV (z (.inr 0))} :=
    (show T.Definable LRV {z : Fin 1 → M | GammaParameters.NonzeroRV (z 0)} from
      GammaParameters.nonzero_rv_definable T).preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin n ⊕ Fin 1))
  have hE := Set.definable_iUnion_of_finite (L := LRV) (A := T) (f := fun j : Fin n =>
    {z : Fin n ⊕ Fin 1 → M | z (.inl j) = (0 : VF M).val}ᶜ ∩
      ({z | iLe (iRv (z (.inl j))) (z (.inr 0))} ∩ {z | iLe (z (.inr 0)) (iRv (z (.inl j)))}))
    (fun j => (((hproj (.inl j)).ofPred_eq (LRV.definableFun_const _ h0)).compl).inter
      ((rvCode_compare_definable (rv_scalarCode_definable (hproj (.inl j))) (hproj (.inr 0))).inter
        (rvCode_compare_definable (hproj (.inr 0)) (rv_scalarCode_definable (hproj (.inl j))))))
  have hA := Set.definable_iInter_of_finite (L := LRV) (A := T) (f := fun i : Fin n =>
    {z : Fin n ⊕ Fin 1 → M | iLe (z (.inr 0)) (iRv (z (.inl i)))})
    (fun i => rvCode_compare_definable (hproj (.inr 0)) (rv_scalarCode_definable (hproj (.inl i))))
  convert hU.inter (hNZ.inter (hE.inter hA)) using 1
  ext z
  simp only [vminRaw, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff,
    Set.mem_preimage]
  exact Iff.rfl

theorem nonzeroSet_definable (T : Set M) (h0 : (0 : VF M).val ∈ T) :
    T.Definable LRV (vfValues '' {x : Fin n → VF M | x ≠ 0}) := by
  have hZ := Set.definable_iInter_of_finite (L := LRV) (A := T) (f := fun i : Fin n =>
    {z : Fin n → M | z i = (0 : VF M).val})
    (fun i => (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ h0))
  convert (SpecialTransformations.Section8.vfRawUniverse_definable T n).inter hZ.compl using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun k => (x k).property, fun h => hx (funext fun i => Subtype.ext ?_)⟩
    exact Set.mem_iInter.mp h i
  · rintro ⟨hvf, hne⟩
    refine ⟨fun k => ⟨z k, hvf k⟩, fun h => hne (Set.mem_iInter.mpr fun i => ?_), rfl⟩
    exact congrArg Subtype.val (congrFun h i)

/-- **Lemma 5.6 for `δ₀`**: `V = VFⁿ ∖ {0}` and `p(a) = minᵢ v(aᵢ)`. -/
def dirac_stab : (dirac (S := S) (0 : Fin n → VF M) (fun _ => S.zero_mem_base)).Stab where
  V := {x | x ≠ 0}
  p := vminG
  V_def := nonzeroSet_definable _ S.zero_mem_base
  V_open := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨j, hj, hmax⟩ := exists_max_coord (show x ≠ 0 from hx)
    refine Filter.mem_of_superset (vfBall_mem_nhds modelValued_compatible x (vminG x)) (fun y hy h0 => ?_)
    exact (ball_vmin hj hmax hy).2.2 (by rw [h0]; rfl)
  p_def := by rw [vminGraph_eq]; exact vminRaw_definable _ S.zero_mem_base
  p_part := fun a ha x _ hx => by
    obtain ⟨j, hj, hmax⟩ := exists_max_coord (show a ≠ 0 from ha)
    obtain ⟨h1, h2, h3⟩ := ball_vmin hj hmax hx
    rw [vminG_eq hj hmax, vminG_eq h3 (fun i => (h2 i).trans h1.symm.le)]
    exact (finiteValue_eq_iff _ _ _ _).mpr h1
  ball_sub := fun a ha x hx h0 => by
    obtain ⟨j, hj, hmax⟩ := exists_max_coord (show a ≠ 0 from ha)
    exact (ball_vmin hj hmax hx).2.2 (by rw [h0]; rfl)
  const := fun T hST a b ha hb haV hab c hc hcT e he heT hae hbe hce => by
    obtain ⟨j, hj, hmax⟩ := exists_max_coord (show a ≠ 0 from haV)
    obtain ⟨h1, h2, -⟩ := ball_vmin hj hmax hab
    have hδ := T.finiteValue_named_of_mem c hc hcT
    rw [← Dist.ball_eq_val _ T hST b hb c hc hcT e he heT hbe hce hδ,
      ← Dist.ball_eq_val _ T hST a ha c hc hcT e he heT hae hce hδ, Dist.ball_dirac, Dist.ball_dirac]
    exact if_congr ((zero_mem_ball_iff h1 h2 hc).trans (zero_mem_ball_iff rfl hmax hc).symm) rfl rfl

end DiracStab

end FourierSection5.Bdd
