import FourierSection4.BoundedLemmaB

/-!
# Section 4 over `KRC^⋄`: `ι_f` as a definable `Γ`-valued function

`RadiusData.iotaG : VFⁿ → Γ` is `ι_f` (Definition 4.5) with values in `Γ` (additive notation):
`ι_Γ(a) = v(ι-point of a)`, where the point is the one of `r, e₁, 1` of least absolute value inside the support box,
and a coordinate `aⱼ` of greatest absolute value outside it (`v_iotaPt`: its absolute value is `ι(a)`).

* **`iotaGraph_definable`**: the graph of `ι_Γ` is definable over the base, in the framework's sense
  (diamond's `vfGammaGraph`: points `(a, t)` with `t` a nonzero `RV`-code of `ι_Γ(a)`). Proof: `ι_Γ(a)` is the least
  element of `[ι_Γ(a), ∞)`, whose codes are given by a quantifier-free condition on the codes `rv(aᵢ)`, `rv(e₁)`,
  `rv(p)` (`familyCodes_iotaG`); then diamond's `least_family_graph_definable`.
* `iotaG_partition`: `ι_Γ` is an `𝔬`-partition of `VFⁿ` (`IsOpenDiscPartition`); `iotaG_const`: `F` is constant on
  `𝔬(a, ι_Γ(a))`.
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
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section IotaDef

variable {S : Setting M} {n : ℕ} {F : S.Fun (1 + n)} (D : RadiusData F)

/-- The point of `r, e₁, 1` of least absolute value. -/
def RadiusData.pIn : VF M :=
  if Valued.v D.r ≤ Valued.v D.e₁ ∧ Valued.v D.r ≤ 1 then D.r else if Valued.v D.e₁ ≤ 1 then D.e₁ else 1

theorem pIn_ne : D.pIn ≠ 0 := by
  unfold RadiusData.pIn; split_ifs
  · exact D.hr0
  · exact D.he₁0
  · exact one_ne_zero

theorem v_pIn : Valued.v D.pIn = D.iotaIn := by
  unfold RadiusData.pIn RadiusData.iotaIn
  split_ifs with h1 h2
  · exact (min_eq_left (le_min h1.1 h1.2)).symm
  · rw [min_eq_left h2]
    refine (min_eq_right ?_).symm
    by_contra hlt
    push Not at hlt
    exact h1 ⟨hlt.le, hlt.le.trans h2⟩
  · push Not at h2
    rw [map_one, min_eq_right h2.le]
    refine (min_eq_right ?_).symm
    by_contra hlt
    push Not at hlt
    exact h1 ⟨hlt.le.trans h2.le, hlt.le⟩

/-- The point whose absolute value is `ι(a)`. -/
def RadiusData.iotaPt (a : Fin n → VF M) : VF M :=
  if h : ∀ i, Valued.v (a i) < Valued.v D.e₁ then D.pIn else a (exists_vmax_attained h).choose

theorem v_iotaPt (a : Fin n → VF M) : Valued.v (D.iotaPt a) = D.iota a := by
  unfold RadiusData.iotaPt
  split_ifs with h
  · rw [RadiusData.iota, if_pos h, v_pIn]
  · rw [iota_outside D a h]; exact (exists_vmax_attained h).choose_spec.1

theorem iotaPt_ne (a : Fin n → VF M) : D.iotaPt a ≠ 0 := by
  intro h0
  have h := v_iotaPt D a
  rw [h0, map_zero] at h
  exact (lt_of_lt_of_le (iotaIn_pos D) (lemma_4_8 D a)).ne' h.symm

/-- **`ι_f` with values in `Γ`.** -/
def RadiusData.iotaG (a : Fin n → VF M) : Gamma M := finiteValue (D.iotaPt a) (iotaPt_ne D a)

theorem finiteValue_le_iff (x w : VF M) (hx : x ≠ 0) (hw : w ≠ 0) :
    finiteValue x hx ≤ finiteValue w hw ↔ Valued.v w ≤ Valued.v x := by
  rw [← vle_iff]; exact Iff.rfl

theorem finiteValue_eq_iff (x w : VF M) (hx : x ≠ 0) (hw : w ≠ 0) :
    finiteValue x hx = finiteValue w hw ↔ Valued.v x = Valued.v w := by
  rw [← DiamondIntegral.Section7.Lemma720.vfValue_eq_iff modelValued_compatible]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem mem_vfBall_iotaG (a x : Fin n → VF M) :
    x ∈ vfBall a (D.iotaG a) ↔ ∀ i, Valued.v (x i - a i) < D.iota a := by
  rw [← v_iotaPt D a]
  exact forall_congr' fun i => vlt_iff (D.iotaPt a) (x i - a i)

/-- **`ι_Γ` is an `𝔬`-partition of `VFⁿ`.** -/
theorem iotaG_partition : IsOpenDiscPartition Set.univ D.iotaG := by
  intro a _ x _ hx
  have h := iota_partition D a x ((mem_vfBall_iotaG D a x).mp hx)
  exact (finiteValue_eq_iff _ _ _ _).mpr (by rw [v_iotaPt, v_iotaPt, h])

/-- **`F` is constant on `𝔬(a, ι_Γ(a))`.** -/
theorem iotaG_const (a x x' : Fin n → VF M) (hx : x ∈ vfBall a (D.iotaG a)) (hx' : x' ∈ vfBall a (D.iotaG a))
    (d : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S F (Fin.append d x)) (Setting.Fun.value S F (Fin.append d x')) :=
  iota_const D a x x' ((mem_vfBall_iotaG D a x).mp hx) ((mem_vfBall_iotaG D a x').mp hx') d

/-- A nonzero code of `γ` comes from a point `w` with `v(w) = γ`. -/
theorem code_lift {γ : Gamma M} {u : M} (hu : u ∈ Values.gammaPullback {γ}) :
    ∃ w : VF M, ∃ hw : w ≠ 0, iRv w.val = u ∧ finiteValue w hw = γ := by
  have hu' : GammaParameters.NonzeroRV u := ⟨hu.choose, hu.choose_spec.choose⟩
  obtain ⟨w, hwt⟩ := CanonicalRV.encodedRv_surjective (⟨u, hu'.1⟩ : CanonicalRV.RVSort M)
  have hxt : iRv w.val = u := congrArg Subtype.val hwt
  have hw0 : w ≠ 0 := fun h => hu'.2 (by
    rw [← hxt]; exact congrArg Subtype.val ((rv_eq_zero_iff w).mpr h))
  refine ⟨w, hw0, hxt, ?_⟩
  have h1 := (GammaParameters.gammaPullback_mem_codeValue_iff _ u hu').mp hu
  rw [← hxt, codeValue_rv_finite w hw0] at h1
  exact h1

theorem exists_code (γ : Gamma M) : ∃ u : M, u ∈ Values.gammaPullback {γ} := by
  obtain ⟨u, hu, hcu⟩ := GammaParameters.EndpointLogic.codeValue_surjective γ
  exact ⟨u, (GammaParameters.gammaPullback_mem_codeValue_iff _ u hu).mpr (by rw [hcu]; rfl)⟩

/-- Comparing `rv(x)` with a code of `v(e)`. -/
theorem iLe_code_iff {e : VF M} (he : e ≠ 0) {u : M} (hu : u ∈ Values.gammaPullback {finiteValue e he}) (x : VF M) :
    iLe (iRv x.val) u ↔ Valued.v e ≤ Valued.v x := by
  obtain ⟨w, hw, hwu, hwe⟩ := code_lift hu
  rw [← hwu, ← v_le_iff_iLe, (finiteValue_eq_iff w e hw he).mp hwe]

/-- The `Γ`-value of the inner radius `min(|r|, |e₁|, 1)`. -/
def RadiusData.gIn : Gamma M := finiteValue D.pIn (pIn_ne D)

/-- The codes of `[ι_Γ(a), ∞)`, through codes `u₀` of `v(e₁)` and `u₁` of `v(p)`. -/
def RadiusData.iotaRaw : Set ((Fin n ⊕ Fin 1) ⊕ Fin 2 → M) :=
  {v | (∀ i, iVF (v (.inl (.inl i)))) ∧ GammaParameters.NonzeroRV (v (.inl (.inr 0))) ∧
    v (.inr 0) ∈ Values.gammaPullback {finiteValue D.e₁ D.he₁0} ∧ v (.inr 1) ∈ Values.gammaPullback {D.gIn} ∧
    (((∀ i, ¬ iLe (iRv (v (.inl (.inl i)))) (v (.inr 0))) ∧ iLe (v (.inr 1)) (v (.inl (.inr 0)))) ∨
     ((∃ i, iLe (iRv (v (.inl (.inl i)))) (v (.inr 0))) ∧ ∃ i, iLe (iRv (v (.inl (.inl i)))) (v (.inl (.inr 0)))))}

/-- The codes of `[ι_Γ(a), ∞)`. -/
def RadiusData.iotaCodes : Set (Fin n ⊕ Fin 1 → M) := {z | ∃ y : Fin 2 → M, Sum.elim z y ∈ D.iotaRaw}

theorem gIn_named {T : Set M} (hα : Bounded.GammaNamed T (finiteValue D.e₁ D.he₁0))
    (hβ : Bounded.GammaNamed T (finiteValue D.r D.hr0)) (h1 : Bounded.GammaNamed T 1) :
    Bounded.GammaNamed T D.gIn := by
  unfold RadiusData.gIn
  have e : ∀ (x : VF M) (hx hx' : x ≠ 0), finiteValue x hx = finiteValue x hx' := fun _ _ _ => rfl
  unfold RadiusData.pIn
  split_ifs
  · exact hβ
  · exact hα
  · simpa [finiteValue_one'] using h1

theorem iotaCodes_definable {T : Set M} (hα : Bounded.GammaNamed T (finiteValue D.e₁ D.he₁0))
    (hγ : Bounded.GammaNamed T D.gIn) : T.Definable LRV D.iotaCodes := by
  have hproj : ∀ k : (Fin n ⊕ Fin 1) ⊕ Fin 2, T.DefinableFun LRV (fun v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M => v k) :=
    fun k => Set.DefinableFun.proj LRV
  have hVF : ∀ i : Fin n, T.Definable LRV {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M | iVF (v (.inl (.inl i)))} := fun i =>
    ((definableAt_sort T SortTag.vf).raw_definable).preimage_comp
      (fun _ : Fin 1 => (Sum.inl (Sum.inl i) : (Fin n ⊕ Fin 1) ⊕ Fin 2))
  have hNZ1 : T.Definable LRV {y : Fin 1 → M | iRV (y 0) ∧ y 0 ≠ iRVZero} := by
    have hs : T.Definable LRV {y : Fin 1 → M | sortEval .rv (y 0)} := ((definableAt_sort T .rv).raw_definable)
    have hz : T.Definable LRV {y : Fin 1 → M | y 0 = iRVZero} :=
      (Set.DefinableFun.proj (L := LRV) (A := T) (i := (0 : Fin 1))).ofPred_eq
        ((Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvZero)).comp
          (fun a => a.elim0))
    convert hs.inter hz.compl using 1
    ext y
    exact Iff.rfl
  have hNZ : T.Definable LRV {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M | GammaParameters.NonzeroRV (v (.inl (.inr 0)))} :=
    hNZ1.preimage_comp (fun _ : Fin 1 => (Sum.inl (Sum.inr 0) : (Fin n ⊕ Fin 1) ⊕ Fin 2))
  have hU0 : T.Definable LRV {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M | v (.inr 0) ∈ Values.gammaPullback {finiteValue D.e₁ D.he₁0}} :=
    hα.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : (Fin n ⊕ Fin 1) ⊕ Fin 2))
  have hU1 : T.Definable LRV {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M | v (.inr 1) ∈ Values.gammaPullback {D.gIn}} :=
    hγ.preimage_comp (fun _ : Fin 1 => (Sum.inr 1 : (Fin n ⊕ Fin 1) ⊕ Fin 2))
  have hcE : ∀ i : Fin n, T.Definable LRV {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M | iLe (iRv (v (.inl (.inl i)))) (v (.inr 0))} :=
    fun i => rvCode_compare_definable (rv_scalarCode_definable (hproj _)) (hproj _)
  have hcP : T.Definable LRV {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M | iLe (v (.inr 1)) (v (.inl (.inr 0)))} :=
    rvCode_compare_definable (hproj _) (hproj _)
  have hcT : ∀ i : Fin n, T.Definable LRV {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M |
      iLe (iRv (v (.inl (.inl i)))) (v (.inl (.inr 0)))} :=
    fun i => rvCode_compare_definable (rv_scalarCode_definable (hproj _)) (hproj _)
  have hall := Set.definable_iInter_of_finite (L := LRV) (A := T)
    (f := fun i : Fin n => {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M | iVF (v (.inl (.inl i)))}) hVF
  have hin := Set.definable_iInter_of_finite (L := LRV) (A := T)
    (f := fun i : Fin n => {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M | iLe (iRv (v (.inl (.inl i)))) (v (.inr 0))}ᶜ)
    (fun i => (hcE i).compl)
  have hout := Set.definable_iUnion_of_finite (L := LRV) (A := T)
    (f := fun i : Fin n => {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M | iLe (iRv (v (.inl (.inl i)))) (v (.inr 0))}) hcE
  have hT := Set.definable_iUnion_of_finite (L := LRV) (A := T)
    (f := fun i : Fin n => {v : (Fin n ⊕ Fin 1) ⊕ Fin 2 → M | iLe (iRv (v (.inl (.inl i)))) (v (.inl (.inr 0)))}) hcT
  have hraw : T.Definable LRV D.iotaRaw := by
    convert hall.inter (hNZ.inter (hU0.inter (hU1.inter ((hin.inter hcP).union (hout.inter hT))))) using 1
    ext v
    simp only [RadiusData.iotaRaw, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_compl_iff]
  exact hraw.exists_of_finite

theorem familyCodes_iotaG :
    vfGammaFamilyCodes Set.univ (fun a => Set.Ici (D.iotaG a)) = D.iotaCodes := by
  have hgIn : D.gIn = finiteValue D.pIn (pIn_ne D) := rfl
  ext z
  constructor
  · rintro ⟨ht, a, -, hza, hγ⟩
    have hzi : ∀ i, z (.inl i) = (a i).val := fun i => (congrFun hza i).symm
    obtain ⟨w, hw0, hxt, hcode⟩ := code_lift (γ := GammaParameters.codeValue (z (.inr 0)))
      ((GammaParameters.gammaPullback_mem_codeValue_iff _ _ ht).mpr rfl)
    have hle : Valued.v w ≤ D.iota a := by
      have h' : D.iotaG a ≤ finiteValue w hw0 := by rw [hcode]; exact hγ
      rw [← v_iotaPt D a]; exact (finiteValue_le_iff _ _ _ _).mp h'
    obtain ⟨u₀, hu₀⟩ := exists_code (finiteValue D.e₁ D.he₁0)
    obtain ⟨u₁, hu₁⟩ := exists_code D.gIn
    refine ⟨![u₀, u₁], fun i => by simp only [Sum.elim_inl]; rw [hzi]; exact (a i).property, ht, hu₀, hu₁, ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, hzi, ← hxt]
    by_cases hin : ∀ i, Valued.v (a i) < Valued.v D.e₁
    · refine Or.inl ⟨fun i h => not_le.mpr (hin i) ((iLe_code_iff D.he₁0 hu₀ (a i)).mp h), ?_⟩
      rw [hgIn] at hu₁
      obtain ⟨w₁, hw₁, hw₁u, hw₁e⟩ := code_lift hu₁
      rw [← hw₁u, ← v_le_iff_iLe, (finiteValue_eq_iff w₁ D.pIn hw₁ (pIn_ne D)).mp hw₁e, v_pIn]
      rw [RadiusData.iota, if_pos hin] at hle; exact hle
    · obtain ⟨j, hj, -⟩ := exists_vmax_attained hin
      have hin2 := hin
      push Not at hin2
      obtain ⟨i, hi⟩ := hin2
      refine Or.inr ⟨⟨i, (iLe_code_iff D.he₁0 hu₀ (a i)).mpr hi⟩, ⟨j, (v_le_iff_iLe (a j) w).mp ?_⟩⟩
      rw [hj, ← iota_outside D a hin]; exact hle
  · rintro ⟨y, hvf, ht, hu₀, hu₁, hcond⟩
    simp only [Sum.elim_inl, Sum.elim_inr] at hvf ht hu₀ hu₁ hcond
    set a : Fin n → VF M := fun i => ⟨z (.inl i), hvf i⟩ with ha
    have hza : vfValues a = z ∘ Sum.inl := rfl
    refine ⟨ht, a, Set.mem_univ _, hza, ?_⟩
    obtain ⟨w, hw0, hxt, hcode⟩ := code_lift (γ := GammaParameters.codeValue (z (.inr 0)))
      ((GammaParameters.gammaPullback_mem_codeValue_iff _ _ ht).mpr rfl)
    show D.iotaG a ≤ GammaParameters.codeValue (z (.inr 0))
    rw [← hcode, RadiusData.iotaG, finiteValue_le_iff, v_iotaPt]
    rw [← hxt] at hcond
    rcases hcond with ⟨hin, hP⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · have hin' : ∀ i, Valued.v (a i) < Valued.v D.e₁ := fun i =>
        lt_of_not_ge (fun h => hin i ((iLe_code_iff D.he₁0 hu₀ (a i)).mpr h))
      rw [RadiusData.iota, if_pos hin', ← v_pIn]
      rw [hgIn] at hu₁
      obtain ⟨w₁, hw₁, hw₁u, hw₁e⟩ := code_lift hu₁
      rw [← hw₁u, ← v_le_iff_iLe, (finiteValue_eq_iff w₁ D.pIn hw₁ (pIn_ne D)).mp hw₁e] at hP
      exact hP
    · have hi' : Valued.v D.e₁ ≤ Valued.v (a i) := (iLe_code_iff D.he₁0 hu₀ (a i)).mp hi
      rw [iota_outside D a (fun h => (not_lt.mpr hi') (h i))]
      exact ((v_le_iff_iLe (a j) w).mpr hj).trans (le_vmax a j)

/-- **The graph of `ι_Γ` is definable over `T`** as soon as the radii `v(e₁)`, `v(r)` are in `Γ(T)`
(e.g. `T` the base of the setting and the radii in `Γ(S)`). -/
theorem iotaGraph_definable {T : Set M} (hα : Bounded.GammaNamed T (finiteValue D.e₁ D.he₁0))
    (hβ : Bounded.GammaNamed T (finiteValue D.r D.hr0)) (h1 : Bounded.GammaNamed T 1) :
    T.Definable LRV (vfGammaGraph Set.univ D.iotaG) := by
  have hP : T.Definable LRV (vfGammaFamilyCodes Set.univ (fun a => Set.Ici (D.iotaG a))) := by
    rw [familyCodes_iotaG]; exact iotaCodes_definable D hα (gIn_named D hα hβ h1)
  exact least_family_graph_definable Set.univ _ hP D.iotaG (fun a _ => isLeast_Ici)

/-- **Lemma 4.8 in `Γ`**: `ι_Γ(VFⁿ)` is bounded above by `γ_in = v(p) ∈ Γ(T)`. -/
theorem lemma_4_8_gamma (a : Fin n → VF M) : D.iotaG a ≤ D.gIn := by
  rw [RadiusData.iotaG, RadiusData.gIn, finiteValue_le_iff, v_pIn, v_iotaPt]
  exact lemma_4_8 D a

end IotaDef

end FourierSection4.Bdd
