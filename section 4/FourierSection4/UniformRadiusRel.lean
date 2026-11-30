import FourierSection4.UniformRadius

/-!
# A uniform radius for a definable relation (generic form of `UniformRadius`)

The argument of `UniformRadius.lean` uses the codes of a representative only through the definable relation
"the codes agree at `x` and `x'`". Here it is stated for any relation `R` on `VF^{m+1}` whose pair tuples form
a set definable over `S` (`PairRel`), and for a closed ball `𝔠(0, vrv s)` whose radius is given by an `RV`
code `s` (`uniform_rel`). This is used for Lemma B with `Γ`-parameters, with the relation "the codes agree
at `(c, x)` and `(c, x')` for every `c`".
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open SpecialTransformations.Section5 (rvCode rvCode_eq rvCode_definable rawProj)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

variable (S) in
/-- **A relation on `VF^{m+1}` whose pair tuples are definable over `S`.** -/
structure PairRel (m : ℕ) where
  rel : (Fin (m+1) → VFType (M := M)) → (Fin (m+1) → VFType (M := M)) → Prop
  E : Set (Fin (pairDim m + 1) → M)
  definable : DefinableOverBase S.base (fun _ => .vf) E
  mem : ∀ z : Fin (pairDim m + 1) → VFType (M := M), vfValues z ∈ E ↔ rel (pX z) (pX' z)

/-- **Constancy on a disc** for the relation `R`: any two points of `𝔬(c, γ)` are related, and `γ ≥ 0`. -/
def ConstRR {m : ℕ} (P : PairRel S m) (c : Fin (m+1) → VFType (M := M)) (γ : Values.Gamma (M := M)) : Prop :=
  (∀ x ∈ Disc c γ (vfUniv m), ∀ x' ∈ Disc c γ (vfUniv m), P.rel x x') ∧ 1 ≤ γ

theorem ConstRR.mono {m : ℕ} {P : PairRel S m} {c : Fin (m+1) → VFType (M := M)} {γ γ' : Values.Gamma (M := M)}
    (h : ConstRR P c γ) (hle : γ ≤ γ') : ConstRR P c γ' :=
  ⟨fun x hx x' hx' => h.1 x (Disc.anti hle hx) x' (Disc.anti hle hx'), h.2.trans hle⟩

/-- The pairs `(c, t)` such that the codes of `P` are constant on `𝔬(c, vrv t)`, `vrv t ≥ 0`. -/
def radRel {m : ℕ} (P : PairRel S m) : Set (Fin (m+1+1) → M) :=
  radSet (vfUniv m) (P.E) ∩
    {u | u ∘ (fun _ : Fin 1 => Fin.last (m+1)) ∈ {z | z 0 ∈ geOneCodes} ∧ u ∈ sortedUniverse (sortCT m)}

theorem radRel_definable {m : ℕ} (P : PairRel S m) : DefinableOverBase S.base (sortCT m) (radRel P) :=
  (radSet_definable S (vfUniv m) (vfUniv_definable m) _ (P.definable)).inter
    ((geOneCodes_definable S).preimage_real (sortCT m) (fun _ : Fin 1 => Fin.last (m+1)))

theorem radRel_nz {m : ℕ} (P : PairRel S m) : ∀ u ∈ radRel P, NonzeroRV (u (Fin.last _)) :=
  fun _ hu => hu.1.2.1

theorem mem_radRel {m : ℕ} (P : PairRel S m) (c : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t) :
    Fin.snoc (vfValues c) t ∈ radRel P ↔ ConstRR P c (cval t ht) := by
  rw [ConstRR, ← mem_geOneCodes t ht]
  constructor
  · rintro ⟨hr, h2, -⟩
    refine ⟨fun x hx x' hx' => ?_, ?_⟩
    · have := (mem_radSet _ _ c t ht).mp hr (pmk x x' 0 0) (by rwa [pX_pmk]) (by rwa [pX'_pmk])
        (by rw [pE_pmk]; exact zero_mem_OOset)
      rw [P.mem, pX_pmk, pX'_pmk] at this
      exact this
    · have h2' : (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) (Fin.last (m+1)) ∈ geOneCodes := h2
      rwa [Fin.snoc_last] at h2'
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_radSet _ _ c t ht).mpr fun z hz hz' _ => (P.mem z).mpr (h1 _ hz _ hz'), ?_, ?_⟩
    · show (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) (Fin.last (m+1)) ∈ geOneCodes
      rw [Fin.snoc_last]; exact h2
    · intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [sortCT, Fin.snoc_last]; exact ht.1
      · simp only [sortCT, Fin.snoc_castSucc]; exact (c i).property

theorem mem_radiiAt_radRel {m : ℕ} (P : PairRel S m) (c : Fin (m+1) → VFType (M := M)) (γ : Values.Gamma (M := M)) :
    γ ∈ radiiAt (radRel P) c ↔ ConstRR P c γ := by
  constructor
  · rintro ⟨t, ht, rfl, h⟩
    exact (mem_radRel P c t ht).mp h
  · intro h
    obtain ⟨t, ht, rfl⟩ := exists_cval γ
    exact ⟨t, ht, rfl, (mem_radRel P c t ht).mpr h⟩

/-- The radii at `c` are definable over `S⟨c⟩`. -/
theorem radiiAt_radRel_definable {m : ℕ} (P : PairRel S m) (c : Fin (m+1) → VFType (M := M)) :
    GammaDefinableOverBase (S.extendVF c).base (radiiAt (radRel P) c) := by
  change DefinableOverBase (S.extendVF c).base (fun _ : Fin 1 => SortTag.rv)
    {z | z 0 ∈ Values.gammaPullback (radiiAt (radRel P) c)}
  have hR' : DefinableOverBase S.base
      (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 1 => SortTag.rv)) (radRel P) := by
    rw [sortCT_eq_append]; exact radRel_definable P
  convert fibreAt_definable_extend S hR' c using 1
  ext z
  show z 0 ∈ Values.gammaPullback (radiiAt (radRel P) c) ↔ Fin.append (vfValues c) z ∈ radRel P
  rw [append_one_eq_snoc]
  constructor
  · rintro ⟨hRV, h0, t', ht', hv, ht'R⟩
    have hz0 : NonzeroRV (z 0) := ⟨hRV, h0⟩
    have hv' : cval t' ht' = cval (z 0) hz0 := hv
    rw [mem_radRel P c t' ht'] at ht'R
    rw [mem_radRel P c (z 0) hz0, ← hv']
    exact ht'R
  · intro hzR
    have hz0 : NonzeroRV (z 0) := by
      have := radRel_nz P _ hzR; simpa only [Fin.snoc_last] using this
    exact ⟨hz0.1, hz0.2, z 0, hz0, rfl, hzR⟩

/-- **The radii of code constancy at `c` have an infimum.** -/
theorem exists_inf_radRel {m : ℕ} (P : PairRel S m) (c : Fin (m+1) → VFType (M := M))
    (hne : ∃ γ, ConstRR P c γ) : ∃ γ₀, FiniteThresholds.IsInfimum (radiiAt (radRel P) c) γ₀ := by
  have hge : ∀ γ ∈ radiiAt (radRel P) c, 1 ≤ γ := fun γ hγ => ((mem_radiiAt_radRel P c γ).mp hγ).2
  obtain ⟨γ, hγ⟩ := hne
  obtain ⟨δ, hδ⟩ := exists_lt (1 : Values.Gamma (M := M))
  have hδn : δ ∉ radiiAt (radRel P) c := fun h => absurd (hge δ h) (not_le.mpr hδ)
  obtain ⟨c₀, hc₀⟩ := gamma_canonical_endpoint_exists S.C.model00 (S.extendVF c).base _
    (radiiAt_radRel_definable P c) ⟨γ, (mem_radiiAt_radRel P c γ).mpr hγ⟩ ⟨δ, hδn⟩
  rcases hc₀ with ⟨_, h⟩ | ⟨hnb, _⟩
  · exact ⟨c₀, h⟩
  · exact absurd ⟨1, hge⟩ hnb

/-- **The infimum of the radii is a radius.** -/
theorem constRR_of_inf {m : ℕ} (P : PairRel S m) (c : Fin (m+1) → VFType (M := M)) {γ₀ : Values.Gamma (M := M)}
    (hinf : FiniteThresholds.IsInfimum (radiiAt (radRel P) c) γ₀) (hne : ∃ γ, ConstRR P c γ) :
    ConstRR P c γ₀ := by
  have hge : ∀ γ ∈ radiiAt (radRel P) c, 1 ≤ γ := fun γ hγ => ((mem_radiiAt_radRel P c γ).mp hγ).2
  refine ⟨fun x hx x' hx' => ?_, hinf.2 1 hge⟩
  let v : Fin (m+1) → Values.GammaTop (M := M) := fun i => min (vval (x i - c i)) (vval (x' i - c i))
  let vmin := Finset.univ.inf' Finset.univ_nonempty v
  have hvmin : ∀ i, vmin ≤ vval (x i - c i) ∧ vmin ≤ vval (x' i - c i) := fun i =>
    ⟨(Finset.inf'_le v (Finset.mem_univ i)).trans (min_le_left _ _),
      (Finset.inf'_le v (Finset.mem_univ i)).trans (min_le_right _ _)⟩
  have hlt : γ₀.val < vmin := (Finset.lt_inf'_iff _).mpr fun i _ => lt_min (hx.1 i) (hx'.1 i)
  obtain ⟨ρ, hρR, hρv⟩ : ∃ ρ ∈ radiiAt (radRel P) c, ρ.val < vmin := by
    by_cases hinfty : vmin = Values.infinity
    · obtain ⟨ρ, hρ⟩ := hne
      exact ⟨ρ, (mem_radiiAt_radRel P c ρ).mpr hρ, by rw [hinfty]; exact gamma_val_lt_infinity ρ⟩
    · let δ : Values.Gamma (M := M) := ⟨vmin, hinfty⟩
      have hδ : γ₀ < δ := hlt
      by_contra hno
      push Not at hno
      have hlb : ∀ γ ∈ radiiAt (radRel P) c, δ ≤ γ := fun γ hγ => hno γ hγ
      exact absurd (hinf.2 δ hlb) (not_le.mpr hδ)
  have hρ := (mem_radiiAt_radRel P c ρ).mp hρR
  exact hρ.1 x ⟨fun i => lt_of_lt_of_le hρv (hvmin i).1, hx.2⟩ x' ⟨fun i => lt_of_lt_of_le hρv (hvmin i).2, hx'.2⟩

theorem constRR_iff_of_close {m : ℕ} {P : PairRel S m} {c c' : Fin (m+1) → VFType (M := M)} {γ : Values.Gamma (M := M)}
    (h : ∀ i, γ.val < vval (c' i - c i)) : ConstRR P c γ ↔ ConstRR P c' γ := by
  rw [ConstRR, ConstRR, disc_eq_of_close h]

/-- The least radius of code constancy at `(a, d)` (`1` where the radii have no infimum). -/
def leastRadR {m : ℕ} (P : PairRel S (m+1)) (a : Fin (m+1) → VFType (M := M)) (d : Fin 1 → VFType (M := M)) :
    Values.Gamma (M := M) :=
  if h : ∃ γ₀, FiniteThresholds.IsInfimum (radiiAt (radRel P) (fibrePt a d)) γ₀ then h.choose else 1

theorem leastRadR_spec {m : ℕ} (P : PairRel S (m+1)) (a : Fin (m+1) → VFType (M := M)) (d : Fin 1 → VFType (M := M))
    (hne : ∃ γ, ConstRR P (fibrePt a d) γ) :
    FiniteThresholds.IsInfimum (radiiAt (radRel P) (fibrePt a d)) (leastRadR P a d) := by
  have h := exists_inf_radRel P _ hne
  simp only [leastRadR, dite_eq_left h]
  exact h.choose_spec

/-- **The least radii form a partition into open discs.** -/
theorem openDiscPartition_leastRadR {m : ℕ} (P : PairRel S (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) (hne : ∀ d ∈ A, ∃ γ, ConstRR P (fibrePt a d) γ) :
    DiamondIntegral.Section2.IsOpenDiscPartition A (leastRadR P a) := by
  intro d hd d' hd' hdd'
  have hi := leastRadR_spec P a d (hne d hd)
  have hi' := leastRadR_spec P a d' (hne d' hd')
  have hc := constRR_of_inf P _ hi (hne d hd)
  have hc' := constRR_of_inf P _ hi' (hne d' hd')
  have h0 : (leastRadR P a d).val < vval (d' 0 - d 0) := hdd' 0
  have h1 : leastRadR P a d' ≤ leastRadR P a d :=
    hi'.1 _ ((mem_radiiAt_radRel P _ _).mpr ((constRR_iff_of_close (fibrePt_close a d d' _ h0)).mp hc))
  have h0' : (leastRadR P a d').val < vval (d 0 - d' 0) := by
    rw [FourierSection3.vval_sub_comm]; exact lt_of_le_of_lt (show (leastRadR P a d').val ≤ (leastRadR P a d).val from h1) h0
  have h2 : leastRadR P a d ≤ leastRadR P a d' :=
    hi.1 _ ((mem_radiiAt_radRel P _ _).mpr ((constRR_iff_of_close (fibrePt_close a d' d _ h0')).mp hc'))
  exact le_antisymm h1 h2

/-- The graph of `leastRad` on `A`, as raw pairs `(d, t)`. -/
def leastRadGraphR {m : ℕ} (P : PairRel S (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) : Set (Fin (0+1+1) → M) :=
  fibreAt (p := m+1) (q := 0+1+1) (infSet (radRel P)) (vfValues a) ∩
    {w | w ∘ (fun _ : Fin 1 => (Fin.castSucc (0 : Fin 1) : Fin (0+1+1))) ∈ vfValues '' A ∧
      w ∈ sortedUniverse (sortCT 0)}

theorem leastRadGraphR_definable {m : ℕ} (P : PairRel S (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) (hA : DefinableOverBase S.base (fun _ => .vf) (vfValues '' A)) :
    DefinableOverBase ⟨S.base.real ∪ Set.range (vfValues a), S.base.gamma⟩ (sortCT 0) (leastRadGraphR P a A) := by
  have hY : DefinableOverBase S.base (@Fin.append (m+1) (0+1+1) SortTag (fun _ => SortTag.vf) (sortCT 0))
      (infSet (radRel P)) := by
    rw [sortCT_succ_append]; exact infSet_definable S (radRel P) (radRel_definable P)
  have hf := fibreAt_definable hY (vfValues a) (fun i => (a i).property)
  have hA' := (hA.mono (C := ⟨S.base.real ∪ Set.range (vfValues a), S.base.gamma⟩) Set.subset_union_left
    (subset_refl _)).preimage_real (sortCT 0) (fun _ : Fin 1 => (Fin.castSucc (0 : Fin 1) : Fin (0+1+1)))
  exact hf.inter hA'

theorem mem_leastRadGraphR {m : ℕ} (P : PairRel S (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) (hne : ∀ d ∈ A, ∃ γ, ConstRR P (fibrePt a d) γ)
    (d : VFType (M := M)) (t : M) :
    (Fin.snoc (fun _ : Fin 1 => d.val) t : Fin (0+1+1) → M) ∈ leastRadGraphR P a A ↔
      ∃ ht : NonzeroRV t, (fun _ => d) ∈ A ∧ cval t ht = leastRadR P a (fun _ => d) := by
  have hfib : (Fin.snoc (fun _ : Fin 1 => d.val) t : Fin (0+1+1) → M) ∈
      fibreAt (p := m+1) (q := 0+1+1) (infSet (radRel P)) (vfValues a) ↔
      (Fin.snoc (vfValues (fibrePt a (fun _ => d))) t : Fin (m+1+1+1) → M) ∈ infSet (radRel P) := by
    show (@Fin.append (m+1) (0+1+1) M (vfValues a) _ ∈ infSet (radRel P)) ↔ _
    rw [fibre_append_eq]
  have hcomp : (Fin.snoc (fun _ : Fin 1 => d.val) t : Fin (0+1+1) → M) ∘
      (fun _ : Fin 1 => (Fin.castSucc (0 : Fin 1) : Fin (0+1+1))) = vfValues (fun _ : Fin 1 => d) := by
    funext i; simp [vfValues]
  constructor
  · rintro ⟨hf, ⟨x, hxA, hx⟩, -⟩
    rw [hfib] at hf
    have ht : NonzeroRV t := by
      have := hf.1.2.1; simpa only [Fin.snoc_last] using this
    rw [hcomp] at hx
    have hxd : x = fun _ => d := funext fun i => Subtype.ext (congrFun hx i)
    subst hxd
    refine ⟨ht, hxA, FiniteThresholds.infimum_unique ((mem_infSet _ (radRel_nz P) _ t ht).mp hf)
      (leastRadR_spec P a _ (hne _ hxA))⟩
  · rintro ⟨ht, hdA, heq⟩
    refine ⟨hfib.mpr ((mem_infSet _ (radRel_nz P) _ t ht).mpr (heq ▸ leastRadR_spec P a _ (hne _ hdA))),
      ⟨_, hdA, hcomp.symm⟩, fun k => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [sortCT, Fin.snoc_last]; exact ht.1
    · simp only [sortCT, Fin.snoc_castSucc]; exact d.property

theorem vfGammaGraph_leastRadR {m : ℕ} (P : PairRel S (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) (hne : ∀ d ∈ A, ∃ γ, ConstRR P (fibrePt a d) γ) :
    DiamondIntegral.Section2.vfGammaGraph A (leastRadR P a) =
      (fun z => z ∘ sumTwo.symm) ⁻¹' leastRadGraphR P a A := by
  ext z
  simp only [Set.mem_preimage, comp_sumTwo_symm]
  constructor
  · rintro ⟨ht, x, hxA, hx, hv⟩
    have hx0 : z (.inl 0) = (x 0).val := (congrFun hx 0).symm
    have hxe : x = fun _ => x 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    rw [hx0]
    refine (mem_leastRadGraphR P a A hne (x 0) _).mpr ⟨ht, hxe ▸ hxA, ?_⟩
    rw [← codeValue_eq_cval, hv, ← hxe]
  · intro hw
    have h0 : sortEval SortTag.vf (z (.inl 0)) := by simpa [sortCT] using hw.2.2 (Fin.castSucc 0)
    have hvf : iVF (z (.inl 0)) := h0
    let d : VFType (M := M) := ⟨z (.inl 0), hvf⟩
    obtain ⟨ht, hdA, heq⟩ := (mem_leastRadGraphR P a A hne d _).mp hw
    refine ⟨ht, fun _ => d, hdA, funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl, ?_⟩
    rw [codeValue_eq_cval _ ht, heq]


/-- The graph of the least radius is definable over any base containing `S` and `a` over which `A` is
definable. -/
theorem leastRadGraphR_definable' {m : ℕ} (P : PairRel S (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) (B : Base (M := M)) (hB1 : S.base.real ∪ Set.range (vfValues a) ⊆ B.real)
    (hB2 : S.base.gamma ⊆ B.gamma) (hA : DefinableOverBase B (fun _ => .vf) (vfValues '' A)) :
    DefinableOverBase B (sortCT 0) (leastRadGraphR P a A) := by
  have hY : DefinableOverBase S.base (@Fin.append (m+1) (0+1+1) SortTag (fun _ => SortTag.vf) (sortCT 0))
      (infSet (radRel P)) := by
    rw [sortCT_succ_append]; exact infSet_definable S (radRel P) (radRel_definable P)
  have hf := (fibreAt_definable hY (vfValues a) (fun i => (a i).property)).mono (C := B) hB1 hB2
  exact hf.inter (hA.preimage_real (sortCT 0) (fun _ : Fin 1 => (Fin.castSucc (0 : Fin 1) : Fin (0+1+1))))

/-! ### The closed ball `𝔠(0, vrv s)` for a code `s` -/

/-- The pairs `(t, x)` with `t ≤ rv(x)`, i.e. `vrv t ≤ v(x)`. -/
def geCodeRaw : Set (Fin (1 + 1) → M) :=
  {w | ![w (Fin.castAdd 1 0), rvCode (w (Fin.natAdd 1 0))] ∈
      {z : Fin 2 → M | (∀ i, iRV (z i)) ∧ iLe (z 0) (z 1)} ∧
    w ∈ sortedUniverse (Fin.append (fun _ : Fin 1 => SortTag.rv) (fun _ : Fin 1 => SortTag.vf))}

theorem geCodeRaw_definable : DefinableOverBase S.base
    (Fin.append (fun _ : Fin 1 => SortTag.rv) (fun _ : Fin 1 => SortTag.vf)) (geCodeRaw (M := M)) :=
  DefinableOverBase.preimage_real_map (lePair_definable S.base) _
    (fun w => ![w (Fin.castAdd 1 0), rvCode (w (Fin.natAdd 1 0))])
    (fun j => by
      fin_cases j
      · exact rawProj S.base.real _
      · exact rvCode_definable S.base.real _)

/-- `𝔠(0, vrv s) = {x : vrv s ≤ v(x)}`. -/
def ballCode (s : M) (hs : NonzeroRV s) : Set (Fin 1 → VFType (M := M)) :=
  {x | (cval s hs).val ≤ vval (x 0)}

theorem ballCode_raw_definable (s : M) (hs : NonzeroRV s) :
    DefinableOverBase ⟨S.base.real ∪ Set.range ![s], S.base.gamma⟩ (fun _ => .vf) (vfValues '' ballCode s hs) := by
  have h := fibreAt_definable (geCodeRaw_definable (S := S)) ![s] (fun i => by fin_cases i; exact hs.1)
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    show Fin.append ![s] (vfValues x) ∈ geCodeRaw
    refine ⟨⟨fun i => ?_, ?_⟩, fun k => ?_⟩
    · fin_cases i
      · exact hs.1
      · show iRV (rvCode (Fin.append ![s] (vfValues x) (Fin.natAdd 1 0)))
        rw [Fin.append_right, show vfValues x 0 = (x 0).val from rfl, rvCode_eq _ (x 0).property]
        exact (CanonicalRV.encodedRv (x 0)).property
    · show iLe (Fin.append ![s] (vfValues x) (Fin.castAdd 1 0)) (rvCode (Fin.append ![s] (vfValues x) (Fin.natAdd 1 0)))
      rw [Fin.append_left, Fin.append_right, show vfValues x 0 = (x 0).val from rfl, rvCode_eq _ (x 0).property]
      have := (not_congr (vval_lt_iff_not_iLe s hs (x 0))).mp (not_lt.mpr hx)
      exact not_not.mp this
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [Fin.append_left]; fin_cases i; exact hs.1
      · simp only [Fin.append_right]; exact (x i).property
  · intro hw
    obtain ⟨⟨-, hle⟩, hsort⟩ := hw
    have hv : iVF (w 0) := by
      have h0 := hsort (Fin.natAdd 1 0)
      rw [Fin.append_right, Fin.append_right] at h0
      exact h0
    let x : Fin 1 → VFType (M := M) := fun _ => ⟨w 0, hv⟩
    refine ⟨x, ?_, funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl⟩
    change iLe (Fin.append ![s] w (Fin.castAdd 1 0)) (rvCode (Fin.append ![s] w (Fin.natAdd 1 0))) at hle
    rw [Fin.append_left, Fin.append_right, rvCode_eq _ hv] at hle
    show (cval s hs).val ≤ vval (x 0)
    exact not_lt.mp ((not_congr (vval_lt_iff_not_iLe s hs (x 0))).mpr (not_not.mpr hle))

/-! ### The theorem -/

/-- **A uniform radius for a definable relation**: if for every `d` the relation `R` holds on some polydisc
around `(a, d)`, then there is one `β` such that `R` relates `(x, d)` and `(x', d)` for all `x, x' ∈ 𝔬(a, β)`
and all `d` with `v(d) ≥ vrv s` (Lemma 7.5). -/
theorem uniform_rel {m : ℕ} (P : PairRel S (m+1)) (a : Fin (m+1) → VFType (M := M)) (s : M) (hs : NonzeroRV s)
    (hne : ∀ d : Fin 1 → VFType (M := M), ∃ γ, ConstRR P (fibrePt a d) γ) :
    ∃ β : Values.Gamma (M := M), ∀ x ∈ Disc a β (vfUniv m), ∀ x' ∈ Disc a β (vfUniv m),
      ∀ d : VFType (M := M), (cval s hs).val ≤ vval d → P.rel (Fin.snoc x d) (Fin.snoc x' d) := by
  letI : Valued (VFType (M := M)) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  let A : Set (Fin 1 → VFType (M := M)) := ballCode s hs
  have hneA : ∀ d ∈ A, ∃ γ, ConstRR P (fibrePt a d) γ := fun d _ => hne d
  let B : Base (M := M) := ⟨(S.base.real ∪ Set.range ![s]) ∪ Set.range (vfValues a), S.base.gamma⟩
  have hAB : DefinableOverBase B (fun _ => .vf) (vfValues '' A) :=
    (ballCode_raw_definable s hs).mono Set.subset_union_left (subset_refl _)
  obtain ⟨T₁, hT₁⟩ := exists_raw_definable hAB
  obtain ⟨T₂, hT₂⟩ := exists_raw_definable (leastRadGraphR_definable' P a A B
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right)
    (subset_refl _) hAB)
  have hgraph : (T₁ ∪ T₂).Definable LRV (DiamondIntegral.Section2.vfGammaGraph A (leastRadR P a)) := by
    rw [vfGammaGraph_leastRadR P a A hneA]
    exact (hT₂.mono Set.subset_union_right).preimage_comp sumTwo.symm
  obtain ⟨-, β, hβ⟩ := DiamondIntegral.Section2.lemma_2_53_vf S.C.model00 S.hc S.C.uncountable S.C.saturated
    Values.presentation_compatible A (hT₁.mono Set.subset_union_left)
    (isClosed_closedBall Values.presentation_compatible (cval s hs))
    ⟨cval s hs, fun x hx i => by rw [Fin.fin_one_eq_zero i]; exact hx⟩
    (leastRadR P a) (openDiscPartition_leastRadR P a A hneA) hgraph
  refine ⟨β, fun x hx x' hx' d hd => ?_⟩
  let e : Fin 1 → VFType (M := M) := fun _ => d
  have heA : e ∈ A := hd
  have hc := constRR_of_inf P _ (leastRadR_spec P a e (hne e)) (hne e)
  have hle : leastRadR P a e ≤ β := hβ ⟨e, heA, rfl⟩
  have hdisc : ∀ y ∈ Disc a β (vfUniv m), Fin.snoc y d ∈ Disc (fibrePt a e) (leastRadR P a e) (vfUniv (m+1)) := by
    intro y hy
    refine ⟨fun i => ?_, vfValues_mem_vfUniv _⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [fibrePt, e, Fin.snoc_last, sub_self]; exact gamma_lt_vval_zero _
    · simp only [fibrePt, Fin.snoc_castSucc]
      exact lt_of_le_of_lt (show (leastRadR P a e).val ≤ β.val from hle) (hy.1 j)
  exact hc.1 _ (hdisc x hx) _ (hdisc x' hx')

end FourierSection4
