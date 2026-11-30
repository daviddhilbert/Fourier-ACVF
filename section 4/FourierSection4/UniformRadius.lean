import FourierSection4.GenericCodes
import FourierSection3.CharacterIntegralsG

/-!
# A uniform radius of code constancy at generic points (second part of Lemma B)

Let `P` be a representative on `VF^{m+1} × VF` whose codes are constant on the cosets of `𝔐` in the
last coordinate, and let `a ∈ VF^{m+1}` be algebraically independent over the VF points of the base.
By `codesEq_near_generic`, the codes of `P` are constant on a polydisc around `(a, d)` for every `d`.
This file makes the radius uniform in `d` on a closed ball `𝔠(0, δ)`, `δ ∈ Γ(S)`.

* `radCodes S P`: the pairs `(c, t)` (`c ∈ VF^{m+2}`, `t` an `RV` code of a radius `≥ 0`) such that the
  codes of `P` agree at any two points of `𝔬(c, vrv t)`; definable over `S` (Section 3's `radSet`).
* For `c = (a, d)` the radii form a nonempty, upward closed, `S⟨c⟩`-definable set; by o-minimality of
  `Γ` (`gamma_canonical_endpoint_exists`) it has an infimum, which is a radius (`constR_of_inf`).
* The least radius `p(d)` at `(a, d)` defines a partition of `𝔠(0, δ)` into open discs
  (`openDiscPartition_radius`), whose graph is definable (over real parameters: the base, `a`, and codes of
  the `Γ`-points of the base).
* **Lemma 7.5** (Forey and Yin, *Bounded integral and motivic Milnor fiber*, Lemma 2.53:
  `DiamondIntegral.Section2.lemma_2_53_vf`, in `ACVF(0,0)`) bounds `p` on `𝔠(0, δ)`.
* `uniform_codes_generic`: **one radius `β` such that the codes of `P` at `(x, d)` and `(x', d)` agree
  for all `x, x' ∈ 𝔬(a, β)` and all `d ∈ 𝔠(0, δ)`.**
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

/-! ### Pairs of points with equal codes -/

variable (S) in
/-- The pairs `(x, y)` at which every term of the list has the same code. -/
def codesEqSet {n : ℕ} : List (S.AnyRep n) → Set (Fin ((n+1)+(n+1)) → M)
  | [] => sortedUniverse (fun _ => .vf)
  | F :: L => codeEqSet S F.2 ∩ codesEqSet L

theorem codesEqSet_definable {n : ℕ} : ∀ L : List (S.AnyRep n),
    DefinableOverBase S.base (fun _ => .vf) (codesEqSet S L)
  | [] => real_definableOverBase S.base _ _ (sortedUniverse_definable S.base.real _)
  | F :: L => (codeEqSet_definable S F.2).inter (codesEqSet_definable L)

theorem mem_codesEqSet {n : ℕ} (x y : Fin (n+1) → VFType (M := M)) : ∀ L : List (S.AnyRep n),
    Fin.append (vfValues x) (vfValues y) ∈ codesEqSet S L ↔ ∀ F ∈ L, code S F.2 x = code S F.2 y
  | [] => by
    refine iff_of_true (fun k => ?_) (fun _ h => absurd h List.not_mem_nil)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]; exact (x i).property
    · simp only [Fin.append_right]; exact (y j).property
  | F :: L => by
    rw [List.forall_mem_cons, ← mem_codesEqSet x y L, ← mem_codeEqSet S F.2 x y]
    rfl

/-- `(x, x', d, e) ↦ (x, x')`. -/
def codePairIdx (m : ℕ) : Fin ((m+1)+(m+1)) → Fin (pairDim m + 1) :=
  Fin.append (fun i => iX i) (fun i => iX' i)

variable (S) in
/-- The tuples `(x, x', d, e)` such that the codes of `P` at `x` and `x'` coincide. -/
def codePairs {m : ℕ} (P : S.FRep m) : Set (Fin (pairDim m + 1) → M) :=
  {z | z ∘ codePairIdx m ∈ codesEqSet S (P.pos ++ P.neg) ∧ z ∈ sortedUniverse (fun _ => .vf)}

theorem codePairs_definable {m : ℕ} (P : S.FRep m) :
    DefinableOverBase S.base (fun _ => .vf) (codePairs S P) :=
  (codesEqSet_definable _).preimage_real _ (codePairIdx m)

theorem mem_codePairs {m : ℕ} (P : S.FRep m) (z : Fin (pairDim m + 1) → VFType (M := M)) :
    vfValues z ∈ codePairs S P ↔ CodesEq S P (pX z) (pX' z) := by
  have he : vfValues z ∘ codePairIdx m = Fin.append (vfValues (pX z)) (vfValues (pX' z)) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Function.comp_apply, codePairIdx, Fin.append_left]; rfl
    · simp only [Function.comp_apply, codePairIdx, Fin.append_right]; rfl
  show (vfValues z ∘ codePairIdx m ∈ _ ∧ _) ↔ _
  rw [he, mem_codesEqSet]
  exact ⟨fun h => h.1, fun h => ⟨h, fun k => (z k).property⟩⟩

/-! ### Radii of code constancy -/

variable (S) in
/-- **Constancy of the codes on a disc**: the codes of `P` agree at any two points of `𝔬(c, γ)`, and
`γ ≥ 0`. -/
def ConstR {m : ℕ} (P : S.FRep m) (c : Fin (m+1) → VFType (M := M)) (γ : Values.Gamma (M := M)) : Prop :=
  (∀ x ∈ Disc c γ (vfUniv m), ∀ x' ∈ Disc c γ (vfUniv m), CodesEq S P x x') ∧ 1 ≤ γ

theorem ConstR.mono {m : ℕ} {P : S.FRep m} {c : Fin (m+1) → VFType (M := M)} {γ γ' : Values.Gamma (M := M)}
    (h : ConstR S P c γ) (hle : γ ≤ γ') : ConstR S P c γ' :=
  ⟨fun x hx x' hx' => h.1 x (Disc.anti hle hx) x' (Disc.anti hle hx'), h.2.trans hle⟩

variable (S) in
/-- The pairs `(c, t)` such that the codes of `P` are constant on `𝔬(c, vrv t)`, `vrv t ≥ 0`. -/
def radCodes {m : ℕ} (P : S.FRep m) : Set (Fin (m+1+1) → M) :=
  radSet (vfUniv m) (codePairs S P) ∩
    {u | u ∘ (fun _ : Fin 1 => Fin.last (m+1)) ∈ {z | z 0 ∈ geOneCodes} ∧ u ∈ sortedUniverse (sortCT m)}

theorem radCodes_definable {m : ℕ} (P : S.FRep m) : DefinableOverBase S.base (sortCT m) (radCodes S P) :=
  (radSet_definable S (vfUniv m) (vfUniv_definable m) _ (codePairs_definable P)).inter
    ((geOneCodes_definable S).preimage_real (sortCT m) (fun _ : Fin 1 => Fin.last (m+1)))

theorem radCodes_nz {m : ℕ} (P : S.FRep m) : ∀ u ∈ radCodes S P, NonzeroRV (u (Fin.last _)) :=
  fun _ hu => hu.1.2.1

theorem zero_mem_OOset : (0 : VFType (M := M)) ∈ OOset := by
  rw [mem_OOset_iff]; exact le_vval_zero _

theorem mem_radCodes {m : ℕ} (P : S.FRep m) (c : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t) :
    Fin.snoc (vfValues c) t ∈ radCodes S P ↔ ConstR S P c (cval t ht) := by
  rw [ConstR, ← mem_geOneCodes t ht]
  constructor
  · rintro ⟨hr, h2, -⟩
    refine ⟨fun x hx x' hx' => ?_, ?_⟩
    · have := (mem_radSet _ _ c t ht).mp hr (pmk x x' 0 0) (by rwa [pX_pmk]) (by rwa [pX'_pmk])
        (by rw [pE_pmk]; exact zero_mem_OOset)
      rw [mem_codePairs, pX_pmk, pX'_pmk] at this
      exact this
    · have h2' : (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) (Fin.last (m+1)) ∈ geOneCodes := h2
      rwa [Fin.snoc_last] at h2'
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_radSet _ _ c t ht).mpr fun z hz hz' _ => (mem_codePairs P z).mpr (h1 _ hz _ hz'), ?_, ?_⟩
    · show (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) (Fin.last (m+1)) ∈ geOneCodes
      rw [Fin.snoc_last]; exact h2
    · intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [sortCT, Fin.snoc_last]; exact ht.1
      · simp only [sortCT, Fin.snoc_castSucc]; exact (c i).property

theorem mem_radiiAt_radCodes {m : ℕ} (P : S.FRep m) (c : Fin (m+1) → VFType (M := M)) (γ : Values.Gamma (M := M)) :
    γ ∈ radiiAt (radCodes S P) c ↔ ConstR S P c γ := by
  constructor
  · rintro ⟨t, ht, rfl, h⟩
    exact (mem_radCodes P c t ht).mp h
  · intro h
    obtain ⟨t, ht, rfl⟩ := exists_cval γ
    exact ⟨t, ht, rfl, (mem_radCodes P c t ht).mpr h⟩

/-- The radii at `c` are definable over `S⟨c⟩`. -/
theorem radiiAt_radCodes_definable {m : ℕ} (P : S.FRep m) (c : Fin (m+1) → VFType (M := M)) :
    GammaDefinableOverBase (S.extendVF c).base (radiiAt (radCodes S P) c) := by
  change DefinableOverBase (S.extendVF c).base (fun _ : Fin 1 => SortTag.rv)
    {z | z 0 ∈ Values.gammaPullback (radiiAt (radCodes S P) c)}
  have hR' : DefinableOverBase S.base
      (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 1 => SortTag.rv)) (radCodes S P) := by
    rw [sortCT_eq_append]; exact radCodes_definable P
  convert fibreAt_definable_extend S hR' c using 1
  ext z
  show z 0 ∈ Values.gammaPullback (radiiAt (radCodes S P) c) ↔ Fin.append (vfValues c) z ∈ radCodes S P
  rw [append_one_eq_snoc]
  constructor
  · rintro ⟨hRV, h0, t', ht', hv, ht'R⟩
    have hz0 : NonzeroRV (z 0) := ⟨hRV, h0⟩
    have hv' : cval t' ht' = cval (z 0) hz0 := hv
    rw [mem_radCodes P c t' ht'] at ht'R
    rw [mem_radCodes P c (z 0) hz0, ← hv']
    exact ht'R
  · intro hzR
    have hz0 : NonzeroRV (z 0) := by
      have := radCodes_nz P _ hzR; simpa only [Fin.snoc_last] using this
    exact ⟨hz0.1, hz0.2, z 0, hz0, rfl, hzR⟩

/-- **The radii of code constancy at `c` have an infimum.** -/
theorem exists_inf_radCodes {m : ℕ} (P : S.FRep m) (c : Fin (m+1) → VFType (M := M))
    (hne : ∃ γ, ConstR S P c γ) : ∃ γ₀, FiniteThresholds.IsInfimum (radiiAt (radCodes S P) c) γ₀ := by
  have hge : ∀ γ ∈ radiiAt (radCodes S P) c, 1 ≤ γ := fun γ hγ => ((mem_radiiAt_radCodes P c γ).mp hγ).2
  obtain ⟨γ, hγ⟩ := hne
  obtain ⟨δ, hδ⟩ := exists_lt (1 : Values.Gamma (M := M))
  have hδn : δ ∉ radiiAt (radCodes S P) c := fun h => absurd (hge δ h) (not_le.mpr hδ)
  obtain ⟨c₀, hc₀⟩ := gamma_canonical_endpoint_exists S.C.model00 (S.extendVF c).base _
    (radiiAt_radCodes_definable P c) ⟨γ, (mem_radiiAt_radCodes P c γ).mpr hγ⟩ ⟨δ, hδn⟩
  rcases hc₀ with ⟨_, h⟩ | ⟨hnb, _⟩
  · exact ⟨c₀, h⟩
  · exact absurd ⟨1, hge⟩ hnb

/-- **The infimum of the radii is a radius.** -/
theorem constR_of_inf {m : ℕ} (P : S.FRep m) (c : Fin (m+1) → VFType (M := M)) {γ₀ : Values.Gamma (M := M)}
    (hinf : FiniteThresholds.IsInfimum (radiiAt (radCodes S P) c) γ₀) (hne : ∃ γ, ConstR S P c γ) :
    ConstR S P c γ₀ := by
  have hge : ∀ γ ∈ radiiAt (radCodes S P) c, 1 ≤ γ := fun γ hγ => ((mem_radiiAt_radCodes P c γ).mp hγ).2
  refine ⟨fun x hx x' hx' => ?_, hinf.2 1 hge⟩
  let v : Fin (m+1) → Values.GammaTop (M := M) := fun i => min (vval (x i - c i)) (vval (x' i - c i))
  let vmin := Finset.univ.inf' Finset.univ_nonempty v
  have hvmin : ∀ i, vmin ≤ vval (x i - c i) ∧ vmin ≤ vval (x' i - c i) := fun i =>
    ⟨(Finset.inf'_le v (Finset.mem_univ i)).trans (min_le_left _ _),
      (Finset.inf'_le v (Finset.mem_univ i)).trans (min_le_right _ _)⟩
  have hlt : γ₀.val < vmin := (Finset.lt_inf'_iff _).mpr fun i _ => lt_min (hx.1 i) (hx'.1 i)
  obtain ⟨ρ, hρR, hρv⟩ : ∃ ρ ∈ radiiAt (radCodes S P) c, ρ.val < vmin := by
    by_cases hinfty : vmin = Values.infinity
    · obtain ⟨ρ, hρ⟩ := hne
      exact ⟨ρ, (mem_radiiAt_radCodes P c ρ).mpr hρ, by rw [hinfty]; exact gamma_val_lt_infinity ρ⟩
    · let δ : Values.Gamma (M := M) := ⟨vmin, hinfty⟩
      have hδ : γ₀ < δ := hlt
      by_contra hno
      push Not at hno
      have hlb : ∀ γ ∈ radiiAt (radCodes S P) c, δ ≤ γ := fun γ hγ => hno γ hγ
      exact absurd (hinf.2 δ hlb) (not_le.mpr hδ)
  have hρ := (mem_radiiAt_radCodes P c ρ).mp hρR
  exact hρ.1 x ⟨fun i => lt_of_lt_of_le hρv (hvmin i).1, hx.2⟩ x' ⟨fun i => lt_of_lt_of_le hρv (hvmin i).2, hx'.2⟩

/-! ### Moving the centre inside a disc -/

theorem disc_eq_of_close {m : ℕ} {c c' : Fin (m+1) → VFType (M := M)} {γ : Values.Gamma (M := M)}
    (h : ∀ i, γ.val < vval (c' i - c i)) (A : Set (Fin (m+1) → M)) : Disc c γ A = Disc c' γ A := by
  ext x
  constructor
  · rintro ⟨hx, hA⟩
    refine ⟨fun i => ?_, hA⟩
    have he : x i - c' i = (x i - c i) - (c' i - c i) := by ring
    rw [he]; exact lt_vval_sub (hx i) (h i)
  · rintro ⟨hx, hA⟩
    refine ⟨fun i => ?_, hA⟩
    have he : x i - c i = (x i - c' i) + (c' i - c i) := by ring
    rw [he]; exact lt_vval_add (hx i) (h i)

theorem constR_iff_of_close {m : ℕ} {P : S.FRep m} {c c' : Fin (m+1) → VFType (M := M)} {γ : Values.Gamma (M := M)}
    (h : ∀ i, γ.val < vval (c' i - c i)) : ConstR S P c γ ↔ ConstR S P c' γ := by
  rw [ConstR, ConstR, disc_eq_of_close h]

/-! ### The least radius along the fibre over `a` -/

/-- `(a, d)` for `d ∈ VF¹`. -/
abbrev fibrePt {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (d : Fin 1 → VFType (M := M)) :
    Fin (m+1+1) → VFType (M := M) :=
  Fin.snoc a (d 0)

variable (S) in
/-- The least radius of code constancy at `(a, d)` (`1` where the radii have no infimum). -/
def leastRad {m : ℕ} (P : S.FRep (m+1)) (a : Fin (m+1) → VFType (M := M)) (d : Fin 1 → VFType (M := M)) :
    Values.Gamma (M := M) :=
  if h : ∃ γ₀, FiniteThresholds.IsInfimum (radiiAt (radCodes S P) (fibrePt a d)) γ₀ then h.choose else 1

theorem leastRad_spec {m : ℕ} (P : S.FRep (m+1)) (a : Fin (m+1) → VFType (M := M)) (d : Fin 1 → VFType (M := M))
    (hne : ∃ γ, ConstR S P (fibrePt a d) γ) :
    FiniteThresholds.IsInfimum (radiiAt (radCodes S P) (fibrePt a d)) (leastRad S P a d) := by
  have h := exists_inf_radCodes P _ hne
  simp only [leastRad, dite_eq_left h]
  exact h.choose_spec

theorem gamma_lt_vval_zero (γ : Values.Gamma (M := M)) : γ.val < vval (0 : VFType (M := M)) := by
  rw [vval_zero, ← Values.infinity_eq_zero]; exact gamma_val_lt_infinity γ

theorem fibrePt_close {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (d d' : Fin 1 → VFType (M := M))
    (γ : Values.Gamma (M := M)) (h : γ.val < vval (d' 0 - d 0)) :
    ∀ i, γ.val < vval (fibrePt a d' i - fibrePt a d i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [fibrePt, Fin.snoc_last]; exact h
  · simp only [fibrePt, Fin.snoc_castSucc, sub_self]; exact gamma_lt_vval_zero γ

/-- **The least radii form a partition into open discs.** -/
theorem openDiscPartition_leastRad {m : ℕ} (P : S.FRep (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) (hne : ∀ d ∈ A, ∃ γ, ConstR S P (fibrePt a d) γ) :
    DiamondIntegral.Section2.IsOpenDiscPartition A (leastRad S P a) := by
  intro d hd d' hd' hdd'
  have hi := leastRad_spec P a d (hne d hd)
  have hi' := leastRad_spec P a d' (hne d' hd')
  have hc := constR_of_inf P _ hi (hne d hd)
  have hc' := constR_of_inf P _ hi' (hne d' hd')
  have h0 : (leastRad S P a d).val < vval (d' 0 - d 0) := hdd' 0
  have h1 : leastRad S P a d' ≤ leastRad S P a d :=
    hi'.1 _ ((mem_radiiAt_radCodes P _ _).mpr ((constR_iff_of_close (fibrePt_close a d d' _ h0)).mp hc))
  have h0' : (leastRad S P a d').val < vval (d 0 - d' 0) := by
    rw [FourierSection3.vval_sub_comm]; exact lt_of_le_of_lt (show (leastRad S P a d').val ≤ (leastRad S P a d).val from h1) h0
  have h2 : leastRad S P a d ≤ leastRad S P a d' :=
    hi.1 _ ((mem_radiiAt_radCodes P _ _).mpr ((constR_iff_of_close (fibrePt_close a d' d _ h0')).mp hc'))
  exact le_antisymm h1 h2

/-! ### Definability -/

/-- A definable set of VF points, as raw tuples. -/
theorem vfSet_raw_definable {n : ℕ} (D : VFSet S n) :
    DefinableOverBase S.base (fun _ => .vf) (vfValues '' D.carrier) := by
  have hcode : ∀ p : SpecialTransformations.Section5.Point (M := M) (n+1) 0,
      SpecialTransformations.Section5.gammaPointCode p = vfValues p.1 := by
    intro p; funext i
    show Fin.append (fun i => (SpecialTransformations.Section5.vfAt p i).val) (fun i => (p.2 i).val)
      (Fin.castAdd 0 i) = _
    rw [Fin.append_left]; rfl
  have hsort : SpecialTransformations.Section5.gammaPointSort (n+1) 0 = fun _ => SortTag.vf := by
    funext i
    show Fin.append (fun _ => SortTag.vf) (fun _ => SortTag.rv) (Fin.castAdd 0 i) = _
    rw [Fin.append_left]
  have h : DefinableOverBase S.base (SpecialTransformations.Section5.gammaPointSort (n+1) 0)
      (SpecialTransformations.Section5.gammaPointCode '' {p | p.1 ∈ D.carrier}) := D.gamma
  rw [hsort] at h
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, Fin.elim0), hx, hcode _⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, hp, (hcode p).symm⟩

/-- A set definable over a base is definable over real parameters. -/
theorem exists_raw_definable {B : Base (M := M)} {n : ℕ} {sn : Fin n → SortTag} {X : Set (Fin n → M)}
    (h : DefinableOverBase B sn X) : ∃ T : Set M, T.Definable LRV X := by
  obtain ⟨_, _, h'⟩ := h.specialize
  exact ⟨_, h'.raw_definable⟩

omit [M ⊨ Axioms.ACVF] in
theorem fibre_append_eq {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)) (t : M) :
    (@Fin.append (m+1) (0+1+1) M (vfValues a) (Fin.snoc (fun _ : Fin 1 => d.val) t)) =
      (Fin.snoc (vfValues (fibrePt a (fun _ => d))) t : Fin (m+1+1+1) → M) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Fin.snoc_last]
    have : (Fin.last (m+1+1) : Fin (m+1+1+1)) = Fin.natAdd (m+1) (Fin.last (0+1)) := Fin.ext (by simp)
    rw [this, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have : ((Fin.last (m+1)).castSucc : Fin (m+1+1+1)) = Fin.natAdd (m+1) (Fin.castSucc (0 : Fin 1)) :=
        Fin.ext (by simp)
      rw [this, Fin.append_right, Fin.snoc_castSucc]
      simp [fibrePt, vfValues]
    · have : (i.castSucc.castSucc : Fin (m+1+1+1)) = Fin.castAdd (0+1+1) i := Fin.ext (by simp)
      rw [this, Fin.append_left]
      simp [fibrePt, vfValues]

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem sortCT_succ_append (m : ℕ) :
    (@Fin.append (m+1) (0+1+1) SortTag (fun _ => SortTag.vf) (sortCT 0)) = (sortCT (m+1) : Fin (m+1+1+1) → SortTag) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [show (sortCT (m+1) : Fin (m+1+1+1) → SortTag) (Fin.last _) = SortTag.rv from Fin.snoc_last _ _]
    have : (Fin.last (m+1+1) : Fin (m+1+1+1)) = Fin.natAdd (m+1) (Fin.last (0+1)) := Fin.ext (by simp)
    rw [this, Fin.append_right]
    exact Fin.snoc_last _ _
  · rw [show (sortCT (m+1) : Fin (m+1+1+1) → SortTag) j.castSucc = SortTag.vf from Fin.snoc_castSucc _ _ _]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have : ((Fin.last (m+1)).castSucc : Fin (m+1+1+1)) = Fin.natAdd (m+1) (Fin.castSucc (0 : Fin 1)) :=
        Fin.ext (by simp)
      rw [this, Fin.append_right]
      exact Fin.snoc_castSucc _ _ _
    · have : (i.castSucc.castSucc : Fin (m+1+1+1)) = Fin.castAdd (0+1+1) i := Fin.ext (by simp)
      rw [this, Fin.append_left]

variable (S) in
/-- The graph of `leastRad` on `A`, as raw pairs `(d, t)`. -/
def leastRadGraph {m : ℕ} (P : S.FRep (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) : Set (Fin (0+1+1) → M) :=
  fibreAt (p := m+1) (q := 0+1+1) (infSet (radCodes S P)) (vfValues a) ∩
    {w | w ∘ (fun _ : Fin 1 => (Fin.castSucc (0 : Fin 1) : Fin (0+1+1))) ∈ vfValues '' A ∧
      w ∈ sortedUniverse (sortCT 0)}

theorem leastRadGraph_definable {m : ℕ} (P : S.FRep (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) (hA : DefinableOverBase S.base (fun _ => .vf) (vfValues '' A)) :
    DefinableOverBase ⟨S.base.real ∪ Set.range (vfValues a), S.base.gamma⟩ (sortCT 0) (leastRadGraph S P a A) := by
  have hY : DefinableOverBase S.base (@Fin.append (m+1) (0+1+1) SortTag (fun _ => SortTag.vf) (sortCT 0))
      (infSet (radCodes S P)) := by
    rw [sortCT_succ_append]; exact infSet_definable S (radCodes S P) (radCodes_definable P)
  have hf := fibreAt_definable hY (vfValues a) (fun i => (a i).property)
  have hA' := (hA.mono (C := ⟨S.base.real ∪ Set.range (vfValues a), S.base.gamma⟩) Set.subset_union_left
    (subset_refl _)).preimage_real (sortCT 0) (fun _ : Fin 1 => (Fin.castSucc (0 : Fin 1) : Fin (0+1+1)))
  exact hf.inter hA'

theorem mem_leastRadGraph {m : ℕ} (P : S.FRep (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) (hne : ∀ d ∈ A, ∃ γ, ConstR S P (fibrePt a d) γ)
    (d : VFType (M := M)) (t : M) :
    (Fin.snoc (fun _ : Fin 1 => d.val) t : Fin (0+1+1) → M) ∈ leastRadGraph S P a A ↔
      ∃ ht : NonzeroRV t, (fun _ => d) ∈ A ∧ cval t ht = leastRad S P a (fun _ => d) := by
  have hfib : (Fin.snoc (fun _ : Fin 1 => d.val) t : Fin (0+1+1) → M) ∈
      fibreAt (p := m+1) (q := 0+1+1) (infSet (radCodes S P)) (vfValues a) ↔
      (Fin.snoc (vfValues (fibrePt a (fun _ => d))) t : Fin (m+1+1+1) → M) ∈ infSet (radCodes S P) := by
    show (@Fin.append (m+1) (0+1+1) M (vfValues a) _ ∈ infSet (radCodes S P)) ↔ _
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
    refine ⟨ht, hxA, FiniteThresholds.infimum_unique ((mem_infSet _ (radCodes_nz P) _ t ht).mp hf)
      (leastRad_spec P a _ (hne _ hxA))⟩
  · rintro ⟨ht, hdA, heq⟩
    refine ⟨hfib.mpr ((mem_infSet _ (radCodes_nz P) _ t ht).mpr (heq ▸ leastRad_spec P a _ (hne _ hdA))),
      ⟨_, hdA, hcomp.symm⟩, fun k => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [sortCT, Fin.snoc_last]; exact ht.1
    · simp only [sortCT, Fin.snoc_castSucc]; exact d.property

theorem codeValue_eq_cval (t : M) (ht : NonzeroRV t) : codeValue t = cval t ht := by
  simp only [codeValue, dite_eq_left ht]; rfl

/-- The identification `Fin 1 ⊕ Fin 1 ≃ Fin 2` used for graphs. -/
def sumTwo : Fin 1 ⊕ Fin 1 ≃ Fin (0+1+1) := finSumFinEquiv

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_sumTwo_symm {α : Type} (z : Fin 1 ⊕ Fin 1 → α) :
    z ∘ sumTwo.symm = (Fin.snoc (fun _ : Fin 1 => z (.inl 0)) (z (.inr 0)) : Fin (0+1+1) → α) := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc, Fin.fin_one_eq_zero i]; rfl

theorem vfGammaGraph_leastRad {m : ℕ} (P : S.FRep (m+1)) (a : Fin (m+1) → VFType (M := M))
    (A : Set (Fin 1 → VFType (M := M))) (hne : ∀ d ∈ A, ∃ γ, ConstR S P (fibrePt a d) γ) :
    DiamondIntegral.Section2.vfGammaGraph A (leastRad S P a) =
      (fun z => z ∘ sumTwo.symm) ⁻¹' leastRadGraph S P a A := by
  ext z
  simp only [Set.mem_preimage, comp_sumTwo_symm]
  constructor
  · rintro ⟨ht, x, hxA, hx, hv⟩
    have hx0 : z (.inl 0) = (x 0).val := (congrFun hx 0).symm
    have hxe : x = fun _ => x 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    rw [hx0]
    refine (mem_leastRadGraph P a A hne (x 0) _).mpr ⟨ht, hxe ▸ hxA, ?_⟩
    rw [← codeValue_eq_cval, hv, ← hxe]
  · intro hw
    have h0 : sortEval SortTag.vf (z (.inl 0)) := by simpa [sortCT] using hw.2.2 (Fin.castSucc 0)
    have hvf : iVF (z (.inl 0)) := h0
    let d : VFType (M := M) := ⟨z (.inl 0), hvf⟩
    obtain ⟨ht, hdA, heq⟩ := (mem_leastRadGraph P a A hne d _).mp hw
    refine ⟨ht, fun _ => d, hdA, funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl, ?_⟩
    rw [codeValue_eq_cval _ ht, heq]

/-! ### The closed ball `𝔠(0, δ)` -/

theorem mem_closedVF (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (x : Fin 1 → VFType (M := M)) :
    x ∈ (closedVF S δ hδ).carrier ↔ δ.val ≤ vval (x 0) := by
  show (δ.val < vval (x 0) ∨ vval (x 0) = δ.val) ↔ _
  rw [le_iff_lt_or_eq, eq_comm]

/-- **`𝔠(0, δ)` is closed** in the valuation topology. -/
theorem isClosed_closedBall {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VFType (M := M)) G]
    (hv : ∀ x y : VFType (M := M), VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) (δ : Values.Gamma (M := M)) :
    IsClosed {x : Fin 1 → VFType (M := M) | δ.val ≤ vval (x 0)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  refine Filter.mem_of_superset (DiamondIntegral.Section2.vfBall_mem_nhds hv y δ) (fun z hz hzA => hy ?_)
  have he : y 0 = z 0 - (z 0 - y 0) := by ring
  show δ.val ≤ vval (y 0)
  rw [he]
  exact le_vval_sub hzA (le_of_lt (hz 0))

/-! ### The theorem -/

variable (S) in
/-- **A uniform radius of code constancy at a generic point** (Lemma B for codes). Let `P` be a
representative whose codes are constant on the cosets of `𝔐` in the last coordinate, `δ ∈ Γ(S)`, and
`a ∈ VF^{m+1}` algebraically independent over the VF points of the base. There is `β ∈ Γ` such that the
codes of `P` at `(x, d)` and `(x', d)` agree for all `x, x' ∈ 𝔬(a, β)` and all `d` with `v(d) ≥ δ`. -/
theorem uniform_codes_generic {m : ℕ} (P : S.FRep (m+1))
    (hP : ∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
      CodesEq S P (Fin.snoc a d) (Fin.snoc a d'))
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma)
    (a : Fin (m+1) → VFType (M := M)) (ha : AlgebraicIndependent (vfParameterField S.base.real) a) :
    ∃ β : Values.Gamma (M := M), ∀ x ∈ Disc a β (vfUniv m), ∀ x' ∈ Disc a β (vfUniv m),
      ∀ d : VFType (M := M), δ.val ≤ vval d → CodesEq S P (Fin.snoc x d) (Fin.snoc x' d) := by
  letI : Valued (VFType (M := M)) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  let A : Set (Fin 1 → VFType (M := M)) := (closedVF S δ hδ).carrier
  -- at every `(a, d)` the codes are locally constant
  have hne : ∀ d : Fin 1 → VFType (M := M), ∃ γ, ConstR S P (fibrePt a d) γ := by
    intro d
    obtain ⟨γ, hγ⟩ := codesEq_near_generic S P hP a ha (d 0)
    refine ⟨max γ 1, fun x hx x' hx' => ?_, le_max_right _ _⟩
    have hb : ∀ y ∈ Disc (fibrePt a d) (max γ 1) (vfUniv (m+1)), y ∈ vBall (fibrePt a d) γ :=
      fun y hy i => lt_of_le_of_lt (show γ.val ≤ (max γ 1).val from le_max_left _ _) (hy.1 i)
    exact (hγ x (hb x hx)).trans (hγ x' (hb x' hx')).symm
  have hneA : ∀ d ∈ A, ∃ γ, ConstR S P (fibrePt a d) γ := fun d _ => hne d
  -- definability over real parameters
  obtain ⟨T₁, hT₁⟩ := exists_raw_definable (vfSet_raw_definable (closedVF S δ hδ))
  obtain ⟨T₂, hT₂⟩ := exists_raw_definable (leastRadGraph_definable P a A (vfSet_raw_definable (closedVF S δ hδ)))
  have hgraph : (T₁ ∪ T₂).Definable LRV (DiamondIntegral.Section2.vfGammaGraph A (leastRad S P a)) := by
    rw [vfGammaGraph_leastRad P a A hneA]
    exact (hT₂.mono Set.subset_union_right).preimage_comp sumTwo.symm
  have hcl : IsClosed A := by
    have h := isClosed_closedBall Values.presentation_compatible δ
    convert h using 1
    ext x
    exact mem_closedVF δ hδ x
  -- Lemma 7.5
  obtain ⟨-, β, hβ⟩ := DiamondIntegral.Section2.lemma_2_53_vf S.C.model00 S.hc S.C.uncountable S.C.saturated
    Values.presentation_compatible A (hT₁.mono Set.subset_union_left) hcl
    ⟨δ, fun x hx i => by rw [Fin.fin_one_eq_zero i]; exact (mem_closedVF δ hδ x).mp hx⟩
    (leastRad S P a) (openDiscPartition_leastRad P a A hneA) hgraph
  refine ⟨β, fun x hx x' hx' d hd => ?_⟩
  let e : Fin 1 → VFType (M := M) := fun _ => d
  have heA : e ∈ A := (mem_closedVF δ hδ e).mpr hd
  have hc := constR_of_inf P _ (leastRad_spec P a e (hne e)) (hne e)
  have hle : leastRad S P a e ≤ β := hβ ⟨e, heA, rfl⟩
  have hdisc : ∀ y ∈ Disc a β (vfUniv m), Fin.snoc y d ∈ Disc (fibrePt a e) (leastRad S P a e) (vfUniv (m+1)) := by
    intro y hy
    refine ⟨fun i => ?_, vfValues_mem_vfUniv _⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [fibrePt, e, Fin.snoc_last, sub_self]; exact gamma_lt_vval_zero _
    · simp only [fibrePt, Fin.snoc_castSucc]
      exact lt_of_le_of_lt (show (leastRad S P a e).val ≤ β.val from hle) (hy.1 j)
  exact hc.1 _ (hdisc x hx) _ (hdisc x' hx')

end FourierSection4
