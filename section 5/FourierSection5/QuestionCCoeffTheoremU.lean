import FourierSection5.QuestionCCoeffUniform
import FourierSection5.QuestionCCoeffStrata
import FourierSection5.QuestionCTheoremUMain

/-! # Relative stabilization of uniform distributions -/

set_option autoImplicit false
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open scoped BigOperators

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private abbrev UBase (T : Setting M) : Set M := T.C.base
local notation "Pt" n => (Fin n → VF M)
local notation "Poly" n => MvPolynomial (Fin n) (VF M)
local notation "rv" => SpecialTransformations.Section5.rv
local notation "G" => ModelValueGroup M

private theorem coeff_radius_pullMap (S : Setting M) {m : ℕ}
    {V : Set (Fin m → VF M)} (e : V → {q : VF M // q ≠ 0})
    (he : (S.C.base : Set M).Definable LRV
      (Set.range fun a : V => Fin.snoc (vfValues a.val) (e a).val.val)) :
    (S.C.base : Set M).Definable LRV (vfValues '' Vᶜ) ∧
      ∃ r : Bounded.PullMap (S.C.base : Set M) m 1,
        (∀ a : V, r.θ a.val 0 = (e a).val) ∧
        ∀ a ∉ V, r.θ a 0 = 1 := by
  classical
  let H (z : Fin m → M) := ∃ a : V, vfValues a.val = z
  let F (z : Fin m → M) := if hz : H z then (e hz.choose).val.val else (1 : VF M).val
  have hF (a : V) : F (vfValues a.val) = (e a).val.val := by
    let ha : H (vfValues a.val) := ⟨a, rfl⟩
    have heq : ha.choose = a := Subtype.ext (vfValues_injective ha.choose_spec)
    simpa only [F, dite_eq_left ha] using
      congrArg (fun b : V => (e b).val.val) heq
  have hdom : (S.C.base : Set M).Definable LRV (Set.ofPred H) := by
    let f : Fin (m + 1) → Fin m ⊕ Fin 1 := Fin.snoc Sum.inl (Sum.inr 0)
    have h := (he.preimage_comp f).exists_of_finite
    convert h using 1
    ext z
    change H z ↔ ∃ t : Fin 1 → M,
      ∃ a : V, Fin.snoc (vfValues a.val) (e a).val.val = Sum.elim z t ∘ f
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun _ => (e a).val.val, a, funext fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [f]
        · simp [f]⟩
    · rintro ⟨t, a, ha⟩
      exact ⟨a, funext fun i => by simpa [f] using congrFun ha i.castSucc⟩
  have hdef : (S.C.base : Set M).DefinableFun LRV F := by
    let f : Fin (m + 1) → Option (Fin m) := Fin.snoc some none
    have hOne : (S.C.base : Set M).Definable LRV
        {z : Option (Fin m) → M | (1 : VF M).val = z none} :=
      (LRV.definableFun_const _ S.one_mem_base).ofPred_eq (Set.DefinableFun.proj LRV)
    change (S.C.base : Set M).Definable LRV F.tupleGraph
    convert (he.preimage_comp f).union ((hdom.compl.preimage_comp some).inter hOne) using 1
    ext z
    change F (z ∘ some) = z none ↔
      (∃ a : V, Fin.snoc (vfValues a.val) (e a).val.val = z ∘ f) ∨
        ¬ H (z ∘ some) ∧ (1 : VF M).val = z none
    constructor
    · intro hz
      by_cases hd : H (z ∘ some)
      · obtain ⟨a, ha⟩ := hd
        rw [← ha, hF a] at hz
        refine Or.inl ⟨a, funext fun i => ?_⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [f] using hz
        · simpa [f] using congrFun ha j
      · exact Or.inr ⟨hd, by simpa only [F, dite_eq_right hd] using hz⟩
    · rintro (⟨a, ha⟩ | ⟨hd, heq⟩)
      · have ha' : vfValues a.val = z ∘ some := funext fun j => by
          simpa [f] using congrFun ha j.castSucc
        rw [← ha', hF a]
        simpa [f] using congrFun ha (Fin.last m)
      · simpa only [F, dite_eq_right hd] using heq
  let r (a : Fin m → VF M) := if ha : a ∈ V then (e ⟨a, ha⟩).val else 1
  refine ⟨?_, ⟨fun a _ => r a, fun z _ => F z, fun _ => hdef, ?_⟩, ?_, ?_⟩
  · have h := (vf_univ_definable (n := m) (S.C.base : Set M)).sdiff hdom
    convert h using 1
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, Set.mem_univ _, rfl⟩, fun ⟨b, hb⟩ =>
        ha ((vfValues_injective hb) ▸ b.property)⟩
    · rintro ⟨⟨a, -, rfl⟩, ha⟩
      exact ⟨a, fun hv => ha ⟨⟨a, hv⟩, rfl⟩, rfl⟩
  · intro a
    funext i
    change F (vfValues a) = (r a).val
    by_cases ha : a ∈ V
    · simpa only [r, dite_eq_left ha] using hF ⟨a, ha⟩
    · have hna : ¬ H (vfValues a) := fun ⟨b, hb⟩ =>
        ha ((vfValues_injective hb) ▸ b.property)
      simp only [F, r, dite_eq_right ha, dite_eq_right hna]
  · intro a
    exact dite_eq_left a.property
  · intro a ha
    exact dite_eq_right ha

private theorem coeff_bound_radius (S : Setting M) {m : ℕ}
    (r : Bounded.PullMap (S.C.base : Set M) m 1) :
    ∃ ρ : Bounded.PullMap (S.C.base : Set M) m 1,
      ∀ w (hw : r.θ w 0 ≠ 0), ρ.θ w 0 ≠ 0 ∧
        vfValue (ρ.θ w 0) = (max (finiteValue (r.θ w 0) hw) 1).val := by
  classical
  let θ (w : Fin m → VF M) : VF M :=
    if vfValue (1 : VF M) ≤ vfValue (r.θ w 0) then r.θ w 0 else 1
  let code (w : Fin m → M) : M :=
    if iLe (iRv (1 : VF M).val) (iRv (r.codes w 0))
    then r.codes w 0 else (1 : VF M).val
  have hOne : (S.C.base : Set M).DefinableFun LRV (fun _ : Fin m → M => (1 : VF M).val) :=
    LRV.definableFun_const _ S.one_mem_base
  have hcode : (S.C.base : Set M).DefinableFun LRV code :=
    Set.DefinableFun.ite
      (rvCode_compare_definable (rv_scalarCode_definable hOne) (rv_scalarCode_definable (r.codes_def 0)))
      (r.codes_def 0) hOne
  refine ⟨⟨fun w _ => θ w, fun w _ => code w, fun _ => hcode, ?_⟩, ?_⟩
  · intro w
    funext i
    change code (vfValues w) = (θ w).val
    simp only [code, θ, r.codes_eq, vfValues, vle_iff,
      FourierSection4.Bdd.v_le_iff_iLe]
    split_ifs <;> rfl
  · intro w hw
    change θ w ≠ 0 ∧ vfValue (θ w) = (max (finiteValue (r.θ w 0) hw) 1).val
    have he : (1 : Gamma M) ≤ finiteValue (r.θ w 0) hw ↔
        vfValue (1 : VF M) ≤ vfValue (r.θ w 0) := by
      rw [vfValue_one']
      rfl
    by_cases h : (1 : Gamma M) ≤ finiteValue (r.θ w 0) hw
    · simp only [θ, ite_eq_left (he.mp h), max_eq_left h]
      exact ⟨hw, rfl⟩
    · simp only [θ, ite_eq_right (he.not.mp h), max_eq_right (le_of_not_ge h)]
      exact ⟨Bounded.one_ne_zero_vf, vfValue_one'⟩


private theorem coeff_overBase_prod (S : Setting M) {m : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Poly m) (hP : ∀ i, OverBase S (P i)) : OverBase S (∏ i, P i) := by
  classical
  let F := S.fieldBase.field
  let Q (i : ι) : MvPolynomial (Fin m) F :=
    ∑ d ∈ (P i).support, MvPolynomial.monomial d ⟨(P i).coeff d, hP i d⟩
  have hQ (i : ι) : MvPolynomial.map F.subtype (Q i) = P i := by
    simpa only [Q, map_sum, MvPolynomial.map_monomial, Subfield.subtype_apply] using (P i).as_sum.symm
  have hprod : (∏ i, P i) = MvPolynomial.map F.subtype (∏ i, Q i) := by
    simp only [map_prod, hQ]
  intro d
  rw [hprod, MvPolynomial.coeff_map]
  exact (show F from (∏ i, Q i).coeff d).property

set_option maxHeartbeats 1000000 in
private theorem coeff_radius_geometry (h810 : SpecHK.Lemma810 M) (S : Setting M)
    {k n : ℕ} {ι : Type} [Fintype ι] (Q : ι → Poly ((k + n) + 1))
    (hQ : ∀ i, OverBase S (Q i))
    (pi : VF M) (hpiS : pi.val ∈ UBase S) (hpi : pi ≠ 0) (hpos : Valued.v pi < 1) :
    ∃ (P : (Pt k) → Poly n) (r : Bounded.PullMap (UBase S) (k + n) 1),
      (∀ c, P c ≠ 0 ∧ OverBase (ext0 S c) (P c)) ∧
      (UBase S).Definable LRV (vfValues '' {p : Pt (k + n) |
        MvPolynomial.eval (p ∘ Fin.natAdd k) (P (p ∘ Fin.castAdd n)) = 0}) ∧
      ∀ c x, MvPolynomial.eval x (P c) ≠ 0 →
        let q := r.θ (Fin.append c x) 0
        q ≠ 0 ∧ ballV x q ⊆ {u | MvPolynomial.eval u (P c) ≠ 0} ∧
        ∀ d : VF M, ∃ j : ℤ,
          let z := d + (j : VF M) * pi
          ∀ u ∈ ballV x q, ∀ i,
            rv (MvPolynomial.eval (Fin.snoc (Fin.append c u) z) (Q i)) =
              rv (MvPolynomial.eval (Fin.snoc (Fin.append c x) z) (Q i)) := by
  classical
  obtain ⟨m, stratum, A, hstratum, hA, hevalA, hlead⟩ := exists_coeff_support_strata S Q hQ
  let J (σ : Fin m) := {i : ι // A σ i ≠ 0}
  let equiv (σ : Fin m) : J σ ≃ Fin (Fintype.card (J σ)) := Fintype.equivFin _
  let C (σ : Fin m) (j : Fin (Fintype.card (J σ))) := A σ ((equiv σ).symm j).val
  have hC (σ : Fin m) (j : Fin (Fintype.card (J σ))) : C σ j ≠ 0 :=
    ((equiv σ).symm j).property
  have hCS (σ : Fin m) (j : Fin (Fintype.card (J σ))) : OverBase S (C σ j) := hA _ _
  let L (σ : Fin m) := ∏ j, (coeffPhasePolynomial (C σ j)).leadingCoeff
  let Vσ (σ : Fin m) : Set (Pt (k + n)) :=
    {a | (∏ j, MvPolynomial.eval a (coeffPhasePolynomial (C σ j)).leadingCoeff) ≠ 0}
  let P (c : Pt k) : Poly n := coeffSpecialize c (L (stratum c))
  have hP (c : Pt k) : P c ≠ 0 ∧ OverBase (ext0 S c) (P c) := by
    constructor
    · change coeffSpecialize c (∏ j, (coeffPhasePolynomial (C (stratum c) j)).leadingCoeff) ≠ 0
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hlead c _ (hC (stratum c) j)
    · exact coeffSpecialize_over S c _ (coeff_overBase_prod S _
        (fun j => coeffPhase_leadingCoeff_over S (hCS (stratum c) j)))
  let V : Set (Pt (k + n)) := {a |
    MvPolynomial.eval (a ∘ Fin.natAdd k) (P (a ∘ Fin.castAdd n)) ≠ 0}
  have hV (a : Pt (k + n)) : a ∈ V ↔ a ∈ Vσ (stratum (a ∘ Fin.castAdd n)) := by
    change MvPolynomial.eval (a ∘ Fin.natAdd k)
      (coeffSpecialize (a ∘ Fin.castAdd n) (L (stratum (a ∘ Fin.castAdd n)))) ≠ 0 ↔ _

    have ha : Fin.append (a ∘ Fin.castAdd n) (a ∘ Fin.natAdd k) = a :=
      Fin.append_castAdd_natAdd
    rw [coeffSpecialize_eval, ha]
    change MvPolynomial.eval a (∏ j, _) ≠ 0 ↔ _
    rw [map_prod]
    rfl
  have hleft (c : Pt k) (x : Pt n) : Fin.append c x ∘ Fin.castAdd n = c :=
    funext fun i => Fin.append_left _ _ _
  have hright (c : Pt k) (x : Pt n) : Fin.append c x ∘ Fin.natAdd k = x :=
    funext fun i => Fin.append_right _ _ _
  have hVapp (c : Pt k) (x : Pt n) : Fin.append c x ∈ V ↔ MvPolynomial.eval x (P c) ≠ 0 := by
    change MvPolynomial.eval _ (P _) ≠ 0 ↔ _
    rw [hleft, hright]
  choose e he hloc using fun σ =>
    h810 S (k + n) _ pi hpiS hpi hpos (C σ) (hC σ) (hCS σ)
  let aσ (a : V) : Vσ (stratum (a.val ∘ Fin.castAdd n)) :=
    ⟨a.val, (hV a.val).mp a.property⟩
  let radius (a : V) : {q : VF M // q ≠ 0} :=
    e (stratum (a.val ∘ Fin.castAdd n)) (aσ a)
  have hradius : (UBase S).Definable LRV
      (Set.range fun a : V => Fin.snoc (vfValues a.val) (radius a).val.val) := by
    let f (i : Fin k) : Fin ((k + n) + 1) := (Fin.castAdd n i).castSucc
    have hσ (a : Pt (k + n)) (r : M) (σ : Fin m) :
        Fin.snoc (vfValues a) r ∘ f ∈ vfValues '' {c : Pt k | stratum c = σ} ↔
          stratum (a ∘ Fin.castAdd n) = σ := by
      rw [show Fin.snoc (vfValues a) r ∘ f = vfValues (a ∘ Fin.castAdd n) by
        funext i
        simp [f, vfValues] ]
      exact vfValues_injective.mem_set_image
    convert Set.definable_iUnion_of_finite
      (fun σ => (he σ).inter ((hstratum σ).preimage_comp f)) using 1
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact Set.mem_iUnion.mpr ⟨stratum (a.val ∘ Fin.castAdd n),
        ⟨⟨aσ a, rfl⟩, (hσ _ _ _).mpr rfl⟩⟩
    · intro hv
      obtain ⟨σ, ⟨⟨a, rfl⟩, h⟩⟩ := Set.mem_iUnion.mp hv
      have hs := (hσ _ _ _).mp h
      let a' : V := ⟨a.val, (hV a.val).mpr (hs.symm ▸ a.property)⟩
      refine ⟨a', ?_⟩
      have hrad (τ : Fin m) (hτ : stratum (a.val ∘ Fin.castAdd n) = τ) :
          (radius a').val.val =
            (e τ ⟨a.val, hτ ▸ (hV a.val).mp a'.property⟩).val.val := by
        subst τ
        rfl
      exact congrArg (fun q : M => Fin.snoc (α := fun _ => M) (vfValues a.val) q) (hrad σ hs)
  obtain ⟨hzero, r, hr, _⟩ := coeff_radius_pullMap S radius hradius
  refine ⟨P, r, hP, ?_, ?_⟩
  · convert hzero using 2
    ext a
    simp [V]
  · intro c x hx
    let a : V := ⟨Fin.append c x, (hVapp c x).mpr hx⟩
    have hmem : Fin.append c x ∈ Vσ (stratum c) := by
      have h := (hV a.val).mp a.property
      change Fin.append c x ∈ Vσ (stratum (Fin.append c x ∘ Fin.castAdd n)) at h
      rwa [hleft] at h
    let b : Vσ (stratum c) := ⟨Fin.append c x, hmem⟩
    have hra : r.θ (Fin.append c x) 0 = (e (stratum c) b).val := by
      change r.θ a.val 0 = _
      rw [hr a]
      have hrad (τ : Fin m) (hτ : stratum (a.val ∘ Fin.castAdd n) = τ) :
          (radius a).val = (e τ ⟨a.val, hτ ▸ (hV a.val).mp a.property⟩).val := by
        subst τ
        rfl
      exact hrad (stratum c) (congrArg stratum (hleft c x))
    let q := (e (stratum c) b).val
    have hq : q ≠ 0 := (e (stratum c) b).property
    change r.θ (Fin.append c x) 0 ≠ 0 ∧ _
    rw [hra]
    obtain ⟨hB, hloc'⟩ := hloc (stratum c) b
    have hBall (u : Pt n) (hu : u ∈ ballV x q) :
        Fin.append c u ∈ vfBall b.val (finiteValue q hq) := by
      rw [← ballV_eq b.val hq]
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [b, Fin.append_left, sub_self, map_zero] using v_pos hq
      · simpa only [b, Fin.append_right] using hu j
    refine ⟨hq, ?_, ?_⟩
    · intro u hu
      have h : Fin.append c u ∈ Vσ (stratum c) := hB (hBall u hu)
      apply (hVapp c u).mp
      apply (hV (Fin.append c u)).mpr
      rwa [hleft]
    · intro d
      obtain ⟨j, _, _, hj⟩ := hloc' d
      refine ⟨j, fun u hu i => ?_⟩
      rw [← hevalA c u _ i, ← hevalA c x _ i]
      by_cases hi : A (stratum c) i = 0
      · rw [hi, (MvPolynomial.eval (Fin.snoc (Fin.append c u) (d + (j : VF M) * pi))).map_zero,
          (MvPolynomial.eval (Fin.snoc (Fin.append c x) (d + (j : VF M) * pi))).map_zero]
      · simpa only [C, Equiv.symm_apply_apply] using
          (hj _ (hBall u hu) (equiv (stratum c) ⟨i, hi⟩)).1

private theorem coeff_phase_shift_mem {S T : Setting M} (hST : UBase S ⊆ UBase T)
    {pi d : VF M} (hpi : pi.val ∈ UBase S) (hd : d.val ∈ UBase T) (j : ℤ) :
    (d + (j : VF M) * pi).val ∈ UBase T := by
  change d + (j : VF M) * pi ∈ T.fieldBase.field
  exact add_mem hd (mul_mem (T.fieldBase.field.intCast_mem j) (hST hpi))

private theorem coeff_phase_shift_small {pi d : VF M} (hpi : Valued.v pi < 1) (j : ℤ) :
    d - (d + (j : VF M) * pi) ∈ mmSet := by
  let v : Valuation (VF M) G := Valued.v
  have hj : v (j : VF M) ≤ 1 :=
    (Valuation.mem_integer_iff v _).mp (intCast_mem v.integer j)
  have hsub : d - (d + (j : VF M) * pi) = -((j : VF M) * pi) := by
    exact (sub_add_eq_sub_sub d d ((j : VF M) * pi)).trans
      ((congrArg (· - ((j : VF M) * pi)) (sub_self d)).trans (zero_sub _))
  rw [mem_mmSet_iff_v, hsub]
  have hneg (x : VF M) : Valued.v (-x) = Valued.v x := Valuation.map_neg Valued.v x
  rw [hneg, map_mul]
  exact (mul_le_of_le_one_left' hj).trans_lt hpi

private theorem coeff_adjoinPt_le {T U : Setting M} (hTU : UBase T ⊆ UBase U)
    {k : ℕ} {y : Pt k} (hy : ∀ i, (y i).val ∈ UBase U) :
    Bounded.adjoinPt (UBase T) y ⊆ UBase U := by
  rintro z (hz | ⟨i, rfl⟩)
  · exact hTU hz
  · exact hy i

private theorem coeff_rep_phase_agreement {n : ℕ} {U : Setting M} (F : IRep U n)
    {a x : Pt n} {d : Pt 1} {z : VF M}
    (ha : ∀ i, (a i).val ∈ UBase U) (hd : ∀ i, (d i).val ∈ UBase U)
    (hz : z.val ∈ UBase U) (hsmall : d 0 - z ∈ mmSet)
    (heq :
      let W := ext0 U x
      ∀ (hl : Bounded.adjoinPt (UBase U) (Fin.append (fun _ : Fin 1 => z) x) ⊆ UBase W)
        (hr : Bounded.adjoinPt (UBase U) (Fin.append (fun _ : Fin 1 => z) a) ⊆ UBase W),
        Bounded.baseChangeKRC U.hc G hl
          (Setting.Fun.value U F.1 (Fin.append (fun _ : Fin 1 => z) x)) =
        Bounded.baseChangeKRC U.hc G hr
          (Setting.Fun.value U F.1 (Fin.append (fun _ : Fin 1 => z) a))) :
    Agr U.hc (Setting.Fun.value U F.1 (Fin.append d x))
      (Setting.Fun.value U F.1 (Fin.append d a)) := by
  let W := ext0 U x
  have hUW : UBase U ⊆ UBase W := base_subset_ext0 U x
  have hxW : ∀ i, (x i).val ∈ UBase W := coord_mem_ext0 (S := U) x
  have hl := coeff_adjoinPt_le hUW (append_mem_base (fun i => hUW (hd i)) hxW)
  have hr := coeff_adjoinPt_le hUW (append_mem_base (fun i => hUW (hd i)) (fun i => hUW (ha i)))
  have hl' := coeff_adjoinPt_le hUW (append_mem_base (fun _ : Fin 1 => hUW hz) hxW)
  have hr' := coeff_adjoinPt_le hUW (append_mem_base (fun _ : Fin 1 => hUW hz) (fun i => hUW (ha i)))
  refine agr_of_bc_eq hl hr (fun v hv => (ext0_definable U x v hv).mono ?_) ?_
  · rintro v (hv | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr ⟨Fin.natAdd 1 i, by simp [vfValues, Fin.append_right]⟩)
  · exact ((F.2 d (fun _ => z) x hsmall).bc_eq hl hl').trans
      ((heq hl' hr').trans ((F.2 d (fun _ => z) a hsmall).bc_eq hr hr').symm)

private theorem coeff_exists_small_for_finset (T : Setting M) {ι : Type} (J : Finset ι) (p : ι → VF M)
    (hp : ∀ j ∈ J, p j ≠ 0) (hpT : ∀ j ∈ J, (p j).val ∈ UBase T)
    (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ UBase T) :
    ∃ s : VF M, s ≠ 0 ∧ s.val ∈ UBase T ∧ Valued.v s ≤ Valued.v r ∧
      ∀ j ∈ J, Valued.v s < Valued.v (p j) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨r, hr, hrT, le_rfl, by simp⟩
  | insert j J _ ih =>
    obtain ⟨s, hs, hsT, hsle, hJ⟩ := ih
      (fun k hk => hp k (Finset.mem_insert_of_mem hk))
      (fun k hk => hpT k (Finset.mem_insert_of_mem hk))
    have hjm := Finset.mem_insert_self j J
    obtain ⟨t, ht, htT, -, hlt⟩ := T.exists_point_above (finiteValue (p j) (hp j hjm))
      (T.finiteValue_named_of_mem _ (hp j hjm) (hpT j hjm))
    have htv : Valued.v t < Valued.v (p j) :=
      (DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible _ _).mp hlt
    refine ⟨minPt s t, minPt_ne_zero hs ht, minPt_mem hsT htT,
      (minPt_le_left _ _).trans hsle, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact (minPt_le_right _ _).trans_lt htv
    · exact (minPt_le_left _ _).trans_lt (hJ k hk)

private theorem coeff_rv_sum_of_dominant {I : Finset ℕ} {f : ℕ → VF M} {j : ℕ}
    (hj : j ∈ I) (hn : f j ≠ 0) (hsmall : ∀ k ∈ I \ {j}, Valued.v (f k) < Valued.v (f j)) :
    rv (∑ k ∈ I, f k) = rv (f j) := by
  apply (DiamondIntegral.Section6.rv_eq_iff_value_close hn).mpr
  apply (DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible _ _).mpr
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hj, add_sub_cancel_left]
  exact Valuation.map_sum_lt _ (Valued.v.ne_zero_iff.mpr hn) hsmall

/-- For small enough `s`, the RV of each sum is the RV of its least nonzero term. -/
private theorem coeff_small_eval (T : Setting M) {ι τ : Type} [Fintype ι]
    (A : Set τ) (a : τ) (I : ι → Finset ℕ) (f : ι → ℕ → τ → VF M)
    (hf : ∀ i k, k ∈ I i → (f i k a).val ∈ UBase T)
    (hne : ∀ i k, k ∈ I i → f i k a ≠ 0)
    (hRV : ∀ u ∈ A, ∀ i k, k ∈ I i → rv (f i k u) = rv (f i k a))
    (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ UBase T) :
    ∃ s : VF M, s ≠ 0 ∧ s.val ∈ UBase T ∧ Valued.v s ≤ Valued.v r ∧
      ∀ u ∈ A, ∀ i, rv (∑ k ∈ I i, f i k u * s^k) = rv (∑ k ∈ I i, f i k a * s^k) := by
  classical
  obtain ⟨p, hp, hpT, hpv⟩ := T.exists_point_pos
  let J := Σ i : ι, {j : ℕ // j ∈ I i} × {k : ℕ // k ∈ I i}
  let q (b : J) := f b.1 b.2.1 a / f b.1 b.2.2 a
  obtain ⟨s, hs, hsT, hsle, hsq⟩ := coeff_exists_small_for_finset T (Finset.univ : Finset J) q
    (fun b _ => div_ne_zero (hne _ _ b.2.1.2) (hne _ _ b.2.2.2))
    (fun b _ => (T.mem_fieldBase _).mp
      (div_mem ((T.mem_fieldBase _).mpr (hf _ _ b.2.1.2))
        ((T.mem_fieldBase _).mpr (hf _ _ b.2.2.2))))
    (minPt r p) (minPt_ne_zero hr hp) (minPt_mem hrT hpT)
  have hs1 := (hsle.trans (minPt_le_right r p)).trans hpv.le
  refine ⟨s, hs, hsT, hsle.trans (minPt_le_left _ _), fun u hu i => ?_⟩
  by_cases hI : (I i).Nonempty
  · let j := (I i).min' hI
    have hj : j ∈ I i := Finset.min'_mem _ _
    have hv (k : ℕ) (hk : k ∈ I i) : Valued.v (f i k u) = Valued.v (f i k a) :=
      (DiamondIntegral.Section7.Lemma720.vfValue_eq_iff modelValued_compatible _ _).mp
        (congrArg Values.vrv (hRV u hu i k hk))
    have hnu : f i j u ≠ 0 := by
      intro h
      apply Valued.v.ne_zero_iff.mpr (hne i j hj)
      rw [← hv j hj, h, map_zero]
    have hdom (k : ℕ) (hk : k ∈ I i \ {j}) :
        Valued.v (f i k a * s^k) < Valued.v (f i j a * s^j) := by
      have hkI := (Finset.mem_sdiff.mp hk).1
      have hkj : k ≠ j := by simpa using (Finset.mem_sdiff.mp hk).2
      have hjk : j < k := lt_of_le_of_ne (Finset.min'_le _ _ hkI) (Ne.symm hkj)
      have hqk := hsq (⟨i, ⟨j, hj⟩, ⟨k, hkI⟩⟩ : J) (Finset.mem_univ _)
      change Valued.v s < Valued.v (f i j a / f i k a) at hqk
      rw [map_div₀] at hqk
      have hqk' := (lt_div_iff₀ ((Valuation.pos_iff _).mpr (hne i k hkI))).mp hqk
      have hpow : Valued.v s ^ (k - j) ≤ Valued.v s := by
        simpa only [pow_one] using pow_le_pow_right_of_le_one' hs1 (show 1 ≤ k - j by omega)
      have hbound : Valued.v (f i k a) * Valued.v s ^ (k - j) < Valued.v (f i j a) := by
        calc
          _ ≤ Valued.v (f i k a) * Valued.v s := mul_le_mul_of_nonneg_left hpow zero_le
          _ < _ := by simpa only [mul_comm] using hqk'
      have hspos : 0 < Valued.v s := (Valuation.pos_iff _).mpr hs
      have hbound' := mul_lt_mul_of_pos_right hbound (pow_pos hspos j)
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjk.le] at hbound'
      rw [map_mul, map_mul, map_pow, map_pow]
      exact hbound'
    have hdomu (k : ℕ) (hk : k ∈ I i \ {j}) :
        Valued.v (f i k u * s^k) < Valued.v (f i j u * s^j) := by
      rw [map_mul, map_mul, hv k (Finset.mem_sdiff.mp hk).1, hv j hj, ← map_mul, ← map_mul]
      exact hdom k hk
    have hprod (x : VF M) (hx : x ≠ 0) : x * s^j ≠ 0 := by
      apply Valued.v.ne_zero_iff.mp
      rw [map_mul, map_pow]
      exact mul_ne_zero (Valued.v.ne_zero_iff.mpr hx) (pow_ne_zero _ (Valued.v.ne_zero_iff.mpr hs))
    refine (coeff_rv_sum_of_dominant hj (hprod _ hnu) hdomu).trans ?_
    refine Eq.trans ?_ (coeff_rv_sum_of_dominant hj (hprod _ (hne i j hj)) hdom).symm
    change DiamondIntegral.Section2.rv M (f i j u * s^j) =
      DiamondIntegral.Section2.rv M (f i j a * s^j)
    rw [DiamondIntegral.Section7.Lemma720.rv_mul_eq, DiamondIntegral.Section7.Lemma720.rv_mul_eq]
    exact congrArg (· * DiamondIntegral.Section2.rv M (s^j)) (hRV u hu i j hj)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp

private theorem coeff_rv_cancel_mul {x y c : VF M} (hc : c ≠ 0)
    (h : rv (c * x) = rv (c * y)) : rv x = rv y := by
  change DiamondIntegral.Section2.rv M x = DiamondIntegral.Section2.rv M y
  change DiamondIntegral.Section2.rv M (c * x) = DiamondIntegral.Section2.rv M (c * y) at h
  have he := DiamondIntegral.Section6.rv_multiply_same_leading_term c⁻¹ _ _ h
  change DiamondIntegral.Section2.rv M (c⁻¹ * (c * x)) =
    DiamondIntegral.Section2.rv M (c⁻¹ * (c * y)) at he
  have hx : c⁻¹ * (c * x) = x := inv_mul_cancel_left₀ hc x
  have hy : c⁻¹ * (c * y) = y := inv_mul_cancel_left₀ hc y
  rwa [hx, hy] at he

section Coherence

set_option maxHeartbeats 4000000

section Phases

variable {T : Setting M} {n m : ℕ}

private theorem coeff_namedTuple_le {x : Fin n → VF M} (hx : ∀ i, (x i).val ∈ UBase T) :
    Bounded.adjoinPt (UBase T) x ⊆ UBase T :=
  coeff_adjoinPt_le Set.Subset.rfl hx

private def coeff_namedValue (F : T.Fun n) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ UBase T) : KR T :=
  Bounded.baseChangeKRC T.hc G (coeff_namedTuple_le hx) (Setting.Fun.value T F x)

private theorem coeff_namedValue_pint_agree (F F' : T.Fun (n + m)) (d d' : Fin n → VF M)
    (hd : ∀ i, (d i).val ∈ UBase T) (hd' : ∀ i, (d' i).val ∈ UBase T)
    (h : ∀ x, Agr T.hc (Setting.Fun.value T F (Fin.append d x))
      (Setting.Fun.value T F' (Fin.append d' x))) :
    coeff_namedValue (Setting.Fun.pint T F) d hd = coeff_namedValue (Setting.Fun.pint T F') d' hd' := by
  have hT := ext0_le_self d hd
  have hT' := ext0_le_self d' hd'
  have hslice : funBc (ext0 T d) T hT (Setting.Fun.slice T.reduce d F) =
      funBc (ext0 T d') T hT' (Setting.Fun.slice T.reduce d' F') := by
    apply Setting.Fun.ext
    intro x
    erw [funBc_value, funBc_value, Setting.Fun.slice_value, Setting.Fun.slice_value,
      baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
    exact (h x).bc_eq _ _
  have h1 := (pint_agr_slice F d).bc_eq (coeff_namedTuple_le hd) hT
  have h2 := (pint_agr_slice F' d').bc_eq (coeff_namedTuple_le hd') hT'
  rw [← funBc_integral] at h1 h2
  -- The integral on the quotient of representatives uses Lemma A.
  exact h1.trans (congrArg (Setting.Fun.integral T) hslice |>.trans h2.symm)

private theorem coeff_namedValue_smul (c : KR T) (F : T.Fun n) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ UBase T) :
    coeff_namedValue (c • F) x hx = c * coeff_namedValue F x hx := by
  unfold coeff_namedValue
  erw [smul_value, map_mul, toPt, baseChangeKRC_baseChangeKRC, baseChangeKRC_refl]

private theorem coeff_namedValue_sub (F F' : T.Fun n) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ UBase T) :
    coeff_namedValue (F - F') x hx = coeff_namedValue F x hx - coeff_namedValue F' x hx := by
  simp only [coeff_namedValue, sub_eq_add_neg, Setting.Fun.value_add, Setting.Fun.value_neg, map_add, map_neg]

end Phases

section BallAveraging

variable {T : Setting M} {n : ℕ}

private def coeff_ballRep (y : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (hy : ∀ i, (y i).val ∈ UBase T) (hcT : c.val ∈ UBase T) : IRep T n :=
  ⟨charNG T n (ballData T y c hc hy hcT) 0 T.zero_mem_base,
    firstInv_charNG (ballData T y c hc hy hcT) 0 T.zero_mem_base⟩

private theorem coeff_ballRep_value (y : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (hy : ∀ i, (y i).val ∈ UBase T) (hcT : c.val ∈ UBase T) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Setting.Fun.value T (coeff_ballRep y c hc hy hcT).1 (Fin.append d x) =
      if d 0 ∈ mmSet ∧ x ∈ ballV y c then 1 else 0 := by
  change Setting.Fun.value T (charNG T n (ballData T y c hc hy hcT) 0 T.zero_mem_base) _ = _
  rw [charN_valueG]
  exact if_congr (charCond_ball y c hc hy hcT d x) rfl rfl

private theorem coeff_mulBall_value (F : IRep T n) (y : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (hy : ∀ i, (y i).val ∈ UBase T) (hcT : c.val ∈ UBase T) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Setting.Fun.value T (mulIRep (coeff_ballRep y c hc hy hcT) F).1 (Fin.append d x) =
      if x ∈ ballV y c then Setting.Fun.value T F.1 (Fin.append d x) else 0 := by
  by_cases hx : x ∈ ballV y c
  · rw [ite_eq_left hx]
    have hball : lastSlice T (coeff_ballRep y c hc hy hcT).1 x = mmFun (ext0 T x) := by
      apply lastSlice_eq_of_agr
      intro e
      rw [coeff_ballRep_value]
      by_cases he : e 0 ∈ mmSet
      · rw [ite_eq_left ⟨he, hx⟩, mmFun_value_mem _ he]
        exact Agr.one
      · rw [ite_eq_right (fun h => he h.1), mmFun_value_not_mem _ he]
        exact Agr.zero
    have hsl : lastSlice T (mulIRep (coeff_ballRep y c hc hy hcT) F).1 x = lastSlice T F.1 x := by
      change lastSlice T (mulFun T (coeff_ballRep y c hc hy hcT).1 F.1) x = _
      rw [lastSlice_mulFun, hball, starFun_mm_right _ ((firstInv_iff_lastSlice mmSet _).mp F.2 x)]
    have h1 := lastSlice_value (mulIRep (coeff_ballRep y c hc hy hcT) F).1 x d
    rw [hsl] at h1
    refine (h1.symm.trans (lastSlice_value F.1 x d) ?_).eq
    rintro z (hz | ⟨i, rfl⟩)
    · exact (ext0_definable T x z hz).mono
        ((adjoinPt_append_right d x).trans Set.subset_union_left)
    · exact Bounded.definable₁_of_mem (Set.subset_union_left
        (adjoinPt_append_left d x (coord_mem_adjoinPt d i)))
  · rw [ite_eq_right hx]
    apply value_zero_of_lastSlice
    change lastSlice T (mulFun T (coeff_ballRep y c hc hy hcT).1 F.1) x = _
    rw [lastSlice_mulFun, lastSlice_zero_of_value (F := (coeff_ballRep y c hc hy hcT).1)
      (fun d => by rw [coeff_ballRep_value, ite_eq_right (fun h => hx h.2)]), starFun_zero_right]

private theorem coeff_ballRep_integral (y : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (hy : ∀ i, (y i).val ∈ UBase T) (hcT : c.val ∈ UBase T) :
    leb (coeff_ballRep y c hc hy hcT).1 = oPow' T n c hc hcT • mmFun T := by
  change leb (charNG T n (ballData T y c hc hy hcT) 0 T.zero_mem_base) = _
  rw [leb_charN_insideG _ _ _ _ (fun i => by
    show (0 : VF M) * c ∈ ooSet
    erw [zero_mul]
    exact zero_mem_ooSet)]
  have h0 : (0 : VF M) + ∑ i, (ballData T y c hc hy hcT).a i * (ballData T y c hc hy hcT).b i = 0 := by
    have hmulzero (x : VF M) : x * 0 = 0 := mul_zero x
    have hsum : (∑ _ : Fin n, (0 : VF M)) = 0 := Finset.sum_const_zero
    simp only [ballData, hmulzero]
    erw [hsum]
    exact add_zero _
  have hec : ecFun T _ (sumAB_memG (ballData T y c hc hy hcT) 0 T.zero_mem_base) = mmFun T := by
    rw [← ecFun_zero]
    exact ecFun_congr h0 _ _
  rw [hec]
  rfl

end BallAveraging

section QuotientPhases

variable {T U : Setting M} {n : ℕ}

private def coeff_phaseDiff (F : FnOmega T) (d d' : Fin 1 → VF M)
    (hd : ∀ i, (d i).val ∈ UBase T) (hd' : ∀ i, (d' i).val ∈ UBase T) : KR T :=
  coeff_namedValue F.1 d hd - coeff_namedValue F.1 d' hd'

private theorem coeff_phaseDiff_eq {F F' : FnOmega T}
    (h : Ideal.Quotient.mk (fnVOIdeal T) F = Ideal.Quotient.mk (fnVOIdeal T) F')
    (d d' : Fin 1 → VF M) (hd : ∀ i, (d i).val ∈ UBase T)
    (hd' : ∀ i, (d' i).val ∈ UBase T) (hdd' : d 0 - d' 0 ∈ ooSet) :
    coeff_phaseDiff F d d' hd hd' = coeff_phaseDiff F' d d' hd hd' := by
  have hi := ((mem_fnVOIdeal (F - F')).mp (Ideal.Quotient.eq.mp h)) d d' hdd'
  have he : coeff_namedValue (F.1 - F'.1) d hd = coeff_namedValue (F.1 - F'.1) d' hd' :=
    hi.bc_eq (coeff_namedTuple_le hd) (coeff_namedTuple_le hd')
  rw [coeff_namedValue_sub, coeff_namedValue_sub] at he
  unfold coeff_phaseDiff
  linear_combination he

private theorem coeff_kcc_eq_of_phaseDiff (L R : KCC T)
    (h : ∀ (U : Setting M) (hTU : UBase T ⊆ UBase U)
      (d d' : Fin 1 → VF M) (hd : ∀ i, (d i).val ∈ UBase U)
      (hd' : ∀ i, (d' i).val ∈ UBase U), d 0 - d' 0 ∈ ooSet →
      ∃ F F' : FnOmega U, Ideal.Quotient.mk (fnVOIdeal U) F = kccBc hTU L ∧
        Ideal.Quotient.mk (fnVOIdeal U) F' = kccBc hTU R ∧
        coeff_phaseDiff F d d' hd hd' = coeff_phaseDiff F' d d' hd hd') :
    L = R := by
  obtain ⟨L, rfl⟩ := Ideal.Quotient.mk_surjective L
  obtain ⟨R, rfl⟩ := Ideal.Quotient.mk_surjective R
  refine Ideal.Quotient.eq.mpr ((mem_fnVOIdeal (L - R)).mpr (fun d d' hdd' => ?_))
  let U := ext0 T (Fin.append d d')
  have hTU := base_subset_ext0 T (Fin.append d d')
  have hd : ∀ i, (d i).val ∈ UBase U := fun i => by
    simpa only [Fin.append_left] using coord_mem_ext0 (S := T) (Fin.append d d') (Fin.castAdd 1 i)
  have hd' : ∀ i, (d' i).val ∈ UBase U := fun i => by
    simpa only [Fin.append_right] using coord_mem_ext0 (S := T) (Fin.append d d') (Fin.natAdd 1 i)
  obtain ⟨F, F', hF, hF', he⟩ := h U hTU d d' hd hd' hdd'
  rw [kccBc_mk] at hF hF'
  have hphase := (coeff_phaseDiff_eq hF d d' hd hd' hdd').symm.trans
    (he.trans (coeff_phaseDiff_eq hF' d d' hd hd' hdd'))
  have hjoint : Bounded.adjoinPt (UBase T) d ∪ Bounded.adjoinPt (UBase T) d' =
      Bounded.adjoinPt (UBase T) (Fin.append d d') := by
    refine Set.Subset.antisymm (Set.union_subset (adjoinPt_append_left d d') (adjoinPt_append_right d d')) ?_
    rintro z (hz | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hz)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩)
      · exact Or.inr (Or.inr ⟨j, by
          change (d' j).val = ((Fin.append d d') (Fin.natAdd 1 j)).val
          rw [Fin.append_right]⟩)
  refine agr_of_bc_eq (adjoinPt_append_left d d' |>.trans (adjoinPt_subset_ext0 T _))
    (adjoinPt_append_right d d' |>.trans (adjoinPt_subset_ext0 T _))
    (fun z hz => hjoint ▸ ext0_definable T (Fin.append d d') z hz) ?_
  change coeff_namedValue (funBc T U hTU L.1) d hd - coeff_namedValue (funBc T U hTU L.1) d' hd' =
    coeff_namedValue (funBc T U hTU R.1) d hd - coeff_namedValue (funBc T U hTU R.1) d' hd' at hphase
  simp only [coeff_namedValue, funBc_value, baseChangeKRC_baseChangeKRC] at hphase
  change Bounded.baseChangeKRC T.hc G _ (Setting.Fun.value T (L.1 - R.1) d) =
    Bounded.baseChangeKRC T.hc G _ (Setting.Fun.value T (L.1 - R.1) d')
  simp only [sub_eq_add_neg, Setting.Fun.value_add, Setting.Fun.value_neg, map_add, map_neg] at hphase ⊢
  linear_combination hphase

end QuotientPhases

section Normalization

variable {T : Setting M} {n : ℕ}

private def coeff_scaledLeb (k : KR T) (F : IRep T n) : FnOmega T :=
  k • lebIRep T n F

private theorem coeff_scaledLeb_mk (k : KR T) (F : IRep T n) :
    Ideal.Quotient.mk (fnVOIdeal T) (coeff_scaledLeb k F) =
      toKCC T k * integralIFn T n (Submodule.Quotient.mk F) := by
  rw [integralIFn_mk, toKCC, RingHom.comp_apply, ← map_mul]
  exact congrArg (Ideal.Quotient.mk (fnVOIdeal T)) (Algebra.smul_def k (lebIRep T n F))

private theorem coeff_avg_namedValue (F : IRep T n) (a y : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ UBase T) (hy : ∀ i, (y i).val ∈ UBase T)
    (hcT : c.val ∈ UBase T) (d : Fin 1 → VF M) (hd : ∀ i, (d i).val ∈ UBase T)
    (hF : ∀ x ∈ ballV y c, Agr T.hc (Setting.Fun.value T F.1 (Fin.append d x))
      (Setting.Fun.value T F.1 (Fin.append d a))) :
    let hda : ∀ i, ((Fin.append d a) i).val ∈ UBase T := fun i =>
      Fin.addCases (fun j => by simpa only [Fin.append_left] using hd j)
        (fun j => by simpa only [Fin.append_right] using ha j) i
    coeff_namedValue (leb (mulIRep (coeff_ballRep y c hc hy hcT) F).1) d hd =
      oPow' T n c hc hcT * coeff_namedValue F.1 (Fin.append d a) hda := by
  intro hda
  let k := coeff_namedValue F.1 (Fin.append d a) hda
  let hzero : ∀ i : Fin 1, ((0 : Fin 1 → VF M) i).val ∈ UBase T := fun _ => T.zero_mem_base
  have hcmp : coeff_namedValue (leb (mulIRep (coeff_ballRep y c hc hy hcT) F).1) d hd =
      coeff_namedValue (leb (k • (coeff_ballRep y c hc hy hcT).1)) 0 hzero := by
    apply coeff_namedValue_pint_agree
    intro x
    erw [coeff_mulBall_value, smul_value, coeff_ballRep_value]
    by_cases hx : x ∈ ballV y c
    · rw [ite_eq_left hx, ite_eq_left ⟨zero_mem_mmSet, hx⟩, mul_one]
      refine (hF x hx).trans_sub ((Agr.bc (coeff_namedTuple_le hda) _).symm.trans_sub
        (Agr.bc _ k).symm ?_) ?_
      · exact fun _ hz => Or.inl (Or.inl hz)
      · exact fun _ hz => Or.inr (Or.inl (coeff_namedTuple_le hda hz))
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.2), mul_zero]
      exact Agr.zero
  have hrhs := congrArg (fun G' : T.Fun 1 => coeff_namedValue G' 0 hzero)
    (leb_smul (S := T) k (coeff_ballRep y c hc hy hcT).1)
  replace hcmp := hcmp.trans hrhs
  erw [coeff_ballRep_integral, coeff_namedValue_smul, coeff_namedValue_smul] at hcmp
  have h1 : coeff_namedValue (mmFun T) (0 : Fin 1 → VF M) hzero = 1 := by
    rw [coeff_namedValue, mmFun_value_mem _ zero_mem_mmSet, map_one]
  rw [h1, mul_one, mul_comm] at hcmp
  exact hcmp

private theorem coeff_normalized_average_phase (F : IRep T n) (a y : Fin n → VF M)
    (s c : VF M) (hs : s ≠ 0) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ UBase T) (hy : ∀ i, (y i).val ∈ UBase T)
    (hsT : s.val ∈ UBase T) (hcT : c.val ∈ UBase T) (d : Fin 1 → VF M) (hd : ∀ i, (d i).val ∈ UBase T)
    (hF : ∀ x ∈ ballV y c, Agr T.hc (Setting.Fun.value T F.1 (Fin.append d x))
      (Setting.Fun.value T F.1 (Fin.append d a))) :
    let hda : ∀ i, ((Fin.append d a) i).val ∈ UBase T := fun i =>
      Fin.addCases (fun j => by simpa only [Fin.append_left] using hd j)
        (fun j => by simpa only [Fin.append_right] using ha j) i
    coeff_namedValue (coeff_scaledLeb (cPow T n s hs hsT * cPow T n c hc hcT)
      (mulIRep (coeff_ballRep y c hc hy hcT) F)).1 d hd =
      cPow T n s hs hsT * coeff_namedValue F.1 (Fin.append d a) hda := by
  intro hda
  change coeff_namedValue ((cPow T n s hs hsT * cPow T n c hc hcT) •
    leb (mulIRep (coeff_ballRep y c hc hy hcT) F).1) d hd = _
  rw [coeff_namedValue_smul, coeff_avg_namedValue F a y c hc ha hy hcT d hd hF, mul_assoc, ← mul_assoc (cPow T n c hc hcT),
    mul_comm (cPow T n c hc hcT), oPow'_mul_cPow, one_mul]

end Normalization

section LocalConstancy

variable {S T : Setting M} {n : ℕ}

private theorem coeff_ball_baseChange (D : Dist S n) {U : Setting M}
    (hST : UBase S ⊆ UBase T) (hTU : UBase T ⊆ UBase U)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ UBase T)
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ UBase T) :
    kccBc hTU (D.ball T hST a ha (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT)) =
      D.ball U (hST.trans hTU) a (fun i => hTU (ha i)) (finiteValue c hc)
        (U.finiteValue_named_of_mem c hc (hTU hcT)) := by
  obtain ⟨E, hE, hET, haE, hcE⟩ := exists_box_pt T a ha c hc hcT
  rw [D.ball_eq_val T hST a ha c hc hcT E hE hET haE hcE,
    D.ball_eq_val U (hST.trans hTU) a _ c hc (hTU hcT) E hE (hTU hET) haE hcE,
    D.val_bc]

private theorem coeff_normalized_ball_rep (D : Dist S n) (hST : UBase S ⊆ UBase T)
    (y : Fin n → VF M) (hy : ∀ i, (y i).val ∈ UBase T)
    (c s E : VF M) (hc : c ≠ 0) (hs : s ≠ 0) (hE : E ≠ 0)
    (hcT : c.val ∈ UBase T) (hsT : s.val ∈ UBase T) (hET : E.val ∈ UBase T)
    (hsc : Valued.v s ≤ Valued.v c) (hcE : Valued.v c ≤ Valued.v E) (hyE : InBox E y)
    (F : IRep T n)
    (hF : Submodule.Quotient.mk F = ifnBc (sce_le hST hsT hET) (D.fam s E hs hE)) :
    Ideal.Quotient.mk (fnVOIdeal T)
      (coeff_scaledLeb (cPow T n s hs hsT * cPow T n c hc hcT) (mulIRep (coeff_ballRep y c hc hy hcT) F)) =
      toKCC T (cPow T n c hc hcT) *
        D.ball T hST y hy (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT) := by
  rw [coeff_scaledLeb_mk, ← mulIFn_mk, hF]
  change toKCC T (cPow T n s hs hsT * cPow T n c hc hcT) *
    integralIFn T n (mulIFn T n (indBall T y c hc hy hcT) (ifnBc (sce_le hST hsT hET) (D.fam s E hs hE))) = _
  rw [D.ball_eq_val T hST y hy c hc hcT E hE hET hyE hcE,
    ← D.coh T hST c s E hc hs hE hcT hsT hET y hy hsc hyE hcE]
  rw [← mul_assoc, ← map_mul, mul_right_comm, mul_comm (cPow T n s hs hsT), oPow'_mul_cPow, one_mul]
  rfl

private theorem coeff_normalized_ball_localConst (D : Dist S n) (T : Setting M) (hST : UBase S ⊆ UBase T)
    (center a b : Fin n → VF M) (ha : ∀ i, (a i).val ∈ UBase T) (hb : ∀ i, (b i).val ∈ UBase T)
    (r p q : VF M) (hr : r ≠ 0) (hp : p ≠ 0) (hrT : r.val ∈ UBase T) (hpT : p.val ∈ UBase T)
    (haB : a ∈ ballV center q) (hbB : b ∈ ballV center q)
    (hrq : Valued.v r ≤ Valued.v q) (hpq : Valued.v p ≤ Valued.v q)
    (hFine : ∀ (U : Setting M) (hTU : UBase T ⊆ UBase U) (d d' : Fin 1 → VF M)
      (_hd : ∀ i, (d i).val ∈ UBase U) (_hd' : ∀ i, (d' i).val ∈ UBase U),
      d 0 - d' 0 ∈ ooSet →
      ∃ (s : VF M) (hs : s ≠ 0) (hsU : s.val ∈ UBase U),
        Valued.v s ≤ Valued.v r ∧ Valued.v s ≤ Valued.v p ∧
        Valued.v r ≤ Valued.v s⁻¹ ∧ Valued.v p ≤ Valued.v s⁻¹ ∧
        InBox s⁻¹ a ∧ InBox s⁻¹ b ∧
        ∃ F : IRep U n, Submodule.Quotient.mk F =
          ifnBc (sce_le (hST.trans hTU) hsU (base_inv hsU)) (D.fam s s⁻¹ hs (inv_ne_zero hs)) ∧
          ∀ (d₀ : Fin 1 → VF M), d₀ = d ∨ d₀ = d' → ∀ x ∈ ballV center q,
            Agr U.hc (Setting.Fun.value U F.1 (Fin.append d₀ x))
              (Setting.Fun.value U F.1 (Fin.append d₀ a))) :
    toKCC T (cPow T n r hr hrT) * D.ball T hST b hb (finiteValue r hr) (T.finiteValue_named_of_mem r hr hrT) =
      toKCC T (cPow T n p hp hpT) * D.ball T hST a ha (finiteValue p hp) (T.finiteValue_named_of_mem p hp hpT) := by
  apply coeff_kcc_eq_of_phaseDiff
  intro U hTU d d' hd hd' hdd'
  obtain ⟨s, hs, hsU, hsr, hsp, hrBox, hpBox, haBox, hbBox, F, hF, hval⟩ := hFine U hTU d d' hd hd' hdd'
  have hsub (y : Fin n → VF M) (c : VF M) (hy : y ∈ ballV center q)
      (hc : Valued.v c ≤ Valued.v q) : ballV y c ⊆ ballV center q := by
    intro x hx i
    have he : x i - center i = (x i - y i) + (y i - center i) :=
      (sub_add_sub_cancel (x i) (y i) (center i)).symm
    rw [he]
    exact Valuation.map_add_lt _ ((hx i).trans_le hc) (hy i)
  let haU : ∀ i, (a i).val ∈ UBase U := fun i => hTU (ha i)
  let hbU : ∀ i, (b i).val ∈ UBase U := fun i => hTU (hb i)
  let Fr := coeff_scaledLeb (cPow U n s hs hsU * cPow U n r hr (hTU hrT))
    (mulIRep (coeff_ballRep b r hr hbU (hTU hrT)) F)
  let Fp := coeff_scaledLeb (cPow U n s hs hsU * cPow U n p hp (hTU hpT))
    (mulIRep (coeff_ballRep a p hp haU (hTU hpT)) F)
  refine ⟨Fr, Fp, ?_, ?_, ?_⟩
  · rw [map_mul, kccBc_cPow, coeff_ball_baseChange D hST hTU b hb r hr hrT]
    exact coeff_normalized_ball_rep D (hST.trans hTU) b hbU r s s⁻¹ hr hs (inv_ne_zero hs)
      (hTU hrT) hsU (base_inv hsU) hsr hrBox hbBox F hF
  · rw [map_mul, kccBc_cPow, coeff_ball_baseChange D hST hTU a ha p hp hpT]
    exact coeff_normalized_ball_rep D (hST.trans hTU) a haU p s s⁻¹ hp hs (inv_ne_zero hs)
      (hTU hpT) hsU (base_inv hsU) hsp hpBox haBox F hF
  · unfold coeff_phaseDiff Fr Fp
    rw [coeff_normalized_average_phase F a b s r hs hr haU hbU hsU (hTU hrT) d hd
        (fun x hx => hval d (Or.inl rfl) x (hsub b r hbB hrq hx)),
      coeff_normalized_average_phase F a b s r hs hr haU hbU hsU (hTU hrT) d' hd'
        (fun x hx => hval d' (Or.inr rfl) x (hsub b r hbB hrq hx)),
      coeff_normalized_average_phase F a a s p hs hp haU haU hsU (hTU hpT) d hd
        (fun x hx => hval d (Or.inl rfl) x (hsub a p haB hpq hx)),
      coeff_normalized_average_phase F a a s p hs hp haU haU hsU (hTU hpT) d' hd'
        (fun x hx => hval d' (Or.inr rfl) x (hsub a p haB hpq hx))]

end LocalConstancy

end Coherence

private theorem coeff_uniform_fine_rep {k n N : ℕ} {S U : Setting M} {c : Pt k}
    {D : Dist (ext0 S c) n}
    (R : RepFam S (coeffRadii M k) n) (P : Fin N → Poly ((k + 2) + (1 + n)))
    (hCtrl : ∀ p p' : fibreParams (coeffRadii M k) (1 + n),
      (∀ i, rv (MvPolynomial.eval p.val (P i)) = rv (MvPolynomial.eval p'.val (P i))) →
      ∀ (W : Setting M) (hW : UBase (joint S p.val p'.val) ⊆ UBase W),
        R.pointValue p W ((ext0_left_le (S := S) p.val p'.val).trans hW) =
        R.pointValue p' W ((ext0_right_le (S := S) p.val p'.val).trans hW))
    (hSU : UBase (ext0 S c) ⊆ UBase U) {s : VF M} (hs : s ≠ 0) (hsU : s.val ∈ UBase U)
    (h : UBase (ext0 S (coeffRadiiPt c s s⁻¹ hs (inv_ne_zero hs)).val) ⊆
      UBase (sce (ext0 S c) s s⁻¹))
    (hR : R.Presents (coeffRadiiPt c s s⁻¹ hs (inv_ne_zero hs)) (sce (ext0 S c) s s⁻¹) h
      (D.fam s s⁻¹ hs (inv_ne_zero hs)))
    (A : Set (Pt n)) (a : Pt n) (ha : ∀ i, (a i).val ∈ UBase U)
    {ι : Type} (d : ι → Pt 1) (hd : ∀ j i, (d j i).val ∈ UBase U)
    (z : ι → VF M) (hz : ∀ j, (z j).val ∈ UBase U) (hsmall : ∀ j, d j 0 - z j ∈ mmSet)
    (hsame : ∀ j x, x ∈ A → ∀ i,
      rv (MvPolynomial.eval
        (Fin.append (Fin.append c (pt2 s s⁻¹)) (Fin.append (fun _ : Fin 1 => z j) x)) (P i)) =
      rv (MvPolynomial.eval
        (Fin.append (Fin.append c (pt2 s s⁻¹)) (Fin.append (fun _ : Fin 1 => z j) a)) (P i))) :
    ∃ F : IRep U n, Submodule.Quotient.mk F =
      ifnBc (sce_le hSU hsU (base_inv hsU)) (D.fam s s⁻¹ hs (inv_ne_zero hs)) ∧
      ∀ j x, x ∈ A → Agr U.hc
        (Setting.Fun.value U F.1 (Fin.append (d j) x))
        (Setting.Fun.value U F.1 (Fin.append (d j) a)) := by
  let p := coeffRadiiPt c s s⁻¹ hs (inv_ne_zero hs)
  let hU := sce_le hSU hsU (base_inv hsU)
  obtain ⟨hInv, hF⟩ := R.presents_bc p (sce (ext0 S c) s s⁻¹) U h hU _ hR
  let F : IRep U n := ⟨Quotient.mk _ (R.repAt p U (h.trans hU)), hInv⟩
  refine ⟨F, hF, fun j x hx => ?_⟩
  refine coeff_rep_phase_agreement F ha (hd j) (hz j) (hsmall j) (fun hl hr => ?_)
  let W := ext0 U x
  have hUW : UBase U ⊆ UBase W := base_subset_ext0 U x
  have hSW : UBase S ⊆ UBase W := (base_subset_ext0 S c).trans (hSU.trans hUW)
  let y := Fin.append (fun _ : Fin 1 => z j) x
  let y' := Fin.append (fun _ : Fin 1 => z j) a
  have hy : ∀ i, (y i).val ∈ UBase W :=
    append_mem_base (fun _ => hUW (hz j)) (coord_mem_ext0 (S := U) x)
  have hy' : ∀ i, (y' i).val ∈ UBase W :=
    append_mem_base (fun _ => hUW (hz j)) (fun i => hUW (ha i))
  have hp : ∀ i, (p.val i).val ∈ UBase W := by
    apply append_mem_base (fun i => hUW (hSU (coord_mem_ext0 (S := S) c i)))
    intro i
    fin_cases i
    · exact hUW hsU
    · exact hUW (base_inv hsU)
  have hSy : UBase (ext0 S (Fin.append p.val y)) ⊆ UBase W :=
    reduce_extendVF_le S W _ hSW (append_mem_base hp hy)
  have hSy' : UBase (ext0 S (Fin.append p.val y')) ⊆ UBase W :=
    reduce_extendVF_le S W _ hSW (append_mem_base hp hy')
  have hJ : UBase (joint S (fibreParam p y).val (fibreParam p y').val) ⊆ UBase W :=
    reduce_extendVF_le S W _ hSW
      (append_mem_base (append_mem_base hp hy) (append_mem_base hp hy'))
  exact (R.repAt_value_over p y U W (h.trans hU) hUW hSy).trans
    ((hCtrl (fibreParam p y) (fibreParam p y') (hsame j x hx) W hJ).trans
      (R.repAt_value_over p y' U W (h.trans hU) hUW hSy').symm)

/-- Joint control of the two phase evaluations on a ball implies equality of the normalized
distribution values for any two finer balls in that fibre. -/
private theorem coeff_localConst_pairwise {k n N : ℕ} {S : Setting M}
    (R : RepFam S (coeffRadii M k) n) (P : Fin N → Poly ((k + 2) + (1 + n)))
    (hCtrl : ∀ p p' : fibreParams (coeffRadii M k) (1 + n),
      (∀ i, rv (MvPolynomial.eval p.val (P i)) = rv (MvPolynomial.eval p'.val (P i))) →
      ∀ (W : Setting M) (hW : UBase (joint S p.val p'.val) ⊆ UBase W),
        R.pointValue p W ((ext0_left_le (S := S) p.val p'.val).trans hW) =
        R.pointValue p' W ((ext0_right_le (S := S) p.val p'.val).trans hW))
    (c : Pt k) (D : Dist (ext0 S c) n)
    (hR : ∀ (s : VF M) (hs : s ≠ 0),
      ∃ h : UBase (ext0 S (coeffRadiiPt c s s⁻¹ hs (inv_ne_zero hs)).val) ⊆
          UBase (sce (ext0 S c) s s⁻¹),
        R.Presents (coeffRadiiPt c s s⁻¹ hs (inv_ne_zero hs)) (sce (ext0 S c) s s⁻¹) h
          (D.fam s s⁻¹ hs (inv_ne_zero hs)))
    (center : Pt n) (q : VF M)
    (hSmall : ∀ (U : Setting M), UBase (ext0 S c) ⊆ UBase U →
      ∀ (a : Pt n), (∀ i, (a i).val ∈ UBase U) → a ∈ ballV center q →
      ∀ (d : Fin 2 → Pt 1), (∀ j i, (d j i).val ∈ UBase U) →
      ∀ r : VF M, r ≠ 0 → r.val ∈ UBase U →
        ∃ s : VF M, s ≠ 0 ∧ s.val ∈ UBase U ∧ Valued.v s ≤ Valued.v r ∧
          ∃ z : Fin 2 → VF M, (∀ j, (z j).val ∈ UBase U) ∧
            (∀ j, d j 0 - z j ∈ mmSet) ∧ ∀ j x, x ∈ ballV center q → ∀ i,
              rv (MvPolynomial.eval
                (Fin.append (Fin.append c (pt2 s s⁻¹)) (Fin.append (fun _ : Fin 1 => z j) x)) (P i)) =
              rv (MvPolynomial.eval
                (Fin.append (Fin.append c (pt2 s s⁻¹)) (Fin.append (fun _ : Fin 1 => z j) a)) (P i))) :
    ∀ (T : Setting M) (hST : UBase (ext0 S c) ⊆ UBase T)
      (a b : Pt n) (ha : ∀ i, (a i).val ∈ UBase T) (hb : ∀ i, (b i).val ∈ UBase T),
      a ∈ ballV center q → b ∈ ballV center q →
      ∀ (r p : VF M) (hr : r ≠ 0) (hp : p ≠ 0)
        (hrT : r.val ∈ UBase T) (hpT : p.val ∈ UBase T),
        Valued.v r ≤ Valued.v q → Valued.v p ≤ Valued.v q →
        toKCC T (cPow T n r hr hrT) *
          D.ball T hST b hb (finiteValue r hr) (T.finiteValue_named_of_mem r hr hrT) =
        toKCC T (cPow T n p hp hpT) *
          D.ball T hST a ha (finiteValue p hp) (T.finiteValue_named_of_mem p hp hpT) := by
  intro T hST a b ha hb haB hbB r p hr hp hrT hpT hrq hpq
  apply coeff_normalized_ball_localConst D T hST center a b ha hb r p q hr hp hrT hpT haB hbB hrq hpq
  intro U hTU d d' hd hd' _
  have hSU := hST.trans hTU
  let d₀ : Fin 2 → Pt 1 := Fin.cases d (fun _ => d')
  have hd₀ (j : Fin 2) (i : Fin 1) : (d₀ j i).val ∈ UBase U :=
    Fin.cases (hd i) (fun _ => hd' i) j
  obtain ⟨E₁, hE₁, hE₁U, haE, hpE⟩ := exists_box_pt U a (fun i => hTU (ha i)) p hp (hTU hpT)
  obtain ⟨E₂, hE₂, hE₂U, hbE, hrE⟩ := exists_box_pt U b (fun i => hTU (hb i)) r hr (hTU hrT)
  let E := maxPt E₁ E₂
  have hE := maxPt_ne_zero hE₁ hE₂
  have hEU := maxPt_mem hE₁U hE₂U
  let bound := minPt (minPt r p) E⁻¹
  have hbound := minPt_ne_zero (minPt_ne_zero hr hp) (inv_ne_zero hE)
  have hboundU := minPt_mem (minPt_mem (hTU hrT) (hTU hpT)) (U.base_inv_mem E hEU)
  obtain ⟨s, hs, hsU, hsb, z, hz, hclose, hsame⟩ :=
    hSmall U hSU a (fun i => hTU (ha i)) haB d₀ hd₀ bound hbound hboundU
  have hsE : Valued.v E ≤ Valued.v s⁻¹ := by
    have h := hsb.trans (minPt_le_right (minPt r p) E⁻¹)
    have v_inv (x : VF M) : Valued.v x⁻¹ = (Valued.v x)⁻¹ := map_inv₀ Valued.v x
    rw [v_inv] at h ⊢
    exact (le_inv_comm₀ (v_pos hs) (v_pos hE)).mp h
  have hsr := hsb.trans ((minPt_le_left (minPt r p) E⁻¹).trans (minPt_le_left r p))
  have hsp := hsb.trans ((minPt_le_left (minPt r p) E⁻¹).trans (minPt_le_right r p))
  have hE₁s := (le_maxPt_left E₁ E₂).trans hsE
  have hE₂s := (le_maxPt_right E₁ E₂).trans hsE
  refine ⟨s, hs, hsU, hsr, hsp, hrE.trans hE₂s, hpE.trans hE₁s,
    (fun i => (haE i).trans hE₁s), (fun i => (hbE i).trans hE₂s), ?_⟩
  obtain ⟨h, hpresents⟩ := hR s hs
  obtain ⟨F, hF, hAgr⟩ := coeff_uniform_fine_rep R P hCtrl hSU hs hsU h hpresents
    (ballV center q) a (fun i => hTU (ha i)) d₀ hd₀ z hz hclose hsame
  refine ⟨F, hF, fun d₁ hd₁ x hx => ?_⟩
  rcases hd₁ with rfl | rfl
  · exact hAgr 0 x hx
  · exact hAgr 1 x hx

private theorem coeff_overBase_map {n : ℕ} (S : Setting M) (P : Poly n) (hP : OverBase S P) :
    ∃ Q : MvPolynomial (Fin n) S.fieldBase.field, MvPolynomial.map S.fieldBase.field.subtype Q = P := by
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, hP d⟩, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  exact P.as_sum.symm

private theorem coeff_clearInverse {K : Type*} [Field K] (F : Subfield K) {n : ℕ}
    (P : MvPolynomial (Fin (2 + (1 + n))) F) :
    ∃ (l : ℕ) (Q : Polynomial (MvPolynomial (Fin (n + 1)) F)),
      ∀ (s : K), s ≠ 0 → ∀ (u : Fin n → K) (z : K),
        Polynomial.eval₂ (MvPolynomial.eval₂Hom F.subtype (Fin.snoc u z)) s Q =
          s ^ l * MvPolynomial.eval₂ F.subtype
            (Fin.append ![s, s⁻¹] (Fin.append (fun _ : Fin 1 => z) u)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, Polynomial.C (MvPolynomial.C c), fun s _ u z => by simp⟩
  | add A B ihA ihB =>
    obtain ⟨a, Q, hQ⟩ := ihA
    obtain ⟨b, R, hR⟩ := ihB
    refine ⟨a + b, Polynomial.X ^ b * Q + Polynomial.X ^ a * R, fun s hs u z => ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, hQ s hs u z, hR s hs u z, MvPolynomial.eval₂_add, pow_add]
    ring
  | mul_X A j ih =>
    obtain ⟨a, Q, hQ⟩ := ih
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · refine Fin.cases ?_ (fun j' => ?_) i
      · refine ⟨a, Q * Polynomial.X, fun s hs u z => ?_⟩
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, hQ s hs u z,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Fin.append_left]
        simp
        ring
      · have hj' : j' = (0 : Fin 1) := Subsingleton.elim _ _
        subst j'
        refine ⟨a + 1, Q, fun s hs u z => ?_⟩
        rw [hQ s hs u z, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
          Fin.append_left, pow_succ]
        simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        symm
        calc
          _ = s ^ a * (MvPolynomial.eval₂ F.subtype
            (Fin.append ![s, s⁻¹] (Fin.append (fun _ : Fin 1 => z) u)) A * (s * s⁻¹)) := by ring
          _ = _ := by simp [hs]
    · let k : Fin (n + 1) := Fin.addCases (fun _ : Fin 1 => Fin.last n) Fin.castSucc i
      refine ⟨a, Q * Polynomial.C (MvPolynomial.X k), fun s hs u z => ?_⟩
      have hk : Fin.snoc (α := fun _ => K) u z k = Fin.append (fun _ : Fin 1 => z) u i := by
        dsimp only [k]
        refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
        · simp
        · simp
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hQ s hs u z,
        MvPolynomial.eval₂Hom_X', hk, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        Fin.append_right, mul_assoc]

private theorem coeff_clearInverseCoeffs {n : ℕ} (S : Setting M) (P : Poly (2 + (1 + n)))
    (hP : OverBase S P) :
    ∃ (l : ℕ) (I : Finset ℕ) (Q : ℕ → Poly (n + 1)),
      (∀ k ∈ I, Q k ≠ 0) ∧ (∀ k, OverBase S (Q k)) ∧
      ∀ (s : VF M), s ≠ 0 → ∀ (u : Pt n) (z : VF M),
        (∑ k ∈ I, MvPolynomial.eval (Fin.snoc u z) (Q k) * s ^ k) =
          s ^ l * MvPolynomial.eval (Fin.append (pt2 s s⁻¹) (Fin.append (fun _ : Fin 1 => z) u)) P := by
  let F := S.fieldBase.field
  obtain ⟨A, hA⟩ := coeff_overBase_map S P hP
  obtain ⟨l, Q, hQ⟩ := coeff_clearInverse F A
  refine ⟨l, Q.support, fun k => MvPolynomial.map F.subtype (Q.coeff k), ?_, ?_, ?_⟩
  · intro k hk hz
    apply Polynomial.mem_support_iff.mp hk
    apply MvPolynomial.map_injective Subtype.val_injective (f := F.subtype)
    simpa only [map_zero] using hz
  · intro k d
    rw [MvPolynomial.coeff_map]
    exact (S.mem_fieldBase _).mp ((Q.coeff k).coeff d).property
  · intro s hs u z
    have h := hQ s hs u z
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum, MvPolynomial.eval₂_eq_eval_map, hA] at h
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq_eval_map] at h
    exact h


/-- Parameter tuples with two nonzero radius codes form a definable set over the base. -/
private theorem coeffRadii_definable (S : Setting M) (k : ℕ) :
    (S.C.base : Set M).Definable LRV (vfValues '' coeffRadii M k) := by
  have hZ (i : Fin (k + 2)) :
      (UBase S).Definable LRV {z : Fin (k + 2) → M | z i = (0 : VF M).val} :=
    (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ S.zero_mem_base)
  have hDef := (SpecialTransformations.Section8.vfRawUniverse_definable (UBase S) (k + 2)).inter
    ((hZ (Fin.natAdd k 0)).compl.inter (hZ (Fin.natAdd k 1)).compl)
  convert hDef using 1
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun i => (p i).property, fun h => hp.1 (Subtype.ext h), fun h => hp.2 (Subtype.ext h)⟩
  · rintro ⟨hz, h0, h1⟩
    exact ⟨fun i => ⟨z i, hz i⟩,
      ⟨fun h => h0 (congrArg Subtype.val h), fun h => h1 (congrArg Subtype.val h)⟩, rfl⟩

private def coeff_moveParameters (k n : ℕ) : Fin ((k + 2) + (1 + n)) → Fin (2 + (1 + (k + n))) :=
  Fin.addCases
    (Fin.addCases
      (fun i => Fin.natAdd 2 (Fin.natAdd 1 (Fin.castAdd n i)))
      (Fin.castAdd (1 + (k + n))))
    (Fin.addCases
      (fun i => Fin.natAdd 2 (Fin.castAdd (k + n) i))
      (fun i => Fin.natAdd 2 (Fin.natAdd 1 (Fin.natAdd k i))))

omit [M ⊨ Axioms.ACVF] in
private theorem coeff_moveParameters_append {k n : ℕ} (c : Pt k) (re : Pt 2) (d : Pt 1)
    (x : Pt n) :
    Fin.append re (Fin.append d (Fin.append c x)) ∘ coeff_moveParameters k n =
      Fin.append (Fin.append c re) (Fin.append d x) := by
  funext i
  refine Fin.addCases (Fin.addCases (fun j => ?_) (fun j => ?_))
    (Fin.addCases (fun j => ?_) (fun j => ?_)) i <;>
      simp only [coeff_moveParameters, Function.comp_apply, Fin.addCases_left,
        Fin.addCases_right, Fin.append_left, Fin.append_right]

/-- Substituting inverse radius codes and multiplying by a power of the radius gives a
polynomial in the radius with coefficients in the parameter, spatial, and phase variables. -/
private theorem coeff_clear_joint_inverse {k n : ℕ} (S : Setting M)
    (A : Poly ((k + 2) + (1 + n))) (hA : OverBase S A) :
    ∃ (l : ℕ) (I : Finset ℕ) (Q : ℕ → Poly ((k + n) + 1)),
      (∀ j, OverBase S (Q j)) ∧
      ∀ (s : VF M), s ≠ 0 → ∀ (c : Pt k) (x : Pt n) (z : VF M),
        (∑ j ∈ I, MvPolynomial.eval (Fin.snoc (Fin.append c x) z) (Q j) * s ^ j) =
          s ^ l * MvPolynomial.eval
            (Fin.append (Fin.append c (pt2 s s⁻¹)) (Fin.append (fun _ : Fin 1 => z) x)) A := by
  let f := coeff_moveParameters k n
  have hRename : OverBase S (MvPolynomial.rename f A) := by
    obtain ⟨B, hB⟩ := coeff_overBase_map S A hA
    intro d
    rw [← hB, ← MvPolynomial.map_rename, MvPolynomial.coeff_map]
    exact ((MvPolynomial.rename f B).coeff d).property
  obtain ⟨l, I, Q, _, hQ, hEval⟩ := coeff_clearInverseCoeffs S (MvPolynomial.rename f A) hRename
  refine ⟨l, I, Q, hQ, fun s hs c x z => ?_⟩
  rw [hEval s hs, MvPolynomial.eval_rename, coeff_moveParameters_append]


/-- If the coefficients have the same RV values throughout a ball, then so do the original
polynomials evaluated at sufficiently small nonzero named radii and their inverses. -/
private theorem coeff_small_joint_eval {k n N : ℕ} {S U : Setting M}
    (hSU : UBase S ⊆ UBase U) (c : Pt k) (hc : ∀ i, (c i).val ∈ UBase U)
    (A : Fin N → Poly ((k + 2) + (1 + n))) (l : Fin N → ℕ) (I : Fin N → Finset ℕ)
    (Q : Fin N → ℕ → Poly ((k + n) + 1)) (hQ : ∀ i j, OverBase S (Q i j))
    (hEval : ∀ i (s : VF M), s ≠ 0 → ∀ (c : Pt k) (x : Pt n) (z : VF M),
      (∑ j ∈ I i, MvPolynomial.eval (Fin.snoc (Fin.append c x) z) (Q i j) * s ^ j) =
        s ^ l i * MvPolynomial.eval
          (Fin.append (Fin.append c (pt2 s s⁻¹)) (Fin.append (fun _ : Fin 1 => z) x)) (A i))
    (B : Set (Pt n)) (a : Pt n) (ha : ∀ i, (a i).val ∈ UBase U)
    (z : Fin 2 → VF M) (hz : ∀ j, (z j).val ∈ UBase U)
    (hRV : ∀ x ∈ B, ∀ (j : Fin 2) (i : Fin N) (t : ℕ), t ∈ I i →
      rv (MvPolynomial.eval (Fin.snoc (Fin.append c x) (z j)) (Q i t)) =
      rv (MvPolynomial.eval (Fin.snoc (Fin.append c a) (z j)) (Q i t)))
    (r : VF M) (hr : r ≠ 0) (hrU : r.val ∈ UBase U) :
    ∃ s : VF M, s ≠ 0 ∧ s.val ∈ UBase U ∧ Valued.v s ≤ Valued.v r ∧
      ∀ j x, x ∈ B → ∀ i,
        rv (MvPolynomial.eval
          (Fin.append (Fin.append c (pt2 s s⁻¹)) (Fin.append (fun _ : Fin 1 => z j) x)) (A i)) =
        rv (MvPolynomial.eval
          (Fin.append (Fin.append c (pt2 s s⁻¹)) (Fin.append (fun _ : Fin 1 => z j) a)) (A i)) := by
  classical
  let f (ji : Fin 2 × Fin N) (t : ℕ) (x : Pt n) :=
    MvPolynomial.eval (Fin.snoc (Fin.append c x) (z ji.1)) (Q ji.2 t)
  let J (ji : Fin 2 × Fin N) := (I ji.2).filter (fun t => f ji t a ≠ 0)
  have hf (ji : Fin 2 × Fin N) (t : ℕ) (_ : t ∈ J ji) : (f ji t a).val ∈ UBase U :=
    polyEval_mem_base U (Q ji.2 t) (fun d => hSU (hQ ji.2 t d)) _
      (Fin.lastCases (by simpa only [Fin.snoc_last] using hz ji.1)
        (fun i => by simpa only [Fin.snoc_castSucc] using append_mem_base hc ha i))
  have hne (ji : Fin 2 × Fin N) (t : ℕ) (ht : t ∈ J ji) : f ji t a ≠ 0 :=
    (Finset.mem_filter.mp ht).2
  have hRV' (x : Pt n) (hx : x ∈ B) (ji : Fin 2 × Fin N) (t : ℕ) (ht : t ∈ J ji) :
      rv (f ji t x) = rv (f ji t a) :=
    hRV x hx ji.1 ji.2 t (Finset.mem_filter.mp ht).1
  obtain ⟨s, hs, hsU, hsr, hsum⟩ := coeff_small_eval U B a J f hf hne hRV' r hr hrU
  refine ⟨s, hs, hsU, hsr, fun j x hx i => ?_⟩
  have hsum_eq (ji : Fin 2 × Fin N) (u : Pt n)
      (hu : ∀ t ∈ I ji.2, rv (f ji t u) = rv (f ji t a)) :
      (∑ t ∈ J ji, f ji t u * s ^ t) = ∑ t ∈ I ji.2, f ji t u * s ^ t := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hnot
    have ha0 : f ji t a = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨ht, hne⟩)
    have hu0 : f ji t u = 0 :=
      (SpecialTransformations.Section5.rv_eq_zero_iff _).mp ((hu t ht).trans (by rw [ha0]))
    exact mul_eq_zero_of_left hu0 _
  have h := hsum x hx (j, i)
  rw [hsum_eq (j, i) x (hRV x hx j i), hsum_eq (j, i) a (fun _ _ => rfl)] at h
  change rv (∑ t ∈ I i, MvPolynomial.eval (Fin.snoc (Fin.append c x) (z j)) (Q i t) * s ^ t) =
    rv (∑ t ∈ I i, MvPolynomial.eval (Fin.snoc (Fin.append c a) (z j)) (Q i t) * s ^ t) at h
  rw [hEval i s hs c x (z j), hEval i s hs c a (z j)] at h
  exact coeff_rv_cancel_mul (pow_ne_zero _ hs) h


private theorem coeff_fibre_nonzero_definable {n : ℕ} (T : Setting M) (P : Poly n)
    (hP : OverBase T P) :
    (UBase T).Definable LRV (vfValues '' {x | MvPolynomial.eval x P ≠ 0}) := by
  have hzero := coeffPolynomial_zero_definable T P hP
  have hraw := SpecialTransformations.Section8.vfRawUniverse_definable (UBase T) n
  convert hraw.inter hzero.compl using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => (x i).property, ?_⟩
    rintro ⟨y, hy, heq⟩
    exact hx ((vfValues_injective heq) ▸ hy)
  · rintro ⟨hz, hne⟩
    let x : Pt n := fun i => ⟨z i, hz i⟩
    exact ⟨x, fun hx => hne ⟨x, hx, rfl⟩, rfl⟩

private theorem coeff_radiusGamma_definable {k n : ℕ} {S : Setting M}
    (r : Bounded.PullMap (UBase S) (k + n) 1) (c : Pt k)
    (V : Set (Pt n)) (hV : (UBase (ext0 S c)).Definable LRV (vfValues '' V))
    (hr : ∀ x ∈ V, r.θ (Fin.append c x) 0 ≠ 0)
    (γ : (Pt n) → Gamma M)
    (hγ : ∀ x (hx : x ∈ V), γ x = finiteValue (r.θ (Fin.append c x) 0) (hr x hx)) :
    (UBase (ext0 S c)).Definable LRV (vfGammaGraph V γ) := by
  let fill (z : Fin n ⊕ Fin 1 → M) := Fin.append (vfValues c) (z ∘ Sum.inl)
  have hfill : (UBase (ext0 S c)).DefinableMap LRV fill := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [fill, Fin.append_left, vfValues] using
        LRV.definableFun_const (Fin n ⊕ Fin 1) (coord_mem_ext0 (S := S) c j)
    · simpa only [fill, Fin.append_right, Function.comp_apply] using
        (Set.DefinableFun.proj LRV (A := UBase (ext0 S c)) (i := Sum.inl j))
  let rvCoord (z : Fin n ⊕ Fin 1 → M) := z (.inr 0)
  let radCoord (z : Fin n ⊕ Fin 1 → M) := r.codes (fill z) 0
  have hrv : (UBase (ext0 S c)).DefinableFun LRV rvCoord := Set.DefinableFun.proj LRV
  have hrad : (UBase (ext0 S c)).DefinableFun LRV radCoord :=
    ((r.codes_def 0).mono (base_subset_ext0 S c)).comp hfill
  have hv := hV.preimage_comp (Sum.inl : Fin n → Fin n ⊕ Fin 1)
  have hNZ := (GammaParameters.nonzero_rv_definable (UBase (ext0 S c))).preimage_comp
    (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
  have hcomp := (rvCode_compare_definable hrv (rv_scalarCode_definable hrad)).inter
    (rvCode_compare_definable (rv_scalarCode_definable hrad) hrv)
  have hcompare (z : Fin n ⊕ Fin 1 → M) (x : Pt n) (hx : x ∈ V)
      (hcoords : vfValues x = z ∘ Sum.inl) (ht : GammaParameters.NonzeroRV (z (.inr 0))) :
      GammaParameters.codeValue (z (.inr 0)) = γ x ↔
        iLe (z (.inr 0)) (iRv (radCoord z)) ∧ iLe (iRv (radCoord z)) (z (.inr 0)) := by
    let q := r.θ (Fin.append c x) 0
    have hq : q ≠ 0 := hr x hx
    have hval : radCoord z = q.val := by
      have hfill' : fill z = vfValues (Fin.append c x) := by
        unfold fill
        rw [← hcoords]
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [vfValues]
      exact congrFun ((congrArg r.codes hfill').trans (r.codes_eq _)) 0
    have hqNZ : GammaParameters.NonzeroRV (iRv q.val) :=
      ⟨(DiamondIntegral.Section2.rv M q).property,
        fun h => hq ((rv_eq_zero_iff q).mp (Subtype.ext h))⟩
    rw [hval, hγ x hx, ← codeValue_rv_finite q hq, le_antisymm_iff,
      codeValue_le_iff_iLe _ _ ht hqNZ, codeValue_le_iff_iLe _ _ hqNZ ht]
  convert hNZ.inter (hv.inter hcomp) using 1
  ext z
  change (GammaParameters.NonzeroRV (z (.inr 0)) ∧
    ∃ x ∈ V, vfValues x = z ∘ Sum.inl ∧ GammaParameters.codeValue (z (.inr 0)) = γ x) ↔
    GammaParameters.NonzeroRV (z (.inr 0)) ∧
      (z ∘ Sum.inl ∈ vfValues '' V) ∧ iLe (z (.inr 0)) (iRv (radCoord z)) ∧
        iLe (iRv (radCoord z)) (z (.inr 0))
  constructor
  · rintro ⟨ht, x, hx, hcoords, hvalue⟩
    exact ⟨ht, ⟨x, hx, hcoords⟩, (hcompare z x hx hcoords ht).mp hvalue⟩
  · rintro ⟨ht, ⟨x, hx, hcoords⟩, hle⟩
    exact ⟨ht, x, hx, hcoords, (hcompare z x hx hcoords ht).mpr hle⟩


private theorem coeff_stab_from_good_radius {k n : ℕ} {S : Setting M} (c : Pt k)
    (D : Dist (ext0 S c) n) (P : Poly n) (hP : OverBase (ext0 S c) P)
    (r : Bounded.PullMap (UBase S) (k + n) 1)
    (hr : ∀ x, MvPolynomial.eval x P ≠ 0 → r.θ (Fin.append c x) 0 ≠ 0)
    (hsub : ∀ x, MvPolynomial.eval x P ≠ 0 →
      ballV x (r.θ (Fin.append c x) 0) ⊆ {y | MvPolynomial.eval y P ≠ 0})
    (hconst : ∀ x (_ : MvPolynomial.eval x P ≠ 0), ∀ (T : Setting M)
        (hST : UBase (ext0 S c) ⊆ UBase T)
        (a b : Pt n) (ha : ∀ i, (a i).val ∈ UBase T) (hb : ∀ i, (b i).val ∈ UBase T),
        a ∈ ballV x (r.θ (Fin.append c x) 0) → b ∈ ballV x (r.θ (Fin.append c x) 0) →
        ∀ (s : VF M) (hs : s ≠ 0) (hsT : s.val ∈ UBase T),
        Valued.v s ≤ Valued.v (r.θ (Fin.append c x) 0) →
        D.ball T hST b hb (finiteValue s hs) (T.finiteValue_named_of_mem s hs hsT) =
          D.ball T hST a ha (finiteValue s hs) (T.finiteValue_named_of_mem s hs hsT)) :
    ∃ K : D.Stab, K.V = {x | MvPolynomial.eval x P ≠ 0} ∧
      ∀ x (hx : MvPolynomial.eval x P ≠ 0),
        K.p x ≤ max (finiteValue (r.θ (Fin.append c x) 0) (hr x hx)) 1 := by
  classical
  let V : Set (Pt n) := {x | MvPolynomial.eval x P ≠ 0}
  let q (x : Pt n) := r.θ (Fin.append c x) 0
  let γ (x : Pt n) := if hx : x ∈ V then finiteValue (q x) (hr x hx) else 1
  have hγ (x : Pt n) (hx : x ∈ V) : γ x = finiteValue (q x) (hr x hx) :=
    dite_eq_left hx
  have hball (x : Pt n) (hx : x ∈ V) : ballV x (q x) = vfBall x (γ x) := by
    rw [hγ x hx, ballV_eq x (hr x hx)]
  have hγsub (x : Pt n) (hx : x ∈ V) : vfBall x (γ x) ⊆ V :=
    hball x hx ▸ hsub x hx
  have hV := coeff_fibre_nonzero_definable (ext0 S c) P hP
  have hgraph := coeff_radiusGamma_definable r c V hV hr γ hγ
  have hopen : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.mem_of_superset
      ((vfBall_isOpen modelValued_compatible x (γ x)).mem_nhds (mem_vfBall_self x (γ x)))
      (hγsub x hx)
  have hlocal : D.LocalConstOn V γ := by
    intro x hx T hST a b ha hb hax hbx s hs hsT hsγ
    rw [← hball x hx] at hax hbx
    rw [hγ x hx] at hsγ
    exact hconst x hx T hST a b ha hb hax hbx s hs hsT
      ((finiteValue_le_iff _ _ _ _).mp hsγ)
  let K := Dist.Stab.ofLocalConst D V γ hV hopen hgraph hγsub hlocal
  refine ⟨K, rfl, fun x hx => ?_⟩
  rcases Dist.Stab.ofLocalConst_radius D V γ hV hopen hgraph hγsub hlocal x hx with hglb | ⟨_, h1, _⟩
  · have hp : K.p x ≤ γ x := hglb.1 ⟨x, ⟨hx, mem_vfBall_self x (γ x)⟩, rfl⟩
    rw [hγ x hx] at hp
    exact hp.trans (le_max_left _ _)
  · change K.p x = 1 at h1
    rw [h1]
    exact le_max_right _ _


/-- Conditional on LemmaU1 M and SpecHK.Lemma810 M, a jointly presented family of distributions
has fibrewise stabilizations on complements of nonzero named polynomials. The exceptional set
and an upper bound on the stabilization radii are jointly definable in the parameters and points. -/
theorem theoremU_coeff {k n : ℕ} (hU1 : LemmaU1 M) (h810 : SpecHK.Lemma810 M) (S : Setting M)
    (D' : ∀ c : Fin k → VF M, Dist (ext0 S c) n) (hD' : JointSlices S D') :
    ∃ (P : (Fin k → VF M) → MvPolynomial (Fin n) (VF M)) (K : ∀ c, (D' c).Stab)
      (ρ : Bounded.PullMap (S.C.base : Set M) (k + n) 1),
      (∀ c, P c ≠ 0 ∧ OverBase (ext0 S c) (P c)) ∧
      (∀ c, (K c).V = {x | MvPolynomial.eval x (P c) ≠ 0}) ∧
      (S.C.base : Set M).Definable LRV (vfValues '' {p : Fin (k + n) → VF M |
        MvPolynomial.eval (p ∘ Fin.natAdd k) (P (p ∘ Fin.castAdd n)) = 0}) ∧
      ∀ c x, x ∈ (K c).V → ρ.θ (Fin.append c x) 0 ≠ 0 ∧
        ((K c).p x).val ≤ vfValue (ρ.θ (Fin.append c x) 0) := by
  classical
  obtain ⟨R, hR⟩ := hD'
  obtain ⟨N, A, hA, hCtrl⟩ :=
    R.pointValue_rvControlled (lemmaU1KR_of_iso hU1) (coeffRadii_definable S k)
  choose l I Q hQ hEval using fun i => coeff_clear_joint_inverse S (A i) (hA i)
  obtain ⟨pi, hpi, hpiS, hpos⟩ := S.exists_point_pos
  let J := Σ i : Fin N, {t : ℕ // t ∈ I i}
  let Q' (j : J) := Q j.1 j.2
  obtain ⟨P, r, hP, hzero, hLoc⟩ := coeff_radius_geometry h810 S Q'
    (fun j => hQ j.1 j.2) pi hpiS hpi hpos
  obtain ⟨ρ, hρ⟩ := coeff_bound_radius S r
  have hq (c : Pt k) (x : Pt n) (hx : MvPolynomial.eval x (P c) ≠ 0) :
      r.θ (Fin.append c x) 0 ≠ 0 := (hLoc c x hx).1
  have hK (c : Pt k) : ∃ K : (D' c).Stab,
      K.V = {x | MvPolynomial.eval x (P c) ≠ 0} ∧
      ∀ x (hx : MvPolynomial.eval x (P c) ≠ 0),
        K.p x ≤ max (finiteValue (r.θ (Fin.append c x) 0) (hq c x hx)) 1 := by
    apply coeff_stab_from_good_radius c (D' c) (P c) (hP c).2 r (hq c)
      (fun x hx => (hLoc c x hx).2.1)
    intro x hx T hST a b ha hb haB hbB t ht htT htq
    let q := r.θ (Fin.append c x) 0
    have hpair := coeff_localConst_pairwise R A hCtrl c (D' c)
      (fun s hs => hR c s s⁻¹ hs (inv_ne_zero hs)) x q
    have hNorm := hpair (by
      intro U hSU a ha haB d hd bound hbound hboundU
      have hSU' := (base_subset_ext0 S c).trans hSU
      choose shift hshift using fun j : Fin 2 => (hLoc c x hx).2.2 (d j 0)
      let z (j : Fin 2) := d j 0 + (shift j : VF M) * pi
      have hz (j : Fin 2) : (z j).val ∈ UBase U :=
        coeff_phase_shift_mem hSU' hpiS (hd j 0) (shift j)
      have hRV (u : Pt n) (hu : u ∈ ballV x q) (j : Fin 2) (i : Fin N)
          (t : ℕ) (ht : t ∈ I i) :
          rv (MvPolynomial.eval (Fin.snoc (Fin.append c u) (z j)) (Q i t)) =
          rv (MvPolynomial.eval (Fin.snoc (Fin.append c a) (z j)) (Q i t)) :=
        (hshift j u hu ⟨i, ⟨t, ht⟩⟩).trans (hshift j a haB ⟨i, ⟨t, ht⟩⟩).symm
      obtain ⟨s, hs, hsU, hsb, hsame⟩ := coeff_small_joint_eval hSU' c
        (fun i => hSU (coord_mem_ext0 (S := S) c i)) A l I Q hQ hEval
        (ballV x q) a ha z hz hRV bound hbound hboundU
      exact ⟨s, hs, hsU, hsb, z, hz, fun j => coeff_phase_shift_small hpos (shift j), hsame⟩)
      T hST a b ha hb haB hbB t t ht ht htT htT htq htq
    have hunit : toKCC T (oPow' T n t ht htT) * toKCC T (cPow T n t ht htT) = 1 := by
      rw [← map_mul, oPow'_mul_cPow, map_one]
    have heq := congrArg (fun y => toKCC T (oPow' T n t ht htT) * y) hNorm
    simpa only [← mul_assoc, hunit, one_mul] using heq
  choose K hKV hKbound using hK
  refine ⟨P, K, ρ, hP, hKV, hzero, fun c x hx => ?_⟩
  have hxP : MvPolynomial.eval x (P c) ≠ 0 := by
    simpa only [hKV c, Set.mem_ofPred_eq] using hx
  obtain ⟨hρne, hρval⟩ := hρ (Fin.append c x) (hq c x hxP)
  refine ⟨hρne, ?_⟩
  rw [hρval]
  exact hKbound c x hxP

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.theoremU_coeff
