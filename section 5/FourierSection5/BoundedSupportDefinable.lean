import FourierSection5.BoundedGenericType
import FourierSection5.BoundedInfPiece
import FourierSection5.BoundedVanishRadius

/-!
# Section 5 over `KRC^⋄`: definable neighbourhoods of inessential points and bounded support

Under property (F), vanishing of a ball value is invariant under type and holds on a definable
neighbourhood of the radius and centre tuple. Compactness gives open definable neighbourhoods
of inessential points and open definable supersets of definable sets of such points. The
vanishing-radius partitions then restrict to these sets, and a bound on the support can be
chosen over the original setting.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {n : ℕ}

/-- A definable set covered by definable sets over a common small base has a finite subcover. -/
private theorem exists_finite_definable_cover (T : Setting M) {m : ℕ} {ι : Type}
    (A : Set (Fin m → VF M)) (hA : (T.C.base : Set M).Definable LRV (vfValues '' A))
    (V : ι → Set (Fin m → VF M)) (hV : ∀ i, (T.C.base : Set M).Definable LRV (vfValues '' V i))
    (hcov : ∀ a ∈ A, ∃ i, a ∈ V i) :
    ∃ J : Finset ι, A ⊆ ⋃ i ∈ J, V i := by
  let C : Unit ⊕ ι → Set (Fin m → M) :=
    Sum.elim (fun _ => vfValues '' A) (fun i => (vfValues '' V i)ᶜ)
  have hC (j : Unit ⊕ ι) : (T.C.base : Set M).Definable LRV (C j) := by
    cases j with
    | inl _ => exact hA
    | inr i => exact (hV i).compl
  have hinconsistent (z : Fin m → M) (hz : ∀ j, z ∈ C j) : False := by
    obtain ⟨a, ha, rfl⟩ := hz (.inl ())
    obtain ⟨i, hi⟩ := hcov a ha
    exact hz (.inr i) ⟨a, hi, rfl⟩
  obtain ⟨K, hK⟩ := Escape.type_cover T.C.saturated (T.C.base : Set M) T.C.small C hC
    (fun i : Empty => i.elim) (fun i => i.elim) (fun z hz => (hinconsistent z hz).elim)
  let J := (K.toList.filterMap Sum.getRight?).toFinset
  refine ⟨J, fun a ha => ?_⟩
  by_contra hn
  obtain ⟨i, -⟩ := hK (vfValues a) (by
    intro j hj
    cases j with
    | inl _ => exact ⟨a, ha, rfl⟩
    | inr i =>
      have hi : i ∈ J := List.mem_toFinset.mpr
        (List.mem_filterMap.mpr ⟨.inr i, Finset.mem_toList.mpr hj, rfl⟩)
      intro hm
      exact hn (Set.mem_iUnion₂.mpr ⟨i, hi, vfValues_injective.mem_set_image.mp hm⟩))
  exact i.elim

omit [M ⊨ Axioms.ACVF] in
private theorem definable_image_biUnion_finset {P : Set M} {m : ℕ} {ι : Type}
    (J : Finset ι) (V : ι → Set (Fin m → VF M))
    (hV : ∀ i, P.Definable LRV (vfValues '' V i)) :
    P.Definable LRV (vfValues '' ⋃ i ∈ J, V i) := by
  simpa only [Set.image_iUnion] using Set.definable_biUnion_finset hV J

/-! ### Vanishing of ball values -/

/-- A definable raw condition restricts to a definable set of valued-field tuples. -/
private theorem definable_vfValues_condition (S : Setting M) {m : ℕ}
    {A : Set (Fin m → M)} (hA : (S.C.base : Set M).Definable LRV A) :
    (S.C.base : Set M).Definable LRV (vfValues '' (vfValues ⁻¹' A)) := by
  rw [Set.image_preimage_eq_inter_range, ← Set.image_univ]
  exact hA.inter (vf_univ_definable _)

private theorem vfValues_nonzero_coord_definable (S : Setting M) {m : ℕ} (i : Fin m) :
    (S.C.base : Set M).Definable LRV (vfValues '' {z : Fin m → VF M | z i ≠ 0}) := by
  convert definable_vfValues_condition S
    ((Set.DefinableFun.proj LRV (i := i)).ofPred_eq_const S.zero_mem_base).compl using 2
  ext z
  exact not_congr Subtype.ext_iff

private theorem exists_inverse_parameter_descent (S : Setting M) {m : ℕ} (t : VF M) (ht : t ≠ 0)
    {V : Set (Fin m → VF M)} (hV : ((sce S t t⁻¹).C.base : Set M).Definable LRV (vfValues '' V)) :
    ∃ W : Set (Fin (m + 1) → VF M), (S.C.base : Set M).Definable LRV (vfValues '' W) ∧
      ∀ z, z ∈ V ↔ Fin.snoc (α := fun _ => VF M) z t ∈ W := by
  obtain ⟨Ψ, hΨ, hmem⟩ := exists_descent S (pt2 t t⁻¹) hV
  let i := Fin.natAdd m (0 : Fin 2)
  let j := Fin.natAdd m (1 : Fin 2)
  let A : Set (Fin (m + 2) → M) :=
    (vfValues '' Ψ) ∩ {q | iVFMul (q i) (q j) = (1 : VF M).val}
  let π (q : Fin (m + 2) → M) := q ∘ Fin.castSucc
  have hm : (S.C.base : Set M).DefinableFun LRV (fun q : Fin (m + 2) → M => iVFMul (q i) (q j)) :=
    ((Set.DefinableFun.fun_symbol (L := LRV) (M := M) Fn.vfMul).of_empty).comp
      (g := fun q => ![q i, q j]) (fun k => by fin_cases k <;> exact Set.DefinableFun.proj LRV)
  have hA : (S.C.base : Set M).Definable LRV A := hΨ.inter (hm.ofPred_eq_const S.one_mem_base)
  refine ⟨vfValues ⁻¹' (π '' A), definable_vfValues_condition S (hA.image_comp Fin.castSucc), ?_⟩
  intro z
  have hπ : π (vfValues (Fin.append z (pt2 t t⁻¹))) = vfValues (Fin.snoc (α := fun _ => VF M) z t) := by
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · change vfValues (Fin.append z (pt2 t t⁻¹)) i = (Fin.snoc (α := fun _ => VF M) z t (Fin.last m)).val
      simp [i, vfValues, pt2]
    · change vfValues (Fin.append z (pt2 t t⁻¹)) (Fin.castAdd 2 l) =
        (Fin.snoc (α := fun _ => VF M) z t l.castSucc).val
      simp [vfValues]
  refine (hmem z).trans ⟨?_, ?_⟩
  · intro hz
    refine ⟨_, ⟨⟨_, hz, rfl⟩, ?_⟩, hπ⟩
    change iVFMul (vfValues (Fin.append z (pt2 t t⁻¹)) i)
      (vfValues (Fin.append z (pt2 t t⁻¹)) j) = _
    simpa [i, j, vfValues, pt2] using congrArg (fun u : VF M => u.val) (mul_inv_cancel₀ ht)
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hmul⟩, he⟩
    have hi : w i = t := by
      apply Subtype.ext
      have hlast := congrFun he (Fin.last m)
      change (w i).val = (Fin.snoc (α := fun _ => VF M) z t (Fin.last m)).val at hlast
      simpa only [Fin.snoc_last] using hlast
    have hj : w j = t⁻¹ := by
      have hprod : w i * w j = 1 := Subtype.ext hmul
      rw [hi] at hprod
      calc
        w j = t⁻¹ * (t * w j) := by rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
        _ = t⁻¹ := by rw [hprod, mul_one]
    have hEq : w = Fin.append z (pt2 t t⁻¹) := by
      funext k
      refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · rw [Fin.append_left]
        apply Subtype.ext
        have hcoord := congrFun he l.castSucc
        change (w (Fin.castAdd 2 l)).val = (Fin.snoc (α := fun _ => VF M) z t l.castSucc).val at hcoord
        simpa only [Fin.snoc_castSucc] using hcoord
      · fin_cases l
        · simpa [i, pt2] using hi
        · simpa [j, pt2] using hj
    rwa [← hEq]

private theorem Dist.exists_ballZero_genericFibre (hF : PropertyF M) (D : Dist S n) {c t : VF M}
    {x : Fin n → VF M} (ht : GenericOver (ext0 S (Fin.append (fun _ : Fin 1 => c) x)) t)
    (h : D.BallZero c x) :
    ∃ Ψ : Set (Fin ((1 + n) + 1) → VF M), (S.C.base : Set M).Definable LRV (vfValues '' Ψ) ∧
      Fin.append (fun _ : Fin 1 => c) x ∈ genericFibre Ψ ∧
      ∀ (d : VF M) (y : Fin n → VF M), d ≠ 0 →
        GenericOver (ext0 S (Fin.append (fun _ : Fin 1 => d) y)) t →
        Fin.append (fun _ : Fin 1 => d) y ∈ genericFibre Ψ → D.BallZero d y := by
  obtain ⟨f, hf⟩ := D.exists_infPiece (genericInjective_of_propertyF hF) t ht.1
  obtain ⟨V, hV, hzV, hzero⟩ := hF (sce S t t⁻¹) (1 + n) f _ ((hf c x h.1 ht).mpr h)
  obtain ⟨Ψ, hΨ, hmem⟩ := exists_inverse_parameter_descent S t ht.1 hV
  refine ⟨Ψ, hΨ, (snoc_mem_iff_genericFibre S hΨ _ ht).mp ((hmem _).mp hzV), ?_⟩
  intro d y hd hty hy
  exact (hf d y hd hty).mp (hzero _ ((hmem _).mpr ((snoc_mem_iff_genericFibre S hΨ _ hty).mpr hy)))

private theorem Dist.ballZero_of_sameType (hF : PropertyF M) (D : Dist S n) {c c' : VF M}
    {x x' : Fin n → VF M}
    (h : SameType S (Fin.append (fun _ : Fin 1 => c) x) (Fin.append (fun _ : Fin 1 => c') x'))
    (hc' : c' ≠ 0) (hz : D.BallZero c x) : D.BallZero c' x' := by
  let z := Fin.append (fun _ : Fin 1 => c) x
  let z' := Fin.append (fun _ : Fin 1 => c') x'
  let w := Fin.append z z'
  obtain ⟨t, ht⟩ := exists_genericOver (ext0 S w)
  have ht₁ : GenericOver (ext0 S z) t := ht.mono (ext0_left_le z z')
  have ht₂ : GenericOver (ext0 S z') t := ht.mono (ext0_right_le z z')
  obtain ⟨Ψ, hΨ, hzΨ, hΨzero⟩ := D.exists_ballZero_genericFibre hF ht₁ hz
  exact hΨzero c' x' hc' ht₂ ((h _ (genericFibre_definable S hΨ)).mp hzΨ)

theorem Dist.ballZero_iff_of_sameType (hF : PropertyF M) (D : Dist S n) {c c' : VF M} {x x' : Fin n → VF M}
    (h : SameType S (Fin.append (fun _ : Fin 1 => c) x) (Fin.append (fun _ : Fin 1 => c') x'))
    (hc : c ≠ 0) (hc' : c' ≠ 0) : D.BallZero c x ↔ D.BallZero c' x' :=
  ⟨D.ballZero_of_sameType hF h hc', D.ballZero_of_sameType hF h.symm hc⟩

omit [M ⊨ Axioms.ACVF] in
private theorem append_radius_center (w : Fin (1 + n) → VF M) :
    Fin.append (fun _ : Fin 1 => w (Fin.castAdd n 0)) (fun i => w (Fin.natAdd 1 i)) = w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.eq_zero j, Fin.append_left]
  · rw [Fin.append_right]

theorem Dist.exists_definable_ballZero (hF : PropertyF M) (D : Dist S n) {c : VF M} {x : Fin n → VF M}
    (h : D.BallZero c x) :
    ∃ Θ : Set (Fin (1 + n) → VF M), (S.C.base : Set M).Definable LRV (vfValues '' Θ) ∧
      Fin.append (fun _ : Fin 1 => c) x ∈ Θ ∧
      ∀ (c' : VF M) (x' : Fin n → VF M), Fin.append (fun _ : Fin 1 => c') x' ∈ Θ → D.BallZero c' x' := by
  let z := Fin.append (fun _ : Fin 1 => c) x
  let j : Fin (1 + n) := Fin.castAdd n (0 : Fin 1)
  let N : Set (Fin (1 + n) → VF M) := {w | w j ≠ 0}
  have hN : (S.C.base : Set M).Definable LRV (vfValues '' N) :=
    vfValues_nonzero_coord_definable S j
  obtain ⟨t, ht⟩ := exists_genericOver (ext0 S z)
  obtain ⟨Ψ, hΨ, hzΨ, hΨzero⟩ := D.exists_ballZero_genericFibre hF ht h
  refine ⟨genericFibre Ψ ∩ N, ?_, ⟨hzΨ, ?_⟩, ?_⟩
  · rw [Set.image_inter vfValues_injective]
    exact (genericFibre_definable S hΨ).inter hN
  · simpa only [N, j, Set.mem_ofPred_eq, Fin.append_left] using h.1
  · intro c' x' hw
    let w := Fin.append (fun _ : Fin 1 => c') x'
    have hc' : c' ≠ 0 := by simpa only [w, N, j, Set.mem_ofPred_eq, Fin.append_left] using hw.2
    obtain ⟨w', htype, hgt, hw't⟩ :=
      exists_sameType_realization S hΨ hw.1 (ht.mono (base_subset_ext0 S z))
    have hw' : w' ∈ genericFibre Ψ := (snoc_mem_iff_genericFibre S hΨ w' hgt).mp hw't
    have hc'' : w' j ≠ 0 := (htype N hN).mpr hw.2
    have he := append_radius_center w'
    have hz' := hΨzero (w' j) (fun i => w' (Fin.natAdd 1 i)) hc'' (he.symm ▸ hgt) (he.symm ▸ hw')
    exact (D.ballZero_iff_of_sameType hF (he.symm ▸ htype) hc'' hc').mp hz'

/-! ### Open definable neighbourhoods and partitions -/

private abbrev BallZeroTubeIndex (n : ℕ) := (Fin n ⊕ Fin 1) ⊕ Fin (1 + n)

private def ballZeroTubeRaw (n : ℕ) : Set (BallZeroTubeIndex n → M) :=
  {q | (iVF (q (.inr 0)) ∧ q (.inr 0) ≠ (0 : VF M).val) ∧
    iLe (iRv (q (.inl (.inr 0)))) (iRv (q (.inr 0))) ∧
    Sum.elim (Sum.elim (fun i => q (.inl (.inl i))) (fun i => q (.inr (Fin.natAdd 1 i))))
      (fun _ : Fin 1 => iRv (q (.inl (.inr 0)))) ∈ rawGammaBallRelation n}

private theorem definable_nonzero_vf_at (T : Setting M) {ι : Type} (i : ι) :
    (T.C.base : Set M).Definable LRV {q : ι → M | iVF (q i) ∧ q i ≠ (0 : VF M).val} := by
  have h : (T.C.base : Set M).Definable LRV {q : Fin 1 → M | iVF (q 0)} := by
    simpa only [SpecialTransformations.Section8.vfRawUniverse, Fin.forall_fin_one] using
      SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) 1
  exact (h.preimage_comp (fun _ => i)).inter
    ((Set.DefinableFun.proj LRV (i := i)).ofPred_eq_const T.zero_mem_base).compl

private theorem ballZeroTubeRaw_definable (T : Setting M) :
    (T.C.base : Set M).Definable LRV (ballZeroTubeRaw (M := M) n) := by
  let P : Set M := T.C.base
  let iρ : BallZeroTubeIndex n := .inl (.inr 0)
  let ic : BallZeroTubeIndex n := .inr 0
  have hr (i : BallZeroTubeIndex n) :
      P.DefinableFun LRV (fun q : BallZeroTubeIndex n → M => iRv (q i)) :=
    DiamondIntegral.Section6.rv_scalarCode_definable (Set.DefinableFun.proj LRV (i := i))
  have hm : P.DefinableMap LRV (fun q : BallZeroTubeIndex n → M =>
      Sum.elim (Sum.elim (fun i => q (.inl (.inl i))) (fun i => q (.inr (Fin.natAdd 1 i))))
        (fun _ : Fin 1 => iRv (q iρ))) := by
    rintro ((i | i) | i)
    · exact Set.DefinableFun.proj LRV
    · exact Set.DefinableFun.proj LRV
    · exact hr iρ
  exact (definable_nonzero_vf_at T ic).inter
    ((DiamondIntegral.Section6.rvCode_compare_definable (hr iρ) (hr ic)).inter
      ((rawGammaBallRelation_definable P n).preimage_map hm))

private def ballZeroTube (a : Fin n → VF M) (ρ : VF M) (hρ : ρ ≠ 0) :
    Set (Fin (1 + n) → VF M) :=
  {z | ∃ c : VF M, ∃ x : Fin n → VF M, x ∈ vfBall a (finiteValue ρ hρ) ∧
    c ≠ 0 ∧ vfValue ρ ≤ vfValue c ∧ Fin.append (fun _ : Fin 1 => c) x = z}

omit [M ⊨ Axioms.ACVF] in
private theorem vfValues_ballZero_append (c : VF M) (x : Fin n → VF M) :
    vfValues (Fin.append (fun _ : Fin 1 => c) x) = Fin.append (fun _ : Fin 1 => c.val) (vfValues x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [vfValues, Fin.append_left]
  · simp only [vfValues, Fin.append_right]

private theorem ballZeroTubeRaw_iff (a : Fin n → VF M) (ρ : VF M) (hρ : ρ ≠ 0)
    (z : Fin (1 + n) → M) :
    Sum.elim (Sum.elim (vfValues a) (fun _ : Fin 1 => ρ.val)) z ∈ ballZeroTubeRaw n ↔
      z ∈ vfValues '' ballZeroTube a ρ hρ := by
  have hrNZ : GammaParameters.NonzeroRV (iRv ρ.val) :=
    ⟨(rv M ρ).property, fun h => hρ ((rv_eq_zero_iff ρ).mp (Subtype.ext h))⟩
  have hle (c : VF M) : iLe (iRv ρ.val) (iRv c.val) ↔ vfValue ρ ≤ vfValue c :=
    (Values.vrv_le_iff (rv M ρ) (rv M c)).symm
  have hball (x : Fin n → VF M) :
      Sum.elim (Sum.elim (vfValues a) (vfValues x)) (fun _ : Fin 1 => iRv ρ.val) ∈
        rawGammaBallRelation n ↔ x ∈ vfBall a (finiteValue ρ hρ) := by
    rw [rawGammaBallRelation_iff _ _ _ hrNZ, codeValue_rv_finite _ hρ]
  constructor
  · rintro ⟨⟨hcVF, hc0⟩, hc, hx⟩
    change Sum.elim (Sum.elim (vfValues a) (fun i => z (Fin.natAdd 1 i)))
      (fun _ : Fin 1 => iRv ρ.val) ∈ rawGammaBallRelation n at hx
    have hxVF : ∀ i, iVF (z (Fin.natAdd 1 i)) := hx.2.2.1
    let c : VF M := ⟨z 0, hcVF⟩
    let x : Fin n → VF M := fun i => ⟨z (Fin.natAdd 1 i), hxVF i⟩
    refine ⟨Fin.append (fun _ : Fin 1 => c) x,
      ⟨c, x, (hball x).mp hx, fun e => hc0 (congrArg Subtype.val e), (hle c).mp hc, rfl⟩, ?_⟩
    rw [vfValues_ballZero_append]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.eq_zero j]
      rfl
    · rw [Fin.append_right]
      rfl
  · rintro ⟨_, ⟨c, x, hx, hc, hρc, rfl⟩, rfl⟩
    rw [vfValues_ballZero_append]
    have hcval : Fin.append (fun _ : Fin 1 => c.val) (vfValues x) (0 : Fin (1 + n)) = c.val :=
      Fin.append_left _ _ (0 : Fin 1)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · change iVF (Fin.append (fun _ : Fin 1 => c.val) (vfValues x) 0)
      rw [hcval]
      exact c.property
    · change Fin.append (fun _ : Fin 1 => c.val) (vfValues x) 0 ≠ _
      rw [hcval]
      exact fun e => hc (Subtype.ext e)
    · change iLe (iRv ρ.val) (iRv (Fin.append (fun _ : Fin 1 => c.val) (vfValues x) 0))
      rw [hcval]
      exact (hle c).mpr hρc
    · change Sum.elim (Sum.elim (vfValues a)
        (fun i => Fin.append (fun _ : Fin 1 => c.val) (vfValues x) (Fin.natAdd 1 i)))
        (fun _ : Fin 1 => iRv ρ.val) ∈ rawGammaBallRelation n
      simpa only [Fin.append_right] using (hball x).mpr hx

private theorem ballZeroTube_definable (T : Setting M) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (ρ : VF M) (hρ : ρ ≠ 0)
    (hρT : ρ.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' ballZeroTube a ρ hρ) := by
  have hm : (T.C.base : Set M).DefinableMap LRV (fun z : Fin (1 + n) → M =>
      Sum.elim (Sum.elim (vfValues a) (fun _ : Fin 1 => ρ.val)) z) := by
    rintro ((i | i) | i)
    · exact LRV.definableFun_const _ (ha i)
    · exact LRV.definableFun_const _ hρT
    · exact Set.DefinableFun.proj LRV
  convert (ballZeroTubeRaw_definable T).preimage_map hm using 1
  exact Set.ext fun z => (ballZeroTubeRaw_iff a ρ hρ z).symm

-- Both the open locus and the unary bad-radius set use the same definable failure relation.
private def ballZeroTubeFailure (W : Set (Fin (1 + n) → VF M)) :
    Set ((Fin n ⊕ Fin 1) → M) :=
  {p | ∃ z : Fin (1 + n) → M, Sum.elim p z ∈ ballZeroTubeRaw n ∧ z ∉ vfValues '' W}

private theorem ballZeroTubeFailure_definable (T : Setting M) {W : Set (Fin (1 + n) → VF M)}
    (hW : (T.C.base : Set M).Definable LRV (vfValues '' W)) :
    (T.C.base : Set M).Definable LRV (ballZeroTubeFailure W) :=
  ((ballZeroTubeRaw_definable T).inter (hW.preimage_comp Sum.inr).compl).exists_of_finite

private theorem ballZeroTubeFailure_iff (W : Set (Fin (1 + n) → VF M))
    (a : Fin n → VF M) (ρ : VF M) (hρ : ρ ≠ 0) :
    Sum.elim (vfValues a) (fun _ : Fin 1 => ρ.val) ∈ ballZeroTubeFailure W ↔
      ¬ ballZeroTube a ρ hρ ⊆ W := by
  change (∃ z : Fin (1 + n) → M,
    Sum.elim (Sum.elim (vfValues a) (fun _ : Fin 1 => ρ.val)) z ∈ ballZeroTubeRaw n ∧
      z ∉ vfValues '' W) ↔ _
  simp_rw [ballZeroTubeRaw_iff a ρ hρ]
  rw [Set.not_subset]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    exact ⟨z, hz, fun hW => h ⟨z, hW, rfl⟩⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨vfValues z, ⟨z, hz, rfl⟩, fun hW => h (vfValues_injective.mem_set_image.mp hW)⟩

private def ballZeroTubeOpen (W : Set (Fin (1 + n) → VF M)) : Set (Fin n → VF M) :=
  {b | ∃ (ρ : VF M) (hρ : ρ ≠ 0), ballZeroTube b ρ hρ ⊆ W}

private theorem ballZeroTubeOpen_definable (T : Setting M) {W : Set (Fin (1 + n) → VF M)}
    (hW : (T.C.base : Set M).Definable LRV (vfValues '' W)) :
    (T.C.base : Set M).Definable LRV (vfValues '' ballZeroTubeOpen W) := by
  have hd := (vf_univ_definable (n := n) (T.C.base : Set M)).inter
    (((definable_nonzero_vf_at T (.inr 0 : Fin n ⊕ Fin 1)).inter
      (ballZeroTubeFailure_definable T hW).compl).exists_of_finite)
  convert hd using 1
  ext z
  constructor
  · rintro ⟨b, ⟨ρ, hρ, hsub⟩, rfl⟩
    exact ⟨⟨b, Set.mem_univ _, rfl⟩, fun _ => ρ.val,
      ⟨ρ.property, fun h => hρ (Subtype.ext h)⟩,
      fun h => (ballZeroTubeFailure_iff W b ρ hρ).mp h hsub⟩
  · rintro ⟨⟨b, -, rfl⟩, r, ⟨hr, hr0⟩, h⟩
    let ρ : VF M := ⟨r 0, hr⟩
    have hρ : ρ ≠ 0 := fun e => hr0 (congrArg Subtype.val e)
    have he : r = fun _ => ρ.val := funext fun i => Fin.eq_zero i ▸ rfl
    rw [he] at h
    exact ⟨b, ⟨ρ, hρ, by
      by_contra hn
      exact h ((ballZeroTubeFailure_iff W b ρ hρ).mpr hn)⟩, rfl⟩

private theorem ballZeroTube_subset {a b : Fin n → VF M} {ρ σ : VF M} {hρ : ρ ≠ 0} {hσ : σ ≠ 0}
    (hb : b ∈ vfBall a (finiteValue ρ hρ)) (hρσ : vfValue ρ ≤ vfValue σ) :
    ballZeroTube b σ hσ ⊆ ballZeroTube a ρ hρ := by
  rintro _ ⟨c, x, hx, hc, hσc, rfl⟩
  exact ⟨c, x, vfBall_trans hb hρσ hx, hc, hρσ.trans hσc, rfl⟩

private theorem ballZeroTubeOpen_isOpen (W : Set (Fin (1 + n) → VF M)) :
    IsOpen (ballZeroTubeOpen W) := by
  rw [isOpen_iff_mem_nhds]
  rintro b ⟨ρ, hρ, hW⟩
  exact Filter.mem_of_superset (vfBall_mem_nhds modelValued_compatible b (finiteValue ρ hρ))
    (fun _ hx => ⟨ρ, hρ, (ballZeroTube_subset hx le_rfl).trans hW⟩)

private def ballZeroBadRadius (W : Set (Fin (1 + n) → VF M)) (b : Fin n → VF M) :
    Set (Fin 1 → VF M) :=
  {r | ∃ hr : r 0 ≠ 0, ¬ ballZeroTube b (r 0) hr ⊆ W}

private theorem ballZeroBadRadius_definable (T : Setting M) {W : Set (Fin (1 + n) → VF M)}
    (hW : (T.C.base : Set M).Definable LRV (vfValues '' W)) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' ballZeroBadRadius W b) := by
  have hm : (T.C.base : Set M).DefinableMap LRV (fun r : Fin 1 → M => Sum.elim (vfValues b) r) := by
    rintro (i | i)
    · exact LRV.definableFun_const _ (hb i)
    · exact Set.DefinableFun.proj LRV
  convert (definable_nonzero_vf_at T (0 : Fin 1)).inter
    ((ballZeroTubeFailure_definable T hW).preimage_map hm) using 1
  ext r
  constructor
  · rintro ⟨s, ⟨hs, hbad⟩, rfl⟩
    have he : vfValues s = fun _ => (s 0).val := funext fun i => Fin.eq_zero i ▸ rfl
    refine ⟨⟨(s 0).property, fun h => hs (Subtype.ext h)⟩, ?_⟩
    change Sum.elim (vfValues b) (vfValues s) ∈ ballZeroTubeFailure W
    rw [he]
    exact (ballZeroTubeFailure_iff W b (s 0) hs).mpr hbad
  · rintro ⟨⟨hr, hr0⟩, hbad⟩
    let s : VF M := ⟨r 0, hr⟩
    have hs : s ≠ 0 := fun e => hr0 (congrArg Subtype.val e)
    have he : r = fun _ => s.val := funext fun i => Fin.eq_zero i ▸ rfl
    change Sum.elim (vfValues b) r ∈ ballZeroTubeFailure W at hbad
    rw [he]
    exact ⟨fun _ => s, ⟨hs, (ballZeroTubeFailure_iff W b s hs).mp (he ▸ hbad)⟩, rfl⟩

private theorem ballZeroTube_exists_named (T : Setting M) {W : Set (Fin (1 + n) → VF M)}
    (hW : (T.C.base : Set M).Definable LRV (vfValues '' W)) (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)) (h : b ∈ ballZeroTubeOpen W) :
    ∃ (u : VF M) (hu : u ≠ 0), Bounded.GammaNamed (T.C.base : Set M) (finiteValue u hu) ∧
      ballZeroTube b u hu ⊆ W := by
  let A := ballZeroBadRadius W b
  obtain ⟨ρ, hρ, hw⟩ := h
  have hval (r : Fin 1 → VF M) (hr : r 0 ≠ 0) : vminG r = finiteValue (r 0) hr :=
    vminG_eq hr (fun i => by rw [Fin.eq_zero i])
  have hg (u : VF M) (hu : u ≠ 0) (hρu : vfValue ρ ≤ vfValue u) :
      ballZeroTube b u hu ⊆ W :=
    (ballZeroTube_subset (mem_vfBall_self b _) hρu).trans hw
  by_cases hne : A.Nonempty
  · let N : Set (Fin 1 → VF M) := {r | r ≠ 0}
    have hAN : A ⊆ N := fun r hr h0 => hr.choose (congrFun h0 0)
    have hgraph : (T.C.base : Set M).Definable LRV (vfGammaGraph A vminG) := by
      rw [FourierSection4.Bdd.vfGammaGraph_restrict N A hAN vminG, vminGraph_eq]
      exact (vminRaw_definable _ T.zero_mem_base).inter
        ((ballZeroBadRadius_definable T hW b hb).preimage_comp Sum.inl)
    have hbdd : BddAbove (vminG '' A) := by
      refine ⟨finiteValue ρ hρ, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨hr0, hbad⟩ := hr
      rw [hval r hr0]
      apply le_of_not_ge
      exact fun hle => hbad (hg (r 0) hr0 hle)
    obtain ⟨β, hβ, hbound⟩ := exists_named_bound T.C.model00 T.hc hgraph hne hbdd
    obtain ⟨u, hu, -, hNamed, hlt⟩ := T.exists_point_above β hβ
    refine ⟨u, hu, hNamed, ?_⟩
    by_contra hn
    have hle := hbound (fun _ => u) ⟨hu, hn⟩
    rw [hval (fun _ => u) hu] at hle
    exact (not_le_of_gt hlt) hle
  · refine ⟨1, one_ne_zero, T.finiteValue_named_of_mem 1 one_ne_zero T.one_mem_base, ?_⟩
    by_contra hn
    exact hne ⟨(fun _ => 1), ⟨one_ne_zero, hn⟩⟩
/-- Every inessential point has an open neighbourhood of inessential points definable over `S`. -/
theorem Dist.exists_open_definable_inessential (hF : PropertyF M) (D : Dist S n) (a : Fin n → VF M)
    (ha : ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ O : Set (Fin n → VF M), (S.C.base : Set M).Definable LRV (vfValues '' O) ∧ IsOpen O ∧ a ∈ O ∧
      ∀ b ∈ O, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S b).C.base : Set M) γ ∧ D.VanishesNear b γ := by
  obtain ⟨γ, hγ, hva⟩ := ha
  let T := ext0 S a
  obtain ⟨ρ, hρ, hρT, -, hγρ⟩ := T.exists_point_above γ hγ
  let K := ballZeroTube a ρ hρ
  let I := {Θ : Set (Fin (1 + n) → VF M) // (S.C.base : Set M).Definable LRV (vfValues '' Θ) ∧
    ∀ (c : VF M) (x : Fin n → VF M), Fin.append (fun _ : Fin 1 => c) x ∈ Θ → D.BallZero c x}
  let V : I → Set (Fin (1 + n) → VF M) := Subtype.val
  have hcov : ∀ z ∈ K, ∃ i, z ∈ V i := by
    rintro _ ⟨c, x, hx, hc, hρc, rfl⟩
    have hγρ' : γ ≤ finiteValue ρ hρ := hγρ.le
    have hzero := D.ballZero_of_vanishesNear hva (vfBall_anti hγρ' hx) hc (hγρ.le.trans hρc)
    obtain ⟨Θ, hΘ, hz, hBall⟩ := D.exists_definable_ballZero hF hzero
    exact ⟨⟨Θ, hΘ, hBall⟩, hz⟩
  obtain ⟨J, hJ⟩ := exists_finite_definable_cover T K
    (ballZeroTube_definable T a (coord_mem_ext0 (S := S) a) ρ hρ hρT) V
    (fun i => i.property.1.mono (base_subset_ext0 S a)) hcov
  let W := ⋃ i ∈ J, V i
  have hW : (S.C.base : Set M).Definable LRV (vfValues '' W) :=
    definable_image_biUnion_finset J V (fun i => i.property.1)
  refine ⟨ballZeroTubeOpen W, ballZeroTubeOpen_definable S hW, ballZeroTubeOpen_isOpen W, ⟨ρ, hρ, hJ⟩, ?_⟩
  intro b hb
  obtain ⟨u, hu, huN, hsub⟩ := ballZeroTube_exists_named (ext0 S b) (hW.mono (base_subset_ext0 S b))
    b (coord_mem_ext0 (S := S) b) hb
  refine ⟨finiteValue u hu, huN, D.vanishesNear_of_ballZero b _ (fun x hx c hc huc => ?_)⟩
  obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.mp (hsub ⟨c, x, hx, hc, huc, rfl⟩)
  exact i.property.2 c x hi

/-- A definable set of inessential points lies in an open set of inessential points definable over `S`. -/
theorem Dist.exists_open_definable_superset (hF : PropertyF M) (D : Dist S n) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (A : Set (Fin n → VF M))
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A))
    (h : ∀ a ∈ A, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ A' : Set (Fin n → VF M), (S.C.base : Set M).Definable LRV (vfValues '' A') ∧ IsOpen A' ∧ A ⊆ A' ∧
      ∀ b ∈ A', ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S b).C.base : Set M) γ ∧ D.VanishesNear b γ := by
  let I := {O : Set (Fin n → VF M) // (S.C.base : Set M).Definable LRV (vfValues '' O) ∧ IsOpen O ∧
    ∀ b ∈ O, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S b).C.base : Set M) γ ∧ D.VanishesNear b γ}
  let V : I → Set (Fin n → VF M) := Subtype.val
  have hcov (a : Fin n → VF M) (ha : a ∈ A) : ∃ i, a ∈ V i := by
    obtain ⟨O, hO, hOpen, haO, hVanish⟩ := D.exists_open_definable_inessential hF a (h a ha)
    exact ⟨⟨O, hO, hOpen, hVanish⟩, haO⟩
  obtain ⟨J, hJ⟩ := exists_finite_definable_cover T A hA V
    (fun i => i.property.1.mono hST) hcov
  refine ⟨⋃ i ∈ J, V i, definable_image_biUnion_finset J V (fun i => i.property.1), ?_, hJ, ?_⟩
  · exact isOpen_iUnion fun i => isOpen_iUnion fun _ => i.property.2.1
  · intro b hb
    obtain ⟨i, -, hbi⟩ := Set.mem_iUnion₂.mp hb
    exact i.property.2.2 b hbi

/-- The vanishing-radius partition on an open definable superset restricts to the given set. -/
theorem Dist.exists_iota_of_definable (hF : PropertyF M) (D : Dist S n) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (A : Set (Fin n → VF M))
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A))
    (h : ∀ a ∈ A, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ p : (Fin n → VF M) → Gamma M,
      (T.C.base : Set M).Definable LRV (vfGammaGraph A p) ∧ IsOpenDiscPartition A p ∧
      ∀ a ∈ A, D.VanishesNear a (p a) := by
  obtain ⟨A', hA', hOpen, hAA', hVanish⟩ := D.exists_open_definable_superset hF T hST A hA h
  obtain ⟨p, hp, hpart, -, hpVanish⟩ := Dist.exists_iota T A' (hA'.mono hST) hOpen hVanish
  refine ⟨p, ?_, fun a ha x hx hxa => hpart a (hAA' ha) x (hAA' hx) hxa, fun a ha => hpVanish a (hAA' ha)⟩
  rw [vfGammaGraph_restrict_of_subset hAA']
  exact hp.inter (hA.preimage_comp Sum.inl)

/-- On a closed bounded definable set of inessential points, the partition has a named upper bound. -/
theorem Dist.exists_iota_of_definable_bounded (hF : PropertyF M) (D : Dist S n) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (A : Set (Fin n → VF M))
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A)) (hcl : IsClosed A)
    (hbd : ∃ γ : Gamma M, ∀ x ∈ A, ∀ i, γ.val ≤ vfValue (x i))
    (h : ∀ a ∈ A, ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    ∃ p : (Fin n → VF M) → Gamma M,
      (T.C.base : Set M).Definable LRV (vfGammaGraph A p) ∧ IsOpenDiscPartition A p ∧
      (∀ a ∈ A, D.VanishesNear a (p a)) ∧
      ∃ β : Gamma M, Bounded.GammaNamed (T.C.base : Set M) β ∧ ∀ a ∈ A, p a ≤ β := by
  obtain ⟨A', hA', hOpen, hAA', hVanish⟩ := D.exists_open_definable_superset hF T hST A hA h
  obtain ⟨p, hp, hpart, -, hpVanish, hbound⟩ :=
    Dist.exists_iota_bounded T A A' hAA' hA (hA'.mono hST) hOpen hcl hbd hVanish
  refine ⟨p, ?_, fun a ha x hx hxa => hpart a (hAA' ha) x (hAA' hx) hxa,
    fun a ha => hpVanish a (hAA' ha), hbound⟩
  rw [vfGammaGraph_restrict_of_subset hAA']
  exact hp.inter (hA.preimage_comp Sum.inl)

/-! ### Bounded support -/

open DiamondIntegral.Section6 in
private theorem cBall0_finiteValue_definable (T : Setting M) {e : VF M} (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' (cBall0 (finiteValue e he) : Set (Fin n → VF M))) := by
  have hi (i : Fin n) : (T.C.base : Set M).Definable LRV {z : Fin n → M | iLe (iRv e.val) (iRv (z i))} :=
    rvCode_compare_definable
      (rv_scalarCode_definable (LRV.definableFun_const (Fin n) heT))
      (rv_scalarCode_definable (Set.DefinableFun.proj LRV (i := i)))
  convert (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) n).inter
    (Set.definable_iInter_of_finite hi) using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => (x i).property, Set.mem_iInter.mpr fun i => ?_⟩
    exact (v_le_iff_iLe (x i) e).mp ((mem_cBall0_finiteValue_iff e he x).mp hx i)
  · rintro ⟨hv, hz⟩
    let x : Fin n → VF M := fun i => ⟨z i, hv i⟩
    exact ⟨x, (mem_cBall0_finiteValue_iff e he x).mpr fun i =>
      (v_le_iff_iLe (x i) e).mpr (Set.mem_iInter.mp hz i), rfl⟩

open DiamondIntegral.Section6 in
private theorem exists_named_cBall0 (S : Setting M) (Y : Set (Fin n → VF M)) (γ₀ : Gamma M)
    (hY : (S.C.base : Set M).Definable LRV (vfValues '' Y)) (hsub : Y ⊆ cBall0 γ₀) :
    ∃ γ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) γ ∧ Y ⊆ cBall0 γ := by
  by_cases h : ∃ x ∈ Y, ∃ i, x i ≠ 0
  · obtain ⟨x₀, hx₀, i₀, hi₀⟩ := h
    let L : Set (Gamma M) := {γ | Y ⊆ cBall0 γ}
    let A : Set M := S.C.base
    let E : Set (Fin 1 ⊕ Fin n → M) := {z | z ∘ Sum.inr ∈ vfValues '' Y} ∩
      ⋃ i : Fin n, {z | iLe (z (Sum.inl 0)) (iRv (z (Sum.inr i)))}ᶜ
    have hE : A.Definable LRV E := (hY.preimage_comp Sum.inr).inter
      (Set.definable_iUnion_of_finite fun i =>
        (rvCode_compare_definable (Set.DefinableFun.proj LRV)
          (rv_scalarCode_definable (Set.DefinableFun.proj LRV))).compl)
    have hD : GammaParameters.GammaDefinableOverBase (⟨A, ∅⟩ : ParameterBase M) L := by
      apply (gamma_real_codes_iff S.hc A L).mpr
      have hNZ : A.Definable LRV {t : Fin 1 → M | GammaParameters.NonzeroRV (t 0)} :=
        GammaParameters.nonzero_rv_definable A
      convert hNZ.inter (hE.image_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin n)).compl using 1
      ext t
      constructor
      · intro ht
        have htn := nonzero_of_pullback ht
        have hL := (GammaParameters.gammaPullback_mem_codeValue_iff L (t 0) htn).mp ht
        refine ⟨htn, ?_⟩
        rintro ⟨z, ⟨⟨x, hx, hzx⟩, hz⟩, hzt⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
        have hle := (code_le_vf (t 0) htn (x i)).mpr (hL hx i)
        change iLe (t 0) (iRv (vfValues x i)) at hle
        rw [← congrFun hzt 0, congrFun hzx i] at hle
        exact hi hle
      · rintro ⟨htn, ht⟩
        apply (GammaParameters.gammaPullback_mem_codeValue_iff L (t 0) htn).mpr
        intro x hx i
        apply (code_le_vf (t 0) htn (x i)).mp
        by_contra hle
        exact ht ⟨Sum.elim t (vfValues x), ⟨⟨x, hx, rfl⟩, Set.mem_iUnion.mpr ⟨i, hle⟩⟩, rfl⟩
    obtain ⟨γ, hγ, hd⟩ := gamma_definable_supremum S.C.model00 _ L hD ⟨γ₀, hsub⟩
      ⟨finiteValue (x₀ i₀) hi₀, fun δ hδ => hδ hx₀ i₀⟩
    refine ⟨γ, (gamma_real_codes_iff S.hc A _).mp hd, fun x hx i => ?_⟩
    by_cases hi : x i = 0
    · rw [hi]
      exact (gamma_lt_value_zero γ).le
    · exact hγ.2 (show finiteValue (x i) hi ∈ upperBounds L from fun δ hδ => hδ hx i)
  · push Not at h
    refine ⟨1, Bounded.gammaNamed_one S.hc _, fun x hx i => ?_⟩
    rw [h x hx i]
    exact (gamma_lt_value_zero 1).le

/-- Inessential points outside a closed polydisc give a bound on the support over the base. -/
theorem Dist.hasBoundedSupport_of_inessential_outside [S.FieldGenerated] (hF : PropertyF M) (D : Dist S n)
    (γ₀ : Gamma M)
    (h : ∀ a : Fin n → VF M, a ∉ cBall0 γ₀ →
      ∃ γ : Gamma M, Bounded.GammaNamed ((ext0 S a).C.base : Set M) γ ∧ D.VanishesNear a γ) :
    D.HasBoundedSupport := by
  obtain ⟨e, he, rfl⟩ := exists_rep γ₀
  let a : Fin 1 → VF M := fun _ => e
  let T := ext0 S a
  let C : Set (Fin n → VF M) := (cBall0 (finiteValue e he))ᶜ
  have hC : (T.C.base : Set M).Definable LRV (vfValues '' C) := by
    change (T.C.base : Set M).Definable LRV (vfValues '' (cBall0 (finiteValue e he) : Set (Fin n → VF M))ᶜ)
    rw [Set.compl_eq_univ_sdiff]
    exact vf_sdiff_definable _ _ (vf_univ_definable _) (cBall0_finiteValue_definable T he (coord_mem_ext0 a 0))
  obtain ⟨O, hO, -, hCO, hv⟩ := exists_open_definable_superset hF D T (base_subset_ext0 S a) C hC h
  have hY : (S.C.base : Set M).Definable LRV (vfValues '' Oᶜ) := by
    rw [Set.compl_eq_univ_sdiff]
    exact vf_sdiff_definable _ _ (vf_univ_definable _) hO
  have hsub : Oᶜ ⊆ cBall0 (finiteValue e he) := by
    intro x hx
    by_contra hn
    exact hx (hCO hn)
  obtain ⟨γ, hγ, hYγ⟩ := exists_named_cBall0 S Oᶜ _ hY hsub
  let δ : S.Gam := ⟨γ, S.gam_of_named hγ⟩
  refine ⟨δ, (D.supportIn_iff_not_essential δ).mpr fun x hx => ?_⟩
  have hxO : x ∈ O := by
    by_contra hno
    exact hx (hYγ hno)
  obtain ⟨γx, hγx, hvx⟩ := hv x hxO
  exact ⟨⟨γx, (ext0 S x).gam_of_named hγx⟩, hvx⟩

end FourierSection5.Bdd
