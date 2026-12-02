import FourierSection2.BoundedRegularize
import «section 6».ScalarCodeAlgebra
import «section 6».RVScalarArithmeticMaps
import «section 6».BranchedShearLabelLoci

/-!
# A uniform bound for the labels of a family with bounded rows

Let `W ⊆ VF × RVʳ` be definable over `S`, and suppose that every row `W_a` has bounded labels. The
bounds need not be uniform in `a`: for `W = {(a, t) | a ∈ 𝒪 ∖ 0, v(t) = v(a)}` they are not. This
file shows that they are uniform on a closed bounded set that avoids a finite definable set
(`exists_uniform_label_bound`).

* `LabelBound s t`: `v(s)⁻¹ ≤ v(t) ≤ v(s)`, written without inverses.
* `boundSet W ⊆ VF × RV`: the pairs `(a, s)`, `s ≠ 0`, such that `s` bounds every label of `W_a`.
  It is definable over `S` (`boundSet_definable`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {r : ℕ}

/-- `s` bounds the label `t`: `v(s)⁻¹ ≤ v(t) ≤ v(s)`, written without inverses. -/
def LabelBound (s t : RVInfinity M) : Prop :=
  Values.vrv t ≤ Values.vrv s ∧ (1 : Values.GammaTop (M := M)) ≤ Values.vrv t * Values.vrv s

theorem labelBound_iff_raw (s t : RVInfinity M) :
    LabelBound s t ↔ iLe t.val s.val ∧ iLe iRVOne (iRVMul t.val s.val) := by
  refine and_congr (Values.vrv_le_iff t s) ?_
  rw [← RVOperations.vrv_one, ← RVOperations.vrv_mul, Values.vrv_le_iff, RVOperations.one_val,
    RVOperations.mul_val]

/-- The pairs `(a, s)`, `s ≠ 0`, such that `s` bounds every label of the row `W_a`. -/
def boundSet (W : Set (Mixed M 1 r)) : Set (Mixed M 1 1) :=
  {q | (q.2 0).val ≠ iRVZero ∧ ∀ t, (q.1, t) ∈ W → ∀ i, LabelBound (q.2 0) (t i)}

theorem boundSet_definable {S : Set M} (W : Set (Mixed M 1 r))
    (hW : (rawMixedSpace (M := M) 1 r).Definable S W) :
    (rawMixedSpace (M := M) 1 1).Definable S (boundSet W) := by
  let α := (Fin 1 ⊕ Fin 1) ⊕ Fin r
  let g : Fin 1 ⊕ Fin r → α := Sum.elim (fun i => .inl (.inl i)) (fun j => .inr j)
  have hraw : S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage W) := hW
  have h1 : S.Definable LRV ((fun z : α → M => z ∘ g) ⁻¹' (rawMixedSpace (M := M) 1 r).preimage W) :=
    hraw.preimage_comp g
  have hone : S.DefinableFun LRV (fun _ : α → M => iRVOne) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvOne)).comp
      (show S.DefinableMap LRV (fun _ : α → M => (Fin.elim0 : Fin 0 → M)) from fun j => j.elim0)
  have hgood (i : Fin r) : S.Definable LRV {z : α → M | iLe (z (.inr i)) (z (.inl (.inr 0))) ∧
      iLe iRVOne (iRVMul (z (.inr i)) (z (.inl (.inr 0))))} :=
    (rvCode_compare_definable (Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV)).inter
      (rvCode_compare_definable hone
        (scalarRVMulCode_definable (Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV)))
  have hviol : S.Definable LRV (⋃ i : Fin r, {z : α → M | iLe (z (.inr i)) (z (.inl (.inr 0))) ∧
      iLe iRVOne (iRVMul (z (.inr i)) (z (.inl (.inr 0))))}ᶜ) :=
    Set.definable_iUnion_of_finite (fun i => (hgood i).compl)
  have hV := (h1.inter hviol).image_comp (Sum.inl : Fin 1 ⊕ Fin 1 → α)
  have huniv : S.Definable LRV ((rawMixedSpace (M := M) 1 1).preimage Set.univ) :=
    (DefSet.univ (rawMixedSpace (M := M) 1 1) S).definable
  have hnz : S.Definable LRV {z : Fin 1 ⊕ Fin 1 → M | z (.inr 0) = iRVZero} :=
    (Set.DefinableFun.proj LRV).ofPred_eq rawRVZero_constant_definable
  have h := (huniv.inter hnz.compl).sdiff hV
  show S.Definable LRV ((rawMixedSpace (M := M) 1 1).preimage (boundSet W))
  convert h using 1
  ext z
  constructor
  · rintro ⟨hz, hnz', hall⟩
    have hd := mixedValues_decode (M := M) (n := 1) (r := 1) ⟨z, hz⟩
    refine ⟨⟨⟨hz, Set.mem_univ _⟩, fun h0 => hnz' ((congrFun hd (.inr 0)).trans h0)⟩, ?_⟩
    rintro ⟨w, ⟨⟨hw, hwW⟩, hwv⟩, hwz⟩
    have hp := mixedValues_decode (M := M) (n := 1) (r := r) ⟨w ∘ g, hw⟩
    have hzw : ∀ j, w (.inl j) = z j := fun j => congrFun hwz j
    have h1e : ((rawMixedSpace (M := M) 1 r).decode ⟨w ∘ g, hw⟩).1 =
        ((rawMixedSpace (M := M) 1 1).decode ⟨z, hz⟩).1 := by
      funext i
      apply Subtype.ext
      exact (congrFun hp (.inl i)).trans ((hzw (.inl i)).trans (congrFun hd (.inl i)).symm)
    have hW' : (((rawMixedSpace (M := M) 1 1).decode ⟨z, hz⟩).1,
        ((rawMixedSpace (M := M) 1 r).decode ⟨w ∘ g, hw⟩).2) ∈ W := by
      rw [← h1e]
      exact hwW
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hwv
    apply hi
    have hb := (labelBound_iff_raw _ _).mp (hall _ hW' i)
    have e1 : (((rawMixedSpace (M := M) 1 r).decode ⟨w ∘ g, hw⟩).2 i).val = w (.inr i) :=
      congrFun hp (.inr i)
    have e2 : (((rawMixedSpace (M := M) 1 1).decode ⟨z, hz⟩).2 (0 : Fin 1)).val = w (.inl (.inr 0)) :=
      (congrFun hd (.inr 0)).trans (hzw (.inr 0)).symm
    rw [e1, e2] at hb
    exact hb
  · rintro ⟨⟨⟨hz, -⟩, hnz'⟩, hnot⟩
    have hd := mixedValues_decode (M := M) (n := 1) (r := 1) ⟨z, hz⟩
    refine ⟨hz, fun h0 => hnz' ((congrFun hd (.inr (0 : Fin 1))).symm.trans h0), fun t ht i => ?_⟩
    by_contra hb
    apply hnot
    have he : (Sum.elim z (rvValues t) : α → M) ∘ g =
        mixedValues (((rawMixedSpace (M := M) 1 1).decode ⟨z, hz⟩).1, t) := by
      funext j
      cases j with
      | inl j => exact (congrFun hd (.inl j)).symm
      | inr j => rfl
    refine ⟨Sum.elim z (rvValues t), ⟨?_, Set.mem_iUnion.mpr ⟨i, fun hg => hb ?_⟩⟩, rfl⟩
    · show (Sum.elim z (rvValues t) : α → M) ∘ g ∈ (rawMixedSpace (M := M) 1 r).preimage W
      rw [he]
      refine ⟨mixedValues_mem_domain _, ?_⟩
      rw [decode_mixedValues]
      exact ht
    · refine (labelBound_iff_raw _ _).mpr ?_
      have e2 : (((rawMixedSpace (M := M) 1 1).decode ⟨z, hz⟩).2 (0 : Fin 1)).val = z (.inr (0 : Fin 1)) :=
        congrFun hd (.inr (0 : Fin 1))
      rw [e2]
      exact hg

/-! ### Bounds in `Γ` and `LabelBound` -/

theorem labelBound_mono {s s' t : RVInfinity M} (h : LabelBound s t)
    (hs : Values.vrv s ≤ Values.vrv s') : LabelBound s' t :=
  ⟨h.1.trans hs, h.2.trans (mul_le_mul_right hs _)⟩

theorem labelBound_of_gamma {γ : Gamma M} {s t : RVInfinity M} (hs : Values.vrv s = γ.val)
    (h : (γ⁻¹).val ≤ Values.vrv t ∧ Values.vrv t ≤ γ.val) : LabelBound s t := by
  refine ⟨h.2.trans hs.ge, ?_⟩
  rw [hs]
  have h1 := mul_le_mul_left h.1 γ.val
  rwa [← Values.gamma_val_mul, inv_mul_cancel, Values.gamma_val_one] at h1

theorem gamma_of_labelBound {γ : Gamma M} {s t : RVInfinity M} (hs : Values.vrv s = γ.val)
    (h : LabelBound s t) : (γ⁻¹).val ≤ Values.vrv t ∧ Values.vrv t ≤ γ.val := by
  obtain ⟨h1, h2⟩ := h
  rw [hs] at h1 h2
  refine ⟨?_, h1⟩
  have h3 := mul_le_mul_right h2 (γ⁻¹).val
  rwa [mul_one, mul_left_comm, ← Values.gamma_val_mul, inv_mul_cancel, Values.gamma_val_one,
    mul_one] at h3

theorem one_le_value_iff (y : VF M) : (1 : Gamma M).val ≤ vfValue y ↔ iLe iRVOne (iRv y.val) := by
  have h := Values.vrv_le_iff (1 : CanonicalRV.RVSort M) (rv M y)
  rw [RVOperations.vrv_one, RVOperations.one_val] at h
  exact h

/-! ### Balls -/

section Balls

variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hv in
theorem openBall_isOpen (γ : Gamma M) (y : VF M) : IsOpen {y' : VF M | γ.val < vfValue (y' - y)} := by
  obtain ⟨e, he⟩ := vfValue_surjective (M := M) γ.val
  have hcl := (Valued.isClopen_ball (VF M) (Valued.v.restrict e)).preimage
    (show Continuous (fun a : VF M => a - y) from continuous_id.sub continuous_const)
  convert hcl.isOpen using 1
  ext a
  show γ.val < vfValue (a - y) ↔ _
  rw [← he, DiamondIntegral.Section7.Lemma720.vfValue_lt_iff hv e (a - y)]
  exact (Valuation.restrict_lt_iff Valued.v).symm

include hv in
theorem closedBall_isClopen (γ : Gamma M) : IsClopen {y : VF M | γ.val ≤ vfValue y} := by
  have hneg : ∀ x : VF M, vfValue (-x) = vfValue x := DiamondIntegral.Section7.Lemma720.vfValue_neg hv
  have hself : ∀ y : VF M, γ.val < vfValue (y - y) := by
    intro y
    rw [sub_self]
    exact gamma_lt_value_zero γ
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨{y' | γ.val < vfValue (y' - y)}, ?_, openBall_isOpen hv γ y, hself y⟩
    intro y' hy' hmem
    have h := min_le_value_of_sub y' y
    exact hy ((le_min hmem (le_of_lt hy')).trans h)
  · rw [isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨{y' | γ.val < vfValue (y' - y)}, ?_, openBall_isOpen hv γ y, hself y⟩
    intro y' hy'
    have h := min_le_value_of_sub y y'
    have h2 : vfValue (y - y') = vfValue (y' - y) := by rw [← hneg, neg_sub]
    rw [h2] at h
    exact (le_min hy (le_of_lt hy')).trans h

end Balls

/-! ### The clopen set in `VF²` -/

/-- The pairs `(a, y)` with `a ∈ K`, `y ∈ 𝒪`, such that `y = 0` or `rv y` bounds every label of the
row `W_a`. -/
def thetaSet (K : Set (Fin 1 → VF M)) (W : Set (Mixed M 1 r)) : Set (Fin 2 → VF M) :=
  {x | (fun _ : Fin 1 => x 0) ∈ K ∧ (1 : Gamma M).val ≤ vfValue (x 1) ∧
    (x 1 = 0 ∨ ((fun _ : Fin 1 => x 0),
      SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1)) ∈ boundSet W)}

/-- `(a, y) ↦ (a, rv y)` on codes. -/
def thetaCodes (z : Fin 2 → M) : Fin 1 ⊕ Fin 1 → M := Sum.elim (fun _ => z 0) (fun _ => iRv (z 1))

omit [M ⊨ Axioms.ACVF] in
theorem rvCode_definable (S : Set M) (j : Fin 2) :
    S.DefinableFun LRV (fun z : Fin 2 → M => iRv (z j)) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
    (show S.DefinableMap LRV (fun z : Fin 2 → M => ![z j]) from by
      intro i
      fin_cases i
      exact Set.DefinableFun.proj LRV)

omit [M ⊨ Axioms.ACVF] in
theorem thetaCodes_definable (S : Set M) : S.DefinableMap LRV (thetaCodes (M := M)) := by
  rintro (i | j)
  · exact Set.DefinableFun.proj LRV
  · exact rvCode_definable S 1

theorem thetaCodes_values (x : Fin 2 → VF M) :
    thetaCodes (vfValues x) = mixedValues ((fun _ : Fin 1 => x 0),
      SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1)) := by
  funext i
  cases i with
  | inl i => rfl
  | inr j => rfl

theorem thetaSet_definable {S : Set M} (K : Set (Fin 1 → VF M)) (hK : S.Definable LRV (vfValues '' K))
    (W : Set (Mixed M 1 r)) (hW : (rawMixedSpace (M := M) 1 r).Definable S W) :
    S.Definable LRV (vfValues '' thetaSet K W) := by
  have hB : S.Definable LRV ((rawMixedSpace (M := M) 1 1).preimage (boundSet W)) :=
    boundSet_definable W hW
  have hK' := hK.preimage_comp (fun _ : Fin 1 => (0 : Fin 2))
  have hone : S.DefinableFun LRV (fun _ : Fin 2 → M => iRVOne) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvOne)).comp
      (show S.DefinableMap LRV (fun _ : Fin 2 → M => (Fin.elim0 : Fin 0 → M)) from fun j => j.elim0)
  have hle := rvCode_compare_definable hone (rvCode_definable S 1)
  have hzc : S.DefinableFun LRV (fun _ : Fin 2 → M => Transfer.iVFZero) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfZero)).comp
      (show S.DefinableMap LRV (fun _ : Fin 2 → M => (Fin.elim0 : Fin 0 → M)) from fun j => j.elim0)
  have hzero : S.Definable LRV {z : Fin 2 → M | z 1 = Transfer.iVFZero} :=
    (Set.DefinableFun.proj LRV).ofPred_eq hzc
  have h := (((vf_univ_definable (n := 2) S).inter hK').inter hle).inter
    (hzero.union (hB.preimage_map (thetaCodes_definable S)))
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, ⟨hxK, hx1, hx⟩, rfl⟩
    refine ⟨⟨⟨⟨x, Set.mem_univ _, rfl⟩, ⟨_, hxK, rfl⟩⟩, (one_le_value_iff (x 1)).mp hx1⟩, ?_⟩
    rcases hx with h0 | hb
    · exact Or.inl (congrArg Subtype.val h0)
    · refine Or.inr ?_
      show thetaCodes (vfValues x) ∈ (rawMixedSpace (M := M) 1 1).preimage (boundSet W)
      rw [thetaCodes_values]
      refine ⟨mixedValues_mem_domain _, ?_⟩
      rw [decode_mixedValues]
      exact hb
  · rintro ⟨⟨⟨⟨x, -, rfl⟩, ⟨a, haK, hae⟩⟩, hle'⟩, hx⟩
    refine ⟨x, ⟨?_, (one_le_value_iff (x 1)).mpr hle', ?_⟩, rfl⟩
    · have he : a = fun _ : Fin 1 => x 0 := funext fun i => Subtype.ext (congrFun hae i)
      rw [← he]
      exact haK
    · rcases hx with h0 | hb
      · exact Or.inl (Subtype.ext h0)
      · refine Or.inr ?_
        have hb' : thetaCodes (vfValues x) ∈ (rawMixedSpace (M := M) 1 1).preimage (boundSet W) := hb
        rw [thetaCodes_values] at hb'
        obtain ⟨hz, hdec⟩ := hb'
        rw [decode_mixedValues] at hdec
        exact hdec

theorem thetaSet_bounded {K : Set (Fin 1 → VF M)} {W : Set (Mixed M 1 r)}
    (hK : ∃ γ : Gamma M, ∀ a ∈ K, γ.val ≤ vfValue (a 0)) :
    ∃ γ : Gamma M, ∀ x ∈ thetaSet K W, ∀ i, γ.val ≤ vfValue (x i) := by
  obtain ⟨γ, hγ⟩ := hK
  refine ⟨min γ 1, ?_⟩
  rintro x ⟨hxK, hx1, -⟩ i
  fin_cases i
  · exact (show (min γ 1).val ≤ γ.val from min_le_left γ 1).trans (hγ _ hxK)
  · exact (show (min γ 1).val ≤ (1 : Gamma M).val from min_le_right γ 1).trans hx1

section Clopen

variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hv in
/-- **The set `thetaSet K W` is clopen**, when `K` is clopen and avoids the finite set off which the
label fibres of `boundSet W` are clopen, and every row of `W` is bounded. -/
theorem thetaSet_isClopen {K : Set (Fin 1 → VF M)} {W : Set (Mixed M 1 r)} {C : Set (Fin 1 → VF M)}
    (hK : IsClopen K) (hKC : ∀ a ∈ K, a ∉ C)
    (hC : ∀ s : Fin 1 → RVInfinity M, IsOpen (vfFibre (boundSet W) s \ C) ∧
      IsOpen ((vfFibre (boundSet W) s)ᶜ \ C))
    (hrow : ∀ a : Fin 1 → VF M, ∃ γ : Gamma M, ∀ t, (a, t) ∈ W → ∀ i,
      (γ⁻¹).val ≤ Values.vrv (t i) ∧ Values.vrv (t i) ≤ γ.val) :
    IsClopen (thetaSet K W) := by
  have hπ0 : Continuous (fun x : Fin 2 → VF M => (fun _ : Fin 1 => x 0)) :=
    continuous_pi (fun _ => continuous_apply 0)
  have hπ1 : Continuous (fun x : Fin 2 → VF M => (fun _ : Fin 1 => x 1)) :=
    continuous_pi (fun _ => continuous_apply 1)
  have hp1 : Continuous (fun x : Fin 2 → VF M => x 1) := continuous_apply 1
  have hnz : ∀ y : VF M, y ≠ 0 → ∀ i : Fin 1,
      (SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => y) i).val ≠ iRVZero :=
    fun y hy _ h => hy ((CanonicalRV.encodedRv_zero_iff y).mp h)
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxK : (fun _ : Fin 1 => x 0) ∈ K
    · by_cases hx1 : (1 : Gamma M).val ≤ vfValue (x 1)
      · have hx0 : x 1 ≠ 0 := fun h => hx ⟨hxK, hx1, Or.inl h⟩
        have hnb : ((fun _ : Fin 1 => x 0),
            SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1)) ∉ boundSet W :=
          fun h => hx ⟨hxK, hx1, Or.inr h⟩
        refine ⟨{x' | (fun _ : Fin 1 => x' 0) ∈
              (vfFibre (boundSet W) (SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1)))ᶜ \ C ∧
            (fun _ : Fin 1 => x' 1) ∈ {y : Fin 1 → VF M | SpecialTransformations.Section4.tupleRV y =
              SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1)}}, ?_, ?_, ?_⟩
        · rintro x' ⟨⟨hx'f, -⟩, hx'rv⟩ ⟨-, -, h0 | hb⟩
          · apply hx0
            have h1 : SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x' 1) =
                SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1) := hx'rv
            have h2 := congrFun h1 0
            have h3 : (CanonicalRV.encodedRv (x 1)).val = iRVZero :=
              (congrArg Subtype.val h2).symm.trans ((CanonicalRV.encodedRv_zero_iff (x' 1)).mpr h0)
            exact (CanonicalRV.encodedRv_zero_iff (x 1)).mp h3
          · apply hx'f
            show ((fun _ : Fin 1 => x' 0),
              SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1)) ∈ boundSet W
            rw [← (show SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x' 1) =
              SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1) from hx'rv)]
            exact hb
        · exact ((hC _).2.preimage hπ0).inter
            ((nonzero_rvTupleFibre_isClopen hv _ (hnz _ hx0)).isOpen.preimage hπ1)
        · exact ⟨⟨hnb, hKC _ hxK⟩, rfl⟩
      · refine ⟨{x' | ¬ (1 : Gamma M).val ≤ vfValue (x' 1)}, ?_, ?_, hx1⟩
        · rintro x' hx' ⟨-, h, -⟩
          exact hx' h
        · exact (closedBall_isClopen hv 1).compl.isOpen.preimage hp1
    · refine ⟨{x' | (fun _ : Fin 1 => x' 0) ∈ Kᶜ}, ?_, hK.compl.isOpen.preimage hπ0, hxK⟩
      rintro x' hx' ⟨h, -, -⟩
      exact hx' h
  · rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxK, hx1, hx⟩
    by_cases hx0 : x 1 = 0
    · obtain ⟨γ, hγ⟩ := hrow (fun _ => x 0)
      obtain ⟨y₀, hy₀⟩ := vfValue_surjective (M := M) (max γ 1).val
      have hy₀0 : y₀ ≠ 0 := by
        rintro rfl
        exact absurd hy₀ (ne_of_gt (gamma_lt_value_zero _))
      have hmem : ((fun _ : Fin 1 => x 0),
          SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => y₀)) ∈ boundSet W := by
        refine ⟨hnz y₀ hy₀0 0, fun t ht i => ?_⟩
        refine labelBound_of_gamma (γ := max γ 1) hy₀ ⟨?_, ?_⟩
        · exact (show ((max γ 1)⁻¹).val ≤ (γ⁻¹).val from inv_le_inv_iff.mpr (le_max_left γ 1)).trans
            (hγ t ht i).1
        · exact (hγ t ht i).2.trans (show γ.val ≤ (max γ 1).val from le_max_left γ 1)
      refine ⟨{x' | (fun _ : Fin 1 => x' 0) ∈ K ∩ (vfFibre (boundSet W)
            (SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => y₀)) \ C) ∧
          (max γ 1).val ≤ vfValue (x' 1)}, ?_, ?_, ?_⟩
      · rintro x' ⟨⟨hx'K, hx'f, -⟩, hx'v⟩
        refine ⟨hx'K, (show (1 : Gamma M).val ≤ (max γ 1).val from le_max_right γ 1).trans hx'v, ?_⟩
        by_cases h0 : x' 1 = 0
        · exact Or.inl h0
        · refine Or.inr ⟨hnz _ h0 0, fun t ht i => ?_⟩
          have hf : ((fun _ : Fin 1 => x' 0),
              SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => y₀)) ∈ boundSet W := hx'f
          refine labelBound_mono (hf.2 t ht i) ?_
          show vfValue y₀ ≤ vfValue (x' 1)
          rw [hy₀]
          exact hx'v
      · exact ((hK.isOpen.inter (hC _).1).preimage hπ0).inter
          ((closedBall_isClopen hv (max γ 1)).isOpen.preimage hp1)
      · refine ⟨⟨hxK, hmem, hKC _ hxK⟩, ?_⟩
        show (max γ 1).val ≤ vfValue (x 1)
        rw [hx0]
        exact (gamma_lt_value_zero _).le
    · have hb : ((fun _ : Fin 1 => x 0),
          SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1)) ∈ boundSet W :=
        hx.resolve_left hx0
      refine ⟨{x' | (fun _ : Fin 1 => x' 0) ∈ K ∩ (vfFibre (boundSet W)
            (SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1)) \ C) ∧
          (fun _ : Fin 1 => x' 1) ∈ {y : Fin 1 → VF M | SpecialTransformations.Section4.tupleRV y =
            SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1)}}, ?_, ?_, ?_⟩
      · rintro x' ⟨⟨hx'K, hx'f, -⟩, hx'rv⟩
        have h1 : SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x' 1) =
            SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => x 1) := hx'rv
        refine ⟨hx'K, ?_, Or.inr ?_⟩
        · have h2 : vfValue (x' 1) = vfValue (x 1) := congrArg Values.vrv (congrFun h1 0)
          rw [h2]
          exact hx1
        · rw [h1]
          exact hx'f
      · exact ((hK.isOpen.inter (hC _).1).preimage hπ0).inter
          ((nonzero_rvTupleFibre_isClopen hv _ (hnz _ hx0)).isOpen.preimage hπ1)
      · exact ⟨⟨hxK, hb, hKC _ hxK⟩, rfl⟩

end Clopen

/-! ### The uniform bound -/

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hc hκ hs hv in
/-- **Uniform label bound.** Let `W ⊆ VF × RVʳ` be definable over `S` with bounded rows. There is
a finite `S`-definable `C ⊆ VF` such that the labels of `W` over every closed, open and bounded
definable set `K` (over any larger parameter set) that avoids `C` are uniformly bounded. -/
theorem exists_uniform_label_bound {S : Set M} (W : Set (Mixed M 1 r))
    (hW : (rawMixedSpace (M := M) 1 r).Definable S W)
    (hrow : ∀ a : Fin 1 → VF M, ∃ γ : Gamma M, ∀ t, (a, t) ∈ W → ∀ i,
      (γ⁻¹).val ≤ Values.vrv (t i) ∧ Values.vrv (t i) ≤ γ.val) :
    ∃ C : Set (Fin 1 → VF M), C.Finite ∧ S.Definable LRV (vfValues '' C) ∧
      ∀ (S' : Set M) (K : Set (Fin 1 → VF M)), S ⊆ S' → S'.Definable LRV (vfValues '' K) →
        IsClopen K → (∃ γ : Gamma M, ∀ a ∈ K, γ.val ≤ vfValue (a 0)) → (∀ a ∈ K, a ∉ C) →
        ∃ γ : Gamma M, ∀ p ∈ W, p.1 ∈ K → ∀ i,
          (γ⁻¹).val ≤ Values.vrv (p.2 i) ∧ Values.vrv (p.2 i) ≤ γ.val := by
  obtain ⟨C, hCf, hCdef, hC⟩ := fibres_clopen_off_finite h00 hc hκ hs hv (boundSet W)
    (boundSet_definable W hW) (by
      rintro p ⟨hp, -⟩ i
      rw [Fin.fin_one_eq_zero i]
      exact hp)
  refine ⟨C, hCf, hCdef, fun S' K hSS hK hKc hKb hKC => ?_⟩
  have hW' : (rawMixedSpace (M := M) 1 r).Definable S' W :=
    (show S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage W) from hW).mono hSS
  obtain ⟨δ, -, hδ⟩ := clopen_has_named_invariant_radius h00 hc hκ hs hv (thetaSet K W)
    (thetaSet_definable K hK W hW') (thetaSet_isClopen hv hKc hKC hC hrow) (thetaSet_bounded hKb)
  obtain ⟨γ, hγ⟩ := exists_gt δ
  obtain ⟨y, hy⟩ := vfValue_surjective (M := M) γ.val
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact absurd hy (ne_of_gt (gamma_lt_value_zero _))
  refine ⟨γ, fun p hp hpK i => ?_⟩
  have hfun : (fun _ : Fin 1 => p.1 0) = p.1 := funext fun j => by rw [Fin.fin_one_eq_zero j]
  have h0 : (![p.1 0, 0] : Fin 2 → VF M) ∈ thetaSet K W := by
    refine ⟨?_, ?_, Or.inl rfl⟩
    · show (fun _ : Fin 1 => p.1 0) ∈ K
      rw [hfun]
      exact hpK
    · show (1 : Gamma M).val ≤ vfValue (0 : VF M)
      exact (gamma_lt_value_zero 1).le
  have hcong : Congruent (fun _ => δ) (![p.1 0, y] : Fin 2 → VF M) ![p.1 0, 0] := by
    intro j
    fin_cases j
    · show δ.val < vfValue (p.1 0 - p.1 0)
      rw [sub_self]
      exact gamma_lt_value_zero δ
    · show δ.val < vfValue (y - 0)
      rw [sub_zero, hy]
      exact hγ
  obtain ⟨-, -, hy' | hb⟩ := (hδ _ _ hcong).mpr h0
  · exact absurd hy' hy0
  · have hb' : ((fun _ : Fin 1 => p.1 0),
        SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => y)) ∈ boundSet W := hb
    rw [hfun] at hb'
    exact gamma_of_labelBound
      (show Values.vrv (SpecialTransformations.Section4.tupleRV (fun _ : Fin 1 => y) 0) = γ.val from hy)
      (hb'.2 p.2 hp i)

/-! ### The regularization of a family with bounded rows -/

/-- The translate of the bad set by `e` misses the bad set, when `v(e)` is the radius and is not
the distance between two distinct points of `C`. -/
theorem badSet_add_not_mem_badSet {C : Set (Fin 1 → VF M)} (e : VF M) (he0 : e ≠ 0)
    (hsep : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → vfValue (c 0 - c' 0) ≠ vfValue e)
    (a : Fin 1 → VF M) (ha : a ∈ badSet C (finiteValue e he0)) :
    a + (fun _ => e : Fin 1 → VF M) ∉ badSet C (finiteValue e he0) := by
  obtain ⟨c, hc, hac⟩ := ha
  rintro ⟨c', hc', hac'⟩
  have hac1 : vfValue e < vfValue (a 0 - c 0) := hac
  have hac2 : vfValue e < vfValue (a 0 + e - c' 0) := hac'
  have h1 := min_le_value_of_sub (a 0 + e - c' 0) (a 0 + e - c' 0 - (a 0 - c 0))
  rw [sub_sub_cancel] at h1
  have h2 : vfValue e < vfValue (a 0 + e - c' 0 - (a 0 - c 0)) := (lt_min hac2 hac1).trans_le h1
  by_cases hcc : c = c'
  · subst hcc
    rw [show a 0 + e - c 0 - (a 0 - c 0) = e by ring] at h2
    exact lt_irrefl _ h2
  · rcases lt_or_gt_of_ne (hsep c hc c' hc' hcc) with h3 | h3
    · have h4 := min_le_value_of_sub (a 0 + e - c' 0 - (a 0 - c 0)) (c 0 - c' 0)
      rw [show a 0 + e - c' 0 - (a 0 - c 0) - (c 0 - c' 0) = e by ring] at h4
      exact lt_irrefl _ (((le_min h2.le le_rfl).trans h4).trans_lt h3)
    · have h4 := min_le_value_of_sub (a 0 + e - c' 0 - (a 0 - c 0)) e
      rw [show a 0 + e - c' 0 - (a 0 - c 0) - e = c 0 - c' 0 by ring] at h4
      exact lt_irrefl _ ((lt_min h2 h3).trans_le h4)

/-- Clopenness off a finite set passes to a larger finite set. -/
theorem clopen_off_mono {F C₁ C : Set (Fin 1 → VF M)} (h : IsOpen (F \ C₁) ∧ IsOpen (Fᶜ \ C₁))
    (hC : C₁ ⊆ C) (hfin : C.Finite) : IsOpen (F \ C) ∧ IsOpen (Fᶜ \ C) := by
  constructor
  · have he : F \ C = (F \ C₁) ∩ Cᶜ := by
      ext a
      have := @hC a
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [he]
    exact h.1.inter hfin.isClosed.isOpen_compl
  · have he : Fᶜ \ C = (Fᶜ \ C₁) ∩ Cᶜ := by
      ext a
      have := @hC a
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [he]
    exact h.2.inter hfin.isClosed.isOpen_compl

include h00 hc hκ hs hv in
/-- **Regularization of a definable family over `VF` with bounded rows.** Let `W ⊆ VF × RVʳ` be
definable over `S` and `VF`-bounded, with no zero label, such that the labels of every row `W_a` are
bounded (not necessarily uniformly in `a`). There is a finite `S`-definable `C₀ ⊆ VF` such that for
every finite `S`-definable `C ⊇ C₀` and every nonzero point `e` of `S` whose value is named and is
not the distance between two distinct points of `C`, the set

`W* = {(a, t) | a ∉ Bad, (a, t) ∈ W} ∪ {(a, t) | a ∈ Bad, (a + e, t) ∈ W}`, `Bad = ⋃_{c ∈ C} 𝔬(c, v(e))`,

is proper invariant. Its fibre at `a` is the fibre of `W` at `a` or at `a + e` (`shiftSet_mem`). -/
theorem exists_shift_regularization_rows {S : Set M} (W : Set (Mixed M 1 r))
    (hW : (rawMixedSpace (M := M) 1 r).Definable S W)
    (hNZ : ∀ p ∈ W, ∀ i, (p.2 i).val ≠ iRVZero)
    (hVF : VFBounded W)
    (hrow : ∀ a : Fin 1 → VF M, ∃ γ : Gamma M, ∀ t, (a, t) ∈ W → ∀ i,
      (γ⁻¹).val ≤ Values.vrv (t i) ∧ Values.vrv (t i) ≤ γ.val) :
    ∃ C₀ : Set (Fin 1 → VF M), C₀.Finite ∧ S.Definable LRV (vfValues '' C₀) ∧
      ∀ C : Set (Fin 1 → VF M), C.Finite → S.Definable LRV (vfValues '' C) → C₀ ⊆ C →
      ∀ (e : VF M) (he0 : e ≠ 0), e.val ∈ S → GammaNamed S (finiteValue e he0) →
        (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → vfValue (c 0 - c' 0) ≠ vfValue e) →
        ProperInvariant S (shiftSet W (badSet C (finiteValue e he0)) (fun _ => e)) := by
  obtain ⟨C₁, hC₁f, hC₁def, hC₁⟩ := fibres_clopen_off_finite h00 hc hκ hs hv W hW hNZ
  obtain ⟨C₂, hC₂f, hC₂def, hC₂⟩ := exists_uniform_label_bound h00 hc hκ hs hv W hW hrow
  have hC₀def : S.Definable LRV (vfValues '' (C₁ ∪ C₂)) := by
    rw [Set.image_union]
    exact hC₁def.union hC₂def
  refine ⟨C₁ ∪ C₂, hC₁f.union hC₂f, hC₀def, fun C hCf hCdef hCC e he0 heS hγ hsep => ?_⟩
  have hBad := badSet_isClopen hv hCf e he0
  have hBadDef := badSet_definable hCdef hγ
  have hmiss := badSet_add_not_mem_badSet e he0 hsep
  obtain ⟨β, hβ⟩ := hVF
  obtain ⟨y₀, hy₀⟩ := vfValue_surjective (M := M) β.val
  have hy₀S : y₀.val ∈ S ∪ {y₀.val} := Or.inr rfl
  have hrvc : (S ∪ {y₀.val}).DefinableFun LRV (fun _ : Fin 1 → M => iRv y₀.val) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
      (show (S ∪ {y₀.val}).DefinableMap LRV (fun _ : Fin 1 → M => ![y₀.val]) from by
        intro i
        fin_cases i
        exact LRV.definableFun_const _ hy₀S)
  have hrvz : (S ∪ {y₀.val}).DefinableFun LRV (fun z : Fin 1 → M => iRv (z 0)) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
      (show (S ∪ {y₀.val}).DefinableMap LRV (fun z : Fin 1 → M => ![z 0]) from by
        intro i
        fin_cases i
        exact Set.DefinableFun.proj LRV)
  have hKdef : (S ∪ {y₀.val}).Definable LRV (vfValues '' ({a : Fin 1 → VF M | β.val ≤ vfValue (a 0)} ∩
      (badSet C (finiteValue e he0))ᶜ)) := by
    have h := ((vf_univ_definable (n := 1) (S ∪ {y₀.val})).inter
      (rvCode_compare_definable hrvc hrvz)).sdiff (hBadDef.mono Set.subset_union_left)
    convert h using 1
    ext z
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      refine ⟨⟨⟨a, Set.mem_univ _, rfl⟩, ?_⟩, ?_⟩
      · exact (Values.vrv_le_iff (rv M y₀) (rv M (a 0))).mp (hy₀.le.trans ha1)
      · rintro ⟨b, hb, hbe⟩
        have hba : b = a := funext fun i => Subtype.ext (congrFun hbe i)
        exact ha2 (hba ▸ hb)
    · rintro ⟨⟨⟨a, -, rfl⟩, hle⟩, hnot⟩
      refine ⟨a, ⟨?_, fun hb => hnot ⟨a, hb, rfl⟩⟩, rfl⟩
      show β.val ≤ vfValue (a 0)
      rw [← hy₀]
      exact (Values.vrv_le_iff (rv M y₀) (rv M (a 0))).mpr hle
  have hp0 : Continuous (fun a : Fin 1 → VF M => a 0) := continuous_apply 0
  obtain ⟨γ, hγb⟩ := hC₂ (S ∪ {y₀.val}) _ Set.subset_union_left hKdef
    (((closedBall_isClopen hv β).preimage hp0).inter hBad.compl) ⟨β, fun a ha => ha.1⟩
    (fun a ha haC => ha.2 (subset_badSet _ _ (hCC (Or.inr haC))))
  have hRV' : RVSupportDoublyBounded (shiftSet W (badSet C (finiteValue e he0)) (fun _ => e)) := by
    refine ⟨γ, ?_⟩
    rintro p (⟨hpB, hp⟩ | ⟨hpB, hp⟩) i
    · exact hγb p hp ⟨hβ p hp 0, hpB⟩ i
    · exact hγb _ hp ⟨hβ _ hp 0, hmiss p.1 hpB⟩ i
  refine (lemma_6_5 h00 hc hκ hs hv _ (shiftSet_definable W _ e hW hBadDef heS)
    (shiftSet_vfBounded e ⟨β, hβ⟩) hRV').mpr (fun t => ?_)
  exact shiftSet_fibre_isClopen hBad (subset_badSet _ _) (fun a ha haC => hmiss a ha (subset_badSet _ _ haC)) t
    (clopen_off_mono (hC₁ t) (fun _ h => hCC (Or.inl h)) hCf)

end FourierSection2.Bounded
