import FourierSection4.BoundedFourierIFn

/-!
# Section 4 over `KRC^⋄`: a support radius of the base for every function

**`obj_support_radius`**: for an object `X` of `μ_Γ VF^⋄[N + k]` over the base of a setting there is
`e ∈ VF(S)ˣ` with `|q_j| < |e|` for every point `q` of `X` and every `j < N`.

Proof. The set `A = {u : |u| < 1, ∃ q ∈ X, ∃ j, |u qⱼ| ≥ 1}` is definable over the base (projection of the
carrier, Forey–Yin's `vfProj_definable`), bounded and clopen. By diamond's `clopen_has_named_invariant_radius`
it is invariant at a named radius `δ`. If `|qⱼ| > 1`, then `u = qⱼ⁻¹ ∈ A` while `0 ∉ A`, so `v(qⱼ⁻¹) ≤ δ`.
A point `e₀` of the base with `v(e₀) > max(δ, 0)` (`Setting.exists_point_above`) gives `e = e₀⁻¹`.

**`exists_support_radius`**: every function on `VFᴺ` vanishes outside an open polydisc of radius `v(e)`,
`e ∈ VF(S)ˣ`; `exists_xsupp`: the same for the `x`-variables of a representative `F(d, x)`.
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

section Support

variable {S : Setting M} {N k : ℕ}

/-- The set `{u : |u| < 1, ∃ q ∈ X, ∃ j < N, |u qⱼ| ≥ 1}`. -/
def invSet (X : VFObject (M := M) (S.C.base : Set M) (N + k)) : Set (Fin 1 → VF M) :=
  {u | Valued.v (u 0) < 1 ∧ ∃ q ∈ X.carrier.carrier, ∃ j : Fin N, 1 ≤ Valued.v (u 0 * q.1 (Fin.castAdd k j))}

theorem v_le_iff_iLe (a e : VF M) : Valued.v e ≤ Valued.v a ↔ iLe (iRv a.val) (iRv e.val) := by
  rw [← not_lt, v_lt_iff_not_iLe, not_not]

/-- The raw form of `invSet`, in the coordinates `(u, q)`. -/
def invRaw (X : VFObject (M := M) (S.C.base : Set M) (N + k)) : Set (Fin 1 ⊕ Fin (N + k) → M) :=
  {w | iVF (w (.inl 0)) ∧ ¬ iLe (iRv (w (.inl 0))) (iRv (1 : VF M).val) ∧
    w ∘ Sum.inr ∈ DiamondIntegral.Section7.Lemma714Schema.vfProj X.carrier ∧
    ∃ j : Fin N, iLe (iRv (iVFMul (w (.inl 0)) (w (.inr (Fin.castAdd k j))))) (iRv (1 : VF M).val)}

theorem invRaw_definable (X : VFObject (M := M) (S.C.base : Set M) (N + k)) :
    (S.C.base : Set M).Definable LRV (invRaw X) := by
  have hP := ((DiamondIntegral.Section7.RealBase.real_base_iff S.hc).mp
    (DiamondIntegral.Section7.Lemma714Schema.vfProj_definable S.hc X.carrier)).1
  have hVF := ((definableAt_sort (S.C.base : Set M) SortTag.vf).raw_definable).preimage_comp
    (fun _ : Fin 1 => (Sum.inl 0 : Fin 1 ⊕ Fin (N + k)))
  have h1 := (rvCode_compare_definable (S := (S.C.base : Set M)) (I := Fin 1 ⊕ Fin (N + k))
    (rv_scalarCode_definable (F := fun w : Fin 1 ⊕ Fin (N + k) → M => w (.inl 0)) (Set.DefinableFun.proj LRV))
    (rv_scalarCode_definable (LRV.definableFun_const _ S.one_mem_base))).compl
  have hJ := Set.definable_iUnion_of_finite (L := LRV) (A := (S.C.base : Set M)) (f := fun j : Fin N =>
      {w : Fin 1 ⊕ Fin (N + k) → M | iLe (iRv (iVFMul (w (.inl 0)) (w (.inr (Fin.castAdd k j))))) (iRv (1 : VF M).val)})
    (fun j => rvCode_compare_definable
      (rv_scalarCode_definable (scalarMulCode_definable
        (Set.DefinableFun.proj LRV : (S.C.base : Set M).DefinableFun LRV (fun w : Fin 1 ⊕ Fin (N + k) → M => w (.inl 0)))
        (Set.DefinableFun.proj LRV : (S.C.base : Set M).DefinableFun LRV
          (fun w : Fin 1 ⊕ Fin (N + k) → M => w (.inr (Fin.castAdd k j))))))
      (rv_scalarCode_definable (LRV.definableFun_const _ S.one_mem_base)))
  convert hVF.inter (h1.inter ((hP.preimage_comp Sum.inr).inter hJ)) using 1
  ext w
  simp only [invRaw, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage]
  rfl

theorem vfValues_invSet (X : VFObject (M := M) (S.C.base : Set M) (N + k)) :
    vfValues '' invSet X = {w : Fin 1 → M | ∃ y : Fin (N + k) → M, Sum.elim w y ∈ invRaw X} := by
  ext w
  constructor
  · rintro ⟨u, ⟨hu1, q, hq, j, hj⟩, rfl⟩
    refine ⟨vfValues q.1, (u 0).property, ?_, ⟨q.1, rfl, q.2, by simpa using hq⟩, j, ?_⟩
    · show ¬ iLe (iRv (u 0).val) (iRv (1 : VF M).val)
      exact (v_lt_iff_not_iLe _ _).mp (by rw [map_one]; exact hu1)
    · show iLe (iRv (iVFMul (u 0).val (q.1 (Fin.castAdd k j)).val)) (iRv (1 : VF M).val)
      exact (v_le_iff_iLe (u 0 * q.1 (Fin.castAdd k j)) 1).mp (by rw [map_one]; exact hj)
  · rintro ⟨y, hvf, h1, ⟨a, hay, t, hat⟩, j, hj⟩
    let u : Fin 1 → VF M := fun _ => ⟨w 0, hvf⟩
    refine ⟨u, ⟨?_, (a, t), hat, j, ?_⟩, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩
    · have := (v_lt_iff_not_iLe (u 0) 1).mpr h1
      rwa [map_one] at this
    · have hyj : y (Fin.castAdd k j) = (a (Fin.castAdd k j)).val := (congrFun hay (Fin.castAdd k j)).symm
      have h' : iLe (iRv (u 0 * a (Fin.castAdd k j)).val) (iRv (1 : VF M).val) := by
        show iLe (iRv (iVFMul (w 0) (a (Fin.castAdd k j)).val)) (iRv (1 : VF M).val)
        rw [← hyj]; exact hj
      have := (v_le_iff_iLe (u 0 * a (Fin.castAdd k j)) 1).mpr h'
      rwa [map_one] at this

theorem invSet_definable (X : VFObject (M := M) (S.C.base : Set M) (N + k)) :
    (S.C.base : Set M).Definable LRV (vfValues '' invSet X) := by
  rw [vfValues_invSet]
  exact (invRaw_definable X).exists_of_finite

/-- A lower bound on `|u|` for `u ∈ invSet X`. -/
theorem exists_inv_lower (X : VFObject (M := M) (S.C.base : Set M) (N + k)) :
    ∃ c : VF M, c ≠ 0 ∧ ∀ u ∈ invSet X, Valued.v c ≤ Valued.v (u 0) := by
  obtain ⟨γ, hγ⟩ := X.proper.vfBounded
  obtain ⟨g, hg, hgv⟩ := SpecialTransformations.Section8.gamma_has_vf_representative γ
  have hg0 : g ≠ 0 := hg
  refine ⟨g⁻¹, inv_ne_zero hg0, fun u ⟨_, q, hq, j, hj⟩ => ?_⟩
  have hbound : Valued.v (q.1 (Fin.castAdd k j)) ≤ Valued.v g := by
    have h := hγ q hq (Fin.castAdd k j)
    rw [← hgv] at h
    exact (vle_iff g _).mp h
  rw [map_inv₀]
  have hgpos : 0 < Valued.v g := v_pos hg0
  rw [inv_le_iff_one_le_mul₀ hgpos]
  rw [map_mul] at hj
  calc (1 : G) ≤ Valued.v (u 0) * Valued.v (q.1 (Fin.castAdd k j)) := hj
    _ ≤ Valued.v (u 0) * Valued.v g := mul_le_mul_of_nonneg_left hbound zero_le'

theorem invSet_isClopen (X : VFObject (M := M) (S.C.base : Set M) (N + k)) : IsClopen (invSet X) := by
  obtain ⟨c, hc0, hc⟩ := exists_inv_lower X
  have hball : ∀ u : Fin 1 → VF M, ∀ hu : u 0 ≠ 0, ∀ z ∈ vfBall u (finiteValue (u 0) hu),
      Valued.v (z 0) = Valued.v (u 0) := by
    intro u hu z hz
    have h := hz 0
    have h' : Valued.v (z 0 - u 0) < Valued.v (u 0) := by
      rw [← vlt_iff]; exact h
    have e : z 0 = u 0 + (z 0 - u 0) := by ring
    rw [e]
    exact Valuation.map_add_eq_of_lt_left _ h'
  have hmem : ∀ u z : Fin 1 → VF M, Valued.v (z 0) = Valued.v (u 0) → (u ∈ invSet X ↔ z ∈ invSet X) := by
    intro u z he
    simp only [invSet, Set.mem_ofPred_eq, map_mul, he]
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro u hu
    by_cases hu0 : u 0 = 0
    · refine Filter.mem_of_superset (vfBall_mem_nhds modelValued_compatible u (finiteValue c hc0)) (fun z hz hzA => ?_)
      have h := hz 0
      rw [hu0, sub_zero] at h
      have h' : Valued.v (z 0) < Valued.v c := by rw [← vlt_iff]; exact h
      exact absurd (hc z hzA) (not_le.mpr h')
    · refine Filter.mem_of_superset (vfBall_mem_nhds modelValued_compatible u (finiteValue (u 0) hu0))
        (fun z hz hzA => hu ((hmem u z (hball u hu0 z hz)).mpr hzA))
  · rw [isOpen_iff_mem_nhds]
    intro u hu
    have hu0 : u 0 ≠ 0 := by
      intro h0
      obtain ⟨_, q, _, j, hj⟩ := hu
      rw [h0, zero_mul, map_zero] at hj
      exact absurd hj (not_le.mpr zero_lt_one)
    exact Filter.mem_of_superset (vfBall_mem_nhds modelValued_compatible u (finiteValue (u 0) hu0))
      (fun z hz => (hmem u z (hball u hu0 z hz)).mp hu)

theorem invSet_bounded (X : VFObject (M := M) (S.C.base : Set M) (N + k)) :
    ∃ γ : Gamma M, ∀ x ∈ invSet X, ∀ i, γ.val ≤ vfValue (x i) := by
  refine ⟨1, fun x hx i => ?_⟩
  rw [Subsingleton.elim i 0, ← vfValue_one', vle_iff, map_one]
  exact hx.1.le

theorem v_lt_one_of_value {e : VF M} {δ : Gamma M} (h1 : (1 : Gamma M) ≤ δ) (h : δ.val < vfValue e) :
    Valued.v e < 1 := by
  have h1' : (1 : Gamma M).val < vfValue e := lt_of_le_of_lt (show (1 : Gamma M).val ≤ δ.val from h1) h
  have := (vlt_iff (1 : VF M) e).mp (by rw [vfValue_one']; exact h1')
  rwa [map_one] at this

/-- **A support radius of the base for an object.** -/
theorem obj_support_radius (X : VFObject (M := M) (S.C.base : Set M) (N + k)) :
    ∃ e : VF M, e ≠ 0 ∧ e.val ∈ (S.C.base : Set M) ∧ 1 ≤ Valued.v e ∧
      ∀ q ∈ X.carrier.carrier, ∀ j : Fin N, Valued.v (q.1 (Fin.castAdd k j)) < Valued.v e := by
  obtain ⟨δ, hδ, hinv⟩ := clopen_has_named_invariant_radius S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible (invSet X) (invSet_definable X) (invSet_isClopen X) (invSet_bounded X)
  have hδ' : Bounded.GammaNamed (S.C.base : Set M) (max δ 1) :=
    gamma_max_named δ 1 hδ (Bounded.gammaNamed_one S.hc _)
  obtain ⟨e₀, he₀, he₀S, -, hval⟩ := S.exists_point_above (max δ 1) hδ'
  have he₀1 : Valued.v e₀ < 1 := v_lt_one_of_value (le_max_right _ _) hval
  refine ⟨e₀⁻¹, inv_ne_zero he₀, S.inv_mem_base he₀S, ?_, fun q hq j => ?_⟩
  · rw [map_inv₀]
    exact (one_le_inv₀ (v_pos he₀)).mpr he₀1.le
  · set p := q.1 (Fin.castAdd k j)
    rw [map_inv₀]
    by_cases hp1 : Valued.v p ≤ 1
    · exact lt_of_le_of_lt hp1 ((one_lt_inv₀ (v_pos he₀)).mpr he₀1)
    · have hp1' : 1 < Valued.v p := lt_of_not_ge hp1
      have hp0 : p ≠ 0 := by intro h; rw [h, map_zero] at hp1'; exact absurd hp1' (not_lt.mpr zero_le')
      let u : Fin 1 → VF M := fun _ => p⁻¹
      have hu : u ∈ invSet X := ⟨by show Valued.v p⁻¹ < 1; rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hp1',
        q, hq, j, by
        show 1 ≤ Valued.v (p⁻¹ * p)
        rw [inv_mul_cancel₀ hp0, map_one]⟩
      have h0 : (0 : Fin 1 → VF M) ∉ invSet X := fun ⟨_, _, _, _, hj⟩ => by
        rw [Pi.zero_apply, zero_mul, map_zero] at hj; exact absurd hj (not_le.mpr zero_lt_one)
      have hnc : ¬ Congruent (fun _ => δ) u 0 := fun hc => h0 ((hinv u 0 hc).mp hu)
      have hvu : vfValue (p⁻¹) ≤ δ.val := by
        by_contra hlt
        exact hnc (fun i => by
          show δ.val < vfValue (p⁻¹ - 0)
          rw [sub_zero]; exact lt_of_not_ge hlt)
      have hlt : vfValue (p⁻¹) < vfValue e₀ :=
        lt_of_le_of_lt (hvu.trans (show δ.val ≤ (max δ 1).val from le_max_left _ _)) hval
      have h' : Valued.v e₀ < Valued.v p⁻¹ := (vlt_iff _ _).mp hlt
      rw [map_inv₀] at h'
      exact (lt_inv_comm₀ (v_pos he₀) (v_pos hp0)).mp h'

/-- **A common support radius for a list of terms.** -/
theorem list_support_radius (L : List (Bounded.HomRep (M := M) (S.C.base : Set M) N)) :
    ∃ e : VF M, e ≠ 0 ∧ e.val ∈ (S.C.base : Set M) ∧ 1 ≤ Valued.v e ∧
      ∀ X ∈ L, ∀ q ∈ X.2.carrier.carrier, ∀ j : Fin N, Valued.v (q.1 (Fin.castAdd X.1 j)) < Valued.v e := by
  induction L with
  | nil => exact ⟨1, one_ne_zero, S.one_mem_base, by rw [map_one], fun X hX => absurd hX List.not_mem_nil⟩
  | cons X L ih =>
    obtain ⟨e, he0, heS, he1, he⟩ := ih
    obtain ⟨e', he'0, he'S, he'1, he'⟩ := obj_support_radius X.2
    refine ⟨e * e', mul_ne_zero he0 he'0, base_closed (Bounded.vf_mul_mem_closure (mem_closure_of_mem heS)
      (mem_closure_of_mem he'S)), ?_, fun Y hY q hq j => ?_⟩
    · rw [map_mul]; exact one_le_mul he1 he'1
    · rw [map_mul]
      rcases List.mem_cons.mp hY with rfl | hY
      · exact lt_of_lt_of_le (he' q hq j) (le_mul_of_one_le_left zero_le' he1)
      · exact lt_of_lt_of_le (he Y hY q hq j) (le_mul_of_one_le_right zero_le' he'1)

theorem valueAt_eq_zero_of_out {X : VFObject (M := M) (S.C.base : Set M) (N + k)} {e : VF M}
    (he : ∀ q ∈ X.carrier.carrier, ∀ j : Fin N, Valued.v (q.1 (Fin.castAdd k j)) < Valued.v e)
    (a : Fin N → VF M) (ha : ∃ j, Valued.v e ≤ Valued.v (a j)) :
    Bounded.valueAt S.hc G X a = 0 := by
  show Bounded.toKRC S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject X a)) = 0
  rw [Bounded.cls_of_empty S.hc G _ ?_, map_zero]
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨j, hj⟩ := ha
  have h : (Fin.append a p.1, p.2) ∈ X.carrier.carrier := hp
  have := he _ h j
  simp only [Fin.append_left] at this
  exact absurd hj (not_le.mpr this)

/-- **Every function vanishes outside an open polydisc of radius `v(e)`, `e ∈ VF(S)ˣ`.** -/
theorem exists_support_radius (f : S.Fun N) :
    ∃ e : VF M, e ≠ 0 ∧ e.val ∈ (S.C.base : Set M) ∧
      ∀ a : Fin N → VF M, (∃ j, Valued.v e ≤ Valued.v (a j)) → Setting.Fun.value S f a = 0 := by
  induction f using Quotient.inductionOn with | _ R => ?_
  obtain ⟨e, he0, heS, -, he⟩ := list_support_radius (S := S) (R.pos ++ R.neg)
  refine ⟨e, he0, heS, fun a ha => ?_⟩
  show (R.pos.map fun X => Bounded.valueAt S.hc G X.2 a).sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 a).sum = 0
  have hz : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) N), (∀ X ∈ L, X ∈ R.pos ++ R.neg) →
      (L.map fun X => Bounded.valueAt S.hc G X.2 a).sum = 0 := by
    intro L hL
    induction L with
    | nil => rfl
    | cons X L ih =>
      rw [List.map_cons, List.sum_cons, valueAt_eq_zero_of_out (he X (hL X List.mem_cons_self)) a ha,
        zero_add, ih (fun Y hY => hL Y (List.mem_cons_of_mem _ hY))]
  rw [hz R.pos (fun X hX => List.mem_append_left _ hX), hz R.neg (fun X hX => List.mem_append_right _ hX), sub_zero]

end Support

/-! ### Every representative has Fourier data -/

section Data

variable {S : Setting M} {n : ℕ}

theorem exists_xsupp (F : S.Fun (1 + n)) :
    ∃ e : VF M, e ≠ 0 ∧ e.val ∈ (S.C.base : Set M) ∧ XSupp e F := by
  obtain ⟨e, he0, heS, he⟩ := exists_support_radius F
  refine ⟨e, he0, heS, fun d x hx => he _ ?_⟩
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨Fin.natAdd 1 i, by rw [Fin.append_right]; exact hi⟩

theorem exists_xconst (F : S.Fun (1 + n)) :
    ∃ r : VF M, r ≠ 0 ∧ r.val ∈ (S.C.base : Set M) ∧ XConst r F := by
  obtain ⟨δ, hδ, -, hconst⟩ := irep_uniform_radius F
  obtain ⟨r, hr0, hrS, -, hval⟩ := S.exists_point_above δ hδ
  refine ⟨r, hr0, hrS, fun d x x' hxx => hconst d x x' (fun i => ?_)⟩
  exact lt_trans hval ((vlt_iff _ _).mpr (hxx i))

/-- **Every representative has Fourier data**: in the bounded setting every integrable function is a
Schwartz–Bruhat function (Definition 4.7 with a uniform radius of constancy in `Γ(S)`). -/
theorem exists_fourierData (F : S.Fun (1 + n)) : Nonempty (FourierData F) := by
  obtain ⟨e₁, he₁0, he₁, hs⟩ := exists_xsupp F
  obtain ⟨r, hr0, hr, hc⟩ := exists_xconst F
  exact ⟨⟨e₁, r, he₁0, hr0, he₁, hr, hs, hc⟩⟩

end Data

end FourierSection4.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

section FourierIFn

variable {S : Setting M} {n : ℕ}

/-- The data chosen for a representative. -/
noncomputable def chosenData (F : S.Fun (1 + n)) : FourierData F := (exists_fourierData F).some

variable (S n) in
/-- **The Fourier transform** `𝓕 : ifn(VFⁿ) → ifn(VFⁿ)` (Definition 4.1, Lemma 4.2): the class of the global
transform of a representative. -/
noncomputable def fourierIFn (f : IFn S n) : IFn S n :=
  Submodule.Quotient.mk (chosenData (Quotient.out f : IRep S n).1).hatRep

/-- **The values of `f̂`**: at every point `b`, `f̂(b) = ∫ f exp_b`, computed over `S⁰⟨b⟩`. -/
theorem valueKCC_fourierIFn (f : IFn S n) (b : Fin n → VF M) :
    valueKCC (fourierIFn S n f) b =
      fourierAt (ext0 S b) b (coord_mem_ext0 (S := S) b) (ifnBc (base_subset_ext0 S b) f) := by
  rw [fourierIFn, valueKCC_mk, kccAt_hatRep]
  congr 1
  conv_rhs => rw [← Quotient.out_eq f]
  rfl

/-- `𝓕` does not depend on the choices: any representative with any data gives `𝓕 f`. -/
theorem fourierIFn_eq (F : IRep S n) (D : FourierData F.1) :
    fourierIFn S n (Submodule.Quotient.mk F) = Submodule.Quotient.mk D.hatRep := by
  refine ifn_ext fun b => ?_
  rw [valueKCC_fourierIFn, valueKCC_mk, kccAt_hatRep]

end FourierIFn

end FourierSection4.Bdd
