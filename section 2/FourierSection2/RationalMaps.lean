import FourierSection2.Example218K2

/-!
# Rational point maps

The language `L_RV` has no symbol for the inverse on `VF`. Its graph is nevertheless
`∅`-definable, so the inverse (with `0⁻¹ = 0`) has a definable code (`invCode_definableFun`),
and the real part of a definable closure is closed under it (`Setting.vfInv_mem_base`). A
polynomial in `(x, x⁻¹)` with coefficients in `VF(S)` is therefore a VF point map over `S`
(`Setting.ratVFPointMap`); off the locus where the inverted coordinates are nonzero it takes
the junk value given by `0⁻¹ = 0`. This is what the group law of `SL₂` needs in the
coordinates `Ĝ` of Example 2.18 (`Hecke.lean`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### The inverse on `VF` as a code -/

/-- An element of `VF` from a code of sort `VF`. -/
def vfMk (x : M) (hx : iVF x) : VFType (M := M) := ⟨x, hx⟩

/-- The code of the inverse on `VF`, with `0⁻¹ = 0`; the identity off `VF`. -/
def invCode (x : M) : M := if hx : iVF x then ((vfMk x hx)⁻¹).val else x

theorem invCode_val (a : VFType (M := M)) : invCode a.val = (a⁻¹).val := by
  unfold invCode
  rw [dif_pos a.property]
  rfl

theorem invCode_iff (x w : M) : invCode x = w ↔
    (iVF x ∧ x ≠ iVFZero ∧ iVF w ∧ iVFMul x w = iVFOne) ∨ (iVF x ∧ x = iVFZero ∧ w = iVFZero) ∨
      (¬ iVF x ∧ w = x) := by
  unfold invCode
  by_cases hx : iVF x
  · rw [dif_pos hx]
    by_cases h0 : x = iVFZero
    · have ha : vfMk x hx = 0 := Subtype.ext h0
      rw [ha, inv_zero]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨hx, h0, h.symm⟩)
      · rintro (⟨_, h, _⟩ | ⟨_, _, hw⟩ | ⟨h, _⟩)
        · exact absurd h0 h
        · exact hw.symm
        · exact absurd hx h
    · have ha : vfMk x hx ≠ 0 := fun h => h0 (congrArg Subtype.val h)
      constructor
      · intro h
        subst h
        exact Or.inl ⟨hx, h0, ((vfMk x hx)⁻¹).property, vfInv_val ha⟩
      · rintro (⟨_, _, hw, hm⟩ | ⟨_, h, _⟩ | ⟨h, _⟩)
        · have hm' : vfMk x hx * vfMk w hw = 1 := Subtype.ext hm
          have he : (vfMk x hx)⁻¹ = vfMk w hw := inv_eq_of_mul_eq_one_right hm'
          exact congrArg Subtype.val he
        · exact absurd h h0
        · exact absurd hx h
  · rw [dif_neg hx]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨hx, h.symm⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hw⟩)
      · exact absurd h hx
      · exact absurd h hx
      · exact hw.symm

/-- **The inverse on `VF` is `∅`-definable** (in the ambient structure). -/
theorem invCode_definableFun (S0 : Set M) {α : Type} (j : α) :
    S0.DefinableFun LRV (fun z : α → M => invCode (z j)) := by
  have hvf : ∀ k : Option α, S0.Definable LRV {v : Option α → M | iVF (v k)} := fun k =>
    ((definableAt_sort S0 .vf).raw_definable).preimage_comp (fun _ : Fin 1 => k)
  have hzero : S0.DefinableFun LRV (fun _ : Option α → M => iVFZero) :=
    ((Set.DefinableFun.fun_symbol (L := LRV) (M := M) Fn.vfZero).of_empty (A := S0)).comp
      (g := fun _ : Option α → M => (Fin.elim0 : Fin 0 → M)) (fun i => i.elim0)
  have hone : S0.DefinableFun LRV (fun _ : Option α → M => iVFOne) :=
    ((Set.DefinableFun.fun_symbol (L := LRV) (M := M) Fn.vfOne).of_empty (A := S0)).comp
      (g := fun _ : Option α → M => (Fin.elim0 : Fin 0 → M)) (fun i => i.elim0)
  have hmul : S0.DefinableFun LRV (fun v : Option α → M => iVFMul (v (some j)) (v none)) :=
    ((Set.DefinableFun.fun_symbol (L := LRV) (M := M) Fn.vfMul).of_empty (A := S0)).comp
      (g := fun v : Option α → M => ![v (some j), v none]) (fun i => by
        fin_cases i
        · exact Set.DefinableFun.proj LRV
        · exact Set.DefinableFun.proj LRV)
  have hx0 := (Set.DefinableFun.proj LRV (A := S0) (i := (some j : Option α))).ofPred_eq hzero
  have hw0 := (Set.DefinableFun.proj LRV (A := S0) (i := (none : Option α))).ofPred_eq hzero
  have hm1 := hmul.ofPred_eq hone
  have hwx := (Set.DefinableFun.proj LRV (A := S0) (i := (none : Option α))).ofPred_eq
    (Set.DefinableFun.proj LRV (A := S0) (i := (some j : Option α)))
  have hA := (((hvf (some j)).inter hx0.compl).inter (hvf none)).inter hm1
  have hB := ((hvf (some j)).inter hx0).inter hw0
  have hC := (hvf (some j)).compl.inter hwx
  show S0.Definable LRV (Function.tupleGraph _)
  convert (hA.union hB).union hC using 1
  ext v
  simp only [Function.tupleGraph, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
    Function.comp_apply]
  rw [invCode_iff]
  tauto

/-- The inverse on `VF` as a raw code of `Section5` (normalized structure). -/
theorem invCode_rawFun (hc : CanonicalStructure.IsCanonical (M := M)) (S0 : Set M) {α : Type} (j : α) :
    SpecialTransformations.Section5.RawFun S0 α (fun z => invCode (z j)) := by
  unfold SpecialTransformations.Section5.RawFun
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical hc]
  exact invCode_definableFun S0 j

/-! ### Polynomials in `(x, x⁻¹)` -/

section RatMaps

open SpecialTransformations.Section5

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

/-- The codes `(z, z⁻¹)` of the `VF` part of a code tuple. -/
def ratArgs {n a : ℕ} (z : Fin n ⊕ Fin a → M) : Fin (n + n) ⊕ Fin 0 → M :=
  Sum.elim (Fin.append (fun j => z (.inl j)) (fun j => invCode (z (.inl j)))) Fin.elim0

theorem ratArgs_definable (hc : CanonicalStructure.IsCanonical (M := M)) (S0 : Set M) {n a : ℕ}
    (j : Fin (n + n) ⊕ Fin 0) : RawFun S0 (Fin n ⊕ Fin a) (fun z => ratArgs z j) := by
  cases j with
  | inl i =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have e : (fun z : Fin n ⊕ Fin a → M => ratArgs z (.inl (Fin.castAdd n i))) = fun z => z (.inl i) := by
        funext z; simp only [ratArgs, Sum.elim_inl]; exact Fin.append_left _ _ i
      rw [e]; exact rawProj S0 (Sum.inl i : Fin n ⊕ Fin a)
    · have e : (fun z : Fin n ⊕ Fin a → M => ratArgs z (.inl (Fin.natAdd n i))) =
          fun z => invCode (z (.inl i)) := by
        funext z; simp only [ratArgs, Sum.elim_inl]; exact Fin.append_right _ _ i
      rw [e]; exact invCode_rawFun hc S0 (Sum.inl i : Fin n ⊕ Fin a)
  | inr i => exact i.elim0

theorem ratArgs_eq {n a : ℕ} (z : Fin n ⊕ Fin a → M) (x : Fin n → VFType (M := M))
    (hx : ∀ i, z (.inl i) = (x i).val) :
    ∀ i, ratArgs z (.inl i) = (Fin.append x (fun j => (x j)⁻¹) i).val := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [ratArgs, Sum.elim_inl, Fin.append_left]
    exact hx i
  · simp only [ratArgs, Sum.elim_inl, Fin.append_right]
    rw [hx i]
    exact invCode_val (x i)

/-- **A polynomial map in `(x, x⁻¹)`** on `VFⁿ × RVᵃ`, `(x, r) ↦ (P(x, x⁻¹), r)`. -/
def ratPointMap (hc : CanonicalStructure.IsCanonical (M := M)) (S0 : Set M) {n k a : ℕ}
    (P : Fin k → MvPolynomial (Fin (n + n)) (VF (M := M))) (hP : ∀ i d, ((P i).coeff d).val ∈ S0) :
    Map (PresentedSet.univ (pointSpace (M := M) n a) S0) (PresentedSet.univ (pointSpace (M := M) k a) S0) :=
  Map.ofCodes _ (fun q => (fun i => MvPolynomial.eval (Fin.append (vfAt q) (fun j => (vfAt q j)⁻¹)) (P i), q.2))
    (fun z => Sum.elim (fun i => mvPolynomialCode (P i) (ratArgs z)) (fun l => z (.inr l)))
    (by
      intro i
      cases i with
      | inl i =>
        exact @Set.DefinableFun.comp M LRV (CanonicalStructure.normalize (M := M)) (Fin (n + n) ⊕ Fin 0)
          (Fin n ⊕ Fin a) S0 _ inferInstance (fun z => ratArgs z) (fun j => ratArgs_definable hc S0 j)
          (mvPolynomialCode_definable (P i) (hP i))
      | inr l => exact rawProj (α := Fin n ⊕ Fin a) S0 (Sum.inr l))
    (by
      intro c
      refine ⟨fun i => ?_, fun l => c.property.2 l⟩
      change iVF (mvPolynomialCode (P i) (ratArgs c.val))
      rw [mvPolynomialCode_eq (P i) (ratArgs c.val) _ (ratArgs_eq c.val (vfAt (pDecode (pointSpace n a) c))
        (fun _ => rfl))]
      exact (MvPolynomial.eval _ (P i)).property)
    (by
      intro c
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      exact mvPolynomialCode_eq (P i) _ _ (ratArgs_eq c.val (vfAt (pDecode (pointSpace n a) c))
        (fun _ => rfl)))

theorem ratPointMap_value (hc : CanonicalStructure.IsCanonical (M := M)) (S0 : Set M) {n k a : ℕ}
    (P : Fin k → MvPolynomial (Fin (n + n)) (VF (M := M))) (hP : ∀ i d, ((P i).coeff d).val ∈ S0)
    (q : PresentedSet.univ (pointSpace (M := M) n a) S0) :
    (ratPointMap hc S0 P hP q).val =
      (fun i => MvPolynomial.eval (Fin.append (vfAt q.val) (fun j => (vfAt q.val j)⁻¹)) (P i), q.val.2) := rfl

end RatMaps

namespace Setting

/-- **`VF(S)` is closed under inverses**: the real part of a definable closure is. -/
theorem vfInv_mem_base (T : Setting M) {x : VFType (M := M)} (hx : x.val ∈ T.base.real) :
    (x⁻¹).val ∈ T.base.real := by
  have hcl : (closureBase T.base).real = T.base.real := by rw [T.closureBase_base]
  rw [← hcl] at hx ⊢
  obtain ⟨σ, hσ⟩ := hx
  have he : σ = .vf := CanonicalStructure.sort_unique hM (hσ.proper x.val (Set.mem_singleton _)) x.property
  subst he
  exact ⟨.vf, definableClosureAtBase_vf_inv T.base x hσ⟩

/-- **`VF(S)`** as a subfield of `VF`. -/
def baseSubfield (T : Setting M) : Subfield (VFType (M := M)) :=
  { T.baseSubring with inv_mem' := fun _ hx => T.vfInv_mem_base hx }

variable (S : Setting M)

/-- **A VF point map given by polynomials in `(z, z⁻¹)`** with coefficients in `VF(S)`. -/
def ratVFPointMap {m n : ℕ} (P : Fin (n+1) → MvPolynomial (Fin ((m+1) + (m+1))) (VFType (M := M)))
    (hP : ∀ i d, ((P i).coeff d).val ∈ S.base.real) : S.VFPointMap m n where
  toFun z i := MvPolynomial.eval (Fin.append z (fun j => (z j)⁻¹)) (P i)
  map a := ratPointMap S.hc S.base.real P hP (a := a)
  map_val _ _ := rfl
  mem z i := by
    have hv : ∀ j, Fin.append z (fun j => (z j)⁻¹) j ∈ (S.extendVF z).baseSubfield := by
      intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · rw [Fin.append_left]; exact S.extendVF_contains z j
      · rw [Fin.append_right]; exact (S.extendVF z).vfInv_mem_base (S.extendVF_contains z j)
    have hs : ∀ d ∈ (P i).support, (P i).coeff d ∈ (S.extendVF z).baseSubfield :=
      fun d _ => (S.base_le_extendVF z).1 (hP i d)
    exact MvPolynomial.eval_mem hs hv

theorem ratVFPointMap_apply {m n : ℕ} (P : Fin (n+1) → MvPolynomial (Fin ((m+1) + (m+1))) (VFType (M := M)))
    (hP : ∀ i d, ((P i).coeff d).val ∈ S.base.real) (z : Fin (m+1) → VFType (M := M)) (i : Fin (n+1)) :
    (S.ratVFPointMap P hP).toFun z i = MvPolynomial.eval (Fin.append z (fun j => (z j)⁻¹)) (P i) := rfl

end Setting

end FourierSection2
