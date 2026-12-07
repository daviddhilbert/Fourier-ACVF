import FourierSection5.QuestionCSeparationProof
import FourierSection5.QuestionCSeparationTransfer

/-! First-order transfer of two distinct named values over real parameter bases. -/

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
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section7 DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open SpecialTransformations.Section3.GammaParameters

namespace FourierSection5.Bdd

variable {M I : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private def weightNonzeroFormula (i : I) : LRV.Formula I :=
  Relations.formula (L := LRV) Rel.memRV ![Term.var i] ⊓
    ((Term.var i).equal (Term.func Fn.rvZero Fin.elim0)).not

omit [M ⊨ Axioms.ACVF] in
private theorem weightNonzeroFormula_realize (i : I) (a : I → M) :
    (weightNonzeroFormula i).Realize a ↔ NonzeroRV (a i) := by
  have h₁ : (fun j => (![Term.var i] j : LRV.Term I).realize a) = ![a i] := by
    funext j
    fin_cases j
    rfl
  have h₀ : (Term.func Fn.rvZero Fin.elim0 : LRV.Term I).realize a = iRVZero := by
    rw [Term.realize_func]
    exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)
  simp only [weightNonzeroFormula, Formula.realize_inf, Formula.realize_rel,
    Formula.realize_not, Formula.realize_equal, Term.realize_var, h₁, h₀, NonzeroRV, iRV]

private def weightOrderFormula (i j : I) : LRV.Formula I :=
  Relations.formula (L := LRV) Rel.rvLe ![Term.var i, Term.var j]

private theorem weightOrderFormula_realize (i j : I) (a : I → M)
    (hi : NonzeroRV (a i)) (hj : NonzeroRV (a j)) :
    (weightOrderFormula i j).Realize a ↔ codeValue (a i) ≤ codeValue (a j) := by
  have ht : (fun k => (![Term.var i, Term.var j] k : LRV.Term I).realize a) = ![a i, a j] := by
    funext k
    fin_cases k <;> rfl
  rw [weightOrderFormula, Formula.realize_rel, ht]
  change iLe (a i) (a j) ↔ _
  exact (rv_le_normalize (a i) (a j) hi.1 hj.1).symm.trans (EndpointLogic.codeLe_iff _ _ hi hj)

private def weightEqualityFormula (i j : I) : LRV.Formula I :=
  weightOrderFormula i j ⊓ weightOrderFormula j i

private theorem weightEqualityFormula_realize (i j : I) (a : I → M)
    (hi : NonzeroRV (a i)) (hj : NonzeroRV (a j)) :
    (weightEqualityFormula i j).Realize a ↔ codeValue (a i) = codeValue (a j) := by
  rw [weightEqualityFormula, Formula.realize_inf, weightOrderFormula_realize i j a hi hj,
    weightOrderFormula_realize j i a hj hi, le_antisymm_iff]

private def weightFibreFormula (D : LRV.Formula (I ⊕ Fin 1)) : LRV.Formula (I ⊕ Fin 1) :=
  let Dtest := D.relabel (Sum.map Sum.inl id)
  let x := (Sum.inl (Sum.inr 0) : (I ⊕ Fin 1) ⊕ Fin 1)
  let y := (Sum.inr 0 : (I ⊕ Fin 1) ⊕ Fin 1)
  weightNonzeroFormula (.inr 0) ⊓
    (Dtest.iff (weightNonzeroFormula y ⊓ weightEqualityFormula y x)).iAlls (Fin 1)

private theorem weightFibreFormula_realize (D : LRV.Formula (I ⊕ Fin 1)) (p : I → M)
    (x : Fin 1 → M) : (weightFibreFormula D).Realize (Sum.elim p x) ↔
    NonzeroRV (x 0) ∧ ∀ y : Fin 1 → M,
      D.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {codeValue (x 0)} := by
  have hparam (y : Fin 1 → M) : Sum.elim (Sum.elim p x) y ∘
      Sum.map (Sum.inl : I → I ⊕ Fin 1) id = Sum.elim p y := by
    funext z
    cases z <;> rfl
  simp only [weightFibreFormula, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_relabel, weightNonzeroFormula_realize, Sum.elim_inr, hparam]
  apply and_congr_right
  intro hx
  apply forall_congr'
  intro y
  refine iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨hy, he⟩
    have h := (weightEqualityFormula_realize (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0) (.inl (.inr 0))
      (Sum.elim (Sum.elim p x) y) hy hx).mp he
    exact (gammaPullback_mem_codeValue_iff _ _ hy).mpr (Set.mem_singleton_iff.mpr h)
  · intro hy
    have hs : NonzeroRV (y 0) := ⟨hy.1, hy.2.1⟩
    exact ⟨hs, (weightEqualityFormula_realize (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0) (.inl (.inr 0))
      (Sum.elim (Sum.elim p x) y) hs hx).mpr
      (Set.mem_singleton_iff.mp ((gammaPullback_mem_codeValue_iff _ _ hs).mp hy))⟩

private def weightProjection (i : Fin 2) : I ⊕ Fin 1 → I ⊕ Fin 2 :=
  Sum.map id (fun _ => i)

/-- A formula saying that two predicates are the full code fibres of distinct values. -/
def separationNamedWeightsFormula (D E : LRV.Formula (I ⊕ Fin 1)) : LRV.Formula I :=
  (((weightFibreFormula D).relabel (weightProjection 0) ⊓
    (weightFibreFormula E).relabel (weightProjection 1)) ⊓
    (weightEqualityFormula (.inr 0) (.inr 1)).not).iExs (Fin 2)

/-- The named weight formula expresses two distinct values and gives their entire code fibres. -/
theorem separationNamedWeightsFormula_realize (D E : LRV.Formula (I ⊕ Fin 1)) (p : I → M) :
    (separationNamedWeightsFormula D E).Realize p ↔
    ∃ γ δ : Values.Gamma (M := M), γ ≠ δ ∧
      (∀ y : Fin 1 → M, D.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {γ}) ∧
      (∀ y : Fin 1 → M, E.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {δ}) := by
  have hparam (x : Fin 2 → M) (i : Fin 2) :
      Sum.elim p x ∘ weightProjection i = Sum.elim p (fun _ => x i) := by
    funext j
    cases j <;> rfl
  simp only [separationNamedWeightsFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_not, Formula.realize_relabel, hparam, weightFibreFormula_realize]
  constructor
  · rintro ⟨x, ⟨⟨h₀, hD⟩, h₁, hE⟩, hne⟩
    exact ⟨codeValue (x 0), codeValue (x 1), fun he =>
      hne ((weightEqualityFormula_realize (I := I ⊕ Fin 2) (.inr 0) (.inr 1)
        (Sum.elim p x) h₀ h₁).mpr he), hD, hE⟩
  · rintro ⟨γ, δ, hne, hD, hE⟩
    obtain ⟨v, hv, hvγ⟩ := EndpointLogic.codeValue_surjective γ
    obtain ⟨w, hw, hwδ⟩ := EndpointLogic.codeValue_surjective δ
    refine ⟨![v, w], ⟨⟨hv, ?_⟩, hw, ?_⟩, ?_⟩
    · change ∀ y : Fin 1 → M, D.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {codeValue v}
      simpa only [hvγ] using hD
    · change ∀ y : Fin 1 → M, E.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {codeValue w}
      simpa only [hwδ] using hE
    · intro he
      have h := (weightEqualityFormula_realize (I := I ⊕ Fin 2) (.inr 0) (.inr 1)
        (Sum.elim p ![v, w]) hv hw).mp he
      exact hne (hvγ.symm.trans (h.trans hwδ))

private theorem weightFormula_definable (B : Base (M := M))
    (hc : CanonicalStructure.IsCanonical (M := M))
    (D : LRV.Formula (I ⊕ Fin 1)) (p : I → M) (hp : ∀ i, p i ∈ B.real)
    (γ : Values.Gamma (M := M))
    (hD : ∀ y : Fin 1 → M, D.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {γ}) :
    GammaDefinableClosureAtBase B γ := by
  let f (i : I) : B.real := ⟨p i, hp i⟩
  have hd : B.real.Definable LRV {y : Fin 1 → M | y 0 ∈ Values.gammaPullback {γ}} := by
    apply Set.definable_iff_exists_formula_sum.mpr
    refine ⟨D.relabel (Sum.map f id), ?_⟩
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel]
    have he : Sum.elim (Subtype.val : B.real → M) y ∘ Sum.map f id = Sum.elim p y := by
      funext j
      cases j <;> rfl
    rw [he]
    exact (hD y).symm
  apply real_definableOverBase
  refine raw_definableOver_sorted hc B.real (fun _ => .rv) _ hd ?_
  intro y hy i
  fin_cases i
  exact hy.1

/-- A realization gives two distinct named values over any base containing its parameters. -/
theorem separation_reconstruct_named_weights (B : Base (M := M))
    (hc : CanonicalStructure.IsCanonical (M := M))
    (D E : LRV.Formula (I ⊕ Fin 1)) (p : I → M) (hp : ∀ i, p i ∈ B.real)
    (h : (separationNamedWeightsFormula D E).Realize p) :
    ∃ γ δ : Values.Gamma (M := M), γ ≠ δ ∧
      GammaDefinableClosureAtBase B γ ∧ GammaDefinableClosureAtBase B δ ∧
      (∀ y : Fin 1 → M, D.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {γ}) ∧
      (∀ y : Fin 1 → M, E.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {δ}) := by
  obtain ⟨γ, δ, hne, hD, hE⟩ := (separationNamedWeightsFormula_realize D E p).mp h
  exact ⟨γ, δ, hne, weightFormula_definable B hc D p hp γ hD,
    weightFormula_definable B hc E p hp δ hE, hD, hE⟩

/-- Two distinct values named over a real base admit a joint formula over finitely many of its parameters. -/
theorem separation_encode_named_weights (S : Set M) {γ δ : Values.Gamma (M := M)}
    (hγ : GammaDefinableClosureAtBase ⟨S, ∅⟩ γ)
    (hδ : GammaDefinableClosureAtBase ⟨S, ∅⟩ δ) (hne : γ ≠ δ) :
    ∃ (n : ℕ) (D E : LRV.Formula (Fin n ⊕ Fin 1)) (p : Fin n → M),
      (∀ i, p i ∈ S) ∧
      (∀ y : Fin 1 → M, D.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {γ}) ∧
      (∀ y : Fin 1 → M, E.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {δ}) ∧
      (separationNamedWeightsFormula D E).Realize p := by
  have hraw (α : Values.Gamma (M := M))
      (hα : GammaDefinableClosureAtBase ⟨S, ∅⟩ α) :
      S.Definable LRV {y : Fin 1 → M | y 0 ∈ Values.gammaPullback {α}} :=
    ((base_empty_iff S (fun _ => .rv) _).mp hα).raw_definable
  obtain ⟨F, hF, hD⟩ := Set.definable_iff_finitely_definable.mp (hraw γ hγ)
  obtain ⟨G, hG, hE⟩ := Set.definable_iff_finitely_definable.mp (hraw δ hδ)
  let K := F ∪ G
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp
    (hD.mono (show (F : Set M) ⊆ K from fun _ h => Finset.mem_union_left _ h))
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp
    (hE.mono (show (G : Set M) ⊆ K from fun _ h => Finset.mem_union_right _ h))
  let e := Fintype.equivFin ↥(K : Set M)
  let p := fun i => (e.symm i).val
  have hparam (y : Fin 1 → M) : Sum.elim p y ∘ Sum.map e id = Sum.elim Subtype.val y := by
    funext i
    cases i <;> simp [p]
  have h₁ (y : Fin 1 → M) : (φ.relabel (Sum.map e id)).Realize (Sum.elim p y) ↔
      y 0 ∈ Values.gammaPullback {γ} := by
    rw [Formula.realize_relabel, hparam]
    exact (Iff.of_eq (congrArg (fun A => y ∈ A) hφ)).symm
  have h₂ (y : Fin 1 → M) : (ψ.relabel (Sum.map e id)).Realize (Sum.elim p y) ↔
      y 0 ∈ Values.gammaPullback {δ} := by
    rw [Formula.realize_relabel, hparam]
    exact (Iff.of_eq (congrArg (fun A => y ∈ A) hψ)).symm
  refine ⟨_, _, _, p, ?_, h₁, h₂, (separationNamedWeightsFormula_realize _ _ p).mpr
    ⟨γ, δ, hne, h₁, h₂⟩⟩
  intro i
  exact (Finset.mem_union.mp (e.symm i).property).elim (fun h => hF h) (fun h => hG h)

/-- Two distinct named values admit one pair of defining formulas over finite tuples in the setting and the Laurent base. -/
theorem separation_transfer_named_weights (P : PuiseuxAmbient) (T : Setting M)
    {γ δ : Values.Gamma (M := M)}
    (hγ : GammaDefinableClosureAtBase (LiftClasses.BT T.C.base) γ)
    (hδ : GammaDefinableClosureAtBase (LiftClasses.BT T.C.base) δ) (hne : γ ≠ δ) :
    ∃ (n : ℕ) (D E : LRV.Formula (Fin n ⊕ Fin 1)) (p : Fin n → M) (q : Fin n → P.N),
      (∀ i, p i ∈ qcBase T) ∧ (∀ i, q i ∈ P.G.real) ∧
      (∀ y : Fin 1 → M, D.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {γ}) ∧
      (∀ y : Fin 1 → M, E.Realize (Sum.elim p y) ↔ y 0 ∈ Values.gammaPullback {δ}) ∧
      ∃ γ' δ' : Values.Gamma (M := P.N), γ' ≠ δ' ∧
        GammaDefinableClosureAtBase (puiseuxLaurentBase P) γ' ∧
        GammaDefinableClosureAtBase (puiseuxLaurentBase P) δ' ∧
        (∀ y : Fin 1 → P.N, D.Realize (Sum.elim q y) ↔ y 0 ∈ Values.gammaPullback {γ'}) ∧
        (∀ y : Fin 1 → P.N, E.Realize (Sum.elim q y) ↔ y 0 ∈ Values.gammaPullback {δ'}) := by
  obtain ⟨n, D, E, p, hp, hD, hE, hvalid⟩ := separation_encode_named_weights (qcBase T) hγ hδ hne
  obtain ⟨q, hq, hqvalid⟩ := realize_over_puiseux_base_of_acvf T.hc T.C.model00 P _ ⟨p, hvalid⟩
  exact ⟨n, D, E, p, q, hp, hq, hD, hE,
    separation_reconstruct_named_weights (puiseuxLaurentBase P) P.hc D E q hq hqvalid⟩

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.separationNamedWeightsFormula_realize
#print axioms FourierSection5.Bdd.separation_reconstruct_named_weights
#print axioms FourierSection5.Bdd.separation_encode_named_weights
#print axioms FourierSection5.Bdd.separation_transfer_named_weights
