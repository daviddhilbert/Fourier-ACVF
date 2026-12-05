import FourierSection5.QuestionCRenormPieces
import FourierSection5.QuestionCChartAlgebra
import FourierSection5.QuestionCImplicitBall
import FourierSection5.QuestionCMain

/-!
# Definable clopen tubes for polynomial zero sets

On each chart, a good product determines a unique candidate retraction.
The finite atlas gives a retraction by minimizing displacement and using the atlas
order to resolve ties.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open MvPolynomial Prod.Lex Classical Filter Topology FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section7 SpecialTransformations.Section8 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [sM : LRV.Structure M] [M ⊨ Axioms.ACVF]

private structure TubeChart (S : Setting M) (n : ℕ) where
  m : ℕ
  k : ℕ
  coords : Fin m ⊕ Fin k ≃ Fin n
  q : Fin k → MvPolynomial (Fin m ⊕ Fin k) (VF M)
  s : MvPolynomial (Fin m ⊕ Fin k) (VF M)
  q_base : ∀ i d, ((q i).coeff d).val ∈ (S.C.base : Set M)
  s_base : ∀ d, (s.coeff d).val ∈ (S.C.base : Set M)

namespace TubeChart

variable {S : Setting M} {n : ℕ} (c : TubeChart S n)

private def free (x : Fin n → VF M) : Fin c.m → VF M :=
  fun i => x (c.coords (.inl i))

private def pivot (x : Fin n → VF M) : Fin c.k → VF M :=
  fun j => x (c.coords (.inr j))

private def join (u : Fin c.m → VF M) (z : Fin c.k → VF M) : Fin n → VF M :=
  Sum.elim u z ∘ c.coords.symm

@[simp] private theorem free_join (u : Fin c.m → VF M) (z : Fin c.k → VF M) :
    c.free (c.join u z) = u := by
  funext i
  simp [free, join]

@[simp] private theorem pivot_join (u : Fin c.m → VF M) (z : Fin c.k → VF M) :
    c.pivot (c.join u z) = z := by
  funext i
  simp [pivot, join]

@[simp] private theorem join_split (x : Fin n → VF M) : c.join (c.free x) (c.pivot x) = x := by
  funext i
  obtain ⟨j, rfl⟩ := c.coords.surjective i
  cases j <;> simp [join, free, pivot]

end TubeChart

section Atlas

variable {n : ℕ} (S : Setting M)

private def tubePolynomialLift {σ : Type} (G : MvPolynomial σ (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) : MvPolynomial σ S.fieldBase.field :=
  ∑ d ∈ G.support, monomial d ⟨G.coeff d, (S.mem_fieldBase _).mpr (hG d)⟩

private theorem tubePolynomialLift_map {σ : Type} (G : MvPolynomial σ (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) :
    MvPolynomial.map S.fieldBase.field.subtype (tubePolynomialLift S G hG) = G := by
  simp only [tubePolynomialLift, map_sum, map_monomial]
  exact G.as_sum.symm

private theorem tubePolynomial_map_base {σ : Type} (p : MvPolynomial σ S.fieldBase.field) (d : σ →₀ ℕ) :
    ((MvPolynomial.map S.fieldBase.field.subtype p).coeff d).val ∈ (S.C.base : Set M) := by
  rw [MvPolynomial.coeff_map]
  exact (S.mem_fieldBase _).mp (p.coeff d).property

variable {S} {P : MvPolynomial (Fin n) S.fieldBase.field}

private abbrev ChartFree (c : RelChart P) := ((Set.range c.pivots)ᶜ : Set (Fin n))

private def chartCoords (c : RelChart P) :
    Fin (Fintype.card (ChartFree c)) ⊕ Fin c.k ≃ Fin n :=
  (Equiv.sumCongr (Fintype.equivFin (ChartFree c)).symm
    (Equiv.ofInjective c.pivots c.pivots.injective)).trans
    ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range c.pivots)))

private theorem chartCoords_pivot (c : RelChart P) (j : Fin c.k) :
    chartCoords c (.inr j) = c.pivots j := by
  rfl

private def chartTransport (c : RelChart P) :
    MvPolynomial (Fin n) S.fieldBase.field →+*
      MvPolynomial (Fin (Fintype.card (ChartFree c)) ⊕ Fin c.k) (VF M) :=
  (MvPolynomial.map S.fieldBase.field.subtype).comp (rename (chartCoords c).symm).toRingHom

private abbrev tubeChartOf (c : RelChart P) : TubeChart S n where
  m := Fintype.card (ChartFree c)
  k := c.k
  coords := chartCoords c
  q i := chartTransport c (c.q i)
  s := chartTransport c c.s
  q_base _ := tubePolynomial_map_base S _
  s_base := tubePolynomial_map_base S _

private theorem chartTransport_eval (c : RelChart P) (p : MvPolynomial (Fin n) S.fieldBase.field)
    (u : Fin (tubeChartOf c).m → VF M) (z : Fin (tubeChartOf c).k → VF M) :
    (chartTransport c p).eval (Sum.elim u z) =
      eval₂Hom S.fieldBase.field.subtype ((tubeChartOf c).join u z) p := by
  change eval (Sum.elim u z)
    (MvPolynomial.map S.fieldBase.field.subtype (rename (chartCoords c).symm p)) = _
  rw [eval_map, eval₂_rename]
  rfl

private theorem chartTransport_delta (c : RelChart P) :
    chartTransport c c.delta = pivotJacobian (tubeChartOf c).q := by
  rw [RelChart.delta, RingHom.map_det, pivotJacobian]
  congr 1
  apply Matrix.ext
  intro i j
  change chartTransport c (pderiv (c.pivots j) (c.q i)) =
    pderiv (.inr j) (chartTransport c (c.q i))
  have hj : (chartCoords c).symm (c.pivots j) = .inr j :=
    (chartCoords c).symm_apply_eq.mpr (chartCoords_pivot c j)
  change MvPolynomial.map S.fieldBase.field.subtype
    (rename (chartCoords c).symm (pderiv (c.pivots j) (c.q i))) =
    pderiv (.inr j) (MvPolynomial.map S.fieldBase.field.subtype
      (rename (chartCoords c).symm (c.q i)))
  rw [pderiv_map]
  congr 1
  rw [← hj, pderiv_rename (chartCoords c).symm.injective]

private theorem tubeChartOf_regular_iff (c : RelChart P)
    (u : Fin (tubeChartOf c).m → VF M) (z : Fin (tubeChartOf c).k → VF M) :
    RegularPoint (tubeChartOf c).q (tubeChartOf c).s u z ↔
      c.Contains S.fieldBase.field.subtype ((tubeChartOf c).join u z) := by
  unfold RegularPoint RelChart.Contains
  change (∀ i, (chartTransport c (c.q i)).eval _ = 0) ∧
    (chartTransport c c.s * pivotJacobian (tubeChartOf c).q).eval _ ≠ 0 ↔ _
  refine and_congr (forall_congr' fun i => ?_) ?_
  · rw [chartTransport_eval c (c.q i) u z]
    rfl
  · rw [← chartTransport_delta c]
    change (eval (Sum.elim u z)) (_ * _) ≠ 0 ↔ _
    rw [map_mul, chartTransport_eval c c.s u z, chartTransport_eval c c.delta u z]
    rfl

private theorem exists_tubeCharts (S : Setting M) (G : MvPolynomial (Fin n) (VF M))
    (hG : OverBase S G) :
    ∃ (N : ℕ) (charts : Fin N → TubeChart S n),
      (∀ i u z, RegularPoint (charts i).q (charts i).s u z → G.eval ((charts i).join u z) = 0) ∧
      ∀ x, G.eval x = 0 → ∃ i, RegularPoint (charts i).q (charts i).s
        ((charts i).free x) ((charts i).pivot x) := by
  let : CharZero (VF M) := DiamondIntegral.Section6.vf_charZero_of_model00 S.C.model00
  let : CharZero S.fieldBase.field := ⟨fun a b h => Nat.cast_injective
    (by simpa only [map_natCast] using congrArg S.fieldBase.field.subtype h)⟩
  let P := tubePolynomialLift S G hG
  have hEval (x : Fin n → VF M) : eval₂Hom S.fieldBase.field.subtype x P = G.eval x := by
    rw [coe_eval₂Hom, eval₂_eq_eval_map]
    exact congrArg (eval x) (tubePolynomialLift_map S G hG)
  obtain ⟨atlas, _, hAtlas⟩ := exists_finite_atlas.{0, 0, 0} P
  refine ⟨atlas.length, fun i => tubeChartOf atlas[i], ?_, ?_⟩
  · intro i u z hreg
    rw [← hEval]
    exact (atlas[i]).zero_of_contains _ _ ((tubeChartOf_regular_iff _ _ _).mp hreg)
  · intro x hx
    obtain ⟨c, hc, hreg⟩ := (hAtlas (VF M) S.fieldBase.field.subtype x).mp ((hEval x).trans hx)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
    refine ⟨i, (tubeChartOf_regular_iff _ _ _).mpr ?_⟩
    rw [TubeChart.join_split]
    rw [show atlas[i] = c from hi]
    exact hreg

end Atlas

/-- An eligible good product contains the input and the candidate, with the same free
coordinates. Each radius lies between `Valued.v (G.eval x)` and `1`. -/
private def TubeChart.Candidate {S : Setting M} {n : ℕ} (c : TubeChart S n)
    (G : MvPolynomial (Fin n) (VF M)) (x y : Fin n → VF M) : Prop :=
  ∃ u₀ z₀ h t, GoodProduct c.q c.s u₀ z₀ h t ∧
    c.free x ∈ implicitBall u₀ h ∧ c.pivot x ∈ implicitBall z₀ t ∧
    Valued.v (G.eval x) ≤ Valued.v h ∧ Valued.v (G.eval x) ≤ Valued.v t ∧
    Valued.v h ≤ 1 ∧ Valued.v t ≤ 1 ∧ c.free y = c.free x ∧
    c.pivot y ∈ implicitBall z₀ t ∧ RegularPoint c.q c.s (c.free x) (c.pivot y)

private def tubeDisplacement {n : ℕ} (x y : Fin n → VF M) : ModelValueGroup M :=
  Finset.univ.sup fun i => Valued.v (x i - y i)

/-- Minimize displacement and use the atlas order to resolve ties. -/
private def TubeWinner {S : Setting M} {n N : ℕ} (cs : Fin N → TubeChart S n)
    (G : MvPolynomial (Fin n) (VF M)) (x y : Fin n → VF M) : Prop :=
  ∃ i, (cs i).Candidate G x y ∧ ∀ j z, (cs j).Candidate G x z →
    tubeDisplacement x y ≤ tubeDisplacement x z ∧
      (tubeDisplacement x y = tubeDisplacement x z → i ≤ j)

private def tubeRawGraph {n : ℕ} (R : (Fin n → VF M) → (Fin n → VF M) → Prop) :
    Set ((Fin n ⊕ Fin n) → M) :=
  {a | ∃ x y, R x y ∧ Sum.elim (vfValues x) (vfValues y) = a}

omit [M ⊨ Axioms.ACVF] in
private theorem tubeRawGraph_mem {n : ℕ} {R : (Fin n → VF M) → (Fin n → VF M) → Prop}
    (x y : Fin n → VF M) : Sum.elim (vfValues x) (vfValues y) ∈ tubeRawGraph R ↔ R x y := by
  constructor
  · rintro ⟨x', y', h, he⟩
    have hx : x' = x := vfValues_injective (funext fun i => congrFun he (.inl i))
    have hy : y' = y := vfValues_injective (funext fun i => congrFun he (.inr i))
    rwa [hx, hy] at h
  · intro h
    exact ⟨x, y, h, rfl⟩

private theorem tubeRawGraph_definable_of {S : Setting M} {n : ℕ}
    {R : (Fin n → VF M) → (Fin n → VF M) → Prop} {D : Set ((Fin n ⊕ Fin n) → M)}
    (hD : (S.C.base : Set M).Definable LRV D)
    (h : ∀ x y, Sum.elim (vfValues x) (vfValues y) ∈ D ↔ R x y) :
    (S.C.base : Set M).Definable LRV (tubeRawGraph R) := by
  have hX := (vfRawUniverse_definable (S.C.base : Set M) n).preimage_comp
    (Sum.inl : Fin n → Fin n ⊕ Fin n)
  have hY := (vfRawUniverse_definable (S.C.base : Set M) n).preimage_comp
    (Sum.inr : Fin n → Fin n ⊕ Fin n)
  convert hX.inter (hY.inter hD) using 1
  ext a
  constructor
  · rintro ⟨x, y, hR, rfl⟩
    exact ⟨fun i => (x i).property, fun i => (y i).property, (h x y).mpr hR⟩
  · rintro ⟨hX, hY, ha⟩
    let x (i : Fin n) : VF M := ⟨a (.inl i), hX i⟩
    let y (i : Fin n) : VF M := ⟨a (.inr i), hY i⟩
    have he : Sum.elim (vfValues x) (vfValues y) = a := by
      funext i
      cases i <;> rfl
    exact ⟨x, y, (h x y).mp (he.symm ▸ ha), he⟩

private theorem tubeRawGraph_domain {S : Setting M} {n : ℕ}
    {R : (Fin n → VF M) → (Fin n → VF M) → Prop}
    (hR : (S.C.base : Set M).Definable LRV (tubeRawGraph R)) :
    (S.C.base : Set M).Definable LRV (vfValues '' {x | ∃ y, R x y}) := by
  convert hR.image_comp (Sum.inl : Fin n → Fin n ⊕ Fin n) using 1
  ext a
  constructor
  · rintro ⟨x, ⟨y, hy⟩, rfl⟩
    exact ⟨Sum.elim (vfValues x) (vfValues y), ⟨x, y, hy, rfl⟩, rfl⟩
  · rintro ⟨a', ⟨x, y, hy, rfl⟩, rfl⟩
    exact ⟨x, ⟨y, hy⟩, rfl⟩

private def tubePolynomialCode {n : ℕ} (P : MvPolynomial (Fin n) (VF M)) (x : Fin n → M) : M :=
  SpecialTransformations.Section5.mvPolynomialCode (m := 0) P (Sum.elim x Fin.elim0)

private theorem tubePolynomialCode_eq {n : ℕ} (P : MvPolynomial (Fin n) (VF M))
    (x : Fin n → VF M) : tubePolynomialCode P (vfValues x) = (P.eval x).val :=
  SpecialTransformations.Section5.mvPolynomialCode_eq P _ x (fun _ => rfl)

private theorem tubePolynomialCode_definable (S : Setting M) {n : ℕ}
    (P : MvPolynomial (Fin n) (VF M)) (hP : ∀ d, (P.coeff d).val ∈ (S.C.base : Set M)) :
    (S.C.base : Set M).DefinableFun LRV (tubePolynomialCode P) := by
  have h := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0) P hP
  change @Set.DefinableFun M LRV (@CanonicalStructure.normalize M sM) _ _
    (SpecialTransformations.Section5.mvPolynomialCode P) at h
  rw [normalize_eq_of_isCanonical S.hc] at h
  exact h.comp (g := fun x => Sum.elim x Fin.elim0) (fun i => by
    rcases i with i | i
    · exact Set.DefinableFun.proj LRV
    · exact i.elim0)

private theorem TubeChart.guard_named {S : Setting M} {n : ℕ} (c : TubeChart S n) :
    ∀ d, ((c.s * pivotJacobian c.q).coeff d).val ∈ (S.C.base : Set M) := by
  let q (i : Fin c.k) := tubePolynomialLift S (c.q i) (c.q_base i)
  let s := tubePolynomialLift S c.s c.s_base
  have hq (i : Fin c.k) := tubePolynomialLift_map S (c.q i) (c.q_base i)
  have hs := tubePolynomialLift_map S c.s c.s_base
  let f := MvPolynomial.map (σ := Fin c.m ⊕ Fin c.k) S.fieldBase.field.subtype
  let J : Matrix (Fin c.k) (Fin c.k) (MvPolynomial (Fin c.m ⊕ Fin c.k) S.fieldBase.field) :=
    Matrix.of fun i j => pderiv (Sum.inr j) (q i)
  have hJ : f.mapMatrix J = Matrix.of (fun i j => pderiv (Sum.inr j) (c.q i)) := by
    ext i j : 1
    change MvPolynomial.map S.fieldBase.field.subtype (pderiv (Sum.inr j) (q i)) = _
    rw [← pderiv_map, hq]
    rfl
  have he : f (s * J.det) = c.s * pivotJacobian c.q := by
    rw [map_mul, RingHom.map_det, hJ, pivotJacobian]
    rw [show f s = c.s from hs]
  rw [← he]
  exact tubePolynomial_map_base S _

private theorem tubePolynomial_rename_named {S : Setting M} {σ : Type} {n : ℕ}
    (P : MvPolynomial σ (VF M)) (hP : ∀ d, (P.coeff d).val ∈ (S.C.base : Set M))
    (e : σ ≃ Fin n) : ∀ d, ((rename e P).coeff d).val ∈ (S.C.base : Set M) := by
  intro d
  obtain ⟨d', rfl⟩ : ∃ d', Finsupp.equivMapDomain e d' = d :=
    by
      refine ⟨Finsupp.equivMapDomain e.symm d, ?_⟩
      ext i
      simp
  rw [Finsupp.equivMapDomain_eq_mapDomain, coeff_rename_mapDomain _ e.injective]
  exact hP d'

private def TubeChart.rawRegular {S : Setting M} {n : ℕ} (c : TubeChart S n) : Set (Fin n → M) :=
  {a | (∀ i, tubePolynomialCode (rename c.coords (c.q i)) a = (0 : VF M).val) ∧
    tubePolynomialCode (rename c.coords (c.s * pivotJacobian c.q)) a ≠ (0 : VF M).val}

private theorem TubeChart.rawRegular_definable {S : Setting M} {n : ℕ} (c : TubeChart S n) :
    (S.C.base : Set M).Definable LRV c.rawRegular := by
  have hz : (S.C.base : Set M).DefinableFun LRV (fun _ : Fin n → M => (0 : VF M).val) :=
    LRV.definableFun_const _ S.zero_mem_base
  have hq (i : Fin c.k) := (tubePolynomialCode_definable S _
    (tubePolynomial_rename_named (c.q i) (c.q_base i) c.coords)).ofPred_eq hz
  have hg := (tubePolynomialCode_definable S _
    (tubePolynomial_rename_named _ c.guard_named c.coords)).ofPred_eq hz
  convert (Set.definable_iInter_of_finite hq).inter hg.compl using 1
  ext a
  simp only [TubeChart.rawRegular, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]

private theorem TubeChart.rawRegular_iff {S : Setting M} {n : ℕ} (c : TubeChart S n)
    (x : Fin n → VF M) : vfValues x ∈ c.rawRegular ↔ RegularPoint c.q c.s (c.free x) (c.pivot x) := by
  have he : x ∘ c.coords = Sum.elim (c.free x) (c.pivot x) := by
    funext i
    cases i <;> rfl
  simp only [TubeChart.rawRegular, Set.mem_ofPred_eq, tubePolynomialCode_eq, eval_rename, he,
    RegularPoint]
  exact and_congr (forall_congr' fun _ => Subtype.val_inj) (not_congr Subtype.val_inj)

private theorem tubeRawLe_definable {S : Setting M} {ι : Type} [Finite ι]
    {F H : (ι → M) → M} (hF : (S.C.base : Set M).DefinableFun LRV F)
    (hH : (S.C.base : Set M).DefinableFun LRV H) :
    (S.C.base : Set M).Definable LRV {z | iLe (iRv (H z)) (iRv (F z))} :=
  rvCode_compare_definable (rv_scalarCode_definable hH) (rv_scalarCode_definable hF)

private theorem TubeChart.candidate_definable {S : Setting M} {n : ℕ} (c : TubeChart S n)
    (G : MvPolynomial (Fin n) (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) :
    (S.C.base : Set M).Definable LRV (tubeRawGraph (c.Candidate G)) := by
  let A : Set M := S.C.base
  let J := Fin n ⊕ Fin n
  let P := (Fin c.m ⊕ Fin c.k) ⊕ Fin 2
  let K := J ⊕ P
  let u₀ (a : P → M) (i : Fin c.m) := a (.inl (.inl i))
  let z₀ (a : P → M) (i : Fin c.k) := a (.inl (.inr i))
  let hr (a : P → M) := a (.inr 0)
  let tr (a : P → M) := a (.inr 1)
  let ux (x : Fin n → M) (i : Fin c.m) := x (c.coords (.inl i))
  let zx (x : Fin n → M) (i : Fin c.k) := x (c.coords (.inr i))
  let F (x y : Fin n → M) (a : P → M) :=
    a ∈ goodProductCodes c.q c.s ∧
    ux x ∈ uniformBall (u₀ a) (hr a) ∧ zx x ∈ uniformBall (z₀ a) (tr a) ∧
    iLe (iRv (hr a)) (iRv (tubePolynomialCode G x)) ∧
    iLe (iRv (tr a)) (iRv (tubePolynomialCode G x)) ∧
    iLe (iRv (1 : VF M).val) (iRv (hr a)) ∧
    iLe (iRv (1 : VF M).val) (iRv (tr a)) ∧
    (∀ i, ux y i = ux x i) ∧ zx y ∈ uniformBall (z₀ a) (tr a) ∧ y ∈ c.rawRegular
  let first : Fin n → K := Sum.inl ∘ Sum.inl
  let second : Fin n → K := Sum.inl ∘ Sum.inr
  let params : P → K := Sum.inr
  let uIdx : (Fin c.m ⊕ Fin c.m) ⊕ Fin 1 → K := Sum.elim
    (Sum.elim (fun i => params (.inl (.inl i))) (fun i => first (c.coords (.inl i))))
    (fun _ => params (.inr 0))
  let zIdx (p : Fin n → K) : (Fin c.k ⊕ Fin c.k) ⊕ Fin 1 → K := Sum.elim
    (Sum.elim (fun i => params (.inl (.inr i))) (fun i => p (c.coords (.inr i))))
    (fun _ => params (.inr 1))
  have hGood := (goodProduct_definable S c.q c.s c.q_base c.s_base).preimage_comp params
  have hU := (uniformBallRelation_definable A c.m).preimage_comp uIdx
  have hX := (uniformBallRelation_definable A c.k).preimage_comp (zIdx first)
  have hY := (uniformBallRelation_definable A c.k).preimage_comp (zIdx second)
  have hG' := (tubePolynomialCode_definable S G hG).comp
    (g := fun a : K → M => a ∘ first) (fun i => Set.DefinableFun.proj LRV)
  have hH : A.DefinableFun LRV (fun a : K → M => a (params (.inr 0))) := Set.DefinableFun.proj LRV
  have hT : A.DefinableFun LRV (fun a : K → M => a (params (.inr 1))) := Set.DefinableFun.proj LRV
  have hOne : A.DefinableFun LRV (fun _ : K → M => (1 : VF M).val) :=
    LRV.definableFun_const _ S.one_mem_base
  have hFree (i : Fin c.m) : A.Definable LRV {a : K → M |
      a (second (c.coords (.inl i))) = a (first (c.coords (.inl i)))} :=
    (Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV)
  have hReg := c.rawRegular_definable.preimage_comp second
  have hF : A.Definable LRV {a : K → M | F (a ∘ first) (a ∘ second) (a ∘ params)} := by
    convert hGood.inter (hU.inter (hX.inter ((tubeRawLe_definable hG' hH).inter
      ((tubeRawLe_definable hG' hT).inter ((tubeRawLe_definable hH hOne).inter
      ((tubeRawLe_definable hT hOne).inter ((Set.definable_iInter_of_finite hFree).inter
      (hY.inter hReg)))))))) using 1
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  let D : Set (J → M) := {a | ∃ p : P → M, F (a ∘ Sum.inl) (a ∘ Sum.inr) p}
  have hD : A.Definable LRV D := by
    convert hF.exists_of_finite using 1
    ext a
    rfl
  apply tubeRawGraph_definable_of hD
  intro x y
  have hEq (a : P → VF M) :
      F (vfValues x) (vfValues y) (fun i => (a i).val) ↔
        GoodProduct c.q c.s (fun i => a (.inl (.inl i))) (fun j => a (.inl (.inr j)))
          (a (.inr 0)) (a (.inr 1)) ∧
        c.free x ∈ implicitBall (fun i => a (.inl (.inl i))) (a (.inr 0)) ∧
        c.pivot x ∈ implicitBall (fun i => a (.inl (.inr i))) (a (.inr 1)) ∧
        Valued.v (G.eval x) ≤ Valued.v (a (.inr 0)) ∧
        Valued.v (G.eval x) ≤ Valued.v (a (.inr 1)) ∧ Valued.v (a (.inr 0)) ≤ 1 ∧
        Valued.v (a (.inr 1)) ≤ 1 ∧ c.free y = c.free x ∧
        c.pivot y ∈ implicitBall (fun i => a (.inl (.inr i))) (a (.inr 1)) ∧
        RegularPoint c.q c.s (c.free x) (c.pivot y) := by
    have hGood' : (fun i => (a i).val) ∈ goodProductCodes c.q c.s ↔
        GoodProduct c.q c.s (fun i => a (.inl (.inl i))) (fun j => a (.inl (.inr j)))
          (a (.inr 0)) (a (.inr 1)) := by
      constructor
      · rintro ⟨b, hb, he⟩
        have hba : b = a := funext fun i => Subtype.ext (congrFun he i)
        exact hba ▸ hb
      · intro h
        exact ⟨a, h, rfl⟩
    unfold F
    rw [tubePolynomialCode_eq]
    rw [hGood']
    refine and_congr_right fun hgood => ?_
    change (vfValues (c.free x) ∈ uniformBall (vfValues fun i => a (.inl (.inl i)))
      (a (.inr 0)).val ∧ vfValues (c.pivot x) ∈ uniformBall (vfValues fun j => a (.inl (.inr j)))
      (a (.inr 1)).val ∧ iLe (iRv (a (.inr 0)).val) (iRv (G.eval x).val) ∧
      iLe (iRv (a (.inr 1)).val) (iRv (G.eval x).val) ∧
      iLe (iRv (1 : VF M).val) (iRv (a (.inr 0)).val) ∧
      iLe (iRv (1 : VF M).val) (iRv (a (.inr 1)).val) ∧ _) ↔ _
    rw [mem_uniformBall_iff Valued.v modelValued_compatible _ _ _ hgood.1,
      mem_uniformBall_iff Valued.v modelValued_compatible _ _ _ hgood.2.1]
    rw [← v_le_iff_iLe, ← v_le_iff_iLe, ← v_le_iff_iLe, ← v_le_iff_iLe, map_one]
    refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
      and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => ?_))))))
    have hEqFree : (∀ i, ux (vfValues y) i = ux (vfValues x) i) ↔ c.free y = c.free x :=
      ⟨fun h => funext fun i => Subtype.ext (h i), fun h i => congrArg (fun f => (f i).val) h⟩
    rw [hEqFree]
    refine and_congr_right fun he => ?_
    change (vfValues (c.pivot y) ∈ uniformBall (vfValues fun j => a (.inl (.inr j)))
      (a (.inr 1)).val ∧ vfValues y ∈ c.rawRegular) ↔ _
    rw [mem_uniformBall_iff Valued.v modelValued_compatible _ _ _ hgood.2.1, c.rawRegular_iff, he]
    rfl
  change (∃ p : P → M, F (vfValues x) (vfValues y) p) ↔ c.Candidate G x y
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨a, _, ha⟩ := hp.1
    subst p
    exact ⟨_, _, _, _, (hEq a).mp hp⟩
  · rintro ⟨u, z, h, t, hgood⟩
    let a : P → VF M := Sum.elim (Sum.elim u z) (Fin.cases h (fun _ => t))
    exact ⟨fun i => (a i).val, (hEq a).mpr hgood⟩

private theorem tubeWinner_definable {S : Setting M} {n N : ℕ} (cs : Fin N → TubeChart S n)
    (G : MvPolynomial (Fin n) (VF M))
    (hG : ∀ d, (G.coeff d).val ∈ (S.C.base : Set M)) :
    (S.C.base : Set M).Definable LRV (tubeRawGraph (TubeWinner cs G)) := by
  let A : Set M := S.C.base
  let J := Fin n ⊕ Fin n
  let K := J ⊕ Fin n
  let first : Fin n → K := Sum.inl ∘ Sum.inl
  let second : Fin n → K := Sum.inl ∘ Sum.inr
  let third : Fin n → K := Sum.inr
  let other : J → K := Sum.elim first third
  let swap : K → K := Sum.elim other second
  let diff (f : Fin n → K) (a : K → M) (i : Fin n) := iVFAdd (a (first i)) (iVFNeg (a (f i)))
  -- A displacement comparison uses only finite comparisons of coordinate differences.
  let near (a : K → M) := ∀ i : Fin n, ∃ j : Fin n,
    iLe (iRv (diff third a j)) (iRv (diff second a i))
  let cmp := {a : K → M | near a}
  have hd (f : Fin n → K) (i : Fin n) : A.DefinableFun LRV (fun a => diff f a i) :=
    scalarSubCode_definable (Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV)
  have hCmp : A.Definable LRV cmp := by
    have h (i j : Fin n) := tubeRawLe_definable (hd second i) (hd third j)
    convert Set.definable_iInter_of_finite
      (fun i => Set.definable_iUnion_of_finite (h i)) using 1
    ext a
    simp only [cmp, near, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  have hCmpVF (x y z : Fin n → VF M) :
      near (Sum.elim (Sum.elim (vfValues x) (vfValues y)) (vfValues z)) ↔
        tubeDisplacement x y ≤ tubeDisplacement x z := by
    change (∀ i : Fin n, ∃ j : Fin n,
      iLe (iRv (x j - z j).val) (iRv (x i - y i).val)) ↔ _
    simp only [← v_le_iff_iLe, tubeDisplacement]
    constructor
    · intro h
      apply Finset.sup_le
      intro i _
      obtain ⟨j, hj⟩ := h i
      exact hj.trans (Finset.le_sup (f := fun j => Valued.v (x j - z j)) (Finset.mem_univ j))
    · intro h i
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
        ⟨i, Finset.mem_univ i⟩ (fun j => Valued.v (x j - z j))
      exact ⟨j, (Finset.le_sup (Finset.mem_univ i)).trans (h.trans_eq hj)⟩
  have hSwapVF (x y z : Fin n → VF M) :
      (Sum.elim (Sum.elim (vfValues x) (vfValues y)) (vfValues z)) ∘ swap =
        Sum.elim (Sum.elim (vfValues x) (vfValues z)) (vfValues y) := by
    funext j
    rcases j with (j | j) | j <;> rfl
  let score (i j : Fin N) (a : K → M) := near a ∧ (near (a ∘ swap) → i ≤ j)
  have hScore (i j : Fin N) : A.Definable LRV {a : K → M | score i j a} := by
    by_cases hij : i ≤ j
    · simpa only [score, hij, implies_true, and_true] using hCmp
    · convert hCmp.inter (hCmp.preimage_comp swap).compl using 1
      ext a
      simp only [score, hij, imp_false, cmp, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_preimage]
  have hScoreVF (i j : Fin N) (x y z : Fin n → VF M) :
      score i j (Sum.elim (Sum.elim (vfValues x) (vfValues y)) (vfValues z)) ↔
        tubeDisplacement x y ≤ tubeDisplacement x z ∧
          (tubeDisplacement x y = tubeDisplacement x z → i ≤ j) := by
    simp only [score, hSwapVF, hCmpVF]
    exact and_congr_right fun h => ⟨fun hs he => hs he.ge, fun hs he => hs (h.antisymm he)⟩
  let R (i : Fin N) := tubeRawGraph ((cs i).Candidate G)
  have hR (i : Fin N) : A.Definable LRV (R i) := (cs i).candidate_definable G hG
  let All (i j : Fin N) : Set (J → M) := {a | ∀ b : Fin n → M,
    Sum.elim (a ∘ Sum.inl) b ∈ R j → score i j (Sum.elim a b)}
  have hAll (i j : Fin N) : A.Definable LRV (All i j) := by
    convert (((hR j).preimage_comp other).himp (hScore i j)).forall_of_finite using 1
    ext a
    change (∀ b : Fin n → M, Sum.elim (a ∘ Sum.inl) b ∈ R j → score i j (Sum.elim a b)) ↔ _
    have he (b : Fin n → M) : Sum.elim a b ∘ other = Sum.elim (a ∘ Sum.inl) b := by
      funext i
      cases i <;> rfl
    change _ ↔ ∀ b : Fin n → M, (Sum.elim a b ∘ other) ∈ R j → score i j (Sum.elim a b)
    simp only [he]
  let D : Set (J → M) := {a | ∃ i, a ∈ R i ∧ ∀ j, a ∈ All i j}
  have hD : A.Definable LRV D := by
    convert Set.definable_iUnion_of_finite
      (fun i => (hR i).inter (Set.definable_iInter_of_finite (hAll i))) using 1
    ext a
    simp only [D, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
  apply tubeRawGraph_definable_of hD
  intro x y
  change (∃ i, Sum.elim (vfValues x) (vfValues y) ∈ R i ∧
    ∀ j, Sum.elim (vfValues x) (vfValues y) ∈ All i j) ↔ TubeWinner cs G x y
  have hAllVF (i j : Fin N) : Sum.elim (vfValues x) (vfValues y) ∈ All i j ↔
      ∀ z, (cs j).Candidate G x z →
        tubeDisplacement x y ≤ tubeDisplacement x z ∧
          (tubeDisplacement x y = tubeDisplacement x z → i ≤ j) := by
    change (∀ b : Fin n → M, Sum.elim (vfValues x) b ∈ R j →
      score i j (Sum.elim (Sum.elim (vfValues x) (vfValues y)) b)) ↔ _
    constructor
    · intro h z hz
      exact (hScoreVF i j x y z).mp (h (vfValues z) ((tubeRawGraph_mem x z).mpr hz))
    · rintro h b ⟨x', z, hz, he⟩
      have hx : x' = x := vfValues_injective (funext fun i => congrFun he (.inl i))
      have hb : vfValues z = b := funext fun i => congrFun he (.inr i)
      rw [← hb]
      exact (hScoreVF i j x y z).mpr (h z (hx ▸ hz))
  exact exists_congr fun i => and_congr (tubeRawGraph_mem x y) (forall_congr' (hAllVF i))

section ChartGeometry

variable {S : Setting M} {n d : ℕ} {G : MvPolynomial (Fin n) (VF M)}

private theorem tubeBall_self (x : Fin d → VF M) {h : VF M} (hh : h ≠ 0) :
    x ∈ implicitBall x h := fun i => by simpa only [sub_self, map_zero] using v_pos hh

private theorem tubeBall_open (a : Fin d → VF M) {h : VF M} (hh : h ≠ 0) :
    IsOpen (implicitBall a h) := by
  have he : implicitBall a h = vfBall a (finiteValue h hh) :=
    Set.ext fun x => (mem_vfBall_fv a x h hh).symm
  rw [he]
  exact vfBall_isOpen modelValued_compatible _ _

private theorem tubeBall_nhds (x : Fin d → VF M) {h : VF M} (hh : h ≠ 0) :
    implicitBall x h ∈ 𝓝 x :=
  (tubeBall_open x hh).mem_nhds (tubeBall_self x hh)

private theorem tubeBall_basis (x : Fin d → VF M) {U : Set (Fin d → VF M)} (hU : U ∈ 𝓝 x) :
    ∃ h : VF M, h ≠ 0 ∧ implicitBall x h ⊆ U := by
  obtain ⟨h, hh, hsub⟩ := exists_uniformBall_subset_of_mem_nhds modelValued_compatible x hU
  exact ⟨h, hh, fun y hy =>
    hsub ((mem_uniformBall_iff Valued.v modelValued_compatible x y h hh).mpr hy)⟩

private theorem tubeBall_subset {x a : Fin d → VF M} {h t : VF M}
    (hxt : x ∈ implicitBall a t) (hht : Valued.v h ≤ Valued.v t) :
    implicitBall x h ⊆ implicitBall a t :=
  fun _ hy i => v_sub_lt_trans ((hy i).trans_le hht) (hxt i)

private theorem tubeBall_nested {x a b : Fin d → VF M} {h t : VF M}
    (hxa : x ∈ implicitBall a h) (hxb : x ∈ implicitBall b t)
    (hht : Valued.v h ≤ Valued.v t) : implicitBall a h ⊆ implicitBall b t := by
  intro y hy i
  have hax : Valued.v (a i - x i) < Valued.v h := by
    rw [Valuation.map_sub_swap]
    exact hxa i
  exact v_sub_lt_trans ((v_sub_lt_trans (hy i) hax).trans_le hht) (hxb i)

private theorem tubeValuation_le_open {h : VF M} (hh : h ≠ 0) :
    IsOpen {a : VF M | Valued.v a ≤ Valued.v h} := by
  simpa only [Valuation.restrict_le_iff] using
    (Valued.isClopen_closedBall (VF M) (Valued.v.restrict.ne_zero_iff.mpr hh)).2

namespace TubeChart

variable (c : TubeChart S n)

private def available (G : MvPolynomial (Fin n) (VF M)) : Set (Fin n → VF M) :=
  {x | ∃ y, c.Candidate G x y}

private theorem candidate_unique {x y z : Fin n → VF M}
    (hy : c.Candidate G x y) (hz : c.Candidate G x z) : y = z := by
  obtain ⟨u₁, z₁, h₁, t₁, good₁, hu₁, hx₁, _, _, _, _, hyfree, hy₁, hyreg⟩ := hy
  obtain ⟨u₂, z₂, h₂, t₂, good₂, hu₂, hx₂, _, _, _, _, hzfree, hz₂, hzreg⟩ := hz
  have hp : c.pivot y = c.pivot z := by
    -- The pivot of the input lies in both discs, so their radii order them by inclusion.
    rcases le_total (Valued.v t₁) (Valued.v t₂) with h | h
    · exact (good₂.2.2 _ hu₂).unique ⟨tubeBall_nested hx₁ hx₂ h hy₁, hyreg⟩ ⟨hz₂, hzreg⟩
    · exact (good₁.2.2 _ hu₁).unique ⟨hy₁, hyreg⟩ ⟨tubeBall_nested hx₂ hx₁ h hz₂, hzreg⟩
  rw [← c.join_split y, ← c.join_split z, hyfree, hzfree, hp]

private theorem candidate_regular {x y : Fin n → VF M} (hy : c.Candidate G x y) :
    RegularPoint c.q c.s (c.free y) (c.pivot y) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, he, _, hreg⟩ := hy
  rw [he]
  exact hreg

private theorem candidate_small {x y : Fin n → VF M} (hy : c.Candidate G x y) :
    ∀ i, Valued.v (x i - y i) < 1 := by
  obtain ⟨_, _, _, t, _, _, hx, _, _, _, ht, hfree, hy, _⟩ := hy
  refine c.coords.surjective.forall.mpr ?_
  rintro (i | i)
  · change Valued.v (c.free x i - c.free y i) < 1
    rw [hfree, sub_self, map_zero]
    exact zero_lt_one
  · change Valued.v (c.pivot x i - c.pivot y i) < 1
    apply lt_of_lt_of_le (v_sub_lt_trans (hx i) ?_) ht
    rw [Valuation.map_sub_swap]
    exact hy i

private theorem section_candidate {x : Fin n → VF M} {u₀ : Fin c.m → VF M}
    {z₀ : Fin c.k → VF M} {h t : VF M} (good : GoodProduct c.q c.s u₀ z₀ h t)
    (hu : c.free x ∈ implicitBall u₀ h) (hz : c.pivot x ∈ implicitBall z₀ t)
    (hG : Valued.v (G.eval x) ≤ Valued.v h) (tG : Valued.v (G.eval x) ≤ Valued.v t)
    (hh : Valued.v h ≤ 1) (ht : Valued.v t ≤ 1) :
    c.Candidate G x (c.join (c.free x) (good.section ⟨c.free x, hu⟩)) := by
  refine ⟨u₀, z₀, h, t, good, hu, hz, hG, tG, hh, ht, by simp, ?_, ?_⟩
  · rw [c.pivot_join]
    exact (good.section_spec ⟨c.free x, hu⟩).1
  · rw [c.pivot_join]
    exact (good.section_spec ⟨c.free x, hu⟩).2

private theorem candidate_self {x : Fin n → VF M} (hx : G.eval x = 0)
    (hreg : RegularPoint c.q c.s (c.free x) (c.pivot x)) : c.Candidate G x x := by
  have hv1 : Valued.v (1 : VF M) = 1 := map_one Valued.v
  have h1 : (1 : VF M) ≠ 0 := by
    intro he
    rw [he, map_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨h, t, ht, good, _⟩ :=
    exists_good_product c.q c.s (c.free x) (c.pivot x) hreg 1 h1
  have ht₁ : Valued.v t ≤ 1 := hv1 ▸ ht.le
  have make (h' : VF M) (hh' : h' ≠ 0) (hle : Valued.v h' ≤ Valued.v h)
      (hh'₁ : Valued.v h' ≤ 1) : c.Candidate G x x :=
    ⟨c.free x, c.pivot x, h', t, ⟨hh', good.2.1,
        fun u hu => good.2.2 u (fun i => (hu i).trans_le hle)⟩,
      tubeBall_self _ hh', tubeBall_self _ good.2.1, by rw [hx, map_zero]; exact zero_le,
      by rw [hx, map_zero]; exact zero_le, hh'₁, ht₁, rfl, tubeBall_self _ good.2.1, hreg⟩
  rcases le_total (Valued.v h) 1 with hh | hh
  · exact make h good.1 le_rfl hh
  · exact make 1 h1 (hv1.symm ▸ hh) hv1.le

private def retract (G : MvPolynomial (Fin n) (VF M)) (x : Fin n → VF M) : Fin n → VF M :=
  if hx : x ∈ c.available G then Classical.choose hx else x

private theorem retract_candidate {x : Fin n → VF M} (hx : x ∈ c.available G) :
    c.Candidate G x (c.retract G x) := by
  rw [retract, dite_eq_left hx]
  exact Classical.choose_spec hx

private theorem retract_eq {x y : Fin n → VF M} (hy : c.Candidate G x y) :
    c.retract G x = y :=
  c.candidate_unique (c.retract_candidate ⟨y, hy⟩) hy

private theorem continuous_free : Continuous c.free :=
  continuous_pi fun i => continuous_apply (c.coords (.inl i))

private theorem continuous_pivot : Continuous c.pivot :=
  continuous_pi fun i => continuous_apply (c.coords (.inr i))

private theorem continuous_join :
    Continuous (fun p : (Fin c.m → VF M) × (Fin c.k → VF M) => c.join p.1 p.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : (Fin c.m → VF M) × (Fin c.k → VF M) =>
    Sum.elim p.1 p.2 (c.coords.symm i))
  cases c.coords.symm i with
  | inl j => exact (continuous_apply j).comp continuous_fst
  | inr j => exact (continuous_apply j).comp continuous_snd

private theorem available_near_and_continuous {x : Fin n → VF M} (hx : x ∈ c.available G) :
    c.available G ∈ 𝓝 x ∧ ContinuousAt (c.retract G) x := by
  obtain ⟨y, u₀, z₀, h, t, good, hu, hz, hG, tG, hh, ht, _, _, _⟩ := hx
  let E : Set (Fin n → VF M) := {a | c.free a ∈ implicitBall u₀ h ∧
    c.pivot a ∈ implicitBall z₀ t ∧ Valued.v (G.eval a) ≤ Valued.v h ∧
      Valued.v (G.eval a) ≤ Valued.v t}
  have hE : IsOpen E := ((tubeBall_open u₀ good.1).preimage c.continuous_free).inter
    (((tubeBall_open z₀ good.2.1).preimage c.continuous_pivot).inter
      (((tubeValuation_le_open good.1).preimage G.continuous_eval).inter
        ((tubeValuation_le_open good.2.1).preimage G.continuous_eval)))
  have hxE : x ∈ E := ⟨hu, hz, hG, tG⟩
  have he (a : E) := c.section_candidate good a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 hh ht
  have hsub : E ⊆ c.available G := fun a ha => ⟨_, he ⟨a, ha⟩⟩
  refine ⟨mem_of_superset (hE.mem_nhds hxE) hsub, ?_⟩
  apply ContinuousOn.continuousAt _ (hE.mem_nhds hxE)
  apply continuousOn_iff_continuous_domRestrict.mpr
  let u : E → implicitBall u₀ h := fun a => ⟨c.free a, a.2.1⟩
  have hfree : Continuous (fun a : E => c.free a) :=
    c.continuous_free.comp continuous_subtype_val
  have hcu : Continuous u := hfree.subtype_mk _
  have hcr : Continuous (fun a : E => c.join (c.free a) (good.section (u a))) :=
    c.continuous_join.comp (hfree.prodMk ((goodProduct_section_continuous good).comp hcu))
  convert hcr using 1
  funext a
  exact c.retract_eq (he a)

private theorem available_eventually_iff {x : Fin n → VF M} (hx : G.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ c.available G ↔ x ∈ c.available G := by
  have hg : ∀ᶠ y in 𝓝 x, Valued.v (G.eval y) = Valued.v (G.eval x) :=
    G.continuous_eval.continuousAt (Valued.locally_const ((map_ne_zero _).mpr hx))
  filter_upwards [hg, tubeBall_nhds x hx] with y hval hy
  have transfer {a b : Fin n → VF M} (hab : b ∈ implicitBall a (G.eval a))
      (hv : Valued.v (G.eval b) = Valued.v (G.eval a))
      (ha : a ∈ c.available G) : b ∈ c.available G := by
    obtain ⟨_, u₀, z₀, h, t, good, hu, hz, hG, tG, hh, ht, _, _, _⟩ := ha
    have hu' : c.free b ∈ implicitBall u₀ h :=
      tubeBall_subset hu hG (fun i => hab (c.coords (.inl i)))
    have hz' : c.pivot b ∈ implicitBall z₀ t :=
      tubeBall_subset hz tG (fun i => hab (c.coords (.inr i)))
    exact ⟨_, c.section_candidate good hu' hz' (hv.symm ▸ hG) (hv.symm ▸ tG) hh ht⟩
  refine ⟨transfer ?_ hval.symm, transfer hy hval⟩
  intro i
  rw [Valuation.map_sub_swap, hval]
  exact hy i

end TubeChart

end ChartGeometry

private theorem finite_candidate_minimum {I Y V : Type*} [Finite I] [LinearOrder I]
    [LinearOrder V] (R : I → Y → Prop) (cost : Y → V)
    (hne : ∃ i y, R i y)
    (huniq : ∀ i y z, R i y → R i z → y = z) :
    ∃! y, ∃ i, R i y ∧ ∀ j z, R j z →
      cost y ≤ cost z ∧ (cost y = cost z → i ≤ j) := by
  classical
  obtain ⟨i₀, y₀, hy₀⟩ := hne
  let A : Set I := {i | ∃ y, R i y}
  let out (i : I) : Y := if hi : i ∈ A then Classical.choose hi else y₀
  have hout (i : I) (hi : i ∈ A) : R i (out i) := by
    dsimp only [out]
    rw [dite_eq_left hi]
    exact Classical.choose_spec hi
  let key (i : I) : V ×ₗ I := toLex (cost (out i), i)
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image A key (Set.toFinite A) ⟨i₀, y₀, hy₀⟩
  have hw (j : I) (z : Y) (hz : R j z) :
      cost (out i) ≤ cost z ∧ (cost (out i) = cost z → i ≤ j) := by
    have hj : j ∈ A := ⟨z, hz⟩
    have hk := Prod.Lex.toLex_le_toLex'.mp (hmin j hj)
    simpa only [huniq j (out j) z (hout j hj) hz] using hk
  refine ⟨out i, ⟨i, hout i hi, hw⟩, ?_⟩
  rintro z ⟨j, hz, hj⟩
  have hij := hw j z hz
  have hji := hj i (out i) (hout i hi)
  have heq := le_antisymm hij.1 hji.1
  have hindex := le_antisymm (hij.2 heq) (hji.2 heq.symm)
  subst j
  exact huniq i z (out i) hz (hout i hi)

private theorem eventually_sup_valuation_eq {n : ℕ} {X : Type*} {l : Filter X}
    {f : X → Fin n → VF M} {a : Fin n → VF M}
    (hf : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    ∀ᶠ x in l, (Finset.univ.sup fun i => Valued.v (f x i)) =
      Finset.univ.sup (fun i => Valued.v (a i)) := by
  classical
  let b : ModelValueGroup M := Finset.univ.sup (fun i => Valued.v (a i))
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have hb : 0 < b := (v_pos hi).trans_le (Finset.le_sup (f := fun i => Valued.v (a i))
    (Finset.mem_univ i))
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
    (fun i => Valued.v (a i))
  have hj' : a j ≠ 0 := by
    intro h
    have hb' := hb
    change _ < Finset.univ.sup _ at hb'
    rw [hj, h, map_zero] at hb'
    exact (lt_irrefl 0) hb'
  have hf' (i : Fin n) : Tendsto (fun x => f x i) l (𝓝 (a i)) :=
    ((continuous_apply i).tendsto a).comp hf
  have heq : ∀ᶠ x in l, Valued.v (f x j) = Valued.v (a j) :=
    hf' j (Valued.locally_const ((map_ne_zero _).mpr hj'))
  have hle (i : Fin n) : ∀ᶠ x in l, Valued.v (f x i) ≤ b := by
    have hai : Valued.v (a i) ≤ Valued.v (a j) :=
      (Finset.le_sup (f := fun i => Valued.v (a i)) (Finset.mem_univ i)).trans hj.le
    have hmem : a i ∈ {y : VF M | Valued.v y ≤ Valued.v (a j)} := hai
    filter_upwards [hf' i ((tubeValuation_le_open hj').mem_nhds hmem)] with x hx
    exact hx.trans hj.symm.le
  filter_upwards [Filter.eventually_all.mpr hle, heq] with x hx hxj
  refine le_antisymm (Finset.sup_le fun i _ => hx i) ?_
  rw [hj, ← hxj]
  exact Finset.le_sup (f := fun i => Valued.v (f x i)) (Finset.mem_univ j)

section Gluing

variable {S : Setting M} {n N : ℕ} {G : MvPolynomial (Fin n) (VF M)}
variable (cs : Fin N → TubeChart S n)

private def tubeDomain (G : MvPolynomial (Fin n) (VF M)) : Set (Fin n → VF M) :=
  {x | ∃ i y, (cs i).Candidate G x y}

private theorem tubeDomain_nhds {x : Fin n → VF M} (hx : x ∈ tubeDomain cs G) :
    tubeDomain cs G ∈ 𝓝 x := by
  obtain ⟨i, y, hy⟩ := hx
  exact mem_of_superset ((cs i).available_near_and_continuous ⟨y, hy⟩).1
    (fun _ ⟨z, hz⟩ => ⟨i, z, hz⟩)

private theorem tubeDomain_clopen
    (cover : ∀ x, G.eval x = 0 → x ∈ tubeDomain cs G) :
    IsClopen (tubeDomain cs G) := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),
    isOpen_iff_mem_nhds.mpr (fun _ hx => tubeDomain_nhds cs hx)⟩
  intro x hx
  have hxG : G.eval x ≠ 0 := fun h => hx (cover x h)
  have he := Filter.eventually_all.mpr (fun i => (cs i).available_eventually_iff hxG)
  filter_upwards [he] with y hy
  exact fun ⟨i, z, hz⟩ => hx ⟨i, (hy i).mp ⟨z, hz⟩⟩

private theorem tubeWinner_existsUnique {x : Fin n → VF M} (hx : x ∈ tubeDomain cs G) :
    ∃! y, TubeWinner cs G x y :=
  finite_candidate_minimum (fun i y => (cs i).Candidate G x y) (tubeDisplacement x) hx
    (fun i _ _ => (cs i).candidate_unique)

private def tubeRetract (G : MvPolynomial (Fin n) (VF M)) (x : Fin n → VF M) : Fin n → VF M :=
  if hx : x ∈ tubeDomain cs G then Classical.choose (tubeWinner_existsUnique cs hx).exists else x

private theorem tubeRetract_wins {x : Fin n → VF M} (hx : x ∈ tubeDomain cs G) :
    TubeWinner cs G x (tubeRetract cs G x) := by
  rw [tubeRetract, dite_eq_left hx]
  exact Classical.choose_spec (tubeWinner_existsUnique cs hx).exists

private theorem tubeRetract_eq_of_wins {x y : Fin n → VF M} (hy : TubeWinner cs G x y) :
    tubeRetract cs G x = y := by
  have hx : x ∈ tubeDomain cs G := ⟨hy.choose, y, hy.choose_spec.1⟩
  exact (tubeWinner_existsUnique cs hx).unique (tubeRetract_wins cs hx) hy

private theorem tubeDisplacement_zero_iff {x y : Fin n → VF M} :
    tubeDisplacement x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hle := Finset.le_sup (f := fun j => Valued.v (x j - y j)) (Finset.mem_univ i)
    change Valued.v (x i - y i) ≤ tubeDisplacement x y at hle
    rw [h] at hle
    exact sub_eq_zero.mp (Valued.v.zero_iff.mp (le_antisymm hle zero_le))
  · rintro rfl
    apply le_antisymm _ zero_le
    exact Finset.sup_le (fun i _ => by simp)

private theorem tubeDisplacement_lt_iff {x y : Fin n → VF M} {r : VF M} (hr : r ≠ 0) :
    tubeDisplacement x y < Valued.v r ↔ x ∈ implicitBall y r :=
  (Finset.sup_lt_iff (bot_le.trans_lt (v_pos hr))).trans (by simp [implicitBall])

private theorem tubeRetract_fixes {x : Fin n → VF M} {i : Fin N}
    (hi : (cs i).Candidate G x x) : tubeRetract cs G x = x := by
  obtain ⟨j, _, hmin⟩ := tubeRetract_wins cs (G := G) ⟨i, x, hi⟩
  have hd := (hmin i x hi).1
  rw [tubeDisplacement_zero_iff.mpr rfl] at hd
  exact (tubeDisplacement_zero_iff.mp (le_antisymm hd zero_le)).symm

private theorem tubeRetract_continuous_at_root {x : Fin n → VF M} {i : Fin N}
    (hi : (cs i).Candidate G x x) : ContinuousAt (tubeRetract cs G) x := by
  have hfix := tubeRetract_fixes cs hi
  have hfix' := (cs i).retract_eq hi
  have hci := (cs i).available_near_and_continuous ⟨x, hi⟩
  apply Filter.tendsto_def.mpr
  intro U hU
  rw [hfix] at hU
  obtain ⟨r, hr, hrU⟩ := tubeBall_basis x hU
  have hnear : ∀ᶠ y in 𝓝 x, (cs i).retract G y ∈ implicitBall x r := by
    apply hci.2.preimage_mem_nhds
    rw [hfix']
    exact tubeBall_nhds x hr
  filter_upwards [hci.1, hnear, tubeBall_nhds x hr] with y hy hy' hyball
  have hc := (cs i).retract_candidate hy
  obtain ⟨j, _, hj⟩ := tubeRetract_wins cs (G := G) ⟨i, _, hc⟩
  have hsmall : tubeDisplacement y ((cs i).retract G y) < Valued.v r := by
    apply (tubeDisplacement_lt_iff hr).mpr
    intro k
    apply v_sub_lt_trans (hyball k)
    rw [Valuation.map_sub_swap]
    exact hy' k
  have hbound := (tubeDisplacement_lt_iff hr).mp ((hj i _ hc).1.trans_lt hsmall)
  apply hrU
  intro k
  apply v_sub_lt_trans _ (hyball k)
  rw [Valuation.map_sub_swap]
  exact hbound k

private theorem tubeRetract_continuous_at_nonroot
    (lands : ∀ i y, RegularPoint (cs i).q (cs i).s ((cs i).free y) ((cs i).pivot y) →
      G.eval y = 0)
    {x : Fin n → VF M} (hx : x ∈ tubeDomain cs G) (hxG : G.eval x ≠ 0) :
    ContinuousAt (tubeRetract cs G) x := by
  obtain ⟨i, hi, hmin⟩ := tubeRetract_wins cs hx
  have hiA : x ∈ (cs i).available G := ⟨_, hi⟩
  have hcont := ((cs i).available_near_and_continuous hiA).2
  apply hcont.congr_of_eventuallyEq
  have hloc (j : Fin N) : ∀ᶠ y in 𝓝 x,
      (y ∈ (cs j).available G ↔ x ∈ (cs j).available G) ∧
      (x ∈ (cs j).available G →
        tubeDisplacement y ((cs j).retract G y) = tubeDisplacement x ((cs j).retract G x)) := by
    have he := (cs j).available_eventually_iff hxG
    by_cases hj : x ∈ (cs j).available G
    · have hc := ((cs j).available_near_and_continuous hj).2
      have hne : x - (cs j).retract G x ≠ 0 := by
        intro h
        have he := sub_eq_zero.mp h
        exact hxG (he.symm ▸ lands j _ ((cs j).candidate_regular ((cs j).retract_candidate hj)))
      have hdis := eventually_sup_valuation_eq (continuousAt_id.sub hc) hne
      filter_upwards [he, hdis] with y hye hyd
      exact ⟨hye, fun _ => hyd⟩
    · exact he.mono (fun _ hy => ⟨hy, fun h => (hj h).elim⟩)
  filter_upwards [Filter.eventually_all.mpr hloc] with y hy
  have hiY := (hy i).1.mpr hiA
  apply tubeRetract_eq_of_wins cs
  refine ⟨i, (cs i).retract_candidate hiY, ?_⟩
  intro j z hz
  have hj : x ∈ (cs j).available G := (hy j).1.mp ⟨z, hz⟩
  rw [← (cs j).retract_eq hz, (hy j).2 hj, (hy i).2 hiA, (cs i).retract_eq hi]
  exact hmin j _ ((cs j).retract_candidate hj)

end Gluing

/-- A polynomial zero set admits a definable clopen neighbourhood with a continuous
retraction whose coordinate displacements have valuation strictly below one.
On bounded boxes the retraction also satisfies `PolyTube.approach`. -/
theorem exists_polyTube (S : Setting M) {n : ℕ} (G : MvPolynomial (Fin n) (VF M))
    (hG : OverBase S G) : (hne : G ≠ 0) → Nonempty (PolyTube S G) := by
  intro _
  obtain ⟨N, cs, hlands, hcover⟩ := exists_tubeCharts S G hG
  have hroot (x : Fin n → VF M) (hx : G.eval x = 0) : ∃ i, (cs i).Candidate G x x := by
    obtain ⟨i, hi⟩ := hcover x hx
    exact ⟨i, (cs i).candidate_self hx hi⟩
  have hzero (x : Fin n → VF M) (hx : G.eval x = 0) : x ∈ tubeDomain cs G := by
    obtain ⟨i, hi⟩ := hroot x hx
    exact ⟨i, x, hi⟩
  have hregular (i : Fin N) (y : Fin n → VF M)
      (hy : RegularPoint (cs i).q (cs i).s ((cs i).free y) ((cs i).pivot y)) :
      G.eval y = 0 := by
    simpa only [TubeChart.join_split] using hlands i _ _ hy
  have hw := tubeWinner_definable cs G hG
  have hdom : {x | ∃ y, TubeWinner cs G x y} = tubeDomain cs G := by
    ext x
    constructor
    · rintro ⟨y, i, hi, _⟩
      exact ⟨i, y, hi⟩
    · intro hx
      exact ⟨_, tubeRetract_wins cs hx⟩
  have hgraph : vfCorrespondenceGraph (tubeDomain cs G) (fun x => {tubeRetract cs G x}) =
      tubeRawGraph (TubeWinner cs G) := by
    ext a
    constructor
    · rintro ⟨x, hx, y, hy, he⟩
      have h : y = tubeRetract cs G x := Set.mem_singleton_iff.mp hy
      subst y
      exact ⟨x, _, tubeRetract_wins cs hx, he⟩
    · rintro ⟨x, y, hy, he⟩
      have h := tubeRetract_eq_of_wins cs hy
      obtain ⟨i, hi, _⟩ := hy
      exact ⟨x, ⟨i, y, hi⟩, y, h.symm, he⟩
  refine ⟨{
    W := tubeDomain cs G
    r := tubeRetract cs G
    W_def := hdom ▸ tubeRawGraph_domain hw
    graph_def := hgraph.symm ▸ hw
    clopen := tubeDomain_clopen cs hzero
    cont := ?_
    fixes := ?_
    lands := ?_
    small := ?_ }⟩
  · intro x hx
    by_cases hg : G.eval x = 0
    · obtain ⟨i, hi⟩ := hroot x hg
      exact (tubeRetract_continuous_at_root cs hi).continuousWithinAt
    · exact (tubeRetract_continuous_at_nonroot cs hregular hx hg).continuousWithinAt
  · intro x hx
    obtain ⟨i, hi⟩ := hroot x hx
    exact ⟨hzero x hx, tubeRetract_fixes cs hi⟩
  · intro x hx
    obtain ⟨i, hi, _⟩ := tubeRetract_wins cs hx
    exact hregular i _ ((cs i).candidate_regular hi)
  · intro x hx
    obtain ⟨i, hi, _⟩ := tubeRetract_wins cs hx
    exact (cs i).candidate_small hi

section QuestionC

variable {S : Setting M} {n : ℕ}

/-- Question C for every nonzero polynomial. CONDITIONAL on LemmaU1 and SpecHK.Lemma810 -/
theorem questionC_poly (hU1 : LemmaU1 M) (h810 : SpecHK.Lemma810 M)
    (G : MvPolynomial (Fin n) (VF M)) (hG : OverBase S G) (hG0 : G ≠ 0) :
    ∃ D : Dist S n, D.AgreesWithAbsPoly G hG ∧
      ∃ (P : MvPolynomial (Fin n) (VF M)) (Z : Set (Fin n → VF M)),
        P ≠ 0 ∧ OverBase S P ∧
          Z = {x | MvPolynomial.eval x P = 0} ∧ Z ≠ Set.univ ∧
          ∃ f : LocIntFn S Zᶜ, f.LocallyConstant ∧ f.Represents (fourierDist D) := by
  obtain ⟨R⟩ := exists_polyTube S G hG hG0
  let D := (R.pieces hG).toDist
  exact ⟨D, R.agree_of_values hG hG0,
    questionC_of_fourier_stab D (theoremU_fourier hU1 h810 D (R.uniform hG))⟩

end QuestionC

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.exists_polyTube
#print axioms FourierSection5.Bdd.questionC_poly
