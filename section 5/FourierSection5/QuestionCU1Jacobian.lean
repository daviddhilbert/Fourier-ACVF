import FourierSection5.QuestionCUniform
import Section9.MixedDerivativeFormula

/-!
# Jacobians in a definable family of mixed graphs

The determinant is computed in the fibre coordinates. The parameter tuple
and both RV labels stay fixed in the derivative test.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.DefinableGeometry.Space.ofEmbedding
  SpecialTransformations.Section4.rawVFSpace SpecialTransformations.Section4.rawRVSpace
  SpecialTransformations.Section4.rawMixedSpace

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section8
open SpecialTransformations.Section9 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd.U1Jacobian

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {l n r s : ℕ}

local notation "K" => VFType (M := M)
local notation "V" => Fin n → K
local notation "v" => Values.vfValueHom (M := M)

private abbrev Pair (n r s : ℕ) := (Fin n ⊕ Fin r) ⊕ (Fin n ⊕ Fin s)
private abbrev Entry (n : ℕ) := Fin n × Fin n
private abbrev LinearCode (n r s : ℕ) := Pair n r s ⊕ Entry n
private abbrev TolCode (n r s : ℕ) := LinearCode n r s ⊕ Fin 1
private abbrev RadCode (n r s : ℕ) := TolCode n r s ⊕ Fin 1
private abbrev InputCode (n r s : ℕ) := RadCode n r s ⊕ Fin n
private abbrev TestCode (n r s : ℕ) := InputCode n r s ⊕ Fin n
private abbrev Arithmetic (n : ℕ) :=
  (Fin n ⊕ Fin n) ⊕ ((Fin n ⊕ Fin n) ⊕ (Entry n ⊕ Fin 1))

private def atBase : Pair n r s → TestCode n r s :=
  Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl

private def atInput : Fin n → TestCode n r s := Sum.inl ∘ Sum.inr

private def atBranch : Pair n r s → TestCode n r s :=
  Sum.elim (Sum.elim atInput (atBase ∘ Sum.inl ∘ Sum.inr))
    (Sum.elim Sum.inr (atBase ∘ Sum.inr ∘ Sum.inr))

private def atArithmetic : Arithmetic n → TestCode n r s :=
  Sum.elim (Sum.elim (atBase ∘ Sum.inl ∘ Sum.inl) atInput)
    (Sum.elim (Sum.elim (atBase ∘ Sum.inr ∘ Sum.inl) Sum.inr)
      (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
        (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)))

private noncomputable def aTerm (j : Fin n) : FreeCommRing (Arithmetic n) := FreeCommRing.of (.inl (.inl j))
private noncomputable def bTerm (j : Fin n) : FreeCommRing (Arithmetic n) := FreeCommRing.of (.inl (.inr j))

private noncomputable def residualTerm (i : Fin n) : LRV.Term (Arithmetic n) :=
  RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing
    (FreeCommRing.of (.inr (.inl (.inr i))) - FreeCommRing.of (.inr (.inl (.inl i))) -
      ∑ k, FreeCommRing.of (.inr (.inr (.inl (i, k)))) * (bTerm k - aTerm k)))

private noncomputable def scaleTerm (j : Fin n) : LRV.Term (Arithmetic n) :=
  RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing
    (FreeCommRing.of (.inr (.inr (.inr 0))) * (bTerm j - aTerm j)))

private def passesRemainder (z : Arithmetic n → M) : Prop :=
  (∀ j, z (.inl (.inl j)) = z (.inl (.inr j))) ∨
    ∀ i, ∃ j, ¬ termValueLe (scaleTerm j) (residualTerm i) z

private theorem passesRemainder_definable (S : Set M) :
    S.Definable LRV {z : Arithmetic n → M | passesRemainder z} := by
  change S.Definable LRV
    ({z : Arithmetic n → M | ∀ j, z (.inl (.inl j)) = z (.inl (.inr j))} ∪
      {z : Arithmetic n → M | ∀ i, ∃ j, ¬ termValueLe (scaleTerm j) (residualTerm i) z})
  apply Set.Definable.union
  · simp only [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite (fun j =>
      (Set.DefinableFun.proj LRV (i := (Sum.inl (.inl j) : Arithmetic n))).ofPred_eq
        (Set.DefinableFun.proj LRV (i := (Sum.inl (.inr j) : Arithmetic n))))
  · simp only [Set.ofPred_forall, Set.ofPred_exists]
    exact Set.definable_iInter_of_finite (fun i => Set.definable_iUnion_of_finite
      (fun j => (termValueLe_definable S (scaleTerm j) (residualTerm i)).compl))

private def passesAtRadius (G : Set (Pair n r s → M)) (z : RadCode n r s → M) : Prop :=
  ∀ b : Fin n → M, b ∈ uniformBall (fun i => z (.inl (.inl (.inl (.inl (.inl i))))))
    (z (.inr 0)) → ∃ y : Fin n → M,
      Sum.elim (Sum.elim z b) y ∘ atBranch ∈ G ∧
      passesRemainder (Sum.elim (Sum.elim z b) y ∘ atArithmetic)

private def derivativeTests (G : Set (Pair n r s → M)) (z : LinearCode n r s → M) : Prop :=
  ∀ e : Fin 1 → M, (iVF (e 0) ∧ e 0 ≠ iVFZero) →
    ∃ d : Fin 1 → M, (iVF (d 0) ∧ d 0 ≠ iVFZero) ∧ passesAtRadius G (Sum.elim (Sum.elim z e) d)

private def linearCode (a : V × (Fin r → CanonicalRV.RVSort M))
    (y : V × (Fin s → CanonicalRV.RVSort M)) (D : Matrix (Fin n) (Fin n) K) :
    LinearCode n r s → M :=
  Sum.elim (Sum.elim (mixedValues a) (mixedValues y)) (fun i => (D i.1 i.2).val)

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem passesRemainder_iff (hn : 0 < n) (a b y z : V) (D : Matrix (Fin n) (Fin n) K) (e : K) :
    let w : Arithmetic n → K := Sum.elim (Sum.elim a b)
      (Sum.elim (Sum.elim y z) (Sum.elim (fun i => D i.1 i.2) (fun _ => e)))
    passesRemainder (fun k => (w k).val) ↔
      b = a ∨ v e * vfTupleValue (b - a) < vfTupleValue (z - y - Matrix.toLin' D (b - a)) := by
  intro w
  let err := z - y - Matrix.toLin' D (b - a)
  have hres (i : Fin n) : (residualTerm i).realize (fun k => (w k).val) = (err i).val := by
    dsimp only [residualTerm]
    rw [RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing]
    simp only [map_sub, map_sum, map_mul, aTerm, bTerm, FreeCommRing.lift_of]
    change (z i - y i - ∑ k, D i k * (b k - a k)).val = (err i).val
    have he : err i = z i - y i - ∑ k, D i k * (b k - a k) := by
      simp only [err, Pi.sub_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [he]
  have hscale (j : Fin n) : (scaleTerm j).realize (fun k => (w k).val) = (e * (b j - a j)).val := by
    dsimp only [scaleTerm]
    rw [RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing]
    simp only [map_sub, map_mul, aTerm, bTerm, FreeCommRing.lift_of]
    rfl
  have hval (i j : Fin n) : (¬ termValueLe (scaleTerm j) (residualTerm i) (fun k => (w k).val)) ↔
      v e * v ((b - a) j) < v (err i) := by
    rw [termValueLe_iff_vfValue _ _ (hscale j) (hres i), not_le, map_mul]
    rfl
  change ((∀ j, (a j).val = (b j).val) ∨
    ∀ i, ∃ j, ¬ termValueLe (scaleTerm j) (residualTerm i) (fun k => (w k).val)) ↔
    b = a ∨ v e * vfTupleValue (b - a) < vfTupleValue err
  simp only [hval]
  refine or_congr ⟨fun h => funext fun j => (Subtype.ext (h j)).symm, fun h j => by rw [h]⟩ ⟨?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := vfTupleValue_eq_component err hn
    obtain ⟨j, hj⟩ := h i
    rw [hi]
    exact (mul_le_mul' le_rfl (vfTupleValue_le_component _ j)).trans_lt hj
  · intro h i
    obtain ⟨j, hj⟩ := vfTupleValue_eq_component (b - a) hn
    exact ⟨j, hj ▸ h.trans_le (vfTupleValue_le_component err i)⟩

section

variable {S : Set M}
variable {A : DefSet (rawMixedSpace (M := M) n r) S}
variable {B : DefSet (rawMixedSpace (M := M) n s) S}

private abbrev rawGraph (f : Map A B) : Set (Pair n r s → M) :=
  (rawMixedSpace n r).relation (rawMixedSpace n s) f.graph

omit [M ⊨ Axioms.ACVF] in
private theorem mem_rawGraph_iff (f : Map A B) (x : (rawMixedSpace (M := M) n r).Carrier)
    (y : (rawMixedSpace (M := M) n s).Carrier) :
    Sum.elim (mixedValues x) (mixedValues y) ∈ rawGraph f ↔ f.graph x y := by
  let xc : (rawMixedSpace (M := M) n r).domain := ⟨mixedValues x, mixedValues_mem_domain x⟩
  let yc : (rawMixedSpace (M := M) n s).domain := ⟨mixedValues y, mixedValues_mem_domain y⟩
  have hx : (rawMixedSpace n r).decode xc = x := decode_mixedValues x
  have hy : (rawMixedSpace n s).decode yc = y := decode_mixedValues y
  have h := (rawMixedSpace n r).relation_decode (rawMixedSpace n s) f.graph xc yc
  rw [hx, hy] at h
  exact h

private theorem passesAtRadius_iff (hn : 0 < n) (f : Map A B) (p : A)
    (D : Matrix (Fin n) (Fin n) K) (e d : K) (hd : d ≠ 0) :
    passesAtRadius (rawGraph f) (Sum.elim (Sum.elim (linearCode p.val (f p).val D) ![e.val]) ![d.val]) ↔
    ∀ b : V, v d < vfTupleValue (b - p.val.1) →
      ∃ hb : (b, p.val.2) ∈ A.carrier,
        let q : A := ⟨(b, p.val.2), hb⟩
        (f q).val.2 = (f p).val.2 ∧
          (b = p.val.1 ∨ v e * vfTupleValue (b - p.val.1) <
            vfTupleValue ((f q).val.1 - (f p).val.1 - Matrix.toLin' D (b - p.val.1))) := by
  let z := Sum.elim (Sum.elim (linearCode p.val (f p).val D) ![e.val]) ![d.val]
  have hbranch (b y : V) : Sum.elim (Sum.elim z (vfValues b)) (vfValues y) ∘ atBranch =
      Sum.elim (mixedValues (b, p.val.2)) (mixedValues (y, (f p).val.2)) := by
    funext k
    rcases k with ((k | k) | (k | k)) <;> rfl
  have htest (b y : V) :
      passesRemainder (Sum.elim (Sum.elim z (vfValues b)) (vfValues y) ∘ atArithmetic) ↔
        b = p.val.1 ∨ v e * vfTupleValue (b - p.val.1) <
          vfTupleValue (y - (f p).val.1 - Matrix.toLin' D (b - p.val.1)) := by
    let w : Arithmetic n → K := Sum.elim (Sum.elim p.val.1 b)
      (Sum.elim (Sum.elim (f p).val.1 y) (Sum.elim (fun i => D i.1 i.2) (fun _ => e)))
    have hw : Sum.elim (Sum.elim z (vfValues b)) (vfValues y) ∘ atArithmetic =
        fun i => (w i).val := by
      funext i
      rcases i with ((i | i) | ((i | i) | (i | i))) <;> first | rfl | (fin_cases i; rfl)
    rw [hw]
    exact passesRemainder_iff hn p.val.1 b (f p).val.1 y D e
  constructor
  · intro h b hb
    obtain ⟨yr, hg, ht⟩ := h (vfValues b)
      ((mem_uniformBall_iff_tupleValue hn p.val.1 b d hd).mpr hb)
    have hy := hg.choose_spec.choose
    obtain ⟨y, hy⟩ := hy.1
    change vfValues y = yr at hy
    subst yr
    rw [hbranch, mem_rawGraph_iff] at hg
    obtain ⟨q, hq, he⟩ := hg
    have hq' : q = ⟨(b, p.val.2), hq ▸ q.property⟩ := Subtype.ext hq
    refine ⟨hq ▸ q.property, ?_⟩
    rw [← hq']
    have hLabel := congrArg (fun z : V × (Fin s → CanonicalRV.RVSort M) => z.2) he
    have hValue := congrArg (fun z : V × (Fin s → CanonicalRV.RVSort M) => z.1) he
    change (f q).val.1 = y at hValue
    exact ⟨hLabel, hValue.symm ▸ (htest b y).mp ht⟩
  · intro h br hbr
    let b : V := fun i => ⟨br i, (hbr i).2.1⟩
    have hb := (mem_uniformBall_iff_tupleValue hn p.val.1 b d hd).mp hbr
    obtain ⟨ha, hl, ht⟩ := h b hb
    let q : A := ⟨(b, p.val.2), ha⟩
    refine ⟨vfValues (f q).val.1, ?_, (htest b (f q).val.1).mpr ht⟩
    rw [show br = vfValues b from rfl, hbranch, mem_rawGraph_iff]
    exact ⟨q, rfl, Prod.ext rfl hl⟩

private theorem derivativeTests_iff (hn : 0 < n) (f : Map A B) (p : A)
    (D : Matrix (Fin n) (Fin n) K) :
    derivativeTests (rawGraph f) (linearCode p.val (f p).val D) ↔
      HasMixedVFDerivativeAt f p (Matrix.toLin' D) := by
  classical
  let a : V := p.val.1
  let t : Fin r → CanonicalRV.RVSort M := p.val.2
  let u : Fin s → CanonicalRV.RVSort M := (f p).val.2
  have hnear (δ : Values.Gamma (M := M)) (x : V) :
      x ∈ vfBall a δ ↔ δ.val < vfTupleValue (x - a) := by
    constructor
    · intro h
      obtain ⟨j, hj⟩ := vfTupleValue_eq_component (x - a) hn
      rw [hj]
      exact h j
    · exact fun h j => h.trans_le (vfTupleValue_le_component (x - a) j)
  constructor
  · intro h
    have htest (ε : Values.Gamma (M := M)) :
        ∃ δ : Values.Gamma (M := M), ∀ b ∈ vfBall a δ,
          ∃ hb : (b, t) ∈ A.carrier, let q : A := ⟨(b,t), hb⟩
          (f q).val.2 = u ∧
            (b = a ∨ ε.val * vfTupleValue (b - a) <
              vfTupleValue ((f q).val.1 - (f p).val.1 - Matrix.toLin' D (b - a))) := by
      obtain ⟨e, he, hve⟩ := gamma_has_vf_representative ε
      obtain ⟨ds, hd, ht⟩ := h ![e.val] ⟨e.property, fun he' => he (Subtype.ext he')⟩
      let d : K := ⟨ds 0, hd.1⟩
      have hd₀ : d ≠ 0 := fun h => hd.2 (congrArg Subtype.val h)
      have hds : ds = ![d.val] := funext fun i => by fin_cases i; rfl
      rw [hds] at ht
      refine ⟨GammaThresholdGeometry.vfGamma d hd₀, fun b hb => ?_⟩
      have h := (passesAtRadius_iff hn f p D e d hd₀).mp ht b ((hnear _ b).mp hb)
      simpa only [hve] using h
    let F (b : V) : V := if hb : (b,t) ∈ A.carrier then (f ⟨(b,t), hb⟩).val.1 else 0
    obtain ⟨δ, hδ⟩ := htest 1
    have hChart : IsVFChartAt f p F := by
      refine ⟨δ, fun b hb => ?_⟩
      obtain ⟨hA, hl, _⟩ := hδ b hb
      have he : F b = (f ⟨(b,t), hA⟩).val.1 := dite_eq_left hA
      exact ⟨hA, Prod.ext he.symm hl⟩
    refine ⟨F, hChart, fun ε => ?_⟩
    obtain ⟨r, hr⟩ := htest ε
    refine ⟨r, fun x hx hclose => ?_⟩
    have hdx : (a + x) - a = x := add_sub_cancel_left a x
    have hb : a + x ∈ vfBall a r := (hnear _ _).mpr (by rwa [hdx])
    obtain ⟨hA, _, ht⟩ := hr (a + x) hb
    have h := ht.resolve_left (fun he => hx (by rw [← hdx, he, sub_self]))
    rw [hdx] at h
    rw [show F (a + x) = (f ⟨(a + x, t), hA⟩).val.1 from dite_eq_left hA, hChart.center]
    exact h
  · rintro ⟨F, hChart, hF⟩ e he
    have hc := hChart.center
    obtain ⟨ρ, hρ⟩ := hChart
    let c : K := ⟨e 0, he.1⟩
    have hc₀ : c ≠ 0 := fun h => he.2 (congrArg Subtype.val h)
    obtain ⟨δ, hδ⟩ := hF (GammaThresholdGeometry.vfGamma c hc₀)
    obtain ⟨d, hd, hvd⟩ := gamma_has_vf_representative (max ρ δ)
    have hes : e = ![c.val] := funext fun i => by fin_cases i; rfl
    rw [hes]
    refine ⟨![d.val], ⟨d.property, fun hd' => hd (Subtype.ext hd')⟩,
      (passesAtRadius_iff hn f p D c d hd).mpr fun b hb => ?_⟩
    have hball : b ∈ vfBall a (max ρ δ) := (hnear _ _).mpr (hvd ▸ hb)
    obtain ⟨hA, heq⟩ := hρ b (vfBall_anti (le_max_left _ _) hball)
    have hlabel := congrArg (fun q : V × (Fin s → CanonicalRV.RVSort M) => q.2) heq
    refine ⟨hA, hlabel, ?_⟩
    by_cases ha : b = a
    · exact Or.inl ha
    · right
      have h := hδ (b - a) (sub_ne_zero.mpr ha)
        ((show δ.val ≤ (max ρ δ).val from le_max_right _ _).trans_lt ((hnear _ _).mp hball))
      have he : (p.val.1 : V) + (b - a) = b := by change a + (b - a) = b; abel
      have hVF := congrArg (fun q : V × (Fin s → CanonicalRV.RVSort M) => q.1) heq
      change (f ⟨(b,p.val.2),hA⟩).val.1 = F b at hVF
      rwa [he, hc, ← hVF] at h


end
omit [M ⊨ Axioms.ACVF] in
private theorem matrixCode_vf_definable (S : Set M) :
    S.Definable LRV {z : Entry n → M | ∀ i, iVF (z i)} := by
  simp only [Set.ofPred_forall]
  exact Set.definable_iInter_of_finite (fun i =>
    ((definableAt_sort S .vf).raw_definable).preimage_comp (fun _ : Fin 1 => i))
private noncomputable def determinantTerm (n : ℕ) : LRV.Term (Entry n) :=
  let P : Matrix (Fin n) (Fin n) (FreeCommRing (Entry n)) := fun i j => FreeCommRing.of (i,j)
  RingSyntax.ofRingTerm (FirstOrder.Ring.termOfFreeCommRing P.det)

private theorem determinantTerm_realizes (D : Matrix (Fin n) (Fin n) K) :
    (determinantTerm n).realize (fun i => (D i.1 i.2).val) = D.det.val := by
  dsimp only [determinantTerm]
  rw [RingSyntax.realizes, FirstOrder.Ring.realize_termOfFreeCommRing, RingHom.map_det]
  congr 1
  congr 1
  ext i j
  exact FreeCommRing.lift_of _ _


private def graphRow (R : Set (Fin l ⊕ Pair n r s → M)) (a : Fin l → M) :
    Set (Pair n r s → M) := {z | Sum.elim a z ∈ R}

private theorem passesAtRadius_family_definable {S : Set M}
    {R : Set (Fin l ⊕ Pair n r s → M)} (hR : S.Definable LRV R) :
    S.Definable LRV {z : Fin l ⊕ RadCode n r s → M |
      passesAtRadius (graphRow R (z ∘ Sum.inl)) (z ∘ Sum.inr)} := by
  let box : (Fin n ⊕ Fin n) ⊕ Fin 1 → InputCode n r s :=
    Sum.elim (Sum.elim (fun i => .inl (.inl (.inl (.inl (.inl (.inl i)))))) Sum.inr)
      (fun _ => .inl (.inr 0))
  let left : TestCode n r s → ((Fin l ⊕ RadCode n r s) ⊕ Fin n) ⊕ Fin n :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) Sum.inr
  let branch : Fin l ⊕ Pair n r s → ((Fin l ⊕ RadCode n r s) ⊕ Fin n) ⊕ Fin n :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (left ∘ atBranch)
  let ball : (Fin n ⊕ Fin n) ⊕ Fin 1 → (Fin l ⊕ RadCode n r s) ⊕ Fin n :=
    Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr ∘ box
  have h := (((uniformBallRelation_definable S n).preimage_comp ball).himp
    (((hR.preimage_comp branch).inter
      ((passesRemainder_definable S).preimage_comp (left ∘ atArithmetic))).exists_of_finite)).forall_of_finite
  convert h using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_himp_iff, Set.mem_inter_iff, Set.mem_preimage,
    graphRow, passesAtRadius]
  have eLeft (b y : Fin n → M) : Sum.elim (Sum.elim z b) y ∘ left =
      Sum.elim (Sum.elim (z ∘ Sum.inr) b) y := by
    funext i
    rcases i with (i | i) | i <;> rfl
  have eBranch (b y : Fin n → M) :
      Sum.elim (Sum.elim z b) y ∘ branch =
        Sum.elim (z ∘ Sum.inl) (Sum.elim (Sum.elim (z ∘ Sum.inr) b) y ∘ atBranch) := by
    funext i
    rcases i with i | i
    · rfl
    · exact congrFun (eLeft b y) (atBranch i)
  have eBall (b : Fin n → M) : Sum.elim z b ∘ ball =
      Sum.elim (Sum.elim (fun i => z (.inr (.inl (.inl (.inl (.inl (.inl i))))))) b)
        (fun _ => z (.inr (.inr 0))) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  change (∀ b, b ∈ uniformBall _ _ → ∃ y, _ ∈ R ∧ passesRemainder _) ↔
    ∀ b, Sum.elim z b ∘ ball ∈ uniformBallRelation n →
      ∃ y, Sum.elim (Sum.elim z b) y ∘ branch ∈ R ∧
        passesRemainder (Sum.elim (Sum.elim z b) y ∘ (left ∘ atArithmetic))
  have eArithmetic (b y : Fin n → M) :
      Sum.elim (Sum.elim z b) y ∘ (left ∘ atArithmetic) =
        Sum.elim (Sum.elim (z ∘ Sum.inr) b) y ∘ atArithmetic := by
    funext i
    exact congrFun (eLeft b y) (atArithmetic i)
  simp only [eBranch, eBall, eArithmetic, uniformBallRelation, Set.mem_ofPred_eq]
  rfl

private theorem derivativeTests_family_definable {S : Set M} {R : Set (Fin l ⊕ Pair n r s → M)}
    (hR : S.Definable LRV R) :
    S.Definable LRV {z : Fin l ⊕ LinearCode n r s → M |
      derivativeTests (graphRow R (z ∘ Sum.inl)) (z ∘ Sum.inr)} := by
  let gather : Fin l ⊕ RadCode n r s → ((Fin l ⊕ LinearCode n r s) ⊕ Fin 1) ⊕ Fin 1 :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
      (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) Sum.inr)
  have h := ((properRadiusAt_definable S (.inr 0 : (Fin l ⊕ LinearCode n r s) ⊕ Fin 1)).himp
    (((properRadiusAt_definable S (.inr 0 : ((Fin l ⊕ LinearCode n r s) ⊕ Fin 1) ⊕ Fin 1)).inter
      ((passesAtRadius_family_definable hR).preimage_comp gather)).exists_of_finite)).forall_of_finite
  convert h using 1
  ext z
  have e (b d : Fin 1 → M) : Sum.elim (Sum.elim z b) d ∘ gather =
      Sum.elim (z ∘ Sum.inl) (Sum.elim (Sum.elim (z ∘ Sum.inr) b) d) := by
    funext i
    rcases i with i | ((i | i) | i) <;> rfl
  change (∀ b : Fin 1 → M, (iVF (b 0) ∧ b 0 ≠ iVFZero) →
    ∃ d : Fin 1 → M, (iVF (d 0) ∧ d 0 ≠ iVFZero) ∧ passesAtRadius _ _) ↔
    ∀ b : Fin 1 → M, (iVF (b 0) ∧ b 0 ≠ iVFZero) →
    ∃ d : Fin 1 → M, (iVF (d 0) ∧ d 0 ≠ iVFZero) ∧
      passesAtRadius (graphRow R ((Sum.elim (Sum.elim z b) d ∘ gather) ∘ Sum.inl))
        ((Sum.elim (Sum.elim z b) d ∘ gather) ∘ Sum.inr)
  simp only [e, Sum.elim_comp_inl, Sum.elim_comp_inr]

private def focus (n r s : ℕ) : (Fin n ⊕ Fin r) ⊕ Fin 1 → LinearCode n r s ⊕ Fin 1 :=
  Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr

private def testGraph (R : Set (Fin l ⊕ Pair n r s → M)) :
    Set (Fin l ⊕ LinearCode n r s → M) :=
  {z | Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl) ∈ R ∧
    (∀ i : Entry n, iVF (z (.inr (.inr i)))) ∧
    derivativeTests (graphRow R (z ∘ Sum.inl)) (z ∘ Sum.inr)}

private theorem testGraph_definable {S : Set M} {R : Set (Fin l ⊕ Pair n r s → M)}
    (hR : S.Definable LRV R) : S.Definable LRV (testGraph R) := by
  let π : Fin l ⊕ Pair n r s → Fin l ⊕ LinearCode n r s :=
    Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  have h := (hR.preimage_comp π).inter
    (((matrixCode_vf_definable (n := n) S).preimage_comp (Sum.inr ∘ Sum.inr)).inter
      (derivativeTests_family_definable hR))
  convert h using 1
  ext z
  have e : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl) = z ∘ π := by
    funext i
    cases i <;> rfl
  simp only [testGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, e]
  rfl

private def determinantGraph (R : Set (Fin l ⊕ Pair n r s → M)) :
    Set (Fin l ⊕ (LinearCode n r s ⊕ Fin 1) → M) :=
  {z | Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl) ∈ testGraph R ∧
    (determinantTerm n).realize (fun i => z (.inr (.inl (.inr i)))) = z (.inr (.inr 0))}

private theorem determinantGraph_definable {S : Set M} {R : Set (Fin l ⊕ Pair n r s → M)}
    (hR : S.Definable LRV R) : S.Definable LRV (determinantGraph R) := by
  let π : Fin l ⊕ LinearCode n r s → Fin l ⊕ (LinearCode n r s ⊕ Fin 1) :=
    Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let g (z : Fin l ⊕ (LinearCode n r s ⊕ Fin 1) → M) : Entry n → M :=
    fun i => z (.inr (.inl (.inr i)))
  have hg : S.DefinableMap LRV g := fun _ => Set.DefinableFun.proj LRV
  have hterm : S.DefinableFun LRV (fun z => (determinantTerm n).realize (g z)) :=
    @Set.DefinableFun.comp M LRV _ (Entry n) (Fin l ⊕ (LinearCode n r s ⊕ Fin 1)) S _
      inferInstance g hg ((determinantTerm n).definableFun_realize.mono (Set.empty_subset S))
  have h := ((testGraph_definable hR).preimage_comp π).inter
    (hterm.ofPred_eq (Set.DefinableFun.proj LRV (i := .inr (.inr 0))))
  convert h using 1
  ext z
  have e : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl) = z ∘ π := by
    funext i
    cases i <;> rfl
  simp only [determinantGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, e, g]

/-- The fibrewise Jacobian graph with parameter, source point, and
determinant as free variables. -/
def familyMixedJacobianCodes
    (R : Set (Fin l ⊕ ((Fin n ⊕ Fin r) ⊕ (Fin n ⊕ Fin s)) → M)) :
    Set (Fin l ⊕ ((Fin n ⊕ Fin r) ⊕ Fin 1) → M) :=
  (fun z => z ∘ Sum.elim Sum.inl (Sum.inr ∘ focus n r s)) '' determinantGraph R

/-- The fibrewise Jacobian graph of a definable mixed relation is definable. -/
theorem familyMixedJacobianCodes_definable {S : Set M}
    {R : Set (Fin l ⊕ ((Fin n ⊕ Fin r) ⊕ (Fin n ⊕ Fin s)) → M)}
    (hR : S.Definable LRV R) : S.Definable LRV (familyMixedJacobianCodes R) :=
  (determinantGraph_definable hR).image_comp _

/-- For a row which codes the graph of a map, the derivative test specializes
to the Jacobian graph of that map in positive degree. -/
theorem familyMixedJacobianCodes_at {T : Set M}
    {A : DefSet (rawMixedSpace (M := M) n r) T}
    {B : DefSet (rawMixedSpace (M := M) n s) T}
    (R : Set (Fin l ⊕ ((Fin n ⊕ Fin r) ⊕ (Fin n ⊕ Fin s)) → M))
    (a : Fin l → M) (f : Map A B) (hn : 0 < n)
    (hR : {z | Sum.elim a z ∈ R} =
      (rawMixedSpace n r).relation (rawMixedSpace n s) f.graph) :
    {z | Sum.elim a z ∈ familyMixedJacobianCodes R} = mixedJacobianCodes f := by
  ext z
  change Sum.elim a z ∈ familyMixedJacobianCodes R ↔ z ∈ mixedJacobianCodes f
  have hrow : graphRow R a = rawGraph f := hR
  have hmem (w : LinearCode n r s ⊕ Fin 1 → M) :
      Sum.elim a w ∈ determinantGraph R ↔
        w ∘ Sum.inl ∘ Sum.inl ∈ rawGraph f ∧ (∀ i : Entry n, iVF (w (.inl (.inr i)))) ∧
          derivativeTests (rawGraph f) (w ∘ Sum.inl) ∧
          (determinantTerm n).realize (fun i => w (.inl (.inr i))) = w (.inr 0) := by
    change ((w ∘ Sum.inl ∘ Sum.inl ∈ graphRow R a ∧
      (∀ i : Entry n, iVF (w (.inl (.inr i)))) ∧
      derivativeTests (graphRow R a) (w ∘ Sum.inl)) ∧
      (determinantTerm n).realize (fun i => w (.inl (.inr i))) = w (.inr 0)) ↔ _
    simp only [hrow, and_assoc]
  have hproject (w : LinearCode n r s ⊕ Fin 1 → M) :
      Sum.elim a w ∘ Sum.elim Sum.inl (Sum.inr ∘ focus n r s) =
        Sum.elim a (w ∘ focus n r s) := by
    funext i
    cases i <;> rfl
  have hrepr (u : Fin l ⊕ (LinearCode n r s ⊕ Fin 1) → M) :
      Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
    funext i
    cases i <;> rfl
  constructor
  · rintro ⟨u, hu, he⟩
    let w := u ∘ Sum.inr
    have ha : u ∘ Sum.inl = a := funext fun i => congrFun he (.inl i)
    have hu' : Sum.elim a w ∈ determinantGraph R := by
      rw [← ha]
      exact hrepr u ▸ hu
    have hw : w ∘ focus n r s = z := funext fun i => congrFun he (.inr i)
    obtain ⟨⟨hx, hy, p, hp, hpy⟩, hVF, ht, hJ⟩ := (hmem w).mp hu'
    let D : Matrix (Fin n) (Fin n) K := fun i j => ⟨w (.inl (.inr (i,j))), hVF (i,j)⟩
    have hcode : linearCode p.val (f p).val D = w ∘ Sum.inl := by
      funext i
      rcases i with ((i | i) | i)
      · exact (congrFun (congrArg mixedValues hp) i).trans (congrFun (mixedValues_decode ⟨_,hx⟩) i)
      · exact (congrFun (congrArg mixedValues hpy) i).trans (congrFun (mixedValues_decode ⟨_,hy⟩) i)
      · rfl
    refine ⟨p, ?_, Matrix.toLin' D, (derivativeTests_iff hn f p D).mp (hcode.symm ▸ ht), ?_⟩
    · funext i
      exact (congrFun (congrArg mixedValues hp) i).trans
        ((congrFun (mixedValues_decode ⟨_,hx⟩) i).trans (congrFun hw (.inl i)))
    · rw [LinearMap.toMatrix'_toLin']
      exact (determinantTerm_realizes D).symm.trans (hJ.trans (congrFun hw (.inr 0)))
  · rintro ⟨p, hp, L, hL, hJ⟩
    let D := LinearMap.toMatrix' L
    let w := Sum.elim (linearCode p.val (f p).val D) (z ∘ Sum.inr)
    have hd : HasMixedVFDerivativeAt f p (Matrix.toLin' D) := by
      simpa only [D, Matrix.toLin'_toMatrix'] using hL
    refine ⟨Sum.elim a w, (hmem w).mpr ⟨?_, fun i => (D i.1 i.2).property,
      (derivativeTests_iff hn f p D).mpr hd, (determinantTerm_realizes D).trans hJ⟩, ?_⟩
    · exact (mem_rawGraph_iff f _ _).mpr ⟨p, rfl, rfl⟩
    · change Sum.elim a w ∘ Sum.elim Sum.inl (Sum.inr ∘ focus n r s) = Sum.elim a z
      rw [hproject]
      congr 1
      funext i
      cases i with
      | inl i => exact congrFun hp i
      | inr i => rfl

end FourierSection5.Bdd.U1Jacobian

#print axioms FourierSection5.Bdd.U1Jacobian.familyMixedJacobianCodes_definable
#print axioms FourierSection5.Bdd.U1Jacobian.familyMixedJacobianCodes_at
