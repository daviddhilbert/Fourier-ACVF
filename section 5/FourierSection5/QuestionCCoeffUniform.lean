import FourierSection5.QuestionCCoeffDefs
import FourierSection5.QuestionCFourierUniform

/-!
# Uniform families for coefficient-dependent renormalization

The positive and negative incidences of a joint tube give a signed family over
the coefficient tuple and the two radius codes.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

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
variable {S T : Setting M} {k l j n : ℕ}

private def coeff_namedPolyWeight (T : Setting M) (a : VF M) (ha : a.val ∈ (T.C.base : Set M)) :
    KCC T :=
  if h : a ≠ 0 then toKCC T (T.jac a h ha) else 0

private theorem coeff_namedPolyWeight_congr {T : Setting M} {a b : VF M}
    (ha : a.val ∈ (T.C.base : Set M)) (hb : b.val ∈ (T.C.base : Set M)) (h : a = b) :
    coeff_namedPolyWeight T a ha = coeff_namedPolyWeight T b hb := by
  subst b
  rfl

private theorem coeff_bc_absPolyValue {n : ℕ} {T U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (G : MvPolynomial (Fin n) (VF M)) (hG : OverBase T G) (V : Set (Fin n → VF M))
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    kccBc (reduce_extendVF_le T U x hTU hx) (absPolyValue T G (fun d => hG d) V x) =
      if x ∈ V then coeff_namedPolyWeight U (MvPolynomial.eval x G)
        (polyEval_mem_base U G (fun d => hTU (hG d)) x hx) else 0 := by
  by_cases hV : x ∈ V
  · by_cases h : MvPolynomial.eval x G ≠ 0
    · rw [absPolyValue, ite_eq_left hV, ite_eq_left hV, coeff_namedPolyWeight, dite_eq_left h,
        dite_eq_left h, kccBc_toKCC, jac_bc]
    · rw [absPolyValue, ite_eq_left hV, ite_eq_left hV, coeff_namedPolyWeight, dite_eq_right h,
        dite_eq_right h, map_zero]
  · rw [absPolyValue, ite_eq_right hV, ite_eq_right hV, map_zero]

private theorem coeff_valAt_absPolyIFn_bc {n : ℕ} {S T U : Setting M}
    (hST : (S.C.base : Set M) ⊆ T.C.base) (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (G : MvPolynomial (Fin n) (VF M)) (hG : OverBase S G) (V : Set (Fin n → VF M))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hc : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (hz : ∀ x ∈ V, MvPolynomial.eval x G ≠ 0)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hTU (absPolyIFn S T hST G (fun d => hG d) V hd hc hb hz)) x hx =
      if x ∈ V then coeff_namedPolyWeight U (MvPolynomial.eval x G)
        (polyEval_mem_base U G (fun d => hTU (hST (hG d))) x hx) else 0 := by
  rw [valAt, valueKCC_ifnBc, kccBc_comp, valueKCC_absPolyIFn]
  exact coeff_bc_absPolyValue hTU G (fun d => hST (hG d)) V x hx


private theorem coeff_valAt_renorm_sub {n : ℕ} {T : Setting M} (f g : IFn T n)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) :
    valAt (f - g) x hx = valAt f x hx - valAt g x hx := by
  dsimp only [valAt]
  rw [valueKCC_sub']
  exact (kccBc (ext0_le_self x hx)).map_sub (valueKCC f x) (valueKCC g x)

private theorem coeff_box_bounded_renorm {n : ℕ} (E : VF M) (hE : E ≠ 0) :
    ∃ γ : Gamma M, ∀ x ∈ {x : Fin n → VF M | InBox E x}, ∀ i, γ.val ≤ vfValue (x i) :=
  ⟨finiteValue E hE, fun _ hx i => gamma_le_vfValue_of_v_le hE (hx i)⟩


namespace PolyTube

local notation "X" n => (Fin n → VF M)
local notation "Poly" n => MvPolynomial (Fin n) (VF M)
variable {G : MvPolynomial (Fin n) (VF M)} (R : PolyTube S G)

private theorem coeff_tubeBox_clopen (e : VF M) (he : e ≠ 0) :
    IsClopen {x : Fin n → VF M | InBox e x} := by
  have h (i : Fin n) : IsClopen {x : Fin n → VF M | Valued.v (x i) ≤ Valued.v e} := by
    have he' : Valued.v.restrict e ≠ 0 := Valued.v.restrict.ne_zero_iff.mpr he
    convert (Valued.isClopen_closedBall (VF M) he').preimage (continuous_apply i : Continuous (fun x : Fin n → VF M => x i)) using 1
    ext x
    exact (Valuation.restrict_le_iff Valued.v).symm
  convert isClopen_iInter_of_finite h using 1
  ext x
  exact (Set.mem_iInter (s := fun i : Fin n => {x : Fin n → VF M | Valued.v (x i) ≤ Valued.v e})).symm

private theorem coeff_tubeBox_definable (T : Setting M) (e : VF M)
    (he : e.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' {x : Fin n → VF M | InBox e x}) := by
  let A : Set M := T.C.base
  have hi (i : Fin n) : A.Definable LRV {z : Fin n → M | iLe (iRv e.val) (iRv (z i))} :=
    rvCode_compare_definable
      (rv_scalarCode_definable (LRV.definableFun_const (Fin n) he))
      (rv_scalarCode_definable (Set.DefinableFun.proj LRV (i := i)))
  convert (SpecialTransformations.Section8.vfRawUniverse_definable A n).inter
    (Set.definable_iInter_of_finite hi) using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => (x i).property, Set.mem_iInter.mpr fun i =>
      (FourierSection4.Bdd.v_le_iff_iLe e (x i)).mp (hx i)⟩
  · rintro ⟨hv, hz⟩
    let x : Fin n → VF M := fun i => ⟨z i, hv i⟩
    exact ⟨x, fun i => (FourierSection4.Bdd.v_le_iff_iLe e (x i)).mpr (Set.mem_iInter.mp hz i), rfl⟩


private def coeff_tubeRawBall {α : Type} (z x : Fin n → (α → M) → M)
    (c : (α → M) → M) : Set (α → M) :=
  {w | ∀ i, ¬ iLe (iRv (iVFAdd (x i w) (iVFNeg (z i w)))) (iRv (c w))}

private theorem coeff_tubeRawBall_def {α : Type} (T : Setting M) (z x : Fin n → (α → M) → M)
    (c : (α → M) → M) (hz : ∀ i, (T.C.base : Set M).DefinableFun LRV (z i))
    (hx : ∀ i, (T.C.base : Set M).DefinableFun LRV (x i))
    (hc : (T.C.base : Set M).DefinableFun LRV c) :
    (T.C.base : Set M).Definable LRV (coeff_tubeRawBall z x c) := by
  have hd := Set.definable_iInter_of_finite (L := LRV) (A := (T.C.base : Set M)) (f := fun i : Fin n =>
    {w | iLe (iRv (iVFAdd (x i w) (iVFNeg (z i w)))) (iRv (c w))}ᶜ)
    (fun i => (rvCode_compare_definable
      (rv_scalarCode_definable (scalarSubCode_definable (hx i) (hz i)))
      (rv_scalarCode_definable hc)).compl)
  simpa only [coeff_tubeRawBall, Set.iInter_ofPred, Set.compl_ofPred] using hd

private theorem coeff_tubeRawBall_iff {α : Type} {z x : Fin n → (α → M) → M}
    {c : (α → M) → M} {w : α → M} {a y : X n} {b : VF M}
    (hz : ∀ i, z i w = (a i).val) (hx : ∀ i, x i w = (y i).val) (hc : c w = b.val) :
    w ∈ coeff_tubeRawBall z x c ↔ y ∈ ballV a b := by
  change (∀ i, ¬ iLe (iRv (iVFAdd (x i w) (iVFNeg (z i w)))) (iRv (c w))) ↔ _
  exact forall_congr' fun i => by
    rw [hz, hx, hc]
    exact (v_lt_iff_not_iLe (y i - a i) b).symm

/-- Raw codes for the retraction landing in a moving open polydisc. -/
private def coeff_tubeRawHit {α : Type} (z x : Fin n → α) (c : (α → M) → M) :
    Set (α → M) :=
  {w | ∃ y : Fin n → M,
    Sum.elim (w ∘ x) y ∈ vfCorrespondenceGraph R.W (fun p => {R.r p}) ∧
    Sum.elim w y ∈ coeff_tubeRawBall (fun i v => v (.inl (z i))) (fun i v => v (.inr i))
      (fun v => c (v ∘ Sum.inl))}

private theorem coeff_tubeRawHit_def {α : Type} [Finite α] (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (z x : Fin n → α)
    (c : (α → M) → M) (hc : (T.C.base : Set M).DefinableFun LRV c) :
    (T.C.base : Set M).Definable LRV (R.coeff_tubeRawHit z x c) := by
  have hg := (R.graph_def.mono hST).preimage_comp
    (Sum.elim (Sum.inl ∘ x) Sum.inr : Fin n ⊕ Fin n → α ⊕ Fin n)
  have hb := coeff_tubeRawBall_def T (fun i v => v (.inl (z i))) (fun i v => v (.inr i))
    (fun v => c (v ∘ Sum.inl)) (fun _ => Set.DefinableFun.proj LRV)
    (fun _ => Set.DefinableFun.proj LRV) (hc.comp (fun _ => Set.DefinableFun.proj LRV))
  have hd := (hg.inter hb).exists_of_finite
  convert hd using 1
  ext w
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  have h : Sum.elim w y ∘ Sum.elim (Sum.inl ∘ x) Sum.inr = Sum.elim (w ∘ x) y := by
    funext i
    cases i <;> rfl
  simp only [Set.mem_preimage, h]

private theorem coeff_tubeRawHit_iff {α : Type} {z x : Fin n → α} {c : (α → M) → M}
    {w : α → M} {a p : X n} {b : VF M}
    (hz : ∀ i, w (z i) = (a i).val) (hx : ∀ i, w (x i) = (p i).val) (hc : c w = b.val) :
    w ∈ R.coeff_tubeRawHit z x c ↔ p ∈ R.W ∧ R.r p ∈ ballV a b := by
  constructor
  · rintro ⟨y, ⟨q, hq, v, hv, he⟩, hb⟩
    have hqp : q = p := vfValues_injective (funext fun i =>
      (congrFun he (.inl i)).trans (hx i))
    subst q
    have hv' : v = R.r p := hv
    subst v
    have hc' : c (Sum.elim w y ∘ Sum.inl) = b.val := hc
    refine ⟨hq, (coeff_tubeRawBall_iff (w := Sum.elim w y) hz (fun i => ?_) hc').mp hb⟩
    exact (congrFun he (.inr i)).symm
  · rintro ⟨hp, hb⟩
    have hc' : c (Sum.elim w (vfValues (R.r p)) ∘ Sum.inl) = b.val := hc
    refine ⟨vfValues (R.r p), ⟨p, hp, R.r p, rfl, ?_⟩,
      (coeff_tubeRawBall_iff (w := Sum.elim w (vfValues (R.r p))) hz (fun _ => rfl) hc').mpr hb⟩
    funext i
    cases i with
    | inl i => exact (hx i).symm
    | inr i => rfl

/-- The incidence of a point in the ball about the first block of coordinates. -/
private def coeff_tubeJointA (c : VF M) : Set (X (n + n)) :=
  {p | p ∘ Fin.natAdd n ∈ ballV (p ∘ Fin.castAdd n) c}

/-- The incidence of the retraction in the ball about the first block of coordinates. -/
private def coeff_tubeJointH (c : VF M) : Set (X (n + n)) :=
  {p | p ∘ Fin.natAdd n ∈ R.W ∧ R.r (p ∘ Fin.natAdd n) ∈ ballV (p ∘ Fin.castAdd n) c}

private theorem coeff_tubeJointA_def (T : Setting M) (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' (coeff_tubeJointA c : Set (X (n + n)))) := by
  have hd := (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) (n + n)).inter
    (coeff_tubeRawBall_def T (fun i w => w (Fin.castAdd n i)) (fun i w => w (Fin.natAdd n i))
      (fun _ => c.val) (fun _ => Set.DefinableFun.proj LRV) (fun _ => Set.DefinableFun.proj LRV)
      (LRV.definableFun_const _ hc))
  convert hd using 1
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun i => (p i).property, (coeff_tubeRawBall_iff (fun _ => rfl) (fun _ => rfl) rfl).mpr hp⟩
  · rintro ⟨hw, hball⟩
    exact ⟨fun i => ⟨w i, hw i⟩, (coeff_tubeRawBall_iff (fun _ => rfl) (fun _ => rfl) rfl).mp hball, rfl⟩

private theorem coeff_tubeJointH_def (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' R.coeff_tubeJointH c) := by
  have hd := (SpecialTransformations.Section8.vfRawUniverse_definable (T.C.base : Set M) (n + n)).inter
    (R.coeff_tubeRawHit_def T hST (Fin.castAdd n) (Fin.natAdd n) (fun _ => c.val) (LRV.definableFun_const _ hc))
  convert hd using 1
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun i => (p i).property,
      (R.coeff_tubeRawHit_iff (z := Fin.castAdd n) (x := Fin.natAdd n) (w := vfValues p)
        (c := fun _ => c.val) (fun _ => rfl) (fun _ => rfl) rfl).mpr hp⟩
  · rintro ⟨hw, hball⟩
    refine ⟨fun i => ⟨w i, hw i⟩, ?_, rfl⟩
    exact (R.coeff_tubeRawHit_iff (z := Fin.castAdd n) (x := Fin.natAdd n) (w := w)
        (c := fun _ => c.val) (fun _ => rfl) (fun _ => rfl) rfl).mp hball

private def coeff_tubeJointPos (V : Set (X n)) (c : VF M) : Set (X (n + n)) :=
  (fun p => p ∘ Fin.castAdd n) ⁻¹' V ∩ (coeff_tubeJointA c \ R.coeff_tubeJointH c)

private def coeff_tubeJointNeg (V : Set (X n)) (c : VF M) : Set (X (n + n)) :=
  (fun p => p ∘ Fin.castAdd n) ⁻¹' V ∩ (R.coeff_tubeJointH c \ coeff_tubeJointA c)

omit [M ⊨ Axioms.ACVF] in
private theorem coeff_tubeAppend_left (z x : X n) :
    Fin.append z x ∘ Fin.castAdd n = z := funext (Fin.append_left z x)

omit [M ⊨ Axioms.ACVF] in
private theorem coeff_tubeAppend_right (z x : X n) :
    Fin.append z x ∘ Fin.natAdd n = x := funext (Fin.append_right z x)

private theorem coeff_tubeJointPos_append (V : Set (X n)) (c : VF M) (z x : X n) :
    Fin.append z x ∈ R.coeff_tubeJointPos V c ↔
      z ∈ V ∧ x ∈ ballV z c ∧ ¬ (x ∈ R.W ∧ R.r x ∈ ballV z c) := by
  simp only [coeff_tubeJointPos, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, coeff_tubeJointA, coeff_tubeJointH,
    coeff_tubeAppend_left, coeff_tubeAppend_right, Set.mem_ofPred_eq]

private theorem coeff_tubeJointNeg_append (V : Set (X n)) (c : VF M) (z x : X n) :
    Fin.append z x ∈ R.coeff_tubeJointNeg V c ↔
      z ∈ V ∧ (x ∈ R.W ∧ R.r x ∈ ballV z c) ∧ x ∉ ballV z c := by
  simp only [coeff_tubeJointNeg, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, coeff_tubeJointA, coeff_tubeJointH,
    coeff_tubeAppend_left, coeff_tubeAppend_right, Set.mem_ofPred_eq]

private theorem coeff_tubeJointCut_def (T : Setting M) {V : Set (X n)} {A : Set (X (n + n))}
    (hV : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (hA : (T.C.base : Set M).Definable LRV (vfValues '' A)) :
    (T.C.base : Set M).Definable LRV (vfValues '' ((fun p => p ∘ Fin.castAdd n) ⁻¹' V ∩ A)) := by
  convert (hV.preimage_comp (Fin.castAdd n)).inter hA using 1
  ext w
  constructor
  · rintro ⟨p, ⟨hp, hA'⟩, rfl⟩
    exact ⟨⟨p ∘ Fin.castAdd n, hp, rfl⟩, ⟨p, hA', rfl⟩⟩
  · rintro ⟨⟨z, hV', he⟩, ⟨p, hA', rfl⟩⟩
    have hp : z = p ∘ Fin.castAdd n := vfValues_injective he
    exact ⟨p, ⟨show p ∘ Fin.castAdd n ∈ V from hp ▸ hV', hA'⟩, rfl⟩

private theorem coeff_tubeJointPos_def (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (V : Set (X n)) (hV : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' R.coeff_tubeJointPos V c) :=
  coeff_tubeJointCut_def T hV
    (vf_sdiff_definable _ _ (coeff_tubeJointA_def T c hc) (R.coeff_tubeJointH_def T hST c hc))

private theorem coeff_tubeJointNeg_def (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (V : Set (X n)) (hV : (T.C.base : Set M).Definable LRV (vfValues '' V))
    (c : VF M) (hc : c.val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' R.coeff_tubeJointNeg V c) :=
  coeff_tubeJointCut_def T hV
    (vf_sdiff_definable _ _ (R.coeff_tubeJointH_def T hST c hc) (coeff_tubeJointA_def T c hc))

private theorem coeff_tubeContinuous_left :
    Continuous (fun p : X (n + n) => p ∘ Fin.castAdd n) :=
  continuous_pi fun i => continuous_apply (Fin.castAdd n i)

private theorem coeff_tubeContinuous_right :
    Continuous (fun p : X (n + n) => p ∘ Fin.natAdd n) :=
  continuous_pi fun i => continuous_apply (Fin.natAdd n i)

private theorem coeff_tubeBallZero_clopen (c : VF M) (hc : c ≠ 0) :
    IsClopen (ballV (0 : X n) c) :=
  ⟨isClosed_ballV _ c hc, by
    rw [ballV_eq _ hc]
    exact vfBall_isOpen modelValued_compatible _ _⟩

private theorem coeff_tubeJointA_clopen (c : VF M) (hc : c ≠ 0) :
    IsClopen (coeff_tubeJointA c : Set (X (n + n))) := by
  have hd : Continuous (fun p : X (n + n) => p ∘ Fin.natAdd n - p ∘ Fin.castAdd n) :=
    coeff_tubeContinuous_right.sub coeff_tubeContinuous_left
  convert (coeff_tubeBallZero_clopen (n := n) c hc).preimage hd using 1
  ext p
  change (∀ i, Valued.v ((p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i) < Valued.v c) ↔
    (∀ i, Valued.v (((p ∘ Fin.natAdd n) - (p ∘ Fin.castAdd n)) i - 0) < Valued.v c)
  have hi (i : Fin n) : (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i - (0 : VF M) =
      (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i := sub_zero _
  simp only [Pi.sub_apply, hi]

private theorem coeff_tubeJointH_clopen (c : VF M) (hc : c ≠ 0) : IsClopen (R.coeff_tubeJointH c) := by
  let D : Set (X (n + n)) := (fun p => p ∘ Fin.natAdd n) ⁻¹' R.W
  have hD : IsClopen D := R.clopen.preimage coeff_tubeContinuous_right
  have hr : ContinuousOn (fun p : X (n + n) => R.r (p ∘ Fin.natAdd n)) D :=
    R.cont.comp coeff_tubeContinuous_right.continuousOn (fun _ hp => hp)
  have hd : ContinuousOn (fun p : X (n + n) => R.r (p ∘ Fin.natAdd n) - p ∘ Fin.castAdd n) D :=
    hr.sub coeff_tubeContinuous_left.continuousOn
  convert hd.preimage_isClopen_of_isClopen hD (coeff_tubeBallZero_clopen c hc) using 1
  ext p
  change (_ ∧ ∀ i, Valued.v (R.r (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i) < Valued.v c) ↔
    (_ ∧ ∀ i, Valued.v ((R.r (p ∘ Fin.natAdd n) - p ∘ Fin.castAdd n) i - 0) < Valued.v c)
  have hi (i : Fin n) : R.r (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i - (0 : VF M) =
      R.r (p ∘ Fin.natAdd n) i - (p ∘ Fin.castAdd n) i := sub_zero _
  simp only [Pi.sub_apply, hi]
  rfl

private theorem coeff_tubeJointPos_clopen (V : Set (X n)) (hV : IsClopen V) (c : VF M) (hc : c ≠ 0) :
    IsClopen (R.coeff_tubeJointPos V c) :=
  (hV.preimage coeff_tubeContinuous_left).inter ((coeff_tubeJointA_clopen c hc).diff (R.coeff_tubeJointH_clopen c hc))

private theorem coeff_tubeJointNeg_clopen (V : Set (X n)) (hV : IsClopen V) (c : VF M) (hc : c ≠ 0) :
    IsClopen (R.coeff_tubeJointNeg V c) :=
  (hV.preimage coeff_tubeContinuous_left).inter ((R.coeff_tubeJointH_clopen c hc).diff (coeff_tubeJointA_clopen c hc))

private theorem coeff_tubeJoint_bounded (V : Set (X n))
    (hV : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (c : VF M) (hc : c ≠ 0) :
    ∃ γ : Gamma M, ∀ p ∈ R.coeff_tubeJointPos V c ∪ R.coeff_tubeJointNeg V c,
      ∀ i, γ.val ≤ vfValue (p i) := by
  obtain ⟨γ, hγ⟩ := hV
  let e := gPt γ
  let B := maxPt c e
  let E := maxPt B 1
  have he : e ≠ 0 := gPt_ne γ
  have hcB : Valued.v c ≤ Valued.v B := le_maxPt_left _ _
  have hBE : Valued.v B ≤ Valued.v E := le_maxPt_left _ _
  have hE : E ≠ 0 := (Valuation.pos_iff _).mp ((v_pos hc).trans_le (hcB.trans hBE))
  refine ⟨finiteValue E hE, fun p hp i => ?_⟩
  have hz : p ∘ Fin.castAdd n ∈ V := hp.elim (·.1) (·.1)
  have hzB : InBox B (p ∘ Fin.castAdd n) := fun j => by
    apply le_trans _ (le_maxPt_right c e)
    refine (vle_iff e (p (Fin.castAdd n j))).mp ?_
    change (finiteValue e he).val ≤ vfValue (p (Fin.castAdd n j))
    rw [finiteValue_gPt]
    exact hγ _ hz j
  have hxE : InBox E (p ∘ Fin.natAdd n) := by
    rcases hp with hp | hp
    · exact fun j => (inBox_of_ballV hzB hcB hp.2.1 j).trans hBE
    · exact R.hit_inBox (V := ballV (p ∘ Fin.castAdd n) c) hp.2.1
        (fun _ hy => inBox_of_ballV hzB hcB hy)
  rw [finiteValue_val, vle_iff]
  exact Fin.addCases (motive := fun j => Valued.v (p j) ≤ Valued.v E)
    (fun j => (hzB j).trans hBE) hxE i

private def coeff_jointPoly (G : Poly n) : Poly (n + n) :=
  MvPolynomial.rename (Fin.natAdd n) G

private theorem coeff_jointPoly_overBase (hG : OverBase S G) : OverBase S (coeff_jointPoly G) := by
  intro d
  by_cases hd : ∃ a, Finsupp.mapDomain (Fin.natAdd n) a = d
  · obtain ⟨a, rfl⟩ := hd
    rw [coeff_jointPoly, MvPolynomial.coeff_rename_mapDomain _ (Fin.natAdd_injective n n)]
    exact hG a
  · rw [coeff_jointPoly, MvPolynomial.coeff_rename_eq_zero _ _ _ (fun a ha => (hd ⟨a, ha⟩).elim)]
    exact S.zero_mem_base

private theorem coeff_jointPoly_eval (p : X (n + n)) :
    MvPolynomial.eval p (coeff_jointPoly G) = MvPolynomial.eval (p ∘ Fin.natAdd n) G :=
  MvPolynomial.eval_rename _ _ _

private theorem coeff_tubeJointPos_nonzero (V : Set (X n)) (c : VF M) :
    ∀ p ∈ R.coeff_tubeJointPos V c, MvPolynomial.eval p (coeff_jointPoly G) ≠ 0 := by
  intro p hp hzero
  rw [coeff_jointPoly_eval] at hzero
  obtain ⟨hw, hr⟩ := R.fixes _ hzero
  exact hp.2.2 ⟨hw, hr.symm ▸ hp.2.1⟩

private theorem coeff_tubeJointNeg_nonzero (V : Set (X n)) (c : VF M) :
    ∀ p ∈ R.coeff_tubeJointNeg V c, MvPolynomial.eval p (coeff_jointPoly G) ≠ 0 := by
  intro p hp hzero
  rw [coeff_jointPoly_eval] at hzero
  obtain ⟨_, hr⟩ := R.fixes _ hzero
  apply hp.2.2
  change p ∘ Fin.natAdd n ∈ ballV (p ∘ Fin.castAdd n) c
  rw [← hr]
  exact hp.2.1.2

/-- The signed moving incidence weighted by the polynomial in the second block. -/

private def coeff_jointIFn (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (V : Set (X n))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hV : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) : IFn T (n + n) :=
  absPolyIFn S T hST (coeff_jointPoly G) (fun d => coeff_jointPoly_overBase hG d) (R.coeff_tubeJointPos V c)
      (R.coeff_tubeJointPos_def T hST V hd c hcT) (R.coeff_tubeJointPos_clopen V hV c hc)
      ((R.coeff_tubeJoint_bounded V hb c hc).imp fun _ hγ x hx => hγ x (Or.inl hx))
      (R.coeff_tubeJointPos_nonzero V c) -
    absPolyIFn S T hST (coeff_jointPoly G) (fun d => coeff_jointPoly_overBase hG d) (R.coeff_tubeJointNeg V c)
      (R.coeff_tubeJointNeg_def T hST V hd c hcT) (R.coeff_tubeJointNeg_clopen V hV c hc)
      ((R.coeff_tubeJoint_bounded V hb c hc).imp fun _ hγ x hx => hγ x (Or.inr hx))
      (R.coeff_tubeJointNeg_nonzero V c)

private theorem coeff_valAt_jointIFn (hG : OverBase S G)
    (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (V : Set (X n))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' V)) (hV : IsClopen V)
    (hb : ∃ γ : Gamma M, ∀ x ∈ V, ∀ i, γ.val ≤ vfValue (x i))
    (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
    {U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (z x : X n) (hz : ∀ i, (z i).val ∈ (U.C.base : Set M))
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hTU (R.coeff_jointIFn hG T hST V hd hV hb c hc hcT))
      (Fin.append z x) (append_mem_base hz hx) =
      coeff_namedPolyWeight U (MvPolynomial.eval x G)
        (polyEval_mem_base U G (fun d => hTU (hST (hG d))) x hx) *
      ((if z ∈ V ∧ x ∈ ballV z c then 1 else 0) -
        (if z ∈ V ∧ x ∈ R.W ∧ R.r x ∈ ballV z c then 1 else 0)) := by
  unfold coeff_jointIFn
  rw [ifnBc_sub', coeff_valAt_renorm_sub,
    coeff_valAt_absPolyIFn_bc hST hTU (coeff_jointPoly G) (coeff_jointPoly_overBase hG) (R.coeff_tubeJointPos V c),
    coeff_valAt_absPolyIFn_bc hST hTU (coeff_jointPoly G) (coeff_jointPoly_overBase hG) (R.coeff_tubeJointNeg V c)]
  have he : MvPolynomial.eval (Fin.append z x) (coeff_jointPoly G) = MvPolynomial.eval x G := by
    rw [coeff_jointPoly_eval, coeff_tubeAppend_right]
  rw [coeff_namedPolyWeight_congr _ (polyEval_mem_base U G (fun d => hTU (hST (hG d))) x hx) he]
  rw [R.coeff_tubeJointPos_append, R.coeff_tubeJointNeg_append]
  by_cases hzV : z ∈ V <;> by_cases ha : x ∈ ballV z c <;>
    by_cases hh : x ∈ R.W ∧ R.r x ∈ ballV z c <;>
    simp [hzV, ha, hh]


private theorem coeff_fam_eq_joint_inner (R : PolyTube S G) (hG : OverBase S G)
    (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) :
    (R.pieces hG).toDist.fam c e hc he =
      innerIFn (sce S c e) n n (R.coeff_jointIFn hG (sce S c e)
        (base_subset_ext0 S (pt2 c e)) {z | InBox e z}
        (coeff_tubeBox_definable _ e (e_mem_sce S c e)) (coeff_tubeBox_clopen e he)
        (coeff_box_bounded_renorm e he) c hc (c_mem_sce S c e)) := by
  let B := sce S c e
  have hSB : (S.C.base : Set M) ⊆ B.C.base := base_subset_ext0 S (pt2 c e)
  have hcB : c.val ∈ (B.C.base : Set M) := c_mem_sce S c e
  have heB : e.val ∈ (B.C.base : Set M) := e_mem_sce S c e
  let J := R.coeff_jointIFn hG B hSB {z | InBox e z}
    (coeff_tubeBox_definable B e heB) (coeff_tubeBox_clopen e he) (coeff_box_bounded_renorm e he) c hc hcB
  change _ = innerIFn B n n J
  obtain ⟨F, hF⟩ := Submodule.Quotient.mk_surjective _ J
  refine ifn_ext_valAt fun z => ?_
  let T := ext0 B z
  have hBT : (B.C.base : Set M) ⊆ T.C.base := base_subset_ext0 B z
  have hz : ∀ i, (z i).val ∈ (T.C.base : Set M) := coord_mem_ext0 (S := B) z
  change valAt (ifnBc hBT ((R.pieces hG).toDist.fam c e hc he)) z hz =
    valAt (ifnBc hBT (innerIFn B n n J)) z hz
  rw [← hF, valAt_innerIFn hBT F z hz]
  have hident : ifnBc (reduce_extendVF_le B T z hBT hz) (fibreIFn F z) = fibreIFn F z :=
    ifnBc_refl _
  rw [hident]
  have hfibre (U : Setting M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
      valAt (ifnBc hTU (fibreIFn F z)) x hx =
        coeff_namedPolyWeight U (MvPolynomial.eval x G)
          (polyEval_mem_base U G (fun d => hTU (hBT (hSB (hG d)))) x hx) *
          ((if InBox e z ∧ x ∈ ballV z c then 1 else 0) -
            (if InBox e z ∧ x ∈ R.W ∧ R.r x ∈ ballV z c then 1 else 0)) := by
    rw [valAt_fibreIFn F z _ x hx, hF]
    exact R.coeff_valAt_jointIFn hG B hSB _ _ _ _ c hc hcB (hBT.trans hTU)
      z x (fun i => hTU (hz i)) hx
  by_cases hbox : InBox e z
  · have hv := R.val_pieces hG T (hSB.trans hBT) z hz c e hc he
      (hBT hcB) (hBT heB) hbox
    change valAt (ifnBc hBT ((R.pieces hG).toDist.fam c e hc he)) z hz = _ at hv
    rw [hv]
    apply congrArg (integralIFn T n)
    refine ifn_ext_valAt fun x => ?_
    let U := ext0 T x
    have hTU : (T.C.base : Set M) ⊆ U.C.base := base_subset_ext0 T x
    have hx : ∀ i, (x i).val ∈ (U.C.base : Set M) := coord_mem_ext0 (S := T) x
    rw [hfibre U hTU x hx, valAt, valueKCC_ifnBc, kccBc_comp, R.valueKCC_testIFn, map_mul]
    rw [coeff_bc_absPolyValue hTU G (fun d => hBT (hSB (hG d))) Set.univ x hx,
      ite_eq_left (Set.mem_univ x)]
    congr 1
    simp only [hbox, true_and]
    let phi := kccBc (reduce_extendVF_le T U x hTU hx)
    change phi ((if x ∈ ballV z c then 1 else 0) - (if x ∈ R.hit (ballV z c) then 1 else 0)) =
      (if x ∈ ballV z c then 1 else 0) - (if x ∈ R.W ∧ R.r x ∈ ballV z c then 1 else 0)
    have hmap (P : Prop) : phi (if P then 1 else 0) = if P then 1 else 0 := by
      split_ifs <;> simp only [map_zero, map_one]
    rw [phi.map_sub, hmap, hmap]
    congr 1
    exact if_congr (show x ∈ R.hit (ballV z c) ↔ x ∈ R.W ∧ R.r x ∈ ballV z c from Iff.rfl)
      rfl rfl
  · rw [valAt_ifnBc_of_zero hBT ((R.pieces hG).toDist.vanish c e hc he z hbox)]
    rw [← map_zero (integralIFn T n)]
    apply congrArg (integralIFn T n)
    refine ifn_ext_valAt fun x => ?_
    rw [valAt_zero_bc, hfibre _ _ _ _]
    simp only [hbox, false_and, ite_false, sub_self, mul_zero]


end PolyTube

open DiamondIntegral.Section6.DiamondProduct

private theorem coeff_tubeUniform_noLabels {T : Setting M} {D : Set (Fin j → VF M)}
    {ω : (Fin j → VF M) → Gamma M}
    (hω : (T.C.base : Set M).Definable LRV (vfGammaGraph D ω)) :
    (T.C.base : Set M).Definable LRV
      (mixedGammaGraph {q : Mixed M j 0 | q.1 ∈ D} (fun q => ω q.1)) := by
  have ht (q : Mixed M j 0) : mixedTuple q = vfValues q.1 := append_elim0 _ _
  convert hω using 1
  ext z
  change (_ ∧ ∃ q : Mixed M j 0, q.1 ∈ D ∧ mixedTuple q = z ∘ Sum.inl ∧ _) ↔ _
  constructor
  · rintro ⟨hz, q, hq, hqz, hpq⟩
    exact ⟨hz, q.1, hq, (ht q).symm.trans hqz, hpq⟩
  · rintro ⟨hz, x, hx, hxz, hpx⟩
    exact ⟨hz, (x, Fin.elim0), hx, (ht (x, Fin.elim0)).trans hxz, hpx⟩

private def coeff_tubeUniform_carrier (D : Set (Fin j → VF M))
    (hD : (S.C.base : Set M).Definable LRV (vfValues '' D)) :
    DefSet (rawMixedSpace (M := M) j 0) (S.C.base : Set M) :=
  ⟨{q | q.1 ∈ D}, Bounded.mixed_vf_definable hD⟩

private def coeff_tubeUniform_gObj (P : MvPolynomial (Fin j) (VF M)) (hP : OverBase S P)
    (D : Set (Fin j → VF M)) (hD : (S.C.base : Set M).Definable LRV (vfValues '' D))
    (hz : ∀ x ∈ D, MvPolynomial.eval x P ≠ 0) :
    Bounded.GObj (S.C.base : Set M) j :=
  ⟨0, coeff_tubeUniform_carrier D hD,
    gammaFormMap (coeff_tubeUniform_carrier D hD) (fun q => polyFiniteValue P q.1)
      (coeff_tubeUniform_noLabels (polyFiniteValue_graph_definable P hP hD hz))⟩


private theorem coeff_tubeUniform_overBase_rename {i j : ℕ} (σ : Fin i ↪ Fin j)
    {P : MvPolynomial (Fin i) (VF M)} (hP : OverBase S P) :
    OverBase S (MvPolynomial.rename σ P) := by
  intro d
  by_cases hd : d ∈ (MvPolynomial.rename σ P).support
  · rw [MvPolynomial.support_rename_of_injective σ.injective] at hd
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hd
    rw [MvPolynomial.coeff_rename_mapDomain σ σ.injective]
    exact hP e
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    exact S.zero_mem_base

private theorem coeff_tubeUniform_fibreDef {D : Set (Fin (l + k) → VF M)}
    (hD : (S.C.base : Set M).Definable LRV (vfValues '' D)) (a : Fin l → VF M) :
    (Bounded.adjoinPt (S.C.base : Set M) a).Definable LRV
      (vfValues '' {y : Fin k → VF M | Fin.append a y ∈ D}) := by
  let C := Bounded.fibreSet (coeff_tubeUniform_carrier D hD) a
  have h := properInvariant_fibre_definable C.carrier C.definable (Fin.elim0 : Fin 0 → RVInfinity M)
  have he : Set.range (rvValues (Fin.elim0 : Fin 0 → RVInfinity M)) = ∅ := Set.range_eq_empty _
  rw [he, Set.union_empty] at h
  exact h

/-- A polynomial form on a family of bounded clopen fibres avoiding its zeros. -/
private def coeff_tubeUniform_objFam {W : Set (Fin l → VF M)}
    (P : MvPolynomial (Fin (l + k)) (VF M)) (hP : OverBase S P)
    (Q : W → MvPolynomial (Fin k) (VF M))
    (hQ : ∀ a : W, OverBase (ext0 S a.val) (Q a))
    (hPQ : ∀ (a : W) y, MvPolynomial.eval (Fin.append a.val y) P =
      MvPolynomial.eval y (Q a))
    (D : Set (Fin (l + k) → VF M)) (hD : (S.C.base : Set M).Definable LRV (vfValues '' D))
    (hz : ∀ x ∈ D, MvPolynomial.eval x P ≠ 0)
    (hc : ∀ a ∈ W, IsClopen {y : Fin k → VF M | Fin.append a y ∈ D})
    (hb : ∀ a ∈ W, ∃ γ : Gamma M, ∀ y : Fin k → VF M,
      Fin.append a y ∈ D → ∀ i, γ.val ≤ vfValue (y i)) :
    ObjFam S W k := by
  let X := coeff_tubeUniform_gObj P hP D hD hz
  refine ⟨X, fun a => ?_⟩
  let T := ext0 S a.val
  let V : Set (Fin k → VF M) := {y | Fin.append a.val y ∈ D}
  have hdV := (coeff_tubeUniform_fibreDef hD a.val).mono (adjoinPt_subset_ext0 S a.val)
  have hzV (y : Fin k → VF M) (hy : y ∈ V) : MvPolynomial.eval y (Q a) ≠ 0 := by
    rw [← hPQ a y]
    exact hz _ hy
  obtain ⟨-, r, hr, hrT, hrv⟩ := poly_exists_uniform_radius T T
    Set.Subset.rfl (Q a) (hQ a) V hdV (hc a.val a.property) (hb a.val a.property) hzV
  let δ := finiteValue r hr
  have hδ : Bounded.GammaNamed (Bounded.adjoinPt (S.C.base : Set M) a.val) δ :=
    finiteValue_named r hr (ext0_definable S a.val r.val hrT)
  have hmem (x : Fin k → VF M) (t : Fin X.labels → RVInfinity M) :
      (x, t) ∈ (Bounded.fibreSet X.carrier a.val).carrier ↔ x ∈ V := Iff.rfl
  have hf (x : Fin k → VF M) (t : Fin X.labels → RVInfinity M)
      (hx : (x, t) ∈ (Bounded.fibreSet X.carrier a.val).carrier) :
      gammaMapValue (X.fibreForm a.val) ⟨(x, t), hx⟩ = polyFiniteValue (Q a) x := by
    change polyFiniteValue P (Fin.append a.val x) = _
    unfold polyFiniteValue
    rw [hPQ]
  refine ⟨⟨(Bounded.fibreSet X.carrier a.val).definable, ?_,
    ⟨1, fun _ _ i => i.elim0⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := hb a.val a.property
    exact ⟨γ, fun q hq => hγ q.1 hq⟩
  · intro t
    refine ⟨fun _ => δ, fun _ => hδ.mono Set.subset_union_left, fun x y hxy => ?_⟩
    exact (hmem x t).trans (Iff.trans
      ⟨fun hx => (hrv x hx y hxy.symm).1, fun hy => (hrv y hy x hxy).1⟩ (hmem y t).symm)
  · intro t
    refine ⟨fun _ => δ, fun _ => hδ.mono Set.subset_union_left, fun x y hx hy hxy => ?_⟩
    rw [hf x t hx, hf y t hy]
    simp only [polyFiniteValue, dite_eq_left (hzV x hx), dite_eq_left (hzV y hy)]
    exact Subtype.ext (hrv y hy x hxy).2
  · intro x
    change {t : Fin 0 → RVInfinity M | (x, t) ∈ _}.Finite
    exact Set.toFinite _

private def coeff_tubeUniform_assoc (n : ℕ) : Fin (1 + (n + n)) ≃ Fin ((1 + n) + n) :=
  finCongr (Nat.add_assoc 1 n n).symm

private def coeff_tubeUniform_point {n : ℕ} (q : Fin ((1 + n) + n) → VF M) :
    Fin (n + n) → VF M :=
  q ∘ coeff_tubeUniform_assoc n ∘ Fin.natAdd 1


private theorem coeff_tubeUniform_shuffle {j : ℕ} (x : Fin (1 + j) → VF M) :
    x ∘ shuffle 1 0 j 0 = x := by
  obtain ⟨a, b, rfl⟩ := exists_append x
  simpa only [append_elim0] using
    append_shuffle a b (Fin.elim0 : Fin 0 → VF M) (Fin.elim0 : Fin 0 → VF M)

omit [M ⊨ Axioms.ACVF] in
private theorem coeff_tubeUniform_liftEquiv {n : ℕ} (q : Fin ((1 + n) + n) → VF M) :
    q ∘ liftEquiv (coeff_tubeUniform_assoc n) 0 = q ∘ coeff_tubeUniform_assoc n := by
  apply congrArg (fun x : Fin (1 + (n + n)) ≃ Fin ((1 + n) + n) => q ∘ x)
  apply Equiv.ext
  intro i
  apply Fin.ext
  exact liftEquiv_finCongr_val _ i

private theorem coeff_tubeUniform_pintTerm {n : ℕ} {T : Setting M}
    (X : VFObject (M := M) (T.C.base : Set M) ((1 + n) + n)) :
    (⟨n, X⟩ : Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n)) =
      Bounded.HomRep.pint (n := 1 + n) (m := n) ⟨0, X⟩ := by
  change (⟨n, X⟩ : Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n)) =
    ⟨n, Bounded.permObj (finCongr (Nat.add_assoc (1 + n) n 0)) X⟩
  rw [Bounded.permObj_finCongr]

/-- Including the Ω-coordinate gives the representative used by the inner integral. -/
private theorem coeff_tubeUniform_productRep {n : ℕ} (T : Setting M)
    (P : MvPolynomial (Fin (n + n)) (VF M))
    (hP : ∀ d, (P.coeff d).val ∈ (T.C.base : Set M))
    (U : Set (Fin (n + n) → VF M))
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' U)) (hc : IsClopen U)
    (hb : ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i))
    (hz : ∀ x ∈ U, MvPolynomial.eval x P ≠ 0)
    (X : VFObject (M := M) (T.C.base : Set M) ((1 + n) + n))
    (hlabels : X.labels = 0)
    (hmem : ∀ q : Mixed M ((1 + n) + n) X.labels, q ∈ X.carrier.carrier ↔
      (q.1 ∘ coeff_tubeUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet ∧ coeff_tubeUniform_point q.1 ∈ U)
    (hform : ∀ (q : Mixed M ((1 + n) + n) X.labels) (hq : q ∈ X.carrier.carrier),
      gammaMapValue X.form ⟨q, hq⟩ = polyFiniteValue P (coeff_tubeUniform_point q.1)) :
    ∃ F : IRep T (n + n), (Submodule.Quotient.mk F : IFn T (n + n)) =
      absPolyIFn T T Set.Subset.rfl P hP U hd hc hb hz ∧
      (innerIRep T n n F).1 =
        (Quotient.mk _ (⟨[⟨n, X⟩], []⟩ : Bounded.Rep (M := M)
          (T.C.base : Set M) (1 + n)) : T.Fun (1 + n)) := by
  unfold absPolyIFn
  refine ⟨⟨_, firstInv_prodFun_mm _⟩, rfl, ?_⟩
  let A := Bounded.maxObj T.hc (T.C.base : Set M)
  change _ = _
  simp only [innerIRep, LinearMap.coe_mk, AddHom.coe_mk, innerFun, mmFun, indFun,
    prodFun]
  change (Quotient.mk _ (⟨[_], []⟩ : Bounded.Rep (M := M) (T.C.base : Set M)
    (1 + n)) : T.Fun (1 + n)) = _
  congr 2
  rw [coeff_tubeUniform_pintTerm (T := T) X]
  apply congrArg (fun u => [u])
  apply congrArg (Bounded.HomRep.pint (n := 1 + n) (m := n))
  apply congrArg (fun u : VFObject (M := M) (T.C.base : Set M) ((1 + n) + n) =>
    (⟨0, u⟩ : Bounded.HomRep (M := M) (T.C.base : Set M) ((1 + n) + n)))
  refine Bounded.obj_ext hlabels.symm (fun q => ?_) (fun q hp hp' => ?_)
  · refine Iff.trans ?_ (hmem _).symm
    change ((q.1 ∘ liftEquiv (coeff_tubeUniform_assoc n) 0) ∘ shuffle 1 0 (n + n) 0, _) ∈
        (mixedProductDomain A.carrier _).carrier ↔ _
    erw [coeff_tubeUniform_shuffle, coeff_tubeUniform_liftEquiv (n := n) q.1, mem_mixedProductDomain]
    rfl
  · change gammaMapValue (productForm T.hc A _) _ = _
    erw [productForm_value, hform]
    change 1 * polyFiniteValue P
      (((q.1 ∘ liftEquiv (coeff_tubeUniform_assoc n) 0) ∘ shuffle 1 0 (n + n) 0) ∘
        Fin.natAdd 1) = _
    erw [coeff_tubeUniform_shuffle, coeff_tubeUniform_liftEquiv (n := n) q.1, one_mul]
    rfl

/-- The global carrier with blocks for radii, the Ω-coordinate, centres and points. -/
private def coeff_tubeUniform_dom {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) :
    Set (Fin (l + ((1 + n) + n)) → VF M) :=
  {q | ∃ h : Bounded.paramPart q ∈ W,
    let x := q ∘ Fin.natAdd l
    (x ∘ coeff_tubeUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet ∧
      coeff_tubeUniform_point x ∈ U ⟨Bounded.paramPart q, h⟩}

private theorem coeff_tubeUniform_dom_append {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) (a : W) (x : Fin ((1 + n) + n) → VF M) :
    Fin.append a.val x ∈ coeff_tubeUniform_dom U ↔
      (x ∘ coeff_tubeUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet ∧
      coeff_tubeUniform_point x ∈ U a := by
  simp only [coeff_tubeUniform_dom, Set.mem_ofPred_eq, Bounded.paramPart_append]
  rw [show Fin.append a.val x ∘ Fin.natAdd l = x from funext (Fin.append_right a.val x)]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨a.property, h⟩⟩

private theorem coeff_tubeUniform_dom_clopen {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) (a : W) (hU : IsClopen (U a)) :
    IsClopen {x | Fin.append a.val x ∈ coeff_tubeUniform_dom U} := by
  have h₁ : IsClopen {x : VF M | Valued.v x < 1} := by
    have h := Valued.isClopen_ball (VF M) (Valued.v.restrict (1 : VF M))
    convert h using 1
    ext x
    change Valued.v x < 1 ↔ Valued.v.restrict x < Valued.v.restrict (1 : VF M)
    rw [Valuation.restrict_lt_iff, map_one]
  have hp : Continuous (coeff_tubeUniform_point (M := M) (n := n)) :=
    continuous_pi (fun _ => continuous_apply _)
  convert (h₁.preimage (continuous_apply (coeff_tubeUniform_assoc n (Fin.castAdd (n + n) 0)))).inter
    (hU.preimage hp) using 1
  ext x
  exact (coeff_tubeUniform_dom_append U a x).trans (and_congr (mem_mmSet_iff_v _) Iff.rfl)

private theorem coeff_tubeUniform_dom_bounded {n : ℕ} {W : Set (Fin l → VF M)}
    (U : W → Set (Fin (n + n) → VF M)) (a : W)
    (hU : ∃ γ : Gamma M, ∀ x ∈ U a, ∀ i, γ.val ≤ vfValue (x i)) :
    ∃ γ : Gamma M, ∀ x : Fin ((1 + n) + n) → VF M,
        Fin.append a.val x ∈ coeff_tubeUniform_dom U → ∀ i, γ.val ≤ vfValue (x i) := by
  obtain ⟨γ, hγ⟩ := hU
  refine ⟨min γ 1, fun x hx i => ?_⟩
  obtain ⟨h₁, h₂⟩ := (coeff_tubeUniform_dom_append U a x).mp hx
  let σ := coeff_tubeUniform_assoc n
  have hii : σ (σ.symm i) = i := σ.apply_symm_apply i
  rw [← hii]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (σ.symm i)
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (show (min γ 1).val ≤ (1 : Gamma M).val from min_le_right γ 1).trans
      (show (1 : Gamma M).val < _ from h₁).le
  · exact (show (min γ 1).val ≤ γ.val from min_le_left γ 1).trans (hγ _ h₂ j)


private theorem coeff_tubeUniform_signed {n : ℕ} {W : Set (Fin l → VF M)} {a : W}
    {T : Setting M} {X Y : ObjFam S W ((1 + n) + n)}
    (haT : ((ext0 S a.val).C.base : Set M) ⊆ T.C.base)
    (F H : IRep T n)
    (hF : F.1 = (Quotient.mk _ (⟨[⟨n, X.over a T haT⟩], []⟩ :
      Bounded.Rep (M := M) (T.C.base : Set M) (1 + n)) : T.Fun (1 + n)))
    (hH : H.1 = (Quotient.mk _ (⟨[⟨n, Y.over a T haT⟩], []⟩ :
      Bounded.Rep (M := M) (T.C.base : Set M) (1 + n)) : T.Fun (1 + n))) :
    (⟨[⟨n, X⟩], [⟨n, Y⟩]⟩ : RepFam S W n).Presents a T haT
      ((Submodule.Quotient.mk F : IFn T n) - Submodule.Quotient.mk H) := by
  have hrep : (F - H).1 = (Quotient.mk _ ((⟨[⟨n, X⟩], [⟨n, Y⟩]⟩ : RepFam S W n).repAt
      a T haT) : T.Fun (1 + n)) := by
    change F.1 - H.1 = _
    rw [hF, hH]
    rfl
  have hInv : FirstInv T mmSet
      (Quotient.mk _ ((⟨[⟨n, X⟩], [⟨n, Y⟩]⟩ : RepFam S W n).repAt a T haT)) :=
    hrep ▸ (F - H).2
  exact ⟨hInv, (congrArg Submodule.Quotient.mk (Subtype.ext hrep.symm)).trans
    (Submodule.Quotient.mk_sub _)⟩

/-- The setting generated by the parameter and radius tuples lies in their successive extension. -/
theorem coeff_ext0_le_sce (S : Setting M) (c : Fin k → VF M) (r e : VF M) :
    ((ext0 S (Fin.append c (pt2 r e))).C.base : Set M) ⊆
      (sce (ext0 S c) r e).C.base := by
  refine reduce_extendVF_le S _ _ ((base_subset_ext0 S c).trans
    (base_subset_ext0 (ext0 S c) (pt2 r e))) ?_
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact base_subset_ext0 (ext0 S c) (pt2 r e) (coord_mem_ext0 (S := S) c j)
  · rw [Fin.append_right]
    exact coord_mem_ext0 (S := ext0 S c) (pt2 r e) j

section JointFamily

private abbrev coeffPt (M : Type) [LRV.Structure M] (n : ℕ) := Fin n → VF M
local notation "Aux" n => (1 + n) + n
private abbrev coeffTotal (k n : ℕ) := (k + 2) + (Aux n)

private abbrev coeff_parameters (a : coeffPt M (k + 2)) : coeffPt M k := a ∘ Fin.castAdd 2

private abbrev coeff_radius (a : coeffPt M (k + 2)) : VF M := a (Fin.natAdd k 0)

private abbrev coeff_bound (a : coeffPt M (k + 2)) : VF M := a (Fin.natAdd k 1)

private abbrev coeff_centreIndex (k n : ℕ) : Fin n → Fin (coeffTotal k n) :=
  Fin.natAdd (k + 2) ∘ coeff_tubeUniform_assoc n ∘ Fin.natAdd 1 ∘ Fin.castAdd n

private abbrev coeff_pointIndex (k n : ℕ) : Fin n → Fin (coeffTotal k n) :=
  Fin.natAdd (k + 2) ∘ coeff_tubeUniform_assoc n ∘ Fin.natAdd 1 ∘ Fin.natAdd n

private abbrev coeff_parameterIndex (k n : ℕ) : Fin k → Fin (coeffTotal k n) :=
  Fin.castAdd (Aux n) ∘ Fin.castAdd 2

private def coeff_polyIndices (k n : ℕ) : Fin (k + n) ↪ Fin (coeffTotal k n) where
  toFun := Fin.append (coeff_parameterIndex k n) (coeff_pointIndex k n)
  inj' := by
    apply Fin.append_injective_iff.mpr
    refine ⟨(Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _), ?_, ?_⟩
    · exact (Fin.natAdd_injective _ _).comp ((coeff_tubeUniform_assoc n).injective.comp
        ((Fin.natAdd_injective _ _).comp (Fin.natAdd_injective _ _)))
    · intro i j h
      have hv := congrArg Fin.val h
      change i.val = (k + 2) + (coeff_tubeUniform_assoc n (Fin.natAdd 1 (Fin.natAdd n j))).val at hv
      omega

private def coeff_uniformPolynomial (P : MvPolynomial (Fin (k + n)) (VF M)) : MvPolynomial (Fin (coeffTotal k n)) (VF M) :=
  MvPolynomial.rename (coeff_polyIndices k n) P

private theorem coeff_uniformPolynomial_eval (P : MvPolynomial (Fin (k + n)) (VF M)) (a : coeffPt M (k + 2)) (q : coeffPt M (Aux n)) :
    MvPolynomial.eval (Fin.append a q) (coeff_uniformPolynomial P) =
      MvPolynomial.eval (Fin.append (coeff_parameters a)
        (coeff_tubeUniform_point q ∘ Fin.natAdd n)) P := by
  rw [coeff_uniformPolynomial, MvPolynomial.eval_rename]
  apply congrArg (fun v : coeffPt M (k + n) => MvPolynomial.eval v P)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change Fin.append a q
      (Fin.append (coeff_parameterIndex k n) (coeff_pointIndex k n) (Fin.castAdd n j)) = _
    rw [Fin.append_left, Fin.append_left]
    exact Fin.append_left a q (Fin.castAdd 2 j)
  · change Fin.append a q
      (Fin.append (coeff_parameterIndex k n) (coeff_pointIndex k n) (Fin.natAdd k j)) = _
    rw [Fin.append_right, Fin.append_right]
    exact Fin.append_right a q _

variable {G : (Fin k → VF M) → MvPolynomial (Fin n) (VF M)}
variable (R : ∀ c, PolyTube (ext0 S c) (G c))

private def coeff_sign (s : Bool) (a : coeffRadii M k) : Set (coeffPt M (n + n)) :=
  let A := R (coeff_parameters a.val)
  let V := {z | InBox (coeff_bound a.val) z}
  if s then A.coeff_tubeJointPos V (coeff_radius a.val)
  else A.coeff_tubeJointNeg V (coeff_radius a.val)

private theorem coeff_sign_def (s : Bool) (a : coeffRadii M k) (T : Setting M)
    (hST : ((ext0 S (coeff_parameters a.val)).C.base : Set M) ⊆ T.C.base)
    (hr : (coeff_radius a.val).val ∈ (T.C.base : Set M))
    (he : (coeff_bound a.val).val ∈ (T.C.base : Set M)) :
    (T.C.base : Set M).Definable LRV (vfValues '' coeff_sign R s a) := by
  have hbox := PolyTube.coeff_tubeBox_definable (n := n) T _ he
  cases s
  · exact (R _).coeff_tubeJointNeg_def T hST _ hbox _ hr
  · exact (R _).coeff_tubeJointPos_def T hST _ hbox _ hr

private theorem coeff_sign_clopen (s : Bool) (a : coeffRadii M k) :
    IsClopen (coeff_sign R s a) := by
  have hbox := PolyTube.coeff_tubeBox_clopen (n := n) (coeff_bound a.val) a.property.2
  cases s
  · exact (R _).coeff_tubeJointNeg_clopen _ hbox _ a.property.1
  · exact (R _).coeff_tubeJointPos_clopen _ hbox _ a.property.1

private theorem coeff_sign_bounded (s : Bool) (a : coeffRadii M k) :
    ∃ γ : Gamma M, ∀ x ∈ coeff_sign R s a, ∀ i, γ.val ≤ vfValue (x i) := by
  obtain ⟨γ, hγ⟩ := (R (coeff_parameters a.val)).coeff_tubeJoint_bounded
    {z | InBox (coeff_bound a.val) z} (coeff_box_bounded_renorm _ a.property.2)
    (coeff_radius a.val) a.property.1
  refine ⟨γ, fun x hx => hγ x ?_⟩
  cases s
  · exact Or.inr hx
  · exact Or.inl hx

private theorem coeff_sign_nonzero (s : Bool) (a : coeffRadii M k) :
    ∀ x ∈ coeff_sign R s a,
      MvPolynomial.eval x (PolyTube.coeff_jointPoly (G (coeff_parameters a.val))) ≠ 0 := by
  cases s
  · exact (R _).coeff_tubeJointNeg_nonzero _ _
  · exact (R _).coeff_tubeJointPos_nonzero _ _

private def coeff_objectFamily
    (hG : ∀ c, OverBase (ext0 S c) (G c)) (P : MvPolynomial (Fin (k + n)) (VF M)) (hP : OverBase S P)
    (hPG : ∀ c x, MvPolynomial.eval (Fin.append c x) P = MvPolynomial.eval x (G c))
    (s : Bool)
    (hD : (S.C.base : Set M).Definable LRV (vfValues '' coeff_tubeUniform_dom (coeff_sign R s))) :
    ObjFam S (coeffRadii M k) (Aux n) := by
  let Q (a : coeffRadii M k) : MvPolynomial (Fin (Aux n)) (VF M) :=
    MvPolynomial.rename (coeff_tubeUniform_assoc n ∘ Fin.natAdd 1)
      (PolyTube.coeff_jointPoly (G (coeff_parameters a.val)))
  have hQ (a : coeffRadii M k) : OverBase (ext0 S a.val) (Q a) := by
    have hle := ext0_left_le (S := S) (coeff_parameters a.val) (a.val ∘ Fin.natAdd k)
    rw [show Fin.append (coeff_parameters a.val) (a.val ∘ Fin.natAdd k) = a.val from
      Fin.append_castAdd_natAdd] at hle
    exact coeff_tubeUniform_overBase_rename
      ⟨_, (coeff_tubeUniform_assoc n).injective.comp (Fin.natAdd_injective _ _)⟩
      (PolyTube.coeff_jointPoly_overBase (fun d => hle (hG (coeff_parameters a.val) d)))
  refine coeff_tubeUniform_objFam (coeff_uniformPolynomial P)
    (coeff_tubeUniform_overBase_rename (coeff_polyIndices k n) hP)
    Q hQ (fun a y => ?_) (coeff_tubeUniform_dom (coeff_sign R s)) hD ?_
    (fun a ha => coeff_tubeUniform_dom_clopen _ ⟨a, ha⟩ (coeff_sign_clopen R s _))
    (fun a ha => coeff_tubeUniform_dom_bounded _ ⟨a, ha⟩ (coeff_sign_bounded R s _))
  · rw [coeff_uniformPolynomial_eval, hPG]
    dsimp only [Q]
    rw [MvPolynomial.eval_rename, PolyTube.coeff_jointPoly_eval]
    rfl
  · intro x hx
    let a : coeffRadii M k := ⟨Bounded.paramPart x, hx.choose⟩
    let y := x ∘ Fin.natAdd (k + 2)
    have hxy : Fin.append a.val y = x := Fin.append_castAdd_natAdd
    rw [← hxy, coeff_uniformPolynomial_eval, hPG, ← PolyTube.coeff_jointPoly_eval]
    exact coeff_sign_nonzero R s a _
      ((coeff_tubeUniform_dom_append (coeff_sign R s) a y).mp (hxy ▸ hx)).2

private theorem coeff_objectFamily_rep
    (hG : ∀ c, OverBase (ext0 S c) (G c)) (P : MvPolynomial (Fin (k + n)) (VF M)) (hP : OverBase S P)
    (hPG : ∀ c x, MvPolynomial.eval (Fin.append c x) P = MvPolynomial.eval x (G c))
    (s : Bool)
    (hD : (S.C.base : Set M).Definable LRV (vfValues '' coeff_tubeUniform_dom (coeff_sign R s)))
    (a : coeffRadii M k) (T : Setting M) (ha : ((ext0 S a.val).C.base : Set M) ⊆ T.C.base)
    (hST : ((ext0 S (coeff_parameters a.val)).C.base : Set M) ⊆ T.C.base)
    (hd : (T.C.base : Set M).Definable LRV (vfValues '' coeff_sign R s a)) :
    let X := (coeff_objectFamily R hG P hP hPG s hD).over a T ha
    let Q := PolyTube.coeff_jointPoly (G (coeff_parameters a.val))
    let hQ := PolyTube.coeff_jointPoly_overBase (hG (coeff_parameters a.val))
    ∃ F : IRep T n,
      (Submodule.Quotient.mk F : IFn T n) = innerIFn T n n
        (absPolyIFn (ext0 S (coeff_parameters a.val)) T hST Q hQ
          (coeff_sign R s a) hd (coeff_sign_clopen R s a)
          (coeff_sign_bounded R s a) (coeff_sign_nonzero R s a)) ∧
      F.1 = (Quotient.mk _ (⟨[⟨n, X⟩], []⟩ : Bounded.Rep (M := M)
        (T.C.base : Set M) (1 + n)) : T.Fun (1 + n)) := by
  let X := (coeff_objectFamily R hG P hP hPG s hD).over a T ha
  let Q := PolyTube.coeff_jointPoly (G (coeff_parameters a.val))
  let hQ := PolyTube.coeff_jointPoly_overBase (hG (coeff_parameters a.val))
  let U := coeff_sign R s a
  have hUcl := coeff_sign_clopen R s a
  have hUbd := coeff_sign_bounded R s a
  have hUne := coeff_sign_nonzero R s a
  obtain ⟨F, hv, hF⟩ := coeff_tubeUniform_productRep T Q
    (fun d => hST (hQ d)) U hd hUcl hUbd hUne X rfl
    (fun q => coeff_tubeUniform_dom_append _ a q.1) (fun q hq => by
      change polyFiniteValue (coeff_uniformPolynomial P) (Fin.append a.val q.1) =
        polyFiniteValue Q (coeff_tubeUniform_point q.1)
      simp only [polyFiniteValue, coeff_uniformPolynomial_eval, hPG, Q, PolyTube.coeff_jointPoly_eval])
  refine ⟨innerIRep T n n F, ?_, hF⟩
  change innerIFn T n n (Submodule.Quotient.mk F) = _
  rw [hv]
  apply congrArg (innerIFn T n n)
  refine ifn_ext fun x => ?_
  exact (valueKCC_absPolyIFn T T Set.Subset.rfl Q (fun d => hST (hQ d)) U
    hd hUcl hUbd hUne x).trans
    (valueKCC_absPolyIFn _ T hST Q hQ U hd hUcl hUbd hUne x).symm

private def coeff_jointRawHit (J : JointTube S G) {α : Type}
    (z : Fin n → α) (u : Fin (k + n) → α) (b : (α → M) → M) : Set (α → M) :=
  {w | ∃ y : Fin n → M,
    Sum.elim (w ∘ u) y ∈ vfCorrespondenceGraph J.W (fun p => {J.r p}) ∧
    Sum.elim w y ∈ PolyTube.coeff_tubeRawBall (fun i v => v (.inl (z i)))
      (fun i v => v (.inr i)) (fun v => b (v ∘ Sum.inl))}

private theorem coeff_jointRawHit_def (J : JointTube S G) {α : Type} [Finite α]
    (z : Fin n → α) (u : Fin (k + n) → α)
    (b : (α → M) → M) (hb : (S.C.base : Set M).DefinableFun LRV b) :
    (S.C.base : Set M).Definable LRV (coeff_jointRawHit J z u b) := by
  have hg := J.graph_def.preimage_comp
    (Sum.elim (Sum.inl ∘ u) Sum.inr : Fin (k + n) ⊕ Fin n → α ⊕ Fin n)
  have hball := PolyTube.coeff_tubeRawBall_def S
    (fun i v => v (.inl (z i))) (fun i v => v (.inr i))
    (fun v => b (v ∘ Sum.inl)) (fun _ => Set.DefinableFun.proj LRV)
    (fun _ => Set.DefinableFun.proj LRV) (hb.comp (fun _ => Set.DefinableFun.proj LRV))
  have hd := (hg.inter hball).exists_of_finite
  convert hd using 1
  ext w
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  have h : Sum.elim w y ∘ Sum.elim (Sum.inl ∘ u) Sum.inr = Sum.elim (w ∘ u) y := by
    funext i
    cases i <;> rfl
  simp only [Set.mem_preimage, h]

private theorem coeff_jointRawHit_iff (J : JointTube S G)
    {α : Type} {z : Fin n → α} {u : Fin (k + n) → α} {b : (α → M) → M}
    {w : α → M} {a : coeffPt M n} {p : coeffPt M (k + n)} {r : VF M}
    (hz : ∀ i, w (z i) = (a i).val) (hu : ∀ i, w (u i) = (p i).val) (hb : b w = r.val) :
    w ∈ coeff_jointRawHit J z u b ↔ p ∈ J.W ∧ J.r p ∈ ballV a r := by
  constructor
  · rintro ⟨y, ⟨q, hq, v, hv, he⟩, hball⟩
    have hqp : q = p := vfValues_injective (funext fun i =>
      (congrFun he (.inl i)).trans (hu i))
    subst q
    have hv' : v = J.r p := hv
    subst v
    have hb' : b (Sum.elim w y ∘ Sum.inl) = r.val := hb
    refine ⟨hq, (PolyTube.coeff_tubeRawBall_iff (w := Sum.elim w y) hz (fun i => ?_) hb').mp hball⟩
    exact (congrFun he (.inr i)).symm
  · rintro ⟨hp, hball⟩
    have hb' : b (Sum.elim w (vfValues (J.r p)) ∘ Sum.inl) = r.val := hb
    refine ⟨vfValues (J.r p), ⟨p, hp, J.r p, rfl, ?_⟩,
      (PolyTube.coeff_tubeRawBall_iff (w := Sum.elim w (vfValues (J.r p)))
        hz (fun _ => rfl) hb').mpr hball⟩
    funext i
    cases i with
    | inl i => exact (hu i).symm
    | inr i => rfl

private theorem coeff_dom_def (J : JointTube S G)
    (hW : ∀ c, (R c).W = coeffFibre J.W c)
    (hR : ∀ c x, (R c).r x = J.r (Fin.append c x)) (s : Bool) :
    (S.C.base : Set M).Definable LRV (vfValues '' coeff_tubeUniform_dom (coeff_sign R s)) := by
  let I := Fin (coeffTotal k n)
  let radii : Fin 2 → I := Fin.castAdd (Aux n) ∘ Fin.natAdd k
  let d : I := Fin.natAdd (k + 2) (coeff_tubeUniform_assoc n (Fin.castAdd (n + n) 0))
  let z := coeff_centreIndex k n
  let x := coeff_pointIndex k n
  let dom := SpecialTransformations.Section8.vfRawUniverse (M := M) (coeffTotal k n)
  let rad := (fun w : I → M => w ∘ radii) ⁻¹' (vfValues '' Radii M)
  let omega := {w : I → M | ¬ iLe (iRv (w d)) (iRv (1 : VF M).val)}
  let box := {w : I → M | ∀ i, iLe (iRv (w (radii 1))) (iRv (w (z i)))}
  let A := PolyTube.coeff_tubeRawBall (M := M) (fun i w => w (z i)) (fun i w => w (x i))
    (fun w => w (radii 0))
  let H := coeff_jointRawHit J z (coeff_polyIndices k n) (fun w => w (radii 0))
  have hd : (S.C.base : Set M).Definable LRV dom :=
    SpecialTransformations.Section8.vfRawUniverse_definable _ _
  have hr : (S.C.base : Set M).Definable LRV rad := (radii_definable S).preimage_comp radii
  have ho : (S.C.base : Set M).Definable LRV omega :=
    (rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV))
      (rv_scalarCode_definable (LRV.definableFun_const _ S.one_mem_base))).compl
  have hb : (S.C.base : Set M).Definable LRV box := by
    have hh := Set.definable_iInter_of_finite (L := LRV) (A := (S.C.base : Set M))
      (f := fun i : Fin n => {w : I → M | iLe (iRv (w (radii 1))) (iRv (w (z i)))})
      (fun i => rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV))
        (rv_scalarCode_definable (Set.DefinableFun.proj LRV)))
    simpa only [box, Set.iInter_ofPred] using hh
  have hA : (S.C.base : Set M).Definable LRV A := PolyTube.coeff_tubeRawBall_def S _ _ _
    (fun _ => Set.DefinableFun.proj LRV) (fun _ => Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV)
  have hH : (S.C.base : Set M).Definable LRV H :=
    coeff_jointRawHit_def J _ _ _ (Set.DefinableFun.proj LRV)
  have hh (q : I → VF M) :
      q ∈ coeff_tubeUniform_dom (coeff_sign R s) ↔ vfValues q ∈ rad ∩ omega ∩ box ∩
        (if s then A \ H else H \ A) := by
    let a := Bounded.paramPart q
    let p := q ∘ Fin.natAdd (k + 2)
    have ha : vfValues q ∈ rad ↔ a ∈ coeffRadii M k := by
      change vfValues q ∈ rad ↔ (q ∘ radii) ∈ Radii M
      constructor
      · rintro ⟨b, hb, he⟩
        have hab : b = q ∘ radii := vfValues_injective he
        exact hab ▸ hb
      · intro hq
        exact ⟨q ∘ radii, hq, rfl⟩
    have hω : vfValues q ∈ omega ↔
        (p ∘ coeff_tubeUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet := by
      rw [mem_mmSet_iff_v, ← map_one (Valued.v (R := VF M))]
      exact (v_lt_iff_not_iLe _ _).symm
    have hbox : vfValues q ∈ box ↔ InBox (coeff_bound a) (coeff_tubeUniform_point p ∘ Fin.castAdd n) :=
      forall_congr' fun _ => (v_le_iff_iLe _ _).symm
    have hab : vfValues q ∈ A ↔ coeff_tubeUniform_point p ∈ PolyTube.coeff_tubeJointA (coeff_radius a) :=
      PolyTube.coeff_tubeRawBall_iff (fun _ => rfl) (fun _ => rfl) rfl
    have hhit : vfValues q ∈ H ↔
        coeff_tubeUniform_point p ∈ (R (coeff_parameters a)).coeff_tubeJointH (coeff_radius a) := by
      let y := coeff_tubeUniform_point p ∘ Fin.natAdd n
      have hu (i : Fin (k + n)) :
          vfValues q (coeff_polyIndices k n i) = (Fin.append (coeff_parameters a) y i).val := by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [coeff_polyIndices, Function.Embedding.coeFn_mk, Fin.append_left]
          rfl
        · simp only [coeff_polyIndices, Function.Embedding.coeFn_mk, Fin.append_right]
          rfl
      exact (coeff_jointRawHit_iff J (w := vfValues q) (z := z) (u := coeff_polyIndices k n)
        (b := fun w => w (radii 0)) (fun _ => rfl) hu rfl).trans (by
          change (_ ∧ _) ↔ y ∈ (R (coeff_parameters a)).W ∧
            (R (coeff_parameters a)).r y ∈ ballV (coeff_tubeUniform_point p ∘ Fin.castAdd n)
              (coeff_radius a)
          rw [hW, hR]
          rfl)
    let Q := coeff_tubeUniform_point p ∈ PolyTube.coeff_tubeJointA (coeff_radius a)
    let K := coeff_tubeUniform_point p ∈ (R (coeff_parameters a)).coeff_tubeJointH (coeff_radius a)
    let B := InBox (coeff_bound a) (coeff_tubeUniform_point p ∘ Fin.castAdd n)
    let O := (p ∘ coeff_tubeUniform_assoc n ∘ Fin.castAdd (n + n)) 0 ∈ mmSet
    let C := a ∈ coeffRadii M k
    have hD : q ∈ coeff_tubeUniform_dom (coeff_sign R s) ↔
        ∃ _ : C, O ∧ B ∧ (if s then Q ∧ ¬ K else K ∧ ¬ Q) := by
      cases s <;> rfl
    rw [hD]
    simp only [Set.mem_inter_iff, ha, hω, hbox]
    change (∃ _ : C, O ∧ B ∧ (if s then Q ∧ ¬ K else K ∧ ¬ Q)) ↔
      ((C ∧ O) ∧ B) ∧ vfValues q ∈ (if s then A \ H else H \ A)
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_sdiff, hab, hhit] <;>
      change (∃ _ : C, O ∧ B ∧ _) ↔ ((C ∧ O) ∧ B) ∧ _ <;> tauto
  have hgeom : (S.C.base : Set M).Definable LRV
      (dom ∩ (rad ∩ omega ∩ box ∩ (if s then A \ H else H \ A))) :=
    hd.inter (((hr.inter ho).inter hb).inter (by cases s; exact hH.inter hA.compl; exact hA.inter hH.compl))
  convert hgeom using 1
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨fun i => (q i).property, (hh q).mp hq⟩
  · rintro ⟨hw, hq⟩
    let q : I → VF M := fun i => ⟨w i, hw i⟩
    exact ⟨q, (hh q).mpr hq, rfl⟩

/-- A single definable family presents all renormalized slices of the fibres of a joint tube. -/
theorem JointTube.jointSlices_of_fibres (J : JointTube S G)
    (hW : ∀ c, (R c).W = coeffFibre J.W c)
    (hR : ∀ c x, (R c).r x = J.r (Fin.append c x))
    (hG : ∀ c, OverBase (ext0 S c) (G c))
    (P : MvPolynomial (Fin (k + n)) (VF M)) (hP : OverBase S P)
    (hPG : ∀ c x, MvPolynomial.eval (Fin.append c x) P = MvPolynomial.eval x (G c)) :
    JointSlices S (fun c => ((R c).pieces (hG c)).toDist) := by
  let X (s : Bool) := coeff_objectFamily R hG P hP hPG s (coeff_dom_def R J hW hR s)
  let F : RepFam S (coeffRadii M k) n := ⟨[⟨n, X true⟩], [⟨n, X false⟩]⟩
  have present (a : coeffRadii M k) (c : coeffPt M k) (r e : VF M)
      (ec : coeff_parameters a.val = c) (er : coeff_radius a.val = r)
      (ee : coeff_bound a.val = e) (hr : r ≠ 0) (he : e ≠ 0)
      (ha : ((ext0 S a.val).C.base : Set M) ⊆ (sce (ext0 S c) r e).C.base) :
      F.Presents a (sce (ext0 S c) r e) ha (((R c).pieces (hG c)).toDist.fam r e hr he) := by
    subst c
    subst r
    subst e
    let c := coeff_parameters a.val
    let r := coeff_radius a.val
    let e := coeff_bound a.val
    let T := sce (ext0 S c) r e
    have hST := base_subset_ext0 (ext0 S c) (pt2 r e)
    have spec (s : Bool) := coeff_objectFamily_rep R hG P hP hPG s
      (coeff_dom_def R J hW hR s) a T ha hST
      (coeff_sign_def R s a T hST (c_mem_sce (ext0 S c) r e) (e_mem_sce (ext0 S c) r e))
    obtain ⟨A, hA, hAX⟩ := spec true
    obtain ⟨B, hB, hBY⟩ := spec false
    have h := coeff_tubeUniform_signed (a := a) (T := T) (X := X true) (Y := X false)
      ha A B hAX hBY
    rw [hA, hB, ← map_sub] at h
    exact ((R c).coeff_fam_eq_joint_inner (hG c) r e hr he).symm ▸ h
  refine ⟨F, fun c r e hr he => ?_⟩
  let a := coeffRadiiPt c r e hr he
  have ha := coeff_ext0_le_sce S c r e
  exact ⟨ha, present a c r e (funext (Fin.append_left c (pt2 r e)))
    (Fin.append_right c (pt2 r e) 0) (Fin.append_right c (pt2 r e) 1) hr he ha⟩

/-- A single definable family presents all slices of the renormalized distributions of a joint tube. -/
theorem JointTube.jointSlices (J : JointTube S G) (hG : ∀ c, OverBase (ext0 S c) (G c))
    (P : MvPolynomial (Fin (k + n)) (VF M)) (hP : OverBase S P)
    (hPG : ∀ c x, MvPolynomial.eval (Fin.append c x) P = MvPolynomial.eval x (G c)) :
    JointSlices S (J.dist hG) :=
  J.jointSlices_of_fibres J.fibre (fun _ => rfl) (fun _ _ => rfl) hG P hP hPG

end JointFamily

/-- The parameter variables supply the coefficients of the indicated monomials. -/
private def coeff_templatePolynomial (m : Fin k → (Fin n →₀ ℕ)) (σ : Fin k → Fin l) :
    MvPolynomial (Fin (l + n)) (VF M) :=
  ∑ i, MvPolynomial.X (Fin.castAdd n (σ i)) *
    MvPolynomial.rename (Fin.natAdd l) (MvPolynomial.monomial (m i) 1)

private theorem coeff_templatePolynomial_over (S : Setting M) (m : Fin k → (Fin n →₀ ℕ))
    (σ : Fin k → Fin l) : OverBase S (coeff_templatePolynomial m σ) := by
  intro d
  change (coeff_templatePolynomial m σ).coeff d ∈ S.fieldBase.field
  rw [coeff_templatePolynomial, MvPolynomial.coeff_sum]
  apply Subfield.sum_mem
  intro i _
  rw [MvPolynomial.X, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.coeff_monomial]
  split
  · exact S.fieldBase.field.mul_mem S.fieldBase.field.one_mem S.fieldBase.field.one_mem
  · exact S.fieldBase.field.zero_mem

private theorem coeff_templatePolynomial_eval (m : Fin k → (Fin n →₀ ℕ)) (σ : Fin k → Fin l)
    (p : Fin l → VF M) (x : Fin n → VF M) :
    MvPolynomial.eval (Fin.append p x) (coeff_templatePolynomial m σ) =
      MvPolynomial.eval x (coeffPoly m (p ∘ σ)) := by
  have h : Fin.append p x ∘ Fin.natAdd l = x := funext (Fin.append_right p x)
  simp only [coeff_templatePolynomial, coeffPoly, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_X, Fin.append_left, MvPolynomial.eval_rename, h, MvPolynomial.eval_monomial,
    Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t : VF M => p (σ i) * t) (one_mul _)

/-- The selected coefficients are named over the setting generated by the parameter tuple. -/
theorem coeff_reindex_over (S : Setting M) (m : Fin k → (Fin n →₀ ℕ))
    (σ : Fin k → Fin l) (p : Fin l → VF M) : OverBase (ext0 S p) (coeffPoly m (p ∘ σ)) := by
  intro d
  change (coeffPoly m (p ∘ σ)).coeff d ∈ (ext0 S p).fieldBase.field
  rw [coeffPoly, MvPolynomial.coeff_sum]
  apply Subfield.sum_mem
  intro i _
  rw [MvPolynomial.coeff_monomial]
  split
  · exact coord_mem_ext0 (S := S) p (σ i)
  · exact (ext0 S p).fieldBase.field.zero_mem

/-- One definable family presents the renormalized slices on a fixed monomial template. -/
theorem JointTube.jointSlices_coeff {m : Fin k → (Fin n →₀ ℕ)}
    (J : JointTube S (coeffPoly m)) : JointSlices S (J.dist (coeffPoly_over S m)) :=
  J.jointSlices (coeff_reindex_over S m id) (coeff_templatePolynomial m id)
    (coeff_templatePolynomial_over S m id)
    (by simpa only [Function.comp_id] using coeff_templatePolynomial_eval (M := M) m id)

/-- One definable family presents the renormalized slices with coefficients selected by a coordinate map. -/
theorem JointTube.jointSlices_coeff_reindex {m : Fin k → (Fin n →₀ ℕ)}
    (σ : Fin k → Fin l) (J : JointTube S (fun p => coeffPoly m (p ∘ σ))) :
    JointSlices S (J.dist (coeff_reindex_over S m σ)) :=
  J.jointSlices (coeff_reindex_over S m σ) (coeff_templatePolynomial m σ)
    (coeff_templatePolynomial_over S m σ) (coeff_templatePolynomial_eval m σ)

private abbrev coeff_Base (S : Setting M) : Set M := S.C.base

private def coeff_extendObjFam {S T : Setting M} {l j : ℕ}
    {W : Set (Fin l → VF M)} (hST : coeff_Base S ⊆ coeff_Base T)
    (F : ObjFam S W j) : ObjFam T W j where
  X := ⟨F.X.labels, extendDefSetBase hST F.X.carrier, extendMapBase hST F.X.form⟩
  ok a := by
    have h := Bounded.adjoinPt_mono hST a.val
    have hF := F.ok a
    refine ⟨hF.proper.base_mono h, fun t => ?_, hF.finiteRV⟩
    obtain ⟨α, hα, hcov⟩ := hF.formCovariant t
    exact ⟨α, fun i => (hα i).mono (Set.union_subset_union h Set.Subset.rfl), hcov⟩

private def coeff_extendRepFam {S T : Setting M} {l n : ℕ}
    {W : Set (Fin l → VF M)} (hST : coeff_Base S ⊆ coeff_Base T)
    (R : RepFam S W n) : RepFam T W n :=
  let extendTerm (F : Σ j : ℕ, ObjFam S W ((1 + n) + j)) :
      Σ j : ℕ, ObjFam T W ((1 + n) + j) := ⟨F.1, coeff_extendObjFam hST F.2⟩
  ⟨R.pos.map extendTerm, R.neg.map extendTerm⟩

private def coeff_freezeMap (c : Fin k → VF M) :
    Bounded.PullMap (coeff_Base (ext0 S c)) 2 (k + 2) where
  θ := Fin.append c
  codes := Fin.append (vfValues c)
  codes_def i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, vfValues, coeff_Base] using
        (LRV.definableFun_const (Fin 2) (coord_mem_ext0 (S := S) c j))
    · simpa only [Fin.append_right] using
        (Set.DefinableFun.proj LRV (A := coeff_Base (ext0 S c)) (i := j))
  codes_eq a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [vfValues]

/-- Fixing the parameter tuple in a joint presentation gives a uniform presentation at that tuple. -/
theorem JointSlices.uniform {D : ∀ c : Fin k → VF M, Dist (ext0 S c) n}
    (h : JointSlices S D) (c : Fin k → VF M) : (D c).Uniform := by
  obtain ⟨R, hR⟩ := h
  let hST := base_subset_ext0 S c
  let φ := coeff_freezeMap (S := S) c
  have hW (a : Radii M) : φ.θ a.val ∈ coeffRadii M k := by
    change Fin.append c a.val (Fin.natAdd k 0) ≠ 0 ∧
      Fin.append c a.val (Fin.natAdd k 1) ≠ 0
    rw [Fin.append_right, Fin.append_right]
    exact a.property
  let R' := coeff_extendRepFam hST R
  refine ⟨R'.pullback φ hW, fun r e hr he => ?_⟩
  obtain ⟨hU, hP⟩ := hR c r e hr he
  let a : Radii M := ⟨pt2 r e, hr, he⟩
  let b := coeffRadiiPt c r e hr he
  let U := sce (ext0 S c) r e
  change (R'.pullback φ hW).Presents a U Set.Subset.rfl ((D c).fam r e hr he)
  apply RepFam.pullback_presents
  change R'.Presents b U (pullback_base_le φ a.val) ((D c).fam r e hr he)
  have hRep : R'.repAt b U (pullback_base_le φ a.val) = R.repAt b U hU := by
    simp only [R', coeff_extendRepFam, RepFam.repAt, List.map_map]
    rfl
  simpa only [RepFam.Presents, hRep] using hP

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.coeff_ext0_le_sce
#print axioms FourierSection5.Bdd.coeff_reindex_over
#print axioms FourierSection5.Bdd.JointTube.jointSlices_of_fibres
#print axioms FourierSection5.Bdd.JointTube.jointSlices
#print axioms FourierSection5.Bdd.JointTube.jointSlices_coeff
#print axioms FourierSection5.Bdd.JointTube.jointSlices_coeff_reindex
#print axioms FourierSection5.Bdd.JointSlices.uniform
