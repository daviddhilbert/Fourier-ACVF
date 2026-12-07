import FourierSection5.QuestionCUniform
import FourierSection2.BoundedSettingFieldBase
import Section3.QuantifierFree
import Section8.RVLocalConstancy
import «section 7».Lemma714PromoteMoves
import «section 7».LiftProducts
import «section 7».Theorem726
import IntegrationSection6.GammaWitnessUniformity
import FourierSection2.BoundedIntegralRV

/-! Polynomial RV control of mixed definable families and finite chart covers. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Milestone0.Transfer

-- The mixed normal-form proof from DiamondIntegral's TruncNormalForm is used here
-- because the pinned Section 8 library is unavailable as a compiled import.
namespace FourierSection5.Bdd.U1NormalForm

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {α : Type} {N : ℕ} (sα : α → SortTag) (sn : Fin N → SortTag)
variable (v : α → M) (R : Subring (VFType (M := M)))

/-- The field-sort point of a raw tuple, with `0` at the slots that are not in the field sort. -/
def vfPoint (xs : Fin N → M) : Fin N → VFType (M := M) :=
  fun i => if h : sortEval .vf (xs i) then ⟨xs i, h⟩ else 0

/-- The value of a polynomial over `R` at a raw tuple. -/
def polyValue (P : MvPolynomial (Fin N) R) (xs : Fin N → M) : VFType (M := M) :=
  MvPolynomial.eval₂ R.subtype (vfPoint xs) P

/-- Two raw tuples agree on the RV slots and on the `rv` of the polynomials of `F`. -/
def Agree (F : Finset (MvPolynomial (Fin N) R)) (xs xs' : Fin N → M) : Prop :=
  (∀ i, sn i = .rv → xs i = xs' i) ∧ ∀ P ∈ F, iRv (polyValue R P xs).val = iRv (polyValue R P xs').val

variable {sn R} in
theorem Agree.mono {F G : Finset (MvPolynomial (Fin N) R)} (h : F ⊆ G) {xs xs' : Fin N → M}
    (hA : Agree sn R G xs xs') : Agree sn R F xs xs' :=
  ⟨hA.1, fun P hP => hA.2 P (h hP)⟩

theorem eta0 {X : Type} (f : Fin 0 → X) : f = ![] := funext fun i => i.elim0
theorem eta1 {X : Type} (f : Fin 1 → X) : f = ![f 0] := by funext i; fin_cases i; rfl
theorem eta2 {X : Type} (f : Fin 2 → X) : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl

/-- A field-sort term is a polynomial over `R` in the field-sort variables. -/
theorem vf_term (hv : ∀ a, sortEval (sα a) (v a))
    (hR : ∀ a, sα a = .vf → ∀ h : sortEval .vf (v a), (⟨v a, h⟩ : VFType (M := M)) ∈ R)
    (t : LRV.Term (α ⊕ Fin N)) (ht : TmSort sα sn t = some .vf) :
    ∃ P : MvPolynomial (Fin N) R, ∀ xs : Fin N → M, (∀ i, sortEval (sn i) (xs i)) →
      t.realize (Sum.elim v xs) = (polyValue R P xs).val := by
  induction t with
  | var a =>
    cases a with
    | inl a =>
      have ha : sα a = .vf := Option.some.inj ht
      have hva : sortEval .vf (v a) := ha ▸ hv a
      refine ⟨MvPolynomial.C ⟨⟨v a, hva⟩, hR a ha hva⟩, fun xs _ => ?_⟩
      rw [polyValue, MvPolynomial.eval₂_C]
      rfl
    | inr i =>
      have hi : sn i = .vf := Option.some.inj ht
      refine ⟨MvPolynomial.X i, fun xs hx => ?_⟩
      have hxi : sortEval .vf (xs i) := hi ▸ hx i
      rw [polyValue, MvPolynomial.eval₂_X, vfPoint]
      simp only [hxi, ↓reduceDIte]
      rfl
  | func f ts ih =>
    obtain ⟨hargs, hres⟩ := (tmSort_func_iff sα sn f ts).mp ht
    cases f with
    | vfZero =>
      refine ⟨0, fun xs _ => ?_⟩
      rw [polyValue, MvPolynomial.eval₂_zero]
      change Structure.funMap (L := LRV) Fn.vfZero (fun i => (ts i).realize (Sum.elim v xs)) = _
      rw [eta0 (fun i => (ts i).realize (Sum.elim v xs))]
      rfl
    | vfOne =>
      refine ⟨1, fun xs _ => ?_⟩
      rw [polyValue, MvPolynomial.eval₂_one]
      change Structure.funMap (L := LRV) Fn.vfOne (fun i => (ts i).realize (Sum.elim v xs)) = _
      rw [eta0 (fun i => (ts i).realize (Sum.elim v xs))]
      rfl
    | vfAdd =>
      obtain ⟨P0, h0⟩ := ih 0 (hargs 0)
      obtain ⟨P1, h1⟩ := ih 1 (hargs 1)
      refine ⟨P0 + P1, fun xs hx => ?_⟩
      rw [polyValue, MvPolynomial.eval₂_add]
      change Structure.funMap (L := LRV) Fn.vfAdd (fun i => (ts i).realize (Sum.elim v xs)) = _
      rw [eta2 (fun i => (ts i).realize (Sum.elim v xs)), h0 xs hx, h1 xs hx]
      rfl
    | vfNeg =>
      obtain ⟨P0, h0⟩ := ih 0 (hargs 0)
      refine ⟨-P0, fun xs hx => ?_⟩
      rw [polyValue, MvPolynomial.eval₂_neg]
      change Structure.funMap (L := LRV) Fn.vfNeg (fun i => (ts i).realize (Sum.elim v xs)) = _
      rw [eta1 (fun i => (ts i).realize (Sum.elim v xs)), h0 xs hx]
      rfl
    | vfMul =>
      obtain ⟨P0, h0⟩ := ih 0 (hargs 0)
      obtain ⟨P1, h1⟩ := ih 1 (hargs 1)
      refine ⟨P0 * P1, fun xs hx => ?_⟩
      rw [polyValue, MvPolynomial.eval₂_mul]
      change Structure.funMap (L := LRV) Fn.vfMul (fun i => (ts i).realize (Sum.elim v xs)) = _
      rw [eta2 (fun i => (ts i).realize (Sum.elim v xs)), h0 xs hx, h1 xs hx]
      rfl
    | rvOne => exact absurd hres (by decide)
    | rvZero => exact absurd hres (by decide)
    | rvMul => exact absurd hres (by decide)
    | rvInv => exact absurd hres (by decide)
    | kAdd => exact absurd hres (by decide)
    | kNeg => exact absurd hres (by decide)
    | rvMap => exact absurd hres (by decide)

/-- The value of an RV term depends only on the RV slots and on the `rv` of finitely many
polynomials. -/
theorem rv_term (hv : ∀ a, sortEval (sα a) (v a))
    (hR : ∀ a, sα a = .vf → ∀ h : sortEval .vf (v a), (⟨v a, h⟩ : VFType (M := M)) ∈ R)
    (t : LRV.Term (α ⊕ Fin N)) (ht : TmSort sα sn t = some .rv) :
    ∃ F : Finset (MvPolynomial (Fin N) R), ∀ xs xs' : Fin N → M,
      (∀ i, sortEval (sn i) (xs i)) → (∀ i, sortEval (sn i) (xs' i)) → Agree sn R F xs xs' →
        t.realize (Sum.elim v xs) = t.realize (Sum.elim v xs') := by
  induction t with
  | var a =>
    cases a with
    | inl a => exact ⟨∅, fun _ _ _ _ _ => rfl⟩
    | inr i =>
      have hi : sn i = .rv := Option.some.inj ht
      exact ⟨∅, fun xs xs' _ _ h => h.1 i hi⟩
  | func f ts ih =>
    obtain ⟨hargs, hres⟩ := (tmSort_func_iff sα sn f ts).mp ht
    have key : (∀ i, Fn.argSort f i = .rv) →
        ∃ F : Finset (MvPolynomial (Fin N) R), ∀ xs xs' : Fin N → M,
          (∀ i, sortEval (sn i) (xs i)) → (∀ i, sortEval (sn i) (xs' i)) → Agree sn R F xs xs' →
            (Term.func f ts).realize (Sum.elim v xs) = (Term.func f ts).realize (Sum.elim v xs') := by
      intro hrv
      have ih' : ∀ i, ∃ F : Finset (MvPolynomial (Fin N) R), ∀ xs xs' : Fin N → M,
          (∀ i, sortEval (sn i) (xs i)) → (∀ i, sortEval (sn i) (xs' i)) → Agree sn R F xs xs' →
            (ts i).realize (Sum.elim v xs) = (ts i).realize (Sum.elim v xs') :=
        fun i => ih i (by rw [hargs i, hrv i])
      choose G hG using ih'
      refine ⟨Finset.univ.biUnion G, fun xs xs' hx hx' hA => ?_⟩
      change Structure.funMap (L := LRV) f (fun i => (ts i).realize (Sum.elim v xs)) =
        Structure.funMap (L := LRV) f (fun i => (ts i).realize (Sum.elim v xs'))
      congr 1
      funext i
      exact hG i xs xs' hx hx' (hA.mono (Finset.subset_biUnion_of_mem G (Finset.mem_univ i)))
    cases f with
    | vfZero => exact absurd hres (by decide)
    | vfOne => exact absurd hres (by decide)
    | vfAdd => exact absurd hres (by decide)
    | vfNeg => exact absurd hres (by decide)
    | vfMul => exact absurd hres (by decide)
    | rvOne => exact key (fun i => i.elim0)
    | rvZero => exact key (fun i => i.elim0)
    | rvMul => exact key (fun _ => rfl)
    | rvInv => exact key (fun _ => rfl)
    | kAdd => exact key (fun _ => rfl)
    | kNeg => exact key (fun _ => rfl)
    | rvMap =>
      obtain ⟨P, hP⟩ := vf_term sα sn v R hv hR (ts 0) (hargs 0)
      refine ⟨{P}, fun xs xs' hx hx' hA => ?_⟩
      change Structure.funMap (L := LRV) Fn.rvMap (fun i => (ts i).realize (Sum.elim v xs)) =
        Structure.funMap (L := LRV) Fn.rvMap (fun i => (ts i).realize (Sum.elim v xs'))
      rw [eta1 (fun i => (ts i).realize (Sum.elim v xs)), eta1 (fun i => (ts i).realize (Sum.elim v xs')),
        hP xs hx, hP xs' hx']
      exact hA.2 P (Finset.mem_singleton_self P)

/-- The truth of a quantifier-free formula depends only on the RV slots and on the `rv` of finitely
many polynomials. -/
theorem qf_formula (hv : ∀ a, sortEval (sα a) (v a))
    (hR : ∀ a, sα a = .vf → ∀ h : sortEval .vf (v a), (⟨v a, h⟩ : VFType (M := M)) ∈ R)
    (ψ : LRV.BoundedFormula α N) (hqf : ψ.IsQF) (hws : WellSorted sα sn ψ) :
    ∃ F : Finset (MvPolynomial (Fin N) R), ∀ xs xs' : Fin N → M,
      (∀ i, sortEval (sn i) (xs i)) → (∀ i, sortEval (sn i) (xs' i)) → Agree sn R F xs xs' →
        (ψ.Realize v xs ↔ ψ.Realize v xs') := by
  induction hqf with
  | falsum => exact ⟨∅, fun _ _ _ _ _ => Iff.rfl⟩
  | of_isAtomic ha =>
    cases ha with
    | equal t u =>
      cases hws with
      | @equal _ _ _ _ σ ht hu =>
        cases σ with
        | vf =>
          obtain ⟨P, hP⟩ := vf_term sα sn v R hv hR t ht
          obtain ⟨Q, hQ⟩ := vf_term sα sn v R hv hR u hu
          refine ⟨{P - Q}, fun xs xs' hx hx' hA => ?_⟩
          have hkey : ∀ ys : Fin N → M, (∀ i, sortEval (sn i) (ys i)) →
              ((Term.bdEqual t u).Realize v ys ↔ iRv (polyValue R (P - Q) ys).val = iRVZero) := by
            intro ys hy
            change t.realize (Sum.elim v ys) = u.realize (Sum.elim v ys) ↔ _
            rw [hP ys hy, hQ ys hy]
            have hsub : polyValue R (P - Q) ys = polyValue R P ys - polyValue R Q ys :=
              MvPolynomial.eval₂_sub _ _ _
            have hz : iRv (polyValue R (P - Q) ys).val = iRVZero ↔
                polyValue R (P - Q) ys = (0 : VFType (M := M)) := CanonicalRV.encodedRv_zero_iff _
            rw [hz, hsub]
            constructor
            · intro h
              exact sub_eq_zero_of_eq (Subtype.ext h)
            · intro h
              have h' : polyValue R P ys = polyValue R Q ys := sub_eq_zero.mp h
              exact congrArg Subtype.val h'
          rw [hkey xs hx, hkey xs' hx', hA.2 (P - Q) (Finset.mem_singleton_self _)]
        | rv =>
          obtain ⟨F, hF⟩ := rv_term sα sn v R hv hR t ht
          obtain ⟨G, hG⟩ := rv_term sα sn v R hv hR u hu
          refine ⟨F ∪ G, fun xs xs' hx hx' hA => ?_⟩
          change t.realize (Sum.elim v xs) = u.realize (Sum.elim v xs) ↔
            t.realize (Sum.elim v xs') = u.realize (Sum.elim v xs')
          rw [hF xs xs' hx hx' (hA.mono Finset.subset_union_left),
            hG xs xs' hx hx' (hA.mono Finset.subset_union_right)]
    | rel Rl ts =>
      cases hws with
      | rel _ _ _ hts =>
        have key : (∀ i, Rel.argSort Rl i = .rv) →
            ∃ F : Finset (MvPolynomial (Fin N) R), ∀ xs xs' : Fin N → M,
              (∀ i, sortEval (sn i) (xs i)) → (∀ i, sortEval (sn i) (xs' i)) → Agree sn R F xs xs' →
                ((Relations.boundedFormula Rl ts).Realize v xs ↔
                  (Relations.boundedFormula Rl ts).Realize v xs') := by
          intro hrv
          have h' : ∀ i, ∃ F : Finset (MvPolynomial (Fin N) R), ∀ xs xs' : Fin N → M,
              (∀ i, sortEval (sn i) (xs i)) → (∀ i, sortEval (sn i) (xs' i)) → Agree sn R F xs xs' →
                (ts i).realize (Sum.elim v xs) = (ts i).realize (Sum.elim v xs') :=
            fun i => rv_term sα sn v R hv hR (ts i) (by rw [hts i, hrv i])
          choose G hG using h'
          refine ⟨Finset.univ.biUnion G, fun xs xs' hx hx' hA => ?_⟩
          change Structure.RelMap (L := LRV) Rl (fun i => (ts i).realize (Sum.elim v xs)) ↔
            Structure.RelMap (L := LRV) Rl (fun i => (ts i).realize (Sum.elim v xs'))
          have he : (fun i => (ts i).realize (Sum.elim v xs)) = fun i => (ts i).realize (Sum.elim v xs') :=
            funext fun i => hG i xs xs' hx hx' (hA.mono (Finset.subset_biUnion_of_mem G (Finset.mem_univ i)))
          rw [he]
        cases Rl with
        | memVF =>
          refine ⟨∅, fun xs xs' hx hx' _ => ?_⟩
          have h1 := CanonicalStructure.term_sort hM sα sn v xs hv hx (ts 0) (hts 0)
          have h2 := CanonicalStructure.term_sort hM sα sn v xs' hv hx' (ts 0) (hts 0)
          change Structure.RelMap (L := LRV) Rel.memVF (fun i => (ts i).realize (Sum.elim v xs)) ↔
            Structure.RelMap (L := LRV) Rel.memVF (fun i => (ts i).realize (Sum.elim v xs'))
          rw [eta1 (fun i => (ts i).realize (Sum.elim v xs)), eta1 (fun i => (ts i).realize (Sum.elim v xs'))]
          exact ⟨fun _ => h2, fun _ => h1⟩
        | memRV =>
          refine ⟨∅, fun xs xs' hx hx' _ => ?_⟩
          have h1 := CanonicalStructure.term_sort hM sα sn v xs hv hx (ts 0) (hts 0)
          have h2 := CanonicalStructure.term_sort hM sα sn v xs' hv hx' (ts 0) (hts 0)
          change Structure.RelMap (L := LRV) Rel.memRV (fun i => (ts i).realize (Sum.elim v xs)) ↔
            Structure.RelMap (L := LRV) Rel.memRV (fun i => (ts i).realize (Sum.elim v xs'))
          rw [eta1 (fun i => (ts i).realize (Sum.elim v xs)), eta1 (fun i => (ts i).realize (Sum.elim v xs'))]
          exact ⟨fun _ => h2, fun _ => h1⟩
        | memUnits => exact key (fun _ => rfl)
        | rvLe => exact key (fun _ => rfl)
  | @imp φ ψ hφ hψ ihφ ihψ =>
    cases hws with
    | imp _ hwφ hwψ =>
      obtain ⟨F, hF⟩ := ihφ hwφ
      obtain ⟨G, hG⟩ := ihψ hwψ
      refine ⟨F ∪ G, fun xs xs' hx hx' hA => ?_⟩
      exact imp_congr (hF xs xs' hx hx' (hA.mono Finset.subset_union_left))
        (hG xs xs' hx hx' (hA.mono Finset.subset_union_right))

/-- **A definable set depends only on the `rv` of finitely many polynomials.** -/
theorem definable_agree {A : Set M} {X : Set (Fin N → M)} (hX : DefinableOver A sn X)
    (hR : ∀ x ∈ A, ∀ h : sortEval .vf x, (⟨x, h⟩ : VFType (M := M)) ∈ R) :
    ∃ F : Finset (MvPolynomial (Fin N) R), ∀ xs xs' : Fin N → M,
      (∀ i, sortEval (sn i) (xs i)) → (∀ i, sortEval (sn i) (xs' i)) → Agree sn R F xs xs' →
        (xs ∈ X ↔ xs' ∈ X) := by
  obtain ⟨p, ψ, hqf, hws, rfl⟩ := DefinableOver.quantifier_free hM hX
  obtain ⟨F, hF⟩ := qf_formula p.sorts sn p.values R p.sorted
    (fun a _ h => hR _ (p.mem_base a) h) ψ hqf hws
  refine ⟨F, fun xs xs' hx hx' hA => ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [hF xs xs' hx hx' hA]
  exact ⟨fun h => ⟨hx', h.2⟩, fun h => ⟨hx, h.2⟩⟩

end FourierSection5.Bdd.U1NormalForm

open DiamondIntegral.Section7.Lemma714Schema
open DiamondIntegral.Section7.LiftClasses (BT)
open DiamondIntegral.Section7

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private abbrev U1Base (S : Setting M) : Set M := S.C.base
local notation "vfs" n => (fun _ : Fin n => SortTag.vf)
local notation "rvs" n => (fun _ : Fin n => SortTag.rv)

/-- Finitely many polynomial RV values determine the entire RV fibre of a definable mixed set. -/
theorem rvControlled_rvFibre
    (S : Setting M) {l m : ℕ} (W : Set (Fin l → VF M))
    (D : Set (Fin l ⊕ Fin m → M)) (hD : (U1Base S).Definable LRV D) :
    RVControlled S W (fun a b => SpecialTransformations.Section8.rvFibre D a.val =
      SpecialTransformations.Section8.rvFibre D b.val) := by
  let e : Fin l ⊕ Fin m ≃ Fin (l + m) := finSumFinEquiv
  let sn := Fin.append (vfs l) (rvs m)
  let E := (fun z : Fin (l + m) → M => z ∘ e) ⁻¹' D ∩ sortedUniverse sn
  have hE := raw_definableOver_sorted S.hc (U1Base S) sn E
    ((hD.preimage_comp e).inter (sortedUniverse_definable (U1Base S) sn).raw_definable)
    (fun _ hz => hz.2)
  let R := S.fieldBase.field.toSubring
  obtain ⟨Q, hQ⟩ := U1NormalForm.definable_agree sn R hE
    (fun x hx hv => (S.mem_fieldBase ⟨x, hv⟩).mpr hx)
  let substPoly : Fin (l + m) → MvPolynomial (Fin l) R :=
    Fin.addCases MvPolynomial.X (fun _ => 0)
  let cut (q : MvPolynomial (Fin (l + m)) R) : MvPolynomial (Fin l) R :=
    MvPolynomial.eval₂ MvPolynomial.C substPoly q
  let P (i : Fin Q.card) := MvPolynomial.map R.subtype (cut (Q.equivFin.symm i).val)
  have eval_cut (a : Fin l → VF M) (t : Fin m → CanonicalRV.RVSort M)
      (q : MvPolynomial (Fin (l + m)) R) :
      MvPolynomial.eval a (MvPolynomial.map R.subtype (cut q)) =
        U1NormalForm.polyValue R q (Fin.append (vfValues a) (rvValues t)) := by
    rw [← MvPolynomial.eval₂_eq_eval_map]
    change (MvPolynomial.eval₂Hom R.subtype a) (MvPolynomial.eval₂ MvPolynomial.C substPoly q) = _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext c
      simp
    · funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · have hv : sortEval SortTag.vf (vfValues a i) := (a i).property
        simp [substPoly, Function.comp_apply, U1NormalForm.vfPoint, hv]
        exact Subtype.ext rfl
      · have hrv := (t i).property
        have hn : ¬ sortEval SortTag.vf (rvValues t i) := by
          exact TypedModelMap.not_vf_of_rv hrv
        simp [substPoly, Function.comp_apply, U1NormalForm.vfPoint, hn]
  refine ⟨Q.card, P, ?_, fun a b hab => ?_⟩
  · intro i d
    change ((MvPolynomial.map R.subtype (cut (Q.equivFin.symm i).val)).coeff d).val ∈ S.C.base
    rw [MvPolynomial.coeff_map]
    exact (S.mem_fieldBase _).mp ((cut (Q.equivFin.symm i).val).coeff d).property
  · ext t
    have hs (x : Fin l → VF M) :
        Fin.append (vfValues x) (rvValues t) ∈ sortedUniverse sn := by
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · change sortEval (Fin.append (vfs l) (rvs m) (Fin.castAdd m i))
          (Fin.append (vfValues x) (rvValues t) (Fin.castAdd m i))
        rw [Fin.append_left, Fin.append_left]
        exact (x i).property
      · change sortEval (Fin.append (vfs l) (rvs m) (Fin.natAdd l i))
          (Fin.append (vfValues x) (rvValues t) (Fin.natAdd l i))
        rw [Fin.append_right, Fin.append_right]
        exact (t i).property
    have hm (x : Fin l → VF M) :
        t ∈ SpecialTransformations.Section8.rvFibre D x ↔
          Fin.append (vfValues x) (rvValues t) ∈ E := by
      have he : Fin.append (vfValues x) (rvValues t) ∘ e =
          Sum.elim (vfValues x) (rvValues t) := by
        funext j
        cases j <;> simp [e, Function.comp_apply]
      change _ ↔ (Fin.append (vfValues x) (rvValues t) ∘ e ∈ D ∧
        Fin.append (vfValues x) (rvValues t) ∈ sortedUniverse sn)
      rw [he]
      exact (and_iff_left (hs x)).symm
    rw [hm a.val, hm b.val]
    refine hQ _ _ (hs a.val) (hs b.val) ⟨?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [sn]
      · simp
    · intro q hq
      rw [← eval_cut a.val t q, ← eval_cut b.val t q]
      have hh := hab (Q.equivFin ⟨q, hq⟩)
      simpa [P, SpecialTransformations.Section5.rv] using congrArg Subtype.val hh

variable {S : Setting M} {l k : ℕ} {W : Set (Fin l → VF M)}

private theorem rvControlMap {E E' : W → W → Prop} (h : RVControlled S W E)
    (himp : ∀ a b, E a b → E' a b) : RVControlled S W E' := by
  obtain ⟨N, P, hP, hE⟩ := h
  exact ⟨N, P, hP, fun a b hab => himp a b (hE a b hab)⟩

private theorem rvControlAnd {E E' : W → W → Prop}
    (h : RVControlled S W E) (h' : RVControlled S W E') :
    RVControlled S W (fun a b => E a b ∧ E' a b) := by
  obtain ⟨N, P, hP, hE⟩ := h
  obtain ⟨N', P', hP', hE'⟩ := h'
  refine ⟨N + N', Fin.append P P', ?_, fun a b hab => ⟨hE a b ?_, hE' a b ?_⟩⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hP j
    · simpa only [Fin.append_right] using hP' j
  · intro i
    simpa only [Fin.append_left] using hab (Fin.castAdd N' i)
  · intro i
    simpa only [Fin.append_right] using hab (Fin.natAdd N i)

private theorem rvControlList {ι : Type} (E : ι → W → W → Prop)
    (h : ∀ i, RVControlled S W (E i)) (L : List ι) :
    RVControlled S W (fun a b => ∀ i ∈ L, E i a b) := by
  induction L with
  | nil => exact ⟨0, Fin.elim0, fun i => i.elim0, fun _ _ _ _ hi => nomatch hi⟩
  | cons i L ih =>
    refine rvControlMap (rvControlAnd (h i) ih) (fun a b hab j hj => ?_)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hab.1
    · exact hab.2 j hj

private theorem rvControlMem {U : Set (Fin l → VF M)}
    (hU : (U1Base S).Definable LRV (vfValues '' U)) :
    RVControlled S W (fun a b => a.val ∈ U ↔ b.val ∈ U) := by
  let D := (fun z : Fin l ⊕ Fin 0 → M => z ∘ Sum.inl) ⁻¹' (vfValues '' U)
  refine rvControlMap (rvControlled_rvFibre S W D (hU.preimage_comp Sum.inl)) (fun a b h => ?_)
  have hmem (x : Fin l → VF M) : (Fin.elim0 : Fin 0 → CanonicalRV.RVSort M) ∈
      SpecialTransformations.Section8.rvFibre D x ↔ x ∈ U := by
    change vfValues x ∈ vfValues '' U ↔ x ∈ U
    exact ⟨fun ⟨y, hy, h⟩ => vfValues_injective h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  rw [← hmem a.val, ← hmem b.val, h]

private theorem rvControlAppend {m : ℕ} {D : Set (Fin (l + m) → M)}
    (hD : (U1Base S).Definable LRV D)
    (hSort : ∀ (z : Fin l → M) (t : Fin m → M), Fin.append z t ∈ D → ∀ i, iRV (t i)) :
    RVControlled S W (fun a b => ∀ t : Fin m → M,
      Fin.append (vfValues a.val) t ∈ D ↔ Fin.append (vfValues b.val) t ∈ D) := by
  let e : Fin l ⊕ Fin m ≃ Fin (l + m) := finSumFinEquiv
  let D' := (fun z : Fin l ⊕ Fin m → M => z ∘ e.symm) ⁻¹' D
  refine rvControlMap (rvControlled_rvFibre S W D' (hD.preimage_comp e.symm)) (fun a b h t => ?_)
  have hmem (x : Fin l → VF M) (ht : ∀ i, iRV (t i)) :
      (fun i => (⟨t i, ht i⟩ : CanonicalRV.RVSort M)) ∈
        SpecialTransformations.Section8.rvFibre D' x ↔ Fin.append (vfValues x) t ∈ D := by
    have he : Sum.elim (vfValues x) t ∘ e.symm = Fin.append (vfValues x) t := by
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      cases i <;> simp [e, Function.comp_apply]
    change Sum.elim (vfValues x) t ∘ e.symm ∈ D ↔ _
    rw [he]
  by_cases ht : ∀ i, iRV (t i)
  · rw [← hmem a.val ht, ← hmem b.val ht, h]
  · exact iff_of_false (fun ha => ht (hSort _ _ ha)) (fun hb => ht (hSort _ _ hb))

/-- The lifted VF object of a valid row over the setting generated by its parameter. -/
def rowLift (S : Setting M) (C : ChartSchema (BT S.C.base) (vfs l) k)
    (a : Fin l → VF M) (ha : C.Valid (vfValues a)) :
    VFObject (M := M) (U1Base (ext0 S a)) k :=
  let T := ext0 S a
  Theorem726.liftOf (ModelValueGroup M) T.C.model00 T.hc T.C.uncountable T.C.saturated
    modelValued_compatible T.C.base T.C.small T.nontrivialGamma
    (extObj (B := BT S.C.base) (C := BT T.C.base) (z := vfValues a) (adjoinPt_subset_ext0 S a) (Set.Subset.rfl) C ha)

/-- Definable local chart presentations whose lifts are related to the given fibres. -/
def LocalChartPresentation
    (Rel : ∀ T : Setting M,
      VFObject (M := M) (U1Base T) k → VFObject (M := M) (U1Base T) k → Prop)
    (F : ObjFam S W k) : Prop :=
  ∀ a : W, ∃ (U : Set (Fin l → VF M)) (C : ChartSchema (BT S.C.base) (vfs l) k),
    (U1Base S).Definable LRV (vfValues '' U) ∧ a.val ∈ U ∧
    ∀ b : W, b.val ∈ U → ∃ hb : C.Valid (vfValues b.val),
      Rel (ext0 S b.val) (F.obj b) (rowLift S C b.val hb)

private structure SameChartRows (C : ChartSchema (BT S.C.base) (vfs l) k)
    (x y : Fin l → M) : Prop where
  domain : C.row x = C.row y
  coord : ∀ u t, C.coordRow x u t ↔ C.coordRow y u t
  volume : ∀ u c, C.volRow x u c ↔ C.volRow y u c

private theorem rvControlChart (C : ChartSchema (BT S.C.base) (vfs l) k) :
    RVControlled S W (fun a b => SameChartRows C (vfValues a.val) (vfValues b.val)) := by
  have raw {n : ℕ} {sn : Fin n → SortTag} {D : Set (Fin n → M)}
      (hD : DefinableOverBase (BT S.C.base) sn D) : (U1Base S).Definable LRV D :=
    ((base_empty_iff _ _ _).mp hD).raw_definable
  have hd := rvControlAppend (S := S) (W := W) (raw C.domain_definable)
    (fun z u hu i => C.row_rv (z := z) (u := u) hu i)
  have controlTwo {n : ℕ} {D : Set (Fin ((l + C.arity) + n) → M)}
      (hD : DefinableOverBase (BT S.C.base) (Fin.append (Fin.append (vfs l) (rvs C.arity)) (rvs n)) D) :
      RVControlled S W (fun a b => ∀ (u : Fin C.arity → M) (t : Fin n → M),
        Fin.append (Fin.append (vfValues a.val) u) t ∈ D ↔
        Fin.append (Fin.append (vfValues b.val) u) t ∈ D) := by
    let cast := Fin.cast (Nat.add_assoc l C.arity n)
    have happ (z : Fin l → M) (u : Fin C.arity → M) (t : Fin n → M) :
        Fin.append z (Fin.append u t) ∘ cast = Fin.append (Fin.append z u) t :=
      (Fin.append_assoc z u t).symm
    refine rvControlMap (rvControlAppend (S := S) (W := W) ((raw hD).preimage_comp cast) ?_)
      (fun a b hab u t => ?_)
    · intro z w hw i
      let u := w ∘ Fin.castAdd n
      let t := w ∘ Fin.natAdd C.arity
      have hwt : Fin.append u t = w := Fin.append_castAdd_natAdd
      change Fin.append z w ∘ cast ∈ D at hw
      rw [← hwt, happ] at hw
      obtain ⟨hu, ht⟩ := mem_rows_sorted (vfs l) (rvs C.arity) (rvs n) hD hw
      rw [← hwt]
      exact Fin.addCases (fun j => (Fin.append_left u t j).symm ▸ hu j)
        (fun j => (Fin.append_right u t j).symm ▸ ht j) i
    · have h := hab (Fin.append u t)
      change Fin.append (vfValues a.val) (Fin.append u t) ∘ cast ∈ D ↔
        Fin.append (vfValues b.val) (Fin.append u t) ∘ cast ∈ D at h
      simpa only [happ] using h
  exact rvControlMap (rvControlAnd hd (rvControlAnd (controlTwo C.coord_definable)
    (controlTwo C.volume_definable))) (fun _ _ h =>
      ⟨Set.ext h.1, h.2.1, fun u c => h.2.2 u (fun _ => c)⟩)

private theorem sameLift {C : ChartSchema (BT S.C.base) (vfs l) k}
    {a b : Fin l → VF M} (ha : C.Valid (vfValues a)) (hb : C.Valid (vfValues b))
    (h : SameChartRows C (vfValues a) (vfValues b))
    {T : Setting M} (hA : U1Base (ext0 S a) ⊆ U1Base T) (hB : U1Base (ext0 S b) ⊆ U1Base T) :
    Bounded.extObj hA (rowLift S C a ha) = Bounded.extObj hB (rowLift S C b hb) := by
  let A := extChart (B := BT S.C.base) (C := BT (ext0 S a).C.base) (z := vfValues a) (adjoinPt_subset_ext0 S a) (Set.Subset.rfl) C ha
  let B := extChart (B := BT S.C.base) (C := BT (ext0 S b).C.base) (z := vfValues b) (adjoinPt_subset_ext0 S b) (Set.Subset.rfl) C hb
  have hc (u : Fin C.arity → M) (hu : u ∈ C.row (vfValues a)) :
      A.coordinate u = B.coordinate u := by
    change C.coordAt (vfValues a) u = C.coordAt (vfValues b) u
    exact ((C.coordRow_iff hb _ _).mp ((h.coord _ _).mp (C.coordRow_coordAt ha hu))).2.symm
  have hv (u : Fin C.arity → M) (hu : u ∈ C.row (vfValues a)) :
      A.volume u = B.volume u := by
    obtain ⟨c, hc⟩ := ha.vol_total u hu
    exact ((C.volRow_iff ha _ _).mp hc).2.2.symm.trans
      ((C.volRow_iff hb _ _).mp ((h.volume _ _).mp hc)).2.2
  have hcar (x : Fin k → VF M) (t : Fin (C.arity + C.arity) → RVInfinity M) :
      (x, t) ∈ (rowLift S C a ha).carrier.carrier ↔
        (x, t) ∈ (rowLift S C b hb).carrier.carrier := by
    rw [show (x,t) ∈ (rowLift S C a ha).carrier.carrier ↔ _ from
          LiftProducts.mem_rvLift_strict (ext0 S a).hc (ext0 S a).C.model00 A x t,
        show (x,t) ∈ (rowLift S C b hb).carrier.carrier ↔ _ from
          LiftProducts.mem_rvLift_strict (ext0 S b).hc (ext0 S b).C.model00 B x t]
    constructor
    · rintro ⟨u, hu, ht, hx⟩
      have hu' : u ∈ C.row (vfValues b) := h.domain ▸ hu
      exact ⟨u, hu', ht, (hc u hu).symm.trans hx⟩
    · rintro ⟨u, hu, ht, hx⟩
      have hu' : u ∈ C.row (vfValues a) := h.domain.symm ▸ hu
      exact ⟨u, hu', ht, (hc u hu').trans hx⟩
  refine Bounded.obj_ext rfl (fun p => hcar p.1 p.2) (fun p hp _ => ?_)
  obtain ⟨u, hu, ht, _⟩ :=
    (LiftProducts.mem_rvLift_strict (ext0 S a).hc (ext0 S a).C.model00 A p.1 p.2).mp hp
  change A.volume (StrictCharts.decode (rvValues p.2)) = B.volume (StrictCharts.decode (rvValues p.2))
  rw [ht, StrictCharts.decode_encode S.C.model00]
  exact hv u hu

/-- A definable local chart presentation gives polynomial RV control after base change. -/
theorem LocalChartPresentation.rvControlled
    {Rel : ∀ T : Setting M,
      VFObject (M := M) (U1Base T) k → VFObject (M := M) (U1Base T) k → Prop}
    {F : ObjFam S W k} (h : LocalChartPresentation Rel F)
    (hW : (U1Base S).Definable LRV (vfValues '' W))
    (hEquiv : ∀ T, Equivalence (Rel T))
    (hExt : ∀ {T U : Setting M} (hTU : U1Base T ⊆ U1Base U) {A B},
      Rel T A B → Rel U (Bounded.extObj hTU A) (Bounded.extObj hTU B)) :
    RVControlled S W (fun a b => Rel (joint S a.val b.val)
      (F.over a (joint S a.val b.val) (ext0_left_le (S := S) a.val b.val))
      (F.over b (joint S a.val b.val) (ext0_right_le (S := S) a.val b.val))) := by
  choose U C hU hmem hrep using h
  let locus (a : W) := vfValues '' U a
  have sortedDef {V : Set (Fin l → VF M)} (hV : (U1Base S).Definable LRV (vfValues '' V)) :
      DefinableOverBase (BT S.C.base) (vfs l) (vfValues '' V) :=
    real_definableOverBase (BT S.C.base) (vfs l) _
      (raw_definableOver_sorted S.hc _ _ _ hV (by rintro _ ⟨x, _, rfl⟩ i; exact (x i).property))
  have hgamma : Cardinal.mk ((BT S.C.base).gamma) < S.C.κ := by
    change Cardinal.mk (∅ : Set (Values.Gamma (M := M))) < S.C.κ
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans S.C.uncountable
  obtain ⟨J, hJ⟩ := IntegrationInACVF.Section6.gamma_finite_witnesses
    S.C.uncountable.le S.C.saturated S.C.small hgamma (vfs l) _ (sortedDef hW) locus
    (fun a => sortedDef (hU a)) (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, a, hmem ⟨a, ha⟩, rfl⟩)
  let E (i a b : W) := (a.val ∈ U i ↔ b.val ∈ U i) ∧
    SameChartRows (C i) (vfValues a.val) (vfValues b.val)
  have hE (i : W) : RVControlled S W (E i) :=
    rvControlAnd (rvControlMem (hU i)) (rvControlChart (C i))
  refine rvControlMap (rvControlList E hE J.toList) (fun a b hab => ?_)
  obtain ⟨i, hi, x, hx, he⟩ := hJ (vfValues a.val) ⟨a.val, a.property, rfl⟩
  have ha : a.val ∈ U i := vfValues_injective he ▸ hx
  obtain ⟨hiU, hrows⟩ := hab i (Finset.mem_toList.mpr hi)
  obtain ⟨ha', hRa⟩ := hrep i a ha
  obtain ⟨hb', hRb⟩ := hrep i b (hiU.mp ha)
  let T := joint S a.val b.val
  have hA := ext0_left_le (S := S) a.val b.val
  have hB := ext0_right_le (S := S) a.val b.val
  have h₁ := hExt hA hRa
  have h₂ := hExt hB hRb
  rw [sameLift ha' hb' hrows hA hB] at h₁
  exact (hEquiv T).trans h₁ ((hEquiv T).symm h₂)

/-- Definable local chart isomorphisms give the fibre isomorphism conclusion of Lemma U1. -/
theorem LocalChartPresentation.rvControlled_iso {F : ObjFam S W k}
    (h : LocalChartPresentation (fun _ X Y => Isomorphic (ModelValueGroup M) X Y) F)
    (hW : (U1Base S).Definable LRV (vfValues '' W)) :
    RVControlled S W (fun a b => Isomorphic (ModelValueGroup M)
      (F.over a (joint S a.val b.val) (ext0_left_le (S := S) a.val b.val))
      (F.over b (joint S a.val b.val) (ext0_right_le (S := S) a.val b.val))) :=
  h.rvControlled hW (fun T => DiamondGroupoid.isomorphic_equivalence
    T.C.model00 T.hc T.C.uncountable.le T.C.saturated T.C.small modelValued_compatible)
    (fun hTU _ _ hIso => Bounded.isomorphic_ext hTU (ModelValueGroup M) hIso)

/-- Definable local chart class equalities give the class conclusion of Lemma U1. -/
theorem LocalChartPresentation.rvControlled_KR {F : ObjFam S W k}
    (h : LocalChartPresentation (fun T X Y => classKR T X = classKR T Y) F)
    (hW : (U1Base S).Definable LRV (vfValues '' W)) :
    RVControlled S W (fun a b =>
      let T := joint S a.val b.val
      classKR T (F.over a T (ext0_left_le (S := S) a.val b.val)) =
        classKR T (F.over b T (ext0_right_le (S := S) a.val b.val))) := by
  refine h.rvControlled hW (fun _ => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩) ?_
  intro T U hTU A B hEq
  simpa only [classKR, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] using
    congrArg (Bounded.baseChangeKRC T.hc (ModelValueGroup M) hTU) hEq

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.rvControlled_rvFibre
#print axioms FourierSection5.Bdd.rowLift
#print axioms FourierSection5.Bdd.LocalChartPresentation
#print axioms FourierSection5.Bdd.LocalChartPresentation.rvControlled
#print axioms FourierSection5.Bdd.LocalChartPresentation.rvControlled_iso
#print axioms FourierSection5.Bdd.LocalChartPresentation.rvControlled_KR
