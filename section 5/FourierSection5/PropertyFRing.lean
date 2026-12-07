import FourierSection5.PropertyFFamily

/-!
# Section 5 over `KRC^⋄`: local equalities in the bounded coefficient ring

At a fixed parameter, choose a definable family for every generator of the graded ring.
Free-ring expressions whose evaluations vanish on a definable locus form an ideal. This
ideal contains the presentation relations and the dehomogenizing relation, so any equality
of finite sums of family classes at the parameter holds on a definable locus through it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd.PropertyFProof

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
local notation "G" => ModelValueGroup M

abbrev GenAt (S : Setting M) {l : ℕ} (a : Pt M l) :=
  Gen (M := M) (Base (ext0 S a))

/-- Evaluate each free generator at the indicated fibre of its chosen family. -/
def evalAt (S : Setting M) {l : ℕ} {a : Pt M l}
    (P : ∀ g : GenAt S a, U1DefinableObjectFamily S l g.1)
    (b : Pt M l) : FreeCommRing (GenAt S a) →+* KR (ext0 S b) :=
  FreeCommRing.lift (fun g =>
    if hb : b ∈ (P g).domain then classKR (ext0 S b) ((P g).family.obj ⟨b, hb⟩) else 0)

private theorem evalAt_sym (S : Setting M) {l : ℕ} {a : Pt M l}
    (P : ∀ g : GenAt S a, U1DefinableObjectFamily S l g.1) (b : Pt M l) {k : ℕ}
    (A : VFObject (M := M) (Base (ext0 S a)) k) (hb : b ∈ (P ⟨k, A⟩).domain) :
    evalAt S P b (sym A) = classKR (ext0 S b) ((P ⟨k, A⟩).family.obj ⟨b, hb⟩) := by
  simp only [evalAt, sym, FreeCommRing.lift_of, dite_eq_left hb]

/-- The quotient from the free ring to the coefficient ring at the fixed parameter. -/
def residueAt (S : Setting M) {l : ℕ} (a : Pt M l) :
    FreeCommRing (GenAt S a) →+* KR (ext0 S a) :=
  (Bounded.toKRC S.hc G (Base (ext0 S a))).comp
    (Ideal.Quotient.mk (relationIdeal G S.hc (Bounded.pointObject S.hc (Base (ext0 S a)))))

private theorem classKR_eq_of_iso {T : Setting M} {k : ℕ}
    {A B : VFObject (M := M) (Base T) k} (h : Isomorphic G A B) :
    classKR T A = classKR T B :=
  congrArg (Bounded.toKRC T.hc G (Base T)) (ringClass_iso G T.hc _ h)

private theorem classKR_mul (T : Setting M) {k d : ℕ}
    (A : VFObject (M := M) (Base T) k) (B : VFObject (M := M) (Base T) d) :
    classKR T (VFObject.product T.hc A B) = classKR T A * classKR T B := by
  unfold classKR Bounded.cls
  rw [ringClass_product, map_mul]

private theorem extend_uObj {A B : Set M} (S : Setting M) (h : A ⊆ B) :
    Bounded.extObj h (Bounded.uObj S.hc A) = Bounded.uObj S.hc B := by
  unfold Bounded.uObj
  rw [Bounded.extend_product, Bounded.extend_closedDisc, Bounded.extend_openDisc]

private theorem evalAt_const_on_locus (S : Setting M) {l : ℕ} (a : Pt M l)
    (P : ∀ g : GenAt S a, U1DefinableObjectFamily S l g.1)
    (ha : ∀ g, a ∈ (P g).domain)
    (hP : ∀ g, (P g).family.obj ⟨a, ha g⟩ = g.2) {k : ℕ}
    (A : VFObject (M := M) (Base S) k) (B : VFObject (M := M) (Base (ext0 S a)) k)
    (h : Bounded.extObj (base_subset_ext0 S a) A = B) :
    OnLocus S a (fun b => evalAt S P b (sym B) =
      classKR (ext0 S b) (Bounded.extObj (base_subset_ext0 S b) A)) := by
  let C := constFamily S l A
  have haC : a ∈ C.domain := Set.mem_univ _
  have hC : (P ⟨k, B⟩).family.obj ⟨a, ha ⟨k, B⟩⟩ = C.family.obj ⟨a, haC⟩ :=
    (hP ⟨k, B⟩).trans (h.symm.trans (constFamily_obj S l A ⟨a, haC⟩).symm)
  refine (eq_iso_on_locus (P ⟨k, B⟩) C a (ha ⟨k, B⟩) haC hC).mono ?_
  rintro b ⟨hb, hc, hiso⟩
  rw [evalAt_sym S P b B hb, classKR_eq_of_iso hiso, constFamily_obj S l A ⟨b, hc⟩]

private def vanishingIdeal (S : Setting M) {l : ℕ} (a : Pt M l)
    (P : ∀ g : GenAt S a, U1DefinableObjectFamily S l g.1) :
    Ideal (FreeCommRing (GenAt S a)) where
  carrier := {r | OnLocus S a (fun b => evalAt S P b r = 0)}
  zero_mem' := OnLocus.univ (fun b => map_zero (evalAt S P b))
  add_mem' h h' := (h.inter h').mono fun b hb => by rw [map_add, hb.1, hb.2, add_zero]
  smul_mem' r _ h := h.mono fun b hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]

theorem free_eval_zero_on_locus (S : Setting M) {l : ℕ} (a : Pt M l)
    (P : ∀ g : GenAt S a, U1DefinableObjectFamily S l g.1)
    (ha : ∀ g, a ∈ (P g).domain)
    (hP : ∀ g, (P g).family.obj ⟨a, ha g⟩ = g.2)
    (r : FreeCommRing (GenAt S a)) (hr : residueAt S a r = 0) :
    OnLocus S a (fun b => evalAt S P b r = 0) := by
  let I := vanishingIdeal S a P
  let A₀ := Base (ext0 S a)
  let J := relationIdeal G S.hc (Bounded.pointObject S.hc A₀)
  have hJ : J ≤ I := by
    apply Ideal.span_le.mpr
    intro s hs
    change Rel G S.hc (Bounded.pointObject S.hc A₀) s at hs
    change OnLocus S a (fun b => evalAt S P b s = 0)
    cases hs with
    | unit =>
      have h := evalAt_const_on_locus S a P ha hP _ _
        (Bounded.extend_point S.hc (base_subset_ext0 S a))
      refine h.mono fun b hb => ?_
      rw [map_sub, map_one, hb, Bounded.extend_point, classKR, Bounded.cls, ringClass_one,
        map_one, sub_self]
    | empty k =>
      have h := evalAt_const_on_locus S a P ha hP _ _
        (Bounded.extend_empty S.hc (base_subset_ext0 S a) k)
      refine h.mono fun b hb => ?_
      rw [hb, Bounded.extend_empty, classKR, Bounded.cls, ringClass_empty, map_zero]
    | @iso k A B hiso =>
      have h := iso_on_locus (P ⟨k, A⟩) (P ⟨k, B⟩) a (ha ⟨k, A⟩) (ha ⟨k, B⟩) (by
        rwa [hP ⟨k, A⟩, hP ⟨k, B⟩])
      refine h.mono ?_
      rintro b ⟨hb, hc, hbc⟩
      rw [map_sub, evalAt_sym S P b A hb, evalAt_sym S P b B hc, classKR_eq_of_iso hbc,
        sub_self]
    | @product k d A B =>
      let AB := VFObject.product S.hc A B
      let C := productFamily (P ⟨k, A⟩) (P ⟨d, B⟩)
      have haC : a ∈ C.domain := ⟨ha ⟨k, A⟩, ha ⟨d, B⟩⟩
      have hC : (P ⟨k + d, AB⟩).family.obj ⟨a, ha ⟨k + d, AB⟩⟩ = C.family.obj ⟨a, haC⟩ := by
        rw [hP ⟨k + d, AB⟩, productFamily_obj (P ⟨k, A⟩) (P ⟨d, B⟩) ⟨a, haC⟩,
          hP ⟨k, A⟩, hP ⟨d, B⟩]
      refine (eq_iso_on_locus (P ⟨k + d, AB⟩) C a (ha ⟨k + d, AB⟩) haC hC).mono ?_
      rintro b ⟨hb, hc, hbc⟩
      rw [map_sub, map_mul, evalAt_sym S P b AB hb, classKR_eq_of_iso hbc,
        productFamily_obj (P ⟨k, A⟩) (P ⟨d, B⟩) ⟨b, hc⟩, classKR_mul,
        evalAt_sym S P b A hc.1, evalAt_sym S P b B hc.2, sub_self]
    | @scissor k U X hX hP' =>
      let A := restrictObject U X hX hP'
      let B := complObject U X hP'
      have h := scissor_on_locus (P ⟨k, A⟩) (P ⟨k, B⟩) (P ⟨k, U⟩) a
        (ha ⟨k, A⟩) (ha ⟨k, B⟩) (ha ⟨k, U⟩) U X hX hP'
        (hP ⟨k, A⟩) (hP ⟨k, B⟩) (hP ⟨k, U⟩)
      refine h.mono ?_
      rintro b ⟨hb, hc, hd, hsc⟩
      rw [map_sub, map_add, evalAt_sym S P b A hb, evalAt_sym S P b B hc,
        evalAt_sym S P b U hd, hsc, sub_self]
  let u := sym (Bounded.uObj S.hc A₀)
  have hu : u - 1 ∈ I := by
    have h := evalAt_const_on_locus S a P ha hP _ _ (extend_uObj S (base_subset_ext0 S a))
    refine h.mono fun b hb => ?_
    rw [map_sub, map_one, hb, extend_uObj S, classKR, Bounded.cls_uObj]
    exact sub_eq_zero.mpr (Bounded.dehom_u _)
  let q : FreeCommRing (GenAt S a) →+* Bounded.KD S.hc G A₀ := Ideal.Quotient.mk J
  have hqu : q u = Bounded.uD S.hc G A₀ := Bounded.cls_uObj S.hc G A₀
  have hqr : q r ∈ Ideal.span {Bounded.uD S.hc G A₀ - 1} :=
    Ideal.Quotient.eq_zero_iff_mem.mp hr
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hqr
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (I := J) z
  have hd : r - t * (u - 1) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (r - t * (u - 1)) = 0
    rw [map_sub, map_mul, map_sub, map_one, hqu, show q t = z from ht, hz, sub_self]
  have hsum := I.add_mem (hJ hd) (I.mul_mem_left t hu)
  exact sub_add_cancel r (t * (u - 1)) ▸ hsum

/-- The sum of the classes of the fibres of a finite list of families. -/
def familySum {S : Setting M} {l : ℕ} {W : Set (Pt M l)}
    (L : List (Σ k, ObjFam S W k)) (b : W) : KR (ext0 S b.val) :=
  (L.map (fun F => classKR (ext0 S b.val) (F.2.obj b))).sum

private def freeFamilySum {S : Setting M} {l : ℕ} {W : Set (Pt M l)}
    (L : List (Σ k, ObjFam S W k)) (a : W) : FreeCommRing (GenAt S a.val) :=
  (L.map (fun F => sym (F.2.obj a))).sum

theorem familySum_eq_on_locus {S : Setting M} {l : ℕ}
    {W : Set (Pt M l)} (hW : (Base S).Definable LRV (vfValues '' W))
    (L R : List (Σ k, ObjFam S W k)) (a : W)
    (h : familySum L a = familySum R a) :
    OnLocus S a.val (fun b =>
      ∃ hb : b ∈ W, familySum L ⟨b, hb⟩ = familySum R ⟨b, hb⟩) := by
  have hProm (g : GenAt S a.val) :
      ∃ (D : U1DefinableObjectFamily S l g.1) (ha : a.val ∈ D.domain),
        D.family.obj ⟨a.val, ha⟩ = g.2 := by
    obtain ⟨U, F, ha, hU, hF⟩ := exists_proper_gobj_presentation S a.val g.2
    exact ⟨⟨U, hU, F⟩, ha, hF⟩
  choose P ha hP using hProm
  have hres (K : List (Σ k, ObjFam S W k)) :
      residueAt S a.val (freeFamilySum K a) = familySum K a := by
    induction K with
    | nil => exact map_zero _
    | cons F K ih =>
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) rfl ih)
  have hvan : residueAt S a.val (freeFamilySum L a - freeFamilySum R a) = 0 := by
    rw [map_sub, hres, hres, h, sub_self]
  have hspread (K : List (Σ k, ObjFam S W k)) :
      OnLocus S a.val (fun b => ∃ hb : b ∈ W,
        evalAt S P b (freeFamilySum K a) = familySum K ⟨b, hb⟩) := by
    induction K with
    | nil => exact ⟨W, hW, a.property, fun b hb => ⟨hb, map_zero (evalAt S P b)⟩⟩
    | cons F K ih =>
      let g : GenAt S a.val := ⟨F.1, F.2.obj a⟩
      let D : U1DefinableObjectFamily S l F.1 := ⟨W, hW, F.2⟩
      have hiso := eq_iso_on_locus (P g) D a.val (ha g) a.property (hP g)
      refine (hiso.inter ih).mono ?_
      rintro b ⟨⟨hb, hbW, hbc⟩, ⟨hbW', hbK⟩⟩
      refine ⟨hbW, ?_⟩
      change evalAt S P b (sym (F.2.obj a) + freeFamilySum K a) =
        classKR (ext0 S b) (F.2.obj ⟨b, hbW⟩) + familySum K ⟨b, hbW⟩
      rw [map_add, evalAt_sym S P b (F.2.obj a) hb, hbK, classKR_eq_of_iso hbc]
  refine ((free_eval_zero_on_locus S a.val P ha hP _ hvan).inter
    ((hspread L).inter (hspread R))).mono ?_
  rintro b ⟨hz, ⟨hb, hL⟩, ⟨_, hR⟩⟩
  exact ⟨hb, sub_eq_zero.mp (by simpa only [map_sub, hL, hR] using hz)⟩

end FourierSection5.Bdd.PropertyFProof
