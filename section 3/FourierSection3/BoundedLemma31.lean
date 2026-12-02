import FourierSection3.BoundedExp
import Section3.GeneralBallCenters
import Section3.ClosedClassCodes
import Section3.OpenBallCenters
import Section3.GammaBaseVFAlgebraicity
import Section3.GammaClosureLaws
import Section3.TupleCompactness
import Section3.GammaSpecialization
import Section3.ParameterBridge

/-!
# Lemma 3.1 (bounded setting): definable sets of cosets with a finite-to-one map to `Γ^l` are finite

The statement involves no coefficient ring; this module is the module `GammaFinite` placed over the
bounded modules (the two chains cannot be imported together).

A definable subset of `Ω = VF/𝔐` or of `VF/𝒪` is a set of balls in the sense of the pinned
`special_transformations` (`BallImaginaries.Ball`, closed and open discs identified by their
point sets), definable over the base when the full preimages of the set on the real codes of the
two charts are definable (`FamilyDefinableBase`). A map `π` from such a set `O` to `Γ^l` is
definable over `S` when its graph is; the proof only uses the consequence that each fibre
`{D ∈ O | π D = γ}` is definable over `S⟨γ⟩` (`Setting.extendGamma`), which is the hypothesis
stated here. This hypothesis is implied by the definability of the graph, so the statement
below is at least as strong as Lemma 3.1.

The statement is proved for any definable family of pairwise disjoint balls (`lemma_3_1`), and
specialized to `𝔐`-cosets and `𝒪`-cosets (`lemma_3_1_MM`, `lemma_3_1_OO`).

Proof. Each fibre of `π` is a finite family of balls definable
over the `(VF, Γ)`-generated base `S⟨γ⟩`; by `special_transformations` (the step of its
Lemma 3.13 that every ball of the family contains a point algebraic over the base,
`BallImaginaries.finite_family_algebraic_points`) each ball of the fibre contains a point of
`VF` algebraic over `S⟨γ⟩`, hence over `S` since `Γ`-names do not enlarge the `VF`-part of the
algebraic closure (`algebraic_vf_iff_real`, which is Lemma 3.3 of that paper). Every code of a
ball of `O` thus lies in a set of codes `{q | ball(q) meets F}` with `F` finite and definable
over `S`; these sets are definable over a small base, and by saturation finitely many of them
cover the definable set of codes of `O` (`Saturated.definable_finite_subcover_tuple`). So every
ball of `O` meets one finite set `F₀`, and since the balls are pairwise disjoint, `O` is finite.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.BallImaginaries
open FourierSection2 FourierSection2.Setting

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Every ball of a finite fibre `{D ∈ O | π D = γ}` definable over `S⟨γ⟩` meets a finite set of
real elements definable over `S`. -/
theorem ball_meets_algebraic (S : Setting M) {l : ℕ} (O : Set (Ball M))
    (π : Ball M → (Fin l → Values.Gamma (M := M)))
    (hπdef : ∀ γ, FamilyDefinableBase (S.extendGamma γ).base {D ∈ O | π D = γ})
    (hπfin : ∀ γ, {D ∈ O | π D = γ}.Finite) (D : Ball M) (hD : D ∈ O) :
    ∃ F : Set M, (S.base.real).Definable₁ LRV F ∧ F.Finite ∧ ∃ x ∈ F, x ∈ underlying D := by
  let γ := π D
  let S' := S.extendGamma γ
  have hsmall : Cardinal.mk S'.base.real < S'.C.κ := S'.C.small
  obtain ⟨x, hxalg, hxD⟩ := BallImaginaries.finite_family_algebraic_points
    (le_of_lt S'.C.uncountable) S'.C.saturated S'.C.model00 S'.base hsmall S'.generated
    {E ∈ O | π E = γ} (hπfin γ) (hπdef γ) ⟨D, hD, rfl⟩
  have h1 : AlgebraicAtBase (⟨S.base.real ∪ ∅, S.base.gamma ∪ Set.range γ⟩ : Base (M := M))
      .vf x.val :=
    (AlgebraicAtBase.closureBase_iff _ _ _).mp hxalg
  have h2 := (algebraic_vf_iff_real _ x).mp h1
  obtain ⟨F, hF, hFfin, hxF⟩ := h2.raw_finite_witness
  refine ⟨F, ?_, hFfin, x.val, hxF, hxD⟩
  have he : S.base.real ∪ (∅ : Set M) = S.base.real := Set.union_empty _
  rw [he] at hF
  exact hF

omit [M ⊨ Axioms.ACVF] in
/-- **Finite hitting set in one chart.** If every code of a definable set of codes `P` (over a
small set `T` containing `R`) names a ball meeting a finite `R`-definable set, then one finite set
meets all of these balls. -/
theorem chart_finite_hitting {κ : Cardinal} (hs : Saturated M κ) (T R : Set M) (hRT : R ⊆ T)
    (hT : Cardinal.mk T < κ) {n : ℕ} (P : Set (Fin n → M)) (hP : T.Definable LRV P)
    (ball : (Fin n → M) → Set M)
    (hball : T.Definable LRV {z : Fin n ⊕ Fin 1 → M | z (.inr 0) ∈ ball (z ∘ Sum.inl)})
    (hhit : ∀ q ∈ P, ∃ F : Set M, R.Definable₁ LRV F ∧ F.Finite ∧ ∃ x ∈ F, x ∈ ball q) :
    ∃ F₀ : Set M, F₀.Finite ∧ ∀ q ∈ P, ∃ x ∈ F₀, x ∈ ball q := by
  classical
  let hitSet (F : Set M) : Set (Fin n → M) := {q | ∃ x ∈ F, x ∈ ball q}
  let C : Set (Set (Fin n → M)) :=
    {c | ∃ F : Set M, R.Definable₁ LRV F ∧ F.Finite ∧ c = hitSet F}
  have hC : ∀ c ∈ C, T.Definable LRV c := by
    rintro c ⟨F, hF, -, rfl⟩
    have hF' : T.Definable LRV {x : Fin 1 → M | x 0 ∈ F} := hF.mono hRT
    have h1 : T.Definable LRV {z : Fin n ⊕ Fin 1 → M | z (.inr 0) ∈ F} :=
      hF'.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : Fin n ⊕ Fin 1))
    have h2 := (h1.inter hball).exists_of_finite
    convert h2 using 1
    ext q
    constructor
    · rintro ⟨x, hxF, hxb⟩
      refine ⟨fun _ => x, hxF, ?_⟩
      change x ∈ ball (Sum.elim q (fun _ : Fin 1 => x) ∘ Sum.inl)
      rw [Sum.elim_comp_inl]
      exact hxb
    · rintro ⟨y, h1, h2⟩
      refine ⟨y 0, h1, ?_⟩
      have h2' : y 0 ∈ ball (Sum.elim q y ∘ Sum.inl) := h2
      rw [Sum.elim_comp_inl] at h2'
      exact h2'
  have hcov : ∀ q ∈ P, ∃ c ∈ C, q ∈ c := by
    intro q hq
    obtain ⟨F, hF, hFfin, x, hxF, hxb⟩ := hhit q hq
    exact ⟨hitSet F, ⟨F, hF, hFfin, rfl⟩, x, hxF, hxb⟩
  obtain ⟨C₀, hC₀fin, hC₀sub, hC₀cov⟩ :=
    hs.definable_finite_subcover_tuple T hT P hP C hC hcov
  have hpick : ∀ c : C₀, ∃ F : Set M, F.Finite ∧ c.val = hitSet F := fun c => by
    obtain ⟨F, -, hFfin, he⟩ := hC₀sub c.property
    exact ⟨F, hFfin, he⟩
  choose Fc hFcfin hFc using hpick
  have : Finite C₀ := hC₀fin.to_subtype
  refine ⟨⋃ c : C₀, Fc c, Set.finite_iUnion hFcfin, ?_⟩
  intro q hq
  obtain ⟨c, hc, hqc⟩ := hC₀cov q hq
  have hqc' : q ∈ hitSet (Fc ⟨c, hc⟩) := by
    rw [← hFc ⟨c, hc⟩]
    exact hqc
  obtain ⟨x, hxF, hxb⟩ := hqc'
  exact ⟨x, Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hxF⟩, hxb⟩

/-- The real base of a setting together with a finite tuple is small. -/
theorem small_union_tuple (S : Setting M) {k : ℕ} (u : Fin k → M) :
    Cardinal.mk (S.base.real ∪ Set.range u : Set M) < S.C.κ :=
  (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt S.C.uncountable.le S.C.small (S.finite_small u))

omit [M ⊨ Axioms.ACVF] in
/-- Ball membership in the open chart, in the form used by `chart_finite_hitting`. -/
theorem open_membership_definable (T : Set M) :
    T.Definable LRV {z : Fin 2 ⊕ Fin 1 → M |
      z (.inr 0) ∈ OpenBallCodes.rawBall (z ∘ Sum.inl)} := by
  let e : Fin 3 → Fin 2 ⊕ Fin 1 := Fin.lastCases (Sum.inr 0) (fun i => Sum.inl i)
  have h := (OpenBallCodes.membership_raw_definable T).preimage_comp e
  convert h using 1
  ext z
  have hl : (z ∘ e) (Fin.last 2) = z (.inr 0) := by
    change z (e (Fin.last 2)) = _
    simp only [e, Fin.lastCases_last]
  have hi : Fin.init (z ∘ e) = z ∘ Sum.inl := by
    funext i
    change z (e (Fin.castSucc i)) = z (Sum.inl i)
    simp only [e, Fin.lastCases_castSucc]
  change _ ↔ (z ∘ e) (Fin.last 2) ∈ OpenBallCodes.rawBall (Fin.init (z ∘ e))
  rw [hl, hi]
  exact Iff.rfl

/-- **Lemma 3.1, general form.** Let `O` be a family of pairwise disjoint balls definable over
`S`, and `π : O → Γ^l` a map whose fibres are finite and definable over `S⟨γ⟩`. Then `O` is
finite. -/
theorem lemma_3_1 (S : Setting M) {l : ℕ} (O : Set (Ball M))
    (hO : FamilyDefinableBase S.base O)
    (hdisj : O.Pairwise (fun D E => Disjoint (underlying D) (underlying E)))
    (π : Ball M → (Fin l → Values.Gamma (M := M)))
    (hπdef : ∀ γ, FamilyDefinableBase (S.extendGamma γ).base {D ∈ O | π D = γ})
    (hπfin : ∀ γ, {D ∈ O | π D = γ}.Finite) : O.Finite := by
  classical
  have hhitD := ball_meets_algebraic S O π hπdef hπfin
  -- the closed chart
  obtain ⟨kc, tc, htc⟩ := hO.1.specialize
  obtain ⟨Fc, hFcfin, hFc⟩ := chart_finite_hitting S.C.saturated _ S.base.real
    Set.subset_union_left (small_union_tuple S (rawTuple tc)) _ htc.raw_definable
    ClosedBallCodes.rawBall (ClosedClassCodes.rawBall_definable _) (by
      rintro q ⟨hq, hqO⟩
      exact hhitD _ hqO)
  -- the open chart
  obtain ⟨ko, tO, hto⟩ := hO.2.specialize
  obtain ⟨Fo, hFofin, hFo⟩ := chart_finite_hitting S.C.saturated _ S.base.real
    Set.subset_union_left (small_union_tuple S (rawTuple tO)) _ hto.raw_definable
    OpenBallCodes.rawBall (open_membership_definable _) (by
      rintro q ⟨hq, hqO⟩
      exact hhitD _ hqO)
  -- every ball of `O` meets `Fc ∪ Fo`
  have hmeet : ∀ D ∈ O, ∃ x ∈ Fc ∪ Fo, x ∈ underlying D := by
    intro D hD
    obtain ⟨c, hc⟩ := Quotient.exists_rep D
    cases c with
    | inl Cb =>
      obtain ⟨⟨t, ht⟩, hrep⟩ := Quotient.exists_rep Cb
      have hDe : D = ofClosed (Quotient.mk _ ⟨t, ht⟩) := by
        rw [← hc, hrep]; rfl
      have htP : t ∈ ClosedBallCodes.pullback (closedFamily O) := by
        refine ⟨ht, ?_⟩
        change ofClosed (Quotient.mk _ ⟨t, ht⟩) ∈ O
        rw [← hDe]; exact hD
      obtain ⟨x, hx, hxb⟩ := hFc t htP
      refine ⟨x, Or.inl hx, ?_⟩
      rw [hDe]; exact hxb
    | inr Ob =>
      obtain ⟨⟨q, hq⟩, hrep⟩ := Quotient.exists_rep Ob
      have hDe : D = ofOpen (Quotient.mk _ ⟨q, hq⟩) := by
        rw [← hc, hrep]; rfl
      have hqP : q ∈ OpenBallCodes.pullback (openFamily O) := by
        refine ⟨hq, ?_⟩
        change ofOpen (Quotient.mk _ ⟨q, hq⟩) ∈ O
        rw [← hDe]; exact hD
      obtain ⟨x, hx, hxb⟩ := hFo q hqP
      refine ⟨x, Or.inr hx, ?_⟩
      rw [hDe]; exact hxb
  choose g hgF hgD using hmeet
  have : Finite ↥(Fc ∪ Fo) := (hFcfin.union hFofin).to_subtype
  let f : O → ↥(Fc ∪ Fo) := fun D => ⟨g D.1 D.2, hgF D.1 D.2⟩
  have hf : Function.Injective f := by
    rintro ⟨D, hD⟩ ⟨E, hE⟩ he
    have he' : g D hD = g E hE := congrArg Subtype.val he
    apply Subtype.ext
    by_contra hne
    have hgE : g D hD ∈ underlying E := by rw [he']; exact hgD E hE
    exact Set.disjoint_left.mp (hdisj hD hE hne) (hgD D hD) hgE
  have : Finite O := Finite.of_injective f hf
  exact Set.toFinite O

/-! ### Families of cosets -/

/-- `D` is a coset `a + G` of a set `G ⊆ VF`, as a set of real elements. -/
def IsCosetOf (G : Set (VFType (M := M))) (D : Ball M) : Prop :=
  ∃ a : VFType (M := M), underlying D = {y : M | ∃ x : VFType (M := M), x - a ∈ G ∧ x.val = y}

/-- Cosets of a set closed under subtraction are pairwise disjoint or equal. -/
theorem cosets_pairwise_disjoint (G : Set (VFType (M := M)))
    (hG : ∀ x y, x ∈ G → y ∈ G → x - y ∈ G) (O : Set (Ball M))
    (hO : ∀ D ∈ O, IsCosetOf G D) :
    O.Pairwise (fun D E => Disjoint (underlying D) (underlying E)) := by
  intro D hD E hE hne
  obtain ⟨a, ha⟩ := hO D hD
  obtain ⟨b, hb⟩ := hO E hE
  rw [Set.disjoint_left]
  intro y hyD hyE
  apply hne
  apply underlying_injective
  rw [ha] at hyD ⊢
  rw [hb] at hyE ⊢
  obtain ⟨x, hx, hxy⟩ := hyD
  obtain ⟨x', hx', hxx'⟩ := hyE
  have hxe : x' = x := Subtype.ext (hxx'.trans hxy.symm)
  have hx1 : x - a ∈ G := hx
  have hx2 : x - b ∈ G := by rw [← hxe]; exact hx'
  have hab : a - b ∈ G := by
    have h := hG _ _ hx2 hx1
    have he : x - b - (x - a) = a - b := by abel
    rwa [he] at h
  have hba : b - a ∈ G := by
    have h := hG _ _ hx1 hx2
    have he : x - a - (x - b) = b - a := by abel
    rwa [he] at h
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, ?_, rfl⟩
    have hw' : w - a ∈ G := hw
    have h := hG _ _ hw' hba
    have he : w - a - (b - a) = w - b := by abel
    rw [he] at h
    exact h
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, ?_, rfl⟩
    have hw' : w - b ∈ G := hw
    have h := hG _ _ hw' hab
    have he : w - b - (a - b) = w - a := by abel
    rw [he] at h
    exact h

open SpecialTransformations.Section4 SpecialTransformations.Section9 DiamondIntegral.Section2
  DiamondIntegral.Section6 in
theorem sub_mem_ooSet {x y : VFType (M := M)} (hx : x ∈ ooSet) (hy : y ∈ ooSet) : x - y ∈ ooSet := by
  rw [sub_eq_add_neg]
  have hy' : -y ∈ ooSet := neg_mem_ooSet hy
  show (1 : Values.Gamma (M := M)).val ≤ vfValue (x + -y)
  exact le_trans (le_min hx hy') (DiamondIntegral.Section7.Lemma720.min_le_vfValue_add modelValued_compatible x (-y))

/-- **Lemma 3.1 for `Ω = VF/𝔐`.** A definable set `O` of `𝔐`-cosets with a definable
finite-to-one map to `Γ^l` is finite. -/
theorem lemma_3_1_MM (S : Setting M) {l : ℕ} (O : Set (Ball M))
    (hO : FamilyDefinableBase S.base O) (hcos : ∀ D ∈ O, IsCosetOf mmSet D)
    (π : Ball M → (Fin l → Values.Gamma (M := M)))
    (hπdef : ∀ γ, FamilyDefinableBase (S.extendGamma γ).base {D ∈ O | π D = γ})
    (hπfin : ∀ γ, {D ∈ O | π D = γ}.Finite) : O.Finite :=
  lemma_3_1 S O hO (cosets_pairwise_disjoint mmSet (fun _ _ hx hy => sub_mem_mmSet hx hy) O hcos)
    π hπdef hπfin

/-- **Lemma 3.1 for `VF/𝒪`.** A definable set `O` of `𝒪`-cosets with a definable finite-to-one
map to `Γ^l` is finite. -/
theorem lemma_3_1_OO (S : Setting M) {l : ℕ} (O : Set (Ball M))
    (hO : FamilyDefinableBase S.base O) (hcos : ∀ D ∈ O, IsCosetOf ooSet D)
    (π : Ball M → (Fin l → Values.Gamma (M := M)))
    (hπdef : ∀ γ, FamilyDefinableBase (S.extendGamma γ).base {D ∈ O | π D = γ})
    (hπfin : ∀ γ, {D ∈ O | π D = γ}.Finite) : O.Finite :=
  lemma_3_1 S O hO (cosets_pairwise_disjoint ooSet (fun _ _ hx hy => sub_mem_ooSet hx hy) O hcos)
    π hπdef hπfin

end FourierSection3.Bdd
