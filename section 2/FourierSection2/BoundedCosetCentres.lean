import FourierSection2.BoundedRVCode
import Section3.GammaClosedBallCenters

/-!
# Definable centres of finitely many cosets of `𝒪`

Let `D ⊆ VF` be a finite union of cosets of `𝒪`, definable over the base. Then there is a set
`E ⊆ D`, definable over the base, which is a finite union of cosets of `𝔪` and meets every coset
of `𝒪` in `D` in exactly one coset of `𝔪` (`exists_coset_centres`, `Setting.exists_coset_centres`).

The cosets of `𝒪` in `D` form a finite family of closed balls. It is definable over the base in
the coding of closed balls of *Special transformations* (`cosetFamily`, `pullback_cosetFamily`),
so Lemma 3.10 there (`lemma_3_10_gamma_base`) gives a centre in each ball, with graph definable
over the base. `E` is the union of the cosets of `𝔪` of these centres.

Also:

* `minkowski_definable`: the sum `E + E'` of two definable subsets of `VF` is definable.
* `exists_coset_centres_hull`: for a definable `D` that lies in finitely many cosets of `𝒪`, a
  definable finite union `E` of cosets of `𝔪`, inside `D + 𝒪`, with exactly one coset of `𝔪` in
  `x + 𝒪` for every `x ∈ D`. One cannot ask for `E ⊆ D` here: if `a` is a unit of the base whose
  residue is not a square in the residue field of the base, then `D = {x : v(x² - a) > 0}` is
  definable and is the union of two cosets of `𝔪` in `𝒪` that are conjugate over the base, so its
  only definable subsets that are unions of cosets of `𝔪` are `∅` and `D`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section7 DiamondIntegral.Section7.LiftClasses

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- A point of `VF` from a raw element. -/
def mkVF (w : M) (h : iVF w) : VF M := ⟨w, h⟩

/-! ### Membership in `𝒪` -/

theorem oo_add {a b : VF M} (ha : (1 : Gamma M).val ≤ vfValue a) (hb : (1 : Gamma M).val ≤ vfValue b) :
    (1 : Gamma M).val ≤ vfValue (a + b) :=
  (ooSubgroup : AddSubgroup (VF M)).add_mem ha hb

theorem oo_sub {a b : VF M} (ha : (1 : Gamma M).val ≤ vfValue a) (hb : (1 : Gamma M).val ≤ vfValue b) :
    (1 : Gamma M).val ≤ vfValue (a - b) :=
  (ooSubgroup : AddSubgroup (VF M)).sub_mem ha hb

theorem oo_zero : (1 : Gamma M).val ≤ vfValue (0 : VF M) := (ooSubgroup : AddSubgroup (VF M)).zero_mem

theorem oo_one : (1 : Gamma M).val ≤ vfValue (1 : VF M) := le_of_eq Values.vf_value_one.symm

theorem oo_comm {a b : VF M} (h : (1 : Gamma M).val ≤ vfValue (a - b)) :
    (1 : Gamma M).val ≤ vfValue (b - a) :=
  le_of_le_of_eq h (vfValue_sub_comm a b)

theorem value_le_zero (b : VF M) : vfValue b ≤ vfValue (0 : VF M) := by
  have h := vfValue_min_le_sub b b
  rwa [min_self, sub_self] at h

/-! ### Codes of closed balls -/

/-- Membership in a coded closed ball with a nonzero flag. -/
theorem mem_rawBall_iff (t : Fin 3 → M) (ht : ∀ i, iVF (t i)) (hflag : t 2 ≠ iVFZero) (x : VF M) :
    x.val ∈ ClosedBallCodes.rawBall t ↔
      vfValue (mkVF (t 1) (ht 1)) ≤ vfValue (x - (mkVF (t 0) (ht 0))) := by
  rw [ClosedBallCodes.rawBall, Set.mem_ofPred_eq, ClosedBallCodes.body_realize, and_iff_right ht,
    and_iff_right x.property, or_iff_right hflag]
  have hd : (x - (mkVF (t 0) (ht 0))).val = iVFAdd x.val (iVFNeg (t 0)) := by
    rw [sub_eq_add_neg]
    rfl
  rw [← hd]
  exact (Values.vrv_le_iff (rv M (mkVF (t 1) (ht 1))) (rv M (x - (mkVF (t 0) (ht 0))))).symm

omit [M ⊨ Axioms.ACVF] in
theorem rawBall_vf (t : Fin 3 → M) (w : M) (h : w ∈ ClosedBallCodes.rawBall t) : iVF w := h.2.1

omit [M ⊨ Axioms.ACVF] in
theorem underlying_vf (C : ClosedBallCodes.ClosedBall M) (w : M) (h : w ∈ ClosedBallCodes.underlying C) :
    iVF w := by
  induction C using Quotient.inductionOn with
  | h t => exact rawBall_vf t.val w h

/-- The code of the coset `x + 𝒪`. -/
def ooCode (x : VF M) : Fin 3 → M := ![x.val, (1 : VF M).val, (1 : VF M).val]

theorem ooCode_vf (x : VF M) : ∀ i, iVF (ooCode x i) := by
  intro i
  fin_cases i
  · exact x.property
  · exact (1 : VF M).property
  · exact (1 : VF M).property

theorem ooCode_flag (x : VF M) : ooCode x 2 ≠ iVFZero := by
  intro h
  have e : (1 : VF M) = 0 := Subtype.ext h
  exact one_ne_zero e

/-- The points of the coded ball of `x + 𝒪`. -/
theorem mem_rawBall_ooCode (x y : VF M) :
    y.val ∈ ClosedBallCodes.rawBall (ooCode x) ↔ (1 : Gamma M).val ≤ vfValue (y - x) := by
  rw [mem_rawBall_iff (ooCode x) (ooCode_vf x) (ooCode_flag x) y]
  have e : vfValue (mkVF (ooCode x 1) (ooCode_vf x 1)) = (1 : Gamma M).val := Values.vf_value_one
  have e0 : mkVF (ooCode x 0) (ooCode_vf x 0) = x := Subtype.ext rfl
  rw [e, e0]

/-- The class of the code of `x + 𝒪`. -/
def ooBall (x : VF M) : ClosedBallCodes.ClosedBall M :=
  Quotient.mk _ (⟨ooCode x, ooCode_vf x⟩ : ClosedBallCodes.Code M)

theorem mem_underlying_ooBall (x y : VF M) :
    y.val ∈ ClosedBallCodes.underlying (ooBall x) ↔ (1 : Gamma M).val ≤ vfValue (y - x) :=
  mem_rawBall_ooCode x y

theorem rawBall_ooCode_eq {x x' : VF M} (h : (1 : Gamma M).val ≤ vfValue (x - x')) :
    ClosedBallCodes.rawBall (ooCode x) = ClosedBallCodes.rawBall (ooCode x') := by
  ext w
  constructor
  · intro hw
    have hvf := rawBall_vf _ w hw
    have h1 := (mem_rawBall_ooCode x (mkVF w hvf)).mp hw
    refine (mem_rawBall_ooCode x' (mkVF w hvf)).mpr ?_
    have e : (mkVF (w) (hvf)) - x' = ((mkVF (w) (hvf)) - x) + (x - x') := by ring
    rw [e]
    exact oo_add h1 h
  · intro hw
    have hvf := rawBall_vf _ w hw
    have h1 := (mem_rawBall_ooCode x' (mkVF w hvf)).mp hw
    refine (mem_rawBall_ooCode x (mkVF w hvf)).mpr ?_
    have e : (mkVF (w) (hvf)) - x = ((mkVF (w) (hvf)) - x') - (x - x') := by ring
    rw [e]
    exact oo_sub h1 h

theorem ooBall_eq {x x' : VF M} (h : (1 : Gamma M).val ≤ vfValue (x - x')) : ooBall x = ooBall x' :=
  Quotient.sound (rawBall_ooCode_eq h)

/-- The family of the cosets of `𝒪` in `D`. -/
def cosetFamily (D : Set (VF M)) : Set (ClosedBallCodes.ClosedBall M) := {C | ∃ x ∈ D, C = ooBall x}

/-- The codes of the cosets of `𝒪` in `D`: flag nonzero, radius of value `1`, centre in `D`. -/
theorem pullback_cosetFamily (D : Set (VF M))
    (hinv : ∀ x y : VF M, x ∈ D → (1 : Gamma M).val ≤ vfValue (y - x) → y ∈ D)
    (hnt : ∃ e : VF M, vfValue e < (1 : Gamma M).val) :
    ClosedBallCodes.pullback (cosetFamily D) =
      ((SpecialTransformations.Section8.vfRawUniverse 3 ∩ {t : Fin 3 → M | t 2 = iVFZero}ᶜ) ∩
        (fun t : Fin 3 → M => t ∘ (fun _ : Fin 1 => (1 : Fin 3))) ⁻¹' (vfValues '' sphereSet (1 : Gamma M))) ∩
        (fun t : Fin 3 → M => t ∘ (fun _ : Fin 1 => (0 : Fin 3))) ⁻¹' (vfValues '' {a : Fin 1 → VF M | a 0 ∈ D}) := by
  ext t
  constructor
  · rintro ⟨ht, x, hxD, hC⟩
    have hball : ClosedBallCodes.rawBall t = ClosedBallCodes.rawBall (ooCode x) := Quotient.exact hC
    have hflag : t 2 ≠ iVFZero := by
      intro h2
      obtain ⟨e, he⟩ := hnt
      have hmem : (x + e).val ∈ ClosedBallCodes.rawBall t :=
        ⟨ht, (x + e).property, (ClosedBallCodes.body_realize t (x + e).val).mpr (Or.inl h2)⟩
      rw [hball] at hmem
      have h1 := (mem_rawBall_ooCode x (x + e)).mp hmem
      rw [add_sub_cancel_left] at h1
      exact not_le_of_gt he h1
    have key : ∀ y : VF M, vfValue (mkVF (t 1) (ht 1)) ≤ vfValue (y - (mkVF (t 0) (ht 0))) ↔
        (1 : Gamma M).val ≤ vfValue (y - x) := fun y =>
      (mem_rawBall_iff t ht hflag y).symm.trans ((Set.ext_iff.mp hball y.val).trans (mem_rawBall_ooCode x y))
    have hax : (1 : Gamma M).val ≤ vfValue ((mkVF (t 0) (ht 0)) - x) := by
      refine (key _).mp ?_
      rw [sub_self]
      exact value_le_zero _
    have hb1 : vfValue (mkVF (t 1) (ht 1)) ≤ (1 : Gamma M).val := by
      have h1 : (1 : Gamma M).val ≤ vfValue (((mkVF (t 0) (ht 0)) + 1) - x) := by
        have e : ((mkVF (t 0) (ht 0)) + 1) - x = ((mkVF (t 0) (ht 0)) - x) + 1 := by ring
        rw [e]
        exact oo_add hax oo_one
      have h2 := (key _).mpr h1
      rw [add_sub_cancel_left] at h2
      exact le_of_le_of_eq h2 Values.vf_value_one
    have hb2 : (1 : Gamma M).val ≤ vfValue (mkVF (t 1) (ht 1)) := by
      have h1 : (1 : Gamma M).val ≤ vfValue (((mkVF (t 0) (ht 0)) + (mkVF (t 1) (ht 1))) - x) := by
        refine (key _).mp ?_
        rw [add_sub_cancel_left]
      have e : (mkVF (t 1) (ht 1)) =
          (((mkVF (t 0) (ht 0)) + (mkVF (t 1) (ht 1))) - x) - ((mkVF (t 0) (ht 0)) - x) := by ring
      rw [e]
      exact oo_sub h1 hax
    refine ⟨⟨⟨ht, hflag⟩, ⟨fun _ => (mkVF (t 1) (ht 1)), le_antisymm hb1 hb2, ?_⟩⟩,
      ⟨fun _ => (mkVF (t 0) (ht 0)), hinv x _ hxD hax, ?_⟩⟩
    · funext l
      rfl
    · funext l
      rfl
  · rintro ⟨⟨⟨ht, hflag⟩, ⟨s, hs, es⟩⟩, ⟨a, haD, ea⟩⟩
    have ht' : ∀ i, iVF (t i) := ht
    refine ⟨ht', a 0, haD, Quotient.sound ?_⟩
    have e0 : (mkVF (t 0) (ht' 0)) = a 0 := Subtype.ext (congrFun ea 0).symm
    have e1 : (mkVF (t 1) (ht' 1)) = s 0 := Subtype.ext (congrFun es 0).symm
    have hs' : vfValue (s 0) = (1 : Gamma M).val := hs
    show ClosedBallCodes.rawBall t = ClosedBallCodes.rawBall (ooCode (a 0))
    ext w
    constructor
    · intro hw
      have hvf := rawBall_vf _ w hw
      have h1 := (mem_rawBall_iff t ht' hflag (mkVF w hvf)).mp hw
      rw [e0, e1, hs'] at h1
      exact (mem_rawBall_ooCode (a 0) (mkVF w hvf)).mpr h1
    · intro hw
      have hvf := rawBall_vf _ w hw
      have h1 := (mem_rawBall_ooCode (a 0) (mkVF w hvf)).mp hw
      refine (mem_rawBall_iff t ht' hflag (mkVF w hvf)).mpr ?_
      rw [e0, e1, hs']
      exact h1

/-! ### Definability -/

section Definable

variable {S : Set M}

/-- A set of points of `VFⁿ` that is definable in the mixed space has a definable set of codes. -/
theorem vf_definable_of_mixed {n : ℕ} {X : Set (Fin n → VF M)}
    (h : (rawMixedSpace (M := M) n 0).Definable S {p | p.1 ∈ X}) : S.Definable LRV (vfValues '' X) := by
  have h' : S.Definable LRV ((rawMixedSpace (M := M) n 0).preimage {p | p.1 ∈ X}) := h
  have h2 := h'.image_comp (Sum.inl : Fin n → Fin n ⊕ Fin 0)
  convert h2 using 1
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mixedValues ((x, Fin.elim0) : Mixed M n 0), ⟨mixedValues_mem_domain _, ?_⟩, rfl⟩
    rw [decode_mixedValues]
    exact hx
  · rintro ⟨z, ⟨hz, hp⟩, rfl⟩
    exact ⟨((rawMixedSpace (M := M) n 0).decode ⟨z, hz⟩).1, hp,
      funext fun i => congrFun (mixedValues_decode (M := M) ⟨z, hz⟩) (Sum.inl i)⟩

variable (hc : CanonicalStructure.IsCanonical (M := M))

include hc in
/-- The codes of the cosets of `𝒪` in a definable `D` form a definable set. -/
theorem pullback_cosetFamily_definable (D : Set (VF M)) (h0 : (0 : VF M).val ∈ S)
    (hinv : ∀ x y : VF M, x ∈ D → (1 : Gamma M).val ≤ vfValue (y - x) → y ∈ D)
    (hnt : ∃ e : VF M, vfValue e < (1 : Gamma M).val)
    (hD : S.Definable LRV (vfValues '' {a : Fin 1 → VF M | a 0 ∈ D})) :
    S.Definable LRV (ClosedBallCodes.pullback (cosetFamily D)) := by
  rw [pullback_cosetFamily D hinv hnt]
  have hflag : S.Definable LRV {t : Fin 3 → M | t 2 = iVFZero} :=
    (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ h0)
  exact (((SpecialTransformations.Section8.vfRawUniverse_definable S 3).inter hflag.compl).inter
    ((sphereSet_definable (gammaNamed_one hc S)).preimage_comp _)).inter (hD.preimage_comp _)

end Definable

/-! ### The centres -/

section Centres

variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable (T : LRV.Substructure M)

include hc h00 in
/-- **Definable centres of finitely many cosets of `𝒪`.** -/
theorem exists_coset_centres (h0 : (0 : VF M).val ∈ (T : Set M))
    (hnt : ∃ e : VF M, vfValue e < (1 : Gamma M).val) (D : Set (VF M))
    (hfin : ∃ Fs : Finset (VF M), ∀ x, x ∈ D ↔ ∃ c₀ ∈ Fs, (1 : Gamma M).val ≤ vfValue (x - c₀))
    (hdef : (rawMixedSpace (M := M) 1 0).Definable (T : Set M) {p : Mixed M 1 0 | p.1 0 ∈ D}) :
    ∃ E : Set (VF M),
      (rawMixedSpace (M := M) 1 0).Definable (T : Set M) {p : Mixed M 1 0 | p.1 0 ∈ E} ∧
      (∃ Cs : Finset (VF M), ∀ y, y ∈ E ↔ ∃ c ∈ Cs, (1 : Gamma M).val < vfValue (y - c)) ∧
      E ⊆ D ∧
      ∀ x ∈ D, ∃ c : VF M, ((T : Set M) ∪ {x.val}).Definable₁ LRV {c.val} ∧ ∀ y,
        (y ∈ E ∧ (1 : Gamma M).val ≤ vfValue (y - x)) ↔ (1 : Gamma M).val < vfValue (y - c) := by
  obtain ⟨Fs, hFs⟩ := hfin
  have hinv : ∀ x y : VF M, x ∈ D → (1 : Gamma M).val ≤ vfValue (y - x) → y ∈ D := by
    intro x y hx hyx
    obtain ⟨c₀, hc₀, hxc⟩ := (hFs x).mp hx
    refine (hFs y).mpr ⟨c₀, hc₀, ?_⟩
    have e : y - c₀ = (y - x) + (x - c₀) := by ring
    rw [e]
    exact oo_add hyx hxc
  have hDdef : (T : Set M).Definable LRV (vfValues '' {a : Fin 1 → VF M | a 0 ∈ D}) :=
    vf_definable_of_mixed (X := {a : Fin 1 → VF M | a 0 ∈ D}) hdef
  have hAfin : (cosetFamily D).Finite := by
    refine ((Fs.image ooBall).finite_toSet).subset ?_
    rintro C ⟨x, hxD, rfl⟩
    obtain ⟨c₀, hc₀, hxc⟩ := (hFs x).mp hxD
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c₀, hc₀, (ooBall_eq hxc).symm⟩)
  have hAdef : DefinableOverBase (BT T) (fun _ => .vf) (ClosedBallCodes.pullback (cosetFamily D)) :=
    (RealBase.real_base_iff hc).mpr ⟨pullback_cosetFamily_definable hc D h0 hinv hnt hDdef,
      fun t ht i => ht.1 i⟩
  obtain ⟨f, hfmem, hfgraph⟩ := lemma_3_10_gamma_base h00 (BT T) (cosetFamily D) hAfin hAdef
  have hfvf : ∀ B : cosetFamily D, iVF (f B) := fun B => underlying_vf B.val (f B) (hfmem B)
  let cen : cosetFamily D → VF M := fun B => ⟨f B, hfvf B⟩
  have hcen : ∀ (B : cosetFamily D) (x : VF M), B.val = ooBall x → (1 : Gamma M).val ≤ vfValue (cen B - x) := by
    intro B x hB
    have h := hfmem B
    rw [hB] at h
    exact (mem_underlying_ooBall x (cen B)).mp h
  let Cset : Set (Fin 1 → VF M) := {c | ∃ B : cosetFamily D, f B = (c 0).val}
  have hCdef : (T : Set M).Definable LRV (vfValues '' Cset) := by
    have h := ((RealBase.real_base_iff hc).mp hfgraph).1.image_comp (fun _ : Fin 1 => Fin.last 3)
    convert h using 1
    ext w
    constructor
    · rintro ⟨c, ⟨B, hB⟩, rfl⟩
      obtain ⟨x, hxD, hBx⟩ := B.property
      refine ⟨Fin.snoc (α := fun _ => M) (ooCode x) (f B), ⟨⟨ooCode x, ooCode_vf x⟩, ?_, B, hBx.symm, ?_⟩, ?_⟩
      · exact (Fin.init_snoc (α := fun _ => M) (f B) (ooCode x)).symm
      · exact (Fin.snoc_last (α := fun _ => M) (f B) (ooCode x)).symm
      · funext l
        have hl : l = 0 := Subsingleton.elim _ _
        rw [hl]
        show Fin.snoc (α := fun _ => M) (ooCode x) (f B) (Fin.last 3) = (c 0).val
        rw [Fin.snoc_last]
        exact hB
    · rintro ⟨z, ⟨t, -, B, -, hfz⟩, rfl⟩
      refine ⟨fun _ => cen B, ⟨B, rfl⟩, ?_⟩
      funext l
      exact hfz
  let E : Set (VF M) := {y | ∃ c ∈ Cset, (1 : Gamma M).val < vfValue (y - c 0)}
  have hEdef : (rawMixedSpace (M := M) 1 0).Definable (T : Set M) {p : Mixed M 1 0 | p.1 0 ∈ E} :=
    mixed_vf_definable (X := badSet Cset (1 : Gamma M)) (badSet_definable hCdef (gammaNamed_one hc (T : Set M)))
  haveI : Finite (cosetFamily D) := hAfin.to_subtype
  have hEiff : ∀ y, y ∈ E ↔ ∃ B : cosetFamily D, (1 : Gamma M).val < vfValue (y - cen B) := by
    intro y
    constructor
    · rintro ⟨c, ⟨B, hB⟩, h⟩
      have e : c 0 = cen B := Subtype.ext hB.symm
      exact ⟨B, e ▸ h⟩
    · rintro ⟨B, h⟩
      exact ⟨fun _ => cen B, ⟨B, rfl⟩, h⟩
  have hED : E ⊆ D := by
    intro y hy
    obtain ⟨B, h⟩ := (hEiff y).mp hy
    obtain ⟨x, hxD, hBx⟩ := B.property
    refine hinv x y hxD ?_
    have e : y - x = (y - cen B) + (cen B - x) := by ring
    rw [e]
    exact oo_add h.le (hcen B x hBx)
  refine ⟨E, hEdef, ⟨(Set.finite_range cen).toFinset, fun y => ?_⟩, hED, fun x hxD => ?_⟩
  · rw [hEiff y]
    constructor
    · rintro ⟨B, h⟩
      exact ⟨cen B, (Set.Finite.mem_toFinset _).mpr ⟨B, rfl⟩, h⟩
    · rintro ⟨c, hc', h⟩
      obtain ⟨B, rfl⟩ := (Set.Finite.mem_toFinset _).mp hc'
      exact ⟨B, h⟩
  · let Bx : cosetFamily D := ⟨ooBall x, x, hxD, rfl⟩
    have hcx := hcen Bx x rfl
    have hdefc : ((T : Set M) ∪ {x.val}).Definable₁ LRV {(cen Bx).val} := by
      have hmap : ((T : Set M) ∪ {x.val}).DefinableMap LRV
          (fun z : Fin 1 → M => (fun _ : Fin 1 => iVFAdd (z 0) (iVFNeg x.val))) := by
        intro _
        refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfAdd)).comp
          (show ((T : Set M) ∪ {x.val}).DefinableMap LRV (fun z : Fin 1 → M => ![z 0, iVFNeg x.val]) from ?_)
        intro i
        fin_cases i
        · exact Set.DefinableFun.proj LRV
        · exact (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfNeg)).comp
            (show ((T : Set M) ∪ {x.val}).DefinableMap LRV (fun _ : Fin 1 → M => ![x.val]) from by
              intro i
              fin_cases i
              exact LRV.definableFun_const _ (Or.inr rfl))
      have h := (hCdef.mono (Set.subset_union_left : (T : Set M) ⊆ (T : Set M) ∪ {x.val})).inter
        ((closedDiscSet_definable (S := (T : Set M) ∪ {x.val}) (gammaNamed_one hc _)).preimage_map hmap)
      show ((T : Set M) ∪ {x.val}).Definable LRV {z : Fin 1 → M | z 0 ∈ ({(cen Bx).val} : Set M)}
      convert h using 1
      ext z
      constructor
      · intro hz
        have hz' : z 0 = (cen Bx).val := hz
        refine ⟨⟨fun _ => cen Bx, ⟨Bx, rfl⟩, funext fun l => ?_⟩, ⟨fun _ => cen Bx - x, hcx, funext fun l => ?_⟩⟩
        · have hl : l = 0 := Subsingleton.elim _ _
          rw [hl]
          exact hz'.symm
        · show (cen Bx - x).val = iVFAdd (z 0) (iVFNeg x.val)
          rw [hz']
          rfl
      · rintro ⟨⟨c', ⟨B, hB⟩, rfl⟩, ⟨d, hd, hdz⟩⟩
        have hc'B : c' 0 = cen B := Subtype.ext hB.symm
        have hd0 : cen B - x = d 0 := by
          apply Subtype.ext
          have h2 : (d 0).val = iVFAdd (c' 0).val (iVFNeg x.val) := congrFun hdz 0
          rw [h2, hc'B]
          rfl
        have hBx : (1 : Gamma M).val ≤ vfValue (cen B - x) := by
          rw [hd0]
          exact hd
        obtain ⟨x', hx'D, hBx'⟩ := B.property
        have hcx' := hcen B x' hBx'
        have hxx' : (1 : Gamma M).val ≤ vfValue (x' - x) := by
          have e : x' - x = (cen B - x) - (cen B - x') := by ring
          rw [e]
          exact oo_sub hBx hcx'
        have hBeq : B = Bx := Subtype.ext (hBx'.trans (ooBall_eq hxx'))
        show (c' 0).val = (cen Bx).val
        rw [hc'B, hBeq]
    refine ⟨cen Bx, hdefc, fun y => ?_⟩
    constructor
    · rintro ⟨hyE, hyx⟩
      obtain ⟨B, h⟩ := (hEiff y).mp hyE
      obtain ⟨x', hx'D, hBx'⟩ := B.property
      have hcx' := hcen B x' hBx'
      have hxx' : (1 : Gamma M).val ≤ vfValue (x' - x) := by
        have e : x' - x = (y - x) - ((y - cen B) + (cen B - x')) := by ring
        rw [e]
        exact oo_sub hyx (oo_add h.le hcx')
      have hB : B = Bx := Subtype.ext (hBx'.trans (ooBall_eq hxx'))
      rw [← hB]
      exact h
    · intro h
      refine ⟨(hEiff y).mpr ⟨Bx, h⟩, ?_⟩
      have e : y - x = (y - cen Bx) + (cen Bx - x) := by ring
      rw [e]
      exact oo_add h.le hcx

end Centres

end FourierSection2.Bounded

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Sums of definable sets, and centres for a set in finitely many cosets -/

section Minkowski

variable {S : Set M}

/-- The sum of two sets with definable sets of codes has a definable set of codes. -/
theorem minkowski_codes_definable {C X : Set (Fin 1 → VF M)} (hC : S.Definable LRV (vfValues '' C))
    (hX : S.Definable LRV (vfValues '' X)) :
    S.Definable LRV (vfValues '' {a : Fin 1 → VF M | ∃ c ∈ C, (fun _ : Fin 1 => a 0 - c 0) ∈ X}) := by
  have h := (((hC.preimage_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)).inter
    (hX.preimage_map (subCodes_definable S))).inter
    ((SpecialTransformations.Section8.vfRawUniverse_definable S 1).preimage_comp
      (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1))).image_comp (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1)
  convert h using 1
  ext w
  constructor
  · rintro ⟨a, ⟨c, hc, hac⟩, rfl⟩
    exact ⟨Sum.elim (vfValues c) (vfValues a),
      ⟨⟨⟨c, hc, rfl⟩, ⟨fun _ => a 0 - c 0, hac, rfl⟩⟩, fun i => (a i).property⟩, rfl⟩
  · rintro ⟨z, ⟨⟨⟨c, hc, hcz⟩, ⟨d, hd, hdz⟩⟩, hvf⟩, rfl⟩
    let a : Fin 1 → VF M := fun i => mkVF (z (.inr i)) (hvf i)
    refine ⟨a, ⟨c, hc, ?_⟩, rfl⟩
    have he : a 0 - c 0 = d 0 := by
      apply Subtype.ext
      have h1 : (c 0).val = z (.inl 0) := congrFun hcz 0
      have h2 : (d 0).val = iVFAdd (z (.inr 0)) (iVFNeg (z (.inl 0))) := congrFun hdz 0
      rw [h2, ← h1]
      rfl
    have hfun : (fun _ : Fin 1 => a 0 - c 0) = d := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [he, hi]
    rw [hfun]
    exact hd

/-- **The sum of two definable subsets of `VF` is definable.** -/
theorem minkowski_definable (E E' : Set (VF M))
    (hE : (rawMixedSpace (M := M) 1 0).Definable S {p : Mixed M 1 0 | p.1 0 ∈ E})
    (hE' : (rawMixedSpace (M := M) 1 0).Definable S {p : Mixed M 1 0 | p.1 0 ∈ E'}) :
    (rawMixedSpace (M := M) 1 0).Definable S {p : Mixed M 1 0 | ∃ y ∈ E, p.1 0 - y ∈ E'} := by
  have h := mixed_vf_definable (minkowski_codes_definable
    (vf_definable_of_mixed (X := {a : Fin 1 → VF M | a 0 ∈ E}) hE)
    (vf_definable_of_mixed (X := {a : Fin 1 → VF M | a 0 ∈ E'}) hE'))
  have e : {p : Mixed M 1 0 | ∃ y ∈ E, p.1 0 - y ∈ E'} =
      {p : Mixed M 1 0 | p.1 ∈ {a : Fin 1 → VF M | ∃ c ∈ {a : Fin 1 → VF M | a 0 ∈ E},
        (fun _ : Fin 1 => a 0 - c 0) ∈ {a : Fin 1 → VF M | a 0 ∈ E'}}} := by
    ext p
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨fun _ => y, hy, h⟩
    · rintro ⟨c, hc', h⟩
      exact ⟨c 0, hc', h⟩
  rw [e]
  exact h

end Minkowski

section Hull

variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable (T : LRV.Substructure M)

include hc h00 in
/-- **Centres for a definable set that lies in finitely many cosets of `𝒪`.** The set `E` is a
definable finite union of cosets of `𝔪`, lies in `D + 𝒪`, and has exactly one coset of `𝔪` in
`x + 𝒪` for every `x ∈ D`. -/
theorem exists_coset_centres_hull (h0 : (0 : VF M).val ∈ (T : Set M))
    (hnt : ∃ e : VF M, vfValue e < (1 : Gamma M).val) (D : Set (VF M))
    (hfin : ∃ Fs : Finset (VF M), ∀ x ∈ D, ∃ c₀ ∈ Fs, (1 : Gamma M).val ≤ vfValue (x - c₀))
    (hdef : (rawMixedSpace (M := M) 1 0).Definable (T : Set M) {p : Mixed M 1 0 | p.1 0 ∈ D}) :
    ∃ E : Set (VF M),
      (rawMixedSpace (M := M) 1 0).Definable (T : Set M) {p : Mixed M 1 0 | p.1 0 ∈ E} ∧
      (∃ Cs : Finset (VF M), ∀ y, y ∈ E ↔ ∃ c ∈ Cs, (1 : Gamma M).val < vfValue (y - c)) ∧
      (∀ y ∈ E, ∃ x ∈ D, (1 : Gamma M).val ≤ vfValue (y - x)) ∧
      ∀ x ∈ D, ∃ c : VF M, ((T : Set M) ∪ {x.val}).Definable₁ LRV {c.val} ∧ ∀ y,
        (y ∈ E ∧ (1 : Gamma M).val ≤ vfValue (y - x)) ↔ (1 : Gamma M).val < vfValue (y - c) := by
  obtain ⟨Fs, hFs⟩ := hfin
  let D' : Set (VF M) := {y | ∃ x ∈ D, (1 : Gamma M).val ≤ vfValue (y - x)}
  have hDD' : D ⊆ D' := fun x hx => ⟨x, hx, by rw [sub_self]; exact oo_zero⟩
  have hfin' : ∃ Fs' : Finset (VF M), ∀ y, y ∈ D' ↔ ∃ c₀ ∈ Fs', (1 : Gamma M).val ≤ vfValue (y - c₀) := by
    refine ⟨Fs.filter (fun c₀ => ∃ x ∈ D, (1 : Gamma M).val ≤ vfValue (x - c₀)), fun y => ?_⟩
    constructor
    · rintro ⟨x, hx, hyx⟩
      obtain ⟨c₀, hc₀, hxc⟩ := hFs x hx
      refine ⟨c₀, Finset.mem_filter.mpr ⟨hc₀, x, hx, hxc⟩, ?_⟩
      have e : y - c₀ = (y - x) + (x - c₀) := by ring
      rw [e]
      exact oo_add hyx hxc
    · rintro ⟨c₀, hc₀, hyc⟩
      obtain ⟨-, x, hx, hxc⟩ := Finset.mem_filter.mp hc₀
      refine ⟨x, hx, ?_⟩
      have e : y - x = (y - c₀) - (x - c₀) := by ring
      rw [e]
      exact oo_sub hyc hxc
  have hdef' : (rawMixedSpace (M := M) 1 0).Definable (T : Set M) {p : Mixed M 1 0 | p.1 0 ∈ D'} := by
    have h := mixed_vf_definable (minkowski_codes_definable
      (vf_definable_of_mixed (X := {a : Fin 1 → VF M | a 0 ∈ D}) hdef)
      (closedDiscSet_definable (S := (T : Set M)) (gammaNamed_one hc (T : Set M))))
    have e : {p : Mixed M 1 0 | p.1 0 ∈ D'} =
        {p : Mixed M 1 0 | p.1 ∈ {a : Fin 1 → VF M | ∃ c ∈ {a : Fin 1 → VF M | a 0 ∈ D},
          (fun _ : Fin 1 => a 0 - c 0) ∈ closedDiscSet (1 : Gamma M)}} := by
      ext p
      constructor
      · rintro ⟨x, hx, h⟩
        exact ⟨fun _ => x, hx, h⟩
      · rintro ⟨c, hc', h⟩
        exact ⟨c 0, hc', h⟩
    rw [e]
    exact h
  obtain ⟨E, hEdef, hEfin, hED, hEu⟩ := exists_coset_centres hc h00 T h0 hnt D' hfin' hdef'
  exact ⟨E, hEdef, hEfin, fun y hy => hED hy, fun x hx => hEu x (hDD' hx)⟩

end Hull

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- There is a point of `VF` outside `𝒪`. -/
theorem exists_outside_oo (S : Setting M) : ∃ e : VF M, vfValue e < (1 : Gamma M).val := by
  obtain ⟨z, hz⟩ := vfValue_surjective (M := M) (S.γ⁻¹).val
  refine ⟨z, ?_⟩
  rw [hz]
  exact (show S.γ⁻¹ < 1 from Left.inv_lt_one_iff.mpr S.hγ1)

/-- A point of `VF` that is definable over `S ∪ {x}` lies in the base of the setting `S⟨x⟩` (taken
for the reduced setting, which has the base of `S`). -/
theorem mem_extendVF_of_definable (S : Setting M) (x c : VF M)
    (h : ((S.C.base : Set M) ∪ {x.val}).Definable₁ LRV {c.val}) :
    c.val ∈ ((S.reduce.extendVF (fun _ : Fin 1 => x)).C.base : Set M) := by
  have h1 : DefinableOverBase (⟨(S.C.base : Set M) ∪ {x.val}, ∅⟩ : Base (M := M)) (fun _ : Fin 1 => SortTag.vf)
      {z : Fin 1 → M | z 0 ∈ ({c.val} : Set M)} :=
    (RealBase.real_base_iff S.hc).mpr ⟨h, fun z hz i => by
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      show iVF (z 0)
      have hz' : z 0 = c.val := hz
      rw [hz']
      exact c.property⟩
  have h2 : DefinableOverBase
      (⟨S.reduce.base.real ∪ Set.range (fun j : Fin 1 => ((fun _ : Fin 1 => x) j).val), S.reduce.base.gamma ∪ ∅⟩ :
        Base (M := M)) (fun _ : Fin 1 => SortTag.vf) {z : Fin 1 → M | z 0 ∈ ({c.val} : Set M)} :=
    h1.mono (Set.union_subset_union_right _ (by
      rintro z hz
      exact ⟨0, (Set.mem_singleton_iff.mp hz).symm⟩)) (Set.empty_subset _)
  exact ⟨.vf, h2⟩

/-- **Definable centres of finitely many cosets of `𝒪`**, over the base of a setting. Let `D` be
a finite union of cosets of `𝒪`, definable over the base. There is `E ⊆ D`, definable over the
base, a finite union of cosets of `𝔪`, that meets every coset of `𝒪` in `D` in exactly one coset
of `𝔪`. -/
theorem exists_coset_centres (S : Setting M) (D : Set (VF M))
    (hfin : ∃ Fs : Finset (VF M), ∀ x, x ∈ D ↔ ∃ c₀ ∈ Fs, (1 : Gamma M).val ≤ vfValue (x - c₀))
    (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) {p : Mixed M 1 0 | p.1 0 ∈ D}) :
    ∃ E : Set (VF M),
      (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) {p : Mixed M 1 0 | p.1 0 ∈ E} ∧
      (∃ Cs : Finset (VF M), ∀ y, y ∈ E ↔ ∃ c ∈ Cs, (1 : Gamma M).val < vfValue (y - c)) ∧
      E ⊆ D ∧
      ∀ x ∈ D, ∃ c : VF M, c.val ∈ ((S.reduce.extendVF (fun _ : Fin 1 => x)).C.base : Set M) ∧ ∀ y,
        (y ∈ E ∧ (1 : Gamma M).val ≤ vfValue (y - x)) ↔ (1 : Gamma M).val < vfValue (y - c) := by
  obtain ⟨E, h1, h2, h3, h4⟩ :=
    Bounded.exists_coset_centres S.hc S.C.model00 S.C.base S.zero_mem_base S.exists_outside_oo D hfin hdef
  refine ⟨E, h1, h2, h3, fun x hx => ?_⟩
  obtain ⟨c, hc, hy⟩ := h4 x hx
  exact ⟨c, S.mem_extendVF_of_definable x c hc, hy⟩

/-- **The sum of two subsets of `VF` definable over the base is definable over the base.** -/
theorem minkowski_definable (S : Setting M) (E E' : Set (VF M))
    (hE : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) {p : Mixed M 1 0 | p.1 0 ∈ E})
    (hE' : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) {p : Mixed M 1 0 | p.1 0 ∈ E'}) :
    (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M)
      {p : Mixed M 1 0 | ∃ y ∈ E, p.1 0 - y ∈ E'} :=
  Bounded.minkowski_definable E E' hE hE'

/-- **Centres for a definable set that lies in finitely many cosets of `𝒪`**, over the base of a
setting: a definable finite union `E` of cosets of `𝔪`, inside `D + 𝒪`, with exactly one coset of
`𝔪` in `x + 𝒪` for every `x ∈ D`. -/
theorem exists_coset_centres_hull (S : Setting M) (D : Set (VF M))
    (hfin : ∃ Fs : Finset (VF M), ∀ x ∈ D, ∃ c₀ ∈ Fs, (1 : Gamma M).val ≤ vfValue (x - c₀))
    (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) {p : Mixed M 1 0 | p.1 0 ∈ D}) :
    ∃ E : Set (VF M),
      (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) {p : Mixed M 1 0 | p.1 0 ∈ E} ∧
      (∃ Cs : Finset (VF M), ∀ y, y ∈ E ↔ ∃ c ∈ Cs, (1 : Gamma M).val < vfValue (y - c)) ∧
      (∀ y ∈ E, ∃ x ∈ D, (1 : Gamma M).val ≤ vfValue (y - x)) ∧
      ∀ x ∈ D, ∃ c : VF M, c.val ∈ ((S.reduce.extendVF (fun _ : Fin 1 => x)).C.base : Set M) ∧ ∀ y,
        (y ∈ E ∧ (1 : Gamma M).val ≤ vfValue (y - x)) ↔ (1 : Gamma M).val < vfValue (y - c) := by
  obtain ⟨E, h1, h2, h3, h4⟩ :=
    Bounded.exists_coset_centres_hull S.hc S.C.model00 S.C.base S.zero_mem_base S.exists_outside_oo D hfin hdef
  refine ⟨E, h1, h2, h3, fun x hx => ?_⟩
  obtain ⟨c, hc, hy⟩ := h4 x hx
  exact ⟨c, S.mem_extendVF_of_definable x c hc, hy⟩

end FourierSection2.Setting
