import FourierSection3.UniformLemma33
import FourierSection3.LastBoundBase

/-!
# The decomposition of Lemma 3.4, uniformly in a parameter

**Theorem** (`exists_ooDecomposition`; the second normalization in the proof of Lemma B, without
`Γ`-parameters). Let `F ∈ ifn` be an integrable representative on `VF^{m+1} × VF`, with representative `P` whose codes
are constant on the cosets of `𝔐` (`exists_mm_codes`). The set `E` of the points `(a, d)` such that the
code of some term of `P` is not constant on `d + 𝒪` at `a` is definable over `S`, invariant under
translation of `d` by `𝒪`, and for every `a` it is a finite union of cosets of `𝒪` (*Special
transformations*, Lemma 3.18, over `S⟨a⟩`, applied to the slices of the terms). The restriction
`F · 𝟙_E` is integrable and has the same class as `F` in `ifn`: outside `E` the codes of `P` are
constant on the cosets of `𝒪`, so `F - F · 𝟙_E` is `𝒪`-invariant in the last coordinate. Its support
in the last coordinate is moreover bounded by a radius of `Γ(S)` (`exists_lastBound_base`).

`exists_normal_rep` collects what Lemma B uses for a function without `Γ`-parameters: a representative
with codes constant on the cosets of `𝔐`, vanishing outside `VF^{m+1} × 𝔬(0, δ)` with `δ ∈ Γ(S)`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.BallImaginaries SpecialTransformations.Section3.CosetBallFamilies
open SpecialTransformations.Section4 (vfValues rvValues)
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaPointCode gammaPointSort vfAt subCode subCode_eq)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {m : ℕ}

/-! ### Raw definable sets as `VFSet`s -/

/-- A set of VF points definable over `S`, as a `VFSet`. -/
def rawVFSet {n : ℕ} (E : Set (Fin (n+1) → M)) (hE : DefinableOverBase S.base (fun _ => .vf) E) : VFSet S n where
  carrier := {x | vfValues x ∈ E}
  gamma := by
    have hcode : ∀ p : Point (M := M) (n+1) 0, gammaPointCode p = vfValues p.1 := by
      intro p; funext i
      show Fin.append (fun i => (vfAt p i).val) (fun i => (p.2 i).val) (Fin.castAdd 0 i) = _
      rw [Fin.append_left]; rfl
    have hsort : gammaPointSort (n+1) 0 = fun _ => SortTag.vf := by
      funext i
      show Fin.append (fun _ => SortTag.vf) (fun _ => SortTag.rv) (Fin.castAdd 0 i) = _
      rw [Fin.append_left]
    have h2 := hE.preimage_real (fun _ => SortTag.vf) (fun i : Fin ((n+1)+0) => (i : Fin (n+1)))
    change DefinableOverBase S.base (gammaPointSort (n+1) 0) (gammaPointCode '' _)
    rw [hsort]
    convert h2 using 1
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, fun i => ?_⟩
      · show gammaPointCode p ∈ E
        rw [hcode]; exact hp
      · rw [hcode]; exact (p.1 i).property
    · rintro ⟨hw, hs⟩
      refine ⟨(fun i => ⟨w i, hs i⟩, Fin.elim0), hw, ?_⟩
      rw [hcode]; rfl

/-! ### Exceptional cosets of `𝒪` -/

theorem subCode_mem_ooRaw (x y : VFType (M := M)) : subCode x.val y.val ∈ ooRaw ↔ x - y ∈ OOset := by
  rw [subCode_eq]
  constructor
  · rintro ⟨u, hu, hue⟩
    have : u = x - y := Subtype.ext hue
    rw [← this]; exact hu
  · intro h; exact ⟨_, h, rfl⟩

/-- The points `(a, d, d')` with `d - d' ∈ 𝒪` at which some term has different codes at `(a, d)` and
`(a, d')`. -/
def ooBadTriples (L : List (S.AnyRep (m+1))) : Set (Fin (m+1+1+1) → M) :=
  {v | v ∈ sortedUniverse (fun _ => .vf) ∧ (∃ j : Fin L.length, v ∘ rfPair m ∉ codeEqSet S (L.get j).2) ∧
    subCode (v (Fin.castSucc (Fin.last _))) (v (Fin.last _)) ∈ ooRaw}

/-- **The exceptional points** `(a, d)`: some term has non-constant code on `d + 𝒪` at `a`. -/
def ooBadSet (L : List (S.AnyRep (m+1))) : Set (Fin (m+1+1) → M) :=
  (fun v => v ∘ Fin.castSucc) '' ooBadTriples S L

theorem ooBadSet_definable (L : List (S.AnyRep (m+1))) :
    DefinableOverBase S.base (fun _ => .vf) (ooBadSet S L) := by
  let s : Fin (m+1+1+1) → SortTag := fun _ => .vf
  have hU := real_definableOverBase S.base s _ (sortedUniverse_definable S.base.real s)
  have hY : DefinableOverBase S.base s
      (⋃ j ∈ (Finset.univ : Finset (Fin L.length)),
        sortedUniverse s \ {v | v ∘ rfPair m ∈ codeEqSet S (L.get j).2 ∧ v ∈ sortedUniverse s}) :=
    DefinableOverBase.finite_iUnion _ _ (fun j _ =>
      hU.sdiff ((codeEqSet_definable S (L.get j).2).preimage_real s (rfPair m)))
  have hOO : DefinableOverBase S.base s
      {z | ![subCode (z (Fin.castSucc (Fin.last _))) (z (Fin.last _))] ∈ {y : Fin 1 → M | y 0 ∈ ooRaw} ∧
        z ∈ sortedUniverse s} :=
    DefinableOverBase.preimage_real_map (ooRaw_definable S) s
      (fun z => ![subCode (z (Fin.castSucc (Fin.last _))) (z (Fin.last _))])
      (fun k => by fin_cases k; exact SpecialTransformations.Section5.subCode_definable S.base.real _ _)
  have h := ((hU.inter hY).inter hOO).image_real (Fin.castSucc : Fin (m+1+1) → Fin (m+1+1+1))
  have heq : ooBadTriples S L = (sortedUniverse s ∩ ⋃ j ∈ (Finset.univ : Finset (Fin L.length)),
        sortedUniverse s \ {v | v ∘ rfPair m ∈ codeEqSet S (L.get j).2 ∧ v ∈ sortedUniverse s}) ∩
      {z | ![subCode (z (Fin.castSucc (Fin.last _))) (z (Fin.last _))] ∈ {y : Fin 1 → M | y 0 ∈ ooRaw} ∧
        z ∈ sortedUniverse s} := by
    ext v
    constructor
    · rintro ⟨hv, ⟨j, hj⟩, hoo⟩
      exact ⟨⟨hv, Set.mem_biUnion (Finset.mem_univ j) ⟨hv, fun h => hj h.1⟩⟩, ⟨hoo, hv⟩⟩
    · rintro ⟨⟨hv, hY'⟩, ⟨hoo, -⟩⟩
      obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.mp hY'
      exact ⟨hv, ⟨j, fun h => hj.2 ⟨h, hv⟩⟩, hoo⟩
  have hs : s ∘ (Fin.castSucc : Fin (m+1+1) → Fin (m+1+1+1)) = fun _ => SortTag.vf := rfl
  rw [hs] at h
  show DefinableOverBase S.base (fun _ => .vf) ((fun v => v ∘ Fin.castSucc) '' ooBadTriples S L)
  rw [heq]
  exact h

variable {S}

theorem mem_ooBadSet (L : List (S.AnyRep (m+1))) (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)) :
    Fin.snoc (vfValues a) d.val ∈ ooBadSet S L ↔ ∃ d' : VFType (M := M), d - d' ∈ OOset ∧
      ∃ F ∈ L, code S F.2 (Fin.snoc a d) ≠ code S F.2 (Fin.snoc a d') := by
  have key : ∀ d' : VFType (M := M),
      (Fin.snoc (Fin.snoc (vfValues a) d.val) d'.val : Fin (m+1+1+1) → M) ∘ rfPair m =
        Fin.append (vfValues (Fin.snoc a d)) (vfValues (Fin.snoc a d')) := by
    intro d'
    rw [comp_rfPair, vfValues_snoc, vfValues_snoc]
    have e1 : (fun j => (Fin.snoc (Fin.snoc (vfValues a) d.val) d'.val : Fin (m+1+1+1) → M) (Fin.castSucc j)) =
        Fin.snoc (vfValues a) d.val := by
      funext j; simp only [Fin.snoc_castSucc]
    have e2 : (Fin.snoc (fun i => (Fin.snoc (Fin.snoc (vfValues a) d.val) d'.val : Fin (m+1+1+1) → M)
        i.castSucc.castSucc) ((Fin.snoc (Fin.snoc (vfValues a) d.val) d'.val : Fin (m+1+1+1) → M) (Fin.last _)) :
        Fin (m+1+1) → M) = Fin.snoc (vfValues a) d'.val := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    rw [e1, e2]
  constructor
  · rintro ⟨v, ⟨hv, ⟨j, hj⟩, hoo⟩, hvw⟩
    have hd' : iVF (v (Fin.last _)) := hv _
    let d' : VFType (M := M) := ⟨v (Fin.last _), hd'⟩
    have hv' : v = Fin.snoc (Fin.snoc (vfValues a) d.val) d'.val := by
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Fin.snoc_last]; rfl
      · simp only [Fin.snoc_castSucc]; exact congrFun hvw i
    rw [hv'] at hj hoo
    refine ⟨d', ?_, L.get j, List.get_mem L j, fun he => hj ?_⟩
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hoo
      exact (subCode_mem_ooRaw d d').mp hoo
    · rw [key]; exact (mem_codeEqSet S _ _ _).mpr he
  · rintro ⟨d', hdd', F, hF, hne⟩
    obtain ⟨j, hj⟩ := List.get_of_mem hF
    refine ⟨Fin.snoc (Fin.snoc (vfValues a) d.val) d'.val, ⟨fun k => ?_, ⟨j, fun h => hne ?_⟩, ?_⟩, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Fin.snoc_last]; exact d'.property
      · simp only [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun l => ?_) i
        · simp only [Fin.snoc_last]; exact d.property
        · simp only [Fin.snoc_castSucc]; exact (a l).property
    · rw [key, hj] at h
      exact (mem_codeEqSet S _ _ _).mp h
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact (subCode_mem_ooRaw d d').mpr hdd'
    · funext k; simp only [Function.comp_apply, Fin.snoc_castSucc]

/-- The exceptional set is invariant under translation of the last coordinate by `𝒪`. -/
theorem ooBadSet_coset (L : List (S.AnyRep (m+1))) (a : Fin (m+1) → VFType (M := M)) (d d'' : VFType (M := M))
    (hdd : d - d'' ∈ OOset) (h : Fin.snoc (vfValues a) d.val ∈ ooBadSet S L) :
    Fin.snoc (vfValues a) d''.val ∈ ooBadSet S L := by
  obtain ⟨d', hdd', F, hF, hne⟩ := (mem_ooBadSet L a d).mp h
  apply (mem_ooBadSet L a d'').mpr
  by_cases he : code S F.2 (Fin.snoc a d'') = code S F.2 (Fin.snoc a d)
  · refine ⟨d', ?_, F, hF, fun h' => hne (he.symm.trans h')⟩
    have : d'' - d' = -(d - d'') + (d - d') := by abel
    rw [this]
    exact ooSub.add_mem (ooSub.neg_mem hdd) hdd'
  · refine ⟨d, ?_, F, hF, he⟩
    have := ooSub.neg_mem hdd; rwa [neg_sub] at this

/-- **At every parameter, the exceptional set is a finite union of cosets of `𝒪`.** -/
theorem ooBadSet_finite (L : List (S.AnyRep (m+1))) (a : Fin (m+1) → VFType (M := M)) :
    ∃ Fs : Finset (VFType (M := M)), ∀ d : VFType (M := M), Fin.snoc (vfValues a) d.val ∈ ooBadSet S L →
      ∃ c ∈ Fs, d - c ∈ OOset := by
  let S' := S.extendVF a
  let cls : Set (VFType (M := M) ⧸ ooSub) := ⋃ F ∈ L, {D | ∃ x y, QuotientAddGroup.mk' ooSub x = D ∧
    QuotientAddGroup.mk' ooSub y = D ∧ fibreCode S' (sliceRep S a F.2) x ≠ fibreCode S' (sliceRep S a F.2) y}
  have hfin : cls.Finite := Set.Finite.biUnion (List.finite_toSet L) (fun F _ => exceptional_finite S' _)
  refine ⟨hfin.toFinset.image (fun D => D.out), fun d hd => ?_⟩
  obtain ⟨d', hdd', F, hF, hne⟩ := (mem_ooBadSet L a d).mp hd
  have hD : QuotientAddGroup.mk' ooSub d ∈ cls :=
    Set.mem_biUnion hF ⟨d, d', rfl, (mk_eq_of_sub_mem hdd').symm,
      fun he => hne ((fibreCode_slice_eq_iff a F.2 d d').mp he)⟩
  refine ⟨(QuotientAddGroup.mk' ooSub d).out, Finset.mem_image.mpr ⟨_, hfin.mem_toFinset.mpr hD, rfl⟩, ?_⟩
  have hout : (QuotientAddGroup.mk (QuotientAddGroup.mk' ooSub d).out : VFType (M := M) ⧸ ooSub) =
      QuotientAddGroup.mk d := QuotientAddGroup.out_eq' (QuotientAddGroup.mk' ooSub d)
  have h2 := QuotientAddGroup.eq.mp hout
  have he : d - (QuotientAddGroup.mk' ooSub d).out = -(QuotientAddGroup.mk' ooSub d).out + d := by abel
  rw [he]; exact h2

/-! ### The decomposition -/

theorem snoc_eq_of_lastInv {x x' : Fin (m+1+1) → VFType (M := M)} (e : VFType (M := M))
    (hin : ∀ i : Fin (m+1), x' i.castSucc = x i.castSucc) (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    x' = Fin.snoc (fun i => x i.castSucc) (x (Fin.last _) - e) := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [Fin.snoc_last]; exact hlast
  · rw [Fin.snoc_castSucc]; exact hin i

variable (S)

/-- **The decomposition of Lemma 3.4 for a given representative** with codes constant on the cosets
of `𝔐`: the exceptional set `E` of its terms. -/
theorem ooDecomposition_of_rep (F : S.Fn (m+1)) (hF : F ∈ intRepSubmodule S m) (P : S.FRep (m+1))
    (hP : (⟦P⟧ : S.Fn (m+1)) = F)
    (hcodes : ∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
      CodesEq S P (Fin.snoc a d) (Fin.snoc a d')) :
    (∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ OOset →
        (Fin.snoc (vfValues a) d.val ∈ ooBadSet S (P.pos ++ P.neg) ↔
          Fin.snoc (vfValues a) d'.val ∈ ooBadSet S (P.pos ++ P.neg))) ∧
      (∀ a : Fin (m+1) → VFType (M := M), ∃ Fs : Finset (VFType (M := M)), ∀ d : VFType (M := M),
        Fin.snoc (vfValues a) d.val ∈ ooBadSet S (P.pos ++ P.neg) → ∃ c ∈ Fs, d - c ∈ OOset) ∧
      restrictFn S (rawVFSet S (ooBadSet S (P.pos ++ P.neg)) (ooBadSet_definable S _)) F ∈ intRepSubmodule S m ∧
      LastInv S OOset (restrictFn S (rawVFSet S (ooBadSet S (P.pos ++ P.neg)) (ooBadSet_definable S _)) F - F) := by
  obtain ⟨hmm, γ, hγ⟩ := hF
  let L := P.pos ++ P.neg
  let E := ooBadSet S L
  let hE := ooBadSet_definable S L
  let D := rawVFSet S E hE
  have hinv : ∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ OOset →
      (Fin.snoc (vfValues a) d.val ∈ E ↔ Fin.snoc (vfValues a) d'.val ∈ E) := fun a d d' h =>
    ⟨ooBadSet_coset L a d d' h, ooBadSet_coset L a d' d (by have := ooSub.neg_mem h; rwa [neg_sub] at this)⟩
  -- membership of points in `D`
  have hmemD : ∀ x : Fin (m+1+1) → VFType (M := M),
      x ∈ D.carrier ↔ Fin.snoc (vfValues fun i => x i.castSucc) (x (Fin.last _)).val ∈ E := fun x => by
    show vfValues x ∈ E ↔ _
    rw [← vfValues_snoc, snoc_init_last]
  have hDshift : ∀ (x x' : Fin (m+1+1) → VFType (M := M)) (e : VFType (M := M)), e ∈ OOset →
      (∀ i : Fin (m+1), x' i.castSucc = x i.castSucc) → x' (Fin.last _) = x (Fin.last _) - e →
      (x ∈ D.carrier ↔ x' ∈ D.carrier) := by
    intro x x' e he hin hlast
    rw [hmemD, hmemD, hlast,
      show (fun i : Fin (m+1) => x' i.castSucc) = fun i : Fin (m+1) => x i.castSucc from funext hin]
    apply hinv
    rw [sub_sub_cancel]; exact he
  refine ⟨hinv, fun a => ooBadSet_finite L a, ⟨?_, γ, ?_⟩, ?_⟩
  · -- `𝔐`-invariance
    intro x x' e he hin hlast h h'
    have hD := hDshift x x' e (MMset_subset_OOset he) hin hlast
    by_cases hx : x ∈ D.carrier
    · exact (congrArg (krcExt h) (value_restrictFn_mem S D x F hx)).trans
        ((hmm x x' e he hin hlast h h').trans
          (congrArg (krcExt h') (value_restrictFn_mem S D x' F (hD.mp hx))).symm)
    · exact (congrArg (krcExt h) (value_restrictFn_not_mem S D x F hx)).trans
        ((RingHom.map_zero _).trans ((RingHom.map_zero _).symm.trans
          (congrArg (krcExt h') (value_restrictFn_not_mem S D x' F (fun h => hx (hD.mpr h)))).symm))
  · -- support
    intro x hx
    by_cases hxD : x ∈ D.carrier
    · exact (value_restrictFn_mem S D x F hxD).trans (hγ x hx)
    · exact value_restrictFn_not_mem S D x F hxD
  · -- `𝒪`-invariance of the difference
    intro x x' e he hin hlast h h'
    have hD := hDshift x x' e he hin hlast
    by_cases hx : x ∈ D.carrier
    · have e1 : (restrictFn S D F - F).value x = 0 :=
        (value_sub' S _ _ x).trans (by rw [value_restrictFn_mem S D x F hx, sub_self])
      have e2 : (restrictFn S D F - F).value x' = 0 :=
        (value_sub' S _ _ x').trans (by rw [value_restrictFn_mem S D x' F (hD.mp hx), sub_self])
      exact (congrArg (krcExt h) e1).trans ((RingHom.map_zero _).trans
        ((RingHom.map_zero _).symm.trans (congrArg (krcExt h') e2.symm)))
    · have hx'D : x' ∉ D.carrier := fun h => hx (hD.mpr h)
      have e1 : (restrictFn S D F - F).value x = -F.value x :=
        (value_sub' S _ _ x).trans (by rw [value_restrictFn_not_mem S D x F hx, zero_sub])
      have e2 : (restrictFn S D F - F).value x' = -F.value x' :=
        (value_sub' S _ _ x').trans (by rw [value_restrictFn_not_mem S D x' F hx'D, zero_sub])
      -- outside `E` the codes are constant on the coset of `𝒪`
      have hx' : ¬ Fin.snoc (vfValues fun i => x i.castSucc) (x (Fin.last _)).val ∈ E := (hmemD x).not.mp hx
      have hc : CodesEq S P x x' := by
        intro G hG
        by_contra hne
        apply hx'
        apply (mem_ooBadSet L _ _).mpr
        refine ⟨x (Fin.last _) - e, by rw [sub_sub_cancel]; exact he, G, hG, ?_⟩
        rw [snoc_init_last, ← snoc_eq_of_lastInv e hin hlast]
        exact hne
      have hFP : ∀ z, F.value z = P.value z := fun z => by rw [← hP]; rfl
      have key : krcExt h (F.value x) = krcExt h' (F.value x') :=
        (congrArg (krcExt h) (hFP x)).trans ((krcExt_value_eq_of_codesEq P x x' hc h h').trans
          (congrArg (krcExt h') (hFP x')).symm)
      exact (congrArg (krcExt h) e1).trans ((map_neg _ _).trans ((congrArg Neg.neg key).trans
        ((map_neg _ _).symm.trans (congrArg (krcExt h') e2.symm))))

/-- **The decomposition of Lemma 3.4, uniformly in the parameter.** -/
theorem exists_ooDecomposition (F : S.Fn (m+1)) (hF : F ∈ intRepSubmodule S m) :
    ∃ (E : Set (Fin (m+1+1) → M)) (hE : DefinableOverBase S.base (fun _ => .vf) E),
      (∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ OOset →
        (Fin.snoc (vfValues a) d.val ∈ E ↔ Fin.snoc (vfValues a) d'.val ∈ E)) ∧
      (∀ a : Fin (m+1) → VFType (M := M), ∃ Fs : Finset (VFType (M := M)), ∀ d : VFType (M := M),
        Fin.snoc (vfValues a) d.val ∈ E → ∃ c ∈ Fs, d - c ∈ OOset) ∧
      restrictFn S (rawVFSet S E hE) F ∈ intRepSubmodule S m ∧
      LastInv S OOset (restrictFn S (rawVFSet S E hE) F - F) := by
  obtain ⟨P, hP, hcodes⟩ := exists_mm_codes S F hF.1
  exact ⟨_, ooBadSet_definable S (P.pos ++ P.neg), ooDecomposition_of_rep S F hF P hP hcodes⟩

/-- **A normalized representative** of an integrable function: its codes are constant on the cosets of
`𝔐` in the last coordinate, and it vanishes outside `VF^{m+1} × 𝔬(0, δ)` with `δ ∈ Γ(S)`. -/
theorem exists_normal_rep (F : S.Fn (m+1)) (hF : F ∈ intRepSubmodule S m) :
    ∃ (P : S.FRep (m+1)) (δ : Values.Gamma (M := M)), δ ∈ S.base.gamma ∧ (⟦P⟧ : S.Fn (m+1)) = F ∧
      LastBound δ F ∧
      ∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
        CodesEq S P (Fin.snoc a d) (Fin.snoc a d') := by
  obtain ⟨P, hP, hc⟩ := exists_mm_codes S F hF.1
  obtain ⟨δ, hδ, hb⟩ := exists_lastBound_base_of_mem hF
  exact ⟨P, δ, hδ, hP, hb, hc⟩

/-- **Equal codes give constancy.** If at any two points of `X` the codes of `P` coincide in every
fibre `d`, then the function represented by `P` is constant on `X` (`f(x) = f(x')` in `KCC_{x,x'}`). -/
theorem pairConst_of_codesEq (P : S.FRep (m+1)) (X : Set (Fin (m+1) → VFType (M := M)))
    (h : ∀ x ∈ X, ∀ x' ∈ X, ∀ d : VFType (M := M), CodesEq S P (Fin.snoc x d) (Fin.snoc x' d)) :
    PairConst S (⟦P⟧ : S.Fn (m+1)) X := by
  intro x hx x' hx' d e _ T h₁ h₂ h₃ h₄
  have k1 := krcExt_value_eq_of_codesEq P _ _ (h x hx x' hx' d) h₁ h₂
  have k2 := krcExt_value_eq_of_codesEq P _ _ (h x hx x' hx' (d - e)) h₃ h₄
  exact (sub_eq_zero.mpr k1).trans (sub_eq_zero.mpr k2).symm

/-- **Equal codes on the support give constancy.** If the function represented by `P` vanishes at the
points whose last coordinate has value `≤ δ`, and at any two points of `X` the codes of `P` coincide
in every fibre `d` with `v(d) > δ`, then it is constant on `X`. -/
theorem pairConst_of_codesEq_on (P : S.FRep (m+1)) (X : Set (Fin (m+1) → VFType (M := M)))
    (δ : Values.Gamma (M := M)) (hb : LastBound δ (⟦P⟧ : S.Fn (m+1)))
    (h : ∀ x ∈ X, ∀ x' ∈ X, ∀ d : VFType (M := M), δ.val < vval d →
      CodesEq S P (Fin.snoc x d) (Fin.snoc x' d)) :
    PairConst S (⟦P⟧ : S.Fn (m+1)) X := by
  intro x hx x' hx' d e _ T h₁ h₂ h₃ h₄
  have key : ∀ (c : VFType (M := M)) (g₁ : (S.extendVF (Fin.snoc x c)).Le T)
      (g₂ : (S.extendVF (Fin.snoc x' c)).Le T),
      krcExt g₁ (P.value (Fin.snoc x c)) = krcExt g₂ (P.value (Fin.snoc x' c)) := by
    intro c g₁ g₂
    by_cases hc : δ.val < vval c
    · exact krcExt_value_eq_of_codesEq P _ _ (h x hx x' hx' c hc) g₁ g₂
    · have z₁ : P.value (Fin.snoc x c) = 0 :=
        hb (Fin.snoc x c) (by rw [Fin.snoc_last]; exact hc)
      have z₂ : P.value (Fin.snoc x' c) = 0 :=
        hb (Fin.snoc x' c) (by rw [Fin.snoc_last]; exact hc)
      exact (congrArg (krcExt g₁) z₁).trans ((RingHom.map_zero _).trans
        ((RingHom.map_zero _).symm.trans (congrArg (krcExt g₂) z₂.symm)))
  exact (sub_eq_zero.mpr (key d h₁ h₂)).trans (sub_eq_zero.mpr (key (d - e) h₃ h₄)).symm

end FourierSection3
