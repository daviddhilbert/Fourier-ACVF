import FourierSection3.PhiCodes

/-!
# Lemmas 3.3 and 3.4 uniformly in a parameter, keeping `rv`-invariance

Points are `(c, a, d)` with `c ∈ VF^l` (a block coding `Γ`-parameters, `γ = v(c)`), `a ∈ VF^{m+1}`,
`d ∈ VF`. A representative `Q` is **`rv`-invariant** (`RvInv`) if its codes depend on `c` only through
`rv(c)`.

**Theorem** (`exists_mm_codes_inv`). If `Q` is `rv`-invariant and `⟦Q⟧` is `𝔐`-invariant in `d`, then
`⟦Q⟧` has an `rv`-invariant representative whose codes are constant on the cosets of `𝔐` in `d`.

The centres are chosen **independently of `c`**. For each `a`, the functions
`Φ_{G,a}(d) = {(rv(c), r) : r ∈ code_G(c, a, d)}` (`phiFun`) are definable over `S⟨a⟩`; Section 3's
centre relation for them (`cRelF`, *Special transformations*, Lemmas 3.18 and 3.13 over `S⟨a⟩`) covers
the exceptional cosets at every `(c, a)` (`phi_bad_of_bad`). By compactness these relations form one
family over `a` (`exists_centreFamilyInv`), lifted to the parameters `(c, a)` (`liftFamily`). The
recentering map moves `(c, a, d)` to `(c, a, u)` with `u` depending only on `(a, d)`, so the pullback
stays `rv`-invariant.

**Theorem** (`exists_ooDecomposition_codes_inv`). The decomposition of Lemma 3.4 with codes
(`exists_ooDecomposition_codes`), with the representative `rv`-invariant and the exceptional set
`E` invariant under `c ↦ c'` with `rv(c) = rv(c')`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.CosetBallFamilies
open SpecialTransformations.Section4 (vfValues rvValues)
open SpecialTransformations.Section5 (subCode)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {l m : ℕ}

/-! ### Centre relations covering every `c` -/

/-- **Coverage of the exceptional cosets at every `c`** by a relation `K` at `a`; `w = (c, d)`. -/
def CoverC (L : List (S.AnyRep (l + m + 1))) (a : Fin (m+1) → M) (K : Set (Fin 2 → M)) : Prop :=
  ∀ w : Fin (l+1) → M, w ∈ sortedUniverse (fun _ => SortTag.vf) →
    (Fin.snoc (Fin.append (m := l) (n := m+1) (fun i => w i.castSucc) a) (w (Fin.last l)) : Fin (l + m + 1 + 1) → M) ∈
      mmBadSet S L → ∃ u, ![w (Fin.last l), u] ∈ K

/-- **A centre relation at `a` for all `c`.** The first part is the condition `Good` for the empty
list of terms (a functional relation into the same coset, depending only on the coset). -/
def GoodInv (L : List (S.AnyRep (l + m + 1))) (a : Fin (m+1) → M) (K : Set (Fin 2 → M)) : Prop :=
  Good (S := S) ([] : List (S.AnyRep (m+1))) a K ∧ CoverC S L a K

/-- `(a, (c, d)) ↦ ((c, a), d)`. -/
def idxB (l m : ℕ) : Fin (l + m + 1 + 1) → Fin ((m+1) + (l+1)) :=
  Fin.lastCases (Fin.natAdd (m+1) (Fin.last l))
    (fun p => Fin.addCases (m := l) (n := m+1) (fun i => Fin.natAdd (m+1) i.castSucc) (fun j => Fin.castAdd (l+1) j) p)

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_comp_idxB (a : Fin (m+1) → M) (w : Fin (l+1) → M) :
    (Fin.append a w : Fin ((m+1) + (l+1)) → M) ∘ idxB l m =
      Fin.snoc (Fin.append (m := l) (n := m+1) (fun i => w i.castSucc) a) (w (Fin.last l)) := by
  funext p
  refine Fin.lastCases ?_ (fun p' => ?_) p
  · simp only [Function.comp_apply, idxB, Fin.lastCases_last, Fin.append_right, Fin.snoc_last]
  · simp only [Function.comp_apply, idxB, Fin.lastCases_castSucc, Fin.snoc_castSucc]
    refine Fin.addCases (m := l) (n := m+1) (fun i => ?_) (fun j => ?_) p'
    · simp only [Fin.addCases_left, Fin.append_left, Fin.append_right]
    · simp only [Fin.addCases_right, Fin.append_left, Fin.append_right]

/-- `(a, d, u) ↦ (a, (c, d), u)`. -/
def idxYC (l m : ℕ) : Fin ((m+1) + 2) → Fin ((m+1) + (l+1) + 1) :=
  Fin.addCases (fun j => (Fin.castAdd (l+1) j).castSucc)
    ![(Fin.natAdd (m+1) (Fin.last l)).castSucc, Fin.last _]

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem snoc_comp_idxYC (a : Fin (m+1) → M) (w : Fin (l+1) → M) (u : M) :
    (Fin.snoc (Fin.append a w) u : Fin ((m+1) + (l+1) + 1) → M) ∘ idxYC l m =
      (Fin.append a ![w (Fin.last l), u] : Fin ((m+1) + 2) → M) := by
  funext p
  refine Fin.addCases (fun j => ?_) (fun k => ?_) p
  · simp only [Function.comp_apply, idxYC, Fin.addCases_left, Fin.snoc_castSucc, Fin.append_left]
  · simp only [Function.comp_apply, idxYC, Fin.addCases_right, Fin.append_right]
    fin_cases k
    · simp [Fin.snoc_castSucc]
      exact Fin.append_right a w (Fin.last l)
    · simp [Fin.snoc_last]

/-- **Coverage is a first-order condition on `a`.** -/
theorem cover_definable (L : List (S.AnyRep (l + m + 1))) (Y : Set (Fin ((m+1)+2) → M))
    (hY : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 2 => SortTag.vf)) Y) :
    DefinableOverBase S.base (fun _ => .vf)
      {a | a ∈ sortedUniverse (fun _ : Fin (m+1) => SortTag.vf) ∧ CoverC S L a (fibreAt Y a)} := by
  rw [append_const_vf] at hY
  let s := fun _ : Fin ((m+1) + (l+1)) => SortTag.vf
  have hU : DefinableOverBase S.base s (sortedUniverse s) :=
    real_definableOverBase S.base s _ (sortedUniverse_definable S.base.real s)
  have hB := (mmBadSet_definable S L).preimage_real s (idxB l m)
  have hYC := hY.preimage_real (fun _ : Fin ((m+1) + (l+1) + 1) => SortTag.vf) (idxYC l m)
  have hX := hYC.image_real (Fin.castSucc : Fin ((m+1) + (l+1)) → Fin ((m+1) + (l+1) + 1))
  have hΦ : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin (l+1) => SortTag.vf))
      (sortedUniverse s \ ({v | v ∘ idxB l m ∈ mmBadSet S L ∧ v ∈ sortedUniverse s} \
        ((fun z => z ∘ Fin.castSucc) '' {z | z ∘ idxYC l m ∈ Y ∧
          z ∈ sortedUniverse fun _ : Fin ((m+1) + (l+1) + 1) => SortTag.vf}))) := by
    rw [append_const_vf]; exact hU.sdiff (hB.sdiff hX)
  convert forall_block hΦ using 1
  ext a
  constructor
  · rintro ⟨ha, hcov⟩
    refine ⟨ha, fun w hw => ⟨sorted_append_vf ha hw, ?_⟩⟩
    rintro ⟨⟨hbad, -⟩, hnot⟩
    rw [append_comp_idxB] at hbad
    obtain ⟨u, hu⟩ := hcov w hw hbad
    apply hnot
    refine ⟨Fin.snoc (Fin.append a w) u, ⟨?_, fun k => ?_⟩, ?_⟩
    · rw [snoc_comp_idxYC]; exact hu
    · refine Fin.lastCases ?_ (fun k' => ?_) k
      · simp only [Fin.snoc_last]
        have := (hY.proper _ hu) (Fin.natAdd (m+1) 1)
        simp only [Fin.append_right] at this; exact this
      · simp only [Fin.snoc_castSucc]; exact sorted_append_vf ha hw k'
    · funext i; simp only [Function.comp_apply, Fin.snoc_castSucc]
  · rintro ⟨ha, hall⟩
    refine ⟨ha, fun w hw hbad => ?_⟩
    obtain ⟨hs, hn⟩ := hall w hw
    by_contra hno
    apply hn
    refine ⟨⟨by rw [append_comp_idxB]; exact hbad, hs⟩, ?_⟩
    rintro ⟨z, ⟨hz, hzs⟩, hzw⟩
    apply hno
    refine ⟨z (Fin.last _), ?_⟩
    have hz' : z = Fin.snoc (Fin.append a w) (z (Fin.last _)) := by
      rw [← hzw]; exact (Fin.snoc_init_self z).symm
    rw [hz', snoc_comp_idxYC] at hz
    exact hz

/-- **Being a centre relation at `a` for all `c` is first-order.** -/
theorem goodInv_definable (L : List (S.AnyRep (l + m + 1))) (Y : Set (Fin ((m+1)+2) → M))
    (hY : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 2 => SortTag.vf)) Y) :
    DefinableOverBase S.base (fun _ => .vf)
      {a | a ∈ sortedUniverse (fun _ : Fin (m+1) => SortTag.vf) ∧ GoodInv S L a (fibreAt Y a)} := by
  convert (good_definable S ([] : List (S.AnyRep (m+1))) Y hY).inter (cover_definable S L Y hY) using 1
  ext a
  constructor
  · rintro ⟨ha, hg, hc⟩
    exact ⟨⟨ha, hg⟩, ⟨ha, hc⟩⟩
  · rintro ⟨⟨ha, hg⟩, ⟨-, hc⟩⟩
    exact ⟨ha, hg, hc⟩

theorem mmBadSet_nil (z : Fin (m+1+1) → M) : z ∉ mmBadSet S ([] : List (S.AnyRep (m+1))) := by
  rintro ⟨v, ⟨-, ⟨j, -⟩, -⟩, -⟩
  exact j.elim0

variable {S}

/-- **The centre relation of the functions `Φ` at `a` is a centre relation for all `c`.** -/
theorem goodInv_cRelF {Q : S.FRep (l + m + 1)} (hinv : RvInv S Q) (a : Fin (m+1) → VFType (M := M)) :
    GoodInv S (Q.pos ++ Q.neg) (vfValues a)
      (cRelF (S.extendVF a) mmSub (mm_definableAtBase (S.extendVF a))
        ((Q.pos ++ Q.neg).map (fun G => phiFun S a G.2))) := by
  let S' := S.extendVF a
  let hH := mm_definableAtBase S'
  let Lφ := (Q.pos ++ Q.neg).map (fun G => phiFun S a G.2)
  refine ⟨⟨fun y hy hyK => ?_, fun y hy h1 h2 => ?_, fun y hy h1 hmm => ?_, fun y _ hb => ?_⟩, ?_⟩
  · let x : VFType (M := M) := ⟨y 0, hy 0⟩
    have hyK' : ![x.val, y 1] ∈ cRelF S' mmSub hH Lφ := (fin2_eta y) ▸ hyK
    obtain ⟨u', hu', hxu⟩ := cRelF_center (S := S') (H := mmSub) (hH := hH) Lφ x (y 1) hyK'
    have : subCode x.val u'.val ∈ mmRaw := (subCode_mem_mmRaw x u').mpr hxu
    rw [hu'] at this
    exact this
  · exact cRelF_functional (S := S') (H := mmSub) (hH := hH) Lφ (⟨y 0, hy 0⟩ : VFType (M := M)) _ _ h1 h2
  · let x : VFType (M := M) := ⟨y 0, hy 0⟩
    let x' : VFType (M := M) := ⟨y 1, hy 1⟩
    have hxy : x - x' ∈ mmSub := (subCode_mem_mmRaw x x').mp hmm
    exact cRelF_coset (S := S') (H := mmSub) (hH := hH) Lφ x x' _ h1 hxy
  · exact absurd hb (mmBadSet_nil S _)
  · intro w hw hbad
    let c : Fin l → VFType (M := M) := fun i => ⟨w i.castSucc, hw i.castSucc⟩
    let d : VFType (M := M) := ⟨w (Fin.last l), hw (Fin.last l)⟩
    have hpt : (Fin.snoc (Fin.append (m := l) (n := m+1) (fun i => w i.castSucc) (vfValues a)) (w (Fin.last l)) :
        Fin (l + m + 1 + 1) → M) = Fin.snoc (vfValues (cat c a)) d.val := by
      rw [vfValues_cat]; rfl
    rw [hpt] at hbad
    obtain ⟨d', hdd', G, hG, hne⟩ := (mem_mmBadSet (Q.pos ++ Q.neg) (cat c a) d).mp hbad
    have hφ := phi_bad_of_bad hinv a c G hG d d' hne
    have hgL : phiFun S a G.2 ∈ Lφ := List.mem_map_of_mem hG
    have hbadc : QuotientAddGroup.mk' mmSub d ∈ badClasses mmSub (phiFun S a G.2).f :=
      ⟨d, d', rfl, (mk_eq_of_sub_mem hdd').symm, hφ⟩
    exact cRelF_of_bad S' mmSub hH Lφ _ hgL d hbadc

variable (S)

/-- **Centre relations at every `a`, covering every `c`, in one family.** -/
theorem exists_centreFamilyInv {Q : S.FRep (l + m + 1)} (hinv : RvInv S Q) :
    ∃ Y : Set (Fin ((m+1)+2) → M),
      DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 2 => SortTag.vf)) Y ∧
      ∀ a : Fin (m+1) → VFType (M := M), GoodInv S (Q.pos ++ Q.neg) (vfValues a) (fibreAt Y (vfValues a)) := by
  have hC : DefinableOverBase S.base (fun _ => SortTag.vf) (sortedUniverse (fun _ : Fin (m+1) => SortTag.vf)) :=
    real_definableOverBase S.base _ _ (sortedUniverse_definable S.base.real _)
  obtain ⟨Y, hY, hgood⟩ := uniformize S (fun _ : Fin 2 => SortTag.vf) _ hC (GoodInv S (Q.pos ++ Q.neg))
    (fun Y hY => goodInv_definable S _ Y hY)
    (fun a _ => ⟨_, cRelF_definable (S.extendVF a) mmSub (mm_definableAtBase (S.extendVF a))
      ((Q.pos ++ Q.neg).map (fun G => phiFun S a G.2)), goodInv_cRelF hinv a⟩)
  exact ⟨Y, hY, fun a => hgood _ (fun i => (a i).property)⟩

/-! ### Lifting to the parameters `(c, a)` -/

/-- `((c, a), d, u) ↦ (a, d, u)`. -/
def idxL (l m : ℕ) : Fin ((m+1) + 2) → Fin ((l + m + 1) + 2) :=
  Fin.addCases (fun j => Fin.castAdd 2 (Fin.natAdd l j : Fin (l + m + 1))) (fun k => Fin.natAdd (l + m + 1) k)

omit [M ⊨ Axioms.ACVF] in
theorem append_comp_idxL (c : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (z : Fin 2 → M) :
    (Fin.append (vfValues (cat c a)) z : Fin ((l + m + 1) + 2) → M) ∘ idxL l m = Fin.append (vfValues a) z := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun k' => ?_) k
  · simp only [Function.comp_apply, idxL, Fin.addCases_left, Fin.append_left, vfValues, cat]
    exact congrArg Subtype.val (Fin.append_right c a j)
  · simp only [Function.comp_apply, idxL, Fin.addCases_right, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem cat_split (x : Fin (l + m + 1) → VFType (M := M)) :
    x = cat (fun i => x (Fin.castAdd (m+1) i)) (fun j => x (Fin.natAdd l j)) :=
  (Fin.append_castAdd_natAdd (m := l) (n := m+1) (f := x)).symm

variable {S}

/-- **The lifted family**: its fibre at `(c, a)` is the fibre at `a`. -/
def liftFamily {Q : S.FRep (l + m + 1)} (Y : Set (Fin ((m+1)+2) → M))
    (hY : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 2 => SortTag.vf)) Y)
    (hg : ∀ a : Fin (m+1) → VFType (M := M), GoodInv S (Q.pos ++ Q.neg) (vfValues a) (fibreAt Y (vfValues a))) :
    CentreFamily (m := l + m) (Q.pos ++ Q.neg) where
  rel := {w | w ∘ idxL l m ∈ Y ∧ w ∈ sortedUniverse fun _ => SortTag.vf}
  defn := by
    rw [append_const_vf] at hY ⊢
    exact hY.preimage_real _ _
  good := by
    intro x
    rw [cat_split x]
    set c : Fin l → VFType (M := M) := fun i => x (Fin.castAdd (m+1) i)
    set a : Fin (m+1) → VFType (M := M) := fun j => x (Fin.natAdd l j)
    have hfib : fibreAt {w : Fin ((l + m + 1) + 2) → M | w ∘ idxL l m ∈ Y ∧ w ∈ sortedUniverse fun _ => SortTag.vf}
        (vfValues (cat c a)) = fibreAt Y (vfValues a) := by
      ext z
      show (Fin.append (vfValues (cat c a)) z ∘ idxL l m ∈ Y ∧ _) ↔ Fin.append (vfValues a) z ∈ Y
      rw [append_comp_idxL]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, fun k => ?_⟩
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp only [Fin.append_left]; exact (cat c a i).property
        · simp only [Fin.append_right]
          have := hY.proper _ h (Fin.natAdd (m+1) j)
          simp only [Fin.append_right] at this; exact this
    rw [hfib]
    obtain ⟨⟨g1, g2, g3, -⟩, hcov⟩ := hg a
    refine ⟨g1, g2, g3, fun y hy hb => ?_⟩
    let w : Fin (l+1) → M := Fin.snoc (vfValues c) (y 0)
    have hw : w ∈ sortedUniverse (fun _ => SortTag.vf) := fun k => by
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [w, Fin.snoc_last]; exact hy 0
      · simp only [w, Fin.snoc_castSucc]; exact (c i).property
    have hpt : (Fin.snoc (Fin.append (m := l) (n := m+1) (fun i => w i.castSucc) (vfValues a)) (w (Fin.last l)) :
        Fin (l + m + 1 + 1) → M) = Fin.snoc (vfValues (cat c a)) (y 0) := by
      rw [vfValues_cat]
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
    have := hcov w hw (by rw [hpt]; exact hb)
    simpa only [w, Fin.snoc_last] using this

theorem liftFamily_R {Q : S.FRep (l + m + 1)} (Y : Set (Fin ((m+1)+2) → M))
    (hY : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 2 => SortTag.vf)) Y)
    (hg : ∀ a : Fin (m+1) → VFType (M := M), GoodInv S (Q.pos ++ Q.neg) (vfValues a) (fibreAt Y (vfValues a)))
    (c c' : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (d u : VFType (M := M)) :
    (liftFamily Y hY hg).R (cat c a) d.val u.val ↔ (liftFamily Y hY hg).R (cat c' a) d.val u.val := by
  have key : ∀ c₀ : Fin l → VFType (M := M), (liftFamily Y hY hg).R (cat c₀ a) d.val u.val ↔
      (Fin.append (vfValues a) ![d.val, u.val] : Fin ((m+1)+2) → M) ∈ Y := by
    intro c₀
    show (Fin.append (vfValues (cat c₀ a)) ![d.val, u.val] ∘ idxL l m ∈ Y ∧ _) ↔ _
    rw [append_comp_idxL]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun k => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.append_left]; exact (cat c₀ a i).property
      · simp only [Fin.append_right]; fin_cases j
        · exact d.property
        · exact u.property
  rw [key c, key c']

/-! ### The theorems -/

variable (S)

/-- **Lemma 3.3 uniformly in a parameter, keeping `rv`-invariance.** -/
theorem exists_mm_codes_inv (F : S.Fn (l + m + 1)) (hF : LastInv S MMset F) (Q : S.FRep (l + m + 1))
    (hQ : (⟦Q⟧ : S.Fn (l + m + 1)) = F) (hinv : RvInv S Q) :
    ∃ P : S.FRep (l + m + 1), (⟦P⟧ : S.Fn (l + m + 1)) = F ∧
      (∀ (x : Fin (l + m + 1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
        CodesEq S P (Fin.snoc x d) (Fin.snoc x d')) ∧
      RvInv S P := by
  obtain ⟨Y, hY, hg⟩ := exists_centreFamilyInv S hinv
  let K := liftFamily Y hY hg
  obtain ⟨hval, hcodes⟩ := mm_codes_of_family F hF Q hQ K
  refine ⟨frepGPull K.recenterMap Q, hval, hcodes, ?_⟩
  intro c c' a d hcc G' hG'
  have hG'' : G' ∈ (Q.pos ++ Q.neg).map (fun G => (⟨G.1, gPullRep S K.recenterMap G.2⟩ : S.AnyRep (l + m + 1))) := by
    rcases List.mem_append.mp hG' with h | h
    · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨G, List.mem_append.mpr (Or.inl hG), rfl⟩
    · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨G, List.mem_append.mpr (Or.inr hG), rfl⟩
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hG''
  show code S (gPullRep S K.recenterMap G.2) (Fin.snoc (cat c a) d) =
    code S (gPullRep S K.recenterMap G.2) (Fin.snoc (cat c' a) d)
  rw [code_gPullRep_eq_iff]
  have hia : ∀ (c₀ : Fin l → VFType (M := M)) (e : VFType (M := M)),
      (fun i => (Fin.snoc (cat c₀ a) e : Fin (l + m + 1 + 1) → VFType (M := M)) i.castSucc) = cat c₀ a :=
    fun c₀ e => funext fun i => by simp only [Fin.snoc_castSucc]
  have hla : ∀ (c₀ : Fin l → VFType (M := M)) (e : VFType (M := M)),
      (Fin.snoc (cat c₀ a) e : Fin (l + m + 1 + 1) → VFType (M := M)) (Fin.last _) = e :=
    fun c₀ e => by simp only [Fin.snoc_last]
  by_cases h : ∃ u : VFType (M := M), K.R (cat c a) d.val u.val
  · obtain ⟨u, hu⟩ := h
    have hu' : K.R (cat c' a) d.val u.val := (liftFamily_R Y hY hg c c' a d u).mp hu
    have e1 : K.recenterMap.toFun (Fin.snoc (cat c a) d) = Fin.snoc (cat c a) u := by
      show K.recenter (Fin.snoc (cat c a) d) = _
      rw [K.recenter_of_mem _ u (by rw [hia, hla]; exact hu), hia]
    have e2 : K.recenterMap.toFun (Fin.snoc (cat c' a) d) = Fin.snoc (cat c' a) u := by
      show K.recenter (Fin.snoc (cat c' a) d) = _
      rw [K.recenter_of_mem _ u (by rw [hia, hla]; exact hu'), hia]
    rw [e1, e2]
    exact hinv c c' a u hcc G hG
  · have h' : ¬ ∃ u : VFType (M := M), K.R (cat c' a) d.val u.val := by
      rintro ⟨u, hu⟩
      exact h ⟨u, (liftFamily_R Y hY hg c c' a d u).mpr hu⟩
    have e1 : K.recenterMap.toFun (Fin.snoc (cat c a) d) = Fin.snoc (cat c a) d := by
      show K.recenter (Fin.snoc (cat c a) d) = _
      exact K.recenter_of_not_mem _ (by rw [hia, hla]; exact h)
    have e2 : K.recenterMap.toFun (Fin.snoc (cat c' a) d) = Fin.snoc (cat c' a) d := by
      show K.recenter (Fin.snoc (cat c' a) d) = _
      exact K.recenter_of_not_mem _ (by rw [hia, hla]; exact h')
    rw [e1, e2]
    exact hinv c c' a d hcc G hG

/-- **The decomposition of Lemma 3.4 with codes, keeping `rv`-invariance.** -/
theorem exists_ooDecomposition_codes_inv (F : S.Fn (l + m + 1)) (hF : F ∈ intRepSubmodule S (l + m))
    (Q : S.FRep (l + m + 1)) (hQ : (⟦Q⟧ : S.Fn (l + m + 1)) = F) (hinv : RvInv S Q) :
    ∃ (P : S.FRep (l + m + 1)) (E : Set (Fin (l + m + 1 + 1) → M)) (δ : Values.Gamma (M := M)),
      DefinableOverBase S.base (fun _ => .vf) E ∧ δ ∈ S.base.gamma ∧
      (⟦P⟧ : S.Fn (l + m + 1)) ∈ intRepSubmodule S (l + m) ∧
      LastInv S OOset ((⟦P⟧ : S.Fn (l + m + 1)) - F) ∧
      LastBound δ (⟦P⟧ : S.Fn (l + m + 1)) ∧
      (∀ (x : Fin (l + m + 1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
        CodesEq S P (Fin.snoc x d) (Fin.snoc x d')) ∧
      (∀ (x : Fin (l + m + 1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ OOset →
        (Fin.snoc (vfValues x) d.val ∈ E ↔ Fin.snoc (vfValues x) d'.val ∈ E)) ∧
      (∀ x : Fin (l + m + 1) → VFType (M := M), ∃ Fs : Finset (VFType (M := M)), ∀ d : VFType (M := M),
        Fin.snoc (vfValues x) d.val ∈ E → ∃ c ∈ Fs, d - c ∈ OOset) ∧
      (∀ x : Fin (l + m + 1 + 1) → VFType (M := M), vfValues x ∉ E →
        ∀ G ∈ P.pos ++ P.neg, code S G.2 x = ∅) ∧
      RvInv S P ∧
      (∀ (c c' : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)),
        (∀ i, rvRaw (c i) = rvRaw (c' i)) →
        (Fin.snoc (vfValues (cat c a)) d.val ∈ E ↔ Fin.snoc (vfValues (cat c' a)) d.val ∈ E)) := by
  obtain ⟨P₀, hP₀, hcodes, hinv₀⟩ := exists_mm_codes_inv S F hF.1 Q hQ hinv
  obtain ⟨δ, hδ, h1, h2, h3, h4, h5, h6, h7⟩ := ooDecomposition_codes_of_rep S F hF P₀ hP₀ hcodes
  let E := ooBadSet S (P₀.pos ++ P₀.neg)
  have hEinv : ∀ (c c' : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)),
      (∀ i, rvRaw (c i) = rvRaw (c' i)) →
      (Fin.snoc (vfValues (cat c a)) d.val ∈ E ↔ Fin.snoc (vfValues (cat c' a)) d.val ∈ E) := by
    have one : ∀ (c c' : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)),
        (∀ i, rvRaw (c i) = rvRaw (c' i)) →
        Fin.snoc (vfValues (cat c a)) d.val ∈ E → Fin.snoc (vfValues (cat c' a)) d.val ∈ E := by
      intro c c' a d hcc hE
      obtain ⟨d', hdd', G, hG, hne⟩ := (mem_ooBadSet _ (cat c a) d).mp hE
      refine (mem_ooBadSet _ (cat c' a) d).mpr ⟨d', hdd', G, hG, fun he => hne ?_⟩
      rw [hinv₀ c c' a d hcc G hG, hinv₀ c c' a d' hcc G hG]
      exact he
    intro c c' a d hcc
    exact ⟨one c c' a d hcc, one c' c a d (fun i => (hcc i).symm)⟩
  refine ⟨_, E, δ, ooBadSet_definable S _, hδ, h1, h2, h3, h4, h5, h6, h7, ?_, hEinv⟩
  intro c c' a d hcc
  apply codesEq_resFRep P₀
  · show vfValues (Fin.snoc (cat c a) d) ∈ E ↔ vfValues (Fin.snoc (cat c' a) d) ∈ E
    rw [vfValues_snoc, vfValues_snoc]
    exact hEinv c c' a d hcc
  · intro _
    exact hinv₀ c c' a d hcc

end FourierSection3
