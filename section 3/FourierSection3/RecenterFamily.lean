import FourierSection3.CodeEquality
import FourierSection3.Lemma33

/-!
# Centres of exceptional cosets, uniformly in a parameter

Let `L` be a list of terms on `VF^{m+1} × VF`, with points `(a, d)`. For a parameter `a`, the cosets
of `𝔐` on which the code of some term of `L` at `(a, ·)` is not constant are finitely many
(the *bad* cosets at `a`). The set `mmBadSet L` of the points `(a, d)` with `d` in a bad coset at `a` is
definable over `S` (`mmBadSet_definable`, `mem_mmBadSet`).

A **centre relation at `a`** (`Good L a K`) is a relation `K ⊆ VF²` that is functional, sends a point to
a point of its coset of `𝔐`, depends only on the coset, and is defined on every bad coset at `a`. Over
`S⟨a⟩`, the slices of the terms at `a` are representatives on `VF` (`sliceRep`), their codes are those
of the terms at `(a, ·)` (`fibreCode_slice_eq_iff`), and Section 3's centre relation for them
(`cRel`, from *Special transformations*, Lemma 3.13, over `S⟨a⟩`) is a centre relation at `a`
(`good_cRel`). Being a centre relation at `a` is a first-order condition on `a` for every family
definable over `S` (`good_definable`), so by compactness one family `Y` definable over `S` gives a
centre relation at every `a` (`exists_centreFamily`, from `uniformize`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.BallImaginaries SpecialTransformations.Section3.CosetBallFamilies
open SpecialTransformations.Section4 (vfValues rvValues)
open SpecialTransformations.Section5 (subCode subCode_eq)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M) {m : ℕ}

/-! ### The bad points -/

/-- `(a, d, d') ↦ (a, d)`. -/
def rfAD (m : ℕ) : Fin (m+1+1) → Fin (m+1+1+1) := Fin.castSucc
/-- `(a, d, d') ↦ (a, d')`. -/
def rfAD' (m : ℕ) : Fin (m+1+1) → Fin (m+1+1+1) := Fin.lastCases (Fin.last _) (fun i => i.castSucc.castSucc)

/-- `(a, d, d') ↦ ((a, d), (a, d'))`. -/
def rfPair (m : ℕ) : Fin ((m+1+1) + (m+1+1)) → Fin (m+1+1+1) :=
  Fin.addCases (rfAD m) (rfAD' m)

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_rfPair (v : Fin (m+1+1+1) → M) :
    v ∘ rfPair m = Fin.append (fun j => v (Fin.castSucc j))
      (Fin.snoc (fun i => v i.castSucc.castSucc) (v (Fin.last _))) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Function.comp_apply, rfPair, Fin.addCases_left, Fin.append_left, rfAD]
  · simp only [Function.comp_apply, rfPair, Fin.addCases_right, Fin.append_right]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [rfAD', Fin.lastCases_last, Fin.snoc_last]
    · simp only [rfAD', Fin.lastCases_castSucc, Fin.snoc_castSucc]

/-- The points `(a, d, d')` with `d - d' ∈ 𝔐` at which some term has different codes at `(a, d)` and
`(a, d')`. -/
def mmBadTriples (L : List (S.AnyRep (m+1))) : Set (Fin (m+1+1+1) → M) :=
  {v | v ∈ sortedUniverse (fun _ => .vf) ∧ (∃ j : Fin L.length, v ∘ rfPair m ∉ codeEqSet S (L.get j).2) ∧
    subCode (v (Fin.castSucc (Fin.last _))) (v (Fin.last _)) ∈ mmRaw}

/-- **The bad points** `(a, d)`: some term has non-constant code on the coset `d + 𝔐` at `a`. -/
def mmBadSet (L : List (S.AnyRep (m+1))) : Set (Fin (m+1+1) → M) :=
  (fun v => v ∘ Fin.castSucc) '' mmBadTriples S L

theorem mmBadSet_definable (L : List (S.AnyRep (m+1))) :
    DefinableOverBase S.base (fun _ => .vf) (mmBadSet S L) := by
  let s : Fin (m+1+1+1) → SortTag := fun _ => .vf
  have hU := real_definableOverBase S.base s _ (sortedUniverse_definable S.base.real s)
  have hY : DefinableOverBase S.base s
      (⋃ j ∈ (Finset.univ : Finset (Fin L.length)),
        sortedUniverse s \ {v | v ∘ rfPair m ∈ codeEqSet S (L.get j).2 ∧ v ∈ sortedUniverse s}) :=
    DefinableOverBase.finite_iUnion _ _ (fun j _ =>
      hU.sdiff ((codeEqSet_definable S (L.get j).2).preimage_real s (rfPair m)))
  have hMM := subMM_definable S s (Fin.castSucc (Fin.last _)) (Fin.last _)
  have h := ((hU.inter hY).inter hMM).image_real (Fin.castSucc : Fin (m+1+1) → Fin (m+1+1+1))
  have heq : mmBadTriples S L = (sortedUniverse s ∩ ⋃ j ∈ (Finset.univ : Finset (Fin L.length)),
        sortedUniverse s \ {v | v ∘ rfPair m ∈ codeEqSet S (L.get j).2 ∧ v ∈ sortedUniverse s}) ∩
      {z | ![subCode (z (Fin.castSucc (Fin.last _))) (z (Fin.last _))] ∈ {y : Fin 1 → M | y 0 ∈ mmRaw} ∧
        z ∈ sortedUniverse s} := by
    ext v
    constructor
    · rintro ⟨hv, ⟨j, hj⟩, hmm⟩
      exact ⟨⟨hv, Set.mem_biUnion (Finset.mem_univ j) ⟨hv, fun h => hj h.1⟩⟩, ⟨hmm, hv⟩⟩
    · rintro ⟨⟨hv, hY'⟩, ⟨hmm, -⟩⟩
      obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.mp hY'
      exact ⟨hv, ⟨j, fun h => hj.2 ⟨h, hv⟩⟩, hmm⟩
  have hs : s ∘ (Fin.castSucc : Fin (m+1+1) → Fin (m+1+1+1)) = fun _ => SortTag.vf := rfl
  rw [hs] at h
  show DefinableOverBase S.base (fun _ => .vf) ((fun v => v ∘ Fin.castSucc) '' mmBadTriples S L)
  rw [heq]
  exact h

omit [M ⊨ Axioms.ACVF] in
theorem vfValues_snoc {p : ℕ} (a : Fin p → VFType (M := M)) (d : VFType (M := M)) :
    vfValues (Fin.snoc a d : Fin (p+1) → VFType (M := M)) = Fin.snoc (vfValues a) d.val := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [vfValues, Fin.snoc_last]
  · simp only [vfValues, Fin.snoc_castSucc]

variable {S}

/-- **The bad points.** `(a, d)` is bad iff some term has different codes at `(a, d)` and `(a, d')`
for some `d' ∈ d + 𝔐`. -/
theorem mem_mmBadSet (L : List (S.AnyRep (m+1))) (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)) :
    Fin.snoc (vfValues a) d.val ∈ mmBadSet S L ↔ ∃ d' : VFType (M := M), d - d' ∈ MMset ∧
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
  · rintro ⟨v, ⟨hv, ⟨j, hj⟩, hmm⟩, hvw⟩
    have hd' : iVF (v (Fin.last _)) := hv _
    let d' : VFType (M := M) := ⟨v (Fin.last _), hd'⟩
    have hv' : v = Fin.snoc (Fin.snoc (vfValues a) d.val) d'.val := by
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [Fin.snoc_last]; rfl
      · simp only [Fin.snoc_castSucc]; exact congrFun hvw i
    rw [hv'] at hj hmm
    refine ⟨d', ?_, L.get j, List.get_mem L j, fun he => hj ?_⟩
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hmm
      exact (subCode_mem_mmRaw d d').mp hmm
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
      exact (subCode_mem_mmRaw d d').mpr hdd'
    · funext k; simp only [Function.comp_apply, Fin.snoc_castSucc]

/-! ### Slices at a parameter -/

variable (S)

/-- The terms of `d ↦ (a, d)`. -/
def prependTms (a : Fin (m+1) → VFType (M := M)) : Fin (m+1+1) → VTm M (0+1) :=
  Fin.lastCases (VTm.proj 0) (fun i => VTm.const (a i))

/-- **The slice map** `d ↦ (a, d)` over `S⟨a⟩`. -/
def sliceMap (a : Fin (m+1) → VFType (M := M)) : (S.extendVF a).VFPointMap 0 (m+1) :=
  tmPointMap (S.extendVF a) (prependTms a) (fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [prependTms, Fin.lastCases_last]; trivial
    · simp only [prependTms, Fin.lastCases_castSucc]; exact S.extendVF_contains a j)

variable {S}

theorem sliceMap_apply (a : Fin (m+1) → VFType (M := M)) (d : Fin (0+1) → VFType (M := M)) :
    (sliceMap S a).toFun d = Fin.snoc a (d 0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · show (prependTms a (Fin.last _)).eval d = _
    simp only [prependTms, Fin.lastCases_last, Fin.snoc_last, VTm.eval]
  · show (prependTms a j.castSucc).eval d = _
    simp only [prependTms, Fin.lastCases_castSucc, Fin.snoc_castSucc, VTm.eval]

variable (S)

/-- **The slice of a term at `a`**, a representative on `VF` over `S⟨a⟩`. -/
def sliceRep (a : Fin (m+1) → VFType (M := M)) {k : ℕ} (F : S.Rep (m+1) k) : (S.extendVF a).Rep 0 k :=
  (S.extendVF a).pullRep (sliceMap S a) (extRep (S.le_extendVF a) F)

/-- The slices of a list of terms. -/
def slices (a : Fin (m+1) → VFType (M := M)) (L : List (S.AnyRep (m+1))) : List ((S.extendVF a).AnyRep 0) :=
  L.map (fun F => ⟨F.1, sliceRep S a F.2⟩)

variable {S}

theorem fibreCode_eq_iff {T : Setting M} {k : ℕ} (G : T.Rep 0 k) (x y : VFType (M := M)) :
    fibreCode T G x = fibreCode T G y ↔ code T G (fun _ => x) = code T G (fun _ => y) := by
  have h : ∀ z : VFType (M := M), fibreCode T G z = rvValues '' code T G (fun _ => z) := by
    intro z
    ext ys
    constructor
    · rintro ⟨r, hr, hd⟩
      exact ⟨r, hd, funext hr⟩
    · rintro ⟨r, hd, rfl⟩
      exact ⟨r, fun _ => rfl, hd⟩
  rw [h, h]
  have hinj : Function.Injective (rvValues (M := M) (n := G.arity + 1)) :=
    fun r r' he => funext fun i => Subtype.ext (congrFun he i)
  exact (Set.image_injective.mpr hinj).eq_iff

/-- **The codes of a slice are the codes of the term on the slice.** -/
theorem fibreCode_slice_eq_iff (a : Fin (m+1) → VFType (M := M)) {k : ℕ} (F : S.Rep (m+1) k)
    (d d' : VFType (M := M)) :
    fibreCode (S.extendVF a) (sliceRep S a F) d = fibreCode (S.extendVF a) (sliceRep S a F) d' ↔
      code S F (Fin.snoc a d) = code S F (Fin.snoc a d') := by
  rw [fibreCode_eq_iff, sliceRep, code_pullRep_eq_iff, sliceMap_apply, sliceMap_apply, code_extRep, code_extRep]

/-! ### Centre relations -/

/-- **A centre relation at `a`** for the bad cosets of `L`. -/
def Good (L : List (S.AnyRep (m+1))) (a : Fin (m+1) → M) (K : Set (Fin 2 → M)) : Prop :=
  (∀ y : Fin 2 → M, y ∈ sortedUniverse (fun _ => .vf) → y ∈ K → subCode (y 0) (y 1) ∈ mmRaw) ∧
  (∀ y : Fin 3 → M, y ∈ sortedUniverse (fun _ => .vf) → ![y 0, y 1] ∈ K → ![y 0, y 2] ∈ K → y 1 = y 2) ∧
  (∀ y : Fin 3 → M, y ∈ sortedUniverse (fun _ => .vf) → ![y 0, y 2] ∈ K →
    subCode (y 0) (y 1) ∈ mmRaw → ![y 1, y 2] ∈ K) ∧
  (∀ y : Fin 1 → M, y ∈ sortedUniverse (fun _ => .vf) → Fin.snoc a (y 0) ∈ mmBadSet S L →
    ∃ u, ![y 0, u] ∈ K)

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem fin2_eta (y : Fin 2 → M) : y = ![y 0, y 1] := funext fun i => by fin_cases i <;> rfl

/-- **Section 3's centre relation over `S⟨a⟩` is a centre relation at `a`.** -/
theorem good_cRel (L : List (S.AnyRep (m+1))) (a : Fin (m+1) → VFType (M := M)) :
    Good L (vfValues a) (cRel (S.extendVF a) mmSub (mm_definableAtBase (S.extendVF a)) (slices S a L)) := by
  let S' := S.extendVF a
  let hH := mm_definableAtBase S'
  refine ⟨fun y hy hyK => ?_, fun y hy h1 h2 => ?_, fun y hy h1 hmm => ?_, fun y hy hbad => ?_⟩
  · let x : VFType (M := M) := ⟨y 0, hy 0⟩
    have hyK' : ![x.val, y 1] ∈ cRel S' mmSub hH (slices S a L) := (fin2_eta y) ▸ hyK
    obtain ⟨u', hu', hxu⟩ := cRel_center (S := S') (H := mmSub) (hH := hH) _ x (y 1) hyK'
    have : subCode x.val u'.val ∈ mmRaw := (subCode_mem_mmRaw x u').mpr hxu
    rw [hu'] at this
    exact this
  · exact cRel_functional (S := S') (H := mmSub) (hH := hH) _ (⟨y 0, hy 0⟩ : VFType (M := M)) _ _ h1 h2
  · let x : VFType (M := M) := ⟨y 0, hy 0⟩
    let x' : VFType (M := M) := ⟨y 1, hy 1⟩
    have hxy : x - x' ∈ mmSub := (subCode_mem_mmRaw x x').mp hmm
    exact cRel_coset (S := S') (H := mmSub) (hH := hH) _ x x' _ h1 hxy
  · let d : VFType (M := M) := ⟨y 0, hy 0⟩
    obtain ⟨d', hdd', F, hF, hne⟩ := (mem_mmBadSet L a d).mp hbad
    have hF' : (⟨F.1, sliceRep S a F.2⟩ : S'.AnyRep 0) ∈ slices S a L := List.mem_map_of_mem hF
    have hbadc : QuotientAddGroup.mk' mmSub d ∈ badClasses mmSub (fibreCode S' (sliceRep S a F.2)) :=
      ⟨d, d', rfl, (mk_eq_of_sub_mem hdd').symm, fun he => hne ((fibreCode_slice_eq_iff a F.2 d d').mp he)⟩
    exact cRel_of_bad S' mmSub hH _ _ hF' d hbadc

/-! ### Being a centre relation is first-order -/

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_const_vf (p q : ℕ) :
    Fin.append (fun _ : Fin p => SortTag.vf) (fun _ : Fin q => SortTag.vf) = fun _ => SortTag.vf := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

/-- Reindexing of the second block of coordinates. -/
def blockMap {p q r : ℕ} (ι : Fin r → Fin q) : Fin (p + r) → Fin (p + q) :=
  Fin.addCases (Fin.castAdd q) (fun k => Fin.natAdd p (ι k))

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_comp_blockMap {p q r : ℕ} (a : Fin p → M) (y : Fin q → M) (ι : Fin r → Fin q) :
    Fin.append a y ∘ blockMap ι = Fin.append a (y ∘ ι) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Function.comp_apply, blockMap, Fin.addCases_left, Fin.append_left]
  · simp only [Function.comp_apply, blockMap, Fin.addCases_right, Fin.append_right]

theorem sorted_append_vf {p q : ℕ} {a : Fin p → M} {y : Fin q → M}
    (ha : a ∈ sortedUniverse (fun _ => SortTag.vf)) (hy : y ∈ sortedUniverse (fun _ => SortTag.vf)) :
    Fin.append a y ∈ sortedUniverse (fun _ => SortTag.vf) := fun k => by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]; exact ha j
  · simp only [Fin.append_right]; exact hy j

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_vec2 {q : ℕ} (y : Fin q → M) (i j : Fin q) : y ∘ ![i, j] = ![y i, y j] :=
  funext fun k => by fin_cases k <;> rfl

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_one_snoc {p : ℕ} (c : Fin p → M) (z : Fin 1 → M) : Fin.append c z = Fin.snoc c (z 0) := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · show Fin.append c z (Fin.natAdd p 0) = _
    rw [Fin.append_right, Fin.snoc_last]
  · show Fin.append c z (Fin.castAdd 1 i) = _
    rw [Fin.append_left, Fin.snoc_castSucc]

/-- The tuples whose coordinates `p + i` and `p + j` differ by an element of `𝔐`. -/
def mmBlock (p : ℕ) {q : ℕ} (i j : Fin q) : Set (Fin (p + q) → M) :=
  {z | ![subCode (z (Fin.natAdd p i)) (z (Fin.natAdd p j))] ∈ {y : Fin 1 → M | y 0 ∈ mmRaw} ∧
    z ∈ sortedUniverse (fun _ => SortTag.vf)}

theorem mem_mmBlock {p q : ℕ} (a : Fin p → M) (y : Fin q → M) (i j : Fin q)
    (ha : a ∈ sortedUniverse (fun _ => SortTag.vf)) (hy : y ∈ sortedUniverse (fun _ => SortTag.vf)) :
    Fin.append a y ∈ mmBlock p i j ↔ subCode (y i) (y j) ∈ mmRaw := by
  simp only [mmBlock, Set.mem_ofPred_eq, Fin.append_right, Matrix.cons_val_fin_one]
  exact ⟨fun h => h.1, fun h => ⟨h, sorted_append_vf ha hy⟩⟩

variable (S)

/-- **Being a centre relation is a first-order condition on the parameter.** -/
theorem good_definable (L : List (S.AnyRep (m+1))) (Y : Set (Fin ((m+1)+2) → M))
    (hY : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 2 => SortTag.vf)) Y) :
    DefinableOverBase S.base (fun _ => .vf)
      {a | a ∈ sortedUniverse (fun _ : Fin (m+1) => SortTag.vf) ∧ Good L a (fibreAt Y a)} := by
  rw [append_const_vf] at hY
  have hU : ∀ k, DefinableOverBase S.base (fun _ => SortTag.vf) (sortedUniverse (fun _ : Fin k => SortTag.vf)) :=
    fun k => real_definableOverBase S.base _ _ (sortedUniverse_definable S.base.real _)
  have hMM : ∀ {q : ℕ} (i j : Fin q), DefinableOverBase S.base (fun _ => SortTag.vf) (mmBlock (m+1) i j) :=
    fun i j => subMM_definable S _ _ _
  -- the four conditions
  let Φ1 : Set (Fin ((m+1)+2) → M) := sortedUniverse (fun _ => SortTag.vf) \ (Y \ mmBlock (m+1) 0 1)
  let Y01 : Set (Fin ((m+1)+3) → M) := {z | z ∘ blockMap ![0, 1] ∈ Y ∧ z ∈ sortedUniverse (fun _ => SortTag.vf)}
  let Y02 : Set (Fin ((m+1)+3) → M) := {z | z ∘ blockMap ![0, 2] ∈ Y ∧ z ∈ sortedUniverse (fun _ => SortTag.vf)}
  let Y12 : Set (Fin ((m+1)+3) → M) := {z | z ∘ blockMap ![1, 2] ∈ Y ∧ z ∈ sortedUniverse (fun _ => SortTag.vf)}
  let E12 : Set (Fin ((m+1)+3) → M) := {z | z ∘ ![Fin.natAdd (m+1) 1, Fin.natAdd (m+1) 2] ∈
    {w : Fin 2 → M | w 0 = w 1 ∧ w ∈ sortedUniverse fun _ => .vf} ∧ z ∈ sortedUniverse (fun _ => SortTag.vf)}
  let Φ2 : Set (Fin ((m+1)+3) → M) := sortedUniverse (fun _ => SortTag.vf) \ ((Y01 ∩ Y02) \ E12)
  let Φ3 : Set (Fin ((m+1)+3) → M) := sortedUniverse (fun _ => SortTag.vf) \ ((Y02 ∩ mmBlock (m+1) 0 1) \ Y12)
  let B1 : Set (Fin ((m+1)+1) → M) := {z | z ∘ id ∈ mmBadSet S L ∧ z ∈ sortedUniverse (fun _ => SortTag.vf)}
  let X1 : Set (Fin ((m+1)+1) → M) := (fun w => w ∘ Fin.castSucc) '' Y
  let Φ4 : Set (Fin ((m+1)+1) → M) := sortedUniverse (fun _ => SortTag.vf) \ (B1 \ X1)
  have hΦ1 : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 2 => SortTag.vf)) Φ1 := by
    rw [append_const_vf]; exact (hU _).sdiff (hY.sdiff (hMM 0 1))
  have hY01 : DefinableOverBase S.base (fun _ => SortTag.vf) Y01 := hY.preimage_real _ _
  have hY02 : DefinableOverBase S.base (fun _ => SortTag.vf) Y02 := hY.preimage_real _ _
  have hY12 : DefinableOverBase S.base (fun _ => SortTag.vf) Y12 := hY.preimage_real _ _
  have hE12 : DefinableOverBase S.base (fun _ => SortTag.vf) E12 := (eqVF_definable S.base).preimage_real _ _
  have hΦ2 : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 3 => SortTag.vf)) Φ2 := by
    rw [append_const_vf]; exact (hU _).sdiff ((hY01.inter hY02).sdiff hE12)
  have hΦ3 : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 3 => SortTag.vf)) Φ3 := by
    rw [append_const_vf]; exact (hU _).sdiff ((hY02.inter (hMM 0 1)).sdiff hY12)
  have hB1 : DefinableOverBase S.base (fun _ => SortTag.vf) B1 := (mmBadSet_definable S L).preimage_real _ _
  have hX1 : DefinableOverBase S.base (fun _ => SortTag.vf) X1 := hY.image_real _
  have hΦ4 : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 1 => SortTag.vf)) Φ4 := by
    rw [append_const_vf]; exact (hU _).sdiff (hB1.sdiff hX1)
  have h := ((((forall_block hΦ1).inter (forall_block hΦ2)).inter (forall_block hΦ3)).inter (forall_block hΦ4))
  convert h using 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, g1, g2, g3, g4⟩
    refine ⟨⟨⟨⟨ha, fun y hy => ?_⟩, ⟨ha, fun y hy => ?_⟩⟩, ⟨ha, fun y hy => ?_⟩⟩, ⟨ha, fun y hy => ?_⟩⟩
    · refine ⟨sorted_append_vf ha hy, fun hn => hn.2 ?_⟩
      exact (mem_mmBlock a y 0 1 ha hy).mpr (g1 y hy hn.1)
    · refine ⟨sorted_append_vf ha hy, fun hn => hn.2 ⟨?_, sorted_append_vf ha hy⟩⟩
      obtain ⟨⟨h01, -⟩, ⟨h02, -⟩⟩ := hn.1
      rw [append_comp_blockMap, comp_vec2] at h01 h02
      have he := g2 y hy h01 h02
      show Fin.append a y ∘ ![Fin.natAdd (m+1) 1, Fin.natAdd (m+1) 2] ∈ _
      refine ⟨?_, fun k => ?_⟩
      · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.append_right]
        exact he
      · fin_cases k
        · show sortEval SortTag.vf (Fin.append a y (Fin.natAdd (m+1) 1))
          rw [Fin.append_right]; exact hy 1
        · show sortEval SortTag.vf (Fin.append a y (Fin.natAdd (m+1) 2))
          rw [Fin.append_right]; exact hy 2
    · refine ⟨sorted_append_vf ha hy, fun hn => hn.2 ⟨?_, sorted_append_vf ha hy⟩⟩
      obtain ⟨⟨h02, -⟩, hm⟩ := hn.1
      rw [append_comp_blockMap, comp_vec2] at h02
      have := g3 y hy h02 ((mem_mmBlock a y 0 1 ha hy).mp hm)
      rw [append_comp_blockMap, comp_vec2]
      exact this
    · refine ⟨sorted_append_vf ha hy, fun hn => hn.2 ?_⟩
      obtain ⟨hb, -⟩ := hn.1
      have hb' : Fin.snoc a (y 0) ∈ mmBadSet S L := by rw [← append_one_snoc]; exact hb
      obtain ⟨u, hu⟩ := g4 y hy hb'
      refine ⟨(Fin.append a ![y 0, u] : Fin ((m+1)+2) → M), hu, ?_⟩
      rw [append_one_snoc]
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · show Fin.append a ![y 0, u] (Fin.natAdd (m+1) 0) = _
        rw [Fin.append_right, Fin.snoc_last]; rfl
      · show Fin.append a ![y 0, u] (Fin.castAdd 2 i) = _
        rw [Fin.append_left, Fin.snoc_castSucc]
  · rintro ⟨⟨⟨⟨ha, c1⟩, ⟨-, c2⟩⟩, ⟨-, c3⟩⟩, ⟨-, c4⟩⟩
    refine ⟨ha, fun y hy hyK => ?_, fun y hy h01 h02 => ?_, fun y hy h02 hm => ?_, fun y hy hb => ?_⟩
    · obtain ⟨-, hn⟩ := c1 y hy
      by_contra hc
      exact hn ⟨hyK, fun h => hc ((mem_mmBlock a y 0 1 ha hy).mp h)⟩
    · obtain ⟨-, hn⟩ := c2 y hy
      by_contra hc
      apply hn
      refine ⟨⟨⟨?_, sorted_append_vf ha hy⟩, ⟨?_, sorted_append_vf ha hy⟩⟩, fun h => hc ?_⟩
      · rw [append_comp_blockMap, comp_vec2]; exact h01
      · rw [append_comp_blockMap, comp_vec2]; exact h02
      · have := h.1.1
        simpa only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.append_right] using this
    · obtain ⟨-, hn⟩ := c3 y hy
      by_contra hc
      apply hn
      refine ⟨⟨⟨?_, sorted_append_vf ha hy⟩, (mem_mmBlock a y 0 1 ha hy).mpr hm⟩, fun h => hc ?_⟩
      · rw [append_comp_blockMap, comp_vec2]; exact h02
      · have := h.1
        rw [append_comp_blockMap, comp_vec2] at this
        exact this
    · obtain ⟨-, hn⟩ := c4 y hy
      by_contra hc
      apply hn
      refine ⟨⟨?_, sorted_append_vf ha hy⟩, ?_⟩
      · show Fin.append a y ∈ mmBadSet S L
        rw [append_one_snoc]; exact hb
      · rintro ⟨w, hw, hwy⟩
        apply hc
        refine ⟨w (Fin.last _), ?_⟩
        have hw' : w = Fin.append a ![y 0, w (Fin.last _)] := by
          funext k
          have hk := congrFun hwy
          refine Fin.lastCases ?_ (fun i => ?_) k
          · show w (Fin.last _) = Fin.append a ![y 0, w (Fin.last _)] (Fin.natAdd (m+1) 1)
            rw [Fin.append_right]; rfl
          · refine Fin.lastCases ?_ (fun l => ?_) i
            · have := hk (Fin.last _)
              rw [append_one_snoc] at this
              simp only [Function.comp_apply, Fin.snoc_last] at this
              show w (Fin.castSucc (Fin.last _)) = Fin.append a ![y 0, w (Fin.last _)] (Fin.natAdd (m+1) 0)
              rw [Fin.append_right]; exact this
            · have := hk (Fin.castSucc l)
              rw [append_one_snoc] at this
              simp only [Function.comp_apply, Fin.snoc_castSucc] at this
              show w (Fin.castSucc (Fin.castSucc l)) = Fin.append a ![y 0, w (Fin.last _)] (Fin.castAdd 2 l)
              rw [Fin.append_left]; exact this
        show Fin.append a ![y 0, w (Fin.last _)] ∈ Y
        rw [← hw']; exact hw

variable {S}

/-- **A family of centre relations, uniformly in the parameter.** -/
theorem exists_centreFamily (L : List (S.AnyRep (m+1))) :
    ∃ Y : Set (Fin ((m+1)+2) → M),
      DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 2 => SortTag.vf)) Y ∧
      ∀ a : Fin (m+1) → VFType (M := M), Good L (vfValues a) (fibreAt Y (vfValues a)) := by
  have hC : DefinableOverBase S.base (fun _ => SortTag.vf) (sortedUniverse (fun _ : Fin (m+1) => SortTag.vf)) :=
    real_definableOverBase S.base _ _ (sortedUniverse_definable S.base.real _)
  obtain ⟨Y, hY, hgood⟩ := uniformize S (fun _ : Fin 2 => SortTag.vf) _ hC (Good L)
    (fun Y hY => good_definable S L Y hY)
    (fun a _ => ⟨_, cRel_definable (S.extendVF a) mmSub (mm_definableAtBase (S.extendVF a)) (slices S a L),
      good_cRel L a⟩)
  exact ⟨Y, hY, fun a => hgood _ (fun i => (a i).property)⟩

end FourierSection3
