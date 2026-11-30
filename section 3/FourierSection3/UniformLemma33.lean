import FourierSection3.RecenterFamily

/-!
# Lemma 3.3 uniformly in a parameter

**Theorem** (`exists_mm_codes`; the first normalization in the proof of Lemma B, without
`Γ`-parameters). Every `F ∈ fn(VF^{m+1} × VF, KRC)` that is `𝔐`-invariant in the last coordinate has
a representative `P` whose codes at `(a, d)` and `(a, d')` coincide whenever `d - d' ∈ 𝔐`, for every
`a`.

Proof. Take any representative `Q` and the family `Y` of centre relations of its terms
(`exists_centreFamily`, compactness). The **recentering map** `θ(a, d) = (a, u)` with `(d, u) ∈ Y_a`,
and `θ(a, d) = (a, d)` when there is no such `u`, is a `GPointMap` (`recenterFamMap`): preimages of
`Γ`-definable sets are `Γ`-definable and `θ(x)` is definable over `S⟨x⟩`. Put `P = θ^* Q`. Its value at
`x` is `Q(θ x)`, which is `F(x)` by `𝔐`-invariance, since `θ(x) - x ∈ {0}^{m+1} × 𝔐` and `θ(x)` is
definable over `S⟨x⟩`. Its codes at `(a, d)` are those of `Q` at `θ(a, d)`: on a coset of `𝔐` on which
`Y_a` is defined, `θ` is constant; on the other cosets the codes of `Q` are constant, since every bad
coset is in the domain of `Y_a`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput gammaPointCode gammaPointSort vfAt subCode)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M} {m : ℕ}

/-! ### A family of centre relations -/

/-- **A family of centre relations**: a set `Y ⊆ VF^{m+1} × VF²` definable over `S` whose fibre at every
`a` is a centre relation for the bad cosets of `L` at `a`. -/
structure CentreFamily (L : List (S.AnyRep (m+1))) where
  rel : Set (Fin ((m+1)+2) → M)
  defn : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1) => SortTag.vf) (fun _ : Fin 2 => SortTag.vf)) rel
  good : ∀ a : Fin (m+1) → VFType (M := M), Good L (vfValues a) (fibreAt rel (vfValues a))

theorem CentreFamily.exists (L : List (S.AnyRep (m+1))) : Nonempty (CentreFamily L) := by
  obtain ⟨Y, hY, hg⟩ := exists_centreFamily L
  exact ⟨⟨Y, hY, hg⟩⟩

variable {L : List (S.AnyRep (m+1))} (K : CentreFamily L)

theorem CentreFamily.vf {w : Fin ((m+1)+2) → M} (hw : w ∈ K.rel) (k : Fin ((m+1)+2)) : iVF (w k) := by
  have := K.defn.proper w hw k
  rw [append_const_vf] at this
  exact this

/-- `(d, u) ∈ Y_a`. -/
def CentreFamily.R (a : Fin (m+1) → VFType (M := M)) (d u : M) : Prop :=
  (Fin.append (vfValues a) ![d, u] : Fin ((m+1)+2) → M) ∈ K.rel

theorem CentreFamily.func (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)) {u v : M}
    (hu : K.R a d.val u) (hv : K.R a d.val v) : u = v := by
  have hu' : iVF u := by have := K.vf hu (Fin.natAdd (m+1) 1); rw [Fin.append_right] at this; exact this
  have hv' : iVF v := by have := K.vf hv (Fin.natAdd (m+1) 1); rw [Fin.append_right] at this; exact this
  have hs : (![d.val, u, v] : Fin 3 → M) ∈ sortedUniverse (fun _ => SortTag.vf) := fun k => by
    fin_cases k
    · exact d.property
    · exact hu'
    · exact hv'
  exact (K.good a).2.1 ![d.val, u, v] hs hu hv

theorem CentreFamily.sub_mem (a : Fin (m+1) → VFType (M := M)) (d u : VFType (M := M))
    (hu : K.R a d.val u.val) : d - u ∈ MMset := by
  have hs : (![d.val, u.val] : Fin 2 → M) ∈ sortedUniverse (fun _ => SortTag.vf) := fun k => by
    fin_cases k
    · exact d.property
    · exact u.property
  exact (subCode_mem_mmRaw d u).mp ((K.good a).1 ![d.val, u.val] hs hu)

theorem CentreFamily.coset (a : Fin (m+1) → VFType (M := M)) (d d' u : VFType (M := M))
    (hu : K.R a d.val u.val) (hdd' : d - d' ∈ MMset) : K.R a d'.val u.val := by
  have hs : (![d.val, d'.val, u.val] : Fin 3 → M) ∈ sortedUniverse (fun _ => SortTag.vf) := fun k => by
    fin_cases k
    · exact d.property
    · exact d'.property
    · exact u.property
  exact (K.good a).2.2.1 ![d.val, d'.val, u.val] hs hu ((subCode_mem_mmRaw d d').mpr hdd')

theorem CentreFamily.of_bad (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M))
    (hb : Fin.snoc (vfValues a) d.val ∈ mmBadSet S L) : ∃ u : VFType (M := M), K.R a d.val u.val := by
  have hs : (![d.val] : Fin 1 → M) ∈ sortedUniverse (fun _ => SortTag.vf) := fun k => by
    fin_cases k; exact d.property
  obtain ⟨u, hu⟩ := (K.good a).2.2.2 ![d.val] hs hb
  have hu' : iVF u := by have := K.vf hu (Fin.natAdd (m+1) 1); rw [Fin.append_right] at this; exact this
  exact ⟨⟨u, hu'⟩, hu⟩

/-! ### The recentering map -/

/-- **The recentering map** along a family of centre relations. -/
def CentreFamily.recenter (x : Fin (m+1+1) → VFType (M := M)) : Fin (m+1+1) → VFType (M := M) :=
  if h : ∃ u : VFType (M := M), K.R (fun i => x i.castSucc) (x (Fin.last _)).val u.val then
    Fin.snoc (fun i => x i.castSucc) (Classical.choose h)
  else x

theorem CentreFamily.recenter_of_mem (x : Fin (m+1+1) → VFType (M := M)) (u : VFType (M := M))
    (hu : K.R (fun i => x i.castSucc) (x (Fin.last _)).val u.val) :
    K.recenter x = Fin.snoc (fun i => x i.castSucc) u := by
  have h : ∃ u : VFType (M := M), K.R (fun i => x i.castSucc) (x (Fin.last _)).val u.val := ⟨u, hu⟩
  rw [CentreFamily.recenter, dif_pos h]
  congr 1
  exact Subtype.ext (K.func _ _ (Classical.choose_spec h) hu)

theorem CentreFamily.recenter_of_not_mem (x : Fin (m+1+1) → VFType (M := M))
    (h : ¬ ∃ u : VFType (M := M), K.R (fun i => x i.castSucc) (x (Fin.last _)).val u.val) :
    K.recenter x = x := by
  rw [CentreFamily.recenter, dif_neg h]

theorem CentreFamily.recenter_castSucc (x : Fin (m+1+1) → VFType (M := M)) (i : Fin (m+1)) :
    K.recenter x i.castSucc = x i.castSucc := by
  by_cases h : ∃ u : VFType (M := M), K.R (fun i => x i.castSucc) (x (Fin.last _)).val u.val
  · obtain ⟨u, hu⟩ := h
    rw [K.recenter_of_mem x u hu, Fin.snoc_castSucc]
  · rw [K.recenter_of_not_mem x h]

theorem CentreFamily.sub_recenter_mem (x : Fin (m+1+1) → VFType (M := M)) :
    x (Fin.last _) - K.recenter x (Fin.last _) ∈ MMset := by
  by_cases h : ∃ u : VFType (M := M), K.R (fun i => x i.castSucc) (x (Fin.last _)).val u.val
  · obtain ⟨u, hu⟩ := h
    rw [K.recenter_of_mem x u hu, Fin.snoc_last]
    exact K.sub_mem _ _ _ hu
  · rw [K.recenter_of_not_mem x h, sub_self]
    exact mmSub.zero_mem

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem snoc_init_last {α : Type} {p : ℕ} (x : Fin (p+1) → α) :
    (Fin.snoc (fun i => x i.castSucc) (x (Fin.last p)) : Fin (p+1) → α) = x :=
  Fin.snoc_init_self x

/-! ### The recentering map is a `GPointMap` -/

/-- The family as a set of points of `VF^{m+3}`. -/
def CentreFamily.relP : Set (Point (M := M) ((m+1)+2) 0) := {p | vfValues p.1 ∈ K.rel}

theorem CentreFamily.relP_gamma : GammaSetDefinable S.base K.relP := by
  have hY := K.defn
  rw [append_const_vf] at hY
  have hcode : ∀ p : Point (M := M) ((m+1)+2) 0, gammaPointCode p = vfValues p.1 := by
    intro p; funext i
    show Fin.append (fun i => (vfAt p i).val) (fun i => (p.2 i).val) (Fin.castAdd 0 i) = _
    rw [Fin.append_left]; rfl
  have hsort : gammaPointSort ((m+1)+2) 0 = fun _ => SortTag.vf := by
    funext i
    show Fin.append (fun _ => SortTag.vf) (fun _ => SortTag.rv) (Fin.castAdd 0 i) = _
    rw [Fin.append_left]
  have h2 := hY.preimage_real (fun _ => SortTag.vf) (fun i : Fin (((m+1)+2)+0) => (i : Fin ((m+1)+2)))
  change DefinableOverBase S.base (gammaPointSort ((m+1)+2) 0) (gammaPointCode '' K.relP)
  rw [hsort]
  convert h2 using 1
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · show gammaPointCode p ∈ K.rel
      rw [hcode]; exact hp
    · rw [hcode]; exact (p.1 i).property
  · rintro ⟨hw, hs⟩
    refine ⟨(fun i => ⟨w i, hs i⟩, Fin.elim0), ?_, ?_⟩
    · exact hw
    · rw [hcode]; rfl

/-- `(a, d, u) ↦ (a, d)`. -/
def ixD (m : ℕ) : Fin (m+1+1) → Fin ((m+1)+2) := Fin.lastCases (Fin.natAdd (m+1) 0) (fun i => Fin.castAdd 2 i)
/-- `(a, d, u) ↦ (a, u)`. -/
def ixU (m : ℕ) : Fin (m+1+1) → Fin ((m+1)+2) := Fin.lastCases (Fin.natAdd (m+1) 1) (fun i => Fin.castAdd 2 i)

theorem ixD_castSucc (i : Fin (m+1)) : ixD m i.castSucc = Fin.castAdd 2 i := by
  unfold ixD; exact Fin.lastCases_castSucc _

theorem ixD_last : ixD m (Fin.last (m+1)) = Fin.natAdd (m+1) 0 := by
  unfold ixD; exact Fin.lastCases_last

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_comp_ixD {α : Type} (a : Fin (m+1) → α) (d u : α) :
    (Fin.append a ![d, u] : Fin ((m+1)+2) → α) ∘ ixD m = Fin.snoc a d := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Function.comp_apply, ixD, Fin.lastCases_last, Fin.append_right, Fin.snoc_last]; rfl
  · simp only [Function.comp_apply, ixD, Fin.lastCases_castSucc, Fin.append_left, Fin.snoc_castSucc]

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_comp_ixU {α : Type} (a : Fin (m+1) → α) (d u : α) :
    (Fin.append a ![d, u] : Fin ((m+1)+2) → α) ∘ ixU m = Fin.snoc a u := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Function.comp_apply, ixU, Fin.lastCases_last, Fin.append_right, Fin.snoc_last]; rfl
  · simp only [Function.comp_apply, ixU, Fin.lastCases_castSucc, Fin.append_left, Fin.snoc_castSucc]

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_eta2 {α : Type} (w : Fin ((m+1)+2) → α) :
    w = Fin.append (fun i => w (Fin.castAdd 2 i)) ![w (Fin.natAdd (m+1) 0), w (Fin.natAdd (m+1) 1)] := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]
    fin_cases j <;> rfl

theorem vfValues_append2 (a : Fin (m+1) → VFType (M := M)) (d u : VFType (M := M)) :
    vfValues (Fin.append a ![d, u] : Fin ((m+1)+2) → VFType (M := M)) = Fin.append (vfValues a) ![d.val, u.val] := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [vfValues, Fin.append_left]
  · simp only [vfValues, Fin.append_right]
    fin_cases j <;> rfl

/-- **Preimages under the recentering map are `Γ`-definable.** -/
theorem CentreFamily.recenter_pre (a' : ℕ) (A' : Set (Point (M := M) (m+1+1) a'))
    (hA' : GammaSetDefinable S.base A') :
    GammaSetDefinable S.base {q : Point (M := M) (m+1+1) a' | (K.recenter q.1, q.2) ∈ A'} := by
  have hKP := K.relP_gamma
  have hW1 := gamma_mixed_coordinate_preimage hKP (fun i => i : Fin ((m+1)+2) → Fin ((m+1)+2))
    (Fin.elim0 : Fin 0 → Fin a')
  have hW2 := gamma_mixed_coordinate_preimage hA' (ixU m) (fun i => i : Fin a' → Fin a')
  have hW := (gammaLogicInput S.base).inter hW1 hW2
  have hP1 := (gammaLogicInput S.base).image_real
    (mixedCoordinatePointMap (ixD m) (fun i => i : Fin a' → Fin a') S.base.real) hW
  have hDom := (gammaLogicInput S.base).image_real
    (mixedCoordinatePointMap (ixD m) (Fin.elim0 : Fin 0 → Fin 0) S.base.real) hKP
  have hDomA := gamma_mixed_coordinate_preimage hDom (fun i => i : Fin (m+1+1) → Fin (m+1+1))
    (Fin.elim0 : Fin 0 → Fin a')
  have hP2 := (gammaLogicInput S.base).sdiff hA' hDomA
  have hU := (gammaLogicInput S.base).union hP1 hP2
  convert hU using 1
  ext q
  constructor
  · intro hq
    by_cases h : ∃ u : VFType (M := M), K.R (fun i => q.1 i.castSucc) (q.1 (Fin.last _)).val u.val
    · obtain ⟨u, hu⟩ := h
      have hq' : (Fin.snoc (fun i => q.1 i.castSucc) u, q.2) ∈ A' := by
        have h1 : (K.recenter q.1, q.2) ∈ A' := hq
        rwa [K.recenter_of_mem q.1 u hu] at h1
      left
      let w : Fin ((m+1)+2) → VFType (M := M) := Fin.append (fun i => q.1 i.castSucc) ![q.1 (Fin.last _), u]
      refine ⟨⟨(w, q.2), Set.mem_univ _⟩, ⟨?_, ?_⟩, ?_⟩
      · show vfValues (w ∘ fun i => i) ∈ K.rel
        have : vfValues (w ∘ fun i => i) = Fin.append (vfValues fun i => q.1 i.castSucc) ![(q.1 (Fin.last _)).val, u.val] :=
          vfValues_append2 _ _ _
        rw [this]; exact hu
      · show (w ∘ ixU m, q.2 ∘ fun i => i) ∈ A'
        rw [append_comp_ixU]; exact hq'
      · exact Prod.ext (show w ∘ ixD m = q.1 by rw [append_comp_ixD, snoc_init_last]) rfl
    · have hq' : q ∈ A' := by
        have h1 : (K.recenter q.1, q.2) ∈ A' := hq
        rwa [K.recenter_of_not_mem q.1 h] at h1
      right
      refine ⟨hq', ?_⟩
      rintro ⟨w, hw, hwq⟩
      have hw' : vfValues w.val.1 ∈ K.rel := hw
      have hq1 : w.val.1 ∘ ixD m = q.1 := congrArg Prod.fst hwq
      have hwe := append_eta2 w.val.1
      have hqa : (fun i => q.1 i.castSucc) = fun i => w.val.1 (Fin.castAdd 2 i) := by
        rw [← hq1]; funext i
        show w.val.1 (ixD m i.castSucc) = w.val.1 (Fin.castAdd 2 i)
        rw [ixD_castSucc]
      have hqd : q.1 (Fin.last _) = w.val.1 (Fin.natAdd (m+1) 0) := by
        rw [← hq1]
        show w.val.1 (ixD m (Fin.last _)) = _
        rw [ixD_last]
      apply h
      refine ⟨w.val.1 (Fin.natAdd (m+1) 1), ?_⟩
      rw [hqa, hqd]
      show (Fin.append (vfValues fun i => w.val.1 (Fin.castAdd 2 i))
        ![(w.val.1 (Fin.natAdd (m+1) 0)).val, (w.val.1 (Fin.natAdd (m+1) 1)).val] : Fin ((m+1)+2) → M) ∈ K.rel
      rw [← vfValues_append2, ← hwe]; exact hw'
  · rintro (⟨w, ⟨hw1, hw2⟩, hwq⟩ | ⟨hqA, hqD⟩)
    · have hw1' : vfValues w.val.1 ∈ K.rel := hw1
      have hq1 : w.val.1 ∘ ixD m = q.1 := congrArg Prod.fst hwq
      have hq2 : w.val.2 = q.2 := congrArg Prod.snd hwq
      let a : Fin (m+1) → VFType (M := M) := fun i => w.val.1 (Fin.castAdd 2 i)
      have hwe := append_eta2 w.val.1
      have hqa : (fun i => q.1 i.castSucc) = a := by
        rw [← hq1]; funext i
        show w.val.1 (ixD m i.castSucc) = w.val.1 (Fin.castAdd 2 i)
        rw [ixD_castSucc]
      have hqd : q.1 (Fin.last _) = w.val.1 (Fin.natAdd (m+1) 0) := by
        rw [← hq1]
        show w.val.1 (ixD m (Fin.last _)) = _
        rw [ixD_last]
      have hu : K.R (fun i => q.1 i.castSucc) (q.1 (Fin.last _)).val (w.val.1 (Fin.natAdd (m+1) 1)).val := by
        rw [hqa, hqd]
        show (Fin.append (vfValues a) ![(w.val.1 (Fin.natAdd (m+1) 0)).val, (w.val.1 (Fin.natAdd (m+1) 1)).val] :
          Fin ((m+1)+2) → M) ∈ K.rel
        rw [← vfValues_append2, ← hwe]; exact hw1'
      show (K.recenter q.1, q.2) ∈ A'
      rw [K.recenter_of_mem q.1 _ hu, ← hq2, hqa]
      have h2 : (w.val.1 ∘ ixU m, w.val.2 ∘ fun i => i) ∈ A' := hw2
      have e : w.val.1 ∘ ixU m = Fin.snoc a (w.val.1 (Fin.natAdd (m+1) 1)) := by
        conv_lhs => rw [hwe]
        rw [append_comp_ixU]
      rw [e] at h2
      exact h2
    · have h : ¬ ∃ u : VFType (M := M), K.R (fun i => q.1 i.castSucc) (q.1 (Fin.last _)).val u.val := by
        rintro ⟨u, hu⟩
        apply hqD
        let w : Fin ((m+1)+2) → VFType (M := M) := Fin.append (fun i => q.1 i.castSucc) ![q.1 (Fin.last _), u]
        refine ⟨⟨(w, Fin.elim0), Set.mem_univ _⟩, ?_, ?_⟩
        · show vfValues w ∈ K.rel
          rw [vfValues_append2]; exact hu
        · refine Prod.ext ?_ (funext fun i => i.elim0)
          show w ∘ ixD m = q.1
          rw [append_comp_ixD, snoc_init_last]
      show (K.recenter q.1, q.2) ∈ A'
      rw [K.recenter_of_not_mem q.1 h]
      exact hqA

/-- **The centre of `x` is definable over `S⟨x⟩`.** -/
theorem CentreFamily.recenter_mem (x : Fin (m+1+1) → VFType (M := M)) (i : Fin (m+1+1)) :
    (K.recenter x i).val ∈ (S.extendVF x).base.real := by
  by_cases h : ∃ u : VFType (M := M), K.R (fun i => x i.castSucc) (x (Fin.last _)).val u.val
  · obtain ⟨u, hu⟩ := h
    rw [K.recenter_of_mem x u hu]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      -- the fibre of `Y` at `x` is `{u}`
      have hY : DefinableOverBase S.base (Fin.append (fun _ : Fin (m+1+1) => SortTag.vf)
          (fun _ : Fin 1 => SortTag.vf)) (K.rel : Set (Fin ((m+1+1)+1) → M)) := by
        have := K.defn
        rw [append_const_vf] at this ⊢
        exact this
      have hfib := fibreAt_definable_extend (p := m+1+1) (q := 1) S hY x
      have he : fibreAt (p := m+1+1) (q := 1) K.rel (vfValues x) = {![u.val]} := by
        ext y
        have hxy : (Fin.append (vfValues x) y : Fin ((m+1+1)+1) → M) =
            Fin.append (vfValues fun i => x i.castSucc) ![(x (Fin.last _)).val, y 0] := by
          funext k
          refine Fin.lastCases ?_ (fun l => ?_) k
          · show Fin.append (vfValues x) y (Fin.natAdd (m+1+1) 0) =
              Fin.append (vfValues fun i => x i.castSucc) ![(x (Fin.last _)).val, y 0] (Fin.natAdd (m+1) 1)
            rw [Fin.append_right, Fin.append_right]; rfl
          · refine Fin.lastCases ?_ (fun l' => ?_) l
            · show Fin.append (vfValues x) y (Fin.castAdd 1 (Fin.last _)) =
                Fin.append (vfValues fun i => x i.castSucc) ![(x (Fin.last _)).val, y 0] (Fin.natAdd (m+1) 0)
              rw [Fin.append_left, Fin.append_right]; rfl
            · show Fin.append (vfValues x) y (Fin.castAdd 1 (Fin.castSucc l')) =
                Fin.append (vfValues fun i => x i.castSucc) ![(x (Fin.last _)).val, y 0] (Fin.castAdd 2 l')
              rw [Fin.append_left, Fin.append_left]; rfl
        constructor
        · intro hy
          have hy' : K.R (fun i => x i.castSucc) (x (Fin.last _)).val (y 0) := by
            show _ ∈ K.rel; rw [← hxy]; exact hy
          have := K.func _ _ hy' hu
          rw [Set.mem_singleton_iff]
          funext k; fin_cases k; exact this
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          show Fin.append (vfValues x) y ∈ K.rel
          rw [hxy, hy]; exact hu
      rw [he] at hfib
      have hcl : DefinableClosureAtBase (S.extendVF x).base .vf u.val := by
        unfold DefinableClosureAtBase DefinableAtBase
        convert hfib using 1
        ext y
        simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact ⟨fun h => funext fun k => by fin_cases k; exact h, fun h => congrFun h 0⟩
      have : u.val ∈ (closureBase (S.extendVF x).base).real := ⟨.vf, hcl⟩
      rwa [(S.extendVF x).closureBase_base] at this
    · rw [Fin.snoc_castSucc]; exact S.extendVF_contains x _
  · rw [K.recenter_of_not_mem x h]
    exact S.extendVF_contains x i

/-- **The recentering map** as a point map with `Γ`-definable preimages. -/
def CentreFamily.recenterMap : GPointMap S (m+1) (m+1) :=
  ⟨K.recenter, K.recenter_pre, K.recenter_mem⟩

/-! ### Lemma 3.3 uniformly in a parameter -/

/-- **Recentering along a family of centre relations**: the pullback has the same values and codes
constant on the cosets of `𝔐`. -/
theorem mm_codes_of_family (F : S.Fn (m+1)) (hF : LastInv S MMset F) (Q : S.FRep (m+1))
    (hQ : (⟦Q⟧ : S.Fn (m+1)) = F) (K : CentreFamily (Q.pos ++ Q.neg)) :
    (⟦frepGPull K.recenterMap Q⟧ : S.Fn (m+1)) = F ∧
      ∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
        CodesEq S (frepGPull K.recenterMap Q) (Fin.snoc a d) (Fin.snoc a d') := by
  let L := Q.pos ++ Q.neg
  let θ := K.recenterMap
  refine ⟨?_, ?_⟩
  · -- the values
    rw [← hQ]
    apply Quotient.sound
    intro x
    show (frepGPull θ Q).value x = Q.value x
    rw [value_frepGPull]
    let e := x (Fin.last _) - θ.toFun x (Fin.last _)
    have he : e ∈ MMset := K.sub_recenter_mem x
    have hin : ∀ i : Fin (m+1), θ.toFun x i.castSucc = x i.castSucc := K.recenter_castSucc x
    have hlast : θ.toFun x (Fin.last _) = x (Fin.last _) - e := by
      show θ.toFun x (Fin.last _) = x (Fin.last _) - (x (Fin.last _) - θ.toFun x (Fin.last _))
      rw [sub_sub_cancel]
    have hemem : e.val ∈ (S.extendVF x).base.real :=
      sub_mem_base _ (S.extendVF_contains x _) (θ.mem x _)
    let T := S.extendVF (Fin.snoc x e)
    have h : (S.extendVF x).Le T :=
      S.le_extendVF_of_mem _ _ (fun i => by
        have := S.extendVF_contains (Fin.snoc x e) (Fin.castSucc i)
        rwa [Fin.snoc_castSucc] at this)
    have h3 : T.Le (S.extendVF x) :=
      S.le_extendVF_of_mem _ _ (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact hemem
        · rw [Fin.snoc_castSucc]; exact S.extendVF_contains x j)
    have h' : (S.extendVF (θ.toFun x)).Le T := Le.trans' (θ.le x) h
    have hfv : ∀ z, F.value z = Q.value z := fun z => by rw [← hQ]; rfl
    have hinv := hF x (θ.toFun x) e he hin hlast h h'
    rw [hfv, hfv] at hinv
    calc krcExt (θ.le x) (Q.value (θ.toFun x))
        = krcExt (Le.trans' h h3) (krcExt (θ.le x) (Q.value (θ.toFun x))) :=
          (krcExt_refl _ _ _).symm
      _ = krcExt h3 (krcExt h (krcExt (θ.le x) (Q.value (θ.toFun x)))) :=
          (krcExt_comp h h3 _).symm
      _ = krcExt h3 (krcExt h' (Q.value (θ.toFun x))) :=
          congrArg (krcExt h3) (krcExt_comp (θ.le x) h _)
      _ = krcExt h3 (krcExt h (Q.value x)) := congrArg (krcExt h3) hinv.symm
      _ = krcExt (Le.trans' h h3) (Q.value x) := krcExt_comp h h3 _
      _ = Q.value x := krcExt_refl _ _ _
  · -- the codes
    intro a d d' hdd' F' hF'
    have hF'' : F' ∈ (Q.pos ++ Q.neg).map (fun G => (⟨G.1, gPullRep S θ G.2⟩ : S.AnyRep (m+1))) := by
      rcases List.mem_append.mp hF' with h | h
      · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨G, List.mem_append.mpr (Or.inl hG), rfl⟩
      · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨G, List.mem_append.mpr (Or.inr hG), rfl⟩
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF''
    show code S (gPullRep S θ G.2) (Fin.snoc a d) = code S (gPullRep S θ G.2) (Fin.snoc a d')
    rw [code_gPullRep_eq_iff]
    have hia : ∀ e : VFType (M := M), (fun i => (Fin.snoc a e : Fin (m+1+1) → VFType (M := M)) i.castSucc) = a :=
      fun e => funext fun i => by simp only [Fin.snoc_castSucc]
    have hla : ∀ e : VFType (M := M), (Fin.snoc a e : Fin (m+1+1) → VFType (M := M)) (Fin.last _) = e :=
      fun e => by simp only [Fin.snoc_last]
    by_cases h : ∃ u : VFType (M := M), K.R a d.val u.val
    · obtain ⟨u, hu⟩ := h
      have hu' : K.R a d'.val u.val := K.coset a d d' u hu hdd'
      have e1 : θ.toFun (Fin.snoc a d) = Fin.snoc a u := by
        show K.recenter (Fin.snoc a d) = _
        rw [K.recenter_of_mem _ u (by rw [hia, hla]; exact hu), hia]
      have e2 : θ.toFun (Fin.snoc a d') = Fin.snoc a u := by
        show K.recenter (Fin.snoc a d') = _
        rw [K.recenter_of_mem _ u (by rw [hia, hla]; exact hu'), hia]
      rw [e1, e2]
    · have h' : ¬ ∃ u : VFType (M := M), K.R a d'.val u.val := by
        rintro ⟨u, hu⟩
        have hd'd : d' - d ∈ MMset := by
          have := mmSub.neg_mem hdd'; rwa [neg_sub] at this
        exact h ⟨u, K.coset a d' d u hu hd'd⟩
      have e1 : θ.toFun (Fin.snoc a d) = Fin.snoc a d := by
        show K.recenter (Fin.snoc a d) = _
        exact K.recenter_of_not_mem _ (by rw [hia, hla]; exact h)
      have e2 : θ.toFun (Fin.snoc a d') = Fin.snoc a d' := by
        show K.recenter (Fin.snoc a d') = _
        exact K.recenter_of_not_mem _ (by rw [hia, hla]; exact h')
      rw [e1, e2]
      by_contra hne
      exact h (K.of_bad a d ((mem_mmBadSet L a d).mpr ⟨d', hdd', G, hG, hne⟩))

variable (S) in
/-- **Lemma 3.3, uniformly in a parameter.** A function on `VF^{m+1} × VF` that is `𝔐`-invariant in
the last coordinate has a representative whose codes at `(a, d)` and `(a, d')` coincide whenever
`d - d' ∈ 𝔐`. -/
theorem exists_mm_codes (F : S.Fn (m+1)) (hF : LastInv S MMset F) :
    ∃ P : S.FRep (m+1), (⟦P⟧ : S.Fn (m+1)) = F ∧
      ∀ (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
        CodesEq S P (Fin.snoc a d) (Fin.snoc a d') := by
  obtain ⟨Q, hQ⟩ := Quotient.exists_rep F
  obtain ⟨K⟩ := CentreFamily.exists (Q.pos ++ Q.neg)
  exact ⟨_, mm_codes_of_family F hF Q hQ K⟩

end FourierSection3
