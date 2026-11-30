import FourierSection3.GammaPull

/-!
# Moving exceptional cosets to their centres

Let `H` be `𝔐` or `𝒪` (any additive subgroup of `VF` definable over `S`) and `L` a list of
representatives on `VF`. The cosets of `H` on which the fibre code of some term of `L` is not
constant form a finite family `A` of balls definable over `S` (special-transformations
Lemma 3.18). By special-transformations Lemma 3.13 there is a centre function `c` on `A`, with
`c(D) ∈ D`, whose graph is definable over `S`. The **recentering map** `φ` sends a point of a
ball `D ∈ A` to `c(D)` and fixes every other point (`recenter`). It is a `GPointMap`: preimages of
`Γ`-definable sets are `Γ`-definable, and `φ(x)` is definable over `S⟨x⟩` (`recenterMap`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.BallImaginaries SpecialTransformations.Section3.CosetBallFamilies
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput gammaPointCode gammaPointSort vfAt)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-! ### Subgroups definable over `S` -/

/-- A subgroup of `VF` given by a set definable over `S` is definable in the sense of
`special_transformations`. -/
theorem subgroup_definableAtBase (H : AddSubgroup (VFType (M := M))) (D : VFSet S 0)
    (hD : ∀ x, x ∈ D.carrier ↔ x 0 ∈ H) :
    DefinableAtBase S.base .vf (Subtype.val '' (H : Set (VFType (M := M)))) := by
  have h : DefinableOverBase S.base (gammaPointSort (0+1) 0)
      (gammaPointCode '' {p : Point (M := M) (0+1) 0 | p.1 ∈ D.carrier}) := D.gamma
  have h2 := h.preimage_real (fun _ : Fin 1 => SortTag.vf) (fun i : Fin ((0+1)+0) => (i : Fin 1))
  unfold DefinableAtBase
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨x, hx, hxz⟩
    refine ⟨⟨((fun _ => x), Fin.elim0), (hD _).mpr hx, ?_⟩, ?_⟩
    · funext i
      fin_cases i
      exact hxz
    · intro i
      fin_cases i
      change iVF (z 0)
      rw [← hxz]
      exact x.property
  · rintro ⟨⟨p, hp, hpz⟩, -⟩
    exact ⟨p.1 0, (hD _).mp hp, congrFun hpz 0⟩

/-- `𝔐` as an additive subgroup of `VF`. -/
def mmSub : AddSubgroup (VFType (M := M)) where
  carrier := MMset
  add_mem' := MMset_add
  zero_mem' := (mem_MMset_iff 0).mpr (by
    rw [vval_zero, ← Values.infinity_eq_zero]
    exact lt_of_le_of_ne (Values.le_infinity _) (by rw [Values.infinity_eq_zero]; exact one_ne_zero))
  neg_mem' := fun {x} hx => by
    show -x ∈ MMset
    rw [mem_MMset_iff, vval_neg]; exact (mem_MMset_iff x).mp hx

theorem mm_definableAtBase :
    DefinableAtBase S.base .vf (Subtype.val '' ((mmSub : AddSubgroup (VFType (M := M))) : Set (VFType (M := M)))) :=
  subgroup_definableAtBase S mmSub (mmVF S) (fun _ => Iff.rfl)

/-! ### Families of balls -/

theorem closedPullback_union (X Y : Set (ClosedBallCodes.ClosedBall M)) :
    ClosedBallCodes.pullback (X ∪ Y) = ClosedBallCodes.pullback X ∪ ClosedBallCodes.pullback Y := by
  ext t
  constructor
  · rintro ⟨ht, h | h⟩
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
    · exact ⟨ht, Or.inl h⟩
    · exact ⟨ht, Or.inr h⟩

theorem openPullback_union (X Y : Set (OpenBallCodes.OpenBall M)) :
    OpenBallCodes.pullback (X ∪ Y) = OpenBallCodes.pullback X ∪ OpenBallCodes.pullback Y := by
  ext t
  constructor
  · rintro ⟨ht, h | h⟩
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
    · exact ⟨ht, Or.inl h⟩
    · exact ⟨ht, Or.inr h⟩

theorem familyDefinable_union {B : Base (M := M)} {X Y : Set (Ball M)}
    (hX : FamilyDefinableBase B X) (hY : FamilyDefinableBase B Y) :
    FamilyDefinableBase B (X ∪ Y) := by
  refine ⟨?_, ?_⟩
  · have he : closedFamily (X ∪ Y) = closedFamily X ∪ closedFamily Y := rfl
    rw [he, closedPullback_union]
    exact hX.1.union hY.1
  · have he : openFamily (X ∪ Y) = openFamily X ∪ openFamily Y := rfl
    rw [he, openPullback_union]
    exact hX.2.union hY.2

theorem familyDefinable_empty (B : Base (M := M)) : FamilyDefinableBase B (∅ : Set (Ball M)) := by
  refine ⟨?_, ?_⟩
  · have he : ClosedBallCodes.pullback (closedFamily (∅ : Set (Ball M))) = ∅ := by
      ext t; constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact h.elim
    rw [he]; exact DefinableOverBase.empty B _
  · have he : OpenBallCodes.pullback (openFamily (∅ : Set (Ball M))) = ∅ := by
      ext t; constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact h.elim
    rw [he]; exact DefinableOverBase.empty B _

/-! ### The exceptional balls of a list of representatives -/

variable (H : AddSubgroup (VFType (M := M)))

/-- The cosets of `H` on which the fibre code of some term of `L` is not constant. -/
def excBalls (L : List (S.AnyRep 0)) : Set (Ball M) :=
  {D | ∃ F ∈ L, D ∈ exceptionalBalls H (fibreCode S F.2)}

variable (hH : DefinableAtBase S.base .vf (Subtype.val '' (H : Set (VFType (M := M)))))

include hH in
theorem excBalls_finite : ∀ L : List (S.AnyRep 0), (excBalls S H L).Finite
  | [] => by
    convert Set.finite_empty
    ext D; constructor
    · rintro ⟨F, hF, -⟩; exact absurd hF (List.not_mem_nil)
    · intro h; exact h.elim
  | F :: L => by
    have hF : (exceptionalBalls H (fibreCode S F.2)).Finite :=
      exceptionalBalls_finite H _ (lemma_3_18_1_gamma_base S.C.model00 S.base H hH (fibreCode S F.2)
        (fibreCode_rv S F.2) (fibreCode_graph_definable S F.2))
    convert hF.union (excBalls_finite L)
    ext D; constructor
    · rintro ⟨G, hG, hD⟩
      rcases List.mem_cons.mp hG with rfl | hG
      · exact Or.inl hD
      · exact Or.inr ⟨G, hG, hD⟩
    · rintro (hD | ⟨G, hG, hD⟩)
      · exact ⟨F, List.mem_cons.mpr (Or.inl rfl), hD⟩
      · exact ⟨G, List.mem_cons.mpr (Or.inr hG), hD⟩

include hH in
theorem excBalls_definable : ∀ L : List (S.AnyRep 0), FamilyDefinableBase S.base (excBalls S H L)
  | [] => by
    convert familyDefinable_empty S.base
    ext D; constructor
    · rintro ⟨F, hF, -⟩; exact absurd hF (List.not_mem_nil)
    · intro h; exact h.elim
  | F :: L => by
    have hF := exceptionalBalls_definable_base S.base H hH (fibreCode S F.2) (fibreCode_rv S F.2)
      (fibreCode_graph_definable S F.2)
    convert familyDefinable_union hF (excBalls_definable L)
    ext D; constructor
    · rintro ⟨G, hG, hD⟩
      rcases List.mem_cons.mp hG with rfl | hG
      · exact Or.inl hD
      · exact Or.inr ⟨G, hG, hD⟩
    · rintro (hD | ⟨G, hG, hD⟩)
      · exact ⟨F, List.mem_cons.mpr (Or.inl rfl), hD⟩
      · exact ⟨G, List.mem_cons.mpr (Or.inr hG), hD⟩

/-- Every exceptional ball is a coset of `H`. -/
theorem excBalls_coset (L : List (S.AnyRep 0)) (D : Ball M) (hD : D ∈ excBalls S H L) :
    ∃ d : VFType (M := M) ⧸ H, underlying D = cosetBody H d := by
  obtain ⟨F, -, d, -, he⟩ := hD
  exact ⟨d, he.symm⟩

/-! ### Centres -/

include hH in
theorem excCenters_exist (L : List (S.AnyRep 0)) :
    ∃ c : excBalls S H L → M, (∀ D, c D ∈ underlying D.val) ∧
      CenterDefinableBase S.base (excBalls S H L) c :=
  BallImaginaries.lemma_3_13 (le_of_lt S.C.uncountable) S.C.saturated S.C.model00 S.base S.C.small
    S.generated _ (excBalls_finite S H hH L) (excBalls_definable S H hH L)

/-- The chosen centres of the exceptional balls. -/
def excCenter (L : List (S.AnyRep 0)) : excBalls S H L → M :=
  Classical.choose (excCenters_exist S H hH L)

theorem excCenter_mem (L : List (S.AnyRep 0)) (D : excBalls S H L) :
    excCenter S H hH L D ∈ underlying D.val :=
  (Classical.choose_spec (excCenters_exist S H hH L)).1 D

/-- The centre relation `{(x, c(D)) : x ∈ D ∈ A}`. -/
def cRel (L : List (S.AnyRep 0)) : Set (Fin 2 → M) :=
  centerRelation (excBalls S H L) (excCenter S H hH L)

theorem cRel_definable (L : List (S.AnyRep 0)) :
    DefinableOverBase S.base (fun _ => .vf) (cRel S H hH L) :=
  centerRelation_definable_base S.base _ _ (Classical.choose_spec (excCenters_exist S H hH L)).2

variable {S H hH}

theorem mem_coset_iff {d : VFType (M := M) ⧸ H} (x : VFType (M := M)) :
    x.val ∈ cosetBody H d ↔ QuotientAddGroup.mk' H x = d :=
  mem_cosetBody H d x

theorem sub_mem_of_mk_eq {x y : VFType (M := M)}
    (h : QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H y) : x - y ∈ H := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at h
  have h' := H.neg_mem h
  have he : -(-x + y) = x - y := by abel
  rwa [he] at h'

theorem mk_eq_of_sub_mem {x y : VFType (M := M)} (h : x - y ∈ H) :
    QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H y := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  have h' := H.neg_mem h
  have he : -(x - y) = -x + y := by abel
  rwa [he] at h'

/-- The centre relation is functional. -/
theorem cRel_functional (L : List (S.AnyRep 0)) (x : VFType (M := M)) (u v : M)
    (hu : ![x.val, u] ∈ cRel S H hH L) (hv : ![x.val, v] ∈ cRel S H hH L) : u = v := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨E, hxE, hEv⟩ := hv
  obtain ⟨d, hd⟩ := excBalls_coset S H L D.val D.property
  obtain ⟨e, he⟩ := excBalls_coset S H L E.val E.property
  have hxD' : x.val ∈ cosetBody H d := hd ▸ hxD
  have hxE' : x.val ∈ cosetBody H e := he ▸ hxE
  have hde : d = e := ((mem_coset_iff x).mp hxD').symm.trans ((mem_coset_iff x).mp hxE')
  have hDE : D = E := Subtype.ext (underlying_injective (by rw [hd, he, hde]))
  subst hDE
  exact hDu.symm.trans hEv

/-- The centre of the coset of `x` lies in that coset. -/
theorem cRel_center (L : List (S.AnyRep 0)) (x : VFType (M := M)) (u : M)
    (hu : ![x.val, u] ∈ cRel S H hH L) : ∃ u' : VFType (M := M), u'.val = u ∧ x - u' ∈ H := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨d, hd⟩ := excBalls_coset S H L D.val D.property
  have hc := excCenter_mem S H hH L D
  rw [hDu, hd] at hc
  obtain ⟨u', hu', rfl⟩ := hc
  have hxD' : x.val ∈ cosetBody H d := hd ▸ hxD
  refine ⟨u', rfl, sub_mem_of_mk_eq (((mem_coset_iff x).mp hxD').trans hu'.symm)⟩

/-- The centre relation depends only on the coset. -/
theorem cRel_coset (L : List (S.AnyRep 0)) (x y : VFType (M := M)) (u : M)
    (hu : ![x.val, u] ∈ cRel S H hH L) (hxy : x - y ∈ H) : ![y.val, u] ∈ cRel S H hH L := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨d, hd⟩ := excBalls_coset S H L D.val D.property
  have hxD' : x.val ∈ cosetBody H d := hd ▸ hxD
  refine ⟨D, ?_, hDu⟩
  change y.val ∈ underlying D.val
  rw [hd]
  exact (mem_coset_iff y).mpr ((mk_eq_of_sub_mem hxy).symm.trans ((mem_coset_iff x).mp hxD'))

variable (S H hH) in
/-- A coset on which the fibre code of a term is not constant has a centre. -/
theorem cRel_of_bad (L : List (S.AnyRep 0)) (F : S.AnyRep 0) (hF : F ∈ L) (x : VFType (M := M))
    (hx : QuotientAddGroup.mk' H x ∈ badClasses H (fibreCode S F.2)) :
    ∃ u, ![x.val, u] ∈ cRel S H hH L := by
  obtain ⟨D, hD⟩ := additive_coset_coded H (additive_subgroup_isBall_gamma_base S.C.model00 S.base H hH)
    (QuotientAddGroup.mk' H x)
  have hDexc : D ∈ excBalls S H L := ⟨F, hF, ⟨_, hx, hD.symm⟩⟩
  refine ⟨excCenter S H hH L ⟨D, hDexc⟩, ⟨D, hDexc⟩, ?_, rfl⟩
  change x.val ∈ underlying D
  rw [hD]
  exact ⟨x, rfl, rfl⟩

/-! ### The recentering map -/

variable (S H hH)

open Classical in
/-- **The recentering map**: a point of an exceptional coset goes to the centre of the coset; every
other point is fixed. -/
def recenter (L : List (S.AnyRep 0)) (z : Fin (0+1) → VFType (M := M)) : Fin (0+1) → VFType (M := M) :=
  if h : ∃ u : VFType (M := M), ![(z 0).val, u.val] ∈ cRel S H hH L then fun _ => Classical.choose h
  else z

variable {S H hH}

theorem recenter_of_mem (L : List (S.AnyRep 0)) (z : Fin (0+1) → VFType (M := M))
    (u : VFType (M := M)) (hu : ![(z 0).val, u.val] ∈ cRel S H hH L) :
    recenter S H hH L z = fun _ => u := by
  have h : ∃ u : VFType (M := M), ![(z 0).val, u.val] ∈ cRel S H hH L := ⟨u, hu⟩
  rw [recenter, dif_pos h]
  funext _
  exact Subtype.ext (cRel_functional L (z 0) _ _ (Classical.choose_spec h) hu)

theorem recenter_of_not_mem (L : List (S.AnyRep 0)) (z : Fin (0+1) → VFType (M := M))
    (h : ¬ ∃ u : VFType (M := M), ![(z 0).val, u.val] ∈ cRel S H hH L) :
    recenter S H hH L z = z := by
  rw [recenter, dif_neg h]

theorem exists_vf_of_cRel (L : List (S.AnyRep 0)) (x : VFType (M := M)) (u : M)
    (hu : ![x.val, u] ∈ cRel S H hH L) : ∃ u' : VFType (M := M), ![x.val, u'.val] ∈ cRel S H hH L := by
  obtain ⟨u', rfl, -⟩ := cRel_center L x u hu
  exact ⟨u', hu⟩

/-- `x - φ(x) ∈ H`. -/
theorem sub_recenter_mem (L : List (S.AnyRep 0)) (z : Fin (0+1) → VFType (M := M)) :
    z 0 - recenter S H hH L z 0 ∈ H := by
  by_cases h : ∃ u : VFType (M := M), ![(z 0).val, u.val] ∈ cRel S H hH L
  · obtain ⟨u, hu⟩ := h
    rw [recenter_of_mem L z u hu]
    obtain ⟨u', hu', hsub⟩ := cRel_center L (z 0) u.val hu
    have : u' = u := Subtype.ext hu'
    rw [← this]; exact hsub
  · rw [recenter_of_not_mem L z h, sub_self]; exact H.zero_mem

/-- The centre relation as a set of points of `VF²`. -/
def cRelP (L : List (S.AnyRep 0)) : Set (Point (M := M) 2 0) :=
  {p | ![(p.1 0).val, (p.1 1).val] ∈ cRel S H hH L}

variable (S H hH) in
theorem cRelP_gamma (L : List (S.AnyRep 0)) : GammaSetDefinable S.base (cRelP (S := S) (hH := hH) L) := by
  have h2 := (cRel_definable S H hH L).preimage_real (gammaPointSort 2 0) (fun i : Fin (2+0) => (i : Fin 2))
  change DefinableOverBase S.base (gammaPointSort 2 0) (gammaPointCode '' cRelP (S := S) (hH := hH) L)
  convert h2 using 1
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · have he : (gammaPointCode p ∘ fun i : Fin (2+0) => (i : Fin 2)) = ![(p.1 0).val, (p.1 1).val] := by
        funext i
        fin_cases i <;> rfl
      change (gammaPointCode p ∘ fun i : Fin (2+0) => (i : Fin 2)) ∈ cRel S H hH L
      rw [he]; exact hp
    · intro i
      fin_cases i
      · exact (p.1 0).property
      · exact (p.1 1).property
  · rintro ⟨hw, hs⟩
    have h0 : iVF (w 0) := hs 0
    have h1 : iVF (w 1) := hs 1
    refine ⟨(![⟨w 0, h0⟩, ⟨w 1, h1⟩], Fin.elim0), ?_, ?_⟩
    · have he : ![w 0, w 1] = (w ∘ fun i : Fin (2+0) => (i : Fin 2)) := by
        funext i
        fin_cases i <;> rfl
      change ![w 0, w 1] ∈ cRel S H hH L
      rw [he]; exact hw
    · funext i
      fin_cases i <;> rfl

variable (S H hH) in
/-- Preimages of `Γ`-definable sets under the recentering map are `Γ`-definable. -/
theorem recenter_pre (L : List (S.AnyRep 0)) (a : ℕ) (A' : Set (Point (M := M) (0+1) a))
    (hA' : GammaSetDefinable S.base A') :
    GammaSetDefinable S.base {q : Point (M := M) (0+1) a | (recenter S H hH L q.1, q.2) ∈ A'} := by
  have hKP := cRelP_gamma S H hH L
  have hW1 := gamma_mixed_coordinate_preimage hKP (fun i => i : Fin 2 → Fin 2) (Fin.elim0 : Fin 0 → Fin a)
  have hW2 := gamma_mixed_coordinate_preimage hA' (fun _ : Fin (0+1) => (1 : Fin 2))
    (fun i => i : Fin a → Fin a)
  have hW := (gammaLogicInput S.base).inter hW1 hW2
  have hP1 := (gammaLogicInput S.base).image_real
    (mixedCoordinatePointMap (fun _ : Fin (0+1) => (0 : Fin 2)) (fun i => i : Fin a → Fin a) S.base.real) hW
  have hDom := (gammaLogicInput S.base).image_real
    (mixedCoordinatePointMap (fun _ : Fin (0+1) => (0 : Fin 2)) (Fin.elim0 : Fin 0 → Fin 0) S.base.real) hKP
  have hDomA := gamma_mixed_coordinate_preimage hDom (fun i => i : Fin (0+1) → Fin (0+1))
    (Fin.elim0 : Fin 0 → Fin a)
  have hP2 := (gammaLogicInput S.base).sdiff hA' hDomA
  have hU := (gammaLogicInput S.base).union hP1 hP2
  convert hU using 1
  ext q
  constructor
  · intro hq
    by_cases h : ∃ u : VFType (M := M), ![(q.1 0).val, u.val] ∈ cRel S H hH L
    · obtain ⟨u, hu⟩ := h
      have hq' : ((fun _ => u), q.2) ∈ A' := by
        have h1 : (recenter S H hH L q.1, q.2) ∈ A' := hq
        rw [recenter_of_mem L q.1 u hu] at h1
        exact h1
      left
      refine ⟨⟨(![q.1 0, u], q.2), Set.mem_univ _⟩, ⟨hu, hq'⟩, ?_⟩
      refine Prod.ext (funext fun i => ?_) rfl
      fin_cases i
      rfl
    · have hq' : q ∈ A' := by
        have h1 : (recenter S H hH L q.1, q.2) ∈ A' := hq
        rw [recenter_of_not_mem L q.1 h] at h1
        exact h1
      right
      refine ⟨hq', ?_⟩
      rintro ⟨w, hw, hwq⟩
      apply h
      refine ⟨w.val.1 1, ?_⟩
      have h0 : w.val.1 0 = q.1 0 := congrFun (congrArg Prod.fst hwq) 0
      have hw' : ![(w.val.1 0).val, (w.val.1 1).val] ∈ cRel S H hH L := hw
      rw [h0] at hw'
      exact hw'
  · rintro (⟨w, ⟨hw1, hw2⟩, hwq⟩ | ⟨hqA, hqD⟩)
    · have h0 : w.val.1 0 = q.1 0 := congrFun (congrArg Prod.fst hwq) 0
      have h2 : w.val.2 = q.2 := congrArg Prod.snd hwq
      have hu : ![(q.1 0).val, (w.val.1 1).val] ∈ cRel S H hH L := by
        have h3 : ![(w.val.1 0).val, (w.val.1 1).val] ∈ cRel S H hH L := hw1
        rw [h0] at h3
        exact h3
      show (recenter S H hH L q.1, q.2) ∈ A'
      rw [recenter_of_mem L q.1 _ hu, ← h2]
      exact hw2
    · have h : ¬ ∃ u : VFType (M := M), ![(q.1 0).val, u.val] ∈ cRel S H hH L := by
        rintro ⟨u, hu⟩
        apply hqD
        refine ⟨⟨(![q.1 0, u], Fin.elim0), Set.mem_univ _⟩, hu, ?_⟩
        refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
        fin_cases i
        rfl
      show (recenter S H hH L q.1, q.2) ∈ A'
      rw [recenter_of_not_mem L q.1 h]
      exact hqA

/-- The centre of the coset of `z` is definable over `S⟨z⟩`. -/
theorem center_mem_extend (L : List (S.AnyRep 0)) (z : Fin (0+1) → VFType (M := M))
    (u : VFType (M := M)) (hu : ![(z 0).val, u.val] ∈ cRel S H hH L) :
    u.val ∈ (S.extendVF z).base.real := by
  let B' : Base (M := M) := ⟨S.base.real ∪ Set.range (fun j => (z j).val), S.base.gamma ∪ ∅⟩
  have hz0 : DefinableClosureAtBase B' .vf (z 0).val := by
    obtain ⟨σ, hσ⟩ := (subset_closureBase B').1 (Or.inr ⟨0, rfl⟩ : (z 0).val ∈ B'.real)
    have hs : σ = .vf := CanonicalStructure.sort_unique (inferInstance : M ⊨ Axioms.ACVF)
      (hσ.proper _ (Set.mem_singleton _)) (z 0).property
    subst hs
    exact hσ
  have hT := (tuple_singleton_definable_base B' (fun _ : Fin 1 => SortTag.vf) ![(z 0).val]
    (fun i => by fin_cases i; exact hz0)).preimage_real (fun _ : Fin 2 => SortTag.vf)
      (fun _ : Fin 1 => (0 : Fin 2))
  have hK' := (cRel_definable S H hH L).mono (C := B') Set.subset_union_left Set.subset_union_left
  have hImg := (hK'.inter hT).image_real (fun _ : Fin 1 => (1 : Fin 2))
  have hs : ((fun _ : Fin 2 => SortTag.vf) ∘ fun _ : Fin 1 => (1 : Fin 2)) = fun _ : Fin 1 => SortTag.vf := rfl
  rw [hs] at hImg
  have hu' : DefinableClosureAtBase B' .vf u.val := by
    unfold DefinableClosureAtBase DefinableAtBase
    convert hImg using 1
    ext w
    constructor
    · intro hw
      refine ⟨![(z 0).val, u.val], ⟨hu, ?_, ?_⟩, ?_⟩
      · show (fun _ : Fin 1 => (z 0).val) ∈ ({![(z 0).val]} : Set (Fin 1 → M))
        rw [Set.mem_singleton_iff]
        funext i
        fin_cases i
        rfl
      · intro i
        fin_cases i
        · exact (z 0).property
        · exact u.property
      · funext i
        fin_cases i
        exact (Set.mem_singleton_iff.mp hw).symm
    · rintro ⟨w', ⟨hw'K, hw'T, -⟩, rfl⟩
      have h0 : w' 0 = (z 0).val := congrFun (Set.mem_singleton_iff.mp hw'T) 0
      have e : w' = ![w' 0, w' 1] := funext fun i => by fin_cases i <;> rfl
      have hw'' : ![(z 0).val, w' 1] ∈ cRel S H hH L := by
        rw [← h0, ← e]
        exact hw'K
      exact cRel_functional L (z 0) _ _ hw'' hu
  exact ⟨.vf, hu'⟩

/-- `φ(z)` is definable over `S⟨z⟩`. -/
theorem recenter_mem (L : List (S.AnyRep 0)) (z : Fin (0+1) → VFType (M := M)) (i : Fin (0+1)) :
    (recenter S H hH L z i).val ∈ (S.extendVF z).base.real := by
  by_cases h : ∃ u : VFType (M := M), ![(z 0).val, u.val] ∈ cRel S H hH L
  · obtain ⟨u, hu⟩ := h
    rw [recenter_of_mem L z u hu]
    exact center_mem_extend L z u hu
  · rw [recenter_of_not_mem L z h]
    exact S.extendVF_contains z i

variable (S H hH) in
/-- **The recentering map** as a point map with `Γ`-definable preimages. -/
def recenterMap (L : List (S.AnyRep 0)) : GPointMap S 0 0 :=
  ⟨recenter S H hH L, recenter_pre S H hH L, recenter_mem L⟩

end FourierSection3
