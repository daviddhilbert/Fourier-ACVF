import FourierSection3.Lemma33

/-!
# Recentering along a definable centre relation

The recentering map of `Recenter` only uses that the centre relation `K ⊆ VF²` is definable over
`S` and functional in its first coordinate. For any such relation (`CenterRel`), the map sending
`x` to the unique `u` with `(x, u) ∈ K`, and fixing `x` when there is none, is a `GPointMap`
(`recenterGMap`): preimages of `Γ`-definable sets are `Γ`-definable (`recenterG_pre`) and the
image of `x` is definable over `S⟨x⟩` (`recenterG_mem`). This is used for the cosets of `1 + 𝔐`
in Lemma 3.3 (`Lemma33RV`).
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

/-- **A centre relation**: a relation on `VF` definable over `S`, functional in its first
coordinate, with values in `VF`. -/
structure CenterRel where
  rel : Set (Fin 2 → M)
  defn : DefinableOverBase S.base (fun _ => .vf) rel
  func : ∀ (x : VFType (M := M)) (u v : M), ![x.val, u] ∈ rel → ![x.val, v] ∈ rel → u = v

variable {S}

open Classical in
/-- **The recentering map** along `K`. -/
def recenterG (K : CenterRel S) (z : Fin (0+1) → VFType (M := M)) : Fin (0+1) → VFType (M := M) :=
  if h : ∃ u : VFType (M := M), ![(z 0).val, u.val] ∈ K.rel then fun _ => Classical.choose h else z

theorem recenterG_of_mem (K : CenterRel S) (z : Fin (0+1) → VFType (M := M))
    (u : VFType (M := M)) (hu : ![(z 0).val, u.val] ∈ K.rel) :
    recenterG K z = fun _ => u := by
  have h : ∃ u : VFType (M := M), ![(z 0).val, u.val] ∈ K.rel := ⟨u, hu⟩
  rw [recenterG, dif_pos h]
  funext _
  exact Subtype.ext (K.func (z 0) _ _ (Classical.choose_spec h) hu)

theorem recenterG_of_not_mem (K : CenterRel S) (z : Fin (0+1) → VFType (M := M))
    (h : ¬ ∃ u : VFType (M := M), ![(z 0).val, u.val] ∈ K.rel) :
    recenterG K z = z := by
  rw [recenterG, dif_neg h]

/-- The relation as a set of points of `VF²`. -/
def relP (K : CenterRel S) : Set (Point (M := M) 2 0) :=
  {p | ![(p.1 0).val, (p.1 1).val] ∈ K.rel}

theorem relP_gamma (K : CenterRel S) : GammaSetDefinable S.base (relP K) := by
  have h2 := K.defn.preimage_real (gammaPointSort 2 0) (fun i : Fin (2+0) => (i : Fin 2))
  change DefinableOverBase S.base (gammaPointSort 2 0) (gammaPointCode '' relP K)
  convert h2 using 1
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · have he : (gammaPointCode p ∘ fun i : Fin (2+0) => (i : Fin 2)) = ![(p.1 0).val, (p.1 1).val] := by
        funext i
        fin_cases i <;> rfl
      change (gammaPointCode p ∘ fun i : Fin (2+0) => (i : Fin 2)) ∈ K.rel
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
      change ![w 0, w 1] ∈ K.rel
      rw [he]; exact hw
    · funext i
      fin_cases i <;> rfl

/-- **Preimages of `Γ`-definable sets under the recentering map are `Γ`-definable.** -/
theorem recenterG_pre (K : CenterRel S) (a : ℕ) (A' : Set (Point (M := M) (0+1) a))
    (hA' : GammaSetDefinable S.base A') :
    GammaSetDefinable S.base {q : Point (M := M) (0+1) a | (recenterG K q.1, q.2) ∈ A'} := by
  have hKP := relP_gamma K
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
    by_cases h : ∃ u : VFType (M := M), ![(q.1 0).val, u.val] ∈ K.rel
    · obtain ⟨u, hu⟩ := h
      have hq' : ((fun _ => u), q.2) ∈ A' := by
        have h1 : (recenterG K q.1, q.2) ∈ A' := hq
        rw [recenterG_of_mem K q.1 u hu] at h1
        exact h1
      left
      refine ⟨⟨(![q.1 0, u], q.2), Set.mem_univ _⟩, ⟨hu, hq'⟩, ?_⟩
      refine Prod.ext (funext fun i => ?_) rfl
      fin_cases i
      rfl
    · have hq' : q ∈ A' := by
        have h1 : (recenterG K q.1, q.2) ∈ A' := hq
        rw [recenterG_of_not_mem K q.1 h] at h1
        exact h1
      right
      refine ⟨hq', ?_⟩
      rintro ⟨w, hw, hwq⟩
      apply h
      refine ⟨w.val.1 1, ?_⟩
      have h0 : w.val.1 0 = q.1 0 := congrFun (congrArg Prod.fst hwq) 0
      have hw' : ![(w.val.1 0).val, (w.val.1 1).val] ∈ K.rel := hw
      rw [h0] at hw'
      exact hw'
  · rintro (⟨w, ⟨hw1, hw2⟩, hwq⟩ | ⟨hqA, hqD⟩)
    · have h0 : w.val.1 0 = q.1 0 := congrFun (congrArg Prod.fst hwq) 0
      have h2 : w.val.2 = q.2 := congrArg Prod.snd hwq
      have hu : ![(q.1 0).val, (w.val.1 1).val] ∈ K.rel := by
        have h3 : ![(w.val.1 0).val, (w.val.1 1).val] ∈ K.rel := hw1
        rw [h0] at h3
        exact h3
      show (recenterG K q.1, q.2) ∈ A'
      rw [recenterG_of_mem K q.1 _ hu, ← h2]
      exact hw2
    · have h : ¬ ∃ u : VFType (M := M), ![(q.1 0).val, u.val] ∈ K.rel := by
        rintro ⟨u, hu⟩
        apply hqD
        refine ⟨⟨(![q.1 0, u], Fin.elim0), Set.mem_univ _⟩, hu, ?_⟩
        refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
        fin_cases i
        rfl
      show (recenterG K q.1, q.2) ∈ A'
      rw [recenterG_of_not_mem K q.1 h]
      exact hqA

/-- **The centre of `z` is definable over `S⟨z⟩`.** -/
theorem centerG_mem_extend (K : CenterRel S) (z : Fin (0+1) → VFType (M := M))
    (u : VFType (M := M)) (hu : ![(z 0).val, u.val] ∈ K.rel) :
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
  have hK' := K.defn.mono (C := B') Set.subset_union_left Set.subset_union_left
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
      have hw'' : ![(z 0).val, w' 1] ∈ K.rel := by
        rw [← h0, ← e]
        exact hw'K
      exact K.func (z 0) _ _ hw'' hu
  exact ⟨.vf, hu'⟩

theorem recenterG_mem (K : CenterRel S) (z : Fin (0+1) → VFType (M := M)) (i : Fin (0+1)) :
    (recenterG K z i).val ∈ (S.extendVF z).base.real := by
  by_cases h : ∃ u : VFType (M := M), ![(z 0).val, u.val] ∈ K.rel
  · obtain ⟨u, hu⟩ := h
    rw [recenterG_of_mem K z u hu]
    exact centerG_mem_extend K z u hu
  · rw [recenterG_of_not_mem K z h]
    exact S.extendVF_contains z i

/-- **The recentering map** along `K` as a point map with `Γ`-definable preimages. -/
def recenterGMap (K : CenterRel S) : GPointMap S 0 0 :=
  ⟨recenterG K, recenterG_pre K, recenterG_mem K⟩

end FourierSection3
