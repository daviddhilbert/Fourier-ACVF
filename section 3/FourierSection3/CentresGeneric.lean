import FourierSection3.Recenter

/-!
# Centres of exceptional cosets for definable code functions

`Recenter` chooses centres for the cosets of a definable subgroup `H` on which the code of some
term of a representative is not constant. The same construction works for any finite list of
functions `VF → P(RV^k)` with graphs definable over `S` (`CodeFun`): the exceptional cosets form a
finite family definable over `S` (*Special transformations*, Lemma 3.18), with centres from its
Lemma 3.13 (`cRelF`). The centre relation is functional (`cRelF_functional`), sends a point to a point
of its coset (`cRelF_center`), depends only on the coset (`cRelF_coset`) and is defined on every
exceptional coset (`cRelF_of_bad`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.BallImaginaries SpecialTransformations.Section3.CosetBallFamilies
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-- **A code function** `VF → P(RV^k)` whose graph is definable over `S`. -/
structure CodeFun (S : Setting M) where
  k : ℕ
  f : VFType (M := M) → Set (Fin k → M)
  rv : ∀ x ys, ys ∈ f x → ∀ i, iRV (ys i)
  defn : DefinableOverBase S.base MixedPolynomialSyntax.contextSort (BallFibreConstancy.graph f)

variable (H : AddSubgroup (VFType (M := M)))

/-- The cosets of `H` on which some function of the list is not constant. -/
def excBallsF (L : List (CodeFun S)) : Set (Ball M) :=
  {D | ∃ g ∈ L, D ∈ exceptionalBalls H g.f}

variable (hH : DefinableAtBase S.base .vf (Subtype.val '' (H : Set (VFType (M := M)))))

include hH in
theorem excBallsF_finite : ∀ L : List (CodeFun S), (excBallsF S H L).Finite
  | [] => by
    convert Set.finite_empty
    ext D; constructor
    · rintro ⟨g, hg, -⟩; exact absurd hg (List.not_mem_nil)
    · intro h; exact h.elim
  | g :: L => by
    have hg : (exceptionalBalls H g.f).Finite :=
      exceptionalBalls_finite H _ (lemma_3_18_1_gamma_base S.C.model00 S.base H hH g.f g.rv g.defn)
    convert hg.union (excBallsF_finite L)
    ext D; constructor
    · rintro ⟨g', hg', hD⟩
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact Or.inl hD
      · exact Or.inr ⟨g', hg', hD⟩
    · rintro (hD | ⟨g', hg', hD⟩)
      · exact ⟨g, List.mem_cons.mpr (Or.inl rfl), hD⟩
      · exact ⟨g', List.mem_cons.mpr (Or.inr hg'), hD⟩

include hH in
theorem excBallsF_definable : ∀ L : List (CodeFun S), FamilyDefinableBase S.base (excBallsF S H L)
  | [] => by
    convert familyDefinable_empty S.base
    ext D; constructor
    · rintro ⟨g, hg, -⟩; exact absurd hg (List.not_mem_nil)
    · intro h; exact h.elim
  | g :: L => by
    have hg := exceptionalBalls_definable_base S.base H hH g.f g.rv g.defn
    convert familyDefinable_union hg (excBallsF_definable L)
    ext D; constructor
    · rintro ⟨g', hg', hD⟩
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact Or.inl hD
      · exact Or.inr ⟨g', hg', hD⟩
    · rintro (hD | ⟨g', hg', hD⟩)
      · exact ⟨g, List.mem_cons.mpr (Or.inl rfl), hD⟩
      · exact ⟨g', List.mem_cons.mpr (Or.inr hg'), hD⟩

theorem excBallsF_coset (L : List (CodeFun S)) (D : Ball M) (hD : D ∈ excBallsF S H L) :
    ∃ d : VFType (M := M) ⧸ H, underlying D = cosetBody H d := by
  obtain ⟨g, -, d, -, he⟩ := hD
  exact ⟨d, he.symm⟩

include hH in
theorem excCentersF_exist (L : List (CodeFun S)) :
    ∃ c : excBallsF S H L → M, (∀ D, c D ∈ underlying D.val) ∧
      CenterDefinableBase S.base (excBallsF S H L) c :=
  BallImaginaries.lemma_3_13 (le_of_lt S.C.uncountable) S.C.saturated S.C.model00 S.base S.C.small
    S.generated _ (excBallsF_finite S H hH L) (excBallsF_definable S H hH L)

/-- The chosen centres. -/
def excCenterF (L : List (CodeFun S)) : excBallsF S H L → M :=
  Classical.choose (excCentersF_exist S H hH L)

theorem excCenterF_mem (L : List (CodeFun S)) (D : excBallsF S H L) :
    excCenterF S H hH L D ∈ underlying D.val :=
  (Classical.choose_spec (excCentersF_exist S H hH L)).1 D

/-- **The centre relation** of a list of code functions. -/
def cRelF (L : List (CodeFun S)) : Set (Fin 2 → M) :=
  centerRelation (excBallsF S H L) (excCenterF S H hH L)

theorem cRelF_definable (L : List (CodeFun S)) :
    DefinableOverBase S.base (fun _ => .vf) (cRelF S H hH L) :=
  centerRelation_definable_base S.base _ _ (Classical.choose_spec (excCentersF_exist S H hH L)).2

variable {S H hH}

theorem cRelF_functional (L : List (CodeFun S)) (x : VFType (M := M)) (u v : M)
    (hu : ![x.val, u] ∈ cRelF S H hH L) (hv : ![x.val, v] ∈ cRelF S H hH L) : u = v := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨E, hxE, hEv⟩ := hv
  obtain ⟨d, hd⟩ := excBallsF_coset S H L D.val D.property
  obtain ⟨e, he⟩ := excBallsF_coset S H L E.val E.property
  have hxD' : x.val ∈ cosetBody H d := hd ▸ hxD
  have hxE' : x.val ∈ cosetBody H e := he ▸ hxE
  have hde : d = e := ((mem_coset_iff x).mp hxD').symm.trans ((mem_coset_iff x).mp hxE')
  have hDE : D = E := Subtype.ext (underlying_injective (by rw [hd, he, hde]))
  subst hDE
  exact hDu.symm.trans hEv

theorem cRelF_center (L : List (CodeFun S)) (x : VFType (M := M)) (u : M)
    (hu : ![x.val, u] ∈ cRelF S H hH L) : ∃ u' : VFType (M := M), u'.val = u ∧ x - u' ∈ H := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨d, hd⟩ := excBallsF_coset S H L D.val D.property
  have hc := excCenterF_mem S H hH L D
  rw [hDu, hd] at hc
  obtain ⟨u', hu', rfl⟩ := hc
  have hxD' : x.val ∈ cosetBody H d := hd ▸ hxD
  exact ⟨u', rfl, sub_mem_of_mk_eq (((mem_coset_iff x).mp hxD').trans hu'.symm)⟩

theorem cRelF_coset (L : List (CodeFun S)) (x y : VFType (M := M)) (u : M)
    (hu : ![x.val, u] ∈ cRelF S H hH L) (hxy : x - y ∈ H) : ![y.val, u] ∈ cRelF S H hH L := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨d, hd⟩ := excBallsF_coset S H L D.val D.property
  have hxD' : x.val ∈ cosetBody H d := hd ▸ hxD
  refine ⟨D, ?_, hDu⟩
  change y.val ∈ underlying D.val
  rw [hd]
  exact (mem_coset_iff y).mpr ((mk_eq_of_sub_mem hxy).symm.trans ((mem_coset_iff x).mp hxD'))

variable (S H hH) in
theorem cRelF_of_bad (L : List (CodeFun S)) (g : CodeFun S) (hg : g ∈ L) (x : VFType (M := M))
    (hx : QuotientAddGroup.mk' H x ∈ badClasses H g.f) :
    ∃ u, ![x.val, u] ∈ cRelF S H hH L := by
  obtain ⟨D, hD⟩ := additive_coset_coded H (additive_subgroup_isBall_gamma_base S.C.model00 S.base H hH)
    (QuotientAddGroup.mk' H x)
  have hDexc : D ∈ excBallsF S H L := ⟨g, hg, ⟨_, hx, hD.symm⟩⟩
  refine ⟨excCenterF S H hH L ⟨D, hDexc⟩, ⟨D, hDexc⟩, ?_, rfl⟩
  change x.val ∈ underlying D
  rw [hD]
  exact ⟨x, rfl, rfl⟩

end FourierSection3
