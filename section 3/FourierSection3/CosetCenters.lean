import FourierSection3.Recenter

/-!
# Centres of a finite definable family of cosets

For a finite family `A` of cosets of an additive subgroup `H` of `VF`, definable over `S`
(`FamilyDefinableBase`), special-transformations Lemma 3.13 gives a centre function `c` on `A`
with `c(D) ∈ D` and graph definable over `S`. This file records the centre relation
`{(x, c(D)) : x ∈ D ∈ A}` (`gRel`), its domain `⋃ A` (`gDom`), and for `H = 𝒪` the set
`E = ⋃_{D ∈ A} (c(D) + 𝔐)` (`gEVF`), a definable finite union of cosets of `𝔐` containing exactly
one coset of `𝔐` in each member of `A`. This is used for the section of `ρ` in Theorem 3.5.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.BallImaginaries SpecialTransformations.Section3.CosetBallFamilies
open SpecialTransformations.Section5 (GammaSetDefinable gammaLogicInput gammaPointCode gammaPointSort vfAt)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- A finite family of cosets of `H`, definable over `S`. -/
structure CosetFamily (S : Setting M) (H : AddSubgroup (VFType (M := M))) where
  A : Set (Ball M)
  fin : A.Finite
  defn : FamilyDefinableBase S.base A
  coset : ∀ D ∈ A, ∃ d : VFType (M := M) ⧸ H, underlying D = cosetBody H d

variable {S : Setting M} {H : AddSubgroup (VFType (M := M))} (Φ : CosetFamily S H)

theorem CosetFamily.centers_exist :
    ∃ c : Φ.A → M, (∀ D, c D ∈ underlying D.val) ∧ CenterDefinableBase S.base Φ.A c :=
  BallImaginaries.lemma_3_13 (le_of_lt S.C.uncountable) S.C.saturated S.C.model00 S.base S.C.small
    S.generated _ Φ.fin Φ.defn

/-- The chosen centres. -/
def CosetFamily.center : Φ.A → M := Classical.choose Φ.centers_exist

theorem CosetFamily.center_mem (D : Φ.A) : Φ.center D ∈ underlying D.val :=
  (Classical.choose_spec Φ.centers_exist).1 D

/-- The centre relation. -/
def gRel : Set (Fin 2 → M) := centerRelation Φ.A Φ.center

theorem gRel_definable : DefinableOverBase S.base (fun _ => .vf) (gRel Φ) :=
  centerRelation_definable_base S.base _ _ (Classical.choose_spec Φ.centers_exist).2

theorem gRel_functional (x : VFType (M := M)) (u v : M)
    (hu : ![x.val, u] ∈ gRel Φ) (hv : ![x.val, v] ∈ gRel Φ) : u = v := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨E, hxE, hEv⟩ := hv
  obtain ⟨d, hd⟩ := Φ.coset D.val D.property
  obtain ⟨e, he⟩ := Φ.coset E.val E.property
  have hxD' : x.val ∈ cosetBody H d := hd ▸ hxD
  have hxE' : x.val ∈ cosetBody H e := he ▸ hxE
  have hde : d = e := ((mem_coset_iff x).mp hxD').symm.trans ((mem_coset_iff x).mp hxE')
  have hDE : D = E := Subtype.ext (underlying_injective (by rw [hd, he, hde]))
  subst hDE
  exact hDu.symm.trans hEv

theorem gRel_center (x : VFType (M := M)) (u : M) (hu : ![x.val, u] ∈ gRel Φ) :
    ∃ u' : VFType (M := M), u'.val = u ∧ x - u' ∈ H := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨d, hd⟩ := Φ.coset D.val D.property
  have hc := Φ.center_mem D
  rw [hDu, hd] at hc
  obtain ⟨u', hu', rfl⟩ := hc
  have hxD' : x.val ∈ cosetBody H d := hd ▸ hxD
  exact ⟨u', rfl, sub_mem_of_mk_eq (((mem_coset_iff x).mp hxD').trans hu'.symm)⟩

theorem gRel_coset (x y : VFType (M := M)) (u : M) (hu : ![x.val, u] ∈ gRel Φ) (hxy : x - y ∈ H) :
    ![y.val, u] ∈ gRel Φ := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨d, hd⟩ := Φ.coset D.val D.property
  have hxD' : x.val ∈ cosetBody H d := hd ▸ hxD
  refine ⟨D, ?_, hDu⟩
  change y.val ∈ underlying D.val
  rw [hd]
  exact (mem_coset_iff y).mpr ((mk_eq_of_sub_mem hxy).symm.trans ((mem_coset_iff x).mp hxD'))

/-- A point of a member of the family is related to the centre of its member. -/
theorem gRel_of_mem (D : Ball M) (hD : D ∈ Φ.A) (x : VFType (M := M)) (hx : x.val ∈ underlying D) :
    ![x.val, Φ.center ⟨D, hD⟩] ∈ gRel Φ :=
  ⟨⟨D, hD⟩, hx, rfl⟩

/-- The centre is related to itself. -/
theorem gRel_self (x : VFType (M := M)) (u : VFType (M := M)) (hu : ![x.val, u.val] ∈ gRel Φ) :
    ![u.val, u.val] ∈ gRel Φ := by
  obtain ⟨u', hu', hxu⟩ := gRel_center Φ x u.val hu
  have : u' = u := Subtype.ext hu'
  subst this
  exact gRel_coset Φ x u' _ hu hxu

/-! ### The centre relation as a set of points -/

/-- The centre relation as points of `VF²`. -/
def gRelP : Set (SpecialTransformations.Section5.Point (M := M) 2 0) := {p | ![(p.1 0).val, (p.1 1).val] ∈ gRel Φ}

theorem gRelP_gamma : GammaSetDefinable S.base (gRelP Φ) := by
  have h2 := (gRel_definable Φ).preimage_real (gammaPointSort 2 0) (fun i : Fin (2+0) => (i : Fin 2))
  change DefinableOverBase S.base (gammaPointSort 2 0) (gammaPointCode '' gRelP Φ)
  convert h2 using 1
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · have he : (gammaPointCode p ∘ fun i : Fin (2+0) => (i : Fin 2)) = ![(p.1 0).val, (p.1 1).val] := by
        funext i
        fin_cases i <;> rfl
      change (gammaPointCode p ∘ fun i : Fin (2+0) => (i : Fin 2)) ∈ gRel Φ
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
      change ![w 0, w 1] ∈ gRel Φ
      rw [he]; exact hw
    · funext i
      fin_cases i <;> rfl

/-- `x - y ∈ W` on `VF²`, for `W` given by a set definable over `S`. -/
theorem diff_gamma (W : Set (VFType (M := M))) (D : VFSet S 0) (hD : ∀ x, x ∈ D.carrier ↔ x 0 ∈ W) :
    GammaSetDefinable S.base {p : SpecialTransformations.Section5.Point (M := M) 2 0 | p.1 0 - p.1 1 ∈ W} := by
  have h1 := gamma_mixed_coordinate_preimage D.gamma (fun i => i : Fin (0+1) → Fin 1)
    (Fin.elim0 : Fin 0 → Fin 0)
  let tm : Fin 1 → VTm M 2 := fun _ => VTm.sub (VTm.proj 0) (VTm.proj 1)
  have hb : ∀ i, (tm i).Base S.base.real := fun _ => ⟨trivial, trivial⟩
  have h2 := (gammaLogicInput S.base).preimage_real (tmMap (a := 0) tm S.base.real hb) h1
  convert h2 using 1
  ext p
  constructor
  · intro hp
    exact ⟨⟨p, Set.mem_univ _⟩, rfl, (hD _).mpr hp⟩
  · rintro ⟨a, rfl, ha⟩
    exact (hD _).mp ha

/-! ### The domain and the set `E` -/

/-- The union of the family, as a set of points of `VF`. -/
def gDomCarrier : Set (Fin (0+1) → VFType (M := M)) :=
  {x | ∃ u : VFType (M := M), ![(x 0).val, u.val] ∈ gRel Φ}

/-- `E = ⋃_{D ∈ A} (c(D) + W)`, for `W` given by a set definable over `S`. -/
def gECarrier (W : Set (VFType (M := M))) : Set (Fin (0+1) → VFType (M := M)) :=
  {x | ∃ u : VFType (M := M), ![(x 0).val, u.val] ∈ gRel Φ ∧ x 0 - u ∈ W}

theorem gECarrier_gamma (W : Set (VFType (M := M))) (D : VFSet S 0) (hD : ∀ x, x ∈ D.carrier ↔ x 0 ∈ W) :
    GammaSetDefinable S.base {p : SpecialTransformations.Section5.Point (M := M) (0+1) 0 | p.1 ∈ gECarrier Φ W} := by
  have hV := (gammaLogicInput S.base).inter (gRelP_gamma Φ) (diff_gamma W D hD)
  have hE := (gammaLogicInput S.base).image_real
    (mixedCoordinatePointMap (fun _ : Fin (0+1) => (0 : Fin 2)) (Fin.elim0 : Fin 0 → Fin 0) S.base.real) hV
  convert hE using 1
  ext q
  constructor
  · rintro ⟨u, hu, hW⟩
    refine ⟨⟨(![q.1 0, u], Fin.elim0), Set.mem_univ _⟩, ⟨hu, hW⟩, ?_⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
    fin_cases i
    rfl
  · rintro ⟨w, ⟨hw1, hw2⟩, hwq⟩
    let p : SpecialTransformations.Section5.Point (M := M) 2 0 := w.val
    have hp1 : ![(p.1 0).val, (p.1 1).val] ∈ gRel Φ := hw1
    have hp2 : p.1 0 - p.1 1 ∈ W := hw2
    have h0 : p.1 0 = q.1 0 := congrFun (congrArg Prod.fst hwq) 0
    refine ⟨p.1 1, ?_, ?_⟩
    · rw [h0] at hp1; exact hp1
    · rw [h0] at hp2; exact hp2

/-- The union of the family is definable over `S`. -/
theorem gDomCarrier_gamma :
    GammaSetDefinable S.base {p : SpecialTransformations.Section5.Point (M := M) (0+1) 0 | p.1 ∈ gDomCarrier Φ} := by
  have hE := (gammaLogicInput S.base).image_real
    (mixedCoordinatePointMap (fun _ : Fin (0+1) => (0 : Fin 2)) (Fin.elim0 : Fin 0 → Fin 0) S.base.real)
    (gRelP_gamma Φ)
  convert hE using 1
  ext q
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨(![q.1 0, u], Fin.elim0), Set.mem_univ _⟩, hu, ?_⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
    fin_cases i
    rfl
  · rintro ⟨w, hw1, hwq⟩
    have h0 : w.val.1 0 = q.1 0 := congrFun (congrArg Prod.fst hwq) 0
    refine ⟨w.val.1 1, ?_⟩
    have h3 : ![(w.val.1 0).val, (w.val.1 1).val] ∈ gRel Φ := hw1
    rw [h0] at h3
    exact h3

/-- The union of the family as a set definable over `S`. -/
def gDomVF : VFSet S 0 := ⟨gDomCarrier Φ, gDomCarrier_gamma Φ⟩

end FourierSection3
