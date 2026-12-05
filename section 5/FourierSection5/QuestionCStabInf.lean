import FourierSection5.QuestionCStab
import FourierSection5.BoundedLibrary

/-! # Stabilization from a definable family of good polydiscs -/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {n : ℕ}

private theorem exists_ball_radius (a b : Fin n → VF M) :
    ∃ γ : Gamma M, b ∈ vfBall a γ := by
  let values : Option (Fin n) → Gamma M := fun i =>
    i.elim 1 (fun j => if hj : b j - a j = 0 then 1 else finiteValue (b j - a j) hj)
  obtain ⟨δ, hδ⟩ := exists_lt (Finset.univ.inf' Finset.univ_nonempty values)
  refine ⟨δ, fun i => ?_⟩
  by_cases hz : b i - a i = 0
  · rw [hz]
    exact gamma_lt_value_zero δ
  · have hvalue : Finset.univ.inf' Finset.univ_nonempty values ≤ values (some i) :=
      Finset.inf'_le values (Finset.mem_univ (some i))
    change δ < finiteValue (b i - a i) hz
    have h : values (some i) = finiteValue (b i - a i) hz := dite_eq_right hz
    exact hδ.trans_le (h ▸ hvalue)

private theorem chainRadii_mono {V : Set (Fin n → VF M)} {ρ : (Fin n → VF M) → Gamma M}
    {a : Fin n → VF M} {γ δ : Gamma M} (h : γ ∈ chainRadii V ρ a) (hle : γ ≤ δ) :
    δ ∈ chainRadii V ρ a := by
  obtain ⟨z, hz, ha, hρ⟩ := h
  exact ⟨z, hz, ha, hρ.trans hle⟩

private theorem chainRadii_move {V : Set (Fin n → VF M)} {ρ : (Fin n → VF M) → Gamma M}
    {a b : Fin n → VF M} {γ : Gamma M} (hab : b ∈ vfBall a γ) (h : γ ∈ chainRadii V ρ a) :
    γ ∈ chainRadii V ρ b := by
  obtain ⟨z, hz, ha, hρ⟩ := h
  exact ⟨z, hz, mem_vfBall_of_common_center (vfBall_symm ha) (vfBall_anti hρ hab), hρ⟩

private theorem chainClosure_eq {V : Set (Fin n → VF M)} {ρ : (Fin n → VF M) → Gamma M}
    {a b : Fin n → VF M} {γ : Gamma M} (hab : b ∈ vfBall a γ) (h : γ ∈ chainRadii V ρ a) :
    chainClosure V ρ a = chainClosure V ρ b := by
  have move {x y : Fin n → VF M} (hxy : y ∈ vfBall x γ) (hx : γ ∈ chainRadii V ρ x)
      {δ : Gamma M} (hδ : δ ∈ chainRadii V ρ x) : δ ∈ chainRadii V ρ y := by
    rcases le_total γ δ with hle | hle
    · exact chainRadii_mono (chainRadii_move hxy hx) hle
    · exact chainRadii_move (vfBall_anti hle hxy) hδ
  ext δ
  exact ⟨fun hδ ε hε => move hab h (hδ ε hε),
    fun hδ ε hε => move (vfBall_symm hab) (chainRadii_move hab h) (hδ ε hε)⟩

private def goodRadii (V : Set (Fin n → VF M)) (ρ : (Fin n → VF M) → Gamma M)
    (a : Fin n → VF M) : Set (Gamma M) :=
  ρ '' {z ∈ V | a ∈ vfBall z (ρ z)}

private theorem exists_radius_partition (V : Set (Fin n → VF M)) (ρ : (Fin n → VF M) → Gamma M)
    (hV : (S.C.base : Set M).Definable LRV (vfValues '' V))
    (hρ : (S.C.base : Set M).Definable LRV (vfGammaGraph V ρ))
    (hsub : ∀ a ∈ V, vfBall a (ρ a) ⊆ V) :
    ∃ p : (Fin n → VF M) → Gamma M,
      (S.C.base : Set M).Definable LRV (vfGammaGraph V p) ∧
      (∀ a ∈ V, IsGLB (goodRadii V ρ a) (p a) ∨
        ¬ BddBelow (goodRadii V ρ a) ∧ p a = 1 ∧ V = Set.univ) ∧
      IsOpenDiscPartition V p ∧
      (∀ a ∈ V, vfBall a (p a) ⊆ V) ∧
      ∀ a ∈ V, ∀ γ > p a, γ ∈ chainRadii V ρ a := by
  by_cases hbounded : ∀ a ∈ V, BddBelow (chainClosure V ρ a)
  · have hdef : (S.C.base : Set M).Definable LRV (vfGammaFamilyCodes V (chainClosure V ρ)) := by
      rw [familyCodes_chain]
      exact chainCodes_definable V hV ρ hρ
    obtain ⟨p, hp, hpdef⟩ := exists_least_closed_upper_ray_family S.C.model00 S.hc V _ hdef
      (fun a ha => ⟨ρ a, fun γ hγ => ⟨a, ha, mem_vfBall_self a _, hγ.le⟩⟩) hbounded
      (fun _ _ _ hx _ hxy _ hγ => hx _ (hxy.trans_lt hγ))
      (fun _ _ _ h _ hγ => by
        obtain ⟨δ, h₁, h₂⟩ := exists_between hγ
        exact h δ h₁ _ h₂)
    have hcommon {a b : Fin n → VF M} (ha : a ∈ V) (hab : b ∈ vfBall a (p a)) :
        ∃ δ, b ∈ vfBall a δ ∧ δ ∈ chainRadii V ρ a := by
      obtain ⟨δ, hδ, hb⟩ := vfBall_exists_larger_radius hab
      exact ⟨δ, hb, (hp a ha).1 δ hδ⟩
    refine ⟨p, hpdef, ?_, ?_, ?_, fun a ha => (hp a ha).1⟩
    · intro a ha
      apply Or.inl
      constructor
      · rintro _ ⟨z, ⟨hz, haz⟩, rfl⟩
        exact (hp a ha).2 (fun γ hγ => ⟨z, hz, haz, hγ.le⟩)
      · intro γ hγ
        by_contra! hlt
        obtain ⟨δ, hpδ, hδγ⟩ := exists_between hlt
        obtain ⟨z, hz, haz, hρδ⟩ := (hp a ha).1 δ hpδ
        exact (not_le_of_gt hδγ) ((hγ ⟨z, ⟨hz, haz⟩, rfl⟩).trans hρδ)
    · intro a ha b hb hab
      obtain ⟨δ, hδ, hchain⟩ := hcommon ha hab
      have heq := chainClosure_eq hδ hchain
      exact (hp b hb).unique (heq ▸ hp a ha)
    · intro a ha b hab
      obtain ⟨δ, hδ, hchain⟩ := hcommon ha hab
      obtain ⟨z, hz, hbz, _⟩ := chainRadii_move hδ hchain
      exact hsub z hz hbz
  · push Not at hbounded
    obtain ⟨a, _, ha⟩ := hbounded
    have hall (b : Fin n → VF M) (γ : Gamma M) : γ ∈ chainRadii V ρ b := by
      obtain ⟨δ, hδ⟩ := exists_ball_radius a b
      obtain ⟨ε, hε, hlt⟩ := not_bddBelow_iff.mp ha (min γ δ)
      exact chainRadii_mono (chainRadii_move (vfBall_anti (min_le_right γ δ) hδ)
        (hε _ hlt)) (min_le_left γ δ)
    have hfull (b : Fin n → VF M) : b ∈ V := by
      obtain ⟨z, hz, hbz, _⟩ := hall b 1
      exact hsub z hz hbz
    refine ⟨fun _ => 1, vfGammaGraph_const_definable hV (Bounded.gammaNamed_one S.hc _),
      ?_, fun _ _ _ _ _ => rfl, fun _ _ b _ => hfull b, fun b _ γ _ => hall b γ⟩
    · intro b _
      refine Or.inr ⟨?_, rfl, Set.eq_univ_of_forall hfull⟩
      rintro ⟨γ, hγ⟩
      obtain ⟨δ, hδ⟩ := exists_lt γ
      obtain ⟨z, hz, hbz, hρδ⟩ := hall b δ
      exact (not_le_of_gt hδ) ((hγ ⟨z, ⟨hz, hbz⟩, rfl⟩).trans hρδ)

/-- Same-radius constancy on each good polydisc, in the setting of the two evaluated points. -/
def Dist.LocalConstOn (D : Dist S n) (V : Set (Fin n → VF M))
    (ρ : (Fin n → VF M) → Gamma M) : Prop :=
  ∀ z ∈ V, ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a b : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)),
    a ∈ vfBall z (ρ z) → b ∈ vfBall z (ρ z) →
    ∀ (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)), ρ z ≤ finiteValue c hc →
      D.ball T hST b hb (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT) =
        D.ball T hST a ha (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT)

/-- Coherence gives the equivalent formulation by normalized values at two radii. -/
theorem Dist.localConstOn_iff_density {D : Dist S n} {V : Set (Fin n → VF M)}
    {ρ : (Fin n → VF M) → Gamma M} :
    D.LocalConstOn V ρ ↔
      ∀ z ∈ V, ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a b : Fin n → VF M)
        (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)),
        a ∈ vfBall z (ρ z) → b ∈ vfBall z (ρ z) →
        ∀ (c d e : VF M) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
          (hcT : c.val ∈ (T.C.base : Set M)) (hdT : d.val ∈ (T.C.base : Set M))
          (heT : e.val ∈ (T.C.base : Set M)), ρ z ≤ finiteValue c hc →
          Valued.v d ≤ Valued.v c → Valued.v c ≤ Valued.v e → InBox e a → InBox e b →
          toKCC T (cPow T n d hd hdT) * D.val T hST b hb d hd hdT e he heT =
            toKCC T (cPow T n c hc hcT) * D.val T hST a ha c hc hcT e he heT := by
  constructor
  · intro h z hz T hST a b ha hb haz hbz c d e hc hd he hcT hdT heT hρc hdc hce hae hbe
    have hρd : ρ z ≤ finiteValue d hd := hρc.trans ((vle_iff c d).mpr hdc)
    have hde := hdc.trans hce
    have hconst (U : Setting M) (hSU : (S.C.base : Set M) ⊆ U.C.base)
        (x y : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M))
        (hy : ∀ i, (y i).val ∈ (U.C.base : Set M))
        (hxz : x ∈ vfBall z (ρ z)) (hyz : y ∈ vfBall z (ρ z))
        (hdU : d.val ∈ (U.C.base : Set M)) (heU : e.val ∈ (U.C.base : Set M))
        (hxe : InBox e x) (hye : InBox e y) :
        D.val U hSU y hy d hd hdU e he heU = D.val U hSU x hx d hd hdU e he heU := by
      have hγ := U.finiteValue_named_of_mem d hd hdU
      rw [← D.ball_eq_val U hSU y hy d hd hdU e he heU hye hde hγ,
        ← D.ball_eq_val U hSU x hx d hd hdU e he heU hxe hde hγ]
      exact h z hz U hSU x y hx hy hxz hyz d hd hdU hρd
    rw [hconst T hST a b ha hb haz hbz hdT heT hae hbe]
    symm
    refine D.density_stable T hST a ha c d hc hd hcT hdT e he heT hae hdc hce fun y hy => ?_
    have hTU := base_subset_ext0 T y
    have hyz := vfBall_trans haz hρc ((mem_vfBall_iff hc a y).mpr hy)
    exact hconst (ext0 T y) (hST.trans hTU) a y (fun i => hTU (ha i))
      (coord_mem_ext0 (S := T) y) haz hyz (hTU hdT) (hTU heT) hae (inBox_of_ballV hae hce hy)
  · intro h z hz T hST a b ha hb haz hbz c hc hcT hρc
    obtain ⟨e₁, he₁, he₁T, hae, hce₁⟩ := exists_box_pt T a ha c hc hcT
    obtain ⟨e, he, heT, hbe, he₁e⟩ := exists_box_pt T b hb e₁ he₁ he₁T
    have hce := hce₁.trans he₁e
    have hae' : InBox e a := fun i => (hae i).trans he₁e
    have heq := h z hz T hST a b ha hb haz hbz c c e hc hc he hcT hcT heT hρc le_rfl hce hae' hbe
    have hunit : toKCC T (oPow' T n c hc hcT) * toKCC T (cPow T n c hc hcT) = 1 := by
      rw [← map_mul, oPow'_mul_cPow, map_one]
    have hval := congrArg (fun k => toKCC T (oPow' T n c hc hcT) * k) heq
    simp only [← mul_assoc, hunit, one_mul] at hval
    have hγ := T.finiteValue_named_of_mem c hc hcT
    rw [D.ball_eq_val T hST b hb c hc hcT e he heT hbe hce hγ,
      D.ball_eq_val T hST a ha c hc hcT e he heT hae' hce hγ]
    exact hval

/-- Constancy relative to a named center gives pairwise constancy if adjoining that center
reflects equality in the coefficient ring. -/
theorem Dist.LocalConstOn.ofCenterConst {D : Dist S n} {V : Set (Fin n → VF M)}
    {ρ : (Fin n → VF M) → Gamma M}
    (hcenter : ∀ z ∈ V, ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
      (hzT : ∀ i, (z i).val ∈ (T.C.base : Set M)) (a : Fin n → VF M)
      (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)), a ∈ vfBall z (ρ z) →
      ∀ (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)), ρ z ≤ finiteValue c hc →
        D.ball T hST a ha (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT) =
          D.ball T hST z hzT (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT))
    (hreflect : ∀ z ∈ V, ∀ (T : Setting M), (S.C.base : Set M) ⊆ T.C.base →
      Function.Injective (kccBc (base_subset_ext0 T z))) : D.LocalConstOn V ρ := by
  intro z hz T hST a b ha hb haz hbz c hc hcT hρc
  obtain ⟨e₁, he₁, he₁T, hae, hce₁⟩ := exists_box_pt T a ha c hc hcT
  obtain ⟨e, he, heT, hbe, he₁e⟩ := exists_box_pt T b hb e₁ he₁ he₁T
  have hce := hce₁.trans he₁e
  have hae' : InBox e a := fun i => (hae i).trans he₁e
  have hγ := T.finiteValue_named_of_mem c hc hcT
  rw [D.ball_eq_val T hST b hb c hc hcT e he heT hbe hce hγ,
    D.ball_eq_val T hST a ha c hc hcT e he heT hae' hce hγ]
  let U := ext0 T z
  have hTU : (T.C.base : Set M) ⊆ U.C.base := base_subset_ext0 T z
  have hSU := hST.trans hTU
  have hzU : ∀ i, (z i).val ∈ (U.C.base : Set M) := coord_mem_ext0 (S := T) z
  have hδ := U.finiteValue_named_of_mem c hc (hTU hcT)
  apply hreflect z hz T hST
  rw [← D.val_bc hST hTU b hb c hc hcT e he heT, ← D.val_bc hST hTU a ha c hc hcT e he heT,
    ← D.ball_eq_val U hSU b (fun i => hTU (hb i)) c hc (hTU hcT) e he (hTU heT) hbe hce hδ,
    ← D.ball_eq_val U hSU a (fun i => hTU (ha i)) c hc (hTU hcT) e he (hTU heT) hae' hce hδ]
  exact (hcenter z hz U hSU hzU b (fun i => hTU (hb i)) hbz c hc (hTU hcT) hρc).trans
    (hcenter z hz U hSU hzU a (fun i => hTU (ha i)) haz c hc (hTU hcT) hρc).symm

section Construction

variable (D : Dist S n) (V : Set (Fin n → VF M)) (ρ : (Fin n → VF M) → Gamma M)
  (hV : (S.C.base : Set M).Definable LRV (vfValues '' V)) (hopen : IsOpen V)
  (hρ : (S.C.base : Set M).Definable LRV (vfGammaGraph V ρ))
  (hsub : ∀ a ∈ V, vfBall a (ρ a) ⊆ V) (hlocal : D.LocalConstOn V ρ)

/-- generic construction used for Theorem U -/
def Dist.Stab.ofLocalConst : D.Stab := by
  let R := exists_radius_partition V ρ hV hρ hsub
  refine ⟨V, R.choose, hV, hopen, R.choose_spec.1, R.choose_spec.2.2.1,
    R.choose_spec.2.2.2.1, ?_⟩
  intro T hST a b ha hb haV hab c hc hcT e he heT hae hbe hce
  by_cases hcp : finiteValue c hc ≤ R.choose a
  · exact D.inv T hST c e hc he hcT heT b a hb ha hbe hae
      ((mem_vfBall_iff hc a b).mp (vfBall_anti hcp hab))
  · obtain ⟨δ, hδ, hbδ⟩ := vfBall_exists_larger_radius hab
    obtain ⟨z, hz, haz, hρz⟩ := R.choose_spec.2.2.2.2 a haV (min (finiteValue c hc) δ)
      (lt_min (lt_of_not_ge hcp) hδ)
    have hbz := mem_vfBall_of_common_center (vfBall_symm haz)
      (vfBall_anti (hρz.trans (min_le_right _ _)) hbδ)
    have hγ := T.finiteValue_named_of_mem c hc hcT
    rw [← D.ball_eq_val T hST b hb c hc hcT e he heT hbe hce hγ,
      ← D.ball_eq_val T hST a ha c hc hcT e he heT hae hce hγ]
    exact hlocal z hz T hST a b ha hb haz hbz c hc hcT (hρz.trans (min_le_left _ _))

/-- The chosen radius is the infimum of the radii of the good polydiscs containing the point.
When the family has no lower bound, use the named radius 1. -/
theorem Dist.Stab.ofLocalConst_radius (a : Fin n → VF M) (ha : a ∈ V) :
    let A := ρ '' {z ∈ V | a ∈ vfBall z (ρ z)}
    let p := (Dist.Stab.ofLocalConst D V ρ hV hopen hρ hsub hlocal).p a
    IsGLB A p ∨ ¬ BddBelow A ∧ p = 1 ∧ V = Set.univ :=
  (exists_radius_partition V ρ hV hρ hsub).choose_spec.2.1 a ha

end Construction

#print axioms Dist.Stab.ofLocalConst
#print axioms Dist.Stab.ofLocalConst_radius
#print axioms Dist.localConstOn_iff_density
#print axioms Dist.LocalConstOn.ofCenterConst

end FourierSection5.Bdd
