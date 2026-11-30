import FourierSection3.T35Rho

/-!
# Theorem 3.5: a section of `ρ`

Let `Φ` be a finite definable family of cosets of `𝒪` with chosen centres `c(D)`, and
`E = ⋃_{D ∈ Φ} (c(D) + 𝔐)` (`gEVF`). For `g ∈ fn(VF)` put
`s(g)(t, s) = 𝟙_E(t) 𝟙_𝒪(s) g(t + s)` (`sFn`). Over `S⟨d⟩` the integrand of `ρ(s(g))(d)` is
`y ↦ 𝟙_E(y) 𝟙_𝒪(d - y) g(d)`, which is `g(d) 𝟙_{c + 𝔐}` when `d` lies in the member of `Φ` with
centre `c`, and `0` when `d ∉ ⋃ Φ`. Hence `ρ(s(g)) = g` whenever `g` vanishes off `⋃ Φ`
(`rho_sFn`), as in `KCCUnit` (`vol(𝔐) = 𝐪⁻¹`).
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

variable {S : Setting M} (Φ : CosetFamily S ooSub)

/-! ### The set `E` -/

/-- `E = ⋃_{D ∈ Φ} (c(D) + 𝔐)`. -/
def gEVF : VFSet S 0 := ⟨gECarrier Φ MMset, gECarrier_gamma Φ MMset (mmVF S) (fun _ => Iff.rfl)⟩

/-- The centre of the coset of `z` is definable over `S⟨z⟩`. -/
theorem gcenter_mem_extend (z : Fin (0+1) → VFType (M := M))
    (u : VFType (M := M)) (hu : ![(z 0).val, u.val] ∈ gRel Φ) :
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
  have hK' := (gRel_definable Φ).mono (C := B') Set.subset_union_left Set.subset_union_left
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
      have hw'' : ![(z 0).val, w' 1] ∈ gRel Φ := by
        rw [← h0, ← e]
        exact hw'K
      exact gRel_functional Φ (z 0) _ _ hw'' hu
  exact ⟨.vf, hu'⟩

/-- `E` is a finite union of cosets of `𝔐`. -/
theorem gE_finM : FinMCosets S (gEVF Φ) := by
  classical
  letI : Fintype Φ.A := Φ.fin.fintype
  let cv : Φ.A → VFType (M := M) := fun D =>
    ⟨Φ.center D, underlying_subset_vf D.val (Φ.center_mem D)⟩
  refine ⟨Finset.univ.image cv, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, hxu⟩
    obtain ⟨D, hxD, hDu⟩ := hu
    refine ⟨cv D, Finset.mem_image.mpr ⟨D, Finset.mem_univ _, rfl⟩, ?_⟩
    have : cv D = u := Subtype.ext hDu
    rw [this]; exact hxu
  · rintro ⟨c, hc, hxc⟩
    obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨cv D, ?_, hxc⟩
    obtain ⟨d, hd⟩ := Φ.coset D.val D.property
    have hcD : (cv D).val ∈ cosetBody ooSub d := hd ▸ Φ.center_mem D
    have hxD : (x 0).val ∈ underlying D.val := by
      rw [hd]
      exact (mem_coset_iff (x 0)).mpr ((mk_eq_of_sub_mem (MMset_subset_OOset hxc)).trans
        ((mem_coset_iff (cv D)).mp hcD))
    exact ⟨D, hxD, rfl⟩

variable {Φ}

/-- In the member of `Φ` with centre `u`, the points of `E` at distance `≤ 0` from `d` are those of
`u + 𝔐`. -/
theorem gE_fibre_dom (d y u : VFType (M := M)) (hu : ![d.val, u.val] ∈ gRel Φ) :
    ((fun _ => y) ∈ (gEVF Φ).carrier ∧ d - y ∈ OOset) ↔ y - u ∈ MMset := by
  constructor
  · rintro ⟨⟨u', hu', hyu'⟩, hdy⟩
    have hu'' : ![y.val, u.val] ∈ gRel Φ := gRel_coset Φ d y u.val hu hdy
    have : u'.val = u.val := gRel_functional Φ y _ _ hu' hu''
    rw [← Subtype.ext this]; exact hyu'
  · intro hyu
    obtain ⟨u', hu', hdu⟩ := gRel_center Φ d u.val hu
    have hu'u : u' = u := Subtype.ext hu'
    subst hu'u
    have hyu' : y - u' ∈ OOset := MMset_subset_OOset hyu
    have hdy : d - y ∈ OOset := by
      have he : d - y = (d - u') - (y - u') := by abel
      rw [he]; exact OOset_sub hdu hyu'
    exact ⟨⟨u', gRel_coset Φ d y u'.val hu hdy, hyu⟩, hdy⟩

/-- Off `⋃ Φ` no point of `E` is at distance `≤ 0` from `d`. -/
theorem gE_fibre_notdom (d y : VFType (M := M)) (hd : ¬ ∃ u : VFType (M := M), ![d.val, u.val] ∈ gRel Φ) :
    ¬ ((fun _ => y) ∈ (gEVF Φ).carrier ∧ d - y ∈ OOset) := by
  rintro ⟨⟨u, hu, -⟩, hdy⟩
  exact hd ⟨u, gRel_coset Φ y d u.val hu (oo_sub_comm hdy)⟩

/-! ### The section -/

variable (S)

/-- `(t, s) ↦ t`. -/
def pr0PM : S.VFPointMap 1 0 := tmPointMap S ![VTm.proj 0] (fun i => by fin_cases i; exact trivial)

/-- `(t, s) ↦ s`. -/
def pr1PM : S.VFPointMap 1 0 := tmPointMap S ![VTm.proj 1] (fun i => by fin_cases i; exact trivial)

/-- `(t, s) ↦ t - (0 - s) = t + s`. -/
def addPM : S.VFPointMap 1 0 :=
  tmPointMap S ![VTm.sub (VTm.proj 0) (VTm.sub (VTm.const 0) (VTm.proj 1))]
    (fun i => by fin_cases i; exact ⟨trivial, zero_mem_base S, trivial⟩)

theorem pr0PM_apply (x : Fin (1+1) → VFType (M := M)) : (pr0PM S).toFun x = fun _ => x 0 := by
  funext i; fin_cases i; rfl

theorem pr1PM_apply (x : Fin (1+1) → VFType (M := M)) : (pr1PM S).toFun x = fun _ => x 1 := by
  funext i; fin_cases i; rfl

theorem addPM_apply (x : Fin (1+1) → VFType (M := M)) :
    (addPM S).toFun x = fun _ => x 0 - (0 - x 1) := by
  funext i; fin_cases i; rfl

variable {S}

variable (Φ) in
/-- **The section** `s(g)(t, s) = 𝟙_E(t) 𝟙_𝒪(s) g(t + s)`. -/
def sFn (g : S.Fn 0) : S.Fn 1 :=
  ((indicator S (gEVF Φ)).pull (pr0PM S) * (indicator S (ooVF S)).pull (pr1PM S)) * g.pull (addPM S)

theorem krcExt_pull_indicator {T : Setting M} (D : VFSet S 0) (θ : S.VFPointMap 1 0)
    (x : Fin (1+1) → VFType (M := M)) (h : (S.extendVF x).Le T) :
    krcExt h (((indicator S D).pull θ).value x) = if θ.toFun x ∈ D.carrier then 1 else 0 := by
  rw [Fn.value_pull, krcExt_comp, krcExt_indicator_value]

/-- **The value of the section**, base-changed to any `T ≥ S⟨x⟩`. -/
theorem krcExt_sFn {T : Setting M} (g : S.Fn 0) (x : Fin (1+1) → VFType (M := M))
    (h : (S.extendVF x).Le T) :
    krcExt h ((sFn Φ g).value x) =
      ((if (fun _ => x 0) ∈ (gEVF Φ).carrier then 1 else 0) *
        (if (fun _ => x 1) ∈ (ooVF S).carrier then 1 else 0)) *
      krcExt (Le.trans' ((addPM S).le x) h) (g.value ((addPM S).toFun x)) := by
  have e1 := Fn.value_mul ((indicator S (gEVF Φ)).pull (pr0PM S) * (indicator S (ooVF S)).pull (pr1PM S))
    (g.pull (addPM S)) x
  have e2 := Fn.value_mul ((indicator S (gEVF Φ)).pull (pr0PM S)) ((indicator S (ooVF S)).pull (pr1PM S)) x
  have i0 := krcExt_pull_indicator (gEVF Φ) (pr0PM S) x h
  have i1 := krcExt_pull_indicator (ooVF S) (pr1PM S) x h
  rw [pr0PM_apply] at i0
  rw [pr1PM_apply] at i1
  have v1 : krcExt h ((g.pull (addPM S)).value x) =
      krcExt (Le.trans' ((addPM S).le x) h) (g.value ((addPM S).toFun x)) :=
    (congrArg (krcExt h) (Fn.value_pull _ g x)).trans (krcExt_comp _ _ _)
  have e3 : (sFn Φ g).value x = ((indicator S (gEVF Φ)).pull (pr0PM S)).value x *
      ((indicator S (ooVF S)).pull (pr1PM S)).value x * (g.pull (addPM S)).value x :=
    e1.trans (congrArg (· * (g.pull (addPM S)).value x) e2)
  calc krcExt h ((sFn Φ g).value x)
      = krcExt h (((indicator S (gEVF Φ)).pull (pr0PM S)).value x *
          ((indicator S (ooVF S)).pull (pr1PM S)).value x * (g.pull (addPM S)).value x) :=
        congrArg (krcExt h) e3
    _ = krcExt h (((indicator S (gEVF Φ)).pull (pr0PM S)).value x) *
          krcExt h (((indicator S (ooVF S)).pull (pr1PM S)).value x) *
          krcExt h ((g.pull (addPM S)).value x) := by rw [map_mul, map_mul]
    _ = _ := congrArg₂ (· * ·) (congrArg₂ (· * ·) i0 i1) v1

end FourierSection3
