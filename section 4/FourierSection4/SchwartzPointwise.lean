import FourierSection4.IotaF
import FourierSection4.Automorphism
import Section8.GammaRadiusBase

/-!
# Definition 4.7 in the paper's form

The paper's Schwartz space consists of the integrable functions with bounded support that are locally
constant at every point. The formalization uses the uniform form (`SchwartzRep`: one radius of constancy
`β ∈ Γ(S)`), since the pointwise form needs Lemma 4.8.
With `ι_f` and Lemma 4.8 available, the pointwise form implies the uniform one:

* `unifConst_of_pairConst`: constancy on every polydisc of radius `β ∈ Γ(S)` is `UnifConst β`.
* `exists_base_uniform_radius`: for `f` locally constant at every point and vanishing outside `𝔬(0, α)`,
  `α ∈ Γ(S)`, a uniform radius can be chosen in `Γ(S)` (Lemma 4.8, the definable graph of `ι_f`, and
  definable choice in `Γ`: `gamma_upper_ray_has_definable_radius_base`).
* `schwartzRep_of_locConst`: **an integrable function with bounded support that is locally constant at
  every point is in `𝒮_n` in the accepted form.**
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M}

set_option maxHeartbeats 800000 in
/-- **Constancy on all polydiscs of radius `β` is uniform constancy.** -/
theorem unifConst_of_pairConst {m : ℕ} {β : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma) {F : S.Fn (m+1)}
    (h : ∀ a, PairConst S F (Disc a β (vfUniv m))) : UnifConst S β hβ F := by
  unfold UnifConst
  intro w w' e he hin hl g g'
  obtain ⟨x, hxw⟩ : ∃ x : Fin (m+1) → VFType (M := M), ∀ i, w (idxX m i) = x i := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hcw⟩ : ∃ c : Fin (m+1) → VFType (M := M), ∀ i, w (idxB m i) = c i := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hdw⟩ : ∃ d : VFType (M := M), w (Fin.last _) = d := ⟨_, rfl⟩
  have hX' : ∀ i, w' (idxX m i) = x i := fun i => by
    rw [← hxw, show idxX m i = (Fin.castAdd (m+1) i).castSucc from Fin.ext rfl]; exact hin _
  have hB' : ∀ i, w' (idxB m i) = c i := fun i => by
    rw [← hcw, show idxB m i = (Fin.natAdd (m+1) i).castSucc from Fin.ext rfl]; exact hin _
  have hsel : (selPointMap S (selXB m)).toFun w = c := (selXB_eq w).trans (funext hcw)
  have hsel' : (selPointMap S (selXB m)).toFun w' = c := (selXB_eq w').trans (funext hB')
  have hadd : (addPM S m).toFun w = Fin.snoc (fun i => x i + c i) d := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [addPM_last, Fin.snoc_last, hdw]
    | cast i => rw [addPM_castSucc, Fin.snoc_castSucc, hxw, hcw]
  have hadd' : (addPM S m).toFun w' = Fin.snoc (fun i => x i + c i) (d - e) := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [addPM_last, Fin.snoc_last, hl, hdw]
    | cast i => rw [addPM_castSucc, Fin.snoc_castSucc, hX', hB']
  have hproj : (projXDPM S m).toFun w = Fin.snoc x d := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [projXDPM_last, Fin.snoc_last, hdw]
    | cast i => rw [projXDPM_castSucc, Fin.snoc_castSucc, hxw]
  have hproj' : (projXDPM S m).toFun w' = Fin.snoc x (d - e) := by
    funext k
    cases k using Fin.lastCases with
    | last => rw [projXDPM_last, Fin.snoc_last, hl, hdw]
    | cast i => rw [projXDPM_castSucc, Fin.snoc_castSucc, hX']
  have hval : ∀ z : Fin ((m+1)+(m+1)+1) → VFType (M := M),
      ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (F.pull (addPM S m) - F.pull (projXDPM S m))).value z =
        (if InPoly β ((selPointMap S (selXB m)).toFun z) then 1 else 0) *
          (krcExt ((addPM S m).le z) (F.value ((addPM S m).toFun z)) -
            krcExt ((projXDPM S m).le z) (F.value ((projXDPM S m).toFun z))) := fun z =>
    (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (ballPoly_pull_value _ _ _ _)
      ((value_sub' S _ _ z).trans (congrArg₂ (· - ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _))))
  by_cases hc : InPoly β c
  · have hwT : ∀ k, (w k).val ∈ (S.extendVF (Fin.snoc w e)).base.real := snoc_left_mem' w e
    have heT : e.val ∈ (S.extendVF (Fin.snoc w e)).base.real := snoc_right_mem' w e
    have hxT : ∀ i, (x i).val ∈ (S.extendVF (Fin.snoc w e)).base.real := fun i => by
      rw [← hxw]; exact hwT _
    have hxcT : ∀ i, (x i + c i).val ∈ (S.extendVF (Fin.snoc w e)).base.real :=
      fun i => add_mem_base _ (hxT i) (by rw [← hcw]; exact hwT _)
    have hdT : d.val ∈ (S.extendVF (Fin.snoc w e)).base.real := by rw [← hdw]; exact hwT _
    have hdeT : (d - e).val ∈ (S.extendVF (Fin.snoc w e)).base.real := sub_mem_base _ hdT heT
    have h₁ := S.le_extendVF_of_mem _ _ (snoc_mem' (fun i => x i + c i) d hxcT hdT)
    have h₂ := S.le_extendVF_of_mem _ _ (snoc_mem' x d hxT hdT)
    have h₃ := S.le_extendVF_of_mem _ _ (snoc_mem' (fun i => x i + c i) (d - e) hxcT hdeT)
    have h₄ := S.le_extendVF_of_mem _ _ (snoc_mem' x (d - e) hxT hdeT)
    have hxc : (fun i => x i + c i) ∈ Disc x β (vfUniv m) :=
      ⟨fun i => by
        have := hc i
        rwa [show x i + c i - x i = c i - 0 by ring], vfValues_mem_vfUniv _⟩
    have key := h x _ hxc x (mem_disc_self x β) d e he _ h₁ h₂ h₃ h₄
    have L : krcExt g (((ballPoly S β hβ).pull (selPointMap S (selXB m)) *
        (F.pull (addPM S m) - F.pull (projXDPM S m))).value w) =
        krcExt h₁ (F.value (Fin.snoc (fun i => x i + c i) d)) - krcExt h₂ (F.value (Fin.snoc x d)) := by
      have hc' : InPoly β ((selPointMap S (selXB m)).toFun w) := by rw [hsel]; exact hc
      calc _ = krcExt g ((if InPoly β ((selPointMap S (selXB m)).toFun w) then 1 else 0) *
              (krcExt ((addPM S m).le w) (F.value ((addPM S m).toFun w)) -
                krcExt ((projXDPM S m).le w) (F.value ((projXDPM S m).toFun w)))) := congrArg _ (hval w)
        _ = krcExt g (krcExt ((addPM S m).le w) (F.value ((addPM S m).toFun w)) -
                krcExt ((projXDPM S m).le w) (F.value ((projXDPM S m).toFun w))) :=
            congrArg (krcExt g) ((congrArg (· * _) (if_pos hc')).trans (one_mul _))
        _ = _ := (map_sub _ _ _).trans (congrArg₂ (· - ·)
            ((krcExt_comp _ _ _).trans (krcExt_value_congr S F hadd _ _))
            ((krcExt_comp _ _ _).trans (krcExt_value_congr S F hproj _ _)))
    have R : krcExt g' (((ballPoly S β hβ).pull (selPointMap S (selXB m)) *
        (F.pull (addPM S m) - F.pull (projXDPM S m))).value w') =
        krcExt h₃ (F.value (Fin.snoc (fun i => x i + c i) (d - e))) - krcExt h₄ (F.value (Fin.snoc x (d - e))) := by
      have hc' : InPoly β ((selPointMap S (selXB m)).toFun w') := by rw [hsel']; exact hc
      calc _ = krcExt g' ((if InPoly β ((selPointMap S (selXB m)).toFun w') then 1 else 0) *
              (krcExt ((addPM S m).le w') (F.value ((addPM S m).toFun w')) -
                krcExt ((projXDPM S m).le w') (F.value ((projXDPM S m).toFun w')))) := congrArg _ (hval w')
        _ = krcExt g' (krcExt ((addPM S m).le w') (F.value ((addPM S m).toFun w')) -
                krcExt ((projXDPM S m).le w') (F.value ((projXDPM S m).toFun w'))) :=
            congrArg (krcExt g') ((congrArg (· * _) (if_pos hc')).trans (one_mul _))
        _ = _ := (map_sub _ _ _).trans (congrArg₂ (· - ·)
            ((krcExt_comp _ _ _).trans (krcExt_value_congr S F hadd' _ _))
            ((krcExt_comp _ _ _).trans (krcExt_value_congr S F hproj' _ _)))
    exact L.trans (key.trans R.symm)
  · have hc' : ¬ InPoly β ((selPointMap S (selXB m)).toFun w) := by rw [hsel]; exact hc
    have hc'' : ¬ InPoly β ((selPointMap S (selXB m)).toFun w') := by rw [hsel']; exact hc
    refine ((congrArg _ (hval w)).trans ?_).trans (congrArg _ (hval w')).symm
    exact ((congrArg (krcExt g) ((congrArg (· * _) (if_neg hc')).trans (zero_mul _))).trans (map_zero _)).trans
      ((congrArg (krcExt g') ((congrArg (· * _) (if_neg hc'')).trans (zero_mul _))).trans (map_zero _)).symm

/-- The image of `𝔠(0, γ)` under `ι_f` is definable over `S`. -/
theorem iotaF_image_definable {m : ℕ} {F : S.Fn (m+1)} (R : DefRadius S (vfUniv m) F) (γ : Values.Gamma (M := M))
    (hγ : γ ∈ S.base.gamma) : GammaDefinableOverBase S.base (iotaF R '' closedPoly m γ) := by
  have hW := (infSet_definable S (coverSet R) (coverSet_definable R)).inter
    ((closedPoly_raw_definable (m := m) γ hγ).preimage_real (sortCT m) Fin.castSucc)
  have h := hW.image_real (fun _ : Fin 1 => Fin.last (m+1))
  have hs : sortCT m ∘ (fun _ : Fin 1 => Fin.last (m+1)) = fun _ => SortTag.rv := by
    funext j; simp [sortCT]
  rw [hs] at h
  change DefinableOverBase S.base (fun _ : Fin 1 => SortTag.rv)
    {z | z 0 ∈ Values.gammaPullback (iotaF R '' closedPoly m γ)}
  convert h using 1
  ext z
  constructor
  · rintro ⟨hRV, h0, a, ha, hv⟩
    have ht : NonzeroRV (z 0) := ⟨hRV, h0⟩
    refine ⟨Fin.snoc (vfValues a) (z 0), ⟨(mem_infSet_cover R a (vfValues_mem_vfUniv a) _ ht).mpr hv.symm, ⟨a, ha, ?_⟩, fun k => ?_⟩, ?_⟩
    · funext i; simp [Fin.snoc_castSucc]
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [sortCT, Fin.snoc_last]; exact ht.1
      · simp only [sortCT, Fin.snoc_castSucc]; exact (a i).property
    · funext j; rw [Fin.fin_one_eq_zero j]; simp
  · rintro ⟨u, ⟨hinf, ⟨a, ha, hau⟩, hus⟩, rfl⟩
    have hu : u = Fin.snoc (vfValues a) (u (Fin.last _)) := by
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp
      · rw [Fin.snoc_castSucc]; exact (congrFun hau i).symm
    have ht : NonzeroRV (u (Fin.last _)) := hinf.1.2.1
    rw [hu] at hinf
    exact ⟨ht.1, ht.2, a, ha, ((mem_infSet_cover R a (vfValues_mem_vfUniv a) _ ht).mp hinf).symm⟩

/-- **A uniform radius of constancy in `Γ(S)`** for functions with bounded support that are locally
constant at every point. -/
theorem exists_base_uniform_radius {m : ℕ} {F : S.Fn (m+1)} (hloc : ∀ c, LocConstAt S c F)
    {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (hFX : XBound S α F) :
    ∃ β ∈ S.base.gamma, ∀ a, PairConst S F (Disc a β (vfUniv m)) := by
  let R := (exists_defRadius_univ hloc).some
  obtain ⟨B, hB⟩ := lemma_4_8 R α hα
  have hA := SpecialTransformations.Section8.gamma_upperBounds_definable_base S.base (iotaF_image_definable R α hα)
  obtain ⟨r, hrA, hrdef⟩ := SpecialTransformations.Section8.gamma_upper_ray_has_definable_radius_base S.C.model00 S.base hA
    ⟨B, by rintro _ ⟨a, ha, rfl⟩; exact hB a ha⟩
    (fun x hx y hxy => fun γ hγ => (hx hγ).trans hxy)
    (fun x hx => fun γ hγ => by
      by_contra hn
      obtain ⟨y, hxy, hyγ⟩ := exists_between (lt_of_not_ge hn)
      exact absurd (hx y hxy hγ) (not_le.mpr hyγ))
  have hr : r ∈ S.base.gamma := by
    have : r ∈ (closureBase S.base).gamma := hrdef
    rwa [S.closureBase_base] at this
  refine ⟨max r α, by rcases le_total r α with h | h <;> simp [h, hr, hα], fun a => ?_⟩
  -- as in `uniform_const_of_locConst`, with the bound `r`
  by_cases ha : a ∈ closedPoly m α
  · exact PairConst.mono (Disc.anti ((hrA ⟨a, ha, rfl⟩).trans (le_max_left _ _))) (pairConst_iotaF R a (vfValues_mem_vfUniv a))
  · obtain ⟨i, hi⟩ : ∃ i, vval (a i) < α.val := by
      by_contra h; push Not at h; exact ha h
    have hzero : ∀ x ∈ Disc a (max r α) (vfUniv m), ∀ d, F.value (Fin.snoc x d) = 0 := by
      intro x hx d
      apply hFX
      intro hall
      have h1 : α.val < vval (x i) := by simpa only [Fin.snoc_castSucc] using hall i
      have h2 : α.val < vval (x i - a i) :=
        lt_of_le_of_lt (show α.val ≤ (max r α).val from le_max_right r α) (hx.1 i)
      have he : a i = x i - (x i - a i) := by ring
      have : α.val ≤ vval (a i) := by rw [he]; exact le_vval_sub (le_of_lt h1) (le_of_lt h2)
      exact absurd hi (not_lt.mpr this)
    have k : ∀ y ∈ Disc a (max r α) (vfUniv m), ∀ (c : VFType (M := M)) (U : Setting M)
        (g : (S.extendVF (Fin.snoc y c)).Le U), krcExt g (F.value (Fin.snoc y c)) = 0 :=
      fun y hy c U g => (congrArg (krcExt g) (hzero y hy c)).trans (map_zero _)
    intro x hx x' hx' d e _ T h₁ h₂ h₃ h₄
    calc _ = (0 : T.KRC) - 0 := congrArg₂ (· - ·) (k x hx d T h₁) (k x' hx' d T h₂)
      _ = _ := (congrArg₂ (· - ·) (k x hx (d - e) T h₃) (k x' hx' (d - e) T h₄)).symm

/-- **Definition 4.7 in the paper's form implies the accepted form**: an integrable representative
vanishing outside `𝔬(0, α)` (`α ∈ Γ(S)`) whose function is locally constant at every point of `VF^{m+1}` is
in `𝒮_n` (`SchwartzRep`: uniformly constant with a radius in `Γ(S)`). -/
theorem schwartzRep_of_locConst {m : ℕ} {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hα : α ∈ S.base.gamma) (hFX : XBound S α F) (hloc : ∀ c, LocConstAt S c F) :
    SchwartzRep S F := by
  obtain ⟨β, hβ, hc⟩ := exists_base_uniform_radius hloc hα hFX
  exact ⟨hF, ⟨α, hα, hFX⟩, β, hβ, unifConst_of_pairConst hβ hc⟩

end FourierSection4
