import FourierSection3.ConvKCCLinear

/-!
# Corollary 3.17: integrable functions with bounded support form a ring

`f ∈ ifn(VF^{m+1})` has bounded support if it has a representative `F` such that `F(a, ·)` is
`𝒪`-invariant for `a` outside some polydisc `𝔬(0, γ)`, `γ ∈ Γ(S)` (`BoundedRep`). If `f, g` have
bounded support then so has `f * g`: for `a ∉ 𝔬(0, min(γ_f, γ_g))` and every `b`, `b ∉ 𝔬(0, γ_f)` or
`a - b ∉ 𝔬(0, γ_g)`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-! ### Factors in the tail coordinates leave head integrals -/

theorem fibre_mul_sel {n b : ℕ} (F : S.Fn (n+1)) (k : S.Fn b) (σ : Fin (b+1) → Fin (n+1)) (x : Fin (n+1) → VFType (M := M)) :
    (F * k.pull (selPointMap S (Fin.succ ∘ σ))).fibre x =
      krcExt ((selPointMap S σ).le x) (k.value ((selPointMap S σ).toFun x)) • F.fibre x := by
  apply Fn.ext
  intro y
  have E := le_of_eq' (S.extendVF_cons x y).symm
  have hpt : (selPointMap S (Fin.succ ∘ σ)).toFun (Fin.cons (y 0) x) = (selPointMap S σ).toFun x := by
    funext i; show (Fin.cons (y 0) x : Fin (n+1+1) → VFType (M := M)) (σ i).succ = x (σ i); rw [Fin.cons_succ]
  have hv := Fn.value_mul F (k.pull (selPointMap S (Fin.succ ∘ σ))) (Fin.cons (y 0) x)
  have hs := Fn.value_smul (krcExt ((selPointMap S σ).le x) (k.value ((selPointMap S σ).toFun x))) (F.fibre x) y
  calc ((F * k.pull (selPointMap S (Fin.succ ∘ σ))).fibre x).value y
      = krcExt E ((F * k.pull (selPointMap S (Fin.succ ∘ σ))).value (Fin.cons (y 0) x)) := fibre_value_eq_krcExt _ x y
    _ = krcExt E (F.value (Fin.cons (y 0) x) * krcExt ((selPointMap S (Fin.succ ∘ σ)).le _)
          (k.value ((selPointMap S (Fin.succ ∘ σ)).toFun (Fin.cons (y 0) x)))) :=
        congrArg _ (hv.trans (congrArg (_ * ·) (Fn.value_pull _ _ _)))
    _ = krcExt E (F.value (Fin.cons (y 0) x)) * krcExt E (krcExt ((selPointMap S (Fin.succ ∘ σ)).le _)
          (k.value ((selPointMap S (Fin.succ ∘ σ)).toFun (Fin.cons (y 0) x)))) := map_mul _ _ _
    _ = (F.fibre x).value y * (S.extendVF x).toPoint y
          (krcExt ((selPointMap S σ).le x) (k.value ((selPointMap S σ).toFun x))) :=
        congrArg₂ (· * ·) (fibre_value_eq_krcExt F x y).symm
          ((krcExt_comp _ _ _).trans ((krcExt_value_congr S k hpt _ _).trans (krcExt_comp _ _ _).symm))
    _ = _ := (mul_comm _ _).trans hs.symm

/-- **A factor depending only on tail coordinates leaves the head integral.** -/
theorem headIntegral_mul_sel {n b : ℕ} (F : S.Fn (n+1)) (k : S.Fn b) (σ : Fin (b+1) → Fin (n+1)) :
    Fn.headIntegral (F * k.pull (selPointMap S (Fin.succ ∘ σ))) = Fn.headIntegral F * k.pull (selPointMap S σ) := by
  apply Fn.ext
  intro x
  calc (Fn.headIntegral (F * k.pull (selPointMap S (Fin.succ ∘ σ)))).value x
      = ((F * k.pull (selPointMap S (Fin.succ ∘ σ))).fibre x).integral := Fn.value_headIntegral _ x
    _ = (krcExt ((selPointMap S σ).le x) (k.value ((selPointMap S σ).toFun x)) • F.fibre x).integral :=
        congrArg _ (fibre_mul_sel F k σ x)
    _ = krcExt ((selPointMap S σ).le x) (k.value ((selPointMap S σ).toFun x)) * (F.fibre x).integral :=
        Fn.integral_smul _ _
    _ = (Fn.headIntegral F).value x * (k.pull (selPointMap S σ)).value x :=
        (mul_comm _ _).trans (congrArg₂ (· * ·) (Fn.value_headIntegral F x).symm (Fn.value_pull _ _ x).symm)
    _ = _ := (Fn.value_mul _ _ x).symm

/-- `i ↦ σ i + j`. -/
def shiftIdx {p b : ℕ} (j : ℕ) (σ : Fin (b+1) → Fin (p+1)) : Fin (b+1) → Fin (p + j + 1) :=
  fun i => ⟨(σ i).val + j, by have := (σ i).isLt; omega⟩

theorem headIntegralIter_mul_sel {p b : ℕ} (k : S.Fn b) :
    ∀ (j : ℕ) (F : S.Fn (p + j)) (σ : Fin (b+1) → Fin (p+1)),
      Fn.headIntegralIter j (F * k.pull (selPointMap S (shiftIdx j σ))) =
        Fn.headIntegralIter j F * k.pull (selPointMap S σ)
  | 0, F, σ => by
    have : shiftIdx 0 σ = σ := by funext i; ext; simp [shiftIdx]
    show F * k.pull (selPointMap S (shiftIdx 0 σ)) = F * k.pull (selPointMap S σ)
    rw [this]
  | j+1, F, σ => by
    have h : shiftIdx (j+1) σ = Fin.succ ∘ shiftIdx (p := p) j σ := by
      funext i; ext; simp [shiftIdx]; omega
    show Fn.headIntegralIter j (Fn.headIntegral (F * k.pull (selPointMap S (shiftIdx (j+1) σ)))) = _
    rw [h, headIntegral_mul_sel]
    exact headIntegralIter_mul_sel k j (Fn.headIntegral F) σ

/-! ### Bounded representatives -/

variable (S) in
/-- `𝟙_{𝔬(0,γ)}` on `VF^{m+1}`. -/
def ballPoly {m : ℕ} (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) : S.Fn m :=
  indicator S (polydisc S (fun _ => 0) (fun _ => zero_mem_base S) (fun _ => γ) (fun _ => hγ))

/-- Membership in `𝔬(0, γ)`. -/
def InPoly {m : ℕ} (γ : Values.Gamma (M := M)) (x : Fin (m+1) → VFType (M := M)) : Prop := ∀ i, γ.val < vval (x i - 0)

theorem ballPoly_pull_value {m k : ℕ} (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (θ : S.VFPointMap k m)
    (z : Fin (k+1) → VFType (M := M)) :
    ((ballPoly S γ hγ).pull θ).value z = if InPoly γ (θ.toFun z) then 1 else 0 :=
  value_pull_ind θ _ z

theorem one_sub_ballPoly_pull_value {m k : ℕ} (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (θ : S.VFPointMap k m)
    (z : Fin (k+1) → VFType (M := M)) :
    ((1 - ballPoly S γ hγ).pull θ).value z = 1 - (if InPoly γ (θ.toFun z) then 1 else 0) := by
  have e : (1 - ballPoly S γ hγ).pull θ = 1 - (ballPoly S γ hγ).pull θ := by
    have h := Fn.pull_add θ (1 - ballPoly S γ hγ) (ballPoly S γ hγ)
    rw [sub_add_cancel, Fn.pull_one] at h
    exact eq_sub_of_add_eq h.symm
  rw [e]
  exact (value_sub' S _ _ z).trans (congrArg₂ (· - ·) (Fn.value_one z) (ballPoly_pull_value γ hγ θ z))

variable (S) in
/-- `a ↦ (a, d) ↦ init coordinates`. -/
def selInit (m : ℕ) : S.VFPointMap (m+1) m := selPointMap S (Fin.castSucc : Fin (m+1) → Fin (m+1+1))

variable (S) in
/-- **`(1 - 𝟙_{𝔬(0,γ)}(a)) F(a, d)`**: `F` outside the polydisc. -/
def outerRep {m : ℕ} (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (F : S.Fn (m+1)) : S.Fn (m+1) :=
  (1 - ballPoly S γ hγ).pull (selInit S m) * F

variable (S) in
/-- `𝟙_{𝔬(0,γ)}(a) F(a, d)`. -/
def innerRep {m : ℕ} (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (F : S.Fn (m+1)) : S.Fn (m+1) :=
  (ballPoly S γ hγ).pull (selInit S m) * F

theorem outerRep_add_innerRep {m : ℕ} (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (F : S.Fn (m+1)) :
    outerRep S γ hγ F + innerRep S γ hγ F = F := by
  unfold outerRep innerRep
  rw [← add_mul, ← Fn.pull_add, sub_add_cancel, Fn.pull_one, one_mul]

theorem selInit_ignoreLast {m : ℕ} (x x' : Fin (m+1+1) → VFType (M := M))
    (hin : ∀ i : Fin (m+1), x' i.castSucc = x i.castSucc) : (selInit S m).toFun x' = (selInit S m).toFun x := by
  funext i; exact hin i

variable (S) in
/-- **`F` has bounded support** in its first `m+1` coordinates: it represents `0` outside some
polydisc `𝔬(0, γ)`, `γ ∈ Γ(S)`. -/
def BoundedRep {m : ℕ} (F : S.Fn (m+1)) : Prop :=
  ∃ (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma), LastInv S OOset (outerRep S γ hγ F)

theorem outerRep_mono {m : ℕ} {γ γ₁ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) (hγ₁ : γ₁ ∈ S.base.gamma)
    (hle : γ ≤ γ₁) {F : S.Fn (m+1)} (hF : LastInv S OOset (outerRep S γ₁ hγ₁ F)) :
    LastInv S OOset (outerRep S γ hγ F) := by
  have e : outerRep S γ hγ F = (1 - ballPoly S γ hγ).pull (selInit S m) * outerRep S γ₁ hγ₁ F := by
    have h1 : (1 - ballPoly S γ hγ).pull (selInit S m) =
        (1 - ballPoly S γ hγ).pull (selInit S m) * (1 - ballPoly S γ₁ hγ₁).pull (selInit S m) := by
      apply Fn.ext
      intro z
      refine Eq.trans ?_ (Fn.value_mul _ _ z).symm
      refine (one_sub_ballPoly_pull_value γ hγ _ z).trans ?_
      refine Eq.trans ?_ (congrArg₂ (· * ·) (one_sub_ballPoly_pull_value γ hγ _ z).symm
        (one_sub_ballPoly_pull_value γ₁ hγ₁ _ z).symm)
      by_cases h : InPoly γ ((selInit S m).toFun z)
      · have e1 : (if InPoly γ ((selInit S m).toFun z) then (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos h
        simp only [e1, sub_self, zero_mul]
      · have h' : ¬ InPoly γ₁ ((selInit S m).toFun z) := fun h' =>
          h fun i => lt_of_le_of_lt (show γ.val ≤ γ₁.val from hle) (h' i)
        have e1 : (if InPoly γ ((selInit S m).toFun z) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg h
        have e2 : (if InPoly γ₁ ((selInit S m).toFun z) then (1 : (S.extendVF z).KRC) else 0) = 0 := if_neg h'
        simp only [e1, e2, sub_zero, one_mul]
    show (1 - ballPoly S γ hγ).pull (selInit S m) * F =
      (1 - ballPoly S γ hγ).pull (selInit S m) * ((1 - ballPoly S γ₁ hγ₁).pull (selInit S m) * F)
    rw [← mul_assoc, ← h1]
  rw [e]
  exact LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) hF

/-! ### Closure under convolution -/

theorem convK_add_left' {m : ℕ} (F F' G : S.Fn (m+1)) : convK S (F + F') G = convK S F G + convK S F' G := by
  unfold convK; rw [Fn.pull_add, add_mul]

theorem convK_add_right' {m : ℕ} (F G G' : S.Fn (m+1)) : convK S F (G + G') = convK S F G + convK S F G' := by
  unfold convK; rw [Fn.pull_add, mul_add]

variable (S) in
/-- The `a`-block of the coordinates of `K`. -/
def selA (m : ℕ) : S.VFPointMap (convN m) m :=
  selPointMap S (shiftIdx ((m+1)+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1)))

theorem inPoly_min {m : ℕ} {γ₁ γ₂ : Values.Gamma (M := M)} (b c : Fin (m+1) → VFType (M := M))
    (hb : InPoly γ₁ b) (hc : InPoly γ₂ c) : InPoly (min γ₁ γ₂) (fun i => c i + b i) := fun i => by
  have h1 : (min γ₁ γ₂).val < vval (c i) := by
    have := hc i; rw [sub_zero] at this
    exact lt_of_le_of_lt (show (min γ₁ γ₂).val ≤ γ₂.val from min_le_right γ₁ γ₂) this
  have h2 : (min γ₁ γ₂).val < vval (b i) := by
    have := hb i; rw [sub_zero] at this
    exact lt_of_le_of_lt (show (min γ₁ γ₂).val ≤ γ₁.val from min_le_left γ₁ γ₂) this
  rw [sub_zero]
  exact lt_vval_add h1 h2

theorem selA_apply {m : ℕ} (z : Fin (convN m + 1) → VFType (M := M)) (i : Fin (m+1)) :
    (selA S m).toFun z i = z (idxAD m i.castSucc) := by
  show z (shiftIdx ((m+1)+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1)) i) = _
  congr 1; ext; simp [shiftIdx, idxAD]; omega

theorem selInit_projBY {m : ℕ} (z : Fin (convN m + 1) → VFType (M := M)) (i : Fin (m+1)) :
    (selInit S m).toFun ((projBY S m).toFun z) i = z (idxBY m i.castSucc) := rfl

theorem selInit_diffADBY {m : ℕ} (z : Fin (convN m + 1) → VFType (M := M)) (i : Fin (m+1)) :
    (selInit S m).toFun ((diffADBY S m).toFun z) i = z (idxAD m i.castSucc) - z (idxBY m i.castSucc) := rfl

theorem innerRep_value {m : ℕ} (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (F : S.Fn (m+1))
    (w : Fin (m+1+1) → VFType (M := M)) :
    (innerRep S γ hγ F).value w = (if InPoly γ ((selInit S m).toFun w) then 1 else 0) * F.value w :=
  (Fn.value_mul _ _ w).trans (congrArg (· * F.value w) (ballPoly_pull_value γ hγ _ w))

/-- **Outside `𝔬(0, min(γ_F, γ_G))` in `a`, the inner parts do not interact.** -/
theorem outer_convK_inner_inner {m : ℕ} {γF γG : Values.Gamma (M := M)} (hγF : γF ∈ S.base.gamma)
    (hγG : γG ∈ S.base.gamma) (F G : S.Fn (m+1)) :
    (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selA S m) *
      convK S (innerRep S γF hγF F) (innerRep S γG hγG G) = 0 := by
  apply Fn.ext
  intro z
  refine (Fn.value_mul _ _ z).trans (Eq.trans ?_ (Fn.value_zero z).symm)
  refine (congrArg₂ (· * ·) (one_sub_ballPoly_pull_value _ _ _ z) rfl).trans ?_
  by_cases ha : InPoly (min γF γG) ((selA S m).toFun z)
  · have e1 : (if InPoly (min γF γG) ((selA S m).toFun z) then (1 : (S.extendVF z).KRC) else 0) = 1 := if_pos ha
    simp only [e1, sub_self, zero_mul]
  · have hK := Fn.value_mul ((innerRep S γF hγF F).pull (projBY S m)) ((innerRep S γG hγG G).pull (diffADBY S m)) z
    have hconv : (convK S (innerRep S γF hγF F) (innerRep S γG hγG G)).value z = 0 := by
      refine hK.trans ((congrArg₂ (· * ·) (Fn.value_pull _ _ z) (Fn.value_pull _ _ z)).trans ?_)
      by_cases hb : InPoly γF ((selInit S m).toFun ((projBY S m).toFun z))
      · have hc : ¬ InPoly γG ((selInit S m).toFun ((diffADBY S m).toFun z)) := by
          intro hc
          apply ha
          have := inPoly_min _ _ hb hc
          intro i
          have hi : (min γF γG).val < vval ((selInit S m).toFun ((diffADBY S m).toFun z) i +
              (selInit S m).toFun ((projBY S m).toFun z) i - 0) := this i
          rw [selInit_diffADBY, selInit_projBY, sub_add_cancel] at hi
          rw [selA_apply]
          exact hi
        have e0 : (innerRep S γG hγG G).value ((diffADBY S m).toFun z) = 0 := by
          rw [innerRep_value]
          have e1 : (if InPoly γG ((selInit S m).toFun ((diffADBY S m).toFun z)) then
              (1 : (S.extendVF ((diffADBY S m).toFun z)).KRC) else 0) = 0 := if_neg hc
          simp only [e1, zero_mul]
        have e0' : krcExt ((diffADBY S m).le z) ((innerRep S γG hγG G).value ((diffADBY S m).toFun z)) = 0 :=
          (congrArg _ e0).trans (map_zero _)
        exact (congrArg (_ * ·) e0').trans (mul_zero _)
      · have e0 : (innerRep S γF hγF F).value ((projBY S m).toFun z) = 0 := by
          rw [innerRep_value]
          have e1 : (if InPoly γF ((selInit S m).toFun ((projBY S m).toFun z)) then
              (1 : (S.extendVF ((projBY S m).toFun z)).KRC) else 0) = 0 := if_neg hb
          simp only [e1, zero_mul]
        have e0' : krcExt ((projBY S m).le z) ((innerRep S γF hγF F).value ((projBY S m).toFun z)) = 0 :=
          (congrArg _ e0).trans (map_zero _)
        exact (congrArg (· * _) e0').trans (zero_mul _)
    rw [hconv, mul_zero]

/-- **If `f` and `g` have bounded support, so has `f * g`** (Corollary 3.17, closure). -/
theorem convRep_bounded {m : ℕ} {F G : S.Fn (m+1)} (hF : BoundedRep S F) (hG : BoundedRep S G) :
    BoundedRep S (convRep S F G) := by
  obtain ⟨γF, hγF, hFo⟩ := hF
  obtain ⟨γG, hγG, hGo⟩ := hG
  refine ⟨min γF γG, min_gamma_mem hγF hγG, ?_⟩
  have hK : convK S F G = convK S (outerRep S γF hγF F) G +
      (convK S (innerRep S γF hγF F) (outerRep S γG hγG G) + convK S (innerRep S γF hγF F) (innerRep S γG hγG G)) := by
    calc convK S F G = convK S (outerRep S γF hγF F + innerRep S γF hγF F) G := by rw [outerRep_add_innerRep]
      _ = convK S (outerRep S γF hγF F) G + convK S (innerRep S γF hγF F) G := convK_add_left' _ _ _
      _ = convK S (outerRep S γF hγF F) G + convK S (innerRep S γF hγF F) (outerRep S γG hγG G + innerRep S γG hγG G) := by
          rw [outerRep_add_innerRep γG hγG G]
      _ = _ := by rw [convK_add_right']
  have hpull := headIntegralIter_mul_sel (S := S) (p := m+1) (b := m)
    (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG) : S.Fn m) ((m+1)+1)
  have h0 := outer_convK_inner_inner hγF hγG F G
  have hfac : (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selInit S m) *
        Fn.headIntegralIter ((m+1)+1) (convK S F G) =
      Fn.headIntegralIter ((m+1)+1) (convK S (outerRep S γF hγF F) G) *
          (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selInit S m) +
        Fn.headIntegralIter ((m+1)+1) (convK S (innerRep S γF hγF F) (outerRep S γG hγG G)) *
          (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selInit S m) := by
    show (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selPointMap S Fin.castSucc) *
        Fn.headIntegralIter ((m+1)+1) (convK S F G) =
      Fn.headIntegralIter ((m+1)+1) (convK S (outerRep S γF hγF F) G) *
          (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selPointMap S Fin.castSucc) +
        Fn.headIntegralIter ((m+1)+1) (convK S (innerRep S γF hγF F) (outerRep S γG hγG G)) *
          (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selPointMap S Fin.castSucc)
    rw [mul_comm, ← hpull, ← hpull, ← hpull, ← Fn.headIntegralIter_add]
    congr 1
    rw [hK, add_mul, add_mul]
    have h0' : convK S (innerRep S γF hγF F) (innerRep S γG hγG G) *
        (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull
          (selPointMap S (shiftIdx ((m+1)+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1)))) = 0 := by
      rw [mul_comm]; exact h0
    rw [h0', add_zero]
  have e : outerRep S (min γF γG) (min_gamma_mem hγF hγG) (convRep S F G) =
      (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selInit S m) * convRep S (outerRep S γF hγF F) G +
        (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selInit S m) *
          convRep S (innerRep S γF hγF F) (outerRep S γG hγG G) := by
    show (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selInit S m) *
        (S.q • Fn.headIntegralIter ((m+1)+1) (convK S F G)) =
      (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selInit S m) *
          (S.q • Fn.headIntegralIter ((m+1)+1) (convK S (outerRep S γF hγF F) G)) +
        (1 - ballPoly S (min γF γG) (min_gamma_mem hγF hγG)).pull (selInit S m) *
          (S.q • Fn.headIntegralIter ((m+1)+1) (convK S (innerRep S γF hγF F) (outerRep S γG hγG G)))
    rw [mul_smul_comm, hfac, mul_smul_comm, mul_smul_comm, ← smul_add]
    congr 1
    rw [mul_comm (Fn.headIntegralIter ((m+1)+1) (convK S (outerRep S γF hγF F) G)),
      mul_comm (Fn.headIntegralIter ((m+1)+1) (convK S (innerRep S γF hγF F) (outerRep S γG hγG G)))]
  rw [e]
  exact LastInv.add (LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) (convRep_ooInv_left hFo G))
    (LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) (convRep_ooInv_right _ hGo))

/-! ### The ring `ifn^b(VF^{m+1})` -/

theorem boundedRep_add {m : ℕ} {F G : S.Fn (m+1)} (hF : BoundedRep S F) (hG : BoundedRep S G) :
    BoundedRep S (F + G) := by
  obtain ⟨γF, hγF, hFo⟩ := hF
  obtain ⟨γG, hγG, hGo⟩ := hG
  refine ⟨min γF γG, min_gamma_mem hγF hγG, ?_⟩
  have e : outerRep S (min γF γG) (min_gamma_mem hγF hγG) (F + G) =
      outerRep S (min γF γG) (min_gamma_mem hγF hγG) F + outerRep S (min γF γG) (min_gamma_mem hγF hγG) G := by
    unfold outerRep; rw [mul_add]
  rw [e]
  exact LastInv.add (outerRep_mono _ hγF (min_le_left _ _) hFo) (outerRep_mono _ hγG (min_le_right _ _) hGo)

theorem boundedRep_smul {m : ℕ} (c : S.KRC) {F : S.Fn (m+1)} (hF : BoundedRep S F) : BoundedRep S (c • F) := by
  obtain ⟨γ, hγ, hFo⟩ := hF
  refine ⟨γ, hγ, ?_⟩
  have e : outerRep S γ hγ (c • F) = c • outerRep S γ hγ F := by unfold outerRep; rw [mul_smul_comm]
  rw [e]
  exact hFo.smul c

theorem boundedRep_zero {m : ℕ} : BoundedRep S (0 : S.Fn (m+1)) :=
  ⟨1, S.gamma_one_mem, by
    have e : outerRep S 1 S.gamma_one_mem (0 : S.Fn (m+1)) = 0 := by unfold outerRep; rw [mul_zero]
    rw [e]; exact lastInv_zero _⟩

variable (S) in
/-- **`ifn^b(VF^{m+1})`**: integrable functions with bounded support (Corollary 3.17). -/
def IfnB (m : ℕ) : Submodule S.KRC (Ifn S m) where
  carrier := {f | ∃ F : intRepSubmodule S m, Submodule.Quotient.mk F = f ∧ BoundedRep S (F : S.Fn (m+1))}
  add_mem' := by
    rintro f g ⟨F, rfl, hF⟩ ⟨G, rfl, hG⟩
    exact ⟨F + G, rfl, boundedRep_add hF hG⟩
  zero_mem' := ⟨0, rfl, boundedRep_zero⟩
  smul_mem' c f := by
    rintro ⟨F, rfl, hF⟩
    exact ⟨c • F, rfl, boundedRep_smul c hF⟩

/-- **`ifn^b` is closed under convolution** (Corollary 3.17). -/
theorem convIfn_mem_IfnB {m : ℕ} {f g : Ifn S m} (hf : f ∈ IfnB S m) (hg : g ∈ IfnB S m) :
    convIfn S m f g ∈ IfnB S m := by
  obtain ⟨F, rfl, hF⟩ := hf
  obtain ⟨G, rfl, hG⟩ := hg
  exact ⟨⟨convRep S F G, convRep_mem F.2 G.2⟩, rfl, convRep_bounded hF hG⟩

instance (m : ℕ) : Mul (IfnB S m) := ⟨fun f g => ⟨convIfn S m f g, convIfn_mem_IfnB f.2 g.2⟩⟩

theorem IfnB_mul_coe {m : ℕ} (f g : IfnB S m) : ((f * g : IfnB S m) : Ifn S m) = convIfn S m f g := rfl

/-- **Corollary 3.17**: `ifn^b(VF^{m+1})` is a commutative ring under convolution (without unit). -/
instance IfnB.nonUnitalCommRing (m : ℕ) : NonUnitalCommRing (IfnB S m) where
  __ := (inferInstance : AddCommGroup (IfnB S m))
  mul := (· * ·)
  mul_assoc f g h := Subtype.ext (convIfn_assoc (f : Ifn S m) g h)
  mul_comm f g := Subtype.ext (convIfn_comm (f : Ifn S m) g)
  left_distrib f g h := Subtype.ext (map_add (convIfn S m (f : Ifn S m)) (g : Ifn S m) (h : Ifn S m))
  right_distrib f g h := Subtype.ext (LinearMap.map_add₂ (convIfn S m) (f : Ifn S m) (g : Ifn S m) (h : Ifn S m))
  zero_mul f := Subtype.ext (LinearMap.map_zero₂ (convIfn S m) (f : Ifn S m))
  mul_zero f := Subtype.ext (map_zero (convIfn S m (f : Ifn S m)))

end FourierSection3
