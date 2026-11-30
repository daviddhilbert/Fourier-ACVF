import FourierSection3.T35Mult

/-!
# Theorem 3.5: `fn(K)[Ω]` is closed under convolution

For `p, p' ∈ fn(K)[Ω]`, `p ⋆ p' = 𝐪² (p * p') ∈ fn(K)[Ω]` (`starFn_mem`): it vanishes unless
`s ∈ 𝒪` (`𝒪 + 𝒪 ⊆ 𝒪`), it is `𝔐`-invariant in each coordinate (those of `p'`), and it vanishes
unless `t ∈ E + E'` (`sumVF`, again a definable finite union of cosets of `𝔐`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (GammaSetDefinable gammaLogicInput)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-- The value of the convolution on `VF²` as the integral of its slice. -/
theorem conv_value_fixTail (p p' : S.Fn 1) (a : Fin (1+1) → VFType (M := M)) :
    (Fn.conv p p').value a = (fixTail S (P := 1) (j := 1) (Fn.convIntegrand p p') a).integral :=
  show (Fn.headIntegralIter (p := 1) 2 (Fn.convIntegrand p p')).value a = _ from
    headIntegralIter_value (P := 1) 1 (Fn.convIntegrand p p') a

/-- **The convolution vanishes at `a`** if the integrand vanishes at every point. -/
theorem conv_value_eq_zero (p p' : S.Fn 1) (a : Fin (1+1) → VFType (M := M))
    (h : ∀ w : Fin (1+1) → VFType (M := M),
      p.value ((S.projFirst 1).toFun (appendPt (appendArity 1 1) w a)) = 0 ∨
        p'.value ((S.diffMap 1).toFun (appendPt (appendArity 1 1) w a)) = 0) :
    (Fn.conv p p').value a = 0 := by
  refine (conv_value_fixTail p p' a).trans ?_
  have h0 : fixTail S (P := 1) (j := 1) (Fn.convIntegrand p p') a = 0 := by
    apply Fn.ext
    intro w
    let Wa := appendPt (appendArity 1 1) w a
    have hle : (S.extendVF Wa).Le ((S.extendVF a).extendVF w) :=
      appendPt_le (Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF w)) _ w a
        ((S.extendVF a).extendVF_contains w) (fun i => ((S.extendVF a).le_extendVF w).real (S.extendVF_contains a i))
    have hAB : (Fn.convIntegrand p p').value Wa = 0 := by
      refine (Fn.value_convIntegrand p p' Wa).trans ?_
      rcases h w with hw | hw
      · exact (congrArg (· * _) ((congrArg _ hw).trans (map_zero _))).trans (zero_mul _)
      · exact (congrArg (_ * ·) ((congrArg _ hw).trans (map_zero _))).trans (mul_zero _)
    calc (fixTail S (P := 1) (j := 1) (Fn.convIntegrand p p') a).value w
        = krcExt hle ((Fn.convIntegrand p p').value Wa) := fixTail_value (P := 1) (j := 1) _ a w hle
      _ = krcExt hle 0 := congrArg _ hAB
      _ = 0 := map_zero _
      _ = (0 : (S.extendVF a).Fn 1).value w := (Fn.value_zero w).symm
  exact (congrArg Fn.integral h0).trans (Fn.integralHom (S := S.extendVF a) (n := 1)).map_zero

/-! ### Sums of finite unions of cosets of `𝔐` -/

variable (S)

/-- `E + E' = {x : ∃ c ∈ E, x - c ∈ E'}`. -/
def sumVF (E E' : VFSet S 0) : VFSet S 0 where
  carrier := {x | ∃ c : VFType (M := M), (fun _ => c) ∈ E.carrier ∧ (fun _ => x 0 - c) ∈ E'.carrier}
  gamma := by
    have h1 := gamma_mixed_coordinate_preimage E.gamma (fun _ : Fin (0+1) => (1 : Fin 2))
      (Fin.elim0 : Fin 0 → Fin 0)
    let tm : Fin 1 → VTm M 2 := fun _ => VTm.sub (VTm.proj 0) (VTm.proj 1)
    have hb : ∀ i, (tm i).Base S.base.real := fun _ => ⟨trivial, trivial⟩
    have h2 := (gammaLogicInput S.base).preimage_real (tmMap (a := 0) tm S.base.real hb) E'.gamma
    have hW := (gammaLogicInput S.base).inter h1 h2
    have hI := (gammaLogicInput S.base).image_real
      (mixedCoordinatePointMap (fun _ : Fin (0+1) => (0 : Fin 2)) (Fin.elim0 : Fin 0 → Fin 0) S.base.real) hW
    convert hI using 1
    ext q
    constructor
    · rintro ⟨c, hc, hqc⟩
      refine ⟨⟨(![q.1 0, c], Fin.elim0), Set.mem_univ _⟩, ⟨?_, ⟨⟨(![q.1 0, c], Fin.elim0), Set.mem_univ _⟩, rfl, ?_⟩⟩, ?_⟩
      · show (fun _ : Fin (0+1) => c) ∈ E.carrier
        exact hc
      · show (fun _ : Fin (0+1) => q.1 0 - c) ∈ E'.carrier
        exact hqc
      · refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
        fin_cases i
        rfl
    · rintro ⟨w, ⟨hw1, ⟨u, hu, hw2⟩⟩, hwq⟩
      let pt : SpecialTransformations.Section5.Point (M := M) 2 0 := w.val
      have h0 : pt.1 0 = q.1 0 := congrFun (congrArg Prod.fst hwq) 0
      have hc : (fun _ : Fin (0+1) => pt.1 1) ∈ E.carrier := hw1
      have hu' : u.val = pt := hu
      have hd : (fun _ : Fin (0+1) => pt.1 0 - pt.1 1) ∈ E'.carrier := by
        rw [← hu']; exact hw2
      refine ⟨pt.1 1, hc, ?_⟩
      rw [← h0]; exact hd

variable {S}

theorem finMCosets_sum {E E' : VFSet S 0} (hE : FinMCosets S E) (hE' : FinMCosets S E') :
    FinMCosets S (sumVF S E E') := by
  classical
  obtain ⟨A, hA⟩ := hE
  obtain ⟨B, hB⟩ := hE'
  refine ⟨(A ×ˢ B).image (fun cc => cc.1 + cc.2), fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, hxc⟩
    obtain ⟨a, ha, hca⟩ := (hA _).mp hc
    obtain ⟨b, hb, hxb⟩ := (hB _).mp hxc
    refine ⟨a + b, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, ?_⟩
    have he : x 0 - (a + b) = (c - a) + ((x 0 - c) - b) := by abel
    rw [he]; exact MMset_add hca hxb
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    refine ⟨a, (hA _).mpr ⟨a, ha, ?_⟩, (hB _).mpr ⟨b, hb, ?_⟩⟩
    · show a - a ∈ MMset
      rw [sub_self]; exact zero_mem_MMset
    · show x 0 - a - b ∈ MMset
      have he : x 0 - a - b = x 0 - (a + b) := by abel
      rw [he]; exact hxs

/-! ### Closure -/

/-- First-coordinate invariance, transported to any common base. -/
theorem firstInv_transport {W : Set (VFType (M := M))} {g : S.Fn 1} (hg : FirstInv S W g)
    (w w' : Fin (1+1) → VFType (M := M)) (e : VFType (M := M)) (he : e ∈ W) (h1 : w' 1 = w 1)
    (h0 : w' 0 = w 0 - e)
    {T : Setting M} (h : (S.extendVF w).Le T) (h' : (S.extendVF w').Le T) (heT : e.val ∈ T.base.real) :
    krcExt h (g.value w) = krcExt h' (g.value w') := by
  have hST : S.Le T := Le.trans' (S.le_extendVF w) h
  have B : (S.extendVF (Fin.snoc w e)).Le T := le_extendVF_of_le hST _ (snoc_mem (U := T) w e
    (fun i => h.real (S.extendVF_contains w i)) heT)
  have k1 : (S.extendVF w).Le (S.extendVF (Fin.snoc w e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem w e)
  have k2 : (S.extendVF w').Le (S.extendVF (Fin.snoc w e)) := by
    apply S.le_extendVF_of_mem
    intro i
    fin_cases i
    · show (w' 0).val ∈ _
      rw [h0]; exact sub_mem_base _ (snoc_left_mem w e 0) (snoc_right_mem w e)
    · show (w' 1).val ∈ _
      rw [h1]; exact snoc_left_mem w e 1
  have key := congrArg (krcExt B) (hg w w' e he h1 h0 k1 k2)
  exact (krcExt_comp k1 B _).symm.trans (key.trans (krcExt_comp k2 B _))

/-- The convolution is invariant under `W` in the first coordinate if `p'` is. -/
theorem conv_firstInv {W : Set (VFType (M := M))} (p p' : S.Fn 1) (hp' : FirstInv S W p') :
    FirstInv S W (Fn.conv p p') := by
  intro x x' e he h1 h0 h h'
  let T := S.extendVF (Fin.snoc x e)
  have heT : e.val ∈ T.base.real := snoc_right_mem x e
  rw [conv_value_fixTail, conv_value_fixTail, ← integral_baseChangeFn h, ← integral_baseChangeFn h']
  congr 1
  apply Fn.ext
  intro w
  have hw : ∀ i, (w i).val ∈ (T.extendVF w).base.real := T.extendVF_contains w
  have hSW : S.Le (T.extendVF w) := Le.trans' (S.le_extendVF _) (T.le_extendVF w)
  have hxW : ∀ i, (x i).val ∈ (T.extendVF w).base.real :=
    fun i => (T.le_extendVF w).real (h.real (S.extendVF_contains x i))
  have hx'W : ∀ i, (x' i).val ∈ (T.extendVF w).base.real :=
    fun i => (T.le_extendVF w).real (h'.real (S.extendVF_contains x' i))
  have heW : e.val ∈ (T.extendVF w).base.real := (T.le_extendVF w).real heT
  let Wa := appendPt (appendArity 1 1) w x
  let Wa' := appendPt (appendArity 1 1) w x'
  have l1 : (S.extendVF Wa).Le ((S.extendVF x).extendVF w) :=
    appendPt_le (Le.trans' (S.le_extendVF x) ((S.extendVF x).le_extendVF w)) _ w x
      ((S.extendVF x).extendVF_contains w) (fun i => ((S.extendVF x).le_extendVF w).real (S.extendVF_contains x i))
  have l1' : (S.extendVF Wa').Le ((S.extendVF x').extendVF w) :=
    appendPt_le (Le.trans' (S.le_extendVF x') ((S.extendVF x').le_extendVF w)) _ w x'
      ((S.extendVF x').extendVF_contains w) (fun i => ((S.extendVF x').le_extendVF w).real (S.extendVF_contains x' i))
  have hpf : (S.projFirst 1).toFun Wa = (S.projFirst 1).toFun Wa' := by
    funext i; fin_cases i <;> rfl
  have QA : (S.extendVF ((S.projFirst 1).toFun Wa)).Le (T.extendVF w) :=
    le_extendVF_of_le hSW _ (fun i => by fin_cases i; exacts [hw 0, hw 1])
  have QA' : (S.extendVF ((S.projFirst 1).toFun Wa')).Le (T.extendVF w) := by rw [← hpf]; exact QA
  have QB : (S.extendVF ((S.diffMap 1).toFun Wa)).Le (T.extendVF w) :=
    le_extendVF_of_le hSW _ (fun i => by
      fin_cases i
      · show (x 0 - w 0).val ∈ _; exact sub_mem_base _ (hxW 0) (hw 0)
      · show (x 1 - w 1).val ∈ _; exact sub_mem_base _ (hxW 1) (hw 1))
  have QB' : (S.extendVF ((S.diffMap 1).toFun Wa')).Le (T.extendVF w) :=
    le_extendVF_of_le hSW _ (fun i => by
      fin_cases i
      · show (x' 0 - w 0).val ∈ _; exact sub_mem_base _ (hx'W 0) (hw 0)
      · show (x' 1 - w 1).val ∈ _; exact sub_mem_base _ (hx'W 1) (hw 1))
  have hd1 : (S.diffMap 1).toFun Wa' 1 = (S.diffMap 1).toFun Wa 1 := by
    show x' 1 - w 1 = x 1 - w 1; rw [h1]
  have hd0 : (S.diffMap 1).toFun Wa' 0 = (S.diffMap 1).toFun Wa 0 - e := by
    show x' 0 - w 0 = (x 0 - w 0) - e; rw [h0]; abel
  have kB := firstInv_transport hp' _ _ e he hd1 hd0 QB QB' heW
  calc (baseChangeFn h (fixTail S (P := 1) (j := 1) (Fn.convIntegrand p p') x)).value w
      = krcExt (extendVF_mono h w) (krcExt l1 ((Fn.convIntegrand p p').value Wa)) :=
        (value_baseChangeFn _ _ _).trans (congrArg _ (fixTail_value (P := 1) (j := 1) _ x w l1))
    _ = krcExt QA (p.value ((S.projFirst 1).toFun Wa)) * krcExt QB (p'.value ((S.diffMap 1).toFun Wa)) :=
        (krcExt_comp _ _ _).trans ((congrArg _ (Fn.value_convIntegrand p p' Wa)).trans
          (krcExt_mul2 _ ((S.projFirst 1).le Wa) ((S.diffMap 1).le Wa) QA QB _ _))
    _ = krcExt QA' (p.value ((S.projFirst 1).toFun Wa')) * krcExt QB' (p'.value ((S.diffMap 1).toFun Wa')) :=
        congrArg₂ (· * ·) (krcExt_value_congr S p hpf QA QA') kB
    _ = krcExt (extendVF_mono h' w) (krcExt l1' ((Fn.convIntegrand p p').value Wa')) :=
        ((krcExt_comp _ _ _).trans ((congrArg _ (Fn.value_convIntegrand p p' Wa')).trans
          (krcExt_mul2 _ ((S.projFirst 1).le Wa') ((S.diffMap 1).le Wa') QA' QB' _ _))).symm
    _ = (baseChangeFn h' (fixTail S (P := 1) (j := 1) (Fn.convIntegrand p p') x')).value w :=
        ((value_baseChangeFn _ _ _).trans (congrArg _ (fixTail_value (P := 1) (j := 1) _ x' w l1'))).symm

/-- The convolution is invariant under `W` in the last coordinate if `p'` is. -/
theorem conv_lastInv {W : Set (VFType (M := M))} (p p' : S.Fn 1) (hp' : LastInv S W p') :
    LastInv S W (Fn.conv p p') := by
  have hproj : ∀ x x' : Fin (2+1+1) → VFType (M := M), (∀ i : Fin (2+1), x' i.castSucc = x i.castSucc) →
      (S.projFirst 1).toFun x' = (S.projFirst 1).toFun x := by
    intro x x' hin
    funext i
    fin_cases i
    · exact hin 0
    · exact hin 1
  have hdiff : ∀ (x x' : Fin (2+1+1) → VFType (M := M)) (e : VFType (M := M)),
      (∀ i : Fin (2+1), x' i.castSucc = x i.castSucc) → x' (Fin.last (2+1)) = x (Fin.last (2+1)) - e →
      (∀ i : Fin 1, (S.diffMap 1).toFun x' i.castSucc = (S.diffMap 1).toFun x i.castSucc) ∧
        (S.diffMap 1).toFun x' (Fin.last 1) = (S.diffMap 1).toFun x (Fin.last 1) - e := by
    intro x x' e hin hlast
    refine ⟨fun i => ?_, ?_⟩
    · rw [fin1_eq_zero i]
      show x' 2 - x' 0 = x 2 - x 0
      rw [show x' 2 = x 2 from hin 2, show x' 0 = x 0 from hin 0]
    · show x' 3 - x' 1 = (x 3 - x 1) - e
      rw [show x' 3 = x 3 - e from hlast, show x' 1 = x 1 from hin 1]
      abel
  have hCI : LastInv S W (Fn.convIntegrand p p') :=
    LastInv.mul (LastInv.pull_ignoreLast (S.projFirst 1) hproj p) (LastInv.pull_shift (S.diffMap 1) hdiff hp')
  show LastInv S W (Fn.headIntegral (Fn.headIntegral (Fn.convIntegrand p p')))
  exact LastInv.headIntegral (LastInv.headIntegral hCI)

variable (S)

/-- **The normalized convolution** `p ⋆ p' = 𝐪² (p * p')` on `VF²`. -/
def starFn (p p' : S.Fn 1) : S.Fn 1 := (S.q * S.q) • Fn.conv p p'

variable {S}

/-- **`fn(K)[Ω]` is closed under convolution.** -/
theorem conv_mem_fnKOfin {p p' : S.Fn 1} (hp : p ∈ fnKOfin S) (hp' : p' ∈ fnKOfin S) :
    Fn.conv p p' ∈ fnKOfin S := by
  obtain ⟨⟨hO, -, -⟩, E, hE, hEp⟩ := hp
  obtain ⟨⟨hO', hF', hL'⟩, E', hE', hEp'⟩ := hp'
  refine ⟨⟨fun x hx => ?_, conv_firstInv p p' hF', conv_lastInv p p' hL'⟩, sumVF S E E',
    finMCosets_sum hE hE', fun x hx => ?_⟩
  · apply conv_value_eq_zero
    intro w
    by_cases hw : w 1 ∈ OOset
    · right
      apply hO'
      show x 1 - w 1 ∉ OOset
      intro h
      apply hx
      have : x 1 = (x 1 - w 1) + w 1 := by abel
      rw [this]; exact OOset_add h hw
    · left
      exact hO _ hw
  · apply conv_value_eq_zero
    intro w
    by_cases hw : (fun _ : Fin (0+1) => w 0) ∈ E.carrier
    · right
      apply hEp'
      show (fun _ : Fin (0+1) => x 0 - w 0) ∉ E'.carrier
      intro h
      exact hx ⟨w 0, hw, h⟩
    · left
      exact hEp _ hw

theorem starFn_mem {p p' : S.Fn 1} (hp : p ∈ fnKOfin S) (hp' : p' ∈ fnKOfin S) :
    starFn S p p' ∈ fnKOfin S :=
  (fnKOfin S).smul_mem _ (conv_mem_fnKOfin hp hp')

end FourierSection3
