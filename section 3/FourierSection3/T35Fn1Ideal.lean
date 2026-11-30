import FourierSection3.T35UnitLaw

/-!
# `fn¹(K)[Ω]` is an ideal of `fn(K)[Ω]`

A function of `fn(K)[Ω]` is `K`-constant exactly when it is `𝒪`-invariant in its last coordinate
`s` (`lastInv_of_kconst`, `kconst_of_lastInv`; it vanishes unless `s ∈ 𝒪`). The convolution
inherits invariance in the last coordinate from its second factor (`conv_lastInv`), and `⋆` is
commutative (`starFn_comm`), so `p ⋆ p'` is `K`-constant when `p` is (`starK_mem_fn1`): **`fn¹(K)[Ω]`
is an ideal of `fn(K)[Ω]`**, as stated in the paper before Theorem 3.5.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-- **`𝒪`-invariance in `s` gives `K`-constancy.** -/
theorem kconst_of_lastInv {p : S.Fn 1} (hp : LastInv S OOset p) : KConst S p := by
  intro x x' h0 hx hx' T h h'
  let e := x 1 - x' 1
  have he : e ∈ OOset := OOset_sub hx hx'
  have hin : ∀ i : Fin 1, x' i.castSucc = x i.castSucc := fun i => by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; exact h0
  have hlast : x' (Fin.last 1) = x (Fin.last 1) - e := by
    show x' 1 = x 1 - (x 1 - x' 1)
    rw [sub_sub_cancel]
  have g : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem x e)
  have g' : (S.extendVF x').Le (S.extendVF (Fin.snoc x e)) := S.le_extendVF_of_mem _ _ (fun i => by
    fin_cases i
    · show (x' 0).val ∈ _
      rw [h0]; exact snoc_left_mem x e 0
    · show (x' 1).val ∈ _
      have e1 : x' 1 = x 1 - e := hlast
      rw [e1]; exact sub_mem_base _ (snoc_left_mem x e 1) (snoc_right_mem x e))
  have hST : S.Le T := Le.trans' (S.le_extendVF x) h
  have heT : e.val ∈ T.base.real :=
    sub_mem_base _ (h.real (S.extendVF_contains x 1)) (h'.real (S.extendVF_contains x' 1))
  have k : (S.extendVF (Fin.snoc x e)).Le T :=
    le_extendVF_of_le hST _ (snoc_mem x e (fun i => h.real (S.extendVF_contains x i)) heT)
  have key := congrArg (krcExt k) (hp x x' e he hin hlast g g')
  exact (krcExt_comp g k _).symm.trans (key.trans (krcExt_comp g' k _))

/-- **`fn¹(K)[Ω]` is an ideal of `fn(K)[Ω]`**: `p ⋆ p'` is `K`-constant when `p` is. -/
theorem starK_mem_fn1 {p : fnKOfin S} (hp : p ∈ fn1 S) (p' : fnKOfin S) : starK S p p' ∈ fn1 S := by
  show KConst S (starFn S p p')
  rw [starFn_comm]
  apply kconst_of_lastInv
  have hL : LastInv S OOset (p : S.Fn 1) := lastInv_of_kconst p.2.1.1 hp
  exact (conv_lastInv (p' : S.Fn 1) _ hL).smul _

theorem starK_mem_fn1_right (p : fnKOfin S) {p' : fnKOfin S} (hp' : p' ∈ fn1 S) : starK S p p' ∈ fn1 S := by
  rw [starK_comm]
  exact starK_mem_fn1 hp' p

end FourierSection3
