import FourierSection3.T35Unit
import FourierSection3.ConvAssocIfn

/-!
# Theorem 3.5: the convolution on `VF²` is commutative and associative

On `VF²` the convolution `Fn.conv` and the representative `convRep` of Proposition 3.16 integrate
the same function of `(x, a)`, with the two integration coordinates in the opposite order:
`convK(y, b, a, d) = F(b, y) G(a - b, d - y)` is `convIntegrand` composed with the swap of the first
two coordinates (`convK_eq_pull`). The swap preserves the integral of each slice
(`integral_pull_perm`), so `Fn.conv F G = ∫∫ convK` (`conv_eq_iter`) and
`p ⋆ p' = 𝐪² (p * p') = 𝐪 · convRep p p'` (`starFn_eq_convRep`). Hence `⋆` is commutative
(`starFn_comm`) and associative (`starFn_assoc`) on all of `fn(VF²)`, in particular on
`fn(K)[Ω]` before the quotient (`starK_comm`, `starK_assoc`).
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

/-- The swap of the first two of four coordinates. -/
abbrev swap4 : Equiv.Perm (Fin (convN 0 + 1)) := Equiv.swap 0 1

/-- The swap of two coordinates. -/
abbrev swap2 : Equiv.Perm (Fin (1+1)) := Equiv.swap 0 1

/-- **`convK = convIntegrand ∘ swap`**: `F(b, y) G(a - b, d - y)` is `F(x₀, x₁) G(a - x₀, d - x₁)`
at `(x₀, x₁) = (b, y)`. -/
theorem convK_eq_pull (F G : S.Fn 1) :
    convK S F G = (Fn.convIntegrand F G).pull (permPointMap S (swap4 : Fin (convN 0 + 1) → Fin (convN 0 + 1))) := by
  unfold convK Fn.convIntegrand
  rw [Fn.pull_mul]
  refine congrArg₂ (· * ·) (pull_pull_eq F _ _ _ (fun z => ?_)).symm (pull_pull_eq G _ _ _ (fun z => ?_)).symm
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

/-- **The swap moves inside the slice.** -/
theorem fixTail_pull_swap (K : S.Fn (1 + (1+1))) (t : Fin (1+1) → VFType (M := M)) :
    fixTail S (P := 1) (j := 1) (K.pull (permPointMap S (swap4 : Fin (convN 0 + 1) → Fin (convN 0 + 1)))) t =
      (fixTail S (P := 1) (j := 1) K t).pull (permPointMap (S.extendVF t) (swap2 : Fin (1+1) → Fin (1+1))) := by
  apply Fn.ext
  intro w
  let θ := permPointMap (S.extendVF t) (swap2 : Fin (1+1) → Fin (1+1))
  have hSt : S.Le ((S.extendVF t).extendVF w) := Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF w)
  have hSt' : S.Le ((S.extendVF t).extendVF (θ.toFun w)) :=
    Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF _)
  have P1 := appendPt_le hSt (appendArity 1 1) w t ((S.extendVF t).extendVF_contains w)
    (fun i => ((S.extendVF t).le_extendVF w).real (S.extendVF_contains t i))
  have P2 := appendPt_le hSt' (appendArity 1 1) (θ.toFun w) t ((S.extendVF t).extendVF_contains _)
    (fun i => ((S.extendVF t).le_extendVF _).real (S.extendVF_contains t i))
  have hpt : (permPointMap S (swap4 : Fin (convN 0 + 1) → Fin (convN 0 + 1))).toFun
      (appendPt (appendArity 1 1) w t) = appendPt (appendArity 1 1) (θ.toFun w) t := by
    funext i
    fin_cases i <;> rfl
  have h1 := fixTail_value (P := 1) (j := 1)
    (K.pull (permPointMap S (swap4 : Fin (convN 0 + 1) → Fin (convN 0 + 1)))) t w P1
  have h2 := Fn.value_pull θ (fixTail S (P := 1) (j := 1) K t) w
  have h3 := fixTail_value (P := 1) (j := 1) K t (θ.toFun w) P2
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine (congrArg (krcExt P1) (Fn.value_pull _ K _)).trans ((krcExt_comp _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (krcExt (θ.le w)) h3).symm
  refine Eq.trans ?_ (krcExt_comp P2 (θ.le w) _).symm
  exact krcExt_value_congr S K hpt _ _

/-- **`F * G = ∫∫ convK`** on `VF²`. -/
theorem conv_eq_iter (F G : S.Fn 1) :
    Fn.conv F G = Fn.headIntegralIter (p := 1) 2 (convK S F G) := by
  apply Fn.ext
  intro t
  calc (Fn.conv F G).value t = (fixTail S (P := 1) (j := 1) (Fn.convIntegrand F G) t).integral :=
        conv_value_fixTail F G t
    _ = ((fixTail S (P := 1) (j := 1) (Fn.convIntegrand F G) t).pull
          (permPointMap (S.extendVF t) (swap2 : Fin (1+1) → Fin (1+1)))).integral :=
        (integral_pull_perm _ swap2 _).symm
    _ = (fixTail S (P := 1) (j := 1) ((Fn.convIntegrand F G).pull
          (permPointMap S (swap4 : Fin (convN 0 + 1) → Fin (convN 0 + 1)))) t).integral :=
        congrArg Fn.integral (fixTail_pull_swap _ t).symm
    _ = (fixTail S (P := 1) (j := 1) (convK S F G) t).integral :=
        congrArg (fun K => (fixTail S (P := 1) (j := 1) K t).integral) (convK_eq_pull F G).symm
    _ = _ := (headIntegralIter_value (P := 1) 1 (convK S F G) t).symm

/-- **`p ⋆ p' = 𝐪 · convRep p p'`.** -/
theorem starFn_eq_convRep (p p' : S.Fn 1) : starFn S p p' = S.q • convRep S p p' := by
  unfold starFn convRep
  rw [conv_eq_iter, smul_smul]

/-- **The normalized convolution on `VF²` is commutative.** -/
theorem starFn_comm (p p' : S.Fn 1) : starFn S p p' = starFn S p' p := by
  rw [starFn_eq_convRep, starFn_eq_convRep, convRep_comm]

/-- **The normalized convolution on `VF²` is associative.** -/
theorem starFn_assoc (p p' p'' : S.Fn 1) :
    starFn S (starFn S p p') p'' = starFn S p (starFn S p' p'') := by
  rw [starFn_eq_convRep, starFn_eq_convRep, starFn_eq_convRep, starFn_eq_convRep,
    convRep_smul_left, convRep_smul_right, convRep_assoc]

theorem starFn_add_left (p p' p'' : S.Fn 1) :
    starFn S (p + p') p'' = starFn S p p'' + starFn S p' p'' := by
  unfold starFn; rw [Fn.conv_add_left, smul_add]

theorem starFn_add_right (p p' p'' : S.Fn 1) :
    starFn S p (p' + p'') = starFn S p p' + starFn S p p'' := by
  unfold starFn; rw [Fn.conv_add_right, smul_add]

theorem starFn_smul_left (c : S.KRC) (p p' : S.Fn 1) : starFn S (c • p) p' = c • starFn S p p' := by
  rw [starFn_eq_convRep, starFn_eq_convRep, convRep_smul_left, smul_comm]

theorem starFn_smul_right (c : S.KRC) (p p' : S.Fn 1) : starFn S p (c • p') = c • starFn S p p' := by
  rw [starFn_comm, starFn_smul_left, starFn_comm]

/-! ### On `fn(K)[Ω]`, before the quotient -/

/-- **`⋆` is commutative on `fn(K)[Ω]`.** -/
theorem starK_comm (p p' : fnKOfin S) : starK S p p' = starK S p' p :=
  Subtype.ext (starFn_comm (p : S.Fn 1) p')

/-- **`⋆` is associative on `fn(K)[Ω]`.** -/
theorem starK_assoc (p p' p'' : fnKOfin S) : starK S (starK S p p') p'' = starK S p (starK S p' p'') :=
  Subtype.ext (starFn_assoc (p : S.Fn 1) p' p'')

theorem starK_add_left (p p' p'' : fnKOfin S) : starK S (p + p') p'' = starK S p p'' + starK S p' p'' :=
  Subtype.ext (starFn_add_left (p : S.Fn 1) p' p'')

theorem starK_add_right (p p' p'' : fnKOfin S) : starK S p (p' + p'') = starK S p p' + starK S p p'' :=
  Subtype.ext (starFn_add_right (p : S.Fn 1) p' p'')

theorem starK_smul_left (c : S.KRC) (p p' : fnKOfin S) : starK S (c • p) p' = c • starK S p p' :=
  Subtype.ext (starFn_smul_left c (p : S.Fn 1) p')

theorem starK_smul_right (c : S.KRC) (p p' : fnKOfin S) : starK S p (c • p') = c • starK S p p' :=
  Subtype.ext (starFn_smul_right c (p : S.Fn 1) p')

/-- **`𝒜 = ker ρ` is an ideal of `fn(K)[Ω]`**: `ρ` is multiplicative. -/
theorem starK_mem_ker_rho {p : fnKOfin S} (hp : p ∈ LinearMap.ker (rho S)) (p' : fnKOfin S) :
    starK S p p' ∈ LinearMap.ker (rho S) := by
  rw [LinearMap.mem_ker] at hp ⊢
  exact (rho_starK p p').trans ((congrArg (fun x => mulBil S x (rho S p')) hp).trans
    (LinearMap.map_zero₂ _ _))

/-- **`fn¹(K)[Ω] + 𝒜` is an ideal of `fn(K)[Ω]`**: it is the kernel of the multiplicative map
`σ ∘ ρ`. -/
theorem starK_mem_ideal {p : fnKOfin S} (hp : p ∈ fn1 S ⊔ LinearMap.ker (rho S)) (p' : fnKOfin S) :
    starK S p p' ∈ fn1 S ⊔ LinearMap.ker (rho S) := by
  rw [← rhoKCC_ker, LinearMap.mem_ker] at hp ⊢
  exact (rhoKCC_starK p p').trans ((congrArg (· * rhoKCC S p') hp).trans (zero_mul _))

end FourierSection3
