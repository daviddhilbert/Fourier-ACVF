import FourierSection4.Terms

/-!
# Translations of the integrated block

For `K` on `VF^{j+1} × VF^{P+1}` (the first block is integrated by `headIntegralIter (j+1)`), the
value of the head integral at `t` is `∫ K(·, t)` over `S⟨t⟩` (`headIntegralIter_value`). A
translation `z ↦ z - c` of the integrated block by a vector `c` definable over `S⟨t⟩` does not change
this integral (translation invariance, `integral_pull_aff`). The amount `c` may depend on `t`:

* `headIntegralIter_value_shift`: the common core, for two tails `t`, `t'` compared over a setting
  `U` containing both;
* `headIntegralIter_eq_of_shift`: if `K'(z, t) = K(z - c(t), t)` then the head integrals agree;
* `LastInv.headIntegralIter_of_shift`: if for every shift `t' = t - e ε_last` (`e ∈ W`) there is a
  `c` definable over `S⟨t, e⟩` with `K(z, t) = K(z - c, t')`, the head integral is `W`-invariant in
  its last coordinate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-- `z - c`, coordinatewise. -/
def subVec {k : ℕ} (z c : Fin k → VFType (M := M)) : Fin k → VFType (M := M) := fun i => z i - c i

/-- **The common core.** Two slices `K(·, t)` and `K'(·, t')` read over a setting `U` containing
`t` and `t'`, related by the translation `z ↦ z - c` with `c` definable over `U`, have the same
integral. -/
theorem headIntegralIter_value_shift {P j : ℕ} (K K' : S.Fn (P + (j+1))) (t t' : Fin (P+1) → VFType (M := M))
    {U : Setting M} (hU : (S.extendVF t).Le U) (hU' : (S.extendVF t').Le U)
    (c : Fin (j+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ U.base.real)
    (hK : ∀ (z : Fin (j+1) → VFType (M := M))
      (h : (S.extendVF (appendPt (appendArity P j) z t)).Le (U.extendVF z))
      (h' : (S.extendVF (appendPt (appendArity P j) (subVec z c) t')).Le (U.extendVF z)),
      krcExt h (K.value (appendPt (appendArity P j) z t)) =
        krcExt h' (K'.value (appendPt (appendArity P j) (subVec z c) t'))) :
    krcExt hU ((Fn.headIntegralIter (j+1) K).value t) = krcExt hU' ((Fn.headIntegralIter (j+1) K').value t') := by
  let τ := affVFPointMap U false c hc
  have hfib : baseChangeFn hU (fixTail S K t) = (baseChangeFn hU' (fixTail S K' t')).pull τ := by
    apply Fn.ext
    intro z
    have hzU : ∀ i, (z i).val ∈ (U.extendVF z).base.real := U.extendVF_contains z
    have hUz : U.Le (U.extendVF z) := U.le_extendVF z
    have htU : ∀ i, (t i).val ∈ (U.extendVF z).base.real :=
      fun i => hUz.real (hU.real (S.extendVF_contains t i))
    have htU' : ∀ i, (t' i).val ∈ (U.extendVF z).base.real :=
      fun i => hUz.real (hU'.real (S.extendVF_contains t' i))
    have hsz : ∀ i, (subVec z c i).val ∈ (U.extendVF z).base.real :=
      fun i => sub_mem_base _ (hzU i) (hUz.real (hc i))
    have P1 : (S.extendVF (appendPt (appendArity P j) z t)).Le (U.extendVF z) :=
      appendPt_le (FourierSection3.Le.trans' (S.le_extendVF t) (FourierSection3.Le.trans' hU hUz)) _ z t hzU htU
    have P2 : (S.extendVF (appendPt (appendArity P j) (subVec z c) t')).Le (U.extendVF z) :=
      appendPt_le (FourierSection3.Le.trans' (S.le_extendVF t') (FourierSection3.Le.trans' hU' hUz)) _ _ t' hsz htU'
    have Q1 : (S.extendVF (appendPt (appendArity P j) z t)).Le ((S.extendVF t).extendVF z) :=
      appendPt_le (FourierSection3.Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF z)) _ z t
        ((S.extendVF t).extendVF_contains z)
        (fun i => ((S.extendVF t).le_extendVF z).real (S.extendVF_contains t i))
    have Q2 : (S.extendVF (appendPt (appendArity P j) (τ.toFun z) t')).Le
        ((S.extendVF t').extendVF (τ.toFun z)) :=
      appendPt_le (FourierSection3.Le.trans' (S.le_extendVF t') ((S.extendVF t').le_extendVF _)) _ _ t'
        ((S.extendVF t').extendVF_contains _)
        (fun i => ((S.extendVF t').le_extendVF _).real (S.extendVF_contains t' i))
    have hτz : τ.toFun z = subVec z c := rfl
    calc (baseChangeFn hU (fixTail S K t)).value z
        = krcExt (extendVF_mono hU z) ((fixTail S K t).value z) := value_baseChangeFn _ _ z
      _ = krcExt (extendVF_mono hU z) (krcExt Q1 (K.value (appendPt (appendArity P j) z t))) :=
          congrArg _ (fixTail_value K t z Q1)
      _ = krcExt P1 (K.value (appendPt (appendArity P j) z t)) := krcExt_comp _ _ _
      _ = krcExt P2 (K'.value (appendPt (appendArity P j) (subVec z c) t')) := hK z P1 P2
      _ = krcExt (FourierSection3.Le.trans' Q2 (FourierSection3.Le.trans' (extendVF_mono hU' (τ.toFun z)) (τ.le z)))
            (K'.value (appendPt (appendArity P j) (τ.toFun z) t')) := rfl
      _ = krcExt (τ.le z) (krcExt (extendVF_mono hU' (τ.toFun z))
            (krcExt Q2 (K'.value (appendPt (appendArity P j) (τ.toFun z) t')))) := by
          rw [krcExt_comp, krcExt_comp]
      _ = krcExt (τ.le z) (krcExt (extendVF_mono hU' (τ.toFun z)) ((fixTail S K' t').value (τ.toFun z))) :=
          congrArg _ (congrArg _ (fixTail_value K' t' _ Q2).symm)
      _ = krcExt (τ.le z) ((baseChangeFn hU' (fixTail S K' t')).value (τ.toFun z)) :=
          congrArg _ (value_baseChangeFn _ _ _).symm
      _ = ((baseChangeFn hU' (fixTail S K' t')).pull τ).value z := (Fn.value_pull τ _ z).symm
  calc krcExt hU ((Fn.headIntegralIter (j+1) K).value t) = krcExt hU ((fixTail S K t).integral) :=
        congrArg _ (headIntegralIter_value j K t)
    _ = (baseChangeFn hU (fixTail S K t)).integral := (integral_baseChangeFn hU _).symm
    _ = ((baseChangeFn hU' (fixTail S K' t')).pull τ).integral := congrArg _ hfib
    _ = (baseChangeFn hU' (fixTail S K' t')).integral := integral_pull_aff _ false c hc _
    _ = krcExt hU' ((fixTail S K' t').integral) := integral_baseChangeFn hU' _
    _ = krcExt hU' ((Fn.headIntegralIter (j+1) K').value t') := congrArg _ (headIntegralIter_value j K' t').symm

/-- **Head integrals are invariant under a translation of the integrated block** by an amount
definable from the remaining coordinates. -/
theorem headIntegralIter_eq_of_shift {P j : ℕ} (K K' : S.Fn (P + (j+1)))
    (c : (Fin (P+1) → VFType (M := M)) → Fin (j+1) → VFType (M := M))
    (hc : ∀ t i, (c t i).val ∈ (S.extendVF t).base.real)
    (hK : ∀ (t : Fin (P+1) → VFType (M := M)) (z : Fin (j+1) → VFType (M := M))
      (h : (S.extendVF (appendPt (appendArity P j) z t)).Le ((S.extendVF t).extendVF z))
      (h' : (S.extendVF (appendPt (appendArity P j) (subVec z (c t)) t)).Le ((S.extendVF t).extendVF z)),
      krcExt h (K.value (appendPt (appendArity P j) z t)) =
        krcExt h' (K'.value (appendPt (appendArity P j) (subVec z (c t)) t))) :
    Fn.headIntegralIter (j+1) K = Fn.headIntegralIter (j+1) K' := by
  apply Fn.ext
  intro t
  have e := headIntegralIter_value_shift K K' t t (FourierSection3.Le.refl' _) (FourierSection3.Le.refl' _) (c t) (hc t) (hK t)
  rwa [krcExt_refl, krcExt_refl] at e

/-- **Head integrals are invariant in the last coordinate** when a shift of the last coordinate is
compensated by a translation of the integrated block (by an amount definable over `S⟨t, e⟩`). -/
theorem LastInv.headIntegralIter_of_shift {W : Set (VFType (M := M))} {P j : ℕ} (K : S.Fn (P + (j+1)))
    (hK : ∀ (t t' : Fin (P+1) → VFType (M := M)) (e : VFType (M := M)), e ∈ W →
      (∀ i : Fin P, t' i.castSucc = t i.castSucc) → t' (Fin.last P) = t (Fin.last P) - e →
      ∃ c : Fin (j+1) → VFType (M := M), (∀ i, (c i).val ∈ (S.extendVF (Fin.snoc t e)).base.real) ∧
        ∀ (z : Fin (j+1) → VFType (M := M))
          (h : (S.extendVF (appendPt (appendArity P j) z t)).Le ((S.extendVF (Fin.snoc t e)).extendVF z))
          (h' : (S.extendVF (appendPt (appendArity P j) (subVec z c) t')).Le
            ((S.extendVF (Fin.snoc t e)).extendVF z)),
          krcExt h (K.value (appendPt (appendArity P j) z t)) =
            krcExt h' (K.value (appendPt (appendArity P j) (subVec z c) t'))) :
    LastInv S W (Fn.headIntegralIter (j+1) K) := by
  intro t t' e he h1 h2 h h'
  obtain ⟨c, hc, hKc⟩ := hK t t' e he h1 h2
  exact headIntegralIter_value_shift K K t t' h h' c hc hKc

/-- **Pull-backs along maps that fix the integrated block commute with head integrals.** -/
theorem headIntegralIter_pull {P Q j : ℕ} (K : S.Fn (P + (j+1))) (θ : S.VFPointMap Q P)
    (θ' : S.VFPointMap (Q + (j+1)) (P + (j+1)))
    (hθ : ∀ (z : Fin (j+1) → VFType (M := M)) (t : Fin (Q+1) → VFType (M := M)),
      θ'.toFun (appendPt (appendArity Q j) z t) = appendPt (appendArity P j) z (θ.toFun t)) :
    (Fn.headIntegralIter (j+1) K).pull θ = Fn.headIntegralIter (j+1) (K.pull θ') := by
  apply Fn.ext
  intro t
  have hfib : fixTail S (K.pull θ') t = baseChangeFn (θ.le t) (fixTail S K (θ.toFun t)) := by
    apply Fn.ext
    intro z
    have Q1 : (S.extendVF (appendPt (appendArity Q j) z t)).Le ((S.extendVF t).extendVF z) :=
      appendPt_le (FourierSection3.Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF z)) _ z t
        ((S.extendVF t).extendVF_contains z)
        (fun i => ((S.extendVF t).le_extendVF z).real (S.extendVF_contains t i))
    have Q2 : (S.extendVF (appendPt (appendArity P j) z (θ.toFun t))).Le
        ((S.extendVF (θ.toFun t)).extendVF z) :=
      appendPt_le (FourierSection3.Le.trans' (S.le_extendVF _) ((S.extendVF _).le_extendVF z)) _ z _
        ((S.extendVF _).extendVF_contains z)
        (fun i => ((S.extendVF _).le_extendVF z).real (S.extendVF_contains _ i))
    calc (fixTail S (K.pull θ') t).value z
        = krcExt Q1 ((K.pull θ').value (appendPt (appendArity Q j) z t)) := fixTail_value _ t z Q1
      _ = krcExt Q1 (krcExt (θ'.le _) (K.value (θ'.toFun (appendPt (appendArity Q j) z t)))) :=
          congrArg _ (Fn.value_pull _ _ _)
      _ = krcExt (FourierSection3.Le.trans' Q2 (extendVF_mono (θ.le t) z))
            (K.value (appendPt (appendArity P j) z (θ.toFun t))) :=
          (krcExt_comp _ _ _).trans (krcExt_value_congr S K (hθ z t) _ _)
      _ = krcExt (extendVF_mono (θ.le t) z) (krcExt Q2 (K.value (appendPt (appendArity P j) z (θ.toFun t)))) :=
          (krcExt_comp _ _ _).symm
      _ = krcExt (extendVF_mono (θ.le t) z) ((fixTail S K (θ.toFun t)).value z) :=
          congrArg _ (fixTail_value K _ z Q2).symm
      _ = _ := (value_baseChangeFn _ _ z).symm
  calc ((Fn.headIntegralIter (j+1) K).pull θ).value t
      = krcExt (θ.le t) ((Fn.headIntegralIter (j+1) K).value (θ.toFun t)) := Fn.value_pull _ _ t
    _ = krcExt (θ.le t) ((fixTail S K (θ.toFun t)).integral) := congrArg _ (headIntegralIter_value j K _)
    _ = (baseChangeFn (θ.le t) (fixTail S K (θ.toFun t))).integral := (integral_baseChangeFn _ _).symm
    _ = (fixTail S (K.pull θ') t).integral := congrArg _ hfib.symm
    _ = _ := (headIntegralIter_value j _ t).symm

/-- **The head integral is invariant under `y ↦ c(t) - y` or `y ↦ y - c(t)` of the head
coordinate**, `c(t)` definable over `S⟨t⟩`. -/
theorem headIntegral_eq_of_aff {k : ℕ} (K K' : S.Fn (k+1)) (r : Bool)
    (c : (Fin (k+1) → VFType (M := M)) → VFType (M := M)) (hc : ∀ t, (c t).val ∈ (S.extendVF t).base.real)
    (hK : ∀ (t : Fin (k+1) → VFType (M := M)) (y : VFType (M := M))
      (h' : (S.extendVF (Fin.cons (affScalar r (c t) y) t : Fin (k+1+1) → VFType (M := M))).Le
        (S.extendVF (Fin.cons y t : Fin (k+1+1) → VFType (M := M)))),
      K.value (Fin.cons y t) = krcExt h' (K'.value (Fin.cons (affScalar r (c t) y) t))) :
    Fn.headIntegral K = Fn.headIntegral K' := by
  apply Fn.ext
  intro t
  let τ := affVFPointMap (S.extendVF t) r (fun _ : Fin 1 => c t) (fun _ => hc t)
  have hfib : K.fibre t = (K'.fibre t).pull τ := by
    apply Fn.ext
    intro y
    have E := le_of_eq' (S.extendVF_cons t y).symm
    have E' := le_of_eq' (S.extendVF_cons t (τ.toFun y)).symm
    have hmem : ∀ i, ((Fin.cons (affScalar r (c t) (y 0)) t : Fin (k+1+1) → VFType (M := M)) i).val ∈
        (S.extendVF (Fin.cons (y 0) t : Fin (k+1+1) → VFType (M := M))).base.real := by
      have hT : (S.extendVF t).Le (S.extendVF (Fin.cons (y 0) t : Fin (k+1+1) → VFType (M := M))) :=
        S.le_extendVF_of_mem _ _ (fun i => by
          have := S.extendVF_contains (Fin.cons (y 0) t : Fin (k+1+1) → VFType (M := M)) i.succ
          rwa [Fin.cons_succ] at this)
      have hy := S.extendVF_contains (Fin.cons (y 0) t : Fin (k+1+1) → VFType (M := M)) 0
      rw [Fin.cons_zero] at hy
      refine cons_mem _ t (affScalar_mem r (hT.real (hc t)) hy) (fun i => ?_)
      have := S.extendVF_contains (Fin.cons (y 0) t : Fin (k+1+1) → VFType (M := M)) i.succ
      rwa [Fin.cons_succ] at this
    have h' := S.le_extendVF_of_mem _ _ hmem
    calc (K.fibre t).value y = krcExt E (K.value (Fin.cons (y 0) t)) := fibre_value_eq_krcExt K t y
      _ = krcExt E (krcExt h' (K'.value (Fin.cons (affScalar r (c t) (y 0)) t))) := congrArg _ (hK t (y 0) h')
      _ = krcExt (FourierSection3.Le.trans' E' (τ.le y)) (K'.value (Fin.cons ((τ.toFun y) 0) t)) :=
          krcExt_comp _ _ _
      _ = krcExt (τ.le y) (krcExt E' (K'.value (Fin.cons ((τ.toFun y) 0) t))) := (krcExt_comp _ _ _).symm
      _ = krcExt (τ.le y) ((K'.fibre t).value (τ.toFun y)) := congrArg _ (fibre_value_eq_krcExt K' t _).symm
      _ = ((K'.fibre t).pull τ).value y := (Fn.value_pull τ _ y).symm
  calc (Fn.headIntegral K).value t = (K.fibre t).integral := Fn.value_headIntegral K t
    _ = ((K'.fibre t).pull τ).integral := congrArg _ hfib
    _ = (K'.fibre t).integral := integral_pull_aff _ r _ _ _
    _ = (Fn.headIntegral K').value t := (Fn.value_headIntegral K' t).symm

/-- **`leb` pulled back along a map of the remaining coordinates is a head integral.** -/
theorem lebIter_pull {Q j : ℕ} (F : S.Fn (j+1)) (θ : S.VFPointMap Q 0)
    (θ' : S.VFPointMap (Q + (j+1)) (j+1))
    (hθ : ∀ (z : Fin (j+1) → VFType (M := M)) (t : Fin (Q+1) → VFType (M := M)),
      θ'.toFun (appendPt (appendArity Q j) z t) = Fin.snoc z (θ.toFun t 0)) :
    (lebIter (j+1) F).pull θ = Fn.headIntegralIter (j+1) (F.pull θ') := by
  apply Fn.ext
  intro t
  have hfib : fixTail S (F.pull θ') t = baseChangeFn (θ.le t) (fixLast S F (θ.toFun t)) := by
    apply Fn.ext
    intro z
    have Q1 : (S.extendVF (appendPt (appendArity Q j) z t)).Le ((S.extendVF t).extendVF z) :=
      appendPt_le (FourierSection3.Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF z)) _ z t
        ((S.extendVF t).extendVF_contains z)
        (fun i => ((S.extendVF t).le_extendVF z).real (S.extendVF_contains t i))
    have Q2 : (S.extendVF (@Fin.snoc (j+1) (fun _ => VFType (M := M)) z (θ.toFun t 0))).Le
        ((S.extendVF (θ.toFun t)).extendVF z) :=
      snoc_le (FourierSection3.Le.trans' (S.le_extendVF _) ((S.extendVF _).le_extendVF z)) z _
        ((S.extendVF _).extendVF_contains z)
        (((S.extendVF _).le_extendVF z).real (S.extendVF_contains (θ.toFun t) 0))
    calc (fixTail S (F.pull θ') t).value z
        = krcExt Q1 ((F.pull θ').value (appendPt (appendArity Q j) z t)) := fixTail_value _ t z Q1
      _ = krcExt Q1 (krcExt (θ'.le _) (F.value (θ'.toFun (appendPt (appendArity Q j) z t)))) :=
          congrArg _ (Fn.value_pull _ _ _)
      _ = krcExt (FourierSection3.Le.trans' Q2 (extendVF_mono (θ.le t) z))
            (F.value (@Fin.snoc (j+1) (fun _ => VFType (M := M)) z (θ.toFun t 0))) :=
          (krcExt_comp _ _ _).trans (krcExt_value_congr S F (hθ z t) _ _)
      _ = krcExt (extendVF_mono (θ.le t) z)
            (krcExt Q2 (F.value (@Fin.snoc (j+1) (fun _ => VFType (M := M)) z (θ.toFun t 0)))) :=
          (krcExt_comp _ _ _).symm
      _ = krcExt (extendVF_mono (θ.le t) z) ((fixLast S F (θ.toFun t)).value z) :=
          congrArg _ (fixLast_value F _ z Q2).symm
      _ = _ := (value_baseChangeFn _ _ z).symm
  calc ((lebIter (j+1) F).pull θ).value t
      = krcExt (θ.le t) ((lebIter (j+1) F).value (θ.toFun t)) := Fn.value_pull _ _ t
    _ = krcExt (θ.le t) ((fixLast S F (θ.toFun t)).integral) := congrArg _ (lebIter_value_eq j F _)
    _ = (baseChangeFn (θ.le t) (fixLast S F (θ.toFun t))).integral := (integral_baseChangeFn _ _).symm
    _ = (fixTail S (F.pull θ') t).integral := congrArg _ hfib.symm
    _ = _ := (headIntegralIter_value j _ t).symm

/-- **The value of a function transported along an equality of arities.** -/
theorem castFn_value {a b : ℕ} (h : a = b) (F : S.Fn a) (z : Fin (b+1) → VFType (M := M))
    (hle : (S.extendVF (fun i : Fin (a+1) => z (Fin.cast (by omega) i))).Le (S.extendVF z)) :
    (castFn h F).value z = krcExt hle (F.value (fun i : Fin (a+1) => z (Fin.cast (by omega) i))) := by
  subst h
  exact (krcExt_refl (S.extendVF z) hle _).symm

/-- Pulling back twice is pulling back along the composite. -/
theorem pull_pull_eq' {k m n : ℕ} (f : S.Fn n) (θ : S.VFPointMap m n)
    (ψ : S.VFPointMap k m) (η : S.VFPointMap k n) (h : ∀ z, θ.toFun (ψ.toFun z) = η.toFun z) :
    (f.pull θ).pull ψ = f.pull η :=
  Fn.ext fun z => (Fn.value_pull ψ _ z).trans ((congrArg _ (Fn.value_pull θ f _)).trans
    ((krcExt_comp _ _ _).trans ((krcExt_value_congr S f (h z) _ _).trans (Fn.value_pull η f z).symm)))

end FourierSection4
