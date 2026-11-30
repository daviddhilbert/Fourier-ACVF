import FourierSection3.IfnCoV

/-!
# `ifn(VF^{m+1})` is a `KCC`-module

The action of `c ∈ fn^b(Ω)` on a representative `F` is `(c ⋆ F)(x, d) = 𝐪 ∫_y c(y) F(x, d - y)`
(`actRep`). For fixed `x`, the slice `d ↦ F(x, d)` is a function on `VF` over `S⟨x⟩` (`sliceLast`),
two functions with the same slices are equal (`ext_sliceLast`), and the slice of `c ⋆ F` is the
normalized convolution of `c` with the slice of `F` (`sliceLast_actRep`). The unit law and the
associativity of the action therefore follow from those of the convolution on `VF` over `S⟨x⟩`
(`actRep_one`, `actRep_mul`), so `ifn(VF^{m+1})` is a `KCC`-module (`Ifn.module`) and the integral
is a homomorphism of `KCC`-modules (`integralIfnKCC`), as Proposition 3.9 states. The same holds for
`ifn(A)` (`ifnAKCC`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {m : ℕ}

/-! ### Slices in the last coordinate -/

/-- The terms of `d ↦ (x, d)`. -/
def snocTm (x : Fin (m+1) → VFType (M := M)) : Fin (m+1+1) → VTm M (0+1) :=
  Fin.snoc (fun i => VTm.const (x i)) (VTm.proj 0)

variable (T : Setting M) in
/-- **`d ↦ (x, d)`** for `x` definable over the base. -/
def snocPM (x : Fin (m+1) → VFType (M := M)) (hx : ∀ i, (x i).val ∈ T.base.real) : T.VFPointMap 0 (m+1) :=
  tmPointMap T (snocTm x) (fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [snocTm, Fin.snoc_last]; exact trivial
    · simp only [snocTm, Fin.snoc_castSucc]; exact hx j)

theorem snocPM_apply {T : Setting M} (x : Fin (m+1) → VFType (M := M)) (hx : ∀ i, (x i).val ∈ T.base.real)
    (e : Fin (0+1) → VFType (M := M)) : (snocPM T x hx).toFun e = Fin.snoc x (e 0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · show (snocTm x (Fin.last (m+1))).eval e = _
    rw [snocTm, Fin.snoc_last, Fin.snoc_last]; rfl
  · show (snocTm x (Fin.castSucc j)).eval e = _
    rw [snocTm, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

variable {S : Setting M}

variable (S) in
/-- **The slice `d ↦ F(x, d)`**, a function on `VF` over `S⟨x⟩`. -/
def sliceLast (F : S.Fn (m+1)) (x : Fin (m+1) → VFType (M := M)) : (S.extendVF x).Fn 0 :=
  (baseChangeFn (S.le_extendVF x) F).pull (snocPM (S.extendVF x) x (S.extendVF_contains x))

theorem sliceLast_value (F : S.Fn (m+1)) (x : Fin (m+1) → VFType (M := M)) (e : Fin (0+1) → VFType (M := M))
    (h : (S.extendVF (Fin.snoc x (e 0))).Le ((S.extendVF x).extendVF e)) :
    (sliceLast S F x).value e = krcExt h (F.value (Fin.snoc x (e 0))) :=
  (Fn.value_pull _ _ e).trans ((congrArg _ (value_baseChangeFn _ _ _)).trans ((krcExt_comp _ _ _).trans
    (krcExt_value_congr S F (snocPM_apply x _ e) _ _)))

/-- **Two functions with the same slices are equal.** -/
theorem ext_sliceLast {F G : S.Fn (m+1)} (h : ∀ x, sliceLast S F x = sliceLast S G x) : F = G := by
  apply Fn.ext
  intro z
  let x : Fin (m+1) → VFType (M := M) := fun i => z i.castSucc
  let e : Fin (0+1) → VFType (M := M) := fun _ => z (Fin.last (m+1))
  have hz : Fin.snoc x (e 0) = z := Fin.snoc_init_self z
  have hxz : (S.extendVF x).Le (S.extendVF z) := S.le_extendVF_of_mem _ _ (fun i => S.extendVF_contains z _)
  have h2 : ((S.extendVF x).extendVF e).Le (S.extendVF z) :=
    le_extendVF_of_le hxz e (fun _ => S.extendVF_contains z _)
  have hzU : ∀ i, (z i).val ∈ ((S.extendVF x).extendVF e).base.real := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (S.extendVF x).extendVF_contains e 0
    · exact ((S.extendVF x).le_extendVF e).real (S.extendVF_contains x j)
  have h1 : (S.extendVF z).Le ((S.extendVF x).extendVF e) :=
    le_extendVF_of_le (Le.trans' (S.le_extendVF x) ((S.extendVF x).le_extendVF e)) z hzU
  have h1' : (S.extendVF (Fin.snoc x (e 0))).Le ((S.extendVF x).extendVF e) := by rw [hz]; exact h1
  have hF := sliceLast_value F x e h1'
  have hG := sliceLast_value G x e h1'
  have key : krcExt h1 (F.value z) = krcExt h1 (G.value z) :=
    (krcExt_value_congr S F hz.symm _ _).trans (hF.symm.trans ((congrArg (fun f => f.value e) (h x)).trans
      (hG.trans (krcExt_value_congr S G hz _ _))))
  calc F.value z = krcExt (Le.trans' h1 h2) (F.value z) := (krcExt_refl _ _ _).symm
    _ = krcExt h2 (krcExt h1 (F.value z)) := (krcExt_comp h1 h2 _).symm
    _ = krcExt h2 (krcExt h1 (G.value z)) := congrArg _ key
    _ = krcExt (Le.trans' h1 h2) (G.value z) := krcExt_comp h1 h2 _
    _ = G.value z := krcExt_refl _ _ _

/-! ### The slice of `c ⋆ F` -/

theorem baseChangeFn_smul' {T : Setting M} (h : S.Le T) {n : ℕ} (r : S.KRC) (f : S.Fn n) :
    baseChangeFn h (r • f) = krcExt h r • baseChangeFn h f := by
  apply Fn.ext
  intro y
  calc (baseChangeFn h (r • f)).value y = krcExt (extendVF_mono h y) ((r • f).value y) := value_baseChangeFn _ _ _
    _ = krcExt (extendVF_mono h y) (S.toPoint y r * f.value y) := congrArg _ (Fn.value_smul _ _ _)
    _ = krcExt (extendVF_mono h y) (S.toPoint y r) * krcExt (extendVF_mono h y) (f.value y) := map_mul _ _ _
    _ = T.toPoint y (krcExt h r) * (baseChangeFn h f).value y :=
        congrArg₂ (· * ·) ((krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm) (value_baseChangeFn _ _ _).symm
    _ = (krcExt h r • baseChangeFn h f).value y := (Fn.value_smul _ _ _).symm

theorem baseChangeFn_mulOmegaFn {T : Setting M} (h : S.Le T) (c c' : S.Fn 0) :
    baseChangeFn h (mulOmegaFn S c c') = mulOmegaFn T (baseChangeFn h c) (baseChangeFn h c') := by
  unfold mulOmegaFn
  rw [baseChangeFn_smul', krcExt_q, conv_baseChangeFn]

theorem shiftPt_cons_snoc (y0 e0 : VFType (M := M)) (x : Fin (m+1) → VFType (M := M)) :
    shiftPt (Fin.cons y0 (Fin.snoc x e0 : Fin (m+1+1) → VFType (M := M)) : Fin (m+2+1) → VFType (M := M)) =
      Fin.snoc x (e0 - y0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [shiftPt, Fin.lastCases_last, Fin.snoc_last]
    rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last, Fin.cons_zero]
  · simp only [shiftPt, Fin.lastCases_castSucc, Fin.snoc_castSucc]
    rw [Fin.cons_succ, Fin.snoc_castSucc]

/-- **The slice of `c ⋆ F` at `x` is the normalized convolution of `c` with the slice of `F`.** -/
theorem sliceLast_actRep (c : S.Fn 0) (F : S.Fn (m+1)) (x : Fin (m+1) → VFType (M := M)) :
    sliceLast S (actRep S c F) x =
      mulOmegaFn (S.extendVF x) (baseChangeFn (S.le_extendVF x) c) (sliceLast S F x) := by
  apply Fn.ext
  intro e
  let T := S.extendVF x
  let z : Fin (m+1+1) → VFType (M := M) := Fin.snoc x (e 0)
  have hTe : S.Le (T.extendVF e) := Le.trans' (S.le_extendVF x) (T.le_extendVF e)
  have h1 : (S.extendVF z).Le (T.extendVF e) :=
    snoc_le hTe x (e 0) (fun i => (T.le_extendVF e).real (S.extendVF_contains x i)) (T.extendVF_contains e 0)
  -- the fibre at `z` of `actG c F`, base-changed, is the fibre at `e` of the convolution integrand
  have hfib : baseChangeFn h1 ((actG S c F).fibre z) =
      (Fn.convIntegrand (baseChangeFn (S.le_extendVF x) c) (sliceLast S F x)).fibre e := by
    apply Fn.ext
    intro y
    let w : Fin (m+2+1) → VFType (M := M) := Fin.cons (y 0) z
    let U := (T.extendVF e).extendVF y
    have hUe : S.Le U := Le.trans' hTe ((T.extendVF e).le_extendVF y)
    have hy : (y 0).val ∈ U.base.real := (T.extendVF e).extendVF_contains y 0
    have he : (e 0).val ∈ U.base.real := ((T.extendVF e).le_extendVF y).real (T.extendVF_contains e 0)
    have hxU : ∀ i, (x i).val ∈ U.base.real := fun i =>
      ((T.extendVF e).le_extendVF y).real ((T.le_extendVF e).real (S.extendVF_contains x i))
    have hey : (e 0 - y 0).val ∈ U.base.real := sub_mem_base _ he hy
    have hTU : T.Le U := Le.trans' (T.le_extendVF e) ((T.extendVF e).le_extendVF y)
    have P1 : (T.extendVF y).Le U := le_extendVF_of_le hTU y ((T.extendVF e).extendVF_contains y)
    have P2 : (T.extendVF (fun _ : Fin (0+1) => e 0 - y 0)).Le U :=
      le_extendVF_of_le hTU _ (fun _ => hey)
    have R := conv_fibre_value0 (baseChangeFn (S.le_extendVF x) c) (sliceLast S F x) e y P1 P2
    have Py : (S.extendVF y).Le U := le_extendVF_of_le hUe y ((T.extendVF e).extendVF_contains y)
    have Pz : (S.extendVF (Fin.snoc x (e 0 - y 0))).Le U := snoc_le hUe x (e 0 - y 0) hxU hey
    have Pz' : (S.extendVF (Fin.snoc x (e 0 - y 0))).Le (T.extendVF (fun _ : Fin (0+1) => e 0 - y 0)) :=
      snoc_le (Le.trans' (S.le_extendVF x) (T.le_extendVF _)) x (e 0 - y 0)
        (fun i => (T.le_extendVF _).real (S.extendVF_contains x i)) (T.extendVF_contains _ 0)
    have R1 : krcExt P1 ((baseChangeFn (S.le_extendVF x) c).value y) = krcExt Py (c.value y) :=
      (congrArg _ (value_baseChangeFn _ _ _)).trans (krcExt_comp _ _ _)
    have R2 : krcExt P2 ((sliceLast S F x).value (fun _ : Fin (0+1) => e 0 - y 0)) =
        krcExt Pz (F.value (Fin.snoc x (e 0 - y 0))) :=
      (congrArg _ (sliceLast_value F x _ Pz')).trans (krcExt_comp _ _ _)
    have E := le_of_eq' (S.extendVF_cons z y).symm
    have L1 := value_baseChangeFn h1 ((actG S c F).fibre z) y
    have L2 := fibre_value_eq_krcExt (actG S c F) z y
    have L3 := (Fn.value_mul (c.pull (headProj S m)) (F.pull (shiftPointMap S m)) w).trans
      (congrArg₂ (· * ·) (Fn.value_pull _ _ w) (Fn.value_pull _ _ w))
    have hhead : (headProj S m).toFun w = y := by
      funext i
      fin_cases i
      show w 0 = y 0
      exact Fin.cons_zero _ _
    have hshift : (shiftPointMap S m).toFun w = Fin.snoc x (e 0 - y 0) := shiftPt_cons_snoc (y 0) (e 0) x
    refine L1.trans ((congrArg _ L2).trans ((krcExt_comp _ _ _).trans ?_))
    refine (congrArg _ L3).trans ((map_mul _ _ _).trans (Eq.trans ?_ R.symm))
    refine congrArg₂ (· * ·) ?_ ?_
    · exact (krcExt_comp _ _ _).trans ((krcExt_value_congr S c hhead _ _).trans R1.symm)
    · exact (krcExt_comp _ _ _).trans ((krcExt_value_congr S F hshift _ _).trans R2.symm)
  have hq : krcExt h1 (S.toPoint z S.q) = (T.extendVF e).q := (krcExt_comp _ _ _).trans (krcExt_q _)
  calc (sliceLast S (actRep S c F) x).value e
      = krcExt h1 ((actRep S c F).value z) := sliceLast_value _ x e h1
    _ = krcExt h1 (S.toPoint z S.q * (Fn.headIntegral (actG S c F)).value z) := congrArg _ (Fn.value_smul _ _ _)
    _ = krcExt h1 (S.toPoint z S.q) * krcExt h1 (((actG S c F).fibre z).integral) :=
        (map_mul _ _ _).trans (congrArg _ (congrArg _ (Fn.value_headIntegral _ _)))
    _ = (T.extendVF e).q * (baseChangeFn h1 ((actG S c F).fibre z)).integral :=
        congrArg₂ (· * ·) hq (integral_baseChangeFn _ _).symm
    _ = (T.extendVF e).q *
          ((Fn.convIntegrand (baseChangeFn (S.le_extendVF x) c) (sliceLast S F x)).fibre e).integral :=
        congrArg _ (congrArg _ hfib)
    _ = T.toPoint e T.q * (Fn.conv (baseChangeFn (S.le_extendVF x) c) (sliceLast S F x)).value e :=
        congrArg₂ (· * ·) (krcExt_q _).symm (Fn.value_conv _ _ e).symm
    _ = _ := (Fn.value_smul _ _ _).symm

/-! ### The module axioms -/

theorem baseChangeFn_indicator_mm {T : Setting M} (h : S.Le T) :
    baseChangeFn h (indicator S (mmVF S)) = indicator T (mmVF T) := by
  apply Fn.ext
  intro y
  refine (value_baseChangeFn _ _ _).trans ((krcExt_indicator_value (mmVF S) y _).trans ?_)
  rw [indicator_mm_value]
  exact if_congr Iff.rfl rfl rfl

/-- The slice of an `𝔐`-invariant function is `𝔐`-invariant. -/
theorem sliceLast_invariant {F : S.Fn (m+1)} (hF : LastInv S MMset F) (x : Fin (m+1) → VFType (M := M)) :
    IsInvariant (S.extendVF x) MMset (sliceLast S F x) := by
  intro e e' ε hε _ hlast h h'
  let T := S.extendVF x
  let U := T.extendVF (Fin.snoc e ε)
  let z : Fin (m+1+1) → VFType (M := M) := Fin.snoc x (e 0)
  let z' : Fin (m+1+1) → VFType (M := M) := Fin.snoc x (e' 0)
  have he' : e' 0 = e 0 - ε := hlast
  have hSU : S.Le U := Le.trans' (S.le_extendVF x) (T.le_extendVF _)
  have hxU : ∀ i, (x i).val ∈ U.base.real := fun i => (T.le_extendVF _).real (S.extendVF_contains x i)
  have heU : (e 0).val ∈ U.base.real := snoc_left_mem e ε 0
  have hεU : ε.val ∈ U.base.real := snoc_right_mem e ε
  have he'U : (e' 0).val ∈ U.base.real := by rw [he']; exact sub_mem_base _ heU hεU
  have hin : ∀ i : Fin (m+1), z' i.castSucc = z i.castSucc := fun i => by
    show (Fin.snoc x (e' 0) : Fin (m+1+1) → VFType (M := M)) i.castSucc = (Fin.snoc x (e 0) : Fin (m+1+1) → VFType (M := M)) i.castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hzl : z' (Fin.last (m+1)) = z (Fin.last (m+1)) - ε := by
    show (Fin.snoc x (e' 0) : Fin (m+1+1) → VFType (M := M)) (Fin.last (m+1)) =
      (Fin.snoc x (e 0) : Fin (m+1+1) → VFType (M := M)) (Fin.last (m+1)) - ε
    rw [Fin.snoc_last, Fin.snoc_last, he']
  have g : (S.extendVF z).Le (S.extendVF (Fin.snoc z ε)) := S.le_extendVF_of_mem _ _ (snoc_left_mem z ε)
  have g' : (S.extendVF z').Le (S.extendVF (Fin.snoc z ε)) := by
    apply S.le_extendVF_of_mem
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hzl]; exact sub_mem_base _ (snoc_left_mem z ε _) (snoc_right_mem z ε)
    · rw [hin j]; exact snoc_left_mem z ε _
  have hzU : ∀ i, (z i).val ∈ U.base.real := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · show ((Fin.snoc x (e 0) : Fin (m+1+1) → VFType (M := M)) (Fin.last (m+1))).val ∈ _
      rw [Fin.snoc_last]; exact heU
    · show ((Fin.snoc x (e 0) : Fin (m+1+1) → VFType (M := M)) (Fin.castSucc j)).val ∈ _
      rw [Fin.snoc_castSucc]; exact hxU j
  have k : (S.extendVF (Fin.snoc z ε)).Le U := le_extendVF_of_le hSU _ (snoc_mem z ε hzU hεU)
  have key := congrArg (krcExt k) (hF z z' ε hε hin hzl g g')
  have hz1 : (S.extendVF z).Le (T.extendVF e) :=
    snoc_le (Le.trans' (S.le_extendVF x) (T.le_extendVF e)) x (e 0)
      (fun i => (T.le_extendVF e).real (S.extendVF_contains x i)) (T.extendVF_contains e 0)
  have hz2 : (S.extendVF z').Le (T.extendVF e') :=
    snoc_le (Le.trans' (S.le_extendVF x) (T.le_extendVF e')) x (e' 0)
      (fun i => (T.le_extendVF e').real (S.extendVF_contains x i)) (T.extendVF_contains e' 0)
  calc krcExt h ((sliceLast S F x).value e)
      = krcExt h (krcExt hz1 (F.value z)) := congrArg _ (sliceLast_value F x e hz1)
    _ = krcExt k (krcExt g (F.value z)) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt k (krcExt g' (F.value z')) := key
    _ = krcExt h' (krcExt hz2 (F.value z')) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt h' ((sliceLast S F x).value e') := congrArg _ (sliceLast_value F x e' hz2).symm

/-- **`𝟙_𝔐 ⋆ F = F`** for `𝔐`-invariant `F`. -/
theorem actRep_one {F : S.Fn (m+1)} (hF : LastInv S MMset F) : actRep S (indicator S (mmVF S)) F = F := by
  apply ext_sliceLast
  intro x
  rw [sliceLast_actRep, baseChangeFn_indicator_mm]
  exact one_mulOmegaFn _ (sliceLast_invariant hF x)

/-- **`(c ⋆ c') ⋆ F = c ⋆ (c' ⋆ F)`.** -/
theorem actRep_mul (c c' : S.Fn 0) (F : S.Fn (m+1)) :
    actRep S (mulOmegaFn S c c') F = actRep S c (actRep S c' F) := by
  apply ext_sliceLast
  intro x
  rw [sliceLast_actRep, sliceLast_actRep, sliceLast_actRep, baseChangeFn_mulOmegaFn, mulOmegaFn_assoc]

variable (S) in
theorem actKCC_one (f : Ifn S m) : actKCC S m 1 f = f :=
  Submodule.Quotient.induction_on _ f fun F =>
    congrArg (Submodule.Quotient.mk (p := oInvSubmodule S m)) (Subtype.ext (actRep_one F.2.1))

variable (S) in
theorem actKCC_mul (x y : KCC S) (f : Ifn S m) : actKCC S m (x * y) f = actKCC S m x (actKCC S m y f) :=
  Submodule.Quotient.induction_on _ x fun c => Submodule.Quotient.induction_on _ y fun c' =>
    Submodule.Quotient.induction_on _ f fun F =>
      congrArg (Submodule.Quotient.mk (p := oInvSubmodule S m))
        (Subtype.ext (actRep_mul (c : S.Fn 0) (c' : S.Fn 0) (F : S.Fn (m+1))))

variable (S) in
/-- `ifn(VF^{m+1})`, with the action of `KCC` as scalar multiplication. -/
def IfnK (m : ℕ) := Ifn S m

instance : AddCommGroup (IfnK S m) := inferInstanceAs (AddCommGroup (Ifn S m))

/-- **`ifn(VF^{m+1})` is a `KCC`-module** (the action of Definition 3.8). -/
instance IfnK.module : Module (KCC S) (IfnK S m) where
  smul x f := actKCC S m x f
  one_smul := actKCC_one S
  mul_smul := actKCC_mul S
  smul_zero x := map_zero (actKCC S m x)
  smul_add x f g := map_add (actKCC S m x) f g
  add_smul x y f := LinearMap.congr_fun (map_add (actKCC S m) x y) f
  zero_smul f := LinearMap.congr_fun (map_zero (actKCC S m)) f

theorem IfnK.smul_def (x : KCC S) (f : IfnK S m) : x • f = actKCC S m x f := rfl

variable (S) in
/-- **Proposition 3.9**: `∫ : ifn(VF^{m+1}) → KCC` is a homomorphism of `KCC`-modules. -/
def integralIfnKCC (m : ℕ) : IfnK S m →ₗ[KCC S] KCC S where
  toFun := integralIfn (S := S) m
  map_add' := map_add (integralIfn (S := S) m)
  map_smul' x f := integralIfn_actKCC x f

theorem integralIfnKCC_apply (f : IfnK S m) : integralIfnKCC S m f = integralIfn (S := S) m f := rfl

variable (S) in
/-- `ifn(A)` as a `KCC`-submodule of `ifn(VF^{m+1})`. -/
def ifnAKCC (A : VFSet S m) : Submodule (KCC S) (IfnK S m) where
  carrier := {f | (f : Ifn S m) ∈ ifnA S A}
  add_mem' ha hb := (ifnA S A).add_mem ha hb
  zero_mem' := (ifnA S A).zero_mem
  smul_mem' x _ hf := actKCC_mem_ifnA A x hf

end FourierSection3
