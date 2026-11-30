import FourierSection3.ShiftInvariance

/-!
# Fubini for products `g(x) k(d)`

For `g` on `VF^{m+1}` and `k` on `VF`, the function `(x, d) ↦ g(x) k(d)` on `VF^{m+1} × VF`
(`g.pull projInit * k.pull projLast`) has `leb = (∫ g) · k` (`lebIter_prod`). Each head integral
integrates a fibre that is a scalar multiple of a base change of a fibre of `g`
(`fibre_prod`); the integral of a base change is the base change of the integral
(`integral_baseChangeFn`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-- `(x, d) ↦ x` on `VF^{m+1} × VF`. -/
def projInit (m : ℕ) : S.VFPointMap (m+1) m where
  toFun z i := z i.castSucc
  map _ := mixedCoordinatePointMap Fin.castSucc id S.base.real
  map_val _ _ := rfl
  mem z i := S.extendVF_contains z i.castSucc

/-- `(x, d) ↦ d` on `VF^{m+1} × VF`. -/
def projLast (m : ℕ) : S.VFPointMap (m+1) 0 where
  toFun z _ := z (Fin.last (m+1))
  map _ := mixedCoordinatePointMap (fun _ => Fin.last (m+1)) id S.base.real
  map_val _ _ := rfl
  mem z _ := S.extendVF_contains z (Fin.last (m+1))

variable {S}

theorem init_le {m : ℕ} (x : Fin (m+2) → VFType (M := M)) :
    (S.extendVF (fun i : Fin (m+1) => x i.castSucc)).Le (S.extendVF x) :=
  S.le_extendVF_of_mem _ _ (fun i => S.extendVF_contains x i.castSucc)

/-- The fibre of `g(x) k(d)` at `(x', d)` is `k(d)` times the base change of the fibre of `g`. -/
theorem fibre_prod {m : ℕ} (g : S.Fn (m+1)) (k : S.Fn 0) (x : Fin (m+2) → VFType (M := M)) :
    ((g.pull (projInit S (m+1))) * (k.pull (projLast S (m+1)))).fibre x =
      krcExt ((projLast S m).le x) (k.value ((projLast S m).toFun x)) •
        baseChangeFn (init_le x) (g.fibre (fun i : Fin (m+1) => x i.castSucc)) := by
  apply Fn.ext
  intro y
  have E := le_of_eq' (S.extendVF_cons x y).symm
  have E' := le_of_eq' (S.extendVF_cons (fun i : Fin (m+1) => x i.castSucc) y).symm
  have hI : (projInit S (m+1)).toFun (Fin.cons (y 0) x) = Fin.cons (y 0) (fun i : Fin (m+1) => x i.castSucc) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have hL : (projLast S (m+1)).toFun (Fin.cons (y 0) x) = (projLast S m).toFun x := by
    funext i
    show (Fin.cons (y 0) x : Fin (m+3) → VFType (M := M)) (Fin.last (m+2)) = x (Fin.last (m+1))
    rw [← Fin.succ_last, Fin.cons_succ]
  have hv : ((g.pull (projInit S (m+1))) * (k.pull (projLast S (m+1)))).value (Fin.cons (y 0) x) =
      krcExt ((projInit S (m+1)).le _) (g.value ((projInit S (m+1)).toFun (Fin.cons (y 0) x))) *
        krcExt ((projLast S (m+1)).le _) (k.value ((projLast S (m+1)).toFun (Fin.cons (y 0) x))) :=
    (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ g _) (Fn.value_pull _ k _))
  have hs := Fn.value_smul (krcExt ((projLast S m).le x) (k.value ((projLast S m).toFun x)))
    (baseChangeFn (init_le x) (g.fibre (fun i : Fin (m+1) => x i.castSucc))) y
  calc (((g.pull (projInit S (m+1))) * (k.pull (projLast S (m+1)))).fibre x).value y
      = krcExt E (((g.pull (projInit S (m+1))) * (k.pull (projLast S (m+1)))).value (Fin.cons (y 0) x)) :=
        fibre_value_eq_krcExt _ x y
    _ = krcExt E (krcExt ((projInit S (m+1)).le _) (g.value ((projInit S (m+1)).toFun (Fin.cons (y 0) x))) *
          krcExt ((projLast S (m+1)).le _) (k.value ((projLast S (m+1)).toFun (Fin.cons (y 0) x)))) :=
        congrArg _ hv
    _ = krcExt E (krcExt ((projInit S (m+1)).le _) (g.value ((projInit S (m+1)).toFun (Fin.cons (y 0) x)))) *
          krcExt E (krcExt ((projLast S (m+1)).le _) (k.value ((projLast S (m+1)).toFun (Fin.cons (y 0) x)))) :=
        map_mul _ _ _
    _ = krcExt (Le.trans' E' (extendVF_mono (init_le x) y))
          (g.value (Fin.cons (y 0) (fun i : Fin (m+1) => x i.castSucc))) *
        krcExt (Le.trans' ((projLast S m).le x) ((S.extendVF x).le_extendVF y))
          (k.value ((projLast S m).toFun x)) :=
        congrArg₂ (· * ·) ((krcExt_comp _ _ _).trans (krcExt_value_congr S g hI _ _))
          ((krcExt_comp _ _ _).trans (krcExt_value_congr S k hL _ _))
    _ = krcExt (extendVF_mono (init_le x) y) (krcExt E'
            (g.value (Fin.cons (y 0) (fun i : Fin (m+1) => x i.castSucc)))) *
        (S.extendVF x).toPoint y (krcExt ((projLast S m).le x) (k.value ((projLast S m).toFun x))) :=
        congrArg₂ (· * ·) (krcExt_comp E' (extendVF_mono (init_le x) y) _).symm
          (krcExt_comp ((projLast S m).le x) ((S.extendVF x).le_extendVF y) _).symm
    _ = (baseChangeFn (init_le x) (g.fibre (fun i : Fin (m+1) => x i.castSucc))).value y *
        (S.extendVF x).toPoint y (krcExt ((projLast S m).le x) (k.value ((projLast S m).toFun x))) :=
        congrArg (· * _) ((congrArg _ (fibre_value_eq_krcExt g _ y)).symm.trans
          (value_baseChangeFn (init_le x) _ y).symm)
    _ = (S.extendVF x).toPoint y (krcExt ((projLast S m).le x) (k.value ((projLast S m).toFun x))) *
          (baseChangeFn (init_le x) (g.fibre (fun i : Fin (m+1) => x i.castSucc))).value y := mul_comm _ _
    _ = _ := hs.symm

theorem headIntegral_prod {m : ℕ} (g : S.Fn (m+1)) (k : S.Fn 0) :
    Fn.headIntegral ((g.pull (projInit S (m+1))) * (k.pull (projLast S (m+1)))) =
      (Fn.headIntegral g).pull (projInit S m) * k.pull (projLast S m) := by
  apply Fn.ext
  intro x
  have hv : ((Fn.headIntegral g).pull (projInit S m) * k.pull (projLast S m)).value x =
      krcExt ((projInit S m).le x) ((Fn.headIntegral g).value ((projInit S m).toFun x)) *
        krcExt ((projLast S m).le x) (k.value ((projLast S m).toFun x)) :=
    (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ _ _) (Fn.value_pull _ k _))
  calc (Fn.headIntegral ((g.pull (projInit S (m+1))) * (k.pull (projLast S (m+1))))).value x
      = (((g.pull (projInit S (m+1))) * (k.pull (projLast S (m+1)))).fibre x).integral :=
        Fn.value_headIntegral _ x
    _ = (krcExt ((projLast S m).le x) (k.value ((projLast S m).toFun x)) •
          baseChangeFn (init_le x) (g.fibre (fun i : Fin (m+1) => x i.castSucc))).integral :=
        congrArg _ (fibre_prod g k x)
    _ = krcExt ((projLast S m).le x) (k.value ((projLast S m).toFun x)) *
          (baseChangeFn (init_le x) (g.fibre (fun i : Fin (m+1) => x i.castSucc))).integral :=
        Fn.integral_smul _ _
    _ = krcExt ((projLast S m).le x) (k.value ((projLast S m).toFun x)) *
          krcExt (init_le x) ((Fn.headIntegral g).value (fun i : Fin (m+1) => x i.castSucc)) :=
        congrArg _ ((integral_baseChangeFn _ _).trans (congrArg _ (Fn.value_headIntegral g _).symm))
    _ = _ := by rw [mul_comm]; exact hv.symm

/-- The fibre of `g(x) k(d)` at `d`, for `g` on `VF`. -/
theorem fibre_prod0 (g k : S.Fn 0) (x : Fin 1 → VFType (M := M)) :
    ((g.pull (projInit S 0)) * (k.pull (projLast S 0))).fibre x =
      k.value x • baseChangeFn (S.le_extendVF x) g := by
  apply Fn.ext
  intro y
  have E := le_of_eq' (S.extendVF_cons x y).symm
  have hI : (projInit S 0).toFun (Fin.cons (y 0) x) = y := by
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi; rfl
  have hL : (projLast S 0).toFun (Fin.cons (y 0) x) = x := by
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    show (Fin.cons (y 0) x : Fin 2 → VFType (M := M)) (Fin.last 1) = x 0
    rfl
  have hv : ((g.pull (projInit S 0)) * (k.pull (projLast S 0))).value (Fin.cons (y 0) x) =
      krcExt ((projInit S 0).le _) (g.value ((projInit S 0).toFun (Fin.cons (y 0) x))) *
        krcExt ((projLast S 0).le _) (k.value ((projLast S 0).toFun (Fin.cons (y 0) x))) :=
    (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (Fn.value_pull _ g _) (Fn.value_pull _ k _))
  have hs := Fn.value_smul (k.value x) (baseChangeFn (S.le_extendVF x) g) y
  calc (((g.pull (projInit S 0)) * (k.pull (projLast S 0))).fibre x).value y
      = krcExt E (((g.pull (projInit S 0)) * (k.pull (projLast S 0))).value (Fin.cons (y 0) x)) :=
        fibre_value_eq_krcExt _ x y
    _ = krcExt E (krcExt ((projInit S 0).le _) (g.value ((projInit S 0).toFun (Fin.cons (y 0) x))) *
          krcExt ((projLast S 0).le _) (k.value ((projLast S 0).toFun (Fin.cons (y 0) x)))) :=
        congrArg _ hv
    _ = krcExt E (krcExt ((projInit S 0).le _) (g.value ((projInit S 0).toFun (Fin.cons (y 0) x)))) *
          krcExt E (krcExt ((projLast S 0).le _) (k.value ((projLast S 0).toFun (Fin.cons (y 0) x)))) :=
        map_mul _ _ _
    _ = krcExt (extendVF_mono (S.le_extendVF x) y) (g.value y) *
          krcExt ((S.extendVF x).le_extendVF y) (k.value x) :=
        congrArg₂ (· * ·) ((krcExt_comp _ _ _).trans (krcExt_value_congr S g hI _ _))
          ((krcExt_comp _ _ _).trans (krcExt_value_congr S k hL _ _))
    _ = (baseChangeFn (S.le_extendVF x) g).value y * (S.extendVF x).toPoint y (k.value x) :=
        congrArg (· * _) (value_baseChangeFn _ g y).symm
    _ = _ := (mul_comm _ _).trans hs.symm

theorem headIntegral_prod0 (g k : S.Fn 0) :
    Fn.headIntegral ((g.pull (projInit S 0)) * (k.pull (projLast S 0))) = g.integral • k := by
  apply Fn.ext
  intro x
  calc (Fn.headIntegral ((g.pull (projInit S 0)) * (k.pull (projLast S 0)))).value x
      = (((g.pull (projInit S 0)) * (k.pull (projLast S 0))).fibre x).integral := Fn.value_headIntegral _ x
    _ = (k.value x • baseChangeFn (S.le_extendVF x) g).integral := congrArg _ (fibre_prod0 g k x)
    _ = k.value x * (baseChangeFn (S.le_extendVF x) g).integral := Fn.integral_smul _ _
    _ = k.value x * S.toPoint x g.integral := congrArg _ (integral_baseChangeFn _ g)
    _ = (g.integral • k).value x := (mul_comm _ _).trans (Fn.value_smul _ k x).symm

/-- **`leb(g(x) k(d)) = (∫ g) · k`.** -/
theorem lebIter_prod : ∀ (m : ℕ) (g : S.Fn m) (k : S.Fn 0),
    lebIter (m+1) ((g.pull (projInit S m)) * (k.pull (projLast S m))) = g.integral • k
  | 0, g, k => headIntegral_prod0 g k
  | m+1, g, k => by
    show lebIter (m+1) (Fn.headIntegral ((g.pull (projInit S (m+1))) * (k.pull (projLast S (m+1))))) = _
    rw [headIntegral_prod, lebIter_prod m, Fn.integral_headIntegral]

end FourierSection3
