import FourierSection4.KCCLinearity

/-!
# The global transform and its values at points

For `b ∈ VF^{m+1}` and `d ∈ VF`, the value of the global transform `F̂ = fourierRep F` at `(b, d)`
is the value at `d` of the pointwise transform over `S⟨b⟩`, the `leb` of
`twistRep b (F base-changed to S⟨b⟩)` (`fourierRep_value_eq`). So the statements proved at definable
points over an arbitrary setting (`fourierAt`, with `S⟨b⟩` for the setting) are statements about the
values of the global function `F̂`.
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

/-- **`F̂(b, d)` is the value at `d` of the transform at `b` computed over `S⟨b⟩`.** -/
theorem fourierRep_value_eq {m : ℕ} (F : S.Fn (m+1)) (b : Fin (m+1) → VFType (M := M))
    (d : Fin (0+1) → VFType (M := M))
    (h1 : (S.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) b (d 0))).Le ((S.extendVF b).extendVF d)) :
    krcExt h1 ((fourierRep S F).value (Fin.snoc b (d 0))) =
      (lebIter (m+1) (twistRep (S.extendVF b) b (S.extendVF_contains b)
        (baseChangeFn (S.le_extendVF b) F))).value d := by
  let T := S.extendVF b
  let G := twistRep T b (S.extendVF_contains b) (baseChangeFn (S.le_extendVF b) F)
  let t : Fin (m+1+1) → VFType (M := M) := Fin.snoc b (d 0)
  have hfib : baseChangeFn h1 (fixTail S (fourierKernel S F) t) = fixLast T G d := by
    apply Fn.ext
    intro x
    have Q1 : (S.extendVF (appendPt (appendArity (m+1) m) x t)).Le ((S.extendVF t).extendVF x) :=
      appendPt_le (FourierSection3.Le.trans' (S.le_extendVF t) ((S.extendVF t).le_extendVF x)) _ x t
        ((S.extendVF t).extendVF_contains x)
        (fun i => ((S.extendVF t).le_extendVF x).real (S.extendVF_contains t i))
    have P0 : (T.extendVF (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x (d 0))).Le ((T.extendVF d).extendVF x) :=
      snoc_le (FourierSection3.Le.trans' (T.le_extendVF d) ((T.extendVF d).le_extendVF x)) x (d 0)
        ((T.extendVF d).extendVF_contains x) (((T.extendVF d).le_extendVF x).real (T.extendVF_contains d 0))
    have hpt : (twistBig S m).toFun (appendPt (appendArity (m+1) m) x t) =
        (twistPM T b (S.extendVF_contains b)).toFun (Fin.snoc x (d 0)) := by
      funext k
      cases k using Fin.lastCases with
      | last =>
        rw [twistBig_last, twistPM_last, appendPt_last, Fin.snoc_last]
        simp only [appendPt_idxX, appendPt_idxB, Fin.snoc_castSucc, t]
        rw [Fin.snoc_last]
      | cast i => rw [twistBig_castSucc, twistPM_castSucc, appendPt_idxX, Fin.snoc_castSucc]
    have L : (baseChangeFn h1 (fixTail S (fourierKernel S F) t)).value x =
        krcExt (FourierSection3.Le.trans' ((twistBig S m).le _) (FourierSection3.Le.trans' Q1 (extendVF_mono h1 x)))
          (F.value ((twistBig S m).toFun (appendPt (appendArity (m+1) m) x t))) :=
      (value_baseChangeFn _ _ x).trans ((congrArg _ ((fixTail_value _ t x Q1).trans
        (congrArg _ (Fn.value_pull _ _ _)))).trans ((congrArg _ (krcExt_comp _ _ _)).trans (krcExt_comp _ _ _)))
    have R : (fixLast T G d).value x =
        krcExt (FourierSection3.Le.trans' (extendVF_mono (S.le_extendVF b) _)
          (FourierSection3.Le.trans' ((twistPM T b (S.extendVF_contains b)).le _) P0))
          (F.value ((twistPM T b (S.extendVF_contains b)).toFun (Fin.snoc x (d 0)))) :=
      (fixLast_value G d x P0).trans ((congrArg _ ((Fn.value_pull _ _ _).trans
        (congrArg _ (value_baseChangeFn _ _ _)))).trans ((congrArg _ (krcExt_comp _ _ _)).trans (krcExt_comp _ _ _)))
    exact L.trans ((krcExt_value_congr S F hpt _ _).trans R.symm)
  calc krcExt h1 ((fourierRep S F).value t) = krcExt h1 ((fixTail S (fourierKernel S F) t).integral) :=
        congrArg _ (headIntegralIter_value m _ t)
    _ = (baseChangeFn h1 (fixTail S (fourierKernel S F) t)).integral := (integral_baseChangeFn h1 _).symm
    _ = (fixLast T G d).integral := congrArg _ hfib
    _ = (lebIter (m+1) G).value d := (lebIter_value_eq m G d).symm

end FourierSection4
