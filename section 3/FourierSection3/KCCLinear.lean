import FourierSection3.IfnChangeOfVariables

/-!
# `KCC`-linearity of the integral (Proposition 3.9)

For `c ∈ fn^b(Ω)` and a representative `F` on `VF^{m+1} × VF`, the product of `c` with the function
represented by `F` is represented by `(c ⋆ F)(x, d) = 𝐪 ∫_y c(y) F(x, d - y)` (`actRep`), the
normalized convolution of the values. Then `leb(c ⋆ F) = c ⋆ leb(F)` (`lebIter_actRep`): over
`S⟨d⟩` the slice of `c(y) F(x, d - y)` is, after moving `y` last, `c(y) F(x, d - y)` as a function of
`(x, y)`, whose `leb` in `y` is `c(y) leb(F)(d - y)` (`lebIter_baseChange`, `lebIter_pull_reflLast`,
`lebIter_mul_last`). Hence `∫ c f = [c] ∫ f` (`integralIfn_act`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (PresentedSet pointSpace RawFun rawProj subCode subCode_eq subCode_definable)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

section PointMaps

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

variable {N a : ℕ}

/-- `(y, x, d) ↦ (x, d - y)` on points `Fin (N+2)`. -/
def shiftPt (z : Fin (N+2) → VFType (M := M)) : Fin (N+1) → VFType (M := M) :=
  Fin.lastCases (z (Fin.last (N+1)) - z 0) (fun j => z j.castSucc.succ)

/-- The codes of `shiftPt`. -/
def shiftCodes (z : Fin (N+2) ⊕ Fin a → M) : Fin (N+1) ⊕ Fin a → M :=
  Sum.elim (fun i => Fin.lastCases (subCode (z (.inl (Fin.last (N+1)))) (z (.inl 0)))
    (fun j => z (.inl j.castSucc.succ)) i) (fun l => z (.inr l))

def shiftMap (Sx : Set M) :
    Map (PresentedSet.univ (pointSpace (M := M) (N+2) a) Sx) (PresentedSet.univ (pointSpace (M := M) (N+1) a) Sx) :=
  Map.ofCodes _
    (fun q => (shiftPt (fun i => (show VF (M := M) from q.1 i)), q.2))
    shiftCodes
    (by
      intro i
      cases i with
      | inl i =>
        cases i using Fin.lastCases with
        | last =>
          simp only [shiftCodes, Sum.elim_inl, Fin.lastCases_last]
          exact subCode_definable Sx (Sum.inl (Fin.last (N+1)) : Fin (N+2) ⊕ Fin a) (Sum.inl 0)
        | cast j =>
          simp only [shiftCodes, Sum.elim_inl, Fin.lastCases_castSucc]
          exact rawProj (α := Fin (N+2) ⊕ Fin a) Sx (Sum.inl j.castSucc.succ)
      | inr i => exact rawProj (α := Fin (N+2) ⊕ Fin a) Sx (Sum.inr i))
    (by
      intro q
      refine ⟨fun i => ?_, fun i => q.property.2 i⟩
      cases i using Fin.lastCases with
      | last =>
        simp only [shiftCodes, Sum.elim_inl, Function.comp_apply, Fin.lastCases_last]
        let x : VF (M := M) := ⟨q.val (.inl (Fin.last (N+1))), q.property.1 _⟩
        let y : VF (M := M) := ⟨q.val (.inl 0), q.property.1 _⟩
        rw [show q.val (.inl (Fin.last (N+1))) = x.val from rfl, show q.val (.inl 0) = y.val from rfl, subCode_eq]
        exact (x - y).property
      | cast j =>
        simp only [shiftCodes, Sum.elim_inl, Function.comp_apply, Fin.lastCases_castSucc]
        exact q.property.1 _)
    (by
      intro q
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      cases i using Fin.lastCases with
      | last =>
        simp only [shiftCodes, shiftPt, Function.comp_apply, Sum.elim_inl, Fin.lastCases_last]
        exact (subCode_eq ⟨q.val (.inl (Fin.last (N+1))), q.property.1 _⟩ ⟨q.val (.inl 0), q.property.1 _⟩)
      | cast j => simp [shiftCodes, shiftPt])

/-- `(x, y) ↦ (x, c - y)` on points `Fin (N+1)`. -/
def reflLastPt (c : VFType (M := M)) (z : Fin (N+1) → VFType (M := M)) : Fin (N+1) → VFType (M := M) :=
  Fin.lastCases (c - z (Fin.last N)) (fun j => z j.castSucc)

def reflLastCodes (c : VFType (M := M)) (z : Fin (N+1) ⊕ Fin a → M) : Fin (N+1) ⊕ Fin a → M :=
  Sum.elim (fun i => Fin.lastCases (subCode c.val (z (.inl (Fin.last N)))) (fun j => z (.inl j.castSucc)) i)
    (fun l => z (.inr l))

def reflLastMap (c : VFType (M := M)) (Sx : Set M) (hc : c.val ∈ Sx) :
    Map (PresentedSet.univ (pointSpace (M := M) (N+1) a) Sx) (PresentedSet.univ (pointSpace (M := M) (N+1) a) Sx) :=
  Map.ofCodes _
    (fun q => (reflLastPt c (fun i => (show VF (M := M) from q.1 i)), q.2))
    (reflLastCodes c)
    (by
      intro i
      cases i with
      | inl i =>
        cases i using Fin.lastCases with
        | last =>
          simp only [reflLastCodes, Sum.elim_inl, Fin.lastCases_last]
          exact affCode_definable Sx (Sum.inl (Fin.last N) : Fin (N+1) ⊕ Fin a) c.val hc true
        | cast j =>
          simp only [reflLastCodes, Sum.elim_inl, Fin.lastCases_castSucc]
          exact rawProj (α := Fin (N+1) ⊕ Fin a) Sx (Sum.inl j.castSucc)
      | inr i => exact rawProj (α := Fin (N+1) ⊕ Fin a) Sx (Sum.inr i))
    (by
      intro q
      refine ⟨fun i => ?_, fun i => q.property.2 i⟩
      cases i using Fin.lastCases with
      | last =>
        simp only [reflLastCodes, Sum.elim_inl, Function.comp_apply, Fin.lastCases_last]
        let y : VF (M := M) := ⟨q.val (.inl (Fin.last N)), q.property.1 _⟩
        rw [show q.val (.inl (Fin.last N)) = y.val from rfl, subCode_eq]
        exact (c - y).property
      | cast j =>
        simp only [reflLastCodes, Sum.elim_inl, Function.comp_apply, Fin.lastCases_castSucc]
        exact q.property.1 _)
    (by
      intro q
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      cases i using Fin.lastCases with
      | last =>
        simp only [reflLastCodes, reflLastPt, Function.comp_apply, Sum.elim_inl, Fin.lastCases_last]
        exact subCode_eq c ⟨q.val (.inl (Fin.last N)), q.property.1 _⟩
      | cast j => simp [reflLastCodes, reflLastPt])

end PointMaps

variable (S : Setting M)

/-- `(y, x, d) ↦ y`. -/
def headProj (m : ℕ) : S.VFPointMap (m+2) 0 where
  toFun z _ := z 0
  map _ := mixedCoordinatePointMap (fun _ => 0) id S.base.real
  map_val _ _ := rfl
  mem z _ := S.extendVF_contains z 0

/-- `(y, x, d) ↦ (x, d - y)`. -/
def shiftPointMap (m : ℕ) : S.VFPointMap (m+2) (m+1) where
  toFun := shiftPt
  map _ := shiftMap S.base.real
  map_val _ _ := rfl
  mem z i := by
    cases i using Fin.lastCases with
    | last =>
      simp only [shiftPt, Fin.lastCases_last]
      exact sub_mem_base _ (S.extendVF_contains z _) (S.extendVF_contains z 0)
    | cast j =>
      simp only [shiftPt, Fin.lastCases_castSucc]
      exact S.extendVF_contains z _

/-- `(x, y) ↦ (x, c - y)`. -/
def reflLast {m : ℕ} (c : VFType (M := M)) (hc : c.val ∈ S.base.real) : S.VFPointMap m m where
  toFun := reflLastPt c
  map _ := reflLastMap c S.base.real hc
  map_val _ _ := rfl
  mem z i := by
    cases i using Fin.lastCases with
    | last =>
      simp only [reflLastPt, Fin.lastCases_last]
      exact sub_mem_base _ ((S.le_extendVF z).real hc) (S.extendVF_contains z _)
    | cast j =>
      simp only [reflLastPt, Fin.lastCases_castSucc]
      exact S.extendVF_contains z _

/-- The rotation `(x, y) ↦ (y, x)` of `Fin (m+2)`: `0 ↦ last`, `i + 1 ↦ i`. -/
def rotPerm (m : ℕ) : Equiv.Perm (Fin (m+1+1)) where
  toFun := Fin.cases (Fin.last (m+1)) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv i := by
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  right_inv i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simp

variable {S}

/-! ### `leb` commutes with base change and with `d ↦ c - d` -/

theorem fixLast_baseChange {T : Setting M} (h : S.Le T) {m : ℕ} (F : S.Fn (m+1)) (d : Fin (0+1) → VFType (M := M)) :
    fixLast T (baseChangeFn h F) d = baseChangeFn (extendVF_mono h d) (fixLast S F d) := by
  apply Fn.ext
  intro z
  have hTz : T.Le ((T.extendVF d).extendVF z) := Le.trans' (T.le_extendVF d) ((T.extendVF d).le_extendVF z)
  have P := snoc_le hTz z (d 0) ((T.extendVF d).extendVF_contains z)
    (((T.extendVF d).le_extendVF z).real (T.extendVF_contains d 0))
  have hSz : S.Le ((S.extendVF d).extendVF z) := Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF z)
  have P' := snoc_le hSz z (d 0) ((S.extendVF d).extendVF_contains z)
    (((S.extendVF d).le_extendVF z).real (S.extendVF_contains d 0))
  calc (fixLast T (baseChangeFn h F) d).value z
      = krcExt P ((baseChangeFn h F).value (Fin.snoc z (d 0))) := fixLast_value _ d z P
    _ = krcExt P (krcExt (extendVF_mono h _) (F.value (Fin.snoc z (d 0)))) := congrArg _ (value_baseChangeFn h F _)
    _ = krcExt (extendVF_mono (extendVF_mono h d) z) (krcExt P' (F.value (Fin.snoc z (d 0)))) :=
        (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt (extendVF_mono (extendVF_mono h d) z) ((fixLast S F d).value z) :=
        congrArg _ (fixLast_value F d z P').symm
    _ = _ := (value_baseChangeFn _ _ z).symm

/-- **`leb` commutes with base change.** -/
theorem lebIter_baseChange {T : Setting M} (h : S.Le T) {m : ℕ} (F : S.Fn (m+1)) :
    lebIter (m+1) (baseChangeFn h F) = baseChangeFn h (lebIter (m+1) F) := by
  apply Fn.ext
  intro d
  calc (lebIter (m+1) (baseChangeFn h F)).value d
      = (fixLast T (baseChangeFn h F) d).integral := lebIter_value_eq m _ d
    _ = (baseChangeFn (extendVF_mono h d) (fixLast S F d)).integral := congrArg _ (fixLast_baseChange h F d)
    _ = krcExt (extendVF_mono h d) (fixLast S F d).integral := integral_baseChangeFn _ _
    _ = krcExt (extendVF_mono h d) ((lebIter (m+1) F).value d) := congrArg _ (lebIter_value_eq m F d).symm
    _ = _ := (value_baseChangeFn h _ d).symm

theorem reflLastPt_snoc {m : ℕ} (c b : VFType (M := M)) (x : Fin (m+1) → VFType (M := M)) :
    reflLastPt c (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x b) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) x (c - b) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [reflLastPt]
  | cast j => simp [reflLastPt]

theorem fixLast_pull_reflLast {m : ℕ} (c : VFType (M := M)) (hc : c.val ∈ S.base.real) (F : S.Fn (m+1))
    (y : Fin (0+1) → VFType (M := M)) :
    fixLast S (F.pull (reflLast S c hc)) y =
      baseChangeFn ((reflCoord S (m := 0) 0 c hc).le y) (fixLast S F ((reflCoord S (m := 0) 0 c hc).toFun y)) := by
  apply Fn.ext
  intro x
  have hSx : S.Le ((S.extendVF y).extendVF x) := Le.trans' (S.le_extendVF y) ((S.extendVF y).le_extendVF x)
  have P := snoc_le hSx x (y 0) ((S.extendVF y).extendVF_contains x)
    (((S.extendVF y).le_extendVF x).real (S.extendVF_contains y 0))
  have hSx' : S.Le ((S.extendVF ((reflCoord S (m := 0) 0 c hc).toFun y)).extendVF x) :=
    Le.trans' (S.le_extendVF _) ((S.extendVF _).le_extendVF x)
  have P' := snoc_le hSx' x ((reflCoord S (m := 0) 0 c hc).toFun y 0) ((S.extendVF _).extendVF_contains x)
    (((S.extendVF _).le_extendVF x).real (S.extendVF_contains ((reflCoord S (m := 0) 0 c hc).toFun y) 0))
  have hpt : reflLastPt c (@Fin.snoc (m+1) (fun _ => VFType (M := M)) x (y 0)) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) x ((reflCoord S (m := 0) 0 c hc).toFun y 0) :=
    reflLastPt_snoc c (y 0) x
  calc (fixLast S (F.pull (reflLast S c hc)) y).value x
      = krcExt P ((F.pull (reflLast S c hc)).value (Fin.snoc x (y 0))) := fixLast_value _ y x P
    _ = krcExt P (krcExt ((reflLast S c hc).le _) (F.value (reflLastPt c (Fin.snoc x (y 0))))) :=
        congrArg _ (Fn.value_pull _ _ _)
    _ = krcExt (extendVF_mono ((reflCoord S (m := 0) 0 c hc).le y) x)
          (krcExt P' (F.value (Fin.snoc x ((reflCoord S (m := 0) 0 c hc).toFun y 0)))) :=
        (krcExt_comp _ _ _).trans ((krcExt_value_congr S F hpt _ _).trans (krcExt_comp _ _ _).symm)
    _ = krcExt (extendVF_mono ((reflCoord S (m := 0) 0 c hc).le y) x)
          ((fixLast S F ((reflCoord S (m := 0) 0 c hc).toFun y)).value x) :=
        congrArg _ (fixLast_value F _ x P').symm
    _ = _ := (value_baseChangeFn _ _ x).symm

/-- **`leb` commutes with the reflection `d ↦ c - d` of the last coordinate.** -/
theorem lebIter_pull_reflLast {m : ℕ} (c : VFType (M := M)) (hc : c.val ∈ S.base.real) (F : S.Fn (m+1)) :
    lebIter (m+1) (F.pull (reflLast S c hc)) = (lebIter (m+1) F).pull (reflCoord S (m := 0) 0 c hc) := by
  apply Fn.ext
  intro y
  calc (lebIter (m+1) (F.pull (reflLast S c hc))).value y
      = (fixLast S (F.pull (reflLast S c hc)) y).integral := lebIter_value_eq m _ y
    _ = (baseChangeFn ((reflCoord S (m := 0) 0 c hc).le y)
          (fixLast S F ((reflCoord S (m := 0) 0 c hc).toFun y))).integral := congrArg _ (fixLast_pull_reflLast c hc F y)
    _ = krcExt ((reflCoord S (m := 0) 0 c hc).le y)
          (fixLast S F ((reflCoord S (m := 0) 0 c hc).toFun y)).integral := integral_baseChangeFn _ _
    _ = krcExt ((reflCoord S (m := 0) 0 c hc).le y)
          ((lebIter (m+1) F).value ((reflCoord S (m := 0) 0 c hc).toFun y)) :=
        congrArg _ (lebIter_value_eq m F _).symm
    _ = _ := (Fn.value_pull _ _ y).symm

/-! ### The integrand `G(y, x, d) = c(y) F(x, d - y)` -/

variable (S) in
/-- `G(y, x, d) = c(y) F(x, d - y)` on `VF × VF^{m+1} × VF`. -/
def actG {m : ℕ} (c : S.Fn 0) (F : S.Fn (m+1)) : S.Fn (m+2) :=
  c.pull (headProj S m) * F.pull (shiftPointMap S m)

theorem rot_head {m : ℕ} (w : Fin (m+1+1) → VFType (M := M)) (b : VFType (M := M)) :
    (headProj S m).toFun (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) (w ∘ rotPerm m) b) =
      fun _ => w (Fin.last (m+1)) := by
  funext _
  show (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) (w ∘ rotPerm m) b) 0 = w (Fin.last (m+1))
  rw [show (0 : Fin (m+1+1+1)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
  rfl

theorem rot_shift {m : ℕ} (w : Fin (m+1+1) → VFType (M := M)) (b : VFType (M := M)) :
    shiftPt (@Fin.snoc (m+1+1) (fun _ => VFType (M := M)) (w ∘ rotPerm m) b) = reflLastPt b w := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    simp only [shiftPt, reflLastPt, Fin.lastCases_last]
    rw [show (0 : Fin (m+1+1+1)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  | cast j =>
    simp only [shiftPt, reflLastPt, Fin.lastCases_castSucc]
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    rfl

/-- **The slice of `G` at `d`, with `y` moved last**, is `F(x, d - y) c(y)` over `S⟨d⟩`. -/
theorem fixLast_actG_rot {m : ℕ} (c : S.Fn 0) (F : S.Fn (m+1)) (d : Fin (0+1) → VFType (M := M)) :
    (fixLast S (actG S c F) d).pull (permPointMap (S.extendVF d) (rotPerm m)) =
      (baseChangeFn (S.le_extendVF d) F).pull (reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)) *
        (baseChangeFn (S.le_extendVF d) c).pull (projLast (S.extendVF d) m) := by
  apply Fn.ext
  intro w
  -- notation, in the forms produced by `Fn.value_pull`
  have hSw : S.Le ((S.extendVF d).extendVF ((permPointMap (S.extendVF d) (rotPerm m)).toFun w)) :=
    Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF _)
  have P := snoc_le hSw ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0) ((S.extendVF d).extendVF_contains _)
    (((S.extendVF d).le_extendVF _).real (S.extendVF_contains d 0))
  have Q := Le.trans' P ((permPointMap (S.extendVF d) (rotPerm m)).le w)
  have pa : (headProj S m).toFun (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0)) =
      (projLast (S.extendVF d) m).toFun w := rot_head w (d 0)
  have pb : (shiftPointMap S m).toFun (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0)) =
      (reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)).toFun w := rot_shift w (d 0)
  have hG := Fn.value_mul (c.pull (headProj S m)) (F.pull (shiftPointMap S m))
    (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))
  have hcp := Fn.value_pull (headProj S m) c (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))
  have hfp := Fn.value_pull (shiftPointMap S m) F (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))
  have hF : krcExt Q (krcExt ((shiftPointMap S m).le (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0)))
        (F.value ((shiftPointMap S m).toFun (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))))) =
      ((baseChangeFn (S.le_extendVF d) F).pull (reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0))).value w := by
    have a1 := krcExt_comp ((shiftPointMap S m).le (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))) Q
      (F.value ((shiftPointMap S m).toFun (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))))
    have a3 := krcExt_value_congr S F pb
      (Le.trans' ((shiftPointMap S m).le (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))) Q)
      (Le.trans' (extendVF_mono (S.le_extendVF d) ((reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)).toFun w))
        ((reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)).le w))
    have a4 := value_baseChangeFn (S.le_extendVF d) F ((reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)).toFun w)
    have a5 := krcExt_comp (extendVF_mono (S.le_extendVF d) ((reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)).toFun w))
        ((reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)).le w)
        (F.value ((reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)).toFun w))
    have a6 := Fn.value_pull (reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)) (baseChangeFn (S.le_extendVF d) F) w
    exact a1.trans (a3.trans (a5.symm.trans
      ((congrArg (krcExt ((reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)).le w)) a4.symm).trans a6.symm)))
  have hc : krcExt Q (krcExt ((headProj S m).le (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0)))
        (c.value ((headProj S m).toFun (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))))) =
      ((baseChangeFn (S.le_extendVF d) c).pull (projLast (S.extendVF d) m)).value w := by
    have a1 := krcExt_comp ((headProj S m).le (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))) Q
      (c.value ((headProj S m).toFun (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))))
    have a3 := krcExt_value_congr S c pa
      (Le.trans' ((headProj S m).le (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0))) Q)
      (Le.trans' (extendVF_mono (S.le_extendVF d) ((projLast (S.extendVF d) m).toFun w))
        ((projLast (S.extendVF d) m).le w))
    have a4 := value_baseChangeFn (S.le_extendVF d) c ((projLast (S.extendVF d) m).toFun w)
    have a5 := krcExt_comp (extendVF_mono (S.le_extendVF d) ((projLast (S.extendVF d) m).toFun w))
        ((projLast (S.extendVF d) m).le w) (c.value ((projLast (S.extendVF d) m).toFun w))
    have a6 := Fn.value_pull (projLast (S.extendVF d) m) (baseChangeFn (S.le_extendVF d) c) w
    exact a1.trans (a3.trans (a5.symm.trans
      ((congrArg (krcExt ((projLast (S.extendVF d) m).le w)) a4.symm).trans a6.symm)))
  have h1 := Fn.value_pull (permPointMap (S.extendVF d) (rotPerm m)) (fixLast S (actG S c F) d) w
  have h2 := fixLast_value (actG S c F) d ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) P
  have h3 := krcExt_comp P ((permPointMap (S.extendVF d) (rotPerm m)).le w)
    ((actG S c F).value (Fin.snoc ((permPointMap (S.extendVF d) (rotPerm m)).toFun w) (d 0)))
  have h4 := Fn.value_mul ((baseChangeFn (S.le_extendVF d) F).pull (reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)))
    ((baseChangeFn (S.le_extendVF d) c).pull (projLast (S.extendVF d) m)) w
  refine h1.trans ((congrArg (krcExt ((permPointMap (S.extendVF d) (rotPerm m)).le w)) h2).trans (h3.trans ?_))
  refine Eq.trans ?_ h4.symm
  refine (congrArg (krcExt Q) (hG.trans (congrArg₂ (· * ·) hcp hfp))).trans ?_
  exact (map_mul (krcExt Q) _ _).trans ((mul_comm _ _).trans (congrArg₂ (· * ·) hF hc))

/-! ### `leb(G) = c * leb(F)` -/

theorem conv_fibre_value0 (f g : S.Fn 0) (a y : Fin (0+1) → VFType (M := M))
    (P1 : (S.extendVF y).Le ((S.extendVF a).extendVF y))
    (P2 : (S.extendVF (fun _ : Fin (0+1) => a 0 - y 0)).Le ((S.extendVF a).extendVF y)) :
    ((Fn.convIntegrand f g).fibre a).value y =
      krcExt P1 (f.value y) * krcExt P2 (g.value (fun _ : Fin (0+1) => a 0 - y 0)) := by
  have E := le_of_eq' (S.extendVF_cons a y).symm
  have hv := Fn.value_convIntegrand f g (Fin.cons (y 0) a)
  have h1 : (S.projFirst 0).toFun (Fin.cons (y 0) a) = y := Fn.projFirst_cons y a
  have h2 : (S.diffMap 0).toFun (Fin.cons (y 0) a) = (fun _ : Fin (0+1) => a 0 - y 0) := by
    rw [Fn.diffMap_cons y a]
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi; rfl
  calc ((Fn.convIntegrand f g).fibre a).value y
      = krcExt E ((Fn.convIntegrand f g).value (Fin.cons (y 0) a)) := fibre_value_eq_krcExt _ a y
    _ = krcExt E (krcExt ((S.projFirst 0).le _) (f.value ((S.projFirst 0).toFun (Fin.cons (y 0) a))) *
          krcExt ((S.diffMap 0).le _) (g.value ((S.diffMap 0).toFun (Fin.cons (y 0) a)))) := congrArg _ hv
    _ = krcExt E (krcExt ((S.projFirst 0).le _) (f.value ((S.projFirst 0).toFun (Fin.cons (y 0) a)))) *
          krcExt E (krcExt ((S.diffMap 0).le _) (g.value ((S.diffMap 0).toFun (Fin.cons (y 0) a)))) :=
        map_mul _ _ _
    _ = _ := congrArg₂ (· * ·) ((krcExt_comp _ E _).trans (krcExt_value_congr S f h1 _ _))
          ((krcExt_comp _ E _).trans (krcExt_value_congr S g h2 _ _))

/-- The fibre of the convolution integrand at `a` is `u · h(a - ·)` over `S⟨a⟩` (points `Fin (0+1)`). -/
theorem fibre_convIntegrand_eq0 (u h : S.Fn 0) (a : Fin (0+1) → VFType (M := M)) :
    (Fn.convIntegrand u h).fibre a =
      baseChangeFn (S.le_extendVF a) u *
        (baseChangeFn (S.le_extendVF a) h).pull (reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0)) := by
  apply Fn.ext
  intro y
  have hSy : S.Le ((S.extendVF a).extendVF y) := Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF y)
  have hay : (a 0).val ∈ ((S.extendVF a).extendVF y).base.real :=
    ((S.extendVF a).le_extendVF y).real (S.extendVF_contains a 0)
  have hyy : (y 0).val ∈ ((S.extendVF a).extendVF y).base.real := (S.extendVF a).extendVF_contains y 0
  have Q1 : (S.extendVF y).Le ((S.extendVF a).extendVF y) :=
    le_extendVF_of_le hSy y ((S.extendVF a).extendVF_contains y)
  have Q2 : (S.extendVF (fun _ : Fin (0+1) => a 0 - y 0)).Le ((S.extendVF a).extendVF y) :=
    le_extendVF_of_le hSy _ (fun _ => sub_mem_base _ hay hyy)
  have hρ : (reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0)).toFun y =
      (fun _ : Fin (0+1) => a 0 - y 0) := rfl
  have hv := Fn.value_mul (baseChangeFn (S.le_extendVF a) u)
    ((baseChangeFn (S.le_extendVF a) h).pull (reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0))) y
  calc ((Fn.convIntegrand u h).fibre a).value y
      = krcExt Q1 (u.value y) * krcExt Q2 (h.value (fun _ : Fin (0+1) => a 0 - y 0)) := conv_fibre_value0 u h a y Q1 Q2
    _ = krcExt (extendVF_mono (S.le_extendVF a) y) (u.value y) *
          krcExt ((reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0)).le y)
            (krcExt (extendVF_mono (S.le_extendVF a)
              ((reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0)).toFun y))
              (h.value ((reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0)).toFun y))) :=
        congrArg₂ (· * ·) rfl ((krcExt_value_congr S h hρ.symm _ _).trans (krcExt_comp _ _ _).symm)
    _ = (baseChangeFn (S.le_extendVF a) u).value y *
          krcExt ((reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0)).le y)
            ((baseChangeFn (S.le_extendVF a) h).value
              ((reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0)).toFun y)) :=
        congrArg₂ (· * ·) (value_baseChangeFn _ u y).symm (congrArg _ (value_baseChangeFn _ h _).symm)
    _ = _ := (congrArg (_ * ·) (Fn.value_pull _ _ y).symm).trans hv.symm

/-- **`leb_{(y, x)} c(y) F(x, d - y) = (c * leb F)(d)`.** -/
theorem lebIter_actG {m : ℕ} (c : S.Fn 0) (F : S.Fn (m+1)) :
    lebIter (m+2) (actG S c F) = Fn.conv c (lebIter (m+1) F) := by
  apply Fn.ext
  intro d
  have hH : lebIter (m+1) ((baseChangeFn (S.le_extendVF d) F).pull (reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)) *
        (baseChangeFn (S.le_extendVF d) c).pull (projLast (S.extendVF d) m)) =
      (Fn.convIntegrand c (lebIter (m+1) F)).fibre d := by
    rw [lebIter_mul_last, lebIter_pull_reflLast, lebIter_baseChange, mul_comm, fibre_convIntegrand_eq0]
  calc (lebIter (m+2) (actG S c F)).value d
      = (fixLast S (actG S c F) d).integral := lebIter_value_eq (m+1) _ d
    _ = ((fixLast S (actG S c F) d).pull (permPointMap (S.extendVF d) (rotPerm m))).integral :=
        (integral_pull_perm _ _ _).symm
    _ = ((baseChangeFn (S.le_extendVF d) F).pull (reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)) *
          (baseChangeFn (S.le_extendVF d) c).pull (projLast (S.extendVF d) m)).integral :=
        congrArg _ (fixLast_actG_rot c F d)
    _ = (lebIter (m+1) ((baseChangeFn (S.le_extendVF d) F).pull (reflLast (S.extendVF d) (d 0) (S.extendVF_contains d 0)) *
          (baseChangeFn (S.le_extendVF d) c).pull (projLast (S.extendVF d) m))).integral :=
        (integral_lebIter (m+1) _).symm
    _ = ((Fn.convIntegrand c (lebIter (m+1) F)).fibre d).integral := congrArg _ hH
    _ = _ := (Fn.value_conv _ _ d).symm

/-! ### The action of `fn^b(Ω)` on representatives -/

variable (S) in
/-- **`(c ⋆ F)(x, d) = 𝐪 ∫_y c(y) F(x, d - y)`**, the product of `c ∈ fn^b(Ω)` with the function
represented by `F` (normalized convolution of the values). -/
def actRep {m : ℕ} (c : S.Fn 0) (F : S.Fn (m+1)) : S.Fn (m+1) := S.q • Fn.headIntegral (actG S c F)

/-- **`leb(c ⋆ F) = c ⋆ leb(F)`.** -/
theorem lebIter_actRep {m : ℕ} (c : S.Fn 0) (F : S.Fn (m+1)) :
    lebIter (m+1) (actRep S c F) = mulOmegaFn S c (lebIter (m+1) F) := by
  rw [actRep, lebIter_smul, mulOmegaFn]
  exact congrArg (S.q • ·) (lebIter_actG c F)

theorem snoc_left_mem' {k : ℕ} (x : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)) :
    ∀ i, (x i).val ∈ (S.extendVF (@Fin.snoc (k+1) (fun _ => VFType (M := M)) x e)).base.real := fun i => by
  have := S.extendVF_contains (@Fin.snoc (k+1) (fun _ => VFType (M := M)) x e) i.castSucc
  rwa [Fin.snoc_castSucc] at this

theorem snoc_right_mem' {k : ℕ} (x : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)) :
    e.val ∈ (S.extendVF (@Fin.snoc (k+1) (fun _ => VFType (M := M)) x e)).base.real := by
  have := S.extendVF_contains (@Fin.snoc (k+1) (fun _ => VFType (M := M)) x e) (Fin.last _)
  rwa [Fin.snoc_last] at this

theorem snoc_mem' {k : ℕ} {U : Setting M} (x : Fin (k+1) → VFType (M := M)) (e : VFType (M := M))
    (hx : ∀ i, (x i).val ∈ U.base.real) (he : e.val ∈ U.base.real) :
    ∀ i, ((@Fin.snoc (k+1) (fun _ => VFType (M := M)) x e) i).val ∈ U.base.real := by
  intro i
  cases i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact he
  | cast j => rw [Fin.snoc_castSucc]; exact hx j

/-- A pull-back along a map that ignores the last coordinate is invariant in the last coordinate. -/
theorem LastInv.pull_ignoreLast {W : Set (VFType (M := M))} {k b : ℕ} (θ : S.VFPointMap k b)
    (hθ : ∀ x x' : Fin (k+1) → VFType (M := M), (∀ i : Fin k, x' i.castSucc = x i.castSucc) →
      θ.toFun x' = θ.toFun x) (F : S.Fn b) : LastInv S W (F.pull θ) := by
  intro x x' e _ hin _ h h'
  calc krcExt h ((F.pull θ).value x)
      = krcExt h (krcExt (θ.le x) (F.value (θ.toFun x))) := congrArg _ (Fn.value_pull θ F x)
    _ = krcExt (Le.trans' (θ.le x) h) (F.value (θ.toFun x)) := krcExt_comp _ _ _
    _ = krcExt (Le.trans' (θ.le x') h') (F.value (θ.toFun x')) := krcExt_value_congr S F (hθ x x' hin).symm _ _
    _ = krcExt h' (krcExt (θ.le x') (F.value (θ.toFun x'))) := (krcExt_comp _ _ _).symm
    _ = _ := congrArg _ (Fn.value_pull θ F x').symm

/-- A pull-back along a map compatible with shifts of the last coordinate preserves invariance. -/
theorem LastInv.pull_shift {W : Set (VFType (M := M))} {k k' : ℕ} (θ : S.VFPointMap k k')
    (hθ : ∀ (x x' : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)),
      (∀ i : Fin k, x' i.castSucc = x i.castSucc) → x' (Fin.last k) = x (Fin.last k) - e →
      (∀ i : Fin k', θ.toFun x' i.castSucc = θ.toFun x i.castSucc) ∧
        θ.toFun x' (Fin.last k') = θ.toFun x (Fin.last k') - e)
    {F : S.Fn k'} (hF : LastInv S W F) : LastInv S W (F.pull θ) := by
  intro x x' e he hin hlast h h'
  obtain ⟨hin', hlast'⟩ := hθ x x' e hin hlast
  have hxs : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem' x e)
  have hθx : ∀ i, (θ.toFun x i).val ∈ (S.extendVF (Fin.snoc x e)).base.real := fun i => hxs.real (θ.mem x i)
  have B : (S.extendVF (Fin.snoc (θ.toFun x) e)).Le (S.extendVF (Fin.snoc x e)) :=
    S.le_extendVF_of_mem _ _ (snoc_mem' _ e hθx (snoc_right_mem' x e))
  have h1 : (S.extendVF (θ.toFun x)).Le (S.extendVF (Fin.snoc (θ.toFun x) e)) :=
    S.le_extendVF_of_mem _ _ (snoc_left_mem' _ e)
  have h2 : (S.extendVF (θ.toFun x')).Le (S.extendVF (Fin.snoc (θ.toFun x) e)) := by
    apply S.le_extendVF_of_mem
    intro i
    cases i using Fin.lastCases with
    | last => rw [hlast']; exact sub_mem_base _ (snoc_left_mem' _ e _) (snoc_right_mem' _ e)
    | cast j => rw [hin' j]; exact snoc_left_mem' _ e _
  have key := congrArg (krcExt B) (hF (θ.toFun x) (θ.toFun x') e he hin' hlast' h1 h2)
  calc krcExt h ((F.pull θ).value x)
      = krcExt h (krcExt (θ.le x) (F.value (θ.toFun x))) := congrArg _ (Fn.value_pull _ _ x)
    _ = krcExt B (krcExt h1 (F.value (θ.toFun x))) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt B (krcExt h2 (F.value (θ.toFun x'))) := key
    _ = krcExt h' (krcExt (θ.le x') (F.value (θ.toFun x'))) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = _ := congrArg _ (Fn.value_pull _ _ x').symm

theorem headProj_ignoreLast {m : ℕ} (x x' : Fin (m+2+1) → VFType (M := M))
    (hin : ∀ i : Fin (m+2), x' i.castSucc = x i.castSucc) :
    (headProj S m).toFun x' = (headProj S m).toFun x := by
  funext _
  exact hin 0

theorem shiftPointMap_shift {m : ℕ} (x x' : Fin (m+2+1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin (m+2), x' i.castSucc = x i.castSucc) (hlast : x' (Fin.last (m+2)) = x (Fin.last (m+2)) - e) :
    (∀ i : Fin (m+1), (shiftPointMap S m).toFun x' i.castSucc = (shiftPointMap S m).toFun x i.castSucc) ∧
      (shiftPointMap S m).toFun x' (Fin.last (m+1)) = (shiftPointMap S m).toFun x (Fin.last (m+1)) - e := by
  refine ⟨fun i => ?_, ?_⟩
  · show shiftPt x' i.castSucc = shiftPt x i.castSucc
    simp only [shiftPt, Fin.lastCases_castSucc]
    rw [Fin.succ_castSucc]
    exact hin _
  · show shiftPt x' (Fin.last (m+1)) = shiftPt x (Fin.last (m+1)) - e
    simp only [shiftPt, Fin.lastCases_last]
    rw [hlast, show x' 0 = x 0 from hin 0]
    ring

theorem LastInv.actG {W : Set (VFType (M := M))} {m : ℕ} (c : S.Fn 0) {F : S.Fn (m+1)} (hF : LastInv S W F) :
    LastInv S W (actG S c F) :=
  LastInv.mul (LastInv.pull_ignoreLast _ (headProj_ignoreLast) c)
    (LastInv.pull_shift _ (shiftPointMap_shift) hF)

theorem LastInv.actRep {W : Set (VFType (M := M))} {m : ℕ} (c : S.Fn 0) {F : S.Fn (m+1)} (hF : LastInv S W F) :
    LastInv S W (actRep S c F) :=
  LastInv.smul (LastInv.headIntegral (LastInv.actG c hF)) S.q

theorem LastBound.actG {m : ℕ} {c : S.Fn 0} (hc : c.HasBoundedSupport) {F : S.Fn (m+1)} {γ : Values.Gamma (M := M)}
    (hF : LastBound γ F) : ∃ δ : Values.Gamma (M := M), LastBound δ (actG S c F) := by
  obtain ⟨β, hβ⟩ := hc
  obtain ⟨δ, hδ⟩ := exists_gamma_lt S (min β.val γ.val)
  refine ⟨δ, fun z hz => ?_⟩
  have hv := Fn.value_mul (c.pull (headProj S m)) (F.pull (shiftPointMap S m)) z
  show (c.pull (headProj S m) * F.pull (shiftPointMap S m)).value z = 0
  rw [hv, Fn.value_pull, Fn.value_pull]
  by_cases hc0 : c.value ((headProj S m).toFun z) = 0
  · rw [hc0, map_zero, zero_mul]
  · have hβz := hβ _ hc0 0
    have hF0 : F.value ((shiftPointMap S m).toFun z) = 0 := by
      apply hF
      intro hlt
      apply hz
      have h1 : β.val ≤ vval (z 0) := hβz
      have h2 : γ.val < vval (z (Fin.last (m+2)) - z 0) := by
        have : (shiftPointMap S m).toFun z (Fin.last (m+1)) = z (Fin.last (m+2)) - z 0 := by
          show shiftPt z (Fin.last (m+1)) = _
          simp only [shiftPt, Fin.lastCases_last]
        rw [← this]; exact hlt
      have h3 : min β.val γ.val ≤ vval (z (Fin.last (m+2))) := by
        rw [show z (Fin.last (m+2)) = (z (Fin.last (m+2)) - z 0) + z 0 by ring]
        exact le_vval_add (le_trans (min_le_right _ _) (le_of_lt h2)) (le_trans (min_le_left _ _) h1)
      exact lt_of_lt_of_le hδ h3
    have e0 : krcExt ((shiftPointMap S m).le z) (F.value ((shiftPointMap S m).toFun z)) = 0 :=
      (congrArg (krcExt ((shiftPointMap S m).le z)) hF0).trans (map_zero _)
    exact (congrArg (krcExt ((headProj S m).le z) (c.value ((headProj S m).toFun z)) * ·) e0).trans (mul_zero _)

theorem actRep_mem {m : ℕ} {c : S.Fn 0} (hc : c ∈ fnbOmega S) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) :
    actRep S c F ∈ intRepSubmodule S m := by
  obtain ⟨hinv, γ, hγ⟩ := hF
  obtain ⟨δ, hδ⟩ := LastBound.actG hc.2 hγ
  exact ⟨hinv.actRep c, δ, (hδ.headIntegral).smul S.q⟩

theorem actRep_add {m : ℕ} (c : S.Fn 0) (F G : S.Fn (m+1)) :
    actRep S c (F + G) = actRep S c F + actRep S c G := by
  unfold actRep actG
  rw [Fn.pull_add, mul_add, Fn.headIntegral_add, smul_add]

theorem actRep_smul {m : ℕ} (c : S.Fn 0) (r : S.KRC) (F : S.Fn (m+1)) :
    actRep S c (r • F) = r • actRep S c F := by
  unfold actRep actG
  rw [Fn.pull_smul, mul_smul_comm, headIntegral_smul, smul_comm]

variable (S) in
/-- `F ↦ c ⋆ F` on integrable representatives. -/
def actRepLin {m : ℕ} (c : fnbOmega S) : intRepSubmodule S m →ₗ[S.KRC] intRepSubmodule S m where
  toFun F := ⟨actRep S (c : S.Fn 0) F, actRep_mem c.2 F.2⟩
  map_add' F G := Subtype.ext (actRep_add (c : S.Fn 0) (F : S.Fn (m+1)) G)
  map_smul' r F := Subtype.ext (actRep_smul (c : S.Fn 0) r (F : S.Fn (m+1)))

variable (S) in
/-- **The product of `c ∈ fn^b(Ω)` with `f ∈ ifn(VF^{m+1})`** (Definition 3.8: the product is the
normalized convolution of the values). -/
def actIfn {m : ℕ} (c : fnbOmega S) : Ifn S m →ₗ[S.KRC] Ifn S m :=
  (oInvSubmodule S m).mapQ (oInvSubmodule S m) (actRepLin S c) (fun _ hF => LastInv.actRep (c : S.Fn 0) hF)

/-- **`∫ c f = [c] ∫ f`** (Proposition 3.9, `KCC`-linearity). -/
theorem integralIfn_act {m : ℕ} (c : fnbOmega S) (f : Ifn S m) :
    integralIfn (S := S) m (actIfn S c f) = kccMk S c * integralIfn (S := S) m f :=
  Submodule.Quotient.induction_on _ f fun F =>
    (congrArg (kccMk S) (Subtype.ext (lebIter_actRep (c : S.Fn 0) (F : S.Fn (m+1))))).trans
      (kccMk_mul S c (lebOmega m F)).symm

/-! ### The action descends to `KCC` -/

theorem ShiftInv.mul' {W : Set (VFType (M := M))} {k : ℕ} {u : Fin (k+1) → VFType (M := M)} {f g : S.Fn k}
    (hf : ShiftInv S W u f) (hg : ShiftInv S W u g) : ShiftInv S W u (f * g) := by
  intro x x' e he hx' h h'
  calc krcExt h ((f * g).value x) = krcExt h (f.value x * g.value x) := congrArg _ (Fn.value_mul f g x)
    _ = krcExt h (f.value x) * krcExt h (g.value x) := map_mul _ _ _
    _ = krcExt h' (f.value x') * krcExt h' (g.value x') := congrArg₂ (· * ·) (hf x x' e he hx' h h') (hg x x' e he hx' h h')
    _ = krcExt h' (f.value x' * g.value x') := (map_mul _ _ _).symm
    _ = _ := congrArg _ (Fn.value_mul f g x').symm

theorem ShiftInv.smul' {W : Set (VFType (M := M))} {k : ℕ} {u : Fin (k+1) → VFType (M := M)} {f : S.Fn k}
    (hf : ShiftInv S W u f) (r : S.KRC) : ShiftInv S W u (r • f) := by
  intro x x' e he hx' h h'
  calc krcExt h ((r • f).value x) = krcExt h (S.toPoint x r * f.value x) := congrArg _ (Fn.value_smul r f x)
    _ = krcExt h (S.toPoint x r) * krcExt h (f.value x) := map_mul _ _ _
    _ = krcExt h' (S.toPoint x' r) * krcExt h' (f.value x') :=
        congrArg₂ (· * ·) ((krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm) (hf x x' e he hx' h h')
    _ = krcExt h' (S.toPoint x' r * f.value x') := (map_mul _ _ _).symm
    _ = _ := congrArg _ (Fn.value_smul r f x').symm

/-- A pull-back along a map that is constant along the shift is shift invariant. -/
theorem ShiftInv.pull_const {W : Set (VFType (M := M))} {k b : ℕ} (u : Fin (k+1) → VFType (M := M))
    (θ : S.VFPointMap k b) (hθ : ∀ (x x' : Fin (k+1) → VFType (M := M)) (e : VFType (M := M)),
      (∀ j, x' j = x j + u j * e) → θ.toFun x' = θ.toFun x) (F : S.Fn b) : ShiftInv S W u (F.pull θ) := by
  intro x x' e _ hx' h h'
  calc krcExt h ((F.pull θ).value x)
      = krcExt h (krcExt (θ.le x) (F.value (θ.toFun x))) := congrArg _ (Fn.value_pull θ F x)
    _ = krcExt (Le.trans' (θ.le x) h) (F.value (θ.toFun x)) := krcExt_comp _ _ _
    _ = krcExt (Le.trans' (θ.le x') h') (F.value (θ.toFun x')) := krcExt_value_congr S F (hθ x x' e hx').symm _ _
    _ = krcExt h' (krcExt (θ.le x') (F.value (θ.toFun x'))) := (krcExt_comp _ _ _).symm
    _ = _ := congrArg _ (Fn.value_pull θ F x').symm

/-- `u = (-1, 0, …, 0, -1)` on `VF × VF^{m+1} × VF`. -/
def actShift (m : ℕ) : Fin (m+2+1) → VFType (M := M) :=
  Fin.cons (-1) (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (-1))

theorem actShift_mem (m : ℕ) : ∀ j, ((actShift (M := M) m) j).val ∈ S.base.real := by
  intro j
  cases j using Fin.cases with
  | zero => exact neg_mem_base S (one_mem_base S)
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      show ((@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (-1)) (Fin.last (m+1))).val ∈ _
      rw [Fin.snoc_last]; exact neg_mem_base S (one_mem_base S)
    | cast l =>
      show ((@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (-1)) l.castSucc).val ∈ _
      rw [Fin.snoc_castSucc]; exact zero_mem_base S

theorem headProj_shift {W : Set (VFType (M := M))} {m : ℕ} {c : S.Fn 0} (hc : IsInvariant S W c) :
    ShiftInv S W (actShift m) (c.pull (headProj S m)) := by
  intro x x' e he hx' h h'
  have h0 : x' 0 = x 0 - e := by rw [hx' 0]; show x 0 + (-1) * e = x 0 - e; ring
  let u : Fin (0+1) → VFType (M := M) := fun _ => x 0
  let u' : Fin (0+1) → VFType (M := M) := fun _ => x' 0
  have hxe : (x 0).val ∈ (S.extendVF (Fin.snoc x e)).base.real := snoc_left_mem' x e 0
  have hee : e.val ∈ (S.extendVF (Fin.snoc x e)).base.real := snoc_right_mem' x e
  have h1 : (S.extendVF u).Le (S.extendVF (Fin.snoc u e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem u e)
  have h2 : (S.extendVF u').Le (S.extendVF (Fin.snoc u e)) := S.le_extendVF_of_mem _ _ (fun _ => by
    show (x' 0).val ∈ _
    rw [h0]
    exact sub_mem_base _ (snoc_left_mem u e 0) (snoc_right_mem u e))
  have B : (S.extendVF (Fin.snoc u e)).Le (S.extendVF (Fin.snoc x e)) :=
    S.le_extendVF_of_mem _ _ (snoc_mem u e (fun _ => hxe) hee)
  have key := congrArg (krcExt B) (hc u u' e he (fun i => i.elim0) h0 h1 h2)
  calc krcExt h ((c.pull (headProj S m)).value x)
      = krcExt h (krcExt ((headProj S m).le x) (c.value u)) := congrArg _ (Fn.value_pull _ _ x)
    _ = krcExt B (krcExt h1 (c.value u)) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt B (krcExt h2 (c.value u')) := key
    _ = krcExt h' (krcExt ((headProj S m).le x') (c.value u')) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = _ := congrArg _ (Fn.value_pull _ _ x').symm

theorem shiftPointMap_const {m : ℕ} (x x' : Fin (m+2+1) → VFType (M := M)) (e : VFType (M := M))
    (hx' : ∀ j, x' j = x j + actShift m j * e) : (shiftPointMap S m).toFun x' = (shiftPointMap S m).toFun x := by
  funext i
  show shiftPt x' i = shiftPt x i
  cases i using Fin.lastCases with
  | last =>
    simp only [shiftPt, Fin.lastCases_last]
    rw [hx' (Fin.last (m+2)), hx' 0]
    have a1 : actShift (M := M) m (Fin.last (m+2)) = -1 := by
      show (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (-1)) (Fin.last (m+1)) = -1
      rw [Fin.snoc_last]
    have a0 : actShift (M := M) m 0 = -1 := rfl
    rw [a1, a0]; ring
  | cast j =>
    simp only [shiftPt, Fin.lastCases_castSucc]
    rw [hx' (j.castSucc.succ)]
    have a : actShift (M := M) m j.castSucc.succ = 0 := by
      show (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (-1)) j.castSucc = 0
      rw [Fin.snoc_castSucc]
    rw [a, zero_mul, add_zero]

theorem ShiftInv.toLastInv {W : Set (VFType (M := M))} {m : ℕ} {f : S.Fn (m+1)}
    (hf : ShiftInv S W (Fin.tail (actShift m)) f) : LastInv S W f := by
  intro x x' e he hin hlast h h'
  refine hf x x' e he (fun j => ?_) h h'
  cases j using Fin.lastCases with
  | last =>
    show x' (Fin.last (m+1)) = x (Fin.last (m+1)) +
      (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (-1)) (Fin.last (m+1)) * e
    rw [Fin.snoc_last, hlast]; ring
  | cast l =>
    show x' l.castSucc = x l.castSucc + (@Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun _ => 0) (-1)) l.castSucc * e
    rw [Fin.snoc_castSucc, zero_mul, add_zero]; exact hin l

/-- If `c ∈ fn^b(VF/𝒪)` then `c ⋆ F` represents `0` for every `F`. -/
theorem actRep_ooInv {m : ℕ} {c : S.Fn 0} (hc : IsInvariant S OOset c) (F : S.Fn (m+1)) :
    LastInv S OOset (actRep S c F) := by
  have hG : ShiftInv S OOset (actShift m) (actG S c F) :=
    ShiftInv.mul' (headProj_shift hc) (ShiftInv.pull_const _ _ shiftPointMap_const F)
  exact ShiftInv.toLastInv ((ShiftInv.headIntegral (actShift_mem (S := S) m) hG).smul' S.q)

theorem actRep_add_left {m : ℕ} (c c' : S.Fn 0) (F : S.Fn (m+1)) :
    actRep S (c + c') F = actRep S c F + actRep S c' F := by
  unfold actRep actG
  rw [Fn.pull_add, add_mul, Fn.headIntegral_add, smul_add]

theorem actRep_smul_left {m : ℕ} (r : S.KRC) (c : S.Fn 0) (F : S.Fn (m+1)) :
    actRep S (r • c) F = r • actRep S c F := by
  unfold actRep actG
  rw [Fn.pull_smul, smul_mul_assoc, headIntegral_smul, smul_comm]

variable (S) in
/-- `c ↦ (f ↦ c f)`, `KRC`-linear in `c`. -/
def actIfnLin (m : ℕ) : fnbOmega S →ₗ[S.KRC] (Ifn S m →ₗ[S.KRC] Ifn S m) where
  toFun c := actIfn S c
  map_add' c c' := LinearMap.ext fun f => Submodule.Quotient.induction_on _ f fun F =>
    congrArg (Submodule.Quotient.mk (p := oInvSubmodule S m))
      (Subtype.ext (actRep_add_left (c : S.Fn 0) c' (F : S.Fn (m+1))))
  map_smul' r c := LinearMap.ext fun f => Submodule.Quotient.induction_on _ f fun F =>
    congrArg (Submodule.Quotient.mk (p := oInvSubmodule S m))
      (Subtype.ext (actRep_smul_left r (c : S.Fn 0) (F : S.Fn (m+1))))

variable (S) in
/-- **The action of `KCC` on `ifn(VF^{m+1})`**: `[c] f`, well defined since `c ⋆ F` represents `0`
when `c ∈ fn^b(VF/𝒪)` (`actRep_ooInv`). -/
def actKCC (m : ℕ) : KCC S →ₗ[S.KRC] (Ifn S m →ₗ[S.KRC] Ifn S m) :=
  (fnbVFOin S).liftQ (actIfnLin S m) (fun c hc => LinearMap.ext fun f =>
    Submodule.Quotient.induction_on _ f fun F =>
      (Submodule.Quotient.mk_eq_zero (oInvSubmodule S m)).mpr (actRep_ooInv hc.1 (F : S.Fn (m+1))))

/-- **Proposition 3.9, `KCC`-linearity**: `∫ x f = x ∫ f` for `x ∈ KCC`, `f ∈ ifn(VF^{m+1})`. -/
theorem integralIfn_actKCC {m : ℕ} (x : KCC S) (f : Ifn S m) :
    integralIfn (S := S) m (actKCC S m x f) = x * integralIfn (S := S) m f :=
  Submodule.Quotient.induction_on _ x fun c => integralIfn_act c f

end FourierSection3
