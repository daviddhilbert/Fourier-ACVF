import FourierSection3.KCCAlgebra

/-!
# Slices at a fixed last coordinate, permutations and Fubini for `leb`

For `F` on `VF^{m+1} × VF` and a point `d`, the slice `F_d = F(·, d)` over `S⟨d⟩` is the pull-back
of the base change of `F` along `x ↦ (x, d)` (`fixLast`). Then `leb(F)(d) = ∫ F_d`
(`lebIter_value_eq`): Section 2's head integrals compute fibrewise integrals one coordinate at a
time, and the slice of a head integral is the head integral of the slice. Consequently `leb` is
invariant under permutations of the integrated coordinates and under translations of them by
definable vectors.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (PresentedSet pointSpace RawFun rawProj)
open IntegrationInACVF.Section6 IntegrationInACVF.Section7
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

/-- The codes of `(z, ρ) ↦ ((z, c), ρ)`. -/
def snocCodes (c : VFType (M := M)) (z : Fin N ⊕ Fin a → M) : Fin (N+1) ⊕ Fin a → M :=
  Sum.elim (fun i => Fin.lastCases c.val (fun j => z (.inl j)) i) (fun l => z (.inr l))

/-- **`(z, ρ) ↦ ((z, c), ρ)`**, definable over any set containing `c`. -/
def snocMap (c : VFType (M := M)) (Sx : Set M) (hc : c.val ∈ Sx) :
    Map (PresentedSet.univ (pointSpace (M := M) N a) Sx) (PresentedSet.univ (pointSpace (M := M) (N+1) a) Sx) :=
  Map.ofCodes _
    (fun q => (Fin.snoc (fun i => (show VF (M := M) from q.1 i)) c, q.2))
    (snocCodes c)
    (by
      intro i
      cases i with
      | inl i =>
        cases i using Fin.lastCases with
        | last =>
          simp only [snocCodes, Sum.elim_inl, Fin.lastCases_last]
          exact RawFun.const' hc
        | cast j =>
          simp only [snocCodes, Sum.elim_inl, Fin.lastCases_castSucc]
          exact rawProj (α := Fin N ⊕ Fin a) Sx (Sum.inl j)
      | inr i => exact rawProj (α := Fin N ⊕ Fin a) Sx (Sum.inr i))
    (by
      intro q
      refine ⟨fun i => ?_, fun i => q.property.2 i⟩
      cases i using Fin.lastCases with
      | last =>
        simp only [snocCodes, Sum.elim_inl, Function.comp_apply, Fin.lastCases_last]
        exact c.property
      | cast j =>
        simp only [snocCodes, Sum.elim_inl, Function.comp_apply, Fin.lastCases_castSucc]
        exact q.property.1 j)
    (by
      intro q
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      cases i using Fin.lastCases with
      | last => simp [snocCodes]
      | cast j => simp [snocCodes])

end PointMaps

variable (S : Setting M)

/-- **`x ↦ (x, c)`** as a VF point map, `c` a point of the base. -/
def snocPointMap {m : ℕ} (c : VFType (M := M)) (hc : c.val ∈ S.base.real) : S.VFPointMap m (m+1) where
  toFun z := Fin.snoc z c
  map _ := snocMap c S.base.real hc
  map_val _ _ := rfl
  mem z i := by
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact (S.le_extendVF z).real hc
    | cast j => rw [Fin.snoc_castSucc]; exact S.extendVF_contains z j

/-- **The slice `F_d = F(·, d)`** of `F` on `VF^{m+1} × VF`, a function on `VF^{m+1}` over `S⟨d⟩`. -/
def fixLast {m : ℕ} (F : S.Fn (m+1)) (d : Fin (0+1) → VFType (M := M)) : (S.extendVF d).Fn m :=
  (baseChangeFn (S.le_extendVF d) F).pull (snocPointMap (S.extendVF d) (d 0) (S.extendVF_contains d 0))

variable {S}

theorem fixLast_value {m : ℕ} (F : S.Fn (m+1)) (d : Fin (0+1) → VFType (M := M)) (z : Fin (m+1) → VFType (M := M))
    (h : (S.extendVF (Fin.snoc z (d 0))).Le ((S.extendVF d).extendVF z)) :
    (fixLast S F d).value z = krcExt h (F.value (Fin.snoc z (d 0))) :=
  (Fn.value_pull _ _ z).trans ((congrArg _ (value_baseChangeFn _ _ _)).trans (krcExt_comp _ _ _))

/-- `S⟨(z, c)⟩ ≤ U` when the coordinates lie in `U`. -/
theorem snoc_le {U : Setting M} (hSU : S.Le U) {k : ℕ} (z : Fin (k+1) → VFType (M := M)) (c : VFType (M := M))
    (hz : ∀ i, (z i).val ∈ U.base.real) (hc : c.val ∈ U.base.real) :
    (S.extendVF (@Fin.snoc (k+1) (fun _ => VFType (M := M)) z c)).Le U :=
  le_extendVF_of_le hSU _ (snoc_mem z c hz hc)

theorem cons_eq_snoc (y : Fin (0+1) → VFType (M := M)) (d : Fin (0+1) → VFType (M := M)) :
    @Fin.cons (0+1) (fun _ => VFType (M := M)) (y 0) d = @Fin.snoc (0+1) (fun _ => VFType (M := M)) y (d 0) := by
  funext i
  fin_cases i <;> rfl

theorem cons_snoc_pt {k : ℕ} (a b : VFType (M := M)) (x : Fin (k+1) → VFType (M := M)) :
    @Fin.cons (k+1+1) (fun _ => VFType (M := M)) a (@Fin.snoc (k+1) (fun _ => VFType (M := M)) x b) =
      @Fin.snoc (k+1+1) (fun _ => VFType (M := M)) (@Fin.cons (k+1) (fun _ => VFType (M := M)) a x) b :=
  Fin.cons_snoc_eq_snoc_cons a x b

theorem fibre_eq_fixLast (F : S.Fn 1) (d : Fin (0+1) → VFType (M := M)) : F.fibre d = fixLast S F d := by
  apply Fn.ext
  intro y
  have hSy : S.Le ((S.extendVF d).extendVF y) := Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF y)
  have P := snoc_le hSy y (d 0) ((S.extendVF d).extendVF_contains y)
    (((S.extendVF d).le_extendVF y).real (S.extendVF_contains d 0))
  have h1 := fibre_value_eq_krcExt F d y
  have h3 := fixLast_value F d y P
  have h2 := krcExt_value_congr S F (cons_eq_snoc y d) (le_of_eq' ((S.extendVF_cons d y).symm)) P
  rw [h1, h3]
  exact h2

/-- **The slice of a head integral is the head integral of the slice.** -/
theorem headIntegral_fixLast {m : ℕ} (F : S.Fn (m+2)) (d : Fin (0+1) → VFType (M := M)) :
    fixLast S (Fn.headIntegral F) d = Fn.headIntegral (fixLast S F d) := by
  apply Fn.ext
  intro x
  have hSx : S.Le ((S.extendVF d).extendVF x) := Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF x)
  have hd : (d 0).val ∈ ((S.extendVF d).extendVF x).base.real :=
    ((S.extendVF d).le_extendVF x).real (S.extendVF_contains d 0)
  have P := snoc_le hSx x (d 0) ((S.extendVF d).extendVF_contains x) hd
  have hfib : (fixLast S F d).fibre x = baseChangeFn P (F.fibre (Fin.snoc x (d 0))) := by
    apply Fn.ext
    intro y
    have Q : (S.extendVF (Fin.snoc (Fin.cons (y 0) x) (d 0))).Le
        ((S.extendVF d).extendVF (Fin.cons (y 0) x)) :=
      snoc_le (Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF _)) _ (d 0)
        ((S.extendVF d).extendVF_contains _) (((S.extendVF d).le_extendVF _).real (S.extendVF_contains d 0))
    calc ((fixLast S F d).fibre x).value y
        = krcExt (le_of_eq' ((S.extendVF d).extendVF_cons x y).symm)
            ((fixLast S F d).value (Fin.cons (y 0) x)) := fibre_value_eq_krcExt _ x y
      _ = krcExt (le_of_eq' ((S.extendVF d).extendVF_cons x y).symm)
            (krcExt Q (F.value (Fin.snoc (Fin.cons (y 0) x) (d 0)))) := congrArg _ (fixLast_value F d _ Q)
      _ = krcExt (Le.trans' (le_of_eq' (S.extendVF_cons (Fin.snoc x (d 0)) y).symm)
              (extendVF_mono P y)) (F.value (Fin.cons (y 0) (Fin.snoc x (d 0)))) :=
          (krcExt_comp _ _ _).trans (krcExt_value_congr S F (cons_snoc_pt (y 0) (d 0) x).symm _ _)
      _ = krcExt (extendVF_mono P y) (krcExt (le_of_eq' (S.extendVF_cons (Fin.snoc x (d 0)) y).symm)
              (F.value (Fin.cons (y 0) (Fin.snoc x (d 0))))) := (krcExt_comp _ _ _).symm
      _ = krcExt (extendVF_mono P y) ((F.fibre (Fin.snoc x (d 0))).value y) :=
          congrArg _ (fibre_value_eq_krcExt F _ y).symm
      _ = _ := (value_baseChangeFn P _ y).symm
  calc (fixLast S (Fn.headIntegral F) d).value x
      = krcExt P ((Fn.headIntegral F).value (Fin.snoc x (d 0))) := fixLast_value _ d x P
    _ = krcExt P ((F.fibre (Fin.snoc x (d 0))).integral) := congrArg _ (Fn.value_headIntegral F _)
    _ = (baseChangeFn P (F.fibre (Fin.snoc x (d 0)))).integral := (integral_baseChangeFn P _).symm
    _ = ((fixLast S F d).fibre x).integral := congrArg _ hfib.symm
    _ = _ := (Fn.value_headIntegral _ x).symm

/-- **Fubini for `leb`**: `leb(F)(d) = ∫ F(·, d)` over `S⟨d⟩`. -/
theorem lebIter_value_eq : ∀ (m : ℕ) {T : Setting M} (F : T.Fn (m+1)) (d : Fin (0+1) → VFType (M := M)),
    (lebIter (m+1) F).value d = (fixLast T F d).integral
  | 0, _, F, d => (Fn.value_headIntegral F d).trans (congrArg Fn.integral (fibre_eq_fixLast F d))
  | m+1, _, F, d => (lebIter_value_eq m (Fn.headIntegral F) d).trans
      ((congrArg Fn.integral (headIntegral_fixLast F d)).trans (Fn.integral_headIntegral _))

/-! ### Permutations and translations of the integrated coordinates -/

/-- A permutation of `Fin (m+1)` extended to `Fin (m+2)` by fixing the last point. -/
def liftPerm {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) : Equiv.Perm (Fin (m+2)) where
  toFun := Fin.lastCases (Fin.last (m+1)) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last (m+1)) (fun i => (σ.symm i).castSucc)
  left_inv i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simp

theorem snoc_comp_liftPerm {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) (z : Fin (m+1) → VFType (M := M))
    (c : VFType (M := M)) :
    (@Fin.snoc (m+1) (fun _ => VFType (M := M)) z c) ∘ (liftPerm σ) = @Fin.snoc (m+1) (fun _ => VFType (M := M)) (z ∘ σ) c := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [liftPerm]
  | cast j => simp [liftPerm]

theorem fixLast_pull_perm {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) (F : S.Fn (m+1)) (d : Fin (0+1) → VFType (M := M)) :
    fixLast S (F.pull (permPointMap S (liftPerm σ))) d = (fixLast S F d).pull (permPointMap (S.extendVF d) σ) := by
  apply Fn.ext
  intro z
  have hSz : S.Le ((S.extendVF d).extendVF z) := Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF z)
  have hd : (d 0).val ∈ ((S.extendVF d).extendVF z).base.real :=
    ((S.extendVF d).le_extendVF z).real (S.extendVF_contains d 0)
  have P := snoc_le hSz z (d 0) ((S.extendVF d).extendVF_contains z) hd
  have hSz' : S.Le ((S.extendVF d).extendVF (z ∘ σ)) := Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF _)
  have P' := snoc_le hSz' (z ∘ σ) (d 0) ((S.extendVF d).extendVF_contains _)
    (((S.extendVF d).le_extendVF _).real (S.extendVF_contains d 0))
  calc (fixLast S (F.pull (permPointMap S (liftPerm σ))) d).value z
      = krcExt P ((F.pull (permPointMap S (liftPerm σ))).value (Fin.snoc z (d 0))) := fixLast_value _ d z P
    _ = krcExt P (krcExt ((permPointMap S (liftPerm σ)).le _)
          (F.value ((permPointMap S (liftPerm σ)).toFun (Fin.snoc z (d 0))))) := congrArg _ (Fn.value_pull _ _ _)
    _ = krcExt (Le.trans' P' ((permPointMap (S.extendVF d) σ).le z)) (F.value (Fin.snoc (z ∘ σ) (d 0))) :=
        (krcExt_comp _ _ _).trans (krcExt_value_congr S F (snoc_comp_liftPerm σ z (d 0)) _ _)
    _ = krcExt ((permPointMap (S.extendVF d) σ).le z) (krcExt P' (F.value (Fin.snoc (z ∘ σ) (d 0)))) :=
        (krcExt_comp _ _ _).symm
    _ = krcExt ((permPointMap (S.extendVF d) σ).le z) ((fixLast S F d).value (z ∘ σ)) :=
        congrArg _ (fixLast_value F d _ P').symm
    _ = _ := (Fn.value_pull _ _ z).symm

/-- **`leb` is invariant under permutations of the integrated coordinates.** -/
theorem lebIter_pull_perm {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) (F : S.Fn (m+1)) :
    lebIter (m+1) (F.pull (permPointMap S (liftPerm σ))) = lebIter (m+1) F := by
  apply Fn.ext
  intro d
  rw [lebIter_value_eq, lebIter_value_eq, fixLast_pull_perm, integral_pull_perm]

theorem snoc_sub_pt {m : ℕ} (z c : Fin (m+1) → VFType (M := M)) (b : VFType (M := M)) :
    (fun i => affScalar false ((@Fin.snoc (m+1) (fun _ => VFType (M := M)) c 0) i)
        ((@Fin.snoc (m+1) (fun _ => VFType (M := M)) z b) i)) =
      @Fin.snoc (m+1) (fun _ => VFType (M := M)) (fun i => affScalar false (c i) (z i)) b := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [affScalar]
  | cast j => simp

theorem snoc_zero_mem {m : ℕ} (c : Fin (m+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ S.base.real) :
    ∀ i, ((@Fin.snoc (m+1) (fun _ => VFType (M := M)) c 0) i).val ∈ S.base.real := fun i => by
  cases i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact zero_mem_base S
  | cast j => rw [Fin.snoc_castSucc]; exact hc j

theorem fixLast_pull_aff {m : ℕ} (c : Fin (m+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ S.base.real)
    (F : S.Fn (m+1)) (d : Fin (0+1) → VFType (M := M)) :
    fixLast S (F.pull (affVFPointMap S false (Fin.snoc c 0) (snoc_zero_mem c hc))) d =
      (fixLast S F d).pull (affVFPointMap (S.extendVF d) false c (fun i => (S.le_extendVF d).real (hc i))) := by
  apply Fn.ext
  intro z
  have hSz : S.Le ((S.extendVF d).extendVF z) := Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF z)
  have hd : (d 0).val ∈ ((S.extendVF d).extendVF z).base.real :=
    ((S.extendVF d).le_extendVF z).real (S.extendVF_contains d 0)
  have P := snoc_le hSz z (d 0) ((S.extendVF d).extendVF_contains z) hd
  have hSz' : S.Le ((S.extendVF d).extendVF (fun i => affScalar false (c i) (z i))) :=
    Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF _)
  have P' := snoc_le hSz' (fun i => affScalar false (c i) (z i)) (d 0) ((S.extendVF d).extendVF_contains _)
    (((S.extendVF d).le_extendVF _).real (S.extendVF_contains d 0))
  calc (fixLast S (F.pull (affVFPointMap S false (Fin.snoc c 0) (snoc_zero_mem c hc))) d).value z
      = krcExt P ((F.pull (affVFPointMap S false (Fin.snoc c 0) (snoc_zero_mem c hc))).value (Fin.snoc z (d 0))) :=
        fixLast_value _ d z P
    _ = krcExt P (krcExt ((affVFPointMap S false (Fin.snoc c 0) (snoc_zero_mem c hc)).le _)
          (F.value ((affVFPointMap S false (Fin.snoc c 0) (snoc_zero_mem c hc)).toFun (Fin.snoc z (d 0))))) :=
        congrArg _ (Fn.value_pull _ _ _)
    _ = krcExt (Le.trans' P' ((affVFPointMap (S.extendVF d) false c (fun i => (S.le_extendVF d).real (hc i))).le z))
          (F.value (Fin.snoc (fun i => affScalar false (c i) (z i)) (d 0))) :=
        (krcExt_comp _ _ _).trans (krcExt_value_congr S F (snoc_sub_pt z c (d 0)) _ _)
    _ = krcExt ((affVFPointMap (S.extendVF d) false c (fun i => (S.le_extendVF d).real (hc i))).le z)
          (krcExt P' (F.value (Fin.snoc (fun i => affScalar false (c i) (z i)) (d 0)))) := (krcExt_comp _ _ _).symm
    _ = krcExt ((affVFPointMap (S.extendVF d) false c (fun i => (S.le_extendVF d).real (hc i))).le z)
          ((fixLast S F d).value (fun i => affScalar false (c i) (z i))) := congrArg _ (fixLast_value F d _ P').symm
    _ = _ := (Fn.value_pull _ _ z).symm

/-- **`leb` is invariant under translations of the integrated coordinates** by points of the base. -/
theorem lebIter_pull_aff {m : ℕ} (c : Fin (m+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ S.base.real)
    (F : S.Fn (m+1)) :
    lebIter (m+1) (F.pull (affVFPointMap S false (Fin.snoc c 0) (snoc_zero_mem c hc))) = lebIter (m+1) F := by
  apply Fn.ext
  intro d
  rw [lebIter_value_eq, lebIter_value_eq, fixLast_pull_aff c hc, integral_pull_aff]

theorem fixLast_mul_last {m : ℕ} (F : S.Fn (m+1)) (k : S.Fn 0) (d : Fin (0+1) → VFType (M := M)) :
    fixLast S (F * k.pull (projLast S m)) d = k.value d • fixLast S F d := by
  apply Fn.ext
  intro z
  have hSz : S.Le ((S.extendVF d).extendVF z) := Le.trans' (S.le_extendVF d) ((S.extendVF d).le_extendVF z)
  have hd : (d 0).val ∈ ((S.extendVF d).extendVF z).base.real :=
    ((S.extendVF d).le_extendVF z).real (S.extendVF_contains d 0)
  have P := snoc_le hSz z (d 0) ((S.extendVF d).extendVF_contains z) hd
  have hpt : (projLast S m).toFun (Fin.snoc z (d 0)) = d := by
    funext i
    rw [fin1_eq_zero i]
    show (Fin.snoc z (d 0) : Fin (m+2) → VFType (M := M)) (Fin.last (m+1)) = d 0
    rw [Fin.snoc_last]
  have hv := Fn.value_mul F (k.pull (projLast S m)) (Fin.snoc z (d 0))
  calc (fixLast S (F * k.pull (projLast S m)) d).value z
      = krcExt P ((F * k.pull (projLast S m)).value (Fin.snoc z (d 0))) := fixLast_value _ d z P
    _ = krcExt P (F.value (Fin.snoc z (d 0)) * krcExt ((projLast S m).le _)
          (k.value ((projLast S m).toFun (Fin.snoc z (d 0))))) :=
        congrArg _ (hv.trans (congrArg (_ * ·) (Fn.value_pull _ _ _)))
    _ = krcExt P (F.value (Fin.snoc z (d 0))) * krcExt P (krcExt ((projLast S m).le _)
          (k.value ((projLast S m).toFun (Fin.snoc z (d 0))))) := map_mul _ _ _
    _ = (fixLast S F d).value z * (S.extendVF d).toPoint z (k.value d) :=
        congrArg₂ (· * ·) (fixLast_value F d z P).symm
          ((krcExt_comp _ _ _).trans (krcExt_value_congr S k hpt _ _))
    _ = _ := (mul_comm _ _).trans (Fn.value_smul _ _ z).symm

/-- **A factor depending only on the last coordinate leaves `leb`.** -/
theorem lebIter_mul_last {m : ℕ} (F : S.Fn (m+1)) (k : S.Fn 0) :
    lebIter (m+1) (F * k.pull (projLast S m)) = lebIter (m+1) F * k := by
  apply Fn.ext
  intro d
  calc (lebIter (m+1) (F * k.pull (projLast S m))).value d
      = (fixLast S (F * k.pull (projLast S m)) d).integral := lebIter_value_eq m _ d
    _ = (k.value d • fixLast S F d).integral := congrArg _ (fixLast_mul_last F k d)
    _ = k.value d * (fixLast S F d).integral := Fn.integral_smul _ _
    _ = (lebIter (m+1) F).value d * k.value d :=
        (mul_comm _ _).trans (congrArg (· * _) (lebIter_value_eq m F d).symm)
    _ = _ := (Fn.value_mul _ _ d).symm

end FourierSection3
