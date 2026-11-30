import FourierSection3.IteratedIntegrals

/-!
# Change of variables on `ifn` for permutations and translations (partial)

A VF point map `θ` of `VF^{m+1} × VF` that fixes the last coordinate `d` and whose first `m+1`
coordinates depend only on the first `m+1` coordinates preserves `𝔐`- and `𝒪`-invariance in `d` and
bounds of the support in `d` (`LastInv.pull_init`, `LastBound.pull_init`). For a permutation of the
integrated coordinates and for a translation of them by a point of `VF(S)^{m+1}` (Jacobian `±1`),
`leb` is unchanged (`lebIter_pull_perm`, `lebIter_pull_aff`), so the integral on `ifn(VF^{m+1})` is
invariant (`integralIfn_perm`, `integralIfn_aff`).

The change of variables after Proposition 3.11 for an arbitrary definable bijection `φ` needs the Jacobian
transform of Section 2 over the bases `S⟨d⟩`, i.e. the base change of a `Γ`-definable VF bijection
and of its Jacobian; this is not available in Section 2 or upstream and is recorded as open.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-- `θ` fixes the last coordinate and acts on the others independently of it. -/
structure InitMap {m : ℕ} (θ : S.VFPointMap (m+1) (m+1)) : Prop where
  last : ∀ x, θ.toFun x (Fin.last (m+1)) = x (Fin.last (m+1))
  init : ∀ x x' : Fin (m+2) → VFType (M := M), (∀ i : Fin (m+1), x' i.castSucc = x i.castSucc) →
    ∀ i : Fin (m+1), θ.toFun x' i.castSucc = θ.toFun x i.castSucc

theorem LastInv.pull_init {W : Set (VFType (M := M))} {m : ℕ} {θ : S.VFPointMap (m+1) (m+1)} (hθ : InitMap θ)
    {F : S.Fn (m+1)} (hF : LastInv S W F) : LastInv S W (F.pull θ) := by
  intro x x' e he hin hlast h h'
  have hxs : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem x e)
  have hθx : ∀ i, (θ.toFun x i).val ∈ (S.extendVF (Fin.snoc x e)).base.real := fun i => hxs.real (θ.mem x i)
  have B : (S.extendVF (Fin.snoc (θ.toFun x) e)).Le (S.extendVF (Fin.snoc x e)) :=
    S.le_extendVF_of_mem _ _ (snoc_mem _ e hθx (snoc_right_mem x e))
  have h1 : (S.extendVF (θ.toFun x)).Le (S.extendVF (Fin.snoc (θ.toFun x) e)) :=
    S.le_extendVF_of_mem _ _ (snoc_left_mem _ e)
  have hin' := hθ.init x x' hin
  have hlast' : θ.toFun x' (Fin.last (m+1)) = θ.toFun x (Fin.last (m+1)) - e := by
    rw [hθ.last, hθ.last, hlast]
  have h2 : (S.extendVF (θ.toFun x')).Le (S.extendVF (Fin.snoc (θ.toFun x) e)) := by
    apply S.le_extendVF_of_mem
    intro i
    cases i using Fin.lastCases with
    | last => rw [hlast']; exact sub_mem_base _ (snoc_left_mem _ e _) (snoc_right_mem _ e)
    | cast j => rw [hin' j]; exact snoc_left_mem _ e _
  have key := congrArg (krcExt B) (hF (θ.toFun x) (θ.toFun x') e he hin' hlast' h1 h2)
  calc krcExt h ((F.pull θ).value x)
      = krcExt h (krcExt (θ.le x) (F.value (θ.toFun x))) := congrArg _ (Fn.value_pull _ _ x)
    _ = krcExt B (krcExt h1 (F.value (θ.toFun x))) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt B (krcExt h2 (F.value (θ.toFun x'))) := key
    _ = krcExt h' (krcExt (θ.le x') (F.value (θ.toFun x'))) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = _ := congrArg _ (Fn.value_pull _ _ x').symm

theorem LastBound.pull_init {γ : Values.Gamma (M := M)} {m : ℕ} {θ : S.VFPointMap (m+1) (m+1)} (hθ : InitMap θ)
    {F : S.Fn (m+1)} (hF : LastBound γ F) : LastBound γ (F.pull θ) := fun x hx => by
  rw [Fn.value_pull, hF (θ.toFun x) (by rw [hθ.last]; exact hx), map_zero]

theorem pull_init_mem {m : ℕ} {θ : S.VFPointMap (m+1) (m+1)} (hθ : InitMap θ) {F : S.Fn (m+1)}
    (hF : F ∈ intRepSubmodule S m) : F.pull θ ∈ intRepSubmodule S m := by
  obtain ⟨hinv, γ, hγ⟩ := hF
  exact ⟨hinv.pull_init hθ, γ, hγ.pull_init hθ⟩

/-- Pulling back along `θ` on `ifn(VF^{m+1})`. -/
def pullIfn {m : ℕ} (θ : S.VFPointMap (m+1) (m+1)) (hθ : InitMap θ) : Ifn S m →ₗ[S.KRC] Ifn S m :=
  (oInvSubmodule S m).mapQ (oInvSubmodule S m)
    { toFun := fun F => ⟨(F : S.Fn (m+1)).pull θ, pull_init_mem hθ F.2⟩
      map_add' := fun F G => Subtype.ext (Fn.pull_add θ _ _)
      map_smul' := fun c F => Subtype.ext (Fn.pull_smul θ c _) }
    (fun F hF => LastInv.pull_init hθ hF)

theorem liftPerm_initMap {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) : InitMap (permPointMap S (liftPerm σ)) where
  last x := by
    show x (liftPerm σ (Fin.last (m+1))) = x (Fin.last (m+1))
    simp [liftPerm]
  init x x' h i := by
    show x' (liftPerm σ i.castSucc) = x (liftPerm σ i.castSucc)
    simp only [liftPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
    exact h (σ i)

theorem aff_initMap {m : ℕ} (c : Fin (m+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ S.base.real) :
    InitMap (affVFPointMap S false (Fin.snoc c 0) (snoc_zero_mem c hc)) where
  last x := by
    show affScalar false ((Fin.snoc c 0 : Fin (m+2) → VFType (M := M)) (Fin.last (m+1))) (x (Fin.last (m+1))) = _
    rw [Fin.snoc_last, affScalar_false, sub_zero]
  init x x' h i := by
    show affScalar false ((Fin.snoc c 0 : Fin (m+2) → VFType (M := M)) i.castSucc) (x' i.castSucc) =
      affScalar false ((Fin.snoc c 0 : Fin (m+2) → VFType (M := M)) i.castSucc) (x i.castSucc)
    rw [h i]

/-- **Change of variables on `ifn` for permutations of the coordinates** (special case). -/
theorem integralIfn_perm {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) (f : Ifn S m) :
    integralIfn (S := S) m (pullIfn (S := S) _ (liftPerm_initMap σ) f) = integralIfn (S := S) m f := by
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact congrArg (kccMk S) (Subtype.ext (lebIter_pull_perm σ (F : S.Fn (m+1))))

/-- **Change of variables on `ifn` for translations by points of `VF(S)^{m+1}`** (special case). -/
theorem integralIfn_aff {m : ℕ} (c : Fin (m+1) → VFType (M := M)) (hc : ∀ i, (c i).val ∈ S.base.real)
    (f : Ifn S m) :
    integralIfn (S := S) m (pullIfn (S := S) _ (aff_initMap c hc) f) = integralIfn (S := S) m f := by
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact congrArg (kccMk S) (Subtype.ext (lebIter_pull_aff c hc (F : S.Fn (m+1))))

end FourierSection3
