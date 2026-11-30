import FourierSection3.Embeddings

/-!
# The normalized convolution on `fn^b(Ω)`

`f ⋆ g = 𝐪 · (f * g)` with `(f * g)(a) = ∫_x f(x) g(a - x)` (Section 2's `Fn.conv`).

* If `g` is `W`-invariant, so is `f * g` (`conv_isInvariant`): the integrand `(x, a) ↦ f(x) g(a - x)`
  is `W`-invariant in `a` (`convIntegrand_lastInv`), and head integrals preserve this.
* Hence `⋆` maps `fn^b(Ω) × fn^b(Ω)` to `fn^b(Ω)` and `fn^b(Ω) × fn^b(VF/𝒪)` to `fn^b(VF/𝒪)`
  (`mulOmega`, `mulOmega_mem_fnbVFO_right`).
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

/-- **The integrand `(x, a) ↦ f(x) g(a - x)` is invariant in `a` when `g` is.** -/
theorem convIntegrand_lastInv {W : Set (VFType (M := M))} (f : S.Fn 0) {g : S.Fn 0}
    (hg : IsInvariant S W g) : LastInv S W (Fn.convIntegrand f g) := by
  intro z z' e he h1 h2 h h'
  have hz0 : z' 0 = z 0 := h1 0
  have hz1 : z' 1 = z 1 - e := h2
  let p : Fin 1 → VFType (M := M) := (S.diffMap 0).toFun z
  let p' : Fin 1 → VFType (M := M) := (S.diffMap 0).toFun z'
  have hp : p 0 = z 1 - z 0 := rfl
  have hp' : p' (Fin.last 0) = p (Fin.last 0) - e := by
    show z' 1 - z' 0 = z 1 - z 0 - e
    rw [hz0, hz1]; ring
  have hT : ∀ i, ((Fin.snoc p e : Fin 2 → VFType (M := M)) i).val ∈ (S.extendVF (Fin.snoc z e)).base.real :=
    snoc_mem p e (fun i => (S.diffMap 0).mem z i |> fun hm => ((S.le_extendVF_of_mem _ _ (snoc_left_mem z e)).real hm))
      (snoc_right_mem z e)
  have hpT : (S.extendVF (Fin.snoc p e)).Le (S.extendVF (Fin.snoc z e)) := S.le_extendVF_of_mem _ _ hT
  have hpp : (S.extendVF p).Le (S.extendVF (Fin.snoc p e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem p e)
  have hpp' : (S.extendVF p').Le (S.extendVF (Fin.snoc p e)) :=
    S.le_extendVF_of_mem _ _ (shift_mem p p' e (fun i => i.elim0) hp' (snoc_left_mem p e) (snoc_right_mem p e))
  have key0 := congrArg (krcExt hpT) (hg p p' e he (fun i => i.elim0) hp' hpp hpp')
  have key : krcExt (Le.trans' hpp hpT) (g.value p) = krcExt (Le.trans' hpp' hpT) (g.value p') :=
    (krcExt_comp hpp hpT _).symm.trans (key0.trans (krcExt_comp hpp' hpT _))
  have hv := Fn.value_convIntegrand f g z
  have hv' := Fn.value_convIntegrand f g z'
  have hf0 : (S.projFirst 0).toFun z' = (S.projFirst 0).toFun z := by
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi; exact hz0
  calc krcExt h ((Fn.convIntegrand f g).value z)
      = krcExt h (krcExt ((S.projFirst 0).le z) (f.value ((S.projFirst 0).toFun z)) *
          krcExt ((S.diffMap 0).le z) (g.value p)) := congrArg _ hv
    _ = krcExt h (krcExt ((S.projFirst 0).le z) (f.value ((S.projFirst 0).toFun z))) *
          krcExt h (krcExt ((S.diffMap 0).le z) (g.value p)) := map_mul _ _ _
    _ = krcExt h' (krcExt ((S.projFirst 0).le z') (f.value ((S.projFirst 0).toFun z'))) *
          krcExt h' (krcExt ((S.diffMap 0).le z') (g.value p')) :=
        congrArg₂ (· * ·)
          ((krcExt_comp _ h _).trans ((krcExt_value_congr S f hf0.symm _ _).trans (krcExt_comp _ h' _).symm))
          ((krcExt_comp _ h _).trans (key.trans (krcExt_comp _ h' _).symm))
    _ = krcExt h' (krcExt ((S.projFirst 0).le z') (f.value ((S.projFirst 0).toFun z')) *
          krcExt ((S.diffMap 0).le z') (g.value p')) := (map_mul _ _ _).symm
    _ = krcExt h' ((Fn.convIntegrand f g).value z') := congrArg _ hv'.symm

/-- **Convolution with a `W`-invariant function is `W`-invariant.** -/
theorem conv_isInvariant {W : Set (VFType (M := M))} (f : S.Fn 0) {g : S.Fn 0}
    (hg : IsInvariant S W g) : IsInvariant S W (Fn.conv f g) :=
  (convIntegrand_lastInv f hg).headIntegral

variable (S)

/-- **The normalized convolution `f ⋆ g = 𝐪 (f * g)`**. -/
def mulOmegaFn (f g : S.Fn 0) : S.Fn 0 := S.q • Fn.conv f g

variable {S}

theorem mulOmegaFn_mem {f g : S.Fn 0} (hf : f ∈ fnbOmega S) (hg : g ∈ fnbOmega S) :
    mulOmegaFn S f g ∈ fnbOmega S :=
  ⟨(conv_isInvariant f hg.1).smul S.q, (Fn.HasBoundedSupport.conv hf.2 hg.2).smul S.q⟩

/-- **`fn^b(Ω) ⋆ fn^b(VF/𝒪) ⊆ fn^b(VF/𝒪)`.** -/
theorem mulOmegaFn_mem_fnbVFO_right {f g : S.Fn 0} (hf : f ∈ fnbOmega S) (hg : g ∈ fnbVFO S) :
    mulOmegaFn S f g ∈ fnbVFO S :=
  ⟨(conv_isInvariant f hg.1).smul S.q, (Fn.HasBoundedSupport.conv hf.2 hg.2).smul S.q⟩

theorem mulOmegaFn_add_left (f f' g : S.Fn 0) :
    mulOmegaFn S (f + f') g = mulOmegaFn S f g + mulOmegaFn S f' g := by
  rw [mulOmegaFn, mulOmegaFn, mulOmegaFn, Fn.conv_add_left, smul_add]

theorem mulOmegaFn_add_right (f g g' : S.Fn 0) :
    mulOmegaFn S f (g + g') = mulOmegaFn S f g + mulOmegaFn S f g' := by
  rw [mulOmegaFn, mulOmegaFn, mulOmegaFn, Fn.conv_add_right, smul_add]

/-! ### Commutativity -/

/-- The fibre of the convolution integrand at `a`, at `y`: `f(y) g(a - y)`, base-changed. -/
theorem conv_fibre_value (f g : S.Fn 0) (a y : Fin 1 → VFType (M := M))
    (P1 : (S.extendVF y).Le ((S.extendVF a).extendVF y))
    (P2 : (S.extendVF (fun _ : Fin 1 => a 0 - y 0)).Le ((S.extendVF a).extendVF y)) :
    ((Fn.convIntegrand f g).fibre a).value y =
      krcExt P1 (f.value y) * krcExt P2 (g.value (fun _ : Fin 1 => a 0 - y 0)) := by
  have E := le_of_eq' (S.extendVF_cons a y).symm
  have hv := Fn.value_convIntegrand f g (Fin.cons (y 0) a)
  have h1 : (S.projFirst 0).toFun (Fin.cons (y 0) a) = y := Fn.projFirst_cons y a
  have h2 : (S.diffMap 0).toFun (Fin.cons (y 0) a) = (fun _ : Fin 1 => a 0 - y 0) := by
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

theorem fibre_conv_comm (f g : S.Fn 0) (a : Fin 1 → VFType (M := M)) :
    (Fn.convIntegrand g f).fibre a =
      ((Fn.convIntegrand f g).fibre a).pull
        (affVFPointMap (n := 0) (S.extendVF a) true (fun _ : Fin 1 => a 0) (fun _ => S.extendVF_contains a 0)) := by
  apply Fn.ext
  intro y
  let ρ := affVFPointMap (n := 0) (S.extendVF a) true (fun _ : Fin 1 => a 0) (fun _ => S.extendVF_contains a 0)
  have hρ : ρ.toFun y = (fun _ : Fin 1 => a 0 - y 0) := by
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi; rfl
  have haa : (fun _ : Fin 1 => a 0 - ρ.toFun y 0) = y := by
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    show a 0 - (a 0 - y 0) = y 0
    rw [sub_sub_cancel]
  -- the bases
  have hSy : S.Le ((S.extendVF a).extendVF y) := Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF y)
  have hSr : S.Le ((S.extendVF a).extendVF (ρ.toFun y)) :=
    Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF _)
  have Q1 : (S.extendVF y).Le ((S.extendVF a).extendVF y) :=
    le_extendVF_of_le hSy y ((S.extendVF a).extendVF_contains y)
  have Q2 : (S.extendVF (fun _ : Fin 1 => a 0 - y 0)).Le ((S.extendVF a).extendVF y) :=
    le_extendVF_of_le hSy _ (fun _ => sub_mem_base _ (((S.extendVF a).le_extendVF y).real
      (S.extendVF_contains a 0)) ((S.extendVF a).extendVF_contains y 0))
  have R1 : (S.extendVF (ρ.toFun y)).Le ((S.extendVF a).extendVF (ρ.toFun y)) :=
    le_extendVF_of_le hSr _ ((S.extendVF a).extendVF_contains _)
  have R2 : (S.extendVF (fun _ : Fin 1 => a 0 - ρ.toFun y 0)).Le ((S.extendVF a).extendVF (ρ.toFun y)) :=
    le_extendVF_of_le hSr _ (fun _ => sub_mem_base _ (((S.extendVF a).le_extendVF _).real
      (S.extendVF_contains a 0)) ((S.extendVF a).extendVF_contains _ 0))
  have hψ := conv_fibre_value g f a y Q1 Q2
  have hφ := conv_fibre_value f g a (ρ.toFun y) R1 R2
  calc ((Fn.convIntegrand g f).fibre a).value y
      = krcExt Q1 (g.value y) * krcExt Q2 (f.value (fun _ : Fin 1 => a 0 - y 0)) := hψ
    _ = krcExt Q2 (f.value (fun _ : Fin 1 => a 0 - y 0)) * krcExt Q1 (g.value y) := mul_comm _ _
    _ = krcExt (ρ.le y) (krcExt R1 (f.value (ρ.toFun y))) *
          krcExt (ρ.le y) (krcExt R2 (g.value (fun _ : Fin 1 => a 0 - ρ.toFun y 0))) :=
        congrArg₂ (· * ·) ((krcExt_value_congr S f hρ.symm _ _).trans (krcExt_comp _ _ _).symm)
          ((krcExt_value_congr S g haa.symm _ _).trans (krcExt_comp _ _ _).symm)
    _ = krcExt (ρ.le y) (krcExt R1 (f.value (ρ.toFun y)) *
          krcExt R2 (g.value (fun _ : Fin 1 => a 0 - ρ.toFun y 0))) := (map_mul _ _ _).symm
    _ = krcExt (ρ.le y) (((Fn.convIntegrand f g).fibre a).value (ρ.toFun y)) := congrArg _ hφ.symm
    _ = (((Fn.convIntegrand f g).fibre a).pull ρ).value y := (Fn.value_pull ρ _ y).symm

/-- **The convolution is commutative.** -/
theorem conv_comm (f g : S.Fn 0) : Fn.conv f g = Fn.conv g f := by
  apply Fn.ext
  intro a
  calc (Fn.conv f g).value a = ((Fn.convIntegrand f g).fibre a).integral := Fn.value_conv f g a
    _ = (((Fn.convIntegrand f g).fibre a).pull (affVFPointMap (n := 0) (S.extendVF a) true
          (fun _ : Fin 1 => a 0) (fun _ => S.extendVF_contains a 0))).integral := (integral_pull_aff _ true _ _ _).symm
    _ = ((Fn.convIntegrand g f).fibre a).integral := congrArg _ (fibre_conv_comm f g a).symm
    _ = (Fn.conv g f).value a := (Fn.value_conv g f a).symm

theorem mulOmegaFn_comm (f g : S.Fn 0) : mulOmegaFn S f g = mulOmegaFn S g f := by
  rw [mulOmegaFn, mulOmegaFn, conv_comm]

/-- **`fn^b(VF/𝒪) ⋆ fn^b(Ω) ⊆ fn^b(VF/𝒪)`**: `fn^b(VF/𝒪)` is an ideal. -/
theorem mulOmegaFn_mem_fnbVFO_left {f g : S.Fn 0} (hf : f ∈ fnbVFO S) (hg : g ∈ fnbOmega S) :
    mulOmegaFn S f g ∈ fnbVFO S := by
  rw [mulOmegaFn_comm]; exact mulOmegaFn_mem_fnbVFO_right hg hf

end FourierSection3
