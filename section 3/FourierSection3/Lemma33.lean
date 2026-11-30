import FourierSection3.Recenter

/-!
# Lemma 3.3: invariant representatives

**Lemma 3.3** (the cases of `fn(VF)^𝔐` and `fn(VF)^𝒪`; `lemma_3_3_MM`, `lemma_3_3_OO`). Every
`H`-invariant `f ∈ fn(VF)` has a representative whose fibres over two points of the same coset of
`H` coincide (`FibresCoincide`: the same fibre `U_x = U_y ⊆ RVᵃ` and the same values of the volume
form). The general statement `lemma_3_3` holds for any additive subgroup `H` of `VF` definable
over `S`.

Proof. Let `P` be a representative of `f` and `φ` the recentering map of the terms of `P`
(`Recenter`): it moves each point of a coset on which the fibre code of some term is not constant
to the chosen centre of the coset, definable over `S` by special-transformations Lemma 3.13, and
fixes the other points. The new representative is the pullback `φ^* P` (`GammaPull`). Its fibre
over `x` is the fibre of `P` over `φ(x)`, so the fibres are constant on cosets; its value at `x`
is `f(φ(x))`, which equals `f(x)` by the `H`-invariance of `f`, since `x - φ(x) ∈ H` and `φ(x)` is
definable over `S⟨x⟩`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.BallImaginaries SpecialTransformations.Section3.CosetBallFamilies
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-- **The fibres of a representative over `x` and `y` coincide**: the same fibre of its domain
and the same values of its volume form. -/
def FibresCoincide {k : ℕ} (F : S.Rep 0 k) (x y : Fin (0+1) → VFType (M := M)) : Prop :=
  (∀ r, (x, r) ∈ F.family.domain.carrier ↔ (y, r) ∈ F.family.domain.carrier) ∧
  (∀ r (h : (x, r) ∈ F.family.domain.carrier) (h' : (y, r) ∈ F.family.domain.carrier),
    F.family.form.value ⟨(x, r), h⟩ = F.family.form.value ⟨(y, r), h'⟩)

variable {S}

theorem dens_iff_of_code {k : ℕ} (F : S.Rep 0 k) (x y : Fin (0+1) → VFType (M := M))
    (hc : fibreCode S F (x 0) = fibreCode S F (y 0)) (r : Fin (F.arity + 1) → CanonicalRV.RVSort M) :
    (x, r) ∈ densSet S F ↔ (y, r) ∈ densSet S F := by
  have hc' : fibreCodeP S F x = fibreCodeP S F y := by
    rw [fibreCodeP_eq, fibreCodeP_eq]; exact hc
  constructor
  · intro h
    have hm : (fun i => (r i).val) ∈ fibreCodeP S F x := ⟨r, fun _ => rfl, h⟩
    rw [hc'] at hm
    obtain ⟨r', hv, hd⟩ := hm
    have : r' = r := funext fun i => Subtype.ext (hv i)
    rwa [this] at hd
  · intro h
    have hm : (fun i => (r i).val) ∈ fibreCodeP S F y := ⟨r, fun _ => rfl, h⟩
    rw [← hc'] at hm
    obtain ⟨r', hv, hd⟩ := hm
    have : r' = r := funext fun i => Subtype.ext (hv i)
    rwa [this] at hd

variable (S)

/-- **Lemma 3.3** for an additive subgroup `H` of `VF` definable over `S`. -/
theorem lemma_3_3 (H : AddSubgroup (VFType (M := M)))
    (hH : DefinableAtBase S.base .vf (Subtype.val '' (H : Set (VFType (M := M)))))
    (f : S.Fn 0) (hf : IsInvariant S (H : Set (VFType (M := M))) f) :
    ∃ P : S.FRep 0, (⟦P⟧ : S.Fn 0) = f ∧
      ∀ F ∈ P.pos ++ P.neg, ∀ x y : Fin (0+1) → VFType (M := M), x 0 - y 0 ∈ H →
        FibresCoincide S F.2 x y := by
  obtain ⟨P, hP⟩ := Quotient.exists_rep f
  let L := P.pos ++ P.neg
  let θ := recenterMap S H hH L
  refine ⟨frepGPull θ P, ?_, ?_⟩
  · -- the values
    rw [← hP]
    apply Quotient.sound
    intro x
    show (frepGPull θ P).value x = P.value x
    rw [value_frepGPull]
    let e := x 0 - θ.toFun x 0
    have he : e ∈ H := sub_recenter_mem L x
    have hlast : θ.toFun x (Fin.last 0) = x (Fin.last 0) - e := by
      show θ.toFun x 0 = x 0 - (x 0 - θ.toFun x 0)
      rw [sub_sub_cancel]
    have hemem : e.val ∈ (S.extendVF x).base.real :=
      sub_mem_base _ (S.extendVF_contains x 0) (θ.mem x 0)
    let T := S.extendVF (Fin.snoc x e)
    have h : (S.extendVF x).Le T :=
      S.le_extendVF_of_mem _ _ (fun i => by
        have := S.extendVF_contains (Fin.snoc x e) (Fin.castSucc i)
        rwa [Fin.snoc_castSucc] at this)
    have h3 : T.Le (S.extendVF x) :=
      S.le_extendVF_of_mem _ _ (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact hemem
        · rw [Fin.snoc_castSucc]; exact S.extendVF_contains x j)
    have h' : (S.extendVF (θ.toFun x)).Le T := Le.trans' (θ.le x) h
    have hfv : ∀ z, f.value z = P.value z := fun z => by rw [← hP]; rfl
    have hinv := hf x (θ.toFun x) e he (fun i => i.elim0) hlast h h'
    rw [hfv, hfv] at hinv
    calc krcExt (θ.le x) (P.value (θ.toFun x))
        = krcExt (Le.trans' h h3) (krcExt (θ.le x) (P.value (θ.toFun x))) :=
          (krcExt_refl _ _ _).symm
      _ = krcExt h3 (krcExt h (krcExt (θ.le x) (P.value (θ.toFun x)))) :=
          (krcExt_comp h h3 _).symm
      _ = krcExt h3 (krcExt h' (P.value (θ.toFun x))) :=
          congrArg (krcExt h3) (krcExt_comp (θ.le x) h _)
      _ = krcExt h3 (krcExt h (P.value x)) := congrArg (krcExt h3) hinv.symm
      _ = krcExt (Le.trans' h h3) (P.value x) := krcExt_comp h h3 _
      _ = P.value x := krcExt_refl _ _ _
  · -- the fibres
    intro F' hF' x y hxy
    have hF'' : F' ∈ (P.pos ++ P.neg).map (fun F => (⟨F.1, gPullRep S θ F.2⟩ : S.AnyRep 0)) := by
      rcases List.mem_append.mp hF' with h | h
      · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨F, List.mem_append.mpr (Or.inl hF), rfl⟩
      · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨F, List.mem_append.mpr (Or.inr hF), rfl⟩
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hF''
    refine ⟨fun r => ?_, fun r _ _ => rfl⟩
    show (θ.toFun x, r) ∈ densSet S F.2 ↔ (θ.toFun y, r) ∈ densSet S F.2
    by_cases hx : ∃ u : VFType (M := M), ![(x 0).val, u.val] ∈ cRel S H hH L
    · obtain ⟨u, hu⟩ := hx
      have hu' : ![(y 0).val, u.val] ∈ cRel S H hH L := cRel_coset L (x 0) (y 0) _ hu hxy
      have e1 : θ.toFun x = fun _ => u := recenter_of_mem L x u hu
      have e2 : θ.toFun y = fun _ => u := recenter_of_mem L y u hu'
      rw [e1, e2]
    · have hy : ¬ ∃ u : VFType (M := M), ![(y 0).val, u.val] ∈ cRel S H hH L := by
        rintro ⟨u, hu⟩
        have hyx : y 0 - x 0 ∈ H := by
          have := H.neg_mem hxy
          rwa [neg_sub] at this
        exact hx ⟨u, cRel_coset L (y 0) (x 0) _ hu hyx⟩
      have e1 : θ.toFun x = x := recenter_of_not_mem L x hx
      have e2 : θ.toFun y = y := recenter_of_not_mem L y hy
      rw [e1, e2]
      apply dens_iff_of_code
      by_contra hne
      have hbad : QuotientAddGroup.mk' H (x 0) ∈ badClasses H (fibreCode S F.2) :=
        ⟨x 0, y 0, rfl, (mk_eq_of_sub_mem hxy).symm, hne⟩
      obtain ⟨u, hu⟩ := cRel_of_bad S H hH L F hF (x 0) hbad
      obtain ⟨u', hu', -⟩ := cRel_center L (x 0) u hu
      exact hx ⟨u', hu' ▸ hu⟩

/-- **Lemma 3.3 for `fn(VF)^𝔐`**. -/
theorem lemma_3_3_MM (f : S.Fn 0) (hf : IsInvariant S MMset f) :
    ∃ P : S.FRep 0, (⟦P⟧ : S.Fn 0) = f ∧
      ∀ F ∈ P.pos ++ P.neg, ∀ x y : Fin (0+1) → VFType (M := M), x 0 - y 0 ∈ MMset →
        FibresCoincide S F.2 x y :=
  lemma_3_3 S mmSub (mm_definableAtBase S) f hf

/-- **Lemma 3.3 for `fn(VF)^𝒪`**. -/
theorem lemma_3_3_OO (f : S.Fn 0) (hf : IsInvariant S OOset f) :
    ∃ P : S.FRep 0, (⟦P⟧ : S.Fn 0) = f ∧
      ∀ F ∈ P.pos ++ P.neg, ∀ x y : Fin (0+1) → VFType (M := M), x 0 - y 0 ∈ OOset →
        FibresCoincide S F.2 x y :=
  lemma_3_3 S ooSub (oo_definableAtBase S) f hf

end FourierSection3
