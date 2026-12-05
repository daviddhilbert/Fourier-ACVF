import FourierSection5.QuestionCCoeffDefs

/-!
# Tensor products and scalar multiplication of jointly presented distributions
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open scoped BigOperators

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private abbrev Base (S : Setting M) : Set M := S.C.base
private abbrev Pt (M : Type) [LRV.Structure M] (n : ℕ) := Fin n → VF M
local notation "G" => ModelValueGroup M

variable {S : Setting M} {k l n n₁ n₂ : ℕ} {W : Set (Pt M l)}

private theorem coeff_slice_base (S : Setting M) (c : Pt M k) (r e : VF M) :
    Base (ext0 S (Fin.append c (pt2 r e))) ⊆ Base (sce (ext0 S c) r e) := by
  have h := base_subset_ext0 (ext0 S c) (pt2 r e)
  exact reduce_extendVF_le S _ _ ((base_subset_ext0 S c).trans h)
    (append_mem_base (fun i => h (coord_mem_ext0 (S := S) c i))
      (coord_mem_ext0 (S := ext0 S c) (pt2 r e)))

private theorem coeff_tensorDist_fam (D₁ : Dist S n₁) (D₂ : Dist S n₂)
    (r e : VF M) (hr : r ≠ 0) (he : e ≠ 0) :
    (tensorDist D₁ D₂).fam r e hr he =
      tensorIFn (sce S r e) n₁ n₂ (D₁.fam r e hr he) (D₂.fam r e hr he) := by
  let T := sce S r e
  apply ifn_ext_valAt
  intro z
  obtain ⟨x, y, rfl⟩ : ∃ (x : Pt M n₁) (y : Pt M n₂), Fin.append x y = z := ⟨_, _, append_split z⟩
  let U := ext0 T (Fin.append x y)
  have hTU : Base T ⊆ Base U := base_subset_ext0 T _
  have hSU : Base S ⊆ Base U := (base_subset_ext0 S (pt2 r e)).trans hTU
  have hrU := hTU (c_mem_sce S r e)
  have heU := hTU (e_mem_sce S r e)
  have hz := coord_mem_ext0 (S := T) (Fin.append x y)
  have hx : ∀ i, (x i).val ∈ Base U := fun i => by
    simpa only [Fin.append_left] using hz (Fin.castAdd n₂ i)
  have hy : ∀ i, (y i).val ∈ Base U := fun i => by
    simpa only [Fin.append_right] using hz (Fin.natAdd n₁ i)
  by_cases hbox : InBox e (Fin.append x y)
  · obtain ⟨hxe, hye⟩ := (inBox_append_iff e x y).mp hbox
    change (tensorDist D₁ D₂).val U hSU _ (append_mem_base hx hy) r hr hrU e he heU = _
    rw [val_tensorDist D₁ D₂ U hSU x y hx hy r hr hrU e he heU hxe hye,
      ifnBc_tensorIFn, valAt_tensorIFn _ _ x y hx hy]
    rfl
  · rw [← valueKCC_eq_valAt, ← valueKCC_eq_valAt,
      (tensorDist D₁ D₂).vanish r e hr he _ hbox]
    exact (supp_tensor (D₁.vanish r e hr he) (D₂.vanish r e hr he) _ hbox).symm

private def coeff_exprMap {p q : ℕ} (A : Set M) (v : Fin q → Bounded.VExpr p) :
    Bounded.PullMap (M := M) A p q where
  θ a i := (v i).eval a
  codes z i := (v i).code z
  codes_def i := Bounded.VExpr.code_definable A (v i)
  codes_eq a := funext fun i => Bounded.VExpr.code_vfValues (v i) a

private def coeff_shearMap {p : ℕ} (A : Set M) (i j : Fin p) :
    Bounded.PullMap (M := M) A p p :=
  coeff_exprMap A (fun h => if h = i then .add (.var i) (.neg (.var j)) else .var h)

private theorem coeff_shearMap_apply {p : ℕ} (A : Set M) (i j : Fin p) (a : Pt M p) :
    (coeff_shearMap A i j).θ a = Bounded.unaryPt i j 1 1 a := by
  funext h
  by_cases hh : h = i
  · subst h
    simp [coeff_shearMap, coeff_exprMap, Bounded.VExpr.eval, Bounded.unaryPt, sub_eq_add_neg]
  · simp [coeff_shearMap, coeff_exprMap, Bounded.VExpr.eval, Bounded.unaryPt, hh]

private theorem coeff_shear_append {p : ℕ} (i j : Fin p) (a : Pt M l) (b : Pt M p) :
    Bounded.unaryPt (Fin.natAdd l i) (Fin.natAdd l j) 1 1 (Fin.append a b) =
      Fin.append a (Bounded.unaryPt i j 1 1 b) := by
  funext h
  refine Fin.addCases (fun u => ?_) (fun u => ?_) h
  · have hne : Fin.castAdd p u ≠ Fin.natAdd l i := by
      intro eq
      have := congrArg Fin.val eq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp [Bounded.unaryPt, hne]
  · by_cases hu : u = i
    · subst u
      simp [Bounded.unaryPt]
    · have hne : Fin.natAdd l u ≠ Fin.natAdd l i := fun h => hu (Fin.natAdd_injective p l h)
      simp [Bounded.unaryPt, hne, hu]

private theorem coeff_shearGood {p : ℕ} {A : Set M} (i j : Fin p) (hji : j ≠ i)
    (X : VFObject (M := M) A p) : Bounded.PullMap.Good (coeff_shearMap A i j) X := by
  refine ⟨⟨Set.univ, isClopen_univ, ?_, fun _ _ _ => Set.mem_univ _⟩, ?_⟩
  · apply Continuous.continuousOn
    apply continuous_pi
    intro h
    apply continuous_iff_continuousAt.mpr
    intro x
    change ContinuousAt (fun a : Pt M p => (if h = i then
      Bounded.VExpr.add (.var i) (.neg (.var j)) else .var h).eval a) x
    apply Bounded.SL2Psi.continuousAt_eval modelValued_compatible
    by_cases hi : h = i <;> simp [hi, Bounded.SL2Psi.Good]
  · obtain ⟨γ, hγ⟩ := X.proper.vfBounded
    refine ⟨γ, fun z hz h => ?_⟩
    change ((coeff_shearMap A i j).θ z.1, z.2) ∈ X.carrier.carrier at hz
    rw [coeff_shearMap_apply] at hz
    by_cases hi : h = i
    · subst h
      have h₁ := hγ _ hz i
      have h₂ := hγ _ hz j
      simp [Bounded.unaryPt, hji] at h₁ h₂
      rw [show z.1 i = (z.1 i - z.1 j) + z.1 j by ring]
      exact (le_min h₁ h₂).trans (Bounded.min_le_value_add _ _)
    · simpa [Bounded.unaryPt, hi] using hγ _ hz h

private def coeff_shearObj {p : ℕ} (S : Setting M) {A : Set M} (i j : Fin p) (hji : j ≠ i)
    (X : VFObject (M := M) A p) : VFObject (M := M) A p :=
  (coeff_shearMap A i j).pullObj S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible X (coeff_shearGood i j hji X)

private def coeff_shearGObj {p : ℕ} (i j : Fin p) (X : Bounded.GObj (Base S) (l + p)) :
    Bounded.GObj (Base S) (l + p) :=
  let φ := coeff_shearMap (Base S) (Fin.natAdd l i) (Fin.natAdd l j)
  ⟨X.labels, φ.pullSet X.carrier, X.form.comp (φ.pullLift X.carrier)⟩

private theorem coeff_shearGObj_carrier {p : ℕ} (F : ObjFam S W p) (i j : Fin p) (hji : j ≠ i)
    (a : W) : (Bounded.fibreSet (coeff_shearGObj i j F.X).carrier a.val).carrier =
      (coeff_shearObj S i j hji (F.X.fibre a.val (F.ok a))).carrier.carrier := by
  ext z
  change ((coeff_shearMap (Base S) (Fin.natAdd l i) (Fin.natAdd l j)).θ (Fin.append a.val z.1), z.2) ∈
      F.X.carrier.carrier ↔
    (Fin.append a.val ((coeff_shearMap (Bounded.adjoinPt (Base S) a.val) i j).θ z.1), z.2) ∈ F.X.carrier.carrier
  rw [coeff_shearMap_apply, coeff_shearMap_apply, coeff_shear_append]

private theorem coeff_shearGObj_form {p : ℕ} (F : ObjFam S W p) (i j : Fin p) (hji : j ≠ i)
    (a : W) (z : Mixed M p F.X.labels)
    (hz : z ∈ (Bounded.fibreSet (coeff_shearGObj i j F.X).carrier a.val).carrier)
    (hz' : z ∈ (coeff_shearObj S i j hji (F.X.fibre a.val (F.ok a))).carrier.carrier) :
    gammaMapValue ((coeff_shearGObj i j F.X).fibreForm a.val) ⟨z, hz⟩ =
      gammaMapValue (coeff_shearObj S i j hji (F.X.fibre a.val (F.ok a))).form ⟨z, hz'⟩ := by
  apply congrArg (gammaMapValue F.X.form)
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change (coeff_shearMap (Base S) (Fin.natAdd l i) (Fin.natAdd l j)).θ (Fin.append a.val z.1) =
    Fin.append a.val ((coeff_shearMap (Bounded.adjoinPt (Base S) a.val) i j).θ z.1)
  rw [coeff_shearMap_apply, coeff_shearMap_apply, coeff_shear_append]

private def coeff_shearFamily {p : ℕ} (F : ObjFam S W p) (i j : Fin p) (hji : j ≠ i) : ObjFam S W p where
  X := coeff_shearGObj i j F.X
  ok a := by
    let X := coeff_shearObj S i j hji (F.X.fibre a.val (F.ok a))
    have hcar := coeff_shearGObj_carrier F i j hji a
    refine ⟨hcar ▸ X.proper, fun t => ?_, fun y => ?_⟩
    · obtain ⟨α, hα, hcov⟩ := X.formCovariant t
      refine ⟨α, hα, fun y z hy hz hc => ?_⟩
      rw [coeff_shearGObj_form F i j hji a (y, t) hy (hcar ▸ hy),
        coeff_shearGObj_form F i j hji a (z, t) hz (hcar ▸ hz)]
      exact hcov y z _ _ hc
    · change {t | (y, t) ∈ (Bounded.fibreSet (coeff_shearGObj i j F.X).carrier a.val).carrier}.Finite
      rw [hcar]
      exact X.finiteRV y

private theorem coeff_shearFamily_over {p : ℕ} (F : ObjFam S W p) (i j : Fin p) (hji : j ≠ i)
    (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    (coeff_shearFamily F i j hji).over a T h = coeff_shearObj T i j hji (F.over a T h) := by
  refine Bounded.obj_ext rfl (fun z => ?_) (fun z hz hz' => ?_)
  · change z ∈ (Bounded.fibreSet (coeff_shearGObj i j F.X).carrier a.val).carrier ↔
      z ∈ (coeff_shearObj S i j hji (F.X.fibre a.val (F.ok a))).carrier.carrier
    exact Set.ext_iff.mp (coeff_shearGObj_carrier F i j hji a) z
  · exact coeff_shearGObj_form F i j hji a z hz (by exact hz')

private theorem coeff_shearObj_eq_push {p d : ℕ} (T : Setting M) (i j : Fin p) (hji : j ≠ i)
    (X : VFObject (M := M) (Base T) (p + d)) :
    coeff_shearObj T (Fin.castAdd d i) (Fin.castAdd d j) (Bounded.castAdd_ne i j hji d) X =
      (T.unaryTransport i j hji 1 1 one_ne_zero T.one_mem_base T.one_mem_base).push d X := by
  refine Bounded.obj_ext rfl (fun z => ?_) (fun z hz hz' => ?_)
  · change ((coeff_shearMap (Base T) (Fin.castAdd d i) (Fin.castAdd d j)).θ z.1, z.2) ∈ X.carrier.carrier ↔
      z ∈ (Bounded.unaryImage (Fin.castAdd d i) (Fin.castAdd d j) 1 1 X T.one_mem_base T.one_mem_base).carrier
    rw [coeff_shearMap_apply]
    exact (Bounded.mem_unaryTarget _ _ (Bounded.castAdd_ne i j hji d) 1 1 one_ne_zero X
      T.one_mem_base T.one_mem_base _ (T.value_named 1 one_ne_zero T.one_mem_base) rfl z.1 z.2).symm
  · symm
    let γ := finiteValue (1 : VF M) one_ne_zero
    have hγ := T.value_named (1 : VF M) one_ne_zero T.one_mem_base
    have hz'' : z ∈ (Bounded.unaryImage (Fin.castAdd d i) (Fin.castAdd d j) 1 1 X
        T.one_mem_base T.one_mem_base).carrier := hz'
    have hf := Bounded.unaryTarget_form' (Fin.castAdd d i) (Fin.castAdd d j)
      (Bounded.castAdd_ne i j hji d) 1 1 one_ne_zero X T.one_mem_base T.one_mem_base γ hγ rfl G
      T.C.model00 T.hc T.C.uncountable T.C.saturated modelValued_compatible T.C.small T.nontrivialGamma
      z.1 z.2 hz''
    have hmul := (congrArg (· * γ) hf).trans (div_mul_cancel _ _)
    refine hmul.trans (congrArg (gammaMapValue X.form) (Subtype.ext (Prod.ext ?_ rfl)))
    exact (coeff_shearMap_apply (Base T) _ _ z.1).symm

private def coeff_tensorPerm (n₁ n₂ : ℕ) : Fin ((1 + n₁) + (1 + n₂)) ≃ Fin ((1 + (n₁ + n₂)) + 1) :=
  Equiv.ofBijective (cT n₁ n₂)
    ⟨(Finite.injective_iff_surjective_of_equiv (finCongr (by omega))).mpr cT_surjective, cT_surjective⟩

private theorem coeff_tensorPerm_lift (n₁ n₂ d : ℕ) :
    (liftEquiv (coeff_tensorPerm n₁ n₂) d : Fin (((1 + n₁) + (1 + n₂)) + d) → _) =
      liftC (cT n₁ n₂) d := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [liftEquiv, liftC, coeff_tensorPerm]

private theorem coeff_tensorPull (T : Setting M) (X : Bounded.HomRep (M := M) (Base T) ((1 + n₁) + (1 + n₂))) :
    Bounded.permObj (liftEquiv (coeff_tensorPerm n₁ n₂) X.1) X.2 = (pullHom (cT n₁ n₂) cT_surjective T X).2 := by
  refine Bounded.obj_ext rfl (fun p => ?_) (fun p _ _ => ?_)
  · change (p.1 ∘ liftEquiv (coeff_tensorPerm n₁ n₂) X.1, p.2) ∈ X.2.carrier.carrier ↔
      (p.1 ∘ liftC (cT n₁ n₂) X.1, p.2) ∈ X.2.carrier.carrier
    rw [coeff_tensorPerm_lift]
  · apply congrArg (gammaMapValue X.2.form)
    exact Subtype.ext (Prod.ext (congrArg (p.1 ∘ ·) (coeff_tensorPerm_lift n₁ n₂ X.1)) rfl)

/-- Pair the summands, replace the first phase coordinate by its difference with the second,
and integrate out the second phase coordinate. -/
private def coeff_tensorTerm (X : Σ d : ℕ, ObjFam S W ((1 + n₁) + d))
    (Y : Σ d : ℕ, ObjFam S W ((1 + n₂) + d)) : Σ d : ℕ, ObjFam S W ((1 + (n₁ + n₂)) + d) :=
  let d := X.1 + Y.1
  let P := (X.2.product Y.2).reindex ((shuffle (1 + n₁) X.1 (1 + n₂) Y.1).trans
    (liftEquiv (coeff_tensorPerm n₁ n₂) d))
  let H := coeff_shearFamily P (Fin.castAdd d (dT n₁ n₂)) (Fin.castAdd d (uT n₁ n₂))
    (Bounded.castAdd_ne _ _ uT_ne_dT d)
  ⟨1 + d, H.reindex (finCongr (Nat.add_assoc (1 + (n₁ + n₂)) 1 d))⟩

private theorem coeff_tensorTerm_over (X : Σ d : ℕ, ObjFam S W ((1 + n₁) + d))
    (Y : Σ d : ℕ, ObjFam S W ((1 + n₂) + d)) (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    (⟨(coeff_tensorTerm X Y).1, (coeff_tensorTerm X Y).2.over a T h⟩ : Bounded.HomRep (Base T) _) =
      (Bounded.HomRep.push (T.unaryTransport (dT n₁ n₂) (uT n₁ n₂) uT_ne_dT 1 1 one_ne_zero
        T.one_mem_base T.one_mem_base)
        (pullHom (cT n₁ n₂) cT_surjective T (prodHom T ⟨X.1, X.2.over a T h⟩ ⟨Y.1, Y.2.over a T h⟩))).pint := by
  have hX : Bounded.permObj (liftEquiv (coeff_tensorPerm n₁ n₂) (X.1 + Y.1))
      (prodHom T ⟨X.1, X.2.over a T h⟩ ⟨Y.1, Y.2.over a T h⟩).2 = _ :=
    coeff_tensorPull T (prodHom T ⟨X.1, X.2.over a T h⟩ ⟨Y.1, Y.2.over a T h⟩)
  simp only [coeff_tensorTerm, ObjFam.reindex_over, coeff_shearFamily_over, ObjFam.product_over,
    ← Bounded.permObj_trans]
  let d := X.1 + Y.1
  let τ := T.unaryTransport (dT n₁ n₂) (uT n₁ n₂) uT_ne_dT 1 1 one_ne_zero T.one_mem_base T.one_mem_base
  let P := prodHom T ⟨X.1, X.2.over a T h⟩ ⟨Y.1, Y.2.over a T h⟩
  let Z := (Bounded.permObj (liftEquiv (coeff_tensorPerm n₁ n₂) d) P.2)
  change (Bounded.HomRep.pint (⟨d, coeff_shearObj T (Fin.castAdd d (dT n₁ n₂))
    (Fin.castAdd d (uT n₁ n₂)) (Bounded.castAdd_ne _ _ uT_ne_dT d) Z⟩ : Bounded.HomRep (Base T) _)) =
      (Bounded.HomRep.push τ (pullHom (cT n₁ n₂) cT_surjective T P)).pint
  apply congrArg Bounded.HomRep.pint
  change (⟨d, coeff_shearObj T (Fin.castAdd d (dT n₁ n₂)) (Fin.castAdd d (uT n₁ n₂))
    (Bounded.castAdd_ne _ _ uT_ne_dT d) Z⟩ : Bounded.HomRep (Base T) _) =
      ⟨d, τ.push d (pullHom (cT n₁ n₂) cT_surjective T P).2⟩
  apply congrArg (Sigma.mk d)
  exact (coeff_shearObj_eq_push T (dT n₁ n₂) (uT n₁ n₂) uT_ne_dT Z).trans
    (congrArg (τ.push d) hX)

private def coeff_tensorIntegral (R : RepFam S W n₁) (U : RepFam S W n₂) : RepFam S W (n₁ + n₂) :=
  let prod L L' := L.flatMap (fun X => L'.map (coeff_tensorTerm X))
  ⟨prod R.pos U.pos ++ prod R.neg U.neg, prod R.pos U.neg ++ prod R.neg U.pos⟩

private abbrev coeff_tensorTransport (T : Setting M) (n₁ n₂ : ℕ) :=
  T.unaryTransport (dT n₁ n₂) (uT n₁ n₂) uT_ne_dT 1 1 one_ne_zero T.one_mem_base T.one_mem_base

private theorem coeff_tensorIntegral_repAt (R : RepFam S W n₁) (U : RepFam S W n₂) (a : W)
    (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    (coeff_tensorIntegral R U).repAt a T h =
      (((pullRep (cT n₁ n₂) cT_surjective T
        (prodRep T (R.repAt a T h) (U.repAt a T h))).push (coeff_tensorTransport T n₁ n₂)).pint) := by
  have lists (L : List (Σ d : ℕ, ObjFam S W ((1 + n₁) + d)))
      (L' : List (Σ d : ℕ, ObjFam S W ((1 + n₂) + d))) :
      ((L.flatMap (fun X => L'.map (coeff_tensorTerm X))).map (fun F =>
        (⟨F.1, F.2.over a T h⟩ : Bounded.HomRep (Base T) (1 + (n₁ + n₂))))) =
      ((((prodList T (L.map (fun X => ⟨X.1, X.2.over a T h⟩))
        (L'.map (fun Y => ⟨Y.1, Y.2.over a T h⟩))).map
        (pullHom (cT n₁ n₂) cT_surjective T)).map
        (Bounded.HomRep.push (coeff_tensorTransport T n₁ n₂))).map Bounded.HomRep.pint) := by
    induction L with
    | nil => rfl
    | cons X L ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, prodList, ih, List.map_map]
      congr 1
      exact List.map_congr_left (fun Y _ => coeff_tensorTerm_over X Y a T h)
  simp only [coeff_tensorIntegral, RepFam.repAt, prodRep, pullRep, Bounded.Rep.push, Bounded.Rep.pint, List.map_append]
  rw [lists, lists, lists, lists]

private theorem coeff_smulObj_fun {d : ℕ} (U : ObjFam S W d) (R : RepFam S W n)
    (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    let f : T.Fun (1 + n) := Quotient.mk _ (R.repAt a T h)
    (Quotient.mk _ ((R.smulObj U).repAt a T h) : T.Fun (1 + n)) = classKR T (U.over a T h) • f := by
  refine Setting.Fun.ext fun x => ?_
  let f : T.Fun (1 + n) := Quotient.mk _ (R.repAt a T h)
  refine Eq.trans ?_ (smul_value (classKR T (U.over a T h)) f x).symm
  change ((R.smulObj U).repAt a T h).value T.hc G x =
    toPt T x (classKR T (U.over a T h)) * (R.repAt a T h).value T.hc G x
  rw [RepFam.repAt_smulObj]
  exact smulRep_value T _ _ x

private theorem coeff_presents_of_fun (R : RepFam S W n) (a : W) (T : Setting M)
    (h : Base (ext0 S a.val) ⊆ Base T) (F : IRep T n)
    (hF : (Quotient.mk _ (R.repAt a T h) : T.Fun (1 + n)) = F.val) :
    R.Presents a T h (Submodule.Quotient.mk F) := by
  refine ⟨hF.symm ▸ F.property, ?_⟩
  exact congrArg Submodule.Quotient.mk (Subtype.ext hF)

private def coeff_qFamily (S : Setting M) : ObjFam S W 1 :=
  radiusBoxFamily true (coeff_exprMap (Base S) (fun _ : Fin 1 => .one))
    (fun _ => (one_ne_zero : (1 : VF M) ≠ 0)) 1

private theorem coeff_tensor_presents (R₁ : RepFam S W n₁) (R₂ : RepFam S W n₂)
    (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T)
    {f₁ : IFn T n₁} {f₂ : IFn T n₂} (h₁ : R₁.Presents a T h f₁) (h₂ : R₂.Presents a T h f₂) :
    ((coeff_tensorIntegral R₁ R₂).smulObj (coeff_qFamily S)).Presents a T h (tensorIFn T n₁ n₂ f₁ f₂) := by
  obtain ⟨hF₁, rfl⟩ := h₁
  obtain ⟨hF₂, rfl⟩ := h₂
  rw [tensorIFn_mk]
  apply coeff_presents_of_fun
  rw [coeff_smulObj_fun, coeff_tensorIntegral_repAt]
  have hq : classKR T ((coeff_qFamily S).over a T h) = qS T := by
    rw [coeff_qFamily, classKR_radiusBoxFamily true _ _ 1 a T h T.one_mem_base, pow_one]
    change Bounded.toKRC T.hc G _ (Bounded.cD T.hc G (T.value_named 1 one_ne_zero T.one_mem_base)) = _
    have hval : finiteValue (1 : VF M) one_ne_zero = 1 := Subtype.ext Bounded.vfValue_one
    have hc (γ : Gamma M) (hγ : Bounded.GammaNamed (Base T) γ) (hγ₁ : γ = 1) :
        Bounded.cD T.hc G hγ = Bounded.c0 T.hc G (Base T) := by
      subst γ
      rfl
    exact congrArg (Bounded.toKRC T.hc G (Base T)) (hc _ _ hval)
  rw [hq]
  rfl

/-- The tensor product of two jointly presented distributions has a joint presentation. -/
theorem JointSlices.tensor {D₁ : ∀ c : Fin k → VF M, Dist (ext0 S c) n₁}
    {D₂ : ∀ c : Fin k → VF M, Dist (ext0 S c) n₂} (h₁ : JointSlices S D₁) (h₂ : JointSlices S D₂) :
    JointSlices S (fun c => tensorDist (D₁ c) (D₂ c)) := by
  obtain ⟨R₁, hR₁⟩ := h₁
  obtain ⟨R₂, hR₂⟩ := h₂
  refine ⟨(coeff_tensorIntegral R₁ R₂).smulObj (coeff_qFamily S), fun c r e hr he => ?_⟩
  obtain ⟨h, hF₁⟩ := hR₁ c r e hr he
  obtain ⟨_, hF₂⟩ := hR₂ c r e hr he
  refine ⟨h, ?_⟩
  rw [coeff_tensorDist_fam]
  exact coeff_tensor_presents R₁ R₂ _ _ h hF₁ hF₂

private def coeff_mmFamily (S : Setting M) : ObjFam S (coeffRadii M k) 1 :=
  radiusBoxFamily false (coeff_exprMap (Base S) (fun _ : Fin 1 => .one))
    (fun _ => (one_ne_zero : (1 : VF M) ≠ 0)) 1

private theorem coeff_mmFamily_fun (a : coeffRadii M k) (T : Setting M)
    (h : Base (ext0 S a.val) ⊆ Base T) :
    indFun T ((coeff_mmFamily S).over a T h) = mmFun T := by
  apply Setting.Fun.ext
  intro d
  have hmem : MemObj ((coeff_mmFamily S).over a T h) d ↔ d 0 ∈ mmSet := by
    rw [coeff_mmFamily, radiusBoxFamily_memObj]
    change (∀ i : Fin 1, Valued.v (d i) < Valued.v (1 : VF M)) ↔ (1 : Gamma M).val < vfValue (d 0)
    rw [← vfValue_one', vlt_iff]
    exact ⟨fun hm => hm 0, fun hm i => Subsingleton.elim 0 i ▸ hm⟩
  by_cases hd : d 0 ∈ mmSet
  · rw [indFun_value_mem _ (by exact radiusBoxFamily_isPlain false _ _ 1 a T h) d (hmem.mpr hd),
      mmFun_value_mem _ hd]
  · rw [indFun_value_not_mem _ _ (fun hm => hd (hmem.mp hm)), mmFun_value_not_mem _ hd]

private theorem coeff_mmFirstInv (T : Setting M) : FirstInv (n := 0) T mmSet (mmFun T) := by
  intro d d' x h
  have hAppend (z : Fin 1 → VF M) : Fin.append z x = z := funext (Fin.append_left z x)
  rw [hAppend d, hAppend d']
  exact mmFun_inv d d' h

private theorem coeff_mmKccAt (T : Setting M) (x : Pt M 0) :
    kccAt (⟨mmFun T, coeff_mmFirstInv T⟩ : IRep T 0) x = 1 := by
  have hx : lastSlice T (n := 0) (mmFun T) x = mmFun (ext0 T x) := by
    apply lastSlice_eq_of_agr
    intro d
    rw [show Fin.append d x = d from funext (Fin.append_left d x)]
    by_cases hd : d 0 ∈ mmSet
    · rw [mmFun_value_mem _ hd, mmFun_value_mem _ hd]
      exact Agr.one
    · rw [mmFun_value_not_mem _ hd, mmFun_value_not_mem _ hd]
      exact Agr.zero
  unfold kccAt
  rw [← map_one (Ideal.Quotient.mk (fnVOIdeal (ext0 T x)))]
  exact congrArg (Ideal.Quotient.mk (fnVOIdeal (ext0 T x))) (Subtype.ext hx)

private theorem coeff_iteratedTensor_zero {D : Fin 0 → ∀ c : Pt M k, Dist (ext0 S c) 1} :
    JointSlices S (fun c => iteratedTensorDist (fun j => D j c)) := by
  let R : RepFam S (coeffRadii M k) 0 := ⟨[⟨0, coeff_mmFamily S⟩], []⟩
  refine ⟨R, fun c r e hr he => ⟨coeff_slice_base S c r e, ?_⟩⟩
  let T := sce (ext0 S c) r e
  let a := coeffRadiiPt c r e hr he
  let F : IRep T 0 := ⟨mmFun T, coeff_mmFirstInv T⟩
  have hv : (Submodule.Quotient.mk F : IFn T 0) =
      (iteratedTensorDist (fun j => D j c)).fam r e hr he := by
    apply ifn_ext
    intro x
    rw [valueKCC_mk, coeff_mmKccAt, valueKCC_eq_valAt]
    have hx := val_iteratedTensorDist (fun j => D j c) (ext0 T x)
      ((base_subset_ext0 (ext0 S c) (pt2 r e)).trans (base_subset_ext0 T x)) x
      (coord_mem_ext0 (S := T) x) r hr (base_subset_ext0 T x (c_mem_sce (ext0 S c) r e))
      e he (base_subset_ext0 T x (e_mem_sce (ext0 S c) r e)) (fun i => i.elim0)
    simpa only [Dist.val, Fin.prod_univ_zero] using hx.symm
  rw [← hv]
  exact coeff_presents_of_fun R a T (coeff_slice_base S c r e) F
    (coeff_mmFamily_fun a T (coeff_slice_base S c r e))

/-- The iterated tensor product of jointly presented unary distributions has a joint presentation. -/
theorem JointSlices.iteratedTensor {D : Fin n → ∀ c : Fin k → VF M, Dist (ext0 S c) 1}
    (h : ∀ j, JointSlices S (D j)) : JointSlices S (fun c => iteratedTensorDist (fun j => D j c)) := by
  induction n with
  | zero => exact coeff_iteratedTensor_zero
  | succ n ih => exact JointSlices.tensor (ih (fun j => h j.castSucc)) (h (Fin.last n))

private theorem coeff_toKCC_smul_mk (T : Setting M) (q : KR T) (F : IRep T n) :
    toKCC T q • (Submodule.Quotient.mk F : IFn T n) = Submodule.Quotient.mk (q • F) := by
  rw [toKCC, RingHom.comp_apply, kcc_smul_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change convFirst T (q • mmFun T) F.val = q • F.val
  exact (convFirst_smul_left q (mmFun T) F.val).trans
    (congrArg (fun f : T.Fun (1 + n) => q • f) (convFirst_one F.val F.property))

private theorem coeff_smulObj_presents {d : ℕ} (U : ObjFam S W d) (R : RepFam S W n)
    (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) {f : IFn T n}
    (hf : R.Presents a T h f) :
    (R.smulObj U).Presents a T h (toKCC T (classKR T (U.over a T h)) • f) := by
  obtain ⟨hF, rfl⟩ := hf
  rw [coeff_toKCC_smul_mk]
  exact coeff_presents_of_fun _ a T h _ (coeff_smulObj_fun U R a T h)

private def coeff_forgetRadii (S : Setting M) (k : ℕ) : Bounded.PullMap (Base S) (k + 2) k :=
  coeff_exprMap (Base S) (fun i => .var (Fin.castAdd 2 i))

private theorem coeff_pullback_over_coord {d : ℕ} (U : ObjFam S (Set.univ : Set (Pt M k)) d)
    (a : coeffRadii M k) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T)
    (c : Pt M k) (hc : (coeff_forgetRadii S k).θ a.val = c)
    (hCT : Base (ext0 S c) ⊆ Base T) :
    (U.pullback (coeff_forgetRadii S k) (fun _ => Set.mem_univ _)).over a T h =
      U.over ⟨c, Set.mem_univ _⟩ T hCT := by
  subst c
  exact ObjFam.pullback_over U (coeff_forgetRadii S k) (fun _ => Set.mem_univ _) a T h

/-- Multiplication by the coefficient class of a definable object family preserves joint presentations. -/
theorem JointSlices.kccSmul_obj {D : ∀ c : Fin k → VF M, Dist (ext0 S c) n} (h : JointSlices S D)
    {d : ℕ} (U : ObjFam S (Set.univ : Set (Fin k → VF M)) d) :
    JointSlices S (fun c => (D c).kccSmul
      (toKCC (ext0 S c) (classKR (ext0 S c) (U.obj ⟨c, Set.mem_univ _⟩)))) := by
  obtain ⟨R, hR⟩ := h
  let U' : ObjFam S (coeffRadii M k) d := U.pullback (coeff_forgetRadii S k) (fun _ => Set.mem_univ _)
  refine ⟨R.smulObj U', fun c r e hr he => ?_⟩
  obtain ⟨hle, hpres⟩ := hR c r e hr he
  let a := coeffRadiiPt c r e hr he
  let T := sce (ext0 S c) r e
  let hCT := base_subset_ext0 (ext0 S c) (pt2 r e)
  have hclass : classKR T (U'.over a T hle) =
      Bounded.baseChangeKRC (ext0 S c).hc G hCT
        (classKR (ext0 S c) (U.obj ⟨c, Set.mem_univ _⟩)) := by
    have hp : (coeff_forgetRadii S k).θ a.val = c := funext (Fin.append_left c (pt2 r e))
    refine (congrArg (classKR T) (coeff_pullback_over_coord U a T hle c hp hCT)).trans ?_
    simp only [classKR, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls, ObjFam.over]
    rfl
  refine ⟨hle, ?_⟩
  change (R.smulObj U').Presents a T hle (kccBc hCT (toKCC (ext0 S c) _) • _)
  rw [kccBc_toKCC, ← hclass]
  exact coeff_smulObj_presents U' R a T hle hpres

private def coeff_valueCarrier (S : Setting M) (i : Fin k) :
    DefSet (rawMixedSpace (M := M) (k + 0) 0) (Base S) where
  carrier := {p | p.1 i ≠ 0}
  definable := by
    let U := DefSet.univ (rawMixedSpace (M := M) k 0) (Base S)
    have h0 : (Base S).DefinableFun LRV (fun _ : (Fin k ⊕ Fin 0 → M) => (0 : VF M).val) :=
      LRV.definableFun_const _ S.zero_mem_base
    have hd := (Set.DefinableFun.proj LRV (i := (.inl i : Fin k ⊕ Fin 0))).ofPred_eq h0
    change (Base S).Definable LRV _
    have hu : (Base S).Definable LRV ((rawMixedSpace (M := M) k 0).preimage Set.univ) := U.definable
    convert hu.inter hd.compl using 1
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      refine ⟨⟨hz, Set.mem_univ _⟩, fun he => hn (Subtype.ext ?_)⟩
      exact (congrFun (mixedValues_decode (M := M) ⟨z, hz⟩) (.inl i)).trans he
    · rintro ⟨⟨hz, -⟩, hn⟩
      refine ⟨hz, fun he => hn ?_⟩
      exact (congrFun (mixedValues_decode (M := M) ⟨z, hz⟩) (.inl i)).symm.trans (congrArg Subtype.val he)

private def coeff_scalarProj (S : Setting M) (i : Fin k) :
    Map (coeff_valueCarrier S i) (DefSet.univ (rawVFSpace (M := M) 1) (Base S)) := by
  let value (p : Mixed M k 0) : Pt M 1 := fun _ => p.1 i
  let codes (z : Fin k ⊕ Fin 0 → M) : Fin 1 → M := fun _ => z (.inl i)
  have hc (z : (rawMixedSpace (M := M) k 0).domain) :
      vfValues (value ((rawMixedSpace (M := M) k 0).decode z)) = codes z.val :=
    funext fun _ => congrFun (mixedValues_decode (M := M) z) (.inl i)
  exact Map.ofCodes (coeff_valueCarrier S i) value codes (fun _ => Set.DefinableFun.proj LRV)
    (fun z => ⟨value ((rawMixedSpace (M := M) k 0).decode z), hc z⟩)
    (fun z => vfValues_injective ((vfValues_decode _).trans (hc z).symm))

private def coeff_valueGObj (S : Setting M) (i : Fin k) : Bounded.GObj (Base S) (k + 0) :=
  ⟨0, coeff_valueCarrier S i, (scalarGammaValueMap _).comp (coeff_scalarProj S i)⟩

private theorem coeff_valueGObj_mem (a : Pt M k) (i : Fin k) (p : Mixed M 0 0) :
    p ∈ (Bounded.fibreSet (coeff_valueGObj S i).carrier a).carrier ↔ a i ≠ 0 := by
  change Fin.append a p.1 i ≠ 0 ↔ a i ≠ 0
  rw [show p.1 = Fin.elim0 from Subsingleton.elim _ _, Bounded.append_elim0_eq]

private def coeff_valueFam (S : Setting M) (i : Fin k) : ObjFam S (Set.univ : Set (Pt M k)) 0 where
  X := coeff_valueGObj S i
  ok a := by
    refine ⟨⟨(Bounded.fibreSet (coeff_valueGObj S i).carrier a.val).definable,
      ⟨1, fun _ _ j => j.elim0⟩, ⟨1, fun _ _ j => j.elim0⟩,
      fun _ => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩,
      fun _ => ⟨Fin.elim0, fun j => j.elim0, ?_⟩,
      fun y => ?_⟩
    · intro x y _
      rw [show x = y from funext (fun j : Fin 0 => j.elim0)]
    · intro x y hx hy _
      exact congrArg _ (Subtype.ext (Prod.ext (funext (fun j : Fin 0 => j.elim0)) rfl))
    · change {t : Fin 0 → RVInfinity M | (y, t) ∈ _}.Finite
      exact Set.toFinite _

private theorem coeff_valueFam_class (S : Setting M) (i : Fin k) (a : Pt M k) :
    let T := ext0 S a
    classKR T ((coeff_valueFam S i).obj ⟨a, Set.mem_univ _⟩) =
      if h : a i ≠ 0 then T.jac (a i) h (coord_mem_ext0 a i) else 0 := by
  let T := ext0 S a
  let A := (coeff_valueFam S i).obj ⟨a, Set.mem_univ _⟩
  change classKR T A = if h : a i ≠ 0 then T.jac (a i) h (coord_mem_ext0 a i) else 0
  by_cases h : a i ≠ 0
  · rw [dite_eq_left h]
    have he : A = Bounded.ptObj T.hc (T.value_named _ h (coord_mem_ext0 a i)) := by
      refine Bounded.obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
      · change p ∈ (Bounded.fibreSet (coeff_valueGObj S i).carrier a).carrier ↔ True
        exact (coeff_valueGObj_mem a i p).trans (iff_true_intro h)
      · apply Subtype.ext
        have e : Fin.append a p.1 i = a i := by
          rw [show p.1 = Fin.elim0 from Subsingleton.elim _ _, Bounded.append_elim0_eq]
        change ((scalarGammaValueMap (Base S) ⟨fun _ => Fin.append a p.1 i, Set.mem_univ _⟩).val : Gamma M).val =
          (1 * finiteValue (a i) h : Gamma M).val
        rw [one_mul, finiteValue_val, scalarGammaValueMap_nonzero]
        · rw [e]
        · simpa only [e] using h
    rw [he]
    rfl
  · rw [dite_eq_right h]
    have he : A = DiamondGrothendieck.emptyObject (S := Base T) T.hc 0 := by
      refine Bounded.obj_ext rfl (fun p => ?_) (fun p hA _ => ?_)
      · change p ∈ (Bounded.fibreSet (coeff_valueGObj S i).carrier a).carrier ↔ False
        exact (coeff_valueGObj_mem a i p).trans (iff_false_intro h)
      · exact (h ((coeff_valueGObj_mem a i p).mp hA)).elim
    rw [he]
    unfold classKR Bounded.cls
    rw [ringClass_empty, map_zero]

/-- Multiplication by the valuation class of a parameter coordinate preserves joint presentations.
The scalar is zero where the coordinate vanishes. -/
theorem JointSlices.kccSmul_value {D : ∀ c : Fin k → VF M, Dist (ext0 S c) n} (h : JointSlices S D)
    (i : Fin k) :
    JointSlices S (fun c => (D c).kccSmul
      (if hc : c i ≠ 0 then toKCC (ext0 S c) ((ext0 S c).jac (c i) hc (coord_mem_ext0 c i)) else 0)) := by
  have hs := h.kccSmul_obj (coeff_valueFam S i)
  convert hs using 1
  ext c
  apply congrArg (D c).kccSmul
  have he := coeff_valueFam_class S i c
  dsimp only at he
  rw [he]
  split_ifs <;> simp only [map_zero]

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.JointSlices.tensor
#print axioms FourierSection5.Bdd.JointSlices.kccSmul_obj
#print axioms FourierSection5.Bdd.JointSlices.kccSmul_value
#print axioms FourierSection5.Bdd.JointSlices.iteratedTensor
