import FourierSection5.QuestionCUniform
import FourierSection5.BoundedLibrary
import FourierSection2.BoundedPullback
import FourierSection2.BoundedSettingBC

/-!
# Uniform presentations for the Fourier transform

Pull back the input presentation to the radii `(fr c e, c⁻¹)`. The output box bounds
the frequency coordinates of the phase translation, and integration moves the input
coordinates into the auxiliary block. The open-ball Fourier formula accounts for
the convolution in `pieceFam` and gives the open-ball volume factor. The other
volume factor comes from `fourierPiece`. Both factors are represented by products
with polydiscs.
-/

set_option autoImplicit false
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct DiamondIntegral.Section6.DiamondGrothendieck
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private abbrev Base (S : Setting M) : Set M := S.C.base
private abbrev Pt (M : Type) [LRV.Structure M] (n : ℕ) := Fin n → VF M
local notation "G" => ModelValueGroup M

variable {S T : Setting M} {l k k' n m : ℕ} {W : Set (Pt M l)}

private def withParams (l : ℕ) (σ : Fin k ≃ Fin k') : Fin (l + k) ≃ Fin (l + k') :=
  finSumFinEquiv.symm.trans (((Equiv.refl (Fin l)).sumCongr σ).trans finSumFinEquiv)

omit [M ⊨ Axioms.ACVF] in
private theorem withParams_comp {a : Pt M l} (σ : Fin k ≃ Fin k') (y : Pt M k') :
    Fin.append a y ∘ withParams l σ = Fin.append a (y ∘ σ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [withParams]

/-- Reindex fibre coordinates, leaving the parameter coordinates fixed. -/
def ObjFam.reindex (F : ObjFam S W k) (σ : Fin k ≃ Fin k') : ObjFam S W k' := by
  let X : Bounded.GObj (Base S) (l + k') :=
    ⟨F.X.labels, Bounded.permSet (withParams l σ) F.X.carrier,
      F.X.form.comp (Bounded.permLift (withParams l σ) F.X.carrier)⟩
  refine ⟨X, fun a => ?_⟩
  let A := Bounded.permObj σ (F.X.fibre a.val (F.ok a))
  have hcar : (Bounded.fibreSet X.carrier a.val).carrier = A.carrier.carrier := by
    ext p
    change (Fin.append a.val p.1 ∘ withParams l σ, p.2) ∈ F.X.carrier.carrier ↔
      (Fin.append a.val (p.1 ∘ σ), p.2) ∈ F.X.carrier.carrier
    exact Iff.of_eq (congrArg (fun w : Pt M (l + k) =>
      ((w, p.2) : Mixed M (l + k) F.X.labels) ∈ F.X.carrier.carrier)
      (withParams_comp σ p.1))
  have hform (p : Mixed M k' X.labels)
      (hp : p ∈ (Bounded.fibreSet X.carrier a.val).carrier) :
      gammaMapValue (X.fibreForm a.val) ⟨p, hp⟩ =
        gammaMapValue A.form ⟨p, hcar ▸ hp⟩ := by
    apply congrArg (gammaMapValue F.X.form)
    exact Subtype.ext (Prod.ext (withParams_comp σ p.1) rfl)
  refine ⟨hcar ▸ A.proper, fun t => ?_, fun y => ?_⟩
  · obtain ⟨α, hα, hcov⟩ := A.formCovariant t
    refine ⟨α, hα, fun y z hy hz hyz => ?_⟩
    exact (hform (y, t) hy).trans ((hcov y z _ _ hyz).trans (hform (z, t) hz).symm)
  · change {t | (y, t) ∈ (Bounded.fibreSet X.carrier a.val).carrier}.Finite
    rw [hcar]
    exact A.finiteRV y

theorem ObjFam.reindex_over (F : ObjFam S W k) (σ : Fin k ≃ Fin k') (a : W)
    (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    (F.reindex σ).over a T h = Bounded.permObj σ (F.over a T h) := by
  refine Bounded.obj_ext rfl (fun p => ?_) (fun p _ _ => ?_)
  · change (Fin.append a.val p.1 ∘ withParams l σ, p.2) ∈ F.X.carrier.carrier ↔
      (Fin.append a.val (p.1 ∘ σ), p.2) ∈ F.X.carrier.carrier
    exact Iff.of_eq (congrArg (fun w : Pt M (l + k) =>
      ((w, p.2) : Mixed M (l + k) F.X.labels) ∈ F.X.carrier.carrier)
      (withParams_comp σ p.1))
  · apply congrArg (gammaMapValue F.X.form)
    exact Subtype.ext (Prod.ext (withParams_comp σ p.1) rfl)

private def pintEquiv (n m j : ℕ) :
    Fin ((1 + (n + m)) + j) ≃ Fin ((1 + n) + (m + j)) :=
  (liftEquiv (finCongr (Nat.add_assoc 1 n m).symm) j).trans
    (finCongr (Nat.add_assoc (1 + n) m j))

/-- Integrate over the last `m` function coordinates by making them auxiliary coordinates. -/
def RepFam.pint (R : RepFam S W (n + m)) : RepFam S W n :=
  let term (F : Σ j : ℕ, ObjFam S W ((1 + (n + m)) + j)) :
      Σ j : ℕ, ObjFam S W ((1 + n) + j) :=
    ⟨m + F.1, F.2.reindex (pintEquiv n m F.1)⟩
  ⟨R.pos.map term, R.neg.map term⟩

/-- Specializing a partial integral gives the partial integral of the specialization. -/
theorem RepFam.repAt_pint (R : RepFam S W (n + m)) (a : W)
    (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    R.pint.repAt a T h =
      (reindexRep (finCongr (Nat.add_assoc 1 n m).symm) (R.repAt a T h)).pint := by
  simp only [RepFam.pint, RepFam.repAt, reindexRep, Bounded.Rep.pint, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro F _
  all_goals
    simp only [Function.comp_apply, reindexHom, Bounded.HomRep.pint]
    rw [ObjFam.reindex_over, Bounded.permObj_trans]
    rfl

section Product

variable {d : ℕ}

private def productGObj (X : Bounded.GObj (Base S) (l + k))
    (Y : Bounded.GObj (Base S) (l + d)) : Bounded.GObj (Base S) (l + (k + d)) :=
  let P := mixedProductDomain X.carrier Y.carrier
  let f := (mixedUnpack X.carrier Y.carrier).comp (Bounded.pullLift (Bounded.fdiag l k d) P)
  ⟨X.labels + Y.labels, Bounded.pullSet (Bounded.fdiag l k d) P,
    gammaMapMul S.hc (X.form.comp ((Map.prodFst X.carrier Y.carrier).comp f))
      (Y.form.comp ((Map.prodSnd X.carrier Y.carrier).comp f))⟩

private theorem productGObj_fibre_carrier (F : ObjFam S W k) (U : ObjFam S W d) (a : W) :
    (Bounded.fibreSet (productGObj F.X U.X).carrier a.val).carrier =
      (mixedProductDomain (F.X.fibre a.val (F.ok a)).carrier
        (U.X.fibre a.val (U.ok a)).carrier).carrier := by
  ext p
  change (Fin.append a.val p.1 ∘ Bounded.fdiag l k d, p.2) ∈
      (mixedProductDomain F.X.carrier U.X.carrier).carrier ↔
    p ∈ (mixedProductDomain (F.X.fibre a.val (F.ok a)).carrier
      (U.X.fibre a.val (U.ok a)).carrier).carrier
  refine (mem_mixedProductDomain F.X.carrier U.X.carrier _).trans
    (Iff.trans ?_ (mem_mixedProductDomain (F.X.fibre a.val (F.ok a)).carrier
      (U.X.fibre a.val (U.ok a)).carrier p).symm)
  exact and_congr
    (Iff.of_eq (congrArg (fun w : Pt M (l + k) =>
      ((w, p.2 ∘ Fin.castAdd U.X.labels) : Mixed M (l + k) F.X.labels) ∈ F.X.carrier.carrier)
      (Bounded.fdiag_left a.val p.1)))
    (Iff.of_eq (congrArg (fun w : Pt M (l + d) =>
      ((w, p.2 ∘ Fin.natAdd F.X.labels) : Mixed M (l + d) U.X.labels) ∈ U.X.carrier.carrier)
      (Bounded.fdiag_right a.val p.1)))

private theorem productGObj_fibre_form (F : ObjFam S W k) (U : ObjFam S W d) (a : W)
    (p : Mixed M (k + d) (F.X.labels + U.X.labels))
    (hp : p ∈ (Bounded.fibreSet (productGObj F.X U.X).carrier a.val).carrier)
    (hp' : p ∈ (mixedProductDomain (F.X.fibre a.val (F.ok a)).carrier
      (U.X.fibre a.val (U.ok a)).carrier).carrier) :
    gammaMapValue ((productGObj F.X U.X).fibreForm a.val) ⟨p, hp⟩ =
      gammaMapValue (productForm S.hc (F.X.fibre a.val (F.ok a))
        (U.X.fibre a.val (U.ok a))) ⟨p, hp'⟩ := by
  let q : mixedProductDomain F.X.carrier U.X.carrier :=
    ⟨(Fin.append a.val p.1 ∘ Bounded.fdiag l k d, p.2), hp⟩
  have hu := unpack_val F.X.carrier U.X.carrier q
  have hleft : (Map.prodFst F.X.carrier U.X.carrier (mixedUnpack F.X.carrier U.X.carrier q)).val =
      (Fin.append a.val (p.1 ∘ Fin.castAdd d), p.2 ∘ Fin.castAdd U.X.labels) :=
    (congrArg Prod.fst hu).trans (Prod.ext (Bounded.fdiag_left a.val p.1) rfl)
  have hright : (Map.prodSnd F.X.carrier U.X.carrier (mixedUnpack F.X.carrier U.X.carrier q)).val =
      (Fin.append a.val (p.1 ∘ Fin.natAdd k), p.2 ∘ Fin.natAdd F.X.labels) :=
    (congrArg Prod.snd hu).trans (Prod.ext (Bounded.fdiag_right a.val p.1) rfl)
  refine Eq.trans ?_ (productForm_value S.hc (F.X.fibre a.val (F.ok a))
    (U.X.fibre a.val (U.ok a)) p.1 p.2 hp').symm
  change gammaMapValue F.X.form (Map.prodFst F.X.carrier U.X.carrier
      (mixedUnpack F.X.carrier U.X.carrier q)) *
    gammaMapValue U.X.form (Map.prodSnd F.X.carrier U.X.carrier
      (mixedUnpack F.X.carrier U.X.carrier q)) = _
  exact congrArg₂ (· * ·)
    (congrArg (gammaMapValue F.X.form) (Subtype.ext hleft))
    (congrArg (gammaMapValue U.X.form) (Subtype.ext hright))

/-- Take the product of two families over their common parameter tuple. -/
def ObjFam.product (F : ObjFam S W k) (U : ObjFam S W d) : ObjFam S W (k + d) where
  X := productGObj F.X U.X
  ok a := by
    let A := VFObject.product S.hc (F.X.fibre a.val (F.ok a)) (U.X.fibre a.val (U.ok a))
    have hcar := productGObj_fibre_carrier F U a
    refine ⟨hcar ▸ A.proper, fun t => ?_, fun y => ?_⟩
    · obtain ⟨α, hα, hcov⟩ := A.formCovariant t
      exact ⟨α, hα, fun y z hy hz hyz =>
        (productGObj_fibre_form F U a (y, t) hy (hcar ▸ hy)).trans
          ((hcov y z _ _ hyz).trans (productGObj_fibre_form F U a (z, t) hz (hcar ▸ hz)).symm)⟩
    · change {t | (y, t) ∈ (Bounded.fibreSet (productGObj F.X U.X).carrier a.val).carrier}.Finite
      rw [hcar]
      exact A.finiteRV y

theorem ObjFam.product_over (F : ObjFam S W k) (U : ObjFam S W d) (a : W)
    (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    (F.product U).over a T h = VFObject.product T.hc (F.over a T h) (U.over a T h) := by
  refine Bounded.obj_ext rfl (fun p => ?_) (fun p hp hp' => ?_)
  · change p ∈ (Bounded.fibreSet (productGObj F.X U.X).carrier a.val).carrier ↔
      p ∈ (mixedProductDomain (F.X.fibre a.val (F.ok a)).carrier
        (U.X.fibre a.val (U.ok a)).carrier).carrier
    exact Iff.of_eq (congrArg (fun A : Set (Mixed M (k + d) (F.X.labels + U.X.labels)) =>
      p ∈ A) (productGObj_fibre_carrier F U a))
  · have hf := productGObj_fibre_form F U a p hp hp'
    have e₁ := productForm_value S.hc (F.X.fibre a.val (F.ok a))
      (U.X.fibre a.val (U.ok a)) p.1 p.2 hp'
    have e₂ := productForm_value T.hc (F.over a T h) (U.over a T h) p.1 p.2 hp'
    exact hf.trans (e₁.trans e₂.symm)

private def smulFamTerm (U : ObjFam S W d) (F : Σ j : ℕ, ObjFam S W ((1 + n) + j)) :
    Σ j : ℕ, ObjFam S W ((1 + n) + j) :=
  ⟨F.1 + d, (F.2.product U).reindex (finCongr (Nat.add_assoc (1 + n) F.1 d))⟩

/-- Multiply by the class of the object family, appending its coordinates as auxiliary variables. -/
def RepFam.smulObj (U : ObjFam S W d) (R : RepFam S W n) : RepFam S W n :=
  ⟨R.pos.map (smulFamTerm U), R.neg.map (smulFamTerm U)⟩

theorem RepFam.repAt_smulObj (U : ObjFam S W d) (R : RepFam S W n) (a : W)
    (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    (R.smulObj U).repAt a T h = smulRep T (U.over a T h) (R.repAt a T h) := by
  simp only [RepFam.smulObj, RepFam.repAt, smulRep, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro F _
  all_goals
    simp only [Function.comp_apply, smulFamTerm, smulHom,
      ObjFam.reindex_over, ObjFam.product_over]

end Product

section Pullback

variable {S : Setting M} {l l' k n : ℕ}
  {W : Set (Pt M l)} {W' : Set (Pt M l')}

private def PullMap.appendId (φ : Bounded.PullMap (Base S) l' l) (k : ℕ) :
    Bounded.PullMap (Base S) (l' + k) (l + k) where
  θ z := Fin.append (φ.θ (z ∘ Fin.castAdd k)) (z ∘ Fin.natAdd l')
  codes z := Fin.append (φ.codes (z ∘ Fin.castAdd k)) (z ∘ Fin.natAdd l')
  codes_def i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using
        (φ.codes_def j).comp (g := fun z : Fin (l' + k) → M => z ∘ Fin.castAdd k)
          (fun _ => Set.DefinableFun.proj LRV)
    · simpa only [Fin.append_right, Function.comp_apply] using
        (Set.DefinableFun.proj LRV (A := Base S) (i := Fin.natAdd l' j))
  codes_eq z := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.append _ _ (Fin.castAdd k j) = (Fin.append _ _ (Fin.castAdd k j) : VF M).val
      rw [Fin.append_left, Fin.append_left]
      exact congrFun (φ.codes_eq (z ∘ Fin.castAdd k)) j
    · change Fin.append _ _ (Fin.natAdd l j) = (Fin.append _ _ (Fin.natAdd l j) : VF M).val
      rw [Fin.append_right, Fin.append_right]
      rfl

private theorem PullMap.appendId_append (φ : Bounded.PullMap (Base S) l' l)
    (a : Pt M l') (y : Pt M k) :
    (PullMap.appendId φ k).θ (Fin.append a y) = Fin.append (φ.θ a) y := by
  dsimp [PullMap.appendId]
  rw [show Fin.append a y ∘ Fin.castAdd k = a from funext (Fin.append_left a y),
    show Fin.append a y ∘ Fin.natAdd l' = y from funext (Fin.append_right a y)]

private def pullGObj {p q : ℕ} (φ : Bounded.PullMap (Base S) p q)
    (X : Bounded.GObj (Base S) q) : Bounded.GObj (Base S) p :=
  ⟨X.labels, φ.pullSet X.carrier, X.form.comp (φ.pullLift X.carrier)⟩

private theorem PullMap.coord_definable (φ : Bounded.PullMap (Base S) l' l)
    (a : Pt M l') (i : Fin l) :
    (Bounded.adjoinPt (Base S) a).Definable₁ LRV {(φ.θ a i).val} := by
  have h := ((φ.codes_def i).mono (Bounded.subset_adjoinPt (Base S) a)).comp
    (g := fun _ : Fin 1 → M => vfValues a)
    (fun j => LRV.definableFun_const _ (Or.inr ⟨j, rfl⟩))
  exact (Set.DefinableFun.proj LRV (i := (0 : Fin 1))).ofPred_eq
    (show (Bounded.adjoinPt (Base S) a).DefinableFun LRV (fun _ : Fin 1 → M => (φ.θ a i).val) by
      simpa only [Function.comp_apply, φ.codes_eq, vfValues] using h)

private theorem PullMap.params_definable (φ : Bounded.PullMap (Base S) l' l)
    (a : Pt M l') : ∀ b ∈ Bounded.adjoinPt (Base S) (φ.θ a),
      (Bounded.adjoinPt (Base S) a).Definable₁ LRV {b} := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact Bounded.definable₁_of_mem (Or.inl hb)
  · exact PullMap.coord_definable φ a i

theorem pullback_base_le (φ : Bounded.PullMap (Base S) l' l) (a : Pt M l') :
    Base (ext0 S (φ.θ a)) ⊆ Base (ext0 S a) :=
  S.reduce.extendVF_base_subset _ _ (PullMap.coord_definable φ a)

private theorem pullGObj_properAt (F : ObjFam S W k)
    (φ : Bounded.PullMap (Base S) l' l) (a : Pt M l') (ha : φ.θ a ∈ W) :
    (pullGObj (PullMap.appendId φ k) F.X).ProperAt a := by
  let X := pullGObj (PullMap.appendId φ k) F.X
  let Z := Bounded.descObj (PullMap.params_definable φ a)
    (F.X.fibre (φ.θ a) (F.ok ⟨φ.θ a, ha⟩))
  have hcar : (Bounded.fibreSet X.carrier a).carrier = Z.carrier.carrier := by
    ext p
    change (((PullMap.appendId φ k).θ (Fin.append a p.1), p.2) ∈ F.X.carrier.carrier) ↔
      (Fin.append (φ.θ a) p.1, p.2) ∈ F.X.carrier.carrier
    exact Iff.of_eq (congrArg
      (fun z : Pt M (l + k) => ((z, p.2) : Mixed M (l + k) F.X.labels) ∈ F.X.carrier.carrier)
      (PullMap.appendId_append φ a p.1))
  have hform (p : Mixed M k X.labels) (hp : p ∈ (Bounded.fibreSet X.carrier a).carrier) :
      gammaMapValue (X.fibreForm a) ⟨p, hp⟩ = gammaMapValue Z.form ⟨p, hcar ▸ hp⟩ := by
    let hp' : p ∈ Z.carrier.carrier := hcar ▸ hp
    have e : (⟨((PullMap.appendId φ k).θ (Fin.append a p.1), p.2), hp⟩ : F.X.carrier.carrier) =
        ⟨(Fin.append (φ.θ a) p.1, p.2), hp'⟩ :=
      Subtype.ext (Prod.ext (PullMap.appendId_append φ a p.1) rfl)
    exact congrArg (gammaMapValue F.X.form) e
  refine ⟨hcar ▸ Z.proper, fun t => ?_, fun y => ?_⟩
  · obtain ⟨α, hα, hcov⟩ := Z.formCovariant t
    exact ⟨α, hα, fun y z hy hz hcong =>
      (hform (y, t) hy).trans ((hcov y z (hcar ▸ hy) (hcar ▸ hz) hcong).trans
        (hform (z, t) hz).symm)⟩
  · change {t : Fin X.labels → RVInfinity M |
        (y, t) ∈ (Bounded.fibreSet X.carrier a).carrier}.Finite
    rw [hcar]
    exact Z.finiteRV y

/-- Pull an object family back along a definable map of its parameters. -/
def ObjFam.pullback (F : ObjFam S W k) (φ : Bounded.PullMap (Base S) l' l)
    (hW : ∀ a : W', φ.θ a.val ∈ W) : ObjFam S W' k where
  X := pullGObj (PullMap.appendId φ k) F.X
  ok a := pullGObj_properAt F φ a.val (hW a)

theorem ObjFam.pullback_over (F : ObjFam S W k) (φ : Bounded.PullMap (Base S) l' l)
    (hW : ∀ a : W', φ.θ a.val ∈ W) (a : W') (T : Setting M)
    (h : Base (ext0 S a.val) ⊆ Base T) :
    (F.pullback φ hW).over a T h =
      F.over ⟨φ.θ a.val, hW a⟩ T ((pullback_base_le φ a.val).trans h) := by
  refine Bounded.obj_ext rfl (fun p => ?_) (fun p hp hp' => ?_)
  · change (((PullMap.appendId φ k).θ (Fin.append a.val p.1), p.2) ∈ F.X.carrier.carrier) ↔
      (Fin.append (φ.θ a.val) p.1, p.2) ∈ F.X.carrier.carrier
    rw [PullMap.appendId_append]
  · have e : (⟨((PullMap.appendId φ k).θ (Fin.append a.val p.1), p.2), hp⟩ : F.X.carrier.carrier) =
        ⟨(Fin.append (φ.θ a.val) p.1, p.2), hp'⟩ :=
      Subtype.ext (Prod.ext (PullMap.appendId_append φ a.val p.1) rfl)
    exact congrArg (gammaMapValue F.X.form) e

/-- Pull all signed summands back along a definable map of parameters. -/
def RepFam.pullback (R : RepFam S W n) (φ : Bounded.PullMap (Base S) l' l)
    (hW : ∀ a : W', φ.θ a.val ∈ W) : RepFam S W' n :=
  let f := fun F : Σ j : ℕ, ObjFam S W ((1 + n) + j) =>
    (⟨F.1, F.2.pullback φ hW⟩ : Σ j : ℕ, ObjFam S W' ((1 + n) + j))
  ⟨R.pos.map f, R.neg.map f⟩

theorem RepFam.pullback_repAt (R : RepFam S W n) (φ : Bounded.PullMap (Base S) l' l)
    (hW : ∀ a : W', φ.θ a.val ∈ W) (a : W') (T : Setting M)
    (h : Base (ext0 S a.val) ⊆ Base T) :
    (R.pullback φ hW).repAt a T h =
      R.repAt ⟨φ.θ a.val, hW a⟩ T ((pullback_base_le φ a.val).trans h) := by
  unfold RepFam.pullback RepFam.repAt
  simp only [List.map_map]
  have e (F : Σ j : ℕ, ObjFam S W ((1 + n) + j)) :
      (⟨F.1, (F.2.pullback φ hW).over a T h⟩ : Bounded.HomRep (Base T) (1 + n)) =
        ⟨F.1, F.2.over ⟨φ.θ a.val, hW a⟩ T ((pullback_base_le φ a.val).trans h)⟩ := by
    rw [ObjFam.pullback_over]
  congr 1
  · exact List.map_congr_left (fun F _ => e F)
  · exact List.map_congr_left (fun F _ => e F)

theorem RepFam.pullback_presents (R : RepFam S W n) (φ : Bounded.PullMap (Base S) l' l)
    (hW : ∀ a : W', φ.θ a.val ∈ W) (a : W') (T : Setting M)
    (h : Base (ext0 S a.val) ⊆ Base T) (f : IFn T n)
    (hf : R.Presents ⟨φ.θ a.val, hW a⟩ T ((pullback_base_le φ a.val).trans h) f) :
    (R.pullback φ hW).Presents a T h f := by
  unfold RepFam.Presents at *
  rw [RepFam.pullback_repAt]
  exact hf

theorem RepFam.repAt_bc (R : RepFam S W n) (a : W) (T U : Setting M)
    (hT : Base (ext0 S a.val) ⊆ Base T) (hTU : Base T ⊆ Base U) :
    FourierSection3.Bdd.bcRep hTU (R.repAt a T hT) = R.repAt a U (hT.trans hTU) := by
  unfold FourierSection3.Bdd.bcRep RepFam.repAt
  simp only [List.map_map]
  rfl

/-- A specialization presents the base change of the IFn over any larger setting. -/
theorem RepFam.presents_bc (R : RepFam S W n) (a : W) (T U : Setting M)
    (hT : Base (ext0 S a.val) ⊆ Base T) (hTU : Base T ⊆ Base U) (f : IFn T n)
    (hf : R.Presents a T hT f) :
    R.Presents a U (hT.trans hTU) (ifnBc hTU f) := by
  unfold RepFam.Presents at hf ⊢
  obtain ⟨hF, hEq⟩ := hf
  let F : IRep T n := ⟨Quotient.mk _ (R.repAt a T hT), hF⟩
  have hFUn : (irepBc hTU F).1 = Quotient.mk _ (R.repAt a U (hT.trans hTU)) := by
    change Quotient.mk _ (FourierSection3.Bdd.bcRep hTU (R.repAt a T hT)) = _
    rw [R.repAt_bc a T U hT hTU]
  refine ⟨hFUn ▸ (irepBc hTU F).2, ?_⟩
  change Submodule.Quotient.mk _ = ifnBc hTU f
  rw [show f = Submodule.Quotient.mk F from hEq.symm, ifnBc_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hFUn.symm)

private def fourierRadiusExpr (i : Fin 2) : Bounded.VExpr 2 :=
  let c := Bounded.VExpr.inv (.var 0)
  let e := Bounded.VExpr.inv (.var 1)
  if i = 0 then .ite e c c e else c

/-- The parameter map supplying the input slice of the Fourier piece. -/
def fourierRadiiMap (S : Setting M) : Bounded.PullMap (Base S) 2 2 where
  θ a := pt2 (fr (a 0) (a 1)) (a 0)⁻¹
  codes z i := (fourierRadiusExpr i).code z
  codes_def i := Bounded.VExpr.code_definable _ _
  codes_eq a := by
    funext i
    rw [Bounded.VExpr.code_vfValues]
    apply congrArg Subtype.val
    fin_cases i
    · simp only [fourierRadiusExpr, Fin.zero_eta, ↓reduceIte, Bounded.VExpr.eval, fr, minPt]
      simp only [DiamondIntegral.Section7.Lemma720.vfValue_le_iff modelValued_compatible]
      rfl
    · rfl

theorem fourierRadiiMap_mem (S : Setting M) (a : Radii M) :
    (fourierRadiiMap S).θ a.val ∈ Radii M :=
  ⟨fr_ne_zero a.property.1 a.property.2, inv_ne_zero a.property.1⟩

/-- Reindex the family by the radii used as input to the Fourier pieces. -/
def RepFam.fourierInput (R : RepFam S (Radii M) n) : RepFam S (Radii M) n :=
  R.pullback (fourierRadiiMap S) (fourierRadiiMap_mem S)

theorem RepFam.fourierInput_presents (R : RepFam S (Radii M) n) {c e : VF M}
    (hc : c ≠ 0) (he : e ≠ 0) (f : IFn (sce S (fr c e) c⁻¹) n)
    (hf : R.Presents ⟨pt2 (fr c e) c⁻¹, fr_ne_zero hc he, inv_ne_zero hc⟩
      (sce S (fr c e) c⁻¹) Set.Subset.rfl f) :
    R.fourierInput.Presents ⟨pt2 c e, hc, he⟩ (sce S c e) Set.Subset.rfl
      (ifnBc (sce_le (base_subset_ext0 S (pt2 c e)) (fr_mem (c_mem_sce S c e) (e_mem_sce S c e))
        (base_inv (c_mem_sce S c e))) f) := by
  apply RepFam.pullback_presents
  exact R.presents_bc _ _ _ Set.Subset.rfl _ _ hf

end Pullback

section FibreFormula

private theorem fourierIFn_indBall_eq_twist (a : Pt M n) (c : VF M) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ Base T) (hcT : c.val ∈ Base T) :
    fourierIFn T n (indBall T a c hc ha hcT) =
      toKCC T (oPow' T n c hc hcT) • twistIFn T a ha (cBox T c⁻¹ (inv_ne_zero hc) (base_inv hcT)) := by
  refine ifn_ext fun y => ?_
  rw [valueKCC_fourierIFn, ifnBc_indBall, valueKCC_kccSmul, kccBc_oPow', valueKCC_twistIFn]
  by_cases hy : InBox c⁻¹ y
  · rw [fourierAt_indBall_in _ _ _ _ _ _ _ ((inBox_inv_iff c hc y).mp hy)]
    erw [valueKCC_cBox_mem (T := T) _ (inv_ne_zero hc) (base_inv hcT) y hy, mul_one]
    exact congrArg (fun z => toKCC _ (oPow' _ n c hc ((base_subset_ext0 T y) hcT)) * z)
      (kccExp_congr _ (zero_add _))
  · rw [fourierAt_indBall_out _ _ _ _ _ _ _ (fun h => hy ((inBox_inv_iff c hc y).mpr h))]
    erw [valueKCC_cBox_not_mem (T := T) _ (inv_ne_zero hc) (base_inv hcT) y hy, mul_zero, mul_zero]

private theorem fourierDist_fam_valAt_formula (D : Dist S n) (hST : Base S ⊆ Base T)
    (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) (hcT : c.val ∈ Base T)
    (heT : e.val ∈ Base T) (a : Pt M n) (ha : ∀ i, (a i).val ∈ Base T) :
    valAt (ifnBc (sce_le hST hcT heT) ((fourierDist D).fam c e hc he)) a ha =
      if InBox e a then
        toKCC T (cPow T n (fr c e) (fr_ne_zero hc he) (fr_mem hcT heT) * oPow' T n c hc hcT) *
          fourierAt T a ha (ifnBc (sce_le hST (fr_mem hcT heT) (base_inv hcT))
            (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc)))
      else 0 := by
  by_cases hbox : InBox e a
  · rw [ite_eq_left hbox]
    change valAt (ifnBc (sce_le hST hcT heT) (pieceFam hc he (fourierPiece D c e hc he))) a ha = _
    let f := ifnBc (sce_le hST (fr_mem hcT heT) (base_inv hcT))
      (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc))
    have htw := twistIFn_of_vanish a ha f c⁻¹ (inv_ne_zero hc) (base_inv hcT)
      (fun y hy => by
        dsimp only [f]
        rw [valueKCC_ifnBc]
        erw [D.vanish _ _ _ _ _ hy, map_zero])
    rw [valAt_pieceFam hST hc he hcT heT _ a ha hbox, integral_fourierPiece D T hST c e hc he hcT heT]
    change _ * integralIFn T n (mulIFn T n (fourierIFn T n f) (indBall T a c hc ha hcT)) = _
    rw [← integral_mul_fourier, fourierIFn_indBall_eq_twist, mulIFn_kccSmul_right', integralIFn_smul]
    erw [← htw]
    rw [map_mul, mul_assoc]
    rfl
  · rw [ite_eq_right hbox, valAt_ifnBc_of_zero _ ((fourierDist D).vanish c e hc he a hbox)]

end FibreFormula

section Phase

open Bounded (VExpr)
private abbrev phaseInput (n j : ℕ) := ((1 + n) + n) + j
private abbrev phaseSource (n j : ℕ) := ((1 + n) + j) + n

private abbrev idxD (n j : ℕ) : Fin (phaseInput n j) :=
  Fin.castAdd j (Fin.castAdd n (Fin.castAdd n 0))

private abbrev idxB {n j : ℕ} (i : Fin n) : Fin (phaseInput n j) :=
  Fin.castAdd j (Fin.castAdd n (Fin.natAdd 1 i))

private abbrev idxY {n j : ℕ} (i : Fin n) : Fin (phaseInput n j) :=
  Fin.castAdd j (Fin.natAdd (1 + n) i)

private abbrev idxZ {n j : ℕ} (i : Fin j) : Fin (phaseInput n j) :=
  Fin.natAdd ((1 + n) + n) i

private def phasePt {n j : ℕ} (p : Pt M (phaseInput n j)) : Pt M (phaseSource n j) :=
  Fin.append (Fin.append
    (Bounded.radPt (p (idxD n j) - ∑ i, p (idxB i) * p (idxY i))
      (p ∘ idxY)) (p ∘ idxZ)) (p ∘ idxB)

private theorem phasePt_append {n j : ℕ} (d : Pt M 1) (b y : Pt M n) (z : Pt M j) :
    phasePt (Fin.append (Fin.append (Fin.append d b) y) z) =
      Fin.append (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) z) b := by
  simp [phasePt, Function.comp_def, Fin.append_left, Fin.append_right]

private def dotExpr {n j : ℕ} : List (Fin n) → VExpr (phaseInput n j)
  | [] => .zero
  | i :: is => .add (.mul (.var (idxB i)) (.var (idxY i))) (dotExpr is)

private theorem eval_dotExpr {n j : ℕ} (p : Pt M (phaseInput n j)) (is : List (Fin n)) :
    (dotExpr is).eval p = (is.map fun i => p (idxB i) * p (idxY i)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [dotExpr, VExpr.eval, List.map_cons, List.sum_cons, ih]

private def phaseExpr (n j : ℕ) : Fin (phaseSource n j) → VExpr (phaseInput n j) :=
  Fin.append (Fin.append
    (Fin.append (fun _ : Fin 1 => .sub (.var (idxD n j)) (dotExpr (List.finRange n)))
      (fun i => .var (idxY i))) (fun i => .var (idxZ i))) (fun i => .var (idxB i))

private def phaseMap (A : Set M) (n j : ℕ) : Bounded.PullMap A (phaseInput n j) (phaseSource n j) where
  θ := phasePt
  codes := fun p i => (phaseExpr n j i).code p
  codes_def := fun i => (phaseExpr n j i).code_definable A
  codes_eq p := by
    funext i
    rw [VExpr.code_vfValues]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp [phaseExpr, phasePt, Bounded.radPt, vfValues, VExpr.eval_sub,
            eval_dotExpr, VExpr.eval]
          rw [Fin.sum_univ_def]
          rfl
        · simp [phaseExpr, phasePt, Bounded.radPt, vfValues, VExpr.eval]
      · simp [phaseExpr, phasePt, vfValues, VExpr.eval]
    · simp [phaseExpr, phasePt, vfValues, VExpr.eval]

private theorem phasePt_continuous {n j : ℕ} :
    Continuous (phasePt (M := M) (n := n) (j := j)) := by
  simp only [continuous_pi_iff]
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [phasePt, Bounded.radPt, Fin.append_left]
        apply continuous_iff_continuousAt.mpr
        intro p
        have hGood : ∀ is : List (Fin n), Bounded.SL2Psi.Good (dotExpr (j := j) is) p := by
          intro is
          induction is with
          | nil => trivial
          | cons i is ih => exact ⟨⟨trivial, trivial⟩, ih⟩
        have h := Bounded.SL2Psi.continuousAt_eval modelValued_compatible
          (.sub (.var (idxD n j)) (dotExpr (List.finRange n))) p ⟨trivial, hGood _⟩
        convert h using 1
        funext q
        rw [VExpr.eval_sub, eval_dotExpr, Fin.sum_univ_def]
        rfl
      · simp only [phasePt, Bounded.radPt, Fin.append_left, Fin.append_right, Function.comp_apply]
        exact continuous_apply _
    · simp only [phasePt, Fin.append_left, Fin.append_right, Function.comp_apply]
      exact continuous_apply _
  · simp only [phasePt, Fin.append_right, Function.comp_apply]
    exact continuous_apply _

private theorem phaseMap_good {A : Set M} {n j : ℕ}
    (X : VFObject (M := M) A (phaseSource n j)) : Bounded.PullMap.Good (phaseMap A n j) X := by
  refine ⟨⟨Set.univ, isClopen_univ, phasePt_continuous.continuousOn, fun _ _ _ => Set.mem_univ _⟩, ?_⟩
  obtain ⟨γ, hγ⟩ := X.proper.vfBounded
  obtain ⟨s, hs, rfl⟩ := exists_rep γ
  have hss : s * s ≠ 0 := by
    intro h
    have hv := congrArg (Valued.v (R := VF M)) h
    rw [map_mul, map_zero] at hv
    exact (mul_pos (v_pos hs) (v_pos hs)).ne' hv
  let ρ := min (finiteValue s hs) (finiteValue (s * s) hss)
  have hρ₁ : ρ.val ≤ (finiteValue s hs).val := show ρ ≤ finiteValue s hs from min_le_left _ _
  have hρ₂ : ρ.val ≤ (finiteValue (s * s) hss).val :=
    show ρ ≤ finiteValue (s * s) hss from min_le_right _ _
  refine ⟨ρ, fun p hp k => ?_⟩
  let w := p.1
  have hcoord (i : Fin (phaseSource n j)) : Valued.v (phasePt w i) ≤ Valued.v s := by
    exact (vle_iff s _).mp (hγ (phasePt w, p.2) hp i)
  have hb (i : Fin n) : Valued.v (w (idxB i)) ≤ Valued.v s := by
    simpa [phasePt] using hcoord (Fin.natAdd ((1 + n) + j) i)
  have hy (i : Fin n) : Valued.v (w (idxY i)) ≤ Valued.v s := by
    simpa [phasePt, Bounded.radPt] using
      hcoord (Fin.castAdd n (Fin.castAdd j (Fin.natAdd 1 i)))
  have hz (i : Fin j) : Valued.v (w (idxZ i)) ≤ Valued.v s := by
    simpa [phasePt] using hcoord (Fin.castAdd n (Fin.natAdd (1 + n) i))
  have hd : Valued.v (w (idxD n j) - ∑ i, w (idxB i) * w (idxY i)) ≤ Valued.v s := by
    simpa [phasePt, Bounded.radPt] using hcoord (Fin.castAdd n (Fin.castAdd j (Fin.castAdd n 0)))
  have hsum : Valued.v (∑ i, w (idxB i) * w (idxY i)) ≤ Valued.v (s * s) := by
    refine v_sum_le _ _ (fun i _ => ?_)
    rw [map_mul, map_mul]
    exact mul_le_mul' (hb i) (hy i)
  have hd' : Valued.v (w (idxD n j)) ≤ max (Valued.v s) (Valued.v (s * s)) := by
    have eq : w (idxD n j) = (w (idxD n j) - ∑ i, w (idxB i) * w (idxY i)) +
        ∑ i, w (idxB i) * w (idxY i) := (sub_add_cancel _ _).symm
    rw [eq]
    exact (Valuation.map_add _ _ _).trans (max_le_max hd hsum)
  have hlo (i : Fin (phaseInput n j)) (hi : Valued.v (w i) ≤ Valued.v s) :
      ρ.val ≤ vfValue (w i) :=
    hρ₁.trans (gamma_le_vfValue_of_v_le hs hi)
  refine Fin.addCases (fun i => ?_) (fun i => hlo _ (hz i)) k
  refine Fin.addCases (fun i => ?_) (fun i => hlo _ (hy i)) i
  refine Fin.addCases (fun i => ?_) (fun i => hlo _ (hb i)) i
  rw [Subsingleton.elim i 0]
  rcases le_max_iff.mp hd' with h | h
  · exact hlo _ h
  · exact hρ₂.trans (gamma_le_vfValue_of_v_le hss h)

private def phaseObject (S : Setting M) {A : Set M} {n j : ℕ}
    (X : VFObject (M := M) A (phaseSource n j)) : VFObject (M := M) A (phaseInput n j) :=
  (phaseMap A n j).pullObj S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible X (phaseMap_good X)

private def phaseFamilyMap (A : Set M) (l n j : ℕ) :
    Bounded.PullMap A (l + phaseInput n j) (l + phaseSource n j) where
  θ p := Fin.append (p ∘ Fin.castAdd (phaseInput n j))
    (phasePt (p ∘ Fin.natAdd l))
  codes p := Fin.append (p ∘ Fin.castAdd (phaseInput n j))
    ((phaseMap A n j).codes (p ∘ Fin.natAdd l))
  codes_def i := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [Fin.append_left, Function.comp_apply] using
        (Set.DefinableFun.proj LRV (A := A) (i := Fin.castAdd (phaseInput n j) k))
    · simpa only [Fin.append_right] using
        ((phaseMap A n j).codes_def k).comp
          (g := fun p : Fin (l + phaseInput n j) → M => p ∘ Fin.natAdd l)
          (fun _ => Set.DefinableFun.proj LRV)
  codes_eq p := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · change Fin.append _ _ (Fin.castAdd (phaseSource n j) k) =
        (Fin.append _ _ (Fin.castAdd (phaseSource n j) k) : VF M).val
      rw [Fin.append_left, Fin.append_left]
      rfl
    · change Fin.append _ _ (Fin.natAdd l k) = (Fin.append _ _ (Fin.natAdd l k) : VF M).val
      rw [Fin.append_right, Fin.append_right]
      exact congrFun ((phaseMap A n j).codes_eq (p ∘ Fin.natAdd l)) k

private theorem phaseFamilyMap_append {A : Set M} {l n j : ℕ} (a : Pt M l)
    (p : Pt M (phaseInput n j)) :
    (phaseFamilyMap A l n j).θ (Fin.append a p) = Fin.append a (phasePt p) := by
  dsimp [phaseFamilyMap]
  rw [show Fin.append a p ∘ Fin.castAdd (phaseInput n j) = a from funext (Fin.append_left a p),
    show Fin.append a p ∘ Fin.natAdd l = p from funext (Fin.append_right a p)]

section PhaseFamily
variable {S : Setting M} {l n j : ℕ} {W : Set (Pt M l)}

private def phaseGObj (F : ObjFam S W (phaseSource n j)) :
    Bounded.GObj (S.C.base : Set M) (l + phaseInput n j) :=
  let φ := phaseFamilyMap (S.C.base : Set M) l n j
  ⟨F.X.labels, φ.pullSet F.X.carrier, F.X.form.comp (φ.pullLift F.X.carrier)⟩

private theorem phaseGObj_properAt (F : ObjFam S W (phaseSource n j)) (a : W) :
    (phaseGObj F).ProperAt a.val := by
  let X := phaseGObj F
  let Z := phaseObject S (F.X.fibre a.val (F.ok a))
  have hcar : (Bounded.fibreSet X.carrier a.val).carrier = Z.carrier.carrier := by
    ext p
    change (((phaseFamilyMap (S.C.base : Set M) l n j).θ (Fin.append a.val p.1), p.2)
      ∈ F.X.carrier.carrier) ↔ (Fin.append a.val (phasePt p.1), p.2) ∈ F.X.carrier.carrier
    exact Iff.of_eq (congrArg (fun q : Pt M (l + phaseSource n j) =>
      ((q, p.2) : Mixed M (l + phaseSource n j) F.X.labels) ∈ F.X.carrier.carrier)
      (phaseFamilyMap_append (A := (S.C.base : Set M)) a.val p.1))
  have hform (p : Mixed M (phaseInput n j) X.labels)
      (hp : p ∈ (Bounded.fibreSet X.carrier a.val).carrier) :
      gammaMapValue (X.fibreForm a.val) ⟨p, hp⟩ = gammaMapValue Z.form ⟨p, hcar ▸ hp⟩ := by
    let hp' : p ∈ Z.carrier.carrier := hcar ▸ hp
    have eq : (⟨((phaseFamilyMap (S.C.base : Set M) l n j).θ (Fin.append a.val p.1), p.2), hp⟩ :
        F.X.carrier.carrier) = ⟨(Fin.append a.val (phasePt p.1), p.2), hp'⟩ :=
      Subtype.ext (Prod.ext (phaseFamilyMap_append (A := (S.C.base : Set M)) a.val p.1) rfl)
    exact congrArg (gammaMapValue F.X.form) eq
  refine ⟨hcar ▸ Z.proper, fun t => ?_, fun y => ?_⟩
  · obtain ⟨α, hα, hcov⟩ := Z.formCovariant t
    exact ⟨α, hα, fun y z hy hz hcong =>
      (hform (y, t) hy).trans ((hcov y z (hcar ▸ hy) (hcar ▸ hz) hcong).trans
        (hform (z, t) hz).symm)⟩
  · change {t : Fin X.labels → RVInfinity M |
        (y, t) ∈ (Bounded.fibreSet X.carrier a.val).carrier}.Finite
    rw [hcar]
    exact Z.finiteRV y

/-- Apply the phase translation to a family including a bounded block of frequencies. -/
def ObjFam.phase (F : ObjFam S W (phaseSource n j)) : ObjFam S W (phaseInput n j) :=
  ⟨phaseGObj F, phaseGObj_properAt F⟩

private theorem ObjFam.phase_over (F : ObjFam S W (phaseSource n j)) (a : W)
    (T : Setting M) (h : ((ext0 S a.val).C.base : Set M) ⊆ T.C.base) :
    F.phase.over a T h = phaseObject S (F.over a T h) := by
  refine Bounded.obj_ext rfl (fun p => ?_) (fun p hp hp' => ?_)
  · change (((phaseFamilyMap (S.C.base : Set M) l n j).θ (Fin.append a.val p.1), p.2)
      ∈ F.X.carrier.carrier) ↔ (Fin.append a.val (phasePt p.1), p.2) ∈ F.X.carrier.carrier
    exact Iff.of_eq (congrArg (fun q : Pt M (l + phaseSource n j) =>
      ((q, p.2) : Mixed M (l + phaseSource n j) F.X.labels) ∈ F.X.carrier.carrier)
      (phaseFamilyMap_append (A := (S.C.base : Set M)) a.val p.1))
  · have eq : (⟨((phaseFamilyMap (S.C.base : Set M) l n j).θ (Fin.append a.val p.1), p.2), hp⟩ :
        F.X.carrier.carrier) = ⟨(Fin.append a.val (phasePt p.1), p.2), hp'⟩ :=
      Subtype.ext (Prod.ext (phaseFamilyMap_append (A := (S.C.base : Set M)) a.val p.1) rfl)
    exact congrArg (gammaMapValue F.X.form) eq
end PhaseFamily

private theorem phaseHom_value (S T : Setting M) {n j : ℕ}
    (X : VFObject (M := M) (T.C.base : Set M) ((1 + n) + j))
    (B : VFObject (M := M) (T.C.base : Set M) n)
    (d : Pt M 1) (b y : Pt M n) :
    Agr T.hc
      (Bounded.valueAt T.hc G (n := (1 + n) + n) (k := j)
        (phaseObject S (VFObject.product T.hc X B)) (Fin.append (Fin.append d b) y))
      (Bounded.valueAt T.hc G (n := (1 + n) + n) (k := j)
        (prodObj T.hc (l := 0) X B) (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b)) := by
  let p := Fin.append (Fin.append d b) y
  let t := Bounded.radPt (d 0 - ∑ i, b i * y i) y
  let q := Fin.append t b
  let Y := Bounded.adjoinPt (T.C.base : Set M) p
  have hB : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (Or.inr
    ⟨Fin.castAdd n (Fin.castAdd n i), by simp [p, vfValues, Fin.append_left]⟩)
  have hb : ∀ i, (b i).val ∈ cl Y := fun i => subset_cl Y (Or.inr
    ⟨Fin.castAdd n (Fin.natAdd 1 i), by simp [p, vfValues, Fin.append_left, Fin.append_right]⟩)
  have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (Or.inr
    ⟨Fin.natAdd (1 + n) i, by simp [p, vfValues, Fin.append_right]⟩)
  have hw : (d 0 - ∑ i, b i * y i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
    (vf_sum_mem_closure Finset.univ (fun i => b i * y i) (hB T.zero_mem_base)
      (fun i _ => Bounded.vf_mul_mem_closure (hb i) (hy i)))
  have hq : Bounded.adjoinPt (T.C.base : Set M) q ⊆ cl Y :=
    adjoinPt_sub_cl hB _ (append_closure (append_closure (fin1_closure hw) hy) hb)
  have e (z : Pt M j) : phasePt (Fin.append p z) =
      Fin.append q z ∘ shuffle (1 + n) j n 0 := by
    rw [show p = Fin.append (Fin.append d b) y from rfl, phasePt_append]
    simpa only [append_elim0] using (append_shuffle t b z (Fin.elim0 : Pt M 0)).symm
  let P := VFObject.product T.hc X B
  let L := Bounded.extObj (subset_cl Y) (Bounded.fibreObject (phaseObject S P) p)
  let R := Bounded.extObj hq (Bounded.fibreObject (prodObj T.hc (l := 0) X B) q)
  have eObj : L = R := by
    refine Bounded.obj_ext rfl (fun w => ?_) (fun w hw hw' => ?_)
    · change (phasePt (Fin.append p w.1), w.2) ∈ P.carrier.carrier ↔
        (Fin.append q w.1 ∘ shuffle (1 + n) j n 0, w.2) ∈ P.carrier.carrier
      exact Iff.of_eq (congrArg (fun v : Pt M (phaseSource n j) =>
        ((v, w.2) : Mixed M (phaseSource n j) P.labels) ∈ P.carrier.carrier) (e w.1))
    · have eq : (⟨(phasePt (Fin.append p w.1), w.2), hw⟩ : P.carrier.carrier) =
          ⟨(Fin.append q w.1 ∘ shuffle (1 + n) j n 0, w.2), hw'⟩ :=
        Subtype.ext (Prod.ext (e w.1) rfl)
      exact congrArg (gammaMapValue P.form) eq
  refine agr_via Y (subset_cl Y) hq (fun c hc => Or.inl hc) ?_
  simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
  exact congrArg (fun X : VFObject (M := M) (cl Y) j =>
    Bounded.toKRC T.hc G _ (Bounded.cls T.hc X)) eObj

end Phase

private theorem fourierDist_fam_of_lastSlice (D : Dist S n) (c e : VF M)
    (hc : c ≠ 0) (he : e ≠ 0) (F : IRep (sce S c e) n)
    (hF : (Submodule.Quotient.mk F : IFn (sce S c e) n) =
      ifnBc (sce_le (base_subset_ext0 S (pt2 c e)) (fr_mem (c_mem_sce S c e) (e_mem_sce S c e))
        (base_inv (c_mem_sce S c e))) (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc)))
    (H : (sce S c e).Fun (1 + n))
    (hslice : ∀ b : Pt M n,
      let T := sce S c e
      let U := ext0 T b
      let hTU := base_subset_ext0 T b
      lastSlice T H b = if InBox e b then
        (cPow U n (fr c e) (fr_ne_zero hc he) (fr_mem (hTU (c_mem_sce S c e)) (hTU (e_mem_sce S c e))) *
          oPow' U n c hc (hTU (c_mem_sce S c e))) •
        leb (twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU F.1))
      else 0) :
    ∃ hH : FirstInv (sce S c e) mmSet H,
      (Submodule.Quotient.mk (⟨H, hH⟩ : IRep (sce S c e) n) : IFn (sce S c e) n) =
        (fourierDist D).fam c e hc he := by
  let T := sce S c e
  have hH : FirstInv T mmSet H := by
    refine (firstInv_iff_lastSlice _ _).mpr fun b => ?_
    rw [hslice b]
    split_ifs
    · exact Inv.smul _ (leb_inv (firstInv_twist _ _ (firstInv_funBc _ F.2)))
    · exact inv_zero _
  refine ⟨hH, ifn_ext fun b => ?_⟩
  let U := ext0 T b
  let hTU := base_subset_ext0 T b
  let hST := base_subset_ext0 S (pt2 c e)
  let h₀ := sce_le hST (fr_mem (c_mem_sce S c e) (e_mem_sce S c e)) (base_inv (c_mem_sce S c e))
  let q := cPow U n (fr c e) (fr_ne_zero hc he) (fr_mem (hTU (c_mem_sce S c e))
      (hTU (e_mem_sce S c e))) * oPow' U n c hc (hTU (c_mem_sce S c e))
  let z : FnOmega U := ⟨leb (twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU F.1)),
    leb_inv (firstInv_twist _ _ (firstInv_funBc hTU F.2))⟩
  rw [valueKCC_mk, kccAt, valueKCC_eq_valAt ((fourierDist D).fam c e hc he),
    fourierDist_fam_valAt_formula D (hST.trans hTU) c e hc he (hTU (c_mem_sce S c e))
      (hTU (e_mem_sce S c e)) b (coord_mem_ext0 (S := T) b)]
  by_cases hb : InBox e b
  · rw [ite_eq_left hb, ← ifnBc_ifnBc h₀ hTU, ← hF, ifnBc_mk, fourierAt_mk]
    have hsub : (⟨lastSlice T H b, (firstInv_iff_lastSlice mmSet H).mp hH b⟩ : FnOmega U) = q • z :=
      Subtype.ext (show lastSlice T H b = q • z.1 from by
        simpa only [ite_eq_left hb] using hslice b)
    rw [hsub, Algebra.smul_def, map_mul]
    rfl
  · rw [ite_eq_right hb]
    have hsub : (⟨lastSlice T H b, (firstInv_iff_lastSlice mmSet H).mp hH b⟩ : FnOmega U) = 0 :=
      Subtype.ext (show lastSlice T H b = (0 : U.Fun 1) from by
        simpa only [ite_eq_right hb] using hslice b)
    rw [hsub, map_zero]

section RadiusBoxes

private def radiusBoxObj (oc : Bool) (T : Setting M) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ Base T) : (n : ℕ) → VFObject (M := M) (Base T) n
  | 0 => Bounded.pointObject T.hc _
  | n + 1 => VFObject.product T.hc (radiusBoxObj oc T e he heT n) (discObjG oc T e he heT)

private theorem radiusBoxObj_labels (oc : Bool) (T : Setting M) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ Base T) : ∀ n, (radiusBoxObj oc T e he heT n).labels = 0
  | 0 => rfl
  | n + 1 => by
    change (radiusBoxObj oc T e he heT n).labels + (discObjG oc T e he heT).labels = 0
    rw [radiusBoxObj_labels oc T e he heT n, (plain_discObjG oc e he heT).labels]

private theorem radiusBoxObj_form (oc : Bool) (T : Setting M) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ Base T) : ∀ n (p : (radiusBoxObj oc T e he heT n).carrier.carrier),
      gammaMapValue (radiusBoxObj oc T e he heT n).form p = 1
  | 0, p => rfl
  | n + 1, p => by
    let X := radiusBoxObj oc T e he heT n
    let Y := discObjG oc T e he heT
    rcases p with ⟨⟨x, t⟩, hp⟩
    show gammaMapValue (productForm T.hc X Y) ⟨(x, t), hp⟩ = 1
    erw [productForm_value,
      radiusBoxObj_form oc T e he heT n, (plain_discObjG oc e he heT).form, mul_one]

private theorem radiusBoxObj_mem (oc : Bool) (T : Setting M) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ Base T) : ∀ n (x : Pt M n) (t : Fin (radiusBoxObj oc T e he heT n).labels → RVInfinity M),
      (x, t) ∈ (radiusBoxObj oc T e he heT n).carrier.carrier ↔ ∀ i, inD oc (x i) e
  | 0, x, t => ⟨fun _ i => i.elim0, fun _ => Set.mem_univ _⟩
  | n + 1, x, t => by
    let X := radiusBoxObj oc T e he heT n
    let Y := discObjG oc T e he heT
    change (x, t) ∈ (mixedProductDomain X.carrier Y.carrier).carrier ↔ _
    erw [mem_mixedProductDomain, radiusBoxObj_mem oc T e he heT n]
    have hdisc (y : Pt M 1) (u : Fin Y.labels → RVInfinity M) : (y, u) ∈ Y.carrier.carrier ↔ inD oc (y 0) e := by
      rw [← memObj_discObjG oc e he heT y]
      constructor
      · exact fun h => ⟨u, h⟩
      · rintro ⟨v, hv⟩
        have hvu : v = u := funext fun j => False.elim (Fin.elim0 (((plain_discObjG oc e he heT).labels) ▸ j))
        exact hvu ▸ hv
    rw [hdisc]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun j => h1 j) (fun j => ?_) i
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      exact h2
    · intro h
      exact ⟨fun j => h (Fin.castAdd 1 j), h (Fin.natAdd n 0)⟩

private theorem classKR_radiusBoxObj (oc : Bool) (T : Setting M) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ Base T) : ∀ n, classKR T (radiusBoxObj oc T e he heT n) = volG oc T e he heT ^ n
  | 0 => by
    rw [pow_zero]
    change Bounded.toKRC T.hc G _ (Bounded.cls T.hc (Bounded.pointObject T.hc (Base T))) = _
    rw [show (Bounded.cls T.hc (Bounded.pointObject T.hc (Base T)) : Bounded.KD T.hc G _) = 1 from ringClass_one G T.hc _, map_one]
  | n + 1 => by
    change Bounded.toKRC T.hc G _ (Bounded.cls T.hc
      (VFObject.product T.hc (radiusBoxObj oc T e he heT n) (discObjG oc T e he heT))) = _
    change Bounded.toKRC T.hc G _ (ringClass G T.hc (Bounded.pointObject T.hc _) (VFObject.product T.hc _ _)) = _
    rw [ringClass_product, map_mul, pow_succ]
    change classKR T (radiusBoxObj oc T e he heT n) * classKR T (discObjG oc T e he heT) = _
    rw [classKR_radiusBoxObj oc T e he heT n]
    cases oc <;> rfl

private def boxCode (oc : Bool) (x e : M) : Prop :=
  if oc then iLe (iRv e) (iRv x) else ¬ iLe (iRv x) (iRv e)

private theorem inD_iff_boxCode (oc : Bool) (x e : VF M) :
    inD oc x e ↔ boxCode oc x.val e.val := by
  cases oc
  · exact v_lt_iff_not_iLe x e
  · exact v_le_iff_iLe x e

private def radiusBoxSet (oc : Bool) (φ : Bounded.PullMap (Base S) l 1) (n : ℕ) :
    DefSet (rawMixedSpace (M := M) (l + n) 0) (Base S) where
  carrier := {p | ∀ i, inD oc (p.1 (Fin.natAdd l i)) (φ.θ (p.1 ∘ Fin.castAdd n) 0)}
  definable := by
    refine Bounded.mixed_vf_definable (X := {x : Pt M (l + n) |
      ∀ i, inD oc (x (Fin.natAdd l i)) (φ.θ (x ∘ Fin.castAdd n) 0)}) ?_
    have hr := (φ.codes_def 0).comp (g := fun z : Fin (l + n) → M => z ∘ Fin.castAdd n)
      (fun _ => Set.DefinableFun.proj LRV)
    have hD : (Base S).Definable LRV
        (⋂ i : Fin n, {z : Fin (l + n) → M | boxCode oc (z (Fin.natAdd l i)) (φ.codes (z ∘ Fin.castAdd n) 0)}) := by
      apply Set.definable_iInter_of_finite
      intro i
      have hx := rv_scalarCode_definable (Set.DefinableFun.proj LRV (A := Base S) (i := Fin.natAdd l i))
      cases oc
      · exact (rvCode_compare_definable hx (rv_scalarCode_definable hr)).compl
      · exact rvCode_compare_definable (rv_scalarCode_definable hr) hx
    have eqCode (p : Pt M (l + n)) :
        φ.codes (vfValues p ∘ Fin.castAdd n) 0 = (φ.θ (p ∘ Fin.castAdd n) 0).val :=
      congrFun (φ.codes_eq (p ∘ Fin.castAdd n)) 0
    convert (SpecialTransformations.Section8.vfRawUniverse_definable (Base S) (l + n)).inter hD using 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨fun i => (p i).property, Set.mem_iInter.mpr fun i => ?_⟩
      change boxCode oc (p (Fin.natAdd l i)).val (φ.codes (vfValues p ∘ Fin.castAdd n) 0)
      rw [eqCode p]
      exact (inD_iff_boxCode oc _ _).mp (hp i)
    · rintro ⟨hVF, hbox⟩
      let p : Pt M (l + n) := fun i => ⟨z i, hVF i⟩
      refine ⟨p, ?_, rfl⟩
      intro i
      have hi := Set.mem_iInter.mp hbox i
      change boxCode oc (p (Fin.natAdd l i)).val (φ.codes (vfValues p ∘ Fin.castAdd n) 0) at hi
      rw [eqCode p] at hi
      exact (inD_iff_boxCode oc _ _).mpr hi

private def radiusBoxGObj (oc : Bool) (φ : Bounded.PullMap (Base S) l 1) (n : ℕ) :
    Bounded.GObj (Base S) (l + n) :=
  ⟨0, radiusBoxSet oc φ n, gammaOneMap S.hc _⟩

private theorem radiusBoxGObj_fibre_mem (oc : Bool) (φ : Bounded.PullMap (Base S) l 1)
    (a : Pt M l) (p : Mixed M n 0) :
    p ∈ (Bounded.fibreSet (radiusBoxGObj oc φ n).carrier a).carrier ↔ ∀ i, inD oc (p.1 i) (φ.θ a 0) := by
  change (∀ i, inD oc (Fin.append a p.1 (Fin.natAdd l i)) (φ.θ (Fin.append a p.1 ∘ Fin.castAdd n) 0)) ↔ _
  rw [show Fin.append a p.1 ∘ Fin.castAdd n = a from funext (Fin.append_left a p.1)]
  simp only [Fin.append_right]

private theorem radiusBoxGObj_properAt (oc : Bool) (φ : Bounded.PullMap (Base S) l 1)
    (a : Pt M l) (ha : φ.θ a 0 ≠ 0) (hdef : (Bounded.adjoinPt (Base S) a).Definable₁ LRV {(φ.θ a 0).val})
    (n : ℕ) : (radiusBoxGObj oc φ n).ProperAt a := by
  let r := φ.θ a 0
  let γ := finiteValue r ha
  have hγ := finiteValue_named r ha hdef
  have hLe : ∀ {x : VF M}, inD oc x r → Valued.v x ≤ Valued.v r := by
    intro x hx
    cases oc
    · exact (show Valued.v x < Valued.v r from hx).le
    · exact hx
  have hstab {x y : Pt M n} (hxy : Congruent (fun _ => γ) x y)
      (hx : ∀ i, inD oc (x i) r) : ∀ i, inD oc (y i) r := by
    intro i
    have hi := hxy i
    rw [finiteValue_val, vlt_iff] at hi
    have hy : y i = x i - (x i - y i) := by ring
    rw [hy]
    cases oc
    · exact (Valuation.map_sub _ _ _).trans_lt (max_lt (hx i) hi)
    · exact (Valuation.map_sub _ _ _).trans (max_le (hx i) hi.le)
  refine ⟨⟨(Bounded.fibreSet (radiusBoxGObj oc φ n).carrier a).definable, ⟨γ, fun q hq i => ?_⟩,
    ⟨1, fun _ _ i => i.elim0⟩, fun t => ⟨fun _ => γ, fun _ => hγ.mono Set.subset_union_left, ?_⟩⟩,
    fun t => ⟨fun _ => 1, fun _ => (gamma_one_named S.hc).mono Set.subset_union_left,
      fun _ _ _ _ _ => rfl⟩, ?_⟩
  · exact gamma_le_vfValue_of_v_le ha (hLe ((radiusBoxGObj_fibre_mem oc φ a q).mp hq i))
  · intro x y hxy
    change ((x, t) ∈ (Bounded.fibreSet (radiusBoxGObj oc φ n).carrier a).carrier ↔
      (y, t) ∈ (Bounded.fibreSet (radiusBoxGObj oc φ n).carrier a).carrier)
    exact (radiusBoxGObj_fibre_mem oc φ a (x, t)).trans
      (Iff.trans ⟨hstab hxy, hstab hxy.symm⟩ (radiusBoxGObj_fibre_mem oc φ a (y, t)).symm)
  · intro y
    change {t : Fin 0 → RVInfinity M | (y, t) ∈ _}.Finite
    exact Set.toFinite _

/-- The polydisc of a definably chosen radius, with form zero, as one object family. -/
def radiusBoxFamily (oc : Bool) (φ : Bounded.PullMap (Base S) l 1)
    (hφ : ∀ a : W, φ.θ a.val 0 ≠ 0) (n : ℕ) : ObjFam S W n :=
  ⟨radiusBoxGObj oc φ n, fun a => radiusBoxGObj_properAt oc φ a.val (hφ a) (PullMap.coord_definable φ a.val 0) n⟩

/-- The fibre of the uniform polydisc is the polydisc of the specialized radius. -/
private theorem radiusBoxFamily_over (oc : Bool) (φ : Bounded.PullMap (Base S) l 1)
    (hφ : ∀ a : W, φ.θ a.val 0 ≠ 0) (n : ℕ) (a : W) (T : Setting M)
    (h : Base (ext0 S a.val) ⊆ Base T) (hr : (φ.θ a.val 0).val ∈ Base T) :
    (radiusBoxFamily oc φ hφ n).over a T h = radiusBoxObj oc T (φ.θ a.val 0) (hφ a) hr n := by
  refine Bounded.obj_ext (radiusBoxObj_labels oc T (φ.θ a.val 0) (hφ a) hr n).symm ?_ ?_
  · intro p
    exact (radiusBoxGObj_fibre_mem oc φ a.val p).trans (radiusBoxObj_mem oc T _ _ _ n _ _).symm
  · intro p hp hp'
    rw [radiusBoxObj_form]
    rfl

theorem classKR_radiusBoxFamily (oc : Bool) (φ : Bounded.PullMap (Base S) l 1)
    (hφ : ∀ a : W, φ.θ a.val 0 ≠ 0) (n : ℕ) (a : W) (T : Setting M)
    (h : Base (ext0 S a.val) ⊆ Base T) (hr : (φ.θ a.val 0).val ∈ Base T) :
    classKR T ((radiusBoxFamily oc φ hφ n).over a T h) = volG oc T (φ.θ a.val 0) (hφ a) hr ^ n := by
  rw [radiusBoxFamily_over oc φ hφ n a T h hr, classKR_radiusBoxObj]

theorem radiusBoxFamily_isPlain (oc : Bool) (φ : Bounded.PullMap (Base S) l 1)
    (hφ : ∀ a : W, φ.θ a.val 0 ≠ 0) (n : ℕ) (a : W) (T : Setting M)
    (h : Base (ext0 S a.val) ⊆ Base T) :
    IsPlain ((radiusBoxFamily oc φ hφ n).over a T h) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem radiusBoxFamily_memObj (oc : Bool) (φ : Bounded.PullMap (Base S) l 1)
    (hφ : ∀ a : W, φ.θ a.val 0 ≠ 0) (n : ℕ) (a : W) (T : Setting M)
    (h : Base (ext0 S a.val) ⊆ Base T) (x : Pt M n) :
    MemObj ((radiusBoxFamily oc φ hφ n).over a T h) x ↔ ∀ i, inD oc (x i) (φ.θ a.val 0) := by
  constructor
  · rintro ⟨t, ht⟩
    exact (radiusBoxGObj_fibre_mem oc φ a.val (x, t)).mp ht
  · intro hx
    exact ⟨Fin.elim0, (radiusBoxGObj_fibre_mem oc φ a.val (x, Fin.elim0)).mpr hx⟩

theorem cPow_eq_volG_pow (T : Setting M) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ Base T) (n : ℕ) :
    cPow T n r hr hrT = volG true T r⁻¹ (inv_ne_zero hr) (base_inv hrT) ^ n := by
  change (∏ _ : Fin n, volG true T r⁻¹ (inv_ne_zero hr) (base_inv hrT)) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem oPow'_eq_volG_pow (T : Setting M) (r : VF M) (hr : r ≠ 0)
    (hrT : r.val ∈ Base T) (n : ℕ) :
    oPow' T n r hr hrT = volG false T r hr hrT ^ n := by
  rw [oPow', Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def radiusBoxMap (S : Setting M) (p : Bounded.VExpr l) : Bounded.PullMap (Base S) l 1 where
  θ a _ := p.eval a
  codes z _ := p.code z
  codes_def _ := Bounded.VExpr.code_definable _ _
  codes_eq a := funext fun _ => Bounded.VExpr.code_vfValues p a

end RadiusBoxes

section Assemble

private def phaseRep (S T : Setting M) (B : VFObject (M := M) (Base T) n)
    (R : Bounded.Rep (M := M) (Base T) (1 + n)) :
    Bounded.Rep (M := M) (Base T) ((1 + n) + n) :=
  let f (X : Bounded.HomRep (M := M) (Base T) (1 + n)) :
      Bounded.HomRep (M := M) (Base T) ((1 + n) + n) :=
    ⟨X.1, phaseObject S (VFObject.product T.hc X.2 B)⟩
  ⟨R.pos.map f, R.neg.map f⟩

private theorem phaseRep_value (S T : Setting M) (B : VFObject (M := M) (Base T) n)
    (R : Bounded.Rep (M := M) (Base T) (1 + n)) (d : Pt M 1) (b y : Pt M n) :
    Agr T.hc ((phaseRep S T B R).value T.hc G (Fin.append (Fin.append d b) y))
      ((prodRep T R ⟨[⟨0, B⟩], []⟩).value T.hc G
        (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b)) := by
  let p := Fin.append (Fin.append d b) y
  let q := Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b
  have hList (L : List (Bounded.HomRep (M := M) (Base T) (1 + n))) :
      Agr T.hc (L.map (fun X => Bounded.valueAt T.hc G (n := (1 + n) + n) (k := X.1)
           (phaseObject S (VFObject.product T.hc X.2 B)) p)).sum
        (((prodList T L [⟨0, B⟩]).map (fun X => Bounded.valueAt T.hc G X.2 q)).sum) := by
    induction L with
    | nil => exact Agr.zero
    | cons X L ih =>
      exact (phaseHom_value S T X.2 B d b y).add ih
  have hEmpty (L : List (Bounded.HomRep (M := M) (Base T) (1 + n))) :
      prodList T L ([] : List (Bounded.HomRep (M := M) (Base T) n)) = [] := by
    induction L with
    | nil => rfl
    | cons X L ih => simp [prodList]
  simp only [phaseRep, Bounded.Rep.value, List.map_map, prodRep, hEmpty,
    List.append_nil, List.nil_append]
  exact (hList R.pos).sub (hList R.neg)

private def phaseIntegral (B : ObjFam S W n) (R : RepFam S W n) : RepFam S W n :=
  let f (X : Σ j : ℕ, ObjFam S W ((1 + n) + j)) :
      Σ j : ℕ, ObjFam S W ((1 + n) + j) :=
    ⟨n + X.1, ((X.2.product B).phase).reindex (finCongr (Nat.add_assoc (1 + n) n X.1))⟩
  ⟨R.pos.map f, R.neg.map f⟩

private theorem phaseIntegral_repAt (B : ObjFam S W n) (R : RepFam S W n)
    (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    (phaseIntegral B R).repAt a T h =
      (phaseRep S T (B.over a T h) (R.repAt a T h)).pint := by
  simp only [phaseIntegral, phaseRep, RepFam.repAt, Bounded.Rep.pint, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro X _
  all_goals
    simp only [Function.comp_apply, Bounded.HomRep.pint, ObjFam.reindex_over,
      ObjFam.phase_over, ObjFam.product_over]

private theorem phaseLastSlice (K : T.Fun ((1 + n) + n)) (f : T.Fun (1 + n))
    (B : VFObject (M := M) (Base T) n) (hB : IsPlain B) (b : Pt M n)
    (hK : ∀ (d : Pt M 1) (y : Pt M n),
      Agr T.hc (Setting.Fun.value T K (Fin.append (Fin.append d b) y))
        (Setting.Fun.value T (prodFun T f (indFun T B))
          (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b))) :
    lastSlice T (Setting.Fun.pint T K) b =
      if MemObj B b then
        leb (twist (ext0 T b) b (coord_mem_ext0 (S := T) b)
          (funBc T (ext0 T b) (base_subset_ext0 T b) f))
      else 0 := by
  let U := ext0 T b
  let hTU := base_subset_ext0 T b
  let g := twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU f)
  have hv (d : Pt M 1) (y : Pt M n) :
      Agr T.hc (Setting.Fun.value T K (Fin.append (Fin.append d b) y))
        (Setting.Fun.value U (if MemObj B b then g else 0) (Fin.append d y)) := by
    let Y := Bounded.adjoinPt (Base U) (Fin.append d y)
    let w := Bounded.radPt (d 0 - ∑ i, b i * y i) y
    have hU : Base U ⊆ cl Y := fun x hx => subset_cl Y (Or.inl hx)
    have hd (i : Fin 1) : (d i).val ∈ cl Y :=
      subset_cl Y (adjoinPt_append_left d y (coord_mem_adjoinPt d i))
    have hy (i : Fin n) : (y i).val ∈ cl Y :=
      subset_cl Y (adjoinPt_append_right d y (coord_mem_adjoinPt y i))
    have hb (i : Fin n) : (b i).val ∈ cl Y := hU (coord_mem_ext0 (S := T) b i)
    have hshift : (d 0 - ∑ i, b i * y i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
      (vf_sum_mem_closure Finset.univ (fun i => b i * y i) (hU (hTU T.zero_mem_base))
        (fun i _ => Bounded.vf_mul_mem_closure (hb i) (hy i)))
    have hw (i : Fin (1 + n)) : (w i).val ∈ cl Y :=
      append_closure (fin1_closure hshift) hy i
    have hL := adjoinPt_sub_cl (hTU.trans hU) _ (append_closure (append_closure hd hb) hy)
    have hP := adjoinPt_sub_cl (hTU.trans hU) _ (append_closure hw hb)
    have hW := adjoinPt_sub_cl hU w hw
    refine agr_via Y hL (subset_cl Y) (fun _ hx => Or.inr hx) ?_
    rw [(hK d y).bc_eq hL hP, prodFun_value, map_mul]
    by_cases hmem : MemObj B b
    · rw [ite_eq_left hmem, indFun_value_mem _ hB b hmem, map_one, map_one, mul_one]
      have ht := twist_value b (coord_mem_ext0 (S := T) b) (funBc T U hTU f) d y
      change Agr T.hc (Setting.Fun.value U g (Fin.append d y))
        (Setting.Fun.value U (funBc T U hTU f) w) at ht
      rw [ht.bc_eq (subset_cl Y) hW, funBc_value, baseChangeKRC_baseChangeKRC,
        baseChangeKRC_baseChangeKRC]
    · rw [ite_eq_right hmem, indFun_value_not_mem _ b hmem, map_zero, map_zero, mul_zero,
        Setting.Fun.value_zero, map_zero]
  have h := lastSlice_pint_of_agr K b (if MemObj B b then g else 0) hv
  by_cases hmem : MemObj B b
  · simpa only [ite_eq_left hmem] using h
  · have hzero : leb (0 : U.Fun (1 + n)) = 0 := rfl
    rw [ite_eq_right hmem, hzero] at h
    simpa only [ite_eq_right hmem] using h

private theorem RepFam.smulObj_fun {d : ℕ} (U : ObjFam S W d) (R : RepFam S W n)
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

private theorem classKR_over_base {d : ℕ} (U : ObjFam S W d) (a : W)
    {T V : Setting M} (hT : Base (ext0 S a.val) ⊆ Base T) (hTV : Base T ⊆ Base V) :
    Bounded.baseChangeKRC T.hc G hTV (classKR T (U.over a T hT)) =
      classKR V (U.over a V (hT.trans hTV)) := by
  simp only [classKR, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls, ObjFam.over, Bounded.extObj_comp]

private def fourierOutputBox (S : Setting M) (n : ℕ) : ObjFam S (Radii M) n :=
  radiusBoxFamily true (radiusBoxMap S (.var 1)) (fun a => a.property.2) n

private def inverseFourierRadius (S : Setting M) : Bounded.PullMap (Base S) 2 1 :=
  radiusBoxMap S (.inv (fourierRadiusExpr 0))

private theorem inverseFourierRadius_apply (S : Setting M) (a : Pt M 2) :
    (inverseFourierRadius S).θ a 0 = (fr (a 0) (a 1))⁻¹ := by
  simp only [inverseFourierRadius, radiusBoxMap, Bounded.VExpr.eval, fourierRadiusExpr,
    ↓reduceIte, fr, minPt, DiamondIntegral.Section7.Lemma720.vfValue_le_iff modelValued_compatible]

private theorem inverseFourierRadius_ne_zero (S : Setting M) (a : Radii M) :
    (inverseFourierRadius S).θ a.val 0 ≠ 0 := by
  rw [inverseFourierRadius_apply]
  exact inv_ne_zero (fr_ne_zero a.property.1 a.property.2)

private def fourierVolume (S : Setting M) (n : ℕ) : ObjFam S (Radii M) (n + n) :=
  (radiusBoxFamily true (inverseFourierRadius S) (inverseFourierRadius_ne_zero S) n).product
    (radiusBoxFamily false (radiusBoxMap S (.var 0)) (fun a => a.property.1) n)

private theorem classKR_product {j : ℕ} (X : VFObject (M := M) (Base T) k)
    (Y : VFObject (M := M) (Base T) j) :
    classKR T (VFObject.product T.hc X Y) = classKR T X * classKR T Y := by
  change Bounded.toKRC T.hc G _ (ringClass G T.hc (Bounded.pointObject T.hc _) (VFObject.product T.hc X Y)) = _
  rw [ringClass_product, map_mul]
  rfl

private theorem fourierVolume_class (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0)
    (h : Base (sce S c e) ⊆ Base T) :
    classKR T ((fourierVolume S n).over ⟨pt2 c e, hc, he⟩ T h) =
      cPow T n (fr c e) (fr_ne_zero hc he) (fr_mem (h (c_mem_sce S c e)) (h (e_mem_sce S c e))) *
        oPow' T n c hc (h (c_mem_sce S c e)) := by
  let a : Radii M := ⟨pt2 c e, hc, he⟩
  have hr := fr_mem (h (c_mem_sce S c e)) (h (e_mem_sce S c e))
  have hθ : (inverseFourierRadius S).θ a.val 0 = (fr c e)⁻¹ :=
    inverseFourierRadius_apply S a.val
  have hr' : ((inverseFourierRadius S).θ a.val 0).val ∈ Base T := hθ ▸ base_inv hr
  unfold fourierVolume
  rw [ObjFam.product_over, classKR_product]
  apply congrArg₂ (· * ·)
  · have hvol {x y : VF M} (hxy : x = y) (hx : x ≠ 0) (hy : y ≠ 0)
        (hxT : x.val ∈ Base T) (hyT : y.val ∈ Base T) :
        volG true T x hx hxT = volG true T y hy hyT := by
      subst y
      rfl
    exact (classKR_radiusBoxFamily true _ _ n a T h hr').trans
      ((congrArg (fun z : KR T => z ^ n) (hvol hθ _ _ _ _)).trans
        (cPow_eq_volG_pow T (fr c e) (fr_ne_zero hc he) hr n).symm)
  · exact (classKR_radiusBoxFamily false _ _ n a T h (h (c_mem_sce S c e))).trans
      (oPow'_eq_volG_pow T c hc (h (c_mem_sce S c e)) n).symm

end Assemble

/-- The Fourier transform of a uniform distribution admits one signed family of
representatives over the two radius codes. -/
theorem fourierDist_uniform (D : Dist S n) : D.Uniform → (fourierDist D).Uniform := by
  rintro ⟨R, hR⟩
  let B := fourierOutputBox S n
  let J := phaseIntegral B R.fourierInput
  let C := fourierVolume S n
  refine ⟨J.smulObj C, fun c e hc he => ?_⟩
  let a : Radii M := ⟨pt2 c e, hc, he⟩
  let T := sce S c e
  let Q := R.fourierInput.repAt a T Set.Subset.rfl
  let f : T.Fun (1 + n) := Quotient.mk _ Q
  have hInput := R.fourierInput_presents hc he _ (hR (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc))
  obtain ⟨hf, hfq⟩ := hInput
  let F : IRep T n := ⟨f, hf⟩
  apply fourierDist_fam_of_lastSlice D c e hc he F hfq
  intro b
  let H : T.Fun (1 + n) := Quotient.mk _ (J.repAt a T Set.Subset.rfl)
  let K : T.Fun ((1 + n) + n) := Quotient.mk _ (phaseRep S T (B.over a T Set.Subset.rfl) Q)
  have hH : H = Setting.Fun.pint T K :=
    congrArg (fun P : Bounded.Rep (Base T) (1 + n) => (Quotient.mk _ P : T.Fun (1 + n)))
      (phaseIntegral_repAt B R.fourierInput a T Set.Subset.rfl)
  have hB := radiusBoxFamily_isPlain true (radiusBoxMap S (.var 1)) (fun a : Radii M => a.property.2)
    n a T Set.Subset.rfl
  have hMem : MemObj (B.over a T Set.Subset.rfl) b ↔ InBox e b :=
    radiusBoxFamily_memObj true (radiusBoxMap S (.var 1)) (fun a : Radii M => a.property.2)
      n a T Set.Subset.rfl b
  have hPhase := phaseLastSlice K f (B.over a T Set.Subset.rfl) hB b
    (fun d y => phaseRep_value S T (B.over a T Set.Subset.rfl) Q d b y)
  have hScale := J.smulObj_fun C a T Set.Subset.rfl
  let hTV := base_subset_ext0 T b
  have hC := (classKR_over_base C a Set.Subset.rfl hTV).trans
    (fourierVolume_class (S := S) (n := n) c e hc he hTV)
  change lastSlice T (Quotient.mk _ ((J.smulObj C).repAt a T Set.Subset.rfl)) b = _
  refine (congrArg (fun z : T.Fun (1 + n) => lastSlice T z b) hScale).trans
    ((lastSlice_smul (classKR T (C.over a T Set.Subset.rfl)) H b).trans ?_)
  rw [hC, hH, hPhase]
  by_cases hb : InBox e b
  · rw [ite_eq_left (hMem.mpr hb), ite_eq_left hb]
    rfl
  · rw [ite_eq_right (fun h => hb (hMem.mp h)), ite_eq_right hb]
    exact smul_zero _

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.ObjFam.reindex_over
#print axioms FourierSection5.Bdd.RepFam.repAt_pint
#print axioms FourierSection5.Bdd.ObjFam.product_over
#print axioms FourierSection5.Bdd.RepFam.repAt_smulObj
#print axioms FourierSection5.Bdd.RepFam.pullback_presents
#print axioms FourierSection5.Bdd.RepFam.fourierInput_presents
#print axioms FourierSection5.Bdd.classKR_radiusBoxFamily
#print axioms FourierSection5.Bdd.fourierDist_uniform
