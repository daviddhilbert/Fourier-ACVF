import FourierSection2.BoundedRelContrMain
import «section 6».GammaFormUniformFibres

/-!
# Contraction relative to the first coordinate, part 5: every point

`exists_relContr_all`: the statement of `exists_relContr` at every point `a`, with no polynomial.

A given `a` is moved to `a + y` with `y` a point of `T`, small enough for the uniform invariance radii
of `X` and `Y`, and with `Q(a + y) ≠ 0`. The bases `T⟨a⟩` and `T⟨a + y⟩` have the same points, the
slices of `X` at `a` and `a + y` have the same points and form (`HS.uniform`), and the fibres of `Y` at
`a` and `a + y` agree.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.Lemma714Reduce
open DiamondIntegral.Section7.FibreObjects DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.FibreInvariance DiamondIntegral.Section7.StageBaseChange

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable {T : LRV.Substructure M} (sp : Supp (G := G) T κ)

theorem adjoin_add_subset {m : ℕ} (a y : Fin m → VF M) (hy : ∀ j, (y j).val ∈ (T : Set M)) :
    (adjoin T (a + y) : Set M) ⊆ (adjoin T a : Set M) := by
  refine (Substructure.closure_le (L := LRV)).mpr ?_
  rintro z (hz | ⟨j, rfl⟩)
  · exact subset_adjoin a hz
  · have h := (adjoin T a).fun_mem Fn.vfAdd ![(a j).val, (y j).val] (by
      intro i
      fin_cases i
      · exact coordinate_mem_adjoin a j
      · exact subset_adjoin a (hy j))
    exact h

include hc h00 hκ hs hv sp in
/-- **A head-start family is invariant at a uniform named radius**, as a set and with its form. -/
theorem HS.uniform {p k : ℕ} (X : HS (G := G) T p k) :
    ∃ δ : Gamma M, (T : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {δ}} ∧ 1 ≤ δ ∧
      ∀ (x x' : Fin (p + 1) → VF M), DiamondIntegral.Section6.Congruent (fun _ => δ) x x' →
        ∀ (u : Fin X.r → RVInfinity M) (h : (x, u) ∈ X.A.carrier),
          ∃ h' : (x', u) ∈ X.A.carrier, (X.ω ⟨(x', u), h'⟩).val = (X.ω ⟨(x, u), h⟩).val := by
  obtain ⟨δ, hδ, h1, hset, hlev⟩ := gamma_form_all_levels_uniform_invariant (G := G) h00 hc lin hκ hs hv sp.hsmall
    sp.hΓ X.proper (gammaFormExtension X.ω) (gammaFormExtension_graph_definable X.ω) X.levels
  refine ⟨δ, hδ, h1, fun x x' hxx' u h => ?_⟩
  have h' : (x', u) ∈ X.A.carrier := (hset u x x' hxx').mp h
  refine ⟨h', ?_⟩
  have hl := (hlev (gammaFormExtension X.ω (x, u)) u x x' hxx').mp ⟨h, rfl⟩
  have e := hl.2
  rw [gammaFormExtension, gammaFormExtension, dif_pos h', dif_pos h] at e
  exact e

/-- `Y` is a contraction of `X` relative to the first coordinate, at every point. -/
def RelContrAll {p k : ℕ} (X : HS (G := G) T (p + 1) k) (k' : ℕ) (hk : p + 1 + k = k') (Y : HS (G := G) T 0 k') : Prop :=
  X.cls hc h00 hκ hs sp = castCls (by omega) (Y.cls hc h00 hκ hs sp) ∧
  (∀ a' : Fin 1 → VF M, (∃ u, (a', u) ∈ Y.A.carrier) ↔
    ∃ (x : Fin (p + 1 + 1) → VF M) (u : Fin X.r → RVInfinity M), x 0 = a' 0 ∧ (x, u) ∈ X.A.carrier) ∧
  (∃ δ : Gamma M, (T : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {δ}} ∧ 1 ≤ δ ∧
    ∀ (c c₀ : Fin (0 + 1) → VF M), DiamondIntegral.Section6.Congruent (fun _ => δ) c c₀ →
      ∀ ht : Transfer (BT (adjoin T c₀)) (BT (adjoin T c)), Y.fibreCls hc c = clsExt ht (Y.fibreCls hc c₀)) ∧
  ∀ (a' : Fin 1 → VF M) (F : NormalizedMeasuredContraction (G := G)
      (sliceFirst X.A (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0))
      (sliceFirstForm X.A X.ω (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0)) 1),
    IspRel (Y.fibreCls hc a')
      (castCls hk (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a').hsmall (sp.adjoin hc hκ a').hΓ F X.π
        (fun y t => X.fin (consPt (a' 0) y) t)))

/-- **Contraction relative to the first coordinate, at every point.** -/
theorem exists_relContr_all (hdcl : ∀ x : VF M, x ∈ vfDefinableClosureField (T : Set M) → x.val ∈ (T : Set M))
    {p k : ℕ} (X : HS (G := G) T (p + 1) k) :
    ∃ (k' : ℕ) (hk : p + 1 + k = k') (Y : HS (G := G) T 0 k'), RelContrAll hc h00 hκ hs hv sp X k' hk Y := by
  obtain ⟨k', hk, Y, Q, hQ, hcls, hproj, ⟨δY, hδY, h1Y, hinvY⟩, hfib⟩ := exists_relContr hc h00 hκ hs hv sp hdcl p k X
  obtain ⟨δX, hδX, h1X, hXinv⟩ := X.uniform hc h00 hκ hs hv sp
  refine ⟨k', hk, Y, hcls, hproj, ⟨δY, hδY, h1Y, hinvY⟩, fun a' F => ?_⟩
  obtain ⟨δ, hδdef, hδ1, hδYδ, hδXδ⟩ : ∃ δ : Gamma M,
      (T : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {δ}} ∧ (1 : Gamma M) ≤ δ ∧
        δY ≤ δ ∧ δX ≤ δ := by
    by_cases h : δY ≤ δX
    · exact ⟨δX, hδX, h1X, h, le_rfl⟩
    · exact ⟨δY, hδY, h1Y, le_rfl, (lt_of_not_ge h).le⟩
  obtain ⟨y, hydcl, hyδ, hyQ⟩ := exists_good_point h00 hc hv sp.V (T : Set M) sp.hV sp.hVT sp.hTV sp.hnt δ hδdef
    hδ1 Q hQ a'
  have hyT : ∀ j, (y j).val ∈ (T : Set M) := fun j => hdcl _ (hydcl j)
  have hsub : (adjoin T (a' + y) : Set M) ⊆ (adjoin T a' : Set M) := adjoin_add_subset a' y hyT
  have hcong : ∀ δ₀ : Gamma M, δ₀ ≤ δ → DiamondIntegral.Section6.Congruent (fun _ => δ₀) a' (a' + y) := by
    intro δ₀ h₀ j
    have hab : a' j - (a' + y) j = -y j := by
      show a' j - (a' j + y j) = -y j
      ring
    show δ₀.val < Values.vfValueHom (a' j - (a' + y) j)
    rw [hab, vfValue_neg]
    exact lt_of_le_of_lt (show δ₀.val ≤ δ.val from h₀) (hyδ j)
  set sp' : Supp (G := G) (adjoin T a') κ := sp.adjoin hc hκ a' with hsp'
  set sp'' : Supp (G := G) (adjoin T (a' + y)) κ := sp.adjoin hc hκ (a' + y) with hsp''
  obtain ⟨F''⟩ := exists_nmc hc h00 hκ hs hv sp''
    (sliceFirst X.A ((a' + y) 0) (subset_adjoin (a' + y)) (coordinate_mem_adjoin (a' + y) 0))
    (sliceFirst_proper X.proper _ _ _)
    (sliceFirstForm X.A X.ω ((a' + y) 0) (subset_adjoin (a' + y)) (coordinate_mem_adjoin (a' + y) 0))
    (sliceFirst_levels X.ω X.levels _ _ _)
  have h1 := hfib (a' + y) hyQ F''
  have h2 := ispRel_ext (Transfer.ofSubset (B := BT (adjoin T (a' + y))) (C := BT (adjoin T a')) hsub (fun _ h => h)) h1
  rw [clsExt_castCls, ← nmcCls_extend hc h00 hκ hs hv sp''.hsmall sp''.hΓ hsub sp'.hsmall sp'.hΓ F'' X.π
    (fun z t => X.fin (consPt ((a' + y) 0) z) t)] at h2
  rw [← hinvY a' (a' + y) (hcong δY hδYδ)
    (Transfer.ofSubset (B := BT (adjoin T (a' + y))) (C := BT (adjoin T a')) hsub (fun _ h => h))] at h2
  have hcongX : ∀ z : Fin p.succ → VF M,
      DiamondIntegral.Section6.Congruent (fun _ => δX) (consPt (a' 0) z) (consPt ((a' + y) 0) z) := by
    intro z i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hcong δX hδXδ 0
    · exact DiamondIntegral.Section6.Congruent.refl (fun _ => δX) (consPt (a' 0) z) j.succ
  have h3 := nmcCls_ispRel_of_same hc h00 hκ hs hv sp'
    (extendDefSetBase hsub (sliceFirst X.A ((a' + y) 0) (subset_adjoin (a' + y)) (coordinate_mem_adjoin (a' + y) 0)))
    (sliceFirst X.A (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0))
    (extendMapBase hsub (sliceFirstForm X.A X.ω ((a' + y) 0) (subset_adjoin (a' + y))
      (coordinate_mem_adjoin (a' + y) 0)))
    (sliceFirstForm X.A X.ω (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0))
    ((sliceFirst_proper X.proper ((a' + y) 0) (subset_adjoin (a' + y))
      (coordinate_mem_adjoin (a' + y) 0)).base_mono hsub) (sliceFirst_proper X.proper _ _ _)
    (fun q => ⟨fun hq => (hXinv _ _ (hcongX q.1).symm q.2 hq).1, fun hq => (hXinv _ _ (hcongX q.1) q.2 hq).1⟩)
    (fun q h₁ h₂ => (hXinv (consPt (a' 0) q.1) (consPt ((a' + y) 0) q.1) (hcongX q.1) q.2 h₂).2) X.π
    (fun z t => X.fin (consPt ((a' + y) 0) z) t) (fun z t => X.fin (consPt (a' 0) z) t)
    (fun q hq i => X.nz _ hq i)
    (extendContraction hsub h00 hc lin hκ hs hv sp'.hsmall sp'.hΓ F'') F
  exact Corollary715.ispRel_trans h2 ((Lemma714Reduce.ispRel_castCls _ _ _).mpr h3)

end FourierSection2.Bounded
