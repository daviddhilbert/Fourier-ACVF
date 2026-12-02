import FourierSection2.BoundedRelContr
import «section 7».Lemma714FibreStep

/-!
# Contraction relative to the first coordinate, part 2: fibres at a good point

Let `D` be prepared contraction data of `A ⊆ VF^{m+2} × RVʳ` over `T` and `c₀ ∈ VF^{m+1}` a good
point of its first stage. The fibre at `c₀` of the pulled-back first-stage set, extended to any
larger base `T₁`, is `μIsp^db`-related to the head-start class of any normalized measured contraction,
over `T₁`, of any set with the points and the form of the unary slice of `A` at `c₀`
(`fibre_pull_ispRel`).

Tools: `clsExt_self`; `exists_nmc`; `nmcCls_ispRel_of_same` (two sets with the same points and form
have `μIsp^db`-related head-start classes, by Lemma 7.14 of Forey and Yin); `clsH_ispRel_nmc`.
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
open DiamondIntegral.Section7.FirstStage DiamondIntegral.Section7.Corollary715Fibres
open DiamondIntegral.Section7.FibreComparison DiamondIntegral.Section7.FibreRestriction
open DiamondIntegral.Section7.Lemma714Frozen DiamondIntegral.Section7.Lemma714Head
open DiamondIntegral.Section7.StageBaseChange DiamondIntegral.Section7.BlowupCongruence

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

theorem clsExt_self {B : GammaParameters.Base (M := M)} (ht : Transfer B B) {k : ℕ} (x : Cls B k) :
    clsExt ht x = x := by
  induction x using Quotient.inductionOn with
  | _ a => rfl

variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

section Tools

variable {T : LRV.Substructure M} (sp : Supp (G := G) T κ)

include hc h00 hκ hs hv sp in
/-- A proper invariant set with a form with open level sets has a normalized measured contraction. -/
theorem exists_nmc {n r : ℕ} (A : DefSet (rawMixedSpace (M := M) (n + 1) r) (T : Set M))
    (hA : ProperInvariant (T : Set M) A.carrier)
    (ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M)))
    (hL : ∀ (u : Fin r → RVInfinity M) (γ : Gamma M),
      IsOpen {a : Fin (n + 1) → VF M | (a, u) ∈ A.carrier ∧ gammaFormExtension ω (a, u) = γ}) :
    Nonempty (NormalizedMeasuredContraction (G := G) A ω 1) :=
  measured_contraction_any_order h00 hc lin hκ hs hv sp.V sp.hsmall sp.hΓ sp.hV sp.hVT sp.hTV sp.hnt A hA ω hL 1

/-- Fibre objects of two sets over one base with the same fibre and form have the same class. -/
theorem cls_fibre_same {m r k : ℕ} (X₁ X₂ : DefSet (rawMixedSpace (M := M) m r) (T : Set M))
    (ω₁ : Map X₁ (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M)))
    (ω₂ : Map X₂ (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M))) (a : Fin m → VF M)
    (π : Fin k → Fin r)
    (hF₁ : ∀ t : Fin k → RVInfinity M, {u : Fin r → RVInfinity M | (a, u) ∈ X₁.carrier ∧ u ∘ π = t}.Finite)
    (hNZ₁ : ∀ q ∈ X₁.carrier, ∀ i, (q.2 (π i)).val ≠ iRVZero)
    (hF₂ : ∀ t : Fin k → RVInfinity M, {u : Fin r → RVInfinity M | (a, u) ∈ X₂.carrier ∧ u ∘ π = t}.Finite)
    (hNZ₂ : ∀ q ∈ X₂.carrier, ∀ i, (q.2 (π i)).val ≠ iRVZero)
    (hdom : ∀ u, (a, u) ∈ X₁.carrier ↔ (a, u) ∈ X₂.carrier)
    (hform : ∀ u (h₁ : (a, u) ∈ X₁.carrier) (h₂ : (a, u) ∈ X₂.carrier),
      (ω₁ ⟨(a, u), h₁⟩).val = (ω₂ ⟨(a, u), h₂⟩).val)
    (hU₁ : (FibreObjects.fibreObject T X₁ ω₁ a π hF₁ hNZ₁).doublyBounded)
    (hU₂ : (FibreObjects.fibreObject T X₂ ω₂ a π hF₂ hNZ₂).doublyBounded) :
    BoundedClasses.cls (objOf hc (adjoin T a) (FibreObjects.fibreObject T X₁ ω₁ a π hF₁ hNZ₁) hU₁) =
      BoundedClasses.cls (objOf hc (adjoin T a) (FibreObjects.fibreObject T X₂ ω₂ a π hF₂ hNZ₂) hU₂) := by
  have ht : Transfer (BT (adjoin T a)) (BT (adjoin T a)) := fun h => h
  rw [cls_fibre_ext hc X₁ ω₁ a X₂ ω₂ a π hF₁ hNZ₁ hF₂ hNZ₂ ht hdom hform hU₁ hU₂, clsExt_self]

include sp in
/-- **Two sets with the same points and form have `μIsp^db`-related head-start classes**, for any
normalized measured contractions in one order. -/
theorem nmcCls_ispRel_of_same {n r k : ℕ} (A' A'' : DefSet (rawMixedSpace (M := M) (n + 1) r) (T : Set M))
    (ω' : Map A' (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M)))
    (ω'' : Map A'' (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M)))
    (hA' : ProperInvariant (T : Set M) A'.carrier) (hA'' : ProperInvariant (T : Set M) A''.carrier)
    (hdom : ∀ q, q ∈ A'.carrier ↔ q ∈ A''.carrier)
    (hform : ∀ q (h₁ : q ∈ A'.carrier) (h₂ : q ∈ A''.carrier), (ω' ⟨q, h₁⟩).val = (ω'' ⟨q, h₂⟩).val)
    (π : Fin k → Fin r)
    (hFin' : ∀ (a : Fin (n + 1) → VF M) (t : Fin k → RVInfinity M),
      {u : Fin r → RVInfinity M | (a, u) ∈ A'.carrier ∧ u ∘ π = t}.Finite)
    (hFin'' : ∀ (a : Fin (n + 1) → VF M) (t : Fin k → RVInfinity M),
      {u : Fin r → RVInfinity M | (a, u) ∈ A''.carrier ∧ u ∘ π = t}.Finite)
    (hNZ' : ∀ q ∈ A'.carrier, ∀ i, (q.2 (π i)).val ≠ iRVZero)
    {e : Equiv.Perm (Fin (n + 1))}
    (F' : NormalizedMeasuredContraction (G := G) A' ω' e) (F'' : NormalizedMeasuredContraction (G := G) A'' ω'' e) :
    IspRel (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ F' π hFin') (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ F'' π hFin'') := by
  have hNZ'' : ∀ q ∈ A''.carrier, ∀ i, (q.2 (π i)).val ≠ iRVZero := fun q hq i => hNZ' q ((hdom q).mpr hq) i
  refine lemma714 hc h00 hκ hs hv T sp.V sp.hV sp.hVT sp.hTV sp.hnt sp.hsmall sp.hΓ A' A'' ω' ω'' hA' hA''
    (fun a => exists_congr fun u => hdom (a, u)) π π hFin' hFin'' hNZ' hNZ'' (fun a _ => ?_) F' F''
  refine ⟨fibre_doublyBounded _ hA' _ _ _ _ _, fibre_doublyBounded _ hA'' _ _ _ _ _, ?_⟩
  rw [cls_fibre_same hc A' A'' ω' ω'' a π (hFin' a) hNZ' (hFin'' a) hNZ'' (fun u => hdom (a, u))
    (fun u h₁ h₂ => hform (a, u) h₁ h₂)]
  exact Corollary715.ispRel_refl _

end Tools

/-! ### Reindexing by the identity -/

theorem mem_reindexed_one {S : Set M} {n r : ℕ} (A : DefSet (rawMixedSpace (M := M) (n + 1) r) S)
    (x : Fin (n + 1) → VF M) (u : Fin r → RVInfinity M) :
    (x, u) ∈ (reindexedVFSet A (1 : Equiv.Perm (Fin (n + 1)))).carrier ↔ (x, u) ∈ A.carrier :=
  (mem_reindexedVFSet A 1 (x, u)).trans Iff.rfl

theorem ωr_one {T : LRV.Substructure M} {n r : ℕ} (A : DefSet (rawMixedSpace (M := M) (n + 1) r) (T : Set M))
    (ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M)))
    (x : Fin (n + 1) → VF M) (u : Fin r → RVInfinity M)
    (h : (x, u) ∈ (reindexedVFSet A (1 : Equiv.Perm (Fin (n + 1)))).carrier) :
    (ωr A ω 1 ⟨(x, u), h⟩).val = (ω ⟨(x, u), (mem_reindexed_one A x u).mp h⟩).val := by
  rw [ωr_apply]
  rfl

/-! ### Unary data and normalized measured contractions -/

section Unary

variable {T : LRV.Substructure M} (sp : Supp (G := G) T κ)
variable {r k : ℕ} {Λ : DefSet (rawMixedSpace (M := M) 1 r) (T : Set M)}
variable {lam : Map Λ (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M))}

include sp in
/-- The head-start class of unary contraction data is `μIsp^db`-related to that of any normalized
measured contraction of the same set. -/
theorem clsH_ispRel_nmc (hΛ : ProperInvariant (T : Set M) Λ.carrier) (π : Fin k → Fin r)
    (hFin : ∀ (a : Fin 1 → VF M) (t : Fin k → RVInfinity M),
      {u : Fin r → RVInfinity M | (a, u) ∈ Λ.carrier ∧ u ∘ π = t}.Finite)
    (hNZ : ∀ q ∈ Λ.carrier, ∀ i, (q.2 (π i)).val ≠ iRVZero)
    (C : UnaryContr (G := G) Λ lam) (K : NormalizedMeasuredContraction (G := G) Λ lam 1) :
    MuIsp (clsH hc (C.hgood hc h00 hκ hs sp.hsmall π hFin))
      (nmcCls hc h00 hκ hs hv sp.hsmall sp.hΓ K π hFin) := by
  have e := cls_prepContrOf K h00 hc hκ hs hv sp.hsmall sp.hΓ hΛ π hFin
  have e2 := PrepContr.cls_eq_clsH hc h00 hκ hs sp.hsmall hv sp.hΓ
    (prepContrOf K h00 hc hκ hs hv sp.hsmall sp.hΓ hΛ) π (hFinR π hFin)
  have hNZR : ∀ q ∈ (reindexedVFSet Λ (1 : Equiv.Perm (Fin (0 + 1)))).carrier, ∀ i, (q.2 (π i)).val ≠ iRVZero :=
    fun q hq i => hNZ _ ((mem_reindexedVFSet Λ 1 q).mp hq) i
  have hmu := unary_any (G := G) hc h00 hκ hs hv sp.V sp.hV sp.hVT sp.hTV sp.hnt sp.hsmall sp.hΓ lam
    (ωr Λ lam 1) hΛ (reindexedVFSet_properInvariant Λ 1 hΛ)
    (fun x => exists_congr fun u => (mem_reindexed_one Λ x u).symm) π π hFin (hFinR π hFin) hNZ hNZR
    (fun x _ => ⟨fibre_doublyBounded _ hΛ _ _ _ _ _,
      fibre_doublyBounded _ (reindexedVFSet_properInvariant Λ 1 hΛ) _ _ _ _ _, by
        rw [cls_fibre_same hc Λ (reindexedVFSet Λ 1) lam (ωr Λ lam 1) x π (hFin x) hNZ (hFinR π hFin x) hNZR
          (fun u => (mem_reindexed_one Λ x u).symm) (fun u h₁ h₂ => (ωr_one Λ lam x u h₂).symm)]
        exact Corollary715.ispRel_refl _⟩)
    C (PrepContr.toUnary hc h00 hκ hs sp.hsmall hv sp.hΓ (prepContrOf K h00 hc hκ hs hv sp.hsmall sp.hΓ hΛ))
  show MuIsp _ (BoundedClasses.cls _)
  rw [← e, e2]
  exact hmu

end Unary

/-! ### Levels of slices -/

theorem sliceSet_levels {S S' : Set M} {m r : ℕ} {X : DefSet (rawMixedSpace (M := M) (m + 1) r) S}
    (ω : Map X (DefSet.univ (rawGammaPresentation (M := M)) S))
    (hL : ∀ (u : Fin r → RVInfinity M) (γ : Gamma M),
      IsOpen {x : Fin (m + 1) → VF M | (x, u) ∈ X.carrier ∧ gammaFormExtension ω (x, u) = γ})
    (b : Fin m → VF M) (hS : S ∪ Set.range (vfValues b) ⊆ S') (u : Fin r → RVInfinity M) (γ : Gamma M) :
    IsOpen {x : Fin 1 → VF M | (x, u) ∈ (sliceSet X b hS).carrier ∧
      gammaFormExtension (sliceForm X ω b hS) (x, u) = γ} := by
  have hcont : Continuous (fun x : Fin 1 → VF M => (Fin.snoc (α := fun _ => VF M) b (x 0) : Fin (m + 1) → VF M)) := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [Fin.snoc_last]
      exact continuous_apply 0
    · simp only [Fin.snoc_castSucc]
      exact continuous_const
  have h := (hL u γ).preimage hcont
  convert h using 1
  ext x
  have hmem : (x, u) ∈ (sliceSet X b hS).carrier ↔ (Fin.snoc (α := fun _ => VF M) b (x 0), u) ∈ X.carrier :=
    mem_sliceSet (x, u)
  constructor
  · rintro ⟨hx, hγ⟩
    refine ⟨hmem.mp hx, ?_⟩
    rw [← hγ, gammaFormExtension, gammaFormExtension, dif_pos hx, dif_pos (hmem.mp hx)]
    exact (sliceForm_apply ω ⟨(x, u), hx⟩).symm
  · rintro ⟨hx, hγ⟩
    refine ⟨hmem.mpr hx, ?_⟩
    rw [← hγ, gammaFormExtension, gammaFormExtension, dif_pos hx, dif_pos (hmem.mpr hx)]
    exact sliceForm_apply ω ⟨(x, u), hmem.mpr hx⟩

/-! ### The fibre of the pulled-back first-stage set at a good point -/

section GoodPoint

variable {T : LRV.Substructure M} (sp : Supp (G := G) T κ)
variable {m r k : ℕ} {A : DefSet (rawMixedSpace (M := M) (m + 1 + 1) r) (T : Set M)}
variable {ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) (T : Set M))}
variable (D : PrepContr (G := G) A ω) (hA : ProperInvariant (T : Set M) A.carrier)
variable (hL : ∀ (u : Fin r → RVInfinity M) (γ : Gamma M),
  IsOpen {a : Fin (m + 1 + 1) → VF M | (a, u) ∈ A.carrier ∧ gammaFormExtension ω (a, u) = γ})
variable (π : Fin k → Fin r)
variable (hFin : ∀ (a : Fin (m + 1 + 1) → VF M) (t : Fin k → RVInfinity M),
  {u : Fin r → RVInfinity M | (a, u) ∈ A.carrier ∧ u ∘ π = t}.Finite)
variable (hNZ : ∀ q ∈ A.carrier, ∀ i, (q.2 (π i)).val ≠ iRVZero)

include sp hL hA in
/-- **The fibre of the pulled-back first-stage set at a good point** `c₀`, extended to a larger base
`T₁`, is `μIsp^db`-related to the head-start class of any normalized measured contraction over `T₁`
of any set with the points and the form of the slice of `A` at `c₀`. -/
theorem fibre_pull_ispRel (c₀ : Fin (m + 1) → VF M)
    (hgood : vfDim (rawRVSpace (M := M) 1) (sliceSet D.badA c₀ (hSb' c₀)) < 1 ∨
      (sliceSet D.badA c₀ (hSb' c₀)).carrier = ∅)
    (hU : (FibreObjects.fibreObject T D.pullSet' D.ω₁ c₀ (restLabelsOrdered D.C (D.oldIndex ∘ π))
      (D.pull_fin h00 hc hκ hs sp.hsmall π hFin c₀) (D.pull_nonzero π hNZ)).doublyBounded)
    {T₁ : LRV.Substructure M} (sp₁ : Supp (G := G) T₁ κ) (hsub : (adjoin T c₀ : Set M) ⊆ (T₁ : Set M))
    (Λ₁ : DefSet (rawMixedSpace (M := M) 1 r) (T₁ : Set M))
    (lam₁ : Map Λ₁ (DefSet.univ (rawGammaPresentation (M := M)) (T₁ : Set M)))
    (hΛ₁ : ProperInvariant (T₁ : Set M) Λ₁.carrier)
    (hdom : ∀ q, q ∈ Λ₁.carrier ↔ q ∈ (sliceSet A c₀ (hSb' c₀)).carrier)
    (hform : ∀ q (h₁ : q ∈ Λ₁.carrier) (h₂ : q ∈ (sliceSet A c₀ (hSb' c₀)).carrier),
      (lam₁ ⟨q, h₁⟩).val = (sliceForm A ω c₀ (hSb' c₀) ⟨q, h₂⟩).val)
    (hFin₁ : ∀ (a : Fin 1 → VF M) (t : Fin k → RVInfinity M),
      {u : Fin r → RVInfinity M | (a, u) ∈ Λ₁.carrier ∧ u ∘ π = t}.Finite)
    (K₁ : NormalizedMeasuredContraction (G := G) Λ₁ lam₁ 1) :
    IspRel
      (clsExt (Transfer.ofSubset (B := BT (adjoin T c₀)) (C := BT T₁) hsub (fun _ h => h))
        (BoundedClasses.cls (objOf hc (adjoin T c₀)
          (FibreObjects.fibreObject T D.pullSet' D.ω₁ c₀ (restLabelsOrdered D.C (D.oldIndex ∘ π))
            (D.pull_fin h00 hc hκ hs sp.hsmall π hFin c₀) (D.pull_nonzero π hNZ)) hU)))
      (castCls (show 0 + 1 + k = k + 1 by omega) (nmcCls hc h00 hκ hs hv sp₁.hsmall sp₁.hΓ K₁ π hFin₁)) := by
  let sp₀ : Supp (G := G) (adjoin T c₀) κ := sp.adjoin hc hκ c₀
  have hΛ : ProperInvariant (adjoin T c₀ : Set M) (sliceSet A c₀ (hSb' c₀)).carrier := sliceSet_properInvariant hA
  have hFinΛ : ∀ (x : Fin 1 → VF M) (t : Fin k → RVInfinity M),
      {u : Fin r → RVInfinity M | (x, u) ∈ (sliceSet A c₀ (hSb' c₀)).carrier ∧ u ∘ π = t}.Finite :=
    fun x t => hFin (Fin.snoc c₀ (x 0)) t
  have hNZΛ : ∀ q ∈ (sliceSet A c₀ (hSb' c₀)).carrier, ∀ i, (q.2 (π i)).val ≠ iRVZero :=
    fun q hq i => hNZ _ hq i
  obtain ⟨K₀⟩ := exists_nmc hc h00 hκ hs hv sp₀ (sliceSet A c₀ (hSb' c₀)) hΛ (sliceForm A ω c₀ (hSb' c₀))
    (sliceSet_levels ω hL c₀ (hSb' c₀))
  have h1 := cls_fibre_slice D h00 hc hκ hs hv sp.hsmall sp.hΓ hA π hFin hNZ c₀ hgood hU
  have h2 := clsH_ispRel_nmc hc h00 hκ hs hv sp₀ hΛ π hFinΛ hNZΛ
    (D.sliceContr h00 hc hκ hs hv sp.hsmall sp.hΓ hA c₀ hgood) K₀
  have h3 : IspRel
      (BoundedClasses.cls (objOf hc (adjoin T c₀)
        (FibreObjects.fibreObject T D.pullSet' D.ω₁ c₀ (restLabelsOrdered D.C (D.oldIndex ∘ π))
          (D.pull_fin h00 hc hκ hs sp.hsmall π hFin c₀) (D.pull_nonzero π hNZ)) hU))
      (castCls (show 0 + 1 + k = k + 1 by omega) (nmcCls hc h00 hκ hs hv sp₀.hsmall sp₀.hΓ K₀ π hFinΛ)) := by
    rw [h1]
    refine (Lemma714Reduce.ispRel_castCls _ _ _).mpr ?_
    refine (ispRel_iff (rfl : 1 + k = 1 + k) _ _).mpr ?_
    exact h2
  have h4 := ispRel_ext (Transfer.ofSubset (B := BT (adjoin T c₀)) (C := BT T₁) hsub (fun _ h => h)) h3
  rw [clsExt_castCls, ← nmcCls_extend hc h00 hκ hs hv sp₀.hsmall sp₀.hΓ hsub sp₁.hsmall sp₁.hΓ K₀ π hFinΛ] at h4
  have h5 := nmcCls_ispRel_of_same hc h00 hκ hs hv sp₁ (extendDefSetBase hsub (sliceSet A c₀ (hSb' c₀))) Λ₁
    (extendMapBase hsub (sliceForm A ω c₀ (hSb' c₀))) lam₁ (hΛ.base_mono hsub) hΛ₁ (fun q => (hdom q).symm)
    (fun q h₁ h₂ => (hform q h₂ h₁).symm) π hFinΛ hFin₁ hNZΛ
    (extendContraction hsub h00 hc lin hκ hs hv sp₁.hsmall sp₁.hΓ K₀) K₁
  exact Corollary715.ispRel_trans h4 ((Lemma714Reduce.ispRel_castCls _ _ _).mpr h5)

end GoodPoint

end FourierSection2.Bounded
