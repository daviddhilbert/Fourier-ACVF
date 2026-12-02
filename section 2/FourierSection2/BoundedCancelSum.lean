import FourierSection2.BoundedCancelCover
import FourierSection2.BoundedUnaryLink

/-!
# One cancelling family

* `Fam.restrict Z E`: the restriction of a family to a `T`-definable set `E ⊆ VF`. Its fibre class
  at `a` is that of `Z` for `a ∈ E`, and `0` otherwise.
* `Fam.tsum`: the tagged union of finitely many families; its fibre class is the sum.
* `exists_cancel_family`: if at every point some `T`-definable family cancels between the fibres of
  `X` and `Y`, then one `T`-definable family cancels at every point. It is the tagged union of the
  restrictions of the families of a finite cover (`exists_cancel_cover`); a sum of classes one of
  which cancels is a cancelling class.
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
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.Lemma714Schema DiamondIntegral.Section7.Lemma714Reduce

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- `μIsp^db` is compatible with sums, in positive degree. -/
theorem ispRel_add_pos {B : GammaParameters.Base (M := M)} {j : ℕ} {x y x' y' : Cls B (1 + j)}
    (h : IspRel x y) (h' : IspRel x' y') : IspRel (x + x') (y + y') :=
  (ispRel_iff rfl _ _).mpr (BlowupCongruence.muIsp_add ((ispRel_iff rfl _ _).mp h) ((ispRel_iff rfl _ _).mp h'))

omit hM in
/-- The part of a definable mixed set over a definable set of `VF`. -/
theorem restrict_definable {S : Set M} {r : ℕ} (A : DefSet (rawMixedSpace (M := M) 1 r) S)
    {E : Set (Fin 1 → VF M)} (hE : S.Definable LRV (vfValues '' E)) :
    (rawMixedSpace (M := M) 1 r).Definable S {q | q ∈ A.carrier ∧ q.1 ∈ E} := by
  have hraw : S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage A.carrier) := A.definable
  have h := hraw.inter (hE.preimage_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin r))
  show S.Definable LRV ((rawMixedSpace (M := M) 1 r).preimage {q | q ∈ A.carrier ∧ q.1 ∈ E})
  convert h using 1
  ext z
  constructor
  · rintro ⟨hz, hq, hqE⟩
    refine ⟨⟨hz, hq⟩, ⟨_, hqE, ?_⟩⟩
    funext i
    exact congrFun (mixedValues_decode (M := M) (n := 1) (r := r) ⟨z, hz⟩) (.inl i)
  · rintro ⟨⟨hz, hq⟩, a, haE, hae⟩
    refine ⟨hz, hq, ?_⟩
    have he : ((rawMixedSpace (M := M) 1 r).decode ⟨z, hz⟩).1 = a := funext fun i => Subtype.ext
      ((congrFun (mixedValues_decode (M := M) (n := 1) (r := r) ⟨z, hz⟩) (.inl i)).trans (congrFun hae i).symm)
    show ((rawMixedSpace (M := M) 1 r).decode ⟨z, hz⟩).1 ∈ E
    rw [he]
    exact haE

variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable {T : LRV.Substructure M} (hsmall : Cardinal.mk (T : Set M) < κ) {k : ℕ}

namespace Fam

/-- **The restriction of a family** to a definable set of `VF`. -/
def restrict (Z : Fam (M := M) T k) (E : Set (Fin 1 → VF M)) (hE : (T : Set M).Definable LRV (vfValues '' E)) :
    Fam (M := M) T k where
  r := Z.r
  A := ⟨{q | q ∈ Z.A.carrier ∧ q.1 ∈ E}, restrict_definable Z.A hE⟩
  ω := Z.ω.comp (Map.inclusion (fun _ hq => hq.1))
  π := Z.π
  fin := fun a t => (Z.fin a t).subset (fun _ hu => ⟨hu.1.1, hu.2⟩)
  nz := fun q hq i => Z.nz q hq.1 i
  rvb := fun a => by
    obtain ⟨γ, hγ⟩ := Z.rvb a
    exact ⟨γ, fun u hu i => hγ u hu.1 i⟩

theorem fibreCls_restrict_of_mem (Z : Fam (M := M) T k) (E : Set (Fin 1 → VF M))
    (hE : (T : Set M).Definable LRV (vfValues '' E)) {a : Fin 1 → VF M} (ha : a ∈ E) :
    (Z.restrict E hE).fibreCls hc a = Z.fibreCls hc a := by
  have ht : Transfer (BT (adjoin T a)) (BT (adjoin T a)) := Transfer.ofSubset (subset_refl _) (fun _ h => h)
  have h := cls_fibre_ext hc (Z.restrict E hE).A (Z.restrict E hE).ω a Z.A Z.ω a Z.π
    ((Z.restrict E hE).fin a) (Z.restrict E hE).nz (Z.fin a) Z.nz ht
    (fun u => ⟨fun hu => hu.1, fun hu => ⟨hu, ha⟩⟩) (fun u h₁ h₂ => rfl)
    ((Z.restrict E hE).fibre_bounded a) (Z.fibre_bounded a)
  rw [clsExt_self] at h
  exact h

theorem fibreCls_restrict_of_not_mem (Z : Fam (M := M) T k) (E : Set (Fin 1 → VF M))
    (hE : (T : Set M).Definable LRV (vfValues '' E)) {a : Fin 1 → VF M} (ha : a ∉ E) :
    (Z.restrict E hE).fibreCls hc a = 0 := by
  apply cls_empty
  change rawDom (FibreObjects.fibreObject T (Z.restrict E hE).A (Z.restrict E hE).ω a (Z.restrict E hE).π
    ((Z.restrict E hE).fin a) (Z.restrict E hE).nz) = ∅
  rw [fibre_rawDom]
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, ht, -⟩
  exact ha ht.2

/-- **The tagged union of finitely many families.** -/
def tsum : (n : ℕ) → (Fin (n + 1) → Fam (M := M) T k) → Fam (M := M) T k
  | 0, U => U 0
  | n + 1, U => (tsum n (fun i => U i.castSucc)).tunion (U (Fin.last (n + 1))) h00

theorem fibreCls_tsum : ∀ (n : ℕ) (U : Fin (n + 1) → Fam (M := M) T k) (a : Fin 1 → VF M),
    (tsum h00 n U).fibreCls hc a = ∑ i, (U i).fibreCls hc a
  | 0, U, a => by
    rw [Fin.sum_univ_one]
    rfl
  | n + 1, U, a => by
    rw [Fin.sum_univ_castSucc, ← fibreCls_tsum n (fun i => U i.castSucc) a]
    exact fibreCls_tunion _ _ h00 hc a

end Fam

include hc h00 hκ hs hsmall in
/-- **One cancelling family.** -/
theorem exists_cancel_family {j : ℕ} (X Y : Fam (M := M) T (1 + j))
    (h : ∀ a : Fin 1 → VF M, ∃ U : Fam (M := M) T (1 + j),
      IspRel (X.fibreCls hc a + U.fibreCls hc a) (Y.fibreCls hc a + U.fibreCls hc a)) :
    ∃ U : Fam (M := M) T (1 + j), ∀ a : Fin 1 → VF M,
      IspRel (X.fibreCls hc a + U.fibreCls hc a) (Y.fibreCls hc a + U.fibreCls hc a) := by
  obtain ⟨n, U, E, hE, hcov, hrel⟩ := exists_cancel_cover hc h00 hκ hs hsmall X Y h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    obtain ⟨i, -⟩ := hcov (fun _ => 0)
    exact ⟨n - 1, by have := i.isLt; omega⟩
  refine ⟨Fam.tsum h00 m (fun i => (U i).restrict (E i) (hE i)), fun a => ?_⟩
  obtain ⟨i₀, hi₀⟩ := hcov a
  rw [Fam.fibreCls_tsum hc h00, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    Fam.fibreCls_restrict_of_mem hc (U i₀) (E i₀) (hE i₀) hi₀, ← add_assoc, ← add_assoc]
  exact ispRel_add_pos (hrel i₀ a hi₀) (Corollary715.ispRel_refl _)

end FourierSection2.Bounded
