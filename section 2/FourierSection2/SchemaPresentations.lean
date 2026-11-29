import FourierSection2.LemmaAPointwise
import Integration7.GammaNativeCommonNames
import Integration7.GammaRVVolumeSchemata
import Integration7.VolumeSchemaRowSemantics
import IntegrationSection6.GammaVFSchemaSources
import IntegrationSection6.GammaSchemaFiniteRows

/-!
# Presentations from volume schemata (for Lemma A)

A Γ-volume schema `σ` over the base, with parameters in `VFⁿ⁺¹`, describes at each parameter
`z` where it is valid an object of `µRV[k+1]` (its row). This file turns `σ` into a
representative over `S`, `schemaRep σ`, whose fibre at `x` (where `σ` is valid) is the row in
coordinate-density form: a point of the fibre is `(t, r, w)` with `r` in the row, `t` its
volume label and `w` its density, the labels selected and the density in the last coordinate.

The carrier is a schema source (`vfSchemaSource`) of an augmented finite schema, so its
Γ-definability is upstream (`gamma_vf_schema_source_definable`), and it is a native set over
the code context through the common names (`gamma_native_set_common_names`); the
representative itself is upstream `Presentation.ofNative`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput carrier VF RV)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace SchemaPresentation

variable {n a k : ℕ}

/-- Coordinates of the augmented point `(z, t, r, w)`. -/
def iZ (n m : ℕ) : Fin (n+1) → Fin ((n+1)+m) := Fin.castAdd m
def jT (a k : ℕ) : Fin (k+1) → Fin ((k+1)+(a+1)) := Fin.castAdd (a+1)
def jR (a k : ℕ) : Fin a → Fin ((k+1)+(a+1)) := fun j => Fin.natAdd (k+1) (Fin.castAdd 1 j)
def jW (a k : ℕ) : Fin 1 → Fin ((k+1)+(a+1)) := fun _ => Fin.natAdd (k+1) (Fin.natAdd a 0)

def πV (n a k : ℕ) : Fin (((n+1)+a)+(k+1)) → Fin ((n+1)+((k+1)+(a+1))) :=
  Fin.append (Fin.append (iZ n _) (fun j => Fin.natAdd (n+1) (jR a k j)))
    (fun l => Fin.natAdd (n+1) (jT a k l))

def πD (n a k : ℕ) : Fin (((n+1)+a)+1) → Fin ((n+1)+((k+1)+(a+1))) :=
  Fin.append (Fin.append (iZ n _) (fun j => Fin.natAdd (n+1) (jR a k j)))
    (fun l => Fin.natAdd (n+1) (jW a k l))

/-- The sorts of an augmented point. -/
abbrev st (n m : ℕ) : Fin ((n+1)+m) → SortTag := Fin.append (fun _ => .vf) (fun _ => .rv)

variable {B : Base (M := M)}

/-- The augmented domain: `(z, t, r, w)` with `σ` valid at `z`, `t` the label of `r` and `w`
its density. -/
def augDomain (σ : GammaRVVolumeSchema B (n+1) a k (fun _ => .vf)) : Set (Fin ((n+1)+((k+1)+(a+1))) → M) :=
  ({w | w ∘ iZ n _ ∈ {z | σ.valid z} ∧ w ∈ sortedUniverse (st n _)} ∩
    {w | w ∘ πV n a k ∈ σ.object.volume ∧ w ∈ sortedUniverse (st n _)}) ∩
    {w | w ∘ πD n a k ∈ σ.density ∧ w ∈ sortedUniverse (st n _)}

theorem augDomain_definable (σ : GammaRVVolumeSchema B (n+1) a k (fun _ => .vf)) :
    DefinableOverBase B (st n _) (augDomain σ) :=
  ((σ.valid_definable.preimage_real _ _).inter (σ.object.volume_definable.preimage_real _ _)).inter
    (σ.density_definable.preimage_real _ _)

/-- The augmented finite schema (only its domain is used). -/
def augSchema (σ : GammaRVVolumeSchema B (n+1) a k (fun _ => .vf)) : GammaFiniteRVSchema B (n+1) ((k+1)+(a+1)) 0 where
  domain := augDomain σ
  volume := ∅
  domain_definable := augDomain_definable σ
  volume_definable := DefinableOverBase.empty B _
  bound := 0

/-- The carrier of the representative of `σ`. -/
def carrierSet (σ : GammaRVVolumeSchema B (n+1) a k (fun _ => .vf)) : Set (Point (M := M) (n+1) ((k+1)+(a+1))) :=
  vfSchemaSource Set.univ (augSchema σ)

theorem carrierSet_gamma (σ : GammaRVVolumeSchema B (n+1) a k (fun _ => .vf)) : GammaSetDefinable B (carrierSet σ) :=
  gamma_vf_schema_source_definable Set.univ
    ((gammaLogicInput B).real_set _
      (SpecialTransformations.Section5.setDefinable
        (SpecialTransformations.Section5.PresentedSet.univ
          (SpecialTransformations.Section5.pointSpace (M := M) (n+1) 0) B.real)))
    (augSchema σ)

omit [M ⊨ Axioms.ACVF] in
theorem sorted_append (z : Fin (n+1) → VF (M := M)) (q : Fin ((k+1)+(a+1)) → RV (M := M)) :
    Fin.append (vfValues z) (rvValues q) ∈ sortedUniverse (st n ((k+1)+(a+1))) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [st, Fin.append_left]; exact (z j).property
  · simp only [st, Fin.append_right]; exact (q j).property

/-- **Membership in the carrier.** -/
theorem mem_carrierSet (σ : GammaRVVolumeSchema B (n+1) a k (fun _ => .vf)) (z : Fin (n+1) → VF (M := M))
    (q : Fin ((k+1)+(a+1)) → RV (M := M)) :
    (z, q) ∈ carrierSet σ ↔
      σ.valid (vfValues z) ∧ σ.object.rowVolume (vfValues z) (q ∘ jR a k) (q ∘ jT a k) ∧
        σ.rowDensity (vfValues z) (q ∘ jR a k) (q ∘ jW a k) := by
  have hs := sorted_append (n := n) (a := a) (k := k) z q
  have h1 : Fin.append (vfValues z) (rvValues q) ∘ iZ n _ = vfValues z := by
    funext i; simp [iZ, Fin.append_left]
  have h2 : Fin.append (vfValues z) (rvValues q) ∘ πV n a k =
      Fin.append (Fin.append (vfValues z) (rvValues (q ∘ jR a k))) (rvValues (q ∘ jT a k)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun i' => ?_) (fun j' => ?_) j
      · simp [πV, iZ, Fin.append_left]
      · simp [πV, jR, rvValues, Fin.append_left, Fin.append_right]
    · simp [πV, jT, rvValues, Fin.append_right]
  have h3 : Fin.append (vfValues z) (rvValues q) ∘ πD n a k =
      Fin.append (Fin.append (vfValues z) (rvValues (q ∘ jR a k))) (rvValues (q ∘ jW a k)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun i' => ?_) (fun j' => ?_) j
      · simp [πD, iZ, Fin.append_left]
      · simp [πD, jR, rvValues, Fin.append_left, Fin.append_right]
    · simp [πD, jW, rvValues, Fin.append_right]
  change (_ ∈ (Set.univ : Set (Point (M := M) (n+1) 0)) ∧
    Fin.append (rawVFParameter ((z, Fin.elim0) : Point (M := M) (n+1) 0)) (fun j => (q j).val) ∈ augDomain σ) ↔ _
  change True ∧ Fin.append (vfValues z) (rvValues q) ∈ augDomain σ ↔ _
  simp only [true_and, augDomain, Set.mem_inter_iff, Set.mem_ofPred_eq, h1, h2, h3, hs, and_true]
  exact and_assoc

omit [M ⊨ Axioms.ACVF] in
/-- The points of an augmented tuple are determined by its three blocks. -/
theorem eq_of_blocks {q q' : Fin ((k+1)+(a+1)) → RV (M := M)} (hT : q ∘ jT a k = q' ∘ jT a k)
    (hR : q ∘ jR a k = q' ∘ jR a k) (hW : q ∘ jW a k = q' ∘ jW a k) : q = q' := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · exact congrFun hT l
  · refine Fin.addCases (fun j' => ?_) (fun j'' => ?_) j
    · exact congrFun hR j'
    · have hj : j'' = 0 := Subsingleton.elim _ _
      subst hj
      have := congrFun hW 0
      simpa [jW] using this

/-- Fibres over a label are finite. -/
theorem carrierSet_finite (σ : GammaRVVolumeSchema B (n+1) a k (fun _ => .vf))
    (z : Fin (n+1) → VF (M := M)) (t : Fin (k+1) → RV (M := M)) :
    {q : Fin ((k+1)+(a+1)) → RV (M := M) | (z, q) ∈ carrierSet σ ∧ q ∘ jT a k = t}.Finite := by
  by_cases hv : σ.valid (vfValues z)
  · have hfr := σ.object.finiteRow_of_valid _ hv.1
    apply Set.Finite.of_finite_image (f := fun q => q ∘ jR a k)
    · apply (hfr.2.2 t).subset
      rintro _ ⟨q, ⟨hq, hqt⟩, rfl⟩
      have h := ((mem_carrierSet σ z q).mp hq).2.1
      rw [hqt] at h
      exact h
    · rintro q ⟨hq, hqt⟩ q' ⟨hq', hq't⟩ hrr
      change q ∘ jR a k = q' ∘ jR a k at hrr
      have h := (mem_carrierSet σ z q).mp hq
      have h' := (mem_carrierSet σ z q').mp hq'
      apply eq_of_blocks (hqt.trans hq't.symm) hrr
      -- the density of a row point is unique
      have hdom : Fin.append (vfValues z) (fun j => ((q ∘ jR a k) j).val) ∈ σ.object.domain :=
        hfr.2.1 _ _ h.2.1
      obtain ⟨y, _, hy⟩ := hv.2.2.1 _ hdom
      have e1 := hy _ h.2.2
      have h2 := h'.2.2
      rw [← hrr] at h2
      have e2 := hy _ h2
      funext i
      exact Subtype.ext (congrFun (e1.trans e2.symm) i)
  · apply Set.Finite.subset Set.finite_empty
    rintro q ⟨hq, _⟩
    exact hv ((mem_carrierSet σ z q).mp hq).1

/-- The density coordinate does not vanish. -/
theorem carrierSet_density_nonzero (σ : GammaRVVolumeSchema B (n+1) a k (fun _ => .vf))
    (p : Point (M := M) (n+1) ((k+1)+(a+1))) (hp : p ∈ carrierSet σ) :
    (p.2 (Fin.natAdd (k+1) (Fin.natAdd a 0))).val ≠ iRVZero := by
  have h := ((mem_carrierSet σ p.1 p.2).mp hp).2.2
  have hn := σ.rowDensity_nonzero _ _ _ h
  simpa [jW] using hn

end SchemaPresentation

namespace Setting

open SchemaPresentation

variable (S : Setting M) {n a k : ℕ}

/-- The native set over the code context carrying the representative of a schema. -/
def schemaDefSet (σ : GammaRVVolumeSchema S.base (n+1) a k (fun _ => .vf)) :
    SpecialTransformations.Section5.DefSet (M := M) S.codes (n+1) ((k+1)+(a+1)) :=
  SpecialTransformations.Section5.PresentedSet.mk (carrierSet σ)
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names (carrierSet_gamma σ))
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

/-- **The representative of a schema.** Its fibre at a point where the schema is valid is the
row of the schema in coordinate-density form. -/
def schemaRep (σ : GammaRVVolumeSchema S.base (n+1) a k (fun _ => .vf)) : S.Rep n k :=
  GammaFun.Presentation.ofNative S.hc S.C S.Ξ S.hΞ (S.schemaDefSet σ) (carrierSet_gamma σ)
    (jT a k) (fun z t => carrierSet_finite σ z t) (Fin.natAdd (k+1) (Fin.natAdd a 0))
    (fun p hp => carrierSet_density_nonzero σ p hp)

end Setting

end FourierSection2
