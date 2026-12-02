import FourierSection2.BoundedShiftRegular
import «section 6».NamedVFValues

/-!
# Facts on tagged unions, projections and shift points

* `Fam.proj`: the projection of a family to `VF`; its behaviour under `tleft`, `tright`, `tunion`,
  `restrict` and `shift`. A fibre class off the projection is `0` (`Fam.fibreCls_eq_zero`).
* `properInvariant_of_piece`: a definable part of a proper invariant set whose label fibres are
  label fibres of the set, or empty, is proper invariant.
* `exists_shift_point`: if `T` has points of value above any named value, then it has a point
  whose value is named, is above two given named values and is not the distance between two
  points of a given finite set.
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
open DiamondIntegral.Section7.Lemma714Schema

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {T : LRV.Substructure M} {k : ℕ}

namespace Fam

/-- The projection of a family to `VF`. -/
def proj (Z : Fam (M := M) T k) : Set (Fin 1 → VF M) := {a | ∃ u, (a, u) ∈ Z.A.carrier}

variable (X₁ X₂ : Fam (M := M) T k)

theorem proj_tleft : (tleft X₁ X₂).proj = X₁.proj := by
  ext a
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v ∘ tκ₁ X₁ X₂, ((mem_relabelSet_iff (tι₁ X₁ X₂) (tc₁ X₁ X₂) (tκ₁ X₁ X₂) (tι₁_κ X₁ X₂)
      (fun _ => branchTag_definable _ false) X₁.A a v).mp hv).1⟩
  · rintro ⟨u, hu⟩
    exact ⟨labFun (tι₁ X₁ X₂) (tc₁ X₁ X₂) u, (mem_relabelSet (tι₁ X₁ X₂) (tc₁ X₁ X₂)
      (fun _ => branchTag_definable _ false) X₁.A _).mpr ⟨(a, u), hu, rfl⟩⟩

theorem proj_tright : (tright X₁ X₂).proj = X₂.proj := by
  ext a
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v ∘ tκ₂ X₁ X₂, ((mem_relabelSet_iff (tι₂ X₁ X₂) (tc₂ X₁ X₂) (tκ₂ X₁ X₂) (tι₂_κ X₁ X₂)
      (tc₂_definable X₁ X₂) X₂.A a v).mp hv).1⟩
  · rintro ⟨u, hu⟩
    exact ⟨labFun (tι₂ X₁ X₂) (tc₂ X₁ X₂) u, (mem_relabelSet (tι₂ X₁ X₂) (tc₂ X₁ X₂)
      (tc₂_definable X₁ X₂) X₂.A _).mpr ⟨(a, u), hu, rfl⟩⟩

variable (h00 : M ⊨ Axioms.ACVF00)

theorem mem_tunion (q : Mixed M 1 (k + (X₁.r + X₂.r) + 1)) :
    q ∈ (tunion X₁ X₂ h00).A.carrier ↔ q ∈ (tleft X₁ X₂).A.carrier ∨ q ∈ (tright X₁ X₂).A.carrier := Iff.rfl

theorem proj_tunion : (tunion X₁ X₂ h00).proj = X₁.proj ∪ X₂.proj := by
  rw [← proj_tleft X₁ X₂, ← proj_tright X₁ X₂]
  ext a
  constructor
  · rintro ⟨v, hv | hv⟩
    · exact Or.inl ⟨v, hv⟩
    · exact Or.inr ⟨v, hv⟩
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · exact ⟨v, Or.inl hv⟩
    · exact ⟨v, Or.inr hv⟩

theorem proj_restrict (Z : Fam (M := M) T k) (E : Set (Fin 1 → VF M))
    (hE : (T : Set M).Definable LRV (vfValues '' E)) : (Z.restrict E hE).proj = Z.proj ∩ E := by
  ext a
  constructor
  · rintro ⟨u, hu, ha⟩
    exact ⟨⟨u, hu⟩, ha⟩
  · rintro ⟨⟨u, hu⟩, ha⟩
    exact ⟨u, hu, ha⟩

theorem mem_proj_shift (Z : Fam (M := M) T k) (Bad : Set (Fin 1 → VF M))
    (hBad : (T : Set M).Definable LRV (vfValues '' Bad)) (e : VF M) (he : e.val ∈ (T : Set M)) (a : Fin 1 → VF M) :
    a ∈ (Z.shift Bad hBad e he).proj ↔ shiftPt Bad e a ∈ Z.proj :=
  exists_congr fun u => Z.mem_shift Bad hBad e he a u

theorem vfBounded_of_proj (Z : Fam (M := M) T k) (β : Gamma M) (h : ∀ a ∈ Z.proj, β.val ≤ vfValue (a 0)) :
    VFBounded Z.A.carrier :=
  ⟨β, fun p hp i => by
    rw [Fin.fin_one_eq_zero i]
    exact h p.1 ⟨p.2, hp⟩⟩

variable (hc : CanonicalStructure.IsCanonical (M := M))

theorem tleft_fibreCls (a : Fin 1 → VF M) : (tleft X₁ X₂).fibreCls hc a = X₁.fibreCls hc a :=
  fibreCls_relabel hc X₁ _ _ _ _ _ _ _ _ _ a

theorem tright_fibreCls (a : Fin 1 → VF M) : (tright X₁ X₂).fibreCls hc a = X₂.fibreCls hc a :=
  fibreCls_relabel hc X₂ _ _ _ _ _ _ _ _ _ a

/-- A fibre class off the projection is zero. -/
theorem fibreCls_eq_zero (Z : Fam (M := M) T k) {a : Fin 1 → VF M} (ha : a ∉ Z.proj) : Z.fibreCls hc a = 0 := by
  apply cls_empty
  change rawDom (FibreObjects.fibreObject T Z.A Z.ω a Z.π (Z.fin a) Z.nz) = ∅
  rw [fibre_rawDom]
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, ht, -⟩
  exact ha ⟨t, ht⟩

end Fam

section Piece

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include h00 hc hκ hs hv in
/-- A definable part of a proper invariant set whose label fibres are label fibres of the set, or
empty, is proper invariant. -/
theorem properInvariant_of_piece {S : Set M} {r : ℕ} {A C : Set (Mixed M 1 r)} (hA : ProperInvariant S A)
    (hCdef : (rawMixedSpace (M := M) 1 r).Definable S C) (hCA : C ⊆ A)
    (hfib : ∀ t, vfFibre C t = vfFibre A t ∨ vfFibre C t = ∅) : ProperInvariant S C := by
  refine (lemma_6_5 h00 hc hκ hs hv C hCdef (hA.vfBounded.mono hCA) (hA.rvBounded.mono hCA)).mpr (fun t => ?_)
  rcases hfib t with h | h
  · rw [h]
    exact hA.clopen_fibres hv t
  · rw [h]
    exact isClopen_empty

end Piece

/-! ### The shift point -/

section Point

theorem gamma_val_pow (g : Gamma M) (n : ℕ) : (g ^ n).val = g.val ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, Values.gamma_val_mul, ih]

theorem vf_mul_mem {x y : VF M} (hx : x.val ∈ (T : Set M)) (hy : y.val ∈ (T : Set M)) :
    (x * y).val ∈ (T : Set M) := by
  have h := T.fun_mem Fn.vfMul ![x.val, y.val] (by
    intro i
    fin_cases i
    · exact hx
    · exact hy)
  exact h

theorem vf_pow_mem {x : VF M} (hx : x.val ∈ (T : Set M)) : ∀ n : ℕ, (x ^ (n + 1)).val ∈ (T : Set M)
  | 0 => by rw [zero_add, pow_one]; exact hx
  | n + 1 => by rw [pow_succ]; exact vf_mul_mem (vf_pow_mem hx n) hx

theorem finiteValue_named_of_mem' (e : VF M) (he0 : e ≠ 0) (he : e.val ∈ (T : Set M)) :
    GammaNamed (T : Set M) (finiteValue e he0) :=
  finiteValue_named e he0 (show (T : Set M).Definable LRV {z : Fin 1 → M | z 0 = e.val} from
    (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ he))

/-- **The shift point.** -/
theorem exists_shift_point
    (hpt : ∀ γ : Gamma M, GammaNamed (T : Set M) γ → ∃ (e : VF M) (_ : e ≠ 0), e.val ∈ (T : Set M) ∧ γ.val < vfValue e)
    (δ₁ δ₂ : Gamma M) (h₁ : GammaNamed (T : Set M) δ₁) (h₂ : GammaNamed (T : Set M) δ₂) (hδ₁ : 1 ≤ δ₁) (hδ₂ : 1 ≤ δ₂)
    (C : Set (Fin 1 → VF M)) (hC : C.Finite) :
    ∃ (e : VF M) (he0 : e ≠ 0), e.val ∈ (T : Set M) ∧ GammaNamed (T : Set M) (finiteValue e he0) ∧
      δ₁.val < vfValue e ∧ δ₂.val < vfValue e ∧
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → vfValue (c 0 - c' 0) ≠ vfValue e := by
  obtain ⟨e₁, he₁0, he₁T, he₁⟩ := hpt δ₁ h₁
  obtain ⟨e₂, he₂0, he₂T, he₂⟩ := hpt δ₂ h₂
  have he₀0 : e₁ * e₂ ≠ 0 := mul_ne_zero he₁0 he₂0
  have he₀T : (e₁ * e₂).val ∈ (T : Set M) := vf_mul_mem he₁T he₂T
  have hg₁ : δ₁ < finiteValue e₁ he₁0 := he₁
  have hg₂ : δ₂ < finiteValue e₂ he₂0 := he₂
  have hg : finiteValue (e₁ * e₂) he₀0 = finiteValue e₁ he₁0 * finiteValue e₂ he₂0 :=
    Subtype.ext (vfValue_mul_eq e₁ e₂)
  have h1g₁ : 1 ≤ finiteValue e₁ he₁0 := hδ₁.trans hg₁.le
  have h1g₂ : 1 ≤ finiteValue e₂ he₂0 := hδ₂.trans hg₂.le
  have hgδ₁ : δ₁ < finiteValue (e₁ * e₂) he₀0 := by
    rw [hg]
    calc δ₁ < finiteValue e₁ he₁0 := hg₁
      _ = finiteValue e₁ he₁0 * 1 := (mul_one _).symm
      _ ≤ finiteValue e₁ he₁0 * finiteValue e₂ he₂0 := mul_le_mul_right h1g₂ _
  have hgδ₂ : δ₂ < finiteValue (e₁ * e₂) he₀0 := by
    rw [hg]
    calc δ₂ < finiteValue e₂ he₂0 := hg₂
      _ = 1 * finiteValue e₂ he₂0 := (one_mul _).symm
      _ ≤ finiteValue e₁ he₁0 * finiteValue e₂ he₂0 := mul_le_mul_left h1g₁ _
  have hg1 : 1 < finiteValue (e₁ * e₂) he₀0 := lt_of_le_of_lt hδ₁ hgδ₁
  let F : Set (Values.GammaTop (M := M)) :=
    (fun p : (Fin 1 → VF M) × (Fin 1 → VF M) => vfValue (p.1 0 - p.2 0)) '' (C ×ˢ C)
  have hF : F.Finite := (hC.prod hC).image _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((finiteValue (e₁ * e₂) he₀0) ^ (n + 1)).val ∉ F := by
    by_contra hcon
    push Not at hcon
    have : Finite F := hF
    obtain ⟨x, y, hxy, hf⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (⟨((finiteValue (e₁ * e₂) he₀0) ^ (n + 1)).val, hcon n⟩ : F))
    have h3 : (finiteValue (e₁ * e₂) he₀0) ^ (x + 1) = (finiteValue (e₁ * e₂) he₀0) ^ (y + 1) :=
      Subtype.ext (congrArg (fun z : F => (z : Values.GammaTop (M := M))) hf)
    have h4 := (pow_right_strictMono' hg1).injective h3
    exact hxy (by omega)
  have he0 : (e₁ * e₂) ^ (n + 1) ≠ 0 := pow_ne_zero _ he₀0
  have hval : vfValue ((e₁ * e₂) ^ (n + 1)) = ((finiteValue (e₁ * e₂) he₀0) ^ (n + 1)).val := by
    rw [gamma_val_pow]
    exact map_pow (Values.vfValueHom (M := M)) (e₁ * e₂) (n + 1)
  have hle : finiteValue (e₁ * e₂) he₀0 ≤ (finiteValue (e₁ * e₂) he₀0) ^ (n + 1) :=
    le_self_pow hg1.le (Nat.succ_ne_zero n)
  refine ⟨(e₁ * e₂) ^ (n + 1), he0, vf_pow_mem he₀T n, finiteValue_named_of_mem' _ he0 (vf_pow_mem he₀T n), ?_, ?_, ?_⟩
  · rw [hval]
    exact lt_of_lt_of_le hgδ₁ hle
  · rw [hval]
    exact lt_of_lt_of_le hgδ₂ hle
  · intro c hc c' hc' _ heq
    apply hn
    rw [← hval, ← heq]
    exact ⟨(c, c'), ⟨hc, hc'⟩, rfl⟩

end Point

end FourierSection2.Bounded
