import FourierSection3.BoundedLibrary
import FourierSection2.BoundedGlobalLibrary

/-!
# Section 3 over `KRC^⋄`: global `ifn`-families (S3.1 of the global-representative plan)

Not imported by `FourierSection3.BoundedLibrary` (it imports Section 2's `BoundedGlobalLibrary`).

A **global `ifn`-family** over a setting `S` with `N` parameter variables (`GIFam S N`) is a global representative
(Section 2's `Bounded.GRep`) on `VF_d × VF^N`, `d` the coordinate of `KCC^⋄`, such that
* (`proper`) for every `T ⊇ S` and every domain `B ⊆ VF^N` definable over `T`, it is proper on `VF × B` (`dDom B`): the
  coordinate `d` is unrestricted, so properness includes that the `d`-support is bounded over `B`;
* (`minv`) its values are `𝔐`-invariant in `d`.

Then:
* `GIFam.truncFun R T hST B hB : T.Fun (1 + N)`, the truncation to `VF × B`, with its values (`truncFun_value`: on
  `VF × B`, the base change of the value of `R`; `truncFun_value_of_not_mem`: `0` elsewhere);
* `GIFam.trunc R T hST B hB : IFn T N`, its class in `ifn(VF^N)` over `T`;
* `GIFam.value R T hST B hB y : KCC (ext0 T y)`, the value at `y` (the class of `d ↦ R(d, y)`; the formula of
  Section 4's `kccAt`), **independent of the domain** `B ∋ y` (`value_indep`, `lastSlice_indep`);
* base change (`truncFun_bc`: the truncation over `T' ⊇ T` is the base change of the truncation over `T`).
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
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section GlobalIFn

/-! ### The domains `VF × B` -/

/-- `VF × B`: the points `(d, y)` with `y ∈ B`. -/
def dDom {N : ℕ} (B : Set (Fin N → VF M)) : Set (Fin (1 + N) → VF M) :=
  {p | (fun i => p (Fin.natAdd 1 i)) ∈ B}

theorem mem_dDom {N : ℕ} (B : Set (Fin N → VF M)) (d : Fin 1 → VF M) (y : Fin N → VF M) :
    Fin.append d y ∈ dDom B ↔ y ∈ B := by
  show (fun i => Fin.append d y (Fin.natAdd 1 i)) ∈ B ↔ y ∈ B
  simp only [Fin.append_right]

theorem dDom_definable {T : Set M} {N : ℕ} {B : Set (Fin N → VF M)} (hB : T.Definable LRV (vfValues '' B)) :
    T.Definable LRV (vfValues '' dDom B) := by
  have h := (hB.preimage_comp (Fin.natAdd 1 : Fin N → Fin (1 + N))).inter
    (SpecialTransformations.Section8.vfRawUniverse_definable T (1 + N))
  convert h using 1
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨fun i => p (Fin.natAdd 1 i), hp, rfl⟩, fun i => (p i).property⟩
  · rintro ⟨⟨q, hq, hqz⟩, hvf⟩
    refine ⟨fun i => ⟨z i, hvf i⟩, ?_, rfl⟩
    show (fun i => (⟨z (Fin.natAdd 1 i), hvf _⟩ : VF M)) ∈ B
    have e : (fun i => (⟨z (Fin.natAdd 1 i), hvf _⟩ : VF M)) = q := by
      funext i
      apply Subtype.ext
      exact (congrFun hqz i).symm
    rw [e]
    exact hq

/-! ### Global `ifn`-families -/

/-- **A global `ifn`-family** over `S` with `N` parameter variables. -/
structure GIFam (S : Setting M) (N : ℕ) where
  rep : Bounded.GRep (M := M) (S.C.base : Set M) (1 + N)
  proper : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (B : Set (Fin N → VF M))
    (hB : (T.C.base : Set M).Definable LRV (vfValues '' B)), rep.ProperOn hST (dDom B) (dDom_definable hB)
  minv : ∀ (d d' : Fin 1 → VF M) (y : Fin N → VF M), d 0 - d' 0 ∈ mmSet →
    Agr S.hc (rep.value S.hc G (Fin.append d y)) (rep.value S.hc G (Fin.append d' y))

variable {S : Setting M} {N : ℕ}

/-- **The truncation to `VF × B`** over `T ⊇ S`, as a function on `VF^{1+N}` over `T`. -/
def GIFam.truncFun (R : GIFam S N) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (B : Set (Fin N → VF M))
    (hB : (T.C.base : Set M).Definable LRV (vfValues '' B)) : T.Fun (1 + N) :=
  Quotient.mk _ (R.rep.trunc T.hc hST (dDom B) (dDom_definable hB))

theorem GIFam.truncFun_value (R : GIFam S N) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (B : Set (Fin N → VF M)) (hB : (T.C.base : Set M).Definable LRV (vfValues '' B)) (d : Fin 1 → VF M)
    {y : Fin N → VF M} (hy : y ∈ B) :
    Setting.Fun.value T (R.truncFun T hST B hB) (Fin.append d y) =
      Bounded.baseChangeKRC T.hc G (Bounded.adjoinPt_mono hST _) (R.rep.value S.hc G (Fin.append d y)) :=
  R.rep.value_trunc T.hc G T.C.model00 T.C.uncountable T.C.saturated modelValued_compatible hST (dDom B)
    (dDom_definable hB) (R.proper T hST B hB) ((mem_dDom B d y).mpr hy)

theorem GIFam.truncFun_value_of_not_mem (R : GIFam S N) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (B : Set (Fin N → VF M)) (hB : (T.C.base : Set M).Definable LRV (vfValues '' B)) (d : Fin 1 → VF M)
    {y : Fin N → VF M} (hy : y ∉ B) :
    Setting.Fun.value T (R.truncFun T hST B hB) (Fin.append d y) = 0 :=
  R.rep.value_trunc_of_not_mem T.hc G hST (dDom B) (dDom_definable hB) (fun h => hy ((mem_dDom B d y).mp h))

/-- **The truncation is `𝔐`-invariant in `d`.** -/
theorem GIFam.firstInv_truncFun (R : GIFam S N) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (B : Set (Fin N → VF M)) (hB : (T.C.base : Set M).Definable LRV (vfValues '' B)) :
    FirstInv T mmSet (R.truncFun T hST B hB) := by
  intro d d' y hdd
  by_cases hy : y ∈ B
  · rw [R.truncFun_value T hST B hB d hy, R.truncFun_value T hST B hB d' hy]
    exact (R.minv d d' y hdd).mono _ _
  · rw [R.truncFun_value_of_not_mem T hST B hB d hy, R.truncFun_value_of_not_mem T hST B hB d' hy]
    exact Agr.zero

/-- **The truncation to `VF × B` as an element of `ifn(VF^N)` over `T`.** -/
def GIFam.trunc (R : GIFam S N) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (B : Set (Fin N → VF M))
    (hB : (T.C.base : Set M).Definable LRV (vfValues '' B)) : IFn T N :=
  Submodule.Quotient.mk ⟨R.truncFun T hST B hB, R.firstInv_truncFun T hST B hB⟩

/-- **The value at `y`**, in `KCC^⋄` over `T⟨y⟩`: the class of `d ↦ R(d, y)` (Section 4's `kccAt` of the truncation). -/
def GIFam.value (R : GIFam S N) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (B : Set (Fin N → VF M))
    (hB : (T.C.base : Set M).Definable LRV (vfValues '' B)) (y : Fin N → VF M) : KCC (ext0 T y) :=
  Ideal.Quotient.mk (fnVOIdeal (ext0 T y))
    ⟨lastSlice T (R.truncFun T hST B hB) y,
      (firstInv_iff_lastSlice mmSet (R.truncFun T hST B hB)).mp (R.firstInv_truncFun T hST B hB) y⟩

/-- **The last slice at `y` does not depend on the domain** `B ∋ y`. -/
theorem GIFam.lastSlice_indep (R : GIFam S N) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (B B' : Set (Fin N → VF M)) (hB : (T.C.base : Set M).Definable LRV (vfValues '' B))
    (hB' : (T.C.base : Set M).Definable LRV (vfValues '' B')) {y : Fin N → VF M} (hy : y ∈ B) (hy' : y ∈ B') :
    lastSlice T (R.truncFun T hST B hB) y = lastSlice T (R.truncFun T hST B' hB') y := by
  refine Setting.Fun.ext fun d => ?_
  have e1 := lastSlice_value (R.truncFun T hST B hB) y d
  have e2 := lastSlice_value (R.truncFun T hST B' hB') y d
  have e : Setting.Fun.value T (R.truncFun T hST B hB) (Fin.append d y) =
      Setting.Fun.value T (R.truncFun T hST B' hB') (Fin.append d y) := by
    rw [R.truncFun_value T hST B hB d hy, R.truncFun_value T hST B' hB' d hy']
  rw [e] at e1
  have hsub : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d y) ⊆
      Bounded.adjoinPt ((ext0 T y).C.base : Set M) d := by
    rintro b (hb | ⟨i, rfl⟩)
    · exact Or.inl (base_subset_ext0 T y hb)
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · have := coord_mem_adjoinPt (S := ((ext0 T y).C.base : Set M)) d l
        simpa [vfValues, Fin.append_left] using this
      · have := coord_mem_ext0 (S := T) y l
        exact Or.inl (by simpa [vfValues, Fin.append_right] using this)
  exact Agr.eq_of_def e1 e2 (fun b hb => Bounded.definable₁_of_mem (hsub hb))

/-- **The value at `y` does not depend on the domain** `B ∋ y`. -/
theorem GIFam.value_indep (R : GIFam S N) (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (B B' : Set (Fin N → VF M)) (hB : (T.C.base : Set M).Definable LRV (vfValues '' B))
    (hB' : (T.C.base : Set M).Definable LRV (vfValues '' B')) {y : Fin N → VF M} (hy : y ∈ B) (hy' : y ∈ B') :
    R.value T hST B hB y = R.value T hST B' hB' y := by
  unfold GIFam.value
  congr 1
  exact Subtype.ext (R.lastSlice_indep T hST B B' hB hB' hy hy')

/-- **Base change**: the truncation over `T' ⊇ T` is the base change of the truncation over `T`. -/
theorem GIFam.truncFun_bc (R : GIFam S N) (T T' : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (hTT' : (T.C.base : Set M) ⊆ T'.C.base) (B : Set (Fin N → VF M))
    (hB : (T.C.base : Set M).Definable LRV (vfValues '' B)) :
    R.truncFun T' (hST.trans hTT') B (hB.mono hTT') = funBc T T' hTT' (R.truncFun T hST B hB) := by
  refine Setting.Fun.ext fun p => ?_
  rw [funBc_value]
  exact R.rep.value_trunc_base T.hc G T.C.model00 T.C.uncountable T.C.saturated modelValued_compatible hST (dDom B)
    (dDom_definable hB) (R.proper T hST B hB) hTT' p

end GlobalIFn

end FourierSection3.Bdd
