import FourierSection5.BoundedLemma56Cases

/-!
# Section 5 over `KRC^⋄`: Lemma 5.3 with `ι_f`

Lemma 5.3 compares the integrals of `f(x) 𝐨^{-n}_{p(x)} 𝔡(x, p(x))` for an `𝔬`-partition `p ≥ ι_f` and for `ι_f` itself.
Here `ι_f` is Section 4's function (`RadiusData.iotaG` of the Fourier data of a representative of `f`), whose value at
`x` is the value of the point `ρ_f(x)` (`RadiusData.iotaPt`) of `T⟨x⟩`.

* `valAt_eq_of_agr`: equal values of a representative at all `d` give equal values of the function.
* `iotaPt_mem`: `ρ_f(x)` is a point of `T⟨x⟩`.
* `VPart.integral_eq_of_FConst`: two variable radii on one polydisc give the same integral (Lemma 5.3 twice).
* **`Dist.lemma_5_3_iota`**: Lemma 5.3 with `ι_f`.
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

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section Iota

variable {T : Setting M} {n : ℕ}

/-- **Equal values of a representative give equal values of the function**, over every larger base. -/
theorem valAt_eq_of_agr {F : IRep T n} {U : Setting M} (hTU : (T.C.base : Set M) ⊆ U.C.base) {x x' : Fin n → VF M}
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hx' : ∀ i, (x' i).val ∈ (U.C.base : Set M))
    (hagr : ∀ d : Fin 1 → VF M,
      Agr T.hc (Setting.Fun.value T F.1 (Fin.append d x)) (Setting.Fun.value T F.1 (Fin.append d x'))) :
    valAt (ifnBc hTU (Submodule.Quotient.mk F : IFn T n)) x hx =
      valAt (ifnBc hTU (Submodule.Quotient.mk F : IFn T n)) x' hx' := by
  rw [ifnBc_mk, valAt, valAt, valueKCC_mk, valueKCC_mk, kccAt, kccAt, kccBc_mk, kccBc_mk]
  congr 1
  have hc : ∀ d : Fin 1 → VF M, Agr U.hc (Setting.Fun.value U (funBc T U hTU F.1) (Fin.append d x))
      (Setting.Fun.value U (funBc T U hTU F.1) (Fin.append d x')) := fun d => by
    rw [funBc_value, funBc_value]; exact (hagr d).mono _ _
  refine Subtype.ext (Setting.Fun.ext fun d => Agr.eq ?_)
  show Agr U.hc (Setting.Fun.value U (funBc (ext0 U x) U _ (lastSlice U (funBc T U hTU F.1) x)) d)
    (Setting.Fun.value U (funBc (ext0 U x') U _ (lastSlice U (funBc T U hTU F.1) x')) d)
  rw [funBc_value, funBc_value]
  have e1 := lastSlice_value (funBc T U hTU F.1) x d
  have e3 := lastSlice_value (funBc T U hTU F.1) x' d
  have hxl : ((ext0 U x).C.base : Set M) ⊆ U.C.base := ext0_le_self x hx
  have hxl' : ((ext0 U x').C.base : Set M) ⊆ U.C.base := ext0_le_self x' hx'
  refine ((((Agr.bc _ _).trans_sub e1 ?_).trans_sub (hc d) ?_).trans_sub e3.symm ?_).trans_sub
    (Agr.bc _ _).symm ?_
  · rintro b (hb | hb)
    · exact Or.inl (Or.inl (hxl hb))
    · exact Or.inl (Or.inr hb)
  · rintro b (hb | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hb)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩)
      · exact Or.inl (Or.inl (by simpa [vfValues, Fin.append_right] using hx j))
  · rintro b (hb | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl hb)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩)
      · exact Or.inl (Or.inl (by simpa [vfValues, Fin.append_right] using hx' j))
  · rintro b (hb | hb)
    · exact Or.inl (Or.inl (hxl' hb))
    · exact Or.inl (Or.inr hb)

theorem iotaPt_mem {F : T.Fun (1 + n)} (Df : FourierData F) (a : Fin n → VF M) :
    (Df.toRadius.iotaPt a).val ∈ ((ext0 T a).C.base : Set M) := by
  unfold RadiusData.iotaPt
  split_ifs
  · unfold RadiusData.pIn
    split_ifs
    · exact base_subset_ext0 T a Df.hr
    · exact base_subset_ext0 T a Df.he₁
    · exact (ext0 T a).one_mem_base
  · exact coord_mem_ext0 (S := T) a _

theorem iota_self_pos {F : T.Fun (1 + n)} (R : RadiusData F) (x : Fin n → VF M) :
    ∀ i, Valued.v (x i - x i) < R.iota x := fun i => by
  rw [sub_self, map_zero]
  exact lt_of_lt_of_le (iotaIn_pos R) (lemma_4_8 R x)

/-- `f` is constant on the polydiscs `𝔬(x, ι_f(x))`. -/
theorem fconst_iota (V : VPart T n) (F : IRep T n) (R : RadiusData F.1) (hp : ∀ x ∈ ballV V.a V.c, R.iotaG x ≤ V.p x) :
    V.FConst (Submodule.Quotient.mk F : IFn T n) := by
  intro U h x y hx hy hxB hyp
  refine valAt_eq_of_agr h hx hy (fun d => iota_const R x x y (iota_self_pos R x) ?_ d)
  refine (mem_vfBall_iotaG R x y).mp fun i => lt_of_le_of_lt ?_ (hyp i)
  exact hp x hxB

/-- **Lemma 5.3** (with `ι_f`): let `f ∈ 𝒮_n(T)` have the representative `F` and let `ι_f` be Section 4's function for
`F` (an `𝔬`-partition of `VFⁿ`, definable over `T`, whose value at `x` is the value of the point `ρ_f(x)` of `T⟨x⟩`). Let
`p` be an `𝔬`-partition of `𝔬(a, γ)`, definable over `T`, with values `v(ρ(x))` of points of `T⟨x⟩`, such that
`p(x) ≥ ι_f(x) ≥ γ` on `𝔬(a, γ)`, `γ = v(c)`. Then `∫ f(x) 𝐨^{-n}_{p(x)} 𝔡(x, p(x)) = ∫ f(x) 𝐨^{-n}_{ι_f(x)} 𝔡(x, ι_f(x))`,
the integrands being the densities `VPart.dens` (values `VPart.valAt_G`). -/
theorem Dist.lemma_5_3_iota {S : Setting M} (D : Dist S n) (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (hae : InBox e a)
    (hce : Valued.v c ≤ Valued.v e) (F : IRep T n) (Df : FourierData F.1) (p : (Fin n → VF M) → Gamma M)
    (hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p))
    (hpart : IsOpenDiscPartition (ballV a c) p) (rad : (Fin n → VF M) → VF M) (hrad0 : ∀ x, rad x ≠ 0)
    (hradT : ∀ x, (rad x).val ∈ ((ext0 T x).C.base : Set M))
    (hrad : ∀ x ∈ ballV a c, finiteValue (rad x) (hrad0 x) = p x)
    (hin : ∀ x ∈ ballV a c, Valued.v (rad x) ≤ Valued.v c)
    (hιc : ∀ x ∈ ballV a c, Valued.v (Df.toRadius.iotaPt x) ≤ Valued.v c)
    (hpι : ∀ x ∈ ballV a c, Df.toRadius.iotaG x ≤ p x) :
    integralIFn T n (mulIFn T n (Submodule.Quotient.mk F)
        ((VPart.ofPartition T a ha c hc hcT e he heT hae hce p hdef hpart rad hrad0 hradT hrad hin).dens D hST)) =
      integralIFn T n (mulIFn T n (Submodule.Quotient.mk F)
        ((VPart.ofPartition T a ha c hc hcT e he heT hae hce Df.toRadius.iotaG
          (graph_restrict_definable (iotaGraph_definable Df.toRadius (T.finiteValue_named_of_mem _ _ Df.he₁)
            (T.finiteValue_named_of_mem _ _ Df.hr) (Bounded.gammaNamed_one T.hc _))
            (by rw [ballV_eq a hc]; exact vfBall_definable a ha (T.finiteValue_named_of_mem c hc hcT)))
          (fun x _ y _ hy => iotaG_partition Df.toRadius x (Set.mem_univ _) y (Set.mem_univ _) hy)
          Df.toRadius.iotaPt (iotaPt_ne Df.toRadius) (iotaPt_mem Df) (fun _ _ => rfl) hιc).dens D hST)) := by
  rw [VPart.lemma_5_3 _ D hST (fconst_iota _ F Df.toRadius hpι),
    VPart.lemma_5_3 _ D hST (fconst_iota _ F Df.toRadius (fun _ _ => le_rfl))]
  rfl

end Iota

end FourierSection5.Bdd
