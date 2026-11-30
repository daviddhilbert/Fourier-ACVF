import FourierSection3.T35Families

/-!
# Theorem 3.5, as an isomorphism of `KRC`-modules

`σ ∘ ρ : fn(K)[Ω] → fn^b(Ω)/fn^b(VF/𝒪) = KCC` (`rhoKCC`) is surjective (`rhoKCC_surjective`) with
kernel `fn¹(K)[Ω] + 𝒜`, where `𝒜 = ker ρ` is the anti-diagonal ideal (`rhoKCC_ker`). Hence
`fn(K)[Ω]/(fn¹(K)[Ω] + 𝒜) ≃ fn^b(Ω)/fn^b(VF/𝒪)`, induced by `ρ` (`theorem_3_5`,
`theorem_3_5_mk`).

Proof (with the averaging of step (2) replaced by a section of `ρ`).
* Surjectivity: by Lemma 3.4 (`lemma_3_4_rep`) `f ≡ f · 𝟙_D` modulo `fn^b(VF/𝒪)`, with `D` the
  union of the exceptional cosets of `𝒪` of a representative; `f · 𝟙_D = ρ(s(f · 𝟙_D))` for the
  section `s` built from the centres of these cosets (`rho_sFn`, special-transformations
  Lemma 3.13).
* Kernel: `ρ(fn¹) ⊆ fn^b(VF/𝒪)` (`rho_fn1`). Conversely, if `g = ρ(p) ∈ fn^b(VF/𝒪)`, then `g`
  vanishes off the cosets of `𝒪` meeting the support `E` of `p` in `Ω`, and `s(g)` (built from
  these cosets, `famOf E`) is `K`-constant (`sFn_kconst`) with `ρ(s(g)) = g`; so
  `p = s(g) + (p - s(g))` with `p - s(g) ∈ 𝒜`.

The ring structure of `fn(K)[Ω]` (convolution on `VF²`) and the multiplicativity of `ρ` are not
part of this file.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-- **`σ ∘ ρ : fn(K)[Ω] → KCC`.** -/
def rhoKCC : fnKOfin S →ₗ[S.KRC] KCC S := (kccMk S).comp (rho S)

variable {S}

/-- **`σ ∘ ρ` is surjective.** -/
theorem rhoKCC_surjective : Function.Surjective (rhoKCC S) := by
  intro c
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨P, hP⟩ := Quotient.exists_rep (f : S.Fn 0)
  obtain ⟨h1, h2⟩ := lemma_3_4_rep S f f.2 P hP
  let L := P.pos ++ P.neg
  let g := restrictFn S (excListVF S L) (f : S.Fn 0)
  have hsupp : ∀ d, d ∉ gDomCarrier (famOfL L) → g.value d = 0 := fun d hd =>
    value_restrictFn_not_mem S _ d _ (fun hdD => hd (famOfL_dom L d hdD))
  let p : fnKOfin S := ⟨sFn (famOfL L) g, sFn_mem g h1.1⟩
  refine ⟨p, ?_⟩
  show kccMk S (rho S p) = kccMk S f
  rw [kccMk_eq_iff]
  have hρ : ((rho S p : fnbOmega S) : S.Fn 0) = g := rho_sFn g hsupp
  rw [hρ]
  have := (fnbVFO S).neg_mem h2
  rwa [neg_sub] at this

/-- The value of `ρ(p)` vanishes off the cosets of `𝒪` meeting the support of `p` in `Ω`. -/
theorem rhoFn_vanish (p : S.Fn 1) (hO : ∀ x, x 1 ∉ OOset → p.value x = 0) (E : VFSet S 0)
    (hE : FinMCosets S E) (hEp : SuppIn S p E) (d : Fin (0+1) → VFType (M := M))
    (hd : d ∉ gDomCarrier (famOf E)) : (rhoFn S p).value d = 0 := by
  rw [rhoFn_value]
  have h0 := Fn.headIntegral_vanish (S := S) (fun y : Fin (0+1) → VFType (M := M) =>
      y ∉ gDomCarrier (famOf E)) (p.pull (sigmaPM S)) (fun z hz => ?_) d hd
  · rw [h0, mul_zero]
  · rw [Fn.value_pull]
    have hσ := sigmaPM_apply S z
    by_cases hz0 : (fun _ : Fin (0+1) => z 0) ∈ E.carrier
    · by_cases hz1 : z 1 - z 0 ∈ OOset
      · exfalso
        apply hz
        obtain ⟨u, hu⟩ := famOf_dom E hE (z 0) hz0
        refine ⟨u, ?_⟩
        exact gRel_coset (famOf E) (z 0) (z 1) u.val hu (oo_sub_comm hz1)
      · have hv : p.value ((sigmaPM S).toFun z) = 0 := by
          apply hO
          rw [hσ]
          exact hz1
        rw [hv, map_zero]
    · have hv : p.value ((sigmaPM S).toFun z) = 0 := by
        apply hEp
        rw [hσ]
        exact hz0
      rw [hv, map_zero]

/-- **The kernel of `σ ∘ ρ` is `fn¹(K)[Ω] + 𝒜`**, with `𝒜 = ker ρ`. -/
theorem rhoKCC_ker : LinearMap.ker (rhoKCC S) = fn1 S ⊔ LinearMap.ker (rho S) := by
  apply le_antisymm
  · intro p hp
    have hg : ((rho S p : fnbOmega S) : S.Fn 0) ∈ fnbVFO S := (kccMk_eq_zero_iff S _).mp hp
    obtain ⟨⟨hO, -, -⟩, E, hE, hEp⟩ := p.2
    let g := rhoFn S (p : S.Fn 1)
    have hsupp : ∀ d, d ∉ gDomCarrier (famOf E) → g.value d = 0 :=
      fun d hd => rhoFn_vanish (p : S.Fn 1) hO E hE hEp d hd
    let q : fnKOfin S := ⟨sFn (famOf E) g, sFn_mem g (rho S p).2⟩
    have hq1 : q ∈ fn1 S := sFn_kconst g hg
    have hq : rho S q = rho S p := Subtype.ext (rho_sFn g hsupp)
    have hpq : p - q ∈ LinearMap.ker (rho S) := by
      rw [LinearMap.mem_ker, map_sub, hq, sub_self]
    have hpe : p = q + (p - q) := by abel
    rw [hpe]
    exact Submodule.add_mem_sup hq1 hpq
  · apply sup_le
    · intro p hp
      rw [LinearMap.mem_ker]
      show kccMk S (rho S p) = 0
      exact (kccMk_eq_zero_iff S _).mpr (rho_fn1 p hp)
    · intro p hp
      rw [LinearMap.mem_ker] at hp ⊢
      show kccMk S (rho S p) = 0
      exact (congrArg (kccMk S) hp).trans (map_zero _)

variable (S)

/-- **Theorem 3.5**, as an isomorphism of `KRC`-modules:
`fn(K)[Ω] / (fn¹(K)[Ω] + 𝒜) ≃ fn^b(Ω) / fn^b(VF/𝒪) = KCC`, induced by `ρ`. -/
def theorem_3_5 : (fnKOfin S ⧸ (fn1 S ⊔ LinearMap.ker (rho S))) ≃ₗ[S.KRC] KCC S :=
  (Submodule.quotEquivOfEq _ _ rhoKCC_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective (rhoKCC S) rhoKCC_surjective)

/-- The isomorphism of Theorem 3.5 is induced by `ρ`. -/
theorem theorem_3_5_mk (p : fnKOfin S) :
    theorem_3_5 S (Submodule.Quotient.mk p) = kccMk S (rho S p) := rfl

end FourierSection3
