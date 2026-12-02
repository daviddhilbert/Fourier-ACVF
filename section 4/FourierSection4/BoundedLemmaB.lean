import FourierSection4.BoundedIota

/-!
# Section 4 over `KRC^⋄`: Lemma B (Section 7) for an open definable set

**`lemmaB_open`**: let `A ⊆ VF^m` be open and definable over the base, and let `F(d, c, a)` be a function, the
block `c ∈ VF^l` coding the `Γ`-parameters. Then there is an `𝔬`-partition `p` of `A` whose graph is definable
over the base (diamond's `vfGammaGraph`), with `𝔬(a, p(a)) ⊆ A` and `F` constant in `a` on every `𝔬(a, p(a))`,
uniformly in `c` and `d`. So `A' = A`, and `dim_VF (A ∖ A') < m` holds trivially.

`p(a)` is the least `γ` with `δ ≤ γ` and `𝔬(a, γ) ⊆ A`, where `δ` is the uniform radius of constancy of
`F`. So `p(a) = max(δ, ρ_A(a))`, where `ρ_A(a)` is the least interior radius. Existence and the definable
graph come from diamond's `exists_least_closed_upper_ray_family` (o-minimality of `Γ`, residue characteristic
`0`: `S.C.model00`).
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
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section Codes

variable {m : ℕ}

/-- The codes `t` with `δ ≤ codeValue t`, attached to points `z ∈ M^m`. -/
def aboveCodes (δ : Gamma M) : Set (Fin m ⊕ Fin 1 → M) :=
  {z | ∃ y : Fin 1 → M, Sum.elim z y ∈ {v : (Fin m ⊕ Fin 1) ⊕ Fin 1 → M |
    v (.inr 0) ∈ Values.gammaPullback {δ} ∧ iLe (v (.inr 0)) (v (.inl (.inr 0)))}}

theorem aboveCodes_definable {T : Set M} {δ : Gamma M} (hδ : Bounded.GammaNamed T δ) :
    T.Definable LRV (aboveCodes (m := m) δ) := by
  have h1 : T.Definable LRV {v : (Fin m ⊕ Fin 1) ⊕ Fin 1 → M | v (.inr 0) ∈ Values.gammaPullback {δ}} :=
    hδ.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : (Fin m ⊕ Fin 1) ⊕ Fin 1))
  have h2 := rvCode_compare_definable (S := T) (I := (Fin m ⊕ Fin 1) ⊕ Fin 1)
    (Set.DefinableFun.proj LRV : T.DefinableFun LRV (fun v : (Fin m ⊕ Fin 1) ⊕ Fin 1 → M => v (.inr 0)))
    (Set.DefinableFun.proj LRV : T.DefinableFun LRV (fun v : (Fin m ⊕ Fin 1) ⊕ Fin 1 → M => v (.inl (.inr 0))))
  exact (h1.inter h2).exists_of_finite

theorem mem_aboveCodes (δ : Gamma M) (z : Fin m ⊕ Fin 1 → M) (ht : GammaParameters.NonzeroRV (z (.inr 0))) :
    z ∈ aboveCodes δ ↔ δ ≤ GammaParameters.codeValue (z (.inr 0)) := by
  constructor
  · rintro ⟨y, hy1, hy2⟩
    have hu : GammaParameters.NonzeroRV (y 0) := ⟨hy1.choose, hy1.choose_spec.choose⟩
    have hcu : GammaParameters.codeValue (y 0) ∈ ({δ} : Set (Gamma M)) :=
      (GammaParameters.gammaPullback_mem_codeValue_iff _ (y 0) hu).mp hy1
    have hle := (GammaParameters.original_le_codeValue_iff (y 0) (z (.inr 0)) hu ht).mp hy2
    rwa [Set.mem_singleton_iff.mp hcu] at hle
  · intro h
    obtain ⟨u, hu, hcu⟩ := GammaParameters.EndpointLogic.codeValue_surjective δ
    refine ⟨fun _ => u, (GammaParameters.gammaPullback_mem_codeValue_iff _ u hu).mpr (by rw [hcu]; rfl), ?_⟩
    exact (GammaParameters.original_le_codeValue_iff u (z (.inr 0)) hu ht).mpr (by rw [hcu]; exact h)

theorem eq_elim_of_comp {n : ℕ} {z : Fin n ⊕ Fin 1 → M} {a : Fin n → VF M} (hza : vfValues a = z ∘ Sum.inl) :
    z = Sum.elim (vfValues a) (fun _ : Fin 1 => z (.inr 0)) := by
  funext k
  rcases k with i | j
  · exact (congrFun hza i).symm
  · rw [Subsingleton.elim j 0]; rfl

/-- `{γ | δ ≤ γ ∧ 𝔬(a, γ) ⊆ A}`. -/
def radiiAbove (A : Set (Fin m → VF M)) (δ : Gamma M) (a : Fin m → VF M) : Set (Gamma M) :=
  {γ | δ ≤ γ ∧ vfBall a γ ⊆ A}

theorem familyCodes_radiiAbove (A : Set (Fin m → VF M)) (δ : Gamma M) (hδ1 : 1 ≤ δ) :
    vfGammaFamilyCodes A (radiiAbove A δ) = interiorRadiusCodes A ∩ aboveCodes δ := by
  ext z
  constructor
  · rintro ⟨ht, a, ha, hza, hγ⟩
    refine ⟨?_, (mem_aboveCodes δ z ht).mpr hγ.1⟩
    rw [eq_elim_of_comp hza]
    exact (interiorRadiusCodes_at A a _ ht).mpr ⟨ha, hδ1.trans hγ.1, hγ.2⟩
  · rintro ⟨hI, hD⟩
    obtain ⟨⟨a, ha, hza⟩, ht, -, -⟩ := id hI
    have hI' : Sum.elim (vfValues a) (fun _ : Fin 1 => z (.inr 0)) ∈ interiorRadiusCodes A := by
      rw [← eq_elim_of_comp hza]; exact hI
    exact ⟨ht, a, ha, hza, (mem_aboveCodes δ z ht).mp hD, ((interiorRadiusCodes_at A a _ ht).mp hI').2.2⟩

end Codes

section LemmaBOpen

variable {S : Setting M} {m : ℕ}

/-- **Lemma B for an open definable `A ⊆ VF^m`, with `Γ`-parameters coded by `c ∈ VF^l`.** -/
theorem lemmaB_open {l : ℕ} (F : S.Fun (1 + (l + m))) (A : Set (Fin m → VF M))
    (hA : (S.C.base : Set M).Definable LRV (vfValues '' A)) (hopen : IsOpen A) :
    ∃ p : (Fin m → VF M) → Gamma M,
      (S.C.base : Set M).Definable LRV (vfGammaGraph A p) ∧ IsOpenDiscPartition A p ∧
      (∀ a ∈ A, vfBall a (p a) ⊆ A) ∧
      ∀ a ∈ A, ∀ (d : Fin 1 → VF M) (c : Fin l → VF M) (x x' : Fin m → VF M),
        x ∈ vfBall a (p a) → x' ∈ vfBall a (p a) →
        Agr S.hc (Setting.Fun.value S F (Fin.append d (Fin.append c x)))
          (Setting.Fun.value S F (Fin.append d (Fin.append c x'))) := by
  obtain ⟨δ, hδn, hδ1, hδ⟩ := irep_uniform_radius_block F
  have hP : (S.C.base : Set M).Definable LRV (vfGammaFamilyCodes A (radiiAbove A δ)) := by
    rw [familyCodes_radiiAbove A δ hδ1]
    exact (interiorRadiusCodes_definable S.hc A hA).inter (aboveCodes_definable hδn)
  obtain ⟨p, hp, hgr⟩ := exists_least_closed_upper_ray_family S.C.model00 S.hc A (radiiAbove A δ) hP
    (fun a ha => by
      obtain ⟨γ, hγ⟩ := interiorRadii_nonempty modelValued_compatible hopen ha
      exact ⟨max γ δ, le_max_right _ _, fun y hy => hγ.2 (vfBall_anti (le_max_left _ _) hy)⟩)
    (fun a _ => ⟨δ, fun γ hγ => hγ.1⟩)
    (fun a _ x hx y hxy => ⟨hx.1.trans hxy, fun z hz => hx.2 (vfBall_anti hxy hz)⟩)
    (fun a _ x h => ⟨by
        by_contra hn
        obtain ⟨y, hxy, hyδ⟩ := exists_between (lt_of_not_ge hn)
        exact (not_le_of_gt hyδ) (h y hxy).1,
      fun z hz => by
        obtain ⟨y, hy, hzy⟩ := vfBall_exists_larger_radius hz
        exact (h y hy).2 hzy⟩)
  refine ⟨p, hgr, ?_, fun a ha => (hp a ha).1.2, ?_⟩
  · intro a ha x hx hxa
    have hpx : p x ≤ p a := (hp x hx).2 ⟨(hp a ha).1.1, fun y hy =>
      (hp a ha).1.2 (mem_vfBall_of_common_center (vfBall_symm hxa) hy)⟩
    apply le_antisymm hpx
    apply (hp a ha).2
    refine ⟨(hp x hx).1.1, fun y hy => ?_⟩
    have hax : a ∈ vfBall x (p x) := vfBall_anti hpx (vfBall_symm hxa)
    exact (hp x hx).1.2 (mem_vfBall_of_common_center (vfBall_symm hax) hy)
  · intro a ha d c x x' hx hx'
    have hx'x : x' ∈ vfBall x δ := vfBall_anti (hp a ha).1.1 (mem_vfBall_of_common_center hx hx')
    exact (hδ d c x' x (fun i => hx'x i)).symm

end LemmaBOpen

end FourierSection4.Bdd
