import FourierSection3.BoundedLemma34Final

/-!
# Section 3 over `KRC^⋄`: Theorem 3.5, the objects (bounded form)

Points of `VF²` are `(t, s)`: `t` the `Ω`-coordinate, `s` the `K`-coordinate. Every function is bounded and
locally constant at a radius named over the base, so the superscript `b` of the paper is automatic.

* `fnKO S` = **`fn(K × Ω)`**: functions on `VF²` vanishing unless `s ∈ 𝒪`, `𝔐`-invariant in `t` and in `s`.
* `fnKOfin S` = **`fn(K)[Ω]`**: those vanishing unless `t ∈ E`, `E` a definable finite union of cosets of `𝔐`.
* `fn1 S` = **`fn¹(K)[Ω]`**: the `K`-constant ones (`p(t, s) = p(t, s')` for `s, s' ∈ 𝒪`).
* **`ρ(p)(d) = 𝐪 ∫_y p(y, d - y)`** (`rhoFun`): `rhoFun_inv` (`ρ(p) ∈ fn^b(Ω)`), `rhoFun_fn1`
  (`ρ(fn¹(K)[Ω]) ⊆ fn^b(VF/𝒪)`), `rhoLin : fn(K)[Ω] →ₗ fn^b(Ω)`, `rhoKCC = σ ∘ ρ : fn(K)[Ω] →ₗ KCC^⋄`.
  `𝒜 = ker ρ` (`LinearMap.ker (rhoLin S)`); the generators with a constant shift, `p - A_{(t,-t)} p`, `t ∈ 𝒪 ∩ VF(S)`,
  lie in it (the paper's generators `p − A_s(p)`, `s` definable, are `antiDiagGens`)
  (`BoundedT35Laws.gen_mem_ker`).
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

section T35Defs

variable {S : Setting M}

/-- `p` vanishes unless `s ∈ 𝒪`. -/
def KSupp (p : S.Fun (1 + 1)) : Prop :=
  ∀ t s : Fin 1 → VF M, s 0 ∉ ooSet → Setting.Fun.value S p (pt2 t s) = 0

/-- `W`-invariance in the `K`-coordinate `s`. -/
def SecondInv (W : Set (VF M)) (p : S.Fun (1 + 1)) : Prop :=
  ∀ t s s' : Fin 1 → VF M, s 0 - s' 0 ∈ W →
    Agr S.hc (Setting.Fun.value S p (pt2 t s)) (Setting.Fun.value S p (pt2 t s'))

/-- `p` vanishes unless `t ∈ E`. -/
def TSupp (E : Set (VF M)) (p : S.Fun (1 + 1)) : Prop :=
  ∀ t s : Fin 1 → VF M, t 0 ∉ E → Setting.Fun.value S p (pt2 t s) = 0

/-- `E` is a finite union of cosets of `𝔐`. -/
def FinMCosets (E : Set (VF M)) : Prop := ∃ Fs : Finset (VF M), ∀ x, x ∈ E ↔ ∃ c ∈ Fs, x - c ∈ mmSet

/-- `p` is `K`-constant. -/
def KConst (p : S.Fun (1 + 1)) : Prop :=
  ∀ t s s' : Fin 1 → VF M, s 0 ∈ ooSet → s' 0 ∈ ooSet →
    Agr S.hc (Setting.Fun.value S p (pt2 t s)) (Setting.Fun.value S p (pt2 t s'))

theorem SecondInv.add {W : Set (VF M)} {p q : S.Fun (1 + 1)} (hp : SecondInv W p) (hq : SecondInv W q) :
    SecondInv W (p + q) := fun t s s' h => by
  rw [Setting.Fun.value_add, Setting.Fun.value_add]; exact (hp t s s' h).add (hq t s s' h)

theorem SecondInv.smul {W : Set (VF M)} (c : KR S) {p : S.Fun (1 + 1)} (hp : SecondInv W p) :
    SecondInv W (c • p) := fun t s s' h => by
  rw [smul_value, smul_value]; exact (Agr.scalar _ _ c).mul (hp t s s' h)

theorem KConst.add {p q : S.Fun (1 + 1)} (hp : KConst p) (hq : KConst q) : KConst (p + q) :=
  fun t s s' h h' => by
    rw [Setting.Fun.value_add, Setting.Fun.value_add]; exact (hp t s s' h h').add (hq t s s' h h')

theorem KConst.smul (c : KR S) {p : S.Fun (1 + 1)} (hp : KConst p) : KConst (c • p) := fun t s s' h h' => by
  rw [smul_value, smul_value]; exact (Agr.scalar _ _ c).mul (hp t s s' h h')

variable (S) in
/-- **`fn(K × Ω)`**. -/
def fnKO : Submodule (KR S) (S.Fun (1 + 1)) where
  carrier := {p | KSupp p ∧ FirstInv S mmSet p ∧ SecondInv mmSet p}
  zero_mem' := ⟨fun t s _ => Setting.Fun.value_zero _, firstInv_zero _, fun t s s' _ => by
    rw [Setting.Fun.value_zero, Setting.Fun.value_zero]; exact Agr.zero⟩
  add_mem' := fun {p q} hp hq => ⟨fun t s hs => by rw [Setting.Fun.value_add, hp.1 t s hs, hq.1 t s hs, add_zero],
    hp.2.1.add hq.2.1, hp.2.2.add hq.2.2⟩
  smul_mem' := fun c p hp => ⟨fun t s hs => by rw [smul_value, hp.1 t s hs, mul_zero], hp.2.1.smul c,
    hp.2.2.smul c⟩

theorem finMCosets_union {E E' : Set (VF M)} (hE : FinMCosets E) (hE' : FinMCosets E') : FinMCosets (E ∪ E') := by
  obtain ⟨Fs, hFs⟩ := hE
  obtain ⟨Fs', hFs'⟩ := hE'
  refine ⟨Fs ∪ Fs', fun x => ?_⟩
  rw [Set.mem_union, hFs, hFs']
  constructor
  · rintro (⟨c, hc, hx⟩ | ⟨c, hc, hx⟩)
    · exact ⟨c, Finset.mem_union_left _ hc, hx⟩
    · exact ⟨c, Finset.mem_union_right _ hc, hx⟩
  · rintro ⟨c, hc, hx⟩
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Or.inl ⟨c, hc, hx⟩
    · exact Or.inr ⟨c, hc, hx⟩

variable (S) in
/-- **`fn(K)[Ω]`**: the elements of `fn(K × Ω)` vanishing unless `t ∈ E`, `E` a definable finite union of
cosets of `𝔐`. -/
def fnKOfin : Submodule (KR S) (S.Fun (1 + 1)) where
  carrier := {p | p ∈ fnKO S ∧ ∃ E : Set (VF M), FinMCosets E ∧
    (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E) ∧ TSupp E p}
  zero_mem' := ⟨(fnKO S).zero_mem, ∅, ⟨∅, fun x => by simp⟩, definable_excCarrier_empty,
    fun t s _ => Setting.Fun.value_zero _⟩
  add_mem' := fun {p q} hp hq => by
    obtain ⟨hp1, E, hE, hEd, hpE⟩ := hp
    obtain ⟨hq1, E', hE', hE'd, hqE⟩ := hq
    refine ⟨(fnKO S).add_mem hp1 hq1, E ∪ E', finMCosets_union hE hE', ?_, fun t s ht => ?_⟩
    · exact Space.Definable.union _ hEd hE'd
    · rw [Setting.Fun.value_add, hpE t s (fun h => ht (Or.inl h)), hqE t s (fun h => ht (Or.inr h)), add_zero]
  smul_mem' := fun c p hp => by
    obtain ⟨hp1, E, hE, hEd, hpE⟩ := hp
    exact ⟨(fnKO S).smul_mem c hp1, E, hE, hEd, fun t s ht => by rw [smul_value, hpE t s ht, mul_zero]⟩

variable (S) in
/-- **`fn¹(K)[Ω]`**: the `K`-constant elements. -/
def fn1 : Submodule (KR S) (fnKOfin S) where
  carrier := {p | KConst p.1}
  zero_mem' := fun t s s' _ _ => by
    show Agr S.hc (Setting.Fun.value S 0 _) (Setting.Fun.value S 0 _)
    rw [Setting.Fun.value_zero, Setting.Fun.value_zero]; exact Agr.zero
  add_mem' := fun hp hq => KConst.add hp hq
  smul_mem' := fun c _ hp => KConst.smul c hp

/-! ### `ρ` -/

/-- The exchange of the two coordinates of `VF²`. -/
abbrev swap01 : Equiv.Perm (Fin (1 + 1)) := Equiv.swap (Fin.castAdd 1 0) (Fin.natAdd 1 0)

theorem pt2_swap01 (u y : Fin 1 → VF M) : pt2 u y ∘ swap01 = pt2 y u := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · rw [Subsingleton.elim l 0]
    show pt2 u y (Equiv.swap (Fin.castAdd 1 0) (Fin.natAdd 1 0) (Fin.castAdd 1 0)) = _
    rw [Equiv.swap_apply_left]
    simp only [pt2, Fin.append_left, Fin.append_right]
  · rw [Subsingleton.elim l 0]
    show pt2 u y (Equiv.swap (Fin.castAdd 1 0) (Fin.natAdd 1 0) (Fin.natAdd 1 0)) = _
    rw [Equiv.swap_apply_right]
    simp only [pt2, Fin.append_left, Fin.append_right]

variable (S) in
/-- The integrand of `ρ`: `(d, y) ↦ p(y, d - y)`. -/
def rhoIntegrand (p : S.Fun (1 + 1)) : S.Fun (1 + 1) := shearFun S (permFun S swap01 p)

variable (S) in
/-- **`ρ(p)(d) = 𝐪 ∫_y p(y, d - y)`**. -/
def rhoFun (p : S.Fun (1 + 1)) : S.Fun 1 := qS S • Setting.Fun.pint S (n := 1) (m := 1) (rhoIntegrand S p)

theorem rhoIntegrand_value (p : S.Fun (1 + 1)) (d y : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (rhoIntegrand S p) (pt2 d y)) (Setting.Fun.value S p (pt2 y (d - y))) := by
  have e1 := shearFun_value (permFun S swap01 p) d y
  have e2 := permFun_value (S := S) swap01 p (pt2 (d - y) y)
  rw [pt2_swap01] at e2
  refine e1.trans e2 (fun b hb => ?_)
  refine Bounded.definable₁_of_mem (Or.inr ?_)
  rcases hb with hb | ⟨i, rfl⟩
  · exact Or.inl hb
  · refine Or.inr ⟨swap01 i, ?_⟩
    show (pt2 y (d - y) (swap01 i)).val = (pt2 (d - y) y i).val
    rw [← pt2_swap01 (d - y) y, Function.comp_apply, Equiv.swap_apply_self]

theorem rho_params (d y : Fin 1 → VF M) {Y : Set M} (hY : Bounded.adjoinPt (S.C.base : Set M) (pt2 d y) ⊆ Y) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (pt2 y (d - y)), Y.Definable₁ LRV {b} := by
  have hd : (d 0).val ∈ cl Y := subset_cl Y (hY (mem_adjoinPt_pt2_left d y))
  have hy : (y 0).val ∈ cl Y := subset_cl Y (hY (mem_adjoinPt_pt2_right d y))
  exact adjoinPt_definable (fun b hb => hY (Or.inl hb)) _ (pt2_closure hy (vf_sub_mem_closure' hd hy))

/-- **`ρ(p) ∈ fn^b(Ω)`** for `p` `𝔐`-invariant in `s`. -/
theorem rhoFun_inv {p : S.Fun (1 + 1)} (hp : SecondInv mmSet p) : Inv S mmSet (rhoFun S p) := by
  refine Inv.smul _ ?_
  intro d d' hdd
  refine pint_value_agree S _ d d' (fun y => ?_)
  have h1 := rhoIntegrand_value p d y
  have h2 := rhoIntegrand_value p d' y
  have h3 := hp y (d - y) (d' - y) (by simpa using hdd)
  exact (h1.trans h3 (rho_params d y Set.subset_union_left)).trans h2.symm (rho_params d' y Set.subset_union_right)

/-- **`ρ(fn¹(K)[Ω]) ⊆ fn^b(VF/𝒪)`**: `ρ(p)` is `𝒪`-invariant for `K`-constant `p` vanishing off `s ∈ 𝒪`. -/
theorem rhoFun_fn1 {p : S.Fun (1 + 1)} (hK : KSupp p) (hp : KConst p) : Inv S ooSet (rhoFun S p) := by
  refine Inv.smul _ ?_
  intro d d' hdd
  refine pint_value_agree S _ d d' (fun y => ?_)
  have h1 := rhoIntegrand_value p d y
  have h2 := rhoIntegrand_value p d' y
  by_cases hy : (d - y) 0 ∈ ooSet
  · have hy' : (d' - y) 0 ∈ ooSet := by
      have := sub_mem_ooSet hy hdd
      simpa using this
    exact (h1.trans (hp y _ _ hy hy') (rho_params d y Set.subset_union_left)).trans h2.symm
      (rho_params d' y Set.subset_union_right)
  · have hy' : (d' - y) 0 ∉ ooSet := fun h => hy (by
      have := sub_mem_ooSet h (neg_mem_ooSet hdd)
      simpa using this)
    rw [hK y _ hy] at h1
    rw [hK y _ hy'] at h2
    exact (h1.trans Agr.zero (rho_params d y Set.subset_union_left)).trans h2.symm
      (rho_params d' y Set.subset_union_right)

theorem permFun_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : KR S) (f : S.Fun n) :
    permFun S σ (c • f) = c • permFun S σ f :=
  transform_smul (permFun S σ) (fun y => y ∘ σ)
    (fun y b hb => Bounded.definable₁_of_mem (adjoinPt_comp_subset σ y hb)) (fun F y => permFun_value σ F y) c f

theorem rhoFun_add (p q : S.Fun (1 + 1)) : rhoFun S (p + q) = rhoFun S p + rhoFun S q := by
  rw [rhoFun, rhoFun, rhoFun, rhoIntegrand, rhoIntegrand, rhoIntegrand, permFun_add, shearFun_add,
    Setting.Fun.pint_add, smul_add]

theorem rhoFun_smul (c : KR S) (p : S.Fun (1 + 1)) : rhoFun S (c • p) = c • rhoFun S p := by
  rw [rhoFun, rhoFun, rhoIntegrand, rhoIntegrand, permFun_smul, shearFun_smul, pint_smul, smul_comm]

variable (S) in
/-- **`ρ : fn(K)[Ω] → fn^b(Ω)`**. -/
def rhoLin : fnKOfin S →ₗ[KR S] FnOmega S where
  toFun p := ⟨rhoFun S p.1, rhoFun_inv p.2.1.2.2⟩
  map_add' p q := Subtype.ext (rhoFun_add p.1 q.1)
  map_smul' c p := Subtype.ext (rhoFun_smul c p.1)

variable (S) in
/-- **`σ ∘ ρ : fn(K)[Ω] → KCC^⋄`**. -/
def rhoKCC : fnKOfin S →ₗ[KR S] KCC S :=
  (Ideal.Quotient.mkₐ (KR S) (fnVOIdeal S)).toLinearMap.comp (rhoLin S)

theorem rhoKCC_apply (p : fnKOfin S) :
    rhoKCC S p = Ideal.Quotient.mk (fnVOIdeal S) (rhoLin S p) := rfl

/-- `fn¹(K)[Ω] ⊆ ker (σ ∘ ρ)`. -/
theorem fn1_le_ker : fn1 S ≤ LinearMap.ker (rhoKCC S) := by
  intro p hp
  rw [LinearMap.mem_ker, rhoKCC_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (rhoFun_fn1 p.2.1.1 hp)

/-- `𝒜 = ker ρ ⊆ ker (σ ∘ ρ)`. -/
theorem kerRho_le_ker : LinearMap.ker (rhoLin S) ≤ LinearMap.ker (rhoKCC S) := by
  intro p hp
  rw [LinearMap.mem_ker] at hp ⊢
  rw [rhoKCC_apply, hp, map_zero]

end T35Defs

end FourierSection3.Bdd
