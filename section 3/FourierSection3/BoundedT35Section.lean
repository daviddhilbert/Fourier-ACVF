import FourierSection3.BoundedT35Defs

/-!
# Section 3 over `KRC^⋄`: Theorem 3.5, the section of `ρ` and the isomorphism of modules

For a definable finite union `E` of cosets of `𝔐` (the **centres**: one coset of `𝔐` in each coset of `𝒪` of
a set `D`), the section is `s_E(g)(t, s) = 𝟙_E(t) 𝟙_𝒪(s) g(t + s)` (`secFun`). Then `ρ(s_E(g)) = g` for `g`
vanishing off `D` (`rho_secFun`), and `s_E(g)` is `K`-constant when `g` is `𝒪`-invariant (`kConst_secFun`).
With Lemma 3.4 this gives **Theorem 3.5** as an isomorphism of `KRC^⋄`-modules
`fn(K)[Ω] / (fn¹(K)[Ω] + 𝒜) ≃ KCC^⋄` (`theorem_3_5`), `𝒜 = ker ρ`.

Two inputs are explicit hypotheses here, proved in Section 2 and discharged in
`BoundedT35Final`: `CentresHyp S` (definable centres for a definable finite union of cosets of `𝒪`) and
`MinkowskiHyp S` (the definability of `E + E'`).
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

section T35Section

variable {S : Setting M}

variable (S) in
/-- **Definable centres** for a definable finite union `D` of cosets of `𝒪`: a definable finite union `E ⊆ D` of
cosets of `𝔐` with exactly one coset of `𝔐` in each coset of `𝒪` in `D`, around a centre in the base of `S⁰⟨x⟩`
(Section 2's `Setting.exists_coset_centres`, discharged in `BoundedT35Final`). `D` must be a union of cosets of `𝒪`:
for a set that is only a union of cosets of `𝔐`, `E ⊆ D` can fail (two cosets of `𝔐` conjugate over the base). -/
def CentresHyp : Prop :=
  ∀ D : Set (VF M), FinCosets D →
    (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier D) →
    ∃ E : Set (VF M), (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E) ∧ FinMCosets E ∧
      E ⊆ D ∧ ∀ x ∈ D, ∃ c : VF M, c.val ∈ ((ext0 S (cst x)).C.base : Set M) ∧
        ∀ y, (y ∈ E ∧ y - x ∈ ooSet) ↔ y - c ∈ mmSet

variable (S) in
/-- **Definability of `E + E'`.** -/
def MinkowskiHyp : Prop :=
  ∀ E E' : Set (VF M), (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E) →
    (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E') →
    (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier {x | ∃ y ∈ E, x - y ∈ E'})

/-! ### Plain objects for balls -/

theorem bounded_of_cover {E : Set (VF M)} (h : ∃ Fs : Finset (VF M), ∀ x ∈ E, ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet) :
    ∃ γ : Gamma M, ∀ x ∈ E, γ.val ≤ vfValue x := by
  obtain ⟨Fs, hFs⟩ := h
  obtain ⟨γ, hγ⟩ := finCosets_bounded (E := {x | ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet}) ⟨Fs, fun x => Iff.rfl⟩
  exact ⟨γ, fun x hx => hγ x (hFs x hx)⟩

theorem ballProper (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hinv : ∀ x x', x ∈ E → x - x' ∈ mmSet → x' ∈ E)
    (hcov : ∃ Fs : Finset (VF M), ∀ x ∈ E, ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet) :
    ProperInvariant (S.C.base : Set M) (excCarrier E) := by
  obtain ⟨γ, hγ⟩ := bounded_of_cover hcov
  refine ⟨hdef, ⟨γ, fun p hp i => ?_⟩, ⟨1, fun p _ i => i.elim0⟩, fun t => ⟨fun _ => 1, fun i => ?_, ?_⟩⟩
  · rw [Subsingleton.elim i 0]; exact hγ _ hp
  · exact (Bounded.gammaNamed_one S.hc _).mono Set.subset_union_left
  · intro x y hxy
    have h : x 0 - y 0 ∈ mmSet := show (1 : Gamma M).val < vfValue (x 0 - y 0) from hxy 0
    have h' : y 0 - x 0 ∈ mmSet := by rw [← neg_sub]; exact neg_mem_mmSet h
    exact ⟨fun hx => hinv _ _ hx h, fun hy => hinv _ _ hy h'⟩

variable (S) in
/-- **`𝟙_E`** for a definable bounded `𝔐`-invariant `E`, as a plain bounded object. -/
def ballObj (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hinv : ∀ x x', x ∈ E → x - x' ∈ mmSet → x' ∈ E)
    (hcov : ∃ Fs : Finset (VF M), ∀ x ∈ E, ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet) : VFObject (M := M) (S.C.base : Set M) 1 :=
  plainObj S.hc ⟨excCarrier E, hdef⟩ (ballProper E hdef hinv hcov)

theorem finMCosets_inv {E : Set (VF M)} (hE : FinMCosets E) : ∀ x x', x ∈ E → x - x' ∈ mmSet → x' ∈ E := by
  obtain ⟨Fs, hFs⟩ := hE
  intro x x' hx h
  obtain ⟨c, hc, hxc⟩ := (hFs x).mp hx
  exact (hFs x').mpr ⟨c, hc, by have := sub_mem_mmSet hxc h; simpa using this⟩

theorem finMCosets_cover {E : Set (VF M)} (hE : FinMCosets E) : ∃ Fs : Finset (VF M), ∀ x ∈ E, ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet := by
  obtain ⟨Fs, hFs⟩ := hE
  exact ⟨Fs, fun x hx => by obtain ⟨c, hc, h⟩ := (hFs x).mp hx; exact ⟨c, hc, mmSet_subset_ooSet h⟩⟩

/-! ### The section -/

/-- The shear `(t, s) ↦ (t + s, s)`. -/
def shearPlus (T : Setting M) (F : T.Fun (1 + 1)) : T.Fun (1 + 1) :=
  Setting.Fun.unary T (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne 1 (-1) one_ne_zero T.one_mem_base T.neg_one_mem_base F

theorem shearPlus_value (F : S.Fun (1 + 1)) (t s : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (shearPlus S F) (pt2 t s)) (Setting.Fun.value S F (pt2 (t + s) s)) := by
  have h := Setting.Fun.unary_value (S := S) (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne 1 (-1) one_ne_zero
    S.one_mem_base S.neg_one_mem_base F (pt2 t s)
  have e : Bounded.unaryPt (Fin.castAdd 1 0) (Fin.natAdd 1 0) (1 : VF M) (-1) (pt2 t s) = pt2 (t + s) s := by
    funext k
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · rw [Subsingleton.elim l 0]
      simp only [Bounded.unaryPt, pt2, Function.update_self, Fin.append_left, Fin.append_right]
      simp
    · rw [Subsingleton.elim l 0]
      simp only [Bounded.unaryPt, pt2]
      rw [Function.update_of_ne idx_ne, Fin.append_right, Fin.append_right]
  rw [e] at h
  exact h

variable (S) in
/-- **The section** `s_E(g)(t, s) = 𝟙_E(t) 𝟙_𝒪(s) g(t + s)`. -/
def secFun (D : VFObject (M := M) (S.C.base : Set M) 1) (g : S.Fun 1) : S.Fun (1 + 1) :=
  prodFun S (indFun S D) (ooFun S) * shearPlus S (prodFun S g (ooFun S))

theorem plus_params (t s : Fin 1 → VF M) {Y : Set M} (hY : Bounded.adjoinPt (S.C.base : Set M) (pt2 t s) ⊆ Y) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (pt2 (t + s) s), Y.Definable₁ LRV {b} := by
  have ht : (t 0).val ∈ cl Y := subset_cl Y (hY (mem_adjoinPt_pt2_left t s))
  have hs : (s 0).val ∈ cl Y := subset_cl Y (hY (mem_adjoinPt_pt2_right t s))
  exact adjoinPt_definable (fun b hb => hY (Or.inl hb)) _ (pt2_closure (vf_add_mem_closure ht hs) hs)

theorem secFun_value_in (D : VFObject (M := M) (S.C.base : Set M) 1) (hD : IsPlain D) (g : S.Fun 1)
    (t s : Fin 1 → VF M) (ht : MemObj D t) (hs : s 0 ∈ ooSet) :
    Agr S.hc (Setting.Fun.value S (secFun S D g) (pt2 t s)) (Setting.Fun.value S g (t + s)) := by
  rw [secFun, Setting.Fun.value_mul, prodFun_value, indFun_value_mem _ hD t ht, ooFun_value_mem s hs, map_one,
    map_one, one_mul, one_mul]
  have e1 := shearPlus_value (prodFun S g (ooFun S)) t s
  rw [prodFun_value, ooFun_value_mem s hs, map_one, mul_one] at e1
  exact e1.trans (Agr.bc _ _) (plus_params t s Set.subset_union_left)

theorem secFun_value_out (D : VFObject (M := M) (S.C.base : Set M) 1) (g : S.Fun 1) (t s : Fin 1 → VF M)
    (h : ¬ (MemObj D t ∧ s 0 ∈ ooSet)) : Setting.Fun.value S (secFun S D g) (pt2 t s) = 0 := by
  rw [secFun, Setting.Fun.value_mul, prodFun_value]
  by_cases ht : MemObj D t
  · have hs : s 0 ∉ ooSet := fun hs => h ⟨ht, hs⟩
    rw [ooFun_value_not_mem s hs, map_zero, mul_zero, zero_mul]
  · rw [indFun_value_not_mem _ t ht, map_zero, zero_mul, zero_mul]

theorem memObj_ballObj (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hinv : ∀ x x', x ∈ E → x - x' ∈ mmSet → x' ∈ E)
    (hcov : ∃ Fs : Finset (VF M), ∀ x ∈ E, ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet) (a : Fin 1 → VF M) :
    MemObj (ballObj S E hdef hinv hcov) a ↔ a 0 ∈ E :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

theorem plain_ballObj (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hinv : ∀ x x', x ∈ E → x - x' ∈ mmSet → x' ∈ E)
    (hcov : ∃ Fs : Finset (VF M), ∀ x ∈ E, ∃ c₀ ∈ Fs, x - c₀ ∈ ooSet) : IsPlain (ballObj S E hdef hinv hcov) :=
  plainObj_isPlain S.hc _ _

theorem sum_params (t s : Fin 1 → VF M) {Y : Set M} (hY : Bounded.adjoinPt (S.C.base : Set M) (pt2 t s) ⊆ Y) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (t + s), Y.Definable₁ LRV {b} := by
  have ht : (t 0).val ∈ cl Y := subset_cl Y (hY (mem_adjoinPt_pt2_left t s))
  have hs : (s 0).val ∈ cl Y := subset_cl Y (hY (mem_adjoinPt_pt2_right t s))
  exact adjoinPt_definable (fun b hb => hY (Or.inl hb)) _ (fun i => by
    rw [Subsingleton.elim i 0]; exact vf_add_mem_closure ht hs)

variable (S) in
/-- The section for a set `E` of centres. -/
abbrev secE (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hE : FinMCosets E) (g : S.Fun 1) : S.Fun (1 + 1) :=
  secFun S (ballObj S E hdef (finMCosets_inv hE) (finMCosets_cover hE)) g

/-- **The section lies in `fn(K)[Ω]`.** -/
theorem secE_mem (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hE : FinMCosets E) (g : S.Fun 1) (hg : Inv S mmSet g) : secE S E hdef hE g ∈ fnKOfin S := by
  set D := ballObj S E hdef (finMCosets_inv hE) (finMCosets_cover hE)
  have hD : IsPlain D := plain_ballObj E hdef _ _
  have hmem : ∀ a, MemObj D a ↔ a 0 ∈ E := memObj_ballObj E hdef _ _
  have hEinv := finMCosets_inv hE
  refine ⟨⟨fun t s hs => secFun_value_out D g t s (fun h => hs h.2), ?_, ?_⟩, E, hE, hdef,
    fun t s ht => secFun_value_out D g t s (fun h => ht ((hmem t).mp h.1))⟩
  · intro d d' s h
    show Agr S.hc (Setting.Fun.value S (secFun S D g) (pt2 d s)) (Setting.Fun.value S (secFun S D g) (pt2 d' s))
    by_cases hin : MemObj D d ∧ s 0 ∈ ooSet
    · have hd' : MemObj D d' := (hmem d').mpr (hEinv _ _ ((hmem d).mp hin.1) h)
      have h1 := secFun_value_in D hD g d s hin.1 hin.2
      have h2 := secFun_value_in D hD g d' s hd' hin.2
      have hg' := hg (d + s) (d' + s) (by simpa using h)
      exact (h1.trans hg' (sum_params d s Set.subset_union_left)).trans h2.symm (sum_params d' s Set.subset_union_right)
    · have hout' : ¬ (MemObj D d' ∧ s 0 ∈ ooSet) := fun h' => hin ⟨(hmem d).mpr (hEinv _ _ ((hmem d').mp h'.1)
        (by rw [← neg_sub]; exact neg_mem_mmSet h)), h'.2⟩
      rw [secFun_value_out D g d s hin, secFun_value_out D g d' s hout']
      exact Agr.zero
  · intro t s s' h
    by_cases hin : MemObj D t ∧ s 0 ∈ ooSet
    · have hs' : s' 0 ∈ ooSet := by
        have := sub_mem_ooSet hin.2 (mmSet_subset_ooSet h); simpa using this
      have h1 := secFun_value_in D hD g t s hin.1 hin.2
      have h2 := secFun_value_in D hD g t s' hin.1 hs'
      have hg' := hg (t + s) (t + s') (by simpa using h)
      exact (h1.trans hg' (sum_params t s Set.subset_union_left)).trans h2.symm (sum_params t s' Set.subset_union_right)
    · have hout' : ¬ (MemObj D t ∧ s' 0 ∈ ooSet) := fun h' => hin ⟨h'.1, by
        have := sub_mem_ooSet h'.2 (neg_mem_ooSet (mmSet_subset_ooSet h)); simpa using this⟩
      rw [secFun_value_out D g t s hin, secFun_value_out D g t s' hout']
      exact Agr.zero

/-- **The section of an `𝒪`-invariant function is `K`-constant.** -/
theorem kConst_secE (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hE : FinMCosets E) (g : S.Fun 1) (hg : Inv S ooSet g) : KConst (secE S E hdef hE g) := by
  set D := ballObj S E hdef (finMCosets_inv hE) (finMCosets_cover hE)
  have hD : IsPlain D := plain_ballObj E hdef _ _
  intro t s s' hs hs'
  by_cases ht : MemObj D t
  · have h1 := secFun_value_in D hD g t s ht hs
    have h2 := secFun_value_in D hD g t s' ht hs'
    have hg' := hg (t + s) (t + s') (by
      have := sub_mem_ooSet hs hs'; simpa using this)
    exact (h1.trans hg' (sum_params t s Set.subset_union_left)).trans h2.symm (sum_params t s' Set.subset_union_right)
  · rw [secFun_value_out D g t s (fun h => ht h.1), secFun_value_out D g t s' (fun h => ht h.1)]
    exact Agr.zero

/-! ### Vanishing of `ρ` off `E + 𝒪` -/

theorem value_pint_zero {F : S.Fun (1 + 1)} {d : Fin 1 → VF M}
    (h : ∀ y : Fin 1 → VF M, Setting.Fun.value S F (Fin.append d y) = 0) :
    Setting.Fun.value S (Setting.Fun.pint S (n := 1) (m := 1) F) d = 0 := by
  have hsl : Setting.Fun.slice (n := 1) (m := 1) S.reduce d F = 0 :=
    slice_eq_of_agr _ _ _ (fun y => by rw [h y, Setting.Fun.value_zero]; exact Agr.zero)
  have h1 := pint_value_agr (n := 1) (m := 1) F d 0 (by rw [hsl, Setting.Fun.integral_zero]; exact Agr.refl _)
  exact Agr.eq_of_def h1 Agr.zero (ext0_definable S _)

/-- `ρ(p)` vanishes off `E + 𝒪` when `p` vanishes unless `t ∈ E` and `s ∈ 𝒪`. -/
theorem rhoFun_vanish (p : S.Fun (1 + 1)) (E : Set (VF M))
    (hp : ∀ t s : Fin 1 → VF M, ¬ (t 0 ∈ E ∧ s 0 ∈ ooSet) → Setting.Fun.value S p (pt2 t s) = 0)
    (d : Fin 1 → VF M) (hd : ∀ y ∈ E, d 0 - y ∉ ooSet) : Setting.Fun.value S (rhoFun S p) d = 0 := by
  rw [rhoFun, smul_value]
  suffices h : Setting.Fun.value S (Setting.Fun.pint S (n := 1) (m := 1) (rhoIntegrand S p)) d = 0 by rw [h, mul_zero]
  refine value_pint_zero (fun y => ?_)
  have e1 := rhoIntegrand_value p d y
  have h0 : Setting.Fun.value S p (pt2 y (d - y)) = 0 := hp y (d - y) (fun h => hd (y 0) h.1 h.2)
  rw [h0] at e1
  exact Agr.eq_of_def e1 Agr.zero (rho_params d y subset_rfl)

/-! ### `ρ ∘ s = id` -/

/-- **`ρ(s_E(g)) = g`** for `g ∈ fn^b(Ω)` vanishing off an `𝒪`-closed set `D'` in which `E` has one coset of `𝔐`
in each coset of `𝒪`, around a centre in the base of `S⁰⟨x⟩`. -/
theorem rho_secE (E : Set (VF M)) (hdef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E))
    (hE : FinMCosets E) (D' : Set (VF M)) (hED : E ⊆ D') (hO : ∀ x x', x ∈ D' → x - x' ∈ ooSet → x' ∈ D')
    (hcent : ∀ x ∈ D', ∃ c : VF M, c.val ∈ ((ext0 S (cst x)).C.base : Set M) ∧
      ∀ y, (y ∈ E ∧ y - x ∈ ooSet) ↔ y - c ∈ mmSet)
    (g : S.Fun 1) (hg : Inv S mmSet g) (hgD : ∀ a : Fin 1 → VF M, a 0 ∉ D' → Setting.Fun.value S g a = 0) :
    rhoFun S (secE S E hdef hE g) = g := by
  set D := ballObj S E hdef (finMCosets_inv hE) (finMCosets_cover hE) with hDdef
  have hD : IsPlain D := plain_ballObj E hdef _ _
  have hmem : ∀ a, MemObj D a ↔ a 0 ∈ E := memObj_ballObj E hdef _ _
  set sec := secE S E hdef hE g with hsec
  refine Setting.Fun.ext fun d => Agr.eq ?_
  by_cases hd : d 0 ∈ D'
  · obtain ⟨c, hcT', hc⟩ := hcent (d 0) hd
    have hdd : cst (d 0) = d := fin1_ext rfl
    rw [hdd] at hcT'
    set T := ext0 S d with hT
    set fa : KR T := Bounded.baseChangeKRC S.hc G (adjoinPt_subset_ext0 S d) (Setting.Fun.value S g d) with hfa
    have hslice : Setting.Fun.slice (n := 1) (m := 1) S.reduce d (rhoIntegrand S sec) =
        fa • Setting.Fun.translate T (cst c) (fun _ => hcT') (mmFun T) := by
      refine slice_eq_of_agr _ d _ (fun y => ?_)
      have e1 := rhoIntegrand_value sec d y
      have etr : Agr T.hc (Setting.Fun.value T (Setting.Fun.translate T (cst c) (fun _ => hcT') (mmFun T)) y)
          (Setting.Fun.value T (mmFun T) (y - cst c)) :=
        Setting.Fun.translate_value (S := T) (cst c) (fun _ => hcT') (mmFun T) y
      rw [smul_value]
      have hfa' : Agr S.hc (Setting.Fun.value S g d) (toPt T y fa) := by
        rw [hfa, toPt, baseChangeKRC_baseChangeKRC]
        exact (Agr.bc _ _).symm
      by_cases hy : y 0 ∈ E ∧ y 0 - d 0 ∈ ooSet
      · have hmm : (y - cst c) 0 ∈ mmSet := (hc (y 0)).mp hy
        rw [mmFun_value_mem _ hmm] at etr
        have htr1 : Setting.Fun.value T (Setting.Fun.translate T (cst c) (fun _ => hcT') (mmFun T)) y = 1 :=
          Agr.eq_of_def etr Agr.one (sub_cst_def hcT' y)
        rw [htr1, mul_one]
        have hdy : (d - y) 0 ∈ ooSet := by
          show d 0 - y 0 ∈ ooSet
          rw [← neg_sub]; exact neg_mem_ooSet hy.2
        have h2 := secFun_value_in D hD g y (d - y) ((hmem y).mpr hy.1) hdy
        rw [add_sub_cancel] at h2
        exact (e1.trans h2 (rho_params d y Set.subset_union_left)).trans hfa'
          (fun b hb => Bounded.definable₁_of_mem (Or.inl (adjoinPt_left_pt2 d y hb)))
      · have hmm : (y - cst c) 0 ∉ mmSet := fun h => hy ((hc (y 0)).mpr h)
        rw [mmFun_value_not_mem _ hmm] at etr
        have htr0 : Setting.Fun.value T (Setting.Fun.translate T (cst c) (fun _ => hcT') (mmFun T)) y = 0 :=
          Agr.eq_of_def etr Agr.zero (sub_cst_def hcT' y)
        rw [htr0, mul_zero]
        have hout : ¬ (MemObj D y ∧ (d - y) 0 ∈ ooSet) := fun h => hy ⟨(hmem y).mp h.1, by
          have h' : d 0 - y 0 ∈ ooSet := h.2
          rw [← neg_sub]; exact neg_mem_ooSet h'⟩
        rw [secFun_value_out D g y (d - y) hout] at e1
        exact e1.trans Agr.zero (rho_params d y Set.subset_union_left)
    have hconv : Agr S.hc (Setting.Fun.value S (Setting.Fun.pint S (n := 1) (m := 1) (rhoIntegrand S sec)) d)
        (fa * qInvS T) := by
      refine pint_value_agr _ d _ ?_
      rw [hslice, integral_smul, Setting.Fun.integral_translate, mmFun_integral]
      exact Agr.refl _
    rw [rhoFun, smul_value]
    have hqT : qS T = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S d) (qS S) :=
      (baseChangeKRC_qD S.hc (base_subset_ext0 S d)).symm
    have hq : Agr S.hc (toPt S d (qS S)) (qS T) := by
      rw [hqT]
      exact Agr.scalar _ _ _
    have h4 := hq.mul hconv
    have hqq : qS T * qInvS T = 1 := Bounded.qD_mul_qInvD _ _ _
    have e : qS T * (fa * qInvS T) = fa := by
      calc qS T * (fa * qInvS T) = fa * (qS T * qInvS T) := by ring
        _ = fa := by rw [hqq, mul_one]
    rw [e, hfa] at h4
    exact h4.trans (Agr.bc _ _) (fun b hb => (ext0_definable S d b hb).mono Set.subset_union_left)
  · rw [hgD d hd]
    have h0 : Setting.Fun.value S (rhoFun S sec) d = 0 := by
      refine rhoFun_vanish sec E (fun t s h => secFun_value_out D g t s (fun h' => h ⟨(hmem t).mp h'.1, h'.2⟩)) d ?_
      intro y hy hdy
      exact hd (hO y (d 0) (hED hy) (by rw [← neg_sub]; exact neg_mem_ooSet hdy))
    rw [h0]
    exact Agr.zero

/-! ### Lemma 3.4 with a definable exceptional set -/

theorem lemma_3_4_def (f : S.Fun 1) (hf : Inv S mmSet f) :
    ∃ (f' f'' : S.Fun 1) (E : Set (VF M)),
      (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier E) ∧ FinCosets E ∧
      f = f' + f'' ∧ Inv S mmSet f' ∧ Inv S ooSet f'' ∧ ∀ a : Fin 1 → VF M, a 0 ∉ E → Setting.Fun.value S f' a = 0 := by
  induction f using Quotient.inductionOn with | _ R => ?_
  obtain ⟨E, hEd, hEf, hE⟩ := exists_exc_of_rvCode (rvCodeHyp S) (R.pos ++ R.neg)
  have hinv : ∀ a a' : Fin 1 → VF M, a 0 - a' 0 ∈ ooSet → a 0 ∉ E →
      Agr S.hc (Setting.Fun.value S (Quotient.mk _ R : S.Fun 1) a) (Setting.Fun.value S (Quotient.mk _ R : S.Fun 1) a') := by
    intro a a' h ha
    show Agr S.hc ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 a).sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 a).sum)
      ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 a').sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 a').sum)
    exact (agr_sum_of_list _ a a' (fun X hX => hE X (List.mem_append_left _ hX) a a' h ha)).sub
      (agr_sum_of_list _ a a' (fun X hX => hE X (List.mem_append_right _ hX) a a' h ha))
  obtain ⟨f', f'', h1, h2, h3, h4⟩ := lemma_3_4_of_exc _ hf E hEd hEf hinv
  exact ⟨f', f'', E, hEd, hEf, h1, h2, h3, h4⟩

/-! ### Theorem 3.5 -/

/-- **`σ ∘ ρ` is surjective** (Lemma 3.4 and the section). -/
theorem rhoKCC_surjective (hC : CentresHyp S) : Function.Surjective (rhoKCC S) := by
  intro x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g', g'', E₀, hE₀d, hE₀f, hgg, hg', hg'', hvan⟩ := lemma_3_4_def g.1 g.2
  have hO : ∀ x x', x ∈ E₀ → x - x' ∈ ooSet → x' ∈ E₀ := fun x x' hx h => (finCosets_coset hE₀f h).mp hx
  obtain ⟨E, hEd, hEf, hED, hcent⟩ := hC E₀ hE₀f hE₀d
  refine ⟨⟨secE S E hEd hEf g', secE_mem E hEd hEf g' hg'⟩, ?_⟩
  rw [rhoKCC_apply]
  have hrho : rhoLin S ⟨secE S E hEd hEf g', secE_mem E hEd hEf g' hg'⟩ = ⟨g', hg'⟩ :=
    Subtype.ext (rho_secE E hEd hEf E₀ hED hO hcent g' hg' hvan)
  rw [hrho]
  refine (Ideal.Quotient.eq).mpr ?_
  show Inv S ooSet (g' - g.1)
  have e : g' - g.1 = -g'' := by rw [hgg]; abel
  rw [e]
  exact hg''.neg

/-- **The kernel of `σ ∘ ρ` is `fn¹(K)[Ω] + 𝒜`**, `𝒜 = ker ρ`. -/
theorem ker_rhoKCC (hC : CentresHyp S) (hMk : MinkowskiHyp S) :
    LinearMap.ker (rhoKCC S) = fn1 S ⊔ LinearMap.ker (rhoLin S) := by
  refine le_antisymm ?_ (sup_le fn1_le_ker kerRho_le_ker)
  intro p hp
  rw [LinearMap.mem_ker, rhoKCC_apply] at hp
  have hinvO : Inv S ooSet (rhoFun S p.1) := Ideal.Quotient.eq_zero_iff_mem.mp hp
  obtain ⟨hp1, Ep, hEpf, hEpd, hpE⟩ := p.2
  set D : Set (VF M) := {x | ∃ y ∈ Ep, x - y ∈ ooSet} with hDdef
  have hooDef : (rawMixedSpace (M := M) 1 0).Definable (S.C.base : Set M) (excCarrier ooSet) :=
    (Bounded.intObj S.hc (S.C.base : Set M)).carrier.definable
  have hDd := hMk Ep ooSet hEpd hooDef
  have hO : ∀ x x', x ∈ D → x - x' ∈ ooSet → x' ∈ D := by
    rintro x x' ⟨y, hy, hxy⟩ h
    exact ⟨y, hy, by have := sub_mem_ooSet hxy h; simpa using this⟩
  have hfin : FinCosets D := by
    obtain ⟨Fs, hFs⟩ := hEpf
    refine ⟨Fs, fun x => ⟨fun ⟨y, hy, hxy⟩ => ?_, fun ⟨c, hc, hxc⟩ => ?_⟩⟩
    · obtain ⟨c, hc, hyc⟩ := (hFs y).mp hy
      refine ⟨c, hc, ?_⟩
      have := sub_mem_ooSet hxy (neg_mem_ooSet (mmSet_subset_ooSet hyc))
      simpa using this
    · exact ⟨c, (hFs c).mpr ⟨c, hc, by rw [sub_self]; exact zero_mem_mmSet⟩, hxc⟩
  obtain ⟨E, hEd, hEf, hED, hcent⟩ := hC D hfin hDd
  have hvan : ∀ a : Fin 1 → VF M, a 0 ∉ D → Setting.Fun.value S (rhoFun S p.1) a = 0 := by
    intro a ha
    refine rhoFun_vanish p.1 Ep (fun t s h => ?_) a (fun y hy h => ha ⟨y, hy, h⟩)
    by_cases ht : t 0 ∈ Ep
    · exact hp1.1 t s (fun hs => h ⟨ht, hs⟩)
    · exact hpE t s ht
  set q : fnKOfin S := ⟨secE S E hEd hEf (rhoFun S p.1), secE_mem E hEd hEf _ (rhoFun_inv p.2.1.2.2)⟩ with hq
  have hq1 : q ∈ fn1 S := kConst_secE E hEd hEf _ hinvO
  have hq2 : rhoLin S q = rhoLin S p :=
    Subtype.ext (rho_secE E hEd hEf D hED hO hcent _ (rhoFun_inv p.2.1.2.2) hvan)
  have e : p = q + (p - q) := by abel
  rw [e]
  exact Submodule.add_mem_sup hq1 (by rw [LinearMap.mem_ker, map_sub, hq2, sub_self])

variable (S) in
/-- **Theorem 3.5** (bounded form), as an isomorphism of `KRC^⋄`-modules:
`fn(K)[Ω] / (fn¹(K)[Ω] + 𝒜) ≃ fn^b(Ω) / fn^b(VF/𝒪) = KCC^⋄`, induced by `σ ∘ ρ`, with `𝒜 = ker ρ`. -/
def theorem_3_5 (hC : CentresHyp S) (hMk : MinkowskiHyp S) :
    (fnKOfin S ⧸ (fn1 S ⊔ LinearMap.ker (rhoLin S))) ≃ₗ[KR S] KCC S :=
  (Submodule.quotEquivOfEq _ _ (ker_rhoKCC hC hMk).symm).trans
    (LinearMap.quotKerEquivOfSurjective (rhoKCC S) (rhoKCC_surjective hC))

theorem theorem_3_5_mk (hC : CentresHyp S) (hMk : MinkowskiHyp S) (p : fnKOfin S) :
    theorem_3_5 S hC hMk (Submodule.Quotient.mk p) = rhoKCC S p := rfl

end T35Section

end FourierSection3.Bdd
