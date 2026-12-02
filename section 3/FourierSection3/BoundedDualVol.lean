import FourierSection3.BoundedLebConv
import FourierSection2.BoundedBasePoints

/-!
# Section 3 over `KRC^⋄`: `𝐨_γ 𝐜_{-γ} = 1` for every named radius

For radii `|g|`, `|h|` (`g, h ∈ VF`, not necessarily points of the base, with `v(g)`, `v(g⁻¹)`, `v(h)`, `v(h⁻¹)`
named over the base) with `|g| |h| > 1`, on `VF²` with points `(x, y)`:

* `T = {|x| < |g|, |y| < |h|, |xy| < 1}`, `H = {|x| < |g|, |y| < |h|, |xy - 1| < 1}` (plain bounded objects,
  `tObj`, `hObj`), and `A = 𝔠(0, v(h⁻¹)) × 𝔬(0, v(h))` (`aFun`, a product).
* For each `x` the slice of `H` is the slice of `𝟙_T - 𝟙_A` translated by `x⁻¹` (`hFun_slice`), so by translation
  invariance and Fubini `[H] = [T] - 𝐜_{v(h⁻¹)} 𝐨_{v(h)}` (`integral_hFun`).
* `T` and `H` are symmetric under exchanging `(x, g)` and `(y, h)`, so `𝐜_{v(h⁻¹)} 𝐨_{v(h)} = 𝐜_{v(g⁻¹)} 𝐨_{v(g)}`
  (`dual_pair`). With `h = e⁻¹` for a point `e` of the base with `v(e) > v(g)` (`Setting.exists_point_above`)
  and `𝐨_{v(e⁻¹)} 𝐜_{v(e)} = 1` (`oD_mul_cD_inv`): **`𝐨_γ 𝐜_{-γ} = 1` for every `γ` with `γ, -γ` named over the
  base** (`oD_mul_cD_named`).

This is the paper's corollary on dual volumes, with its change of variables `(x, y) ↦ (x, y + x⁻¹)` replaced by
a translation in each slice (as in the old chain's `BallProduct`).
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

section DualVol

/-! ### Definability by preimages -/

/-- The codes of `{p | F p ∈ X}` are definable when `F` is given on codes by a definable map. -/
theorem codes_preimage_definable {B : Set M} {n : ℕ} (f : (Fin n → M) → (Fin 1 → M))
    (F : (Fin n → VF M) → (Fin 1 → VF M)) (hf : B.DefinableMap LRV f)
    (hF : ∀ p, f (vfValues p) = vfValues (F p)) {X : Set (Fin 1 → VF M)}
    (hX : B.Definable LRV (vfValues '' X)) : B.Definable LRV (vfValues '' {p | F p ∈ X}) := by
  have h := (hX.preimage_map hf).inter (SpecialTransformations.Section8.vfRawUniverse_definable B n)
  convert h using 1
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, fun i => (p i).property⟩
    show f (vfValues p) ∈ vfValues '' X
    rw [hF]
    exact ⟨F p, hp, rfl⟩
  · rintro ⟨hz, hvf⟩
    refine ⟨fun i => ⟨z i, hvf i⟩, ?_, rfl⟩
    have e : f z = vfValues (F (fun i => ⟨z i, hvf i⟩)) := hF (fun i => ⟨z i, hvf i⟩)
    have hz' : f z ∈ vfValues '' X := hz
    rw [e] at hz'
    obtain ⟨q, hq, hqe⟩ := hz'
    show F _ ∈ X
    rwa [← vfValues_injective hqe]

abbrev j0 : Fin (1 + 1) := Fin.castAdd 1 0
abbrev j1 : Fin (1 + 1) := Fin.natAdd 1 0

theorem coordMap_definable (B : Set M) (i : Fin (1 + 1)) :
    B.DefinableMap LRV (fun z : Fin (1 + 1) → M => fun _ : Fin 1 => z i) := fun _ => Set.DefinableFun.proj LRV

theorem mulMap_definable (B : Set M) :
    B.DefinableMap LRV (fun z : Fin (1 + 1) → M => fun _ : Fin 1 =>
      Structure.funMap (L := LRV) Fn.vfMul ![z j0, z j1]) := by
  intro _
  refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfMul)).comp
    (show B.DefinableMap LRV (fun z : Fin (1 + 1) → M => ![z j0, z j1]) from ?_)
  intro j
  fin_cases j
  · exact Set.DefinableFun.proj LRV
  · exact Set.DefinableFun.proj LRV

theorem mulSubOneMap_definable (B : Set M) (hone : (1 : VF M).val ∈ B) :
    B.DefinableMap LRV (fun z : Fin (1 + 1) → M => fun _ : Fin 1 =>
      Structure.funMap (L := LRV) Fn.vfAdd ![Structure.funMap (L := LRV) Fn.vfMul ![z j0, z j1],
        Structure.funMap (L := LRV) Fn.vfNeg ![(1 : VF M).val] ]) := by
  intro _
  refine (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfAdd)).comp
    (show B.DefinableMap LRV (fun z : Fin (1 + 1) → M => ![Structure.funMap (L := LRV) Fn.vfMul ![z j0, z j1],
      Structure.funMap (L := LRV) Fn.vfNeg ![(1 : VF M).val] ]) from ?_)
  intro j
  fin_cases j
  · exact mulMap_definable B 0
  · exact (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfNeg)).comp
      (show B.DefinableMap LRV (fun _ : Fin (1 + 1) → M => ![(1 : VF M).val]) from fun k => by
        fin_cases k
        exact LRV.definableFun_const _ hone)

/-- Transitivity, when the middle parameters are in the term closure of the first ones. -/
theorem agr_trans_cl {hc : CanonicalStructure.IsCanonical (M := M)} {A B C : Set M}
    {x : Bounded.KRCD hc G A} {y : Bounded.KRCD hc G B} {z : Bounded.KRCD hc G C}
    (h₁ : Agr hc x y) (h₂ : Agr hc y z) (hB : B ⊆ cl A) : Agr hc x z :=
  h₁.trans h₂ (fun b hb => (definable_of_closure (hB hb)).mono Set.subset_union_left)

/-! ### Membership in discs, in terms of the valuation -/

theorem v_lt_iff_disc {g : VF M} (hg : g ≠ 0) (x : VF M) :
    Valued.v x < Valued.v g ↔ (fun _ : Fin 1 => x) ∈ Bounded.openDiscSet (finiteValue g hg) := by
  show _ ↔ vfValue g < vfValue x
  rw [vlt_iff]

theorem v_lt_one_iff_disc (x : VF M) :
    Valued.v x < 1 ↔ (fun _ : Fin 1 => x) ∈ Bounded.openDiscSet (1 : Gamma M) := by
  show _ ↔ (1 : Gamma M).val < vfValue x
  rw [← vfValue_one', vlt_iff, map_one]

theorem v_le_iff_cdisc {g : VF M} (hg : g ≠ 0) (x : VF M) :
    Valued.v x ≤ Valued.v g ↔ (1 : Fin 1 → VF M) ∈ ({a | True} : Set (Fin 1 → VF M)) ∧
      (fun _ : Fin 1 => x) ∈ Bounded.closedDiscSet (finiteValue g hg) := by
  show _ ↔ True ∧ vfValue g ≤ vfValue x
  rw [vle_iff, true_and]

theorem gammaNamed_max {B : Set M} {a b : Gamma M} (ha : Bounded.GammaNamed B a) (hb : Bounded.GammaNamed B b) :
    Bounded.GammaNamed B (max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

/-! ### The sets `T` and `H` -/

variable (g h : VF M)

/-- `T = {|x| < |g|, |y| < |h|, |xy| < 1}`. -/
def Tset : Set (Fin (1 + 1) → VF M) :=
  {p | Valued.v (p j0) < Valued.v g ∧ Valued.v (p j1) < Valued.v h ∧ Valued.v (p j0 * p j1) < 1}

/-- `H = {|x| < |g|, |y| < |h|, |xy - 1| < 1}`. -/
def Hset : Set (Fin (1 + 1) → VF M) :=
  {p | Valued.v (p j0) < Valued.v g ∧ Valued.v (p j1) < Valued.v h ∧ Valued.v (p j0 * p j1 - 1) < 1}

variable {g h}

theorem tset_definable {B : Set M} (hg : g ≠ 0) (hh : h ≠ 0) (Ng : Bounded.GammaNamed B (finiteValue g hg))
    (Nh : Bounded.GammaNamed B (finiteValue h hh)) (N1 : Bounded.GammaNamed B (1 : Gamma M)) :
    B.Definable LRV (vfValues '' Tset g h) := by
  have e : Tset g h = {p | (fun _ : Fin 1 => p j0) ∈ Bounded.openDiscSet (finiteValue g hg)} ∩
      {p | (fun _ : Fin 1 => p j1) ∈ Bounded.openDiscSet (finiteValue h hh)} ∩
      {p | (fun _ : Fin 1 => p j0 * p j1) ∈ Bounded.openDiscSet (1 : Gamma M)} := by
    ext p
    simp only [Tset, Set.mem_inter_iff, Set.mem_setOf_eq, ← v_lt_iff_disc, ← v_lt_one_iff_disc, and_assoc]
  rw [e, Set.image_inter vfValues_injective, Set.image_inter vfValues_injective]
  exact ((codes_preimage_definable _ _ (coordMap_definable B j0) (fun p => rfl)
    (Bounded.openDiscSet_definable Ng)).inter (codes_preimage_definable _ _ (coordMap_definable B j1)
    (fun p => rfl) (Bounded.openDiscSet_definable Nh))).inter
    (codes_preimage_definable _ (fun p => fun _ => p j0 * p j1) (mulMap_definable B) (fun p => rfl)
      (Bounded.openDiscSet_definable N1))

theorem hset_definable {B : Set M} (hone : (1 : VF M).val ∈ B) (hg : g ≠ 0) (hh : h ≠ 0)
    (Ng : Bounded.GammaNamed B (finiteValue g hg)) (Nh : Bounded.GammaNamed B (finiteValue h hh))
    (N1 : Bounded.GammaNamed B (1 : Gamma M)) :
    B.Definable LRV (vfValues '' Hset g h) := by
  have e : Hset g h = {p | (fun _ : Fin 1 => p j0) ∈ Bounded.openDiscSet (finiteValue g hg)} ∩
      {p | (fun _ : Fin 1 => p j1) ∈ Bounded.openDiscSet (finiteValue h hh)} ∩
      {p | (fun _ : Fin 1 => p j0 * p j1 - 1) ∈ Bounded.openDiscSet (1 : Gamma M)} := by
    ext p
    simp only [Hset, Set.mem_inter_iff, Set.mem_setOf_eq, ← v_lt_iff_disc, ← v_lt_one_iff_disc, and_assoc]
  rw [e, Set.image_inter vfValues_injective, Set.image_inter vfValues_injective]
  exact ((codes_preimage_definable _ _ (coordMap_definable B j0) (fun p => rfl)
    (Bounded.openDiscSet_definable Ng)).inter (codes_preimage_definable _ _ (coordMap_definable B j1)
    (fun p => rfl) (Bounded.openDiscSet_definable Nh))).inter
    (codes_preimage_definable _ (fun p => fun _ => p j0 * p j1 - 1) (mulSubOneMap_definable B hone)
      (fun p => rfl) (Bounded.openDiscSet_definable N1))

/-! ### Invariance -/

theorem v_mul_lt_one_of {x y c : VF M} (hc : c ≠ 0) (hx : Valued.v x < Valued.v c)
    (hy : Valued.v y < (Valued.v c)⁻¹) : Valued.v (x * y) < 1 := by
  rw [map_mul]
  calc Valued.v x * Valued.v y ≤ Valued.v c * Valued.v y := mul_le_mul_of_nonneg_right hx.le zero_le
    _ < Valued.v c * (Valued.v c)⁻¹ := mul_lt_mul_of_pos_left hy (v_pos hc)
    _ = 1 := mul_inv_cancel₀ (ne_of_gt (v_pos hc))

theorem v_lt_of_le_radius {w : VF M} (hw : w ≠ 0) {α : Gamma M} (hα : finiteValue w hw ≤ α) {x : VF M}
    (hx : α.val < vfValue x) : Valued.v x < Valued.v w :=
  (vlt_iff w x).mp (lt_of_le_of_lt (show (finiteValue w hw).val ≤ α.val from hα) hx)

/-- The radius of invariance of `T` and `H`. -/
def radTH (hg : g ≠ 0) (hh : h ≠ 0) : Gamma M :=
  max (max (finiteValue g hg) (finiteValue h hh)) (max (finiteValue g⁻¹ (inv_ne_zero hg)) (finiteValue h⁻¹ (inv_ne_zero hh)))

theorem congr_bounds (hg : g ≠ 0) (hh : h ≠ 0) {a b : Fin (1 + 1) → VF M}
    (hab : Congruent (fun _ => radTH hg hh) a b) (i : Fin (1 + 1)) :
    Valued.v (a i - b i) < Valued.v g ∧ Valued.v (a i - b i) < Valued.v h ∧
      Valued.v (a i - b i) < (Valued.v g)⁻¹ ∧ Valued.v (a i - b i) < (Valued.v h)⁻¹ := by
  have h0 := hab i
  refine ⟨v_lt_of_le_radius hg (le_trans (le_max_left _ _) (le_max_left _ _)) h0,
    v_lt_of_le_radius hh (le_trans (le_max_right _ _) (le_max_left _ _)) h0, ?_, ?_⟩
  · rw [← map_inv₀]; exact v_lt_of_le_radius (inv_ne_zero hg) (le_trans (le_max_left _ _) (le_max_right _ _)) h0
  · rw [← map_inv₀]; exact v_lt_of_le_radius (inv_ne_zero hh) (le_trans (le_max_right _ _) (le_max_right _ _)) h0

/-- The perturbation of `xy`: `b₀ b₁ = a₀ a₁ - (a₀ (a₁ - b₁) + (a₀ - b₀) b₁)`, both terms of value `< 1`. -/
theorem prod_perturb (hg : g ≠ 0) (hh : h ≠ 0) {a b : Fin (1 + 1) → VF M}
    (hab : Congruent (fun _ => radTH hg hh) a b) (ha0 : Valued.v (a j0) < Valued.v g)
    (hb1 : Valued.v (b j1) < Valued.v h) :
    Valued.v (a j0 * (a j1 - b j1) + (a j0 - b j0) * b j1) < 1 := by
  refine Valuation.map_add_lt _ ?_ ?_
  · exact v_mul_lt_one_of hg ha0 (congr_bounds hg hh hab j1).2.2.1
  · rw [mul_comm]; exact v_mul_lt_one_of hh hb1 (congr_bounds hg hh hab j0).2.2.2

theorem coord_perturb {c x y : VF M} (hx : Valued.v x < Valued.v c) (hxy : Valued.v (x - y) < Valued.v c) :
    Valued.v y < Valued.v c := by
  have e : y = x - (x - y) := by ring
  rw [e]
  exact Valuation.map_sub_lt _ hx hxy

theorem tset_key (hg : g ≠ 0) (hh : h ≠ 0) (a b : Fin (1 + 1) → VF M)
    (hab : Congruent (fun _ => radTH hg hh) a b) (ha : a ∈ Tset g h) : b ∈ Tset g h := by
  obtain ⟨ha0, ha1, ha01⟩ := ha
  have hb0 := coord_perturb ha0 (congr_bounds hg hh hab j0).1
  have hb1 := coord_perturb ha1 (congr_bounds hg hh hab j1).2.1
  refine ⟨hb0, hb1, ?_⟩
  have e : b j0 * b j1 = a j0 * a j1 - (a j0 * (a j1 - b j1) + (a j0 - b j0) * b j1) := by ring
  rw [e]
  exact Valuation.map_sub_lt _ ha01 (prod_perturb hg hh hab ha0 hb1)

theorem hset_key (hg : g ≠ 0) (hh : h ≠ 0) (a b : Fin (1 + 1) → VF M)
    (hab : Congruent (fun _ => radTH hg hh) a b) (ha : a ∈ Hset g h) : b ∈ Hset g h := by
  obtain ⟨ha0, ha1, ha01⟩ := ha
  have hb0 := coord_perturb ha0 (congr_bounds hg hh hab j0).1
  have hb1 := coord_perturb ha1 (congr_bounds hg hh hab j1).2.1
  refine ⟨hb0, hb1, ?_⟩
  have e : b j0 * b j1 - 1 = (a j0 * a j1 - 1) - (a j0 * (a j1 - b j1) + (a j0 - b j0) * b j1) := by ring
  rw [e]
  exact Valuation.map_sub_lt _ ha01 (prod_perturb hg hh hab ha0 hb1)

/-- A lower bound for the coordinates of a point with `|x| < |g|`, `|y| < |h|`. -/
theorem exists_lower_bound (hg : g ≠ 0) (hh : h ≠ 0) :
    ∃ γ : Gamma M, ∀ p : Fin (1 + 1) → VF M, Valued.v (p j0) < Valued.v g → Valued.v (p j1) < Valued.v h →
      ∀ i, γ.val ≤ vfValue (p i) := by
  have k : ∀ (c x : VF M) (hc : c ≠ 0) (γ : Gamma M), γ ≤ finiteValue c hc → Valued.v x < Valued.v c →
      γ.val ≤ vfValue x := fun c x hc γ hγ hx =>
    le_trans (show γ.val ≤ (finiteValue c hc).val from hγ) ((vlt_iff c x).mpr hx).le
  refine ⟨min (finiteValue g hg) (finiteValue h hh), fun p h0 h1 i => ?_⟩
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [Subsingleton.elim l 0]; exact k g _ hg _ (min_le_left _ _) h0
  · rw [Subsingleton.elim l 0]; exact k h _ hh _ (min_le_right _ _) h1

variable (S : Setting M)

theorem tProper (hg : g ≠ 0) (hh : h ≠ 0) (Ng : Bounded.GammaNamed (S.C.base : Set M) (finiteValue g hg))
    (Nh : Bounded.GammaNamed (S.C.base : Set M) (finiteValue h hh))
    (Ngi : Bounded.GammaNamed (S.C.base : Set M) (finiteValue g⁻¹ (inv_ne_zero hg)))
    (Nhi : Bounded.GammaNamed (S.C.base : Set M) (finiteValue h⁻¹ (inv_ne_zero hh))) :
    ProperInvariant (S.C.base : Set M) {q : Mixed M (1 + 1) 0 | q.1 ∈ Tset g h} := by
  obtain ⟨γ, hγ⟩ := exists_lower_bound hg hh
  refine ⟨Bounded.mixed_vf_definable (tset_definable hg hh Ng Nh (Bounded.gammaNamed_one S.hc _)),
    ⟨γ, fun q hq i => hγ q.1 hq.1 hq.2.1 i⟩, ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨fun _ => radTH hg hh, fun _ => (gammaNamed_max (gammaNamed_max Ng Nh) (gammaNamed_max Ngi Nhi)).mono
      Set.subset_union_left, fun a b hab => ⟨tset_key hg hh a b hab, tset_key hg hh b a hab.symm⟩⟩⟩

theorem hProper (hg : g ≠ 0) (hh : h ≠ 0) (Ng : Bounded.GammaNamed (S.C.base : Set M) (finiteValue g hg))
    (Nh : Bounded.GammaNamed (S.C.base : Set M) (finiteValue h hh))
    (Ngi : Bounded.GammaNamed (S.C.base : Set M) (finiteValue g⁻¹ (inv_ne_zero hg)))
    (Nhi : Bounded.GammaNamed (S.C.base : Set M) (finiteValue h⁻¹ (inv_ne_zero hh))) :
    ProperInvariant (S.C.base : Set M) {q : Mixed M (1 + 1) 0 | q.1 ∈ Hset g h} := by
  obtain ⟨γ, hγ⟩ := exists_lower_bound hg hh
  refine ⟨Bounded.mixed_vf_definable (hset_definable S.one_mem_base hg hh Ng Nh (Bounded.gammaNamed_one S.hc _)),
    ⟨γ, fun q hq i => hγ q.1 hq.1 hq.2.1 i⟩, ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨fun _ => radTH hg hh, fun _ => (gammaNamed_max (gammaNamed_max Ng Nh) (gammaNamed_max Ngi Nhi)).mono
      Set.subset_union_left, fun a b hab => ⟨hset_key hg hh a b hab, hset_key hg hh b a hab.symm⟩⟩⟩

/-! ### The four regions of a slice -/

section Regions

variable {g h : VF M} (hgh : 1 < Valued.v g * Valued.v h)
variable (x0 y0 : VF M)

include hgh in
theorem v_inv_lt_of_mul (hh : h ≠ 0) : (Valued.v h)⁻¹ < Valued.v g := by
  have hpos := v_pos hh
  rw [inv_lt_iff_one_lt_mul₀' hpos]; rwa [mul_comm]

theorem prod_eq_one_of {x0 y0 : VF M} (hP : Valued.v (x0 * y0 - 1) < 1) : Valued.v x0 * Valued.v y0 = 1 := by
  rw [← map_mul]
  have := Valuation.map_eq_of_sub_lt Valued.v (show Valued.v (x0 * y0 - 1) < Valued.v (1 : VF M) by rwa [map_one])
  rwa [map_one] at this

theorem ne_zero_of_prod {x0 y0 : VF M} (hP : Valued.v (x0 * y0 - 1) < 1) : x0 ≠ 0 := by
  rintro rfl
  have := prod_eq_one_of hP
  rw [map_zero, zero_mul] at this
  exact zero_ne_one this

/-- In `H`, `|x| > |h|⁻¹`. -/
theorem inv_lt_of_H (hh : h ≠ 0) {x0 y0 : VF M} (hy : Valued.v y0 < Valued.v h) (hP : Valued.v (x0 * y0 - 1) < 1) :
    (Valued.v h)⁻¹ < Valued.v x0 := by
  have h1 := prod_eq_one_of hP
  have hx0 := ne_zero_of_prod hP
  have hpos := v_pos hh
  rw [inv_lt_iff_one_lt_mul₀' hpos, mul_comm]
  calc (1 : ModelValueGroup M) = Valued.v x0 * Valued.v y0 := h1.symm
    _ < Valued.v x0 * Valued.v h := mul_lt_mul_of_pos_left hy (v_pos hx0)

theorem region_L1 (hh : h ≠ 0)
    (hP : Valued.v x0 < Valued.v g ∧ Valued.v y0 < Valued.v h ∧ Valued.v (x0 * y0 - 1) < 1) :
    (Valued.v x0 < Valued.v g ∧ Valued.v (y0 - x0⁻¹) < Valued.v h ∧ Valued.v (x0 * (y0 - x0⁻¹)) < 1) ∧
      ¬ Valued.v x0 ≤ (Valued.v h)⁻¹ := by
  obtain ⟨hx, hy, hxy⟩ := hP
  have hx0 := ne_zero_of_prod hxy
  have h1 := prod_eq_one_of hxy
  have e : x0 * (y0 - x0⁻¹) = x0 * y0 - 1 := by field_simp
  refine ⟨⟨hx, ?_, by rw [e]; exact hxy⟩, not_le.mpr (inv_lt_of_H hh hy hxy)⟩
  have e2 : y0 - x0⁻¹ = x0⁻¹ * (x0 * y0 - 1) := by field_simp
  rw [e2, map_mul, map_inv₀]
  have hvy : Valued.v y0 = (Valued.v x0)⁻¹ := eq_inv_of_mul_eq_one_right h1
  calc (Valued.v x0)⁻¹ * Valued.v (x0 * y0 - 1) < (Valued.v x0)⁻¹ * 1 :=
        mul_lt_mul_of_pos_left hxy (inv_pos.mpr (v_pos hx0))
    _ = Valued.v y0 := by rw [mul_one, hvy]
    _ < Valued.v h := hy

theorem region_L2 (hh : h ≠ 0) (hQ : Valued.v x0 < Valued.v g ∧ Valued.v (y0 - x0⁻¹) < Valued.v h ∧
      Valued.v (x0 * (y0 - x0⁻¹)) < 1) (hR : ¬ Valued.v x0 ≤ (Valued.v h)⁻¹) :
    Valued.v x0 < Valued.v g ∧ Valued.v y0 < Valued.v h ∧ Valued.v (x0 * y0 - 1) < 1 := by
  obtain ⟨hx, hu, hxu⟩ := hQ
  have hlt : (Valued.v h)⁻¹ < Valued.v x0 := not_le.mp hR
  have hx0 : x0 ≠ 0 := by
    rintro rfl; rw [map_zero] at hlt; exact (not_lt.mpr zero_le) hlt
  have e : x0 * (y0 - x0⁻¹) = x0 * y0 - 1 := by field_simp
  refine ⟨hx, ?_, by rw [← e]; exact hxu⟩
  have hinv : Valued.v x0⁻¹ < Valued.v h := by
    rw [map_inv₀]
    exact (inv_lt_comm₀ (v_pos hx0) (v_pos hh)).mpr hlt
  have e2 : y0 = (y0 - x0⁻¹) + x0⁻¹ := by ring
  rw [e2]
  exact Valuation.map_add_lt _ hu hinv

include hgh in
theorem region_L3 (hh : h ≠ 0) (hR : Valued.v x0 ≤ (Valued.v h)⁻¹) (u : VF M) :
    (Valued.v x0 < Valued.v g ∧ Valued.v u < Valued.v h ∧ Valued.v (x0 * u) < 1) ↔ Valued.v u < Valued.v h := by
  refine ⟨fun h' => h'.2.1, fun hu => ⟨lt_of_le_of_lt hR (v_inv_lt_of_mul hgh hh), hu, ?_⟩⟩
  rw [map_mul]
  calc Valued.v x0 * Valued.v u ≤ (Valued.v h)⁻¹ * Valued.v u := mul_le_mul_of_nonneg_right hR zero_le
    _ < (Valued.v h)⁻¹ * Valued.v h := mul_lt_mul_of_pos_left hu (inv_pos.mpr (v_pos hh))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt (v_pos hh))

theorem region_L4 (hh : h ≠ 0) (hR : Valued.v x0 ≤ (Valued.v h)⁻¹) :
    ¬ (Valued.v x0 < Valued.v g ∧ Valued.v y0 < Valued.v h ∧ Valued.v (x0 * y0 - 1) < 1) :=
  fun ⟨_, hy, hxy⟩ => not_le.mpr (inv_lt_of_H hh hy hxy) hR

end Regions

/-! ### The functions -/

/-- The data of the dual-volume identity: radii `|g|`, `|h|` with `|g| |h| > 1`, all four values named. -/
structure DualData (S : Setting M) where
  g : VF M
  h : VF M
  hg : g ≠ 0
  hh : h ≠ 0
  Ng : Bounded.GammaNamed (S.C.base : Set M) (finiteValue g hg)
  Nh : Bounded.GammaNamed (S.C.base : Set M) (finiteValue h hh)
  Ngi : Bounded.GammaNamed (S.C.base : Set M) (finiteValue g⁻¹ (inv_ne_zero hg))
  Nhi : Bounded.GammaNamed (S.C.base : Set M) (finiteValue h⁻¹ (inv_ne_zero hh))
  big : 1 < Valued.v g * Valued.v h

variable {S : Setting M}

/-- Exchanging the roles of `g` and `h`. -/
def DualData.swap (D : DualData S) : DualData S :=
  ⟨D.h, D.g, D.hh, D.hg, D.Nh, D.Ng, D.Nhi, D.Ngi, by rw [mul_comm]; exact D.big⟩

def tObj (D : DualData S) : VFObject (M := M) (S.C.base : Set M) (1 + 1) :=
  plainObj S.hc ⟨{q : Mixed M (1 + 1) 0 | q.1 ∈ Tset D.g D.h},
    Bounded.mixed_vf_definable (tset_definable D.hg D.hh D.Ng D.Nh (Bounded.gammaNamed_one S.hc _))⟩
    (tProper S D.hg D.hh D.Ng D.Nh D.Ngi D.Nhi)

def hObj (D : DualData S) : VFObject (M := M) (S.C.base : Set M) (1 + 1) :=
  plainObj S.hc ⟨{q : Mixed M (1 + 1) 0 | q.1 ∈ Hset D.g D.h},
    Bounded.mixed_vf_definable (hset_definable S.one_mem_base D.hg D.hh D.Ng D.Nh (Bounded.gammaNamed_one S.hc _))⟩
    (hProper S D.hg D.hh D.Ng D.Nh D.Ngi D.Nhi)

/-- `𝟙_T`. -/
def tFun (D : DualData S) : S.Fun (1 + 1) := indFun S (tObj D)

/-- `𝟙_H`. -/
def hFun (D : DualData S) : S.Fun (1 + 1) := indFun S (hObj D)

/-- `𝟙_A`, `A = 𝔠(0, v(h⁻¹)) × 𝔬(0, v(h))`. -/
def aFun (D : DualData S) : S.Fun (1 + 1) :=
  prodFun S (indFun S (Bounded.closedDiscObject S.hc D.Nhi)) (indFun S (Bounded.openDiscObject S.hc D.Nh))

theorem tFun_value (D : DualData S) (p : Fin (1 + 1) → VF M) :
    Setting.Fun.value S (tFun D) p = if p ∈ Tset D.g D.h then 1 else 0 := by
  split_ifs with hp
  · exact indFun_value_mem _ (plainObj_isPlain S.hc _ _) p ⟨Fin.elim0, hp⟩
  · exact indFun_value_not_mem _ p (fun ⟨_, h'⟩ => hp h')

theorem hFun_value (D : DualData S) (p : Fin (1 + 1) → VF M) :
    Setting.Fun.value S (hFun D) p = if p ∈ Hset D.g D.h then 1 else 0 := by
  split_ifs with hp
  · exact indFun_value_mem _ (plainObj_isPlain S.hc _ _) p ⟨Fin.elim0, hp⟩
  · exact indFun_value_not_mem _ p (fun ⟨_, h'⟩ => hp h')

theorem mem_tset_append (g h : VF M) (a b : Fin 1 → VF M) :
    Fin.append a b ∈ Tset g h ↔ Valued.v (a 0) < Valued.v g ∧ Valued.v (b 0) < Valued.v h ∧
      Valued.v (a 0 * b 0) < 1 := by
  simp only [Tset, Set.mem_setOf_eq, j0, j1, Fin.append_left, Fin.append_right]

theorem mem_hset_append (g h : VF M) (a b : Fin 1 → VF M) :
    Fin.append a b ∈ Hset g h ↔ Valued.v (a 0) < Valued.v g ∧ Valued.v (b 0) < Valued.v h ∧
      Valued.v (a 0 * b 0 - 1) < 1 := by
  simp only [Hset, Set.mem_setOf_eq, j0, j1, Fin.append_left, Fin.append_right]

theorem aFun_value (D : DualData S) (a b : Fin 1 → VF M) :
    Setting.Fun.value S (aFun D) (Fin.append a b) =
      if Valued.v (a 0) ≤ (Valued.v D.h)⁻¹ ∧ Valued.v (b 0) < Valued.v D.h then 1 else 0 := by
  rw [aFun, prodFun_value, closedDisc_value, openDisc_value]
  have e1 : (finiteValue D.h⁻¹ (inv_ne_zero D.hh)).val ≤ vfValue (a 0) ↔ Valued.v (a 0) ≤ (Valued.v D.h)⁻¹ := by
    rw [finiteValue_val, vle_iff, map_inv₀]
  have e2 : (finiteValue D.h D.hh).val < vfValue (b 0) ↔ Valued.v (b 0) < Valued.v D.h := by
    rw [finiteValue_val, vlt_iff]
  by_cases h1 : Valued.v (a 0) ≤ (Valued.v D.h)⁻¹ <;> by_cases h2 : Valued.v (b 0) < Valued.v D.h <;>
    simp only [e1, e2, h1, h2, if_true, if_false, map_one, map_zero, mul_one, mul_zero, zero_mul, and_self,
      and_false, false_and]

/-- **The pointwise identity**: `𝟙_H(x, y) = (𝟙_T - 𝟙_A)(x, y - x⁻¹)`. -/
theorem key_value (D : DualData S) (x y : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (hFun D) (Fin.append x y))
      (Setting.Fun.value S (tFun D - aFun D) (Fin.append x (y - fun _ => (x 0)⁻¹))) := by
  rw [show tFun D - aFun D = tFun D + -aFun D from sub_eq_add_neg _ _, Setting.Fun.value_add,
    Setting.Fun.value_neg, hFun_value, tFun_value, aFun_value,
    mem_hset_append, mem_tset_append]
  have hu : (y - (fun _ : Fin 1 => (x 0)⁻¹)) 0 = y 0 - (x 0)⁻¹ := rfl
  rw [hu]
  by_cases hR : Valued.v (x 0) ≤ (Valued.v D.h)⁻¹
  · rw [if_neg (region_L4 (x 0) (y 0) D.hh hR)]
    have hQ := region_L3 D.big (x 0) D.hh hR (y 0 - (x 0)⁻¹)
    by_cases hR' : Valued.v (y 0 - (x 0)⁻¹) < Valued.v D.h
    · rw [if_pos (hQ.mpr hR'), if_pos ⟨hR, hR'⟩, add_neg_cancel]; exact Agr.zero
    · rw [if_neg (fun h' => hR' (hQ.mp h')), if_neg (fun h' => hR' h'.2), neg_zero, add_zero]; exact Agr.zero
  · rw [if_neg (show ¬ (Valued.v (x 0) ≤ (Valued.v D.h)⁻¹ ∧ Valued.v (y 0 - (x 0)⁻¹) < Valued.v D.h) from
      fun h' => hR h'.1), neg_zero, add_zero]
    by_cases hP : Valued.v (x 0) < Valued.v D.g ∧ Valued.v (y 0) < Valued.v D.h ∧ Valued.v (x 0 * y 0 - 1) < 1
    · rw [if_pos hP, if_pos (region_L1 (x 0) (y 0) D.hh hP).1]; exact Agr.one
    · rw [if_neg hP, if_neg (fun hQ => hP (region_L2 (x 0) (y 0) D.hh hQ hR))]; exact Agr.zero

/-- **The slice of `H` at `x` is the slice of `𝟙_T - 𝟙_A` translated by `x⁻¹`.** -/
theorem hFun_slice (D : DualData S) (x : Fin 1 → VF M) :
    Setting.Fun.slice (n := 1) (m := 1) S.reduce x (hFun D : S.Fun (1 + 1)) =
      Setting.Fun.translate (ext0 S x) (fun _ => (x 0)⁻¹)
        (fun _ => (ext0 S x).inv_mem_base (coord_mem_ext0 x 0))
        (Setting.Fun.slice (n := 1) (m := 1) S.reduce x (tFun D - aFun D : S.Fun (1 + 1))) := by
  refine slice_eq_of_agr (S := S) (n := 1) (m := 1) (hFun D) x _ (fun y => ?_)
  set T' := ext0 S x with hT'
  set c : Fin 1 → VF M := fun _ => (x 0)⁻¹ with hc
  set C := Bounded.adjoinPt (T'.C.base : Set M) y with hC
  have hBY : (T'.C.base : Set M) ⊆ cl C := fun b hb => subset_cl C (Or.inl hb)
  have hy : (y 0).val ∈ cl C := subset_cl C (coord_mem_adjoinPt y 0)
  have hcC : ((x 0)⁻¹).val ∈ cl C := hBY (T'.inv_mem_base (coord_mem_ext0 x 0))
  have hu : ∀ i, ((y - c) i).val ∈ cl C := fun i => by
    rw [Subsingleton.elim i 0]; exact vf_sub_mem_closure' hy hcC
  have e1 : Agr S.hc (Setting.Fun.value T' (Setting.Fun.translate T' c
      (fun _ => T'.inv_mem_base (coord_mem_ext0 x 0))
      (Setting.Fun.slice (n := 1) (m := 1) S.reduce x (tFun D - aFun D : S.Fun (1 + 1)))) y)
      (Setting.Fun.value T' (Setting.Fun.slice (n := 1) (m := 1) S.reduce x (tFun D - aFun D : S.Fun (1 + 1))) (y - c)) :=
    Setting.Fun.translate_value (S := T') c _ _ y
  have e2 := slice_agr (n := 1) (m := 1) (tFun D - aFun D) x (y - c)
  have hB1 : Bounded.adjoinPt (T'.C.base : Set M) (y - c) ⊆ cl C := adjoinPt_sub_cl hBY _ hu
  have hB2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append x (y - c)) ⊆ cl C :=
    adjoinPt_sub_cl ((base_subset_ext0 S x).trans hBY) _
      (append_closure (fun i => hBY (coord_mem_ext0 x i)) hu)
  exact (agr_trans_cl (agr_trans_cl e1 e2 hB1) (key_value D x y).symm hB2).symm

/-- **`[H] = [T] - 𝐜_{v(h⁻¹)} 𝐨_{v(h)}`.** -/
theorem integral_hFun (D : DualData S) :
    Setting.Fun.integral S (hFun D) = Setting.Fun.integral S (tFun D) -
      Bounded.toKRC S.hc G _ (Bounded.cD S.hc G D.Nhi) * Bounded.toKRC S.hc G _ (Bounded.oD S.hc G D.Nh) := by
  have hp : Setting.Fun.pint S (n := 1) (m := 1) (hFun D) = Setting.Fun.pint S (n := 1) (m := 1) (tFun D - aFun D) :=
    pint_eq_of_slices _ _ (fun x => by rw [hFun_slice, Setting.Fun.integral_translate])
  calc Setting.Fun.integral S (hFun D)
      = Setting.Fun.integral S (Setting.Fun.pint S (n := 1) (m := 1) (hFun D)) := (Setting.Fun.integral_pint _).symm
    _ = Setting.Fun.integral S (tFun D - aFun D) := by rw [hp, Setting.Fun.integral_pint]
    _ = Setting.Fun.integral S (tFun D) - Setting.Fun.integral S (aFun D) := by
      rw [sub_eq_add_neg, Setting.Fun.integral_add, Setting.Fun.integral_neg, ← sub_eq_add_neg]
    _ = _ := by rw [aFun, prodFun_integral, indFun_integral, indFun_integral]; rfl

/-! ### The exchange of the coordinates -/

/-- The exchange of the two coordinates of `VF²`. -/
abbrev swapDV : Equiv.Perm (Fin (1 + 1)) := Equiv.swap j0 j1

theorem pt2_swapDV (u y : Fin 1 → VF M) : pt2 u y ∘ swapDV = pt2 y u := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · rw [Subsingleton.elim l 0]
    show pt2 u y (Equiv.swap j0 j1 (Fin.castAdd 1 0)) = _
    rw [Equiv.swap_apply_left]
    simp only [pt2, Fin.append_left, Fin.append_right]
  · rw [Subsingleton.elim l 0]
    show pt2 u y (Equiv.swap j0 j1 (Fin.natAdd 1 0)) = _
    rw [Equiv.swap_apply_right]
    simp only [pt2, Fin.append_left, Fin.append_right]

theorem permFun_swap_of_values (F F' : S.Fun (1 + 1)) (P P' : (Fin 1 → VF M) → (Fin 1 → VF M) → Prop)
    (hF : ∀ a b, Setting.Fun.value S F (pt2 a b) = if P a b then 1 else 0)
    (hF' : ∀ a b, Setting.Fun.value S F' (pt2 a b) = if P' a b then 1 else 0)
    (hPP : ∀ a b, P b a ↔ P' a b) : permFun S swapDV F = F' := by
  refine Setting.Fun.ext fun q => ?_
  obtain ⟨a, b, rfl⟩ := exists_append q
  have e := permFun_value (S := S) swapDV F (pt2 a b)
  rw [pt2_swapDV, hF] at e
  have hdef : ∀ z ∈ Bounded.adjoinPt (S.C.base : Set M) (pt2 b a),
      (Bounded.adjoinPt (S.C.base : Set M) (pt2 a b)).Definable₁ LRV {z} := fun z hz =>
    Bounded.definable₁_of_mem (adjoinPt_comp_subset swapDV (pt2 a b) (by rw [pt2_swapDV]; exact hz))
  show Setting.Fun.value S (permFun S swapDV F) (pt2 a b) = Setting.Fun.value S F' (pt2 a b)
  rw [hF']
  by_cases h : P' a b
  · rw [if_pos ((hPP a b).mpr h)] at e
    rw [if_pos h]
    exact Agr.eq_of_def e Agr.one hdef
  · rw [if_neg (fun h' => h ((hPP a b).mp h'))] at e
    rw [if_neg h]
    exact Agr.eq_of_def e Agr.zero hdef

theorem perm_tFun (D : DualData S) : permFun S swapDV (tFun D) = tFun D.swap :=
  permFun_swap_of_values _ _ (fun a b => Fin.append a b ∈ Tset D.g D.h) (fun a b => Fin.append a b ∈ Tset D.h D.g)
    (fun a b => tFun_value D _) (fun a b => tFun_value D.swap _) (fun a b => by
      rw [mem_tset_append, mem_tset_append, mul_comm]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩)

theorem perm_hFun (D : DualData S) : permFun S swapDV (hFun D) = hFun D.swap :=
  permFun_swap_of_values _ _ (fun a b => Fin.append a b ∈ Hset D.g D.h) (fun a b => Fin.append a b ∈ Hset D.h D.g)
    (fun a b => hFun_value D _) (fun a b => hFun_value D.swap _) (fun a b => by
      rw [mem_hset_append, mem_hset_append, mul_comm]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩)

/-- **`𝐜_{v(h⁻¹)} 𝐨_{v(h)} = 𝐜_{v(g⁻¹)} 𝐨_{v(g)}`** whenever `|g| |h| > 1`. -/
theorem dual_pair (D : DualData S) :
    Bounded.toKRC S.hc G _ (Bounded.cD S.hc G D.Nhi) * Bounded.toKRC S.hc G _ (Bounded.oD S.hc G D.Nh) =
      Bounded.toKRC S.hc G _ (Bounded.cD S.hc G D.Ngi) * Bounded.toKRC S.hc G _ (Bounded.oD S.hc G D.Ng) := by
  have h1 := integral_hFun D
  have h2 := integral_hFun D.swap
  have e1 : Setting.Fun.integral S (hFun D) = Setting.Fun.integral S (hFun D.swap) := by
    rw [← perm_hFun D, permFun_integral]
  have e2 : Setting.Fun.integral S (tFun D) = Setting.Fun.integral S (tFun D.swap) := by
    rw [← perm_tFun D, permFun_integral]
  rw [e1, e2, h2] at h1
  exact (sub_right_inj.mp h1).symm

/-! ### `𝐨_γ 𝐜_{-γ} = 1` -/

variable (S) in
theorem oD_congr {γ₁ γ₂ : Gamma M} (e : γ₁ = γ₂) (h1 : Bounded.GammaNamed (S.C.base : Set M) γ₁)
    (h2 : Bounded.GammaNamed (S.C.base : Set M) γ₂) :
    Bounded.toKRC S.hc G _ (Bounded.oD S.hc G h1) = Bounded.toKRC S.hc G _ (Bounded.oD S.hc G h2) := by
  subst e; rfl

variable (S) in
theorem cD_congr {γ₁ γ₂ : Gamma M} (e : γ₁ = γ₂) (h1 : Bounded.GammaNamed (S.C.base : Set M) γ₁)
    (h2 : Bounded.GammaNamed (S.C.base : Set M) γ₂) :
    Bounded.toKRC S.hc G _ (Bounded.cD S.hc G h1) = Bounded.toKRC S.hc G _ (Bounded.cD S.hc G h2) := by
  subst e; rfl

variable (S) in
/-- **`𝐨_γ 𝐜_{-γ} = 1` for every `γ` such that `γ` and `-γ` are named over the base** (not only `γ = v(e)`). -/
theorem oD_mul_cD_named {γ : Gamma M} (hγ : Bounded.GammaNamed (S.C.base : Set M) γ)
    (hγ' : Bounded.GammaNamed (S.C.base : Set M) γ⁻¹) :
    Bounded.toKRC S.hc G _ (Bounded.oD S.hc G hγ) * Bounded.toKRC S.hc G _ (Bounded.cD S.hc G hγ') = 1 := by
  obtain ⟨g, hgv⟩ := vfValue_surjective γ.val
  have hg : g ≠ 0 := by
    rintro rfl
    exact γ.property (hgv.symm.trans ((vfValue_eq_infinity_iff 0).mpr rfl))
  have e1 : finiteValue g hg = γ := Subtype.ext hgv
  have e2 : finiteValue g⁻¹ (inv_ne_zero hg) = γ⁻¹ := by
    rw [← e1]; exact eq_inv_of_mul_eq_one_left (finiteValue_mul_inv g hg)
  have Ng : Bounded.GammaNamed (S.C.base : Set M) (finiteValue g hg) := by rw [e1]; exact hγ
  have Ngi : Bounded.GammaNamed (S.C.base : Set M) (finiteValue g⁻¹ (inv_ne_zero hg)) := by rw [e2]; exact hγ'
  obtain ⟨e, he0, heS, -, hlt⟩ := S.exists_point_above γ hγ
  have hlt' : Valued.v e < Valued.v g := (vlt_iff g e).mp (by rw [hgv]; exact hlt)
  have hbig : 1 < Valued.v g * Valued.v e⁻¹ := by
    rw [map_inv₀]
    calc (1 : ModelValueGroup M) = Valued.v e * (Valued.v e)⁻¹ := (mul_inv_cancel₀ (ne_of_gt (v_pos he0))).symm
      _ < Valued.v g * (Valued.v e)⁻¹ := mul_lt_mul_of_pos_right hlt' (inv_pos.mpr (v_pos he0))
  let D : DualData S := ⟨g, e⁻¹, hg, inv_ne_zero he0, Ng, hγe S e⁻¹ (inv_ne_zero he0) (S.inv_mem_base heS), Ngi,
    hγi S e⁻¹ (inv_ne_zero he0) (S.inv_mem_base heS), hbig⟩
  have hp : Bounded.toKRC S.hc G _ (Bounded.cD S.hc G (hγi S e⁻¹ (inv_ne_zero he0) (S.inv_mem_base heS))) *
      Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (hγe S e⁻¹ (inv_ne_zero he0) (S.inv_mem_base heS))) =
      Bounded.toKRC S.hc G _ (Bounded.cD S.hc G Ngi) * Bounded.toKRC S.hc G _ (Bounded.oD S.hc G Ng) := dual_pair D
  have hb := oD_mul_cD_inv S e⁻¹ (inv_ne_zero he0) (S.inv_mem_base heS)
  rw [oD_congr S e1.symm hγ Ng, cD_congr S e2.symm hγ' Ngi, mul_comm, ← hp, mul_comm]
  exact hb

end DualVol

/-! ### Lemma 3.15 for named radii -/

section AveragingNamed

variable (S : Setting M)

/-- **The indicator of the open polydisc `∏ 𝔬(0, γᵢ)`** on `VFⁿ`, for radii `γᵢ` named over the base: the
product of the indicators of the discs. -/
def boxFun : (n : ℕ) → (γ : Fin n → Gamma M) → (∀ i, Bounded.GammaNamed (S.C.base : Set M) (γ i)) → S.Fun n
  | 0, _, _ => indFun S (Bounded.pointObject S.hc (S.C.base : Set M))
  | n + 1, γ, hγ => prodFun S (boxFun n (fun i => γ (Fin.castSucc i)) (fun i => hγ _))
      (indFun S (Bounded.openDiscObject S.hc (hγ (Fin.last n))))

/-- **The volume of the polydisc**: `∫ 𝟙_{∏ 𝔬(0, γᵢ)} = ∏ 𝐨_{γᵢ}`. -/
theorem integral_boxFun : (n : ℕ) → (γ : Fin n → Gamma M) → (hγ : ∀ i, Bounded.GammaNamed (S.C.base : Set M) (γ i)) →
    Setting.Fun.integral S (boxFun S n γ hγ) = ∏ i, Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (hγ i))
  | 0, _, _ => by
    rw [boxFun, indFun_integral, Finset.univ_eq_empty, Finset.prod_empty]
    rw [show (Bounded.cls S.hc (Bounded.pointObject S.hc (S.C.base : Set M)) : Bounded.KD S.hc G _) = 1 from
      ringClass_one G S.hc _, map_one]
  | n + 1, γ, hγ => by
    rw [boxFun, prodFun_integral, integral_boxFun n, indFun_integral, Fin.prod_univ_castSucc]
    rfl

variable {S}

theorem firstInv_prodFun_mm {n : ℕ} (g : S.Fun n) : FirstInv S mmSet (prodFun S (mmFun S) g) := by
  intro d d' x hdd
  rw [prodFun_value, prodFun_value]
  exact ((mmFun_inv d d' hdd).mono (adjoinPt_append_left d x) (adjoinPt_append_left d' x)).mul
    ((Agr.refl (Setting.Fun.value S g x)).mono (adjoinPt_append_right d x) (adjoinPt_append_right d' x))

variable (S) in
/-- **The polydisc `∏ 𝔬(0, γᵢ)` as an element of `ifn(VFⁿ)`**: `(d, x) ↦ 𝟙_𝔐(d) 𝟙_{∏ 𝔬(0, γᵢ)}(x)`. -/
def boxIFnG {n : ℕ} (γ : Fin n → Gamma M) (hγ : ∀ i, Bounded.GammaNamed (S.C.base : Set M) (γ i)) : IFn S n :=
  Submodule.Quotient.mk ⟨prodFun S (mmFun S) (boxFun S n γ hγ), firstInv_prodFun_mm _⟩

theorem integral_boxIFnG {n : ℕ} (γ : Fin n → Gamma M) (hγ : ∀ i, Bounded.GammaNamed (S.C.base : Set M) (γ i)) :
    integralIFn S n (boxIFnG S γ hγ) = toKCC S (∏ i, Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (hγ i))) := by
  rw [boxIFnG, integralIFn_mk, toKCC, RingHom.comp_apply]
  refine congrArg _ (Subtype.ext ?_)
  rw [algebraMap_val]
  show leb (prodFun S (mmFun S) (boxFun S n γ hγ)) = _
  rw [leb, pint_prodFun, integral_boxFun]

/-- **Lemma 3.15 (averaging) for open polydiscs `∏ 𝔬(xᵢ, γᵢ)` with any radii `γᵢ` such that `γᵢ` and `-γᵢ` are
named over the base**: `∫ f = (∏ 𝐨_{γᵢ})⁻¹ ∫_x ∫_{y ∈ ∏ 𝔬(xᵢ, γᵢ)} f(y)`, the inner integral being `(f * box)(x)`
and `(∏ 𝐨_{γᵢ})⁻¹ = ∏ 𝐜_{-γᵢ}` (`oD_mul_cD_named`). -/
theorem lemma_3_15G {n : ℕ} (f : IFn S n) (γ : Fin n → Gamma M)
    (hγ : ∀ i, Bounded.GammaNamed (S.C.base : Set M) (γ i)) (hγ' : ∀ i, Bounded.GammaNamed (S.C.base : Set M) (γ i)⁻¹) :
    integralIFn S n f = toKCC S (∏ i, Bounded.toKRC S.hc G _ (Bounded.cD S.hc G (hγ' i))) *
      integralIFn S n (convIFn S n f (boxIFnG S γ hγ)) := by
  have h1 : (∏ i, Bounded.toKRC S.hc G _ (Bounded.cD S.hc G (hγ' i))) *
      (∏ i, Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (hγ i))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => by rw [mul_comm]; exact oD_mul_cD_named S (hγ i) (hγ' i))
  rw [integralIFn_convIFn, integral_boxIFnG, mul_left_comm, ← map_mul, h1, map_one, mul_one]

end AveragingNamed

end FourierSection3.Bdd
