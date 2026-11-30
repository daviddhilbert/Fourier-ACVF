import FourierSection3.IfnModule

/-!
# Lemma 3.14 for closed and mixed polydiscs

A polydisc `𝔟(a, γ, σ)` around `a` with radii `γᵢ` and signature `σ : Fin (m+1) → Bool` has the
open disc `𝔬(aᵢ, γᵢ)` in the coordinates with `σᵢ = true` and the closed disc `𝔠(aᵢ, γᵢ)` in the
others (`polydiscG`). Its dual `𝔟^ι - a` has the closed disc `𝔠(0, -γᵢ)` where `𝔟` is open and the
open disc `𝔬(0, -γᵢ)` where it is closed (`DualIn`). **Lemma 3.14** holds for every signature:
`∫_{𝔟} exp(χ_b + θ(c)) = vol(𝔟) exp(χ_b(a) + θ(c))` if `b ∈ 𝔟^ι - a` (`lemma_3_14_inside_gen`), and
`0` otherwise (`lemma_3_14_outside_gen`). The proofs are those of the open case
(`CharacterIntegrals.lean`), with `≤` in place of `<` in the closed coordinates.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput PresentedSet pointSpace)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "Γ∞" => Values.GammaTop (M := M)

/-! ### Open and closed discs -/

/-- `y` lies in the open (`true`) or closed (`false`) disc of radius `γ` around `0`. -/
def InDisc : Bool → Values.Gamma (M := M) → VFType (M := M) → Prop
  | true, γ, y => γ.val < vval y
  | false, γ, y => γ.val ≤ vval y

/-- `y` lies in the dual disc: closed of radius `-γ` (`true`), open of radius `-γ` (`false`). -/
def DualIn : Bool → Values.Gamma (M := M) → VFType (M := M) → Prop
  | true, γ, y => γ⁻¹.val ≤ vval y
  | false, γ, y => γ⁻¹.val < vval y

theorem InDisc.le {o : Bool} {γ : Values.Gamma (M := M)} {y : VFType (M := M)} (h : InDisc o γ y) :
    γ.val ≤ vval y := by
  cases o
  · exact h
  · exact le_of_lt h

theorem InDisc.add {o : Bool} {γ : Values.Gamma (M := M)} {y y' : VFType (M := M)} (h : InDisc o γ y)
    (h' : InDisc o γ y') : InDisc o γ (y + y') := by
  cases o
  · exact le_vval_add h h'
  · exact lt_vval_add h h'

theorem InDisc.sub {o : Bool} {γ : Values.Gamma (M := M)} {y y' : VFType (M := M)} (h : InDisc o γ y)
    (h' : InDisc o γ y') : InDisc o γ (y - y') := by
  cases o
  · exact le_vval_sub h h'
  · exact lt_vval_sub h h'

theorem gamma_val_ne_zero (g : Values.Gamma (M := M)) : g.val ≠ 0 :=
  SpecialTransformations.Section9.finiteValue_ne_zero g

/-- **In a disc times in its dual lies in `𝔐`.** -/
theorem one_lt_of_dual {o : Bool} {γ : Values.Gamma (M := M)} {x y : VFType (M := M)} (hx : InDisc o γ x)
    (hy : DualIn o γ y) : (1 : Γ∞) < vval (x * y) := by
  cases o
  · -- closed disc, open dual
    have hx' : γ.val ≤ vval x := hx
    have hy' : γ⁻¹.val < vval y := hy
    rw [vval_mul]
    by_cases hx0 : vval x = 0
    · rw [hx0, zero_mul]
      exact SpecialTransformations.Section9.value_lt_infinity one_ne_zero
    · have h1 : (1 : Γ∞) = γ.val * γ⁻¹.val := by
        rw [Values.gamma_val_inv, mul_inv_cancel₀ (gamma_val_ne_zero γ)]
      rw [h1]
      have h2 : γ.val * γ⁻¹.val ≤ vval x * γ⁻¹.val := mul_le_mul_left hx' _
      have h3 : γ⁻¹.val * vval x < vval y * vval x := mul_lt_mul_of_ne_zero hy' hx0
      rw [mul_comm γ⁻¹.val, mul_comm (vval y)] at h3
      exact lt_of_le_of_lt h2 h3
  · exact one_lt_vval_prod hx hy

theorem le_vval_inv {β : Γ∞} {g : Values.Gamma (M := M)} (h : β ≤ g⁻¹.val) (hβ : β ≠ 0) : g.val ≤ β⁻¹ := by
  have hg := gamma_val_ne_zero g
  have h2 := mul_le_mul_left h (g.val * β⁻¹)
  rw [Values.gamma_val_inv] at h2
  have e1 : β * (g.val * β⁻¹) = g.val := by rw [mul_comm g.val, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
  have e2 : g.val⁻¹ * (g.val * β⁻¹) = β⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hg, one_mul]
  rwa [e1, e2] at h2

variable (S : Setting M)

/-- The closed disc `𝔠(0, γ)` as a definable subset of `VF`. -/
def closedVF (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) : VFSet S 0 :=
  unionVF S (ballVF S γ hγ) (sphereVF S γ hγ)

/-- The open or closed disc of radius `γ` around `0`. -/
def discVF : Bool → (γ : Values.Gamma (M := M)) → γ ∈ S.base.gamma → VFSet S 0
  | true, γ, hγ => ballVF S γ hγ
  | false, γ, hγ => closedVF S γ hγ

variable {S}

theorem mem_discVF (o : Bool) {γ : Values.Gamma (M := M)} (hγ : γ ∈ S.base.gamma) (x : Fin (0+1) → VFType (M := M)) :
    x ∈ (discVF S o γ hγ).carrier ↔ InDisc o γ (x 0) := by
  cases o
  · show (γ.val < vval (x 0) ∨ vval (x 0) = γ.val) ↔ γ.val ≤ vval (x 0)
    constructor
    · rintro (h | h)
      · exact le_of_lt h
      · exact le_of_eq h.symm
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
  · exact Iff.rfl

variable (S)

/-- **The polydisc `𝔟(a, γ, σ)`**: open in the coordinates with `σᵢ = true`, closed in the others. -/
def polydiscG {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (γ : Fin (m+1) → Values.Gamma (M := M)) (hγ : ∀ i, γ i ∈ S.base.gamma) (σ : Fin (m+1) → Bool) : VFSet S m where
  carrier := {x | ∀ i, (fun _ : Fin (0+1) => x i - a i) ∈ (discVF S (σ i) (γ i) (hγ i)).carrier}
  gamma := by
    have h := gamma_forall_fin S.base (m+1)
      (fun i => {p : Point (M := M) (m+1) 0 | ∃ q : PresentedSet.univ (pointSpace (M := M) (m+1) 0) S.base.real,
        q.val = p ∧ (polyMap S a ha i q).val ∈
          {p' : Point (M := M) 1 0 | p'.1 ∈ (discVF S (σ i) (γ i) (hγ i)).carrier}})
      (fun i => (gammaLogicInput S.base).preimage_real (polyMap S a ha i) (discVF S (σ i) (γ i) (hγ i)).gamma)
    convert h using 1
    ext p
    constructor
    · intro hp i
      exact ⟨⟨p, Set.mem_univ _⟩, rfl, hp i⟩
    · intro hp i
      obtain ⟨q, rfl, hq⟩ := hp i
      exact hq

variable {S}

theorem mem_polydiscG {m : ℕ} {a : Fin (m+1) → VFType (M := M)} {ha : ∀ i, (a i).val ∈ S.base.real}
    {γ : Fin (m+1) → Values.Gamma (M := M)} {hγ : ∀ i, γ i ∈ S.base.gamma} {σ : Fin (m+1) → Bool}
    (x : Fin (m+1) → VFType (M := M)) :
    x ∈ (polydiscG S a ha γ hγ σ).carrier ↔ ∀ i, InDisc (σ i) (γ i) (x i - a i) :=
  forall_congr' fun i => mem_discVF (σ i) (hγ i) _

variable (S) in
/-- **`vol(𝔟(a, γ, σ))`.** -/
def polydiscVolG {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (γ : Fin (m+1) → Values.Gamma (M := M)) (hγ : ∀ i, γ i ∈ S.base.gamma) (σ : Fin (m+1) → Bool) : S.KRC :=
  (indicator S (polydiscG S a ha γ hγ σ)).integral

/-! ### The representative of `exp(χ_b + θ(c))` on `𝔟(a, γ, σ)` -/

section ExpRepG

variable {m : ℕ} (a b : Fin (m+1) → VFType (M := M)) (c : VFType (M := M))
  (γ : Fin (m+1) → Values.Gamma (M := M)) (σ : Fin (m+1) → Bool) (ha : ∀ i, (a i).val ∈ S.base.real)
  (hb : ∀ i, (b i).val ∈ S.base.real) (hc : c.val ∈ S.base.real) (hγ : ∀ i, γ i ∈ S.base.gamma)

variable (S) in
/-- **`(x, d) ↦ 𝟙_{𝔟(a,γ,σ)}(x) 𝟙_𝔐(d - x · b - c)`**. -/
def expRepG : S.Fn (m+1) :=
  (indicator S (polydiscG S a ha γ hγ σ)).pull (projInit S m) *
    (indicator S (mmVF S)).pull (linVFPointMap S b c hb hc)

/-- The condition for `expRepG (x, d) = 1`. -/
def ExpCondG (z : Fin (m+2) → VFType (M := M)) : Prop :=
  (∀ i, InDisc (σ i) (γ i) (z i.castSucc - a i)) ∧ linForm b c z ∈ MMset

variable {a b c γ σ ha hb hc hγ}

theorem expRepG_value (z : Fin (m+2) → VFType (M := M)) :
    (expRepG S a b c γ σ ha hb hc hγ).value z = if ExpCondG a b c γ σ z then 1 else 0 := by
  have e1 : (projInit S m).toFun z ∈ (polydiscG S a ha γ hγ σ).carrier ↔
      ∀ i, InDisc (σ i) (γ i) (z i.castSucc - a i) := mem_polydiscG _
  have e2 : (linVFPointMap S b c hb hc).toFun z ∈ (mmVF S).carrier ↔ linForm b c z ∈ MMset := Iff.rfl
  have hv := Fn.value_mul ((indicator S (polydiscG S a ha γ hγ σ)).pull (projInit S m))
    ((indicator S (mmVF S)).pull (linVFPointMap S b c hb hc)) z
  rw [value_pull_ind, value_pull_ind] at hv
  refine hv.trans ?_
  by_cases h1 : ∀ i, InDisc (σ i) (γ i) (z i.castSucc - a i)
  · by_cases h2 : linForm b c z ∈ MMset
    · rw [if_pos (e1.mpr h1), if_pos (e2.mpr h2), if_pos (show ExpCondG a b c γ σ z from ⟨h1, h2⟩), one_mul]
    · rw [if_pos (e1.mpr h1), if_neg (fun h => h2 (e2.mp h)),
        if_neg (show ¬ ExpCondG a b c γ σ z from fun h => h2 h.2), mul_zero]
  · rw [if_neg (fun h => h1 (e1.mp h)), if_neg (show ¬ ExpCondG a b c γ σ z from fun h => h1 h.1), zero_mul]

theorem expRepG_lastInv : LastInv S MMset (expRepG S a b c γ σ ha hb hc hγ) := by
  intro z z' e he h1 h2 h h'
  rw [expRepG_value, expRepG_value]
  apply krcExt_ite_congr
  have hl : linForm b c z' = linForm b c z - e := by
    unfold linForm
    rw [h2]
    simp only [h1]
    ring
  unfold ExpCondG
  rw [hl]
  simp only [h1]
  constructor
  · rintro ⟨hx, hm⟩; exact ⟨hx, MMset_sub hm he⟩
  · rintro ⟨hx, hm⟩
    refine ⟨hx, ?_⟩
    rw [show linForm b c z = (linForm b c z - e) + e by ring]
    exact MMset_add hm he

theorem expRepG_bound : ∃ γ₀ : Values.Gamma (M := M), LastBound γ₀ (expRepG S a b c γ σ ha hb hc hγ) := by
  let t : Fin (m+1) → Γ∞ := fun i => min (vval (a i)) (γ i).val * vval (b i)
  let β : Γ∞ := min (min 1 (vval c)) (Finset.univ.inf' Finset.univ_nonempty t)
  obtain ⟨γ₀, hγ₀⟩ := exists_gamma_lt S β
  refine ⟨γ₀, fun z hz => ?_⟩
  rw [expRepG_value, if_neg]
  rintro ⟨hx, hm⟩
  apply hz
  have hd : z (Fin.last (m+1)) = linForm b c z + ((∑ i, z i.castSucc * b i) + c) := by
    unfold linForm; ring
  rw [hd]
  refine lt_of_lt_of_le hγ₀ (le_vval_add ?_ (le_vval_add ?_ ?_))
  · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_of_lt ((mem_MMset_iff _).mp hm))
  · apply le_vval_sum
    intro i
    have hti : β ≤ t i := le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i))
    refine le_trans hti ?_
    rw [vval_mul]
    apply mul_le_mul_left
    have hzi : z i.castSucc = a i + (z i.castSucc - a i) := by ring
    rw [hzi]
    exact le_vval_add (min_le_left _ _) (le_trans (min_le_right _ _) (hx i).le)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)

theorem expRepG_mem : expRepG S a b c γ σ ha hb hc hγ ∈ intRepSubmodule S m :=
  ⟨expRepG_lastInv, expRepG_bound⟩

variable (S a b c γ σ ha hb hc hγ)

/-- **`exp(χ_b + θ(c))` on `𝔟(a, γ, σ)` as an integrable `KCC`-valued function.** -/
def expIfnG : Ifn S m := Submodule.Quotient.mk ⟨expRepG S a b c γ σ ha hb hc hγ, expRepG_mem⟩

variable {S a b c γ σ ha hb hc hγ}

/-! ### First case: `b ∈ 𝔟^ι - a` -/

theorem expCondG_iff (hbγ : ∀ i, DualIn (σ i) (γ i) (b i)) (z : Fin (m+2) → VFType (M := M)) :
    ExpCondG a b c γ σ z ↔ (∀ i, InDisc (σ i) (γ i) (z i.castSucc - a i)) ∧
      z (Fin.last (m+1)) - expCentre a b c ∈ MMset := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hD : (∑ i, (z i.castSucc - a i) * b i) ∈ MMset :=
      (mem_MMset_iff _).mpr (lt_vval_sum (one_ne_zero_top (M := M)) _
        (fun i => one_lt_of_dual (h1 i) (hbγ i)))
    have e : z (Fin.last (m+1)) - expCentre a b c = linForm b c z + ∑ i, (z i.castSucc - a i) * b i := by
      unfold linForm expCentre
      rw [Finset.sum_congr rfl (fun i _ => sub_mul (z i.castSucc) (a i) (b i)), Finset.sum_sub_distrib]
      ring
    exact (congrArg (fun t => t ∈ MMset) e).mpr (MMset_add h2 hD)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hD : (∑ i, (z i.castSucc - a i) * b i) ∈ MMset :=
      (mem_MMset_iff _).mpr (lt_vval_sum (one_ne_zero_top (M := M)) _
        (fun i => one_lt_of_dual (h1 i) (hbγ i)))
    have e : linForm b c z = (z (Fin.last (m+1)) - expCentre a b c) - ∑ i, (z i.castSucc - a i) * b i := by
      unfold linForm expCentre
      rw [Finset.sum_congr rfl (fun i _ => sub_mul (z i.castSucc) (a i) (b i)), Finset.sum_sub_distrib]
      ring
    exact (congrArg (fun t => t ∈ MMset) e).mpr (MMset_sub h2 hD)

theorem expRepG_eq_prod (hbγ : ∀ i, DualIn (σ i) (γ i) (b i)) :
    expRepG S a b c γ σ ha hb hc hγ =
      (indicator S (polydiscG S a ha γ hγ σ)).pull (projInit S m) *
        (expFn S (expCentre a b c) (expCentre_mem S a b c ha hb hc)).pull (projLast S m) := by
  apply Fn.ext
  intro z
  have hv := Fn.value_mul ((indicator S (polydiscG S a ha γ hγ σ)).pull (projInit S m))
    ((expFn S (expCentre a b c) (expCentre_mem S a b c ha hb hc)).pull (projLast S m)) z
  rw [value_pull_ind, Fn.value_pull, expFn_value, krcExt_ite_one, ite_mul_ite_one] at hv
  rw [expRepG_value, hv]
  refine if_congr ((expCondG_iff hbγ z).trans (and_congr (mem_polydiscG _).symm Iff.rfl)) rfl rfl

/-- **Lemma 3.14, first case, for every polydisc**: if `b ∈ 𝔟^ι - a` then
`∫_{x ∈ 𝔟} exp(χ_b(x) + θ(c)) = vol(𝔟) exp(χ_b(a) + θ(c))` in `KCC`. -/
theorem lemma_3_14_inside_gen (hbγ : ∀ i, DualIn (σ i) (γ i) (b i)) :
    integralIfn (S := S) m (expIfnG S a b c γ σ ha hb hc hγ) =
      polydiscVolG S a ha γ hγ σ • expClass S (expCentre a b c) (expCentre_mem S a b c ha hb hc) := by
  have hl : lebOmega m ⟨expRepG S a b c γ σ ha hb hc hγ, expRepG_mem⟩ =
      polydiscVolG S a ha γ hγ σ • (⟨expFn S (expCentre a b c) (expCentre_mem S a b c ha hb hc),
        expFn_mem _ _⟩ : fnbOmega S) := by
    apply Subtype.ext
    show lebIter (m+1) (expRepG S a b c γ σ ha hb hc hγ) = _
    rw [expRepG_eq_prod hbγ, lebIter_prod]
    rfl
  calc integralIfn (S := S) m (expIfnG S a b c γ σ ha hb hc hγ)
      = kccMk S (lebOmega m ⟨expRepG S a b c γ σ ha hb hc hγ, expRepG_mem⟩) := integralIfn_mk _
    _ = kccMk S (polydiscVolG S a ha γ hγ σ • (⟨expFn S (expCentre a b c) (expCentre_mem S a b c ha hb hc),
          expFn_mem _ _⟩ : fnbOmega S)) := congrArg _ hl
    _ = _ := map_smul _ _ _

/-! ### Second case: `b ∉ 𝔟^ι - a` -/

theorem ne_zero_of_not_dual {o : Bool} {g : Values.Gamma (M := M)} {y : VFType (M := M)} (h : ¬ DualIn o g y) :
    y ≠ 0 := by
  intro h0
  apply h
  rw [h0]
  cases o
  · show g⁻¹.val < vval (0 : VFType (M := M))
    rw [vval_zero]
    exact SpecialTransformations.Section9.value_lt_infinity (gamma_val_ne_zero _)
  · show g⁻¹.val ≤ vval (0 : VFType (M := M))
    rw [vval_zero]
    exact le_of_lt (SpecialTransformations.Section9.value_lt_infinity (gamma_val_ne_zero _))

/-- Outside the dual, `b⁻¹ 𝒪` lies in the disc. -/
theorem inDisc_inv_mul {o : Bool} {g : Values.Gamma (M := M)} {y e : VFType (M := M)} (h : ¬ DualIn o g y)
    (he : e ∈ OOset) : InDisc o g (y⁻¹ * e) := by
  have hy0 := ne_zero_of_not_dual h
  have hyv : vval y ≠ 0 := vval_ne_zero hy0
  have hO : (vval y)⁻¹ ≤ vval (y⁻¹ * e) := by
    rw [vval_mul, vval_inv]
    have := mul_le_mul_right ((mem_OOset_iff e).mp he) (vval y)⁻¹
    rwa [mul_one] at this
  cases o
  · have h' : vval y ≤ g⁻¹.val := le_of_not_gt h
    exact le_trans (le_vval_inv h' hyv) hO
  · have h' : vval y < g⁻¹.val := lt_of_not_ge h
    exact lt_of_lt_of_le (lt_vval_inv h') hO

theorem expCondG_shift (i : Fin (m+1)) (hbi : ¬ DualIn (σ i) (γ i) (b i))
    (z z' : Fin (m+2) → VFType (M := M)) (e : VFType (M := M)) (he : e ∈ OOset)
    (hz' : ∀ j, z' j = z j + expShift b i j * e) :
    ExpCondG a b c γ σ z ↔ ExpCondG a b c γ σ z' := by
  have hb0 : b i ≠ 0 := ne_zero_of_not_dual hbi
  have hinit : ∀ j : Fin (m+1), z' j.castSucc = z j.castSucc + (if j = i then -(b i)⁻¹ else 0) * e := by
    intro j
    rw [hz']
    congr 2
    unfold expShift
    rw [if_neg (Fin.castSucc_lt_last j).ne]
    exact if_congr Fin.castSucc_inj rfl rfl
  have hlast : z' (Fin.last (m+1)) = z (Fin.last (m+1)) - e := by
    rw [hz']
    unfold expShift
    rw [if_pos rfl, neg_one_mul, sub_eq_add_neg]
  have hlin : linForm b c z' = linForm b c z := by
    unfold linForm
    rw [hlast, Finset.sum_congr rfl (fun j _ => by rw [hinit j])]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rw [show -(b i)⁻¹ * e * b i = -e by field_simp]
    ring
  have hsmall : InDisc (σ i) (γ i) ((b i)⁻¹ * e) := inDisc_inv_mul hbi he
  have hpoly : (∀ j, InDisc (σ j) (γ j) (z j.castSucc - a j)) ↔
      (∀ j, InDisc (σ j) (γ j) (z' j.castSucc - a j)) := by
    apply forall_congr'
    intro j
    rw [hinit j]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      have e1 : z j.castSucc + -(b j)⁻¹ * e - a j = (z j.castSucc - a j) - (b j)⁻¹ * e := by ring
      have e2 : z j.castSucc - a j = (z j.castSucc + -(b j)⁻¹ * e - a j) + (b j)⁻¹ * e := by ring
      constructor
      · intro h; rw [e1]; exact h.sub hsmall
      · intro h; rw [e2]; exact h.add hsmall
    · rw [if_neg hji, zero_mul, add_zero]
  unfold ExpCondG
  rw [hlin, hpoly]

theorem expRepG_shiftInv (i : Fin (m+1)) (hbi : ¬ DualIn (σ i) (γ i) (b i)) :
    ShiftInv S OOset (expShift b i) (expRepG S a b c γ σ ha hb hc hγ) := by
  intro z z' e he hz' h h'
  rw [expRepG_value, expRepG_value]
  exact krcExt_ite_congr h h' (expCondG_shift i hbi z z' e he hz')

/-- **Lemma 3.14, second case, for every polydisc**: if `b ∉ 𝔟^ι - a` then
`∫_{x ∈ 𝔟} exp(χ_b(x) + θ(c)) = 0` in `KCC`. -/
theorem lemma_3_14_outside_gen (i : Fin (m+1)) (hbi : ¬ DualIn (σ i) (γ i) (b i)) :
    integralIfn (S := S) m (expIfnG S a b c γ σ ha hb hc hγ) = 0 := by
  have hl := ShiftInv.lebIter (expShift_mem S b hb i)
    (expRepG_shiftInv (S := S) (a := a) (b := b) (c := c) (γ := γ) (σ := σ) (ha := ha) (hb := hb) (hc := hc)
      (hγ := hγ) i hbi)
  have hu : expShift b i (Fin.last (m+1)) = -1 := if_pos rfl
  rw [hu] at hl
  have hinv : IsInvariant S OOset (lebIter (m+1) (expRepG S a b c γ σ ha hb hc hγ)) := hl.isInvariant
  rw [expIfnG, integralIfn_mk, kccMk_eq_zero_iff]
  exact ⟨hinv, (lebIter_mem_fnbOmega ⟨expRepG S a b c γ σ ha hb hc hγ, expRepG_mem⟩).2⟩

end ExpRepG

end FourierSection3
