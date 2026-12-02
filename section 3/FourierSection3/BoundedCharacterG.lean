import FourierSection3.BoundedLebConv

/-!
# Section 3 over `KRC^⋄`: Lemma 3.14 in one variable for open and closed discs

The disc is `𝔬(a, v(e))` (`oc = false`) or `𝔠(a, v(e))` (`oc = true`), with `a, e` in the base; its dual
condition is `v(b) ≥ -v(e)` (open, `b e ∈ 𝒪`) or `v(b) > -v(e)` (closed, `b e ∈ 𝔐`) (`dualD`).

* `inD`, `dualD`, `discObjG`, `volG` (`𝐨_{v(e)}` or `𝐜_{v(e)}`), and the generic inequalities
  `inD_sub_iff`, `mul_mem_of_dual`, `inD_of_not_dual`.
* `charFunG oc T a b c e` represents `E(d, x) = 𝟙_𝔐(d - xb - c) 𝟙_{disc}(x)`; `lemma_3_14G_inside_KCC`
  (dual condition: `vol(disc) exp(ab + c)`) and `lemma_3_14G_outside_KCC` (otherwise `0`).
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

/-! ### Open and closed discs -/

section DiscG

/-- Membership in the disc of radius `v(e)` around `0`: open (`v(y) > v(e)`) or closed (`v(y) ≥ v(e)`). -/
def inD : Bool → VF M → VF M → Prop
  | false, y, e => Valued.v y < Valued.v e
  | true, y, e => Valued.v y ≤ Valued.v e

/-- The dual condition: `v(b) ≥ -v(e)` for the open disc, `v(b) > -v(e)` for the closed disc. -/
def dualD : Bool → VF M → VF M → Prop
  | false, b, e => b * e ∈ ooSet
  | true, b, e => b * e ∈ mmSet

/-- The disc `𝔬(0, v(e))` or `𝔠(0, v(e))` as an object. -/
def discObjG : (oc : Bool) → (T : Setting M) → (e : VF M) → e ≠ 0 → e.val ∈ (T.C.base : Set M) →
    VFObject (M := M) (T.C.base : Set M) 1
  | false, T, e, he, heT => Bounded.openDiscObject T.hc (T.value_named e he heT)
  | true, T, e, he, heT => Bounded.closedDiscObject T.hc (T.value_named e he heT)

/-- The volume of the disc: `𝐨_{v(e)}` or `𝐜_{v(e)}`. -/
def volG : (oc : Bool) → (T : Setting M) → (e : VF M) → e ≠ 0 → e.val ∈ (T.C.base : Set M) → KR T
  | false, T, e, he, heT => Bounded.toKRC T.hc G _ (Bounded.oD T.hc G (T.value_named e he heT))
  | true, T, e, he, heT => Bounded.toKRC T.hc G _ (Bounded.cD T.hc G (T.value_named e he heT))

variable {T : Setting M}

theorem memObj_discObjG (oc : Bool) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (x : Fin 1 → VF M) :
    MemObj (discObjG oc T e he heT) x ↔ inD oc (x 0) e := by
  cases oc
  · show MemObj (Bounded.openDiscObject T.hc (T.value_named e he heT)) x ↔ Valued.v (x 0) < Valued.v e
    rw [memObj_openDisc, finiteValue_val, vlt_iff]
  · show MemObj (Bounded.closedDiscObject T.hc (T.value_named e he heT)) x ↔ Valued.v (x 0) ≤ Valued.v e
    rw [memObj_closedDisc, finiteValue_val, vle_iff]

theorem plain_discObjG (oc : Bool) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) :
    IsPlain (discObjG oc T e he heT) := by
  cases oc
  · exact plain_openDisc T.hc _
  · exact plain_closedDisc T.hc _

theorem disc_valueG (oc : Bool) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) (x : Fin 1 → VF M) :
    Setting.Fun.value T (indFun T (discObjG oc T e he heT)) x = if inD oc (x 0) e then 1 else 0 := by
  split_ifs with h
  · exact indFun_value_mem _ (plain_discObjG oc e he heT) x ((memObj_discObjG oc e he heT x).mpr h)
  · exact indFun_value_not_mem _ x (fun h' => h ((memObj_discObjG oc e he heT x).mp h'))

theorem disc_integralG (oc : Bool) (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M)) :
    Setting.Fun.integral T (indFun T (discObjG oc T e he heT)) = volG oc T e he heT := by
  cases oc <;> exact indFun_integral _

theorem inD_sub_iff {oc : Bool} {y w e : VF M} (hw : inD oc w e) : inD oc (y - w) e ↔ inD oc y e := by
  cases oc
  · exact v_sub_lt_iff hw
  · show Valued.v (y - w) ≤ Valued.v e ↔ Valued.v y ≤ Valued.v e
    have hw' : Valued.v w ≤ Valued.v e := hw
    constructor
    · intro h
      have e1 : y = (y - w) + w := by ring
      rw [e1]
      exact le_trans (Valuation.map_add _ _ _) (max_le h hw')
    · intro h
      exact le_trans (Valuation.map_sub _ _ _) (max_le h hw')

theorem mul_mem_of_dual {oc : Bool} {b y e : VF M} (hbe : dualD oc b e) (hy : inD oc y e) : b * y ∈ mmSet := by
  cases oc
  · exact v_mul_lt_one hbe hy
  · have hbe' : b * e ∈ mmSet := hbe
    have hy' : Valued.v y ≤ Valued.v e := hy
    rw [mem_mmSet_iff_v, map_mul]
    rw [mem_mmSet_iff_v, map_mul] at hbe'
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy' zero_le) hbe'

theorem ne_zero_of_not_dual {oc : Bool} {b e : VF M} (hout : ¬ dualD oc b e) : b ≠ 0 := by
  cases oc
  · exact ne_zero_of_out hout
  · rintro rfl
    exact hout (show (0 : VF M) * e ∈ mmSet by rw [zero_mul]; exact zero_mem_mmSet)

theorem inD_of_not_dual {oc : Bool} {b e δ : VF M} (hout : ¬ dualD oc b e) (hδ : δ ∈ ooSet) :
    inD oc (b⁻¹ * δ) e := by
  cases oc
  · exact v_w_lt hout hδ
  · show Valued.v (b⁻¹ * δ) ≤ Valued.v e
    have hb0 := ne_zero_of_not_dual (oc := true) hout
    have hpos : 0 < Valued.v b := v_pos hb0
    have hout' : ¬ b * e ∈ mmSet := hout
    rw [mem_mmSet_iff_v, map_mul, not_lt] at hout'
    rw [mem_ooSet_iff_v] at hδ
    rw [map_mul, map_inv₀]
    calc (Valued.v b)⁻¹ * Valued.v δ ≤ (Valued.v b)⁻¹ * 1 := mul_le_mul_of_nonneg_left hδ zero_le
      _ ≤ Valued.v e := (inv_mul_le_iff₀ hpos).mpr hout'

end DiscG

section Char

variable {T : Setting M}

/-- **The integrand** `E(d, x) = 𝟙_𝔐(d - x b - c) 𝟙_{𝔬(a, γ)}(x)`, `γ = v(e)`. -/
def charFunG (oc : Bool) (T : Setting M) (a b c e : VF M) (he : e ≠ 0) (haT : a.val ∈ (T.C.base : Set M))
    (hbT : b.val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) :
    T.Fun (1 + 1) :=
  Setting.Fun.translate T (wChar a b c) (wChar_mem haT hbT hcT)
    (shearB T b hbT (prodFun T (mmFun T) (indFun T (discObjG oc T e he heT))))

end Char

section CharValues

variable {T : Setting M} {a b c e : VF M} (oc : Bool) (he : e ≠ 0) (haT : a.val ∈ (T.C.base : Set M))
  (hbT : b.val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))

include he haT hbT hcT heT in
theorem charFunG_agr (d x : Fin 1 → VF M) :
    Agr T.hc (Setting.Fun.value T (charFunG oc T a b c e he haT hbT hcT heT) (pt2 d x))
      (Bounded.baseChangeKRC T.hc G (adjoinPt_append_left (S := (T.C.base : Set M))
          (cst ((d - cst (c + a * b)) 0 - b * (x - cst a) 0)) (x - cst a))
          (if Valued.v (d 0 - b * x 0 - c) < 1 then 1 else 0) *
        Bounded.baseChangeKRC T.hc G (adjoinPt_append_right (S := (T.C.base : Set M))
          (cst ((d - cst (c + a * b)) 0 - b * (x - cst a) 0)) (x - cst a))
          (if inD oc ((x - cst a) 0) e then 1 else 0)) := by
  set P := prodFun T (mmFun T) (indFun T (discObjG oc T e he heT)) with hP
  have e1 : Agr T.hc (Setting.Fun.value T (charFunG oc T a b c e he haT hbT hcT heT) (pt2 d x))
      (Setting.Fun.value T (shearB T b hbT P) (pt2 d x - wChar a b c)) :=
    Setting.Fun.translate_value (S := T) _ (wChar_mem haT hbT hcT) _ (pt2 d x)
  rw [pt2_sub_wChar] at e1
  have e2 := Setting.Fun.unary_value (S := T) (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne 1 b one_ne_zero
    T.one_mem_base hbT P (pt2 (d - cst (c + a * b)) (x - cst a))
  rw [unaryPt_shearB] at e2
  have e2' : Agr T.hc _ _ := e2
  have e3 := prodFun_value (mmFun T) (indFun T (discObjG oc T e he heT)) (cst ((d - cst (c + a * b)) 0 - b * (x - cst a) 0))
    (x - cst a)
  rw [mm_value', disc_valueG] at e3
  have hpt : (cst ((d - cst (c + a * b)) 0 - b * (x - cst a) 0) : Fin 1 → VF M) 0 = d 0 - b * x 0 - c := by
    simp; ring
  rw [hpt] at e3
  have e3' : Agr T.hc (Setting.Fun.value T P (pt2 (cst ((d - cst (c + a * b)) 0 - b * (x - cst a) 0)) (x - cst a))) _ :=
    Agr.of_eq e3
  refine (e1.trans (e2'.trans e3' (fun z hz => Bounded.definable₁_of_mem (Or.inr hz))) ?_)
  -- the parameters of `(d - c - a b, x - a)` are definable over those of `(d, x)`
  set Y := Bounded.adjoinPt (T.C.base : Set M) (pt2 d x)
  have hB : (T.C.base : Set M) ⊆ cl Y := fun z hz => subset_cl Y (Or.inl hz)
  have hd : (d 0).val ∈ cl Y := subset_cl Y (mem_adjoinPt_pt2_left d x)
  have hx : (x 0).val ∈ cl Y := subset_cl Y (mem_adjoinPt_pt2_right d x)
  have hu : ((d - cst (c + a * b)) 0).val ∈ cl Y :=
    vf_sub_mem_closure' hd (vf_add_mem_closure (hB hcT) (vf_mul_mem_closure' (hB haT) (hB hbT)))
  have hz : ((x - cst a) 0).val ∈ cl Y := vf_sub_mem_closure' hx (hB haT)
  exact fun z hz' => ((adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ (pt2_closure hu hz)) z hz').mono
    Set.subset_union_left

include he haT hbT hcT heT in
theorem charFunG_value_one (d x : Fin 1 → VF M) (h1 : d 0 - b * x 0 - c ∈ mmSet)
    (h2 : inD oc (x 0 - a) e) :
    Setting.Fun.value T (charFunG oc T a b c e he haT hbT hcT heT) (pt2 d x) = 1 := by
  have h := charFunG_agr oc he haT hbT hcT heT d x
  rw [if_pos ((mem_mmSet_iff_v _).mp h1), if_pos (show inD oc ((x - cst a) 0) e from h2),
    map_one, map_one, one_mul] at h
  exact Agr.eq_of_def h Agr.one (char_params haT hbT hcT d x)

include he haT hbT hcT heT in
theorem charFunG_value_zero (d x : Fin 1 → VF M)
    (h : ¬ (d 0 - b * x 0 - c ∈ mmSet ∧ inD oc (x 0 - a) e)) :
    Setting.Fun.value T (charFunG oc T a b c e he haT hbT hcT heT) (pt2 d x) = 0 := by
  have hA := charFunG_agr oc he haT hbT hcT heT d x
  by_cases h1 : Valued.v (d 0 - b * x 0 - c) < 1
  · have h2 : ¬ inD oc ((x - cst a) 0) e := fun h2 => h ⟨(mem_mmSet_iff_v _).mpr h1, h2⟩
    rw [if_neg h2, map_zero, mul_zero] at hA
    exact Agr.eq_of_def hA Agr.zero (char_params haT hbT hcT d x)
  · rw [if_neg h1, map_zero, zero_mul] at hA
    exact Agr.eq_of_def hA Agr.zero (char_params haT hbT hcT d x)

end CharValues


section Inside

variable {T : Setting M} {a b c e : VF M} (oc : Bool) (he : e ≠ 0) (haT : a.val ∈ (T.C.base : Set M))
  (hbT : b.val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))

/-- `x ↦ 𝟙_{𝔬(a, γ)}(x)`. -/
def trDiscG (oc : Bool) (T : Setting M) (a e : VF M) (he : e ≠ 0) (haT : a.val ∈ (T.C.base : Set M))
    (heT : e.val ∈ (T.C.base : Set M)) : T.Fun 1 :=
  Setting.Fun.translate T (cst a) (fun _ => haT) (indFun T (discObjG oc T e he heT))

theorem trDiscG_value (x : Fin 1 → VF M) :
    Setting.Fun.value T (trDiscG oc T a e he haT heT) x = if inD oc (x 0 - a) e then 1 else 0 := by
  have h : Agr T.hc (Setting.Fun.value T (trDiscG oc T a e he haT heT) x)
      (Setting.Fun.value T (indFun T (discObjG oc T e he heT)) (x - cst a)) :=
    Setting.Fun.translate_value (S := T) (cst a) (fun _ => haT) _ x
  rw [disc_valueG] at h
  have h' : Agr T.hc (Setting.Fun.value T (trDiscG oc T a e he haT heT) x)
      (if inD oc (x 0 - a) e then (1 : Bounded.KRCD T.hc G (Bounded.adjoinPt (T.C.base : Set M) (x - cst a)))
        else 0) := h
  split_ifs with hx
  · rw [if_pos hx] at h'; exact Agr.eq_of_def h' Agr.one (sub_cst_def haT x)
  · rw [if_neg hx] at h'; exact Agr.eq_of_def h' Agr.zero (sub_cst_def haT x)

theorem trDiscG_integral :
    Setting.Fun.integral T (trDiscG oc T a e he haT heT) =
      volG oc T e he heT := by
  rw [trDiscG, Setting.Fun.integral_translate, disc_integralG]

include he haT hbT hcT heT in
/-- In the inside case the integrand is a product: `E(d, x) = e_{ab + c}(d) 𝟙_{𝔬(a, γ)}(x)`. -/
theorem charFunG_eq_prod (hin : dualD oc b e) :
    charFunG oc T a b c e he haT hbT hcT heT =
      prodFun T (ecFun T (a * b + c) (abc_mem haT hbT hcT)) (trDiscG oc T a e he haT heT) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, x, rfl⟩ := exists_append p
  change Setting.Fun.value T _ (pt2 d x) = Setting.Fun.value T _ (pt2 d x)
  rw [prodFun_value, trDiscG_value]
  by_cases hx : inD oc (x 0 - a) e
  · have hbx : b * (x 0 - a) ∈ mmSet := mul_mem_of_dual hin hx
    have hiff : d 0 - b * x 0 - c ∈ mmSet ↔ d 0 - (a * b + c) ∈ mmSet := by
      have e1 : d 0 - b * x 0 - c = (d 0 - (a * b + c)) - b * (x 0 - a) := by ring
      rw [e1]; exact mem_mm_sub_iff hbx
    rw [if_pos hx, map_one, mul_one]
    by_cases hd : d 0 - (a * b + c) ∈ mmSet
    · rw [charFunG_value_one oc he haT hbT hcT heT d x (hiff.mpr hd) hx, ecFun_value_mem _ _ d hd, map_one]
    · rw [charFunG_value_zero oc he haT hbT hcT heT d x (fun h => hd (hiff.mp h.1)),
        ecFun_value_not_mem _ _ d hd, map_zero]
  · rw [if_neg hx, map_zero, mul_zero, charFunG_value_zero oc he haT hbT hcT heT d x (fun h => hx h.2)]

include he haT hbT hcT heT in
/-- **Lemma 3.14, inside case** (`v(b) ≥ -γ`): `∫_x E(d, x) = 𝐨_γ e_{ab + c}(d)`. -/
theorem lemma_3_14G_inside (hin : dualD oc b e) :
    leb (charFunG oc T a b c e he haT hbT hcT heT) =
      volG oc T e he heT • ecFun T (a * b + c) (abc_mem haT hbT hcT) := by
  rw [charFunG_eq_prod oc he haT hbT hcT heT hin, leb, pint_prodFun, trDiscG_integral]

end Inside

section Outside

variable {T : Setting M} {a b c e : VF M} (oc : Bool) (he : e ≠ 0) (haT : a.val ∈ (T.C.base : Set M))
  (hbT : b.val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))

include he haT hbT hcT heT in
/-- **Lemma 3.14, outside case** (`v(b) < -γ`): `∫_x E(d, x)` is `𝒪`-invariant in `d`. -/
theorem lemma_3_14G_outside (hout : ¬ dualD oc b e) : Inv T ooSet (leb (charFunG oc T a b c e he haT hbT hcT heT)) := by
  intro d d' hdd
  set E := charFunG oc T a b c e he haT hbT hcT heT with hE
  set T1 := ext0 T d with hT1
  set T2 := ext0 T d' with hT2
  set V := ext0 T (pt2 d d') with hV
  have h1V : (T1.C.base : Set M) ⊆ (V.C.base : Set M) := extendVF_mono_left T.reduce d d'
  have h2V : (T2.C.base : Set M) ⊆ (V.C.base : Set M) := extendVF_mono_right T.reduce d d'
  have hb0 := ne_zero_of_not_dual hout
  have hdV : (d 0).val ∈ (V.C.base : Set M) := (pt2_mem_ext0 (S := T) d d').1
  have hd'V : (d' 0).val ∈ (V.C.base : Set M) := (pt2_mem_ext0 (S := T) d d').2
  have hbV : b.val ∈ (V.C.base : Set M) := base_subset_ext0 T _ hbT
  set w := b⁻¹ * (d' 0 - d 0) with hw
  have hwV : w.val ∈ (V.C.base : Set M) := (Substructure.closure_le.mpr subset_rfl)
    (vf_mul_mem_closure' (mem_closure_of_mem (V.inv_mem_base hbV))
      (vf_sub_mem_closure' (mem_closure_of_mem hd'V) (mem_closure_of_mem hdV)))
  have hd'd : d' 0 - d 0 ∈ ooSet := by rw [← neg_sub]; exact neg_mem_ooSet hdd
  have hvw : inD oc w e := inD_of_not_dual hout hd'd
  have hbw : b * w = d' 0 - d 0 := by rw [hw, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
  -- the conditions at `(d, x - w)` and `(d', x)` agree
  have hcond : ∀ x : Fin 1 → VF M,
      (d 0 - b * (x - cst w) 0 - c ∈ mmSet ∧ inD oc ((x - cst w) 0 - a) e) ↔
        (d' 0 - b * x 0 - c ∈ mmSet ∧ inD oc (x 0 - a) e) := by
    intro x
    have e1 : d 0 - b * (x - cst w) 0 - c = d' 0 - b * x 0 - c := by
      show d 0 - b * (x 0 - w) - c = _
      rw [mul_sub, hbw]; ring
    have e2 : (x - cst w) 0 - a = (x 0 - a) - w := by show x 0 - w - a = _; ring
    rw [e1, e2, inD_sub_iff hvw]
  have hgg : funBc T2 V h2V (Setting.Fun.slice (n := 1) (m := 1) T.reduce d' E) =
      Setting.Fun.translate V (cst w) (fun _ => hwV) (funBc T1 V h1V (Setting.Fun.slice (n := 1) (m := 1) T.reduce d E)) := by
    refine Setting.Fun.ext fun x => Agr.eq ?_
    have e1 := funBc_agr h2V (Setting.Fun.slice (n := 1) (m := 1) T.reduce d' E) x
    have e2 := slice_agr (S := T) (n := 1) (m := 1) E d' x
    have e3 : Agr T.hc (Setting.Fun.value V (Setting.Fun.translate V (cst w) (fun _ => hwV)
        (funBc T1 V h1V (Setting.Fun.slice (n := 1) (m := 1) T.reduce d E))) x)
        (Setting.Fun.value V (funBc T1 V h1V (Setting.Fun.slice (n := 1) (m := 1) T.reduce d E)) (x - cst w)) :=
      Setting.Fun.translate_value (S := V) (cst w) (fun _ => hwV) _ x
    have e4 := funBc_agr h1V (Setting.Fun.slice (n := 1) (m := 1) T.reduce d E) (x - cst w)
    have e5 := slice_agr (S := T) (n := 1) (m := 1) E d (x - cst w)
    set Y := Bounded.adjoinPt (V.C.base : Set M) x with hY
    have hBY : (V.C.base : Set M) ⊆ cl Y := fun z hz => subset_cl Y (Or.inl hz)
    have hx : (x 0).val ∈ cl Y := subset_cl Y (coord_mem_adjoinPt x 0)
    have hxw : ((x - cst w) 0).val ∈ cl Y := vf_sub_mem_closure' hx (hBY hwV)
    have hT0 : (T.C.base : Set M) ⊆ cl Y := (base_subset_ext0 T _).trans hBY
    have hA1 : Bounded.adjoinPt (V.C.base : Set M) x ⊆ cl Y := subset_cl Y
    have hA2 : Bounded.adjoinPt (T2.C.base : Set M) x ⊆ cl Y := fun z hz => hA1 (adjoinPt_mono h2V x hz)
    have hA3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d' x) ⊆ cl Y :=
      adjoinPt_sub_cl hT0 _ (pt2_closure (hBY hd'V) hx)
    have hA4 : Bounded.adjoinPt (V.C.base : Set M) (x - cst w) ⊆ cl Y := adjoinPt_sub_cl hBY _ (fin1_closure hxw)
    have hA5 : Bounded.adjoinPt (T1.C.base : Set M) (x - cst w) ⊆ cl Y :=
      fun z hz => hA4 (adjoinPt_mono h1V _ hz)
    have hA6 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d (x - cst w)) ⊆ cl Y :=
      adjoinPt_sub_cl hT0 _ (pt2_closure (hBY hdV) hxw)
    refine agr_via Y hA1 hA1 (fun z hz => Or.inl hz) ?_
    rw [e1.bc_eq hA1 hA2, e2.bc_eq hA2 hA3, e3.bc_eq hA1 hA4, e4.bc_eq hA4 hA5, e5.bc_eq hA5 hA6]
    by_cases h : d' 0 - b * x 0 - c ∈ mmSet ∧ inD oc (x 0 - a) e
    · rw [charFunG_value_one oc he haT hbT hcT heT d' x h.1 h.2,
        charFunG_value_one oc he haT hbT hcT heT d (x - cst w) ((hcond x).mpr h).1 ((hcond x).mpr h).2, map_one, map_one]
    · rw [charFunG_value_zero oc he haT hbT hcT heT d' x h,
        charFunG_value_zero oc he haT hbT hcT heT d (x - cst w) (fun h' => h ((hcond x).mp h')), map_zero, map_zero]
  have hint := congrArg (Setting.Fun.integral V) hgg
  rw [Setting.Fun.integral_translate, funBc_integral, funBc_integral] at hint
  have h1 := pint_agr_slice (S := T) (n := 1) (m := 1) E d
  have h2 := pint_agr_slice (S := T) (n := 1) (m := 1) E d'
  have hmid : Agr T.hc (Setting.Fun.integral T1 (Setting.Fun.slice (n := 1) (m := 1) T.reduce d E))
      (Setting.Fun.integral T2 (Setting.Fun.slice (n := 1) (m := 1) T.reduce d' E)) := by
    refine agr_of_bc_eq h1V h2V (fun z hz => ?_) hint.symm
    refine (ext0_definable T (pt2 d d') z hz).mono ?_
    rintro y (hy | ⟨i, rfl⟩)
    · exact Or.inl (base_subset_ext0 T d hy)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Or.inl ?_
        show (Fin.append d d' (Fin.castAdd 1 j)).val ∈ _
        rw [Fin.append_left]; exact coord_mem_ext0 (S := T) d j
      · refine Or.inr ?_
        show (Fin.append d d' (Fin.natAdd 1 j)).val ∈ _
        rw [Fin.append_right]; exact coord_mem_ext0 (S := T) d' j
  exact (h1.trans hmid (fun z hz => (ext0_definable T d z hz).mono Set.subset_union_left)).trans h2.symm
    (fun z hz => (ext0_definable T d' z hz).mono Set.subset_union_right)

end Outside

section CharKCC

variable {T : Setting M} {a b c e : VF M} (oc : Bool) (he : e ≠ 0) (haT : a.val ∈ (T.C.base : Set M))
  (hbT : b.val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M))

include he haT hbT hcT heT in
/-- The integrand is `𝔐`-invariant in `d`: it represents a function on `VF` with values in `KCC^⋄`. -/
theorem firstInv_charFunG : FirstInv T mmSet (charFunG oc T a b c e he haT hbT hcT heT) := by
  intro d d' x h
  have hiff : d 0 - b * x 0 - c ∈ mmSet ∧ inD oc (x 0 - a) e ↔
      d' 0 - b * x 0 - c ∈ mmSet ∧ inD oc (x 0 - a) e := by
    have h' := sub_mem_mmSet_iff (x := d 0) (y := d' 0) (d := b * x 0 + c) h
    rw [show d 0 - b * x 0 - c = d 0 - (b * x 0 + c) by ring, show d' 0 - b * x 0 - c = d' 0 - (b * x 0 + c) by ring]
    exact and_congr_left' h'
  change Agr T.hc (Setting.Fun.value T _ (pt2 d x)) (Setting.Fun.value T _ (pt2 d' x))
  by_cases hc' : d 0 - b * x 0 - c ∈ mmSet ∧ inD oc (x 0 - a) e
  · rw [charFunG_value_one oc he haT hbT hcT heT d x hc'.1 hc'.2,
      charFunG_value_one oc he haT hbT hcT heT d' x (hiff.mp hc').1 (hiff.mp hc').2]
    exact Agr.one
  · rw [charFunG_value_zero oc he haT hbT hcT heT d x hc',
      charFunG_value_zero oc he haT hbT hcT heT d' x (fun h' => hc' (hiff.mpr h'))]
    exact Agr.zero

/-- The class in `ifn(VF)` of the restriction of `exp(χ_b + θ(c))` to `𝔬(a, γ)`. -/
def charIFnG (oc : Bool) (T : Setting M) (a b c e : VF M) (he : e ≠ 0) (haT : a.val ∈ (T.C.base : Set M))
    (hbT : b.val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M)) (heT : e.val ∈ (T.C.base : Set M)) :
    IFn T 1 :=
  Submodule.Quotient.mk ⟨charFunG oc T a b c e he haT hbT hcT heT, firstInv_charFunG oc he haT hbT hcT heT⟩

include he haT hbT hcT heT in
/-- **Lemma 3.14, inside case**, in `KCC^⋄`:
`∫_{𝔬(a, γ)} exp(χ_b(x) + θ(c)) = vol(𝔬(a, γ)) exp(χ_b(a) + θ(c))` when `v(b) ≥ -γ`. -/
theorem lemma_3_14G_inside_KCC (hin : dualD oc b e) :
    integralIFn T 1 (charIFnG oc T a b c e he haT hbT hcT heT) =
      toKCC T (volG oc T e he heT) *
        kccExp T (a * b + c) (abc_mem haT hbT hcT) := by
  rw [charIFnG, integralIFn_mk, toKCC, RingHom.comp_apply, kccExp, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  rw [FnOmega.mul_val, algebraMap_val]
  show leb (charFunG oc T a b c e he haT hbT hcT heT) = _
  rw [lemma_3_14G_inside oc he haT hbT hcT heT hin, starFun_smul_left, starFun_mm_left _ (ecFun_inv _ _)]

include he haT hbT hcT heT in
/-- **Lemma 3.14, outside case**, in `KCC^⋄`: the integral is `0` when `v(b) < -γ`. -/
theorem lemma_3_14G_outside_KCC (hout : ¬ dualD oc b e) :
    integralIFn T 1 (charIFnG oc T a b c e he haT hbT hcT heT) = 0 := by
  rw [charIFnG, integralIFn_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (lemma_3_14G_outside oc he haT hbT hcT heT hout)

end CharKCC

end FourierSection3.Bdd
