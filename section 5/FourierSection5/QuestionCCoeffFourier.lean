import FourierSection5.QuestionCCoeffDefs

/-!
# Fourier transforms of families of distributions

A joint presentation of the input slices gives a joint presentation of the Fourier
slices. The radius map changes the two radius coordinates and keeps the other
parameters fixed.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct DiamondIntegral.Section6.DiamondGrothendieck
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open scoped BigOperators

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private abbrev Base (S : Setting M) : Set M := S.C.base
private abbrev Pt (M : Type) [LRV.Structure M] (n : ℕ) := Fin n → VF M
local notation "G" => ModelValueGroup M

variable {S T : Setting M} {l k n m : ℕ} {W : Set (Pt M l)}

/-- The setting naming the coefficients and radii together is contained in the
setting obtained by naming the coefficients first and then the radii. -/
private theorem coeff_base_le_sce (S : Setting M) (c : Pt M k) (r e : VF M) :
    Base (ext0 S (Fin.append c (pt2 r e))) ⊆ Base (sce (ext0 S c) r e) := by
  have h := base_subset_ext0 (ext0 S c) (pt2 r e)
  refine reduce_extendVF_le S _ _ ((base_subset_ext0 S c).trans h) ?_
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact h (coord_mem_ext0 (S := S) c j)
  · rw [Fin.append_right]
    exact coord_mem_ext0 (S := ext0 S c) (pt2 r e) j

/-- Apply the Fourier radius map to the radius coordinates of a joint parameter tuple. -/
private def coeff_fourierRadiiMap (S : Setting M) (k : ℕ) :
    Bounded.PullMap (Base S) (k + 2) (k + 2) where
  θ a := Fin.append (a ∘ Fin.castAdd 2) ((fourierRadiiMap S).θ (a ∘ Fin.natAdd k))
  codes z := Fin.append (z ∘ Fin.castAdd 2) ((fourierRadiiMap S).codes (z ∘ Fin.natAdd k))
  codes_def i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, Function.comp_apply] using
        (Set.DefinableFun.proj LRV (A := Base S) (i := Fin.castAdd 2 j))
    · simpa only [Fin.append_right] using
        ((fourierRadiiMap S).codes_def j).comp
          (g := fun z : Fin (k + 2) → M => z ∘ Fin.natAdd k)
          (fun _ => Set.DefinableFun.proj LRV)
  codes_eq a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.append _ _ (Fin.castAdd 2 j) = (Fin.append _ _ (Fin.castAdd 2 j) : VF M).val
      rw [Fin.append_left, Fin.append_left]
      rfl
    · change Fin.append _ _ (Fin.natAdd k j) = (Fin.append _ _ (Fin.natAdd k j) : VF M).val
      rw [Fin.append_right, Fin.append_right]
      exact congrFun ((fourierRadiiMap S).codes_eq (a ∘ Fin.natAdd k)) j

private theorem coeff_fourierRadiiMap_apply (c : Pt M k) (r e : VF M) :
    (coeff_fourierRadiiMap S k).θ (Fin.append c (pt2 r e)) =
      Fin.append c (pt2 (fr r e) r⁻¹) := by
  dsimp [coeff_fourierRadiiMap]
  rw [show Fin.append c (pt2 r e) ∘ Fin.castAdd 2 = c from funext (Fin.append_left c _),
    show Fin.append c (pt2 r e) ∘ Fin.natAdd k = pt2 r e from funext (Fin.append_right c _)]
  rfl

private theorem coeff_fourierRadiiMap_mem (S : Setting M) (a : coeffRadii M k) :
    (coeff_fourierRadiiMap S k).θ a.val ∈ coeffRadii M k := by
  simpa only [coeff_fourierRadiiMap, coeffRadii, Radii, Set.mem_ofPred_eq, Fin.append_right] using
    (fourierRadiiMap_mem S ⟨a.val ∘ Fin.natAdd k, a.property⟩)

/-- Pull back the presentation to the input radii for the Fourier transform. -/
private def coeff_fourierInput (R : RepFam S (coeffRadii M k) n) :
    RepFam S (coeffRadii M k) n :=
  R.pullback (coeff_fourierRadiiMap S k) (coeff_fourierRadiiMap_mem S)

private theorem coeff_fourierIFn_indBall_eq_twist (a : Pt M n) (c : VF M) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ Base T) (hcT : c.val ∈ Base T) :
    fourierIFn T n (indBall T a c hc ha hcT) =
      toKCC T (oPow' T n c hc hcT) • twistIFn T a ha (cBox T c⁻¹ (inv_ne_zero hc) (base_inv hcT)) := by
  refine ifn_ext fun y => ?_
  rw [valueKCC_fourierIFn, ifnBc_indBall, valueKCC_kccSmul, kccBc_oPow', valueKCC_twistIFn]
  by_cases hy : InBox c⁻¹ y
  · rw [fourierAt_indBall_in _ _ _ _ _ _ _ ((inBox_inv_iff c hc y).mp hy)]
    erw [valueKCC_cBox_mem (T := T) _ (inv_ne_zero hc) (base_inv hcT) y hy, mul_one]
    exact congrArg (fun z => toKCC _ (oPow' _ n c hc ((base_subset_ext0 T y) hcT)) * z)
      (kccExp_congr _ (zero_add _))
  · rw [fourierAt_indBall_out _ _ _ _ _ _ _ (fun h => hy ((inBox_inv_iff c hc y).mpr h))]
    erw [valueKCC_cBox_not_mem (T := T) _ (inv_ne_zero hc) (base_inv hcT) y hy, mul_zero, mul_zero]

private theorem coeff_fourierDist_fam_valAt_formula (D : Dist S n) (hST : Base S ⊆ Base T)
    (c e : VF M) (hc : c ≠ 0) (he : e ≠ 0) (hcT : c.val ∈ Base T)
    (heT : e.val ∈ Base T) (a : Pt M n) (ha : ∀ i, (a i).val ∈ Base T) :
    valAt (ifnBc (sce_le hST hcT heT) ((fourierDist D).fam c e hc he)) a ha =
      if InBox e a then
        toKCC T (cPow T n (fr c e) (fr_ne_zero hc he) (fr_mem hcT heT) * oPow' T n c hc hcT) *
          fourierAt T a ha (ifnBc (sce_le hST (fr_mem hcT heT) (base_inv hcT))
            (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc)))
      else 0 := by
  by_cases hbox : InBox e a
  · rw [ite_eq_left hbox]
    change valAt (ifnBc (sce_le hST hcT heT) (pieceFam hc he (fourierPiece D c e hc he))) a ha = _
    let f := ifnBc (sce_le hST (fr_mem hcT heT) (base_inv hcT))
      (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc))
    have htw := twistIFn_of_vanish a ha f c⁻¹ (inv_ne_zero hc) (base_inv hcT)
      (fun y hy => by
        dsimp only [f]
        rw [valueKCC_ifnBc]
        erw [D.vanish _ _ _ _ _ hy, map_zero])
    rw [valAt_pieceFam hST hc he hcT heT _ a ha hbox, integral_fourierPiece D T hST c e hc he hcT heT]
    change _ * integralIFn T n (mulIFn T n (fourierIFn T n f) (indBall T a c hc ha hcT)) = _
    rw [← integral_mul_fourier, coeff_fourierIFn_indBall_eq_twist, mulIFn_kccSmul_right', integralIFn_smul]
    erw [← htw]
    rw [map_mul, mul_assoc]
    rfl
  · rw [ite_eq_right hbox, valAt_ifnBc_of_zero _ ((fourierDist D).vanish c e hc he a hbox)]

private theorem coeff_fourierDist_fam_of_lastSlice (D : Dist S n) (c e : VF M)
    (hc : c ≠ 0) (he : e ≠ 0) (F : IRep (sce S c e) n)
    (hF : (Submodule.Quotient.mk F : IFn (sce S c e) n) =
      ifnBc (sce_le (base_subset_ext0 S (pt2 c e)) (fr_mem (c_mem_sce S c e) (e_mem_sce S c e))
        (base_inv (c_mem_sce S c e))) (D.fam (fr c e) c⁻¹ (fr_ne_zero hc he) (inv_ne_zero hc)))
    (H : (sce S c e).Fun (1 + n))
    (hslice : ∀ b : Pt M n,
      let T := sce S c e
      let U := ext0 T b
      let hTU := base_subset_ext0 T b
      lastSlice T H b = if InBox e b then
        (cPow U n (fr c e) (fr_ne_zero hc he) (fr_mem (hTU (c_mem_sce S c e)) (hTU (e_mem_sce S c e))) *
          oPow' U n c hc (hTU (c_mem_sce S c e))) •
        leb (twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU F.1))
      else 0) :
    ∃ hH : FirstInv (sce S c e) mmSet H,
      (Submodule.Quotient.mk (⟨H, hH⟩ : IRep (sce S c e) n) : IFn (sce S c e) n) =
        (fourierDist D).fam c e hc he := by
  let T := sce S c e
  have hH : FirstInv T mmSet H := by
    refine (firstInv_iff_lastSlice _ _).mpr fun b => ?_
    rw [hslice b]
    split_ifs
    · exact Inv.smul _ (leb_inv (firstInv_twist _ _ (firstInv_funBc _ F.2)))
    · exact inv_zero _
  refine ⟨hH, ifn_ext fun b => ?_⟩
  let U := ext0 T b
  let hTU := base_subset_ext0 T b
  let hST := base_subset_ext0 S (pt2 c e)
  let h₀ := sce_le hST (fr_mem (c_mem_sce S c e) (e_mem_sce S c e)) (base_inv (c_mem_sce S c e))
  let q := cPow U n (fr c e) (fr_ne_zero hc he) (fr_mem (hTU (c_mem_sce S c e))
      (hTU (e_mem_sce S c e))) * oPow' U n c hc (hTU (c_mem_sce S c e))
  let z : FnOmega U := ⟨leb (twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU F.1)),
    leb_inv (firstInv_twist _ _ (firstInv_funBc hTU F.2))⟩
  rw [valueKCC_mk, kccAt, valueKCC_eq_valAt ((fourierDist D).fam c e hc he),
    coeff_fourierDist_fam_valAt_formula D (hST.trans hTU) c e hc he (hTU (c_mem_sce S c e))
      (hTU (e_mem_sce S c e)) b (coord_mem_ext0 (S := T) b)]
  by_cases hb : InBox e b
  · rw [ite_eq_left hb, ← ifnBc_ifnBc h₀ hTU, ← hF, ifnBc_mk, fourierAt_mk]
    have hsub : (⟨lastSlice T H b, (firstInv_iff_lastSlice mmSet H).mp hH b⟩ : FnOmega U) = q • z :=
      Subtype.ext (show lastSlice T H b = q • z.1 from by
        simpa only [ite_eq_left hb] using hslice b)
    rw [hsub, Algebra.smul_def, map_mul]
    rfl
  · rw [ite_eq_right hb]
    have hsub : (⟨lastSlice T H b, (firstInv_iff_lastSlice mmSet H).mp hH b⟩ : FnOmega U) = 0 :=
      Subtype.ext (show lastSlice T H b = (0 : U.Fun 1) from by
        simpa only [ite_eq_right hb] using hslice b)
    rw [hsub, map_zero]

private theorem coeff_phaseLastSlice (K : T.Fun ((1 + n) + n)) (f : T.Fun (1 + n))
    (B : VFObject (M := M) (Base T) n) (hB : IsPlain B) (b : Pt M n)
    (hK : ∀ (d : Pt M 1) (y : Pt M n),
      Agr T.hc (Setting.Fun.value T K (Fin.append (Fin.append d b) y))
        (Setting.Fun.value T (prodFun T f (indFun T B))
          (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b))) :
    lastSlice T (Setting.Fun.pint T K) b =
      if MemObj B b then
        leb (twist (ext0 T b) b (coord_mem_ext0 (S := T) b)
          (funBc T (ext0 T b) (base_subset_ext0 T b) f))
      else 0 := by
  let U := ext0 T b
  let hTU := base_subset_ext0 T b
  let g := twist U b (coord_mem_ext0 (S := T) b) (funBc T U hTU f)
  have hv (d : Pt M 1) (y : Pt M n) :
      Agr T.hc (Setting.Fun.value T K (Fin.append (Fin.append d b) y))
        (Setting.Fun.value U (if MemObj B b then g else 0) (Fin.append d y)) := by
    let Y := Bounded.adjoinPt (Base U) (Fin.append d y)
    let w := Bounded.radPt (d 0 - ∑ i, b i * y i) y
    have hU : Base U ⊆ cl Y := fun x hx => subset_cl Y (Or.inl hx)
    have hd (i : Fin 1) : (d i).val ∈ cl Y :=
      subset_cl Y (adjoinPt_append_left d y (coord_mem_adjoinPt d i))
    have hy (i : Fin n) : (y i).val ∈ cl Y :=
      subset_cl Y (adjoinPt_append_right d y (coord_mem_adjoinPt y i))
    have hb (i : Fin n) : (b i).val ∈ cl Y := hU (coord_mem_ext0 (S := T) b i)
    have hshift : (d 0 - ∑ i, b i * y i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
      (vf_sum_mem_closure Finset.univ (fun i => b i * y i) (hU (hTU T.zero_mem_base))
        (fun i _ => Bounded.vf_mul_mem_closure (hb i) (hy i)))
    have hw (i : Fin (1 + n)) : (w i).val ∈ cl Y :=
      append_closure (fin1_closure hshift) hy i
    have hL := adjoinPt_sub_cl (hTU.trans hU) _ (append_closure (append_closure hd hb) hy)
    have hP := adjoinPt_sub_cl (hTU.trans hU) _ (append_closure hw hb)
    have hW := adjoinPt_sub_cl hU w hw
    refine agr_via Y hL (subset_cl Y) (fun _ hx => Or.inr hx) ?_
    rw [(hK d y).bc_eq hL hP, prodFun_value, map_mul]
    by_cases hmem : MemObj B b
    · rw [ite_eq_left hmem, indFun_value_mem _ hB b hmem, map_one, map_one, mul_one]
      have ht := twist_value b (coord_mem_ext0 (S := T) b) (funBc T U hTU f) d y
      change Agr T.hc (Setting.Fun.value U g (Fin.append d y))
        (Setting.Fun.value U (funBc T U hTU f) w) at ht
      rw [ht.bc_eq (subset_cl Y) hW, funBc_value, baseChangeKRC_baseChangeKRC,
        baseChangeKRC_baseChangeKRC]
    · rw [ite_eq_right hmem, indFun_value_not_mem _ b hmem, map_zero, map_zero, mul_zero,
        Setting.Fun.value_zero, map_zero]
  have h := lastSlice_pint_of_agr K b (if MemObj B b then g else 0) hv
  by_cases hmem : MemObj B b
  · simpa only [ite_eq_left hmem] using h
  · have hzero : leb (0 : U.Fun (1 + n)) = 0 := rfl
    rw [ite_eq_right hmem, hzero] at h
    simpa only [ite_eq_right hmem] using h

private theorem RepFam.coeff_smulObj_fun {d : ℕ} (U : ObjFam S W d) (R : RepFam S W n)
    (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    let f : T.Fun (1 + n) := Quotient.mk _ (R.repAt a T h)
    (Quotient.mk _ ((R.smulObj U).repAt a T h) : T.Fun (1 + n)) = classKR T (U.over a T h) • f := by
  refine Setting.Fun.ext fun x => ?_
  let f : T.Fun (1 + n) := Quotient.mk _ (R.repAt a T h)
  refine Eq.trans ?_ (smul_value (classKR T (U.over a T h)) f x).symm
  change ((R.smulObj U).repAt a T h).value T.hc G x =
    toPt T x (classKR T (U.over a T h)) * (R.repAt a T h).value T.hc G x
  rw [RepFam.repAt_smulObj]
  exact smulRep_value T _ _ x

private theorem coeff_classKR_over_base {d : ℕ} (U : ObjFam S W d) (a : W)
    {T V : Setting M} (hT : Base (ext0 S a.val) ⊆ Base T) (hTV : Base T ⊆ Base V) :
    Bounded.baseChangeKRC T.hc G hTV (classKR T (U.over a T hT)) =
      classKR V (U.over a V (hT.trans hTV)) := by
  simp only [classKR, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls, ObjFam.over, Bounded.extObj_comp]

private theorem coeff_classKR_product {j : ℕ} (X : VFObject (M := M) (Base T) k)
    (Y : VFObject (M := M) (Base T) j) :
    classKR T (VFObject.product T.hc X Y) = classKR T X * classKR T Y := by
  change Bounded.toKRC T.hc G _ (ringClass G T.hc (Bounded.pointObject T.hc _) (VFObject.product T.hc X Y)) = _
  rw [ringClass_product, map_mul]
  rfl


section Phase

private abbrev coeff_phaseInput (n j : ℕ) := ((1 + n) + n) + j
private abbrev coeff_phaseSource (n j : ℕ) := ((1 + n) + j) + n

private abbrev coeff_idxD (n j : ℕ) : Fin (coeff_phaseInput n j) :=
  Fin.castAdd j (Fin.castAdd n (Fin.castAdd n 0))

private abbrev coeff_idxB {n j : ℕ} (i : Fin n) : Fin (coeff_phaseInput n j) :=
  Fin.castAdd j (Fin.castAdd n (Fin.natAdd 1 i))

private abbrev coeff_idxY {n j : ℕ} (i : Fin n) : Fin (coeff_phaseInput n j) :=
  Fin.castAdd j (Fin.natAdd (1 + n) i)

private abbrev coeff_idxZ {n j : ℕ} (i : Fin j) : Fin (coeff_phaseInput n j) :=
  Fin.natAdd ((1 + n) + n) i

private def coeff_phasePt {n j : ℕ} (p : Pt M (coeff_phaseInput n j)) : Pt M (coeff_phaseSource n j) :=
  Fin.append (Fin.append
    (Bounded.radPt (p (coeff_idxD n j) - ∑ i, p (coeff_idxB i) * p (coeff_idxY i))
      (p ∘ coeff_idxY)) (p ∘ coeff_idxZ)) (p ∘ coeff_idxB)

private theorem coeff_phasePt_append {n j : ℕ} (d : Pt M 1) (b y : Pt M n) (z : Pt M j) :
    coeff_phasePt (Fin.append (Fin.append (Fin.append d b) y) z) =
      Fin.append (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) z) b := by
  simp [coeff_phasePt, Function.comp_def, Fin.append_left, Fin.append_right]

/-- The value of a phase fibre agrees with the value of the original fibre at the
translated point, with the auxiliary coordinates moved past the frequency block. -/
private theorem coeff_phase_value {j : ℕ} (F : ObjFam S W (coeff_phaseSource n j))
    (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T)
    (d : Pt M 1) (b y : Pt M n) :
    Agr T.hc
      (Bounded.valueAt T.hc G (n := (1 + n) + n) (k := j)
        (F.phase.over a T h) (Fin.append (Fin.append d b) y))
      (Bounded.valueAt T.hc G (n := (1 + n) + n) (k := j)
        (Bounded.permObj (shuffle (1 + n) j n 0) (F.over a T h))
        (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b)) := by
  let p := Fin.append (Fin.append d b) y
  let t := Bounded.radPt (d 0 - ∑ i, b i * y i) y
  let q := Fin.append t b
  let Y := Bounded.adjoinPt (Base T) p
  have hT : Base T ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hd : ∀ i, (d i).val ∈ cl Y := fun i =>
    subset_cl Y (adjoinPt_append_left _ y (adjoinPt_append_left d b (coord_mem_adjoinPt d i)))
  have hb : ∀ i, (b i).val ∈ cl Y := fun i =>
    subset_cl Y (adjoinPt_append_left _ y (adjoinPt_append_right d b (coord_mem_adjoinPt b i)))
  have hy : ∀ i, (y i).val ∈ cl Y := fun i =>
    subset_cl Y (adjoinPt_append_right (Fin.append d b) y (coord_mem_adjoinPt y i))
  have hw : (d 0 - ∑ i, b i * y i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
    (vf_sum_mem_closure Finset.univ (fun i => b i * y i) (hT T.zero_mem_base)
      (fun i _ => Bounded.vf_mul_mem_closure (hb i) (hy i)))
  have hq : Bounded.adjoinPt (Base T) q ⊆ cl Y :=
    adjoinPt_sub_cl hT _ (append_closure (append_closure (fin1_closure hw) hy) hb)
  have e (z : Pt M j) :
      Fin.append (Fin.append a.val (Fin.append p z) ∘ Fin.castAdd (coeff_phaseInput n j))
        (coeff_phasePt (Fin.append a.val (Fin.append p z) ∘ Fin.natAdd l)) =
      Fin.append a.val (Fin.append q z ∘ shuffle (1 + n) j n 0) := by
    rw [show Fin.append a.val (Fin.append p z) ∘ Fin.castAdd (coeff_phaseInput n j) = a.val
          from funext (Fin.append_left a.val _),
        show Fin.append a.val (Fin.append p z) ∘ Fin.natAdd l = Fin.append p z
          from funext (Fin.append_right a.val _)]
    congr 1
    rw [show p = Fin.append (Fin.append d b) y from rfl, coeff_phasePt_append]
    simpa only [append_elim0] using (append_shuffle t b z (Fin.elim0 : Pt M 0)).symm
  let L := Bounded.extObj (subset_cl Y) (Bounded.fibreObject (F.phase.over a T h) p)
  let R := Bounded.extObj hq (Bounded.fibreObject
    (Bounded.permObj (shuffle (1 + n) j n 0) (F.over a T h)) q)
  have hObj : L = R := by
    refine Bounded.obj_ext rfl (fun w => ?_) (fun w hL hR => ?_)
    · change (Fin.append (Fin.append a.val (Fin.append p w.1) ∘ Fin.castAdd (coeff_phaseInput n j))
        (coeff_phasePt (Fin.append a.val (Fin.append p w.1) ∘ Fin.natAdd l)), w.2) ∈
          F.X.carrier.carrier ↔
        (Fin.append a.val (Fin.append q w.1 ∘ shuffle (1 + n) j n 0), w.2) ∈ F.X.carrier.carrier
      rw [e w.1]
    · exact congrArg (gammaMapValue F.X.form) (Subtype.ext (Prod.ext (e w.1) rfl))
  refine agr_via Y (subset_cl Y) hq (fun c hc => Or.inl hc) ?_
  simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
  exact congrArg (fun X : VFObject (M := M) (cl Y) j =>
    Bounded.toKRC T.hc G _ (Bounded.cls T.hc X)) hObj

/-- Apply the phase translation and retain both the frequency and the integration
coordinates as function coordinates. -/
private def coeff_phaseFamily (B : ObjFam S W n) (R : RepFam S W n) : RepFam S W (n + n) :=
  let term (X : Σ j : ℕ, ObjFam S W ((1 + n) + j)) :
      Σ j : ℕ, ObjFam S W ((1 + (n + n)) + j) :=
    ⟨X.1, ((X.2.product B).phase).reindex (liftEquiv (finCongr (Nat.add_assoc 1 n n)) X.1)⟩
  ⟨R.pos.map term, R.neg.map term⟩

private def coeff_phaseRep (B : ObjFam S W n) (R : RepFam S W n)
    (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    Bounded.Rep (Base T) ((1 + n) + n) :=
  let term (X : Σ j : ℕ, ObjFam S W ((1 + n) + j)) :
      Bounded.HomRep (Base T) ((1 + n) + n) :=
    ⟨X.1, ((X.2.product B).phase).over a T h⟩
  ⟨R.pos.map term, R.neg.map term⟩

private theorem coeff_phaseIntegral_repAt (B : ObjFam S W n) (R : RepFam S W n)
    (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) :
    ((coeff_phaseFamily B R).pint).repAt a T h = (coeff_phaseRep B R a T h).pint := by
  rw [RepFam.repAt_pint]
  congr 1
  simp only [coeff_phaseFamily, coeff_phaseRep, RepFam.repAt, reindexRep, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro X _
  all_goals
    simp only [Function.comp_apply, reindexHom, ObjFam.reindex_over, Bounded.permObj_trans]
    congr 1
    have hσ : (liftEquiv (finCongr (Nat.add_assoc 1 n n)) X.1).trans
        (liftEquiv (finCongr (Nat.add_assoc 1 n n).symm) X.1) = finCongr rfl :=
      Equiv.ext fun i => Fin.ext (by simp [liftEquiv_finCongr_val])
    rw [hσ, Bounded.permObj_finCongr]

private theorem coeff_phaseRep_value (B : ObjFam S W n) (R : RepFam S W n)
    (a : W) (T : Setting M) (h : Base (ext0 S a.val) ⊆ Base T) (d : Pt M 1) (b y : Pt M n) :
    Agr T.hc ((coeff_phaseRep B R a T h).value T.hc G (Fin.append (Fin.append d b) y))
      ((prodRep T (R.repAt a T h) ⟨[⟨0, B.over a T h⟩], []⟩).value T.hc G
        (Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b)) := by
  let p := Fin.append (Fin.append d b) y
  let q := Fin.append (Bounded.radPt (d 0 - ∑ i, b i * y i) y) b
  let specialize (X : Σ j : ℕ, ObjFam S W ((1 + n) + j)) : Bounded.HomRep (Base T) (1 + n) :=
    ⟨X.1, X.2.over a T h⟩
  have hList (L : List (Σ j : ℕ, ObjFam S W ((1 + n) + j))) :
      Agr T.hc (L.map (fun X => Bounded.valueAt T.hc G (n := (1 + n) + n) (k := X.1)
          (((X.2.product B).phase).over a T h) p)).sum
        (((prodList T (L.map specialize) [⟨0, B.over a T h⟩]).map
          (fun X => Bounded.valueAt T.hc G X.2 q)).sum) := by
    induction L with
    | nil => exact Agr.zero
    | cons X L ih =>
      simp only [List.map_cons, prodList, List.flatMap_cons,
        List.map_nil, List.sum_cons]
      have hTerm := coeff_phase_value (X.2.product B) a T h d b y
      rw [ObjFam.product_over] at hTerm
      exact hTerm.add ih
  simp only [coeff_phaseRep, RepFam.repAt, Bounded.Rep.value, List.map_map, prodRep,
    show ∀ L : List (Bounded.HomRep (Base T) (1 + n)), prodList T L ([] :
      List (Bounded.HomRep (Base T) n)) = [] from fun L => by simp [prodList],
    List.append_nil, List.nil_append]
  exact (hList R.pos).sub (hList R.neg)

end Phase

section RadiusBoxes

private def coeff_radiusBoxMap (S : Setting M) (p : Bounded.VExpr l) :
    Bounded.PullMap (Base S) l 1 where
  θ a _ := p.eval a
  codes z _ := p.code z
  codes_def _ := p.code_definable _
  codes_eq a := funext fun _ => p.code_vfValues a

private def coeff_radiusCoordMap (S : Setting M) (k : ℕ) (i : Fin 2) :
    Bounded.PullMap (Base S) (k + 2) 1 :=
  coeff_radiusBoxMap S (.var (Fin.natAdd k i))

private def coeff_inverseFourierRadius (S : Setting M) (k : ℕ) :
    Bounded.PullMap (Base S) (k + 2) 1 :=
  let r : Bounded.VExpr (k + 2) := .inv (.var (Fin.natAdd k 0))
  let e : Bounded.VExpr (k + 2) := .inv (.var (Fin.natAdd k 1))
  coeff_radiusBoxMap S (.inv (.ite e r r e))

private theorem coeff_inverseFourierRadius_apply (a : Pt M (k + 2)) :
    (coeff_inverseFourierRadius S k).θ a 0 = (fr (a (Fin.natAdd k 0)) (a (Fin.natAdd k 1)))⁻¹ := by
  simp only [coeff_inverseFourierRadius, coeff_radiusBoxMap, Bounded.VExpr.eval, fr, minPt,
    DiamondIntegral.Section7.Lemma720.vfValue_le_iff modelValued_compatible]

private theorem coeff_inverseFourierRadius_ne_zero (S : Setting M) (a : coeffRadii M k) :
    (coeff_inverseFourierRadius S k).θ a.val 0 ≠ 0 := by
  rw [coeff_inverseFourierRadius_apply]
  exact inv_ne_zero (fr_ne_zero a.property.1 a.property.2)

private theorem coeff_innerRadius_ne_zero (S : Setting M) (a : coeffRadii M k) :
    (coeff_radiusCoordMap S k 0).θ a.val 0 ≠ 0 :=
  a.property.1

private theorem coeff_outerRadius_ne_zero (S : Setting M) (a : coeffRadii M k) :
    (coeff_radiusCoordMap S k 1).θ a.val 0 ≠ 0 :=
  a.property.2

/-- The closed frequency box at the output radius. -/
private def coeff_fourierOutputBox (S : Setting M) (k n : ℕ) : ObjFam S (coeffRadii M k) n :=
  radiusBoxFamily true (coeff_radiusCoordMap S k 1) (coeff_outerRadius_ne_zero S) n

/-- The product of the closed and open boxes supplying the two volume factors. -/
private def coeff_fourierVolume (S : Setting M) (k n : ℕ) : ObjFam S (coeffRadii M k) (n + n) :=
  (radiusBoxFamily true (coeff_inverseFourierRadius S k) (coeff_inverseFourierRadius_ne_zero S) n).product
    (radiusBoxFamily false (coeff_radiusCoordMap S k 0) (coeff_innerRadius_ne_zero S) n)

private theorem coeff_fourierVolume_class (c : Pt M k) (r e : VF M) (hr : r ≠ 0) (he : e ≠ 0)
    (h : Base (ext0 S (coeffRadiiPt c r e hr he).val) ⊆ Base T)
    (hrT : r.val ∈ Base T) (heT : e.val ∈ Base T) :
    classKR T ((coeff_fourierVolume S k n).over (coeffRadiiPt c r e hr he) T h) =
      cPow T n (fr r e) (fr_ne_zero hr he) (fr_mem hrT heT) * oPow' T n r hr hrT := by
  let a := coeffRadiiPt c r e hr he
  have hθ : (coeff_inverseFourierRadius S k).θ a.val 0 = (fr r e)⁻¹ := by
    rw [coeff_inverseFourierRadius_apply]
    change (fr (Fin.append c (pt2 r e) (Fin.natAdd k 0))
      (Fin.append c (pt2 r e) (Fin.natAdd k 1)))⁻¹ = _
    rw [Fin.append_right, Fin.append_right]
    rfl
  have hInv : ((coeff_inverseFourierRadius S k).θ a.val 0).val ∈ Base T := hθ ▸ base_inv (fr_mem hrT heT)
  have hθ₀ : (coeff_radiusCoordMap S k 0).θ a.val 0 = r := Fin.append_right _ _ _
  have h₀ : ((coeff_radiusCoordMap S k 0).θ a.val 0).val ∈ Base T := hθ₀ ▸ hrT
  have hvol (oc : Bool) {x y : VF M} (hxy : x = y) (hx : x ≠ 0) (hy : y ≠ 0)
      (hxT : x.val ∈ Base T) (hyT : y.val ∈ Base T) :
      volG oc T x hx hxT = volG oc T y hy hyT := by
    subst y
    rfl
  unfold coeff_fourierVolume
  rw [ObjFam.product_over, coeff_classKR_product]
  apply congrArg₂ (· * ·)
  · exact (classKR_radiusBoxFamily true _ _ n a T h hInv).trans
      ((congrArg (fun z : KR T => z ^ n) (hvol true hθ _ _ _ _)).trans
        (cPow_eq_volG_pow T (fr r e) (fr_ne_zero hr he) (fr_mem hrT heT) n).symm)
  · exact (classKR_radiusBoxFamily false _ _ n a T h h₀).trans
      ((congrArg (fun z : KR T => z ^ n) (hvol false hθ₀ _ _ _ _)).trans
        (oPow'_eq_volG_pow T r hr hrT n).symm)

end RadiusBoxes

set_option maxHeartbeats 1600000 in
/-- The Fourier slices of a family of distributions admit one finite signed
presentation over the parameter tuples and the two radius codes. -/
theorem JointSlices.fourier {D : ∀ c : Fin k → VF M, Dist (ext0 S c) n} (h : JointSlices S D) :
    JointSlices S (fun c => fourierDist (D c)) := by
  obtain ⟨R, hR⟩ := h
  let R' := coeff_fourierInput R
  let B := coeff_fourierOutputBox S k n
  let J := (coeff_phaseFamily B R').pint
  let C := coeff_fourierVolume S k n
  refine ⟨J.smulObj C, fun c r e hr he => ?_⟩
  let a := coeffRadiiPt c r e hr he
  let S' := ext0 S c
  let T := sce S' r e
  let hT : Base (ext0 S a.val) ⊆ Base T := coeff_base_le_sce S c r e
  let hInputT : Base (sce S' (fr r e) r⁻¹) ⊆ Base T := sce_le (base_subset_ext0 S' (pt2 r e))
    (fr_mem (c_mem_sce S' r e) (e_mem_sce S' r e)) (base_inv (c_mem_sce S' r e))
  refine ⟨hT, ?_⟩
  obtain ⟨hIn, hPresent⟩ := hR c (fr r e) r⁻¹ (fr_ne_zero hr he) (inv_ne_zero hr)
  have hInput : R'.Presents a T hT
      (ifnBc hInputT ((D c).fam (fr r e) r⁻¹ (fr_ne_zero hr he) (inv_ne_zero hr))) := by
    apply RepFam.pullback_presents
    have hMap : (⟨(coeff_fourierRadiiMap S k).θ a.val, coeff_fourierRadiiMap_mem S a⟩ :
        coeffRadii M k) = coeffRadiiPt c (fr r e) r⁻¹ (fr_ne_zero hr he) (inv_ne_zero hr) :=
      Subtype.ext (coeff_fourierRadiiMap_apply c r e)
    have hPresentAt (p : coeffRadii M k)
        (hp : p = coeffRadiiPt c (fr r e) r⁻¹ (fr_ne_zero hr he) (inv_ne_zero hr))
        (hBase : Base (ext0 S p.val) ⊆ Base T) :
        R.Presents p T hBase
          (ifnBc hInputT ((D c).fam (fr r e) r⁻¹ (fr_ne_zero hr he) (inv_ne_zero hr))) := by
      subst p
      exact R.presents_bc _ (sce S' (fr r e) r⁻¹) T hIn hInputT
        ((D c).fam (fr r e) r⁻¹ (fr_ne_zero hr he) (inv_ne_zero hr)) hPresent
    exact hPresentAt _ hMap _
  obtain ⟨hf, hfq⟩ := hInput
  let f : T.Fun (1 + n) := Quotient.mk _ (R'.repAt a T hT)
  let F : IRep T n := ⟨f, hf⟩
  apply coeff_fourierDist_fam_of_lastSlice (D c) r e hr he F hfq
  intro b
  let H : T.Fun (1 + n) := Quotient.mk _ (J.repAt a T hT)
  let K : T.Fun ((1 + n) + n) := Quotient.mk _ (coeff_phaseRep B R' a T hT)
  have hH : H = Setting.Fun.pint T K :=
    congrArg (fun P : Bounded.Rep (Base T) (1 + n) => (Quotient.mk _ P : T.Fun (1 + n)))
      (coeff_phaseIntegral_repAt B R' a T hT)
  have hB := radiusBoxFamily_isPlain true (coeff_radiusCoordMap S k 1)
    (coeff_outerRadius_ne_zero S) n a T hT
  have hMem : MemObj (B.over a T hT) b ↔ InBox e b := by
    have hθ : (coeff_radiusCoordMap S k 1).θ a.val 0 = e := Fin.append_right _ _ _
    apply (radiusBoxFamily_memObj true (coeff_radiusCoordMap S k 1)
      (coeff_outerRadius_ne_zero S) n a T hT b).trans
    rw [hθ]
    rfl
  have hPhase := coeff_phaseLastSlice K f (B.over a T hT) hB b
    (fun d y => coeff_phaseRep_value B R' a T hT d b y)
  have hScale := J.coeff_smulObj_fun C a T hT
  let hTU := base_subset_ext0 T b
  have hC := (coeff_classKR_over_base C a hT hTU).trans
    (coeff_fourierVolume_class (n := n) c r e hr he (hT.trans hTU)
      (hTU (c_mem_sce S' r e)) (hTU (e_mem_sce S' r e)))
  change lastSlice T (Quotient.mk _ ((J.smulObj C).repAt a T hT)) b = _
  refine (congrArg (fun z : T.Fun (1 + n) => lastSlice T z b) hScale).trans
    ((lastSlice_smul (classKR T (C.over a T hT)) H b).trans ?_)
  rw [hC, hH, hPhase]
  by_cases hb : InBox e b
  · rw [ite_eq_left (hMem.mpr hb), ite_eq_left hb]
    rfl
  · rw [ite_eq_right (fun h => hb (hMem.mp h)), ite_eq_right hb]
    exact smul_zero _

end FourierSection5.Bdd

set_option pp.fullNames true

#print axioms FourierSection5.Bdd.JointSlices.fourier
