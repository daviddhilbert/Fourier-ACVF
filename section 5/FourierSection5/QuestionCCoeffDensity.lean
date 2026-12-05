import FourierSection5.QuestionCCoeffDensityDefs
import FourierSection5.QuestionCCoeffDefs
import FourierSection5.QuestionCFourierUniform

/-!
# Definable dependence of stabilized densities

A definable family of distribution slices gives a definable family of densities on
a joint stabilization locus with a definable choice of radius codes.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open scoped BigOperators

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S T T' R : Setting M} {k n : ℕ}

local notation "Pt" k => (Fin k → VF M)
private abbrev CoeffBase (T : Setting M) : Set M := T.C.base
private abbrev CoeffDefOver (T : Setting M) (U : Set (Pt n)) : Prop :=
  (CoeffBase T).Definable LRV (vfValues '' U)
private abbrev CoeffBoundedVF (U : Set (Pt n)) : Prop :=
  ∃ γ : Gamma M, ∀ x ∈ U, ∀ i, γ.val ≤ vfValue (x i)

section Stabilization

variable {D : Dist S n} {K : D.Stab} {U W : Set (Fin n → VF M)}

private structure CoeffDensityParameters (K : D.Stab) (T : Setting M) (U : Set (Pt n)) where
  c : VF M
  e : VF M
  hc : c ≠ 0
  he : e ≠ 0
  hcT : c.val ∈ CoeffBase T
  heT : e.val ∈ CoeffBase T
  hce : Valued.v c ≤ Valued.v e
  inBox : ∀ x ∈ U, InBox e x
  p_le : ∀ x ∈ U, (K.p x).val ≤ vfValue c

private def CoeffDensityParameters.density (q : CoeffDensityParameters K T U) (hST : CoeffBase S ⊆ CoeffBase T) :
    IFn T n :=
  toKCC T (cPow T n q.c q.hc q.hcT) • ifnBc (sce_le hST q.hcT q.heT) (D.fam q.c q.e q.hc q.he)

private theorem coeff_exists_densityParameters (K : D.Stab) (hST : CoeffBase S ⊆ CoeffBase T)
    (hU : CoeffDefOver T U) (hUcl : IsClopen U) (hUb : CoeffBoundedVF U) (hUV : U ⊆ K.V) :
    ∃ q : CoeffDensityParameters K T U,
      ∀ φ : IFn T n, (∀ x, valueKCC φ x ≠ 0 → x ∈ U) →
        D.funct T hST φ = integralIFn T n (mulIFn T n φ (q.density hST)) := by
  obtain ⟨d⟩ := exists_sdata (clopenIndicator T U hU hUcl hUb)
  have hbox (x : Pt n) (hx : x ∈ U) : InBox d.e₁ x := by
    by_contra h
    have hz := Dist.suppIn_box d.supp x h
    rw [valueKCC_clopenIndicator, ite_eq_left hx] at hz
    let := FourierSection3.Bdd.kcc_nontrivial (ext0 T x)
    exact one_ne_zero hz
  obtain ⟨c, hc, hcT, hce, hp, hf⟩ :=
    K.lemma_5_6_closed T hST U hU hUcl.isClosed hUV d.e₁ d.he₁0 d.he₁ hbox
  exact ⟨⟨c, d.e₁, hc, d.he₁0, hcT, d.he₁, hce, hbox, hp⟩, hf⟩

private theorem CoeffDensityParameters.valAt_bc (q : CoeffDensityParameters K T U)
    (hST : CoeffBase S ⊆ CoeffBase T) (hTT' : CoeffBase T ⊆ CoeffBase T') (x : Pt n) (hx : ∀ i, (x i).val ∈ CoeffBase T') :
    valAt (ifnBc hTT' (q.density hST)) x hx =
      toKCC T' (cPow T' n q.c q.hc (hTT' q.hcT)) *
        D.val T' (hST.trans hTT') x hx q.c q.hc (hTT' q.hcT) q.e q.he (hTT' q.heT) := by
  rw [CoeffDensityParameters.density, ifnBc_kccSmul, kccBc_cPow, ifnBc_ifnBc, valAt_kccSmul, Dist.val]

private theorem CoeffDensityParameters.value_eq (q : CoeffDensityParameters K T U) (q' : CoeffDensityParameters K T' W)
    (hST : CoeffBase S ⊆ CoeffBase T) (hST' : CoeffBase S ⊆ CoeffBase T')
    (hTR : CoeffBase T ⊆ CoeffBase R) (hT'R : CoeffBase T' ⊆ CoeffBase R)
    (x : Pt n) (hx : ∀ i, (x i).val ∈ CoeffBase R) (hxU : x ∈ U) (hxW : x ∈ W) (hxV : x ∈ K.V) :
    valAt (ifnBc hTR (q.density hST)) x hx = valAt (ifnBc hT'R (q'.density hST')) x hx := by
  rw [q.valAt_bc, q'.valAt_bc]
  have hSR := hST.trans hTR
  rcases le_total (Valued.v q'.c) (Valued.v q.c) with h | h
  · rw [K.density_eq R hSR x hx hxV q.c q'.c q.hc q'.hc (hTR q.hcT) (hT'R q'.hcT)
        q.e q.he (hTR q.heT) (q.inBox x hxU) (q.p_le x hxU) h q.hce,
      D.val_indep R hSR x hx q'.c q'.c q'.hc q'.hc (hT'R q'.hcT) (hT'R q'.hcT)
        rfl q.e q'.e q.he q'.he (hTR q.heT) (hT'R q'.heT) (q.inBox x hxU) (q'.inBox x hxW)]
  · rw [K.density_eq R hSR x hx hxV q'.c q.c q'.hc q.hc (hT'R q'.hcT) (hTR q.hcT)
        q'.e q'.he (hT'R q'.heT) (q'.inBox x hxW) (q'.p_le x hxW) h q'.hce,
      D.val_indep R hSR x hx q.c q.c q.hc q.hc (hTR q.hcT) (hTR q.hcT)
        rfl q.e q'.e q.he q'.he (hTR q.heT) (hT'R q'.heT) (q.inBox x hxU) (q'.inBox x hxW)]

private theorem coeff_indicator_vanish (hU : CoeffDefOver T U) (hUcl : IsClopen U) (hUb : CoeffBoundedVF U)
    (x : Pt n) (hx : x ∉ U) : valueKCC (clopenIndicator T U hU hUcl hUb) x = 0 := by
  rw [valueKCC_clopenIndicator, ite_eq_right hx]

private theorem coeff_indicator_valAt_bc (hTT' : CoeffBase T ⊆ CoeffBase T')
    (hU : CoeffDefOver T U) (hUcl : IsClopen U) (hUb : CoeffBoundedVF U)
    (x : Pt n) (hx : ∀ i, (x i).val ∈ CoeffBase T') (hxU : x ∈ U) :
    valAt (ifnBc hTT' (clopenIndicator T U hU hUcl hUb)) x hx = 1 :=
  valAt_ifnBc_of_one hTT' (by rw [valueKCC_clopenIndicator, ite_eq_left hxU]) hx

private theorem coeff_stab_radius_named (K : D.Stab) (hST : CoeffBase S ⊆ CoeffBase T)
    (a : Pt n) (ha : ∀ i, (a i).val ∈ CoeffBase T) (haV : a ∈ K.V) :
    Bounded.GammaNamed (CoeffBase T) (K.p a) := by
  have hA : CoeffDefOver T ({a} : Set (Pt n)) := by
    unfold CoeffDefOver
    rw [Set.image_singleton]
    have h := Set.definable_iInter_of_finite (L := LRV) (A := CoeffBase T)
      (f := fun i : Fin n => {z : Fin n → M | z i = (a i).val})
      (fun i => (Set.DefinableFun.proj LRV).ofPred_eq (LRV.definableFun_const _ (ha i)))
    convert h using 1
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact funext_iff
  have hG : (CoeffBase T).Definable LRV (vfGammaGraph {a} K.p) := by
    rw [vfGammaGraph_restrict_of_subset (Set.singleton_subset_iff.mpr haV)]
    exact (K.p_def.mono hST).inter (hA.preimage_comp Sum.inl)
  simpa only [Bounded.GammaNamed, Set.image_singleton] using imageCodes_definable hG

/-- The locally constant density of a stabilized distribution, evaluated on any admissible
restriction at a named point, is the normalized ball value at any radius above the
stabilization threshold and in any box containing the point and its ball. -/
theorem Dist.Stab.exists_locInt_normalized (K : D.Stab) :
    ∃ f : LocIntFn S K.V, f.LocallyConstant ∧ f.Represents D ∧
      ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (U : Set (Pt n))
        (hU : Admissible T U K.V) (x : Pt n) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)),
        x ∈ U → ∀ (r e : VF M) (hr : r ≠ 0) (he : e ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
          (heT : e.val ∈ (T.C.base : Set M)), (K.p x).val ≤ vfValue r → InBox e x →
          Valued.v r ≤ Valued.v e →
          valAt (f.on T hST U hU.definable hU.clopen hU.bdd hU.sub) x hx =
            toKCC T (cPow T n r hr hrT) * D.val T hST x hx r hr hrT e he heT := by
  have hDensity (T : Setting M) (hST : CoeffBase S ⊆ CoeffBase T) (U : Set (Pt n))
      (hU : CoeffDefOver T U) (hUcl : IsClopen U) (hUb : CoeffBoundedVF U) (hUV : U ⊆ K.V) :=
    coeff_exists_densityParameters K hST hU hUcl hUb hUV
  choose q hq using hDensity
  let f : LocIntFn S K.V :=
    { V_def := K.V_def
      V_open := K.V_open
      on := fun T hST U hU hUcl hUb hUV =>
        mulIFn T n (clopenIndicator T U hU hUcl hUb) ((q T hST U hU hUcl hUb hUV).density hST)
      vanish := by
        intro T hST U hU hUcl hUb hUV x hx
        rw [valueKCC_mulIFn, coeff_indicator_vanish hU hUcl hUb x hx, zero_mul]
      agree := by
        intro T T' hST hTT' U W hU hW hUcl hWcl hUb hWb hUV hWV x hxU hxW
        rw [valueKCC_eq_valAt, valueKCC_eq_valAt, ifnBc_ifnBc, ifnBc_mulIFn, ifnBc_mulIFn,
          valAt_mulIFn, valAt_mulIFn, coeff_indicator_valAt_bc _ hU hUcl hUb x _ hxU,
          coeff_indicator_valAt_bc _ hW hWcl hWb x _ hxW, one_mul, one_mul]
        exact (q T hST U hU hUcl hUb hUV).value_eq (q T' (hST.trans hTT') W hW hWcl hWb hWV)
          hST (hST.trans hTT') (hTT'.trans (base_subset_ext0 T' x)) (base_subset_ext0 T' x)
          x (coord_mem_ext0 (S := T') x) hxU hxW (hUV hxU) }
  refine ⟨f, ?_, ?_, ?_⟩
  · intro T hST a ha haV
    obtain ⟨r, hr, hrT, _, hpr⟩ := T.exists_point_above (K.p a) (coeff_stab_radius_named K hST a ha haV)
    have hsub : ballV a r ⊆ vfBall a (K.p a) := fun b hb i =>
      hpr.le.trans_lt ((vlt_iff r (b i - a i)).mpr (hb i))
    have hBV : ballV a r ⊆ K.V := hsub.trans (K.ball_sub a haV)
    have hB : CoeffDefOver T (ballV a r) := by
      unfold CoeffDefOver
      rw [ballV_eq a hr]
      exact vfBall_definable a ha (T.finiteValue_named_of_mem r hr hrT)
    have hBcl : IsClopen (ballV a r) :=
      ⟨isClosed_ballV a r hr, by rw [ballV_eq a hr]; exact vfBall_isOpen modelValued_compatible a _⟩
    obtain ⟨e, he, _, hae, hre⟩ := exists_box_pt T a ha r hr hrT
    have hBb : CoeffBoundedVF (ballV a r) := by
      refine ⟨finiteValue e he, fun b hb i => ?_⟩
      rw [finiteValue_val, vle_iff]
      exact inBox_of_ballV hae hre hb i
    have haB : a ∈ ballV a r := by
      rw [ballV_eq a hr]
      exact mem_vfBall_self a _
    refine ⟨r, hr, hrT, hB, hBcl, hBb, hBV, ?_⟩
    intro T' hTT' b hb hbB
    let d := q T hST (ballV a r) hB hBcl hBb hBV
    change valAt (ifnBc hTT' (mulIFn T n (clopenIndicator T _ hB hBcl hBb) (d.density hST))) b hb =
      valAt (ifnBc hTT' (mulIFn T n (clopenIndicator T _ hB hBcl hBb) (d.density hST))) a
        (fun i => hTT' (ha i))
    rw [ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn,
      coeff_indicator_valAt_bc _ hB hBcl hBb b hb hbB, coeff_indicator_valAt_bc _ hB hBcl hBb a _ haB,
      one_mul, one_mul, d.valAt_bc, d.valAt_bc,
      K.val_const T' (hST.trans hTT') a b (fun i => hTT' (ha i)) hb haV (hsub hbB)
        d.c d.hc (hTT' d.hcT) d.e d.he (hTT' d.heT) (d.inBox a haB) (d.inBox b hbB) d.hce]
  · intro T hST U hU hUcl hUb hUV
    exact hq T hST U hU hUcl hUb hUV _ (fun x hx => by
      by_contra h
      exact hx (coeff_indicator_vanish hU hUcl hUb x h))

  · intro T hST U hU x hx hxU r e hr he hrT heT hrp hxe hre
    let d := q T hST U hU.definable hU.clopen hU.bdd hU.sub
    let d' : CoeffDensityParameters K T ({x} : Set (Pt n)) :=
      { c := r
        e := e
        hc := hr
        he := he
        hcT := hrT
        heT := heT
        hce := hre
        inBox := fun _ hy => (Set.mem_singleton_iff.mp hy).symm ▸ hxe
        p_le := fun _ hy => (Set.mem_singleton_iff.mp hy).symm ▸ hrp }
    have h := d.value_eq (R := T) d' hST hST Set.Subset.rfl Set.Subset.rfl x hx hxU
      (Set.mem_singleton x) (hU.sub hxU)
    rw [d'.valAt_bc] at h
    change valAt (mulIFn T n (clopenIndicator T U hU.definable hU.clopen hU.bdd) (d.density hST)) x hx = _
    have hIndicator : valAt (clopenIndicator T U hU.definable hU.clopen hU.bdd) x hx = 1 := by
      simpa only [ifnBc_refl] using
        coeff_indicator_valAt_bc (T' := T) Set.Subset.rfl hU.definable hU.clopen hU.bdd x hx hxU
    rw [valAt_mulIFn, hIndicator, one_mul]
    simpa only [ifnBc_refl] using h

end Stabilization

section AtPoint

variable {S T : Setting M} {l n : ℕ} {W : Set (Fin l → VF M)}

private def coeff_pointEquiv (n j : ℕ) : Fin ((1 + n) + j) ≃ Fin (n + (1 + j)) :=
  (liftEquiv (frontEquiv n 0) j).trans (finCongr (Nat.add_assoc n 1 j))

/-- Fix the spatial coordinates of each signed summand and keep its phase coordinate free. -/
def RepFam.atPoint (R : RepFam S W n) : RepFam S (fibreParams W n) 0 :=
  let term (F : Σ j : ℕ, ObjFam S W ((1 + n) + j)) :
      Σ j : ℕ, ObjFam S (fibreParams W n) ((1 + 0) + j) :=
    ⟨F.1, (F.2.reindex (coeff_pointEquiv n F.1)).pointwise⟩
  ⟨R.pos.map term, R.neg.map term⟩

set_option backward.isDefEq.respectTransparency false in
private theorem RepFam.coeff_atPoint_repAt (R : RepFam S W n) (a : W) (x : Fin n → VF M)
    (h : ((ext0 S (Fin.append a.val x)).C.base : Set M) ⊆ T.C.base) :
    R.atPoint.repAt (fibreParam a x) T h =
      bcRep (reduce_extendVF_le T T x Set.Subset.rfl (fun i => h (jointPt_coord_mem S a.val x i)))
        (T.reduce.sliceRep x (reindexRep (frontEquiv n 0)
          (R.repAt a T ((ext0_left_le a.val x).trans h)))) := by
  simp only [RepFam.atPoint, RepFam.repAt, bcRep, Setting.sliceRep, reindexRep, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro F _
  all_goals
    simp only [Function.comp_apply, bcHom, Setting.sliceHom, reindexHom]
    rw [ObjFam.pointwise_over _ a x T T ((ext0_left_le a.val x).trans h) Set.Subset.rfl h,
      ObjFam.reindex_over, Bounded.permObj_trans]
    congr 1

/-- Specializing the spatial coordinates presents a zero-dimensional function with the original
function's value at the named point. -/
theorem RepFam.atPoint_presents (R : RepFam S W n) (a : W) (x : Fin n → VF M)
    (h : ((ext0 S (Fin.append a.val x)).C.base : Set M) ⊆ T.C.base) {g : IFn T n}
    (hg : R.Presents a T ((ext0_left_le a.val x).trans h) g) :
    ∃ q : IFn T 0, R.atPoint.Presents (fibreParam a x) T h q ∧
      valAt q Fin.elim0 (fun i => i.elim0) =
        valAt g x (fun i => h (jointPt_coord_mem S a.val x i)) := by
  obtain ⟨hF, rfl⟩ := hg
  let F : IRep T n := ⟨Quotient.mk _ (R.repAt a T ((ext0_left_le a.val x).trans h)), hF⟩
  have h₀ := reduce_extendVF_le T T x Set.Subset.rfl (fun i => h (jointPt_coord_mem S a.val x i))
  let F' : IRep T 0 := irepBc h₀
    ⟨fibreRep (n₁ := n) (n₂ := 0) T F.val x,
      firstInv_fibreRep (S := T) (n₁ := n) (n₂ := 0) hF x⟩
  refine ⟨Submodule.Quotient.mk F', ?_, ?_⟩
  · have he : (Quotient.mk _ (R.atPoint.repAt (fibreParam a x) T h) : T.Fun 1) = F'.val := by
      rw [RepFam.coeff_atPoint_repAt]
      rfl
    exact ⟨he.symm ▸ F'.property, congrArg Submodule.Quotient.mk (Subtype.ext he)⟩
  · change valAt (ifnBc h₀ (fibreIFn (n₁ := n) (n₂ := 0) F x)) Fin.elim0 (fun i => i.elim0) = _
    rw [valAt_fibreIFn, ifnBc_refl]
    congr 1
    exact funext fun i => Fin.append_left x Fin.elim0 i

end AtPoint

section SmulObj

variable {S T : Setting M} {l n d : ℕ} {W : Set (Fin l → VF M)}

/-- Multiplying a representative by a bounded object presents scalar multiplication by the
class of that object. -/
theorem RepFam.smulObj_presents (U : ObjFam S W d) (R : RepFam S W n) (a : W)
    (h : ((ext0 S a.val).C.base : Set M) ⊆ T.C.base) {f : IFn T n}
    (hf : R.Presents a T h f) :
    (R.smulObj U).Presents a T h (toKCC T (classKR T (U.over a T h)) • f) := by
  obtain ⟨hF, rfl⟩ := hf
  let F : IRep T n := ⟨Quotient.mk _ (R.repAt a T h), hF⟩
  let q := classKR T (U.over a T h)
  have hsmul : toKCC T q • (Submodule.Quotient.mk F : IFn T n) =
      Submodule.Quotient.mk (q • F) := by
    rw [toKCC, RingHom.comp_apply, kcc_smul_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change convFirst T (q • mmFun T) F.val = q • F.val
    exact (convFirst_smul_left q (mmFun T) F.val).trans
      (congrArg (fun g : T.Fun (1 + n) => q • g) (convFirst_one F.val F.property))
  have he : (Quotient.mk _ ((R.smulObj U).repAt a T h) : T.Fun (1 + n)) = (q • F).val := by
    refine Setting.Fun.ext fun x => ?_
    refine Eq.trans ?_ (smul_value q F.val x).symm
    change ((R.smulObj U).repAt a T h).value T.hc (ModelValueGroup M) x =
      toPt T x q * (R.repAt a T h).value T.hc (ModelValueGroup M) x
    rw [RepFam.repAt_smulObj]
    exact smulRep_value T _ _ x
  change (R.smulObj U).Presents a T h (toKCC T q • Submodule.Quotient.mk F)
  rw [hsmul]
  exact ⟨he.symm ▸ (q • F).property, congrArg Submodule.Quotient.mk (Subtype.ext he)⟩

end SmulObj

section DensityFamily

variable {l : ℕ}

private def densityBox (r : VF M) : {d : ℕ} → (Fin d → VF M) → VF M
  | 0, _ => r
  | d + 1, x => maxPt (densityBox r (fun i : Fin d => x i.succ)) (x 0)

private theorem densityBox_radius (r : VF M) {d : ℕ} (x : Fin d → VF M) :
    Valued.v r ≤ Valued.v (densityBox r x) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih _).trans (le_maxPt_left _ _)

private theorem densityBox_inBox (r : VF M) {d : ℕ} (x : Fin d → VF M) :
    InBox (densityBox r x) x := by
  induction d with
  | zero => exact fun i => i.elim0
  | succ d ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_maxPt_right _ _
    · exact (ih (fun i => x i.succ) j).trans (le_maxPt_left _ _)

private def densityBoxExpr (r : Bounded.VExpr l) :
    {d : ℕ} → (Fin d → Bounded.VExpr l) → Bounded.VExpr l
  | 0, _ => r
  | d + 1, x =>
    let e := densityBoxExpr r (fun i : Fin d => x i.succ)
    .ite (x 0) e (x 0) e

private theorem densityBoxExpr_eval (r : Bounded.VExpr l) {d : ℕ}
    (x : Fin d → Bounded.VExpr l) (a : Fin l → VF M) :
    (densityBoxExpr r x).eval a = densityBox (r.eval a) (fun i => (x i).eval a) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [densityBoxExpr, densityBox, Bounded.VExpr.eval, ih, maxPt,
      DiamondIntegral.Section7.Lemma720.vfValue_le_iff modelValued_compatible]

private def densityRadiusExpr (l : ℕ) : Bounded.VExpr (1 + l) :=
  .var (Fin.castAdd l 0)

private def densityOverRadius (ρ : Bounded.PullMap (S.C.base : Set M) l 1)
    {j : ℕ} (E : Fin j → Bounded.VExpr (1 + l)) : Bounded.PullMap (S.C.base : Set M) l j where
  θ p i := (E i).eval (Fin.append (ρ.θ p) p)
  codes z i := (E i).code (Fin.append (ρ.codes z) z)
  codes_def i := by
    apply (Bounded.VExpr.code_definable (S.C.base : Set M) (E i)).comp
    intro j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · simpa only [Fin.append_left] using ρ.codes_def t
    · simpa only [Fin.append_right] using
        (Set.DefinableFun.proj LRV (A := (S.C.base : Set M)) (i := t))
  codes_eq p := by
    have hAppend : Fin.append (vfValues (ρ.θ p)) (vfValues p) =
        vfValues (Fin.append (ρ.θ p) p) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [vfValues]
      · simp [vfValues]
    funext i
    change (E i).code (Fin.append (ρ.codes (vfValues p)) (vfValues p)) =
      ((E i).eval (Fin.append (ρ.θ p) p)).val
    rw [ρ.codes_eq, hAppend, Bounded.VExpr.code_vfValues]

private def densitySliceMap (ρ : Bounded.PullMap (S.C.base : Set M) (k + n) 1) :
    Bounded.PullMap (S.C.base : Set M) (k + n) ((k + 2) + n) :=
  let r := densityRadiusExpr (k + n)
  let c := fun i : Fin k => Bounded.VExpr.var (Fin.natAdd 1 (Fin.castAdd n i))
  let x := fun i : Fin n => Bounded.VExpr.var (Fin.natAdd 1 (Fin.natAdd k i))
  densityOverRadius ρ (Fin.append (Fin.append c ![r, densityBoxExpr r x]) x)

private theorem densitySliceMap_apply (ρ : Bounded.PullMap (S.C.base : Set M) (k + n) 1)
    (p : Fin (k + n) → VF M) :
    (densitySliceMap ρ).θ p =
      Fin.append (Fin.append (p ∘ Fin.castAdd n)
        (pt2 (ρ.θ p 0) (densityBox (ρ.θ p 0) (p ∘ Fin.natAdd k)))) (p ∘ Fin.natAdd k) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [densitySliceMap, densityOverRadius, Bounded.VExpr.eval, Function.comp_apply]
    · fin_cases j
      · simp [densitySliceMap, densityOverRadius, densityRadiusExpr, Bounded.VExpr.eval, pt2]
      · simp [densitySliceMap, densityOverRadius, densityRadiusExpr, densityBoxExpr_eval,
          Bounded.VExpr.eval, pt2, Function.comp_def]
  · simp [densitySliceMap, densityOverRadius, Bounded.VExpr.eval, Function.comp_apply]

private def densityInvRadius (ρ : Bounded.PullMap (S.C.base : Set M) l 1) :
    Bounded.PullMap (S.C.base : Set M) l 1 :=
  densityOverRadius ρ (fun _ => .inv (densityRadiusExpr l))

private theorem densityInvRadius_apply (ρ : Bounded.PullMap (S.C.base : Set M) l 1)
    (p : Fin l → VF M) :
    (densityInvRadius ρ).θ p 0 = (ρ.θ p 0)⁻¹ := by
  simp [densityInvRadius, densityOverRadius, densityRadiusExpr, Bounded.VExpr.eval]

end DensityFamily

section JointDensityConstruction

variable {D' : ∀ c : Fin k → VF M, Dist (ext0 S c) n}

/-- A jointly presented family of distributions has jointly presented densities on the
stabilization domains if the domains and a choice of stabilizing radius codes are definable.
Each density is locally constant and represents its distribution. -/
theorem JointSlices.exists_jointDensity
    (hD' : JointSlices S D') (K : ∀ c, (D' c).Stab) (hV : JointDef S (fun c => (K c).V))
    (ρ : Bounded.PullMap (S.C.base : Set M) (k + n) 1)
    (hρ : ∀ c x, x ∈ (K c).V → ρ.θ (Fin.append c x) 0 ≠ 0 ∧
      ((K c).p x).val ≤ vfValue (ρ.θ (Fin.append c x) 0)) :
    ∃ f : ∀ c, LocIntFn (ext0 S c) ((K c).V),
      JointDensity S (fun c => (K c).V) f ∧ ∀ c, (f c).LocallyConstant ∧ (f c).Represents (D' c) := by
  choose f hloc hrep hval using fun c => (K c).exists_locInt_normalized
  obtain ⟨R, hR⟩ := hD'
  let V : (Fin k → VF M) → Set (Fin n → VF M) := fun c => (K c).V
  have hρne (a : jointDom V) : ρ.θ a.val 0 ≠ 0 := by
    have ha := (hρ (a.val ∘ Fin.castAdd n) (a.val ∘ Fin.natAdd k) a.property).1
    have hsplit : Fin.append (a.val ∘ Fin.castAdd n) (a.val ∘ Fin.natAdd k) = a.val :=
      Fin.append_castAdd_natAdd
    rwa [hsplit] at ha
  let φ := densitySliceMap ρ
  have hφ (a : jointDom V) : φ.θ a.val ∈ fibreParams (coeffRadii M k) n := by
    let r := ρ.θ a.val 0
    let e := densityBox r (a.val ∘ Fin.natAdd k)
    have he : e ≠ 0 := (Valuation.pos_iff _).mp ((v_pos (hρne a)).trans_le
      (densityBox_radius r (a.val ∘ Fin.natAdd k)))
    rw [densitySliceMap_apply]
    exact (fibreParam (coeffRadiiPt (a.val ∘ Fin.castAdd n) r e (hρne a) he)
      (a.val ∘ Fin.natAdd k)).property
  let P := R.atPoint.pullback φ hφ
  have hInv (a : jointDom V) : (densityInvRadius ρ).θ a.val 0 ≠ 0 := by
    rw [densityInvRadius_apply]
    exact inv_ne_zero (hρne a)
  let C := radiusBoxFamily true (densityInvRadius ρ) hInv n
  refine ⟨f, ⟨hV, P.smulObj C, ?_⟩, fun c => ⟨hloc c, hrep c⟩⟩
  intro c x hx
  let a := jointPt (V := V) c x hx
  let A := ext0 S (Fin.append c x)
  let r := ρ.θ (Fin.append c x) 0
  let e := densityBox r x
  have hr : r ≠ 0 := (hρ c x hx).1
  have hre : Valued.v r ≤ Valued.v e := densityBox_radius r x
  have he : e ≠ 0 := (Valuation.pos_iff _).mp ((v_pos hr).trans_le hre)
  let b := coeffRadiiPt c r e hr he
  have hab : φ.θ a.val = (fibreParam b x).val := by
    change (densitySliceMap ρ).θ (Fin.append c x) = Fin.append (Fin.append c (pt2 r e)) x
    rw [densitySliceMap_apply]
    rw [show Fin.append c x ∘ Fin.castAdd n = c from funext (Fin.append_left c x),
      show Fin.append c x ∘ Fin.natAdd k = x from funext (Fin.append_right c x)]
  have htab : ((ext0 S (Fin.append b.val x)).C.base : Set M) ⊆ A.C.base := by
    have h := pullback_base_le φ a.val
    rwa [hab] at h
  have hbA := (ext0_left_le (S := S) b.val x).trans htab
  have hrA : r.val ∈ (A.C.base : Set M) := hbA (by
    simpa [b, coeffRadiiPt, pt2] using
      coord_mem_ext0 (S := S) b.val (Fin.natAdd k 0))
  have heA : e.val ∈ (A.C.base : Set M) := hbA (by
    simpa [b, coeffRadiiPt, pt2] using
      coord_mem_ext0 (S := S) b.val (Fin.natAdd k 1))
  have hBA := jointPt_sce_le S c x hrA heA
  obtain ⟨hB, hBpres⟩ := hR c r e hr he
  let g := ifnBc hBA ((D' c).fam r e hr he)
  have hg := R.presents_bc b _ A hB hBA _ hBpres
  obtain ⟨q₀, hq₀, hq₀val⟩ := R.atPoint_presents b x
    (jointPt_fibre_le S c x hrA heA) (g := g) hg
  have ha' : (⟨φ.θ a.val, hφ a⟩ : fibreParams (coeffRadii M k) n) = fibreParam b x :=
    Subtype.ext hab
  have hqAt (p : fibreParams (coeffRadii M k) n) (hp : p = fibreParam b x)
      (hA : ((ext0 S p.val).C.base : Set M) ⊆ A.C.base) :
      R.atPoint.Presents p A hA q₀ := by
    subst p
    exact hq₀
  have hqP := R.atPoint.pullback_presents φ hφ a A Set.Subset.rfl q₀ (hqAt _ ha' _)
  have hiA : ((densityInvRadius ρ).θ a.val 0).val ∈ (A.C.base : Set M) := by
    rw [densityInvRadius_apply]
    exact base_inv hrA
  have hcl : classKR A (C.over a A Set.Subset.rfl) = cPow A n r hr hrA := by
    rw [classKR_radiusBoxFamily true _ hInv n a A Set.Subset.rfl hiA]
    exact (cPow_eq_volG_pow A r hr hrA n).symm
  let q := toKCC A (classKR A (C.over a A Set.Subset.rfl)) • q₀
  have hqval : valAt q Fin.elim0 (fun i => i.elim0) =
      toKCC A (cPow A n r hr hrA) *
        (D' c).val A (ext0_left_le c x) x (jointPt_coord_mem S c x) r hr hrA e he heA := by
    dsimp only [q]
    rw [valAt_kccSmul, hcl, hq₀val]
    rfl
  refine ⟨q, RepFam.smulObj_presents C P a Set.Subset.rfl hqP, ?_⟩
  intro T h U hU hxU
  rw [valAt_ifnBc h q Fin.elim0 (fun i => i.elim0), hqval, map_mul, kccBc_cPow,
    ← (D' c).val_bc (ext0_left_le c x) h x (jointPt_coord_mem S c x) r hr hrA e he heA]
  exact (hval c T ((ext0_left_le c x).trans h) U hU x
    (fun i => h (jointPt_coord_mem S c x i)) hxU r e hr he (h hrA) (h heA)
    (hρ c x hx).2 (densityBox_inBox r x) hre).symm

end JointDensityConstruction

end FourierSection5.Bdd

set_option pp.fullNames true
#print axioms FourierSection5.Bdd.Dist.Stab.exists_locInt_normalized
#print axioms FourierSection5.Bdd.RepFam.atPoint
#print axioms FourierSection5.Bdd.RepFam.atPoint_presents
#print axioms FourierSection5.Bdd.RepFam.smulObj_presents
#print axioms FourierSection5.Bdd.JointSlices.exists_jointDensity
