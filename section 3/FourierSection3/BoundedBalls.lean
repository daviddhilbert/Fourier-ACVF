import FourierSection3.BoundedLemma31

/-!
# Section 3 over `KRC^⋄`: `𝐨_γ 𝐜_{-γ} = 1` for `γ ∈ Λ`

For `e ∈ VF(S)`, `e ≠ 0`, and `γ = v(e)` (a point of `Λ`, the values of the base field), the scaling
`(x, z) ↦ (e x, z)` carries `𝟙_{𝔐 × 𝔐}` to `𝟙_{𝔬(0, γ) × 𝔐}` and `𝟙_{𝒪 × 𝔐}` to `𝟙_{𝔠(0, -γ) × 𝔐}`, so

* `oD_eq`: `𝐨_γ = 𝐣_γ 𝐪⁻¹`;
* `cD_inv_eq`: `𝐜_{-γ} = 𝐣_{-γ} 𝐪`;
* `jac_mul_inv`: `𝐣_γ 𝐣_{-γ} = 1`;
* **`oD_mul_cD_inv`: `𝐨_γ 𝐜_{-γ} = 1`.**

Radii in `Γ(S)` that are not values of points of the base are not treated in this module; in
multiplicative notation `-γ` is `γ⁻¹ = v(e⁻¹)`.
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
open DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

/-! ### Valuations -/

section Val

theorem vlt_iff (x y : VF M) : vfValue x < vfValue y ↔ Valued.v y < Valued.v x :=
  DiamondIntegral.Section7.Lemma720.vfValue_lt_iff modelValued_compatible x y

theorem vle_iff (x y : VF M) : vfValue x ≤ vfValue y ↔ Valued.v y ≤ Valued.v x :=
  DiamondIntegral.Section7.Lemma720.vfValue_le_iff modelValued_compatible x y

theorem mem_mmSet_iff_v (x : VF M) : x ∈ mmSet ↔ Valued.v x < 1 := by
  show (1 : Gamma M).val < vfValue x ↔ _
  rw [← vfValue_one', vlt_iff, map_one]

theorem mem_ooSet_iff_v (x : VF M) : x ∈ ooSet ↔ Valued.v x ≤ 1 := by
  show (1 : Gamma M).val ≤ vfValue x ↔ _
  rw [← vfValue_one', vle_iff, map_one]

theorem finiteValue_val (e : VF M) (he : e ≠ 0) : (finiteValue e he).val = vfValue e := rfl

theorem v_pos {e : VF M} (he : e ≠ 0) : 0 < Valued.v e :=
  zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr he)

end Val

/-! ### Discs as functions -/

section Discs

variable {S : Setting M}

theorem memObj_openDisc {T : Set M} {γ : Gamma M} (hc : CanonicalStructure.IsCanonical (M := M))
    (hγ : Bounded.GammaNamed T γ) (a : Fin 1 → VF M) :
    MemObj (Bounded.openDiscObject hc hγ) a ↔ γ.val < vfValue (a 0) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

theorem memObj_closedDisc {T : Set M} {γ : Gamma M} (hc : CanonicalStructure.IsCanonical (M := M))
    (hγ : Bounded.GammaNamed T γ) (a : Fin 1 → VF M) :
    MemObj (Bounded.closedDiscObject hc hγ) a ↔ γ.val ≤ vfValue (a 0) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

theorem plain_openDisc {T : Set M} {γ : Gamma M} (hc : CanonicalStructure.IsCanonical (M := M))
    (hγ : Bounded.GammaNamed T γ) :
    IsPlain (Bounded.openDiscObject hc hγ) := ⟨rfl, fun _ _ => rfl⟩

theorem plain_closedDisc {T : Set M} {γ : Gamma M} (hc : CanonicalStructure.IsCanonical (M := M))
    (hγ : Bounded.GammaNamed T γ) :
    IsPlain (Bounded.closedDiscObject hc hγ) := ⟨rfl, fun _ _ => rfl⟩

/-- The value of `𝟙_{𝔬(0, γ)}`. -/
theorem openDisc_value {γ : Gamma M} (hγ : Bounded.GammaNamed (S.C.base : Set M) γ) (a : Fin 1 → VF M) :
    Setting.Fun.value S (indFun S (Bounded.openDiscObject S.hc hγ)) a =
      if γ.val < vfValue (a 0) then 1 else 0 := by
  split_ifs with h
  · exact indFun_value_mem _ (plain_openDisc S.hc hγ) a ((memObj_openDisc S.hc hγ a).mpr h)
  · exact indFun_value_not_mem _ a (fun h' => h ((memObj_openDisc S.hc hγ a).mp h'))

/-- The value of `𝟙_{𝔠(0, γ)}`. -/
theorem closedDisc_value {γ : Gamma M} (hγ : Bounded.GammaNamed (S.C.base : Set M) γ) (a : Fin 1 → VF M) :
    Setting.Fun.value S (indFun S (Bounded.closedDiscObject S.hc hγ)) a =
      if γ.val ≤ vfValue (a 0) then 1 else 0 := by
  split_ifs with h
  · exact indFun_value_mem _ (plain_closedDisc S.hc hγ) a ((memObj_closedDisc S.hc hγ a).mpr h)
  · exact indFun_value_not_mem _ a (fun h' => h ((memObj_closedDisc S.hc hγ a).mp h'))

theorem mmFun_value (a : Fin 1 → VF M) :
    Setting.Fun.value S (mmFun S) a = if a 0 ∈ mmSet then 1 else 0 := by
  split_ifs with h
  · exact mmFun_value_mem a h
  · exact mmFun_value_not_mem a h

theorem ooFun_value (a : Fin 1 → VF M) :
    Setting.Fun.value S (ooFun S) a = if a 0 ∈ ooSet then 1 else 0 := by
  split_ifs with h
  · exact ooFun_value_mem a h
  · exact ooFun_value_not_mem a h

end Discs

/-! ### The scaling `(x, z) ↦ (e x, z)` -/

section Scaling

variable {S : Setting M}

/-- `(x, z) ↦ F(e⁻¹ x, z)`. -/
def scaleFun (S : Setting M) (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M))
    (F : S.Fun (1 + 1)) : S.Fun (1 + 1) :=
  Setting.Fun.unary S (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne e 0 he heS S.zero_mem_base F

theorem unaryPt_scale (e : VF M) (u z : Fin 1 → VF M) :
    Bounded.unaryPt (Fin.castAdd 1 0) (Fin.natAdd 1 0) e 0 (pt2 u z) = pt2 (cst (e⁻¹ * u 0)) z := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · rw [Subsingleton.elim l 0]
    simp only [Bounded.unaryPt, pt2, Function.update_self, Fin.append_left]
    simp
  · rw [Subsingleton.elim l 0]
    simp only [Bounded.unaryPt, pt2]
    rw [Function.update_of_ne idx_ne, Fin.append_right, Fin.append_right]

theorem scaleFun_value (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M)) (F : S.Fun (1 + 1))
    (u z : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (scaleFun S e he heS F) (pt2 u z))
      (Setting.Fun.value S F (pt2 (cst (e⁻¹ * u 0)) z)) := by
  have h := Setting.Fun.unary_value (S := S) (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne e 0 he heS
    S.zero_mem_base F (pt2 u z)
  rw [unaryPt_scale] at h
  exact h

theorem scaleFun_integral (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M)) (F : S.Fun (1 + 1)) :
    Setting.Fun.integral S (scaleFun S e he heS F) = S.jac e he heS * Setting.Fun.integral S F :=
  Setting.Fun.integral_unary _ _ _ _ _ _ _ _ F

/-- The parameters of the scaled point are definable over those of the point. -/
theorem scale_params (e : VF M) (heS : e.val ∈ (S.C.base : Set M)) (u z : Fin 1 → VF M) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (pt2 (cst (e⁻¹ * u 0)) z),
      (Bounded.adjoinPt (S.C.base : Set M) (pt2 u z)).Definable₁ LRV {b} := by
  refine adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ (pt2_closure ?_ ?_)
  · exact vf_mul_mem_closure' (mem_closure_of_mem (Or.inl (S.inv_mem_base heS)))
      (mem_closure_of_mem (mem_adjoinPt_pt2_left u z))
  · exact mem_closure_of_mem (mem_adjoinPt_pt2_right u z)

/-- Two products `𝟙_A ⊠ 𝟙_𝔐`, `𝟙_B ⊠ 𝟙_𝔐` whose first factors take the values `1`/`0` on the same
points after the scaling. -/
theorem scale_prod_eq (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M)) (f g : S.Fun 1)
    (P : VF M → Prop) (Q : VF M → Prop)
    (hf1 : ∀ a, P (a 0) → Setting.Fun.value S f a = 1) (hf0 : ∀ a, ¬ P (a 0) → Setting.Fun.value S f a = 0)
    (hg1 : ∀ a, Q (a 0) → Setting.Fun.value S g a = 1) (hg0 : ∀ a, ¬ Q (a 0) → Setting.Fun.value S g a = 0)
    (hPQ : ∀ u : VF M, P (e⁻¹ * u) ↔ Q u) :
    scaleFun S e he heS (prodFun S f (mmFun S)) = prodFun S g (mmFun S) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨u, z, rfl⟩ := exists_append p
  refine Agr.eq ?_
  have e1 := scaleFun_value e he heS (prodFun S f (mmFun S)) u z
  rw [prodFun_value] at e1
  rw [prodFun_value]
  refine e1.trans ?_ (fun b hb => (scale_params e heS u z b hb).mono Set.subset_union_left)
  refine Agr.mul ?_ ((Agr.refl _).mono _ _)
  by_cases hq : Q (u 0)
  · rw [hf1 _ ((hPQ (u 0)).mpr hq), hg1 _ hq, map_one, map_one]; exact Agr.one
  · rw [hf0 _ (fun h => hq ((hPQ (u 0)).mp h)), hg0 _ hq, map_zero, map_zero]; exact Agr.zero

end Scaling

/-! ### `𝐨_γ 𝐜_{-γ} = 1` -/

section BallProduct

variable (S : Setting M) (e : VF M) (he : e ≠ 0) (heS : e.val ∈ (S.C.base : Set M))

/-- `γ = v(e)` is named in the base. -/
abbrev hγe : Bounded.GammaNamed (S.C.base : Set M) (finiteValue e he) := S.value_named e he heS

/-- `-γ = v(e⁻¹)` is named in the base. -/
abbrev hγi : Bounded.GammaNamed (S.C.base : Set M) (finiteValue e⁻¹ (inv_ne_zero he)) :=
  S.value_named e⁻¹ (inv_ne_zero he) (S.inv_mem_base heS)

theorem qInv_unit : qInvS S * qS S = 1 := by rw [mul_comm]; exact Bounded.qD_mul_qInvD _ _ _

/-- **`𝐨_γ = 𝐣_γ 𝐪⁻¹`** for `γ = v(e)`. -/
theorem oD_eq : Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (hγe S e he heS)) = S.jac e he heS * qInvS S := by
  have h := scale_prod_eq e he heS (mmFun S) (indFun S (Bounded.openDiscObject S.hc (hγe S e he heS)))
    (fun x => x ∈ mmSet) (fun u => (finiteValue e he).val < vfValue u) mmFun_value_mem mmFun_value_not_mem
    (fun a ha => indFun_value_mem _ (plain_openDisc S.hc _) a ((memObj_openDisc S.hc _ a).mpr ha))
    (fun a ha => indFun_value_not_mem _ a (fun h' => ha ((memObj_openDisc S.hc _ a).mp h'))) (fun u => by
      rw [mem_mmSet_iff_v, finiteValue_val, vlt_iff, map_mul, map_inv₀, inv_mul_lt_iff₀ (v_pos he), mul_one])
  have hi := congrArg (Setting.Fun.integral S) h
  rw [scaleFun_integral, prodFun_integral, prodFun_integral, mmFun_integral, indFun_integral] at hi
  have hq := qInv_unit S
  calc Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (hγe S e he heS))
      = Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (hγe S e he heS)) * qInvS S * qS S := by
        rw [mul_assoc, hq, mul_one]
    _ = S.jac e he heS * qInvS S * qInvS S * qS S := by
        rw [mul_assoc (S.jac e he heS) (qInvS S) (qInvS S), hi]; rfl
    _ = S.jac e he heS * qInvS S := by rw [mul_assoc, hq, mul_one]

/-- **`𝐜_{-γ} = 𝐣_{-γ} 𝐪`** for `γ = v(e)`. -/
theorem cD_inv_eq : Bounded.toKRC S.hc G _ (Bounded.cD S.hc G (hγi S e he heS)) =
    S.jac e⁻¹ (inv_ne_zero he) (S.inv_mem_base heS) * qS S := by
  have h := scale_prod_eq e⁻¹ (inv_ne_zero he) (S.inv_mem_base heS) (ooFun S)
    (indFun S (Bounded.closedDiscObject S.hc (hγi S e he heS)))
    (fun x => x ∈ ooSet) (fun u => (finiteValue e⁻¹ (inv_ne_zero he)).val ≤ vfValue u) ooFun_value_mem
    ooFun_value_not_mem
    (fun a ha => indFun_value_mem _ (plain_closedDisc S.hc _) a ((memObj_closedDisc S.hc _ a).mpr ha))
    (fun a ha => indFun_value_not_mem _ a (fun h' => ha ((memObj_closedDisc S.hc _ a).mp h'))) (fun u => by
      rw [mem_ooSet_iff_v, finiteValue_val, vle_iff, inv_inv, map_mul, map_inv₀,
        show (Valued.v e)⁻¹ = (Valued.v e)⁻¹ * 1 by rw [mul_one], le_inv_mul_iff₀ (v_pos he)])
  have hi := congrArg (Setting.Fun.integral S) h
  rw [scaleFun_integral, prodFun_integral, prodFun_integral, ooFun_integral, mmFun_integral,
    indFun_integral] at hi
  have hq := qInv_unit S
  calc Bounded.toKRC S.hc G _ (Bounded.cD S.hc G (hγi S e he heS))
      = Bounded.toKRC S.hc G _ (Bounded.cD S.hc G (hγi S e he heS)) * qInvS S * qS S := by
        rw [mul_assoc, hq, mul_one]
    _ = S.jac e⁻¹ (inv_ne_zero he) (S.inv_mem_base heS) * qS S * qInvS S * qS S := by
        rw [mul_assoc (S.jac e⁻¹ (inv_ne_zero he) (S.inv_mem_base heS)) (qS S) (qInvS S), hi]; rfl
    _ = S.jac e⁻¹ (inv_ne_zero he) (S.inv_mem_base heS) * qS S := by
        rw [mul_assoc (S.jac _ _ _ * qS S), hq, mul_one]

/-- The product of two points with forms is the point with the product form. -/
theorem product_ptObj_ptObj {T : Set M} {γ δ : Gamma M} (hγ : Bounded.GammaNamed T γ)
    (hδ : Bounded.GammaNamed T δ) (hγδ : Bounded.GammaNamed T (δ * γ)) :
    VFObject.product S.hc (Bounded.ptObj S.hc hδ) (Bounded.ptObj S.hc hγ) = Bounded.ptObj S.hc hγδ := by
  rw [Bounded.product_ptObj]
  refine Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun p hA hB => ?_)
  show gammaMapValue (Bounded.pointObject S.hc T).form ⟨p, hA⟩ * δ * γ =
    gammaMapValue (Bounded.pointObject S.hc T).form ⟨p, hB⟩ * (δ * γ)
  rw [mul_assoc]

theorem finiteValue_mul_inv : finiteValue e⁻¹ (inv_ne_zero he) * finiteValue e he = 1 := by
  refine Subtype.ext ?_
  show Values.vfValueHom e⁻¹ * Values.vfValueHom e = Values.gammaValHom 1
  rw [← map_mul, inv_mul_cancel₀ he, map_one, map_one]

/-- **`𝐣_γ 𝐣_{-γ} = 1`.** -/
theorem jac_mul_inv : S.jac e he heS * S.jac e⁻¹ (inv_ne_zero he) (S.inv_mem_base heS) = 1 := by
  have h1 : Bounded.GammaNamed (S.C.base : Set M) (finiteValue e⁻¹ (inv_ne_zero he) * finiteValue e he) := by
    rw [finiteValue_mul_inv]; exact Bounded.gammaNamed_one S.hc _
  show Bounded.toKRC S.hc G _ (Bounded.cls S.hc (Bounded.ptObj S.hc (hγe S e he heS))) *
    Bounded.toKRC S.hc G _ (Bounded.cls S.hc (Bounded.ptObj S.hc (hγi S e he heS))) = 1
  rw [← map_mul, mul_comm]
  rw [show (Bounded.cls S.hc (Bounded.ptObj S.hc (hγi S e he heS)) *
      Bounded.cls S.hc (Bounded.ptObj S.hc (hγe S e he heS)) : Bounded.KD S.hc G _) =
    Bounded.cls S.hc (Bounded.ptObj S.hc h1) from by
      rw [← product_ptObj_ptObj S (hγe S e he heS) (hγi S e he heS) h1]
      exact (ringClass_product G S.hc _ _ _).symm]
  rw [ptObj_of_eq_one S.hc h1 (finiteValue_mul_inv e he)]
  rw [show (Bounded.cls S.hc (Bounded.pointObject S.hc (S.C.base : Set M)) : Bounded.KD S.hc G _) = 1 from
    ringClass_one G S.hc _, map_one]

/-- **`𝐨_γ 𝐜_{-γ} = 1`** for every `γ = v(e)` with `e` a nonzero point of the base. -/
theorem oD_mul_cD_inv :
    Bounded.toKRC S.hc G _ (Bounded.oD S.hc G (hγe S e he heS)) *
      Bounded.toKRC S.hc G _ (Bounded.cD S.hc G (hγi S e he heS)) = 1 := by
  rw [oD_eq S e he heS, cD_inv_eq S e he heS]
  calc S.jac e he heS * qInvS S * (S.jac e⁻¹ (inv_ne_zero he) (S.inv_mem_base heS) * qS S)
      = (S.jac e he heS * S.jac e⁻¹ (inv_ne_zero he) (S.inv_mem_base heS)) * (qInvS S * qS S) := by ring
    _ = 1 := by rw [jac_mul_inv S e he heS, qInv_unit S, mul_one]

end BallProduct

end FourierSection3.Bdd
