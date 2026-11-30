import FourierSection3.ConvAssoc

/-!
# The ring `KCC` and the characters `e_ω`

* `1_{C+𝔐} ⋆ g` is the translate `d ↦ g(d - C)` of an `𝔐`-invariant `g` (`expFn_mulOmegaFn`); in
  particular `e_C ⋆ e_{C'} = e_{C+C'}` (`expFn_mul_expFn`).
* `KCC = fn^b(Ω) / fn^b(VF/𝒪)` is a commutative `KRC`-algebra with product the normalized
  convolution and unit `𝟙_𝔐` (`KCC.commRing`, `KCC.algebra`); `KRC → KCC` is the algebra map and is
  injective.
* `C ↦ e_C` is a homomorphism from the additive group `VF(S)` to `KCC^×` with kernel `𝔐(S)` when
  `KRC ≠ 0` (`expClass_eq_iff`); the residue characteristic `0` of `ACVF(0,0)` enters through
  `2 ∉ 𝔐` (`two_not_mem_MMset`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-- **`v(2) = 0`**: the residue characteristic is `0` (`ACVF(0,0)`). -/
theorem two_not_mem_MMset (S : Setting M) : (2 : VFType (M := M)) ∉ MMset := by
  intro h
  rw [mem_MMset_iff] at h
  have h1 := SpecialTransformations.Section3.Average.nat_unit S.C.model00 2 (by norm_num)
  have h2 : vval ((2 : ℕ) : VFType (M := M)) ≤ vval (1 : VFType (M := M)) := by
    rw [Values.vrv_le_iff]
    convert h1 using 1
    · rfl
    · exact RVCalc.rv_one inferInstance
  have h3 := h2.trans_eq Values.vf_value_one
  rw [Nat.cast_ofNat] at h3
  exact absurd (lt_of_lt_of_le h h3) (lt_irrefl _)

theorem neg_mem_MMset_iff (x : VFType (M := M)) : -x ∈ MMset ↔ x ∈ MMset := by
  constructor
  · intro h; have := MMset_sub zero_mem_MMset h; rwa [zero_sub, neg_neg] at this
  · intro h; have := MMset_sub zero_mem_MMset h; rwa [zero_sub] at this

theorem krcExt_expFn_value {T : Setting M} (C : VFType (M := M)) (hC : C.val ∈ S.base.real)
    (y : Fin 1 → VFType (M := M)) (h : (S.extendVF y).Le T) :
    krcExt h ((expFn S C hC).value y) = if y 0 - C ∈ MMset then 1 else 0 := by
  rw [expFn_value, krcExt_ite_one]

theorem expFn_zero : expFn S 0 (zero_mem_base S) = indicator S (mmVF S) := by
  apply Fn.ext
  intro d
  rw [expFn_value, indicator_mm_value, sub_zero]

/-- `vol(C + 𝔐) = 𝐪⁻¹`. -/
theorem integral_expFn (C : VFType (M := M)) (hC : C.val ∈ S.base.real) :
    (expFn S C hC).integral = S.qInv :=
  (integral_pull_aff S false _ _ _).trans (integral_mm S)

/-- The point `a - C` lies in the base `S⟨a⟩`. -/
theorem le_shift (a : Fin 1 → VFType (M := M)) (C : VFType (M := M)) (hC : C.val ∈ S.base.real) :
    (S.extendVF (fun _ : Fin 1 => a 0 - C)).Le (S.extendVF a) :=
  pt_le (S.le_extendVF a) _ (sub_mem_base _ (S.extendVF_contains a 0) ((S.le_extendVF a).real hC))

/-- **The fibre of `1_{C+𝔐}(x) g(a - x)` at `a`** is `g(a - C) 1_{C+𝔐}`. -/
theorem fibre_conv_exp (C : VFType (M := M)) (hC : C.val ∈ S.base.real) (g : S.Fn 0)
    (hg : IsInvariant S MMset g) (a : Fin 1 → VFType (M := M)) :
    (Fn.convIntegrand (expFn S C hC) g).fibre a =
      krcExt (le_shift a C hC) (g.value (fun _ => a 0 - C)) • baseChangeFn (S.le_extendVF a) (expFn S C hC) := by
  apply Fn.ext
  intro y
  have hSy : S.Le ((S.extendVF a).extendVF y) := Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF y)
  have Q1 : (S.extendVF y).Le ((S.extendVF a).extendVF y) := le_extendVF_of_le hSy y ((S.extendVF a).extendVF_contains y)
  have hay : (a 0).val ∈ ((S.extendVF a).extendVF y).base.real := ((S.extendVF a).le_extendVF y).real (S.extendVF_contains a 0)
  have hyy : (y 0).val ∈ ((S.extendVF a).extendVF y).base.real := (S.extendVF a).extendVF_contains y 0
  have hCT : C.val ∈ ((S.extendVF a).extendVF y).base.real := hSy.real hC
  have Q2 : (S.extendVF (fun _ : Fin 1 => a 0 - y 0)).Le ((S.extendVF a).extendVF y) := le_extendVF_of_le hSy _ (fun _ => sub_mem_base _ hay hyy)
  have hv1 := conv_fibre_value (expFn S C hC) g a y Q1 Q2
  have hv2 : (krcExt (le_shift a C hC) (g.value (fun _ => a 0 - C)) •
      baseChangeFn (S.le_extendVF a) (expFn S C hC)).value y =
      (S.extendVF a).toPoint y (krcExt (le_shift a C hC) (g.value (fun _ => a 0 - C))) *
        krcExt (extendVF_mono (S.le_extendVF a) y) ((expFn S C hC).value y) :=
    (Fn.value_smul _ _ y).trans (congrArg _ (value_baseChangeFn _ _ y))
  refine hv1.trans (Eq.trans ?_ hv2.symm)
  rw [krcExt_expFn_value]
  by_cases hy : y 0 - C ∈ MMset
  · have e1 : (if y 0 - C ∈ MMset then (1 : ((S.extendVF a).extendVF y).KRC) else 0) = 1 := if_pos hy
    simp only [e1, one_mul, mul_one]
    -- `g(a - y) = g((a - C) - (y - C))`
    have hsn : ∀ i, ((Fin.snoc (fun _ : Fin 1 => a 0 - C) (y 0 - C) : Fin 2 → VFType (M := M)) i).val ∈ ((S.extendVF a).extendVF y).base.real :=
      snoc_mem _ _ (fun _ => sub_mem_base _ hay hCT) (sub_mem_base _ hyy hCT)
    have hT : (S.extendVF (Fin.snoc (fun _ : Fin 1 => a 0 - C) (y 0 - C))).Le ((S.extendVF a).extendVF y) := le_extendVF_of_le hSy _ hsn
    have h1 : (S.extendVF (fun _ : Fin 1 => a 0 - C)).Le (S.extendVF (Fin.snoc (fun _ : Fin 1 => a 0 - C) (y 0 - C))) :=
      S.le_extendVF_of_mem _ _ (snoc_left_mem _ _)
    have e : a 0 - y 0 = (a 0 - C) - (y 0 - C) := by ring
    have h2 : (S.extendVF (fun _ : Fin 1 => a 0 - y 0)).Le (S.extendVF (Fin.snoc (fun _ : Fin 1 => a 0 - C) (y 0 - C))) :=
      S.le_extendVF_of_mem _ _ (fun _ => by
        rw [e]; exact sub_mem_base _ (snoc_left_mem (fun _ : Fin 1 => a 0 - C) (y 0 - C) 0) (snoc_right_mem _ _))
    have key := congrArg (krcExt hT) (hg (fun _ => a 0 - C) (fun _ => a 0 - y 0) (y 0 - C) hy (fun i => i.elim0) e h1 h2)
    exact (krcExt_comp h2 hT _).symm.trans (key.symm.trans ((krcExt_comp h1 hT _).trans (krcExt_comp _ _ _).symm))
  · have e0 : (if y 0 - C ∈ MMset then (1 : ((S.extendVF a).extendVF y).KRC) else 0) = 0 := if_neg hy
    simp only [e0, zero_mul, mul_zero]

/-- **`1_{C+𝔐} ⋆ g = g(· - C)`** for `𝔐`-invariant `g`. -/
theorem expFn_mulOmegaFn (C : VFType (M := M)) (hC : C.val ∈ S.base.real) (g : S.Fn 0)
    (hg : IsInvariant S MMset g) :
    mulOmegaFn S (expFn S C hC) g = g.pull (affVFPointMap S false (fun _ => C) (fun _ => hC)) := by
  apply Fn.ext
  intro a
  have hc : (Fn.conv (expFn S C hC) g).value a =
      krcExt (le_shift a C hC) (g.value (fun _ => a 0 - C)) * (S.extendVF a).qInv := by
    calc (Fn.conv (expFn S C hC) g).value a
        = ((Fn.convIntegrand (expFn S C hC) g).fibre a).integral := Fn.value_conv _ _ a
      _ = (krcExt (le_shift a C hC) (g.value (fun _ => a 0 - C)) •
            baseChangeFn (S.le_extendVF a) (expFn S C hC)).integral := congrArg _ (fibre_conv_exp C hC g hg a)
      _ = krcExt (le_shift a C hC) (g.value (fun _ => a 0 - C)) * S.toPoint a (expFn S C hC).integral :=
          (Fn.integral_smul _ _).trans (congrArg _ (integral_baseChangeFn _ _))
      _ = _ := congrArg _ ((congrArg _ (integral_expFn C hC)).trans (krcExt_qInv _))
  have hτ : (affVFPointMap S false (fun _ : Fin 1 => C) (fun _ => hC)).toFun a = (fun _ : Fin 1 => a 0 - C) := by
    funext i; rw [fin1_eq_zero i]; rfl
  have hR : (g.pull (affVFPointMap S false (fun _ : Fin 1 => C) (fun _ => hC))).value a =
      krcExt (le_shift a C hC) (g.value (fun _ => a 0 - C)) :=
    (Fn.value_pull _ _ a).trans (krcExt_value_congr S g hτ _ _)
  calc (mulOmegaFn S (expFn S C hC) g).value a
      = S.toPoint a S.q * (Fn.conv (expFn S C hC) g).value a := Fn.value_smul _ _ a
    _ = (S.extendVF a).q * (krcExt (le_shift a C hC) (g.value (fun _ => a 0 - C)) * (S.extendVF a).qInv) :=
        congrArg₂ (· * ·) (krcExt_q _) hc
    _ = krcExt (le_shift a C hC) (g.value (fun _ => a 0 - C)) := by
        rw [mul_left_comm, (S.extendVF a).q_mul_qInv, mul_one]
    _ = _ := hR.symm

/-- **`e_C ⋆ e_{C'} = e_{C + C'}`.** -/
theorem expFn_mul_expFn (C C' : VFType (M := M)) (hC : C.val ∈ S.base.real) (hC' : C'.val ∈ S.base.real) :
    mulOmegaFn S (expFn S C hC) (expFn S C' hC') = expFn S (C + C') (add_mem_base S hC hC') := by
  rw [expFn_mulOmegaFn C hC _ (expFn_isInvariant C' hC')]
  apply Fn.ext
  intro d
  rw [Fn.value_pull, krcExt_expFn_value, expFn_value]
  apply if_congr _ rfl rfl
  have : (affVFPointMap S false (fun _ : Fin 1 => C) (fun _ => hC)).toFun d 0 = d 0 - C := rfl
  rw [this, sub_sub]

/-! ### The ring structure on `KCC` -/

theorem mulOmegaFn_smul_left (c : S.KRC) (f g : S.Fn 0) :
    mulOmegaFn S (c • f) g = c • mulOmegaFn S f g := by
  rw [mulOmegaFn, mulOmegaFn, conv_smul_left, smul_comm]

theorem mulOmegaFn_smul_right (c : S.KRC) (f g : S.Fn 0) :
    mulOmegaFn S f (c • g) = c • mulOmegaFn S f g := by
  rw [mulOmegaFn, mulOmegaFn, conv_smul_right, smul_comm]

variable (S)

/-- The normalized convolution on `fn^b(Ω)`, as a `KRC`-bilinear map. -/
def mulBil : fnbOmega S →ₗ[S.KRC] fnbOmega S →ₗ[S.KRC] fnbOmega S :=
  LinearMap.mk₂ S.KRC (fun f g => ⟨mulOmegaFn S f g, mulOmegaFn_mem f.2 g.2⟩)
    (fun f f' g => Subtype.ext (mulOmegaFn_add_left (f : S.Fn 0) f' g))
    (fun c f g => Subtype.ext (mulOmegaFn_smul_left c (f : S.Fn 0) g))
    (fun f g g' => Subtype.ext (mulOmegaFn_add_right (f : S.Fn 0) g g'))
    (fun c f g => Subtype.ext (mulOmegaFn_smul_right c (f : S.Fn 0) g))

theorem mulBil_apply (f g : fnbOmega S) : ((mulBil S f g : fnbOmega S) : S.Fn 0) = mulOmegaFn S f g := rfl

/-- `[g] ↦ (f ↦ [f ⋆ g])`. -/
def kccMulAux : KCC S →ₗ[S.KRC] fnbOmega S →ₗ[S.KRC] KCC S :=
  (fnbVFOin S).liftQ ((mulBil S).compr₂ (fnbVFOin S).mkQ).flip (by
    intro g hg
    rw [LinearMap.mem_ker]
    ext f
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mulOmegaFn_mem_fnbVFO_right f.2 hg))

set_option maxHeartbeats 2000000 in
/-- **The product of `KCC`**: `[f] [g] = [f ⋆ g]`. -/
def kccMulBil : KCC S →ₗ[S.KRC] KCC S →ₗ[S.KRC] KCC S :=
  (fnbVFOin S).liftQ (kccMulAux S).flip (by
    intro f hf
    show (kccMulAux S).flip f = 0
    refine LinearMap.ext fun y => ?_
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    show (fnbVFOin S).mkQ (mulBil S f g) = 0
    exact (Submodule.Quotient.mk_eq_zero (fnbVFOin S)).mpr (mulOmegaFn_mem_fnbVFO_left hf g.2))

theorem kccMulBil_mk (f g : fnbOmega S) :
    kccMulBil S (kccMk S f) (kccMk S g) = kccMk S (mulBil S f g) := rfl

/-- The unit `𝟙_𝔐` of `fn^b(Ω)`. -/
def oneOmega : fnbOmega S := ⟨indicator S (mmVF S), mm_mem_fnbOmega⟩

instance : Mul (KCC S) := ⟨fun x y => kccMulBil S x y⟩

instance : One (KCC S) := ⟨kccMk S (oneOmega S)⟩

theorem kcc_mul_def (x y : KCC S) : x * y = kccMulBil S x y := rfl

theorem kcc_one_def : (1 : KCC S) = kccMk S (oneOmega S) := rfl

theorem kccMk_mul (f g : fnbOmega S) : kccMk S f * kccMk S g = kccMk S (mulBil S f g) := rfl

theorem kccMk_surjective : Function.Surjective (kccMk S) := Submodule.Quotient.mk_surjective _

theorem mulBil_assoc (f g h : fnbOmega S) : mulBil S (mulBil S f g) h = mulBil S f (mulBil S g h) :=
    Subtype.ext ((mulBil_apply S _ h).trans ((congrArg (fun u => mulOmegaFn S u (h : S.Fn 0)) (mulBil_apply S f g)).trans
      ((mulOmegaFn_assoc (S := S) (f : S.Fn 0) g h).trans
        ((congrArg (fun u => mulOmegaFn S (f : S.Fn 0) u) (mulBil_apply S g h)).symm.trans (mulBil_apply S f _).symm))))


theorem kcc_mul_assoc_mk (f g h : fnbOmega S) :
    kccMk S f * kccMk S g * kccMk S h = kccMk S f * (kccMk S g * kccMk S h) :=
  calc kccMk S f * kccMk S g * kccMk S h = kccMk S (mulBil S f g) * kccMk S h :=
        congrArg (· * kccMk S h) (kccMk_mul S f g)
    _ = kccMk S (mulBil S (mulBil S f g) h) := kccMk_mul S _ h
    _ = kccMk S (mulBil S f (mulBil S g h)) := congrArg (kccMk S) (mulBil_assoc S f g h)
    _ = kccMk S f * kccMk S (mulBil S g h) := (kccMk_mul S f _).symm
    _ = kccMk S f * (kccMk S g * kccMk S h) := congrArg (kccMk S f * ·) (kccMk_mul S g h).symm

theorem kcc_mul_assoc (x y z : KCC S) : x * y * z = x * (y * z) :=
  Submodule.Quotient.induction_on _ x fun f => Submodule.Quotient.induction_on _ y fun g =>
    Submodule.Quotient.induction_on _ z fun h => kcc_mul_assoc_mk S f g h

theorem mulBil_comm (f g : fnbOmega S) : mulBil S f g = mulBil S g f :=
  Subtype.ext ((mulBil_apply S f g).trans ((mulOmegaFn_comm (S := S) (f : S.Fn 0) g).trans (mulBil_apply S g f).symm))

theorem kcc_mul_comm (x y : KCC S) : x * y = y * x :=
  Submodule.Quotient.induction_on _ x fun f => Submodule.Quotient.induction_on _ y fun g =>
    (kccMk_mul S f g).trans ((congrArg (kccMk S) (mulBil_comm S f g)).trans (kccMk_mul S g f).symm)

theorem mulBil_one (g : fnbOmega S) : mulBil S (oneOmega S) g = g :=
  Subtype.ext ((mulBil_apply S _ g).trans (one_mulOmegaFn (g : S.Fn 0) g.2.1))

theorem kcc_one_mul (x : KCC S) : 1 * x = x :=
  Submodule.Quotient.induction_on _ x fun g =>
    (kccMk_mul S (oneOmega S) g).trans (congrArg (kccMk S) (mulBil_one S g))

theorem kcc_right_distrib (x y z : KCC S) : (x + y) * z = x * z + y * z :=
  LinearMap.map_add₂ (kccMulBil S) x y z

theorem kcc_zero_mul (x : KCC S) : 0 * x = 0 :=
  LinearMap.map_zero₂ (kccMulBil S) x

/-- **`KCC` is a commutative ring** with product the normalized convolution and unit `𝟙_𝔐`
. -/
instance commRing : CommRing (KCC S) where
  __ := (inferInstance : AddCommGroup (KCC S))
  mul := (· * ·)
  one := 1
  mul_assoc := kcc_mul_assoc S
  one_mul := kcc_one_mul S
  mul_one x := (kcc_mul_comm S x 1).trans (kcc_one_mul S x)
  left_distrib x y z := map_add (kccMulBil S x) y z
  right_distrib := kcc_right_distrib S
  zero_mul := kcc_zero_mul S
  mul_zero x := map_zero (kccMulBil S x)
  mul_comm := kcc_mul_comm S

theorem kcc_smul_mul (r : S.KRC) (x y : KCC S) : r • x * y = r • (x * y) :=
  LinearMap.map_smul₂ (kccMulBil S) r x y

theorem kcc_mul_smul (r : S.KRC) (x y : KCC S) : x * r • y = r • (x * y) :=
  map_smul (kccMulBil S x) r y

/-- **`KCC` is a `KRC`-algebra.** -/
instance algebra : Algebra S.KRC (KCC S) := Algebra.ofModule (kcc_smul_mul S) (kcc_mul_smul S)


theorem algebraMap_eq_krcToKCC (r : S.KRC) : algebraMap S.KRC (KCC S) r = krcToKCC S r :=
  (Algebra.algebraMap_eq_smul_one r).trans
    (congrArg (r • ·) (congrArg (kccMk S) (Subtype.ext expFn_zero.symm)))

/-- **`KRC → KCC` is an injective ring homomorphism**. -/
theorem algebraMap_injective : Function.Injective (algebraMap S.KRC (KCC S)) := fun x y h =>
  krcToKCC_injective S ((algebraMap_eq_krcToKCC S x).symm.trans (h.trans (algebraMap_eq_krcToKCC S y)))

/-! ### The characters `e_ω`, `ω = θ(C)`, `C ∈ VF(S)` -/

theorem expClass_add (C C' : VFType (M := M)) (hC : C.val ∈ S.base.real) (hC' : C'.val ∈ S.base.real) :
    expClass S C hC * expClass S C' hC' = expClass S (C + C') (add_mem_base S hC hC') :=
  (kccMk_mul S _ _).trans (congrArg (kccMk S) (Subtype.ext ((mulBil_apply S _ _).trans (expFn_mul_expFn C C' hC hC'))))

theorem expClass_zero : expClass S 0 (zero_mem_base S) = 1 :=
  congrArg (kccMk S) (Subtype.ext expFn_zero)

theorem expClass_congr {C C' : VFType (M := M)} (e : C = C') (hC : C.val ∈ S.base.real) (hC' : C'.val ∈ S.base.real) :
    expClass S C hC = expClass S C' hC' := by
  subst e; rfl

theorem expClass_mul_neg (C : VFType (M := M)) (hC : C.val ∈ S.base.real) :
    expClass S C hC * expClass S (-C) (neg_mem_base S hC) = 1 :=
  (expClass_add S C (-C) hC _).trans ((expClass_congr S (add_neg_cancel C) _ _).trans (expClass_zero S))

/-- `e_C` as a unit of `KCC`. -/
def expUnit (C : VFType (M := M)) (hC : C.val ∈ S.base.real) : (KCC S)ˣ where
  val := expClass S C hC
  inv := expClass S (-C) (neg_mem_base S hC)
  val_inv := expClass_mul_neg S C hC
  inv_val := (mul_comm _ _).trans (expClass_mul_neg S C hC)

/-- The additive group `VF(S)` of points of the base. -/
def vfBase : AddSubgroup (VFType (M := M)) where
  carrier := {C | C.val ∈ S.base.real}
  add_mem' := add_mem_base S
  zero_mem' := zero_mem_base S
  neg_mem' := neg_mem_base S

/-- **`C ↦ e_C` is a homomorphism `VF(S) → KCC^×`**. -/
def expHom : Multiplicative (vfBase S) →* (KCC S)ˣ where
  toFun C := expUnit S (Multiplicative.toAdd C).1 (Multiplicative.toAdd C).2
  map_one' := Units.ext (expClass_zero S)
  map_mul' a b := Units.ext (expClass_add S _ _ _ _).symm

theorem expHom_apply (C : vfBase S) : ((expHom S (Multiplicative.ofAdd C) : (KCC S)ˣ) : KCC S) = expClass S C.1 C.2 := rfl

/-- `e_C = e_{C'}` when `C - C' ∈ 𝔐` (unconditionally). -/
theorem expFn_eq_of_sub_mem {C C' : VFType (M := M)} (hC : C.val ∈ S.base.real) (hC' : C'.val ∈ S.base.real)
    (h : C - C' ∈ MMset) : expFn S C hC = expFn S C' hC' := by
  apply Fn.ext
  intro d
  have hiff : d 0 - C ∈ MMset ↔ d 0 - C' ∈ MMset := by
    constructor
    · intro hd
      have := MMset_add hd h
      rwa [show d 0 - C + (C - C') = d 0 - C' by ring] at this
    · intro hd
      have := MMset_sub hd h
      rwa [show d 0 - C' - (C - C') = d 0 - C by ring] at this
  exact (expFn_value C hC d).trans ((if_congr hiff rfl rfl).trans (expFn_value C' hC' d).symm)

set_option maxHeartbeats 1000000 in
/-- Values of an `𝒪`-invariant function at two points of `VF(S)` that differ by an element of `𝒪`,
compared in `KRC(S)`. -/
theorem ooInv_eval (F : S.Fn 0) (hF : IsInvariant S OOset F) (x e : VFType (M := M))
    (hx : x.val ∈ S.base.real) (he : e.val ∈ S.base.real) (heO : e ∈ OOset)
    (P : (S.extendVF (fun _ : Fin 1 => x)).Le S) (P' : (S.extendVF (fun _ : Fin 1 => x - e)).Le S) :
    krcExt P (F.value (fun _ => x)) = krcExt P' (F.value (fun _ => x - e)) := by
  have hsn := snoc_mem (U := S) (fun _ : Fin 1 => x) e (fun _ => hx) he
  have Q : (S.extendVF (Fin.snoc (fun _ : Fin 1 => x) e)).Le S := le_of_eq' (extendVF_eq_self S _ hsn)
  have h1 : (S.extendVF (fun _ : Fin 1 => x)).Le (S.extendVF (Fin.snoc (fun _ : Fin 1 => x) e)) :=
    S.le_extendVF_of_mem _ _ (snoc_left_mem (S := S) (fun _ : Fin 1 => x) e)
  have h2 : (S.extendVF (fun _ : Fin 1 => x - e)).Le (S.extendVF (Fin.snoc (fun _ : Fin 1 => x) e)) :=
    S.le_extendVF_of_mem _ _ (fun _ => sub_mem_base _ (snoc_left_mem (S := S) (fun _ : Fin 1 => x) e 0)
      (snoc_right_mem _ _))
  have key := hF (fun _ => x) (fun _ => x - e) e heO (fun i => i.elim0) rfl h1 h2
  exact (krcExt_comp h1 Q _).symm.trans ((congrArg (krcExt Q) key).trans (krcExt_comp h2 Q _))

theorem value_sub' {n : ℕ} (f g : S.Fn n) (p : Fin (n+1) → VFType (M := M)) :
    (f - g).value p = f.value p - g.value p :=
  (congrArg (fun F : S.Fn n => F.value p) (sub_eq_add_neg f g)).trans
    ((Fn.value_add _ _ p).trans ((congrArg (f.value p + ·) (Fn.value_neg g p)).trans (sub_eq_add_neg _ _).symm))

/-- If `e_D - e_0` is `𝒪`-invariant and `D ∉ 𝔐`, then `KRC = 0`. -/
theorem krc_trivial_of_exp (D : VFType (M := M)) (hD : D.val ∈ S.base.real) (hDM : D ∉ MMset)
    (hF : IsInvariant S OOset (expFn S D hD - expFn S 0 (zero_mem_base S))) : (1 : S.KRC) = 0 := by
  let F := expFn S D hD - expFn S 0 (zero_mem_base S)
  have ev : ∀ (y : VFType (M := M)) (P : (S.extendVF (fun _ : Fin 1 => y)).Le S),
      krcExt P (F.value (fun _ => y)) =
        (if y - D ∈ MMset then (1 : S.KRC) else 0) - (if y - 0 ∈ MMset then (1 : S.KRC) else 0) := by
    intro y P
    exact (congrArg (krcExt P) (value_sub' S _ _ _)).trans ((map_sub _ _ _).trans
      (congrArg₂ (· - ·) (krcExt_expFn_value D hD _ P) (krcExt_expFn_value 0 _ _ P)))
  have h1 := one_mem_base S
  have h0 := zero_mem_base S
  have hnD : 0 - D ∉ MMset := by rw [zero_sub, neg_mem_MMset_iff]; exact hDM
  have h00 : (0 : VFType (M := M)) - 0 ∈ MMset := by rw [sub_zero]; exact zero_mem_MMset
  have P0 : (S.extendVF (fun _ : Fin 1 => (0 : VFType (M := M)))).Le S := le_of_eq' (extendVF_eq_self S _ (fun _ => h0))
  have ev0 : krcExt P0 (F.value (fun _ => 0)) = 0 - 1 := by
    rw [ev]
    have a1 : (if (0 : VFType (M := M)) - D ∈ MMset then (1 : S.KRC) else 0) = 0 := if_neg hnD
    have a2 : (if (0 : VFType (M := M)) - 0 ∈ MMset then (1 : S.KRC) else 0) = 1 := if_pos h00
    simp only [a1, a2]
  by_cases hA : (1 : VFType (M := M)) - D ∈ MMset
  · -- compare `0` and `0 - 1`
    have hm1 : ((0 : VFType (M := M)) - 1).val ∈ S.base.real := sub_mem_base _ h0 h1
    have Pm : (S.extendVF (fun _ : Fin 1 => (0 : VFType (M := M)) - 1)).Le S :=
      le_of_eq' (extendVF_eq_self S _ (fun _ => hm1))
    have hb1 : (0 : VFType (M := M)) - 1 - D ∉ MMset := by
      intro hb
      have := MMset_sub hA hb
      rw [show (1 : VFType (M := M)) - D - (0 - 1 - D) = 2 by ring] at this
      exact two_not_mem_MMset S this
    have hb2 : (0 : VFType (M := M)) - 1 - 0 ∉ MMset := by
      rw [sub_zero, zero_sub, neg_mem_MMset_iff]; exact one_not_mem_MMset
    have evm : krcExt Pm (F.value (fun _ => 0 - 1)) = 0 - 0 := by
      rw [ev]
      have a1 : (if (0 : VFType (M := M)) - 1 - D ∈ MMset then (1 : S.KRC) else 0) = 0 := if_neg hb1
      have a2 : (if (0 : VFType (M := M)) - 1 - 0 ∈ MMset then (1 : S.KRC) else 0) = 0 := if_neg hb2
      simp only [a1, a2]
    have key := ooInv_eval S F hF 0 1 h0 h1 one_mem_OOset P0 Pm
    rw [ev0, evm] at key
    have := congrArg (· + 1) key
    simpa using this.symm
  · -- compare `1` and `1 - 1`
    have P1 : (S.extendVF (fun _ : Fin 1 => (1 : VFType (M := M)))).Le S := le_of_eq' (extendVF_eq_self S _ (fun _ => h1))
    have h11 : ((1 : VFType (M := M)) - 1).val ∈ S.base.real := sub_mem_base _ h1 h1
    have P11 : (S.extendVF (fun _ : Fin 1 => (1 : VFType (M := M)) - 1)).Le S :=
      le_of_eq' (extendVF_eq_self S _ (fun _ => h11))
    have hc2 : (1 : VFType (M := M)) - 0 ∉ MMset := by rw [sub_zero]; exact one_not_mem_MMset
    have ev1 : krcExt P1 (F.value (fun _ => 1)) = 0 - 0 := by
      rw [ev]
      have a1 : (if (1 : VFType (M := M)) - D ∈ MMset then (1 : S.KRC) else 0) = 0 := if_neg hA
      have a2 : (if (1 : VFType (M := M)) - 0 ∈ MMset then (1 : S.KRC) else 0) = 0 := if_neg hc2
      simp only [a1, a2]
    have hd1 : (1 : VFType (M := M)) - 1 - D ∉ MMset := by rw [sub_self]; exact hnD
    have hd2 : (1 : VFType (M := M)) - 1 - 0 ∈ MMset := by rw [sub_self]; exact h00
    have ev11 : krcExt P11 (F.value (fun _ => 1 - 1)) = 0 - 1 := by
      rw [ev]
      have a1 : (if (1 : VFType (M := M)) - 1 - D ∈ MMset then (1 : S.KRC) else 0) = 0 := if_neg hd1
      have a2 : (if (1 : VFType (M := M)) - 1 - 0 ∈ MMset then (1 : S.KRC) else 0) = 1 := if_pos hd2
      simp only [a1, a2]
    have key := ooInv_eval S F hF 1 1 h1 h1 one_mem_OOset P1 P11
    rw [ev1, ev11] at key
    have := congrArg (· + 1) key
    simpa using this

/-- **`Ω(S) → KCC^×` is injective if `KRC ≠ 0`**: `e_C = e_{C'}` iff `C - C' ∈ 𝔐`.
The hypothesis `KRC ≠ 0` is kept explicit. -/
theorem expClass_eq_iff (hK : Nontrivial S.KRC) {C C' : VFType (M := M)} (hC : C.val ∈ S.base.real)
    (hC' : C'.val ∈ S.base.real) :
    expClass S C hC = expClass S C' hC' ↔ C - C' ∈ MMset := by
  constructor
  · intro h
    by_contra hn
    have hD : (C - C').val ∈ S.base.real := sub_mem_base _ hC hC'
    have e2 : expClass S C hC * expClass S (-C') (neg_mem_base S hC') =
        expClass S C' hC' * expClass S (-C') (neg_mem_base S hC') :=
      congrArg (· * expClass S (-C') (neg_mem_base S hC')) h
    have e3 : expClass S (C - C') hD = expClass S 0 (zero_mem_base S) :=
      (expClass_congr S (sub_eq_add_neg C C') hD _).trans ((expClass_add S C (-C') hC _).symm.trans
        (e2.trans ((expClass_mul_neg S C' hC').trans (expClass_zero S).symm)))
    have e4 := (kccMk_eq_iff S _ _).mp e3
    exact one_ne_zero (krc_trivial_of_exp S (C - C') hD hn e4.1)
  · intro h
    exact congrArg (kccMk S) (Subtype.ext (expFn_eq_of_sub_mem S hC hC' h))

end FourierSection3
