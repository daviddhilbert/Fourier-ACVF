import FourierSection3.BallProduct
import FourierSection3.ConvBounded
import FourierSection3.ConvKCCLinear

/-!
# Proposition 3.16 and Corollary 3.17 for a definable subgroup `A ⊆ VF^{m+1}`

A function on `A` is a function on `VF^{m+1}` that vanishes off `A`: `ifn(A)` is the submodule of
`ifn(VF^{m+1})` of the classes with a representative `F` such that `F(a, d) = 0` for `a ∉ A`
(`ifnA`, `restrA S A F = F`). For such `F` and `G` the convolution over `A`,
`(a, d) ↦ 𝐪 ∫_{(y, b), b ∈ A} F(b, y) G(a - b, d - y)` (`convRepA`), is the convolution over
`VF^{m+1}` (`convRepA_eq`), and it vanishes off `A` since `b ∈ A` and `a - b ∈ A` imply `a ∈ A`
(`convRep_restrA`). Hence (**Proposition 3.16**) the convolution of two integrable functions on `A`
exists and is integrable on `A` (`convIfn_mem_ifnA`), and the convolution on `ifn(A)`
(`convIfnA`) is `KRC`-bilinear, `KCC`-bilinear (`ifn(A)` is stable under the action of `KCC`,
`actKCC_mem_ifnA`; `convIfnA_actKCC_left/right`), commutative and associative
(`convIfnA_comm`, `convIfnA_assoc`). **Corollary 3.17**: `ifn^b(A) = ifn(A) ∩ ifn^b(VF^{m+1})` is
closed under convolution and is a commutative ring without unit (`IfnBA.nonUnitalCommRing`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-- **A subgroup of `VF^{m+1}` definable over `S`.** -/
structure VFSubgroup (m : ℕ) where
  set : VFSet S m
  zero_mem : (0 : Fin (m+1) → VFType (M := M)) ∈ set.carrier
  add_mem : ∀ x y, x ∈ set.carrier → y ∈ set.carrier → x + y ∈ set.carrier
  neg_mem : ∀ x, x ∈ set.carrier → -x ∈ set.carrier

variable {S}

/-- The underlying additive subgroup. -/
def VFSubgroup.toAddSubgroup {m : ℕ} (A : VFSubgroup S m) : AddSubgroup (Fin (m+1) → VFType (M := M)) where
  carrier := A.set.carrier
  zero_mem' := A.zero_mem
  add_mem' := A.add_mem _ _
  neg_mem' := A.neg_mem _

variable {m : ℕ}

/-! ### Restriction to `A` -/

theorem restrA_value (A : VFSet S m) (F : S.Fn (m+1)) (w : Fin (m+1+1) → VFType (M := M)) :
    (restrA S A F).value w = (if (selInit S m).toFun w ∈ A.carrier then 1 else 0) * F.value w :=
  (Fn.value_mul _ _ w).trans (congrArg (· * _) (value_pull_ind _ _ w))

theorem restrA_value_eq_zero {A : VFSet S m} (F : S.Fn (m+1)) {w : Fin (m+1+1) → VFType (M := M)}
    (hw : (selInit S m).toFun w ∉ A.carrier) : (restrA S A F).value w = 0 := by
  rw [restrA_value, if_neg hw, zero_mul]

theorem restrA_add (A : VFSet S m) (F G : S.Fn (m+1)) : restrA S A (F + G) = restrA S A F + restrA S A G :=
  mul_add _ _ _

theorem restrA_smul (A : VFSet S m) (c : S.KRC) (F : S.Fn (m+1)) : restrA S A (c • F) = c • restrA S A F :=
  mul_smul_comm _ _ _

theorem restrA_zero (A : VFSet S m) : restrA S A (0 : S.Fn (m+1)) = 0 := mul_zero _

variable (S) in
/-- **`ifn(A)`**: the classes with a representative vanishing off `A`. -/
def ifnA (A : VFSet S m) : Submodule S.KRC (Ifn S m) where
  carrier := {f | ∃ F : intRepSubmodule S m, Submodule.Quotient.mk F = f ∧ restrA S A F = F}
  add_mem' := by
    rintro f g ⟨F, rfl, hF⟩ ⟨G, rfl, hG⟩
    refine ⟨F + G, rfl, ?_⟩
    show restrA S A ((F : S.Fn (m+1)) + G) = (F : S.Fn (m+1)) + G
    rw [restrA_add, hF, hG]
  zero_mem' := ⟨0, rfl, restrA_zero A⟩
  smul_mem' c f := by
    rintro ⟨F, rfl, hF⟩
    refine ⟨c • F, rfl, ?_⟩
    show restrA S A (c • (F : S.Fn (m+1))) = c • (F : S.Fn (m+1))
    rw [restrA_smul, hF]

/-! ### The convolution of functions vanishing off `A` vanishes off `A` -/

theorem selInit_projBY_add_diffADBY (z : Fin (convN m + 1) → VFType (M := M)) :
    (selInit S m).toFun ((projBY S m).toFun z) + (selInit S m).toFun ((diffADBY S m).toFun z) =
      (selA S m).toFun z := by
  funext i
  rw [Pi.add_apply, selInit_projBY, selInit_diffADBY, selA_apply]
  abel

/-- **`𝟙_A(b) 𝟙_A(a - b) = 𝟙_A(a) 𝟙_A(b) 𝟙_A(a - b)`** in the convolution integrand. -/
theorem convK_restrA (A : VFSubgroup S m) (F G : S.Fn (m+1)) :
    convK S (restrA S A.set F) (restrA S A.set G) =
      convK S (restrA S A.set F) (restrA S A.set G) * (indicator S A.set).pull (selA S m) := by
  apply Fn.ext
  intro z
  refine Eq.trans ?_ (Fn.value_mul _ _ z).symm
  rw [value_pull_ind]
  by_cases ha : (selA S m).toFun z ∈ A.set.carrier
  · rw [if_pos ha, mul_one]
  · rw [if_neg ha, mul_zero]
    have e := (Fn.value_mul ((restrA S A.set F).pull (projBY S m)) ((restrA S A.set G).pull (diffADBY S m)) z).trans
      (congrArg₂ (· * ·) (Fn.value_pull _ _ z) (Fn.value_pull _ _ z))
    refine e.trans ?_
    by_cases hb : (selInit S m).toFun ((projBY S m).toFun z) ∈ A.set.carrier
    · have hab : (selInit S m).toFun ((diffADBY S m).toFun z) ∉ A.set.carrier := fun h => ha (by
        have hs := A.add_mem _ _ hb h
        rwa [selInit_projBY_add_diffADBY] at hs)
      rw [restrA_value_eq_zero G hab, map_zero, mul_zero]
    · rw [restrA_value_eq_zero F hb, map_zero, zero_mul]

/-- **The convolution of two functions vanishing off `A` vanishes off `A`.** -/
theorem convRep_restrA (A : VFSubgroup S m) (F G : S.Fn (m+1)) :
    restrA S A.set (convRep S (restrA S A.set F) (restrA S A.set G)) =
      convRep S (restrA S A.set F) (restrA S A.set G) := by
  have h := headIntegralIter_mul_sel (S := S) (p := m+1) (b := m) (indicator S A.set) ((m+1)+1)
    (convK S (restrA S A.set F) (restrA S A.set G)) (Fin.castSucc : Fin (m+1) → Fin (m+1+1))
  calc restrA S A.set (convRep S (restrA S A.set F) (restrA S A.set G))
      = (indicator S A.set).pull (selInit S m) *
          (S.q • Fn.headIntegralIter ((m+1)+1) (convK S (restrA S A.set F) (restrA S A.set G))) := rfl
    _ = S.q • (Fn.headIntegralIter ((m+1)+1) (convK S (restrA S A.set F) (restrA S A.set G)) *
          (indicator S A.set).pull (selPointMap S (Fin.castSucc : Fin (m+1) → Fin (m+1+1)))) := by
        rw [mul_smul_comm, mul_comm]; rfl
    _ = S.q • Fn.headIntegralIter ((m+1)+1) (convK S (restrA S A.set F) (restrA S A.set G) *
          (indicator S A.set).pull (selA S m)) := congrArg (S.q • ·) h.symm
    _ = convRep S (restrA S A.set F) (restrA S A.set G) :=
        congrArg (fun K => S.q • Fn.headIntegralIter ((m+1)+1) K) (convK_restrA A F G).symm

/-- **Proposition 3.16 (existence)**: the convolution of two integrable functions on `A` is an
integrable function on `A`. -/
theorem convIfn_mem_ifnA (A : VFSubgroup S m) {f g : Ifn S m} (hf : f ∈ ifnA S A.set) (hg : g ∈ ifnA S A.set) :
    convIfn S m f g ∈ ifnA S A.set := by
  obtain ⟨F, rfl, hF⟩ := hf
  obtain ⟨G, rfl, hG⟩ := hg
  refine ⟨⟨convRep S F G, convRep_mem F.2 G.2⟩, rfl, ?_⟩
  show restrA S A.set (convRep S F G) = convRep S F G
  have e : convRep S (F : S.Fn (m+1)) G = convRep S (restrA S A.set F) (restrA S A.set G) := by rw [hF, hG]
  rw [e]
  exact convRep_restrA A F G

/-! ### The convolution over `A` -/

variable (S) in
/-- The `b`-block of the coordinates `(y, b, a, d)`. -/
def selB (m : ℕ) : S.VFPointMap (convN m) m := selPointMap S (fun i => idxBY m i.castSucc)

variable (S) in
/-- **The convolution over `A`**: `(a, d) ↦ 𝐪 ∫_{(y, b), b ∈ A} F(b, y) G(a - b, d - y)`. -/
def convRepA (A : VFSet S m) (F G : S.Fn (m+1)) : S.Fn (m+1) :=
  S.q • Fn.headIntegralIter ((m+1)+1) ((indicator S A).pull (selB S m) * convK S F G)

/-- **The convolution over `A` is the convolution over `VF^{m+1}`** for `F` vanishing off `A`. -/
theorem convRepA_eq {A : VFSet S m} {F : S.Fn (m+1)} (hF : restrA S A F = F) (G : S.Fn (m+1)) :
    convRepA S A F G = convRep S F G := by
  have h : (indicator S A).pull (selB S m) * convK S F G = convK S F G := by
    apply Fn.ext
    intro z
    refine (Fn.value_mul _ _ z).trans ?_
    rw [value_pull_ind]
    by_cases hb : (selB S m).toFun z ∈ A.carrier
    · rw [if_pos hb, one_mul]
    · rw [if_neg hb, zero_mul]
      have hb' : (selInit S m).toFun ((projBY S m).toFun z) ∉ A.carrier := hb
      have e := (Fn.value_mul (F.pull (projBY S m)) (G.pull (diffADBY S m)) z).trans
        (congrArg₂ (· * ·) (Fn.value_pull _ _ z) (Fn.value_pull _ _ z))
      refine (e.trans ?_).symm
      have h0 : F.value ((projBY S m).toFun z) = 0 := by
        rw [← hF]; exact restrA_value_eq_zero F hb'
      rw [h0, map_zero, zero_mul]
  unfold convRepA convRep
  rw [h]

/-! ### The action of `KCC` -/

theorem actG_restrA (A : VFSet S m) (c : S.Fn 0) (F : S.Fn (m+1)) :
    actG S c (restrA S A F) =
      actG S c F * (indicator S A).pull (selPointMap S (Fin.succ ∘ (Fin.castSucc : Fin (m+1) → Fin (m+1+1)))) := by
  unfold actG restrA
  rw [Fn.pull_mul, pull_pull_eq (indicator S A) (selInit S m) (shiftPointMap S m)
    (selPointMap S (Fin.succ ∘ (Fin.castSucc : Fin (m+1) → Fin (m+1+1)))) (fun z => by
      funext i
      show shiftPt z (Fin.castSucc i) = z (Fin.castSucc i).succ
      simp only [shiftPt, Fin.lastCases_castSucc])]
  ring

theorem actRep_restrA (A : VFSet S m) (c : S.Fn 0) (F : S.Fn (m+1)) :
    actRep S c (restrA S A F) = restrA S A (actRep S c F) := by
  unfold actRep
  rw [actG_restrA, headIntegral_mul_sel]
  show S.q • (Fn.headIntegral (actG S c F) * (indicator S A).pull (selInit S m)) =
    (indicator S A).pull (selInit S m) * (S.q • Fn.headIntegral (actG S c F))
  rw [mul_smul_comm, mul_comm]

/-- **`ifn(A)` is stable under the action of `KCC`.** -/
theorem actKCC_mem_ifnA (A : VFSet S m) (x : KCC S) {f : Ifn S m} (hf : f ∈ ifnA S A) :
    actKCC S m x f ∈ ifnA S A := by
  obtain ⟨F, rfl, hF⟩ := hf
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    refine ⟨⟨actRep S (c : S.Fn 0) F, actRep_mem c.2 F.2⟩, rfl, ?_⟩
    show restrA S A (actRep S (c : S.Fn 0) F) = actRep S (c : S.Fn 0) F
    rw [← actRep_restrA, hF]

/-! ### The convolution on `ifn(A)` -/

variable (S) in
/-- **The convolution on `ifn(A)`** (Proposition 3.16), `KRC`-bilinear. -/
def convIfnA (A : VFSubgroup S m) : ifnA S A.set →ₗ[S.KRC] ifnA S A.set →ₗ[S.KRC] ifnA S A.set :=
  LinearMap.mk₂ S.KRC (fun f g => ⟨convIfn S m f g, convIfn_mem_ifnA A f.2 g.2⟩)
    (fun f f' g => Subtype.ext (LinearMap.map_add₂ (convIfn S m) (f : Ifn S m) f' g))
    (fun c f g => Subtype.ext (LinearMap.map_smul₂ (convIfn S m) c (f : Ifn S m) g))
    (fun f g g' => Subtype.ext (map_add (convIfn S m (f : Ifn S m)) (g : Ifn S m) g'))
    (fun c f g => Subtype.ext (map_smul (convIfn S m (f : Ifn S m)) c (g : Ifn S m)))

theorem convIfnA_coe (A : VFSubgroup S m) (f g : ifnA S A.set) :
    ((convIfnA S A f g : ifnA S A.set) : Ifn S m) = convIfn S m f g := rfl

/-- **The convolution on `ifn(A)` is commutative.** -/
theorem convIfnA_comm (A : VFSubgroup S m) (f g : ifnA S A.set) : convIfnA S A f g = convIfnA S A g f :=
  Subtype.ext (convIfn_comm (f : Ifn S m) g)

/-- **The convolution on `ifn(A)` is associative.** -/
theorem convIfnA_assoc (A : VFSubgroup S m) (f g h : ifnA S A.set) :
    convIfnA S A (convIfnA S A f g) h = convIfnA S A f (convIfnA S A g h) :=
  Subtype.ext (convIfn_assoc (f : Ifn S m) g h)

variable (S) in
/-- The action of `x ∈ KCC` on `ifn(A)`. -/
def actKCCA (A : VFSet S m) (x : KCC S) : ifnA S A →ₗ[S.KRC] ifnA S A where
  toFun f := ⟨actKCC S m x f, actKCC_mem_ifnA A x f.2⟩
  map_add' f g := Subtype.ext (map_add (actKCC S m x) (f : Ifn S m) g)
  map_smul' c f := Subtype.ext (map_smul (actKCC S m x) c (f : Ifn S m))

/-- **The convolution on `ifn(A)` is `KCC`-bilinear**: `(x f) * g = x (f * g)`. -/
theorem convIfnA_actKCC_left (A : VFSubgroup S m) (x : KCC S) (f g : ifnA S A.set) :
    convIfnA S A (actKCCA S A.set x f) g = actKCCA S A.set x (convIfnA S A f g) :=
  Subtype.ext (convIfn_actKCC_left x (f : Ifn S m) g)

theorem convIfnA_actKCC_right (A : VFSubgroup S m) (x : KCC S) (f g : ifnA S A.set) :
    convIfnA S A f (actKCCA S A.set x g) = actKCCA S A.set x (convIfnA S A f g) :=
  Subtype.ext (convIfn_actKCC_right x (f : Ifn S m) g)

/-! ### Corollary 3.17 -/

variable (S) in
/-- **`ifn^b(A)`**: integrable functions on `A` with bounded support. -/
def IfnBA (A : VFSubgroup S m) : Submodule S.KRC (Ifn S m) := IfnB S m ⊓ ifnA S A.set

theorem convIfn_mem_IfnBA (A : VFSubgroup S m) {f g : Ifn S m} (hf : f ∈ IfnBA S A) (hg : g ∈ IfnBA S A) :
    convIfn S m f g ∈ IfnBA S A :=
  ⟨convIfn_mem_IfnB hf.1 hg.1, convIfn_mem_ifnA A hf.2 hg.2⟩

instance (A : VFSubgroup S m) : Mul (IfnBA S A) := ⟨fun f g => ⟨convIfn S m f g, convIfn_mem_IfnBA A f.2 g.2⟩⟩

theorem IfnBA_mul_coe (A : VFSubgroup S m) (f g : IfnBA S A) :
    ((f * g : IfnBA S A) : Ifn S m) = convIfn S m f g := rfl

/-- **Corollary 3.17**: `ifn^b(A)` is a commutative ring under convolution (without unit), for a
definable subgroup `A` of `VF^{m+1}`. -/
instance IfnBA.nonUnitalCommRing (A : VFSubgroup S m) : NonUnitalCommRing (IfnBA S A) where
  __ := (inferInstance : AddCommGroup (IfnBA S A))
  mul := (· * ·)
  mul_assoc f g h := Subtype.ext (convIfn_assoc (f : Ifn S m) g h)
  mul_comm f g := Subtype.ext (convIfn_comm (f : Ifn S m) g)
  left_distrib f g h := Subtype.ext (map_add (convIfn S m (f : Ifn S m)) (g : Ifn S m) (h : Ifn S m))
  right_distrib f g h := Subtype.ext (LinearMap.map_add₂ (convIfn S m) (f : Ifn S m) (g : Ifn S m) (h : Ifn S m))
  zero_mul f := Subtype.ext (LinearMap.map_zero₂ (convIfn S m) (f : Ifn S m))
  mul_zero f := Subtype.ext (map_zero (convIfn S m (f : Ifn S m)))

end FourierSection3
