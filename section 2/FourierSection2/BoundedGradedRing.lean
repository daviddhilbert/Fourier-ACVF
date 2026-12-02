import FourierSection2.BoundedGroupProduct
import Mathlib.Algebra.DirectSum.Ring
import FourierSection2.BoundedGrading

/-!
# The graded ring of Grothendieck groups

The product `mulK` on the Grothendieck groups `KGroup m` of `μ_Γ VF^⋄[m]` is commutative, associative
and unital up to the degree casts (`mulK_comm`, `mulK_assoc`, `mulK_one`, `one_mulK`), so
`⨁ m, KGroup m` is a graded commutative ring (`gcommRing`). The classes of objects define a ring
map `toGraded : K μ_Γ VF^⋄[*] → ⨁ m, KGroup m`, and since `DirectSum.of` is injective:

**`gcl_eq_of_cls_eq`:** two objects of one degree with the same class in
`K μ_Γ VF^⋄[*]` have the same class in the Grothendieck group `K μ_Γ VF^⋄[m]`.

Hypotheses: `ACVF(0,0)`, saturation, a small base `S` with a nontrivial definable value, and `0`,
`1`, `-1` named in `S`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondGrothendieck DiamondIntegral.Section6.DiamondProduct

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : Set M} {k l : ℕ}
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-! ### Degree casts -/

/-- The cast of a Grothendieck group along an equation of degrees. -/
def castK (h : k = l) : KGroup S G hc k →+ KGroup S G hc l := h ▸ AddMonoidHom.id _

theorem castK_gcl (h : k = l) (A : VFObject (M := M) S k) :
    castK hc G h (gcl hc G A) = gcl hc G (h ▸ A) := by
  subst h
  rfl

theorem heq_of_castK (h : k = l) (a : KGroup S G hc k) (b : KGroup S G hc l)
    (e : castK hc G h a = b) : HEq a b := by
  subst h
  exact heq_of_eq e

/-! ### The laws of the product on classes -/

section Laws

variable (h1 : (1 : VF M).val ∈ S) (hm1 : (-1 : VF M).val ∈ S) (h0S : (0 : VF M).val ∈ S)
variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include h1 hm1 h0S hΓ in
/-- **Commutativity of the product**, up to the degree cast. -/
theorem mulK_comm (x : KGroup S G hc k) (y : KGroup S G hc l) :
    castK hc G (Nat.add_comm k l) (mulK hc G h00 hκ hs hv hsmall x y) =
      mulK hc G h00 hκ hs hv hsmall y x := by
  have key : (castK hc G (Nat.add_comm k l)).comp (mulK hc G h00 hκ hs hv hsmall x) =
      (mulK (k := l) (l := k) hc G h00 hκ hs hv hsmall).flip x := by
    revert x
    have hx : (AddMonoidHom.compHom (castK hc G (Nat.add_comm k l))).comp
        (mulK (k := k) (l := l) hc G h00 hκ hs hv hsmall) =
        (mulK (k := l) (l := k) hc G h00 hκ hs hv hsmall).flip := by
      refine kgroup_hom_ext hc G (fun A => kgroup_hom_ext hc G (fun B => ?_))
      show castK hc G (Nat.add_comm k l) (mulK hc G h00 hκ hs hv hsmall (gcl hc G A) (gcl hc G B)) =
        mulK hc G h00 hκ hs hv hsmall (gcl hc G B) (gcl hc G A)
      rw [mulK_gcl, mulK_gcl, castK_gcl]
      exact gcl_iso hc G (product_comm_iso h1 hm1 h0S G h00 hc hκ hs hv hsmall hΓ A B)
    intro x
    exact congrArg (fun F : KGroup S G hc k →+ KGroup S G hc l →+ KGroup S G hc (l + k) => F x) hx
  exact congrArg (fun F : KGroup S G hc l →+ KGroup S G hc (l + k) => F y) key

/-- The product with the point on the right is the object itself. -/
theorem product_point_right (A : VFObject (M := M) S k) :
    VFObject.product hc A (pointObject hc S) = A := by
  refine obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
  · show p ∈ (mixedProductDomain A.carrier (pointObject hc S).carrier).carrier ↔ p ∈ A.carrier.carrier
    rw [mem_mixedProductDomain]
    exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩
  · refine (productForm_value hc A (pointObject hc S) p.1 p.2 hA).trans ?_
    exact mul_one _

/-- **Right unit law**: `x · [point] = x`. -/
theorem mulK_one (x : KGroup S G hc k) :
    mulK hc G h00 hκ hs hv hsmall x (gcl hc G (pointObject hc S)) = x := by
  have key : (mulK (k := k) (l := 0) hc G h00 hκ hs hv hsmall).flip (gcl hc G (pointObject hc S)) =
      AddMonoidHom.id _ := by
    refine kgroup_hom_ext hc G (fun A => ?_)
    show mulK hc G h00 hκ hs hv hsmall (gcl hc G A) (gcl hc G (pointObject hc S)) = gcl hc G A
    rw [mulK_gcl, product_point_right]
  exact congrArg (fun F : KGroup S G hc k →+ KGroup S G hc k => F x) key

end Laws

/-! ### Associativity of the product of objects -/

section Assoc

variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))
variable {n₁ n₂ n₃ : ℕ}

include h00 hκ hs hv hsmall hΓ in
/-- **Products of objects are associative up to isomorphism** (after the degree cast). -/
theorem product_assoc_iso (A : VFObject (M := M) S n₁) (B : VFObject (M := M) S n₂)
    (C : VFObject (M := M) S n₃) :
    Isomorphic G ((Nat.add_assoc n₁ n₂ n₃) ▸ VFObject.product hc (VFObject.product hc A B) C)
      (VFObject.product hc A (VFObject.product hc B C)) := by
  rw [← permObj_finCongr]
  let σ : Fin (n₁ + n₂ + n₃) ≃ Fin (n₁ + (n₂ + n₃)) := finCongr (Nat.add_assoc n₁ n₂ n₃)
  let e : Fin (A.labels + (B.labels + C.labels)) ≃ Fin (A.labels + B.labels + C.labels) :=
    finCongr (Nat.add_assoc A.labels B.labels C.labels).symm
  have E1 : ∀ x : Fin (n₁ + (n₂ + n₃)) → VF M,
      ((x ∘ σ) ∘ Fin.castAdd n₃) ∘ Fin.castAdd n₂ = x ∘ Fin.castAdd (n₂ + n₃) := fun x => by
    funext i
    exact congrArg x (Fin.ext (by simp [σ]))
  have E2 : ∀ x : Fin (n₁ + (n₂ + n₃)) → VF M,
      ((x ∘ σ) ∘ Fin.castAdd n₃) ∘ Fin.natAdd n₁ = (x ∘ Fin.natAdd n₁) ∘ Fin.castAdd n₃ := fun x => by
    funext i
    exact congrArg x (Fin.ext (by simp [σ]))
  have E3 : ∀ x : Fin (n₁ + (n₂ + n₃)) → VF M,
      (x ∘ σ) ∘ Fin.natAdd (n₁ + n₂) = (x ∘ Fin.natAdd n₁) ∘ Fin.natAdd n₂ := fun x => by
    funext i
    exact congrArg x (Fin.ext (by simp [σ, Nat.add_assoc]))
  have T1 : ∀ t : Fin (A.labels + B.labels + C.labels) → RVInfinity M,
      (t ∘ Fin.castAdd C.labels) ∘ Fin.castAdd B.labels = (t ∘ e) ∘ Fin.castAdd (B.labels + C.labels) :=
    fun t => by
      funext i
      exact congrArg t (Fin.ext (by simp [e]))
  have T2 : ∀ t : Fin (A.labels + B.labels + C.labels) → RVInfinity M,
      (t ∘ Fin.castAdd C.labels) ∘ Fin.natAdd A.labels =
        ((t ∘ e) ∘ Fin.natAdd A.labels) ∘ Fin.castAdd C.labels := fun t => by
    funext i
    exact congrArg t (Fin.ext (by simp [e]))
  have T3 : ∀ t : Fin (A.labels + B.labels + C.labels) → RVInfinity M,
      t ∘ Fin.natAdd (A.labels + B.labels) = ((t ∘ e) ∘ Fin.natAdd A.labels) ∘ Fin.natAdd B.labels :=
    fun t => by
      funext i
      exact congrArg t (Fin.ext (by simp [e, Nat.add_assoc]))
  have hmemX : ∀ (x : Fin (n₁ + (n₂ + n₃)) → VF M) (t : Fin (A.labels + B.labels + C.labels) → RVInfinity M),
      (x, t) ∈ (permObj σ (VFObject.product hc (VFObject.product hc A B) C)).carrier.carrier ↔
        ((((x ∘ σ) ∘ Fin.castAdd n₃) ∘ Fin.castAdd n₂, (t ∘ Fin.castAdd C.labels) ∘ Fin.castAdd B.labels) ∈
            A.carrier.carrier ∧
          (((x ∘ σ) ∘ Fin.castAdd n₃) ∘ Fin.natAdd n₁, (t ∘ Fin.castAdd C.labels) ∘ Fin.natAdd A.labels) ∈
            B.carrier.carrier) ∧
          ((x ∘ σ) ∘ Fin.natAdd (n₁ + n₂), t ∘ Fin.natAdd (A.labels + B.labels)) ∈ C.carrier.carrier :=
    fun x t => (mem_mixedProductDomain (mixedProductDomain A.carrier B.carrier) C.carrier (x ∘ σ, t)).trans
      (and_congr (mem_mixedProductDomain A.carrier B.carrier _) Iff.rfl)
  have hmemY : ∀ (x : Fin (n₁ + (n₂ + n₃)) → VF M) (t : Fin (A.labels + (B.labels + C.labels)) → RVInfinity M),
      (x, t) ∈ (VFObject.product hc A (VFObject.product hc B C)).carrier.carrier ↔
        (x ∘ Fin.castAdd (n₂ + n₃), t ∘ Fin.castAdd (B.labels + C.labels)) ∈ A.carrier.carrier ∧
          ((x ∘ Fin.natAdd n₁) ∘ Fin.castAdd n₃, (t ∘ Fin.natAdd A.labels) ∘ Fin.castAdd C.labels) ∈
            B.carrier.carrier ∧
          ((x ∘ Fin.natAdd n₁) ∘ Fin.natAdd n₂, (t ∘ Fin.natAdd A.labels) ∘ Fin.natAdd B.labels) ∈
            C.carrier.carrier :=
    fun x t => (mem_mixedProductDomain A.carrier (mixedProductDomain B.carrier C.carrier) (x, t)).trans
      (and_congr Iff.rfl (mem_mixedProductDomain B.carrier C.carrier _))
  have hmem : ∀ (x : Fin (n₁ + (n₂ + n₃)) → VF M) (t : Fin (A.labels + B.labels + C.labels) → RVInfinity M),
      (x, t) ∈ (permObj σ (VFObject.product hc (VFObject.product hc A B) C)).carrier.carrier ↔
        (x, t ∘ e) ∈ (VFObject.product hc A (VFObject.product hc B C)).carrier.carrier := by
    intro x t
    rw [hmemX, hmemY, E1, E2, E3, T1, T2, T3]
    exact and_assoc
  refine DiamondIntegral.Section7.LiftProducts.relabel_isomorphic (G := G) h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ _ _ e hmem
    (fun x t hA hB => ?_)
  rw [permObj_form]
  have hA' := (hmemX x t).mp hA
  have hB' := (hmemY x (t ∘ e)).mp hB
  have fX := (productForm_value hc (VFObject.product hc A B) C (x ∘ σ) t hA).trans
    (congrArg (fun g : Gamma M => g * gammaMapValue C.form ⟨_, hA'.2⟩)
      (productForm_value hc A B ((x ∘ σ) ∘ Fin.castAdd n₃) (t ∘ Fin.castAdd C.labels)
        ((mem_mixedProductDomain (mixedProductDomain A.carrier B.carrier) C.carrier (x ∘ σ, t)).mp hA).1))
  have fY := (productForm_value hc A (VFObject.product hc B C) x (t ∘ e) hB).trans
    (congrArg (fun g : Gamma M => gammaMapValue A.form ⟨_, hB'.1⟩ * g)
      (productForm_value hc B C (x ∘ Fin.natAdd n₁) ((t ∘ e) ∘ Fin.natAdd A.labels)
        ((mem_mixedProductDomain A.carrier (mixedProductDomain B.carrier C.carrier) (x, t ∘ e)).mp hB).2))
  have hAeq : gammaMapValue A.form ⟨_, hA'.1.1⟩ = gammaMapValue A.form ⟨_, hB'.1⟩ :=
    congrArg (gammaMapValue A.form) (Subtype.ext (Prod.ext (E1 x) (T1 t)))
  have hBeq : gammaMapValue B.form ⟨_, hA'.1.2⟩ = gammaMapValue B.form ⟨_, hB'.2.1⟩ :=
    congrArg (gammaMapValue B.form) (Subtype.ext (Prod.ext (E2 x) (T2 t)))
  have hCeq : gammaMapValue C.form ⟨_, hA'.2⟩ = gammaMapValue C.form ⟨_, hB'.2.2⟩ :=
    congrArg (gammaMapValue C.form) (Subtype.ext (Prod.ext (E3 x) (T3 t)))
  refine fX.trans (Eq.trans ?_ fY.symm)
  show gammaMapValue A.form ⟨_, hA'.1.1⟩ * gammaMapValue B.form ⟨_, hA'.1.2⟩ *
      gammaMapValue C.form ⟨_, hA'.2⟩ =
    gammaMapValue A.form ⟨_, hB'.1⟩ * (gammaMapValue B.form ⟨_, hB'.2.1⟩ * gammaMapValue C.form ⟨_, hB'.2.2⟩)
  rw [mul_assoc, hAeq, hBeq, hCeq]

end Assoc

/-! ### The laws on the groups -/

section GroupLaws

/-- Induction on the Grothendieck group: a property that holds for classes of objects and is
preserved by `0`, sums and opposites holds for every element. -/
theorem kgroup_induction {P : KGroup S G hc k → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hneg : ∀ x, P x → P (-x))
    (hg : ∀ A : VFObject (M := M) S k, P (gcl hc G A)) (x : KGroup S G hc k) : P x := by
  let H : AddSubgroup (KGroup S G hc k) := AddSubgroup.closure (Set.range (gcl hc G (S := S) (k := k)))
  have hπ : QuotientAddGroup.mk' H = 0 := kgroup_hom_ext hc G (fun A => by
    rw [AddMonoidHom.zero_apply]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨A, rfl⟩))
  have hx : x ∈ H := by
    have h := congrArg (fun F : KGroup S G hc k →+ KGroup S G hc k ⧸ H => F x) hπ
    exact (QuotientAddGroup.eq_zero_iff x).mp h
  refine AddSubgroup.closure_induction (p := fun y _ => P y) ?_ h0 (fun y z _ _ hy hz => hadd y z hy hz)
    (fun y _ hy => hneg y hy) hx
  rintro _ ⟨A, rfl⟩
  exact hg A

theorem castK_castK_self (h : k = l) (h' : l = k) (x : KGroup S G hc k) :
    castK hc G h' (castK hc G h x) = x := by
  subst h
  rfl

variable (h1 : (1 : VF M).val ∈ S) (hm1 : (-1 : VF M).val ∈ S) (h0S : (0 : VF M).val ∈ S)
variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

include h1 hm1 h0S hΓ in
/-- **Left unit law**: `[point] · x = x`, up to the degree cast. -/
theorem one_mulK (x : KGroup S G hc k) :
    castK hc G (Nat.zero_add k) (mulK hc G h00 hκ hs hv hsmall (gcl hc G (pointObject hc S)) x) = x := by
  have h := mulK_comm hc G h1 hm1 h0S h00 hκ hs hv hsmall hΓ x (gcl hc G (pointObject hc S))
  rw [mulK_one] at h
  rw [← h]
  exact castK_castK_self hc G _ _ x

variable {j : ℕ}

include hΓ in
/-- **Associativity of the product**, up to the degree cast. -/
theorem mulK_assoc (x : KGroup S G hc k) (y : KGroup S G hc l) (z : KGroup S G hc j) :
    castK hc G (Nat.add_assoc k l j)
        (mulK hc G h00 hκ hs hv hsmall (mulK hc G h00 hκ hs hv hsmall x y) z) =
      mulK hc G h00 hκ hs hv hsmall x (mulK hc G h00 hκ hs hv hsmall y z) := by
  induction x using kgroup_induction hc G with
  | h0 => simp only [map_zero, AddMonoidHom.zero_apply]
  | hadd x x' hx hx' => simp only [map_add, AddMonoidHom.add_apply, hx, hx']
  | hneg x hx => simp only [map_neg, AddMonoidHom.neg_apply, hx]
  | hg A =>
    induction y using kgroup_induction hc G with
    | h0 => simp only [map_zero, AddMonoidHom.zero_apply]
    | hadd y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']
    | hneg y hy => simp only [map_neg, AddMonoidHom.neg_apply, hy]
    | hg B =>
      induction z using kgroup_induction hc G with
      | h0 => simp only [map_zero]
      | hadd z z' hz hz' => simp only [map_add, hz, hz']
      | hneg z hz => simp only [map_neg, hz]
      | hg C =>
        rw [mulK_gcl, mulK_gcl, mulK_gcl, mulK_gcl, castK_gcl]
        exact gcl_iso hc G (product_assoc_iso hc G h00 hκ hs hv hsmall hΓ A B C)

end GroupLaws

/-! ### The graded ring and the comparison -/

section Ring

variable (h1 : (1 : VF M).val ∈ S) (hm1 : (-1 : VF M).val ∈ S) (h0S : (0 : VF M).val ∈ S)
variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

/-- **The graded commutative ring** `⨁ m, K μ_Γ VF^⋄[m]`. -/
@[reducible] def gcommRing : DirectSum.GCommRing (fun m : ℕ => KGroup S G hc m) :=
  letI : GradedMonoid.GMul (fun m : ℕ => KGroup S G hc m) :=
    ⟨fun x y => mulK hc G h00 hκ hs hv hsmall x y⟩
  letI : GradedMonoid.GOne (fun m : ℕ => KGroup S G hc m) := ⟨gcl hc G (pointObject hc S)⟩
  { mul_zero := fun a => map_zero _
    zero_mul := fun b => by
      show mulK hc G h00 hκ hs hv hsmall 0 b = 0
      simp only [map_zero, AddMonoidHom.zero_apply]
    mul_add := fun a b c => map_add _ b c
    add_mul := fun a b c => by
      show mulK hc G h00 hκ hs hv hsmall (a + b) c = _
      simp only [map_add, AddMonoidHom.add_apply]
      rfl
    one_mul := fun ⟨i, a⟩ => Sigma.ext (zero_add i)
      (heq_of_castK hc G (Nat.zero_add i) _ _ (one_mulK hc G h1 hm1 h0S h00 hκ hs hv hsmall hΓ a))
    mul_one := fun ⟨i, a⟩ => Sigma.ext (add_zero i) (heq_of_eq (mulK_one hc G h00 hκ hs hv hsmall a))
    mul_assoc := fun ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩ => Sigma.ext (add_assoc i j l)
      (heq_of_castK hc G (Nat.add_assoc i j l) _ _ (mulK_assoc hc G h00 hκ hs hv hsmall hΓ a b c))
    mul_comm := fun ⟨i, a⟩ ⟨j, b⟩ => Sigma.ext (add_comm i j)
      (heq_of_castK hc G (Nat.add_comm i j) _ _ (mulK_comm hc G h1 hm1 h0S h00 hκ hs hv hsmall hΓ a b))
    natCast := fun n => n • gcl hc G (pointObject hc S)
    natCast_zero := zero_nsmul _
    natCast_succ := fun n => succ_nsmul _ n
    intCast := fun z => z • gcl hc G (pointObject hc S)
    intCast_ofNat := fun n => natCast_zsmul _ n
    intCast_negSucc_ofNat := fun n => negSucc_zsmul _ n }

include h1 hm1 h0S h00 hκ hs hv hsmall hΓ in
/-- Two objects of one degree with the same class in `K μ_Γ VF^⋄[*]` have the same
class in the Grothendieck group of `μ_Γ VF^⋄[m]`. -/
theorem gcl_eq_of_cls_eq {m : ℕ} (A B : VFObject (M := M) S m)
    (h : (cls hc A : KD hc G S) = cls hc B) : gcl hc G A = gcl hc G B := by
  letI := gcommRing hc G h1 hm1 h0S h00 hκ hs hv hsmall hΓ
  let inv : DiamondIntegral.Section7.DiamondRing.RingInvariant G hc (pointObject hc S)
      (DirectSum ℕ (fun m : ℕ => KGroup S G hc m)) :=
    { value := fun m A => DirectSum.of (fun m : ℕ => KGroup S G hc m) m (gcl hc G A)
      unit := rfl
      product := fun k l A B => by
        rw [DirectSum.of_mul_of]
        exact congrArg _ (mulK_gcl hc G h00 hκ hs hv hsmall A B).symm
      iso := fun k A B hAB => by rw [gcl_iso hc G hAB]
      empty := fun k => by
        have h0 : gcl hc G (emptyObject (S := S) hc k) = 0 :=
          gcl_eq_zero_of_empty hc G _ rfl
        rw [h0, map_zero]
      scissor := fun k U X hX hP => by rw [← map_add, gcl_scissor] }
  have hA := DiamondIntegral.Section7.DiamondRing.lift_ringClass inv A
  have hB := DiamondIntegral.Section7.DiamondRing.lift_ringClass inv B
  have he : DirectSum.of (fun m : ℕ => KGroup S G hc m) m (gcl hc G A) =
      DirectSum.of (fun m : ℕ => KGroup S G hc m) m (gcl hc G B) :=
    hA.symm.trans ((congrArg (DiamondIntegral.Section7.DiamondRing.lift inv) h).trans hB)
  exact DirectSum.of_injective m he

end Ring

end FourierSection2.Bounded
