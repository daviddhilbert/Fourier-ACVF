import FourierSection3.BoundedProp39

/-!
# Section 3 over `KRC^⋄`: Proposition 3.11, Fubini for `ifn(VFⁿ)`

In the bounded setting the domains are `VFⁿ` (integrals over arbitrary definable sets are dropped),
and Proposition 3.11 says that the integral of `f ∈ ifn(VF^{n₁ + n₂})` is the iterated integral, in
either order.

* `pint_pint_gen`: integrating out `m₂` and then `m₁` trailing coordinates is integrating out
  `m₁ + m₂` coordinates.
* `innerIFn`: the inner integral `x₁ ↦ ∫ f(x₁, x₂) dx₂`, a map `ifn(VF^{n₁ + n₂}) → ifn(VF^{n₁})`;
  **`integralIFn_inner`**: `∫ (∫ f(x₁, x₂) dx₂) dx₁ = ∫ f`.
* `permIFn σ`: `f ↦ f ∘ σ` for a permutation `σ` of the coordinates of `VFⁿ`;
  **`integralIFn_perm`**: `∫ f ∘ σ = ∫ f`. Together: the iterated integral in any order is `∫ f`.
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

/-! ### Value-preserving reindexings -/

theorem equiv_eq_finCongr {N N' : ℕ} (σ : Fin N ≃ Fin N') (h : ∀ i, (σ i).val = i.val) :
    σ = finCongr (card_eq_of_equiv σ) :=
  Equiv.ext fun i => Fin.ext (h i)

theorem liftEquiv_finCongr_val {n m k : ℕ} (h : n = m) (i : Fin (n + k)) :
    (liftEquiv (finCongr h) k i).val = i.val := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [liftEquiv]
  · simp [liftEquiv, h]

section PintGen

variable {S : Setting M}

theorem pint_pint_hom_gen {k m₁ m₂ : ℕ} (X : Bounded.HomRep (M := M) (S.C.base : Set M) (k + (m₁ + m₂)))
    (a : Fin k → VF M) :
    Bounded.valueAt S.hc G (Bounded.HomRep.pint (n := k) (m := m₁)
      (Bounded.HomRep.pint (n := k + m₁) (m := m₂) (reindexHom (finCongr (Nat.add_assoc k m₁ m₂).symm) X))).2 a =
    Bounded.valueAt S.hc G (Bounded.HomRep.pint (n := k) (m := m₁ + m₂) X).2 a := by
  show Bounded.valueAt S.hc G (Bounded.permObj (finCongr _) (Bounded.permObj (finCongr _)
      (Bounded.permObj (liftEquiv (finCongr (Nat.add_assoc k m₁ m₂).symm) X.1) X.2))) a =
    Bounded.valueAt S.hc G (Bounded.permObj (finCongr _) X.2) a
  rw [Bounded.permObj_trans, Bounded.permObj_trans]
  rw [equiv_eq_finCongr ((liftEquiv (finCongr (Nat.add_assoc k m₁ m₂).symm) X.1).trans
    ((finCongr (Nat.add_assoc (k + m₁) m₂ X.1)).trans (finCongr (Nat.add_assoc k m₁ (m₂ + X.1)))))
    (fun i => by simp [liftEquiv_finCongr_val])]
  exact valueAt_cast S.hc G X.2 _ _ a

/-- **Integrating out two trailing blocks one at a time.** -/
theorem pint_pint_gen {k m₁ m₂ : ℕ} (F : S.Fun (k + (m₁ + m₂))) :
    Setting.Fun.pint S (n := k) (m := m₁) (Setting.Fun.pint S (n := k + m₁) (m := m₂)
      (reindexFun S (finCongr (Nat.add_assoc k m₁ m₂).symm) F)) =
      Setting.Fun.pint S (n := k) (m := m₁ + m₂) F := by
  induction F using Quotient.inductionOn with | _ R => ?_
  refine Quotient.sound (fun a => ?_)
  show (Bounded.Rep.pint (n := k) (m := m₁) (Bounded.Rep.pint (n := k + m₁) (m := m₂)
      (reindexRep (finCongr (Nat.add_assoc k m₁ m₂).symm) R))).value S.hc G a =
    (Bounded.Rep.pint (n := k) (m := m₁ + m₂) R).value S.hc G a
  have e : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) (k + (m₁ + m₂))),
      ((((L.map (reindexHom (finCongr (Nat.add_assoc k m₁ m₂).symm))).map
        (Bounded.HomRep.pint (n := k + m₁) (m := m₂))).map (Bounded.HomRep.pint (n := k) (m := m₁))).map
        fun X => Bounded.valueAt S.hc G X.2 a) =
      ((L.map (Bounded.HomRep.pint (n := k) (m := m₁ + m₂))).map fun X => Bounded.valueAt S.hc G X.2 a) := by
    intro L
    simp only [List.map_map]
    exact List.map_congr_left fun X _ => pint_pint_hom_gen X a
  show ((((R.pos.map (reindexHom (finCongr (Nat.add_assoc k m₁ m₂).symm))).map
        (Bounded.HomRep.pint (n := k + m₁) (m := m₂))).map (Bounded.HomRep.pint (n := k) (m := m₁))).map
        fun X => Bounded.valueAt S.hc G X.2 a).sum -
      ((((R.neg.map (reindexHom (finCongr (Nat.add_assoc k m₁ m₂).symm))).map
        (Bounded.HomRep.pint (n := k + m₁) (m := m₂))).map (Bounded.HomRep.pint (n := k) (m := m₁))).map
        fun X => Bounded.valueAt S.hc G X.2 a).sum = _
  rw [e, e]
  rfl

end PintGen

/-! ### The inner integral -/

section Inner

variable {S : Setting M} {n₁ n₂ : ℕ}

theorem append_assoc_cast' {α : Type*} {p q r : ℕ} (a : Fin p → α) (b : Fin q → α) (c : Fin r → α) :
    (Fin.append (Fin.append a b) c) ∘ (finCongr (Nat.add_assoc p q r).symm) = Fin.append a (Fin.append b c) := by
  rw [Fin.append_assoc]
  funext i
  simp

variable (S)

/-- The inner integral `x₁ ↦ ∫ F(d, x₁, x₂) dx₂`. -/
def innerFun (F : S.Fun (1 + (n₁ + n₂))) : S.Fun (1 + n₁) :=
  Setting.Fun.pint S (n := 1 + n₁) (m := n₂) (reindexFun S (finCongr (Nat.add_assoc 1 n₁ n₂).symm) F)

variable {S}

theorem params_assoc (d : Fin 1 → VF M) (x₁ : Fin n₁ → VF M) (y : Fin n₂ → VF M) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x₁ y)),
      (Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x₁) y)).Definable₁ LRV {b} := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact Bounded.definable₁_of_mem (Or.inl hb)
  · refine Bounded.definable₁_of_mem (Or.inr ⟨finCongr (Nat.add_assoc 1 n₁ n₂).symm i, ?_⟩)
    have h := congrFun (append_assoc_cast' d x₁ y) i
    simp only [Function.comp_apply] at h
    simp only [vfValues]
    rw [h]

theorem firstInv_innerFun {W : Set (VF M)} {F : S.Fun (1 + (n₁ + n₂))} (hF : FirstInv S W F) :
    FirstInv S W (innerFun S F) := by
  intro d d' x₁ h
  refine pint_value_agree S _ (Fin.append d x₁) (Fin.append d' x₁) (fun y => ?_)
  have e1 := reindexFun_value (finCongr (Nat.add_assoc 1 n₁ n₂).symm) F (Fin.append (Fin.append d x₁) y)
  have e2 := reindexFun_value (finCongr (Nat.add_assoc 1 n₁ n₂).symm) F (Fin.append (Fin.append d' x₁) y)
  rw [append_assoc_cast'] at e1 e2
  refine (e1.trans (hF d d' (Fin.append x₁ y) h) (fun b hb => (params_assoc d x₁ y b hb).mono
    Set.subset_union_left)).trans e2.symm (fun b hb => (params_assoc d' x₁ y b hb).mono Set.subset_union_right)

theorem innerFun_add (F F' : S.Fun (1 + (n₁ + n₂))) : innerFun S (F + F') = innerFun S F + innerFun S F' := by
  rw [innerFun, innerFun, innerFun, reindexFun_add, Setting.Fun.pint_add]

theorem innerFun_smul (c : KR S) (F : S.Fun (1 + (n₁ + n₂))) : innerFun S (c • F) = c • innerFun S F := by
  rw [innerFun, innerFun, reindexFun_smul, pint_smul]

theorem leb_innerFun (F : S.Fun (1 + (n₁ + n₂))) : leb (innerFun S F) = leb F :=
  pint_pint_gen F

variable (S n₁ n₂)

/-- The inner integral on representatives. -/
def innerIRep : IRep S (n₁ + n₂) →ₗ[KR S] IRep S n₁ where
  toFun F := ⟨innerFun S F.1, firstInv_innerFun F.2⟩
  map_add' F F' := Subtype.ext (innerFun_add F.1 F'.1)
  map_smul' c F := Subtype.ext (innerFun_smul c F.1)

/-- **The inner integral** `ifn(VF^{n₁ + n₂}) → ifn(VF^{n₁})`, `f ↦ (x₁ ↦ ∫ f(x₁, x₂) dx₂)`. -/
def innerIFn : IFn S (n₁ + n₂) →ₗ[KR S] IFn S n₁ :=
  (irepO S (n₁ + n₂)).mapQ (irepO S n₁) (innerIRep S n₁ n₂) (fun _ hF => firstInv_innerFun hF)

variable {S n₁ n₂}

/-- **Proposition 3.11** (one order): `∫ (∫ f(x₁, x₂) dx₂) dx₁ = ∫ f`. -/
theorem integralIFn_inner (f : IFn S (n₁ + n₂)) : integralIFn S n₁ (innerIFn S n₁ n₂ f) = integralIFn S (n₁ + n₂) f := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  show integralIFn S n₁ (Submodule.Quotient.mk (innerIRep S n₁ n₂ F)) = _
  rw [integralIFn_mk, integralIFn_mk]
  exact congrArg _ (Subtype.ext (leb_innerFun F.1))

end Inner

/-! ### Permutations of the coordinates -/

section Perm

variable {S : Setting M} {n : ℕ}

/-- A permutation of the coordinates `x`, fixing `d`. -/
def liftX (σ : Equiv.Perm (Fin n)) : Fin (1 + n) ≃ Fin (1 + n) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 1)) σ).trans finSumFinEquiv)

theorem append_liftX {α : Type*} (σ : Equiv.Perm (Fin n)) (d : Fin 1 → α) (x : Fin n → α) :
    Fin.append d x ∘ liftX σ = Fin.append d (x ∘ σ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [liftX, Fin.append_left, Fin.append_right]

theorem params_liftX (σ : Equiv.Perm (Fin n)) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (x ∘ σ)),
      (Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x)).Definable₁ LRV {b} := by
  rw [← append_liftX]
  exact reindex_params (liftX σ) _

theorem firstInv_perm {W : Set (VF M)} (σ : Equiv.Perm (Fin n)) {F : S.Fun (1 + n)} (hF : FirstInv S W F) :
    FirstInv S W (reindexFun S (liftX σ) F) := by
  intro d d' x h
  have e1 := reindexFun_value (liftX σ) F (Fin.append d x)
  have e2 := reindexFun_value (liftX σ) F (Fin.append d' x)
  rw [append_liftX] at e1 e2
  exact (e1.trans (hF d d' (x ∘ σ) h) (fun b hb => (params_liftX σ d x b hb).mono Set.subset_union_left)).trans
    e2.symm (fun b hb => (params_liftX σ d' x b hb).mono Set.subset_union_right)

theorem leb_perm (σ : Equiv.Perm (Fin n)) (F : S.Fun (1 + n)) : leb (reindexFun S (liftX σ) F) = leb F := by
  refine pint_eq_of_slices _ _ (fun d => ?_)
  have hsl : Setting.Fun.slice (n := 1) (m := n) S.reduce d (reindexFun S (liftX σ) F) =
      reindexFun (ext0 S d) σ (Setting.Fun.slice (n := 1) (m := n) S.reduce d F) := by
    refine slice_eq_of_agr _ d _ (fun x => ?_)
    have e1 := reindexFun_value (liftX σ) F (Fin.append d x)
    rw [append_liftX] at e1
    have e2 := reindexFun_value (S := ext0 S d) σ (Setting.Fun.slice (n := 1) (m := n) S.reduce d F) x
    have e3 := slice_agr (n := 1) (m := n) F d (x ∘ σ)
    refine e1.trans (e3.symm.trans e2.symm (fun b hb => ?_)) (fun b hb => ?_)
    · exact (reindex_params (S := ext0 S d) σ x b hb).mono Set.subset_union_right
    · exact (params_liftX σ d x b hb).mono Set.subset_union_left
  rw [hsl, reindexFun_integral]

variable (S n)

/-- `f ↦ f ∘ σ` on representatives. -/
def permIRep (σ : Equiv.Perm (Fin n)) : IRep S n →ₗ[KR S] IRep S n where
  toFun F := ⟨reindexFun S (liftX σ) F.1, firstInv_perm σ F.2⟩
  map_add' F F' := Subtype.ext (reindexFun_add _ F.1 F'.1)
  map_smul' c F := Subtype.ext (reindexFun_smul _ c F.1)

/-- **`f ↦ f ∘ σ`** on `ifn(VFⁿ)`, for a permutation `σ` of the coordinates. -/
def permIFn (σ : Equiv.Perm (Fin n)) : IFn S n →ₗ[KR S] IFn S n :=
  (irepO S n).mapQ (irepO S n) (permIRep S n σ) (fun _ hF => firstInv_perm σ hF)

variable {S n}

/-- **Proposition 3.11** (the other orders): `∫ f ∘ σ = ∫ f`. -/
theorem integralIFn_perm (σ : Equiv.Perm (Fin n)) (f : IFn S n) :
    integralIFn S n (permIFn S n σ f) = integralIFn S n f := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  show integralIFn S n (Submodule.Quotient.mk (permIRep S n σ F)) = _
  rw [integralIFn_mk, integralIFn_mk]
  exact congrArg _ (Subtype.ext (leb_perm σ F.1))

end Perm

end FourierSection3.Bdd
