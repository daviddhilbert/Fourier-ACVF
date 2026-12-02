import FourierSection2.BoundedLinearG
import FourierSection2.BoundedRVCode

/-!
# Change of variables for affine maps over `VF(S)`, and Fubini in any coordinates

* `Transport.id`, `Transport.comp`: transports compose (`Transport.integral_comp`); the equality of
  fibres is transferred between bases by `extObj_eq_transfer`.
* `Setting.jac_mul`, `Setting.jac_eq_one`, `Setting.jac_inv_mul`: `c ↦ 𝐣_{v(c)}` is multiplicative on
  the nonzero points of the base.
* `Setting.exists_affineTransport`: for `L ∈ GL_n(VF(S))` and `w ∈ VF(S)ⁿ` there is a transport along
  `φ(x) = L x + w` multiplying integrals by `𝐣_{v(det L)}`. The proof writes `L` as a product of
  transvections and a diagonal matrix (over the field `VF(S)`), and composes shears and scalings.
* `Setting.Fun.affine L w f`, the function `y ↦ f(φ⁻¹ y)`, with `Setting.Fun.affine_value` and
  **`Setting.Fun.integral_affine : ∫ f(φ⁻¹ y) dy = 𝐣_{v(det L)} ∫ f`**.
* **The Jacobian transformation** `Setting.Fun.jcb L w f = 𝐣_{-v(det L)} f(φ⁻¹ y)` (the transported
  representatives with `v(jcb φ⁻¹) = -v(det L)` added to their forms), with
  **`Setting.Fun.integral_jcb : ∫ φ^jcb f = ∫ f`**.
* Permutations of the coordinates (`Setting.Fun.permute`, `Setting.Fun.integral_permute`), and
  **Fubini for any set of coordinates**: `Setting.Fun.prPerm σ f` integrates over the coordinates
  `σ(n + 1), …, σ(n + m)`; `Setting.Fun.prE E f` integrates a function on `VF^N` over the coordinates
  outside a set `E ⊆ [N]`, and `Setting.Fun.integral_prE : ∫ pr_E f = ∫ f`, so
  `∫ pr_{E₁} f = ∫ pr_{E₂} f = ∫ f` (`Setting.Fun.integral_prE_eq`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7.DiamondRing
open scoped Matrix

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Equal objects, and the transfer of an equality between bases -/

section ObjEq

variable {T : Set M} {n : ℕ}

theorem obj_eq_carrier {A B : VFObject (M := M) T n} (h : A = B) (p : Mixed M n A.labels) :
    p ∈ A.carrier.carrier ↔ (p.1, p.2 ∘ Fin.cast (congrArg VFObject.labels h).symm) ∈ B.carrier.carrier := by
  subst h
  exact Iff.rfl

theorem obj_eq_form {A B : VFObject (M := M) T n} (h : A = B) (p : Mixed M n A.labels)
    (hA : p ∈ A.carrier.carrier)
    (hB : (p.1, p.2 ∘ Fin.cast (congrArg VFObject.labels h).symm) ∈ B.carrier.carrier) :
    gammaMapValue A.form ⟨p, hA⟩ = gammaMapValue B.form ⟨_, hB⟩ := by
  subst h
  rfl

/-- An equality of two objects after base change to `U` holds after base change to any common
base `P`. -/
theorem extObj_eq_transfer {T₁ T₂ U P : Set M} {A : VFObject (M := M) T₁ n} {B : VFObject (M := M) T₂ n}
    {h₁ : T₁ ⊆ U} {h₂ : T₂ ⊆ U} (p₁ : T₁ ⊆ P) (p₂ : T₂ ⊆ P) (E : extObj h₁ A = extObj h₂ B) :
    extObj p₁ A = extObj p₂ B :=
  obj_ext (show A.labels = B.labels from congrArg VFObject.labels E) (fun p => obj_eq_carrier E p)
    (fun p hA hB => obj_eq_form E p hA hB)

end ObjEq

/-! ### Composition of transports -/

section Comp

variable {S : Set M} {n : ℕ}

/-- The identity transport. -/
def Transport.id : Transport (M := M) S n where
  push _ X := X
  pt y := y
  definable _ _ hc := definable₁_of_mem hc
  fibre _ _ _ := rfl

/-- **The composite of two transports**: first `τ₁`, then `τ₂` on terms; `pt = τ₁.pt ∘ τ₂.pt`. -/
def Transport.comp (τ₂ τ₁ : Transport (M := M) S n) : Transport (M := M) S n where
  push k X := τ₂.push k (τ₁.push k X)
  pt y := τ₁.pt (τ₂.pt y)
  definable y c hc :=
    definable_finite_index_parameter_descent _ (τ₁.definable (τ₂.pt y) c hc) (τ₂.definable y)
  fibre k X y := by
    have E₂ := τ₂.fibre k (τ₁.push k X) y
    have E₁ := τ₁.fibre k X (τ₂.pt y)
    have hP2 : pairBase S y (τ₂.pt y) ⊆ pairBase S y (τ₂.pt y) ∪ pairBase S (τ₂.pt y) (τ₁.pt (τ₂.pt y)) :=
      Set.subset_union_left
    have hP1 : pairBase S (τ₂.pt y) (τ₁.pt (τ₂.pt y)) ⊆
        pairBase S y (τ₂.pt y) ∪ pairBase S (τ₂.pt y) (τ₁.pt (τ₂.pt y)) := Set.subset_union_right
    have F₂ := congrArg (extObj hP2) E₂
    have F₁ := congrArg (extObj hP1) E₁
    rw [extObj_comp, extObj_comp] at F₂ F₁
    exact extObj_eq_transfer _ _ (F₂.trans F₁)

variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- If `τ₂` and `τ₁` multiply integrals of terms by `J₂` and `J₁`, the composite multiplies them by
`J₂ J₁`. -/
theorem Transport.integral_comp (τ₂ τ₁ : Transport (M := M) S n) (J₂ J₁ : KRCD hc G S)
    (h₂ : ∀ (k : ℕ) (X : VFObject (M := M) S (n + k)),
      Bounded.integral hc G (n := n) (k := k) (τ₂.push k X) = J₂ * Bounded.integral hc G (n := n) (k := k) X)
    (h₁ : ∀ (k : ℕ) (X : VFObject (M := M) S (n + k)),
      Bounded.integral hc G (n := n) (k := k) (τ₁.push k X) = J₁ * Bounded.integral hc G (n := n) (k := k) X)
    (k : ℕ) (X : VFObject (M := M) S (n + k)) :
    Bounded.integral hc G (n := n) (k := k) ((τ₂.comp τ₁).push k X) =
      (J₂ * J₁) * Bounded.integral hc G (n := n) (k := k) X := by
  show Bounded.integral hc G (n := n) (k := k) (τ₂.push k (τ₁.push k X)) = _
  rw [h₂, h₁, mul_assoc]

/-- The points of a transported term. -/
theorem Transport.mem_push (τ : Transport (M := M) S n) {k : ℕ} (X : VFObject (M := M) S (n + k))
    (y : Fin n → VF M) (z : Fin k → VF M) (t : Fin (τ.push k X).labels → RVInfinity M)
    (h : (Fin.append y z, t) ∈ (τ.push k X).carrier.carrier) :
    ∃ t' : Fin X.labels → RVInfinity M, (Fin.append (τ.pt y) z, t') ∈ X.carrier.carrier :=
  ⟨_, (obj_eq_carrier (τ.fibre k X y) (z, t)).mp h⟩

end Comp

end FourierSection2.Bounded

namespace FourierSection2.Setting

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : Setting M) {n : ℕ}

/-! ### The Jacobian classes `𝐣_{v(c)}` -/

theorem mul_mem_base {c c' : VF M} (hcS : c.val ∈ (S.C.base : Set M)) (hcS' : c'.val ∈ (S.C.base : Set M)) :
    (c * c').val ∈ (S.C.base : Set M) :=
  (S.fieldBase.mem_iff _).mp (mul_mem ((S.fieldBase.mem_iff c).mpr hcS) ((S.fieldBase.mem_iff c').mpr hcS'))

variable {S} in
theorem jac_congr {c c' : VF M} (h : c = c') {hc0 : c ≠ 0} {hcS : c.val ∈ (S.C.base : Set M)}
    {hc0' : c' ≠ 0} {hcS' : c'.val ∈ (S.C.base : Set M)} : S.jac c hc0 hcS = S.jac c' hc0' hcS' := by
  subst h
  rfl

omit hM in
theorem finiteValue_mul' [M ⊨ Axioms.ACVF] (c c' : VF M) (hc0 : c ≠ 0) (hc0' : c' ≠ 0) :
    finiteValue (c * c') (mul_ne_zero hc0 hc0') = finiteValue c hc0 * finiteValue c' hc0' :=
  Subtype.ext (vfValue_mul_eq c c')

/-- **`𝐣_{v(c c')} = 𝐣_{v(c)} 𝐣_{v(c')}`.** -/
theorem jac_mul (c c' : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M)) (hc0' : c' ≠ 0)
    (hcS' : c'.val ∈ (S.C.base : Set M)) :
    S.jac (c * c') (mul_ne_zero hc0 hc0') (S.mul_mem_base hcS hcS') = S.jac c hc0 hcS * S.jac c' hc0' hcS' := by
  have e : Bounded.ptObj S.hc (S.value_named (c * c') (mul_ne_zero hc0 hc0') (S.mul_mem_base hcS hcS')) =
      VFObject.product S.hc (Bounded.ptObj S.hc (S.value_named c hc0 hcS))
        (Bounded.ptObj S.hc (S.value_named c' hc0' hcS')) := by
    rw [Bounded.product_ptObj]
    refine Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun p hA hB => ?_)
    show (1 : Gamma M) * finiteValue (c * c') (mul_ne_zero hc0 hc0') =
      (1 : Gamma M) * finiteValue c hc0 * finiteValue c' hc0'
    rw [finiteValue_mul', mul_assoc]
  show Bounded.toKRC S.hc (ModelValueGroup M) _
      (Bounded.cls S.hc (Bounded.ptObj S.hc (S.value_named (c * c') (mul_ne_zero hc0 hc0') (S.mul_mem_base hcS hcS')))) =
    Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.cls S.hc (Bounded.ptObj S.hc (S.value_named c hc0 hcS))) *
      Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.cls S.hc (Bounded.ptObj S.hc (S.value_named c' hc0' hcS')))
  rw [e, ← map_mul]
  exact congrArg _ (ringClass_product (ModelValueGroup M) S.hc _ _ _)

/-- **`𝐣_{v(c)} = 1` when `v(c) = 0`.** -/
theorem jac_eq_one (c : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M))
    (h : vfValue c = (1 : Gamma M).val) : S.jac c hc0 hcS = 1 := by
  have hv : finiteValue c hc0 = 1 := Subtype.ext h
  have e : Bounded.ptObj S.hc (S.value_named c hc0 hcS) = Bounded.pointObject S.hc (S.C.base : Set M) :=
    Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun p hA hB => by
      show (1 : Gamma M) * finiteValue c hc0 = 1
      rw [hv, mul_one])
  show Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.cls S.hc (Bounded.ptObj S.hc (S.value_named c hc0 hcS))) = 1
  rw [e]
  have h1 : (Bounded.cls S.hc (Bounded.pointObject S.hc (S.C.base : Set M)) :
      Bounded.KD S.hc (ModelValueGroup M) (S.C.base : Set M)) = 1 := ringClass_one _ _ _
  rw [h1, map_one]

/-- **`𝐣_{-v(c)} 𝐣_{v(c)} = 1`.** -/
theorem jac_inv_mul (c : VF M) (hc0 : c ≠ 0) (hcS : c.val ∈ (S.C.base : Set M)) :
    S.jac c⁻¹ (inv_ne_zero hc0) (S.inv_mem_base hcS) * S.jac c hc0 hcS = 1 := by
  rw [← S.jac_mul]
  exact S.jac_eq_one _ _ _ (by rw [inv_mul_cancel₀ hc0]; exact Bounded.vfValue_one)

/-! ### The elementary transports over the base of a setting -/

theorem translation_integral (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) (k : ℕ)
    (X : VFObject (M := M) (S.C.base : Set M) (n + k)) :
    Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) ((S.translation w hw).push k X) =
      Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) X :=
  Bounded.integral_translation S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
    modelValued_compatible S.zero_mem_base w hw S.C.small S.nontrivialGamma k X

theorem unaryTransportG_integral (i j : Fin n) (c d : VF M) (hij : j ≠ i ∨ d = 0) (hc0 : c ≠ 0)
    (hcS : c.val ∈ (S.C.base : Set M)) (hdS : d.val ∈ (S.C.base : Set M)) (k : ℕ)
    (X : VFObject (M := M) (S.C.base : Set M) (n + k)) :
    Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k)
        ((S.unaryTransportG i j c d hij hc0 hcS hdS).push k X) =
      S.jac c hc0 hcS * Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) X :=
  Bounded.integral_unaryTransportG i j c d hij hc0 hcS hdS (S.inv_mem_base hcS) (finiteValue c hc0)
    (S.value_named c hc0 hcS) rfl (ModelValueGroup M) S.C.model00 S.hc S.C.uncountable S.C.saturated
    modelValued_compatible S.C.small S.nontrivialGamma k X

/-! ### Matrices over the field `VF(S)` -/

/-- The matrix `L` with entries in the base, as a matrix over the field `VF(S)`. -/
def liftK (L : Matrix (Fin n) (Fin n) (VF M)) (hL : ∀ a b, (L a b).val ∈ (S.C.base : Set M)) :
    Matrix (Fin n) (Fin n) S.fieldBase.field :=
  Matrix.of fun a b => ⟨L a b, (S.fieldBase.mem_iff _).mpr (hL a b)⟩

theorem liftK_map (L : Matrix (Fin n) (Fin n) (VF M)) (hL : ∀ a b, (L a b).val ∈ (S.C.base : Set M)) :
    (S.liftK L hL).map S.fieldBase.field.subtype = L := by
  ext a b
  rfl

theorem detK_mem (N : Matrix (Fin n) (Fin n) S.fieldBase.field) :
    (N.map S.fieldBase.field.subtype).det.val ∈ (S.C.base : Set M) := by
  have h := RingHom.map_det S.fieldBase.field.subtype N
  rw [RingHom.mapMatrix_apply] at h
  rw [← h]
  exact (S.fieldBase.mem_iff _).mp N.det.property

/-- **The determinant of a matrix with entries in the base is in the base.** -/
theorem det_mem (L : Matrix (Fin n) (Fin n) (VF M)) (hL : ∀ a b, (L a b).val ∈ (S.C.base : Set M)) :
    L.det.val ∈ (S.C.base : Set M) := by
  have h := S.detK_mem (S.liftK L hL)
  rwa [S.liftK_map] at h

/-- `N` is realized by a transport: for `det N ≠ 0` there is a transport along `x ↦ N x`
multiplying integrals by `𝐣_{v(det N)}`. -/
def LinReal (N : Matrix (Fin n) (Fin n) S.fieldBase.field) : Prop :=
  ∀ h0 : (N.map S.fieldBase.field.subtype).det ≠ 0, ∃ τ : Bounded.Transport (M := M) (S.C.base : Set M) n,
    (∀ y, (N.map S.fieldBase.field.subtype) *ᵥ τ.pt y = y) ∧
    ∀ (k : ℕ) (X : VFObject (M := M) (S.C.base : Set M) (n + k)),
      Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) (τ.push k X) =
        S.jac _ h0 (S.detK_mem N) * Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) X

variable {S}

theorem LinReal.mul {A B : Matrix (Fin n) (Fin n) S.fieldBase.field} (hA : S.LinReal A) (hB : S.LinReal B) :
    S.LinReal (A * B) := by
  intro h0
  have hmap : (A * B).map S.fieldBase.field.subtype =
      A.map S.fieldBase.field.subtype * B.map S.fieldBase.field.subtype := Matrix.map_mul
  have hdet : ((A * B).map S.fieldBase.field.subtype).det =
      (A.map S.fieldBase.field.subtype).det * (B.map S.fieldBase.field.subtype).det := by
    rw [hmap, Matrix.det_mul]
  have h0A : (A.map S.fieldBase.field.subtype).det ≠ 0 := fun h => h0 (by rw [hdet, h, zero_mul])
  have h0B : (B.map S.fieldBase.field.subtype).det ≠ 0 := fun h => h0 (by rw [hdet, h, mul_zero])
  obtain ⟨τA, hptA, hintA⟩ := hA h0A
  obtain ⟨τB, hptB, hintB⟩ := hB h0B
  refine ⟨τA.comp τB, fun y => ?_, fun k X => ?_⟩
  · show ((A * B).map S.fieldBase.field.subtype) *ᵥ τB.pt (τA.pt y) = y
    rw [hmap, ← Matrix.mulVec_mulVec, hptB, hptA]
  · rw [Bounded.Transport.integral_comp S.hc (ModelValueGroup M) τA τB _ _ hintA hintB, ← S.jac_mul]
    exact congrArg (· * _) (jac_congr hdet.symm)

variable (S)

theorem linReal_one : S.LinReal (1 : Matrix (Fin n) (Fin n) S.fieldBase.field) := by
  intro h0
  have hmap : (1 : Matrix (Fin n) (Fin n) S.fieldBase.field).map S.fieldBase.field.subtype = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨Bounded.Transport.id, fun y => ?_, fun k X => ?_⟩
  · rw [hmap, Matrix.one_mulVec]
    rfl
  · show Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) X = _
    rw [S.jac_eq_one _ _ _ (by rw [hmap, Matrix.det_one]; exact Bounded.vfValue_one), one_mul]

theorem linReal_transvection (t : Matrix.TransvectionStruct (Fin n) S.fieldBase.field) : S.LinReal t.toMatrix := by
  intro h0
  have hcS : (t.c : VF M).val ∈ (S.C.base : Set M) := (S.fieldBase.mem_iff _).mp t.c.property
  have hmap : t.toMatrix.map S.fieldBase.field.subtype = Matrix.transvection t.i t.j (t.c : VF M) := by
    ext a b
    simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp
  refine ⟨S.unaryTransportG t.i t.j 1 (t.c : VF M) (Or.inl t.hij.symm) one_ne_zero S.one_mem_base hcS,
    fun y => ?_, fun k X => ?_⟩
  · rw [hmap]
    show Matrix.transvection t.i t.j (t.c : VF M) *ᵥ Bounded.unaryPt t.i t.j 1 (t.c : VF M) y = y
    funext l
    rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
    simp only [Pi.add_apply, Bounded.unaryPt]
    by_cases hl : l = t.i
    · subst hl
      simp only [Function.update_self, Function.update_of_ne t.hij.symm, inv_one, one_mul]
      ring
    · simp only [Function.update_of_ne hl, Pi.zero_apply, add_zero]
  · rw [S.unaryTransportG_integral]
    exact congrArg (· * _) (jac_congr (by rw [hmap, Matrix.det_transvection_of_ne _ _ t.hij]))

theorem linReal_diagSingle (a : Fin n) (e : S.fieldBase.field) (he : e ≠ 0) :
    S.LinReal (Matrix.diagonal (fun i => if i = a then e else 1)) := by
  intro h0
  have hc0 : (e : VF M) ≠ 0 := fun h => he (Subtype.ext h)
  have hcS : (e : VF M).val ∈ (S.C.base : Set M) := (S.fieldBase.mem_iff _).mp e.property
  have hmap : (Matrix.diagonal (fun i => if i = a then e else 1)).map S.fieldBase.field.subtype =
      Matrix.diagonal (fun i => if i = a then (e : VF M) else 1) := by
    ext b b'
    by_cases hb : b = b'
    · subst hb
      by_cases hba : b = a <;> simp [hba]
    · simp [Matrix.diagonal_apply_ne _ hb]
  refine ⟨S.unaryTransportG a a (e : VF M) 0 (Or.inr rfl) hc0 hcS S.zero_mem_base, fun y => ?_, fun k X => ?_⟩
  · rw [hmap]
    funext l
    rw [Matrix.mulVec_diagonal]
    show (if l = a then (e : VF M) else 1) * Bounded.unaryPt a a (e : VF M) 0 y l = y l
    by_cases hl : l = a
    · subst hl
      simp only [ite_true, Bounded.unaryPt, Function.update_self, zero_mul, sub_zero]
      exact mul_inv_cancel_left₀ hc0 _
    · simp only [if_neg hl, one_mul, Bounded.unaryPt, Function.update_of_ne hl]
  · rw [S.unaryTransportG_integral]
    exact congrArg (· * _) (jac_congr (by rw [hmap, Matrix.det_diagonal]; simp))

theorem linReal_diagonal (D : Fin n → S.fieldBase.field) (hD : ∀ i, D i ≠ 0) :
    S.LinReal (Matrix.diagonal D) := by
  have key : ∀ s : Finset (Fin n), S.LinReal (Matrix.diagonal (fun i => if i ∈ s then D i else 1)) := by
    intro s
    refine Finset.induction_on s ?_ (fun a s ha ih => ?_)
    · have e : Matrix.diagonal (fun i : Fin n => if i ∈ (∅ : Finset (Fin n)) then D i else 1) = 1 := by
        simp
      rw [e]
      exact S.linReal_one
    · have e : Matrix.diagonal (fun i => if i ∈ insert a s then D i else 1) =
          Matrix.diagonal (fun i => if i = a then D a else 1) *
            Matrix.diagonal (fun i => if i ∈ s then D i else 1) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases hi : i = a
        · subst hi
          simp [ha]
        · simp [hi]
      rw [e]
      exact (S.linReal_diagSingle a (D a) (hD a)).mul ih
  have e : Matrix.diagonal (fun i => if i ∈ (Finset.univ : Finset (Fin n)) then D i else 1) = Matrix.diagonal D := by
    simp
  rw [← e]
  exact key Finset.univ

/-- **Every invertible matrix over `VF(S)` is realized by a transport.** -/
theorem linReal_of_det_ne_zero (N : Matrix (Fin n) (Fin n) S.fieldBase.field) (hN : N.det ≠ 0) : S.LinReal N :=
  Matrix.diagonal_transvection_induction_of_det_ne_zero S.LinReal N hN
    (fun D hD => S.linReal_diagonal D (fun i hi => hD (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi)))
    (fun t => S.linReal_transvection t)
    (fun _ _ _ _ hA hB => hA.mul hB)

/-- **The transport along an invertible linear map over `VF(S)`.** -/
theorem exists_linTransport (L : Matrix (Fin n) (Fin n) (VF M)) (hL : ∀ a b, (L a b).val ∈ (S.C.base : Set M))
    (hdet : L.det ≠ 0) :
    ∃ τ : Bounded.Transport (M := M) (S.C.base : Set M) n, (∀ y, L *ᵥ τ.pt y = y) ∧
      ∀ (k : ℕ) (X : VFObject (M := M) (S.C.base : Set M) (n + k)),
        Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) (τ.push k X) =
          S.jac L.det hdet (S.det_mem L hL) * Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) X := by
  have hm := S.liftK_map L hL
  have hN : (S.liftK L hL).det ≠ 0 := fun h => hdet (by
    rw [← hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero])
  obtain ⟨τ, hpt, hint⟩ := S.linReal_of_det_ne_zero _ hN (by rwa [hm])
  refine ⟨τ, fun y => ?_, fun k X => ?_⟩
  · have h := hpt y
    rwa [hm] at h
  · exact (hint k X).trans (congrArg (· * _) (jac_congr (by rw [hm])))

/-- **The transport along an affine map `x ↦ L x + w` over `VF(S)`**, multiplying integrals by
`𝐣_{v(det L)}`. -/
theorem exists_affineTransport (L : Matrix (Fin n) (Fin n) (VF M)) (hL : ∀ a b, (L a b).val ∈ (S.C.base : Set M))
    (hdet : L.det ≠ 0) (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) :
    ∃ τ : Bounded.Transport (M := M) (S.C.base : Set M) n, (∀ y, L *ᵥ τ.pt y + w = y) ∧
      ∀ (k : ℕ) (X : VFObject (M := M) (S.C.base : Set M) (n + k)),
        Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) (τ.push k X) =
          S.jac L.det hdet (S.det_mem L hL) * Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) X := by
  obtain ⟨τL, hpt, hint⟩ := S.exists_linTransport L hL hdet
  refine ⟨(S.translation w hw).comp τL, fun y => ?_, fun k X => ?_⟩
  · show L *ᵥ τL.pt ((S.translation w hw).pt y) + w = y
    rw [hpt]
    exact sub_add_cancel y w
  · rw [Bounded.Transport.integral_comp S.hc (ModelValueGroup M) _ τL 1 _
      (fun k X => by rw [one_mul]; exact S.translation_integral w hw k X) hint, one_mul]

/-- The chosen transport along `x ↦ L x + w`. -/
def affineTransport (L : Matrix (Fin n) (Fin n) (VF M)) (hL : ∀ a b, (L a b).val ∈ (S.C.base : Set M))
    (hdet : L.det ≠ 0) (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M)) :
    Bounded.Transport (M := M) (S.C.base : Set M) n :=
  Classical.choose (S.exists_affineTransport L hL hdet w hw)

/-! ### The change of variables on functions -/

section Affine

variable (L : Matrix (Fin n) (Fin n) (VF M)) (hL : ∀ a b, (L a b).val ∈ (S.C.base : Set M))
variable (hdet : L.det ≠ 0) (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ (S.C.base : Set M))

theorem affineTransport_pt (y : Fin n → VF M) : L *ᵥ (S.affineTransport L hL hdet w hw).pt y + w = y :=
  (Classical.choose_spec (S.exists_affineTransport L hL hdet w hw)).1 y

theorem affineTransport_integral (k : ℕ) (X : VFObject (M := M) (S.C.base : Set M) (n + k)) :
    Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) ((S.affineTransport L hL hdet w hw).push k X) =
      S.jac L.det hdet (S.det_mem L hL) * Bounded.integral S.hc (ModelValueGroup M) (n := n) (k := k) X :=
  (Classical.choose_spec (S.exists_affineTransport L hL hdet w hw)).2 k X

/-- **The function `y ↦ f(φ⁻¹ y)`** for the affine map `φ(x) = L x + w` over `VF(S)`. -/
def Fun.affine (f : S.Fun n) : S.Fun n :=
  Bounded.Fn.push S.hc (ModelValueGroup M) (S.affineTransport L hL hdet w hw) f

/-- **The Jacobian transformation** `φ^jcb f`: the transport along `φ(x) = L x + w`, with
`v(jcb φ⁻¹) = -v(det L)` added to the forms, that is, `𝐣_{-v(det L)} f(φ⁻¹ y)`. -/
def Fun.jcb (f : S.Fun n) : S.Fun n :=
  S.jac L.det⁻¹ (inv_ne_zero hdet) (S.inv_mem_base (S.det_mem L hL)) • Fun.affine S L hL hdet w hw f

variable {S}

/-- **The value of `f ∘ φ⁻¹` at `y = φ(x)` is the value of `f` at `x`**, over `S ∪ {y} ∪ {x}`. -/
theorem Fun.affine_value (f : S.Fun n) (x y : Fin n → VF M) (hxy : L *ᵥ x + w = y) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_left (S.C.base : Set M) y x)
        (Fun.value S (Fun.affine S L hL hdet w hw f) y) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_right (S.C.base : Set M) y x)
        (Fun.value S f x) := by
  have hx : (S.affineTransport L hL hdet w hw).pt y = x := by
    have hinj : Function.Injective L.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hdet))
    apply hinj
    have h1 := S.affineTransport_pt L hL hdet w hw y
    exact add_right_cancel (h1.trans hxy.symm)
  subst hx
  exact Bounded.Fn.push_value S.hc (ModelValueGroup M) _ f y

/-- **Change of variables for affine maps**: `∫ f(φ⁻¹ y) dy = 𝐣_{v(det L)} ∫ f`. -/
theorem Fun.integral_affine (f : S.Fun n) :
    Fun.integral S (Fun.affine S L hL hdet w hw f) = S.jac L.det hdet (S.det_mem L hL) * Fun.integral S f := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact Bounded.Rep.integral_push S.hc (ModelValueGroup M) (S.affineTransport L hL hdet w hw) _
    (S.affineTransport_integral L hL hdet w hw) R

/-- **The change of variables formula** `∫_A f = ∫_B φ^jcb f`, for `φ(x) = L x + w` over `VF(S)`. -/
theorem Fun.integral_jcb (f : S.Fun n) : Fun.integral S (Fun.jcb S L hL hdet w hw f) = Fun.integral S f := by
  rw [Fun.jcb, Fun.integral_smul, Fun.integral_affine, ← mul_assoc, S.jac_inv_mul, one_mul]

/-- The value of `φ^jcb f` at `y = φ(x)`: the value of `f` at `x` times `𝐣_{-v(det L)}`. -/
theorem Fun.jcb_value (f : S.Fun n) (x y : Fin n → VF M) (hxy : L *ᵥ x + w = y) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_left (S.C.base : Set M) y x)
        (Fun.value S (Fun.jcb S L hL hdet w hw f) y) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          ((Bounded.subset_adjoinPt (S.C.base : Set M) y).trans (Bounded.subset_pairBase_left _ y x))
          (S.jac L.det⁻¹ (inv_ne_zero hdet) (S.inv_mem_base (S.det_mem L hL))) *
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_right (S.C.base : Set M) y x)
          (Fun.value S f x) := by
  rw [Fun.jcb, Fun.smul_value, map_mul, Bounded.baseChangeKRC_comp, Fun.affine_value L hL hdet w hw f x y hxy]

end Affine

/-! ### Permutations of the coordinates -/

section Permute

theorem permMatrix_mem (σ : Equiv.Perm (Fin n)) : ∀ a b, ((σ.permMatrix (VF M)) a b).val ∈ (S.C.base : Set M) := by
  intro a b
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  split_ifs
  · exact S.one_mem_base
  · exact S.zero_mem_base

theorem sign_cast_value (σ : Equiv.Perm (Fin n)) :
    ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : VF M)) = 1 ∨ ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : VF M)) = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · left
    rw [h]
    simp
  · right
    rw [h]
    simp

theorem permMatrix_det_ne (σ : Equiv.Perm (Fin n)) : (σ.permMatrix (VF M)).det ≠ 0 := by
  rw [Matrix.det_permutation]
  rcases sign_cast_value (M := M) σ with h | h
  · rw [h]
    exact one_ne_zero
  · rw [h]
    exact neg_ne_zero.mpr one_ne_zero

theorem permMatrix_det_value (σ : Equiv.Perm (Fin n)) : vfValue (σ.permMatrix (VF M)).det = (1 : Gamma M).val := by
  rw [Matrix.det_permutation]
  rcases sign_cast_value (M := M) σ with h | h
  · rw [h]
    exact Bounded.vfValue_one
  · rw [h]
    exact Bounded.vfValue_neg_one

/-- **The function `y ↦ f(x)` with `x ∘ σ = y`**: the permutation of the coordinates by `σ`. -/
def Fun.permute (σ : Equiv.Perm (Fin n)) (f : S.Fun n) : S.Fun n :=
  Fun.affine S (σ.permMatrix (VF M)) (S.permMatrix_mem σ) (permMatrix_det_ne (M := M) σ) 0 (fun _ => S.zero_mem_base) f

variable {S}

theorem Fun.permute_value (σ : Equiv.Perm (Fin n)) (f : S.Fun n) (x y : Fin n → VF M) (hxy : x ∘ σ = y) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_left (S.C.base : Set M) y x)
        (Fun.value S (Fun.permute S σ f) y) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_right (S.C.base : Set M) y x)
        (Fun.value S f x) :=
  Fun.affine_value _ _ _ _ _ f x y (by rw [add_zero, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mulVec, hxy])

/-- **A permutation of the coordinates does not change the integral.** -/
theorem Fun.integral_permute (σ : Equiv.Perm (Fin n)) (f : S.Fun n) :
    Fun.integral S (Fun.permute S σ f) = Fun.integral S f := by
  rw [Fun.permute, Fun.integral_affine, S.jac_eq_one _ _ _ (permMatrix_det_value (M := M) σ), one_mul]

end Permute

/-! ### Fubini for any set of coordinates -/

section FubiniE

variable {m : ℕ}

/-- **The partial integral over the coordinates `σ(n + 1), …, σ(n + m)`**: the variables of the
result are the coordinates `σ(1), …, σ(n)`. -/
def Fun.prPerm (σ : Equiv.Perm (Fin (n + m))) (f : S.Fun (n + m)) : S.Fun n :=
  Fun.pint S (Fun.permute S σ f)

variable {S}

/-- **Fubini**: `∫ pr f = ∫ f`, for the partial integral over any set of coordinates. -/
theorem Fun.integral_prPerm (σ : Equiv.Perm (Fin (n + m))) (f : S.Fun (n + m)) :
    Fun.integral S (Fun.prPerm S σ f) = Fun.integral S f := by
  rw [Fun.prPerm, Fun.integral_pint, Fun.integral_permute]

/-- **Fubini, pointwise**: the value at `a` of the partial integral is the integral over the base of
`S⟨a⟩` of the slice. -/
theorem Fun.prPerm_value (σ : Equiv.Perm (Fin (n + m))) (f : S.Fun (n + m)) (a : Fin n → VF M) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)
        (Fun.value S (Fun.prPerm S σ f) a) =
      Fun.integral (S.extendVF a) (Fun.slice S a (Fun.permute S σ f)) :=
  Fun.pint_value a _

/-- The values of the slice: at `b`, the value of `f` at the point `x` with `x(σ(i)) = aᵢ` and
`x(σ(n + j)) = b_j`. -/
theorem Fun.slice_permute_value (σ : Equiv.Perm (Fin (n + m))) (f : S.Fun (n + m)) (a : Fin n → VF M)
    (b : Fin m → VF M) (x : Fin (n + m) → VF M) (hx : x ∘ σ = Fin.append a b) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        (Set.subset_union_left : Bounded.adjoinPt ((S.extendVF a).C.base : Set M) b ⊆
          Bounded.adjoinPt ((S.extendVF a).C.base : Set M) b ∪ Bounded.pairBase (S.C.base : Set M) (Fin.append a b) x)
        (Fun.value (S.extendVF a) (Fun.slice S a (Fun.permute S σ f)) b) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        ((Bounded.subset_pairBase_right (S.C.base : Set M) (Fin.append a b) x).trans Set.subset_union_right)
        (Fun.value S f x) := by
  rw [Fun.slice_value, Bounded.baseChangeKRC_comp]
  have h := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M)
    (Set.subset_union_right : Bounded.pairBase (S.C.base : Set M) (Fin.append a b) x ⊆
      Bounded.adjoinPt ((S.extendVF a).C.base : Set M) b ∪ Bounded.pairBase (S.C.base : Set M) (Fin.append a b) x))
    (Fun.permute_value σ f x (Fin.append a b) hx)
  rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp] at h
  exact h

omit hM in
theorem exists_perm_castAdd_mem (E : Finset (Fin (n + m))) (hE : E.card = n) :
    ∃ σ : Equiv.Perm (Fin (n + m)), ∀ i : Fin n, σ (Fin.castAdd m i) ∈ E := by
  have h1 : Fintype.card {x // x ∈ E} = n := by rw [Fintype.card_coe, hE]
  have h2 : Fintype.card {x // x ∉ E} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hE, Fintype.card_fin]
    omega
  let e₁ : Fin n ≃ {x // x ∈ E} := (Fintype.equivFinOfCardEq h1).symm
  let e₂ : Fin m ≃ {x // x ∉ E} := (Fintype.equivFinOfCardEq h2).symm
  refine ⟨finSumFinEquiv.symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ E))), fun i => ?_⟩
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_apply_inl]
  exact (e₁ i).property

/-- A permutation that sends the first `n` coordinates into `E`, for `E` with `n` elements. -/
def permOf (E : Finset (Fin (n + m))) (hE : E.card = n) : Equiv.Perm (Fin (n + m)) :=
  Classical.choose (exists_perm_castAdd_mem E hE)

theorem permOf_mem (E : Finset (Fin (n + m))) (hE : E.card = n) (i : Fin n) : permOf E hE (Fin.castAdd m i) ∈ E :=
  Classical.choose_spec (exists_perm_castAdd_mem E hE) i

variable (S)

/-- **The partial integral `pr_E f`** of a function on `VF^{n+m}` over the coordinates outside a set
`E` of `n` coordinates; the variables of the result are the coordinates in `E`. -/
def Fun.prSet (E : Finset (Fin (n + m))) (hE : E.card = n) (f : S.Fun (n + m)) : S.Fun n :=
  Fun.prPerm S (permOf E hE) f

/-- A function on `VF^N`, read as a function on `VF^{N'}` for `N = N'`. -/
def Fun.castDim {N N' : ℕ} (h : N = N') (f : S.Fun N) : S.Fun N' := h ▸ f

omit hM in
theorem dimSplit {N : ℕ} (E : Finset (Fin N)) : N = E.card + (N - E.card) := by
  have h := E.card_le_univ
  rw [Fintype.card_fin] at h
  omega

/-- **The partial integral `pr_E f`** of a function on `VF^N` over the coordinates outside `E ⊆ [N]`. -/
def Fun.prE {N : ℕ} (E : Finset (Fin N)) (f : S.Fun N) : S.Fun E.card :=
  Fun.prSet S (E.map (finCongr (dimSplit E)).toEmbedding) (by rw [Finset.card_map])
    (Fun.castDim S (dimSplit E) f)

variable {S}

theorem Fun.integral_castDim {N N' : ℕ} (h : N = N') (f : S.Fun N) :
    Fun.integral S (Fun.castDim S h f) = Fun.integral S f := by
  subst h
  rfl

theorem Fun.integral_prSet (E : Finset (Fin (n + m))) (hE : E.card = n) (f : S.Fun (n + m)) :
    Fun.integral S (Fun.prSet S E hE f) = Fun.integral S f :=
  Fun.integral_prPerm _ f

/-- **Fubini for any set of coordinates**: `∫ pr_E f = ∫ f`. -/
theorem Fun.integral_prE {N : ℕ} (E : Finset (Fin N)) (f : S.Fun N) :
    Fun.integral S (Fun.prE S E f) = Fun.integral S f := by
  rw [Fun.prE, Fun.integral_prSet, Fun.integral_castDim]

/-- **The Fubini property**: for any `E₁, E₂ ⊆ [N]`, `∫ pr_{E₁} f = ∫ pr_{E₂} f = ∫ f`. -/
theorem Fun.integral_prE_eq {N : ℕ} (E₁ E₂ : Finset (Fin N)) (f : S.Fun N) :
    Fun.integral S (Fun.prE S E₁ f) = Fun.integral S (Fun.prE S E₂ f) ∧
      Fun.integral S (Fun.prE S E₂ f) = Fun.integral S f :=
  ⟨(Fun.integral_prE E₁ f).trans (Fun.integral_prE E₂ f).symm, Fun.integral_prE E₂ f⟩

end FubiniE

end FourierSection2.Setting
