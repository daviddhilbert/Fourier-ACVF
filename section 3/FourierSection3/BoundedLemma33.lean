import FourierSection3.BoundedBalls

/-!
# Section 3 over `KRC^⋄`: Lemma 3.3

Lemma 3.3 says that a function on `VF` invariant under `H = 𝔐` (or `H = 𝒪`) has a representative
whose fibres over points of the same coset of `H` coincide. In the bounded setting the
representative is built from the convolution with `𝟙_H`:

* `FibresCo X x x'`: the fibres of the object `X ⊆ VF^{n+k} × RV^r` over `x` and `x'` are the same
  set, with the same values of the form; `FibresCo.extObj_eq`: the two fibre objects are then equal
  over `S ∪ {x} ∪ {x'}`.
* `fibresCo_push`, `fibresCo_pint`, `fibresCo_prodObj`, `fibresCo_smulHom`: the property passes
  through transports, partial integrals, products and scalar multiples.
* `convFun_oo_left`: `𝟙_𝒪 * f = 𝐪 f` (`[𝒪] = 𝐪`) for `𝒪`-invariant `f`.
* `lemma_3_3_MM`: an `𝔐`-invariant `f` equals `[𝒪] · (f * 𝟙_𝔐)`, and the terms of this representative
  have fibres over `a` that depend on `a + 𝔐` only. `lemma_3_3_OO`: the same with `[𝔐] · (f * 𝟙_𝒪)`
  for `𝒪`-invariant `f`. `lemma_3_3_MM_obj`, `lemma_3_3_OO_obj`: the fibre objects are equal.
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

/-! ### Coinciding fibres of an object -/

section Fibres

variable {S : Set M}

/-- **The fibres of `X` over `x` and `x'` coincide**: the same points, with the same values of the
form. -/
def FibresCo {n k : ℕ} (X : VFObject (M := M) S (n + k)) (x x' : Fin n → VF M) : Prop :=
  (∀ p : Mixed M k X.labels,
      ((Fin.append x p.1, p.2) : Mixed M (n + k) X.labels) ∈ X.carrier.carrier ↔
        ((Fin.append x' p.1, p.2) : Mixed M (n + k) X.labels) ∈ X.carrier.carrier) ∧
  ∀ (p : Mixed M k X.labels)
    (h : ((Fin.append x p.1, p.2) : Mixed M (n + k) X.labels) ∈ X.carrier.carrier)
    (h' : ((Fin.append x' p.1, p.2) : Mixed M (n + k) X.labels) ∈ X.carrier.carrier),
    gammaMapValue X.form ⟨_, h⟩ = gammaMapValue X.form ⟨_, h'⟩

/-- Coinciding fibres give equal fibre objects over `S ∪ {x} ∪ {x'}`. -/
theorem FibresCo.extObj_eq {n k : ℕ} {X : VFObject (M := M) S (n + k)} {x x' : Fin n → VF M}
    (h : FibresCo X x x') :
    Bounded.extObj (Bounded.subset_pairBase_left S x x') (Bounded.fibreObject X x) =
      Bounded.extObj (Bounded.subset_pairBase_right S x x') (Bounded.fibreObject X x') :=
  Bounded.obj_ext rfl (fun p => h.1 p) (fun p hA hB => h.2 p hA hB)

theorem obj_eq_mem {T : Set M} {m : ℕ} {A B : VFObject (M := M) T m} (E : A = B) (p : Mixed M m A.labels) :
    p ∈ A.carrier.carrier ↔
      ((p.1, p.2 ∘ Fin.cast (congrArg (fun Z => Z.labels) E).symm) : Mixed M m B.labels) ∈ B.carrier.carrier := by
  subst E
  exact Iff.rfl

theorem obj_eq_form {T : Set M} {m : ℕ} {A B : VFObject (M := M) T m} (E : A = B) (p : Mixed M m A.labels)
    (hA : p ∈ A.carrier.carrier)
    (hB : ((p.1, p.2 ∘ Fin.cast (congrArg (fun Z => Z.labels) E).symm) : Mixed M m B.labels) ∈ B.carrier.carrier) :
    gammaMapValue A.form ⟨p, hA⟩ = gammaMapValue B.form ⟨_, hB⟩ := by
  subst E
  rfl

theorem gmv_congr {T : Set M} {m : ℕ} (X : VFObject (M := M) T m) {q q' : Mixed M m X.labels}
    (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier) (e : q = q') :
    gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
  subst e
  rfl

/-- **Transports**: if the fibres of `X` over `pt y` and `pt y'` coincide, so do the fibres of the
transported object over `y` and `y'`. -/
theorem fibresCo_push {n : ℕ} (τ : Bounded.Transport (M := M) S n) {k : ℕ} (X : VFObject (M := M) S (n + k))
    {y y' : Fin n → VF M} (h : FibresCo X (τ.pt y) (τ.pt y')) : FibresCo (τ.push k X) y y' := by
  have E := τ.fibre k X y
  have E' := τ.fibre k X y'
  refine ⟨fun p => ?_, fun p hp hp' => ?_⟩
  · exact (obj_eq_mem E p).trans ((h.1 _).trans (obj_eq_mem E' p).symm)
  · have hq := (obj_eq_mem E p).mp hp
    have hq' := (obj_eq_mem E' p).mp hp'
    exact (obj_eq_form E p hp hq).trans ((h.2 _ hq hq').trans (obj_eq_form E' p hp' hq').symm)

theorem append_assoc' {α : Type*} {n m K : ℕ} (a : Fin n → α) (x : Fin m → α) (w : Fin K → α) :
    Fin.append a (Fin.append x w) ∘ finCongr (Nat.add_assoc n m K) = Fin.append (Fin.append a x) w := by
  rw [Fin.append_assoc]
  rfl

/-- **Partial integrals**: if the fibres of `W` over `(a, x)` and `(a', x)` coincide for every `x`, the
fibres of `W`, read on `VFⁿ`, over `a` and `a'` coincide. -/
theorem fibresCo_pint {n m K : ℕ} (W : VFObject (M := M) S ((n + m) + K)) {a a' : Fin n → VF M}
    (h : ∀ x : Fin m → VF M, FibresCo W (Fin.append a x) (Fin.append a' x)) :
    FibresCo (Bounded.permObj (finCongr (Nat.add_assoc n m K)) W) a a' := by
  refine ⟨fun p => ?_, fun p hp hp' => ?_⟩
  · obtain ⟨x, w, hxw⟩ := exists_append p.1
    show ((Fin.append a p.1 ∘ finCongr (Nat.add_assoc n m K), p.2) : Mixed M ((n + m) + K) W.labels) ∈
        W.carrier.carrier ↔
      ((Fin.append a' p.1 ∘ finCongr (Nat.add_assoc n m K), p.2) : Mixed M ((n + m) + K) W.labels) ∈
        W.carrier.carrier
    rw [hxw, append_assoc' a x w, append_assoc' a' x w]
    exact (h x).1 (w, p.2)
  · obtain ⟨x, w, hxw⟩ := exists_append p.1
    have e1 : ((Fin.append a p.1 ∘ finCongr (Nat.add_assoc n m K), p.2) : Mixed M ((n + m) + K) W.labels) =
        (Fin.append (Fin.append a x) w, p.2) := by rw [hxw, append_assoc']
    have e2 : ((Fin.append a' p.1 ∘ finCongr (Nat.add_assoc n m K), p.2) : Mixed M ((n + m) + K) W.labels) =
        (Fin.append (Fin.append a' x) w, p.2) := by rw [hxw, append_assoc']
    have hm : ((Fin.append (Fin.append a x) w, p.2) : Mixed M ((n + m) + K) W.labels) ∈ W.carrier.carrier := by
      rw [← e1]; exact hp
    have hm' : ((Fin.append (Fin.append a' x) w, p.2) : Mixed M ((n + m) + K) W.labels) ∈ W.carrier.carrier := by
      rw [← e2]; exact hp'
    exact (gmv_congr W hp hm e1).trans (((h x).2 (w, p.2) hm hm').trans (gmv_congr W hm' hp' e2.symm))

variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- **Products**: if the fibres of `Y` over `b` and `b'` coincide, so do the fibres of `Y × X` over
`(b, x)` and `(b', x)`. -/
theorem fibresCo_prodObj {n k m l : ℕ} (Y : VFObject (M := M) S (n + k)) (X : VFObject (M := M) S (m + l))
    {b b' : Fin n → VF M} (x : Fin m → VF M) (h : FibresCo Y b b') :
    FibresCo (prodObj hc Y X) (Fin.append b x) (Fin.append b' x) := by
  have E := fibreObject_prodObj hc Y X b x
  have E' := fibreObject_prodObj hc Y X b' x
  refine ⟨fun p => ?_, fun p hp hp' => ?_⟩
  · refine (obj_eq_mem E p).trans (Iff.trans ?_ (obj_eq_mem E' p).symm)
    refine Iff.trans (mem_mixedProductDomain _ _ _) (Iff.trans ?_ (mem_mixedProductDomain _ _ _).symm)
    exact and_congr (h.1 _) Iff.rfl
  · have hq := (obj_eq_mem E p).mp hp
    have hq' := (obj_eq_mem E' p).mp hp'
    refine (obj_eq_form E p hp hq).trans (Eq.trans ?_ (obj_eq_form E' p hp' hq').symm)
    refine (productForm_value hc _ _ _ _ hq).trans (Eq.trans ?_ (productForm_value hc _ _ _ _ hq').symm)
    congr 1
    exact h.2 _ _ _

/-- **Scalar multiples**: the fibres of `X × U` coincide where those of `X` do. -/
theorem fibresCo_product {n K d : ℕ} (X : VFObject (M := M) S (n + K)) (U : VFObject (M := M) S d)
    {a a' : Fin n → VF M} (h : FibresCo X a a') :
    FibresCo (Bounded.permObj (finCongr (Nat.add_assoc n K d)) (VFObject.product hc X U)) a a' := by
  have E := Bounded.fibreObject_product hc X U (Nat.add_assoc n K d) rfl a
  have E' := Bounded.fibreObject_product hc X U (Nat.add_assoc n K d) rfl a'
  refine ⟨fun p => ?_, fun p hp hp' => ?_⟩
  · refine (obj_eq_mem E p).trans (Iff.trans ?_ (obj_eq_mem E' p).symm)
    refine Iff.trans (mem_mixedProductDomain _ _ _) (Iff.trans ?_ (mem_mixedProductDomain _ _ _).symm)
    exact and_congr (h.1 _) Iff.rfl
  · have hq := (obj_eq_mem E p).mp hp
    have hq' := (obj_eq_mem E' p).mp hp'
    refine (obj_eq_form E p hp hq).trans (Eq.trans ?_ (obj_eq_form E' p hp' hq').symm)
    refine (productForm_value hc _ _ _ _ hq).trans (Eq.trans ?_ (productForm_value hc _ _ _ _ hq').symm)
    congr 1
    exact h.2 _ _ _

/-- **Plain objects** (indicators): the fibres over `b` and `b'` coincide when both points lie in the
object or both lie outside it. -/
theorem fibresCo_plain {n : ℕ} {D : VFObject (M := M) S (n + 0)} (hD : IsPlain D) {b b' : Fin n → VF M}
    (h : MemObj D b ↔ MemObj D b') : FibresCo D b b' := by
  have hE : IsEmpty (Fin D.labels) := by rw [hD.labels]; infer_instance
  have key : ∀ (c : Fin n → VF M) (p : Mixed M 0 D.labels),
      ((Fin.append c p.1, p.2) : Mixed M (n + 0) D.labels) ∈ D.carrier.carrier ↔ MemObj D c := by
    intro c p
    rw [append_elim0]
    constructor
    · intro hp
      exact ⟨p.2, hp⟩
    · rintro ⟨t, ht⟩
      have e1 : p.2 = t := funext fun i => (IsEmpty.false i).elim
      rw [e1]
      exact ht
  refine ⟨fun p => (key b p).trans (h.trans (key b' p).symm), fun p hp hp' => ?_⟩
  rw [hD.form _ hp, hD.form _ hp']

end Fibres

/-! ### The unit law for `𝟙_𝒪` -/

section OO

variable {S : Setting M}

/-- **`𝟙_𝒪 * f = 𝐪 f`** for `𝒪`-invariant `f` (the volume of `𝒪` is `𝐪`). -/
theorem convFun_oo_left (f : S.Fun 1) (hf : Inv S ooSet f) : convFun S (ooFun S) f = qS S • f := by
  refine Setting.Fun.ext fun a => Agr.eq ?_
  set T := ext0 S a with hT
  set fa : KR T := Bounded.baseChangeKRC S.hc G (adjoinPt_subset_ext0 S a) (Setting.Fun.value S f a) with hfa
  have hslice : Setting.Fun.slice S.reduce a (shearFun S (prodFun S f (ooFun S))) = fa • ooFun T := by
    refine slice_eq_of_agr _ a _ (fun x => ?_)
    have h1 := convIntegrand_value (ooFun S) f a x
    rw [smul_value]
    have hfa' : Agr S.hc (Setting.Fun.value S f a) (toPt T x fa) := by
      rw [hfa, toPt, baseChangeKRC_baseChangeKRC]
      exact (Agr.bc _ _).symm
    by_cases hx : x 0 ∈ ooSet
    · rw [ooFun_value_mem (S := S) x hx, map_one, mul_one] at h1
      rw [ooFun_value_mem (S := T) x hx, mul_one]
      have h2 : Agr S.hc (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (a - x) x)
          (Setting.Fun.value S f (a - x))) (Setting.Fun.value S f a) :=
        (hf (a - x) a (by simpa using neg_mem_ooSet hx)).mono_left _
      have h3 := h1.trans h2 (shear_params a x Set.subset_union_left)
      exact h3.trans hfa' (fun b hb => Bounded.definable₁_of_mem (Or.inl (adjoinPt_left_pt2 a x hb)))
    · rw [ooFun_value_not_mem (S := S) x hx, map_zero, mul_zero] at h1
      rw [ooFun_value_not_mem (S := T) x hx, mul_zero]
      exact h1.trans Agr.zero (shear_params a x Set.subset_union_left)
  have hconv : Agr S.hc (Setting.Fun.value S (convFun S (ooFun S) f) a) (fa * qS T) := by
    refine pint_value_agr _ a _ ?_
    rw [hslice, integral_smul, ooFun_integral]
    exact Agr.refl _
  rw [smul_value]
  have hqT : qS T = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S a) (qS S) :=
    (baseChangeKRC_qD S.hc (base_subset_ext0 S a)).symm
  have hq : Agr S.hc (toPt S a (qS S)) (qS T) := by
    rw [hqT]
    exact Agr.scalar _ _ _
  have hfa2 : Agr S.hc (Setting.Fun.value S f a) fa := by
    rw [hfa]
    exact (Agr.bc _ _).symm
  have h4 := hq.mul hfa2
  rw [mul_comm (qS T) fa] at h4
  exact hconv.trans h4.symm (fun b hb => (ext0_definable S a b hb).mono Set.subset_union_left)

/-- `f = [𝔐] · (f * 𝟙_𝒪)` for `𝒪`-invariant `f`. -/
theorem eq_qInv_smul_conv_oo (f : S.Fun 1) (hf : Inv S ooSet f) : qInvS S • convFun S f (ooFun S) = f := by
  rw [convFun_comm, convFun_oo_left f hf, smul_smul, qInv_unit, one_smul]

end OO

/-! ### Lemma 3.3 -/

section Lemma33

variable {S : Setting M}

/-- A representative of a function on `VF` whose terms have coinciding fibres over the points of each
coset of `H`. -/
def CosetFibres (H : Set (VF M)) (R : Bounded.Rep (M := M) (S.C.base : Set M) 1) : Prop :=
  ∀ X ∈ R.pos ++ R.neg, ∀ x x' : Fin 1 → VF M, x 0 - x' 0 ∈ H → FibresCo X.2 x x'

theorem mem_map_pair {α β : Type*} {L L' : List α} {φ : α → β} {z : β} (h : z ∈ L.map φ ++ L'.map φ) :
    ∃ x ∈ L ++ L', z = φ x := by
  rw [← List.map_append, List.mem_map] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl⟩

variable (S) in
/-- The shear `(a, x) ↦ (a - x, x)` as a transport. -/
abbrev shearT : Bounded.Transport (M := M) (S.C.base : Set M) (1 + 1) :=
  S.unaryTransport (Fin.castAdd 1 0) (Fin.natAdd 1 0) idx_ne 1 1 one_ne_zero S.one_mem_base S.one_mem_base

variable (S) in
/-- **The representative `[U] · (f * 𝟙_D)`** built from a representative `R` of `f`. -/
def convRep {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d) (D : VFObject (M := M) (S.C.base : Set M) (1 + 0))
    (R : Bounded.Rep (M := M) (S.C.base : Set M) 1) : Bounded.Rep (M := M) (S.C.base : Set M) 1 :=
  smulRep S U (Bounded.Rep.pint (n := 1) (m := 1)
    (Bounded.Rep.push (shearT S) (prodRep S ⟨[⟨0, D⟩], []⟩ R)))

theorem convRep_mk {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d) (D : VFObject (M := M) (S.C.base : Set M) (1 + 0))
    (R : Bounded.Rep (M := M) (S.C.base : Set M) 1) :
    (Quotient.mk _ (convRep S U D R) : S.Fun 1) = smulObjFun S U (convFun S (Quotient.mk _ R) (indFun S D)) :=
  rfl

/-- **The terms of `[U] · (f * 𝟙_D)` have coinciding fibres over each coset of `H`** as soon as `D`
does. -/
theorem convRep_cosetFibres (H : Set (VF M)) {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d)
    (D : VFObject (M := M) (S.C.base : Set M) (1 + 0))
    (hD : ∀ b b' : Fin 1 → VF M, b 0 - b' 0 ∈ H → FibresCo D b b')
    (R : Bounded.Rep (M := M) (S.C.base : Set M) 1) : CosetFibres H (convRep S U D R) := by
  intro Z hZ a a' haa
  obtain ⟨P, hP, rfl⟩ := mem_map_pair (φ := smulHom S U) hZ
  obtain ⟨Q, hQ, rfl⟩ := mem_map_pair (φ := Bounded.HomRep.pint (n := 1) (m := 1)) hP
  obtain ⟨Y, hY, rfl⟩ := mem_map_pair (φ := Bounded.HomRep.push (shearT S)) hQ
  have e : (prodRep S ⟨[⟨0, D⟩], []⟩ R).pos ++ (prodRep S ⟨[⟨0, D⟩], []⟩ R).neg =
      R.pos.map (prodHom S ⟨0, D⟩) ++ R.neg.map (prodHom S ⟨0, D⟩) := by
    simp [prodRep, prodList]
  rw [e] at hY
  obtain ⟨X, -, rfl⟩ := mem_map_pair hY
  refine fibresCo_product S.hc _ U ?_
  refine fibresCo_pint (n := 1) (m := 1) _ (fun x => ?_)
  refine fibresCo_push (shearT S) _ ?_
  show FibresCo _ (Bounded.unaryPt (Fin.castAdd 1 0) (Fin.natAdd 1 0) (1 : VF M) 1 (pt2 a x))
    (Bounded.unaryPt (Fin.castAdd 1 0) (Fin.natAdd 1 0) (1 : VF M) 1 (pt2 a' x))
  rw [unaryPt_pt2, unaryPt_pt2]
  refine fibresCo_prodObj S.hc D X.2 x (hD _ _ ?_)
  show a 0 - x 0 - (a' 0 - x 0) ∈ H
  rwa [sub_sub_sub_cancel_right]

theorem maxObj_cosetFibres (b b' : Fin 1 → VF M) (h : b 0 - b' 0 ∈ mmSet) :
    FibresCo (n := 1) (k := 0) (Bounded.maxObj S.hc (S.C.base : Set M)) b b' := by
  refine fibresCo_plain ⟨rfl, fun _ _ => rfl⟩ ?_
  rw [memObj_maxObj, memObj_maxObj]
  constructor
  · intro hb
    have := sub_mem_mmSet hb h
    simpa using this
  · intro hb'
    have := add_mem_mmSet h hb'
    simpa using this

theorem intObj_cosetFibres (b b' : Fin 1 → VF M) (h : b 0 - b' 0 ∈ ooSet) :
    FibresCo (n := 1) (k := 0) (Bounded.intObj S.hc (S.C.base : Set M)) b b' := by
  refine fibresCo_plain ⟨rfl, fun _ _ => rfl⟩ ?_
  rw [memObj_intObj, memObj_intObj]
  constructor
  · intro hb
    have := sub_mem_ooSet hb h
    simpa using this
  · intro hb'
    have := sub_mem_ooSet hb' (neg_mem_ooSet h)
    simpa using this

theorem smulObjFun_eq {d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d) (c : KR S)
    (hc : Bounded.toKRC S.hc G _ (Bounded.cls S.hc U) = c) (g : S.Fun 1) : smulObjFun S U g = c • g :=
  Setting.Fun.ext fun a => by rw [smulObjFun_value, smul_value, hc]

/-- **Lemma 3.3 for `fn(VF)^𝔐`.** An `𝔐`-invariant function has a representative whose terms have,
over two points of the same coset of `𝔐`, the same fibre (the same points, with the same forms). The
representative is `[𝒪] · (f * 𝟙_𝔐)`. -/
theorem lemma_3_3_MM (f : S.Fun 1) (hf : Inv S mmSet f) :
    ∃ R : Bounded.Rep (M := M) (S.C.base : Set M) 1, (Quotient.mk _ R : S.Fun 1) = f ∧ CosetFibres mmSet R := by
  obtain ⟨R, hR⟩ := Quotient.exists_rep f
  refine ⟨convRep S (Bounded.intObj S.hc (S.C.base : Set M)) (Bounded.maxObj S.hc (S.C.base : Set M)) R, ?_,
    convRep_cosetFibres mmSet _ _ maxObj_cosetFibres R⟩
  have e : smulObjFun S (Bounded.intObj S.hc (S.C.base : Set M)) (convFun S f (mmFun S)) = f := by
    rw [smulObjFun_eq _ (qS S) ((indFun_integral (S := S) (Bounded.intObj S.hc _)).symm.trans ooFun_integral)]
    exact starFun_mm_right f hf
  subst hR
  exact e

/-- **Lemma 3.3 for `fn(VF)^𝒪`**, with the representative `[𝔐] · (f * 𝟙_𝒪)`. -/
theorem lemma_3_3_OO (f : S.Fun 1) (hf : Inv S ooSet f) :
    ∃ R : Bounded.Rep (M := M) (S.C.base : Set M) 1, (Quotient.mk _ R : S.Fun 1) = f ∧ CosetFibres ooSet R := by
  obtain ⟨R, hR⟩ := Quotient.exists_rep f
  refine ⟨convRep S (Bounded.maxObj S.hc (S.C.base : Set M)) (Bounded.intObj S.hc (S.C.base : Set M)) R, ?_,
    convRep_cosetFibres ooSet _ _ intObj_cosetFibres R⟩
  have e : smulObjFun S (Bounded.maxObj S.hc (S.C.base : Set M)) (convFun S f (ooFun S)) = f := by
    rw [smulObjFun_eq _ (qInvS S) ((indFun_integral (S := S) (Bounded.maxObj S.hc _)).symm.trans mmFun_integral)]
    exact eq_qInv_smul_conv_oo f hf
  subst hR
  exact e

/-- Lemma 3.3 for `fn(VF)^𝔐`, with the fibre objects themselves equal over `S ∪ {x} ∪ {x'}`. -/
theorem lemma_3_3_MM_obj (f : S.Fun 1) (hf : Inv S mmSet f) :
    ∃ R : Bounded.Rep (M := M) (S.C.base : Set M) 1, (Quotient.mk _ R : S.Fun 1) = f ∧
      ∀ X ∈ R.pos ++ R.neg, ∀ x x' : Fin 1 → VF M, x 0 - x' 0 ∈ mmSet →
        Bounded.extObj (Bounded.subset_pairBase_left _ x x') (Bounded.fibreObject X.2 x) =
          Bounded.extObj (Bounded.subset_pairBase_right _ x x') (Bounded.fibreObject X.2 x') := by
  obtain ⟨R, hR, hco⟩ := lemma_3_3_MM f hf
  exact ⟨R, hR, fun X hX x x' h => (hco X hX x x' h).extObj_eq⟩

/-- Lemma 3.3 for `fn(VF)^𝒪`, with the fibre objects themselves equal over `S ∪ {x} ∪ {x'}`. -/
theorem lemma_3_3_OO_obj (f : S.Fun 1) (hf : Inv S ooSet f) :
    ∃ R : Bounded.Rep (M := M) (S.C.base : Set M) 1, (Quotient.mk _ R : S.Fun 1) = f ∧
      ∀ X ∈ R.pos ++ R.neg, ∀ x x' : Fin 1 → VF M, x 0 - x' 0 ∈ ooSet →
        Bounded.extObj (Bounded.subset_pairBase_left _ x x') (Bounded.fibreObject X.2 x) =
          Bounded.extObj (Bounded.subset_pairBase_right _ x x') (Bounded.fibreObject X.2 x') := by
  obtain ⟨R, hR, hco⟩ := lemma_3_3_OO f hf
  exact ⟨R, hR, fun X hX x x' h => (hco X hX x x' h).extObj_eq⟩

end Lemma33

end FourierSection3.Bdd
