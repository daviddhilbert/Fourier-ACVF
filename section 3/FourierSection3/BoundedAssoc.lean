import FourierSection3.BoundedPerm

/-!
# Section 3 over `KRC^⋄`: associativity of the convolution

For `u`, `v`, `w` on `VF`, let `Φ(a, y, x) = w(a - y) v(y - x) u(x)` (`phiFun`), obtained from
`w ⊠ v ⊠ u` by two shears. Then

* `pint_phiFun`: `∫ Φ(a, y, x) dx = w(a - y) (u * v)(y)` (integrating out `x`);
* `pint_swap_phiFun`: `∫ Φ(a, y, x) dy = u(x) (v * w)(a - x)` (integrating out `y`, after the swap of
  the last two coordinates);
* `pint_pint`: integrating out the last two coordinates one at a time is integrating them out at once;
* `pint2_swap`: the swap of the integrated coordinates does not change the partial integral;

and hence **`(u * v) * w = u * (v * w)`** (`convFun_assoc`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2

namespace FourierSection3.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

/-! ### Bases at definable points -/

/-- The bases `S⟨a⟩` grow when the coordinates of `a` lie in the base of `S⟨b⟩`. -/
theorem extendVF_mono_mem (S : Setting M) {p q : ℕ} (a : Fin p → VF M) (b : Fin q → VF M)
    (h : ∀ j, (a j).val ∈ ((S.extendVF b).C.base : Set M)) :
    ((S.extendVF a).C.base : Set M) ⊆ ((S.extendVF b).C.base : Set M) := by
  rw [extendVF_base_eq, extendVF_base_eq]
  have h1 := (closureBase_mono (M := M)
    (B := ⟨S.base.real ∪ Set.range (fun j => (a j).val), S.base.gamma ∪ ∅⟩)
    (C := S.extendedBase (Set.range fun j => (b j).val) ∅) ?_ ?_).1
  · rwa [closureBase_idempotent] at h1
  · rintro x (hx | ⟨j, rfl⟩)
    · exact (S.base_le_extendedBase _ _).1 hx
    · exact h j
  · rintro γ (hγ | hγ)
    · exact (S.base_le_extendedBase _ _).2 hγ
    · exact hγ.elim

/-! ### Degree casts and fibres -/

section Casts

variable {S : Set M}

theorem append_cast_eq {α : Type*} {N n K K' : ℕ} (e : N = n + K) (e' : N = n + K') (h : K = K')
    (a : Fin n → α) (z : Fin K' → α) :
    Fin.append a z ∘ (finCongr e') = Fin.append a (z ∘ finCongr h) ∘ finCongr e := by
  funext i
  obtain ⟨j, rfl⟩ := (finCongr e).symm.surjective i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · have e1 : finCongr e' ((finCongr e).symm (Fin.castAdd K l)) = Fin.castAdd K' l := Fin.ext rfl
    have e2 : finCongr e ((finCongr e).symm (Fin.castAdd K l)) = Fin.castAdd K l := by simp
    simp only [Function.comp_apply, e1, e2, Fin.append_left]
  · have e1 : finCongr e' ((finCongr e).symm (Fin.natAdd n l)) = Fin.natAdd n (finCongr h l) := Fin.ext rfl
    have e2 : finCongr e ((finCongr e).symm (Fin.natAdd n l)) = Fin.natAdd n l := by simp
    simp only [Function.comp_apply, e1, e2, Fin.append_right]

/-- Fibres of an object reindexed by two degree casts differ by a degree cast. -/
theorem fibreObject_cast {N n K K' : ℕ} (X : VFObject (M := M) S N) (e : N = n + K) (e' : N = n + K')
    (h : K = K') (a : Fin n → VF M) :
    Bounded.fibreObject (Bounded.permObj (finCongr e') X) a =
      Bounded.permObj (finCongr h) (Bounded.fibreObject (Bounded.permObj (finCongr e) X) a) := by
  have key : ∀ (q q' : Mixed M N X.labels) (hq : q ∈ X.carrier.carrier) (hq' : q' ∈ X.carrier.carrier),
      q = q' → gammaMapValue X.form ⟨q, hq⟩ = gammaMapValue X.form ⟨q', hq'⟩ := by
    rintro q q' hq hq' rfl
    rfl
  refine Bounded.obj_ext rfl ?_ ?_
  · rintro ⟨z, t⟩
    show (Fin.append a z ∘ finCongr e', t) ∈ X.carrier.carrier ↔
      (Fin.append a (z ∘ finCongr h) ∘ finCongr e, t) ∈ X.carrier.carrier
    rw [append_cast_eq e e' h]
  · rintro ⟨z, t⟩ hA hB
    exact key _ _ _ _ (Prod.ext (append_cast_eq e e' h a z) rfl)

variable (hc : CanonicalStructure.IsCanonical (M := M)) (G' : Type) [LinearOrderedCommGroupWithZero G']
  [Valued (VF M) G']

theorem valueAt_cast {N n K K' : ℕ} (X : VFObject (M := M) S N) (e : N = n + K) (e' : N = n + K')
    (a : Fin n → VF M) :
    Bounded.valueAt hc G' (n := n) (k := K') (Bounded.permObj (finCongr e') X) a =
      Bounded.valueAt hc G' (n := n) (k := K) (Bounded.permObj (finCongr e) X) a := by
  have h : K = K' := by omega
  show Bounded.toKRC hc G' _ (Bounded.cls hc (Bounded.fibreObject (Bounded.permObj (finCongr e') X) a)) =
    Bounded.toKRC hc G' _ (Bounded.cls hc (Bounded.fibreObject (Bounded.permObj (finCongr e) X) a))
  rw [fibreObject_cast X e e' h, Bounded.permObj_finCongr]
  exact congrArg _ (ringClass_cast G' hc _ h _)

end Casts

/-! ### Integrating out two coordinates -/

section PintPint

variable {S : Setting M}

theorem pint_pint_hom (X : Bounded.HomRep (M := M) (S.C.base : Set M) (1 + 1 + 1)) (a : Fin 1 → VF M) :
    Bounded.valueAt S.hc G (Bounded.HomRep.pint (n := 1) (m := 1) (Bounded.HomRep.pint (n := 1 + 1) (m := 1) X)).2 a =
      Bounded.valueAt S.hc G (Bounded.HomRep.pint (n := 1) (m := 2) X).2 a := by
  show Bounded.valueAt S.hc G (Bounded.permObj (finCongr _) (Bounded.permObj (finCongr _) X.2)) a =
    Bounded.valueAt S.hc G (Bounded.permObj (finCongr _) X.2) a
  rw [Bounded.permObj_trans]
  have e : (finCongr (Nat.add_assoc (1 + 1) 1 X.1)).trans (finCongr (Nat.add_assoc 1 1 (1 + X.1))) =
      finCongr (show 1 + 1 + 1 + X.1 = 1 + (1 + (1 + X.1)) by omega) := Equiv.ext fun _ => Fin.ext rfl
  rw [e]
  exact valueAt_cast S.hc G X.2 _ _ a

/-- **Integrating out two coordinates one at a time is integrating them out at once.** -/
theorem pint_pint (F : S.Fun (1 + 1 + 1)) :
    Setting.Fun.pint S (n := 1) (m := 1) (Setting.Fun.pint S (n := 1 + 1) (m := 1) F) =
      Setting.Fun.pint S (n := 1) (m := 2) F := by
  induction F using Quotient.inductionOn with | _ R => ?_
  refine Quotient.sound (fun a => ?_)
  show (Bounded.Rep.pint (n := 1) (m := 1) (Bounded.Rep.pint (n := 1 + 1) (m := 1) R)).value S.hc G a =
    (Bounded.Rep.pint (n := 1) (m := 2) R).value S.hc G a
  have e : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) (1 + 1 + 1)),
      (((L.map (Bounded.HomRep.pint (n := 1 + 1) (m := 1))).map (Bounded.HomRep.pint (n := 1) (m := 1))).map
        fun X => Bounded.valueAt S.hc G X.2 a) =
      ((L.map (Bounded.HomRep.pint (n := 1) (m := 2))).map fun X => Bounded.valueAt S.hc G X.2 a) := by
    intro L
    simp only [List.map_map]
    exact List.map_congr_left fun X _ => pint_pint_hom X a
  show ((((R.pos.map (Bounded.HomRep.pint (n := 1 + 1) (m := 1))).map (Bounded.HomRep.pint (n := 1) (m := 1))).map
        fun X => Bounded.valueAt S.hc G X.2 a).sum -
      (((R.neg.map (Bounded.HomRep.pint (n := 1 + 1) (m := 1))).map (Bounded.HomRep.pint (n := 1) (m := 1))).map
        fun X => Bounded.valueAt S.hc G X.2 a).sum) =
    ((R.pos.map (Bounded.HomRep.pint (n := 1) (m := 2))).map fun X => Bounded.valueAt S.hc G X.2 a).sum -
      ((R.neg.map (Bounded.HomRep.pint (n := 1) (m := 2))).map fun X => Bounded.valueAt S.hc G X.2 a).sum
  rw [e, e]

end PintPint

/-! ### Points of `VF³` -/

section Points3

/-- A point `(a, y, x)` of `VF³`. -/
abbrev pt3 (a y x : Fin 1 → VF M) : Fin (1 + 1 + 1) → VF M := Fin.append (Fin.append a y) x

/-- The coordinate indices of `VF³`. -/
abbrev i0 : Fin (1 + 1 + 1) := Fin.castAdd 1 (Fin.castAdd 1 0)
abbrev i1 : Fin (1 + 1 + 1) := Fin.castAdd 1 (Fin.natAdd 1 0)
abbrev i2 : Fin (1 + 1 + 1) := Fin.natAdd (1 + 1) 0

theorem pt3_i0 (a y x : Fin 1 → VF M) : pt3 a y x i0 = a 0 := by
  show Fin.append (Fin.append a y) x (Fin.castAdd 1 (Fin.castAdd 1 0)) = a 0
  rw [Fin.append_left, Fin.append_left]
theorem pt3_i1 (a y x : Fin 1 → VF M) : pt3 a y x i1 = y 0 := by
  show Fin.append (Fin.append a y) x (Fin.castAdd 1 (Fin.natAdd 1 0)) = y 0
  rw [Fin.append_left, Fin.append_right]
theorem pt3_i2 (a y x : Fin 1 → VF M) : pt3 a y x i2 = x 0 := by
  show Fin.append (Fin.append a y) x (Fin.natAdd (1 + 1) 0) = x 0
  rw [Fin.append_right]

theorem pt3_ext {p q : Fin (1 + 1 + 1) → VF M} (h0 : p i0 = q i0) (h1 : p i1 = q i1) (h2 : p i2 = q i2) :
    p = q := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · refine Fin.addCases (fun l' => ?_) (fun l' => ?_) l
    · rw [Subsingleton.elim l' 0]; exact h0
    · rw [Subsingleton.elim l' 0]; exact h1
  · rw [Subsingleton.elim l 0]; exact h2

theorem i0_ne_i1 : (i0 : Fin (1 + 1 + 1)) ≠ i1 := by decide
theorem i1_ne_i0 : (i1 : Fin (1 + 1 + 1)) ≠ i0 := by decide
theorem i1_ne_i2 : (i1 : Fin (1 + 1 + 1)) ≠ i2 := by decide
theorem i2_ne_i1 : (i2 : Fin (1 + 1 + 1)) ≠ i1 := by decide
theorem i0_ne_i2 : (i0 : Fin (1 + 1 + 1)) ≠ i2 := by decide
theorem i2_ne_i0 : (i2 : Fin (1 + 1 + 1)) ≠ i0 := by decide

theorem unaryPt_12 (a y x : Fin 1 → VF M) :
    Bounded.unaryPt i1 i2 (1 : VF M) 1 (pt3 a y x) = pt3 a (y - x) x := by
  refine pt3_ext ?_ ?_ ?_
  · simp only [Bounded.unaryPt]
    rw [Function.update_of_ne i0_ne_i1, pt3_i0, pt3_i0]
  · simp only [Bounded.unaryPt, Function.update_self]
    rw [pt3_i1, pt3_i2, pt3_i1]
    simp
  · simp only [Bounded.unaryPt]
    rw [Function.update_of_ne i2_ne_i1, pt3_i2, pt3_i2]

theorem unaryPt_01 (a y x : Fin 1 → VF M) :
    Bounded.unaryPt i0 i1 (1 : VF M) 1 (pt3 a y x) = pt3 (a - y) y x := by
  refine pt3_ext ?_ ?_ ?_
  · simp only [Bounded.unaryPt, Function.update_self]
    rw [pt3_i0, pt3_i1, pt3_i0]
    simp
  · simp only [Bounded.unaryPt]
    rw [Function.update_of_ne i1_ne_i0, pt3_i1, pt3_i1]
  · simp only [Bounded.unaryPt]
    rw [Function.update_of_ne i2_ne_i0, pt3_i2, pt3_i2]

theorem pt3_swap (a y x : Fin 1 → VF M) : pt3 a x y ∘ Equiv.swap i1 i2 = pt3 a y x := by
  refine pt3_ext ?_ ?_ ?_
  · simp only [Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne i0_ne_i1 i0_ne_i2, pt3_i0, pt3_i0]
  · simp only [Function.comp_apply, Equiv.swap_apply_left]
    rw [pt3_i2, pt3_i1]
  · simp only [Function.comp_apply, Equiv.swap_apply_right]
    rw [pt3_i1, pt3_i2]

theorem mem_adjoinPt_pt3 {S : Set M} (a y x : Fin 1 → VF M) :
    (a 0).val ∈ Bounded.adjoinPt S (pt3 a y x) ∧ (y 0).val ∈ Bounded.adjoinPt S (pt3 a y x) ∧
      (x 0).val ∈ Bounded.adjoinPt S (pt3 a y x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pt3_i0 a y x]; exact coord_mem_adjoinPt _ _
  · rw [← pt3_i1 a y x]; exact coord_mem_adjoinPt _ _
  · rw [← pt3_i2 a y x]; exact coord_mem_adjoinPt _ _

theorem pt3_closure {Y : Set M} {a y x : Fin 1 → VF M} (ha : (a 0).val ∈ cl Y) (hy : (y 0).val ∈ cl Y)
    (hx : (x 0).val ∈ cl Y) : ∀ i, (pt3 a y x i).val ∈ cl Y := by
  intro i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun l' => ?_) (fun l' => ?_) l
    · rw [Subsingleton.elim l' 0]; show (pt3 a y x i0).val ∈ _; rw [pt3_i0]; exact ha
    · rw [Subsingleton.elim l' 0]; show (pt3 a y x i1).val ∈ _; rw [pt3_i1]; exact hy
  · rw [Subsingleton.elim l 0]; show (pt3 a y x i2).val ∈ _; rw [pt3_i2]; exact hx

theorem fin1_closure {Y : Set M} {a : Fin 1 → VF M} (ha : (a 0).val ∈ cl Y) : ∀ i, (a i).val ∈ cl Y :=
  fun i => by rw [Subsingleton.elim i 0]; exact ha

end Points3

/-! ### The function `Φ(a, y, x) = w(a - y) v(y - x) u(x)` -/

section Phi

variable (S : Setting M)

/-- `Φ(a, y, x) = w(a - y) v(y - x) u(x)`. -/
def phiFun (u v w : S.Fun 1) : S.Fun (1 + 1 + 1) :=
  Setting.Fun.unary S i0 i1 i1_ne_i0 1 1 one_ne_zero S.one_mem_base S.one_mem_base
    (Setting.Fun.unary S i1 i2 i2_ne_i1 1 1 one_ne_zero S.one_mem_base S.one_mem_base
      (prodFun S (prodFun S w v) u))

variable {S}

/-- The value of `Φ` at `(a, y, x)`. -/
theorem phiFun_value (u v w : S.Fun 1) (a y x : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value S (phiFun S u v w) (pt3 a y x))
      (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (pt2 (a - y) (y - x)) x)
          (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (a - y) (y - x)) (Setting.Fun.value S w (a - y)) *
            Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (a - y) (y - x)) (Setting.Fun.value S v (y - x))) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (pt2 (a - y) (y - x)) x)
          (Setting.Fun.value S u x)) := by
  have e1 := Setting.Fun.unary_value (S := S) i0 i1 i1_ne_i0 1 1 one_ne_zero S.one_mem_base S.one_mem_base
    (Setting.Fun.unary S i1 i2 i2_ne_i1 1 1 one_ne_zero S.one_mem_base S.one_mem_base
      (prodFun S (prodFun S w v) u)) (pt3 a y x)
  rw [unaryPt_01] at e1
  have e2 := Setting.Fun.unary_value (S := S) i1 i2 i2_ne_i1 1 1 one_ne_zero S.one_mem_base S.one_mem_base
    (prodFun S (prodFun S w v) u) (pt3 (a - y) y x)
  rw [unaryPt_12] at e2
  have e3 : Setting.Fun.value S (prodFun S (prodFun S w v) u) (pt3 (a - y) (y - x) x) = _ :=
    prodFun_value (prodFun S w v) u (pt2 (a - y) (y - x)) x
  rw [prodFun_value w v (a - y) (y - x)] at e3
  have e1' : Agr S.hc _ _ := e1
  have e2' : Agr S.hc _ _ := e2
  set Y := Bounded.adjoinPt (S.C.base : Set M) (pt3 a y x) with hY
  obtain ⟨ha, hy, hx⟩ := mem_adjoinPt_pt3 (S := (S.C.base : Set M)) a y x
  have hB : (S.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
  have ha' : (a 0).val ∈ cl Y := subset_cl Y ha
  have hy' : (y 0).val ∈ cl Y := subset_cl Y hy
  have hx' : (x 0).val ∈ cl Y := subset_cl Y hx
  have hay : ((a - y) 0).val ∈ cl Y := vf_sub_mem_closure' ha' hy'
  have hyx : ((y - x) 0).val ∈ cl Y := vf_sub_mem_closure' hy' hx'
  have hS1 : Bounded.adjoinPt (S.C.base : Set M) (pt3 a y x) ⊆ cl Y := subset_cl Y
  have hS2 : Bounded.adjoinPt (S.C.base : Set M) (pt3 (a - y) y x) ⊆ cl Y :=
    adjoinPt_sub_cl hB _ (pt3_closure hay hy' hx')
  have hS3 : Bounded.adjoinPt (S.C.base : Set M) (pt3 (a - y) (y - x) x) ⊆ cl Y :=
    adjoinPt_sub_cl hB _ (pt3_closure hay hyx hx')
  refine agr_via Y hS1 hS3 (fun b hb => Or.inl hb) ((e1'.bc_eq hS1 hS2).trans ((e2'.bc_eq hS2 hS3).trans ?_))
  rw [e3]

end Phi

end FourierSection3.Bdd
