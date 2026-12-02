import FourierSection4.BoundedCor412

/-!
# Section 4 over `KRC^⋄`: the product with a kernel on `VF^{2n}`

* `mulX A B (d, x, b) = 𝐪 ∫ A(d - y, x, b) B(y, x) dy`;
* `lastSlice_mulX`: its slice at `(x, b)` is `B(·, x) ⋆ A(·, x, b)`;
* `fibreRep_mulX`: its fibre at `x` is `convFirst B(·, x) A(·, x, ·)` (over `S⁰⟨x⟩`);
* `reindex_mulX`, `lastSlice_reindex_mulX`: the same after exchanging the blocks `x` and `b`.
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
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section Indices

variable {n : ℕ}

/-- `((d', z'), (y', x'')) ↦ ((d, z), y)` with `z = (x, b)`, `x'' ↦ x`. -/
def cX (n : ℕ) : Fin ((1 + (n + n)) + (1 + n)) → Fin ((1 + (n + n)) + 1) :=
  Fin.addCases (fun j => Fin.castAdd 1 j)
    (Fin.addCases (fun _ => Fin.natAdd (1 + (n + n)) 0) (fun i => Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd n i))))

theorem cX_surjective : Function.Surjective (cX n) := by
  intro q
  refine Fin.addCases (fun p => ?_) (fun u => ?_) q
  · exact ⟨Fin.castAdd (1 + n) p, by simp only [cX, Fin.addCases_left]⟩
  · exact ⟨Fin.natAdd (1 + (n + n)) (Fin.castAdd n u), by
      rw [Subsingleton.elim u 0]; simp only [cX, Fin.addCases_left, Fin.addCases_right]⟩

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_cX {α : Type*} (d y : Fin 1 → α) (x b : Fin n → α) :
    Fin.append (Fin.append d (Fin.append x b)) y ∘ cX n =
      Fin.append (Fin.append d (Fin.append x b)) (Fin.append y x) := by
  funext q
  refine Fin.addCases (fun p => ?_) (fun u => ?_) q
  · simp only [cX, Function.comp_apply, Fin.addCases_left, Fin.append_left]
  · refine Fin.addCases (fun j => ?_) (fun k => ?_) u
    · rw [Subsingleton.elim j 0]
      simp only [cX, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
    · simp only [cX, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]

/-- The exchange of the blocks of `((d, z), y)`, `z ∈ VF^{n + n}`, acting on `z`. -/
def liftLead (σ : Equiv.Perm (Fin (n + n))) : Fin ((1 + (n + n)) + 1) ≃ Fin ((1 + (n + n)) + 1) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (liftX σ) (Equiv.refl (Fin 1))).trans finSumFinEquiv)

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_liftLead {α : Type*} (σ : Equiv.Perm (Fin (n + n))) (p : Fin (1 + (n + n)) → α) (y : Fin 1 → α) :
    Fin.append p y ∘ liftLead σ = Fin.append (p ∘ liftX σ) y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [liftLead, Fin.append_left, Fin.append_right]

/-- The exchange of the blocks of `VF^{n + n}`. -/
abbrev swapP (n : ℕ) : Equiv.Perm (Fin (n + n)) := swapG n n

end Indices

section MulX

variable (S : Setting M) {n : ℕ}

/-- `((d, x, b), y) ↦ A(d - y, x, b) B(y, x)`. -/
def mulIntX (A : S.Fun (1 + (n + n))) (B : S.Fun (1 + n)) : S.Fun ((1 + (n + n)) + 1) :=
  Setting.Fun.unary S (dM (n + n)) (yM (n + n)) yM_ne_dM 1 1 one_ne_zero S.one_mem_base S.one_mem_base
    (pullFun (cX n) cX_surjective S (prodFun S A B))

/-- **`(A ⊛ B)(d, x, b) = 𝐪 ∫ A(d - y, x, b) B(y, x) dy`.** -/
def mulX (A : S.Fun (1 + (n + n))) (B : S.Fun (1 + n)) : S.Fun (1 + (n + n)) :=
  qS S • Setting.Fun.pint S (n := 1 + (n + n)) (m := 1) (mulIntX S A B)

variable {S}

theorem mulIntX_value (A : S.Fun (1 + (n + n))) (B : S.Fun (1 + n)) (d y : Fin 1 → VF M) (x b : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (mulIntX S A B) (Fin.append (Fin.append d (Fin.append x b)) y))
      (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (Fin.append (d - y) (Fin.append x b)) (Fin.append y x))
          (Setting.Fun.value S A (Fin.append (d - y) (Fin.append x b))) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (Fin.append (d - y) (Fin.append x b)) (Fin.append y x))
          (Setting.Fun.value S B (Fin.append y x))) := by
  have e1 : Agr S.hc (Setting.Fun.value S (mulIntX S A B) (Fin.append (Fin.append d (Fin.append x b)) y))
      (Setting.Fun.value S (pullFun (cX n) cX_surjective S (prodFun S A B))
        (Bounded.unaryPt (dM (n + n)) (yM (n + n)) (1 : VF M) 1 (Fin.append (Fin.append d (Fin.append x b)) y))) :=
    Setting.Fun.unary_value (S := S) (dM (n + n)) (yM (n + n)) yM_ne_dM 1 1 one_ne_zero S.one_mem_base
      S.one_mem_base _ (Fin.append (Fin.append d (Fin.append x b)) y)
  rw [unaryPt_dM] at e1
  have e2 := pullFun_value (cX n) cX_surjective (prodFun S A B) (Fin.append (Fin.append (d - y) (Fin.append x b)) y)
  rw [comp_cX, prodFun_value] at e2
  set q : Fin ((1 + (n + n)) + 1) → VF M := Fin.append (Fin.append d (Fin.append x b)) y with hq
  have hall : ∀ i, (q i).val ∈ cl (Bounded.adjoinPt (S.C.base : Set M) q) :=
    fun i => subset_cl _ (coord_mem_adjoinPt q i)
  have hd : ∀ i, (d i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_left] using hall (Fin.castAdd 1 (Fin.castAdd (n + n) i))
  have hy : ∀ i, (y i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_right] using hall (Fin.natAdd (1 + (n + n)) i)
  have hz : ∀ i, ((Fin.append x b) i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_left, Fin.append_right] using hall (Fin.castAdd 1 (Fin.natAdd 1 i))
  have hx : ∀ i, (x i).val ∈ cl _ := fun i => by simpa only [Fin.append_left] using hz (Fin.castAdd n i)
  exact e1.trans e2 (fun c hc => (adjoinPt_definable (Bounded.subset_adjoinPt _ q) _
    (append_closure (append_closure (sub_mem_cl hd hy) hz) hy) c hc).mono Set.subset_union_left)

theorem ext0_le_left (x b : Fin n → VF M) :
    ((ext0 S x).C.base : Set M) ⊆ ((ext0 S (Fin.append x b)).C.base : Set M) :=
  extendVF_mono S.reduce x (Fin.append x b) (fun j => ⟨Fin.castAdd n j, by rw [Fin.append_left]⟩)

theorem ext0_le_right (x b : Fin n → VF M) :
    ((ext0 S b).C.base : Set M) ⊆ ((ext0 S (Fin.append x b)).C.base : Set M) :=
  extendVF_mono_right S.reduce x b

/-- **The slice of `A ⊛ B` at `(x, b)`** is `B(·, x) ⋆ A(·, x, b)`. -/
theorem lastSlice_mulX (A : S.Fun (1 + (n + n))) (B : S.Fun (1 + n)) (x b : Fin n → VF M) :
    lastSlice S (mulX S A B) (Fin.append x b) =
      starFun (ext0 S (Fin.append x b)) (funBc (ext0 S x) (ext0 S (Fin.append x b)) (ext0_le_left x b)
        (lastSlice S B x)) (lastSlice S A (Fin.append x b)) := by
  set T := ext0 S (Fin.append x b) with hT
  set Az := lastSlice S A (Fin.append x b) with hAz
  set B' := funBc (ext0 S x) T (ext0_le_left x b) (lastSlice S B x) with hB'
  have hH : lastSlice S (Setting.Fun.pint S (n := 1 + (n + n)) (m := 1) (mulIntX S A B)) (Fin.append x b) =
      leb (shearFun T (prodFun T Az B')) := by
    refine lastSlice_pint_of_agr _ _ _ (fun d y => ?_)
    have e1 := mulIntX_value A B d y x b
    have e2 := convIntegrand_value (S := T) B' Az d y
    have e3 := lastSlice_value A (Fin.append x b) (d - y)
    have e4 := lastSlice_value B x y
    rw [hB', funBc_value] at e2
    set Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append d y) with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
    have hX0 : ((ext0 S x).C.base : Set M) ⊆ cl Y := (ext0_le_left x b).trans hBY
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => by
      have := subset_cl Y (coord_mem_adjoinPt (S := (T.C.base : Set M)) (Fin.append d y) (Fin.castAdd 1 i))
      rwa [Fin.append_left] at this
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => by
      have := subset_cl Y (coord_mem_adjoinPt (S := (T.C.base : Set M)) (Fin.append d y) (Fin.natAdd 1 i))
      rwa [Fin.append_right] at this
    have hz : ∀ i, ((Fin.append x b) i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 (S := S) _ i)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hz (Fin.castAdd n i)
    have hdy : ∀ i, ((d - y) i).val ∈ cl Y := fun i => vf_sub_mem_closure' (hd i) (hy i)
    have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d (Fin.append x b)) y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hz) hy)
    have hP2 : Bounded.adjoinPt (S.C.base : Set M)
        (Fin.append (Fin.append (d - y) (Fin.append x b)) (Fin.append y x)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdy hz) (append_closure hy hx))
    have hP3 : Bounded.adjoinPt (T.C.base : Set M) (pt2 d y) ⊆ cl Y := subset_cl Y
    have hP4 : Bounded.adjoinPt (T.C.base : Set M) (pt2 (d - y) y) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (append_closure hdy hy)
    have hP5 : Bounded.adjoinPt (T.C.base : Set M) (d - y) ⊆ cl Y := adjoinPt_sub_cl hBY _ hdy
    have hP6 : Bounded.adjoinPt ((ext0 S x).C.base : Set M) y ⊆ cl Y := adjoinPt_sub_cl hX0 _ hy
    have hP7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - y) (Fin.append x b)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdy hz)
    have hP8 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append y x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hy hx)
    refine agr_via Y hP1 hP3 (fun c hc => Or.inr hc) ?_
    rw [e1.bc_eq hP1 hP2, e2.bc_eq hP3 hP4]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e3.bc_eq hP5 hP7, e4.bc_eq hP6 hP8]
  rw [mulX, lastSlice_smul, hH, baseChangeKRC_qD S.hc (base_subset_ext0 S _)]
  rfl

theorem firstInv_mulX_right {W : Set (VF M)} (A : S.Fun (1 + (n + n))) {B : S.Fun (1 + n)} (hB : FirstInv S W B) :
    FirstInv S W (mulX S A B) := by
  refine (firstInv_iff_lastSlice W _).mpr (fun z => ?_)
  obtain ⟨x, b, rfl⟩ := exists_append z
  rw [lastSlice_mulX, starFun_comm]
  exact starFun_inv _ _ (funBc_inv _ ((firstInv_iff_lastSlice W B).mp hB x))

/-- **The fibre of `A ⊛ B` at `x`** is `convFirst B(·, x) A(·, x, ·)` over `S⁰⟨x⟩`. -/
theorem fibreRep_mulX (A : S.Fun (1 + (n + n))) (B : S.Fun (1 + n)) (x : Fin n → VF M) :
    fibreRep S (n₁ := n) (n₂ := n) (mulX S A B) x =
      convFirst (ext0 S x) (lastSlice S B x) (fibreRep S (n₁ := n) (n₂ := n) A x) := by
  set T' := ext0 S x with hT'
  set Ax := fibreRep S (n₁ := n) (n₂ := n) A x with hAx
  set Bx := lastSlice S B x with hBx
  refine Setting.Fun.ext fun p => Agr.eq ?_
  obtain ⟨d, b, rfl⟩ := exists_append p
  have e0 := fibreRep_value (mulX S A B) x d b
  set z : Fin (1 + (n + n)) → VF M := Fin.append d (Fin.append x b) with hz
  set V := ext0 S z with hV
  set T1 := ext0 T' (Fin.append d b) with hT1
  have hT'V : (T'.C.base : Set M) ⊆ (V.C.base : Set M) := extendVF_mono S.reduce x z
    (fun j => ⟨Fin.natAdd 1 (Fin.castAdd n j), by rw [hz, Fin.append_right, Fin.append_left]⟩)
  have hdbV : ∀ j, ((Fin.append d b) j).val ∈ (V.C.base : Set M) := by
    intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      have h := coord_mem_adjoinPt (S := (S.C.base : Set M)) (Fin.append d (Fin.append x b)) (Fin.castAdd (n + n) k)
      rw [Fin.append_left] at h
      exact adjoinPt_subset_ext0 S _ h
    · rw [Fin.append_right]
      have h := coord_mem_adjoinPt (S := (S.C.base : Set M)) (Fin.append d (Fin.append x b))
        (Fin.natAdd 1 (Fin.natAdd n k))
      rw [Fin.append_right, Fin.append_right] at h
      exact adjoinPt_subset_ext0 S _ h
  have h12 : (T1.C.base : Set M) ⊆ (V.C.base : Set M) := reduce_extendVF_le T' V _ hT'V hdbV
  have hL := pint_agr_slice (n := 1 + (n + n)) (m := 1) (mulIntX S A B) z
  have hR := pint_agr_slice (S := T') (n := 1 + n) (m := 1) (shearD T' (prodFun T' Ax Bx)) (Fin.append d b)
  have hint : Agr S.hc (Setting.Fun.integral T1 (Setting.Fun.slice (n := 1 + n) (m := 1) T'.reduce (Fin.append d b)
        (shearD T' (prodFun T' Ax Bx))))
      (Setting.Fun.integral V (Setting.Fun.slice (n := 1 + (n + n)) (m := 1) S.reduce z (mulIntX S A B))) := by
    refine integral_agr_of_le h12 _ _ (fun y => ?_)
    have e1 := slice_agr (S := T') (n := 1 + n) (m := 1) (shearD T' (prodFun T' Ax Bx)) (Fin.append d b) y
    have e2 := shearD_value (prodFun T' Ax Bx) d y b
    rw [prodFun_value] at e2
    have e3 := fibreRep_value A x (d - y) b
    have e4 := lastSlice_value B x y
    have e5 := slice_agr (n := 1 + (n + n)) (m := 1) (mulIntX S A B) z y
    have e6 := mulIntX_value A B d y x b
    set Y := Bounded.adjoinPt (V.C.base : Set M) y with hY
    have hBY : (V.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hT0 : (T'.C.base : Set M) ⊆ cl Y := hT'V.trans hBY
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S x).trans hT0
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt y i)
    have hdb : ∀ i, ((Fin.append d b) i).val ∈ cl Y := fun i => hBY (hdbV i)
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hdb (Fin.castAdd n i)
    have hb : ∀ i, (b i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using hdb (Fin.natAdd 1 i)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => hT0 (coord_mem_ext0 (S := S) x i)
    have hdy : ∀ i, ((d - y) i).val ∈ cl Y := fun i => vf_sub_mem_closure' (hd i) (hy i)
    have hA1 : Bounded.adjoinPt (T1.C.base : Set M) y ⊆ cl Y := fun c hc => subset_cl Y (adjoinPt_mono h12 y hc)
    have hA2 : Bounded.adjoinPt (V.C.base : Set M) y ⊆ cl Y := subset_cl Y
    have hP1 : Bounded.adjoinPt (T'.C.base : Set M) (Fin.append (Fin.append d b) y) ⊆ cl Y :=
      adjoinPt_sub_cl hT0 _ (append_closure (append_closure hd hb) hy)
    have hP2 : Bounded.adjoinPt (T'.C.base : Set M) (Fin.append (Fin.append (d - y) b) y) ⊆ cl Y :=
      adjoinPt_sub_cl hT0 _ (append_closure (append_closure hdy hb) hy)
    have hP3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d (Fin.append x b)) y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd (append_closure hx hb)) hy)
    have hP4 : Bounded.adjoinPt (S.C.base : Set M)
        (Fin.append (Fin.append (d - y) (Fin.append x b)) (Fin.append y x)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdy (append_closure hx hb)) (append_closure hy hx))
    have hP5 : Bounded.adjoinPt (T'.C.base : Set M) (Fin.append (d - y) b) ⊆ cl Y :=
      adjoinPt_sub_cl hT0 _ (append_closure hdy hb)
    have hP6 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - y) (Fin.append x b)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdy (append_closure hx hb))
    have hP7 : Bounded.adjoinPt (T'.C.base : Set M) y ⊆ cl Y := adjoinPt_sub_cl hT0 _ hy
    have hP8 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append y x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hy hx)
    refine agr_via Y hA1 hA2 (fun c hc => Or.inr hc) ?_
    rw [e1.bc_eq hA1 hP1, e2.bc_eq hP1 hP2, e5.bc_eq hA2 hP3, e6.bc_eq hP3 hP4]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e3.bc_eq hP5 hP6, e4.bc_eq hP7 hP8]
  have hq : Agr S.hc (toPt S z (qS S)) (toPt T' (Fin.append d b) (qS T')) := by
    rw [show qS T' = Bounded.baseChangeKRC S.hc G (base_subset_ext0 S x) (qS S) from
      (baseChangeKRC_qD S.hc (base_subset_ext0 S x)).symm, toPt, toPt, baseChangeKRC_baseChangeKRC]
    exact Agr.scalar _ _ _
  have hzdef : ∀ c ∈ Bounded.adjoinPt (S.C.base : Set M) z,
      (Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d b)).Definable₁ LRV {c} := by
    set Y := Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d b) with hY
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => by
      have := subset_cl Y (coord_mem_adjoinPt (S := (T'.C.base : Set M)) (Fin.append d b) (Fin.castAdd n i))
      rwa [Fin.append_left] at this
    have hb : ∀ i, (b i).val ∈ cl Y := fun i => by
      have := subset_cl Y (coord_mem_adjoinPt (S := (T'.C.base : Set M)) (Fin.append d b) (Fin.natAdd 1 i))
      rwa [Fin.append_right] at this
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => subset_cl Y (Or.inl (coord_mem_ext0 (S := S) x i))
    exact adjoinPt_definable (fun c hc => Or.inl (base_subset_ext0 S x hc)) z
      (append_closure hd (append_closure hx hb))
  refine e0.trans ?_ (fun c hc => (hzdef c hc).mono Set.subset_union_left)
  rw [mulX, convFirst, smul_value, smul_value]
  refine hq.mul ?_
  refine (hL.trans hint.symm (fun c hc => ?_)).trans hR.symm (fun c hc => ?_)
  · exact (ext0_definable S _ c hc).mono Set.subset_union_left
  · exact (ext0_definable T' _ c hc).mono (fun c' hc' => Or.inr hc')

/-- **Exchanging the blocks `x` and `b` of `A ⊛ B`.** -/
theorem reindex_mulX (σ : Equiv.Perm (Fin (n + n))) (A : S.Fun (1 + (n + n))) (B : S.Fun (1 + n)) :
    reindexFun S (liftX σ) (mulX S A B) =
      qS S • Setting.Fun.pint S (n := 1 + (n + n)) (m := 1) (reindexFun S (liftLead σ) (mulIntX S A B)) := by
  rw [mulX, reindexFun_smul]
  congr 1
  refine (pint_transport (fun p => p ∘ liftX σ) (fun p _ _ hp i => hp _) (mulIntX S A B) _ (fun p y => ?_) _
    (fun p => reindexFun_value _ _ p)).symm
  have e := reindexFun_value (liftLead σ) (mulIntX S A B) (Fin.append p y)
  rwa [append_liftLead] at e

end MulX

end FourierSection4.Bdd
