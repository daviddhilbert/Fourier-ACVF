import FourierSection4.BoundedInversion

/-!
# Section 4 over `KRC^⋄`: the pointwise product on `ifn(VFⁿ)`

* `lastSlice_pint_of_agr`: the last slice at `x` of `∫_y W(d, x, y) dy` is `leb` of any function with the values
  `(d, y) ↦ W(d, x, y)` over `S⁰⟨x⟩`.
* `mulFun F G (d, x) = 𝐪 ∫ F(d - y, x) G(y, x) dy`; **`lastSlice_mulFun`**: its slice at `x` is the product
  `F(·, x) ⋆ G(·, x)` of `fn^b(Ω)`; `mulIFn` on `ifn(VFⁿ)`, with **`valueKCC_mulIFn`**:
  `(f g)(x) = f(x) g(x)` in `KCC^⋄(S⁰⟨x⟩)`.
* `pint_transport`: a partial integral moved along a point map of the leading block.
* **`reflIFn_mulIFn`**: `(f g)(-·) = f(-·) g(-·)`.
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

/-! ### Slices of partial integrals -/

section LastSlicePint

variable {S : Setting M} {n m : ℕ}

/-- **The last slice of a partial integral.** -/
theorem lastSlice_pint_of_agr (W : S.Fun ((1 + n) + m)) (x : Fin n → VF M) (H : (ext0 S x).Fun (1 + m))
    (h : ∀ d y, Agr S.hc (Setting.Fun.value S W (Fin.append (Fin.append d x) y))
      (Setting.Fun.value (ext0 S x) H (Fin.append d y))) :
    lastSlice S (Setting.Fun.pint S (n := 1 + n) (m := m) W) x = leb H := by
  refine lastSlice_eq_of_agr _ x _ (fun d => ?_)
  set T2 := ext0 S (Fin.append d x) with hT2
  set T1 := ext0 (ext0 S x) d with hT1
  have hTT2 : ((ext0 S x).C.base : Set M) ⊆ (T2.C.base : Set M) := extendVF_mono_right S.reduce d x
  have hdT2 : ∀ j, (d j).val ∈ (T2.C.base : Set M) := fun j => adjoinPt_subset_ext0 S _
    (Or.inr ⟨Fin.castAdd n j, by simp [vfValues, Fin.append_left]⟩)
  have hxT2 : ∀ j, (x j).val ∈ (T2.C.base : Set M) := fun j => adjoinPt_subset_ext0 S _
    (Or.inr ⟨Fin.natAdd 1 j, by simp [vfValues, Fin.append_right]⟩)
  have h12 : (T1.C.base : Set M) ⊆ (T2.C.base : Set M) := reduce_extendVF_le (ext0 S x) T2 d hTT2 hdT2
  have hL := pint_agr_slice (n := 1 + n) (m := m) W (Fin.append d x)
  have hR := pint_agr_slice (S := (ext0 S x)) (n := 1) (m := m) H d
  have hint : Agr S.hc (Setting.Fun.integral T1 (Setting.Fun.slice (n := 1) (m := m) (ext0 S x).reduce d H))
      (Setting.Fun.integral T2 (Setting.Fun.slice (n := 1 + n) (m := m) S.reduce (Fin.append d x) W)) := by
    refine integral_agr_of_le h12 _ _ (fun y => ?_)
    have e1 := slice_agr (S := (ext0 S x)) (n := 1) (m := m) H d y
    have e2 := slice_agr (n := 1 + n) (m := m) W (Fin.append d x) y
    have e3 := h d y
    set Y := Bounded.adjoinPt (T2.C.base : Set M) y with hY
    have hBY : (T2.C.base : Set M) ⊆ cl Y := fun z hz => subset_cl Y (Or.inl hz)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt y i)
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => hBY (hdT2 i)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => hBY (hxT2 i)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
    have hA1 : Bounded.adjoinPt (T1.C.base : Set M) y ⊆ cl Y := fun z hz => subset_cl Y (adjoinPt_mono h12 y hz)
    have hA2 : Bounded.adjoinPt (T2.C.base : Set M) y ⊆ cl Y := subset_cl Y
    have hA3 : Bounded.adjoinPt ((ext0 S x).C.base : Set M) (Fin.append d y) ⊆ cl Y :=
      adjoinPt_sub_cl (hTT2.trans hBY) _ (append_closure hd hy)
    have hA4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hx) hy)
    refine agr_via Y hA1 hA2 (fun z hz => Or.inr hz) ?_
    rw [e1.bc_eq hA1 hA3, e2.bc_eq hA2 hA4, e3.bc_eq hA4 hA3]
  refine (hL.trans hint.symm (fun z hz => (ext0_definable S _ z hz).mono Set.subset_union_left)).trans hR.symm
    (fun z hz => (ext0_definable (ext0 S x) d z hz).mono Set.subset_union_right)

theorem lastSlice_add' (F F' : S.Fun (1 + n)) (x : Fin n → VF M) :
    lastSlice S (F + F') x = lastSlice S F x + lastSlice S F' x := by
  refine lastSlice_eq_of_agr _ x _ (fun d => ?_)
  rw [Setting.Fun.value_add, Setting.Fun.value_add]
  exact (lastSlice_value F x d).symm.add (lastSlice_value F' x d).symm

/-- **Partial integrals moved along a point map of the leading block.** -/
theorem pint_transport {k : ℕ} (φ : (Fin k → VF M) → (Fin k → VF M))
    (hφ : ∀ (p : Fin k → VF M) {Y : Set M}, (S.C.base : Set M) ⊆ cl Y → (∀ i, (p i).val ∈ cl Y) →
      ∀ i, (φ p i).val ∈ cl Y)
    (W W' : S.Fun (k + m))
    (hW : ∀ p y, Agr S.hc (Setting.Fun.value S W' (Fin.append p y)) (Setting.Fun.value S W (Fin.append (φ p) y)))
    (X : S.Fun k) (hX : ∀ p, Agr S.hc (Setting.Fun.value S X p)
      (Setting.Fun.value S (Setting.Fun.pint S (n := k) (m := m) W) (φ p))) :
    Setting.Fun.pint S (n := k) (m := m) W' = X := by
  refine Setting.Fun.ext fun p => Agr.eq ?_
  set q := φ p with hq
  have eL := pint_agr_slice (n := k) (m := m) W' p
  have eR := pint_agr_slice (n := k) (m := m) W q
  have hqT : ∀ i, (q i).val ∈ ((ext0 S p).C.base : Set M) := fun i =>
    base_closed (hφ p (fun c hc => subset_cl _ (base_subset_ext0 S p hc))
      (fun j => subset_cl _ (coord_mem_ext0 (S := S) p j)) i)
  have h12 : ((ext0 S q).C.base : Set M) ⊆ ((ext0 S p).C.base : Set M) :=
    reduce_extendVF_le S _ q (base_subset_ext0 S _) hqT
  have hint : Agr S.hc (Setting.Fun.integral (ext0 S q) (Setting.Fun.slice S.reduce q W))
      (Setting.Fun.integral (ext0 S p) (Setting.Fun.slice S.reduce p W')) := by
    refine integral_agr_of_le h12 _ _ (fun y => ?_)
    have e1 := slice_agr (n := k) (m := m) W q y
    have e2 := slice_agr (n := k) (m := m) W' p y
    have e3 := hW p y
    set Y := Bounded.adjoinPt ((ext0 S p).C.base : Set M) y with hY
    have hBY : ((ext0 S p).C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt y i)
    have hp : ∀ i, (p i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 (S := S) p i)
    have hq' : ∀ i, (q i).val ∈ cl Y := fun i => hBY (hqT i)
    have hA1 : Bounded.adjoinPt ((ext0 S q).C.base : Set M) y ⊆ cl Y := fun c hc => subset_cl Y (adjoinPt_mono h12 y hc)
    have hA2 : Bounded.adjoinPt ((ext0 S p).C.base : Set M) y ⊆ cl Y := subset_cl Y
    have hA3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append q y) ⊆ cl Y := adjoinPt_sub_cl hS0 _ (append_closure hq' hy)
    have hA4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append p y) ⊆ cl Y := adjoinPt_sub_cl hS0 _ (append_closure hp hy)
    refine agr_via Y hA1 hA2 (fun c hc => Or.inr hc) ?_
    rw [e1.bc_eq hA1 hA3, e2.bc_eq hA2 hA4, e3.bc_eq hA4 hA3]
  have hqdef : ∀ c ∈ Bounded.adjoinPt (S.C.base : Set M) q, (Bounded.adjoinPt (S.C.base : Set M) p).Definable₁ LRV {c} :=
    adjoinPt_definable (Bounded.subset_adjoinPt _ p) q (hφ p (fun c hc => subset_cl _ (Or.inl hc))
      (fun j => subset_cl _ (coord_mem_adjoinPt p j)))
  refine (eL.trans hint.symm (fun c hc => (ext0_definable S p c hc).mono Set.subset_union_left)).trans
    (eR.symm.trans (hX p).symm (fun c hc => (hqdef c hc).mono Set.subset_union_right))
    (fun c hc => (ext0_definable S p c (h12 hc)).mono Set.subset_union_left)

end LastSlicePint

/-! ### The product -/

section Indices

variable {n : ℕ}

/-- `((d', x'), (y', x'')) ↦ ((d, x), y)` with `d' ↦ d`, `y' ↦ y`, `x', x'' ↦ x`. -/
def cM (n : ℕ) : Fin ((1 + n) + (1 + n)) → Fin ((1 + n) + 1) :=
  Fin.addCases (fun j => Fin.castAdd 1 j)
    (Fin.addCases (fun _ => Fin.natAdd (1 + n) 0) (fun i => Fin.castAdd 1 (Fin.natAdd 1 i)))

theorem cM_surjective : Function.Surjective (cM n) := by
  intro q
  refine Fin.addCases (fun p => ?_) (fun u => ?_) q
  · exact ⟨Fin.castAdd (1 + n) p, by simp only [cM, Fin.addCases_left]⟩
  · exact ⟨Fin.natAdd (1 + n) (Fin.castAdd n u), by
      rw [Subsingleton.elim u 0]; simp only [cM, Fin.addCases_left, Fin.addCases_right]⟩

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_cM {α : Type*} (d y : Fin 1 → α) (x : Fin n → α) :
    Fin.append (Fin.append d x) y ∘ cM n = Fin.append (Fin.append d x) (Fin.append y x) := by
  funext q
  refine Fin.addCases (fun p => ?_) (fun u => ?_) q
  · simp only [cM, Function.comp_apply, Fin.addCases_left, Fin.append_left]
  · refine Fin.addCases (fun j => ?_) (fun k => ?_) u
    · rw [Subsingleton.elim j 0]
      simp only [cM, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
    · simp only [cM, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]

/-- The index of `d` in `((d, x), y)`. -/
abbrev dM (n : ℕ) : Fin ((1 + n) + 1) := Fin.castAdd 1 (Fin.castAdd n 0)
/-- The index of `y` in `((d, x), y)`. -/
abbrev yM (n : ℕ) : Fin ((1 + n) + 1) := Fin.natAdd (1 + n) 0

theorem yM_ne_dM : yM n ≠ dM n := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
  omega

theorem unaryPt_dM (d y : Fin 1 → VF M) (x : Fin n → VF M) :
    Bounded.unaryPt (dM n) (yM n) (1 : VF M) 1 (Fin.append (Fin.append d x) y) =
      Fin.append (Fin.append (d - y) x) y := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · rw [Subsingleton.elim j 0]
      simp only [Bounded.unaryPt, Function.update_self, Fin.append_left, Fin.append_right]
      simp
    · have hne : (Fin.castAdd 1 (Fin.natAdd 1 j) : Fin ((1 + n) + 1)) ≠ dM n := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
        omega
      simp only [Bounded.unaryPt]
      rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right]
  · have hne : (Fin.natAdd (1 + n) l : Fin ((1 + n) + 1)) ≠ dM n := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
      omega
    simp only [Bounded.unaryPt]
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

end Indices

section Product

variable (S : Setting M) {n : ℕ}

/-- `((d, x), y) ↦ F(d, x) G(y, x)`. -/
def mulPre (F G' : S.Fun (1 + n)) : S.Fun ((1 + n) + 1) :=
  pullFun (cM n) cM_surjective S (prodFun S F G')

/-- `((d, x), y) ↦ F(d - y, x) G(y, x)`. -/
def mulInt (F G' : S.Fun (1 + n)) : S.Fun ((1 + n) + 1) :=
  Setting.Fun.unary S (dM n) (yM n) yM_ne_dM 1 1 one_ne_zero S.one_mem_base S.one_mem_base (mulPre S F G')

/-- **The product of two functions with values in `fn^b(Ω)`**: `(F G)(d, x) = 𝐪 ∫ F(d - y, x) G(y, x) dy`. -/
def mulFun (F G' : S.Fun (1 + n)) : S.Fun (1 + n) :=
  qS S • Setting.Fun.pint S (n := 1 + n) (m := 1) (mulInt S F G')

variable {S}

theorem mulInt_value (F G' : S.Fun (1 + n)) (d y : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (mulInt S F G') (Fin.append (Fin.append d x) y))
      (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (Fin.append (d - y) x) (Fin.append y x))
          (Setting.Fun.value S F (Fin.append (d - y) x)) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (Fin.append (d - y) x) (Fin.append y x))
          (Setting.Fun.value S G' (Fin.append y x))) := by
  have e1 : Agr S.hc (Setting.Fun.value S (mulInt S F G') (Fin.append (Fin.append d x) y))
      (Setting.Fun.value S (mulPre S F G') (Bounded.unaryPt (dM n) (yM n) (1 : VF M) 1
        (Fin.append (Fin.append d x) y))) :=
    Setting.Fun.unary_value (S := S) (dM n) (yM n) yM_ne_dM 1 1 one_ne_zero S.one_mem_base S.one_mem_base
      (mulPre S F G') (Fin.append (Fin.append d x) y)
  rw [unaryPt_dM] at e1
  have e2 := pullFun_value (cM n) cM_surjective (prodFun S F G') (Fin.append (Fin.append (d - y) x) y)
  rw [comp_cM, prodFun_value] at e2
  set q : Fin ((1 + n) + 1) → VF M := Fin.append (Fin.append d x) y with hq
  have hall : ∀ i, (q i).val ∈ cl (Bounded.adjoinPt (S.C.base : Set M) q) :=
    fun i => subset_cl _ (coord_mem_adjoinPt q i)
  have hd : ∀ i, (d i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_left] using hall (Fin.castAdd 1 (Fin.castAdd n i))
  have hy : ∀ i, (y i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_right] using hall (Fin.natAdd (1 + n) i)
  have hx : ∀ i, (x i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_left, Fin.append_right] using hall (Fin.castAdd 1 (Fin.natAdd 1 i))
  exact e1.trans e2 (fun c hc => (adjoinPt_definable (Bounded.subset_adjoinPt _ q) _
    (append_closure (append_closure (sub_mem_cl hd hy) hx) hy) c hc).mono Set.subset_union_left)

/-- **The slice of the product at `x` is the product of the slices** in `fn^b(Ω)`. -/
theorem lastSlice_mulFun (F G' : S.Fun (1 + n)) (x : Fin n → VF M) :
    lastSlice S (mulFun S F G') x = starFun (ext0 S x) (lastSlice S G' x) (lastSlice S F x) := by
  set T' := ext0 S x with hT'
  set Fx := lastSlice S F x with hFx
  set Gx := lastSlice S G' x with hGx
  have hH : lastSlice S (Setting.Fun.pint S (n := 1 + n) (m := 1) (mulInt S F G')) x =
      leb (shearFun T' (prodFun T' Fx Gx)) := by
    refine lastSlice_pint_of_agr _ x _ (fun d y => ?_)
    have e1 := mulInt_value F G' d y x
    have e2 := convIntegrand_value (S := T') Gx Fx d y
    have e3 := lastSlice_value F x (d - y)
    have e4 := lastSlice_value G' x y
    set Y := Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d y) with hY
    have hBY : (T'.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S x).trans hBY
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => by
      have := subset_cl Y (coord_mem_adjoinPt (S := (T'.C.base : Set M)) (Fin.append d y) (Fin.castAdd 1 i))
      rwa [Fin.append_left] at this
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => by
      have := subset_cl Y (coord_mem_adjoinPt (S := (T'.C.base : Set M)) (Fin.append d y) (Fin.natAdd 1 i))
      rwa [Fin.append_right] at this
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 (S := S) x i)
    have hdy : ∀ i, ((d - y) i).val ∈ cl Y := fun i => vf_sub_mem_closure' (hd i) (hy i)
    have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hx) hy)
    have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (d - y) x) (Fin.append y x)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdy hx) (append_closure hy hx))
    have hP3 : Bounded.adjoinPt (T'.C.base : Set M) (pt2 d y) ⊆ cl Y := subset_cl Y
    have hP4 : Bounded.adjoinPt (T'.C.base : Set M) (pt2 (d - y) y) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (append_closure hdy hy)
    have hP5 : Bounded.adjoinPt (T'.C.base : Set M) (d - y) ⊆ cl Y := adjoinPt_sub_cl hBY _ hdy
    have hP6 : Bounded.adjoinPt (T'.C.base : Set M) y ⊆ cl Y := adjoinPt_sub_cl hBY _ hy
    have hP7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - y) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdy hx)
    have hP8 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append y x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hy hx)
    refine agr_via Y hP1 hP3 (fun c hc => Or.inr hc) ?_
    rw [e1.bc_eq hP1 hP2, e2.bc_eq hP3 hP4]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e3.bc_eq hP5 hP7, e4.bc_eq hP6 hP8]
  rw [mulFun, lastSlice_smul, hH, baseChangeKRC_qD S.hc (base_subset_ext0 S x)]
  rfl

theorem firstInv_mulFun_left {W : Set (VF M)} {F : S.Fun (1 + n)} (hF : FirstInv S W F) (G' : S.Fun (1 + n)) :
    FirstInv S W (mulFun S F G') := by
  refine (firstInv_iff_lastSlice W _).mpr (fun x => ?_)
  rw [lastSlice_mulFun]
  exact starFun_inv _ _ ((firstInv_iff_lastSlice W F).mp hF x)

theorem firstInv_mulFun_right {W : Set (VF M)} (F : S.Fun (1 + n)) {G' : S.Fun (1 + n)} (hG : FirstInv S W G') :
    FirstInv S W (mulFun S F G') := by
  refine (firstInv_iff_lastSlice W _).mpr (fun x => ?_)
  rw [lastSlice_mulFun, starFun_comm]
  exact starFun_inv _ _ ((firstInv_iff_lastSlice W G').mp hG x)

/-- The product of representatives. -/
def mulIRep (F G' : IRep S n) : IRep S n := ⟨mulFun S F.1 G'.1, firstInv_mulFun_left F.2 G'.1⟩

theorem kccAt_mulIRep (F G' : IRep S n) (x : Fin n → VF M) :
    kccAt (mulIRep F G') x = kccAt F x * kccAt G' x := by
  rw [kccAt, kccAt, kccAt, ← RingHom.map_mul]
  congr 1
  refine Subtype.ext ?_
  show lastSlice S (mulFun S F.1 G'.1) x = starFun (ext0 S x) (lastSlice S F.1 x) (lastSlice S G'.1 x)
  rw [lastSlice_mulFun, starFun_comm]

theorem kccAt_add (F G' : IRep S n) (x : Fin n → VF M) : kccAt (F + G') x = kccAt F x + kccAt G' x := by
  rw [kccAt, kccAt, kccAt, ← RingHom.map_add]
  congr 1
  exact Subtype.ext (lastSlice_add' F.1 G'.1 x)

variable (S n)

/-- **The pointwise product on `ifn(VFⁿ)`.** -/
def mulIFn (f g : IFn S n) : IFn S n :=
  Quotient.liftOn₂' f g (fun F G' => Submodule.Quotient.mk (mulIRep F G'))
    (fun F₁ G₁ F₂ G₂ hF hG => irep_class_eq _ _ (fun x => by
      rw [kccAt_mulIRep, kccAt_mulIRep, kccAt_of_mem F₁ F₂ ((Submodule.quotientRel_def _).mp hF) x,
        kccAt_of_mem G₁ G₂ ((Submodule.quotientRel_def _).mp hG) x]))

variable {S n}

theorem mulIFn_mk (F G' : IRep S n) :
    mulIFn S n (Submodule.Quotient.mk F) (Submodule.Quotient.mk G') = Submodule.Quotient.mk (mulIRep F G') := rfl

/-- **`(f g)(x) = f(x) g(x)`** in `KCC^⋄(S⁰⟨x⟩)`. -/
theorem valueKCC_mulIFn (f g : IFn S n) (x : Fin n → VF M) :
    valueKCC (mulIFn S n f g) x = valueKCC f x * valueKCC g x := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  exact kccAt_mulIRep F G' x

theorem valueKCC_add (f g : IFn S n) (x : Fin n → VF M) : valueKCC (f + g) x = valueKCC f x + valueKCC g x := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  rw [← Submodule.Quotient.mk_add]
  exact kccAt_add F G' x

theorem mulIFn_comm (f g : IFn S n) : mulIFn S n f g = mulIFn S n g f :=
  ifn_ext fun x => by rw [valueKCC_mulIFn, valueKCC_mulIFn, mul_comm]

theorem mulIFn_assoc (f g h : IFn S n) : mulIFn S n (mulIFn S n f g) h = mulIFn S n f (mulIFn S n g h) :=
  ifn_ext fun x => by simp only [valueKCC_mulIFn, mul_assoc]

theorem mulIFn_add_left (f f' g : IFn S n) : mulIFn S n (f + f') g = mulIFn S n f g + mulIFn S n f' g :=
  ifn_ext fun x => by simp only [valueKCC_mulIFn, valueKCC_add, add_mul]

theorem mulIFn_add_right (f g g' : IFn S n) : mulIFn S n f (g + g') = mulIFn S n f g + mulIFn S n f g' :=
  ifn_ext fun x => by simp only [valueKCC_mulIFn, valueKCC_add, mul_add]

end Product

/-! ### The reflection is multiplicative -/

section Refl

variable {S : Setting M} {n : ℕ}

/-- `(d, x) ↦ (d, -x)` as a map of points of `VF^{1+n}`. -/
def negPt1 (p : Fin (1 + n) → VF M) : Fin (1 + n) → VF M :=
  Fin.append (p ∘ Fin.castAdd n) (-(p ∘ Fin.natAdd 1))

theorem negPt1_append (d : Fin 1 → VF M) (x : Fin n → VF M) : negPt1 (Fin.append d x) = Fin.append d (-x) := by
  unfold negPt1
  congr 1
  · funext i; simp [Fin.append_left]
  · funext i; simp [Fin.append_right]

theorem negPt1_cl (p : Fin (1 + n) → VF M) {Y : Set M} (_hB : (S.C.base : Set M) ⊆ cl Y)
    (hp : ∀ i, (p i).val ∈ cl Y) : ∀ i, (negPt1 p i).val ∈ cl Y := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [negPt1, Fin.append_left, Function.comp_apply]; exact hp _
  · simp only [negPt1, Fin.append_right, Pi.neg_apply, Function.comp_apply]; exact vf_neg_mem_closure (hp _)

/-- **The reflection of a product is the product of the reflections** (representatives). -/
theorem negX_mulFun (F G' : S.Fun (1 + n)) : negX S (mulFun S F G') = mulFun S (negX S F) (negX S G') := by
  rw [mulFun, mulFun, negX_smul]
  congr 1
  refine (pint_transport negPt1 (fun p _ hB hp => negPt1_cl (S := S) p hB hp) (mulInt S F G')
    (mulInt S (negX S F) (negX S G')) (fun p y => ?_) _ (fun p => ?_)).symm
  · obtain ⟨d, x, rfl⟩ := exists_append p
    rw [negPt1_append]
    have e1 := mulInt_value (negX S F) (negX S G') d y x
    have e2 := mulInt_value F G' d y (-x)
    have e3 := negX_value F (d - y) x
    have e4 := negX_value G' y x
    set Y := Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) y) with hY
    have hS0 : (S.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hd : ∀ i, (d i).val ∈ cl Y := fun i =>
      subset_cl Y (Or.inr ⟨Fin.castAdd 1 (Fin.castAdd n i), by simp [vfValues, Fin.append_left]⟩)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i =>
      subset_cl Y (Or.inr ⟨Fin.castAdd 1 (Fin.natAdd 1 i), by simp [vfValues, Fin.append_left, Fin.append_right]⟩)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i =>
      subset_cl Y (Or.inr ⟨Fin.natAdd (1 + n) i, by simp [vfValues, Fin.append_right]⟩)
    have hnx : ∀ i, ((-x) i).val ∈ cl Y := fun i => vf_neg_mem_closure (hx i)
    have hdy : ∀ i, ((d - y) i).val ∈ cl Y := fun i => vf_sub_mem_closure' (hd i) (hy i)
    have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) y) ⊆ cl Y := subset_cl Y
    have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (d - y) x) (Fin.append y x)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdy hx) (append_closure hy hx))
    have hP3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d (-x)) y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hnx) hy)
    have hP4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (d - y) (-x)) (Fin.append y (-x))) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdy hnx) (append_closure hy hnx))
    have hP5 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - y) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdy hx)
    have hP6 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - y) (-x)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdy hnx)
    have hP7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append y x) ⊆ cl Y := adjoinPt_sub_cl hS0 _ (append_closure hy hx)
    have hP8 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append y (-x)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hy hnx)
    refine agr_via Y hP1 hP3 (fun c hc => Or.inl hc) ?_
    rw [e1.bc_eq hP1 hP2, e2.bc_eq hP3 hP4]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e3.bc_eq hP5 hP6, e4.bc_eq hP7 hP8]
  · obtain ⟨d, x, rfl⟩ := exists_append p
    rw [negPt1_append]
    exact negX_value _ d x

/-- **`(f g)(-·) = f(-·) g(-·)`.** -/
theorem reflIFn_mulIFn (f g : IFn S n) :
    reflIFn S n (mulIFn S n f g) = mulIFn S n (reflIFn S n f) (reflIFn S n g) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  rw [mulIFn_mk, reflIFn_mk, reflIFn_mk, reflIFn_mk, mulIFn_mk]
  exact congrArg _ (Subtype.ext (negX_mulFun F.1 G'.1))

end Refl

end FourierSection4.Bdd
