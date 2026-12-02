import FourierSection3.BoundedCharacterN

/-!
# Section 3 over `KRC^⋄`: block shears and the convolution on `VFᵐ`

* `transform_add`, `transform_smul`: a transform of functions whose value at `y` is the value at a
  point `π y` with coordinates in the closure of `y` is `KRC^⋄`-linear.
* `unaryL`: the composite of the one-coordinate maps `xᵢ ↦ c⁻¹ (xᵢ - d z_{J i})` of Section 2 for
  the coordinates `i` of a list, on `VF^{m+k} = VFᵐ × VFᵏ`; `unaryL_value`, `ptL_append` (the closed
  form of the point map), `unaryL_integral` (`𝐣_{v(c)}^{length}`).
* `shearN F (w, v) = F(w - v, v)` (`shearN_value`) and `negN F (x, z) = F(-x, z)` (`negN_value`,
  `negN_integral`).
* `integral_reflectN`: **the substitution `x ↦ w - x`** on `VFᵐ` does not change the integral.
* `convN f g (w) = ∫ g(w - v) f(v) dv` on `VFᵐ` (`convN_integrand`), **commutative** (`convN_comm`),
  `KRC^⋄`-bilinear (`convN_add_left`, `convN_add_right`, `convN_smul_left`, `convN_smul_right`),
  and invariant in the first coordinate when one factor is (`convN_firstInv`).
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

/-! ### Transforms given by a point map are linear -/

section Transform

variable {S : Setting M} {N : ℕ}

theorem transform_add (Φ : S.Fun N → S.Fun N) (π : (Fin N → VF M) → Fin N → VF M)
    (hπ : ∀ y, ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (π y),
      (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {b})
    (hΦ : ∀ F y, Agr S.hc (Setting.Fun.value S (Φ F) y) (Setting.Fun.value S F (π y))) (F F' : S.Fun N) :
    Φ (F + F') = Φ F + Φ F' := by
  refine Setting.Fun.ext fun y => Agr.eq ?_
  have e1 := hΦ (F + F') y
  rw [Setting.Fun.value_add] at e1
  rw [Setting.Fun.value_add]
  exact e1.trans ((hΦ F y).symm.add (hΦ F' y).symm) (fun b hb => (hπ y b hb).mono Set.subset_union_left)

theorem transform_smul (Φ : S.Fun N → S.Fun N) (π : (Fin N → VF M) → Fin N → VF M)
    (hπ : ∀ y, ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (π y),
      (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {b})
    (hΦ : ∀ F y, Agr S.hc (Setting.Fun.value S (Φ F) y) (Setting.Fun.value S F (π y))) (c : KR S)
    (F : S.Fun N) : Φ (c • F) = c • Φ F := by
  refine Setting.Fun.ext fun y => Agr.eq ?_
  have e1 := hΦ (c • F) y
  rw [smul_value] at e1
  rw [smul_value]
  exact e1.trans ((Agr.scalar _ _ c).mul (hΦ F y).symm) (fun b hb => (hπ y b hb).mono Set.subset_union_left)

end Transform

/-! ### Iterated one-coordinate maps -/

section UnaryL

theorem blk_ne {m k : ℕ} (i : Fin m) (j : Fin k) : (Fin.natAdd m j : Fin (m + k)) ≠ Fin.castAdd k i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  have := i.isLt
  omega

variable {m k : ℕ} (J : Fin m → Fin k) (c d : VF M)

/-- The point map of `unaryL`. -/
def ptL : List (Fin m) → (Fin (m + k) → VF M) → Fin (m + k) → VF M
  | [], y => y
  | i :: l, y => ptL l (Bounded.unaryPt (Fin.castAdd k i) (Fin.natAdd m (J i)) c d y)

theorem unaryPt_append_blk (i : Fin m) (j : Fin k) (x : Fin m → VF M) (z : Fin k → VF M) :
    Bounded.unaryPt (Fin.castAdd k i) (Fin.natAdd m j) c d (Fin.append x z) =
      Fin.append (Function.update x i (c⁻¹ * (x i - d * z j))) z := by
  funext l
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · by_cases ha : a = i
    · subst ha
      simp only [Bounded.unaryPt, Function.update_self, Fin.append_left, Fin.append_right]
    · have hne : (Fin.castAdd k a : Fin (m + k)) ≠ Fin.castAdd k i := fun h => ha (Fin.castAdd_injective _ _ h)
      simp only [Bounded.unaryPt, Function.update_of_ne hne, Fin.append_left, Function.update_of_ne ha]
  · have hne : (Fin.natAdd m b : Fin (m + k)) ≠ Fin.castAdd k i := blk_ne i b
    simp only [Bounded.unaryPt, Function.update_of_ne hne, Fin.append_right]

/-- **The closed form of the point map** for a list without repetitions. -/
theorem ptL_append (l : List (Fin m)) (hl : l.Nodup) (x : Fin m → VF M) (z : Fin k → VF M) :
    ptL J c d l (Fin.append x z) =
      Fin.append (fun i => if i ∈ l then c⁻¹ * (x i - d * z (J i)) else x i) z := by
  induction l generalizing x with
  | nil => simp [ptL]
  | cons i l ih =>
    have hi : i ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    show ptL J c d l (Bounded.unaryPt (Fin.castAdd k i) (Fin.natAdd m (J i)) c d (Fin.append x z)) = _
    rw [unaryPt_append_blk, ih hl']
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hi]
    · simp [hj, Function.update_of_ne hj]

variable (T : Setting M) (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)) (hdT : d.val ∈ (T.C.base : Set M))

/-- **The composite of the one-coordinate maps** `xᵢ ↦ c⁻¹ (xᵢ - d z_{J i})` for `i` in a list. -/
def unaryL : List (Fin m) → T.Fun (m + k) → T.Fun (m + k)
  | [], F => F
  | i :: l, F => Setting.Fun.unary T (Fin.castAdd k i) (Fin.natAdd m (J i)) (blk_ne i (J i)) c d hc0 hcT hdT
      (unaryL l F)

include hcT hdT in
theorem unaryPt_cl {Y : Set M} (hB : (T.C.base : Set M) ⊆ cl Y) {N : ℕ} (i j : Fin N) (y : Fin N → VF M)
    (hy : ∀ l, (y l).val ∈ cl Y) : ∀ l, (Bounded.unaryPt i j c d y l).val ∈ cl Y := by
  intro l
  by_cases hl : l = i
  · subst hl
    rw [Bounded.unaryPt, Function.update_self]
    exact Bounded.vf_mul_mem_closure (hB (T.inv_mem_base hcT))
      (vf_sub_mem_closure' (hy l) (Bounded.vf_mul_mem_closure (hB hdT) (hy j)))
  · rw [Bounded.unaryPt, Function.update_of_ne hl]
    exact hy l

include hcT hdT in
theorem ptL_cl {Y : Set M} (hB : (T.C.base : Set M) ⊆ cl Y) (l : List (Fin m)) (y : Fin (m + k) → VF M)
    (hy : ∀ i, (y i).val ∈ cl Y) : ∀ i, (ptL J c d l y i).val ∈ cl Y := by
  induction l generalizing y with
  | nil => exact hy
  | cons i l ih => exact ih _ (unaryPt_cl c d T hcT hdT hB _ _ y hy)

include hcT hdT in
theorem ptL_params (l : List (Fin m)) (y : Fin (m + k) → VF M) :
    ∀ b ∈ Bounded.adjoinPt (T.C.base : Set M) (ptL J c d l y),
      (Bounded.adjoinPt (T.C.base : Set M) y).Definable₁ LRV {b} :=
  adjoinPt_definable (Bounded.subset_adjoinPt _ y) _
    (ptL_cl J c d T hcT hdT (fun b hb => subset_cl _ (Or.inl hb)) l y (fun i => subset_cl _ (coord_mem_adjoinPt y i)))

/-- **The value of `unaryL`** at `y` is the value at `ptL y`. -/
theorem unaryL_value (l : List (Fin m)) (F : T.Fun (m + k)) (y : Fin (m + k) → VF M) :
    Agr T.hc (Setting.Fun.value T (unaryL J c d T hc0 hcT hdT l F) y)
      (Setting.Fun.value T F (ptL J c d l y)) := by
  induction l generalizing y with
  | nil => exact Agr.refl _
  | cons i l ih =>
    have h : Agr T.hc (Setting.Fun.value T (unaryL J c d T hc0 hcT hdT (i :: l) F) y)
        (Setting.Fun.value T (unaryL J c d T hc0 hcT hdT l F)
          (Bounded.unaryPt (Fin.castAdd k i) (Fin.natAdd m (J i)) c d y)) :=
      Setting.Fun.unary_value (S := T) (Fin.castAdd k i) (Fin.natAdd m (J i)) (blk_ne i (J i)) c d hc0 hcT hdT
        (unaryL J c d T hc0 hcT hdT l F) y
    refine h.trans (ih _) (fun b hb => ?_)
    refine adjoinPt_definable (fun b hb => Or.inl (Or.inl hb)) _ ?_ b hb
    exact unaryPt_cl c d T hcT hdT (fun b hb => subset_cl _ (Or.inl (Or.inl hb))) _ _ y
      (fun i => subset_cl _ (Or.inl (coord_mem_adjoinPt y i)))

theorem unaryL_integral (l : List (Fin m)) (F : T.Fun (m + k)) :
    Setting.Fun.integral T (unaryL J c d T hc0 hcT hdT l F) = T.jac c hc0 hcT ^ l.length * Setting.Fun.integral T F := by
  induction l with
  | nil => simp [unaryL]
  | cons i l ih =>
    show Setting.Fun.integral T (Setting.Fun.unary T _ _ _ c d hc0 hcT hdT (unaryL J c d T hc0 hcT hdT l F)) = _
    rw [Setting.Fun.integral_unary, ih, List.length_cons, pow_succ]
    ring

theorem unaryL_add (l : List (Fin m)) (F F' : T.Fun (m + k)) :
    unaryL J c d T hc0 hcT hdT l (F + F') = unaryL J c d T hc0 hcT hdT l F + unaryL J c d T hc0 hcT hdT l F' :=
  transform_add _ (ptL J c d l) (ptL_params J c d T hcT hdT l) (unaryL_value J c d T hc0 hcT hdT l) F F'

theorem unaryL_smul (l : List (Fin m)) (r : KR T) (F : T.Fun (m + k)) :
    unaryL J c d T hc0 hcT hdT l (r • F) = r • unaryL J c d T hc0 hcT hdT l F :=
  transform_smul _ (ptL J c d l) (ptL_params J c d T hcT hdT l) (unaryL_value J c d T hc0 hcT hdT l) r F

end UnaryL

/-! ### The block shear and the negation -/

section Shear

variable (T : Setting M) {m : ℕ}

/-- **The block shear** `F ↦ ((w, v) ↦ F(w - v, v))` on `VFᵐ × VFᵐ`. -/
def shearN (F : T.Fun (m + m)) : T.Fun (m + m) :=
  unaryL id 1 1 T one_ne_zero T.one_mem_base T.one_mem_base (List.finRange m) F

/-- **The negation** `F ↦ ((x, z) ↦ F(-x, z))` on `VFᵐ × VF`. -/
def negN (F : T.Fun (m + 1)) : T.Fun (m + 1) :=
  unaryL (fun _ => (0 : Fin 1)) (-1) 0 T (neg_ne_zero.mpr one_ne_zero) T.neg_one_mem_base T.zero_mem_base
    (List.finRange m) F

variable {T}

theorem ptL_shear (w v : Fin m → VF M) :
    ptL id (1 : VF M) 1 (List.finRange m) (Fin.append w v) = Fin.append (w - v) v := by
  rw [ptL_append _ _ _ _ (List.nodup_finRange m)]
  congr 1
  funext i
  simp

theorem ptL_neg (x : Fin m → VF M) (z : Fin 1 → VF M) :
    ptL (fun _ => (0 : Fin 1)) (-1 : VF M) 0 (List.finRange m) (Fin.append x z) = Fin.append (-x) z := by
  rw [ptL_append _ _ _ _ (List.nodup_finRange m)]
  congr 1
  funext i
  simp

theorem shearN_value (F : T.Fun (m + m)) (w v : Fin m → VF M) :
    Agr T.hc (Setting.Fun.value T (shearN T F) (Fin.append w v))
      (Setting.Fun.value T F (Fin.append (w - v) v)) := by
  have h := unaryL_value id (1 : VF M) 1 T one_ne_zero T.one_mem_base T.one_mem_base (List.finRange m) F
    (Fin.append w v)
  rwa [ptL_shear] at h

theorem negN_value (F : T.Fun (m + 1)) (x : Fin m → VF M) (z : Fin 1 → VF M) :
    Agr T.hc (Setting.Fun.value T (negN T F) (Fin.append x z)) (Setting.Fun.value T F (Fin.append (-x) z)) := by
  have h := unaryL_value (fun _ => (0 : Fin 1)) (-1 : VF M) 0 T (neg_ne_zero.mpr one_ne_zero) T.neg_one_mem_base
    T.zero_mem_base (List.finRange m) F (Fin.append x z)
  rwa [ptL_neg] at h

theorem negN_integral (F : T.Fun (m + 1)) : Setting.Fun.integral T (negN T F) = Setting.Fun.integral T F := by
  rw [negN, unaryL_integral, jac_neg_one, one_pow, one_mul]

theorem shearN_add (F F' : T.Fun (m + m)) : shearN T (F + F') = shearN T F + shearN T F' :=
  unaryL_add _ _ _ _ _ _ _ _ _ _

theorem shearN_smul (r : KR T) (F : T.Fun (m + m)) : shearN T (r • F) = r • shearN T F :=
  unaryL_smul _ _ _ _ _ _ _ _ _ _

end Shear

/-! ### The substitution `x ↦ w - x` -/

section Reflect

variable {T : Setting M} {m : ℕ}

theorem append_sub_append {p q : ℕ} (a c : Fin p → VF M) (b e : Fin q → VF M) :
    Fin.append a b - Fin.append c e = Fin.append (a - c) (b - e) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [Pi.sub_apply, Fin.append_left]
  · simp only [Pi.sub_apply, Fin.append_right]

theorem sub_mem_cl {Y : Set M} {p : ℕ} {a b : Fin p → VF M} (ha : ∀ i, (a i).val ∈ cl Y)
    (hb : ∀ i, (b i).val ∈ cl Y) : ∀ i, ((a - b) i).val ∈ cl Y :=
  fun i => vf_sub_mem_closure' (ha i) (hb i)

/-- **The substitution `x ↦ w - x`** on `VFᵐ` (with `w` named over the base) does not change the
integral. -/
theorem integral_reflectN (h h' : T.Fun m) (w : Fin m → VF M) (hw : ∀ i, (w i).val ∈ (T.C.base : Set M))
    (hh : ∀ x, Agr T.hc (Setting.Fun.value T h' x) (Setting.Fun.value T h (w - x))) :
    Setting.Fun.integral T h' = Setting.Fun.integral T h := by
  set P := prodFun T h (mmFun T) with hP
  set P' := prodFun T h' (mmFun T) with hP'
  have hw0 : ∀ j, ((Fin.append w (0 : Fin 1 → VF M)) j).val ∈ (T.C.base : Set M) := by
    intro j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Fin.append_left]; exact hw l
    · rw [Fin.append_right]; exact T.zero_mem_base
  set R := Setting.Fun.translate T (Fin.append w 0) hw0 (negN T P) with hR
  have hRP : R = P' := by
    refine Setting.Fun.ext fun p => ?_
    obtain ⟨x, z, rfl⟩ := exists_append p
    refine Agr.eq ?_
    set Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append x z) with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hxz : ∀ i, ((Fin.append x z) i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt _ i)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hxz (Fin.castAdd 1 i)
    have hz : ∀ i, (z i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using hxz (Fin.natAdd m i)
    have hwY : ∀ i, (w i).val ∈ cl Y := fun i => hBY (hw i)
    have e1 : Agr T.hc (Setting.Fun.value T R (Fin.append x z))
        (Setting.Fun.value T (negN T P) (Fin.append x z - Fin.append w 0)) :=
      Setting.Fun.translate_value (S := T) (Fin.append w 0) hw0 (negN T P) (Fin.append x z)
    rw [append_sub_append, sub_zero] at e1
    have e2 := negN_value P (x - w) z
    rw [neg_sub, prodFun_value] at e2
    have e3 := hh x
    rw [prodFun_value]
    have hS1 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append x z) ⊆ cl Y := subset_cl Y
    have hS2 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (x - w) z) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (append_closure (sub_mem_cl hx hwY) hz)
    have hS3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (w - x) z) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (append_closure (sub_mem_cl hwY hx) hz)
    have hS4 : Bounded.adjoinPt (T.C.base : Set M) x ⊆ cl Y := adjoinPt_sub_cl hBY _ hx
    have hS5 : Bounded.adjoinPt (T.C.base : Set M) (w - x) ⊆ cl Y := adjoinPt_sub_cl hBY _ (sub_mem_cl hwY hx)
    refine agr_via Y hS1 hS1 (fun b hb => Or.inl hb) ?_
    rw [e1.bc_eq hS1 hS2, e2.bc_eq hS2 hS3, map_mul, map_mul,
      baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC,
      baseChangeKRC_baseChangeKRC]
    congr 1
    exact (e3.bc_eq hS4 hS5).symm
  have hint := congrArg (Setting.Fun.integral T) hRP
  rw [hR, Setting.Fun.integral_translate, negN_integral, hP, hP', prodFun_integral, prodFun_integral,
    mmFun_integral] at hint
  have hqq : qInvS T * qS T = 1 := qInv_unit T
  calc Setting.Fun.integral T h' = Setting.Fun.integral T h' * qInvS T * qS T := by
        rw [mul_assoc, hqq, mul_one]
    _ = Setting.Fun.integral T h * qInvS T * qS T := by rw [hint]
    _ = Setting.Fun.integral T h := by rw [mul_assoc, hqq, mul_one]

end Reflect

/-! ### The convolution on `VFᵐ` -/

section ConvN

variable (S : Setting M) {m : ℕ}

/-- **The convolution** `(f * g)(w) = ∫ g(w - v) f(v) dv` on `VFᵐ`. -/
def convN (f g : S.Fun m) : S.Fun m := Setting.Fun.pint S (n := m) (m := m) (shearN S (prodFun S g f))

variable {S}

theorem convN_integrand (f g : S.Fun m) (w v : Fin m → VF M) :
    Agr S.hc (Setting.Fun.value S (shearN S (prodFun S g f)) (Fin.append w v))
      (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (w - v) v) (Setting.Fun.value S g (w - v)) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (w - v) v) (Setting.Fun.value S f v)) := by
  have h := shearN_value (prodFun S g f) w v
  rwa [prodFun_value] at h

/-- The parameters `(w - v, v)` are definable over `S ∪ {(w, v)}`. -/
theorem shearN_params (w v : Fin m → VF M) {Y : Set M}
    (hY : Bounded.adjoinPt (S.C.base : Set M) (Fin.append w v) ⊆ Y) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (Fin.append (w - v) v), Y.Definable₁ LRV {b} := by
  have hwv : ∀ i, ((Fin.append w v) i).val ∈ cl Y := fun i => subset_cl Y (hY (coord_mem_adjoinPt _ i))
  have hw : ∀ i, (w i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hwv (Fin.castAdd m i)
  have hv : ∀ i, (v i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using hwv (Fin.natAdd m i)
  exact adjoinPt_definable (fun b hb => hY (Or.inl hb)) _ (append_closure (sub_mem_cl hw hv) hv)

theorem mem_ext0_coords (a : Fin m → VF M) : ∀ i, (a i).val ∈ ((ext0 S a).C.base : Set M) :=
  fun i => adjoinPt_subset_ext0 S a (coord_mem_adjoinPt a i)

/-- **The convolution on `VFᵐ` is commutative.** -/
theorem convN_comm (f g : S.Fun m) : convN S f g = convN S g f := by
  refine pint_eq_of_slices _ _ (fun a => ?_)
  set T := ext0 S a
  have hw : ∀ i, (a i).val ∈ (T.C.base : Set M) := mem_ext0_coords a
  refine integral_reflectN _ _ a hw (fun x => ?_)
  have e1 := slice_agr (shearN S (prodFun S g f)) a x
  have e2 := convN_integrand f g a x
  have e3 := slice_agr (shearN S (prodFun S f g)) a (a - x)
  have e4 := convN_integrand g f a (a - x)
  rw [sub_sub_cancel] at e4
  set Y := Bounded.adjoinPt (T.C.base : Set M) x with hY
  have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
  have hB0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S a).trans hBY
  have h1 : ∀ i, (a i).val ∈ cl Y := fun i => hBY (hw i)
  have h2 : ∀ i, (x i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt x i)
  have h3 : ∀ i, ((a - x) i).val ∈ cl Y := sub_mem_cl h1 h2
  have hT1 : Bounded.adjoinPt (T.C.base : Set M) x ⊆ cl Y := subset_cl Y
  have hT2 : Bounded.adjoinPt (T.C.base : Set M) (a - x) ⊆ cl Y := adjoinPt_sub_cl hBY _ h3
  have hU1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a x) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (append_closure h1 h2)
  have hU2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a (a - x)) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (append_closure h1 h3)
  have hW1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (a - x) x) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (append_closure h3 h2)
  have hW2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append x (a - x)) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (append_closure h2 h3)
  refine agr_via Y hT1 hT2 (fun b hb => Or.inl hb) ?_
  rw [e1.bc_eq hT1 hU1, e2.bc_eq hU1 hW1, e3.bc_eq hT2 hU2, e4.bc_eq hU2 hW2, map_mul, map_mul,
    baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC,
    baseChangeKRC_baseChangeKRC]
  rw [mul_comm]

theorem convN_add_left (f f' g : S.Fun m) : convN S (f + f') g = convN S f g + convN S f' g := by
  rw [convN, convN, convN, prodFun_add_right, shearN_add]
  exact Setting.Fun.pint_add _ _

theorem convN_add_right (f g g' : S.Fun m) : convN S f (g + g') = convN S f g + convN S f g' := by
  rw [convN, convN, convN, prodFun_add_left, shearN_add]
  exact Setting.Fun.pint_add _ _

theorem convN_smul_left (r : KR S) (f g : S.Fun m) : convN S (r • f) g = r • convN S f g := by
  rw [convN, convN, prodFun_smul_right, shearN_smul]
  exact pint_smul r _

theorem convN_smul_right (r : KR S) (f g : S.Fun m) : convN S f (r • g) = r • convN S f g := by
  rw [convN, convN, prodFun_smul_left, shearN_smul]
  exact pint_smul r _

/-- **Invariance in the first coordinate** passes from the second factor to the convolution. -/
theorem convN_firstInv {n : ℕ} {W : Set (VF M)} (F G' : S.Fun (1 + n)) (hG : FirstInv S W G') :
    FirstInv S W (convN S F G') := by
  intro d d' x hdd
  refine pint_value_agree S _ (Fin.append d x) (Fin.append d' x) (fun v => ?_)
  obtain ⟨v₁, v₂, rfl⟩ := exists_append v
  have h1 := convN_integrand F G' (Fin.append d x) (Fin.append v₁ v₂)
  have h2 := convN_integrand F G' (Fin.append d' x) (Fin.append v₁ v₂)
  have hg : Agr S.hc (Setting.Fun.value S G' (Fin.append d x - Fin.append v₁ v₂))
      (Setting.Fun.value S G' (Fin.append d' x - Fin.append v₁ v₂)) := by
    rw [append_sub_append, append_sub_append]
    exact hG (d - v₁) (d' - v₁) (x - v₂) (by simpa using hdd)
  have hmid := (hg.mono (adjoinPt_append_left _ _) (adjoinPt_append_left _ _)).mul
    ((Agr.refl (Setting.Fun.value S F (Fin.append v₁ v₂))).mono (adjoinPt_append_right _ _)
      (adjoinPt_append_right _ _))
  have h3 := h1.trans hmid (shearN_params _ _ Set.subset_union_left)
  exact h3.trans h2.symm (shearN_params _ _ Set.subset_union_right)

end ConvN

end FourierSection3.Bdd
