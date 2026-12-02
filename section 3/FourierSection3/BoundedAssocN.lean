import FourierSection3.BoundedConvIFn

/-!
# Section 3 over `KRC^⋄`: associativity of the convolution on `VFᵐ` and on `ifn(VFⁿ)`

* `unaryG`: the composite of one-coordinate maps `x_p ↦ c⁻¹ (x_p - d x_{J p})` for `p` in a list
  (`J p ≠ p`); `ptG_eq`: the closed form of its point map when the list has no repetitions and
  contains none of the partners `J p`.
* `phiN f g h (a, y, x) = h(a - y) g(y - x) f(x)` on `VF^{m + (m + m)}` (`phiN_value`), from
  `h ⊠ g ⊠ f` by two block shears.
* `pint_phiN_x`: integrating out `x` gives `h(a - y) (f * g)(y)`;
  `pint_psiN_y`: after exchanging the inner blocks, integrating out `y` gives `f(x) (g * h)(a - x)`
  (a translation by `x` in the slice); `pint_inner_swap`: exchanging the inner blocks does not change
  the integral over both.
* **`convN_assoc`**: `(f * g) * h = f * (g * h)` on `VFᵐ`; **`convIFn_assoc`** on `ifn(VFⁿ)`.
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

/-! ### Iterated one-coordinate maps with arbitrary partners -/

section UnaryG

variable {N : ℕ} (J : Fin N → Fin N) (c d : VF M)

/-- The point map of `unaryG`. -/
def ptG : List (Fin N) → (Fin N → VF M) → Fin N → VF M
  | [], y => y
  | i :: l, y => ptG l (Bounded.unaryPt i (J i) c d y)

/-- **The closed form of the point map**: no repetitions, and no partner is moved. -/
theorem ptG_eq (l : List (Fin N)) (hl : l.Nodup) (hJl : ∀ i ∈ l, J i ∉ l) (y : Fin N → VF M) :
    ptG J c d l y = fun p => if p ∈ l then c⁻¹ * (y p - d * y (J p)) else y p := by
  induction l generalizing y with
  | nil => funext p; simp [ptG]
  | cons i l ih =>
    have hi : i ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have hJl' : ∀ j ∈ l, J j ∉ l := fun j hj h => hJl j (List.mem_cons_of_mem _ hj) (List.mem_cons_of_mem _ h)
    show ptG J c d l (Bounded.unaryPt i (J i) c d y) = _
    rw [ih hl' hJl']
    funext p
    by_cases hp : p = i
    · subst hp
      simp [Bounded.unaryPt, hi]
    · by_cases hpl : p ∈ l
      · have hJp : J p ≠ i := fun h => hJl p (List.mem_cons_of_mem _ hpl) (h ▸ List.mem_cons.mpr (Or.inl rfl))
        simp [Bounded.unaryPt, Function.update_of_ne hp, Function.update_of_ne hJp, hpl]
      · simp [Bounded.unaryPt, Function.update_of_ne hp, hpl, hp]

variable (T : Setting M) (hJ : ∀ i, J i ≠ i) (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
  (hdT : d.val ∈ (T.C.base : Set M))

/-- **The composite of one-coordinate maps** for the coordinates of a list. -/
def unaryG : List (Fin N) → T.Fun N → T.Fun N
  | [], F => F
  | i :: l, F => Setting.Fun.unary T i (J i) (hJ i) c d hc0 hcT hdT (unaryG l F)

theorem unaryG_value (l : List (Fin N)) (F : T.Fun N) (y : Fin N → VF M) :
    Agr T.hc (Setting.Fun.value T (unaryG J c d T hJ hc0 hcT hdT l F) y)
      (Setting.Fun.value T F (ptG J c d l y)) := by
  induction l generalizing y with
  | nil => exact Agr.refl _
  | cons i l ih =>
    have h : Agr T.hc (Setting.Fun.value T (unaryG J c d T hJ hc0 hcT hdT (i :: l) F) y)
        (Setting.Fun.value T (unaryG J c d T hJ hc0 hcT hdT l F) (Bounded.unaryPt i (J i) c d y)) :=
      Setting.Fun.unary_value (S := T) i (J i) (hJ i) c d hc0 hcT hdT (unaryG J c d T hJ hc0 hcT hdT l F) y
    refine h.trans (ih _) (fun b hb => ?_)
    refine adjoinPt_definable (fun b hb => Or.inl (Or.inl hb)) _ ?_ b hb
    exact unaryPt_cl c d T hcT hdT (fun b hb => subset_cl _ (Or.inl (Or.inl hb))) _ _ y
      (fun i => subset_cl _ (Or.inl (coord_mem_adjoinPt y i)))

end UnaryG

/-! ### Three blocks -/

section Three

variable {m : ℕ}

abbrev bA (i : Fin m) : Fin (m + (m + m)) := Fin.castAdd (m + m) i
abbrev bY (i : Fin m) : Fin (m + (m + m)) := Fin.natAdd m (Fin.castAdd m i)
abbrev bX (i : Fin m) : Fin (m + (m + m)) := Fin.natAdd m (Fin.natAdd m i)

/-- The point `(a, y, x)`. -/
abbrev pt3N (a y x : Fin m → VF M) : Fin (m + (m + m)) → VF M := Fin.append a (Fin.append y x)

theorem pt3N_A (a y x : Fin m → VF M) (i : Fin m) : pt3N a y x (bA i) = a i := Fin.append_left _ _ _
theorem pt3N_Y (a y x : Fin m → VF M) (i : Fin m) : pt3N a y x (bY i) = y i := by
  simp only [pt3N, bY, Fin.append_right, Fin.append_left]
theorem pt3N_X (a y x : Fin m → VF M) (i : Fin m) : pt3N a y x (bX i) = x i := by
  simp only [pt3N, bX, Fin.append_right]

theorem bA_ne_bY (i j : Fin m) : bA i ≠ bY j := by
  intro h; have h' := congrArg Fin.val h
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at h'; have := i.isLt; omega
theorem bA_ne_bX (i j : Fin m) : bA i ≠ bX j := by
  intro h; have h' := congrArg Fin.val h
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at h'; have := i.isLt; omega
theorem bY_ne_bX (i j : Fin m) : bY i ≠ bX j := by
  intro h; have h' := congrArg Fin.val h
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at h'; have := i.isLt; omega

/-- The partners: `a ↦ y`, `y ↦ x`, `x ↦ a`. -/
def J3 : Fin (m + (m + m)) → Fin (m + (m + m)) := fun p =>
  Fin.addCases (motive := fun _ => Fin (m + (m + m))) (fun i => bY i)
    (fun q => Fin.addCases (motive := fun _ => Fin (m + (m + m))) (fun i => bX i) (fun i => bA i) q) p

theorem J3_A (i : Fin m) : J3 (bA i) = bY i := by simp [J3]
theorem J3_Y (i : Fin m) : J3 (bY i) = bX i := by simp [J3]
theorem J3_X (i : Fin m) : J3 (bX i) = bA i := by simp only [J3, bX, Fin.addCases_right]

theorem J3_ne (p : Fin (m + (m + m))) : J3 p ≠ p := by
  refine Fin.addCases (fun i => ?_) (fun q => Fin.addCases (fun i => ?_) (fun i => ?_) q) p
  · rw [J3_A]; exact (bA_ne_bY i i).symm
  · show J3 (bY i) ≠ bY i
    rw [J3_Y]; exact (bY_ne_bX i i).symm
  · show J3 (bX i) ≠ bX i
    rw [J3_X]; exact bA_ne_bX i i

def listA (m : ℕ) : List (Fin (m + (m + m))) := (List.finRange m).map bA
def listY (m : ℕ) : List (Fin (m + (m + m))) := (List.finRange m).map bY

theorem mem_listA {p : Fin (m + (m + m))} : p ∈ listA m ↔ ∃ i, p = bA i := by
  simp only [listA, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
theorem mem_listY {p : Fin (m + (m + m))} : p ∈ listY m ↔ ∃ i, p = bY i := by
  simp only [listY, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

theorem listA_nodup : (listA m).Nodup :=
  (List.nodup_finRange m).map (fun _ _ h => Fin.castAdd_injective _ _ h)
theorem listY_nodup : (listY m).Nodup :=
  (List.nodup_finRange m).map (fun _ _ h => Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h))

theorem listA_partner : ∀ p ∈ listA m, J3 p ∉ listA m := by
  intro p hp hq
  obtain ⟨i, rfl⟩ := mem_listA.mp hp
  rw [J3_A] at hq
  obtain ⟨j, hj⟩ := mem_listA.mp hq
  exact bA_ne_bY j i hj.symm
theorem listY_partner : ∀ p ∈ listY m, J3 p ∉ listY m := by
  intro p hp hq
  obtain ⟨i, rfl⟩ := mem_listY.mp hp
  rw [J3_Y] at hq
  obtain ⟨j, hj⟩ := mem_listY.mp hq
  exact bY_ne_bX j i hj.symm

theorem ptG_listA (a y x : Fin m → VF M) :
    ptG J3 (1 : VF M) 1 (listA m) (pt3N a y x) = pt3N (a - y) y x := by
  rw [ptG_eq _ _ _ _ listA_nodup listA_partner]
  funext p
  refine Fin.addCases (fun i => ?_) (fun q => Fin.addCases (fun i => ?_) (fun i => ?_) q) p
  · have hm : bA i ∈ listA m := mem_listA.mpr ⟨i, rfl⟩
    show (if bA i ∈ listA m then _ else _) = pt3N (a - y) y x (bA i)
    rw [if_pos hm, J3_A, pt3N_A, pt3N_A, pt3N_Y]
    simp
  · have hm : bY i ∉ listA m := fun h => by
      obtain ⟨j, hj⟩ := mem_listA.mp h; exact bA_ne_bY j i hj.symm
    show (if bY i ∈ listA m then _ else _) = pt3N (a - y) y x (bY i)
    rw [if_neg hm, pt3N_Y, pt3N_Y]
  · have hm : bX i ∉ listA m := fun h => by
      obtain ⟨j, hj⟩ := mem_listA.mp h; exact bA_ne_bX j i hj.symm
    show (if bX i ∈ listA m then _ else _) = pt3N (a - y) y x (bX i)
    rw [if_neg hm, pt3N_X, pt3N_X]

theorem ptG_listY (a y x : Fin m → VF M) :
    ptG J3 (1 : VF M) 1 (listY m) (pt3N a y x) = pt3N a (y - x) x := by
  rw [ptG_eq _ _ _ _ listY_nodup listY_partner]
  funext p
  refine Fin.addCases (fun i => ?_) (fun q => Fin.addCases (fun i => ?_) (fun i => ?_) q) p
  · have hm : bA i ∉ listY m := fun h => by
      obtain ⟨j, hj⟩ := mem_listY.mp h; exact bA_ne_bY i j hj
    show (if bA i ∈ listY m then _ else _) = pt3N a (y - x) x (bA i)
    rw [if_neg hm, pt3N_A, pt3N_A]
  · have hm : bY i ∈ listY m := mem_listY.mpr ⟨i, rfl⟩
    show (if bY i ∈ listY m then _ else _) = pt3N a (y - x) x (bY i)
    rw [if_pos hm, J3_Y, pt3N_Y, pt3N_Y, pt3N_X]
    simp
  · have hm : bX i ∉ listY m := fun h => by
      obtain ⟨j, hj⟩ := mem_listY.mp h; exact bY_ne_bX j i hj.symm
    show (if bX i ∈ listY m then _ else _) = pt3N a (y - x) x (bX i)
    rw [if_neg hm, pt3N_X, pt3N_X]

theorem pt3N_cl {Y : Set M} {a y x : Fin m → VF M} (ha : ∀ i, (a i).val ∈ cl Y) (hy : ∀ i, (y i).val ∈ cl Y)
    (hx : ∀ i, (x i).val ∈ cl Y) : ∀ i, (pt3N a y x i).val ∈ cl Y :=
  append_closure ha (append_closure hy hx)

theorem pt3N_coords {Y : Set M} {a y x : Fin m → VF M} (h : ∀ i, (pt3N a y x i).val ∈ cl Y) :
    (∀ i, (a i).val ∈ cl Y) ∧ (∀ i, (y i).val ∈ cl Y) ∧ (∀ i, (x i).val ∈ cl Y) :=
  ⟨fun i => by simpa only [pt3N_A] using h (bA i), fun i => by simpa only [pt3N_Y] using h (bY i),
    fun i => by simpa only [pt3N_X] using h (bX i)⟩

variable (S : Setting M)

/-- **`Φ(a, y, x) = h(a - y) g(y - x) f(x)`.** -/
def phiN (f g h : S.Fun m) : S.Fun (m + (m + m)) :=
  unaryG J3 1 1 S J3_ne one_ne_zero S.one_mem_base S.one_mem_base (listA m)
    (unaryG J3 1 1 S J3_ne one_ne_zero S.one_mem_base S.one_mem_base (listY m) (prodFun S h (prodFun S g f)))

variable {S}

theorem phiN_value (f g h : S.Fun m) (a y x : Fin m → VF M) :
    Agr S.hc (Setting.Fun.value S (phiN S f g h) (pt3N a y x))
      (Setting.Fun.value S (prodFun S h (prodFun S g f)) (pt3N (a - y) (y - x) x)) := by
  have e1 := unaryG_value J3 (1 : VF M) 1 S J3_ne one_ne_zero S.one_mem_base S.one_mem_base (listA m)
    (unaryG J3 1 1 S J3_ne one_ne_zero S.one_mem_base S.one_mem_base (listY m) (prodFun S h (prodFun S g f)))
    (pt3N a y x)
  rw [ptG_listA] at e1
  have e2 := unaryG_value J3 (1 : VF M) 1 S J3_ne one_ne_zero S.one_mem_base S.one_mem_base (listY m)
    (prodFun S h (prodFun S g f)) (pt3N (a - y) y x)
  rw [ptG_listY] at e2
  refine e1.trans e2 (fun b hb => ?_)
  set Y := Bounded.adjoinPt (S.C.base : Set M) (pt3N a y x) ∪
    Bounded.adjoinPt (S.C.base : Set M) (pt3N (a - y) (y - x) x)
  have hp : ∀ i, (pt3N a y x i).val ∈ cl Y := fun i => subset_cl Y (Or.inl (coord_mem_adjoinPt _ i))
  obtain ⟨ha, hy, hx⟩ := pt3N_coords hp
  exact adjoinPt_definable (fun b hb => Or.inl (Or.inl hb)) _ (pt3N_cl (sub_mem_cl ha hy) hy hx) b hb

theorem append_assoc_cast3 {α : Type*} (a y x : Fin m → α) :
    Fin.append (Fin.append a y) x ∘ finCongr (Nat.add_assoc m m m).symm = Fin.append a (Fin.append y x) := by
  rw [Fin.append_assoc]
  funext i
  simp

theorem coords_left {Y : Set M} {p q : ℕ} {a : Fin p → VF M} {b : Fin q → VF M}
    (h : ∀ i, (Fin.append a b i).val ∈ cl Y) : ∀ i, (a i).val ∈ cl Y :=
  fun i => by simpa only [Fin.append_left] using h (Fin.castAdd q i)

theorem coords_right {Y : Set M} {p q : ℕ} {a : Fin p → VF M} {b : Fin q → VF M}
    (h : ∀ i, (Fin.append a b i).val ∈ cl Y) : ∀ i, (b i).val ∈ cl Y :=
  fun i => by simpa only [Fin.append_right] using h (Fin.natAdd p i)

/-! ### Integrating out `x` -/

theorem pint_phiN_x (f g h : S.Fun m) :
    Setting.Fun.pint S (n := m + m) (m := m) (reindexFun S (finCongr (Nat.add_assoc m m m).symm) (phiN S f g h)) =
      shearN S (prodFun S h (convN S f g)) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨a, y, rfl⟩ := exists_append p
  refine Agr.eq ?_
  set T := ext0 S (Fin.append a y) with hT
  set Ty := ext0 S y with hTyd
  have hTy : (Ty.C.base : Set M) ⊆ (T.C.base : Set M) := extendVF_mono_right S.reduce a y
  have hBT : (S.C.base : Set M) ⊆ (T.C.base : Set M) := base_subset_ext0 S _
  have hayT' : ∀ i, ((Fin.append a y) i).val ∈ (T.C.base : Set M) := coord_mem_ext0 _
  have haT : ∀ i, (a i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_left] using hayT' (Fin.castAdd m i)
  have hyT : ∀ i, (y i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_right] using hayT' (Fin.natAdd m i)
  have hsubT : ∀ i, ((a - y) i).val ∈ (T.C.base : Set M) := fun i =>
    mem_ext0_of_closure S _ (vf_sub_mem_closure'
      (mem_closure_of_mem (by simpa only [Fin.append_left] using coord_mem_adjoinPt (S := (S.C.base : Set M)) (Fin.append a y) (Fin.castAdd m i)))
      (mem_closure_of_mem (by simpa only [Fin.append_right] using coord_mem_adjoinPt (S := (S.C.base : Set M)) (Fin.append a y) (Fin.natAdd m i))))
  have hay : Bounded.adjoinPt (S.C.base : Set M) (a - y) ⊆ (T.C.base : Set M) := adjoinPt_sub_base hBT _ hsubT
  set c : KR T := Bounded.baseChangeKRC S.hc G hay (Setting.Fun.value S h (a - y)) with hc
  set Q := shearN S (prodFun S g f) with hQ
  have hslice : Setting.Fun.slice S.reduce (Fin.append a y)
        (reindexFun S (finCongr (Nat.add_assoc m m m).symm) (phiN S f g h)) =
      c • funBc Ty T hTy (Setting.Fun.slice S.reduce y Q) := by
    refine slice_eq_of_agr _ _ _ (fun x => ?_)
    have e0 := reindexFun_value (finCongr (Nat.add_assoc m m m).symm) (phiN S f g h) (Fin.append (Fin.append a y) x)
    rw [append_assoc_cast3] at e0
    have e1 := phiN_value f g h a y x
    rw [prodFun_value, prodFun_value] at e1
    have e2 := slice_agr Q y x
    have e3 := convN_integrand f g y x
    rw [smul_value, funBc_value]
    set Y := Bounded.adjoinPt (T.C.base : Set M) x with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have ha : ∀ i, (a i).val ∈ cl Y := fun i => hBY (haT i)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => hBY (hyT i)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt x i)
    have hB : (S.C.base : Set M) ⊆ cl Y := hBT.trans hBY
    have hS0 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append a y) x) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure ha hy) hx)
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (pt3N a y x) ⊆ cl Y := adjoinPt_sub_cl hB _ (pt3N_cl ha hy hx)
    have hS2 : Bounded.adjoinPt (S.C.base : Set M) (pt3N (a - y) (y - x) x) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (pt3N_cl (sub_mem_cl ha hy) (sub_mem_cl hy hx) hx)
    have hS3 : Bounded.adjoinPt (T.C.base : Set M) x ⊆ cl Y := subset_cl Y
    have hS5 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append y x) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure hy hx)
    have hS6 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (y - x) x) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (sub_mem_cl hy hx) hx)
    refine agr_via Y hS0 hS3 (fun b hb => Or.inr hb) ?_
    rw [e0.bc_eq hS0 hS1, e1.bc_eq hS1 hS2, hc, toPt]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e2.bc_eq _ hS5, e3.bc_eq hS5 hS6]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    congr 1
    exact (baseChangeKRC_baseChangeKRC S.hc G hay _ _).symm
  have h1 := pint_agr_slice (reindexFun S (finCongr (Nat.add_assoc m m m).symm) (phiN S f g h)) (Fin.append a y)
  have h2 : Agr S.hc (Setting.Fun.value S (convN S f g) y) _ := pint_agr_slice Q y
  have h3 := convN_integrand (convN S f g) h a y
  rw [hslice, integral_smul, funBc_integral] at h1
  have hP : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a y) ⊆ (T.C.base : Set M) := adjoinPt_subset_ext0 S _
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (a - y) y) ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (fun i => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [Fin.append_left]; exact hsubT l
      · rw [Fin.append_right]; exact hyT l)
  refine agr_of_bc_eq hP hP (fun b hb => (ext0_definable S _ b hb).mono Set.subset_union_left) ?_
  rw [h1.bc_eq hP subset_rfl, baseChangeKRC_refl, h3.bc_eq hP hP2]
  simp only [map_mul, baseChangeKRC_baseChangeKRC]
  rw [h2.bc_eq _ hTy, hc]

/-! ### Exchanging the inner blocks -/

/-- The exchange of the two blocks of `VF^{m + m}`. -/
def swap2 (m : ℕ) : Fin (m + m) ≃ Fin (m + m) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin m)).trans finSumFinEquiv)

/-- The exchange of the two inner blocks of `VF^{m + (m + m)}`. -/
def swapIn (m : ℕ) : Fin (m + (m + m)) ≃ Fin (m + (m + m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin m)) (swap2 m)).trans finSumFinEquiv)

theorem swap2_castAdd (j : Fin m) : swap2 m (Fin.castAdd m j) = Fin.natAdd m j := by
  simp only [swap2, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
    finSumFinEquiv_apply_right]

theorem swap2_natAdd (j : Fin m) : swap2 m (Fin.natAdd m j) = Fin.castAdd m j := by
  simp only [swap2, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr,
    finSumFinEquiv_apply_left]

theorem swapIn_castAdd (j : Fin m) : swapIn m (Fin.castAdd (m + m) j) = Fin.castAdd (m + m) j := by
  simp only [swapIn, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.refl_apply, finSumFinEquiv_apply_left]

theorem swapIn_natAdd (z : Fin (m + m)) : swapIn m (Fin.natAdd m z) = Fin.natAdd m (swap2 m z) := by
  simp only [swapIn, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right]

theorem append_swap2 {α : Type*} (x y : Fin m → α) : Fin.append x y ∘ swap2 m = Fin.append y x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, swap2_castAdd, Fin.append_left, Fin.append_right]
  · simp only [Function.comp_apply, swap2_natAdd, Fin.append_left, Fin.append_right]

theorem append_swapIn_gen {α : Type*} (a : Fin m → α) (z : Fin (m + m) → α) :
    Fin.append a z ∘ swapIn m = Fin.append a (z ∘ swap2 m) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, swapIn_castAdd, Fin.append_left]
  · simp only [Function.comp_apply, swapIn_natAdd, Fin.append_right]

theorem append_swapIn {α : Type*} (a x y : Fin m → α) :
    Fin.append a (Fin.append x y) ∘ swapIn m = Fin.append a (Fin.append y x) := by
  rw [append_swapIn_gen, append_swap2]

/-- **Exchanging the inner blocks does not change the integral over both.** -/
theorem pint_inner_swap (Φ : S.Fun (m + (m + m))) :
    Setting.Fun.pint S (n := m) (m := m + m) (reindexFun S (swapIn m) Φ) = Setting.Fun.pint S (n := m) (m := m + m) Φ := by
  refine pint_eq_of_slices _ _ (fun a => ?_)
  have hsl : Setting.Fun.slice (n := m) (m := m + m) S.reduce a (reindexFun S (swapIn m) Φ) =
      reindexFun (ext0 S a) (swap2 m) (Setting.Fun.slice (n := m) (m := m + m) S.reduce a Φ) := by
    refine slice_eq_of_agr _ _ _ (fun z => ?_)
    have e1 := reindexFun_value (S := S) (swapIn m) Φ (Fin.append a z)
    rw [append_swapIn_gen] at e1
    have e2 := reindexFun_value (S := ext0 S a) (swap2 m) (Setting.Fun.slice (n := m) (m := m + m) S.reduce a Φ) z
    have e3 := slice_agr (n := m) (m := m + m) Φ a (z ∘ swap2 m)
    set Y := Bounded.adjoinPt ((ext0 S a).C.base : Set M) z with hY
    have hBY : ((ext0 S a).C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have hz : ∀ i, (z i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt z i)
    have hzs : ∀ i, ((z ∘ swap2 m) i).val ∈ cl Y := fun i => hz _
    have hB : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S a).trans hBY
    have haY : ∀ i, (a i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 a i)
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a z) ⊆ cl Y := adjoinPt_sub_cl hB _ (append_closure haY hz)
    have hS2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a (z ∘ swap2 m)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure haY hzs)
    have hS3 : Bounded.adjoinPt ((ext0 S a).C.base : Set M) z ⊆ cl Y := subset_cl Y
    have hS4 : Bounded.adjoinPt ((ext0 S a).C.base : Set M) (z ∘ swap2 m) ⊆ cl Y := adjoinPt_sub_cl hBY _ hzs
    refine agr_via Y hS1 hS3 (fun b hb => Or.inr hb) ?_
    rw [e1.bc_eq hS1 hS2, e2.bc_eq hS3 hS4, e3.bc_eq hS4 hS2]
  rw [hsl, reindexFun_integral]

/-! ### Integrating out `y` -/

theorem pint_psiN_y (f g h : S.Fun m) :
    Setting.Fun.pint S (n := m + m) (m := m)
        (reindexFun S (finCongr (Nat.add_assoc m m m).symm) (reindexFun S (swapIn m) (phiN S f g h))) =
      shearN S (prodFun S (convN S g h) f) := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨a, x, rfl⟩ := exists_append p
  refine Agr.eq ?_
  set T := ext0 S (Fin.append a x) with hT
  set Tz := ext0 S (a - x) with hTzd
  have hBT : (S.C.base : Set M) ⊆ (T.C.base : Set M) := base_subset_ext0 S _
  have haxT' : ∀ i, ((Fin.append a x) i).val ∈ (T.C.base : Set M) := coord_mem_ext0 _
  have haT : ∀ i, (a i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_left] using haxT' (Fin.castAdd m i)
  have hxT : ∀ i, (x i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_right] using haxT' (Fin.natAdd m i)
  have hsubT : ∀ i, ((a - x) i).val ∈ (T.C.base : Set M) := fun i =>
    mem_ext0_of_closure S _ (vf_sub_mem_closure'
      (mem_closure_of_mem (by simpa only [Fin.append_left] using coord_mem_adjoinPt (S := (S.C.base : Set M)) (Fin.append a x) (Fin.castAdd m i)))
      (mem_closure_of_mem (by simpa only [Fin.append_right] using coord_mem_adjoinPt (S := (S.C.base : Set M)) (Fin.append a x) (Fin.natAdd m i))))
  have hTz : (Tz.C.base : Set M) ⊆ (T.C.base : Set M) := extendVF_mono_mem S.reduce (a - x) (Fin.append a x) hsubT
  have hxB : Bounded.adjoinPt (S.C.base : Set M) x ⊆ (T.C.base : Set M) := adjoinPt_sub_base hBT _ hxT
  set c : KR T := Bounded.baseChangeKRC S.hc G hxB (Setting.Fun.value S f x) with hc
  set Q := shearN S (prodFun S h g) with hQ
  have hslice : Setting.Fun.slice S.reduce (Fin.append a x)
        (reindexFun S (finCongr (Nat.add_assoc m m m).symm) (reindexFun S (swapIn m) (phiN S f g h))) =
      c • Setting.Fun.translate T x hxT (funBc Tz T hTz (Setting.Fun.slice S.reduce (a - x) Q)) := by
    refine slice_eq_of_agr _ _ _ (fun y => ?_)
    have e0 := reindexFun_value (finCongr (Nat.add_assoc m m m).symm) (reindexFun S (swapIn m) (phiN S f g h))
      (Fin.append (Fin.append a x) y)
    rw [append_assoc_cast3] at e0
    have e0' := reindexFun_value (swapIn m) (phiN S f g h) (Fin.append a (Fin.append x y))
    rw [append_swapIn] at e0'
    have e1 := phiN_value f g h a y x
    rw [prodFun_value, prodFun_value] at e1
    rw [smul_value]
    have e4 : Agr S.hc (Setting.Fun.value T (Setting.Fun.translate T x hxT
        (funBc Tz T hTz (Setting.Fun.slice S.reduce (a - x) Q))) y)
        (Setting.Fun.value T (funBc Tz T hTz (Setting.Fun.slice S.reduce (a - x) Q)) (y - x)) :=
      Setting.Fun.translate_value (S := T) _ hxT _ y
    rw [funBc_value] at e4
    have e5 := slice_agr Q (a - x) (y - x)
    have e6 := convN_integrand g h (a - x) (y - x)
    rw [sub_sub_sub_cancel_right] at e6
    set Y := Bounded.adjoinPt (T.C.base : Set M) y with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
    have ha : ∀ i, (a i).val ∈ cl Y := fun i => hBY (haT i)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => hBY (hxT i)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt y i)
    have hB : (S.C.base : Set M) ⊆ cl Y := hBT.trans hBY
    have hS0 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append a x) y) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (append_closure ha hx) hy)
    have hS1 : Bounded.adjoinPt (S.C.base : Set M) (pt3N a x y) ⊆ cl Y := adjoinPt_sub_cl hB _ (pt3N_cl ha hx hy)
    have hS2 : Bounded.adjoinPt (S.C.base : Set M) (pt3N a y x) ⊆ cl Y := adjoinPt_sub_cl hB _ (pt3N_cl ha hy hx)
    have hS3 : Bounded.adjoinPt (S.C.base : Set M) (pt3N (a - y) (y - x) x) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (pt3N_cl (sub_mem_cl ha hy) (sub_mem_cl hy hx) hx)
    have hS4 : Bounded.adjoinPt (T.C.base : Set M) y ⊆ cl Y := subset_cl Y
    have hS5 : Bounded.adjoinPt (T.C.base : Set M) (y - x) ⊆ cl Y := adjoinPt_sub_cl hBY _ (sub_mem_cl hy hx)
    have hS7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (a - x) (y - x)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (sub_mem_cl ha hx) (sub_mem_cl hy hx))
    have hS8 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (a - y) (y - x)) ⊆ cl Y :=
      adjoinPt_sub_cl hB _ (append_closure (sub_mem_cl ha hy) (sub_mem_cl hy hx))
    refine agr_via Y hS0 hS4 (fun b hb => Or.inr hb) ?_
    rw [e0.bc_eq hS0 hS1, e0'.bc_eq hS1 hS2, e1.bc_eq hS2 hS3, hc, toPt]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e4.bc_eq hS4 hS5]
    simp only [baseChangeKRC_baseChangeKRC]
    rw [e5.bc_eq _ hS7, e6.bc_eq hS7 hS8]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [← mul_assoc, mul_comm]
    congr 1
    exact (baseChangeKRC_baseChangeKRC S.hc G hxB _ _).symm
  have h1 := pint_agr_slice (reindexFun S (finCongr (Nat.add_assoc m m m).symm) (reindexFun S (swapIn m) (phiN S f g h)))
    (Fin.append a x)
  have h2 : Agr S.hc (Setting.Fun.value S (convN S g h) (a - x)) _ := pint_agr_slice Q (a - x)
  have h3 := convN_integrand f (convN S g h) a x
  rw [hslice, integral_smul, Setting.Fun.integral_translate, funBc_integral] at h1
  have hP : Bounded.adjoinPt (S.C.base : Set M) (Fin.append a x) ⊆ (T.C.base : Set M) := adjoinPt_subset_ext0 S _
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (a - x) x) ⊆ (T.C.base : Set M) :=
    adjoinPt_sub_base hBT _ (fun i => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [Fin.append_left]; exact hsubT l
      · rw [Fin.append_right]; exact hxT l)
  refine agr_of_bc_eq hP hP (fun b hb => (ext0_definable S _ b hb).mono Set.subset_union_left) ?_
  rw [h1.bc_eq hP subset_rfl, baseChangeKRC_refl, h3.bc_eq hP hP2]
  simp only [map_mul, baseChangeKRC_baseChangeKRC]
  rw [h2.bc_eq _ hTz, hc, mul_comm]

/-! ### Associativity -/

/-- **The convolution on `VFᵐ` is associative.** -/
theorem convN_assoc (f g h : S.Fun m) : convN S (convN S f g) h = convN S f (convN S g h) := by
  calc convN S (convN S f g) h
      = Setting.Fun.pint S (n := m) (m := m) (shearN S (prodFun S h (convN S f g))) := rfl
    _ = Setting.Fun.pint S (n := m) (m := m) (Setting.Fun.pint S (n := m + m) (m := m)
          (reindexFun S (finCongr (Nat.add_assoc m m m).symm) (phiN S f g h))) := by rw [pint_phiN_x]
    _ = Setting.Fun.pint S (n := m) (m := m + m) (phiN S f g h) := pint_pint_gen _
    _ = Setting.Fun.pint S (n := m) (m := m + m) (reindexFun S (swapIn m) (phiN S f g h)) :=
        (pint_inner_swap _).symm
    _ = Setting.Fun.pint S (n := m) (m := m) (Setting.Fun.pint S (n := m + m) (m := m)
          (reindexFun S (finCongr (Nat.add_assoc m m m).symm) (reindexFun S (swapIn m) (phiN S f g h)))) :=
        (pint_pint_gen _).symm
    _ = Setting.Fun.pint S (n := m) (m := m) (shearN S (prodFun S (convN S g h) f)) := by rw [pint_psiN_y]
    _ = convN S f (convN S g h) := rfl

end Three

/-! ### Associativity on `ifn(VFⁿ)` -/

section IFnAssoc

variable {S : Setting M} {n : ℕ}

theorem ifnConv_assoc (F G' H : S.Fun (1 + n)) :
    ifnConv S (ifnConv S F G') H = ifnConv S F (ifnConv S G' H) := by
  rw [ifnConv, ifnConv, ifnConv, ifnConv, convN_smul_left, convN_smul_right, convN_assoc]

/-- **The convolution on `ifn(VFⁿ)` is associative.** -/
theorem convIFn_assoc (f g h : IFn S n) :
    convIFn S n (convIFn S n f g) h = convIFn S n f (convIFn S n g h) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  induction h using Submodule.Quotient.induction_on with | _ H => ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (ifnConv_assoc F.1 G'.1 H.1))

end IFnAssoc

end FourierSection3.Bdd
