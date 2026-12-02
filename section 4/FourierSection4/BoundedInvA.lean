import FourierSection4.BoundedSuppRadius

/-!
# Section 4 over `KRC^⋄`: tools for the inversion formula

* `negX`: the reflection `F(d, x) ↦ F(d, -x)` (`negX_value`), on `ifn` (`reflIFn`).
* `funBc_pint`: base change commutes with partial integrals.
* `twistBlk`: the twist of the leading block `(d, x)` of a function on `(d, x, y)`; `pint_twistBlk`: the partial
  integral over `y` of the twist is the twist of the partial integral.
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

/-! ### The reflection `x ↦ -x` -/

section Neg

variable {n : ℕ}

theorem dI_ne_xI (i : Fin n) : dI n ≠ xI i := fun h => xI_ne_dI i h.symm

theorem unaryPt_neg (i : Fin n) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Bounded.unaryPt (xI i) (dI n) (-1 : VF M) 0 (Fin.append d x) = Fin.append d (Function.update x i (-x i)) := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · have hne : (Fin.castAdd n l : Fin (1 + n)) ≠ xI i := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
    simp only [Bounded.unaryPt]
    rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left]
  · by_cases hl : l = i
    · subst hl
      simp only [Bounded.unaryPt, Function.update_self, Fin.append_right]
      simp
    · have hne : (Fin.natAdd 1 l : Fin (1 + n)) ≠ xI i := fun h => hl (Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega))
      simp only [Bounded.unaryPt]
      rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right, Function.update_of_ne hl]

/-- The point map of `negL`. -/
def negPt : List (Fin n) → (Fin (1 + n) → VF M) → Fin (1 + n) → VF M
  | [], y => y
  | i :: l, y => negPt l (Bounded.unaryPt (xI i) (dI n) (-1 : VF M) 0 y)

theorem negPt_append (l : List (Fin n)) (hl : l.Nodup) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    negPt l (Fin.append d x) = Fin.append d (fun i => if i ∈ l then -x i else x i) := by
  induction l generalizing x with
  | nil => simp [negPt]
  | cons i l ih =>
    have hi : i ∉ l := (List.nodup_cons.mp hl).1
    show negPt l (Bounded.unaryPt (xI i) (dI n) (-1 : VF M) 0 (Fin.append d x)) = _
    rw [unaryPt_neg, ih (List.nodup_cons.mp hl).2]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj, Function.update_of_ne hj]

variable (S : Setting M)

/-- The composite of the reflections of the coordinates of a list. -/
def negL : List (Fin n) → S.Fun (1 + n) → S.Fun (1 + n)
  | [], F => F
  | i :: l, F => Setting.Fun.unary S (xI i) (dI n) (dI_ne_xI i) (-1) 0 (neg_ne_zero.mpr one_ne_zero)
      S.neg_one_mem_base S.zero_mem_base (negL l F)

/-- **The reflection** `F(d, x) ↦ F(d, -x)`. -/
def negX (F : S.Fun (1 + n)) : S.Fun (1 + n) := negL S (List.finRange n) F

variable {S}

theorem negPt_params (l : List (Fin n)) (y : Fin (1 + n) → VF M) :
    ∀ c ∈ Bounded.adjoinPt (S.C.base : Set M) (negPt l y),
      (Bounded.adjoinPt (S.C.base : Set M) y).Definable₁ LRV {c} := by
  have key : ∀ (l : List (Fin n)) (y : Fin (1 + n) → VF M) {Y : Set M}, (S.C.base : Set M) ⊆ cl Y →
      (∀ i, (y i).val ∈ cl Y) → ∀ i, (negPt l y i).val ∈ cl Y := by
    intro l
    induction l with
    | nil => intro y Y _ hy; exact hy
    | cons i l ih =>
      intro y Y hB hy
      exact ih _ hB (unaryPt_cl (-1) 0 S S.neg_one_mem_base S.zero_mem_base hB _ _ y hy)
  exact adjoinPt_definable (Bounded.subset_adjoinPt _ y) _
    (key l y (fun c hc => subset_cl _ (Or.inl hc)) (fun i => subset_cl _ (coord_mem_adjoinPt y i)))

theorem negL_value (l : List (Fin n)) (F : S.Fun (1 + n)) (y : Fin (1 + n) → VF M) :
    Agr S.hc (Setting.Fun.value S (negL S l F) y) (Setting.Fun.value S F (negPt l y)) := by
  induction l generalizing y with
  | nil => exact Agr.refl _
  | cons i l ih =>
    have h : Agr S.hc (Setting.Fun.value S (negL S (i :: l) F) y)
        (Setting.Fun.value S (negL S l F) (Bounded.unaryPt (xI i) (dI n) (-1 : VF M) 0 y)) :=
      Setting.Fun.unary_value (S := S) (xI i) (dI n) (dI_ne_xI i) (-1) 0 (neg_ne_zero.mpr one_ne_zero)
        S.neg_one_mem_base S.zero_mem_base (negL S l F) y
    refine h.trans (ih _) (fun c hc => ?_)
    refine adjoinPt_definable (fun c hc => Or.inl (Or.inl hc)) _ ?_ c hc
    exact unaryPt_cl (-1) 0 S S.neg_one_mem_base S.zero_mem_base (fun c hc => subset_cl _ (Or.inl (Or.inl hc))) _ _ y
      (fun i => subset_cl _ (Or.inl (coord_mem_adjoinPt y i)))

/-- **The value of the reflection**: `negX F (d, x) = F(d, -x)`. -/
theorem negX_value (F : S.Fun (1 + n)) (d : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (negX S F) (Fin.append d x)) (Setting.Fun.value S F (Fin.append d (-x))) := by
  have h := negL_value (List.finRange n) F (Fin.append d x)
  have hx : (fun i => if i ∈ List.finRange n then -x i else x i) = -x := by funext i; simp
  rw [negPt_append _ (List.nodup_finRange n), hx] at h
  exact h

theorem negX_params (d : Fin 1 → VF M) (x : Fin n → VF M) :
    ∀ c ∈ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (-x)),
      (Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x)).Definable₁ LRV {c} := by
  have h := negPt_params (S := S) (List.finRange n) (Fin.append d x)
  have hx : (fun i => if i ∈ List.finRange n then -x i else x i) = -x := by funext i; simp
  rw [negPt_append _ (List.nodup_finRange n), hx] at h
  exact h

theorem negX_add (F F' : S.Fun (1 + n)) : negX S (F + F') = negX S F + negX S F' :=
  transform_add _ (negPt (List.finRange n)) (negPt_params _) (negL_value _) F F'

theorem negX_smul (r : KR S) (F : S.Fun (1 + n)) : negX S (r • F) = r • negX S F :=
  transform_smul _ (negPt (List.finRange n)) (negPt_params _) (negL_value _) r F

theorem firstInv_negX {W : Set (VF M)} {F : S.Fun (1 + n)} (hF : FirstInv S W F) : FirstInv S W (negX S F) := by
  intro d d' x h
  exact ((negX_value F d x).trans (hF d d' (-x) h) (fun c hc => (negX_params d x c hc).mono Set.subset_union_left)).trans
    (negX_value F d' x).symm (fun c hc => (negX_params d' x c hc).mono Set.subset_union_right)

/-- The reflection on representatives. -/
def negIRep (S : Setting M) (n : ℕ) : IRep S n →ₗ[KR S] IRep S n where
  toFun F := ⟨negX S F.1, firstInv_negX F.2⟩
  map_add' F F' := Subtype.ext (negX_add F.1 F'.1)
  map_smul' r F := Subtype.ext (negX_smul r F.1)

/-- **The reflection** `f ↦ f(-·)` on `ifn(VFⁿ)`. -/
def reflIFn (S : Setting M) (n : ℕ) : IFn S n →ₗ[KR S] IFn S n :=
  (irepO S n).mapQ (irepO S n) (negIRep S n)
    (fun F hF => show FirstInv S ooSet (negX S F.1) from firstInv_negX (W := ooSet) hF)

theorem reflIFn_mk (F : IRep S n) : reflIFn S n (Submodule.Quotient.mk F) =
    Submodule.Quotient.mk (negIRep S n F) := rfl

end Neg

/-! ### Base change commutes with partial integrals -/

section BcPint

variable {S T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {k m : ℕ}

include hST in
theorem ext0_le_of_le (a : Fin k → VF M) : ((ext0 S a).C.base : Set M) ⊆ ((ext0 T a).C.base : Set M) :=
  reduce_extendVF_le S (ext0 T a) a (hST.trans (base_subset_ext0 T a)) (coord_mem_ext0 (S := T) a)

include hST in
/-- **Base change commutes with partial integrals.** -/
theorem funBc_pint (W : S.Fun (k + m)) :
    funBc S T hST (Setting.Fun.pint S (n := k) (m := m) W) = Setting.Fun.pint T (n := k) (m := m) (funBc S T hST W) := by
  refine Setting.Fun.ext fun a => Agr.eq ?_
  rw [funBc_value]
  have h12 := ext0_le_of_le hST a
  have eL := pint_agr_slice (S := S) (n := k) (m := m) W a
  have eR := pint_agr_slice (S := T) (n := k) (m := m) (funBc S T hST W) a
  have hint : Agr S.hc (Setting.Fun.integral (ext0 S a) (Setting.Fun.slice S.reduce a W))
      (Setting.Fun.integral (ext0 T a) (Setting.Fun.slice T.reduce a (funBc S T hST W))) := by
    refine integral_agr_of_le h12 _ _ (fun y => ?_)
    have e1 := slice_agr (S := S) (n := k) (m := m) W a y
    have e2 := slice_agr (S := T) (n := k) (m := m) (funBc S T hST W) a y
    rw [funBc_value] at e2
    refine (e1.trans ((Agr.bc _ _).symm) (fun c hc => Bounded.definable₁_of_mem (Or.inl ?_))).trans e2.symm
      (fun c hc => Bounded.definable₁_of_mem (Or.inr ?_))
    · rcases hc with hc | ⟨i, rfl⟩
      · exact Or.inl (base_subset_ext0 S a hc)
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · exact Or.inl (adjoinPt_subset_ext0 S a (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩))
        · exact Or.inr ⟨j, by simp [vfValues, Fin.append_right]⟩
    · rcases hc with hc | ⟨i, rfl⟩
      · exact Or.inl (base_subset_ext0 T a hc)
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · exact Or.inl (adjoinPt_subset_ext0 T a (Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩))
        · exact Or.inr ⟨j, by simp [vfValues, Fin.append_right]⟩
  refine ((Agr.bc _ _).trans eL (fun c hc => Bounded.definable₁_of_mem (Or.inl (adjoinPt_mono hST a hc)))).trans
    (hint.trans eR.symm (fun c hc => ?_)) (fun c hc => (ext0_definable S a c hc).mono (fun c' hc' => ?_))
  · exact (ext0_definable T a c hc).mono Set.subset_union_right
  · rcases hc' with hc' | ⟨i, rfl⟩
    · exact Or.inl (Or.inl (hST hc'))
    · exact Or.inl (Or.inr ⟨i, rfl⟩)

end BcPint

/-! ### The twist of a leading block -/

section TwistBlk

variable {n m : ℕ}

/-- The index of `d` in `((d, x), y)`. -/
abbrev dB (n m : ℕ) : Fin ((1 + n) + m) := Fin.castAdd m (dI n)
/-- The index of `xᵢ` in `((d, x), y)`. -/
abbrev xB (m : ℕ) (i : Fin n) : Fin ((1 + n) + m) := Fin.castAdd m (xI i)

theorem xB_ne_dB (i : Fin n) : xB m i ≠ dB n m := fun h => xI_ne_dI i (Fin.castAdd_injective _ _ h)

theorem unaryPt_twB (c : VF M) (i : Fin n) (d : Fin 1 → VF M) (x : Fin n → VF M) (y : Fin m → VF M) :
    Bounded.unaryPt (dB n m) (xB m i) (1 : VF M) c (Fin.append (Fin.append d x) y) =
      Fin.append (Fin.append (cst (d 0 - c * x i)) x) y := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · have h := congrFun (unaryPt_tw (M := M) c i d x) l
    by_cases hl : l = dI n
    · subst hl
      simp only [Bounded.unaryPt, Function.update_self, Fin.append_left] at h ⊢
      simpa using h
    · have hne : (Fin.castAdd m l : Fin ((1 + n) + m)) ≠ dB n m := fun h' => hl (Fin.castAdd_injective _ _ h')
      simp only [Bounded.unaryPt] at h ⊢
      rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left]
      rw [Function.update_of_ne hl] at h
      exact h
  · have hne : (Fin.natAdd (1 + n) l : Fin ((1 + n) + m)) ≠ dB n m := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
    simp only [Bounded.unaryPt]
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

/-- The point map of `twistBlkL`. -/
def twBPt (b : Fin n → VF M) : List (Fin n) → (Fin ((1 + n) + m) → VF M) → Fin ((1 + n) + m) → VF M
  | [], y => y
  | i :: l, y => twBPt b l (Bounded.unaryPt (dB n m) (xB m i) (1 : VF M) (b i) y)

theorem twBPt_append (b : Fin n → VF M) (l : List (Fin n)) (d : Fin 1 → VF M) (x : Fin n → VF M)
    (y : Fin m → VF M) :
    twBPt b l (Fin.append (Fin.append d x) y) =
      Fin.append (Fin.append (cst (d 0 - (l.map fun i => b i * x i).sum)) x) y := by
  induction l generalizing d with
  | nil =>
    show Fin.append (Fin.append d x) y = _
    congr 2
    funext j; rw [Subsingleton.elim j 0]; simp
  | cons i l ih =>
    show twBPt b l (Bounded.unaryPt (dB n m) (xB m i) (1 : VF M) (b i) (Fin.append (Fin.append d x) y)) = _
    rw [unaryPt_twB, ih]
    congr 2
    funext j
    simp only [cst, List.map_cons, List.sum_cons]
    ring

variable (T : Setting M) (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M))

/-- The shears `d ↦ d - bᵢ xᵢ` on `((d, x), y)`. -/
def twistBlkL : List (Fin n) → T.Fun ((1 + n) + m) → T.Fun ((1 + n) + m)
  | [], W => W
  | i :: l, W => Setting.Fun.unary T (dB n m) (xB m i) (xB_ne_dB i) 1 (b i) one_ne_zero T.one_mem_base (hb i)
      (twistBlkL l W)

/-- **The twist of the leading block**: `W(d, x, y) ↦ W(d - Σ bᵢxᵢ, x, y)`. -/
def twistBlk (W : T.Fun ((1 + n) + m)) : T.Fun ((1 + n) + m) := twistBlkL T b hb (List.finRange n) W

variable {T}

include hb in
theorem twistBlkL_value (l : List (Fin n)) (W : T.Fun ((1 + n) + m)) (y : Fin ((1 + n) + m) → VF M) :
    Agr T.hc (Setting.Fun.value T (twistBlkL T b hb l W) y) (Setting.Fun.value T W (twBPt b l y)) := by
  induction l generalizing y with
  | nil => exact Agr.refl _
  | cons i l ih =>
    have h : Agr T.hc (Setting.Fun.value T (twistBlkL T b hb (i :: l) W) y)
        (Setting.Fun.value T (twistBlkL T b hb l W) (Bounded.unaryPt (dB n m) (xB m i) (1 : VF M) (b i) y)) :=
      Setting.Fun.unary_value (S := T) (dB n m) (xB m i) (xB_ne_dB i) 1 (b i) one_ne_zero T.one_mem_base (hb i)
        (twistBlkL T b hb l W) y
    refine h.trans (ih _) (fun c hc => ?_)
    refine adjoinPt_definable (fun c hc => Or.inl (Or.inl hc)) _ ?_ c hc
    exact unaryPt_cl 1 (b i) T T.one_mem_base (hb i) (fun c hc => subset_cl _ (Or.inl (Or.inl hc))) _ _ y
      (fun i => subset_cl _ (Or.inl (coord_mem_adjoinPt y i)))

theorem twistBlk_value (W : T.Fun ((1 + n) + m)) (d : Fin 1 → VF M) (x : Fin n → VF M) (y : Fin m → VF M) :
    Agr T.hc (Setting.Fun.value T (twistBlk T b hb W) (Fin.append (Fin.append d x) y))
      (Setting.Fun.value T W (Fin.append (Fin.append (cst (d 0 - ∑ i, b i * x i)) x) y)) := by
  have h := twistBlkL_value b hb (List.finRange n) W (Fin.append (Fin.append d x) y)
  rwa [twBPt_append, sum_finRange_eq] at h

include hb in
/-- **The partial integral over `y` of the twisted function is the twist of the partial integral.** -/
theorem pint_twistBlk (W : T.Fun ((1 + n) + m)) :
    Setting.Fun.pint T (n := 1 + n) (m := m) (twistBlk T b hb W) =
      twist T b hb (Setting.Fun.pint T (n := 1 + n) (m := m) W) := by
  refine Setting.Fun.ext fun p => Agr.eq ?_
  obtain ⟨d, x, rfl⟩ := exists_append p
  set q : Fin (1 + n) → VF M := Fin.append (cst (d 0 - ∑ i, b i * x i)) x with hq
  have e0 := twist_value b hb (Setting.Fun.pint T (n := 1 + n) (m := m) W) d x
  have eL := pint_agr_slice (S := T) (n := 1 + n) (m := m) (twistBlk T b hb W) (Fin.append d x)
  have eR := pint_agr_slice (S := T) (n := 1 + n) (m := m) W q
  have hqT : ∀ i, (q i).val ∈ ((ext0 T (Fin.append d x)).C.base : Set M) := by
    have hdx := coord_mem_ext0 (S := T) (Fin.append d x)
    have hd : ∀ j, (d j).val ∈ ((ext0 T (Fin.append d x)).C.base : Set M) := fun j => by
      simpa only [Fin.append_left] using hdx (Fin.castAdd n j)
    have hx : ∀ j, (x j).val ∈ ((ext0 T (Fin.append d x)).C.base : Set M) := fun j => by
      simpa only [Fin.append_right] using hdx (Fin.natAdd 1 j)
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [hq, Fin.append_left, cst]
      exact base_closed (vf_sub_mem_closure' (mem_closure_of_mem (hd 0))
        (vf_sum_mem_closure Finset.univ (fun i => b i * x i) (mem_closure_of_mem (base_subset_ext0 T _ T.zero_mem_base))
          (fun i _ => Bounded.vf_mul_mem_closure (mem_closure_of_mem (base_subset_ext0 T _ (hb i)))
            (mem_closure_of_mem (hx i)))))
    · simp only [hq, Fin.append_right]; exact hx j
  have h12 : ((ext0 T q).C.base : Set M) ⊆ ((ext0 T (Fin.append d x)).C.base : Set M) :=
    reduce_extendVF_le T _ q (base_subset_ext0 T _) hqT
  have hint : Agr T.hc (Setting.Fun.integral (ext0 T q) (Setting.Fun.slice T.reduce q W))
      (Setting.Fun.integral (ext0 T (Fin.append d x)) (Setting.Fun.slice T.reduce (Fin.append d x)
        (twistBlk T b hb W))) := by
    refine integral_agr_of_le h12 _ _ (fun y => ?_)
    have e1 := slice_agr (S := T) (n := 1 + n) (m := m) W q y
    have e2 := slice_agr (S := T) (n := 1 + n) (m := m) (twistBlk T b hb W) (Fin.append d x) y
    have e3 := twistBlk_value b hb W d x y
    set Y := Bounded.adjoinPt ((ext0 T (Fin.append d x)).C.base : Set M) y with hY
    have hBY : ((ext0 T (Fin.append d x)).C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (T.C.base : Set M) ⊆ cl Y := (base_subset_ext0 T _).trans hBY
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt y i)
    have hdx : ∀ i, ((Fin.append d x) i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 (S := T) _ i)
    have hq' : ∀ i, (q i).val ∈ cl Y := fun i => hBY (hqT i)
    have hA1 : Bounded.adjoinPt ((ext0 T q).C.base : Set M) y ⊆ cl Y := fun c hc => subset_cl Y (adjoinPt_mono h12 y hc)
    have hA2 : Bounded.adjoinPt ((ext0 T (Fin.append d x)).C.base : Set M) y ⊆ cl Y := subset_cl Y
    have hA3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append q y) ⊆ cl Y := adjoinPt_sub_cl hS0 _ (append_closure hq' hy)
    have hA4 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append (Fin.append d x) y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdx hy)
    refine agr_via Y hA1 hA2 (fun c hc => Or.inr hc) ?_
    rw [e1.bc_eq hA1 hA3, e2.bc_eq hA2 hA4, e3.bc_eq hA4 hA3]
  refine ((e0.trans eR (fun c hc => (twist_params b hb d x c hc).mono Set.subset_union_left)).trans
    (hint.trans eL.symm (fun c hc => (ext0_definable T _ c hc).mono Set.subset_union_right))
    (fun c hc => (ext0_definable T _ c (h12 hc)).mono Set.subset_union_left)).symm

end TwistBlk

end FourierSection4.Bdd
