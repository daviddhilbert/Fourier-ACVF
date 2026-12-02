import FourierSection5.BoundedPBall

/-!
# Section 5 over `KRC^⋄`: the tensor product of integrable functions

For `F ∈ fn^b(VF^{1+n₁})` and `G ∈ fn^b(VF^{1+n₂})` (first coordinate the `𝔐`-coordinate `d`),
`F ⊗ G (d, x, y) = ∫ F(d - u, x) G(u, y) du`, built as Section 4's product (`mulFun`) with the two
blocks of coordinates kept apart: the product object, a pullback along `cT`, a unary shear `d ↦ d - u`
and a partial integral over `u`. Its slice at `(x, y)` is the product in `fn^b(Ω)` of the slices
(`lastSlice_tensorFun`), so it passes to `ifn`: `tensorIFn`, with `(f ⊗ g)(x, y) = f(x) g(y)`
(`valueKCC_tensorIFn`, `valAt_tensorIFn`) and base change (`ifnBc_tensorIFn`).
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
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section TIndices

variable {n₁ n₂ : ℕ}

/-- `((d, x), (u, y)) ↦ ((d, x, y), u)`. -/
def cT (n₁ n₂ : ℕ) : Fin ((1 + n₁) + (1 + n₂)) → Fin ((1 + (n₁ + n₂)) + 1) :=
  Fin.addCases
    (Fin.addCases (fun _ => Fin.castAdd 1 (Fin.castAdd (n₁ + n₂) 0))
      (fun i => Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd n₂ i))))
    (Fin.addCases (fun _ => Fin.natAdd (1 + (n₁ + n₂)) 0)
      (fun j => Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd n₁ j))))

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem comp_cT {α : Type*} (d u : Fin 1 → α) (x : Fin n₁ → α) (y : Fin n₂ → α) :
    Fin.append (Fin.append d (Fin.append x y)) u ∘ cT n₁ n₂ = Fin.append (Fin.append d x) (Fin.append u y) := by
  funext q
  refine Fin.addCases (fun p => ?_) (fun p => ?_) q
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) p
    · rw [Subsingleton.elim j 0]
      simp only [cT, Function.comp_apply, Fin.addCases_left, Fin.append_left]
    · simp only [cT, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) p
    · rw [Subsingleton.elim j 0]
      simp only [cT, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
    · simp only [cT, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]

theorem cT_surjective : Function.Surjective (cT n₁ n₂) := by
  intro q
  refine Fin.addCases (fun p => ?_) (fun u => ?_) q
  · refine Fin.addCases (fun j => ?_) (fun k => ?_) p
    · exact ⟨Fin.castAdd (1 + n₂) (Fin.castAdd n₁ 0), by rw [Subsingleton.elim j 0]; simp only [cT, Fin.addCases_left]⟩
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · exact ⟨Fin.castAdd (1 + n₂) (Fin.natAdd 1 i), by simp only [cT, Fin.addCases_left, Fin.addCases_right]⟩
      · exact ⟨Fin.natAdd (1 + n₁) (Fin.natAdd 1 j), by simp only [cT, Fin.addCases_right]⟩
  · exact ⟨Fin.natAdd (1 + n₁) (Fin.castAdd n₂ 0), by
      rw [Subsingleton.elim u 0]; simp only [cT, Fin.addCases_left, Fin.addCases_right]⟩

/-- The index of `d` in `((d, x, y), u)`. -/
abbrev dT (n₁ n₂ : ℕ) : Fin ((1 + (n₁ + n₂)) + 1) := Fin.castAdd 1 (Fin.castAdd (n₁ + n₂) 0)
/-- The index of `u` in `((d, x, y), u)`. -/
abbrev uT (n₁ n₂ : ℕ) : Fin ((1 + (n₁ + n₂)) + 1) := Fin.natAdd (1 + (n₁ + n₂)) 0

theorem uT_ne_dT : uT n₁ n₂ ≠ dT n₁ n₂ := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
  omega

theorem unaryPt_dT (d u : Fin 1 → VF M) (z : Fin (n₁ + n₂) → VF M) :
    Bounded.unaryPt (dT n₁ n₂) (uT n₁ n₂) (1 : VF M) 1 (Fin.append (Fin.append d z) u) =
      Fin.append (Fin.append (d - u) z) u := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · rw [Subsingleton.elim j 0]
      simp only [Bounded.unaryPt, Function.update_self, Fin.append_left, Fin.append_right]
      simp
    · have hne : (Fin.castAdd 1 (Fin.natAdd 1 j) : Fin ((1 + (n₁ + n₂)) + 1)) ≠ dT n₁ n₂ := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
        omega
      simp only [Bounded.unaryPt]
      rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right]
  · have hne : (Fin.natAdd (1 + (n₁ + n₂)) l : Fin ((1 + (n₁ + n₂)) + 1)) ≠ dT n₁ n₂ := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this
      omega
    simp only [Bounded.unaryPt]
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

end TIndices

section Tensor

variable (S : Setting M) {n₁ n₂ : ℕ}

/-- `((d, x, y), u) ↦ F(d, x) G(u, y)`. -/
def tensorPre (F : S.Fun (1 + n₁)) (G' : S.Fun (1 + n₂)) : S.Fun ((1 + (n₁ + n₂)) + 1) :=
  pullFun (cT n₁ n₂) cT_surjective S (prodFun S F G')

/-- `((d, x, y), u) ↦ F(d - u, x) G(u, y)`. -/
def tensorInt (F : S.Fun (1 + n₁)) (G' : S.Fun (1 + n₂)) : S.Fun ((1 + (n₁ + n₂)) + 1) :=
  Setting.Fun.unary S (dT n₁ n₂) (uT n₁ n₂) uT_ne_dT 1 1 one_ne_zero S.one_mem_base S.one_mem_base (tensorPre S F G')

/-- **The tensor product of two functions with values in `fn^b(Ω)`**:
`(F ⊗ G)(d, x, y) = 𝐪 ∫ F(d - u, x) G(u, y) du`. -/
def tensorFun (F : S.Fun (1 + n₁)) (G' : S.Fun (1 + n₂)) : S.Fun (1 + (n₁ + n₂)) :=
  qS S • Setting.Fun.pint S (n := 1 + (n₁ + n₂)) (m := 1) (tensorInt S F G')

variable {S}

theorem tensorInt_value (F : S.Fun (1 + n₁)) (G' : S.Fun (1 + n₂)) (d u : Fin 1 → VF M) (x : Fin n₁ → VF M)
    (y : Fin n₂ → VF M) :
    Agr S.hc (Setting.Fun.value S (tensorInt S F G') (Fin.append (Fin.append d (Fin.append x y)) u))
      (Bounded.baseChangeKRC S.hc G (adjoinPt_append_left (Fin.append (d - u) x) (Fin.append u y))
          (Setting.Fun.value S F (Fin.append (d - u) x)) *
        Bounded.baseChangeKRC S.hc G (adjoinPt_append_right (Fin.append (d - u) x) (Fin.append u y))
          (Setting.Fun.value S G' (Fin.append u y))) := by
  have e1 : Agr S.hc (Setting.Fun.value S (tensorInt S F G') (Fin.append (Fin.append d (Fin.append x y)) u))
      (Setting.Fun.value S (tensorPre S F G') (Bounded.unaryPt (dT n₁ n₂) (uT n₁ n₂) (1 : VF M) 1
        (Fin.append (Fin.append d (Fin.append x y)) u))) :=
    Setting.Fun.unary_value (S := S) (dT n₁ n₂) (uT n₁ n₂) uT_ne_dT 1 1 one_ne_zero S.one_mem_base S.one_mem_base
      (tensorPre S F G') (Fin.append (Fin.append d (Fin.append x y)) u)
  rw [unaryPt_dT] at e1
  have e2 := pullFun_value (cT n₁ n₂) cT_surjective (prodFun S F G') (Fin.append (Fin.append (d - u) (Fin.append x y)) u)
  rw [comp_cT, prodFun_value] at e2
  set q : Fin ((1 + (n₁ + n₂)) + 1) → VF M := Fin.append (Fin.append d (Fin.append x y)) u with hq
  have hall : ∀ i, (q i).val ∈ cl (Bounded.adjoinPt (S.C.base : Set M) q) :=
    fun i => subset_cl _ (coord_mem_adjoinPt q i)
  have hd : ∀ i, (d i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_left] using hall (Fin.castAdd 1 (Fin.castAdd (n₁ + n₂) i))
  have hu : ∀ i, (u i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_right] using hall (Fin.natAdd (1 + (n₁ + n₂)) i)
  have hx : ∀ i, (x i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_left, Fin.append_right] using hall (Fin.castAdd 1 (Fin.natAdd 1 (Fin.castAdd n₂ i)))
  have hy : ∀ i, (y i).val ∈ cl _ := fun i => by
    simpa only [hq, Fin.append_left, Fin.append_right] using hall (Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd n₁ i)))
  exact e1.trans e2 (fun c hc => (adjoinPt_definable (Bounded.subset_adjoinPt _ q) _
    (append_closure (append_closure (sub_mem_cl hd hu) (append_closure hx hy)) hu) c hc).mono Set.subset_union_left)

theorem ext0_left_le (x : Fin n₁ → VF M) (y : Fin n₂ → VF M) :
    ((ext0 S x).C.base : Set M) ⊆ ((ext0 S (Fin.append x y)).C.base : Set M) :=
  reduce_extendVF_le S _ x (base_subset_ext0 S _) (fun i => by
    simpa only [Fin.append_left] using coord_mem_ext0 (S := S) (Fin.append x y) (Fin.castAdd n₂ i))

theorem ext0_right_le (x : Fin n₁ → VF M) (y : Fin n₂ → VF M) :
    ((ext0 S y).C.base : Set M) ⊆ ((ext0 S (Fin.append x y)).C.base : Set M) :=
  reduce_extendVF_le S _ y (base_subset_ext0 S _) (fun i => by
    simpa only [Fin.append_right] using coord_mem_ext0 (S := S) (Fin.append x y) (Fin.natAdd n₁ i))

/-- **The slice of `F ⊗ G` at `(x, y)` is the product of the slices** in `fn^b(Ω)`. -/
theorem lastSlice_tensorFun (F : S.Fun (1 + n₁)) (G' : S.Fun (1 + n₂)) (x : Fin n₁ → VF M) (y : Fin n₂ → VF M) :
    lastSlice S (tensorFun S F G') (Fin.append x y) =
      starFun (ext0 S (Fin.append x y)) (funBc (ext0 S y) _ (ext0_right_le x y) (lastSlice S G' y))
        (funBc (ext0 S x) _ (ext0_left_le x y) (lastSlice S F x)) := by
  set T' := ext0 S (Fin.append x y) with hT'
  set Fx := funBc (ext0 S x) T' (ext0_left_le x y) (lastSlice S F x) with hFx
  set Gy := funBc (ext0 S y) T' (ext0_right_le x y) (lastSlice S G' y) with hGy
  have hH : lastSlice S (Setting.Fun.pint S (n := 1 + (n₁ + n₂)) (m := 1) (tensorInt S F G')) (Fin.append x y) =
      leb (shearFun T' (prodFun T' Fx Gy)) := by
    refine lastSlice_pint_of_agr _ (Fin.append x y) _ (fun d u => ?_)
    have e1 := tensorInt_value F G' d u x y
    have e2 := convIntegrand_value (S := T') Gy Fx d u
    rw [hFx, hGy, funBc_value, funBc_value] at e2
    have e3 := lastSlice_value F x (d - u)
    have e4 := lastSlice_value G' y u
    set Y := Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d u) with hY
    have hBY : (T'.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => by
      have := subset_cl Y (coord_mem_adjoinPt (S := (T'.C.base : Set M)) (Fin.append d u) (Fin.castAdd 1 i))
      rwa [Fin.append_left] at this
    have hu : ∀ i, (u i).val ∈ cl Y := fun i => by
      have := subset_cl Y (coord_mem_adjoinPt (S := (T'.C.base : Set M)) (Fin.append d u) (Fin.natAdd 1 i))
      rwa [Fin.append_right] at this
    have hxy : ∀ i, ((Fin.append x y) i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 (S := S) _ i)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hxy (Fin.castAdd n₂ i)
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using hxy (Fin.natAdd n₁ i)
    have hdu : ∀ i, ((d - u) i).val ∈ cl Y := fun i => vf_sub_mem_closure' (hd i) (hu i)
    have hX0 : ((ext0 S x).C.base : Set M) ⊆ cl Y := (ext0_left_le x y).trans hBY
    have hY0 : ((ext0 S y).C.base : Set M) ⊆ cl Y := (ext0_right_le x y).trans hBY
    have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d (Fin.append x y)) u) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hxy) hu)
    have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append (d - u) x) (Fin.append u y)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdu hx) (append_closure hu hy))
    have hP3 : Bounded.adjoinPt (T'.C.base : Set M) (FourierSection3.Bdd.pt2 d u) ⊆ cl Y := subset_cl Y
    have hP4 : Bounded.adjoinPt (T'.C.base : Set M) (FourierSection3.Bdd.pt2 (d - u) u) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (append_closure hdu hu)
    have hP5 : Bounded.adjoinPt ((ext0 S x).C.base : Set M) (d - u) ⊆ cl Y := adjoinPt_sub_cl hX0 _ hdu
    have hP6 : Bounded.adjoinPt ((ext0 S y).C.base : Set M) u ⊆ cl Y := adjoinPt_sub_cl hY0 _ hu
    have hP7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - u) x) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdu hx)
    have hP8 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append u y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hu hy)
    refine agr_via Y hP1 hP3 (fun c hc => Or.inr hc) ?_
    rw [e1.bc_eq hP1 hP2, e2.bc_eq hP3 hP4]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e3.bc_eq hP5 hP7, e4.bc_eq hP6 hP8]
  rw [tensorFun, lastSlice_smul, hH, baseChangeKRC_qD S.hc (base_subset_ext0 S _)]
  rfl

theorem append_split {α : Type*} (z : Fin (n₁ + n₂) → α) :
    Fin.append (fun i => z (Fin.castAdd n₂ i)) (fun i => z (Fin.natAdd n₁ i)) = z := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [Fin.append_left]
  · rw [Fin.append_right]

theorem firstInv_tensorFun {W : Set (VF M)} (F : S.Fun (1 + n₁)) {G' : S.Fun (1 + n₂)} (hG : FirstInv S W G') :
    FirstInv S W (tensorFun S F G') := by
  refine (firstInv_iff_lastSlice W _).mpr (fun z => ?_)
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  have h1 : Inv (ext0 S y) W (lastSlice S G' y) := (firstInv_iff_lastSlice W G').mp hG y
  have h2 : Inv (ext0 S (Fin.append x y)) W (funBc (ext0 S y) _ (ext0_right_le x y) (lastSlice S G' y)) :=
    funBc_inv (ext0_right_le x y) h1
  have h3 := starFun_inv (funBc (ext0 S x) _ (ext0_left_le x y) (lastSlice S F x)) _ h2
  rw [lastSlice_tensorFun, starFun_comm]
  exact h3

/-- The tensor product of representatives. -/
def tensorIRep (F : IRep S n₁) (G' : IRep S n₂) : IRep S (n₁ + n₂) :=
  ⟨tensorFun S F.1 G'.1, firstInv_tensorFun F.1 G'.2⟩

theorem kccAt_tensorIRep (F : IRep S n₁) (G' : IRep S n₂) (x : Fin n₁ → VF M) (y : Fin n₂ → VF M) :
    kccAt (tensorIRep F G') (Fin.append x y) =
      kccBc (ext0_left_le x y) (kccAt F x) * kccBc (ext0_right_le x y) (kccAt G' y) := by
  unfold kccAt
  rw [kccBc_mk, kccBc_mk, ← RingHom.map_mul]
  congr 1
  refine Subtype.ext ?_
  show lastSlice S (tensorFun S F.1 G'.1) (Fin.append x y) = starFun (ext0 S (Fin.append x y))
    (funBc (ext0 S x) _ (ext0_left_le x y) (lastSlice S F.1 x)) (funBc (ext0 S y) _ (ext0_right_le x y) (lastSlice S G'.1 y))
  rw [lastSlice_tensorFun, starFun_comm]

variable (S n₁ n₂) in
/-- **The tensor product** `ifn(VF^{n₁}) × ifn(VF^{n₂}) → ifn(VF^{n₁ + n₂})`, `(f ⊗ g)(x, y) = f(x) g(y)`. -/
def tensorIFn (f : IFn S n₁) (g : IFn S n₂) : IFn S (n₁ + n₂) :=
  Quotient.liftOn₂' f g (fun F G' => Submodule.Quotient.mk (tensorIRep F G'))
    (fun F₁ G₁ F₂ G₂ hF hG => irep_class_eq _ _ (fun z => by
      obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
      rw [kccAt_tensorIRep, kccAt_tensorIRep, kccAt_of_mem F₁ F₂ ((Submodule.quotientRel_def _).mp hF) x,
        kccAt_of_mem G₁ G₂ ((Submodule.quotientRel_def _).mp hG) y]))

theorem tensorIFn_mk (F : IRep S n₁) (G' : IRep S n₂) :
    tensorIFn S n₁ n₂ (Submodule.Quotient.mk F) (Submodule.Quotient.mk G') = Submodule.Quotient.mk (tensorIRep F G') :=
  rfl

/-- **`(f ⊗ g)(x, y) = f(x) g(y)`** in `KCC^⋄(S⁰⟨x, y⟩)`. -/
theorem valueKCC_tensorIFn (f : IFn S n₁) (g : IFn S n₂) (x : Fin n₁ → VF M) (y : Fin n₂ → VF M) :
    valueKCC (tensorIFn S n₁ n₂ f g) (Fin.append x y) =
      kccBc (ext0_left_le x y) (valueKCC f x) * kccBc (ext0_right_le x y) (valueKCC g y) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  induction g using Submodule.Quotient.induction_on with | _ G' => ?_
  exact kccAt_tensorIRep F G' x y

theorem append_mem_base {T : Setting M} {x : Fin n₁ → VF M} {y : Fin n₂ → VF M}
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)) :
    ∀ k, (Fin.append x y k).val ∈ (T.C.base : Set M) := fun k =>
  Fin.addCases (fun i => by rw [Fin.append_left]; exact hx i) (fun i => by rw [Fin.append_right]; exact hy i) k

/-- **`(f ⊗ g)(x, y) = f(x) g(y)`** at points of the base, in `KCC^⋄(T)`. -/
theorem valAt_tensorIFn {T : Setting M} (f : IFn T n₁) (g : IFn T n₂) (x : Fin n₁ → VF M) (y : Fin n₂ → VF M)
    (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)) (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)) :
    valAt (tensorIFn T n₁ n₂ f g) (Fin.append x y) (append_mem_base hx hy) = valAt f x hx * valAt g y hy := by
  rw [valAt, valueKCC_tensorIFn, map_mul, kccBc_comp, kccBc_comp]
  rfl

theorem ifnBc_tensorIFn {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn S n₁) (g : IFn S n₂) :
    ifnBc hST (tensorIFn S n₁ n₂ f g) = tensorIFn T n₁ n₂ (ifnBc hST f) (ifnBc hST g) := by
  refine ifn_ext fun z => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = z := ⟨_, _, append_split z⟩
  rw [valueKCC_ifnBc, valueKCC_tensorIFn, valueKCC_tensorIFn, valueKCC_ifnBc, valueKCC_ifnBc, map_mul,
    kccBc_comp, kccBc_comp, kccBc_comp, kccBc_comp]

end Tensor

end FourierSection5.Bdd
