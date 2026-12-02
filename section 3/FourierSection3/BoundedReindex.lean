import FourierSection3.BoundedRadius

/-!
# Section 3 over `KRC^⋄`: reindexing, slices at the last block, nested settings

* `reindexFun e f`: for a bijection `e : Fin n ≃ Fin m`, the function `q ↦ f(q ∘ e)` on `VFᵐ`
  (`reindexFun_value`), with the same integral (`reindexFun_integral`). It covers coordinate
  permutations and degree casts.
* `lastSlice F x`: for `F` on `VF¹⁺ⁿ`, the function `d ↦ F(d, x)` on `VF` over the base of `S⁰⟨x⟩`
  (`lastSlice_value`); `lastSlice_ext`: functions with equal last slices are equal.
* `reduce_extendVF_le`: the base of `T⁰⟨d⟩` lies in the base of any setting containing the base of
  `T` and the coordinates of `d`.
* `integral_agr_of_le`: functions over two settings with nested bases and agreeing values have
  agreeing integrals.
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

/-! ### Reindexing -/

/-- A bijection of the first block, lifted to `n + k` coordinates. -/
def liftEquiv {n m : ℕ} (e : Fin n ≃ Fin m) (k : ℕ) : Fin (n + k) ≃ Fin (m + k) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin k))).trans finSumFinEquiv)

theorem append_liftEquiv {α : Type*} {n m k : ℕ} (e : Fin n ≃ Fin m) (y : Fin m → α) (z : Fin k → α) :
    Fin.append y z ∘ liftEquiv e k = Fin.append (y ∘ e) z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [liftEquiv, Fin.append_left, Fin.append_right]

section Reindex

variable {S : Setting M} {n m : ℕ}

theorem card_eq_of_equiv (e : Fin n ≃ Fin m) : n = m := by simpa using Fintype.card_congr e

/-- The reindexed term. -/
def reindexHom (e : Fin n ≃ Fin m) (X : Bounded.HomRep (M := M) (S.C.base : Set M) n) :
    Bounded.HomRep (M := M) (S.C.base : Set M) m :=
  ⟨X.1, Bounded.permObj (liftEquiv e X.1) X.2⟩

/-- The parameters of `q ∘ e` lie in those of `q`. -/
theorem adjoinPt_comp_subset (e : Fin n ≃ Fin m) (q : Fin m → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) (q ∘ e) ⊆ Bounded.adjoinPt (S.C.base : Set M) q := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact Or.inl hb
  · exact Or.inr ⟨e i, rfl⟩

theorem reindexHom_value (e : Fin n ≃ Fin m) (X : Bounded.HomRep (M := M) (S.C.base : Set M) n) (q : Fin m → VF M) :
    Agr S.hc (Bounded.valueAt S.hc G (reindexHom e X).2 q) (Bounded.valueAt S.hc G X.2 (q ∘ e)) := by
  have key : ∀ (p p' : Mixed M (n + X.1) X.2.labels) (hp : p ∈ X.2.carrier.carrier) (hp' : p' ∈ X.2.carrier.carrier),
      p = p' → gammaMapValue X.2.form ⟨p, hp⟩ = gammaMapValue X.2.form ⟨p', hp'⟩ := by
    rintro p p' hp hp' rfl
    rfl
  have hfib : Bounded.extObj (Set.subset_union_left : Bounded.adjoinPt (S.C.base : Set M) q ⊆ _)
        (Bounded.fibreObject (reindexHom e X).2 q) =
      Bounded.extObj (Set.subset_union_right : Bounded.adjoinPt (S.C.base : Set M) (q ∘ e) ⊆
        Bounded.adjoinPt (S.C.base : Set M) q ∪ Bounded.adjoinPt (S.C.base : Set M) (q ∘ e))
        (Bounded.fibreObject X.2 (q ∘ e)) := by
    refine Bounded.obj_ext rfl ?_ ?_
    · rintro ⟨z, t⟩
      exact Iff.of_eq (congrArg (fun y : Fin (n + X.1) → VF M =>
        ((y, t) : Mixed M (n + X.1) X.2.labels) ∈ X.2.carrier.carrier) (append_liftEquiv e q z))
    · rintro ⟨z, t⟩ hA hB
      exact key _ _ _ _ (Prod.ext (append_liftEquiv e q z) rfl)
  show Bounded.toKRC S.hc G _ (Bounded.baseChange S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject (reindexHom e X).2 q))) =
    Bounded.toKRC S.hc G _ (Bounded.baseChange S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject X.2 (q ∘ e))))
  rw [Bounded.baseChange_cls, Bounded.baseChange_cls, hfib]

theorem reindexHom_integral (e : Fin n ≃ Fin m) (X : Bounded.HomRep (M := M) (S.C.base : Set M) n) :
    Bounded.integral S.hc G (reindexHom e X).2 = Bounded.integral S.hc G X.2 := by
  have h : n + X.1 = m + X.1 := by have := card_eq_of_equiv e; omega
  have hiso := Bounded.permObj_iso_cast S.one_mem_base S.neg_one_mem_base S.zero_mem_base G S.C.model00
    S.hc S.C.uncountable S.C.saturated modelValued_compatible S.C.small S.nontrivialGamma (liftEquiv e X.1) h X.2
  show Bounded.toKRC S.hc G _ (Bounded.cls S.hc (Bounded.permObj (liftEquiv e X.1) X.2)) =
    Bounded.toKRC S.hc G _ (Bounded.cls S.hc X.2)
  refine congrArg _ ?_
  show ringClass G S.hc _ _ = ringClass G S.hc _ _
  rw [← ringClass_iso G S.hc _ hiso, ringClass_cast]

/-- The reindexed representative. -/
def reindexRep (e : Fin n ≃ Fin m) (R : Bounded.Rep (M := M) (S.C.base : Set M) n) :
    Bounded.Rep (M := M) (S.C.base : Set M) m :=
  ⟨R.pos.map (reindexHom e), R.neg.map (reindexHom e)⟩

theorem agr_sum_map {k : ℕ} {L : List (Bounded.HomRep (M := M) (S.C.base : Set M) k)} {p : Fin m → VF M}
    {r : Fin n → VF M} (φ : Bounded.HomRep (M := M) (S.C.base : Set M) k → Bounded.HomRep (M := M) (S.C.base : Set M) m)
    (ψ : Bounded.HomRep (M := M) (S.C.base : Set M) k → Bounded.HomRep (M := M) (S.C.base : Set M) n)
    (h : ∀ X ∈ L, Agr S.hc (Bounded.valueAt S.hc G (φ X).2 p) (Bounded.valueAt S.hc G (ψ X).2 r)) :
    Agr S.hc ((L.map φ).map fun X => Bounded.valueAt S.hc G X.2 p).sum
      ((L.map ψ).map fun X => Bounded.valueAt S.hc G X.2 r).sum := by
  induction L with
  | nil => exact Agr.zero
  | cons X L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h X List.mem_cons_self).add (ih (fun Y hY => h Y (List.mem_cons_of_mem _ hY)))

theorem agr_sum_map2 {k : ℕ} {L : List (Bounded.HomRep (M := M) (S.C.base : Set M) k)} {p : Fin m → VF M}
    {r : Fin k → VF M} (φ : Bounded.HomRep (M := M) (S.C.base : Set M) k → Bounded.HomRep (M := M) (S.C.base : Set M) m)
    (h : ∀ X ∈ L, Agr S.hc (Bounded.valueAt S.hc G (φ X).2 p) (Bounded.valueAt S.hc G X.2 r)) :
    Agr S.hc ((L.map φ).map fun X => Bounded.valueAt S.hc G X.2 p).sum
      (L.map fun X => Bounded.valueAt S.hc G X.2 r).sum := by
  induction L with
  | nil => exact Agr.zero
  | cons X L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h X List.mem_cons_self).add (ih (fun Y hY => h Y (List.mem_cons_of_mem _ hY)))

theorem reindexRep_value (e : Fin n ≃ Fin m) (R : Bounded.Rep (M := M) (S.C.base : Set M) n) (q : Fin m → VF M) :
    Agr S.hc ((reindexRep e R).value S.hc G q) (R.value S.hc G (q ∘ e)) := by
  show Agr S.hc (((R.pos.map (reindexHom e)).map fun X => Bounded.valueAt S.hc G X.2 q).sum -
      ((R.neg.map (reindexHom e)).map fun X => Bounded.valueAt S.hc G X.2 q).sum)
    ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 (q ∘ e)).sum -
      (R.neg.map fun X => Bounded.valueAt S.hc G X.2 (q ∘ e)).sum)
  exact (agr_sum_map2 _ (fun X _ => reindexHom_value e X q)).sub (agr_sum_map2 _ (fun X _ => reindexHom_value e X q))

theorem reindex_params (e : Fin n ≃ Fin m) (q : Fin m → VF M) :
    ∀ b ∈ Bounded.adjoinPt (S.C.base : Set M) (q ∘ e), (Bounded.adjoinPt (S.C.base : Set M) q).Definable₁ LRV {b} :=
  fun b hb => Bounded.definable₁_of_mem (adjoinPt_comp_subset e q hb)

variable (S)

/-- **The reindexed function** `q ↦ f(q ∘ e)`. -/
def reindexFun (e : Fin n ≃ Fin m) (f : S.Fun n) : S.Fun m :=
  Quotient.map (reindexRep e) (fun R R' h q => by
    show (reindexRep e R).value S.hc G q = (reindexRep e R').value S.hc G q
    refine ((reindexRep_value e R q).trans ((Agr.of_eq (h (q ∘ e))).trans (reindexRep_value e R' q).symm
      (fun b hb => Bounded.definable₁_of_mem (Or.inl hb)))
      (fun b hb => (reindex_params (S := S) e q b hb).mono Set.subset_union_left)).eq) f

variable {S}

theorem reindexFun_value (e : Fin n ≃ Fin m) (f : S.Fun n) (q : Fin m → VF M) :
    Agr S.hc (Setting.Fun.value S (reindexFun S e f) q) (Setting.Fun.value S f (q ∘ e)) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  exact reindexRep_value e R q

theorem reindexFun_integral (e : Fin n ≃ Fin m) (f : S.Fun n) :
    Setting.Fun.integral S (reindexFun S e f) = Setting.Fun.integral S f := by
  induction f using Quotient.inductionOn with | _ R => ?_
  show ((R.pos.map (reindexHom e)).map fun X => Bounded.integral S.hc G X.2).sum -
      ((R.neg.map (reindexHom e)).map fun X => Bounded.integral S.hc G X.2).sum =
    (R.pos.map fun X => Bounded.integral S.hc G X.2).sum - (R.neg.map fun X => Bounded.integral S.hc G X.2).sum
  simp only [List.map_map]
  congr 2 <;> exact List.map_congr_left (fun X _ => reindexHom_integral e X)

theorem reindexFun_add (e : Fin n ≃ Fin m) (f g : S.Fun n) :
    reindexFun S e (f + g) = reindexFun S e f + reindexFun S e g := by
  induction f using Quotient.inductionOn with | _ R => ?_
  induction g using Quotient.inductionOn with | _ R' => ?_
  refine congrArg (Quotient.mk (Bounded.repSetoid S.hc G (S.C.base : Set M) m)) ?_
  simp only [reindexRep, Bounded.Rep.add, List.map_append]

theorem reindexFun_smul (e : Fin n ≃ Fin m) (c : KR S) (f : S.Fun n) :
    reindexFun S e (c • f) = c • reindexFun S e f := by
  refine Setting.Fun.ext fun q => Agr.eq ?_
  have h1 := reindexFun_value e (c • f) q
  rw [smul_value] at h1
  rw [smul_value]
  exact h1.trans ((Agr.scalar _ _ c).mul (reindexFun_value e f q).symm)
    (fun b hb => (reindex_params (S := S) e q b hb).mono Set.subset_union_left)

end Reindex

/-! ### Nested settings -/

section Nested

/-- The base of `T⁰⟨d⟩` lies in the base of any setting containing the base of `T` and `d`. -/
theorem reduce_extendVF_le (T V : Setting M) {p : ℕ} (d : Fin p → VF M)
    (hT : (T.C.base : Set M) ⊆ V.C.base) (hd : ∀ j, (d j).val ∈ (V.C.base : Set M)) :
    ((T.reduce.extendVF d).C.base : Set M) ⊆ V.C.base := by
  rw [extendVF_base_eq]
  have h := (closureBase_mono (M := M)
    (B := ⟨T.reduce.base.real ∪ Set.range (fun j => (d j).val), T.reduce.base.gamma ∪ ∅⟩)
    (C := V.base) ?_ ?_).1
  · rwa [V.closureBase_base] at h
  · rintro x (hx | ⟨j, rfl⟩)
    · exact hT hx
    · exact hd j
  · rintro γ (hγ | hγ)
    · have h2 := (closureBase_mono (M := M) (B := ⟨T.vfPoints, ∅⟩) (C := V.base)
        (fun x hx => hT hx.1) (Set.empty_subset _)).2 hγ
      rwa [V.closureBase_base] at h2
    · exact hγ.elim

/-- **Integrals over nested settings.** If `g₁` over `T₁` and `g₂` over `T₂ ⊇ T₁` have agreeing values,
their integrals agree. -/
theorem integral_agr_of_le {T₁ T₂ : Setting M} (h : (T₁.C.base : Set M) ⊆ T₂.C.base) {m : ℕ}
    (g₁ : T₁.Fun m) (g₂ : T₂.Fun m)
    (hg : ∀ y, Agr T₁.hc (Setting.Fun.value T₁ g₁ y) (Setting.Fun.value T₂ g₂ y)) :
    Agr T₁.hc (Setting.Fun.integral T₁ g₁) (Setting.Fun.integral T₂ g₂) := by
  have he : funBc T₁ T₂ h g₁ = g₂ := by
    refine Setting.Fun.ext fun y => ?_
    rw [funBc_value]
    have e := (hg y).bc_eq (adjoinPt_mono h y) subset_rfl
    rw [baseChangeKRC_refl] at e
    exact e
  rw [← he, funBc_integral]
  exact (Agr.bc h _).symm

end Nested

/-! ### Slices at the last block -/

section LastSlice

variable {S : Setting M} {n : ℕ}

theorem append_finAddFlip {α : Type*} (x : Fin n → α) (d : Fin 1 → α) :
    (Fin.append x d) ∘ (finAddFlip : Fin (1 + n) ≃ Fin (n + 1)) = Fin.append d x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

variable (S)

/-- **The slice at the last block**: `d ↦ F(d, x)`, over the base of `S⁰⟨x⟩`. -/
def lastSlice (F : S.Fun (1 + n)) (x : Fin n → VF M) : (ext0 S x).Fun 1 :=
  Setting.Fun.slice (n := n) (m := 1) S.reduce x (reindexFun S (finAddFlip : Fin (1 + n) ≃ Fin (n + 1)) F)

variable {S}

theorem lastSlice_value (F : S.Fun (1 + n)) (x : Fin n → VF M) (d : Fin 1 → VF M) :
    Agr S.hc (Setting.Fun.value (ext0 S x) (lastSlice S F x) d) (Setting.Fun.value S F (Fin.append d x)) := by
  have e1 := slice_agr (n := n) (m := 1) (reindexFun S (finAddFlip : Fin (1 + n) ≃ Fin (n + 1)) F) x d
  have e2 := reindexFun_value (finAddFlip : Fin (1 + n) ≃ Fin (n + 1)) F (Fin.append x d)
  rw [append_finAddFlip] at e2
  refine e1.trans e2 (fun b hb => ?_)
  rcases hb with (hb | ⟨i, rfl⟩)
  · exact Bounded.definable₁_of_mem (Or.inr (Or.inl hb))
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Bounded.definable₁_of_mem (Or.inr (Or.inr ⟨Fin.natAdd 1 j, by simp [vfValues, Fin.append_left, Fin.append_right]⟩))
    · exact Bounded.definable₁_of_mem (Or.inr (Or.inr ⟨Fin.castAdd n j, by simp [vfValues, Fin.append_left, Fin.append_right]⟩))

/-- The parameters `S ∪ {(d, x)}` and `S⁰⟨x⟩ ∪ {d}`. -/
theorem adjoinPt_append_dx (x : Fin n → VF M) (d : Fin 1 → VF M) :
    Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x) ⊆ Bounded.adjoinPt ((ext0 S x).C.base : Set M) d := by
  rintro b (hb | ⟨i, rfl⟩)
  · exact Or.inl (base_subset_ext0 S x hb)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inr ⟨j, by simp [vfValues, Fin.append_left]⟩
    · refine Or.inl (adjoinPt_subset_ext0 S x (Or.inr ⟨j, ?_⟩))
      simp [vfValues, Fin.append_right]

/-- **Functions with equal last slices are equal.** -/
theorem lastSlice_ext {F F' : S.Fun (1 + n)} (h : ∀ x, lastSlice S F x = lastSlice S F' x) : F = F' := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, x, rfl⟩ := exists_append p
  refine Agr.eq ?_
  have e1 := (lastSlice_value F x d).symm
  have e2 := lastSlice_value F' x d
  rw [h x] at e1
  refine e1.trans e2 (fun b hb => ?_)
  rcases hb with (hb | ⟨i, rfl⟩)
  · exact (ext0_definable S x b hb).mono (fun c hc => Or.inl (adjoinPt_append_right d x hc))
  · exact Bounded.definable₁_of_mem (Or.inl (Or.inr ⟨Fin.castAdd n i, by simp [vfValues, Fin.append_left]⟩))

/-- Agreement of values of `F` at `(d, x)` and of its last slice at `d`, with the slice side pushed to
any base containing both. -/
theorem lastSlice_eq_of_agr (F : S.Fun (1 + n)) (x : Fin n → VF M) (g : (ext0 S x).Fun 1)
    (h : ∀ d, Agr S.hc (Setting.Fun.value S F (Fin.append d x)) (Setting.Fun.value (ext0 S x) g d)) :
    lastSlice S F x = g := by
  refine Setting.Fun.ext fun d => ?_
  refine Agr.eq ((lastSlice_value F x d).trans (h d) (fun b hb => ?_))
  exact Bounded.definable₁_of_mem (Or.inl (adjoinPt_append_dx x d hb))

end LastSlice

end FourierSection3.Bdd
