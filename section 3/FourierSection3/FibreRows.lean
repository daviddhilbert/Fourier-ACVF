import FourierSection3.Indicator

/-!
# Equal fibres give equal values

A representative `F` of degree `k + 1` on `VFⁿ⁺¹` is a definable set `U ⊆ VFⁿ⁺¹ × RVᵃ` with a
volume form `ω`; its row at `x` is the fibre `(U_x, ω(x, ·))`. If the fibres at `x` and `y` agree
(the same set `U_x = U_y ⊆ RVᵃ` and the same values of `ω`), then after base change to any base
`T` containing `S⟨x⟩` and `S⟨y⟩` the two rows are the same object, so the values of `F` at `x`
and `y` agree in `KRC(T)` (`krcExt_krcValue_eq_of_fibre`). This is the step "the fibres of a
representative over `x` and `y` coincide, so its values coincide" of the proofs of Lemmas 3.3
and 3.4.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Equality of objects with equal data -/

omit [M ⊨ Axioms.ACVF] in
theorem defSet_eq {P : SpecialTransformations.DefinableGeometry.Space LRV M} {T : Set M}
    (D D' : DefSet P T) (h : D.carrier = D'.carrier) : D = D' := by
  obtain ⟨C, hC⟩ := D
  obtain ⟨C', hC'⟩ := D'
  cases h
  rfl

omit [M ⊨ Axioms.ACVF] in
theorem map_heq {P Q : SpecialTransformations.DefinableGeometry.Space LRV M} {T : Set M}
    {D D' : DefSet P T} {E : DefSet Q T} (h : D = D') (f : Map D E) (g : Map D' E)
    (hfg : ∀ r (hr : r ∈ D.carrier) (hr' : r ∈ D'.carrier), (f ⟨r, hr⟩).val = (g ⟨r, hr'⟩).val) :
    HEq f g := by
  subst h
  apply heq_of_eq
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have he : f = g := funext fun r => Subtype.ext (hfg r.val r.property r.property)
  subst he
  rfl

omit [M ⊨ Axioms.ACVF] in
theorem rvObject_eq {T : Set M} {k a : ℕ} {D D' : DefSet (rawRVSpace (M := M) a) T}
    (vol : Map D (DefSet.univ (rawRVSpace (M := M) k) T))
    (vol' : Map D' (DefSet.univ (rawRVSpace (M := M) k) T)) (h : D = D') (hv : HEq vol vol') :
    (⟨a, D, vol⟩ : RVObject (M := M) T k) = ⟨a, D', vol'⟩ := by
  subst h
  cases hv
  rfl

theorem volumeForm_heq {T : Set M} {a : ℕ} {D D' : DefSet (rawRVSpace (M := M) a) T}
    (ω : VolumeForm D) (ω' : VolumeForm D') (h : D = D') (hm : HEq ω.map ω'.map) :
    HEq ω ω' := by
  subst h
  obtain ⟨m, hm0⟩ := ω
  obtain ⟨m', hm0'⟩ := ω'
  cases hm
  rfl

omit [M ⊨ Axioms.ACVF] in
theorem rvFiniteObject_eq {T : Set M} {k : ℕ} (U V : RVFiniteObject (M := M) T k)
    (h : U.obj = V.obj) : U = V := by
  obtain ⟨U, hU⟩ := U
  obtain ⟨V, hV⟩ := V
  cases h
  rfl

theorem posObject_eq {T : Set M} {k : ℕ} (U V : PositiveRVVolumeObject (M := M) T k)
    (h : U.underlying = V.underlying) (hf : HEq U.form V.form) : U = V := by
  obtain ⟨u, f⟩ := U
  obtain ⟨v, g⟩ := V
  cases h
  cases hf
  rfl

/-! ### Rows of a selected family -/

variable {C : BaseContext M} {n a k : ℕ}

/-- **Rows with equal fibres are equal after extension.** -/
theorem rowObject_extend_eq (F : SelectedVFVolumeFamily C n a k)
    (x y : Fin n → VFType (M := M)) {T : Set M}
    (hx : (C.base : Set M) ∪ Set.range (fun i => (x i).val) ⊆ T)
    (hy : (C.base : Set M) ∪ Set.range (fun i => (y i).val) ⊆ T)
    (hdom : ∀ r, (x, r) ∈ F.domain.carrier ↔ (y, r) ∈ F.domain.carrier)
    (hω : ∀ r (h : (x, r) ∈ F.domain.carrier) (h' : (y, r) ∈ F.domain.carrier),
      F.form.value ⟨(x, r), h⟩ = F.form.value ⟨(y, r), h'⟩) :
    (F.rowObject x).extend hx = (F.rowObject y).extend hy := by
  have hD : ((F.rowObject x).extend hx).underlying.obj.domain =
      ((F.rowObject y).extend hy).underlying.obj.domain :=
    defSet_eq _ _ (Set.ext fun r => hdom r)
  have hobj : ((F.rowObject x).extend hx).underlying.obj =
      ((F.rowObject y).extend hy).underlying.obj := by
    apply rvObject_eq _ _ hD
    apply map_heq hD
    intro r hr hr'
    rfl
  have hund : ((F.rowObject x).extend hx).underlying = ((F.rowObject y).extend hy).underlying :=
    rvFiniteObject_eq _ _ hobj
  apply posObject_eq _ _ hund
  apply volumeForm_heq _ _ hD
  apply map_heq hD
  intro r hr hr'
  funext i

  fin_cases i

  exact hω r hr hr'

/-! ### Values of representatives -/

variable (S : Setting M)

/-- The rows of a representative at `x` and `y`, extended to a base `T` containing `S⟨x⟩` and
`S⟨y⟩`, are equal when the fibres agree. -/
theorem objExt_rowObject_eq {k : ℕ} (F : S.Rep n k) (x y : Fin (n+1) → VFType (M := M))
    {T : Setting M} (hx : (S.extendVF x).Le T) (hy : (S.extendVF y).Le T)
    (hdom : ∀ r, (x, r) ∈ F.family.domain.carrier ↔ (y, r) ∈ F.family.domain.carrier)
    (hω : ∀ r (h : (x, r) ∈ F.family.domain.carrier) (h' : (y, r) ∈ F.family.domain.carrier),
      F.family.form.value ⟨(x, r), h⟩ = F.family.form.value ⟨(y, r), h'⟩) :
    objExt hx (S.rowObject F x) = objExt hy (S.rowObject F y) := by
  have cx : ((S.codeContext.base : Set M) ∪ Set.range (fun i => (x i).val)) ⊆ T.codes :=
    fun z hz => hx.codes (S.rowContext_subset x (vfParameterVolumeContext_contains _ x hz))
  have cy : ((S.codeContext.base : Set M) ∪ Set.range (fun i => (y i).val)) ⊆ T.codes :=
    fun z hz => hy.codes (S.rowContext_subset y (vfParameterVolumeContext_contains _ y hz))
  apply Subtype.ext
  exact rowObject_extend_eq F.family x y cx cy hdom hω

/-- **Equal fibres give equal values.** If the fibres of `F` at `x` and `y` agree, the values of
`F` at `x` and `y` agree in `KRC(T)` for every base `T` containing `S⟨x⟩` and `S⟨y⟩`. -/
theorem krcExt_krcValue_eq_of_fibre {k : ℕ} (F : S.Rep n k) (x y : Fin (n+1) → VFType (M := M))
    {T : Setting M} (hx : (S.extendVF x).Le T) (hy : (S.extendVF y).Le T)
    (hdom : ∀ r, (x, r) ∈ F.family.domain.carrier ↔ (y, r) ∈ F.family.domain.carrier)
    (hω : ∀ r (h : (x, r) ∈ F.family.domain.carrier) (h' : (y, r) ∈ F.family.domain.carrier),
      F.family.form.value ⟨(x, r), h⟩ = F.family.form.value ⟨(y, r), h'⟩) :
    krcExt hx (S.krcValue F x) = krcExt hy (S.krcValue F y) := by
  rw [krcValue, krcValue, krcExt_krcOf, krcExt_krcOf, rowValue, rowValue, classExt_rvClass,
    classExt_rvClass, objExt_rowObject_eq S F x y hx hy hdom hω]

end FourierSection3
