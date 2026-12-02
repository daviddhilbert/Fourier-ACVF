import FourierSection3.BoundedCharacterNG
import FourierSection3.BoundedLemma33

/-!
# Section 3 over `KRC^⋄`: codes of representatives, supports, uniform Lemma 3.3

The inputs of Lemma B, `ι_f` and Lemma 4.8 in the bounded setting. A representative of a function on
`VFⁿ` is a formal difference of bounded objects `X ⊆ VF^{n+k} × RVʳ`; its **code** at `x` is the list of
fibres `X_x` (points and forms). In this setting every function is locally constant at one radius named
over the base, so the definable radius of constancy is constant.

* `CodesEq R x x'`: every term of `R` has the same fibre over `x` and over `x'` (`FibresCo`);
  `value_agr_of_codesEq`: equal codes give equal values.
* `exists_codes_radius`: the codes are constant on the polydiscs of one radius `δ` named over the base
  (at every point); `exists_definable_radius`: the same for the values (`exists_uniform_radius`).
* `exists_support_bound`: the values vanish outside a polydisc (a radius in `Γ`; a radius in `Γ(S)` is not
  claimed here).
* **Uniform Lemma 3.3** (`exists_mm_rep`): a representative `F(d, x)` that is `𝔐`-invariant in `d` is
  equal to one whose terms have, over `(d, x)` and `(d', x)` with `d - d' ∈ 𝔐`, the same fibre, for every
  `x`. The representative is `[𝒪] ∫_u F(u, x) 𝟙_𝔐(d - u)` (`kerFun`, `pint_kerFun`).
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

/-! ### Codes -/

section Codes

variable {S : Setting M}

/-- **Equal codes**: every term of `R` has the same fibre (points and forms) over `x` and `x'`. -/
def CodesEq {n : ℕ} (R : Bounded.Rep (M := M) (S.C.base : Set M) n) (x x' : Fin n → VF M) : Prop :=
  ∀ X ∈ R.pos ++ R.neg, FibresCo (n := n) (k := X.1) X.2 x x'

theorem valueAt_agr_of_fibresCo {n k : ℕ} (X : VFObject (M := M) (S.C.base : Set M) (n + k)) {x x' : Fin n → VF M}
    (h : FibresCo X x x') : Agr S.hc (Bounded.valueAt S.hc G X x) (Bounded.valueAt S.hc G X x') := by
  show Bounded.toKRC S.hc G _ (Bounded.baseChange S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject X x))) =
    Bounded.toKRC S.hc G _ (Bounded.baseChange S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject X x')))
  rw [Bounded.baseChange_cls, Bounded.baseChange_cls]
  exact congrArg _ (congrArg _ h.extObj_eq)

/-- **Equal codes give equal values.** -/
theorem value_agr_of_codesEq {n : ℕ} (R : Bounded.Rep (M := M) (S.C.base : Set M) n) {x x' : Fin n → VF M}
    (h : CodesEq R x x') :
    Agr S.hc (Setting.Fun.value S (Quotient.mk _ R : S.Fun n) x) (Setting.Fun.value S (Quotient.mk _ R : S.Fun n) x') := by
  show Agr S.hc ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 x).sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 x).sum)
    ((R.pos.map fun X => Bounded.valueAt S.hc G X.2 x').sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 x').sum)
  exact (agr_sum_of_list _ x x' (fun X hX => valueAt_agr_of_fibresCo X.2 (h X (List.mem_append_left _ hX)))).sub
    (agr_sum_of_list _ x x' (fun X hX => valueAt_agr_of_fibresCo X.2 (h X (List.mem_append_right _ hX))))

theorem fibresCo_of_congruent {n k : ℕ} (X : VFObject (M := M) (S.C.base : Set M) (n + k)) {δ : Gamma M}
    (hδ : ∀ (x x' : Fin (n + k) → VF M), DiamondIntegral.Section6.Congruent (fun _ => δ) x x' → ∀ u : Fin X.labels → RVInfinity M,
        ((x, u) ∈ X.carrier.carrier ↔ (x', u) ∈ X.carrier.carrier) ∧
        ∀ (h : (x, u) ∈ X.carrier.carrier) (h' : (x', u) ∈ X.carrier.carrier),
          gammaMapValue X.form ⟨(x, u), h⟩ = gammaMapValue X.form ⟨(x', u), h'⟩)
    {a a' : Fin n → VF M} (haa : DiamondIntegral.Section6.Congruent (fun _ => δ) a a') : FibresCo X a a' :=
  ⟨fun p => (hδ _ _ (congruent_append_left haa p.1) p.2).1,
    fun p hA hB => (hδ _ _ (congruent_append_left haa p.1) p.2).2 hA hB⟩

/-- **The codes are constant at one radius named over the base**, at every point. -/
theorem exists_codes_radius {n : ℕ} (R : Bounded.Rep (M := M) (S.C.base : Set M) n) :
    ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧ 1 ≤ δ ∧
      ∀ x x' : Fin n → VF M, DiamondIntegral.Section6.Congruent (fun _ => δ) x x' → CodesEq R x x' := by
  suffices h : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n),
      ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧ 1 ≤ δ ∧
        ∀ X ∈ L, ∀ x x' : Fin n → VF M, DiamondIntegral.Section6.Congruent (fun _ => δ) x x' → FibresCo X.2 x x' by
    obtain ⟨δ, hδn, hδ1, hδ⟩ := h (R.pos ++ R.neg)
    exact ⟨δ, hδn, hδ1, fun x x' hxx X hX => hδ X hX x x' hxx⟩
  intro L
  induction L with
  | nil => exact ⟨1, Bounded.gammaNamed_one S.hc _, le_rfl, fun X hX => absurd hX List.not_mem_nil⟩
  | cons X L ih =>
    obtain ⟨δ, hδn, hδ1, hδ⟩ := ih
    obtain ⟨ε, hεn, hε1, hε⟩ := obj_uniform_radius X.2
    refine ⟨max δ ε, gamma_max_named δ ε hδn hεn, hδ1.trans (le_max_left _ _), fun Y hY x x' hxx => ?_⟩
    rcases List.mem_cons.mp hY with rfl | hY
    · exact fibresCo_of_congruent Y.2 hε (hxx.of_larger_radius (fun _ => le_max_right _ _))
    · exact hδ Y hY x x' (hxx.of_larger_radius (fun _ => le_max_left _ _))

/-- **The definable radius of constancy** is constant: one radius named over the base works at every
point (`exists_uniform_radius`). -/
theorem exists_definable_radius {n : ℕ} (f : S.Fun n) :
    ∃ δ : Gamma M, Bounded.GammaNamed (S.C.base : Set M) δ ∧ 1 ≤ δ ∧
      ∀ a a' : Fin n → VF M, DiamondIntegral.Section6.Congruent (fun _ => δ) a a' →
        Agr S.hc (Setting.Fun.value S f a) (Setting.Fun.value S f a') :=
  exists_uniform_radius f

end Codes

/-! ### Supports -/

section Support

variable {S : Setting M}

theorem valueAt_eq_zero_of_low {n k : ℕ} (X : VFObject (M := M) (S.C.base : Set M) (n + k)) {γ : Gamma M}
    (hγ : ∀ p ∈ X.carrier.carrier, ∀ i, γ.val ≤ vfValue (p.1 i)) (x : Fin n → VF M) (i : Fin n)
    (hx : vfValue (x i) < γ.val) : Bounded.valueAt S.hc G X x = 0 := by
  show Bounded.toKRC S.hc G _ (Bounded.cls S.hc (Bounded.fibreObject X x)) = 0
  have hemp : (Bounded.fibreObject X x).carrier.carrier = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    have h : ((Fin.append x p.1, p.2) : Mixed M (n + k) X.labels) ∈ X.carrier.carrier := hp
    have h' := hγ _ h (Fin.castAdd k i)
    simp only [Fin.append_left] at h'
    exact absurd h' (not_le.mpr hx)
  rw [Bounded.cls_of_empty S.hc G _ hemp, map_zero]

/-- **Bounded support**: every function on `VFⁿ` vanishes at the points with a coordinate of value
`< γ`, for some `γ ∈ Γ`. -/
theorem exists_support_bound {n : ℕ} (f : S.Fun n) :
    ∃ γ : Gamma M, ∀ x : Fin n → VF M, (∃ i, vfValue (x i) < γ.val) → Setting.Fun.value S f x = 0 := by
  induction f using Quotient.inductionOn with | _ R => ?_
  suffices h : ∀ L : List (Bounded.HomRep (M := M) (S.C.base : Set M) n), ∃ γ : Gamma M,
      ∀ X ∈ L, ∀ x : Fin n → VF M, (∃ i, vfValue (x i) < γ.val) → Bounded.valueAt S.hc G X.2 x = 0 by
    obtain ⟨γ, hγ⟩ := h (R.pos ++ R.neg)
    refine ⟨γ, fun x hx => ?_⟩
    show (R.pos.map fun X => Bounded.valueAt S.hc G X.2 x).sum - (R.neg.map fun X => Bounded.valueAt S.hc G X.2 x).sum = 0
    rw [List.map_congr_left (fun X hX => hγ X (List.mem_append_left _ hX) x hx),
      List.map_congr_left (fun X hX => hγ X (List.mem_append_right _ hX) x hx)]
    simp
  intro L
  induction L with
  | nil => exact ⟨1, fun X hX => absurd hX List.not_mem_nil⟩
  | cons X L ih =>
    obtain ⟨γ, hγ⟩ := ih
    obtain ⟨β, hβ⟩ := X.2.proper.vfBounded
    refine ⟨min γ β, fun Y hY x ⟨i, hi⟩ => ?_⟩
    rcases List.mem_cons.mp hY with rfl | hY
    · exact valueAt_eq_zero_of_low Y.2 hβ x i (lt_of_lt_of_le hi (show (min γ β).val ≤ β.val from min_le_right _ _))
    · exact hγ Y hY x ⟨i, lt_of_lt_of_le hi (show (min γ β).val ≤ γ.val from min_le_left _ _)⟩

end Support

/-! ### Uniform Lemma 3.3 -/

section Uniform33

variable {S : Setting M} {n : ℕ}

/-- The exchange of `d` and `u` in `VF^{(1+n)+1}`. -/
abbrev swapDU : Equiv.Perm (Fin (1 + n + 1)) := Equiv.swap iD iU

theorem iD_ne_iU : (iD : Fin (1 + n + 1)) ≠ iU := fun h => iU_ne_iD h.symm

theorem append_swapDU (d u : Fin 1 → VF M) (x : Fin n → VF M) :
    Fin.append (Fin.append d x) u ∘ (swapDU (n := n)) = Fin.append (Fin.append u x) d := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · rw [Subsingleton.elim j 0]
      show Fin.append (Fin.append d x) u (Equiv.swap iD iU iD) = _
      rw [Equiv.swap_apply_left]
      simp only [iD, iU, Fin.append_left, Fin.append_right]
    · have h1 : (Fin.castAdd 1 (Fin.natAdd 1 j) : Fin (1 + n + 1)) ≠ iD := by
        intro h; have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this; omega
      have h2 : (Fin.castAdd 1 (Fin.natAdd 1 j) : Fin (1 + n + 1)) ≠ iU := by
        intro h; have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this; have := j.isLt; omega
      show Fin.append (Fin.append d x) u (Equiv.swap iD iU _) = _
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp only [Fin.append_left, Fin.append_right]
  · rw [Subsingleton.elim l 0]
    show Fin.append (Fin.append d x) u (Equiv.swap iD iU iU) = _
    rw [Equiv.swap_apply_right]
    simp only [iD, iU, Fin.append_left, Fin.append_right]

variable (S) in
/-- `K(d, x, u) = F(u, x) 𝟙_𝔐(d - u)` integrated in `u`. -/
def kerFun (F : S.Fun (1 + n)) : S.Fun (1 + n) :=
  Setting.Fun.pint S (n := 1 + n) (m := 1) (shearD S (permFun S swapDU (prodFun S F (mmFun S))))

theorem kerIntegrand_value (F : S.Fun (1 + n)) (d u : Fin 1 → VF M) (x : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (shearD S (permFun S swapDU (prodFun S F (mmFun S)))) (Fin.append (Fin.append d x) u))
      (Setting.Fun.value S (prodFun S F (mmFun S)) (Fin.append (Fin.append u x) (d - u))) := by
  have e1 := shearD_value (permFun S swapDU (prodFun S F (mmFun S))) d u x
  have e2 := permFun_value (S := S) swapDU (prodFun S F (mmFun S)) (Fin.append (Fin.append (d - u) x) u)
  rw [append_swapDU] at e2
  refine e1.trans e2 (fun b hb => ?_)
  set Y := Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) u) ∪
    Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append u x) (d - u))
  have hp : ∀ i, ((Fin.append (Fin.append d x) u) i).val ∈ cl Y := fun i => subset_cl Y (Or.inl (coord_mem_adjoinPt _ i))
  have hd := coords_left (coords_left hp)
  have hx := coords_right (coords_left hp)
  have hu := coords_right hp
  exact adjoinPt_definable (fun b hb => Or.inl (Or.inl hb)) _
    (append_closure (append_closure (sub_mem_cl hd hu) hx) hu) b hb

/-- **`∫_u F(u, x) 𝟙_𝔐(d - u) = ∫_u F(d - u, x) 𝟙_𝔐(u)`** (the substitution `u ↦ d - u` in each slice). -/
theorem pint_kerFun (F : S.Fun (1 + n)) : kerFun S F = convFirst0 S (mmFun S) F := by
  refine pint_eq_of_slices _ _ (fun w => ?_)
  obtain ⟨d, x, rfl⟩ := exists_append w
  set T := ext0 S (Fin.append d x) with hT
  have hwT : ∀ i, ((Fin.append d x) i).val ∈ (T.C.base : Set M) := coord_mem_ext0 _
  have hdT : ∀ i, (d i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_left] using hwT (Fin.castAdd n i)
  have hxT : ∀ i, (x i).val ∈ (T.C.base : Set M) := fun i => by simpa only [Fin.append_right] using hwT (Fin.natAdd 1 i)
  refine integral_reflectN _ _ d hdT (fun u => ?_)
  have e1 := slice_agr (n := 1 + n) (m := 1) (shearD S (permFun S swapDU (prodFun S F (mmFun S)))) (Fin.append d x) u
  have e2 := kerIntegrand_value F d u x
  rw [prodFun_value] at e2
  have e3 := slice_agr (n := 1 + n) (m := 1) (shearD S (prodFun S F (mmFun S))) (Fin.append d x) (d - u)
  have e4 := shearD_value (prodFun S F (mmFun S)) d (d - u) x
  rw [sub_sub_cancel, prodFun_value] at e4
  set Y := Bounded.adjoinPt (T.C.base : Set M) u with hY
  have hBY : (T.C.base : Set M) ⊆ cl Y := fun b hb => subset_cl Y (Or.inl hb)
  have hB0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => hBY (hdT i)
  have hx : ∀ i, (x i).val ∈ cl Y := fun i => hBY (hxT i)
  have hu : ∀ i, (u i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt u i)
  have hdu := sub_mem_cl hd hu
  have hT1 : Bounded.adjoinPt (T.C.base : Set M) u ⊆ cl Y := subset_cl Y
  have hT2 : Bounded.adjoinPt (T.C.base : Set M) (d - u) ⊆ cl Y := adjoinPt_sub_cl hBY _ hdu
  have hU1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) u) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (append_closure (append_closure hd hx) hu)
  have hU2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d x) (d - u)) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (append_closure (append_closure hd hx) hdu)
  have hW : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append u x) (d - u)) ⊆ cl Y :=
    adjoinPt_sub_cl hB0 _ (append_closure (append_closure hu hx) hdu)
  refine agr_via Y hT1 hT2 (fun b hb => Or.inl hb) ?_
  rw [e1.bc_eq hT1 hU1, e2.bc_eq hU1 hW, e3.bc_eq hT2 hU2, e4.bc_eq hU2 hW]

/-- The value: `[𝒪] ∫_u F(u, x) 𝟙_𝔐(d - u) = F` for `F` `𝔐`-invariant in `d`. -/
theorem qS_kerFun (F : S.Fun (1 + n)) (hF : FirstInv S mmSet F) : qS S • kerFun S F = F := by
  rw [pint_kerFun, ← convFirst_eq]
  exact convFirst_one F hF

theorem fibresCo_prodObj_right (hc : CanonicalStructure.IsCanonical (M := M)) {B : Set M} {p k q l : ℕ}
    (X : VFObject (M := M) B (p + k)) (Y : VFObject (M := M) B (q + l)) (a : Fin p → VF M) {b b' : Fin q → VF M}
    (h : FibresCo Y b b') : FibresCo (prodObj hc X Y) (Fin.append a b) (Fin.append a b') := by
  have E := fibreObject_prodObj hc X Y a b
  have E' := fibreObject_prodObj hc X Y a b'
  refine ⟨fun r => ?_, fun r hr hr' => ?_⟩
  · refine (obj_eq_mem E r).trans (Iff.trans ?_ (obj_eq_mem E' r).symm)
    refine Iff.trans (mem_mixedProductDomain _ _ _) (Iff.trans ?_ (mem_mixedProductDomain _ _ _).symm)
    exact and_congr Iff.rfl (h.1 _)
  · have hq := (obj_eq_mem E r).mp hr
    have hq' := (obj_eq_mem E' r).mp hr'
    refine (obj_eq_form E r hr hq).trans (Eq.trans ?_ (obj_eq_form E' r hr' hq').symm)
    refine (productForm_value hc _ _ _ _ hq).trans (Eq.trans ?_ (productForm_value hc _ _ _ _ hq').symm)
    congr 1
    exact h.2 _ _ _

theorem flatMap_single {α β : Type*} (L : List α) (f : α → β) : L.flatMap (fun x => [f x]) = L.map f := by
  induction L <;> simp_all

theorem flatMap_nil' {α β : Type*} (L : List α) : L.flatMap (fun _ => ([] : List β)) = [] := by
  induction L <;> simp_all

theorem smulObjFun_eq' {k d : ℕ} (U : VFObject (M := M) (S.C.base : Set M) d) (c : KR S)
    (hc : Bounded.toKRC S.hc G _ (Bounded.cls S.hc U) = c) (g : S.Fun k) : smulObjFun S U g = c • g :=
  Setting.Fun.ext fun a => by rw [smulObjFun_value, smul_value, hc]

variable (S) in
/-- The `d`-shear as a transport. -/
abbrev shearDT : Bounded.Transport (M := M) (S.C.base : Set M) (1 + n + 1) :=
  S.unaryTransport iD iU iU_ne_iD 1 1 one_ne_zero S.one_mem_base S.one_mem_base

variable (S) in
/-- **The representative `[𝒪] ∫_u F(u, x) 𝟙_𝔐(d - u)`** built from a representative `R` of `F`. -/
def mmRep (R : Bounded.Rep (M := M) (S.C.base : Set M) (1 + n)) : Bounded.Rep (M := M) (S.C.base : Set M) (1 + n) :=
  smulRep S (Bounded.intObj S.hc (S.C.base : Set M)) (Bounded.Rep.pint (n := 1 + n) (m := 1)
    (Bounded.Rep.push (shearDT S) (Bounded.Rep.push (permTransport swapDU)
      (prodRep S R ⟨[⟨0, Bounded.maxObj S.hc (S.C.base : Set M)⟩], []⟩))))

theorem mmRep_mk (R : Bounded.Rep (M := M) (S.C.base : Set M) (1 + n)) :
    (Quotient.mk _ (mmRep S R) : S.Fun (1 + n)) =
      smulObjFun S (Bounded.intObj S.hc (S.C.base : Set M)) (kerFun S (Quotient.mk _ R)) := rfl

/-- **The terms of `mmRep R` have, over `(d, x)` and `(d', x)` with `d - d' ∈ 𝔐`, the same fibre.** -/
theorem mmRep_codes (R : Bounded.Rep (M := M) (S.C.base : Set M) (1 + n)) (d d' : Fin 1 → VF M) (x : Fin n → VF M)
    (hdd : d 0 - d' 0 ∈ mmSet) : CodesEq (mmRep S R) (Fin.append d x) (Fin.append d' x) := by
  intro Z hZ
  obtain ⟨P, hP, rfl⟩ := mem_map_pair (φ := smulHom S (Bounded.intObj S.hc (S.C.base : Set M))) hZ
  obtain ⟨Q, hQ, rfl⟩ := mem_map_pair (φ := Bounded.HomRep.pint (n := 1 + n) (m := 1)) hP
  obtain ⟨Q', hQ', rfl⟩ := mem_map_pair (φ := Bounded.HomRep.push (shearDT S)) hQ
  obtain ⟨Y, hY, rfl⟩ := mem_map_pair (φ := Bounded.HomRep.push (permTransport (S := (S.C.base : Set M)) swapDU)) hQ'
  have e : (prodRep S R ⟨[⟨0, Bounded.maxObj S.hc (S.C.base : Set M)⟩], []⟩).pos ++
      (prodRep S R ⟨[⟨0, Bounded.maxObj S.hc (S.C.base : Set M)⟩], []⟩).neg =
      R.pos.map (fun X => prodHom S X ⟨0, Bounded.maxObj S.hc (S.C.base : Set M)⟩) ++
        R.neg.map (fun X => prodHom S X ⟨0, Bounded.maxObj S.hc (S.C.base : Set M)⟩) := by
    simp [prodRep, prodList, flatMap_single, flatMap_nil']
  rw [e] at hY
  obtain ⟨X, -, rfl⟩ := mem_map_pair hY
  refine fibresCo_product S.hc _ _ ?_
  refine fibresCo_pint (n := 1 + n) (m := 1) _ (fun u => ?_)
  refine fibresCo_push (shearDT S) _ ?_
  show FibresCo _ (Bounded.unaryPt iD iU (1 : VF M) 1 (Fin.append (Fin.append d x) u))
    (Bounded.unaryPt iD iU (1 : VF M) 1 (Fin.append (Fin.append d' x) u))
  rw [unaryPt_D, unaryPt_D]
  refine fibresCo_push (permTransport swapDU) _ ?_
  show FibresCo _ (Fin.append (Fin.append (d - u) x) u ∘ swapDU) (Fin.append (Fin.append (d' - u) x) u ∘ swapDU)
  rw [append_swapDU, append_swapDU]
  refine fibresCo_prodObj_right S.hc X.2 _ (Fin.append u x) (maxObj_cosetFibres _ _ ?_)
  show d 0 - u 0 - (d' 0 - u 0) ∈ mmSet
  rwa [sub_sub_sub_cancel_right]

/-- **Uniform Lemma 3.3**: a function on `VF^{1+n}` that is `𝔐`-invariant in `d` has a representative whose
terms have the same fibre over `(d, x)` and `(d', x)` whenever `d - d' ∈ 𝔐`, for every `x`. -/
theorem exists_mm_rep (F : S.Fun (1 + n)) (hF : FirstInv S mmSet F) :
    ∃ R : Bounded.Rep (M := M) (S.C.base : Set M) (1 + n), (Quotient.mk _ R : S.Fun (1 + n)) = F ∧
      ∀ (d d' : Fin 1 → VF M) (x : Fin n → VF M), d 0 - d' 0 ∈ mmSet → CodesEq R (Fin.append d x) (Fin.append d' x) := by
  obtain ⟨R, hR⟩ := Quotient.exists_rep F
  refine ⟨mmRep S R, ?_, mmRep_codes R⟩
  have e : smulObjFun S (Bounded.intObj S.hc (S.C.base : Set M)) (kerFun S F) = F := by
    rw [smulObjFun_eq' _ (qS S) ((indFun_integral (S := S) (Bounded.intObj S.hc _)).symm.trans ooFun_integral)]
    exact qS_kerFun F hF
  subst hR
  exact e

end Uniform33

end FourierSection3.Bdd
