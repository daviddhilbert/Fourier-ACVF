import FourierSection2.BoundedSL2Conv

/-!
# The convolution on `SL₂` and the Iwahori–Hecke algebra (Example 2.18)

Functions on `G = SL₂` are functions on `VF³` in the coordinates `Ψ` (Haar form `0`); bounded functions on `G` are
the functions on some bounded region `G_N` (`Setting.funOn (GDom N)`).

* `SL2Psi.convRep`: for representatives `R`, `R'` and named `N₁`, `N₂`, the representative on `G × G = VF⁶` of
  `(a, x) ↦ f_{N₁}(x) g_{N₂}(a x⁻¹)`, where `f_N` is `f` restricted to `G_N`; `value_convRep`.
* `Setting.Fun.convInt`, **`Setting.Fun.conv N₁ N₂ f g`**: the unnormalized convolution
  `(f * g)(a) = ∫_{x ∈ G} f(x) g(a x⁻¹)`, the partial integral over `x` (`Fun.pint`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct DiamondIntegral.Section6.DiamondGrothendieck
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable {S : Set M}
variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-! ### Values of restricted terms -/

section Restricted

variable {n k : ℕ}

theorem fibre_restrictTo_of_mem (A : Set (Fin n → VF M)) (hA : S.Definable LRV (vfValues '' A)) (hAc : IsClopen A)
    (X : VFObject (M := M) S (n + k)) (y : Fin n → VF M) (hy : y ∈ A) :
    fibreObject (restrictTo (G := G) h00 hc hκ hs hv A hA hAc X) y = fibreObject X y := by
  refine obj_ext rfl (fun p => ?_) (fun p hA' hB' => rfl)
  show (Fin.append y p.1, p.2) ∈ X.carrier.carrier ∧ headPt (Fin.append y p.1) ∈ A ↔
    (Fin.append y p.1, p.2) ∈ X.carrier.carrier
  rw [headPt_append]
  exact and_iff_left hy

theorem fibre_restrictTo_of_not_mem (A : Set (Fin n → VF M)) (hA : S.Definable LRV (vfValues '' A))
    (hAc : IsClopen A) (X : VFObject (M := M) S (n + k)) (y : Fin n → VF M) (hy : y ∉ A) :
    (fibreObject (restrictTo (G := G) h00 hc hκ hs hv A hA hAc X) y).carrier.carrier = ∅ :=
  Set.eq_empty_of_forall_notMem (fun p hp => hy (by
    have h2 : headPt (Fin.append y p.1) ∈ A := hp.2
    rwa [headPt_append] at h2))

theorem valueAt_restrictTo (A : Set (Fin n → VF M)) (hA : S.Definable LRV (vfValues '' A)) (hAc : IsClopen A)
    (X : VFObject (M := M) S (n + k)) (y : Fin n → VF M) :
    valueAt hc G (restrictTo (G := G) h00 hc hκ hs hv A hA hAc X) y = if y ∈ A then valueAt hc G X y else 0 := by
  split_ifs with hy
  · show toKRC hc G _ (cls hc (fibreObject (restrictTo (G := G) h00 hc hκ hs hv A hA hAc X) y)) =
      toKRC hc G _ (cls hc (fibreObject X y))
    rw [fibre_restrictTo_of_mem hc G h00 hκ hs hv A hA hAc X y hy]
  · exact valueAt_eq_zero_of_empty hc G _ y (fibre_restrictTo_of_not_mem hc G h00 hκ hs hv A hA hAc X y hy)

end Restricted

/-! ### The integrand of the convolution, for representatives -/

section ConvRep

variable {N₁ N₂ : Gamma M} (hN₁ : GammaNamed S N₁) (hN₂ : GammaNamed S N₂)

/-- A term restricted to `G_N`. -/
def resG {N : Gamma M} (hN : GammaNamed S N) {k : ℕ} (X : VFObject (M := M) S (3 + k)) : VFObject (M := M) S (3 + k) :=
  restrictTo (G := G) h00 hc hκ hs hv (GDom N) (gDom_definable hN) (gDom_clopen hv N) X

theorem valueAt_resG {N : Gamma M} (hN : GammaNamed S N) {k : ℕ} (X : VFObject (M := M) S (3 + k))
    (y : Fin 3 → VF M) :
    valueAt hc G (resG hc G h00 hκ hs hv hN X) y = if y ∈ GDom N then valueAt hc G X y else 0 :=
  valueAt_restrictTo hc G h00 hκ hs hv _ _ _ X y

/-- The integrand of a pair of terms. -/
def convHom (X Y : HomRep (M := M) S 3) : HomRep (M := M) S (3 + 3) :=
  ⟨X.1 + Y.1, convObj hc N₁ N₂ (resG hc G h00 hκ hs hv hN₁ X.2) (resG hc G h00 hκ hs hv hN₂ Y.2)
    (restrictTo_inside h00 hc hκ hs hv _ _ _ _) (restrictTo_inside h00 hc hκ hs hv _ _ _ _) hv h00 hκ hs⟩

/-- `f_N(y)`: the value at `y` if `y ∈ G_N`, `0` otherwise. -/
def rvG (N : Gamma M) {k : ℕ} (X : VFObject (M := M) S (3 + k)) (y : Fin 3 → VF M) : KRCD hc G (adjoinPt S y) :=
  if y ∈ GDom N then valueAt hc G X y else 0

theorem value_convHom (X Y : HomRep (M := M) S 3) (a x : Fin 3 → VF M) :
    baseChangeKRC hc G (convBase_left S a x)
        (valueAt hc G (n := 3 + 3) (convHom hc G h00 hκ hs hv hN₁ hN₂ X Y).2 (Fin.append a x)) =
      baseChangeKRC hc G (convBase_x S a x) (rvG hc G N₁ X.2 x) *
        baseChangeKRC hc G (convBase_mu S a x) (rvG hc G N₂ Y.2 (mu a x)) := by
  rw [rvG, rvG, ← valueAt_resG hc G h00 hκ hs hv hN₁, ← valueAt_resG hc G h00 hκ hs hv hN₂]
  exact valueAt_convObj G hc N₁ N₂ _ _ (restrictTo_inside h00 hc hκ hs hv _ _ _ _)
    (restrictTo_inside h00 hc hκ hs hv _ _ _ _) hv h00 hκ hs a x

/-- All integrands of a term of `L` with a term of `L'`. -/
def convList (L L' : List (HomRep (M := M) S 3)) : List (HomRep (M := M) S (3 + 3)) :=
  L.flatMap (fun X => L'.map (fun Y => convHom hc G h00 hκ hs hv hN₁ hN₂ X Y))

theorem sum_convList (L L' : List (HomRep (M := M) S 3)) (a x : Fin 3 → VF M) :
    baseChangeKRC hc G (convBase_left S a x)
        ((convList hc G h00 hκ hs hv hN₁ hN₂ L L').map fun Z => valueAt hc G Z.2 (Fin.append a x)).sum =
      baseChangeKRC hc G (convBase_x S a x) ((L.map fun X => rvG hc G N₁ X.2 x).sum) *
        baseChangeKRC hc G (convBase_mu S a x) ((L'.map fun Y => rvG hc G N₂ Y.2 (mu a x)).sum) := by
  induction L with
  | nil => simp [convList]
  | cons X L ih =>
    have e : convList hc G h00 hκ hs hv hN₁ hN₂ (X :: L) L' =
        L'.map (fun Y => convHom hc G h00 hκ hs hv hN₁ hN₂ X Y) ++ convList hc G h00 hκ hs hv hN₁ hN₂ L L' := by
      simp [convList]
    rw [e, List.map_append, List.sum_append, map_add, ih, List.map_cons, List.sum_cons, map_add, add_mul]
    congr 1
    rw [List.map_map, map_list_sum, map_list_sum, List.map_map, List.map_map, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left (fun Y _ => value_convHom hc G h00 hκ hs hv hN₁ hN₂ X Y a x))

/-- **The integrand of the convolution** for representatives `R`, `R'`. -/
def convRep (R R' : Rep (M := M) S 3) : Rep (M := M) S (3 + 3) :=
  ⟨convList hc G h00 hκ hs hv hN₁ hN₂ R.pos R'.pos ++ convList hc G h00 hκ hs hv hN₁ hN₂ R.neg R'.neg,
    convList hc G h00 hκ hs hv hN₁ hN₂ R.pos R'.neg ++ convList hc G h00 hκ hs hv hN₁ hN₂ R.neg R'.pos⟩

/-- `f_N(y)` for a representative. -/
def rvRep (N : Gamma M) (R : Rep (M := M) S 3) (y : Fin 3 → VF M) : KRCD hc G (adjoinPt S y) :=
  if y ∈ GDom N then R.value hc G y else 0

theorem rvRep_eq (N : Gamma M) (R : Rep (M := M) S 3) (y : Fin 3 → VF M) :
    rvRep hc G N R y = (R.pos.map fun X => rvG hc G N X.2 y).sum - (R.neg.map fun X => rvG hc G N X.2 y).sum := by
  unfold rvRep rvG
  split_ifs
  · rfl
  · simp

/-- **The value of the integrand at `(a, x)` is `f_{N₁}(x) g_{N₂}(a x⁻¹)`.** -/
theorem value_convRep (R R' : Rep (M := M) S 3) (a x : Fin 3 → VF M) :
    baseChangeKRC hc G (convBase_left S a x)
        ((convRep hc G h00 hκ hs hv hN₁ hN₂ R R').value hc G (Fin.append a x)) =
      baseChangeKRC hc G (convBase_x S a x) (rvRep hc G N₁ R x) *
        baseChangeKRC hc G (convBase_mu S a x) (rvRep hc G N₂ R' (mu a x)) := by
  rw [rvRep_eq, rvRep_eq]
  show baseChangeKRC hc G _ (((convList hc G h00 hκ hs hv hN₁ hN₂ R.pos R'.pos ++
      convList hc G h00 hκ hs hv hN₁ hN₂ R.neg R'.neg).map fun Z => valueAt hc G Z.2 (Fin.append a x)).sum -
    ((convList hc G h00 hκ hs hv hN₁ hN₂ R.pos R'.neg ++
      convList hc G h00 hκ hs hv hN₁ hN₂ R.neg R'.pos).map fun Z => valueAt hc G Z.2 (Fin.append a x)).sum) = _
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, map_sub, map_add, map_add,
    sum_convList, sum_convList, sum_convList, sum_convList, map_sub, map_sub]
  ring

end ConvRep

/-! ### Invariance under equivalence -/

section Equiv

variable {N₁ N₂ : Gamma M} (hN₁ : GammaNamed S N₁) (hN₂ : GammaNamed S N₂)

/-- The base `S ∪ {(a, x)} ∪ {a x⁻¹}` is definable over `S ∪ {(a, x)}`. -/
theorem convBase_params (a x : Fin 3 → VF M) :
    ∀ b ∈ convBase S a x, (adjoinPt S (Fin.append a x)).Definable₁ LRV {b} := by
  rintro b (hb | ⟨k, rfl⟩)
  · exact definable₁_of_mem hb
  · have hF : (adjoinPt S (Fin.append a x)).DefinableFun LRV
        (fun _ : Fin 1 → M => (muE k).code (vfValues (Fin.append a x))) :=
      (VExpr.code_definable _ (muE k)).comp (fun j => LRV.definableFun_const _ (Or.inr ⟨j, rfl⟩))
    have h := (Set.DefinableFun.proj LRV (A := adjoinPt S (Fin.append a x)) (i := (0 : Fin 1))).ofPred_eq hF
    rw [VExpr.code_vfValues] at h
    exact h

theorem rvRep_congr (N : Gamma M) {R R' : Rep (M := M) S 3} (h : R.Equivalent hc G R') (y : Fin 3 → VF M) :
    rvRep hc G N R y = rvRep hc G N R' y := by
  unfold rvRep
  rw [h y]

/-- **The integrand respects equivalence of representatives.** -/
theorem convRep_equivalent {R₁ R₂ R₁' R₂' : Rep (M := M) S 3} (h : R₁.Equivalent hc G R₂)
    (h' : R₁'.Equivalent hc G R₂') :
    (convRep hc G h00 hκ hs hv hN₁ hN₂ R₁ R₁').Equivalent hc G (convRep hc G h00 hκ hs hv hN₁ hN₂ R₂ R₂') := by
  intro e
  have he : Fin.append (fun j => e (Fin.castAdd 3 j)) (fun j => e (Fin.natAdd 3 j)) = e := Fin.append_castAdd_natAdd
  rw [← he]
  refine baseChangeKRC_injective_of_definable (convBase_params _ _) G hc (convBase_left S _ _) ?_
  rw [value_convRep, value_convRep, rvRep_congr hc G N₁ h, rvRep_congr hc G N₂ h']

end Equiv

end FourierSection2.Bounded.SL2Psi

/-! ### The convolution of functions over a setting -/

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable (S : Setting M) [S.FieldGenerated]

/-- **The integrand** `(a, x) ↦ f_{N₁}(x) g_{N₂}(a x⁻¹)` of the convolution, a function on `G × G = VF⁶`. -/
def Fun.convInt (N₁ N₂ : S.Gam) (f g : S.Fun 3) : S.Fun (3 + 3) :=
  Quotient.map₂ (convRep S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
      (S.named N₁) (S.named N₂))
    (fun _ _ h _ _ h' => convRep_equivalent S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated
      modelValued_compatible (S.named N₁) (S.named N₂) h h') f g

/-- **The convolution** `(f * g)(a) = ∫_{x ∈ G} f(x) g(a x⁻¹)` (Haar form `0` in the coordinates `Ψ`), for `f`
on `G_{N₁}` and `g` on `G_{N₂}`. -/
def Fun.conv (N₁ N₂ : S.Gam) (f g : S.Fun 3) : S.Fun 3 := Fun.pint S (Fun.convInt S N₁ N₂ f g)

variable {S}

/-- `f_N(y)`: the value of `f` at `y` if `y ∈ G_N`, `0` otherwise. -/
def Fun.rv (N : S.Gam) (f : S.Fun 3) (y : Fin 3 → VF M) :
    Bounded.KRCD S.hc (ModelValueGroup M) (Bounded.adjoinPt (S.C.base : Set M) y) :=
  if y ∈ GDom (N : Gamma M) then Fun.value S f y else 0

/-- **The value of the integrand at `(a, x)` is `f_{N₁}(x) g_{N₂}(a x⁻¹)`**, over `S ∪ {(a, x)} ∪ {a x⁻¹}`. -/
theorem Fun.convInt_value (N₁ N₂ : S.Gam) (f g : S.Fun 3) (a x : Fin 3 → VF M) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (convBase_left (S.C.base : Set M) a x)
        (Fun.value S (Fun.convInt S N₁ N₂ f g) (Fin.append a x)) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (convBase_x (S.C.base : Set M) a x) (Fun.rv N₁ f x) *
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (convBase_mu (S.C.base : Set M) a x)
          (Fun.rv N₂ g (mu a x)) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  induction g using Quotient.inductionOn with | _ R' => ?_
  exact value_convRep S.hc (ModelValueGroup M) S.C.model00 S.C.uncountable S.C.saturated modelValued_compatible
    (S.named N₁) (S.named N₂) R R' a x

/-- The value of the convolution at `a` is the integral over `S⟨a⟩` of the slice of the integrand. -/
theorem Fun.conv_value (N₁ N₂ : S.Gam) (f g : S.Fun 3) (a : Fin 3 → VF M) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a)
        (Fun.value S (Fun.conv S N₁ N₂ f g) a) =
      Fun.integral (S.extendVF a) (Fun.slice S a (Fun.convInt S N₁ N₂ f g)) :=
  Fun.pint_value a _

end FourierSection2.Setting

/-! ### The Iwahori subgroup and its indicator -/

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (hc : CanonicalStructure.IsCanonical (M := M))

/-- **`Î = 𝒰 × 𝒪 × 𝔪`**: the Iwahori subgroup `I = {g ∈ SL₂(𝒪) : z ∈ 𝔪}` in the coordinates `Ψ` (for `x ∈ 𝒰` and
`y ∈ 𝒪` the point is in the first chart, `s = z/x`). -/
def iwSet : Set (Fin 3 → VF M) :=
  {x | (vfValue (x 0) = (1 : Gamma M).val ∧ (1 : Gamma M).val ≤ vfValue (x 1)) ∧ (1 : Gamma M).val < vfValue (x 2)}

theorem iwSet_gDom {x : Fin 3 → VF M} (hx : x ∈ iwSet) : x ∈ GDom (1 : Gamma M) := Or.inl hx.1.1.le

theorem mem_iwahori (S : Set M) (x : Fin 3 → VF M) (t : Fin (0 + 0 + 0) → RVInfinity M) :
    ((x, t) : Mixed M (1 + 1 + 1) (0 + 0 + 0)) ∈ (iwahoriObj hc S).carrier.carrier ↔ x ∈ iwSet :=
  mem_iwahoriObj hc S x t

theorem iwahori_form (S : Set M) (p : Mixed M (1 + 1 + 1) (iwahoriObj hc S).labels)
    (hp : p ∈ (iwahoriObj hc S).carrier.carrier) : gammaMapValue (iwahoriObj hc S).form ⟨p, hp⟩ = 1 := by
  obtain ⟨x, t⟩ := p
  show gammaMapValue (productForm hc _ _) ⟨(x, t), hp⟩ = 1
  rw [productForm_value]
  show gammaMapValue (productForm hc _ _) _ * 1 = 1
  rw [productForm_value]
  show (1 : Gamma M) * 1 * 1 = 1
  rw [mul_one, mul_one]

theorem fibre_iwahori_mem {S : Set M} (x : Fin 3 → VF M) (hx : x ∈ iwSet) :
    fibreObject (n := 3) (k := 0) (iwahoriObj hc S) x = pointObject hc (adjoinPt S x) := by
  refine obj_ext rfl (fun p => ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩) (fun p hA hB => ?_)
  · have e : (@Fin.append 3 0 (VF M) x p.1) = x := funext fun i => Fin.append_left x p.1 i
    have h := (mem_iwahori hc S x p.2).mpr hx
    rw [← e] at h
    exact h
  · exact iwahori_form hc S _ _

theorem fibre_iwahori_not_mem {S : Set M} (x : Fin 3 → VF M) (hx : x ∉ iwSet) :
    (fibreObject (n := 3) (k := 0) (iwahoriObj hc S) x).carrier.carrier = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => hx ?_
  have h : ((@Fin.append 3 0 (VF M) x p.1, p.2) : Mixed M (1 + 1 + 1) (0 + 0 + 0)) ∈
      (iwahoriObj hc S).carrier.carrier := hp
  have e : (@Fin.append 3 0 (VF M) x p.1) = x := funext fun i => Fin.append_left x p.1 i
  rw [e] at h
  exact (mem_iwahori hc S x p.2).mp h

variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

theorem valueAt_iwahori {S : Set M} (x : Fin 3 → VF M) :
    valueAt hc G (n := 3) (k := 0) (iwahoriObj hc S) x = if x ∈ iwSet then 1 else 0 := by
  split_ifs with hx
  · show toKRC hc G _ (cls hc (fibreObject (n := 3) (k := 0) (iwahoriObj hc S) x)) = 1
    rw [fibre_iwahori_mem hc x hx,
      show (cls hc (pointObject hc (adjoinPt S x)) : KD hc G _) = 1 from ringClass_one G hc _, map_one]
  · exact valueAt_eq_zero_of_empty hc G _ x (fibre_iwahori_not_mem hc x hx)

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- **`𝟙_I`**, the indicator function of the Iwahori subgroup (in the coordinates `Ψ`). -/
def Fun.iwI (S : Setting M) : S.Fun 3 :=
  Quotient.mk _ (⟨[⟨0, (iwahoriObj S.hc (S.C.base : Set M) : VFObject (M := M) (S.C.base : Set M) (3 + 0))⟩], []⟩ :
    Bounded.Rep (M := M) (S.C.base : Set M) 3)

variable {S : Setting M}

theorem Fun.iwI_value (x : Fin 3 → VF M) : Fun.value S (Fun.iwI S) x = if x ∈ iwSet then 1 else 0 := by
  show ([valueAt S.hc (ModelValueGroup M) (n := 3) (k := 0) (iwahoriObj S.hc (S.C.base : Set M)) x].sum -
      ([] : List (Bounded.KRCD S.hc (ModelValueGroup M) _)).sum) = _
  rw [List.sum_singleton, List.sum_nil, sub_zero, valueAt_iwahori]

/-- **`vol(I) = 𝐥`.** -/
theorem Fun.integral_iwI : Fun.integral S (Fun.iwI S) = S.ell := by
  show ([Bounded.integral S.hc (ModelValueGroup M) (n := 3) (k := 0) (iwahoriObj S.hc (S.C.base : Set M))].sum -
      ([] : List S.KRCDiamond).sum) = _
  rw [List.sum_singleton, List.sum_nil, sub_zero]
  exact vol_iwahori S.hc (ModelValueGroup M) _

theorem Fun.iwI_inside : Fun.InsideOn S (GDom (1 : Gamma M)) (Fun.iwI S) := by
  refine ⟨_, ⟨fun X hX => ?_, fun X hX => absurd hX (List.not_mem_nil)⟩, rfl⟩
  rw [List.mem_singleton] at hX
  subst hX
  intro x hx
  exact fibre_iwahori_not_mem S.hc x (fun h => hx (iwSet_gDom h))

theorem Fun.rv_iwI (x : Fin 3 → VF M) : Fun.rv (1 : S.Gam) (Fun.iwI S) x = if x ∈ iwSet then 1 else 0 := by
  unfold Fun.rv
  rw [Fun.iwI_value]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact absurd (iwSet_gDom h2) h1
  · rfl

end FourierSection2.Setting

/-! ### The left unit law -/

namespace FourierSection2.Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem convBase_a (S : Set M) (a x : Fin 3 → VF M) : adjoinPt S a ⊆ convBase S a x := by
  rintro b (hb | ⟨j, rfl⟩)
  · exact Or.inl (Or.inl hb)
  · refine Or.inl (Or.inr ⟨Fin.castAdd 3 j, ?_⟩)
    show (Fin.append a x (Fin.castAdd 3 j)).val = (a j).val
    rw [Fin.append_left]

theorem mu_offLine_imp {a x : Fin 3 → VF M} (h : OffLine (mu a x)) : OffLine a := by
  by_contra ha
  exact mu_of_not_offLine ha x h

end FourierSection2.Bounded.SL2Psi

namespace FourierSection2.Setting

open Bounded Bounded.SL2Psi

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {S : Setting M} [S.FieldGenerated]

/-- **Right `I`-invariance**: `f(a x⁻¹) = f(a)` for every `x ∈ I`, compared over `S ∪ {a, x} ∪ {a x⁻¹}`
(equivalently `f(a i) = f(a)` for `i ∈ I`, since `I = I⁻¹`). -/
def Fun.IsRightIwahori (f : S.Fun 3) : Prop :=
  ∀ a x : Fin 3 → VF M, OffLine a → x ∈ iwSet →
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (convBase_mu (S.C.base : Set M) a x) (Fun.value S f (mu a x)) =
      Bounded.baseChangeKRC S.hc (ModelValueGroup M) (convBase_a (S.C.base : Set M) a x) (Fun.value S f a)

theorem Fun.rv_eq_value {N : S.Gam} {f : S.Fun 3} (hf : Fun.InsideOn S (GDom (N : Gamma M)) f) (y : Fin 3 → VF M) :
    Fun.rv N f y = Fun.value S f y := by
  unfold Fun.rv
  split_ifs with h
  · rfl
  · exact (hf.value_eq_zero y h).symm

theorem Fun.value_eq_zero_of_not_offLine {N : S.Gam} {f : S.Fun 3} (hf : Fun.InsideOn S (GDom (N : Gamma M)) f)
    {y : Fin 3 → VF M} (hy : ¬ OffLine y) : Fun.value S f y = 0 :=
  hf.value_eq_zero y (fun h => hy (offLine_of_gDom h))

theorem baseChangeKRC_ell (a : Fin 3 → VF M) :
    Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.base_le_extendVF a).1 S.ell = (S.extendVF a).ell := by
  show Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.baseChange S.hc (ModelValueGroup M) _
      (Bounded.aD S.hc (ModelValueGroup M) (Bounded.gammaNamed_one S.hc _))) = _
  rw [Bounded.baseChange_aD]
  rfl

/-- **The left unit law**: `∫_x 𝟙_I(x) f(a x⁻¹) = 𝐥 f(a)` for every right `I`-invariant bounded function `f` on `G`; that
is, `𝟙_I * f = f` for the convolution normalized by `𝐥⁻¹`. -/
theorem Fun.conv_iwI_left (N : S.Gam) (f : S.Fun 3) (hf : Fun.InsideOn S (GDom (N : Gamma M)) f)
    (hinv : Fun.IsRightIwahori f) : Fun.conv S 1 N (Fun.iwI S) f = S.ell • f := by
  apply Fun.ext
  intro a
  apply S.baseChangeKRC_extendVF_injective_of_fieldGenerated a
  rw [Fun.conv_value, Fun.smul_value, map_mul, Bounded.baseChangeKRC_comp]
  set T : Set M := ((S.extendVF a).C.base : Set M) with hT
  set c := Bounded.baseChangeKRC S.hc (ModelValueGroup M) (S.adjoinPt_subset_extendVF a) (Fun.value S f a) with hcdef
  have hslice : Fun.slice S a (Fun.convInt S 1 N (Fun.iwI S) f) = c • Fun.iwI (S.extendVF a) := by
    apply Fun.ext
    intro x
    rw [Fun.slice_value, Fun.smul_value, Fun.iwI_value]
    -- the common base
    let B : Set M := Bounded.adjoinPt T x ∪ Set.range (vfValues (mu a x))
    have hTB : Bounded.adjoinPt T x ⊆ B := Set.subset_union_left
    have hCB : convBase (S.C.base : Set M) a x ⊆ B := by
      rintro b (hb | hb)
      · exact Or.inl (S.adjoinPt_append_subset a x hb)
      · exact Or.inr hb
    have hP : ∀ b ∈ B, (Bounded.adjoinPt T x).Definable₁ LRV {b} := by
      rintro b (hb | hb)
      · exact Bounded.definable₁_of_mem hb
      · exact (convBase_params (S := (S.C.base : Set M)) a x b (Or.inr hb)).mono (S.adjoinPt_append_subset a x)
    apply Bounded.baseChangeKRC_injective_of_definable hP (ModelValueGroup M) S.hc hTB
    have hL := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCB) (Fun.convInt_value 1 N (Fun.iwI S) f a x)
    rw [Bounded.baseChangeKRC_comp] at hL
    rw [Bounded.baseChangeKRC_comp, hL, map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp,
      Fun.rv_iwI, Fun.rv_eq_value hf]
    by_cases hx : x ∈ iwSet
    · rw [if_pos hx, if_pos hx, map_one, one_mul, mul_one, Bounded.baseChangeKRC_comp, hcdef, Bounded.baseChangeKRC_comp]
      by_cases ha : OffLine a
      · have h := congrArg (Bounded.baseChangeKRC S.hc (ModelValueGroup M) hCB) (hinv a x ha hx)
        rw [Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp] at h
        exact h
      · rw [Fun.value_eq_zero_of_not_offLine hf ha,
          Fun.value_eq_zero_of_not_offLine hf (fun h => ha (mu_offLine_imp h)), map_zero, map_zero]
    · rw [if_neg hx, if_neg hx, map_zero, zero_mul, mul_zero, map_zero]
  rw [hslice, Fun.integral_smul, Fun.integral_iwI, ← baseChangeKRC_ell a, mul_comm]
