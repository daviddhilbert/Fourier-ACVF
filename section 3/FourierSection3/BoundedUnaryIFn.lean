import FourierSection3.BoundedLemma32CoV
import FourierSection2.BoundedUnaryFun
import FourierSection2.BoundedSL2Restrict

/-!
# Section 3 over `KRC^⋄`: change of variables on `ifn(VFⁿ)` along non-affine maps

Section 2 proves the change of variables `∫ φ^jcb f = ∫ f` (`Setting.Fun.integral_pushT`) for a
**unary map** `φ` (`Bounded.UnaryMap`): a definable bijection `φ(x) = x[i := g(x)]` of a clopen
definable set `U ⊆ VFⁿ` onto itself that moves one coordinate, is continuous with a continuous
inverse `ψ`, and whose partial derivative `∂g/∂xᵢ` exists on `U`, is nonzero, definable and of
locally constant valuation. Fibrewise affine maps `xᵢ ↦ a(x̂) xᵢ + b(x̂)` are of this kind
(`Bounded.FibreAffine.toUnaryMap`). Here this is lifted to integrable functions.

* `prepend φ`: the lift of `φ` to `VF^{1+n}` that fixes the first coordinate (the `Ω`-variable of
  a representative); `UnaryMap.mono`: base change of a unary map.
* `pushX φ F`: the representative `(d, y) ↦ 𝐣_{v(∂g(ψ y))}⁻¹ F(d, ψ(y))` for `y ∈ U`, `0` otherwise
  (`pushX_agr`); its slice at `d` is Section 2's transport over `S⁰⟨d⟩` (`slice_pushX`).
* `pushIFn φ : ifn(VFⁿ) → ifn(VFⁿ)`, `KRC^⋄`-linear; `restrIFn φ` is the restriction to `U`.
  **`integralIFn_push`**: `∫ φ^jcb f = ∫ 𝟙_U f`; **`integralIFn_push_of_on`**: `∫ φ^jcb f = ∫ f`
  for `f` on `U`.
* Compositions: `CoV S n`, finite sequences of affine steps (`AffCoV`) and unary maps;
  **`CoV.integral_act`**: `∫ T_* f = Jac(T) ∫ f` when every unary step is applied to a function
  on its domain (`CoV.Fits`; automatic when the unary steps are maps of all of `VFⁿ`).
* **`lemma_3_2_cov`**: Lemma 3.2 for the fibres of `pr_{≤ n₁} ∘ T`, `T` such a composite.

In the bounded setting a representative of an integrable function is one bounded function
`F(d, x)`, so no compatibility of pieces has to be checked when it is transported.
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

/-! ### Definability of preimages of codes -/

omit [M ⊨ Axioms.ACVF] in
/-- The codes of `{p | F p ∈ X}` are definable when `F` is given on codes by a definable map. -/
theorem codes_preimage_definable' {B : Set M} {a b : ℕ} (f : (Fin a → M) → (Fin b → M))
    (F : (Fin a → VF M) → (Fin b → VF M)) (hf : B.DefinableMap LRV f)
    (hF : ∀ p, f (vfValues p) = vfValues (F p)) {X : Set (Fin b → VF M)}
    (hX : B.Definable LRV (vfValues '' X)) : B.Definable LRV (vfValues '' {p | F p ∈ X}) := by
  have h := (hX.preimage_map hf).inter (SpecialTransformations.Section8.vfRawUniverse_definable B a)
  convert h using 1
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, fun i => (p i).property⟩
    show f (vfValues p) ∈ vfValues '' X
    rw [hF]
    exact ⟨F p, hp, rfl⟩
  · rintro ⟨hz, hvf⟩
    refine ⟨fun i => ⟨z i, hvf i⟩, ?_, rfl⟩
    have e : f z = vfValues (F (fun i => ⟨z i, hvf i⟩)) := hF (fun i => ⟨z i, hvf i⟩)
    have hz' : f z ∈ vfValues '' X := hz
    rw [e] at hz'
    obtain ⟨q, hq, hqe⟩ := hz'
    show F _ ∈ X
    rwa [← vfValues_injective hqe]

/-! ### Unary maps: lift to `VF^{1+n}` and base change -/

section Lift

variable {n : ℕ}

/-- The last `n` coordinates of a point of `VF^{1+n}`. -/
def tl (w : Fin (1 + n) → VF M) : Fin n → VF M := fun j => w (Fin.natAdd 1 j)

theorem tl_append (d : Fin 1 → VF M) (x : Fin n → VF M) : tl (Fin.append d x) = x := by
  funext j
  simp [tl, Fin.append_right]

theorem continuous_tl : Continuous (tl (M := M) (n := n)) := continuous_pi (fun _ => continuous_apply _)

theorem tl_update (w : Fin (1 + n) → VF M) (i : Fin n) (c : VF M) :
    tl (Function.update w (Fin.natAdd 1 i) c) = Function.update (tl w) i c := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [tl]
  · simp [tl, Function.update_of_ne (natAdd_ne hj), Function.update_of_ne hj]

theorem tl_add_single (w : Fin (1 + n) → VF M) (i : Fin n) (t : VF M) :
    tl (w + Pi.single (Fin.natAdd 1 i) t) = tl w + Pi.single i t := by
  funext j
  simp only [tl, Pi.add_apply]
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj, natAdd_ne hj]

variable {S0 : Set M}

/-- **The lift of a unary map to `VF^{1+n}`**, fixing the first coordinate. -/
def prepend (φ : Bounded.UnaryMap (M := M) (G := ModelValueGroup M) S0 n) :
    Bounded.UnaryMap (M := M) (G := ModelValueGroup M) S0 (1 + n) where
  U := tl ⁻¹' φ.U
  U_clopen := φ.U_clopen.preimage continuous_tl
  coord := Fin.natAdd 1 φ.coord
  g w := φ.g (tl w)
  ginv w := φ.ginv (tl w)
  gcode z := φ.gcode (fun j => z (Fin.natAdd 1 j))
  gcode_def := φ.gcode_def.comp (fun _ => Set.DefinableFun.proj LRV)
  gcode_eq w := φ.gcode_eq (tl w)
  ginvcode z := φ.ginvcode (fun j => z (Fin.natAdd 1 j))
  ginvcode_def := φ.ginvcode_def.comp (fun _ => Set.DefinableFun.proj LRV)
  ginvcode_eq w := φ.ginvcode_eq (tl w)
  U_def := codes_preimage_definable' (fun z j => z (Fin.natAdd 1 j)) tl
    (fun _ => Set.DefinableFun.proj LRV) (fun _ => rfl) φ.U_def
  maps_to w hw := by
    show tl (Function.update w (Fin.natAdd 1 φ.coord) (φ.g (tl w))) ∈ φ.U
    rw [tl_update]
    exact φ.maps_to _ hw
  inv_maps_to w hw := by
    show tl (Function.update w (Fin.natAdd 1 φ.coord) (φ.ginv (tl w))) ∈ φ.U
    rw [tl_update]
    exact φ.inv_maps_to _ hw
  left_inv w hw := by
    show φ.ginv (tl (Function.update w (Fin.natAdd 1 φ.coord) (φ.g (tl w)))) = w (Fin.natAdd 1 φ.coord)
    rw [tl_update]
    exact φ.left_inv _ hw
  right_inv w hw := by
    show φ.g (tl (Function.update w (Fin.natAdd 1 φ.coord) (φ.ginv (tl w)))) = w (Fin.natAdd 1 φ.coord)
    rw [tl_update]
    exact φ.right_inv _ hw
  cont := φ.cont.comp continuous_tl.continuousOn (fun _ hw => hw)
  cont_inv := φ.cont_inv.comp continuous_tl.continuousOn (fun _ hw => hw)
  bounded γ := by
    obtain ⟨δ, hδ⟩ := φ.bounded γ
    exact ⟨δ, fun w hw hγ => hδ (tl w) hw (fun j => hγ _)⟩
  d w := φ.d (tl w)
  dcode z := φ.dcode (fun j => z (Fin.natAdd 1 j))
  dcode_def := φ.dcode_def.comp (fun _ => Set.DefinableFun.proj LRV)
  dcode_eq w := φ.dcode_eq (tl w)
  d_ne w hw := φ.d_ne (tl w) hw
  d_loc w hw := by
    obtain ⟨ρ, hρ⟩ := φ.d_loc (tl w) hw
    exact ⟨ρ, fun y hy hwy => hρ (tl y) hy (fun j => hwy (Fin.natAdd 1 j))⟩
  partial_deriv w hw := by
    intro ε
    obtain ⟨δ, hδ⟩ := φ.partial_deriv (tl w) hw ε
    refine ⟨δ, fun t ht hclose => ?_⟩
    have h := hδ t ht hclose
    simp only [Function.update_self] at h ⊢
    rw [tl_add_single]
    exact h

theorem mem_prepend_U (φ : Bounded.UnaryMap (M := M) (G := ModelValueGroup M) S0 n) (d : Fin 1 → VF M)
    (y : Fin n → VF M) : Fin.append d y ∈ (prepend φ).U ↔ y ∈ φ.U := by
  show tl (Fin.append d y) ∈ φ.U ↔ y ∈ φ.U
  rw [tl_append]

theorem prepend_Finv (φ : Bounded.UnaryMap (M := M) (G := ModelValueGroup M) S0 n) (d : Fin 1 → VF M)
    (y : Fin n → VF M) : (prepend φ).Finv (Fin.append d y) = Fin.append d (φ.Finv y) := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · have hne : (Fin.castAdd n l : Fin (1 + n)) ≠ Fin.natAdd 1 φ.coord := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    show Function.update (Fin.append d y) (Fin.natAdd 1 φ.coord) (φ.ginv (tl (Fin.append d y)))
      (Fin.castAdd n l) = _
    rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left]
  · show Function.update (Fin.append d y) (Fin.natAdd 1 φ.coord) (φ.ginv (tl (Fin.append d y)))
      (Fin.natAdd 1 l) = _
    rw [Fin.append_right, tl_append]
    by_cases hl : l = φ.coord
    · subst hl
      rw [Function.update_self]
      simp [Bounded.UnaryMap.Finv]
    · rw [Function.update_of_ne (natAdd_ne hl), Fin.append_right]
      simp [Bounded.UnaryMap.Finv, Function.update_of_ne hl]

theorem finiteValue_congr {a b : VF M} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0) :
    finiteValue a ha = finiteValue b hb := by
  subst h
  rfl

theorem prepend_jinv (φ : Bounded.UnaryMap (M := M) (G := ModelValueGroup M) S0 n) (d : Fin 1 → VF M)
    (y : Fin n → VF M) (h : Fin.append d y ∈ (prepend φ).U) (hy : y ∈ φ.U) :
    (prepend φ).jinv (Fin.append d y) h = φ.jinv y hy := by
  refine finiteValue_congr ?_ _ _
  show (φ.d (tl (Function.update (Fin.append d y) (Fin.natAdd 1 φ.coord) (φ.ginv (tl (Fin.append d y))))))⁻¹ =
    (φ.d (φ.Finv y))⁻¹
  rw [tl_update, tl_append]
  rfl

/-- **Base change of a unary map.** -/
def mono (φ : Bounded.UnaryMap (M := M) (G := ModelValueGroup M) S0 n) {S1 : Set M} (h : S0 ⊆ S1) :
    Bounded.UnaryMap (M := M) (G := ModelValueGroup M) S1 n :=
  { φ with
    gcode_def := φ.gcode_def.mono h
    ginvcode_def := φ.ginvcode_def.mono h
    U_def := φ.U_def.mono h
    dcode_def := φ.dcode_def.mono h }

end Lift

/-! ### Agreement facts -/

section AgrFacts

theorem agr_of_bc {hc : CanonicalStructure.IsCanonical (M := M)} {A B : Set M} (hAB : A ⊆ B)
    {x : Bounded.KRCD hc (ModelValueGroup M) A} {y : Bounded.KRCD hc (ModelValueGroup M) B}
    (h : Bounded.baseChangeKRC hc (ModelValueGroup M) hAB x = y) : Agr hc x y := by
  subst h
  exact (Agr.bc hAB x).symm

/-- `𝐣_γ` does not depend on the base over which `γ` is named. -/
theorem jD_agr {hc : CanonicalStructure.IsCanonical (M := M)} {A B : Set M} {γ γ' : Gamma M}
    (hA : Bounded.GammaNamed A γ) (hB : Bounded.GammaNamed B γ') (h : γ = γ') :
    Agr hc (Bounded.toKRC hc (ModelValueGroup M) A (Bounded.jD hc hA (ModelValueGroup M)))
      (Bounded.toKRC hc (ModelValueGroup M) B (Bounded.jD hc hB (ModelValueGroup M))) := by
  subst h
  show Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.baseChange hc (ModelValueGroup M) _
      (Bounded.cls hc (Bounded.ptObj hc hA))) =
    Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.baseChange hc (ModelValueGroup M) _
      (Bounded.cls hc (Bounded.ptObj hc hB)))
  rw [Bounded.baseChange_cls, Bounded.baseChange_cls]
  exact congrArg _ (congrArg _ (Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)))

theorem agr_value_eq {S : Setting M} {m : ℕ} (F : S.Fun m) {p q : Fin m → VF M} (h : p = q) :
    Agr S.hc (Setting.Fun.value S F p) (Setting.Fun.value S F q) := by
  subst h
  rfl

end AgrFacts

/-! ### Transport along a unary map, over a setting -/

/-- Unary maps over the base of a setting. -/
abbrev UMap (S : Setting M) (n : ℕ) := Bounded.UnaryMap (M := M) (G := ModelValueGroup M) (S.C.base : Set M) n

section General

variable {S : Setting M} {m : ℕ}

/-- The Jacobian factor `𝐣_{v(∂g(ψ y))}⁻¹`, over `S ∪ {y} ∪ {ψ(y)}`. -/
def jfac (ψ : UMap S m) (y : Fin m → VF M) (hy : y ∈ ψ.U) :
    Bounded.KRCD S.hc (ModelValueGroup M) (Bounded.pairBase (S.C.base : Set M) y (ψ.Finv y)) :=
  Bounded.toKRC S.hc (ModelValueGroup M) _ (Bounded.jD S.hc (ψ.jinv_named y hy) (ModelValueGroup M))

/-- **The value of the transport**: `(ψ^jcb f)(y) = 𝐣_{v(∂g(ψ⁻¹ y))}⁻¹ f(ψ⁻¹ y)`. -/
theorem pushT_agr (ψ : UMap S m) (f : S.Fun m) (y : Fin m → VF M) (hy : y ∈ ψ.U) :
    Agr S.hc (Setting.Fun.value S (Setting.Fun.pushT S ψ f) y)
      (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_right _ y (ψ.Finv y))
        (Setting.Fun.value S f (ψ.Finv y)) * jfac ψ y hy) :=
  agr_of_bc _ (Setting.Fun.value_pushT ψ f y hy)

theorem pushT_restr (ψ : UMap S m) (f : S.Fun m) :
    Setting.Fun.pushT S ψ (Setting.Fun.restr ψ.U ψ.U_def ψ.U_clopen f) = Setting.Fun.pushT S ψ f := by
  refine Setting.Fun.ext fun y => ?_
  by_cases hy : y ∈ ψ.U
  · refine Bounded.baseChangeKRC_injective_of_definable (ψ.params y) (ModelValueGroup M) S.hc
      (Bounded.subset_pairBase_left _ y (ψ.Finv y)) ?_
    have hψ : ψ.Finv y ∈ ψ.U := ψ.inv_maps_to y hy
    rw [Setting.Fun.value_pushT ψ _ y hy, Setting.Fun.value_pushT ψ _ y hy, Setting.Fun.restr_value, if_pos hψ]
  · rw [Setting.Fun.value_pushT_of_not_mem ψ _ y hy, Setting.Fun.value_pushT_of_not_mem ψ _ y hy]

theorem pushT_add (ψ : UMap S m) (f g : S.Fun m) :
    Setting.Fun.pushT S ψ (f + g) = Setting.Fun.pushT S ψ f + Setting.Fun.pushT S ψ g := by
  refine Setting.Fun.ext fun y => ?_
  by_cases hy : y ∈ ψ.U
  · refine Bounded.baseChangeKRC_injective_of_definable (ψ.params y) (ModelValueGroup M) S.hc
      (Bounded.subset_pairBase_left _ y (ψ.Finv y)) ?_
    rw [Setting.Fun.value_add (S := S) (Setting.Fun.pushT S ψ f), map_add, Setting.Fun.value_pushT ψ _ y hy,
      Setting.Fun.value_pushT ψ _ y hy, Setting.Fun.value_pushT ψ _ y hy, Setting.Fun.value_add, map_add, add_mul]
  · rw [Setting.Fun.value_add (S := S) (Setting.Fun.pushT S ψ f), Setting.Fun.value_pushT_of_not_mem ψ _ y hy,
      Setting.Fun.value_pushT_of_not_mem ψ _ y hy, Setting.Fun.value_pushT_of_not_mem ψ _ y hy, add_zero]

theorem pushT_smul (ψ : UMap S m) (r : KR S) (f : S.Fun m) :
    Setting.Fun.pushT S ψ (r • f) = r • Setting.Fun.pushT S ψ f := by
  refine Setting.Fun.ext fun y => ?_
  by_cases hy : y ∈ ψ.U
  · have h1 := pushT_agr ψ (r • f) y hy
    rw [smul_value] at h1
    have h2 : Agr S.hc (toPt S y r * Setting.Fun.value S (Setting.Fun.pushT S ψ f) y)
        (Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          ((Bounded.subset_adjoinPt _ y).trans (Bounded.subset_pairBase_left _ y (ψ.Finv y))) r *
          (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_right _ y (ψ.Finv y))
            (Setting.Fun.value S f (ψ.Finv y)) * jfac ψ y hy)) :=
      (Agr.scalar _ _ r).mul (pushT_agr ψ f y hy)
    have e : Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_right _ y (ψ.Finv y))
          (toPt S (ψ.Finv y) r * Setting.Fun.value S f (ψ.Finv y)) * jfac ψ y hy =
        Bounded.baseChangeKRC S.hc (ModelValueGroup M)
          ((Bounded.subset_adjoinPt _ y).trans (Bounded.subset_pairBase_left _ y (ψ.Finv y))) r *
          (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_right _ y (ψ.Finv y))
            (Setting.Fun.value S f (ψ.Finv y)) * jfac ψ y hy) := by
      rw [map_mul, mul_assoc]
      congr 1
      show Bounded.baseChangeKRC S.hc (ModelValueGroup M) _
          (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_adjoinPt _ (ψ.Finv y)) r) = _
      rw [baseChangeKRC_baseChangeKRC]
    rw [e] at h1
    rw [smul_value]
    exact Agr.eq_of_def h1 h2 (ψ.params y)
  · rw [smul_value, Setting.Fun.value_pushT_of_not_mem ψ _ y hy, Setting.Fun.value_pushT_of_not_mem ψ _ y hy,
      mul_zero]

end General

/-! ### Representatives on `VF^{1+n}` -/

section Push

variable {S : Setting M} {n : ℕ}

variable (S) in
/-- **The transported representative** `(d, y) ↦ 𝐣_{v(∂g(ψ y))}⁻¹ F(d, ψ y)` on `U`, `0` off `U`. -/
def pushX (φ : UMap S n) (F : S.Fun (1 + n)) : S.Fun (1 + n) := Setting.Fun.pushT S (prepend φ) F

variable (S) in
/-- The restriction of a representative to `VF × U`. -/
def restrX (φ : UMap S n) (F : S.Fun (1 + n)) : S.Fun (1 + n) :=
  Setting.Fun.restr (prepend φ).U (prepend φ).U_def (prepend φ).U_clopen F

/-- The base `S ∪ {(d, ψ y)} ∪ {y} ∪ {ψ y}` of the value of the transport at `(d, y)`. -/
abbrev pushBase (φ : UMap S n) (d : Fin 1 → VF M) (y : Fin n → VF M) : Set M :=
  Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (φ.Finv y)) ∪ Bounded.pairBase (S.C.base : Set M) y (φ.Finv y)

/-- **The value of the transported representative at `(d, y)`, `y ∈ U`**: `F(d, ψ y) · 𝐣_{v(∂g(ψ y))}⁻¹`. -/
theorem pushX_agr (φ : UMap S n) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) (y : Fin n → VF M) (hy : y ∈ φ.U) :
    Agr S.hc (Setting.Fun.value S (pushX S φ F) (Fin.append d y))
      (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Set.subset_union_left : _ ⊆ pushBase φ d y)
          (Setting.Fun.value S F (Fin.append d (φ.Finv y))) *
        Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Set.subset_union_right : _ ⊆ pushBase φ d y)
          (jfac φ y hy)) := by
  have hy1 : Fin.append d y ∈ (prepend φ).U := (mem_prepend_U φ d y).mpr hy
  have e1 := pushT_agr (prepend φ) F (Fin.append d y) hy1
  have hP : Bounded.adjoinPt (S.C.base : Set M) ((prepend φ).Finv (Fin.append d y)) =
      Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (φ.Finv y)) := by
    rw [prepend_Finv]
  have m1 : Agr S.hc
      (Bounded.baseChangeKRC S.hc (ModelValueGroup M)
        (Bounded.subset_pairBase_right _ (Fin.append d y) ((prepend φ).Finv (Fin.append d y)))
        (Setting.Fun.value S F ((prepend φ).Finv (Fin.append d y))))
      (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Set.subset_union_left : _ ⊆ pushBase φ d y)
          (Setting.Fun.value S F (Fin.append d (φ.Finv y)))) := by
    refine (Agr.bc _ _).trans_sub ((agr_value_eq F (prepend_Finv φ d y)).trans_sub (Agr.bc _ _).symm ?_) ?_
    · intro b hb
      exact Or.inr (Or.inl hb)
    · intro b hb
      exact Or.inl (Or.inr (hP ▸ hb))
  have m2 : Agr S.hc (jfac (prepend φ) (Fin.append d y) hy1)
      (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Set.subset_union_right : _ ⊆ pushBase φ d y)
        (jfac φ y hy)) :=
    (jD_agr _ _ (prepend_jinv φ d y hy1 hy)).trans_sub (Agr.bc _ _).symm (fun b hb => Or.inr (Or.inr hb))
  refine e1.trans (m1.mul m2) ?_
  rintro b (hb | hb)
  · exact Bounded.definable₁_of_mem (Or.inl hb)
  · exact ((prepend φ).params (Fin.append d y) b (Or.inr hb)).mono Set.subset_union_left

theorem pushX_of_not_mem (φ : UMap S n) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) (y : Fin n → VF M)
    (hy : y ∉ φ.U) : Setting.Fun.value S (pushX S φ F) (Fin.append d y) = 0 :=
  Setting.Fun.value_pushT_of_not_mem (prepend φ) F _ (fun h => hy ((mem_prepend_U φ d y).mp h))

theorem restrX_value (φ : UMap S n) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) (y : Fin n → VF M) :
    Setting.Fun.value S (restrX S φ F) (Fin.append d y) =
      if y ∈ φ.U then Setting.Fun.value S F (Fin.append d y) else 0 := by
  rw [restrX, Setting.Fun.restr_value]
  by_cases hy : y ∈ φ.U
  · rw [if_pos ((mem_prepend_U φ d y).mpr hy), if_pos hy]
  · rw [if_neg (fun h => hy ((mem_prepend_U φ d y).mp h)), if_neg hy]

theorem pushX_restrX (φ : UMap S n) (F : S.Fun (1 + n)) : pushX S φ (restrX S φ F) = pushX S φ F :=
  pushT_restr (prepend φ) F

/-- **The slice at `d` of the transported representative** is Section 2's transport over `S⁰⟨d⟩`. -/
theorem slice_pushX (φ : UMap S n) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) :
    Setting.Fun.slice (n := 1) (m := n) S.reduce d (pushX S φ F) =
      Setting.Fun.pushT (ext0 S d) (mono φ (base_subset_ext0 S d))
        (Setting.Fun.slice (n := 1) (m := n) S.reduce d F) := by
  set T := ext0 S d with hT
  set φd := mono φ (base_subset_ext0 S d) with hφd
  refine slice_eq_of_agr _ d _ (fun x => ?_)
  by_cases hx : x ∈ φ.U
  · have h1 := pushX_agr φ F d x hx
    have h2 := pushT_agr φd (Setting.Fun.slice (n := 1) (m := n) S.reduce d F) x hx
    have i1 : Agr S.hc
        (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Set.subset_union_left : _ ⊆ pushBase φ d x)
          (Setting.Fun.value S F (Fin.append d (φ.Finv x))))
        (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Bounded.subset_pairBase_right _ x (φd.Finv x))
          (Setting.Fun.value T (Setting.Fun.slice (n := 1) (m := n) S.reduce d F) (φd.Finv x))) := by
      refine (Agr.bc _ _).trans_sub ((slice_agr (n := 1) (m := n) F d (φ.Finv x)).symm.trans_sub
        (Agr.bc _ _).symm ?_) ?_
      · intro b hb
        exact Or.inr (Or.inr hb)
      · intro b hb
        exact Or.inl (Or.inl hb)
    have i2 : Agr S.hc
        (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Set.subset_union_right : _ ⊆ pushBase φ d x)
          (jfac φ x hx)) (jfac φd x hx) :=
      (Agr.bc _ _).trans_sub (jD_agr _ _ rfl) (fun b hb => Or.inl (Or.inr hb))
    refine h1.trans ((i1.mul i2).trans h2.symm ?_) ?_
    · rintro b (hb | hb)
      · exact Bounded.definable₁_of_mem (Or.inr hb)
      · rcases hb with hb | ⟨i, rfl⟩
        · exact Bounded.definable₁_of_mem (Or.inr (Or.inl hb))
        · exact Bounded.definable₁_of_mem (Or.inl (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))))
    · have hsub : Bounded.adjoinPt (S.C.base : Set M) x ⊆ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d x) :=
        adjoinPt_append_right d x
      rintro b ((hb | ⟨i, rfl⟩) | hb)
      · exact Bounded.definable₁_of_mem (Or.inl (Or.inl hb))
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · refine Bounded.definable₁_of_mem (Or.inl (Or.inr ⟨Fin.castAdd n l, ?_⟩))
          simp [vfValues, Fin.append_left]
        · have e : (vfValues (Fin.append d (φ.Finv x))) (Fin.natAdd 1 l) = (φ.Finv x l).val := by
            simp [vfValues, Fin.append_right]
          rw [e]
          exact ((φ.params x _ (Or.inr (Or.inr ⟨l, rfl⟩))).mono hsub).mono Set.subset_union_left
      · exact ((φ.params x b hb).mono hsub).mono Set.subset_union_left
  · rw [pushX_of_not_mem φ F d x hx, Setting.Fun.value_pushT_of_not_mem φd _ x hx]
    exact Agr.zero

theorem slice_restrX_inside (φ : UMap S n) (F : S.Fun (1 + n)) (d : Fin 1 → VF M) :
    Setting.Fun.InsideOn (ext0 S d) φ.U (Setting.Fun.slice (n := 1) (m := n) S.reduce d (restrX S φ F)) := by
  refine Setting.Fun.insideOn_of_vanish φ.U (mono φ (base_subset_ext0 S d)).U_def φ.U_clopen _ (fun x hx => ?_)
  have h := slice_agr (n := 1) (m := n) (restrX S φ F) d x
  rw [restrX_value, if_neg hx] at h
  refine Agr.eq_of_def h Agr.zero (fun b hb => ?_)
  exact Bounded.definable₁_of_mem (S.reduce.adjoinPt_append_subset d x hb)

/-- **Change of variables on representatives**: `leb(φ^jcb F) = leb(𝟙_U F)`. -/
theorem leb_pushX (φ : UMap S n) (F : S.Fun (1 + n)) : leb (pushX S φ F) = leb (restrX S φ F) := by
  rw [← pushX_restrX]
  refine pint_eq_of_slices _ _ (fun d => ?_)
  rw [slice_pushX, Setting.Fun.integral_pushT]
  exact slice_restrX_inside φ F d

/-! #### Invariance and linearity -/

theorem firstInv_pushX {W : Set (VF M)} (φ : UMap S n) {F : S.Fun (1 + n)} (hF : FirstInv S W F) :
    FirstInv S W (pushX S φ F) := by
  intro d d' y h
  by_cases hy : y ∈ φ.U
  · have h1 := pushX_agr φ F d y hy
    have h2 := pushX_agr φ F d' y hy
    have m : Agr S.hc
        (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Set.subset_union_left : _ ⊆ pushBase φ d y)
            (Setting.Fun.value S F (Fin.append d (φ.Finv y))) *
          Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Set.subset_union_right : _ ⊆ pushBase φ d y)
            (jfac φ y hy))
        (Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Set.subset_union_left : _ ⊆ pushBase φ d' y)
            (Setting.Fun.value S F (Fin.append d' (φ.Finv y))) *
          Bounded.baseChangeKRC S.hc (ModelValueGroup M) (Set.subset_union_right : _ ⊆ pushBase φ d' y)
            (jfac φ y hy)) :=
      ((Agr.bc _ _).trans_sub ((hF d d' (φ.Finv y) h).trans_sub (Agr.bc _ _).symm
        (fun b hb => Or.inr (Or.inl hb))) (fun b hb => Or.inl (Or.inl hb))).mul (Agr.scalar _ _ _)
    have hsub : ∀ e : Fin 1 → VF M,
        Bounded.adjoinPt (S.C.base : Set M) y ⊆ Bounded.adjoinPt (S.C.base : Set M) (Fin.append e y) :=
      fun e => adjoinPt_append_right e y
    have hdef : ∀ e : Fin 1 → VF M, ∀ b ∈ pushBase φ e y,
        (Bounded.adjoinPt (S.C.base : Set M) (Fin.append e y)).Definable₁ LRV {b} := by
      intro e
      rintro b ((hb | ⟨i, rfl⟩) | hb)
      · exact Bounded.definable₁_of_mem (Or.inl hb)
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · refine Bounded.definable₁_of_mem (Or.inr ⟨Fin.castAdd n l, ?_⟩)
          simp [vfValues, Fin.append_left]
        · have e' : (vfValues (Fin.append e (φ.Finv y))) (Fin.natAdd 1 l) = (φ.Finv y l).val := by
            simp [vfValues, Fin.append_right]
          rw [e']
          exact (φ.params y _ (Or.inr (Or.inr ⟨l, rfl⟩))).mono (hsub e)
      · exact (φ.params y b hb).mono (hsub e)
    exact h1.trans (m.trans h2.symm (fun b hb => (hdef d' b hb).mono Set.subset_union_right))
      (fun b hb => (hdef d b hb).mono Set.subset_union_left)
  · rw [pushX_of_not_mem φ F d y hy, pushX_of_not_mem φ F d' y hy]
    exact Agr.zero

theorem firstInv_restrX {W : Set (VF M)} (φ : UMap S n) {F : S.Fun (1 + n)} (hF : FirstInv S W F) :
    FirstInv S W (restrX S φ F) := by
  intro d d' y h
  rw [restrX_value, restrX_value]
  by_cases hy : y ∈ φ.U
  · rw [if_pos hy, if_pos hy]
    exact hF d d' y h
  · rw [if_neg hy, if_neg hy]
    exact Agr.zero

theorem pushX_add (φ : UMap S n) (F F' : S.Fun (1 + n)) : pushX S φ (F + F') = pushX S φ F + pushX S φ F' :=
  pushT_add (prepend φ) F F'

theorem pushX_smul (φ : UMap S n) (r : KR S) (F : S.Fun (1 + n)) : pushX S φ (r • F) = r • pushX S φ F :=
  pushT_smul (prepend φ) r F

theorem restrX_add (φ : UMap S n) (F F' : S.Fun (1 + n)) : restrX S φ (F + F') = restrX S φ F + restrX S φ F' := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, y, rfl⟩ := exists_append p
  rw [Setting.Fun.value_add (S := S) (restrX S φ F), restrX_value, restrX_value, restrX_value]
  by_cases hy : y ∈ φ.U
  · rw [if_pos hy, if_pos hy, if_pos hy, Setting.Fun.value_add]
  · rw [if_neg hy, if_neg hy, if_neg hy, add_zero]

theorem restrX_smul (φ : UMap S n) (r : KR S) (F : S.Fun (1 + n)) : restrX S φ (r • F) = r • restrX S φ F := by
  refine Setting.Fun.ext fun p => ?_
  obtain ⟨d, y, rfl⟩ := exists_append p
  rw [smul_value, restrX_value, restrX_value, smul_value]
  by_cases hy : y ∈ φ.U
  · rw [if_pos hy, if_pos hy]
  · rw [if_neg hy, if_neg hy, mul_zero]

end Push

/-! ### On `ifn(VFⁿ)` -/

section PushIFn

variable {S : Setting M} {n : ℕ}

/-- `φ^jcb` on representatives. -/
def pushIRep (φ : UMap S n) : IRep S n →ₗ[KR S] IRep S n where
  toFun F := ⟨pushX S φ F.1, firstInv_pushX φ F.2⟩
  map_add' F F' := Subtype.ext (pushX_add φ F.1 F'.1)
  map_smul' r F := Subtype.ext (pushX_smul φ r F.1)

/-- The restriction to `U`, on representatives. -/
def restrIRep (φ : UMap S n) : IRep S n →ₗ[KR S] IRep S n where
  toFun F := ⟨restrX S φ F.1, firstInv_restrX φ F.2⟩
  map_add' F F' := Subtype.ext (restrX_add φ F.1 F'.1)
  map_smul' r F := Subtype.ext (restrX_smul φ r F.1)

variable (S n) in
/-- **The Jacobian transformation `φ^jcb` on `ifn(VFⁿ)`**, for a unary map `φ` of a clopen definable
`U ⊆ VFⁿ`: `(φ^jcb f)(y) = 𝐣_{v(∂g(ψ y))}⁻¹ f(ψ y)` on `U` and `0` off `U`. -/
def pushIFn (φ : UMap S n) : IFn S n →ₗ[KR S] IFn S n :=
  (irepO S n).mapQ (irepO S n) (pushIRep φ) (fun _ hF => firstInv_pushX φ hF)

variable (S n) in
/-- **The restriction `f ↦ 𝟙_U f`** on `ifn(VFⁿ)`. -/
def restrIFn (φ : UMap S n) : IFn S n →ₗ[KR S] IFn S n :=
  (irepO S n).mapQ (irepO S n) (restrIRep φ) (fun _ hF => firstInv_restrX φ hF)

theorem pushIFn_mk (φ : UMap S n) (F : IRep S n) :
    pushIFn S n φ (Submodule.Quotient.mk F) = Submodule.Quotient.mk (pushIRep φ F) := rfl

theorem restrIFn_mk (φ : UMap S n) (F : IRep S n) :
    restrIFn S n φ (Submodule.Quotient.mk F) = Submodule.Quotient.mk (restrIRep φ F) := rfl

/-- **Change of variables on `ifn` along a unary map**: `∫ φ^jcb f = ∫ 𝟙_U f`. -/
theorem integralIFn_push (φ : UMap S n) (f : IFn S n) :
    integralIFn S n (pushIFn S n φ f) = integralIFn S n (restrIFn S n φ f) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [pushIFn_mk, restrIFn_mk, integralIFn_mk, integralIFn_mk]
  exact congrArg _ (Subtype.ext (leb_pushX φ F.1))

/-- A representative **on `U`**: it vanishes at the points `(d, y)` with `y ∉ U`. -/
def OnU (U : Set (Fin n → VF M)) (F : IRep S n) : Prop :=
  ∀ (d : Fin 1 → VF M) (y : Fin n → VF M), y ∉ U → Setting.Fun.value S F.1 (Fin.append d y) = 0

/-- **An integrable function on `U`**: it has a representative on `U`. -/
def IFnOn (U : Set (Fin n → VF M)) (f : IFn S n) : Prop :=
  ∃ F : IRep S n, OnU U F ∧ Submodule.Quotient.mk F = f

theorem restrIRep_of_on (φ : UMap S n) {F : IRep S n} (hF : OnU φ.U F) : restrIRep φ F = F := by
  refine Subtype.ext (Setting.Fun.ext fun p => ?_)
  obtain ⟨d, y, rfl⟩ := exists_append p
  show Setting.Fun.value S (restrX S φ F.1) (Fin.append d y) = _
  rw [restrX_value]
  by_cases hy : y ∈ φ.U
  · rw [if_pos hy]
  · rw [if_neg hy, hF d y hy]

theorem restrIFn_of_on (φ : UMap S n) {f : IFn S n} (hf : IFnOn φ.U f) : restrIFn S n φ f = f := by
  obtain ⟨F, hF, rfl⟩ := hf
  rw [restrIFn_mk, restrIRep_of_on φ hF]

/-- **Change of variables on `ifn` along a unary map**, for `f` on `U`: `∫ φ^jcb f = ∫ f`. -/
theorem integralIFn_push_of_on (φ : UMap S n) {f : IFn S n} (hf : IFnOn φ.U f) :
    integralIFn S n (pushIFn S n φ f) = integralIFn S n f := by
  rw [integralIFn_push, restrIFn_of_on φ hf]

theorem integral_pushIRep_of_on (φ : UMap S n) {F : IRep S n} (hF : OnU φ.U F) :
    integralIFn S n (Submodule.Quotient.mk (pushIRep φ F)) = integralIFn S n (Submodule.Quotient.mk F) :=
  integralIFn_push_of_on φ ⟨F, hF, rfl⟩

/-- **The transport is on `U`.** -/
theorem onU_pushIRep (φ : UMap S n) (F : IRep S n) : OnU φ.U (pushIRep φ F) :=
  fun d y hy => pushX_of_not_mem φ F.1 d y hy

theorem pushIFn_on (φ : UMap S n) (f : IFn S n) : IFnOn φ.U (pushIFn S n φ f) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  exact ⟨pushIRep φ F, onU_pushIRep φ F, rfl⟩

theorem onU_univ (F : IRep S n) : OnU (Set.univ : Set (Fin n → VF M)) F :=
  fun _ _ hy => (hy (Set.mem_univ _)).elim

/-- For a unary map of all of `VFⁿ`: `∫ φ^jcb f = ∫ f` for every `f`. -/
theorem integralIFn_push_univ (φ : UMap S n) (hU : φ.U = Set.univ) (f : IFn S n) :
    integralIFn S n (pushIFn S n φ f) = integralIFn S n f := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  exact integralIFn_push_of_on φ ⟨F, hU ▸ onU_univ F, rfl⟩

end PushIFn

/-! ### Compositions -/

section Composite

variable {S : Setting M} {n : ℕ}

/-- **A step of a change of variables**: an affine step (translation by a point of `VF(S)ⁿ`,
permutation, scaling or shear, or a composite of these) or a unary map of a clopen definable set. -/
inductive CoVStep (S : Setting M) (n : ℕ) : Type
  | aff (T : AffCoV S n)
  | unary (φ : UMap S n)

/-- **A composite change of variables** `T = T_k ∘ ⋯ ∘ T_1`, listed from `T_1`. -/
abbrev CoV (S : Setting M) (n : ℕ) := List (CoVStep S n)

namespace CoVStep

/-- `T_*` on representatives. -/
def actRep : CoVStep S n → (IRep S n →ₗ[KR S] IRep S n)
  | aff T => T.actRep
  | unary φ => pushIRep φ

/-- The Jacobian factor of the step: `𝐣_{v(det)}` for an affine step, `1` for a unary map (whose
Jacobian is inside the transport). -/
def jac : CoVStep S n → KR S
  | aff T => T.jac
  | unary _ => 1

theorem isUnit_jac : ∀ s : CoVStep S n, IsUnit s.jac
  | aff T => T.isUnit_jac
  | unary _ => isUnit_one

end CoVStep

namespace CoV

/-- `T_*` on representatives: the steps applied in order. -/
def actRep : CoV S n → (IRep S n →ₗ[KR S] IRep S n)
  | [] => LinearMap.id
  | s :: L => (actRep L).comp s.actRep

/-- The product of the Jacobian factors of the affine steps. -/
def jac : CoV S n → KR S
  | [] => 1
  | s :: L => s.jac * jac L

theorem isUnit_jac : ∀ L : CoV S n, IsUnit (jac L)
  | [] => isUnit_one
  | s :: L => s.isUnit_jac.mul (isUnit_jac L)

/-- **`F` fits `T`**: every unary step is applied to a representative on its domain. -/
def Fits : CoV S n → IRep S n → Prop
  | [], _ => True
  | CoVStep.aff T :: L, F => Fits L (T.actRep F)
  | CoVStep.unary φ :: L, F => OnU φ.U F ∧ Fits L (pushIRep φ F)

/-- **Change of variables for composites**: `∫ T_* f = Jac(T) ∫ f`. -/
theorem integral_act : ∀ (L : CoV S n) (F : IRep S n), Fits L F →
    integralIFn S n (Submodule.Quotient.mk (actRep L F)) = jac L • integralIFn S n (Submodule.Quotient.mk F)
  | [], F, _ => by
    show integralIFn S n (Submodule.Quotient.mk F) = (1 : KR S) • _
    rw [one_smul]
  | CoVStep.aff T :: L, F, hF => by
    show integralIFn S n (Submodule.Quotient.mk (actRep L (T.actRep F))) = (T.jac * jac L) • _
    rw [integral_act L _ hF, ← T.act_mk, T.integral_act, smul_smul, mul_comm]
  | CoVStep.unary φ :: L, F, hF => by
    show integralIFn S n (Submodule.Quotient.mk (actRep L (pushIRep φ F))) = ((1 : KR S) * jac L) • _
    rw [integral_act L _ hF.2, integral_pushIRep_of_on φ hF.1, one_mul]

/-- The unary steps are maps of all of `VFⁿ`. -/
def Global : CoV S n → Prop
  | [] => True
  | CoVStep.aff _ :: L => Global L
  | CoVStep.unary φ :: L => φ.U = Set.univ ∧ Global L

/-- **Every representative fits a composite of global steps.** -/
theorem fits_of_global : ∀ (L : CoV S n), Global L → ∀ F : IRep S n, Fits L F
  | [], _, _ => trivial
  | CoVStep.aff _ :: L, hL, _ => fits_of_global L hL _
  | CoVStep.unary φ :: L, hL, F => ⟨hL.1 ▸ onU_univ F, fits_of_global L hL.2 _⟩

/-- **Unary maps of one clopen set `U`**: every representative on `U` fits. -/
theorem fits_of_common (U : Set (Fin n → VF M)) :
    ∀ (L : List (UMap S n)), (∀ φ ∈ L, φ.U = U) → ∀ F : IRep S n, OnU U F → Fits (L.map CoVStep.unary) F
  | [], _, _, _ => trivial
  | φ :: L, hL, F, hF => by
    have hφ : φ.U = U := hL φ List.mem_cons_self
    refine ⟨hφ ▸ hF, fits_of_common U L (fun ψ hψ => hL ψ (List.mem_cons_of_mem φ hψ)) _ ?_⟩
    rw [← hφ]
    exact onU_pushIRep φ F

end CoV

end Composite

/-! ### Lemma 3.2 through a composite change of variables -/

section Lemma32Unary

variable {S : Setting M} {n₁ n₂ : ℕ}

/-- **Lemma 3.2 with the Jacobian hypotheses for the two functions only.** -/
theorem lemma_3_2_transport' (τ : IRep S (n₁ + n₂) → IRep S (n₁ + n₂)) (u : KR S) (hu : IsUnit u)
    (F F' : IRep S (n₁ + n₂))
    (hF : integralIFn S (n₁ + n₂) (Submodule.Quotient.mk (τ F)) = u • integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F))
    (hF' : integralIFn S (n₁ + n₂) (Submodule.Quotient.mk (τ F')) =
      u • integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F'))
    (h : ∀ x₁ : Fin n₁ → VF M, integralIFn (ext0 S x₁) n₂ (fibreIFn (τ F) x₁) =
      integralIFn (ext0 S x₁) n₂ (fibreIFn (τ F') x₁)) :
    integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F) = integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F') := by
  have h1 := lemma_3_2 (τ F) (τ F') h
  rw [hF, hF'] at h1
  obtain ⟨v, hv⟩ := hu
  have h2 := congrArg (fun z => (↑v⁻¹ : KR S) • z) h1
  simp only [← hv, smul_smul, Units.inv_mul, one_smul] at h2
  exact h2

/-- The integral of `f` over the fibre of `pr_{≤ n₁} ∘ T` above `x₁`, read in the coordinates of `T`:
`∫_y (T_* f)(x₁, y)` over `S⁰⟨x₁⟩`. -/
def CoV.fibreIntegral (L : CoV S (n₁ + n₂)) (F : IRep S (n₁ + n₂)) (x₁ : Fin n₁ → VF M) : KCC (ext0 S x₁) :=
  integralIFn (ext0 S x₁) n₂ (fibreIFn (CoV.actRep L F) x₁)

/-- **Lemma 3.2 through a composite change of variables.** Let `φ = pr_{≤ n₁} ∘ T`, where `T` is a
composite of affine maps over `VF(S)` and unary maps of clopen definable sets, and let `f`, `g` fit `T`.
If `∫_{φ⁻¹(x₁)} f = ∫_{φ⁻¹(x₁)} g` over `S⁰⟨x₁⟩` for every `x₁ ∈ VF^{n₁}`, then `∫ f = ∫ g`. -/
theorem lemma_3_2_cov (L : CoV S (n₁ + n₂)) (F F' : IRep S (n₁ + n₂)) (hF : L.Fits F) (hF' : L.Fits F')
    (h : ∀ x₁ : Fin n₁ → VF M, L.fibreIntegral F x₁ = L.fibreIntegral F' x₁) :
    integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F) = integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F') :=
  lemma_3_2_transport' (CoV.actRep L) (CoV.jac L) (CoV.isUnit_jac L) F F' (CoV.integral_act L F hF)
    (CoV.integral_act L F' hF') h

/-- **Lemma 3.2 for a composite of global steps** (no condition on the functions). -/
theorem lemma_3_2_cov_global (L : CoV S (n₁ + n₂)) (hL : L.Global) (F F' : IRep S (n₁ + n₂))
    (h : ∀ x₁ : Fin n₁ → VF M, L.fibreIntegral F x₁ = L.fibreIntegral F' x₁) :
    integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F) = integralIFn S (n₁ + n₂) (Submodule.Quotient.mk F') :=
  lemma_3_2_cov L F F' (CoV.fits_of_global L hL F) (CoV.fits_of_global L hL F') h

end Lemma32Unary

end FourierSection3.Bdd
