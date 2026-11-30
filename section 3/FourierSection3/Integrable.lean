import FourierSection3.Invariance

/-!
# `KCC`, integrable functions and their integral

* **`fn^b(Ω)`, `fn^b(VF/𝒪)`, `KCC`.** The groups of the paper are *defined* by
  invariance: `fn(Ω) = fn(VF)^𝔐`, `fn(VF/𝒪) = fn(VF)^𝒪` (`invariantSubmodule`); `fn^b` adds bounded
  support (`fnbOmega`, `fnbVFO`); `fn^b(VF/𝒪) ⊆ fn^b(Ω)`; `KCC = fn^b(Ω) / fn^b(VF/𝒪)` (`KCC`), a
  `KRC`-module (every later proof uses `KCC` in this form; its product is in
  `FourierSection3.KCCRing`).
* **`leb`.** For a function `f` on `VF^{m+1} × VF` (the last coordinate is the variable `d` of
  `fn(Ω)`), `lebIter (m+1) f` integrates out the first `m+1` coordinates one head coordinate at a
  time (`leb(g)(d) = ∫_A g(-)(d) ∈ KRC_d`).
* **Integrable representatives** (Definition 3.8): `f ∈ fn(VF^{m+1} × VF, KRC)` that is
  `𝔐`-invariant in the last coordinate with support in `VF^{m+1} × 𝔬(0, γ)` for one `γ ∈ Γ`
  (`intRepSubmodule`). Two are equivalent when their difference is `𝒪`-invariant in the last
  coordinate (`oInvSubmodule`). The quotient is `ifn(VF^{m+1})` (`Ifn`).
* **Proposition 3.9**: `∫ : ifn(VF^{m+1}) → KCC`, `f ↦ [leb(f̃)]`, is well defined and
  `KRC`-linear (`integralIfn`): `leb` of an integrable representative is in `fn^b(Ω)`
  (`lebIter_mem_fnbOmega`), and of an `𝒪`-invariant difference in `fn^b(VF/𝒪)`.
  Functions on a definable `A ⊆ VF^{m+1}` are those vanishing off `A × VF`; `∫_A f` is the
  integral of the restriction (`restrictIfn`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### `fn^b(Ω)`, `fn^b(VF/𝒪)` and `KCC` -/

variable (S : Setting M)

/-- **The `KRC`-module `fn(VF)^W` of `W`-invariant functions.** -/
def invariantSubmodule (W : Set (VFType (M := M))) : Submodule S.KRC (S.Fn 0) where
  carrier := {f | IsInvariant S W f}
  add_mem' := LastInv.add
  zero_mem' := lastInv_zero W
  smul_mem' c _ hf := LastInv.smul hf c

/-- **`fn^b(Ω)`**: bounded `𝔐`-invariant functions on `VF`. -/
def fnbOmega : Submodule S.KRC (S.Fn 0) :=
  invariantSubmodule S MMset ⊓ FourierSection2.Setting.Fn.boundedSubmodule S 0

/-- **`fn^b(VF/𝒪)`**: bounded `𝒪`-invariant functions on `VF`. -/
def fnbVFO : Submodule S.KRC (S.Fn 0) :=
  invariantSubmodule S OOset ⊓ FourierSection2.Setting.Fn.boundedSubmodule S 0

theorem fnbVFO_le_fnbOmega : fnbVFO S ≤ fnbOmega S := fun _ hf =>
  ⟨LastInv.mono MMset_subset_OOset hf.1, hf.2⟩

/-- `fn^b(VF/𝒪)` inside `fn^b(Ω)`. -/
def fnbVFOin : Submodule S.KRC (fnbOmega S) := (fnbVFO S).comap (fnbOmega S).subtype

/-- **`KCC = fn^b(Ω) / fn^b(VF/𝒪)`**, as a `KRC`-module. -/
abbrev KCC := (fnbOmega S) ⧸ (fnbVFOin S)

/-- The class in `KCC` of a function in `fn^b(Ω)`. -/
def kccMk : fnbOmega S →ₗ[S.KRC] KCC S := (fnbVFOin S).mkQ

theorem kccMk_eq_iff (f g : fnbOmega S) :
    kccMk S f = kccMk S g ↔ ((f : S.Fn 0) - g) ∈ fnbVFO S := by
  rw [kccMk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  rfl

theorem kccMk_eq_zero_iff (f : fnbOmega S) : kccMk S f = 0 ↔ (f : S.Fn 0) ∈ fnbVFO S := by
  rw [kccMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

variable {S}

/-! ### Head integrals and scalars -/

theorem fibre_smul {k : ℕ} (c : S.KRC) (f : S.Fn (k+1)) (x : Fin (k+1) → VFType (M := M)) :
    (c • f).fibre x = S.toPoint x c • f.fibre x := by
  apply Fn.ext
  intro y
  have E := le_of_eq' (S.extendVF_cons x y).symm
  have hs : (c • f).value (Fin.cons (y 0) x) =
      S.toPoint (Fin.cons (y 0) x) c * f.value (Fin.cons (y 0) x) := Fn.value_smul c f _
  calc ((c • f).fibre x).value y = krcExt E ((c • f).value (Fin.cons (y 0) x)) :=
        fibre_value_eq_krcExt _ x y
    _ = krcExt E (S.toPoint (Fin.cons (y 0) x) c * f.value (Fin.cons (y 0) x)) := congrArg _ hs
    _ = krcExt E (S.toPoint (Fin.cons (y 0) x) c) * krcExt E (f.value (Fin.cons (y 0) x)) :=
        map_mul _ _ _
    _ = krcExt (Le.trans' (S.le_extendVF _) E) c * krcExt E (f.value (Fin.cons (y 0) x)) :=
        congrArg (· * _) (krcExt_comp (S.le_extendVF _) E c)
    _ = krcExt ((S.extendVF x).le_extendVF y) (S.toPoint x c) * (f.fibre x).value y :=
        congrArg₂ (· * ·) (krcExt_comp (S.le_extendVF x) ((S.extendVF x).le_extendVF y) c).symm
          (fibre_value_eq_krcExt f x y).symm
    _ = (S.toPoint x c • f.fibre x).value y := (Fn.value_smul _ _ y).symm

/-- **Head integrals are `KRC`-linear.** -/
theorem headIntegral_smul {k : ℕ} (c : S.KRC) (f : S.Fn (k+1)) :
    Fn.headIntegral (c • f) = c • Fn.headIntegral f :=
  Fn.ext fun x => by
    calc (Fn.headIntegral (c • f)).value x = ((c • f).fibre x).integral := Fn.value_headIntegral _ x
      _ = (S.toPoint x c • f.fibre x).integral := congrArg _ (fibre_smul c f x)
      _ = S.toPoint x c * (f.fibre x).integral := Fn.integral_smul _ _
      _ = S.toPoint x c * (Fn.headIntegral f).value x := congrArg _ (Fn.value_headIntegral f x).symm
      _ = (c • Fn.headIntegral f).value x := (Fn.value_smul c _ x).symm

theorem headIntegral_zero {k : ℕ} : Fn.headIntegral (0 : S.Fn (k+1)) = 0 :=
  map_zero (Fn.headIntegralHom (S := S) (n := k))

/-! ### `leb`: integrating out all but the last coordinate -/

/-- **`leb`**: integrate out the first `m` coordinates of a function on `VF^{m+1}`. -/
def lebIter : (m : ℕ) → S.Fn m → S.Fn 0
  | 0, f => f
  | m+1, f => lebIter m (Fn.headIntegral f)

theorem lebIter_add : ∀ (m : ℕ) (f g : S.Fn m), lebIter m (f + g) = lebIter m f + lebIter m g
  | 0, _, _ => rfl
  | m+1, f, g => by
    show lebIter m (Fn.headIntegral (f + g)) = lebIter m (Fn.headIntegral f) + lebIter m (Fn.headIntegral g)
    rw [Fn.headIntegral_add, lebIter_add m]

theorem lebIter_smul : ∀ (m : ℕ) (c : S.KRC) (f : S.Fn m), lebIter m (c • f) = c • lebIter m f
  | 0, _, _ => rfl
  | m+1, c, f => by
    show lebIter m (Fn.headIntegral (c • f)) = c • lebIter m (Fn.headIntegral f)
    rw [headIntegral_smul, lebIter_smul m]

/-- `leb` as a `KRC`-linear map. -/
def lebLinear (m : ℕ) : S.Fn m →ₗ[S.KRC] S.Fn 0 where
  toFun := lebIter m
  map_add' := lebIter_add m
  map_smul' := lebIter_smul m

theorem integral_lebIter : ∀ (m : ℕ) (f : S.Fn m), (lebIter m f).integral = f.integral
  | 0, _ => rfl
  | m+1, f => (integral_lebIter m (Fn.headIntegral f)).trans (Fn.integral_headIntegral f)

theorem LastInv.lebIter {W : Set (VFType (M := M))} : ∀ {m : ℕ} {f : S.Fn m},
    LastInv S W f → LastInv S W (FourierSection3.lebIter m f)
  | 0, _, hf => hf
  | m+1, f, hf => LastInv.lebIter (m := m) (f := Fn.headIntegral f) hf.headIntegral

/-- Support in `VFᵐ × 𝔬(0, γ)`: the last coordinate has value `> γ` wherever `f ≠ 0`. -/
def LastBound (γ : Values.Gamma (M := M)) {k : ℕ} (f : S.Fn k) : Prop :=
  ∀ x : Fin (k+1) → VFType (M := M), ¬ γ.val < vval (x (Fin.last k)) → f.value x = 0

theorem LastBound.headIntegral {γ : Values.Gamma (M := M)} {k : ℕ} {f : S.Fn (k+1)}
    (hf : LastBound γ f) : LastBound γ (Fn.headIntegral f) := by
  intro x hx
  apply Fn.headIntegral_vanish (fun y => ¬ γ.val < vval (y (Fin.last k))) f _ x hx
  intro z hz
  apply hf z
  have : Fin.tail z (Fin.last k) = z (Fin.last (k+1)) := by
    rw [Fin.tail, Fin.succ_last]
  rw [← this]; exact hz

theorem LastBound.lebIter {γ : Values.Gamma (M := M)} : ∀ {m : ℕ} {f : S.Fn m},
    LastBound γ f → LastBound γ (FourierSection3.lebIter m f)
  | 0, _, hf => hf
  | m+1, f, hf => LastBound.lebIter (m := m) (f := Fn.headIntegral f) hf.headIntegral

theorem lastBound_zero (γ : Values.Gamma (M := M)) {k : ℕ} : LastBound γ (0 : S.Fn k) :=
  fun x _ => Fn.value_zero x

theorem LastBound.add {γ : Values.Gamma (M := M)} {k : ℕ} {f g : S.Fn k} (hf : LastBound γ f)
    (hg : LastBound γ g) : LastBound γ (f + g) := fun x hx => by
  have e : (f + g).value x = f.value x + g.value x := Fn.value_add f g x
  rw [e, hf x hx, hg x hx, add_zero]

theorem LastBound.smul {γ : Values.Gamma (M := M)} {k : ℕ} {f : S.Fn k} (hf : LastBound γ f)
    (c : S.KRC) : LastBound γ (c • f) := fun x hx => by
  have e : (c • f).value x = S.toPoint x c * f.value x := Fn.value_smul c f x
  rw [e, hf x hx, mul_zero]

theorem LastBound.mono {γ δ : Values.Gamma (M := M)} (hγδ : δ ≤ γ) {k : ℕ} {f : S.Fn k}
    (hf : LastBound γ f) : LastBound δ f := fun x hx =>
  hf x fun h => hx (lt_of_le_of_lt (show δ.val ≤ γ.val from hγδ) h)

/-- A function on `VF` with support in `𝔬(0, γ)` has bounded support. -/
theorem LastBound.hasBoundedSupport {γ : Values.Gamma (M := M)} {f : S.Fn 0} (hf : LastBound γ f) :
    f.HasBoundedSupport := by
  refine ⟨γ, fun x hx i => ?_⟩
  have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
  subst hi
  by_contra h
  exact hx (hf x fun h' => h (le_of_lt h'))

/-! ### Integrable representatives (Definition 3.8) -/

variable (S)

/-- **Integrable representatives** on `VF^{m+1}`: functions on `VF^{m+1} × VF`, `𝔐`-invariant in
the last coordinate, with support in `VF^{m+1} × 𝔬(0, γ)` for some `γ ∈ Γ`. -/
def intRepSubmodule (m : ℕ) : Submodule S.KRC (S.Fn (m+1)) where
  carrier := {f | LastInv S MMset f ∧ ∃ γ : Values.Gamma (M := M), LastBound γ f}
  add_mem' := by
    rintro f g ⟨hf, γ, hγ⟩ ⟨hg, δ, hδ⟩
    exact ⟨hf.add hg, min γ δ, (hγ.mono (min_le_left _ _)).add (hδ.mono (min_le_right _ _))⟩
  zero_mem' := ⟨lastInv_zero _, 1, lastBound_zero 1⟩
  smul_mem' c f := by
    rintro ⟨hf, γ, hγ⟩
    exact ⟨hf.smul c, γ, hγ.smul c⟩

/-- Integrable representatives whose `KCC`-valued class is `0`: `𝒪`-invariant in the last
coordinate (equivalence of representatives). -/
def oInvSubmodule (m : ℕ) : Submodule S.KRC (intRepSubmodule S m) where
  carrier := {f | LastInv S OOset (f : S.Fn (m+1))}
  add_mem' := LastInv.add
  zero_mem' := lastInv_zero _
  smul_mem' c _ hf := LastInv.smul hf c

/-- **`ifn(VF^{m+1})`**: integrable `KCC`-valued functions on `VF^{m+1}` (Notation 3.9). -/
abbrev Ifn (m : ℕ) := (intRepSubmodule S m) ⧸ (oInvSubmodule S m)

variable {S}

/-- `leb` of an integrable representative lies in `fn^b(Ω)`. -/
theorem lebIter_mem_fnbOmega {m : ℕ} (f : intRepSubmodule S m) :
    lebIter (m+1) (f : S.Fn (m+1)) ∈ fnbOmega S := by
  obtain ⟨hinv, γ, hγ⟩ := f.property
  exact ⟨hinv.lebIter, (hγ.lebIter).hasBoundedSupport⟩

/-- `leb` from integrable representatives to `fn^b(Ω)`. -/
def lebOmega (m : ℕ) : intRepSubmodule S m →ₗ[S.KRC] fnbOmega S where
  toFun f := ⟨lebIter (m+1) (f : S.Fn (m+1)), lebIter_mem_fnbOmega f⟩
  map_add' f g := Subtype.ext (lebIter_add (m+1) _ _)
  map_smul' c f := Subtype.ext (lebIter_smul (m+1) c _)

theorem lebOmega_mem_of_oInv {m : ℕ} (f : intRepSubmodule S m) (hf : f ∈ oInvSubmodule S m) :
    lebOmega m f ∈ fnbVFOin S :=
  ⟨hf.lebIter, (lebIter_mem_fnbOmega f).2⟩

/-- **Proposition 3.9**: the integral `∫ : ifn(VF^{m+1}) → KCC`, `[f̃] ↦ [leb(f̃)]`, well
defined and `KRC`-linear. -/
def integralIfn (m : ℕ) : Ifn S m →ₗ[S.KRC] KCC S :=
  (oInvSubmodule S m).liftQ ((kccMk S).comp (lebOmega m)) (fun f hf => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, kccMk_eq_zero_iff]
    exact lebOmega_mem_of_oInv f hf)

theorem integralIfn_mk {m : ℕ} (f : intRepSubmodule S m) :
    integralIfn (S := S) m (Submodule.Quotient.mk f) = kccMk S (lebOmega m f) := rfl

end FourierSection3
