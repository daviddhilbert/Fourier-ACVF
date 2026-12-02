import FourierSection2.BoundedSL2Hecke

/-!
# The three-factor integrand `(a, y, x) ↦ F(y, x) h(a y⁻¹)` on `SL₂`

For a term `X` of degree `k` of a function `F` on `VF⁶ = G × G` and a term `Y` of degree `l` of a function `h` on
`G`, lying over `G_{N₁} × VF³` and `G_{N₂}`, **`tripleObj X Y`** is the object of the points `(a, y, x, z, z', t, t')`
with `(y, x, z, t) ∈ X` and `(μ(a, y), z', t') ∈ Y`, with the product form: a term of degree `k + l` on `VF⁹`, whose
fibre at `(a, y, x)` is `X_{(y, x)} × Y_{a y⁻¹}` (`fibre_tripleObj`). It is the pull-back of `X × Y` along
`(a, y, x, z, z') ↦ ((y, x, z), (μ(a, y), z'))`, exactly as the two-factor integrand of `BoundedSL2Conv`.

**`Setting.Fun.tripleInt N₁ N₂ F h`**, with value `F_{N₁}(y, x) h_{N₂}(a y⁻¹)` at `(a, y, x)`
(`Setting.Fun.tripleInt_value`), is used for the associativity of the convolution.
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
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-! ### The region `G_N × VFᵐ` -/

/-- `G_N × VFᵐ`: the points whose first three coordinates lie in `G_N`. -/
def GDomL (m : ℕ) (N : Gamma M) : Set (Fin (3 + m) → VF M) := {p | (fun i => p (Fin.castAdd m i)) ∈ GDom N}

theorem gDomL_clopen (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) (m : ℕ) (N : Gamma M) :
    IsClopen (GDomL m N) :=
  (gDom_clopen hv N).preimage (continuous_pi (fun _ => continuous_apply _))

theorem gDomL_definable {S : Set M} {N : Gamma M} (hN : GammaNamed S N) (m : ℕ) :
    S.Definable LRV (vfValues '' GDomL m N) := by
  have hD := openDiscSet_definable hN
  have h0 := hD.compl.preimage_comp (fun _ : Fin 1 => Fin.castAdd m (0 : Fin 3))
  have h1 := hD.compl.preimage_comp (fun _ : Fin 1 => Fin.castAdd m (1 : Fin 3))
  have hU := SpecialTransformations.Section8.vfRawUniverse_definable S (3 + m)
  convert hU.inter (h0.union h1) using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => (x i).property, ?_⟩
    rcases hx with hx | hx
    · refine Or.inl ?_
      rintro ⟨a, ha, hae⟩
      have : a 0 = x (Fin.castAdd m 0) := Subtype.ext (congrFun hae 0)
      exact absurd hx (not_le.mpr (by beta_reduce; rw [← this]; exact ha))
    · refine Or.inr ?_
      rintro ⟨a, ha, hae⟩
      have : a 0 = x (Fin.castAdd m 1) := Subtype.ext (congrFun hae 0)
      exact absurd hx (not_le.mpr (by beta_reduce; rw [← this]; exact ha))
  · rintro ⟨hVF, h0' | h1'⟩
    · let x : Fin (3 + m) → VF M := fun i => ⟨z i, hVF i⟩
      refine ⟨x, Or.inl ?_, rfl⟩
      by_contra hlt
      exact h0' ⟨fun _ => x (Fin.castAdd m 0), lt_of_not_ge hlt, rfl⟩
    · let x : Fin (3 + m) → VF M := fun i => ⟨z i, hVF i⟩
      refine ⟨x, Or.inr ?_, rfl⟩
      by_contra hlt
      exact h1' ⟨fun _ => x (Fin.castAdd m 1), lt_of_not_ge hlt, rfl⟩

theorem mem_gDomL_append {N : Gamma M} (y x : Fin 3 → VF M) : Fin.append y x ∈ GDomL 3 N ↔ y ∈ GDom N := by
  have e : (fun i => Fin.append y x (Fin.castAdd 3 i)) = y := funext fun i => Fin.append_left _ _ i
  show (fun i => Fin.append y x (Fin.castAdd 3 i)) ∈ GDom N ↔ _
  rw [e]

/-! ### The pull map -/

section Integrand

variable {S : Set M} {k l : ℕ}

omit [M ⊨ Axioms.ACVF] in
/-- `a`, `y`, `x`, `z`, `z'` in a point `(a, y, x, z, z')` of `VF^{9 + k + l}`. -/
def aT (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) : Fin 3 → VF M :=
  fun i => w (Fin.castAdd (k + l) (Fin.castAdd (3 + 3) i))
omit [M ⊨ Axioms.ACVF] in
def yT (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) : Fin 3 → VF M :=
  fun i => w (Fin.castAdd (k + l) (Fin.natAdd 3 (Fin.castAdd 3 i)))
omit [M ⊨ Axioms.ACVF] in
def xT (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) : Fin 3 → VF M :=
  fun i => w (Fin.castAdd (k + l) (Fin.natAdd 3 (Fin.natAdd 3 i)))
omit [M ⊨ Axioms.ACVF] in
def tT (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) : Fin k → VF M :=
  fun i => w (Fin.natAdd (3 + (3 + 3)) (Fin.castAdd l i))
omit [M ⊨ Axioms.ACVF] in
def sT (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) : Fin l → VF M :=
  fun i => w (Fin.natAdd (3 + (3 + 3)) (Fin.natAdd k i))

/-- The indices of `(a, y)`. -/
def ayIdx : Fin (3 + 3) → Fin ((3 + (3 + 3)) + (k + l)) :=
  Fin.append (fun i => Fin.castAdd (k + l) (Fin.castAdd (3 + 3) i))
    (fun i => Fin.castAdd (k + l) (Fin.natAdd 3 (Fin.castAdd 3 i)))

omit [M ⊨ Axioms.ACVF] in
theorem append_aT_yT (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) :
    Fin.append (aT w) (yT w) = fun j => w (ayIdx j) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [ayIdx, aT, Fin.append_left]
  · simp only [ayIdx, yT, Fin.append_right]

/-- **The map `(a, y, x, z, z') ↦ ((y, x, z), (μ(a, y), z'))`.** -/
def thetaT (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) : Fin (((3 + 3) + k) + (3 + l)) → VF M :=
  Fin.append (Fin.append (Fin.append (yT w) (xT w)) (tT w)) (Fin.append (mu (aT w) (yT w)) (sT w))

/-- Its codes. -/
def thetaTCodes (z : Fin ((3 + (3 + 3)) + (k + l)) → M) : Fin (((3 + 3) + k) + (3 + l)) → M :=
  Fin.append (Fin.append (Fin.append (fun i => z (Fin.castAdd (k + l) (Fin.natAdd 3 (Fin.castAdd 3 i))))
        (fun i => z (Fin.castAdd (k + l) (Fin.natAdd 3 (Fin.natAdd 3 i)))))
      (fun i => z (Fin.natAdd (3 + (3 + 3)) (Fin.castAdd l i))))
    (Fin.append (fun i => (muE i).code (fun j => z (ayIdx j)))
      (fun i => z (Fin.natAdd (3 + (3 + 3)) (Fin.natAdd k i))))

theorem thetaTCodes_def : S.DefinableMap LRV (thetaTCodes (M := M) (k := k) (l := l)) := by
  intro j
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · refine Fin.addCases (fun j0 => ?_) (fun i => ?_) j1
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j0
      · simp only [thetaTCodes, Fin.append_left]
        exact Set.DefinableFun.proj LRV
      · simp only [thetaTCodes, Fin.append_left, Fin.append_right]
        exact Set.DefinableFun.proj LRV
    · simp only [thetaTCodes, Fin.append_left, Fin.append_right]
      exact Set.DefinableFun.proj LRV
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j2
    · simp only [thetaTCodes, Fin.append_right, Fin.append_left]
      exact VExpr.code_comp_definable S (muE i) _
    · simp only [thetaTCodes, Fin.append_right]
      exact Set.DefinableFun.proj LRV

theorem mu_aT_yT (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) (i : Fin 3) :
    mu (aT w) (yT w) i = (muE i).eval (fun j => w (ayIdx j)) := by
  rw [mu, append_aT_yT]

theorem thetaTCodes_eq (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) :
    thetaTCodes (vfValues w) = vfValues (thetaT w) := by
  funext j
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · refine Fin.addCases (fun j0 => ?_) (fun i => ?_) j1
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j0
      · simp only [thetaTCodes, thetaT, Fin.append_left, vfValues, yT]
      · simp only [thetaTCodes, thetaT, Fin.append_left, Fin.append_right, vfValues, xT]
    · simp only [thetaTCodes, thetaT, Fin.append_left, Fin.append_right, vfValues, tT]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j2
    · simp only [thetaTCodes, thetaT, Fin.append_right, Fin.append_left, vfValues]
      rw [mu_aT_yT]
      exact VExpr.code_vfValues (muE i) (fun j => w (ayIdx j))
    · simp only [thetaTCodes, thetaT, Fin.append_right, vfValues, sT]

/-- **The pull map of the three-factor integrand.** -/
def triplePull (S : Set M) (k l : ℕ) :
    PullMap (M := M) S ((3 + (3 + 3)) + (k + l)) (((3 + 3) + k) + (3 + l)) where
  θ := thetaT
  codes := thetaTCodes
  codes_def := thetaTCodes_def
  codes_eq := thetaTCodes_eq

theorem thetaT_left (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) :
    (fun j => thetaT w (Fin.castAdd (3 + l) j)) = Fin.append (Fin.append (yT w) (xT w)) (tT w) := by
  funext j
  simp only [thetaT, Fin.append_left]

theorem thetaT_right (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) :
    (fun j => thetaT w (Fin.natAdd ((3 + 3) + k) j)) = Fin.append (mu (aT w) (yT w)) (sT w) := by
  funext j
  simp only [thetaT, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem aT_append (a y x : Fin 3 → VF M) (zz : Fin (k + l) → VF M) :
    aT (Fin.append (Fin.append a (Fin.append y x)) zz) = a := by
  funext i
  simp only [aT, Fin.append_left]

omit [M ⊨ Axioms.ACVF] in
theorem yT_append (a y x : Fin 3 → VF M) (zz : Fin (k + l) → VF M) :
    yT (Fin.append (Fin.append a (Fin.append y x)) zz) = y := by
  funext i
  simp only [yT, Fin.append_left, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem xT_append (a y x : Fin 3 → VF M) (zz : Fin (k + l) → VF M) :
    xT (Fin.append (Fin.append a (Fin.append y x)) zz) = x := by
  funext i
  simp only [xT, Fin.append_left, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem tT_append (a y x : Fin 3 → VF M) (zz : Fin (k + l) → VF M) :
    tT (Fin.append (Fin.append a (Fin.append y x)) zz) = fun i => zz (Fin.castAdd l i) := by
  funext i
  simp only [tT, Fin.append_right]

omit [M ⊨ Axioms.ACVF] in
theorem sT_append (a y x : Fin 3 → VF M) (zz : Fin (k + l) → VF M) :
    sT (Fin.append (Fin.append a (Fin.append y x)) zz) = fun i => zz (Fin.natAdd k i) := by
  funext i
  simp only [sT, Fin.append_right]

variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hv in
theorem continuousAt_thetaT (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) (ha : OffLine (aT w))
    (hy : OffLine (yT w)) : ContinuousAt (thetaT (k := k) (l := l)) w := by
  refine continuousAt_pi.mpr (fun j => ?_)
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
  · refine Fin.addCases (fun j0 => ?_) (fun i => ?_) j1
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j0
      · simp only [thetaT, Fin.append_left]
        exact (continuous_apply _).continuousAt
      · simp only [thetaT, Fin.append_left, Fin.append_right]
        exact (continuous_apply _).continuousAt
    · simp only [thetaT, Fin.append_left, Fin.append_right]
      exact (continuous_apply _).continuousAt
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j2
    · simp only [thetaT, Fin.append_right, Fin.append_left]
      have hc : ContinuousAt (fun w : Fin ((3 + (3 + 3)) + (k + l)) → VF M => fun j => w (ayIdx j)) w :=
        (continuous_pi (fun _ => continuous_apply _)).continuousAt
      have h := (continuousAt_muE hv ha hy i).comp_of_eq hc (append_aT_yT w).symm
      refine h.congr (Filter.Eventually.of_forall (fun w' => ?_))
      show (muE i).eval (fun j => w' (ayIdx j)) = mu (aT w') (yT w') i
      rw [mu_aT_yT]
    · simp only [thetaT, Fin.append_right]
      exact (continuous_apply _).continuousAt

end Integrand

/-! ### The integrand object -/

section Object

variable {S : Set M} {k l : ℕ}
variable (hc : CanonicalStructure.IsCanonical (M := M))
variable (N₁ N₂ : Gamma M) (X : VFObject (M := M) S ((3 + 3) + k)) (Y : VFObject (M := M) S (3 + l))

theorem mem_prod_triple (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) (t : Fin (X.labels + Y.labels) → RVInfinity M) :
    ((thetaT w, t) : Mixed M (((3 + 3) + k) + (3 + l)) (X.labels + Y.labels)) ∈
        (VFObject.product hc X Y).carrier.carrier ↔
      ((Fin.append (Fin.append (yT w) (xT w)) (tT w), t ∘ Fin.castAdd Y.labels) :
          Mixed M ((3 + 3) + k) X.labels) ∈ X.carrier.carrier ∧
      ((Fin.append (mu (aT w) (yT w)) (sT w), t ∘ Fin.natAdd X.labels) : Mixed M (3 + l) Y.labels) ∈
        Y.carrier.carrier := by
  show ((thetaT w, t) : Mixed M (((3 + 3) + k) + (3 + l)) (X.labels + Y.labels)) ∈
    (mixedProductDomain X.carrier Y.carrier).carrier ↔ _
  rw [mem_mixedProductDomain]
  have e1 : thetaT w ∘ Fin.castAdd (3 + l) = Fin.append (Fin.append (yT w) (xT w)) (tT w) := thetaT_left w
  have e2 : thetaT w ∘ Fin.natAdd ((3 + 3) + k) = Fin.append (mu (aT w) (yT w)) (sT w) := thetaT_right w
  simp only [e1, e2]

variable (hX : ∀ q ∈ X.carrier.carrier, headPt q.1 ∈ GDomL 3 N₁)
variable (hY : ∀ q ∈ Y.carrier.carrier, headPt q.1 ∈ GDom N₂)

/-- The bound for the region of `a`. -/
def tripleA : Gamma M := aBound N₁ (lowB X) N₂ (lowB Y)

include hX hY in
theorem triple_point (w : Fin ((3 + (3 + 3)) + (k + l)) → VF M) (t : Fin (X.labels + Y.labels) → RVInfinity M)
    (h : ((thetaT w, t) : Mixed M (((3 + 3) + k) + (3 + l)) (X.labels + Y.labels)) ∈
      (VFObject.product hc X Y).carrier.carrier) :
    yT w ∈ GDom N₁ ∧ Bdd (lowB X) (yT w) ∧ Bdd (lowB X) (xT w) ∧ mu (aT w) (yT w) ∈ GDom N₂ ∧
      Bdd (lowB Y) (mu (aT w) (yT w)) ∧ aT w ∈ GDom (tripleA N₁ N₂ X Y)⁻¹ ∧
      Bdd (min (tripleA N₁ N₂ X Y) (tripleA N₁ N₂ X Y * tripleA N₁ N₂ X Y)) (aT w) := by
  obtain ⟨hxX, hyY⟩ := (mem_prod_triple hc X Y w t).mp h
  have h1 : yT w ∈ GDom N₁ := by
    have := hX _ hxX
    rw [headPt_append] at this
    exact (mem_gDomL_append _ _).mp this
  have h2 : Bdd (lowB X) (yT w) := fun i => by
    have := lowB_spec X _ hxX (Fin.castAdd k (Fin.castAdd 3 i))
    simpa only [Fin.append_left] using this
  have h2' : Bdd (lowB X) (xT w) := fun i => by
    have := lowB_spec X _ hxX (Fin.castAdd k (Fin.natAdd 3 i))
    simpa only [Fin.append_left, Fin.append_right] using this
  have h3 : mu (aT w) (yT w) ∈ GDom N₂ := by
    have := hY _ hyY
    rwa [headPt_append] at this
  have h4 : Bdd (lowB Y) (mu (aT w) (yT w)) := fun i => by
    have := lowB_spec Y _ hyY (Fin.castAdd l i)
    simpa only [Fin.append_left] using this
  have h5 := a_gDom_bdd h1 h2 h3 h4
  exact ⟨h1, h2, h2', h3, h4, h5.1, h5.2⟩

variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hX hY hv in
/-- **The integrand is a bounded clopen set on which the pull map is continuous.** -/
theorem triple_good : (triplePull S k l).Good (G := G) (VFObject.product hc X Y) := by
  refine ⟨⟨{w | aT w ∈ GDom (tripleA N₁ N₂ X Y)⁻¹ ∧ yT w ∈ GDom N₁}, ?_, ?_, ?_⟩, ?_⟩
  · exact ((gDom_clopen hv _).preimage (continuous_pi (fun _ => continuous_apply _))).inter
      ((gDom_clopen hv N₁).preimage (continuous_pi (fun _ => continuous_apply _)))
  · intro w hw
    exact (continuousAt_thetaT hv w (offLine_of_gDom hw.1) (offLine_of_gDom hw.2)).continuousWithinAt
  · intro w t h
    have := triple_point hc N₁ N₂ X Y hX hY w t h
    exact ⟨this.2.2.2.2.2.1, this.1⟩
  · refine ⟨min (min (lowB X) (lowB Y)) (min (tripleA N₁ N₂ X Y) (tripleA N₁ N₂ X Y * tripleA N₁ N₂ X Y)),
      fun p hp j => ?_⟩
    have hp' : ((thetaT p.1, p.2) : Mixed M (((3 + 3) + k) + (3 + l)) (X.labels + Y.labels)) ∈
        (VFObject.product hc X Y).carrier.carrier := hp
    obtain ⟨hxX, hyY⟩ := (mem_prod_triple hc X Y p.1 p.2).mp hp'
    obtain ⟨-, hyb, hxb, -, -, -, hab⟩ := triple_point hc N₁ N₂ X Y hX hY p.1 p.2 hp'
    have m1 : min (min (lowB X) (lowB Y)) (min (tripleA N₁ N₂ X Y) (tripleA N₁ N₂ X Y * tripleA N₁ N₂ X Y)) ≤
        lowB X := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : min (min (lowB X) (lowB Y)) (min (tripleA N₁ N₂ X Y) (tripleA N₁ N₂ X Y * tripleA N₁ N₂ X Y)) ≤
        lowB Y := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : min (min (lowB X) (lowB Y)) (min (tripleA N₁ N₂ X Y) (tripleA N₁ N₂ X Y * tripleA N₁ N₂ X Y)) ≤
        min (tripleA N₁ N₂ X Y) (tripleA N₁ N₂ X Y * tripleA N₁ N₂ X Y) := min_le_right _ _
    refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun j0 => ?_) j1
      · exact lb_mono m3 (hab i)
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j0
        · exact lb_mono m1 (hyb i)
        · exact lb_mono m1 (hxb i)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j2
      · have := lowB_spec X _ hxX (Fin.natAdd (3 + 3) i)
        simp only [Fin.append_right] at this
        exact lb_mono m1 this
      · have := lowB_spec Y _ hyY (Fin.natAdd 3 i)
        simp only [Fin.append_right] at this
        exact lb_mono m2 this

variable (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)

/-- **The three-factor integrand** `(a, y, x) ↦ X(y, x) Y(a y⁻¹)`. -/
def tripleObj : VFObject (M := M) S ((3 + (3 + 3)) + (k + l)) :=
  (triplePull S k l).pullObj h00 hc hκ hs hv (VFObject.product hc X Y) (triple_good hc N₁ N₂ X Y hX hY hv)

/-- The base `S ∪ {(a, y, x)} ∪ {a y⁻¹}`. -/
def tripleBase (S : Set M) (a y x : Fin 3 → VF M) : Set M :=
  adjoinPt S (Fin.append a (Fin.append y x)) ∪ Set.range (vfValues (mu a y))

theorem tripleBase_left (S : Set M) (a y x : Fin 3 → VF M) :
    adjoinPt S (Fin.append a (Fin.append y x)) ⊆ tripleBase S a y x :=
  Set.subset_union_left

theorem tripleBase_yx (S : Set M) (a y x : Fin 3 → VF M) : adjoinPt S (Fin.append y x) ⊆ tripleBase S a y x := by
  rintro b (hb | ⟨j, rfl⟩)
  · exact Or.inl (Or.inl hb)
  · refine Or.inl (Or.inr ⟨Fin.natAdd 3 j, ?_⟩)
    show (Fin.append a (Fin.append y x) (Fin.natAdd 3 j)).val = (Fin.append y x j).val
    rw [Fin.append_right]

theorem tripleBase_mu (S : Set M) (a y x : Fin 3 → VF M) : adjoinPt S (mu a y) ⊆ tripleBase S a y x := by
  rintro b (hb | hb)
  · exact Or.inl (Or.inl hb)
  · exact Or.inr hb

/-- **The fibre of the integrand at `(a, y, x)` is `X_{(y, x)} × Y_{a y⁻¹}`.** -/
theorem fibre_tripleObj (a y x : Fin 3 → VF M) :
    extObj (tripleBase_left S a y x)
        (fibreObject (tripleObj hc N₁ N₂ X Y hX hY hv h00 hκ hs) (Fin.append a (Fin.append y x))) =
      VFObject.product hc (extObj (tripleBase_yx S a y x) (fibreObject X (Fin.append y x)))
        (extObj (tripleBase_mu S a y x) (fibreObject Y (mu a y))) := by
  have key : ∀ (zz : Fin (k + l) → VF M),
      thetaT (Fin.append (Fin.append a (Fin.append y x)) zz) =
        Fin.append (Fin.append (Fin.append y x) (fun i => zz (Fin.castAdd l i)))
          (Fin.append (mu a y) (fun i => zz (Fin.natAdd k i))) := by
    intro zz
    rw [thetaT, aT_append, yT_append, xT_append, tT_append, sT_append]
  refine obj_ext rfl (fun p => ?_) ?_
  · show ((thetaT (Fin.append (Fin.append a (Fin.append y x)) p.1), p.2) :
          Mixed M (((3 + 3) + k) + (3 + l)) (X.labels + Y.labels)) ∈ (VFObject.product hc X Y).carrier.carrier ↔
      (p.1, p.2) ∈ (mixedProductDomain (extObj (tripleBase_yx S a y x) (fibreObject X (Fin.append y x))).carrier
        (extObj (tripleBase_mu S a y x) (fibreObject Y (mu a y))).carrier).carrier
    rw [mem_prod_triple, mem_mixedProductDomain, aT_append, yT_append, xT_append, tT_append, sT_append]
    rfl
  · rintro ⟨zz, t⟩ hA hB
    have hA' : ((thetaT (Fin.append (Fin.append a (Fin.append y x)) zz), t) :
        Mixed M (((3 + 3) + k) + (3 + l)) (X.labels + Y.labels)) ∈ (VFObject.product hc X Y).carrier.carrier := hA
    have hB' : (zz, t) ∈ (mixedProductDomain (extObj (tripleBase_yx S a y x) (fibreObject X (Fin.append y x))).carrier
        (extObj (tripleBase_mu S a y x) (fibreObject Y (mu a y))).carrier).carrier := hB
    show gammaMapValue (productForm hc X Y) ⟨(thetaT (Fin.append (Fin.append a (Fin.append y x)) zz), t), hA'⟩ =
      gammaMapValue (productForm hc (extObj (tripleBase_yx S a y x) (fibreObject X (Fin.append y x)))
        (extObj (tripleBase_mu S a y x) (fibreObject Y (mu a y)))) ⟨(zz, t), hB'⟩
    rw [productForm_value, productForm_value]
    congr 1
    · refine gammaMapValue_congr X.form _ _ ?_
      show ((thetaT (Fin.append (Fin.append a (Fin.append y x)) zz) ∘ Fin.castAdd (3 + l), t ∘ Fin.castAdd Y.labels) :
          Mixed M ((3 + 3) + k) X.labels) = (Fin.append (Fin.append y x) (zz ∘ Fin.castAdd l), t ∘ Fin.castAdd Y.labels)
      rw [key zz]
      refine Prod.ext ?_ rfl
      funext j
      simp only [Function.comp_apply, Fin.append_left]
      rfl
    · refine gammaMapValue_congr Y.form _ _ ?_
      show ((thetaT (Fin.append (Fin.append a (Fin.append y x)) zz) ∘ Fin.natAdd ((3 + 3) + k),
          t ∘ Fin.natAdd X.labels) : Mixed M (3 + l) Y.labels) =
        (Fin.append (mu a y) (zz ∘ Fin.natAdd k), t ∘ Fin.natAdd X.labels)
      rw [key zz]
      refine Prod.ext ?_ rfl
      funext j
      simp only [Function.comp_apply, Fin.append_right]
      rfl

variable (G) in
/-- **The value of the integrand at `(a, y, x)` is the value of `X` at `(y, x)` times the value of `Y` at
`a y⁻¹`.** -/
theorem valueAt_tripleObj (a y x : Fin 3 → VF M) :
    baseChangeKRC hc G (tripleBase_left S a y x)
        (valueAt hc G (n := 3 + (3 + 3)) (k := k + l) (tripleObj hc N₁ N₂ X Y hX hY hv h00 hκ hs)
          (Fin.append a (Fin.append y x))) =
      baseChangeKRC hc G (tripleBase_yx S a y x) (valueAt hc G (n := 3 + 3) (k := k) X (Fin.append y x)) *
        baseChangeKRC hc G (tripleBase_mu S a y x) (valueAt hc G (n := 3) (k := l) Y (mu a y)) := by
  show toKRC hc G _ (baseChange hc G (tripleBase_left S a y x)
      (cls hc (fibreObject (tripleObj hc N₁ N₂ X Y hX hY hv h00 hκ hs) (Fin.append a (Fin.append y x))))) =
    toKRC hc G _ (baseChange hc G (tripleBase_yx S a y x) (cls hc (fibreObject X (Fin.append y x)))) *
      toKRC hc G _ (baseChange hc G (tripleBase_mu S a y x) (cls hc (fibreObject Y (mu a y))))
  rw [baseChange_cls, baseChange_cls, baseChange_cls, fibre_tripleObj, ← map_mul]
  exact congrArg _ (ringClass_product G hc _ _ _)

end Object

end FourierSection2.Bounded.SL2Psi
