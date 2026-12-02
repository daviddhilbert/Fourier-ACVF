import FourierSection2.BoundedUnaryChart
import «section 6».ScalarCodeAlgebra
import «section 6».ScalarGammaValues

/-!
# Relatively unary maps of a clopen set, acting on all terms over it

A **unary map** (`UnaryMap S n`) of a clopen set `U ⊆ VFⁿ` is a definable bijection
`φ(x) = x[i := g(x)]` of `U` onto itself that moves one coordinate `i`, is continuous with a
continuous inverse `ψ(y) = y[i := g'(y)]`, maps bounded sets to bounded sets, and whose partial
derivative `d(x) = ∂g/∂xᵢ` exists at every point of `U`, is nonzero, has a definable code and has
locally constant valuation. `g` need not be affine in `xᵢ`.

For every object `X` of `μ_Γ VF^⋄[n + k]` lying over `U` (its first `n` coordinates are in `U`), the
map `(x, z, t) ↦ (φ(x), z, t)` is a unary chart (`UnaryMap.chart`) with Jacobian `v(d(x))`, so
**`X` is isomorphic to its transport** `UnaryMap.push X`, whose form at `(φ(x), z, t)` is
`ω_X(x, z, t) / v(d(x))` (`UnaryMap.push_form`, `UnaryMap.iso`, `UnaryMap.cls_push`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

/-- **A relatively unary definable bijection** of a clopen set `U ⊆ VFⁿ` onto itself. -/
structure UnaryMap (S : Set M) (n : ℕ) where
  /-- The clopen domain. -/
  U : Set (Fin n → VF M)
  U_clopen : IsClopen U
  /-- The coordinate that moves. -/
  coord : Fin n
  /-- The new value of the moving coordinate. -/
  g : (Fin n → VF M) → VF M
  /-- The new value of the moving coordinate under the inverse. -/
  ginv : (Fin n → VF M) → VF M
  gcode : (Fin n → M) → M
  gcode_def : S.DefinableFun LRV gcode
  gcode_eq : ∀ x : Fin n → VF M, gcode (vfValues x) = (g x).val
  ginvcode : (Fin n → M) → M
  ginvcode_def : S.DefinableFun LRV ginvcode
  ginvcode_eq : ∀ x : Fin n → VF M, ginvcode (vfValues x) = (ginv x).val
  /-- `U` is definable. -/
  U_def : S.Definable LRV (vfValues '' U)
  maps_to : ∀ x ∈ U, Function.update x coord (g x) ∈ U
  inv_maps_to : ∀ y ∈ U, Function.update y coord (ginv y) ∈ U
  left_inv : ∀ x ∈ U, ginv (Function.update x coord (g x)) = x coord
  right_inv : ∀ y ∈ U, g (Function.update y coord (ginv y)) = y coord
  cont : ContinuousOn g U
  cont_inv : ContinuousOn ginv U
  bounded : ∀ γ : Gamma M, ∃ δ : Gamma M, ∀ x ∈ U, (∀ j, γ.val ≤ vfValue (x j)) → δ.val ≤ vfValue (g x)
  /-- The partial derivative `∂g/∂xᵢ`. -/
  d : (Fin n → VF M) → VF M
  dcode : (Fin n → M) → M
  dcode_def : S.DefinableFun LRV dcode
  dcode_eq : ∀ x : Fin n → VF M, dcode (vfValues x) = (d x).val
  d_ne : ∀ x ∈ U, d x ≠ 0
  d_loc : ∀ x ∈ U, ∃ ρ : Gamma M, ∀ y ∈ U, Congruent (fun _ => ρ) x y → vfValue (d y) = vfValue (d x)
  partial_deriv : ∀ x ∈ U, HasVFPartialAt (fun y => Function.update y coord (g y)) x coord coord (d x)

namespace UnaryMap

variable {S : Set M} {n : ℕ} (φ : UnaryMap (M := M) S n)

/-- The map `φ` on `VFⁿ`. -/
def F (x : Fin n → VF M) : Fin n → VF M := Function.update x φ.coord (φ.g x)

/-- The inverse `ψ` on `VFⁿ`. -/
def Finv (y : Fin n → VF M) : Fin n → VF M := Function.update y φ.coord (φ.ginv y)

theorem Finv_F {x : Fin n → VF M} (hx : x ∈ φ.U) : φ.Finv (φ.F x) = x := by
  funext j
  by_cases hj : j = φ.coord
  · subst hj
    simp only [Finv, F, Function.update_self]
    exact φ.left_inv x hx
  · simp only [Finv, F, Function.update_of_ne hj]

theorem F_Finv {y : Fin n → VF M} (hy : y ∈ φ.U) : φ.F (φ.Finv y) = y := by
  funext j
  by_cases hj : j = φ.coord
  · subst hj
    simp only [Finv, F, Function.update_self]
    exact φ.right_inv y hy
  · simp only [Finv, F, Function.update_of_ne hj]

/-! ### The map on `VFⁿ⁺ᵏ` -/

variable {k : ℕ}

/-- The first `n` coordinates. -/
def proj (w : Fin (n + k) → VF M) : Fin n → VF M := fun j => w (Fin.castAdd k j)

/-- The extension `(x, z) ↦ (φ(x), z)` to `VFⁿ⁺ᵏ`. -/
def Fe (w : Fin (n + k) → VF M) : Fin (n + k) → VF M :=
  Function.update w (Fin.castAdd k φ.coord) (φ.g (proj w))

/-- The extension of the inverse. -/
def Feinv (w : Fin (n + k) → VF M) : Fin (n + k) → VF M :=
  Function.update w (Fin.castAdd k φ.coord) (φ.ginv (proj w))

theorem proj_update (w : Fin (n + k) → VF M) (c : VF M) :
    proj (Function.update w (Fin.castAdd k φ.coord) c) = Function.update (proj w) φ.coord c := by
  funext j
  by_cases hj : j = φ.coord
  · subst hj
    simp only [proj, Function.update_self]
  · have hj' : Fin.castAdd k j ≠ Fin.castAdd k φ.coord := fun h => hj (Fin.castAdd_inj.mp h)
    simp only [proj, Function.update_of_ne hj, Function.update_of_ne hj']

theorem proj_Fe (w : Fin (n + k) → VF M) : proj (φ.Fe w) = φ.F (proj w) := φ.proj_update w _

theorem proj_Feinv (w : Fin (n + k) → VF M) : proj (φ.Feinv w) = φ.Finv (proj w) := φ.proj_update w _

theorem Feinv_Fe {w : Fin (n + k) → VF M} (hw : proj w ∈ φ.U) : φ.Feinv (φ.Fe w) = w := by
  funext j
  by_cases hj : j = Fin.castAdd k φ.coord
  · subst hj
    rw [Feinv, Function.update_self, proj_Fe]
    exact φ.left_inv (proj w) hw
  · rw [Feinv, Function.update_of_ne hj, Fe, Function.update_of_ne hj]

theorem Fe_Feinv {w : Fin (n + k) → VF M} (hw : proj w ∈ φ.U) : φ.Fe (φ.Feinv w) = w := by
  funext j
  by_cases hj : j = Fin.castAdd k φ.coord
  · subst hj
    rw [Fe, Function.update_self, proj_Feinv]
    exact φ.right_inv (proj w) hw
  · rw [Fe, Function.update_of_ne hj, Feinv, Function.update_of_ne hj]

theorem proj_Fe_mem {w : Fin (n + k) → VF M} (hw : proj w ∈ φ.U) : proj (φ.Fe w) ∈ φ.U := by
  rw [proj_Fe]
  exact φ.maps_to _ hw

theorem proj_Feinv_mem {w : Fin (n + k) → VF M} (hw : proj w ∈ φ.U) : proj (φ.Feinv w) ∈ φ.U := by
  rw [proj_Feinv]
  exact φ.inv_maps_to _ hw

theorem continuous_proj : Continuous (proj (M := M) (n := n) (k := k)) :=
  continuous_pi (fun _ => continuous_apply _)

theorem continuousOn_Fe : ContinuousOn (φ.Fe (k := k)) (proj ⁻¹' φ.U) := by
  refine continuousOn_pi.mpr (fun j => ?_)
  by_cases hj : j = Fin.castAdd k φ.coord
  · subst hj
    simp only [Fe, Function.update_self]
    exact φ.cont.comp continuous_proj.continuousOn (fun w hw => hw)
  · simp only [Fe, Function.update_of_ne hj]
    exact (continuous_apply j).continuousOn

theorem continuousOn_Feinv : ContinuousOn (φ.Feinv (k := k)) (proj ⁻¹' φ.U) := by
  refine continuousOn_pi.mpr (fun j => ?_)
  by_cases hj : j = Fin.castAdd k φ.coord
  · subst hj
    simp only [Feinv, Function.update_self]
    exact φ.cont_inv.comp continuous_proj.continuousOn (fun w hw => hw)
  · simp only [Feinv, Function.update_of_ne hj]
    exact (continuous_apply j).continuousOn

theorem isClopen_proj_preimage : IsClopen (proj ⁻¹' φ.U : Set (Fin (n + k) → VF M)) :=
  φ.U_clopen.preimage continuous_proj

/-! ### Codes -/

/-- The codes of `(w, t) ↦ (Fe w, t)`. -/
def feCodes {r : ℕ} (z : Fin (n + k) ⊕ Fin r → M) : Fin (n + k) ⊕ Fin r → M :=
  Sum.elim (Function.update (z ∘ Sum.inl) (Fin.castAdd k φ.coord)
    (φ.gcode (fun j => z (.inl (Fin.castAdd k j))))) (z ∘ Sum.inr)

theorem feCodes_definable {r : ℕ} : S.DefinableMap LRV (φ.feCodes (k := k) (r := r)) := by
  rintro (l | l)
  · by_cases hl : l = Fin.castAdd k φ.coord
    · have he : (fun z : Fin (n + k) ⊕ Fin r → M => φ.feCodes z (.inl l)) =
          fun z => φ.gcode (fun j => z (.inl (Fin.castAdd k j))) := by
        funext z
        simp [feCodes, hl]
      rw [he]
      exact φ.gcode_def.comp (fun j => Set.DefinableFun.proj LRV)
    · have he : (fun z : Fin (n + k) ⊕ Fin r → M => φ.feCodes z (.inl l)) = fun z => z (.inl l) := by
        funext z
        simp [feCodes, hl]
      rw [he]
      exact Set.DefinableFun.proj LRV
  · exact Set.DefinableFun.proj LRV

omit [M ⊨ Axioms.ACVF] in
theorem vfValues_update {m : ℕ} (x : Fin m → VF M) (i : Fin m) (c : VF M) :
    vfValues (Function.update x i c) = Function.update (vfValues x) i c.val := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [vfValues]
  · simp [vfValues, hj]

theorem feCodes_mixedValues {r : ℕ} (p : Mixed M (n + k) r) :
    φ.feCodes (mixedValues p) = mixedValues ((φ.Fe p.1, p.2) : Mixed M (n + k) r) := by
  funext l
  rcases l with l | l
  · show Function.update (vfValues p.1) (Fin.castAdd k φ.coord)
        (φ.gcode (fun j => (p.1 (Fin.castAdd k j)).val)) l = vfValues (φ.Fe p.1) l
    have h := φ.gcode_eq (proj p.1)
    have h' : vfValues (proj p.1) = fun j => (p.1 (Fin.castAdd k j)).val := rfl
    rw [h'] at h
    rw [h, Fe, vfValues_update]
  · rfl

/-! ### The chart on a term over `U` -/

section Term

variable {k : ℕ} (X : VFObject (M := M) S (n + k))

/-- The definable map `(w, t) ↦ (Fe w, t)` on `X`. -/
def mapUniv : Map X.carrier (DefSet.univ (rawMixedSpace (M := M) (n + k) X.labels) S) :=
  Map.ofCodes _ (fun p : Mixed M (n + k) X.labels => (φ.Fe p.1, p.2))
    φ.feCodes φ.feCodes_definable
    (fun z => by
      have h := φ.feCodes_mixedValues ((rawMixedSpace (M := M) (n + k) X.labels).decode z)
      rw [mixedValues_decode] at h
      rw [h]
      exact mixedValues_mem_domain _)
    (fun z => by
      apply mixedValues_injective
      rw [mixedValues_decode]
      have h := φ.feCodes_mixedValues ((rawMixedSpace (M := M) (n + k) X.labels).decode z)
      rw [mixedValues_decode] at h
      exact h)

/-- The image of `X`. -/
def image : DefSet (rawMixedSpace (M := M) (n + k) X.labels) S := (φ.mapUniv X).image

/-- The map onto the image. -/
def map : Map X.carrier (φ.image X) := (φ.mapUniv X).toImage

theorem map_val (p : X.carrier) : (φ.map X p).val = (φ.Fe p.val.1, p.val.2) := rfl

variable (hX : ∀ q ∈ X.carrier.carrier, proj q.1 ∈ φ.U)

include hX in
theorem mem_image (y : Fin (n + k) → VF M) (t : Fin X.labels → RVInfinity M) :
    (y, t) ∈ (φ.image X).carrier ↔ proj y ∈ φ.U ∧ (φ.Feinv y, t) ∈ X.carrier.carrier := by
  constructor
  · rintro ⟨p, hp⟩
    have hp' : ((φ.Fe p.val.1, p.val.2) : Mixed M (n + k) X.labels) = (y, t) := hp
    obtain ⟨h1, h2⟩ := Prod.mk.inj hp'
    have hw := hX p.val p.property
    refine ⟨h1 ▸ φ.proj_Fe_mem hw, ?_⟩
    rw [← h1, ← h2, φ.Feinv_Fe hw]
    exact p.property
  · rintro ⟨hy, hx⟩
    refine ⟨⟨(φ.Feinv y, t), hx⟩, ?_⟩
    show ((φ.Fe (φ.Feinv y), t) : Mixed M (n + k) X.labels) = (y, t)
    rw [φ.Fe_Feinv hy]

include hX in
theorem map_bijective : Function.Bijective (φ.map X) := by
  refine ⟨fun p q hpq => ?_, map_toImage_surjective _⟩
  have h := congrArg Subtype.val hpq
  rw [map_val, map_val] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e : p.val.1 = q.val.1 := by
    have := congrArg φ.Feinv h1
    rwa [φ.Feinv_Fe (hX p.val p.property), φ.Feinv_Fe (hX q.val q.property)] at this
  exact Subtype.ext (Prod.ext e h2)

variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hX hv in
theorem image_fibre_clopen (t : Fin X.labels → RVInfinity M) : IsClopen (vfFibre (φ.image X).carrier t) := by
  have he : vfFibre (φ.image X).carrier t = proj ⁻¹' φ.U ∩ φ.Feinv ⁻¹' vfFibre X.carrier.carrier t := by
    ext y
    exact φ.mem_image X hX y t
  rw [he]
  have hXc := X.proper.clopen_fibres hv t
  exact ⟨φ.continuousOn_Feinv.preimage_isClosed_of_isClosed φ.isClopen_proj_preimage.isClosed hXc.isClosed,
    φ.continuousOn_Feinv.isOpen_inter_preimage φ.isClopen_proj_preimage.isOpen hXc.isOpen⟩

include hX in
theorem image_bounded : VFBounded (φ.image X).carrier := by
  obtain ⟨γ, hγ⟩ := X.proper.vfBounded
  obtain ⟨δ, hδ⟩ := φ.bounded γ
  refine ⟨min γ δ, ?_⟩
  rintro _ ⟨p, rfl⟩ l
  have hx : ∀ l, γ.val ≤ vfValue (p.val.1 l) := hγ p.val p.property
  show (min γ δ).val ≤ vfValue (φ.Fe p.val.1 l)
  by_cases hl : l = Fin.castAdd k φ.coord
  · subst hl
    rw [Fe, Function.update_self]
    exact (show (min γ δ).val ≤ δ.val from min_le_right γ δ).trans
      (hδ (proj p.val.1) (hX p.val p.property) (fun j => hx _))
  · rw [Fe, Function.update_of_ne hl]
    exact (show (min γ δ).val ≤ γ.val from min_le_left γ δ).trans (hx l)

/-- The map `p ↦ d(x)` on `X`. -/
def dMap : Map X.carrier (DefSet.univ (rawVFSpace (M := M) 1) S) := by
  let P := rawMixedSpace (M := M) (n + k) X.labels
  let Fc (z : Fin (n + k) ⊕ Fin X.labels → M) : Fin 1 → M :=
    fun _ => φ.dcode (fun j => z (.inl (Fin.castAdd k j)))
  let value (p : Mixed M (n + k) X.labels) : Fin 1 → VF M := fun _ => φ.d (proj p.1)
  have hF : S.DefinableMap LRV Fc := fun _ => φ.dcode_def.comp (fun _ => Set.DefinableFun.proj LRV)
  have hCode (z : P.domain) : vfValues (value (P.decode z)) = Fc z.val := by
    have h := mixedValues_decode z
    funext l
    show (φ.d (proj (P.decode z).1)).val = φ.dcode (fun j => z.val (.inl (Fin.castAdd k j)))
    rw [← φ.dcode_eq]
    congr 1
    funext j
    exact congrFun h (.inl (Fin.castAdd k j))
  exact Map.ofCodes X.carrier value Fc hF (fun z => ⟨value (P.decode z), hCode z⟩)
    (fun z => vfValues_injective ((vfValues_decode _).trans (hCode z).symm))

/-- **The valuation of the Jacobian**, `p ↦ v(d(x))`, on `X`. -/
def jac : Map X.carrier (DefSet.univ (rawGammaPresentation (M := M)) S) :=
  (scalarGammaValueMap S).comp (φ.dMap X)

include hX in
theorem jac_value (p : X.carrier) : (gammaMapValue (φ.jac X) p).val = vfValue (φ.d (proj p.val.1)) :=
  scalarGammaValueMap_nonzero S (fun _ => φ.d (proj p.val.1)) (φ.d_ne _ (hX p.val p.property))

include hX in
theorem jac_loc : DiamondIntegral.Section6.TransportedForms.LocallyConstantOnFibres (φ.jac X) := by
  intro p
  obtain ⟨ρ, hρ⟩ := φ.d_loc (proj p.val.1) (hX p.val p.property)
  refine ⟨ρ, fun q _ hpq => ?_⟩
  apply Subtype.ext
  rw [φ.jac_value X hX q, φ.jac_value X hX p]
  exact hρ (proj q.val.1) (hX q.val q.property) (fun j => hpq (Fin.castAdd k j))

theorem proj_add_single (w : Fin (n + k) → VF M) (t : VF M) :
    proj (w + Pi.single (Fin.castAdd k φ.coord) t) = proj w + Pi.single φ.coord t := by
  funext j
  simp only [proj, Pi.add_apply]
  by_cases hj : j = φ.coord
  · subst hj
    simp
  · have hj' : Fin.castAdd k j ≠ Fin.castAdd k φ.coord := fun h => hj (Fin.castAdd_inj.mp h)
    simp [hj, hj']

theorem fe_partial (w : Fin (n + k) → VF M) (hw : proj w ∈ φ.U) :
    HasVFPartialAt (φ.Fe (k := k)) w (Fin.castAdd k φ.coord) (Fin.castAdd k φ.coord) (φ.d (proj w)) := by
  intro ε
  obtain ⟨δ, hδ⟩ := φ.partial_deriv (proj w) hw ε
  refine ⟨δ, fun t ht hclose => ?_⟩
  have h := hδ t ht hclose
  simp only [Function.update_self] at h
  simp only [Fe, Function.update_self, φ.proj_add_single]
  exact h

/-- **The unary chart of `φ` on a term over `U`.** -/
def chart : UnaryChart (G := G) X (φ.image X) where
  map := φ.map X
  F := φ.Fe
  map_val := φ.map_val X
  bijective := φ.map_bijective X hX
  coord := Fin.castAdd k φ.coord
  unary := fun x j hj => by simp only [Fe, Function.update_of_ne hj]
  continuous := fun t => φ.continuousOn_Fe.mono (fun w hw => hX (w, t) hw)
  target_clopen := φ.image_fibre_clopen X hX hv
  bounded := φ.image_bounded X hX
  jac := φ.jac X
  jac_loc := φ.jac_loc X hX
  partial_deriv := fun p _ => ⟨φ.d (proj p.val.1), φ.fe_partial p.val.1 (hX p.val p.property),
    (φ.jac_value X hX p).symm⟩

variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))

/-- **The transport of a term over `U`**: the image of `X`, with the form at `(φ(x), z, t)` equal to
`ω_X(x, z, t) / v(d(x))`. -/
def push : VFObject (M := M) S (n + k) :=
  (φ.chart (G := G) X hX hv).target (G := G) h00 hc hκ hs hv hsmall hΓ

theorem push_carrier : (φ.push (G := G) X hX hv h00 hc hκ hs hsmall hΓ).carrier = φ.image X := rfl

/-- The form of the transport. -/
theorem push_form (p : X.carrier) :
    gammaMapValue (φ.push (G := G) X hX hv h00 hc hκ hs hsmall hΓ).form (φ.map X p) =
      gammaMapValue X.form p / gammaMapValue (φ.jac X) p :=
  (φ.chart (G := G) X hX hv).target_form (G := G) h00 hc hκ hs hv hsmall hΓ p

/-- **`X` is isomorphic to its transport.** -/
theorem iso : Isomorphic G X (φ.push (G := G) X hX hv h00 hc hκ hs hsmall hΓ) :=
  (φ.chart (G := G) X hX hv).iso (G := G) h00 hc hκ hs hv hsmall hΓ

/-- **The class of the transport is the class of `X`.** -/
theorem cls_push :
    cls hc (φ.push (G := G) X hX hv h00 hc hκ hs hsmall hΓ) = (cls hc X : KD hc G S) :=
  (φ.chart (G := G) X hX hv).cls_target (G := G) h00 hc hκ hs hv hsmall hΓ

end Term

end UnaryMap

end FourierSection2.Bounded
