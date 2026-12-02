import FourierSection2.BoundedNonzero
import FourierSection2.BoundedFunctions

/-!
# Translations are morphisms of `μ_Γ VF^⋄` (change of variables)

For an object `A` of `μ_Γ VF^⋄[n]` over `S` and a tuple `w ∈ VFⁿ` with coordinates in `S` that
vanishes off one coordinate `i`, the translate `A + w` is an object (`translate`), and
`x ↦ x + w` is a morphism `A → A + w` (`translate_iso`): it is relatively unary at `i`, a proper
covariant homeomorphism (diamond's `rvLabelTranslation`), and has Jacobian `1`.

Consequences: `cls_translate` (same class in `K μ_Γ VF^⋄[*]`) and `integral_translate`
(translation invariance of the integral of a representative). A translation by an arbitrary
tuple is a composition of such steps.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
variable (h00 : M ⊨ Axioms.ACVF00) (hc : CanonicalStructure.IsCanonical (M := M))
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable {S : Set M} (hsmall : Cardinal.mk S < κ)
variable (hΓ : NontrivialDefinableGamma (⟨S, ∅⟩ : ParameterBase M))
variable {n : ℕ}

/-- The constant displacement `w` on a definable set, for `w` with coordinates in `S`. -/
def constShift {r : ℕ} (A : DefSet (rawMixedSpace (M := M) n r) S) (w : Fin n → VF M)
    (hw : ∀ j, (w j).val ∈ S) : Map A (DefSet.univ (rawVFSpace (M := M) n) S) :=
  Map.ofCodes _ (fun _ => w) (fun _ => vfValues w)
    (fun j => LRV.definableFun_const _ (hw j))
    (fun _ => ⟨w, rfl⟩)
    (fun _ => vfValues_injective ((vfValues_decode _).trans rfl))

theorem constShift_const {r : ℕ} (A : DefSet (rawMixedSpace (M := M) n r) S) (w : Fin n → VF M)
    (hw : ∀ j, (w j).val ∈ S) :
    ∀ p z : A, p.val.2 = z.val.2 → constShift A w hw p = constShift A w hw z := fun _ _ _ => rfl

variable (A : VFObject (M := M) S n) (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ S)

/-- The translated set `A + w`. -/
def translateSet : DefSet (rawMixedSpace (M := M) n A.labels) S :=
  (rvLabelTranslationMap (constShift A.carrier w hw)).image

theorem mem_translateSet (p : Mixed M n A.labels) :
    p ∈ (translateSet A w hw).carrier ↔ (p.1 - w, p.2) ∈ A.carrier.carrier := by
  constructor
  · rintro ⟨q, rfl⟩
    have he : ((fun i => q.val.1 i) + w - w, q.val.2) = q.val := by
      rw [add_sub_cancel_right]
      rfl
    show ((fun i => q.val.1 i) + w - w, q.val.2) ∈ A.carrier.carrier
    rw [he]
    exact q.property
  · intro hp
    refine ⟨⟨(p.1 - w, p.2), hp⟩, Prod.ext ?_ rfl⟩
    show (fun i => (p.1 - w) i) + w = p.1
    exact sub_add_cancel p.1 w

/-- A lower bound for the values of the coordinates of a tuple. -/
theorem exists_value_bound (γ : Gamma M) (w : Fin n → VF M) :
    ∃ β : Gamma M, β ≤ γ ∧ ∀ j, β.val ≤ vfValue (w j) := by
  have hβ : ∀ j, ∃ β : Gamma M, β.val ≤ vfValue (w j) := by
    intro j
    by_cases h0 : w j = 0
    · exact ⟨1, by rw [h0]; exact (gamma_lt_value_zero (1 : Gamma M)).le⟩
    · exact ⟨finiteValue (w j) h0, le_rfl⟩
  choose β hβ' using hβ
  have hne : (insert γ (Finset.univ.image β)).Nonempty := ⟨γ, Finset.mem_insert_self _ _⟩
  refine ⟨(insert γ (Finset.univ.image β)).min' hne,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun j => ?_⟩
  have hmem : β j ∈ insert γ (Finset.univ.image β) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have h := Finset.min'_le (insert γ (Finset.univ.image β)) (β j) hmem
  exact (show ((insert γ (Finset.univ.image β)).min' hne).val ≤ (β j).val from h).trans (hβ' j)

theorem translateSet_bounded : VFBounded (translateSet A w hw).carrier := by
  obtain ⟨γ, hγ⟩ := A.proper.vfBounded
  obtain ⟨β, hβγ, hβ⟩ := exists_value_bound γ w
  refine ⟨β, fun p hp i => ?_⟩
  have h : γ.val ≤ vfValue ((p.1 - w) i) := hγ _ ((mem_translateSet A w hw p).mp hp) i
  have hm := min_le_value_of_sub ((p.1 - w) i) (p.1 i)
  have he : (p.1 - w) i - p.1 i = -(w i) := by
    show p.1 i - w i - p.1 i = -(w i)
    ring
  rw [he, show vfValue (-(w i)) = vfValue (w i) by
    have := vfValue_sub_comm (0 : VF M) (w i); simpa using this] at hm
  exact (le_min ((show β.val ≤ γ.val from hβγ).trans h) (hβ i)).trans hm

include h00 hc hκ hs hv in
theorem translateSet_proper : ProperInvariant S (translateSet A w hw).carrier :=
  rvLabelTranslation_image_proper (constShift A.carrier w hw) (constShift_const A.carrier w hw)
    h00 hc hκ hs hv A.proper (translateSet_bounded A w hw)

/-- The translation `x ↦ x + w`, as a definable bijection `A → A + w`. -/
def translateMap : Map A.carrier (translateSet A w hw) := rvLabelTranslation (constShift A.carrier w hw)

theorem translateMap_val (p : A.carrier) :
    (translateMap A w hw p).val = ((fun i => p.val.1 i) + w, p.val.2) := rfl

theorem translateMap_bijective : Function.Bijective (translateMap A w hw) :=
  rvLabelTranslation_bijective (constShift A.carrier w hw) (constShift_const A.carrier w hw)

/-- The form of `A + w`: the form of `A` at `x - w`. -/
def translateForm : Map (translateSet A w hw) (DefSet.univ (rawGammaPresentation (M := M)) S) :=
  A.form.comp ((translateMap A w hw).inverse (translateMap_bijective A w hw))

theorem translateForm_value (p : A.carrier) :
    gammaMapValue (translateForm A w hw) (translateMap A w hw p) = gammaMapValue A.form p := by
  show gammaMapValue A.form (((translateMap A w hw).inverse (translateMap_bijective A w hw))
    (translateMap A w hw p)) = _
  rw [Map.inverse_apply]

theorem translateForm_value' (x : Fin n → VF M) (t : Fin A.labels → RVInfinity M)
    (hx : (x, t) ∈ (translateSet A w hw).carrier) :
    gammaMapValue (translateForm A w hw) ⟨(x, t), hx⟩ =
      gammaMapValue A.form ⟨(x - w, t), (mem_translateSet A w hw (x, t)).mp hx⟩ := by
  have he : translateMap A w hw ⟨(x - w, t), (mem_translateSet A w hw (x, t)).mp hx⟩ = ⟨(x, t), hx⟩ := by
    apply Subtype.ext
    rw [translateMap_val]
    exact Prod.ext (sub_add_cancel x w) rfl
  rw [← he, translateForm_value]

/-- **The translate `A + w`**, an object of `μ_Γ VF^⋄[n]`. -/
def translate : VFObject (M := M) S n where
  labels := A.labels
  carrier := translateSet A w hw
  form := translateForm A w hw
  proper := translateSet_proper G h00 hc hκ hs hv A w hw
  formCovariant t := by
    obtain ⟨α, hα, hcov⟩ := A.formCovariant t
    refine ⟨α, hα, fun (x y : Fin n → VF M) hx hy hxy => ?_⟩
    rw [translateForm_value', translateForm_value']
    refine hcov _ _ _ _ (fun i => ?_)
    have h := hxy i
    have he : (x - w) i - (y - w) i = x i - y i := by
      show x i - w i - (y i - w i) = x i - y i
      ring
    rw [he]
    exact h
  finiteRV (x : Fin n → VF M) :=
    (A.finiteRV (x - w)).subset (fun t ht => (mem_translateSet A w hw (x, t)).mp ht)

include hsmall hΓ in
/-- **Translations are morphisms**: `A ≅ A + w` when `w` vanishes off one coordinate. -/
theorem translate_iso (i : Fin n) (hi : ∀ j, j ≠ i → w j = 0) :
    Isomorphic G A (translate G h00 hc hκ hs hv A w hw) := by
  have homeo := rvLabelTranslation_properHomeomorphism (G := G) (constShift A.carrier w hw)
    (constShift_const A.carrier w hw) h00 hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine hκ hs hv hsmall hΓ
    A.proper (translateSet_bounded A w hw)
  obtain ⟨K, -⟩ := DiamondIntegral.Section6.DiamondGroupoid.morphism_of_step (G := G) h00 hc hs hsmall
    (A := A) (B := translate G h00 hc hκ hs hv A w hw) (translateMap A w hw) homeo
    (Or.inr ⟨i, fun p j hj => by
      show p.val.1 j + w j = p.val.1 j
      rw [hi j hj, add_zero]⟩)
    (fun p _ => by
      obtain ⟨Lm, hL, hdet⟩ := rvLabelTranslation_unit_derivative (G := G) (constShift A.carrier w hw)
        (constShift_const A.carrier w hw) A.proper hv p
      refine ⟨Lm, hL, ?_⟩
      rw [hdet]
      have hf : gammaMapValue (translate G h00 hc hκ hs hv A w hw).form (translateMap A w hw p) =
          gammaMapValue A.form p := translateForm_value A w hw p
      rw [hf, div_self' (gammaMapValue A.form p)]
      exact vfValue_one)
  exact ⟨K⟩

include hsmall hΓ in
/-- **Translation invariance of the class.** -/
theorem cls_translate (i : Fin n) (hi : ∀ j, j ≠ i → w j = 0) :
    cls hc (translate G h00 hc hκ hs hv A w hw) = (cls hc A : KD hc G S) :=
  (ringClass_iso G hc _ (translate_iso G h00 hc hκ hs hv hsmall hΓ A w hw i hi)).symm

/-! ### Arbitrary translations -/

include h00 hκ hs hv in
theorem translate_congr {w w' : Fin n → VF M} (h : w = w') (hw : ∀ j, (w j).val ∈ S)
    (hw' : ∀ j, (w' j).val ∈ S) :
    translate G h00 hc hκ hs hv A w hw = translate G h00 hc hκ hs hv A w' hw' := by
  subst h
  rfl

include h00 hκ hs hv in
/-- Translating twice is translating by the sum. -/
theorem translate_translate (w₁ w₂ : Fin n → VF M) (hw₁ : ∀ j, (w₁ j).val ∈ S)
    (hw₂ : ∀ j, (w₂ j).val ∈ S) (hw₁₂ : ∀ j, ((w₁ + w₂) j).val ∈ S) :
    translate G h00 hc hκ hs hv (translate G h00 hc hκ hs hv A w₁ hw₁) w₂ hw₂ =
      translate G h00 hc hκ hs hv A (w₁ + w₂) hw₁₂ := by
  have hsub : ∀ x : Fin n → VF M, x - w₂ - w₁ = x - (w₁ + w₂) := fun x => by
    rw [sub_sub, add_comm]
  refine obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
  · show p ∈ (translateSet (translate G h00 hc hκ hs hv A w₁ hw₁) w₂ hw₂).carrier ↔
      p ∈ (translateSet A (w₁ + w₂) hw₁₂).carrier
    rw [mem_translateSet, mem_translateSet A (w₁ + w₂) hw₁₂]
    show (p.1 - w₂, p.2) ∈ (translateSet A w₁ hw₁).carrier ↔ _
    rw [mem_translateSet, hsub]
  · have h1 := translateForm_value' (translate G h00 hc hκ hs hv A w₁ hw₁) w₂ hw₂ p.1 p.2 hA
    have h2 := translateForm_value' A w₁ hw₁ (p.1 - w₂) p.2
      ((mem_translateSet (translate G h00 hc hκ hs hv A w₁ hw₁) w₂ hw₂ p).mp hA)
    have h3 := translateForm_value' A (w₁ + w₂) hw₁₂ p.1 p.2 hB
    refine (h1.trans h2).trans (Eq.trans ?_ h3.symm)
    congr 1
    exact Subtype.ext (Prod.ext (hsub p.1) rfl)

include hsmall hΓ in
/-- **Translations are morphisms**: `A ≅ A + w` for every `w` with coordinates in `S`
(`0 ∈ S` is used for the intermediate steps). -/
theorem translate_iso_all (h0 : (0 : VF M).val ∈ S) (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ S) :
    Isomorphic G A (translate G h00 hc hκ hs hv A w hw) := by
  have hE := DiamondIntegral.Section6.DiamondGroupoid.isomorphic_equivalence (G := G) (S := S) (n := n)
    h00 hc hκ.le hs hsmall hv
  have key : ∀ (s : Finset (Fin n)) (w : Fin n → VF M) (hw : ∀ j, (w j).val ∈ S),
      (∀ j, j ∉ s → w j = 0) → Isomorphic G A (translate G h00 hc hκ hs hv A w hw) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w hw hsupp
      have hw0 : w = 0 := funext fun j => hsupp j (Finset.notMem_empty j)
      subst hw0
      by_cases hn : n = 0
      · subst hn
        have hobj : translate G h00 hc hκ hs hv A (0 : Fin 0 → VF M) hw = A := by
          refine obj_ext rfl (fun p => ?_) (fun p hA hB => ?_)
          · show p ∈ (translateSet A 0 hw).carrier ↔ p ∈ A.carrier.carrier
            rw [mem_translateSet, sub_zero]
            rfl
          · have h := translateForm_value' A 0 hw p.1 p.2 hA
            refine h.trans ?_
            congr 1
            exact Subtype.ext (Prod.ext (sub_zero p.1) rfl)
        rw [hobj]
        exact hE.refl A
      · exact translate_iso G h00 hc hκ hs hv hsmall hΓ A 0 hw ⟨0, Nat.pos_of_ne_zero hn⟩
          (fun _ _ => rfl)
    | insert i s hi ih =>
      intro w hw hsupp
      let w₁ : Fin n → VF M := Function.update w i 0
      let w₂ : Fin n → VF M := Function.update 0 i (w i)
      have hw₁ : ∀ j, (w₁ j).val ∈ S := fun j => by
        by_cases hj : j = i
        · rw [hj]; simpa [w₁] using h0
        · simpa [w₁, hj] using hw j
      have hw₂ : ∀ j, (w₂ j).val ∈ S := fun j => by
        by_cases hj : j = i
        · rw [hj]; simpa [w₂] using hw i
        · simpa [w₂, hj] using h0
      have hsum : w₁ + w₂ = w := by
        funext j
        by_cases hj : j = i
        · rw [hj]; simp [w₁, w₂]
        · simp [w₁, w₂, hj]
      have h1 := ih w₁ hw₁ (fun j hj => by
        by_cases hji : j = i
        · rw [hji]; simp [w₁]
        · have := hsupp j (fun h => (Finset.mem_insert.mp h).elim hji hj)
          simpa [w₁, hji] using this)
      have h2 := translate_iso G h00 hc hκ hs hv hsmall hΓ
        (translate G h00 hc hκ hs hv A w₁ hw₁) w₂ hw₂ i (fun j hj => by simp [w₂, hj])
      rw [translate_translate G h00 hc hκ hs hv A w₁ w₂ hw₁ hw₂ (fun j => by rw [hsum]; exact hw j)] at h2
      have h3 := hE.trans h1 h2
      rwa [translate_congr G h00 hc hκ hs hv A hsum _ hw] at h3
  exact key Finset.univ w hw (fun j hj => (hj (Finset.mem_univ j)).elim)

include hsmall hΓ in
/-- **Translation invariance of the integral** of a representative. -/
theorem integral_translate {m k : ℕ} (X : VFObject (M := M) S (m + k)) (h0 : (0 : VF M).val ∈ S)
    (w : Fin (m + k) → VF M) (hw : ∀ j, (w j).val ∈ S) :
    integral hc G (translate G h00 hc hκ hs hv X w hw) = integral hc G X :=
  (integral_iso hc G (translate_iso_all G h00 hc hκ hs hv hsmall hΓ X h0 w hw)).symm

end FourierSection2.Bounded
