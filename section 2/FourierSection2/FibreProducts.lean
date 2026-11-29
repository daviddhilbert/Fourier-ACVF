import FourierSection2.FnModule
import Integration7.GammaFunZeroCoefficients
import Integration7.GammaFunJacobianCoefficients
import Integration7.DefinableMapPreimages

/-!
# Fibre products of families (for products in `fn(VFⁿ⁺¹, KRC)`)

For families `F = (U, f, ω)` and `G = (V, g, σ)` over the same VF space, the fibre product
`F ×_{VF} G` has domain `{(x, r, s) : (x, r) ∈ U, (x, s) ∈ V}`, the concatenated label map and
the form `ω(x, r) σ(x, s)`. Its fibre over `x` is the product of the fibres. Not in
`integration_in_acvf`, whose products are with constant objects only
(`selectedFamilyWeightedZeroProduct`, `Presentation.leftProduct`); the Γ-definability proof
follows upstream `gamma_weighted_zero_product_form_graph`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier VF RV)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open SpecialTransformations.Section4 (rawMixedSpace rawRVSpace)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2.FibreProducts

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {G : Base (M := M)} {S : Set M} {n a b : ℕ}

/-- `(x, r) ↦ (x, r ∘ τ)` on the whole mixed space. -/
def selectUniv (τ : Fin b → Fin a) :
    Map (DefSet.univ (rawMixedSpace (M := M) n a) S) (DefSet.univ (rawMixedSpace (M := M) n b) S) :=
  mixedRVSelectMap _ _ τ (fun _ _ => Set.mem_univ _)

/-- The fibre product of two mixed domains over their VF coordinates. -/
def fibreDomain (A : DefSet (rawMixedSpace (M := M) n a) S) (B : DefSet (rawMixedSpace (M := M) n b) S) :
    DefSet (rawMixedSpace (M := M) n (a+b)) S :=
  (definableMapPreimage (selectUniv (S := S) (n := n) (Fin.castAdd b)) A).inter
    (definableMapPreimage (selectUniv (S := S) (n := n) (Fin.natAdd a)) B)

omit [M ⊨ Axioms.ACVF] in
theorem mem_fibreDomain (A : DefSet (rawMixedSpace (M := M) n a) S)
    (B : DefSet (rawMixedSpace (M := M) n b) S) (x : Fin n → VFType (M := M))
    (r : Fin (a+b) → CanonicalRV.RVSort M) :
    (x, r) ∈ (fibreDomain A B).carrier ↔
      (x, r ∘ Fin.castAdd b) ∈ A.carrier ∧ (x, r ∘ Fin.natAdd a) ∈ B.carrier := by
  have h1 := mem_definableMapPreimage (selectUniv (S := S) (n := n) (Fin.castAdd b)) A ⟨(x, r), Set.mem_univ _⟩
  have h2 := mem_definableMapPreimage (selectUniv (S := S) (n := n) (Fin.natAdd a)) B ⟨(x, r), Set.mem_univ _⟩
  exact and_congr h1 h2

/-- The two projections of the fibre product, paired. -/
def pairMap (A : DefSet (rawMixedSpace (M := M) n a) S) (B : DefSet (rawMixedSpace (M := M) n b) S) :
    Map (fibreDomain A B) (A.prod B) :=
  Map.pair (mixedRVSelectMap (fibreDomain A B) A (Fin.castAdd b)
      (fun q hq => ((mem_fibreDomain A B q.1 q.2).mp hq).1))
    (mixedRVSelectMap (fibreDomain A B) B (Fin.natAdd a)
      (fun q hq => ((mem_fibreDomain A B q.1 q.2).mp hq).2))

theorem gamma_fibreDomain {A : DefSet (rawMixedSpace (M := M) n a) S}
    {B : DefSet (rawMixedSpace (M := M) n b) S}
    (hA : GammaSetDefinable G A.carrier) (hB : GammaSetDefinable G B.carrier) :
    GammaSetDefinable G (fibreDomain A B).carrier := by
  have L := gammaLogicInput G
  have h1 := gamma_mixed_coordinate_preimage hA (id : Fin n → Fin n) (Fin.castAdd b : Fin a → Fin (a+b))
  have h2 := gamma_mixed_coordinate_preimage hB (id : Fin n → Fin n) (Fin.natAdd a : Fin b → Fin (a+b))
  convert L.inter h1 h2 using 1
  ext q
  exact mem_fibreDomain A B q.1 q.2

variable {C : BaseContext M} {k l : ℕ}

/-- **The fibre product of two selected families.** -/
def fibreProduct (F : SelectedVFVolumeFamily C n a k) (H : SelectedVFVolumeFamily C n b l) :
    SelectedVFVolumeFamily C n (a+b) ((k+1)+l) where
  domain := fibreDomain F.domain H.domain
  selected := Fin.append (m := k+1) (n := l+1) (Fin.castAdd b ∘ F.selected) (Fin.natAdd a ∘ H.selected)
  finite_selected x t := by
    have h1 := F.finite_selected x (t ∘ Fin.castAdd (l+1))
    have h2 := H.finite_selected x (t ∘ Fin.natAdd (k+1))
    apply ((h1.prod h2).image (fun p => Fin.append p.1 p.2)).subset
    rintro r ⟨hr, ht⟩
    rw [mem_fibreDomain] at hr
    refine ⟨(r ∘ Fin.castAdd b, r ∘ Fin.natAdd a), ⟨⟨hr.1, ?_⟩, ⟨hr.2, ?_⟩⟩, Fin.append_castAdd_natAdd⟩
    · rw [← ht]; funext i; simp [Fin.append_left]
    · rw [← ht]; funext i; simp [Fin.append_right]
  form := (F.form.prod H.form).pullback (pairMap F.domain H.domain)

theorem fibreProduct_density (F : SelectedVFVolumeFamily C n a k) (H : SelectedVFVolumeFamily C n b l)
    (q : (fibreProduct F H).domain) :
    (fibreProduct F H).form.value q =
      F.form.value ⟨_, ((mem_fibreDomain F.domain H.domain q.val.1 q.val.2).mp q.property).1⟩ *
        H.form.value ⟨_, ((mem_fibreDomain F.domain H.domain q.val.1 q.val.2).mp q.property).2⟩ := rfl

set_option maxHeartbeats 1600000 in
theorem gamma_fibreProduct_form_graph (hc : CanonicalStructure.IsCanonical (M := M))
    {F : SelectedVFVolumeFamily C n a k} (hF : F.Gamma G)
    {H : SelectedVFVolumeFamily C n b l} (hH : H.Gamma G) :
    GammaGraphDefinable G (volumeFormGraph (fibreProduct F H).form) := by
  have L := gammaLogicInput G
  have hFf := volume_form_graph_of_density_graph F.form hF.densityGraph
  have hHf := volume_form_graph_of_density_graph H.form hH.densityGraph
  have hRF := hFf.preimage_maps (mixedCoordinatePointMap (id : Fin n → Fin n) (Fin.castAdd b : Fin a → Fin (a+b)) G.real)
    (mixedCoordinatePointMap (id : Fin 0 → Fin 0) (id : Fin 1 → Fin 1) G.real)
  have hRH := hHf.preimage_maps (mixedCoordinatePointMap (id : Fin n → Fin n) (Fin.natAdd a : Fin b → Fin (a+b)) G.real)
    (mixedCoordinatePointMap (id : Fin 0 → Fin 0) (id : Fin 1 → Fin 1) G.real)
  have hP₀ := L.comp_graph hRF (L.swap_graph (gamma_rv_pair_coordinate_graph (G := G) 0))
  have hP₁ := L.comp_graph hRH (L.swap_graph (gamma_rv_pair_coordinate_graph (G := G) 1))
  have hV := L.comp_graph (hP₀.inter hP₁) (gamma_rv_pair_multiply_graph hc G)
  have hR := L.restrict_graph (gamma_fibreDomain hF.domain hH.domain) hV
  apply SpecialTransformations.Section5.GammaGraphDefinable.congr hR
  intro q y
  constructor
  · rintro ⟨hq,w,⟨⟨y₀,⟨v,hv,hy₀⟩,hw₀⟩,⟨y₁,⟨u,hu,hy₁⟩,hw₁⟩⟩,t,ht,hty⟩
    refine ⟨⟨q,hq⟩,rfl,?_⟩
    rw [← hty]
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change (fibreProduct F H).form.value ⟨q,hq⟩ = (rvPairMultiply G.real t).val 0
    rw [fibreProduct_density]
    have hv' : v = ⟨_,((mem_fibreDomain F.domain H.domain q.1 q.2).mp hq).1⟩ := Subtype.ext hv
    have hu' : u = ⟨_,((mem_fibreDomain F.domain H.domain q.1 q.2).mp hq).2⟩ := Subtype.ext hu
    subst hv' hu'
    have et : t = ⟨w.2,Set.mem_univ _⟩ := Subtype.ext ht
    subst et
    have hw0 : w.2 0 = (F.form.map _).val 0 :=
      (congrArg (fun x : Point (M := M) 0 1 => x.2 0) hw₀).symm.trans (congrFun hy₀ 0).symm
    have hw1 : w.2 1 = (H.form.map _).val 0 :=
      (congrArg (fun x : Point (M := M) 0 1 => x.2 0) hw₁).symm.trans (congrFun hy₁ 0).symm
    change _ = w.2 0 * w.2 1
    rw [hw0,hw1]
    rfl
  · rintro ⟨⟨q',hq⟩,rfl,hy⟩
    have h := (mem_fibreDomain F.domain H.domain q'.1 q'.2).mp hq
    let w : Point (M := M) 0 2 :=
      (Fin.elim0,![(F.form.map ⟨_,h.1⟩).val 0,(H.form.map ⟨_,h.2⟩).val 0])
    refine ⟨hq,w,⟨⟨(Fin.elim0,(F.form.map _).val),⟨⟨_,h.1⟩,rfl,rfl⟩,?_⟩,
      ⟨(Fin.elim0,(H.form.map _).val),⟨⟨_,h.2⟩,rfl,rfl⟩,?_⟩⟩,
      ⟨w.2,Set.mem_univ _⟩,rfl,?_⟩
    · refine Prod.ext (funext (fun i => Fin.elim0 i)) ?_
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rfl
    · refine Prod.ext (funext (fun i => Fin.elim0 i)) ?_
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rfl
    · rw [← hy]
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change w.2 0 * w.2 1 = (fibreProduct F H).form.value ⟨q',hq⟩
      rw [fibreProduct_density]
      rfl

/-- **Fibre products of Gamma families are Gamma.** -/
theorem gamma_fibreProduct (hc : CanonicalStructure.IsCanonical (M := M))
    {F : SelectedVFVolumeFamily C n a k} (hF : F.Gamma G)
    {H : SelectedVFVolumeFamily C n b l} (hH : H.Gamma G) : (fibreProduct F H).Gamma G :=
  ⟨gamma_fibreDomain hF.domain hH.domain,
    density_graph_of_volume_form_graph _ (gamma_fibreProduct_form_graph hc hF hH)⟩

end FourierSection2.FibreProducts
