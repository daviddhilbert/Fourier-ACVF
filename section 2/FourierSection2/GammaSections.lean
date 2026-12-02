import FourierSection2.GammaFn

/-!
# Substituting a definable section into the `Γ`-coordinates

For `F ∈ fn(VFⁿ⁺¹ × Γˡ, KRC)` and a definable `p : VFⁿ⁺¹ → Γˡ` (its graph coded in `RV`:
`{(x, t) : vrv(t) = p(x)}` is `Γ`-definable over `S`), the function `x ↦ F(x, p(x))` belongs to
`fn(VFⁿ⁺¹, KRC)` (`GFun.pullSection`). Its value at `x` is `F(x, p(x))`: `p(x) ∈ Γ(S⟨x⟩)`
(`Setting.gamma_mem_of_graph`), so `S⟨p(x)⟩⟨x⟩ = S⟨x⟩` (`Setting.extendGamma_extendVF_eq`), and
`F(x, p(x))` is carried to `KRC_{S⟨x⟩}` along this identification (`krcExt_value_pullSection`).

Representatives: a term `F` of degree `k + 1` gives the native representative on the set
`{(x, r) : ∃ c, v(c) = p(x), (c, x, r) in the density graph of F}`, `Γ`-definable over `S` as the
projection of `{(c, x, t, r) : t = rv(c), vrv(t) = p(x), (c, x, r) ∈ density graph}`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### `t = rv(c)` is `Γ`-definable -/

section Definability

variable {B : Base (M := M)}

/-- `{q : q.2 j = rv(q.1 i)}` is `Γ`-definable. -/
theorem gamma_rv_coord_eq {N m : ℕ} (i : Fin N) (j : Fin m) :
    GammaSetDefinable B {q : Point (M := M) N m | q.2 j = SpecialTransformations.Section5.rv (q.1 i)} := by
  have hr := (SpecialTransformations.Section9.GammaLift.gamma_scalar_rv_graph (B := B)).preimage_maps
    (mixedCoordinatePointMap (fun _ : Fin 1 => i) (Fin.elim0 : Fin 0 → Fin m) B.real)
    (mixedCoordinatePointMap (Fin.elim0 : Fin 0 → Fin N) (fun _ : Fin 1 => j) B.real)
  convert hr.diagonal using 1
  ext q
  constructor
  · intro h
    change ((q.1 ∘ Fin.elim0, q.2 ∘ fun _ => j) : Point (M := M) 0 1) =
      (Fin.elim0, fun _ => SpecialTransformations.Section5.rv ((q.1 ∘ fun _ => i) 0))
    exact Prod.ext (funext fun k => k.elim0) (funext fun _ => h)
  · intro h
    have h2 := congrArg (fun z : Point (M := M) 0 1 => z.2 0) h
    exact h2

/-- `{q : q.2 (castAdd i) = rv(q.1 (castAdd i)) for all i < l}` is `Γ`-definable. -/
theorem gamma_rv_block {l N m : ℕ} :
    GammaSetDefinable B {q : Point (M := M) (l + N) (l + m) | ∀ i : Fin l,
      q.2 (Fin.castAdd m i) = SpecialTransformations.Section5.rv (q.1 (Fin.castAdd N i))} :=
  gamma_forall_fin_point l _ (fun i => gamma_rv_coord_eq (Fin.castAdd N i) (Fin.castAdd m i))

end Definability

namespace Setting

variable {S : Setting M} {n l : ℕ}

/-! ### Values of a definable section lie in `Γ(S⟨x⟩)` -/

/-- The graph of `p : VFⁿ⁺¹ → Γˡ`, coded in `RV`. -/
def sectionGraph (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M)) :
    Set (Point (M := M) (n+1) l) :=
  {q | ∀ i, Values.vrv (q.2 i) = (p q.1 i).val}

variable (S) in
/-- **`p(x) ∈ Γ(S⟨x⟩)`** for a section `p` with `Γ`-definable graph. -/
theorem gamma_mem_of_graph (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) (x : Fin (n+1) → VFType (M := M)) (i : Fin l) :
    p x i ∈ (S.extendVF x).base.gamma := by
  have hF := (S.rowBase_dominated x).set (gamma_vf_fibre hp x)
  have hI := (gammaLogicInput (S.extendVF x).base).image_real
    (mixedCoordinatePointMap (Fin.elim0 : Fin 0 → Fin 0) (fun _ : Fin 1 => i) (S.extendVF x).base.real) hF
  have hA : GammaSetDefinable (S.extendVF x).base
      {s : Point (M := M) 0 1 | Values.vrv (s.2 0) = (p x i).val} := by
    convert hI using 1
    ext s
    constructor
    · intro hs
      let t : Fin l → CanonicalRV.RVSort M :=
        Function.update (fun j => Setting.gammaRep (p x j)) i (s.2 0)
      refine ⟨⟨(Fin.elim0, t), Set.mem_univ _⟩, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst hj
          change Values.vrv (t j) = (p x j).val
          simp only [t, Function.update_self]
          exact hs
        · change Values.vrv (t j) = (p x j).val
          simp only [t, Function.update_of_ne hj]
          exact Setting.gammaRep_vrv (p x j)
      · change ((Fin.elim0 ∘ Fin.elim0, t ∘ fun _ => i) : Point (M := M) 0 1) = s
        refine Prod.ext (funext fun k => k.elim0) (funext fun k => ?_)
        have hk : k = 0 := Subsingleton.elim _ _
        subst hk
        simp only [Function.comp_apply, t, Function.update_self]
    · rintro ⟨a, ha, rfl⟩
      exact ha i
  refine ((S.extendVF x).mem_gamma_iff _).mpr
    (definableAtBase_of_gamma_rv _ (fun z hz => hz.1) _ (fun s => ?_) hA)
  constructor
  · intro h
    exact ⟨(s.2 0).property, val_ne_zero_of_vrv h, Set.mem_singleton_iff.mpr (Subtype.ext h)⟩
  · intro hs
    obtain ⟨hu', hvu⟩ := vrv_eq_of_mem_gammaPullback hs
    exact hvu

/-- `S⟨p(x)⟩⟨x⟩ ≤ S⟨x⟩`. -/
theorem sectionLe (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) (x : Fin (n+1) → VFType (M := M)) :
    ((S.extendGamma (p x)).extendVF x).Le (S.extendVF x) :=
  S.extendGamma_extendVF_le (p x) x (S.le_extendVF x) (S.gamma_mem_of_graph p hp x)
    (S.extendVF_contains x)

/-- **`S⟨p(x)⟩⟨x⟩ = S⟨x⟩`.** -/
theorem section_extend_eq (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) (x : Fin (n+1) → VFType (M := M)) :
    (S.extendGamma (p x)).extendVF x = S.extendVF x :=
  S.extendGamma_extendVF_eq (p x) x (S.gamma_mem_of_graph p hp x)

/-! ### The representative -/

/-- The carrier `{(x, r) : ∃ c, v(c) = p(x), (c, x, r) ∈ density graph}`. -/
def sectionCarrier {k : ℕ} (F : S.Rep (l + n) k)
    (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M)) :
    Set (Point (M := M) (n+1) (F.arity + 1)) :=
  {q | ∃ c : Fin l → VFType (M := M), GHasVal c (p q.1) ∧
    ((gcat c q.1, q.2) : Point (M := M) (l + n + 1) (F.arity + 1)) ∈ S.gDens F}

theorem sectionCarrier_gamma {k : ℕ} (F : S.Rep (l + n) k)
    (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) :
    GammaSetDefinable S.base (sectionCarrier F p) := by
  let L := gammaLogicInput S.base
  have h1 : GammaSetDefinable S.base {q : Point (M := M) (l + (n+1)) (l + (F.arity + 1)) | ∀ i : Fin l,
      q.2 (Fin.castAdd (F.arity + 1) i) = SpecialTransformations.Section5.rv (q.1 (Fin.castAdd (n+1) i))} :=
    gamma_rv_block
  have h2 := gamma_mixed_coordinate_preimage F.gamma.densityGraph
    (id : Fin (l + n + 1) → Fin (l + n + 1)) (Fin.natAdd l : Fin (F.arity + 1) → Fin (l + (F.arity + 1)))
  have h3 := gamma_mixed_coordinate_preimage hp
    (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) (Fin.castAdd (F.arity + 1) : Fin l → Fin (l + (F.arity + 1)))
  have h := L.image_real
    (mixedCoordinatePointMap (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1)))
      (Fin.natAdd l : Fin (F.arity + 1) → Fin (l + (F.arity + 1))) S.base.real)
    (L.inter (L.inter h1 h2) h3)
  convert h using 1
  ext q
  constructor
  · rintro ⟨c, hc, hq⟩
    let t : Fin l → CanonicalRV.RVSort M := fun i => CanonicalRV.encodedRv (c i)
    refine ⟨⟨(gcat c q.1, Fin.append t q.2), Set.mem_univ _⟩, ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩, ?_⟩
    · change Fin.append t q.2 (Fin.castAdd (F.arity + 1) i) =
        SpecialTransformations.Section5.rv (gcat c q.1 (Fin.castAdd (n+1) i))
      rw [Fin.append_left, gcat_left]
      rfl
    · change ((gcat c q.1, Fin.append t q.2 ∘ Fin.natAdd l) : Point (M := M) (l + n + 1) (F.arity + 1)) ∈
        S.gDens F
      have he : Fin.append t q.2 ∘ Fin.natAdd l = q.2 := funext fun j => Fin.append_right t q.2 j
      rw [he]
      exact hq
    · change Values.vrv ((Fin.append t q.2 ∘ Fin.castAdd (F.arity + 1)) i) =
        (p (gcat c q.1 ∘ Fin.natAdd l) i).val
      have he : gcat c q.1 ∘ Fin.natAdd l = q.1 := funext fun j => gcat_right c q.1 j
      rw [he, Function.comp_apply, Fin.append_left]
      exact hc i
    · change ((gcat c q.1 ∘ Fin.natAdd l, Fin.append t q.2 ∘ Fin.natAdd l) : Point (M := M) (n+1) (F.arity + 1)) = q
      exact Prod.ext (funext fun j => gcat_right c q.1 j) (funext fun j => Fin.append_right t q.2 j)
  · rintro ⟨a, ⟨⟨hA1, hA2⟩, hA3⟩, rfl⟩
    refine ⟨a.val.1 ∘ Fin.castAdd (n+1), fun i => ?_, ?_⟩
    · have h1i : a.val.2 (Fin.castAdd (F.arity + 1) i) =
          SpecialTransformations.Section5.rv (a.val.1 (Fin.castAdd (n+1) i)) := hA1 i
      have h3i : Values.vrv (a.val.2 (Fin.castAdd (F.arity + 1) i)) =
          (p (a.val.1 ∘ Fin.natAdd l) i).val := hA3 i
      rw [h1i] at h3i
      exact h3i
    · change ((gcat (a.val.1 ∘ Fin.castAdd (n+1)) (a.val.1 ∘ Fin.natAdd l), a.val.2 ∘ Fin.natAdd l) :
        Point (M := M) (l + n + 1) (F.arity + 1)) ∈ S.gDens F
      have he : gcat (a.val.1 ∘ Fin.castAdd (n+1)) (a.val.1 ∘ Fin.natAdd l) = a.val.1 :=
        Fin.append_castAdd_natAdd
      rw [he]
      exact hA2

theorem mem_sectionCarrier_iff {k : ℕ} {F : S.Rep (l + n) k} (hF : S.GInv F)
    {p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M)}
    {c : Fin l → VFType (M := M)} (x : Fin (n+1) → VFType (M := M)) (hc : GHasVal c (p x))
    (r : Fin (F.arity + 1) → CanonicalRV.RVSort M) :
    ((x, r) : Point (M := M) (n+1) (F.arity + 1)) ∈ sectionCarrier F p ↔
      ((gcat c x, r) : Point (M := M) (l + n + 1) (F.arity + 1)) ∈ S.gDens F := by
  constructor
  · rintro ⟨c', hc', hq⟩
    exact (hF c' c (gv_eq_of_hasVal hc' hc) x r).mp hq
  · intro h
    exact ⟨c, hc, h⟩

/-- The section carrier as a native set over the code context of `S`. -/
def sectionDefSet {k : ℕ} (F : S.Rep (l + n) k)
    (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) :
    SpecialTransformations.Section5.DefSet (M := M) S.codes (n+1) (F.arity + 1) :=
  SpecialTransformations.Section5.PresentedSet.mk (sectionCarrier F p)
    (SpecialTransformations.Section5.SetDefinable.mono _
      (gamma_native_set_common_names (sectionCarrier_gamma F p hp))
      (gamma_named_code_context_names S.C S.Ξ S.hΞ))

/-- **The representative of `x ↦ F(x, p(x))`** for a homogeneous `F`. -/
def GRep.sectionRep {k : ℕ} (F : S.GRep n l k)
    (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) : S.Rep n k :=
  GammaFun.Presentation.ofNative S.hc S.C S.Ξ S.hΞ (sectionDefSet F.rep p hp)
    (sectionCarrier_gamma F.rep p hp) (Fin.castAdd 1 ∘ F.rep.family.selected)
    (fun x t => by
      obtain ⟨c, hc⟩ := exists_hasVal (p x)
      apply (F.rep.family.densityGraph.finite_selected (gcat c x) t).subset
      rintro r ⟨hr, ht⟩
      exact ⟨(mem_sectionCarrier_iff F.inv x hc r).mp hr, ht⟩)
    (Fin.last _)
    (by rintro q ⟨c, _, hq⟩; exact densGraph_last_ne_zero F.rep.family.form _ hq)

/-- **The value of the section representative at `x` is `F(x, p(x))`.** -/
theorem GRep.krcValue_sectionRep {k : ℕ} (F : S.GRep n l k)
    (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) (x : Fin (n+1) → VFType (M := M)) :
    krcExt (sectionLe p hp x) ((S.extendGamma (p x)).krcValue (F.fibreRep (p x)) x) =
      S.krcValue (F.sectionRep p hp) x := by
  rw [krcValue, krcValue, krcExt_krcOf, rowValue, rowValue, classExt_rvClass]
  congr 1

/-! ### Functions -/

namespace GFRep

/-- The representative of `x ↦ P(x, p(x))`. -/
def pullSection (P : S.GFRep n l) (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) : S.FRep n :=
  ⟨P.pos.map (fun F => ⟨F.1, F.2.sectionRep p hp⟩), P.neg.map (fun F => ⟨F.1, F.2.sectionRep p hp⟩)⟩

theorem value_pullSection (P : S.GFRep n l)
    (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) (x : Fin (n+1) → VFType (M := M)) :
    (P.pullSection p hp).value x = krcExt (sectionLe p hp x) (P.value x (p x)) := by
  simp only [FRep.value, pullSection, value, listValue, listGValue, List.map_map, Function.comp_def,
    map_sub, map_list_sum]
  congr 1 <;> congr 1 <;> apply List.map_congr_left <;> intro F _ <;>
    exact (GRep.krcValue_sectionRep F.2 p hp x).symm

end GFRep

namespace GFun

/-- **`x ↦ F(x, p(x))`** for a definable section `p : VFⁿ⁺¹ → Γˡ`. -/
def pullSection (F : S.GFun n l) (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) : S.Fn n :=
  Quotient.map (fun P => P.pullSection p hp) (fun P Q (h : ∀ y δ, P.value y δ = Q.value y δ) x => by
    show (P.pullSection p hp).value x = (Q.pullSection p hp).value x
    rw [GFRep.value_pullSection, GFRep.value_pullSection, h x (p x)]) F

/-- **The value of `x ↦ F(x, p(x))` at `x` is `F(x, p(x))`**, carried along
`S⟨p(x)⟩⟨x⟩ = S⟨x⟩`. -/
theorem value_pullSection (F : S.GFun n l)
    (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) (x : Fin (n+1) → VFType (M := M)) :
    (F.pullSection p hp).value x = krcExt (sectionLe p hp x) (F.value x (p x)) := by
  induction F using Quotient.inductionOn with
  | h P => exact P.value_pullSection p hp x

theorem pullSection_add (F G : S.GFun n l)
    (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) :
    (F + G).pullSection p hp = F.pullSection p hp + G.pullSection p hp :=
  Fn.ext fun x => by
    rw [Fn.value_add, value_pullSection, value_pullSection, value_pullSection, GFun.value_add, map_add]

end GFun

end Setting

end FourierSection2
