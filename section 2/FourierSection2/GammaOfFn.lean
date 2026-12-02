import FourierSection2.GammaSections

/-!
# Functions on `VFⁿ⁺¹` as functions on `VFⁿ⁺¹ × Γˡ`

For `f ∈ fn(VFⁿ⁺¹, KRC)`, `GFun.ofFn f ∈ fn(VFⁿ⁺¹ × Γˡ, KRC)` is the pullback along the projection
`(x, γ) ↦ x`: `(ofFn f)(x, γ)` is the base change of `f(x)` along `S⟨x⟩ ≤ S⟨γ⟩⟨x⟩`
(`GFun.value_ofFn`). A term `F` gives the native representative on
`{(c, x, r) : (x, r) ∈ density graph of F, c has no zero coordinate}`.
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

/-! ### Native representatives -/

theorem gamma_coord_ne_zero (hc : CanonicalStructure.IsCanonical (M := M)) {B : Base (M := M)}
    {N m : ℕ} (j : Fin N) : GammaSetDefinable B {q : Point (M := M) N m | q.1 j ≠ 0} := by
  have h := gamma_mixed_coordinate_preimage (nzSet_gamma hc B B.real ({j} : Finset (Fin N)))
    (id : Fin N → Fin N) (Fin.elim0 : Fin 0 → Fin m)
  convert h using 1
  ext q
  change q.1 j ≠ 0 ↔ q.1 ∘ id ∈ (nzSet B.real ({j} : Finset (Fin N))).carrier
  rw [mem_nzSet]
  simp

theorem gv_eq_imp_ne_zero {x x' : VFType (M := M)} (h : gv x = gv x') (hx : x ≠ 0) : x' ≠ 0 := by
  intro h0
  apply hx
  have h1 := (Values.vrv_eq_infinity_iff (CanonicalRV.encodedRv x')).mpr
    ((CanonicalRV.encodedRv_zero_iff x').mpr h0)
  exact (CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp (h.trans h1))

namespace Setting

/-- A native representative over `T` on a `Γ`-definable carrier, its form a coordinate. -/
def nativeRep (T : Setting M) {N m k : ℕ} (K : Set (Point (M := M) (N+1) m))
    (hK : GammaSetDefinable T.base K) (ρ : Fin (k+1) → Fin m)
    (hfin : ∀ (x : Fin (N+1) → VFType (M := M)) (t : Fin (k+1) → CanonicalRV.RVSort M),
      {r : Fin m → CanonicalRV.RVSort M | ((x, r) : Point (M := M) (N+1) m) ∈ K ∧ r ∘ ρ = t}.Finite)
    (δ : Fin m) (hδ : ∀ q ∈ K, (q.2 δ).val ≠ iRVZero) : T.Rep N k :=
  GammaFun.Presentation.ofNative T.hc T.C T.Ξ T.hΞ
    (SpecialTransformations.Section5.PresentedSet.mk K
      (SpecialTransformations.Section5.SetDefinable.mono _ (gamma_native_set_common_names hK)
        (gamma_named_code_context_names T.C T.Ξ T.hΞ)))
    hK ρ hfin δ hδ

theorem mem_gDens_nativeRep (T : Setting M) {N m k : ℕ} (K : Set (Point (M := M) (N+1) m))
    (hK : GammaSetDefinable T.base K) (ρ : Fin (k+1) → Fin m)
    (hfin : ∀ (x : Fin (N+1) → VFType (M := M)) (t : Fin (k+1) → CanonicalRV.RVSort M),
      {r : Fin m → CanonicalRV.RVSort M | ((x, r) : Point (M := M) (N+1) m) ∈ K ∧ r ∘ ρ = t}.Finite)
    (δ : Fin m) (hδ : ∀ q ∈ K, (q.2 δ).val ≠ iRVZero)
    (y : Fin (N+1) → VFType (M := M)) (s : Fin (m+1) → CanonicalRV.RVSort M) :
    ((y, s) : Point (M := M) (N+1) (m+1)) ∈ T.gDens (T.nativeRep K hK ρ hfin δ hδ) ↔
      ((y, s ∘ Fin.castAdd 1) : Point (M := M) (N+1) m) ∈ K ∧ s (Fin.last m) = s (Fin.castAdd 1 δ) := by
  rw [mem_densGraph_iff]
  exact ⟨fun ⟨h, hl⟩ => ⟨h, hl⟩, fun ⟨h, hl⟩ => ⟨h, hl⟩⟩

variable {S : Setting M} {n l : ℕ}

/-! ### The representative -/

/-- The carrier `{(c, x, r) : (x, r) ∈ density graph of F, c has no zero coordinate}`. -/
def ofFnCarrier {k : ℕ} (F : S.Rep n k) : Set (Point (M := M) (l + n + 1) (F.arity + 1)) :=
  {q | ((q.1 ∘ Fin.natAdd l, q.2) : Point (M := M) (n+1) (F.arity + 1)) ∈ S.gDens F ∧
    ∀ i : Fin l, q.1 (Fin.castAdd (n+1) i) ≠ 0}

theorem ofFnCarrier_gamma {k : ℕ} (F : S.Rep n k) : GammaSetDefinable S.base (ofFnCarrier (l := l) F) := by
  have h1 := gamma_mixed_coordinate_preimage F.gamma.densityGraph
    (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) (id : Fin (F.arity + 1) → Fin (F.arity + 1))
  have h2 : GammaSetDefinable S.base {q : Point (M := M) (l + n + 1) (F.arity + 1) |
      ∀ i : Fin l, q.1 (Fin.castAdd (n+1) i) ≠ 0} :=
    gamma_forall_fin_point l _ (fun i => gamma_coord_ne_zero S.hc (Fin.castAdd (n+1) i))
  exact (gammaLogicInput S.base).inter h1 h2

/-- **A function on `VFⁿ⁺¹` as a homogeneous representative on `VFⁿ⁺¹ × Γˡ`.** -/
def ofFnGRep {k : ℕ} (F : S.Rep n k) : S.GRep n l k where
  rep := S.nativeRep (ofFnCarrier F) (ofFnCarrier_gamma F) (Fin.castAdd 1 ∘ F.family.selected)
    (fun y t => (F.family.densityGraph.finite_selected (y ∘ Fin.natAdd l) t).subset
      (fun r hr => ⟨hr.1.1, hr.2⟩))
    (Fin.last _) (fun q hq => densGraph_last_ne_zero F.family.form _ hq.1)
  inv := by
    intro c c' hcc x s
    rw [mem_gDens_nativeRep, mem_gDens_nativeRep]
    have hx : gcat c x ∘ (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) =
        gcat c' x ∘ (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) :=
      funext fun j => (gcat_right c x j).trans (gcat_right c' x j).symm
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, fun i => ?_⟩, h3⟩
      · change ((gcat c' x ∘ Fin.natAdd l, s ∘ Fin.castAdd 1) : Point (M := M) (n+1) (F.arity + 1)) ∈
          S.gDens F
        rw [← hx]; exact h1
      · have h2i : gcat c x (Fin.castAdd (n+1) i) ≠ 0 := h2 i
        change gcat c' x (Fin.castAdd (n+1) i) ≠ 0
        rw [gcat_left] at h2i ⊢
        exact gv_eq_imp_ne_zero (hcc i) h2i
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, fun i => ?_⟩, h3⟩
      · change ((gcat c x ∘ Fin.natAdd l, s ∘ Fin.castAdd 1) : Point (M := M) (n+1) (F.arity + 1)) ∈
          S.gDens F
        rw [hx]; exact h1
      · have h2i : gcat c' x (Fin.castAdd (n+1) i) ≠ 0 := h2 i
        change gcat c x (Fin.castAdd (n+1) i) ≠ 0
        rw [gcat_left] at h2i ⊢
        exact gv_eq_imp_ne_zero (hcc i).symm h2i
  supp := by
    intro y s hs i
    exact ((mem_gDens_nativeRep _ _ _ _ _ _ _ y s).mp hs).1.2 i

set_option maxHeartbeats 1600000 in
/-- **The value of `ofFnGRep F` at `(x, γ)` is the base change of `F(x)`.** -/
theorem krcValue_fibreRep_ofFnGRep {k : ℕ} (F : S.Rep n k) (γ : Fin l → Values.Gamma (M := M))
    (x : Fin (n+1) → VFType (M := M)) :
    (S.extendGamma γ).krcValue ((ofFnGRep (l := l) F).fibreRep γ) x =
      krcExt (S.extendVF_le_extendGamma_extendVF γ x) (S.krcValue F x) := by
  obtain ⟨c, hc⟩ := exists_hasVal γ
  have hc0 : ∀ i, c i ≠ 0 := fun i h0 => by
    have := hc i
    rw [gv, h0] at this
    exact (γ i).property (this.symm.trans
      ((Values.vrv_eq_infinity_iff _).mpr ((CanonicalRV.encodedRv_zero_iff (0 : VFType (M := M))).mpr rfl)))
  let T := (S.extendGamma γ).extendVF x
  let h := S.extendVF_le_extendGamma_extendVF γ x
  have hmem : ∀ s : Fin (F.arity + 1 + 1) → CanonicalRV.RVSort M,
      s ∈ ((S.extendGamma γ).rowObject ((ofFnGRep (l := l) F).fibreRep γ) x).val.underlying.obj.domain.carrier ↔
        ((x, s ∘ Fin.castAdd 1) : Point (M := M) (n+1) (F.arity + 1)) ∈ S.gDens F ∧
          s (Fin.last _) = s (Fin.castAdd 1 (Fin.last _)) := by
    intro s
    refine (mem_fibreCarrier_iff (ofFnGRep (l := l) F).inv hc x s).trans ?_
    refine (mem_gDens_nativeRep S (ofFnCarrier (l := l) F) (ofFnCarrier_gamma F) _ _ _ _ (gcat c x) s).trans ?_
    have hx : gcat c x ∘ (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) = x := funext fun j => gcat_right c x j
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      refine ⟨?_, h3⟩
      have h1' : ((gcat c x ∘ Fin.natAdd l, s ∘ Fin.castAdd 1) : Point (M := M) (n+1) (F.arity + 1)) ∈
        S.gDens F := h1
      rwa [hx] at h1'
    · rintro ⟨h1, h3⟩
      refine ⟨⟨?_, fun i => ?_⟩, h3⟩
      · change ((gcat c x ∘ Fin.natAdd l, s ∘ Fin.castAdd 1) : Point (M := M) (n+1) (F.arity + 1)) ∈
          S.gDens F
        rw [hx]; exact h1
      · change gcat c x (Fin.castAdd (n+1) i) ≠ 0
        rw [gcat_left]; exact hc0 i
  rw [krcValue, krcValue, krcExt_krcOf, rowValue, rowValue, classExt_rvClass]
  congr 1
  refine rvClass_eq_of_select T _ (objExt h (S.rowObject F x))
    (Fin.castAdd 1 ∘ Fin.castAdd 1 : Fin F.arity → Fin (F.arity + 1 + 1)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h1, _⟩ := (hmem s).mp hs
    exact ((mem_densGraph_iff F.family.form x _).mp h1).1
  · intro s hs s' hs' he
    obtain ⟨h1, h3⟩ := (hmem s).mp hs
    obtain ⟨h1', h3'⟩ := (hmem s').mp hs'
    obtain ⟨_, hl⟩ := (mem_densGraph_iff F.family.form x _).mp h1
    obtain ⟨_, hl'⟩ := (mem_densGraph_iff F.family.form x _).mp h1'
    have he1 : s ∘ Fin.castAdd 1 = s' ∘ Fin.castAdd 1 := by
      funext j
      refine Fin.lastCases ?_ (fun i => congrFun he i) j
      have hl1 : s (Fin.castAdd 1 (Fin.last _)) = _ := hl
      have hl1' : s' (Fin.castAdd 1 (Fin.last _)) = _ := hl'
      change s (Fin.castAdd 1 (Fin.last _)) = s' (Fin.castAdd 1 (Fin.last _))
      rw [hl1, hl1']
      exact congrArg F.family.form.value (Subtype.ext (Prod.ext rfl he))
    funext j
    refine Fin.lastCases ?_ (fun i => congrFun he1 i) j
    change s (Fin.last (F.arity + 1)) = s' (Fin.last (F.arity + 1))
    rw [h3, h3']
    exact congrFun he1 (Fin.last _)
  · intro r hr
    let w := F.family.form.value ⟨(x, r), hr⟩
    let s1 : Fin (F.arity + 1) → CanonicalRV.RVSort M := Fin.snoc (α := fun _ => CanonicalRV.RVSort M) r w
    let s : Fin (F.arity + 1 + 1) → CanonicalRV.RVSort M := Fin.snoc (α := fun _ => CanonicalRV.RVSort M) s1 w
    have hs1 : s1 ∘ Fin.castAdd 1 = r := funext fun j => Fin.snoc_castSucc (α := fun _ => _) w r j
    have hs : s ∘ Fin.castAdd 1 = s1 := funext fun j => Fin.snoc_castSucc (α := fun _ => _) w s1 j
    refine ⟨s, (hmem s).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hs]
      refine (mem_densGraph_iff F.family.form x s1).mpr ⟨?_, ?_⟩
      · rw [hs1]; exact hr
      · change Fin.snoc (α := fun _ => CanonicalRV.RVSort M) r w (Fin.last _) = _
        rw [Fin.snoc_last]
        exact congrArg F.family.form.value (Subtype.ext (Prod.ext rfl hs1.symm))
    · change Fin.snoc (α := fun _ => CanonicalRV.RVSort M) s1 w (Fin.last _) =
        Fin.snoc (α := fun _ => CanonicalRV.RVSort M) s1 w (Fin.castSucc (Fin.last _))
      rw [Fin.snoc_last, Fin.snoc_castSucc]
      change w = Fin.snoc (α := fun _ => CanonicalRV.RVSort M) r w (Fin.last _)
      rw [Fin.snoc_last]
    · change (s ∘ Fin.castAdd 1) ∘ Fin.castAdd 1 = r
      rw [hs, hs1]
  · intro s hs; rfl
  · intro s hs
    obtain ⟨h1, h3⟩ := (hmem s).mp hs
    obtain ⟨_, hl⟩ := (mem_densGraph_iff F.family.form x _).mp h1
    exact hl.symm.trans h3.symm

/-! ### Functions -/

namespace GFRep

/-- A representative on `VFⁿ⁺¹` as one on `VFⁿ⁺¹ × Γˡ`. -/
def ofFRep (P : S.FRep n) : S.GFRep n l :=
  ⟨P.pos.map (fun F => ⟨F.1, ofFnGRep F.2⟩), P.neg.map (fun F => ⟨F.1, ofFnGRep F.2⟩)⟩

theorem value_ofFRep (P : S.FRep n) (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    (ofFRep (l := l) P).value x γ = krcExt (S.extendVF_le_extendGamma_extendVF γ x) (P.value x) := by
  simp only [value, ofFRep, FRep.value, listGValue, listValue, List.map_map, Function.comp_def,
    map_sub, map_list_sum, krcValue_fibreRep_ofFnGRep]

end GFRep

namespace GFun

/-- **A function on `VFⁿ⁺¹` as a function on `VFⁿ⁺¹ × Γˡ`** (the pullback along the projection). -/
def ofFn (f : S.Fn n) : S.GFun n l :=
  Quotient.map GFRep.ofFRep (fun P Q (h : ∀ y, P.value y = Q.value y) x γ => by
    show (GFRep.ofFRep P).value x γ = (GFRep.ofFRep Q).value x γ
    rw [GFRep.value_ofFRep, GFRep.value_ofFRep, h x]) f

/-- **`(ofFn f)(x, γ)` is the base change of `f(x)`.** -/
theorem value_ofFn (f : S.Fn n) (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    (ofFn (l := l) f).value x γ = krcExt (S.extendVF_le_extendGamma_extendVF γ x) (f.value x) := by
  induction f using Quotient.inductionOn with
  | h P => exact GFRep.value_ofFRep P x γ

theorem ofFn_add (f g : S.Fn n) : ofFn (l := l) (f + g) = ofFn f + ofFn g :=
  ext fun x γ => by rw [value_add, value_ofFn, value_ofFn, value_ofFn, Fn.value_add, map_add]

theorem ofFn_zero : ofFn (l := l) (0 : S.Fn n) = 0 :=
  ext fun x γ => by rw [value_ofFn, Fn.value_zero, map_zero, value_zero]

theorem fibre_ofFn (f : S.Fn n) (γ : Fin l → Values.Gamma (M := M)) (x : Fin (n+1) → VFType (M := M)) :
    ((ofFn (l := l) f).fibre γ).value x = krcExt (S.extendVF_le_extendGamma_extendVF γ x) (f.value x) := by
  rw [value_fibre, value_ofFn]

end GFun

end Setting

end FourierSection2
