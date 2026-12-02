import FourierSection2.GammaOfFn

/-!
# Products in `fn(VFⁿ⁺¹ × Γˡ, KRC)`

The product of two homogeneous representatives `F`, `G` on `VFⁿ⁺¹ × Γˡ` is the native
representative on the fibre product of their density graphs, with the product of the two
densities as its form coordinate (`mulGRep`). Its fibre over `γ` is, after deleting two
coordinates, Section 2's product `mulRep` of the fibres of `F` and `G` over `S⟨γ⟩`; hence the
value at `(x, γ)` is the product of the values (`krcValue_fibreRep_mulGRep`), and
`fn(VFⁿ⁺¹ × Γˡ, KRC)` is a commutative ring under pointwise multiplication (`GFun.value_mul`).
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

/-- `{q : q.2 k = q.2 i * q.2 j}` is `Γ`-definable. -/
theorem gamma_rv_mul_coord (hc : CanonicalStructure.IsCanonical (M := M)) {B : Base (M := M)}
    {N m : ℕ} (i j k : Fin m) : GammaSetDefinable B {q : Point (M := M) N m | q.2 k = q.2 i * q.2 j} := by
  have hr := (gamma_rv_pair_multiply_graph hc B).preimage_maps
    (mixedCoordinatePointMap (Fin.elim0 : Fin 0 → Fin N) ![i, j] B.real)
    (mixedCoordinatePointMap (Fin.elim0 : Fin 0 → Fin N) (fun _ : Fin 1 => k) B.real)
  convert hr.diagonal using 1
  ext q
  constructor
  · intro h
    refine ⟨⟨q.2 ∘ ![i, j], Set.mem_univ _⟩, rfl, ?_⟩
    funext t
    have ht : t = 0 := Subsingleton.elim _ _
    subst ht
    exact h.symm
  · rintro ⟨u, hu, hv⟩
    have h1 := congrFun hv 0
    have h2 : (rvPairMultiply B.real u).val 0 = u.val 0 * u.val 1 := rfl
    rw [h2, hu] at h1
    exact h1.symm

namespace Setting

variable {S : Setting M} {n l : ℕ}

theorem rv_mul_val_ne_zero {a b : CanonicalRV.RVSort M} (ha : a.val ≠ iRVZero) (hb : b.val ≠ iRVZero) :
    (a * b).val ≠ iRVZero := by
  have ha' : a ≠ 0 := fun h => ha (by rw [h]; exact RVOperations.zero_val)
  have hb' : b ≠ 0 := fun h => hb (by rw [h]; exact RVOperations.zero_val)
  intro h
  exact mul_ne_zero ha' hb' (Subtype.ext (h.trans RVOperations.zero_val.symm))

/-! ### The product representative -/

section MulRep

variable {kF kG : ℕ} (F : S.GRep n l kF) (G : S.GRep n l kG)

/-- The coordinates of the density graph of `F` in the product. -/
abbrev fstIdx : Fin (F.rep.arity + 1) → Fin ((F.rep.arity + 1) + (G.rep.arity + 1) + 1) :=
  Fin.castAdd 1 ∘ Fin.castAdd (G.rep.arity + 1)

/-- The coordinates of the density graph of `G` in the product. -/
abbrev sndIdx : Fin (G.rep.arity + 1) → Fin ((F.rep.arity + 1) + (G.rep.arity + 1) + 1) :=
  Fin.castAdd 1 ∘ Fin.natAdd (F.rep.arity + 1)

/-- The carrier of the product: `(y, s, s', w)` with `(y, s)`, `(y, s')` in the density graphs
and `w` the product of the two densities. -/
def mulCarrier : Set (Point (M := M) (l + n + 1) ((F.rep.arity + 1) + (G.rep.arity + 1) + 1)) :=
  {q | ((q.1, q.2 ∘ fstIdx F G) : Point (M := M) (l + n + 1) (F.rep.arity + 1)) ∈ S.gDens F.rep ∧
    ((q.1, q.2 ∘ sndIdx F G) : Point (M := M) (l + n + 1) (G.rep.arity + 1)) ∈ S.gDens G.rep ∧
    q.2 (Fin.last _) = q.2 (fstIdx F G (Fin.last _)) * q.2 (sndIdx F G (Fin.last _))}

theorem mulCarrier_gamma : GammaSetDefinable S.base (mulCarrier F G) := by
  let L := gammaLogicInput S.base
  have h1 := gamma_mixed_coordinate_preimage F.rep.gamma.densityGraph
    (id : Fin (l + n + 1) → Fin (l + n + 1)) (fstIdx F G)
  have h2 := gamma_mixed_coordinate_preimage G.rep.gamma.densityGraph
    (id : Fin (l + n + 1) → Fin (l + n + 1)) (sndIdx F G)
  have h3 := gamma_rv_mul_coord (N := l + n + 1) S.hc (B := S.base)
    (fstIdx F G (Fin.last _)) (sndIdx F G (Fin.last _)) (Fin.last ((F.rep.arity + 1) + (G.rep.arity + 1)))
  exact L.inter h1 (L.inter h2 h3)

/-- The selected labels of the product. -/
abbrev mulSel : Fin (((kF + 1) + kG) + 1) → Fin ((F.rep.arity + 1) + (G.rep.arity + 1) + 1) :=
  Fin.castAdd 1 ∘ Fin.append (m := kF + 1) (n := kG + 1)
    (Fin.castAdd (G.rep.arity + 1) ∘ (Fin.castAdd 1 ∘ F.rep.family.selected))
    (Fin.natAdd (F.rep.arity + 1) ∘ (Fin.castAdd 1 ∘ G.rep.family.selected))

theorem mulCarrier_finite (y : Fin (l + n + 1) → VFType (M := M))
    (t : Fin (((kF + 1) + kG) + 1) → CanonicalRV.RVSort M) :
    {z : Fin ((F.rep.arity + 1) + (G.rep.arity + 1) + 1) → CanonicalRV.RVSort M |
      ((y, z) : Point (M := M) (l + n + 1) _) ∈ mulCarrier F G ∧ z ∘ mulSel F G = t}.Finite := by
  have h1 := F.rep.family.densityGraph.finite_selected y (t ∘ Fin.castAdd (kG + 1))
  have h2 := G.rep.family.densityGraph.finite_selected y (t ∘ Fin.natAdd (kF + 1))
  apply ((h1.prod h2).image (fun p => Fin.snoc (α := fun _ => CanonicalRV.RVSort M)
    (Fin.append p.1 p.2) (p.1 (Fin.last _) * p.2 (Fin.last _)))).subset
  rintro z ⟨⟨hz1, hz2, hz3⟩, ht⟩
  refine ⟨(z ∘ fstIdx F G, z ∘ sndIdx F G), ⟨⟨hz1, ?_⟩, ⟨hz2, ?_⟩⟩, ?_⟩
  · change (z ∘ fstIdx F G) ∘ (Fin.castAdd 1 ∘ F.rep.family.selected) = t ∘ Fin.castAdd (kG + 1)
    rw [← ht]
    funext i
    show z (fstIdx F G (Fin.castAdd 1 (F.rep.family.selected i))) = z (mulSel F G (Fin.castAdd (kG + 1) i))
    simp only [mulSel, Function.comp_apply, Fin.append_left]
  · change (z ∘ sndIdx F G) ∘ (Fin.castAdd 1 ∘ G.rep.family.selected) = t ∘ Fin.natAdd (kF + 1)
    rw [← ht]
    funext i
    show z (sndIdx F G (Fin.castAdd 1 (G.rep.family.selected i))) = z (mulSel F G (Fin.natAdd (kF + 1) i))
    simp only [mulSel, Function.comp_apply, Fin.append_right]
  · funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · dsimp only
      rw [Fin.snoc_last]; exact hz3.symm
    · dsimp only
      rw [Fin.snoc_castSucc]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]; rfl

/-- **The product of two homogeneous representatives on `VFⁿ⁺¹ × Γˡ`.** -/
def mulGRep : S.GRep n l ((kF + 1) + kG) where
  rep := S.nativeRep (mulCarrier F G) (mulCarrier_gamma F G) (mulSel F G) (mulCarrier_finite F G)
    (Fin.last _) (fun q hq => by
      rw [hq.2.2]
      exact rv_mul_val_ne_zero (densGraph_last_ne_zero F.rep.family.form _ hq.1)
        (densGraph_last_ne_zero G.rep.family.form _ hq.2.1))
  inv := by
    intro c c' hcc x s
    rw [mem_gDens_nativeRep, mem_gDens_nativeRep]
    have hF := F.inv c c' hcc x (s ∘ Fin.castAdd 1 ∘ fstIdx F G)
    have hG := G.inv c c' hcc x (s ∘ Fin.castAdd 1 ∘ sndIdx F G)
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨hF.mp h1, hG.mp h2, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨hF.mpr h1, hG.mpr h2, h3⟩, h4⟩
  supp := by
    intro y s hs i
    exact F.supp y _ ((mem_gDens_nativeRep _ _ _ _ _ _ _ y s).mp hs).1.1 i

end MulRep

set_option maxHeartbeats 3200000 in
/-- **The value of a product at `(x, γ)` is the product of the values.** -/
theorem krcValue_fibreRep_mulGRep {kF kG : ℕ} (F : S.GRep n l kF) (G : S.GRep n l kG)
    (γ : Fin l → Values.Gamma (M := M)) (x : Fin (n+1) → VFType (M := M)) :
    (S.extendGamma γ).krcValue ((mulGRep F G).fibreRep γ) x =
      (S.extendGamma γ).krcValue (F.fibreRep γ) x * (S.extendGamma γ).krcValue (G.fibreRep γ) x := by
  obtain ⟨c, hc⟩ := exists_hasVal γ
  let T := (S.extendGamma γ).extendVF x
  let A := F.rep.arity + 1
  let B := G.rep.arity + 1
  rw [← (S.extendGamma γ).krcValue_mulRep (F.fibreRep γ) (G.fibreRep γ) x]
  have hmem : ∀ s : Fin (A + B + 1 + 1) → CanonicalRV.RVSort M,
      s ∈ ((S.extendGamma γ).rowObject ((mulGRep F G).fibreRep γ) x).val.underlying.obj.domain.carrier ↔
        (((gcat c x, s ∘ Fin.castAdd 1 ∘ fstIdx F G) : Point (M := M) (l + n + 1) A) ∈ S.gDens F.rep ∧
          ((gcat c x, s ∘ Fin.castAdd 1 ∘ sndIdx F G) : Point (M := M) (l + n + 1) B) ∈ S.gDens G.rep ∧
          s (Fin.castAdd 1 (Fin.last _)) =
            s (Fin.castAdd 1 (fstIdx F G (Fin.last _))) * s (Fin.castAdd 1 (sndIdx F G (Fin.last _)))) ∧
        s (Fin.last _) = s (Fin.castAdd 1 (Fin.last _)) := fun s =>
    (mem_fibreCarrier_iff (mulGRep F G).inv hc x s).trans
      (mem_gDens_nativeRep S (mulCarrier F G) (mulCarrier_gamma F G) _ _ _ _ (gcat c x) s)
  have hmemV : ∀ r : Fin (A + B) → CanonicalRV.RVSort M,
      r ∈ ((S.extendGamma γ).rowObject ((S.extendGamma γ).mulRep (F.fibreRep γ) (G.fibreRep γ)) x).val.underlying.obj.domain.carrier ↔
        ((gcat c x, r ∘ Fin.castAdd B) : Point (M := M) (l + n + 1) A) ∈ S.gDens F.rep ∧
          ((gcat c x, r ∘ Fin.natAdd A) : Point (M := M) (l + n + 1) B) ∈ S.gDens G.rep := fun r =>
    (FibreProducts.mem_fibreDomain _ _ x r).trans
      (and_congr (mem_fibreCarrier_iff F.inv hc x _) (mem_fibreCarrier_iff G.inv hc x _))
  rw [krcValue, krcValue, rowValue, rowValue]
  congr 1
  refine rvClass_eq_of_select T _ _ (Fin.castAdd 1 ∘ Fin.castAdd 1 : Fin (A + B) → Fin (A + B + 1 + 1))
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨⟨h1, h2, _⟩, _⟩ := (hmem s).mp hs
    exact (hmemV _).mpr ⟨h1, h2⟩
  · intro s hs s' hs' he
    obtain ⟨⟨_, _, h3⟩, h4⟩ := (hmem s).mp hs
    obtain ⟨⟨_, _, h3'⟩, h4'⟩ := (hmem s').mp hs'
    have he1 : s ∘ Fin.castAdd 1 = s' ∘ Fin.castAdd 1 := by
      funext j
      refine Fin.lastCases ?_ (fun i => congrFun he i) j
      change s (Fin.castAdd 1 (Fin.last _)) = s' (Fin.castAdd 1 (Fin.last _))
      rw [h3, h3']
      exact congrArg₂ (· * ·) (congrFun he _) (congrFun he _)
    funext j
    refine Fin.lastCases ?_ (fun i => congrFun he1 i) j
    change s (Fin.last (A + B + 1)) = s' (Fin.last (A + B + 1))
    rw [h4, h4']
    exact congrFun he1 (Fin.last _)
  · intro r hr
    obtain ⟨h1, h2⟩ := (hmemV r).mp hr
    let w := r (Fin.castAdd B (Fin.last _)) * r (Fin.natAdd A (Fin.last _))
    let z : Fin (A + B + 1) → CanonicalRV.RVSort M := Fin.snoc (α := fun _ => CanonicalRV.RVSort M) r w
    let s : Fin (A + B + 1 + 1) → CanonicalRV.RVSort M := Fin.snoc (α := fun _ => CanonicalRV.RVSort M) z w
    have hz : z ∘ Fin.castAdd 1 = r := funext fun j => Fin.snoc_castSucc (α := fun _ => _) w r j
    have hs : s ∘ Fin.castAdd 1 = z := funext fun j => Fin.snoc_castSucc (α := fun _ => _) w z j
    have hzl : z (Fin.last _) = w := Fin.snoc_last (α := fun _ => _) w r
    have hsl : s (Fin.last _) = w := Fin.snoc_last (α := fun _ => _) w z
    refine ⟨s, (hmem s).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · have he : s ∘ Fin.castAdd 1 ∘ fstIdx F G = r ∘ Fin.castAdd B := by
        rw [← Function.comp_assoc, hs, ← Function.comp_assoc, hz]
      rw [he]; exact h1
    · have he : s ∘ Fin.castAdd 1 ∘ sndIdx F G = r ∘ Fin.natAdd A := by
        rw [← Function.comp_assoc, hs, ← Function.comp_assoc, hz]
      rw [he]; exact h2
    · change (s ∘ Fin.castAdd 1) (Fin.last _) = (s ∘ Fin.castAdd 1) (fstIdx F G (Fin.last _)) *
        (s ∘ Fin.castAdd 1) (sndIdx F G (Fin.last _))
      rw [hs, hzl]
      change w = (z ∘ Fin.castAdd 1) (Fin.castAdd B (Fin.last _)) * (z ∘ Fin.castAdd 1) (Fin.natAdd A (Fin.last _))
      rw [hz]
    · change s (Fin.last _) = (s ∘ Fin.castAdd 1) (Fin.last _)
      rw [hsl, hs, hzl]
    · change (s ∘ Fin.castAdd 1) ∘ Fin.castAdd 1 = r
      rw [hs, hz]
  · intro s hs; rfl
  · intro s hs
    obtain ⟨⟨_, _, h3⟩, h4⟩ := (hmem s).mp hs
    exact (h4.trans h3).symm

/-! ### Products of representatives and functions -/

/-- The product of two homogeneous representatives of any degrees. -/
def mulAnyG (FG : S.AnyGRep n l × S.AnyGRep n l) : S.AnyGRep n l :=
  ⟨(FG.1.1 + 1) + FG.2.1, mulGRep FG.1.2 FG.2.2⟩

theorem listGValue_product (L1 L2 : List (S.AnyGRep n l)) (x : Fin (n+1) → VFType (M := M))
    (γ : Fin l → Values.Gamma (M := M)) :
    listGValue ((L1 ×ˢ L2).map mulAnyG) x γ = listGValue L1 x γ * listGValue L2 x γ := by
  simp only [listGValue, List.map_map, Function.comp_def, mulAnyG, krcValue_fibreRep_mulGRep]
  exact list_sum_map_product (fun F : S.AnyGRep n l => (S.extendGamma γ).krcValue (F.2.fibreRep γ) x)
    (fun G : S.AnyGRep n l => (S.extendGamma γ).krcValue (G.2.fibreRep γ) x) L1 L2

namespace GFRep

instance : Mul (S.GFRep n l) := ⟨fun P Q =>
  ⟨(P.pos ×ˢ Q.pos).map mulAnyG ++ (P.neg ×ˢ Q.neg).map mulAnyG,
    (P.pos ×ˢ Q.neg).map mulAnyG ++ (P.neg ×ˢ Q.pos).map mulAnyG⟩⟩

theorem value_mul (P Q : S.GFRep n l) (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    (P * Q).value x γ = P.value x γ * Q.value x γ := by
  show listGValue ((P.pos ×ˢ Q.pos).map mulAnyG ++ (P.neg ×ˢ Q.neg).map mulAnyG) x γ -
      listGValue ((P.pos ×ˢ Q.neg).map mulAnyG ++ (P.neg ×ˢ Q.pos).map mulAnyG) x γ = _
  have happ : ∀ A B : List (S.AnyGRep n l), listGValue (A ++ B) x γ = listGValue A x γ + listGValue B x γ := by
    intro A B; simp only [listGValue, List.map_append, List.sum_append]
  rw [happ, happ, listGValue_product, listGValue_product, listGValue_product, listGValue_product]
  simp only [value]
  ring

end GFRep

namespace GFun

instance : Mul (S.GFun n l) :=
  ⟨Quotient.map₂ (· * ·) (fun P P' (h : ∀ y δ, P.value y δ = P'.value y δ) Q Q'
    (g : ∀ y δ, Q.value y δ = Q'.value y δ) x γ => by
      show (P * Q).value x γ = (P' * Q').value x γ
      rw [GFRep.value_mul, GFRep.value_mul, h x γ, g x γ])⟩

/-- **The value of a product is the product of the values.** -/
theorem value_mul (f g : S.GFun n l) (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    (f * g).value x γ = f.value x γ * g.value x γ := by
  induction f using Quotient.inductionOn with
  | h P => induction g using Quotient.inductionOn with
    | h Q => exact GFRep.value_mul P Q x γ

theorem fibre_mul (f g : S.GFun n l) (γ : Fin l → Values.Gamma (M := M)) :
    (f * g).fibre γ = f.fibre γ * g.fibre γ :=
  Fn.ext fun x => by rw [Fn.value_mul, value_fibre, value_fibre, value_fibre, value_mul]

theorem ofFn_mul (f g : S.Fn n) : ofFn (l := l) (f * g) = ofFn f * ofFn g :=
  ext fun x γ => by rw [value_mul, value_ofFn, value_ofFn, value_ofFn, Fn.value_mul, map_mul]

theorem pullSection_mul (f g : S.GFun n l)
    (p : (Fin (n+1) → VFType (M := M)) → Fin l → Values.Gamma (M := M))
    (hp : GammaSetDefinable S.base (sectionGraph p)) :
    (f * g).pullSection p hp = f.pullSection p hp * g.pullSection p hp :=
  Fn.ext fun x => by
    rw [Fn.value_mul, value_pullSection, value_pullSection, value_pullSection, value_mul, map_mul]

end GFun

end Setting

end FourierSection2
