import FourierSection2.GammaFunctions

/-!
# `fn(VFⁿ⁺¹ × Γˡ, KRC)`

A **representative** on `VFⁿ⁺¹ × Γˡ` is a signed finite sum of homogeneous representatives
(`GRep`); its value at `(x, γ)` lies in `KRC_{S⟨γ⟩⟨x⟩}`. Two representatives are equivalent if
they have the same value at every point; `fn(VFⁿ⁺¹ × Γˡ, KRC)` is the set of classes (`GFun`).

* `GFun.fibre F γ ∈ fn(VFⁿ⁺¹, KRC)` over `S⟨γ⟩`, with `(fibre F γ)(x) = F(x, γ)`.
* `GFun.pullVal F ∈ fn(VFˡ × VFⁿ⁺¹, KRC)` over `S`, the pullback along `v` in the `Γ`-block:
  for `v(c) = γ` its value at `(c, x)` is the base change of `F(x, γ)`
  (`krcExt_value_pullVal`), and it vanishes where the block has a zero coordinate. It has the
  representative `GFRep.toFRep P` (for `F = ⟦P⟧`), every term of which is invariant in the block
  (`GFRep.toFRep_inv`).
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

namespace Setting

variable {S : Setting M} {n l : ℕ}

/-! ### Representatives with empty rows -/

/-- A representative whose row at `y` is empty has value `0` at `y`. -/
theorem krcValue_eq_zero_of_empty {N k : ℕ} (F : S.Rep N k) (y : Fin (N+1) → VFType (M := M))
    (hE : (S.rowObject F y).val.underlying.obj.domain.carrier = ∅) : S.krcValue F y = 0 := by
  have hR : VolumeObjectGamma (S.rowObject F y).val (S.extendVF y).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject F y).property
  let E := GammaVolumeObjects.empty (S.extendVF y).base (S.extCodeContext y).base k
  have h := gammaVolumeBlowupClass_iso S.hc (S.extCodeContext y) (S.extendVF y).base
    (U := ⟨_, hR⟩) (V := E)
    (RVVolumeIso.of_empty S.hc (S.extCodeContext y) _ _ hE rfl)
    (gamma_volume_iso_of_empty _ hE)
  have h0 : S.rowValue F y = 0 :=
    h.trans (gammaVolumeBlowupClass_empty S.hc (S.extCodeContext y) (S.extendVF y).base k)
  rw [krcValue, h0]
  simp [krcOf, KRCRing.ofDegree_zero]

/-- A `Γ`-representative vanishes where the block has a zero coordinate. -/
theorem GRep.krcValue_rep_zero {k : ℕ} (F : S.GRep n l k) (y : Fin (l + n + 1) → VFType (M := M))
    (hy : ∃ i : Fin l, y (Fin.castAdd (n+1) i) = 0) : S.krcValue F.rep y = 0 := by
  apply krcValue_eq_zero_of_empty
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨i, hi⟩ := hy
  let w := F.rep.family.form.value ⟨(y, r), hr⟩
  let s : Fin (F.rep.arity + 1) → CanonicalRV.RVSort M := Fin.snoc (α := fun _ => CanonicalRV.RVSort M) r w
  have hs1 : s ∘ Fin.castAdd 1 = r := funext fun j => Fin.snoc_castSucc (α := fun _ => _) w r j
  have hs : ((y, s) : Point (M := M) (l + n + 1) (F.rep.arity + 1)) ∈ S.gDens F.rep := by
    refine (mem_densGraph_iff F.rep.family.form y s).mpr ⟨?_, ?_⟩
    · rw [hs1]; exact hr
    · change Fin.snoc (α := fun _ => CanonicalRV.RVSort M) r w (Fin.last _) = _
      rw [Fin.snoc_last]
      exact congrArg F.rep.family.form.value (Subtype.ext (Prod.ext rfl hs1.symm))
  exact F.supp y s hs i hi

/-! ### Representatives on `VFⁿ⁺¹ × Γˡ` -/

variable (S) in
/-- A homogeneous representative on `VFⁿ⁺¹ × Γˡ` of some degree. -/
abbrev AnyGRep (n l : ℕ) := Σ k : ℕ, S.GRep n l k

variable (S) in
/-- **A representative on `VFⁿ⁺¹ × Γˡ`**: a formal sum with signs of homogeneous ones. -/
structure GFRep (n l : ℕ) where
  pos : List (S.AnyGRep n l)
  neg : List (S.AnyGRep n l)

/-- The value of a list of terms at `(x, γ)`. -/
def listGValue (L : List (S.AnyGRep n l)) (x : Fin (n+1) → VFType (M := M))
    (γ : Fin l → Values.Gamma (M := M)) : ((S.extendGamma γ).extendVF x).KRC :=
  (L.map fun F => (S.extendGamma γ).krcValue (F.2.fibreRep γ) x).sum

namespace GFRep

/-- **The value at `(x, γ)`**, in `KRC_{S⟨γ⟩⟨x⟩}`. -/
def value (P : S.GFRep n l) (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    ((S.extendGamma γ).extendVF x).KRC :=
  listGValue P.pos x γ - listGValue P.neg x γ

/-- The fibre over `γ`, a representative on `VFⁿ⁺¹` over `S⟨γ⟩`. -/
def fibre (P : S.GFRep n l) (γ : Fin l → Values.Gamma (M := M)) : (S.extendGamma γ).FRep n :=
  ⟨P.pos.map (fun F => ⟨F.1, F.2.fibreRep γ⟩), P.neg.map (fun F => ⟨F.1, F.2.fibreRep γ⟩)⟩

theorem value_fibre (P : S.GFRep n l) (γ : Fin l → Values.Gamma (M := M)) (x : Fin (n+1) → VFType (M := M)) :
    (P.fibre γ).value x = P.value x γ := by
  simp only [FRep.value, fibre, value, listValue, listGValue, List.map_map, Function.comp_def]

/-- The underlying representative on `VFˡ × VFⁿ⁺¹`. -/
def toFRep (P : S.GFRep n l) : S.FRep (l + n) :=
  ⟨P.pos.map (fun F => ⟨F.1, F.2.rep⟩), P.neg.map (fun F => ⟨F.1, F.2.rep⟩)⟩

/-- **Every term of the underlying representative is invariant in the `Γ`-block.** -/
theorem toFRep_inv (P : S.GFRep n l) : ∀ G ∈ P.toFRep.pos ++ P.toFRep.neg, S.GInv G.2 := by
  intro G hG
  rcases List.mem_append.mp hG with h | h
  · obtain ⟨F, _, rfl⟩ := List.mem_map.mp h
    exact F.2.inv
  · obtain ⟨F, _, rfl⟩ := List.mem_map.mp h
    exact F.2.inv

theorem krcExt_value (P : S.GFRep n l) {γ : Fin l → Values.Gamma (M := M)} {c : Fin l → VFType (M := M)}
    (hc : GHasVal c γ) (x : Fin (n+1) → VFType (M := M)) :
    krcExt (S.extendGamma_extendVF_le_append hc x) (P.value x γ) = P.toFRep.value (gcat c x) := by
  simp only [value, listGValue, FRep.value, toFRep, listValue, List.map_map, Function.comp_def,
    map_sub, map_list_sum]
  congr 1 <;> congr 1 <;> apply List.map_congr_left <;> intro F _ <;>
    exact krcExt_krcValue_fibreRep F.2 hc x

theorem value_toFRep_zero (P : S.GFRep n l) (y : Fin (l + n + 1) → VFType (M := M))
    (hy : ∃ i : Fin l, y (Fin.castAdd (n+1) i) = 0) : P.toFRep.value y = 0 := by
  simp only [FRep.value, toFRep, listValue, List.map_map, Function.comp_def,
    GRep.krcValue_rep_zero _ y hy, List.map_const', List.sum_replicate, smul_zero, sub_self]

instance : Add (S.GFRep n l) := ⟨fun P Q => ⟨P.pos ++ Q.pos, P.neg ++ Q.neg⟩⟩
instance : Neg (S.GFRep n l) := ⟨fun P => ⟨P.neg, P.pos⟩⟩
instance : Zero (S.GFRep n l) := ⟨⟨[], []⟩⟩

theorem value_add (P Q : S.GFRep n l) (x γ) : (P + Q).value x γ = P.value x γ + Q.value x γ := by
  show listGValue (P.pos ++ Q.pos) x γ - listGValue (P.neg ++ Q.neg) x γ = _
  simp only [value, listGValue, List.map_append, List.sum_append]; ring

theorem value_neg (P : S.GFRep n l) (x γ) : (-P).value x γ = -P.value x γ := by
  show listGValue P.neg x γ - listGValue P.pos x γ = _
  simp only [value]; ring

theorem value_zero (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    (0 : S.GFRep n l).value x γ = 0 := by
  show listGValue [] x γ - listGValue [] x γ = 0
  exact sub_self _

/-- The representative given by one homogeneous representative. -/
def single {k : ℕ} (F : S.GRep n l k) : S.GFRep n l := ⟨[⟨k, F⟩], []⟩

theorem value_single {k : ℕ} (F : S.GRep n l k) (x γ) :
    (single F).value x γ = (S.extendGamma γ).krcValue (F.fibreRep γ) x := by
  simp [single, value, listGValue]

end GFRep

variable (S) in
/-- Equivalence of representatives on `VFⁿ⁺¹ × Γˡ`: the same value at every point. -/
def gfrepSetoid (n l : ℕ) : Setoid (S.GFRep n l) where
  r P Q := ∀ x γ, P.value x γ = Q.value x γ
  iseqv := ⟨fun _ _ _ => rfl, fun h x γ => (h x γ).symm, fun h g x γ => (h x γ).trans (g x γ)⟩

variable (S) in
/-- **`fn(VFⁿ⁺¹ × Γˡ, KRC)`**. -/
abbrev GFun (n l : ℕ) := Quotient (S.gfrepSetoid n l)

namespace GFun

/-- **The value** `F(x, γ) ∈ KRC_{S⟨γ⟩⟨x⟩}`. -/
def value (F : S.GFun n l) (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    ((S.extendGamma γ).extendVF x).KRC :=
  Quotient.lift (fun P : S.GFRep n l => P.value x γ)
    (fun P Q (h : ∀ y δ, P.value y δ = Q.value y δ) => h x γ) F

theorem value_mk (P : S.GFRep n l) (x γ) : value ⟦P⟧ x γ = P.value x γ := rfl

theorem ext {F G : S.GFun n l} (h : ∀ x γ, F.value x γ = G.value x γ) : F = G := by
  induction F using Quotient.inductionOn with
  | h P =>
    induction G using Quotient.inductionOn with
    | h Q => exact Quotient.sound h

instance : Add (S.GFun n l) :=
  ⟨Quotient.map₂ (· + ·) (fun P P' (h : ∀ y δ, P.value y δ = P'.value y δ) Q Q'
    (g : ∀ y δ, Q.value y δ = Q'.value y δ) x γ => by
      show (P + Q).value x γ = (P' + Q').value x γ
      rw [GFRep.value_add, GFRep.value_add, h x γ, g x γ])⟩
instance : Neg (S.GFun n l) :=
  ⟨Quotient.map (- ·) (fun P P' (h : ∀ y δ, P.value y δ = P'.value y δ) x γ => by
    show (-P).value x γ = (-P').value x γ
    rw [GFRep.value_neg, GFRep.value_neg, h x γ])⟩
instance : Zero (S.GFun n l) := ⟨⟦0⟧⟩
instance : Sub (S.GFun n l) := ⟨fun f g => f + -g⟩
instance : SMul ℕ (S.GFun n l) := ⟨fun k f => Nat.rec 0 (fun _ g => g + f) k⟩
instance : SMul ℤ (S.GFun n l) := ⟨fun k f => match k with
  | .ofNat m => (m • f : S.GFun n l)
  | .negSucc m => -((m+1) • f : S.GFun n l)⟩

theorem value_add (f g : S.GFun n l) (x γ) : (f + g).value x γ = f.value x γ + g.value x γ := by
  induction f using Quotient.inductionOn with
  | h P => induction g using Quotient.inductionOn with
    | h Q => exact GFRep.value_add P Q x γ

theorem value_neg (f : S.GFun n l) (x γ) : (-f).value x γ = -f.value x γ := by
  induction f using Quotient.inductionOn with
  | h P => exact GFRep.value_neg P x γ

theorem value_zero (x : Fin (n+1) → VFType (M := M)) (γ : Fin l → Values.Gamma (M := M)) :
    (0 : S.GFun n l).value x γ = 0 := GFRep.value_zero x γ

theorem value_nsmul (k : ℕ) (f : S.GFun n l) (x γ) : (k • f).value x γ = k • f.value x γ := by
  induction k with
  | zero => exact (value_zero x γ).trans (zero_smul ℕ _).symm
  | succ k ih =>
    change ((k • f) + f).value x γ = _
    rw [value_add, ih, succ_nsmul]

theorem value_zsmul (k : ℤ) (f : S.GFun n l) (x γ) : (k • f).value x γ = k • f.value x γ := by
  cases k with
  | ofNat m => exact (value_nsmul m f x γ).trans (natCast_zsmul _ m).symm
  | negSucc m =>
    change (-((m+1) • f)).value x γ = _
    rw [value_neg, value_nsmul, negSucc_zsmul]

/-- `fn(VFⁿ⁺¹ × Γˡ, KRC)` is an abelian group. -/
instance : AddCommGroup (S.GFun n l) :=
  Function.Injective.addCommGroup (fun f x γ => f.value x γ)
    (fun f g h => GFun.ext (fun x γ => congrFun (congrFun h x) γ))
    (funext fun x => funext fun γ => value_zero x γ)
    (fun f g => funext fun x => funext fun γ => value_add f g x γ)
    (fun f => funext fun x => funext fun γ => value_neg f x γ)
    (fun f g => funext fun x => funext fun γ => by
      change (f + -g).value x γ = f.value x γ - g.value x γ
      rw [value_add, value_neg, sub_eq_add_neg])
    (fun f k => funext fun x => funext fun γ => value_nsmul k f x γ)
    (fun f k => funext fun x => funext fun γ => value_zsmul k f x γ)

theorem value_sub (f g : S.GFun n l) (x γ) : (f - g).value x γ = f.value x γ - g.value x γ := by
  rw [sub_eq_add_neg, value_add, value_neg, ← sub_eq_add_neg]

/-- The function of a homogeneous representative. -/
def ofGRep {k : ℕ} (F : S.GRep n l k) : S.GFun n l := ⟦GFRep.single F⟧

theorem value_ofGRep {k : ℕ} (F : S.GRep n l k) (x γ) :
    (ofGRep F).value x γ = (S.extendGamma γ).krcValue (F.fibreRep γ) x :=
  GFRep.value_single F x γ

/-! ### The fibre over `γ` -/

/-- **The fibre `F(-, γ)`**, a function on `VFⁿ⁺¹` over `S⟨γ⟩`. -/
def fibre (F : S.GFun n l) (γ : Fin l → Values.Gamma (M := M)) : (S.extendGamma γ).Fn n :=
  Quotient.map (fun P => P.fibre γ) (fun P Q (h : ∀ y δ, P.value y δ = Q.value y δ) x => by
    show (P.fibre γ).value x = (Q.fibre γ).value x
    rw [GFRep.value_fibre, GFRep.value_fibre]; exact h x γ) F

theorem value_fibre (F : S.GFun n l) (γ : Fin l → Values.Gamma (M := M)) (x : Fin (n+1) → VFType (M := M)) :
    (F.fibre γ).value x = F.value x γ := by
  induction F using Quotient.inductionOn with
  | h P => exact GFRep.value_fibre P γ x

theorem fibre_add (F G : S.GFun n l) (γ : Fin l → Values.Gamma (M := M)) :
    (F + G).fibre γ = F.fibre γ + G.fibre γ :=
  Fn.ext fun x => by rw [Fn.value_add, value_fibre, value_fibre, value_fibre, value_add]

/-! ### The pullback along `v` -/

theorem toFRep_value_eq (P Q : S.GFRep n l) (h : ∀ x γ, P.value x γ = Q.value x γ)
    (y : Fin (l + n + 1) → VFType (M := M)) : P.toFRep.value y = Q.toFRep.value y := by
  let c : Fin l → VFType (M := M) := y ∘ Fin.castAdd (n+1)
  let x : Fin (n+1) → VFType (M := M) := y ∘ Fin.natAdd l
  have hy : gcat c x = y := Fin.append_castAdd_natAdd
  by_cases h0 : ∀ i, c i ≠ 0
  · have hr : ∀ i, (CanonicalRV.encodedRv (c i)).val ≠ iRVZero := fun i h' =>
      h0 i ((CanonicalRV.encodedRv_zero_iff (c i)).mp h')
    let γ : Fin l → Values.Gamma (M := M) := fun i => gvGamma (c i) (hr i)
    have hc : GHasVal c γ := fun i => rfl
    rw [← hy, ← P.krcExt_value hc x, ← Q.krcExt_value hc x, h x γ]
  · simp only [not_forall, not_not] at h0
    obtain ⟨i, hi⟩ := h0
    rw [P.value_toFRep_zero y ⟨i, hi⟩, Q.value_toFRep_zero y ⟨i, hi⟩]

/-- **The pullback along `v` in the `Γ`-block**, a function on `VFˡ × VFⁿ⁺¹` over `S`. -/
def pullVal (F : S.GFun n l) : S.Fn (l + n) :=
  Quotient.map GFRep.toFRep (fun P Q (h : ∀ y δ, P.value y δ = Q.value y δ) y => toFRep_value_eq P Q h y) F

theorem pullVal_mk (P : S.GFRep n l) : pullVal ⟦P⟧ = ⟦P.toFRep⟧ := rfl

/-- **For `v(c) = γ`, the value of the pullback at `(c, x)` is the base change of `F(x, γ)`.** -/
theorem krcExt_value_pullVal (F : S.GFun n l) {γ : Fin l → Values.Gamma (M := M)} {c : Fin l → VFType (M := M)}
    (hc : GHasVal c γ) (x : Fin (n+1) → VFType (M := M)) :
    krcExt (S.extendGamma_extendVF_le_append hc x) (F.value x γ) = F.pullVal.value (gcat c x) := by
  induction F using Quotient.inductionOn with
  | h P => exact P.krcExt_value hc x

/-- The pullback vanishes where the block has a zero coordinate. -/
theorem value_pullVal_zero (F : S.GFun n l) (y : Fin (l + n + 1) → VFType (M := M))
    (hy : ∃ i : Fin l, y (Fin.castAdd (n+1) i) = 0) : F.pullVal.value y = 0 := by
  induction F using Quotient.inductionOn with
  | h P => exact P.value_toFRep_zero y hy

theorem pullVal_add (F G : S.GFun n l) : (F + G).pullVal = F.pullVal + G.pullVal := by
  induction F using Quotient.inductionOn with
  | h P => induction G using Quotient.inductionOn with
    | h Q =>
      apply Fn.ext
      intro y
      rw [Fn.value_add]
      show FRep.value ⟨(P.pos ++ Q.pos).map (fun F => ⟨F.1, F.2.rep⟩),
        (P.neg ++ Q.neg).map (fun F => ⟨F.1, F.2.rep⟩)⟩ y = P.toFRep.value y + Q.toFRep.value y
      simp only [FRep.value, GFRep.toFRep, listValue, List.map_append, List.sum_append, List.map_map,
        Function.comp_def]
      ring

end GFun

end Setting

end FourierSection2
