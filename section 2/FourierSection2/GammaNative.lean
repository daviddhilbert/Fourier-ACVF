import FourierSection2.GammaIndicator

/-!
# Representatives on `VFⁿ⁺¹ × Γˡ` from definable sets

Constructors of homogeneous representatives on `VFⁿ⁺¹ × Γˡ` from `Γ`-definable sets whose form
is a coordinate:

* `GRep.ofNative K`: `K ⊆ VFˡ × VFⁿ⁺¹ × RVᵐ` (points `(gcat c x, r)`), invariant in the block
  under `v(c) = v(c')` and supported where `c` has no zero coordinate; the form is the coordinate
  `δ`. The fibre over `γ` has the rows of `K` at any `c` with `v(c) = γ`
  (`mem_row_fibreRep_ofNative`), and its value is the value of the native representative over
  `S⟨γ⟩` on `K_γ = {(x, r) : ∃ c, v(c) = γ, (c, x, r) ∈ K}` (`krcValue_fibreRep_ofNative`).
* `GRep.ofCodeSet Y`: `Y ⊆ VFⁿ⁺¹ × RVˡ × RVᵐ` (points `(x, append t r)`, the `Γ`-coordinates coded
  by `t ∈ RVˡ`), invariant under `vrv(t) = vrv(t')`, with `t` nonzero on `Y`; it is `ofNative` on
  `{(c, x, r) : (x, rv(c), r) ∈ Y}`, and its fibre over `γ` has the rows of `Y` at any code `t` of
  `γ` (`mem_row_fibreRep_ofCodeSet`).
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

/-! ### Block fibres of definable sets -/

/-- The fibre over `γ` of a set on `VFˡ × VFⁿ⁺¹ × RVᵐ`: `{(x, r) : ∃ c, v(c) = γ, (c, x, r) ∈ K}`. -/
def blockFibre {m : ℕ} (K : Set (Point (M := M) (l + n + 1) m)) (γ : Fin l → Values.Gamma (M := M)) :
    Set (Point (M := M) (n+1) m) :=
  {q | ∃ c : Fin l → VFType (M := M), GHasVal c γ ∧
    ((gcat c q.1, q.2) : Point (M := M) (l + n + 1) m) ∈ K}

variable (S) in
theorem blockFibre_gamma {m : ℕ} {K : Set (Point (M := M) (l + n + 1) m)} (hK : GammaSetDefinable S.base K)
    (γ : Fin l → Values.Gamma (M := M)) :
    GammaSetDefinable (S.extendGamma γ).base (blockFibre K γ) := by
  let T := S.extendGamma γ
  have hD : GammaSetDefinable T.base K := (S.le_extendGamma γ).dom.set hK
  have hV : GammaSetDefinable T.base {q : Point (M := M) (l + n + 1) m |
      GHasVal (q.1 ∘ (Fin.castAdd (n+1) : Fin l → Fin (l + (n+1)))) γ} :=
    gamma_hasVal _ γ (fun i => S.extendGamma_contains γ i)
  have h := (gammaLogicInput T.base).image_real
    (mixedCoordinatePointMap (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) (id : Fin m → Fin m) T.base.real)
    ((gammaLogicInput T.base).inter hD hV)
  convert h using 1
  ext q
  constructor
  · rintro ⟨c, hc, hq⟩
    refine ⟨⟨(gcat c q.1, q.2), Set.mem_univ _⟩, ⟨hq, ?_⟩, ?_⟩
    · intro i
      change gv (gcat c q.1 (Fin.castAdd (n+1) i)) = (γ i).val
      rw [gcat_left]
      exact hc i
    · change ((gcat c q.1) ∘ Fin.natAdd l, q.2 ∘ id) = q
      exact Prod.ext (funext fun j => gcat_right c q.1 j) rfl
  · rintro ⟨a, ⟨hD', hV'⟩, rfl⟩
    refine ⟨a.val.1 ∘ Fin.castAdd (n+1), hV', ?_⟩
    change ((gcat (a.val.1 ∘ Fin.castAdd (n+1)) (a.val.1 ∘ Fin.natAdd l), a.val.2 ∘ id) :
      Point (M := M) (l + n + 1) m) ∈ K
    have he : gcat (a.val.1 ∘ Fin.castAdd (n+1)) (a.val.1 ∘ Fin.natAdd l) = a.val.1 :=
      Fin.append_castAdd_natAdd
    rw [he]
    exact hD'

/-- Block invariance of a set: membership at `(c, x, r)` depends on `c` only through `v(c)`. -/
def BlockInv {m : ℕ} (K : Set (Point (M := M) (l + n + 1) m)) : Prop :=
  ∀ (c c' : Fin l → VFType (M := M)), (∀ i, gv (c i) = gv (c' i)) →
    ∀ (x : Fin (n+1) → VFType (M := M)) (r : Fin m → CanonicalRV.RVSort M),
      ((gcat c x, r) : Point (M := M) (l + n + 1) m) ∈ K ↔ ((gcat c' x, r) : Point (M := M) (l + n + 1) m) ∈ K

theorem mem_blockFibre_iff {m : ℕ} {K : Set (Point (M := M) (l + n + 1) m)} (hK : BlockInv K)
    {γ : Fin l → Values.Gamma (M := M)} {c : Fin l → VFType (M := M)} (hc : GHasVal c γ)
    (x : Fin (n+1) → VFType (M := M)) (r : Fin m → CanonicalRV.RVSort M) :
    ((x, r) : Point (M := M) (n+1) m) ∈ blockFibre K γ ↔
      ((gcat c x, r) : Point (M := M) (l + n + 1) m) ∈ K := by
  constructor
  · rintro ⟨c', hc', hq⟩
    exact (hK c' c (gv_eq_of_hasVal hc' hc) x r).mp hq
  · intro h
    exact ⟨c, hc, h⟩

/-! ### `ofNative` -/

section OfNative

variable {m k : ℕ} (K : Set (Point (M := M) (l + n + 1) m)) (hK : GammaSetDefinable S.base K)
  (ρ : Fin (k+1) → Fin m)
  (hfin : ∀ (y : Fin (l + n + 1) → VFType (M := M)) (t : Fin (k+1) → CanonicalRV.RVSort M),
    {r : Fin m → CanonicalRV.RVSort M | ((y, r) : Point (M := M) (l + n + 1) m) ∈ K ∧ r ∘ ρ = t}.Finite)
  (δ : Fin m) (hδ : ∀ q ∈ K, (q.2 δ).val ≠ iRVZero) (hinv : BlockInv K)
  (hsupp : ∀ (y : Fin (l + n + 1) → VFType (M := M)) (r : Fin m → CanonicalRV.RVSort M),
    ((y, r) : Point (M := M) (l + n + 1) m) ∈ K → ∀ i : Fin l, y (Fin.castAdd (n+1) i) ≠ 0)

/-- **A homogeneous representative on `VFⁿ⁺¹ × Γˡ` from a block-invariant native carrier.** -/
def GRep.ofNative : S.GRep n l k where
  rep := S.nativeRep K hK ρ hfin δ hδ
  inv := by
    intro c c' hcc x s
    rw [mem_gDens_nativeRep, mem_gDens_nativeRep]
    exact and_congr_left' (hinv c c' hcc x _)
  supp := by
    intro y s hs i
    exact hsupp y _ ((mem_gDens_nativeRep _ _ _ _ _ _ _ y s).mp hs).1 i

/-- **The rows of the fibre over `γ` are the rows of `K` at any `c` with `v(c) = γ`** (with the
form coordinate repeated last). -/
theorem GRep.mem_row_fibreRep_ofNative {γ : Fin l → Values.Gamma (M := M)} {c : Fin l → VFType (M := M)}
    (hc : GHasVal c γ) (x : Fin (n+1) → VFType (M := M)) (s : Fin (m + 1) → CanonicalRV.RVSort M) :
    s ∈ ((S.extendGamma γ).rowObject
        ((GRep.ofNative K hK ρ hfin δ hδ hinv hsupp).fibreRep γ) x).val.underlying.obj.domain.carrier ↔
      ((gcat c x, s ∘ Fin.castAdd 1) : Point (M := M) (l + n + 1) m) ∈ K ∧
        s (Fin.last m) = s (Fin.castAdd 1 δ) :=
  (mem_fibreCarrier_iff (GRep.ofNative K hK ρ hfin δ hδ hinv hsupp).inv hc x s).trans
    (mem_gDens_nativeRep S K hK ρ hfin δ hδ (gcat c x) s)

/-- The native representative over `S⟨γ⟩` on the fibre `K_γ` of `K`. -/
def fibreNative (γ : Fin l → Values.Gamma (M := M)) : (S.extendGamma γ).Rep n k :=
  (S.extendGamma γ).nativeRep (blockFibre K γ) (S.blockFibre_gamma hK γ) ρ
    (fun x t => by
      obtain ⟨c, hc⟩ := exists_hasVal γ
      exact (hfin (gcat c x) t).subset fun r hr => ⟨(mem_blockFibre_iff hinv hc x r).mp hr.1, hr.2⟩)
    δ (by rintro q ⟨c, _, hq⟩; exact hδ _ hq)

set_option maxHeartbeats 1600000 in
/-- **The value at `(x, γ)` of `ofNative K` is the value at `x` of the native representative on
the fibre `K_γ` over `S⟨γ⟩`.** -/
theorem GRep.krcValue_fibreRep_ofNative (γ : Fin l → Values.Gamma (M := M)) (x : Fin (n+1) → VFType (M := M)) :
    (S.extendGamma γ).krcValue ((GRep.ofNative K hK ρ hfin δ hδ hinv hsupp).fibreRep γ) x =
      (S.extendGamma γ).krcValue (fibreNative K hK ρ hfin δ hδ hinv γ) x := by
  obtain ⟨c, hc⟩ := exists_hasVal γ
  let T := (S.extendGamma γ).extendVF x
  rw [krcValue, krcValue, rowValue, rowValue]
  congr 1
  refine rvClass_eq_of_select T _ _ (Fin.castAdd 1 : Fin m → Fin (m+1)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact (mem_blockFibre_iff hinv hc x _).mpr
      ((GRep.mem_row_fibreRep_ofNative K hK ρ hfin δ hδ hinv hsupp hc x s).mp hs).1
  · intro s hs s' hs' he
    have h3 := ((GRep.mem_row_fibreRep_ofNative K hK ρ hfin δ hδ hinv hsupp hc x s).mp hs).2
    have h3' := ((GRep.mem_row_fibreRep_ofNative K hK ρ hfin δ hδ hinv hsupp hc x s').mp hs').2
    funext j
    refine Fin.lastCases ?_ (fun i => congrFun he i) j
    change s (Fin.last m) = s' (Fin.last m)
    rw [h3, h3']
    exact congrFun he δ
  · intro r hr
    let s : Fin (m+1) → CanonicalRV.RVSort M := Fin.snoc (α := fun _ => CanonicalRV.RVSort M) r (r δ)
    have hs : s ∘ Fin.castAdd 1 = r := funext fun j => Fin.snoc_castSucc (α := fun _ => _) (r δ) r j
    refine ⟨s, (GRep.mem_row_fibreRep_ofNative K hK ρ hfin δ hδ hinv hsupp hc x s).mpr ⟨?_, ?_⟩, hs⟩
    · rw [hs]; exact (mem_blockFibre_iff hinv hc x r).mp hr
    · exact (Fin.snoc_last (α := fun _ => CanonicalRV.RVSort M) (r δ) r).trans (congrFun hs δ).symm
  · intro s hs; rfl
  · intro s hs
    exact ((GRep.mem_row_fibreRep_ofNative K hK ρ hfin δ hδ hinv hsupp hc x s).mp hs).2.symm

end OfNative

/-! ### `ofCodeSet` -/

/-- The carrier `{(c, x, r) : (x, rv(c), r) ∈ Y}` of an `RV`-coded set. -/
def codeCarrier {m : ℕ} (Y : Set (Point (M := M) (n+1) (l + m))) : Set (Point (M := M) (l + n + 1) m) :=
  {q | ((q.1 ∘ Fin.natAdd l, Fin.append (fun i => CanonicalRV.encodedRv (q.1 (Fin.castAdd (n+1) i))) q.2) :
    Point (M := M) (n+1) (l + m)) ∈ Y}

variable (S) in
theorem codeCarrier_gamma {m : ℕ} {Y : Set (Point (M := M) (n+1) (l + m))} (hY : GammaSetDefinable S.base Y) :
    GammaSetDefinable S.base (codeCarrier (l := l) Y) := by
  let L := gammaLogicInput S.base
  have h1 : GammaSetDefinable S.base {q : Point (M := M) (l + (n+1)) (l + m) | ∀ i : Fin l,
      q.2 (Fin.castAdd m i) = SpecialTransformations.Section5.rv (q.1 (Fin.castAdd (n+1) i))} :=
    gamma_rv_block
  have h2 := gamma_mixed_coordinate_preimage hY
    (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) (id : Fin (l + m) → Fin (l + m))
  have h := L.image_real
    (mixedCoordinatePointMap (id : Fin (l + n + 1) → Fin (l + n + 1)) (Fin.natAdd l : Fin m → Fin (l + m))
      S.base.real)
    (L.inter h1 h2)
  convert h using 1
  ext q
  constructor
  · intro hq
    let t : Fin l → CanonicalRV.RVSort M := fun i => CanonicalRV.encodedRv (q.1 (Fin.castAdd (n+1) i))
    refine ⟨⟨(q.1, Fin.append t q.2), Set.mem_univ _⟩, ⟨fun i => ?_, hq⟩, ?_⟩
    · change Fin.append t q.2 (Fin.castAdd m i) = _
      rw [Fin.append_left]
      rfl
    · change ((q.1 ∘ id, Fin.append t q.2 ∘ Fin.natAdd l) : Point (M := M) (l + n + 1) m) = q
      exact Prod.ext rfl (funext fun j => Fin.append_right t q.2 j)
  · rintro ⟨a, ⟨hA1, hA2⟩, rfl⟩
    change ((a.val.1 ∘ Fin.natAdd l, Fin.append (fun i => CanonicalRV.encodedRv (a.val.1 (Fin.castAdd (n+1) i)))
      (a.val.2 ∘ Fin.natAdd l)) : Point (M := M) (n+1) (l + m)) ∈ Y
    have he : Fin.append (fun i => CanonicalRV.encodedRv (a.val.1 (Fin.castAdd (n+1) i)))
        (a.val.2 ∘ Fin.natAdd l) = a.val.2 := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left]
        exact (hA1 i).symm
      · rw [Fin.append_right]
        rfl
    rw [he]
    exact hA2

/-- **The data of an `RV`-coded representative on `VFⁿ⁺¹ × Γˡ`**: `Y ⊆ VFⁿ⁺¹ × RVˡ × RVᵐ` with points
`(x, append t r)`, `Γ`-definable over `S`, invariant under `vrv(t) = vrv(t')`, `t` nonzero on `Y`, with
finite fibres over the selected coordinates `ρ` and the form at the coordinate `δ`. -/
structure CodeSet (S : Setting M) (n l m k : ℕ) where
  Y : Set (Point (M := M) (n+1) (l + m))
  gamma : GammaSetDefinable S.base Y
  inv : ∀ (x : Fin (n+1) → VFType (M := M)) (t t' : Fin l → CanonicalRV.RVSort M)
    (r : Fin m → CanonicalRV.RVSort M), (∀ i, Values.vrv (t i) = Values.vrv (t' i)) →
      (((x, Fin.append t r) : Point (M := M) (n+1) (l + m)) ∈ Y ↔
        ((x, Fin.append t' r) : Point (M := M) (n+1) (l + m)) ∈ Y)
  nonzero : ∀ (x : Fin (n+1) → VFType (M := M)) (t : Fin l → CanonicalRV.RVSort M)
    (r : Fin m → CanonicalRV.RVSort M), ((x, Fin.append t r) : Point (M := M) (n+1) (l + m)) ∈ Y →
      ∀ i, (t i).val ≠ iRVZero
  sel : Fin (k+1) → Fin m
  finite : ∀ (x : Fin (n+1) → VFType (M := M)) (t : Fin l → CanonicalRV.RVSort M)
    (s : Fin (k+1) → CanonicalRV.RVSort M),
    {r : Fin m → CanonicalRV.RVSort M | ((x, Fin.append t r) : Point (M := M) (n+1) (l + m)) ∈ Y ∧ r ∘ sel = s}.Finite
  dens : Fin m
  dens_ne : ∀ (x : Fin (n+1) → VFType (M := M)) (t : Fin l → CanonicalRV.RVSort M)
    (r : Fin m → CanonicalRV.RVSort M), ((x, Fin.append t r) : Point (M := M) (n+1) (l + m)) ∈ Y →
      (r dens).val ≠ iRVZero

namespace CodeSet

variable {m k : ℕ} (D : S.CodeSet n l m k)

theorem codeCarrier_iff (c : Fin l → VFType (M := M)) (x : Fin (n+1) → VFType (M := M))
    (r : Fin m → CanonicalRV.RVSort M) :
    ((gcat c x, r) : Point (M := M) (l + n + 1) m) ∈ codeCarrier D.Y ↔
      ((x, Fin.append (fun i => CanonicalRV.encodedRv (c i)) r) : Point (M := M) (n+1) (l + m)) ∈ D.Y := by
  have hx : gcat c x ∘ (Fin.natAdd l : Fin (n+1) → Fin (l + (n+1))) = x := funext fun j => gcat_right c x j
  have hc : (fun i => CanonicalRV.encodedRv (gcat c x (Fin.castAdd (n+1) i))) =
      fun i => CanonicalRV.encodedRv (c i) := funext fun i => by rw [gcat_left]
  change ((gcat c x ∘ Fin.natAdd l, Fin.append (fun i => CanonicalRV.encodedRv (gcat c x (Fin.castAdd (n+1) i))) r) :
    Point (M := M) (n+1) (l + m)) ∈ D.Y ↔ _
  rw [hx, hc]

theorem blockInv : BlockInv (l := l) (n := n) (codeCarrier D.Y) := by
  intro c c' hcc x r
  rw [D.codeCarrier_iff, D.codeCarrier_iff]
  exact D.inv x _ _ r hcc

/-- **The `Γ`-representative of an `RV`-coded set.** -/
def toGRep : S.GRep n l k :=
  GRep.ofNative (codeCarrier D.Y) (S.codeCarrier_gamma D.gamma) D.sel
    (fun y s => by
      have hy : gcat (y ∘ Fin.castAdd (n+1)) (y ∘ Fin.natAdd l) = y := Fin.append_castAdd_natAdd
      apply (D.finite (y ∘ Fin.natAdd l) (fun i => CanonicalRV.encodedRv (y (Fin.castAdd (n+1) i))) s).subset
      rintro r ⟨hr, hs⟩
      refine ⟨?_, hs⟩
      rw [← hy] at hr
      exact (D.codeCarrier_iff _ _ r).mp hr)
    D.dens
    (fun q hq => by
      have hy : gcat (q.1 ∘ Fin.castAdd (n+1)) (q.1 ∘ Fin.natAdd l) = q.1 := Fin.append_castAdd_natAdd
      have hq' : ((gcat (q.1 ∘ Fin.castAdd (n+1)) (q.1 ∘ Fin.natAdd l), q.2) :
          Point (M := M) (l + n + 1) m) ∈ codeCarrier D.Y := by rw [hy]; exact hq
      exact D.dens_ne _ _ _ ((D.codeCarrier_iff _ _ _).mp hq'))
    D.blockInv
    (fun y r hr i h0 => by
      have hy : gcat (y ∘ Fin.castAdd (n+1)) (y ∘ Fin.natAdd l) = y := Fin.append_castAdd_natAdd
      have hr' : ((gcat (y ∘ Fin.castAdd (n+1)) (y ∘ Fin.natAdd l), r) :
          Point (M := M) (l + n + 1) m) ∈ codeCarrier D.Y := by rw [hy]; exact hr
      have h := D.nonzero _ _ _ ((D.codeCarrier_iff _ _ _).mp hr') i
      exact h ((CanonicalRV.encodedRv_zero_iff _).mpr h0))

/-- **The rows of the fibre over `γ` are the rows of `Y` at any code `t` of `γ`** (with the form
coordinate repeated last). -/
theorem mem_row_fibreRep {γ : Fin l → Values.Gamma (M := M)} {t : Fin l → CanonicalRV.RVSort M}
    (ht : ∀ i, Values.vrv (t i) = (γ i).val) (x : Fin (n+1) → VFType (M := M))
    (s : Fin (m + 1) → CanonicalRV.RVSort M) :
    s ∈ ((S.extendGamma γ).rowObject (D.toGRep.fibreRep γ) x).val.underlying.obj.domain.carrier ↔
      ((x, Fin.append t (s ∘ Fin.castAdd 1)) : Point (M := M) (n+1) (l + m)) ∈ D.Y ∧
        s (Fin.last m) = s (Fin.castAdd 1 D.dens) := by
  choose c hc using fun i => CanonicalRV.encodedRv_surjective (M := M) (t i)
  have hcv : GHasVal c γ := fun i => by rw [gv, hc i]; exact ht i
  refine (GRep.mem_row_fibreRep_ofNative _ _ _ _ _ _ _ _ hcv x s).trans ?_
  rw [D.codeCarrier_iff]
  have he : (fun i => CanonicalRV.encodedRv (c i)) = t := funext hc
  rw [he]

end CodeSet

end Setting

end FourierSection2
