import FourierSection3.PairConstancy

/-!
# Polydiscs with variable centre and radius

For a definable `A ⊆ VF^{m+1}`, a centre `c ∈ VF^{m+1}` and a radius `γ ∈ Γ`, let
`Disc c γ A = 𝔬(c, γ) ∩ A`. The radius is carried by a code `t ∈ RV` with `vrv(t) = γ`. The set
`discW A` of the tuples `(c, t, x, x', d, e)` with `x, x' ∈ Disc c (vrv t) A` and `e ∈ 𝒪` is definable
over `S` (`discW_definable`; the condition `vrv(t) < v(xᵢ - cᵢ)` is `¬ (rv(xᵢ - cᵢ) ≤ t)` in the
order of `RV`, `Values.vrv_le_iff`).

For a set `E` of tuples `(x, x', d, e)` definable over `S`, the set `radSet A E` of the pairs `(c, t)`
such that every such tuple over `(c, t)` lies in `E` is definable over `S` (`radSet_definable`):
the complement of a projection.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues)
open SpecialTransformations.Section5 (RawFun rawProj rvCode rvCode_eq rvCode_definable subCode subCode_eq)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Raw functions -/

/-- `z ↦ rv(zᵢ - zⱼ)` is definable. -/
theorem rvSubCode_definable (Sx : Set M) {α : Type} (i j : α) :
    RawFun Sx α (fun z => rvCode (subCode (z i) (z j))) := by
  have hf : RawFun Sx (Fin 1) (fun v => rvCode (v 0)) := rvCode_definable Sx 0
  have hg : ∀ k : Fin 1, RawFun Sx α (fun z => (fun _ : Fin 1 => subCode (z i) (z j)) k) :=
    fun _ => SpecialTransformations.Section5.subCode_definable Sx i j
  exact @Set.DefinableFun.comp M LRV (CanonicalStructure.normalize (M := M)) (Fin 1) α Sx
    (fun v => rvCode (v 0)) _ (fun z _ => subCode (z i) (z j)) hg hf

/-- The code `rv(x - c)` of a difference of VF points. -/
theorem rvCode_subCode (x c : VFType (M := M)) :
    rvCode (subCode x.val c.val) = (CanonicalRV.encodedRv (x - c)).val := by
  rw [subCode_eq, rvCode_eq _ (x - c).property]
  rfl

/-- The value of a nonzero code. -/
def cval (t : M) (ht : NonzeroRV t) : Values.Gamma (M := M) := Values.gammaOf ⟨t, ht.1⟩ ht.2

theorem cval_val (t : M) (ht : NonzeroRV t) : (cval t ht).val = Values.vrv ⟨t, ht.1⟩ := rfl

/-- `vrv(t) < v(y)` iff `¬ (rv(y) ≤ t)`. -/
theorem lt_vval_iff_not_iLe (t : M) (ht : NonzeroRV t) (y : VFType (M := M)) :
    (cval t ht).val < vval y ↔ ¬ iLe (CanonicalRV.encodedRv y).val t := by
  rw [← Values.vrv_le_iff (CanonicalRV.encodedRv y) ⟨t, ht.1⟩, not_le]
  rfl

/-- `vrv(s) ≤ vrv(t)` iff `s ≤ t`. -/
theorem cval_le_iff (s t : M) (hs : NonzeroRV s) (ht : NonzeroRV t) :
    cval s hs ≤ cval t ht ↔ iLe s t :=
  Values.vrv_le_iff ⟨s, hs.1⟩ ⟨t, ht.1⟩

theorem cval_eq_iff (s t : M) (hs : NonzeroRV s) (ht : NonzeroRV t) :
    cval s hs = cval t ht ↔ iLe s t ∧ iLe t s := by
  rw [← cval_le_iff s t hs ht, ← cval_le_iff t s ht hs]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

/-- Every value has a code. -/
theorem exists_cval (γ : Values.Gamma (M := M)) : ∃ (t : M) (ht : NonzeroRV t), cval t ht = γ := by
  obtain ⟨u, h, hv⟩ := exists_code γ
  exact ⟨u, h, Subtype.ext hv⟩

/-! ### Polydiscs -/

variable {m : ℕ}

/-- `𝔬(c, γ) ∩ A`. -/
def Disc (c : Fin (m+1) → VFType (M := M)) (γ : Values.Gamma (M := M)) (A : Set (Fin (m+1) → M)) :
    Set (Fin (m+1) → VFType (M := M)) :=
  {x | (∀ i, γ.val < vval (x i - c i)) ∧ vfValues x ∈ A}

theorem Disc.anti {c : Fin (m+1) → VFType (M := M)} {γ γ' : Values.Gamma (M := M)} (h : γ ≤ γ')
    {A : Set (Fin (m+1) → M)} : Disc c γ' A ⊆ Disc c γ A :=
  fun _ hx => ⟨fun i => lt_of_le_of_lt (show γ.val ≤ γ'.val from h) (hx.1 i), hx.2⟩

/-! ### Coordinates of the tuples `(c, t, x, x', d, e)` -/

/-- The sorts of `(c, t)`. -/
abbrev sortCT (m : ℕ) : Fin (m+1+1) → SortTag := Fin.snoc (fun _ : Fin (m+1) => SortTag.vf) SortTag.rv

/-- The sorts of `(c, t, x, x', d, e)`. -/
abbrev sortW (m : ℕ) : Fin ((m+1+1) + (pairDim m + 1)) → SortTag :=
  Fin.append (sortCT m) (fun _ => SortTag.vf)

/-- The index of `cᵢ`. -/
def wC (i : Fin (m+1)) : Fin ((m+1+1) + (pairDim m + 1)) := Fin.castAdd _ (Fin.castSucc i)
/-- The index of `t`. -/
def wT : Fin ((m+1+1) + (pairDim m + 1)) := Fin.castAdd _ (Fin.last (m+1))
/-- The index of the coordinate `k` of `(x, x', d, e)`. -/
def wZ (k : Fin (pairDim m + 1)) : Fin ((m+1+1) + (pairDim m + 1)) := Fin.natAdd (m+1+1) k

/-- The coordinates of the tuple `(c, t, z)`. -/
def wmk (c : Fin (m+1) → M) (t : M) (z : Fin (pairDim m + 1) → M) : Fin ((m+1+1) + (pairDim m + 1)) → M :=
  Fin.append (Fin.snoc c t) z

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
@[simp] theorem wmk_wC (c : Fin (m+1) → M) (t : M) (z : Fin (pairDim m + 1) → M) (i : Fin (m+1)) :
    wmk c t z (wC i) = c i := by
  simp only [wmk, wC, Fin.append_left, Fin.snoc_castSucc]

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
@[simp] theorem wmk_wT (c : Fin (m+1) → M) (t : M) (z : Fin (pairDim m + 1) → M) :
    wmk c t z wT = t := by
  simp only [wmk, wT, Fin.append_left, Fin.snoc_last]

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
@[simp] theorem wmk_wZ (c : Fin (m+1) → M) (t : M) (z : Fin (pairDim m + 1) → M) (k : Fin (pairDim m + 1)) :
    wmk c t z (wZ k) = z k := by
  simp only [wmk, wZ, Fin.append_right]

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem wmk_eta (w : Fin ((m+1+1) + (pairDim m + 1)) → M) :
    wmk (fun i => w (wC i)) (w wT) (fun k => w (wZ k)) = w := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · exact wmk_wT _ _ _
    · exact wmk_wC _ _ _ i
  · exact wmk_wZ _ _ _ j

/-! ### The tuples over polydiscs -/

/-- The raw `𝒪`. -/
def ooRaw : Set M := Subtype.val '' (OOset : Set (VFType (M := M)))

/-- **The tuples `(c, t, x, x', d, e)` with `x, x' ∈ 𝔬(c, vrv t) ∩ A` and `e ∈ 𝒪`.** -/
def discW (A : Set (Fin (m+1) → M)) : Set (Fin ((m+1+1) + (pairDim m + 1)) → M) :=
  {w | w ∈ sortedUniverse (sortW m) ∧ NonzeroRV (w wT) ∧
    (∀ j, ¬ iLe (rvCode (subCode (w (wZ (iX j))) (w (wC j)))) (w wT)) ∧
    (∀ j, ¬ iLe (rvCode (subCode (w (wZ (iX' j))) (w (wC j)))) (w wT)) ∧
    (fun j => w (wZ (iX j))) ∈ A ∧ (fun j => w (wZ (iX' j))) ∈ A ∧ w (wZ iE) ∈ ooRaw}

theorem mem_discW (A : Set (Fin (m+1) → M)) (c : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t)
    (z : Fin (pairDim m + 1) → VFType (M := M)) :
    wmk (vfValues c) t (vfValues z) ∈ discW A ↔
      pX z ∈ Disc c (cval t ht) A ∧ pX' z ∈ Disc c (cval t ht) A ∧ pE z ∈ OOset := by
  have hsort : wmk (vfValues c) t (vfValues z) ∈ sortedUniverse (sortW m) := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [sortW, sortCT, wmk, Fin.append_left, Fin.snoc_last]; exact ht.1
      · simp only [sortW, sortCT, wmk, Fin.append_left, Fin.snoc_castSucc]; exact (c i).property
    · simp only [sortW, wmk, Fin.append_right]; exact (z j).property
  have hdisc : ∀ (y : Fin (m+1) → Fin (pairDim m + 1)),
      (∀ j, ¬ iLe (rvCode (subCode (wmk (vfValues c) t (vfValues z) (wZ (y j)))
        (wmk (vfValues c) t (vfValues z) (wC j)))) (wmk (vfValues c) t (vfValues z) wT)) ↔
      ∀ j, (cval t ht).val < vval (z (y j) - c j) := by
    intro y
    refine forall_congr' fun j => ?_
    simp only [wmk_wZ, wmk_wC, wmk_wT]
    rw [lt_vval_iff_not_iLe t ht]
    exact Iff.of_eq (congrArg (fun u => ¬ iLe u t) (rvCode_subCode (z (y j)) (c j)))
  have hoo : wmk (vfValues c) t (vfValues z) (wZ iE) ∈ ooRaw ↔ pE z ∈ OOset := by
    simp only [wmk_wZ]
    constructor
    · rintro ⟨u, hu, hue⟩
      have : u = pE z := Subtype.ext hue
      rw [← this]; exact hu
    · intro h; exact ⟨_, h, rfl⟩
  simp only [discW, Set.mem_ofPred_eq]
  rw [hdisc iX, hdisc iX', hoo]
  simp only [wmk_wT, wmk_wZ]
  constructor
  · rintro ⟨-, -, h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩
  · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩
    exact ⟨hsort, ht, h1, h2, h3, h4, h5⟩

theorem discW_sorted (A : Set (Fin (m+1) → M)) {w : Fin ((m+1+1) + (pairDim m + 1)) → M}
    (hw : w ∈ discW A) : w ∈ sortedUniverse (sortW m) := hw.1

variable (S : Setting M)

/-- `𝒪` is definable over `S` (raw form). -/
theorem ooRaw_definable : DefinableAtBase S.base .vf (ooRaw (M := M)) :=
  oo_definableAtBase S

/-- **The tuples over polydiscs form a set definable over `S`.** -/
theorem discW_definable (A : Set (Fin (m+1) → M)) (hA : DefinableOverBase S.base (fun _ => .vf) A) :
    DefinableOverBase S.base (sortW m) (discW A) := by
  let s := sortW m
  have hNL := real_definableOverBase S.base _ _ (not_le_pair_definable S.base.real)
  have hNZ : DefinableAtBase S.base .rv {x | NonzeroRV x} :=
    real_definableAtBase S.base .rv _ (nonzero_rv_sorted_definable S.base.real)
  have D0 : DefinableOverBase S.base s (sortedUniverse s) :=
    real_definableOverBase S.base s _ (sortedUniverse_definable S.base.real s)
  have D1 := DefinableOverBase.preimage_real hNZ s (fun _ : Fin 1 => (wT : Fin ((m+1+1) + (pairDim m + 1))))
  have Ddisc : ∀ y : Fin (m+1) → Fin (pairDim m + 1), DefinableOverBase S.base s
      {w | w ∈ sortedUniverse s ∧ ∀ j ∈ (Finset.univ : Finset (Fin (m+1))),
        w ∈ {w | ![rvCode (subCode (w (wZ (y j))) (w (wC j))), w wT] ∈
          {z : Fin 2 → M | (∀ i, iRV (z i)) ∧ ¬ iLe (z 0) (z 1)} ∧ w ∈ sortedUniverse s}} := by
    intro y
    apply DefinableOverBase.finite_iInter
    intro j _
    exact DefinableOverBase.preimage_real_map hNL s
      (fun w => ![rvCode (subCode (w (wZ (y j))) (w (wC j))), w wT])
      (fun k => by
        fin_cases k
        · exact rvSubCode_definable S.base.real _ _
        · exact rawProj S.base.real _)
  have D4 := hA.preimage_real s (fun j => wZ (iX j))
  have D5 := hA.preimage_real s (fun j => wZ (iX' j))
  have D6 := DefinableOverBase.preimage_real (ooRaw_definable S) s
    (fun _ : Fin 1 => (wZ iE : Fin ((m+1+1) + (pairDim m + 1))))
  convert ((((((D0.inter D1).inter (Ddisc iX)).inter (Ddisc iX')).inter D4).inter D5).inter D6) using 1
  ext w
  constructor
  · rintro ⟨hs, h0, h1, h2, h3, h4, h5⟩
    have hrv : iRV (rvCode (subCode (w (wZ (iX 0))) (w (wC 0)))) ∨ True := Or.inr trivial
    have hiRV : ∀ (k : Fin ((m+1+1) + (pairDim m + 1))) (j : Fin (m+1)),
        iVF (w (wZ (iX j))) → iVF (w (wC j)) → iRV (rvCode (subCode (w (wZ (iX j))) (w (wC j)))) := by
      intro _ j h₁ h₂
      have := rvCode_subCode (⟨w (wZ (iX j)), h₁⟩ : VFType (M := M)) ⟨w (wC j), h₂⟩
      rw [this]; exact (CanonicalRV.encodedRv _).property
    have hiRV' : ∀ (j : Fin (m+1)),
        iVF (w (wZ (iX' j))) → iVF (w (wC j)) → iRV (rvCode (subCode (w (wZ (iX' j))) (w (wC j)))) := by
      intro j h₁ h₂
      have := rvCode_subCode (⟨w (wZ (iX' j)), h₁⟩ : VFType (M := M)) ⟨w (wC j), h₂⟩
      rw [this]; exact (CanonicalRV.encodedRv _).property
    have hzv : ∀ k, iVF (w (wZ k)) := fun k => by
      have := hs (wZ k); simp only [sortW, wZ, Fin.append_right] at this; exact this
    have hcv : ∀ j, iVF (w (wC j)) := fun j => by
      have := hs (wC j); simp only [sortW, sortCT, wC, Fin.append_left, Fin.snoc_castSucc] at this
      exact this
    clear hrv
    refine ⟨⟨⟨⟨⟨⟨hs, ⟨h0, hs⟩⟩, hs, fun j _ => ⟨⟨fun k => ?_, ?_⟩, hs⟩⟩, hs, fun j _ => ⟨⟨fun k => ?_, ?_⟩, hs⟩⟩,
      ⟨h3, hs⟩⟩, ⟨h4, hs⟩⟩, ⟨h5, hs⟩⟩
    · fin_cases k
      · exact hiRV wT j (hzv _) (hcv j)
      · exact h0.1
    · exact h1 j
    · fin_cases k
      · exact hiRV' j (hzv _) (hcv j)
      · exact h0.1
    · exact h2 j
  · rintro ⟨⟨⟨⟨⟨⟨hs, ⟨h0, -⟩⟩, -, h1⟩, -, h2⟩, ⟨h3, -⟩⟩, ⟨h4, -⟩⟩, ⟨h5, -⟩⟩
    exact ⟨hs, h0, fun j => (h1 j (Finset.mem_univ _)).1.2, fun j => (h2 j (Finset.mem_univ _)).1.2,
      h3, h4, h5⟩

/-! ### Radii at which all tuples lie in a given set -/

/-- **The pairs `(c, t)` such that every tuple `(x, x', d, e)` over `(c, t)` lies in `E`.** -/
def radSet (A : Set (Fin (m+1) → M)) (E : Set (Fin (pairDim m + 1) → M)) : Set (Fin (m+1+1) → M) :=
  {u | u ∈ sortedUniverse (sortCT m) ∧ NonzeroRV (u (Fin.last (m+1))) ∧
    ∀ z : Fin (pairDim m + 1) → M, wmk (fun i => u (Fin.castSucc i)) (u (Fin.last (m+1))) z ∈ discW A → z ∈ E}

theorem radSet_definable (A : Set (Fin (m+1) → M)) (hA : DefinableOverBase S.base (fun _ => .vf) A)
    (E : Set (Fin (pairDim m + 1) → M)) (hE : DefinableOverBase S.base (fun _ => .vf) E) :
    DefinableOverBase S.base (sortCT m) (radSet A E) := by
  have hW := discW_definable S A hA
  have hEc := hE.compl.preimage_real (sortW m) (fun k => (wZ k : Fin ((m+1+1) + (pairDim m + 1))))
  have hBad := (hW.inter hEc).image_real (Fin.castAdd (pairDim m + 1))
  have hs : sortW m ∘ Fin.castAdd (pairDim m + 1) = sortCT m := by
    funext j; simp only [sortW, Function.comp_apply, Fin.append_left]
  rw [hs] at hBad
  have hNZ : DefinableAtBase S.base .rv {x | NonzeroRV x} :=
    real_definableAtBase S.base .rv _ (nonzero_rv_sorted_definable S.base.real)
  have hNZl := DefinableOverBase.preimage_real hNZ (sortCT m) (fun _ : Fin 1 => Fin.last (m+1))
  have h := hNZl.sdiff hBad
  convert h using 1
  ext u
  have hu : ∀ z, wmk (fun i => u (Fin.castSucc i)) (u (Fin.last (m+1))) z ∘ Fin.castAdd (pairDim m + 1) = u :=
    fun z => by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Function.comp_apply, wmk, Fin.append_left, Fin.snoc_last]
      · simp only [Function.comp_apply, wmk, Fin.append_left, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hs', h0, hall⟩
    refine ⟨⟨h0, hs'⟩, ?_⟩
    rintro ⟨w, ⟨hwW, hwE, -⟩, hwu⟩
    rw [← wmk_eta w] at hwW hwE
    have hc : (fun i => w (wC i)) = fun i => u (Fin.castSucc i) := by
      funext i; rw [← hwu]; rfl
    have ht : w wT = u (Fin.last (m+1)) := by rw [← hwu]; rfl
    rw [hc, ht] at hwW
    apply hwE.2
    have := hall _ hwW
    have he : (wmk (fun i => u (Fin.castSucc i)) (u (Fin.last (m+1))) fun k => w (wZ k)) ∘
        (fun k => (wZ k : Fin ((m+1+1) + (pairDim m + 1)))) = fun k => w (wZ k) := by
      funext k; simp only [Function.comp_apply, wmk_wZ]
    rw [hc, ht, he]
    exact this
  · rintro ⟨⟨h0, hs'⟩, hnot⟩
    refine ⟨hs', h0, fun z hz => ?_⟩
    by_contra hzE
    apply hnot
    refine ⟨_, ⟨hz, ⟨fun k => ?_, ?_⟩, discW_sorted A hz⟩, hu z⟩
    · have := discW_sorted A hz (wZ k)
      rw [wmk_wZ] at this
      simp only [sortW, wZ, Fin.append_right] at this
      simp only [Function.comp_apply, wmk_wZ]
      exact this
    · have he : (wmk (fun i => u (Fin.castSucc i)) (u (Fin.last (m+1))) z) ∘
          (fun k => (wZ k : Fin ((m+1+1) + (pairDim m + 1)))) = z := by
        funext k; simp only [Function.comp_apply, wmk_wZ]
      rw [he]; exact hzE

/-- **Membership in `radSet`**: every tuple over a polydisc of radius `vrv t` lies in `E`. -/
theorem mem_radSet (A : Set (Fin (m+1) → M)) (E : Set (Fin (pairDim m + 1) → M))
    (c : Fin (m+1) → VFType (M := M)) (t : M) (ht : NonzeroRV t) :
    Fin.snoc (vfValues c) t ∈ radSet A E ↔ ∀ z : Fin (pairDim m + 1) → VFType (M := M),
      pX z ∈ Disc c (cval t ht) A → pX' z ∈ Disc c (cval t ht) A → pE z ∈ OOset → vfValues z ∈ E := by
  have hc : (fun i => (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) (Fin.castSucc i)) = vfValues c := by
    funext i; simp only [Fin.snoc_castSucc]
  have ht' : (Fin.snoc (vfValues c) t : Fin (m+1+1) → M) (Fin.last (m+1)) = t := by simp only [Fin.snoc_last]
  simp only [radSet, Set.mem_ofPred_eq, hc, ht']
  constructor
  · rintro ⟨-, -, hall⟩ z h1 h2 h3
    exact hall _ ((mem_discW A c t ht z).mpr ⟨h1, h2, h3⟩)
  · intro h
    refine ⟨fun k => ?_, ht, fun z hz => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [sortCT, Fin.snoc_last]; exact ht.1
      · simp only [sortCT, Fin.snoc_castSucc]; exact (c i).property
    · have hzs := discW_sorted A hz
      let z' : Fin (pairDim m + 1) → VFType (M := M) := fun k => ⟨z k, by
        have := hzs (wZ k); rw [wmk_wZ] at this; simp only [sortW, wZ, Fin.append_right] at this
        exact this⟩
      have hz' : vfValues z' = z := rfl
      rw [← hz'] at hz ⊢
      obtain ⟨h1, h2, h3⟩ := (mem_discW A c t ht z').mp hz
      exact h z' h1 h2 h3

/-- `radSet` is monotone in `E`. -/
theorem radSet_mono (A : Set (Fin (m+1) → M)) {E E' : Set (Fin (pairDim m + 1) → M)} (h : E ⊆ E') :
    radSet A E ⊆ radSet A E' :=
  fun _ hu => ⟨hu.1, hu.2.1, fun z hz => h (hu.2.2 z hz)⟩

end FourierSection3
