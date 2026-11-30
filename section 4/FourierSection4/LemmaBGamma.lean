import FourierSection4.HiddenFamilies
import FourierSection4.UniformRadiusRel

/-!
# Lemma B with `Γ`-parameters

**Representation.** A function `f ∈ fn(VF^{m+1} × Γ^l, KCC)` is represented on `VF^l × VF^{m+1} × VF`: a
parameter `γ ∈ Γ^l` is coded by a tuple `c ∈ VF^l` with `γ = v(c)`, the point `(c, a, d)` is
`gpt c (Fin.snoc a d)`, and `P : S.FRep (l+m+1)` is a representative. Lemma B is proved for
representatives with
* (H1) codes constant on the cosets of `𝔐` in `d` (`CodesMM`);
* (H2) codes depending on `c` only through `rv(c)` (`CodesRV`), as for the pull-back along `v` of a
  representative with genuine `Γ`-coordinates;
* (H3) for every `a`, a lower bound of `v(d)` on the support of the codes, uniform in `c` (`CodesSupp`).
The conclusion is for every `c` (hence for every `γ = v(c)`).

**Theorem** (`lemmaB_gamma`). For `a` generic over `S`, there is `ρ` such that `f(a', c) = f(a'', c)` in
`KCC_{a', a'', c}` for all `a', a'' ∈ 𝔬(a, ρ)` and all `c ∈ VF^l`.

Proof (with generic points):
1. `Φ(a, d) = {(rv(c), u) : u ∈ code(c, a, d)}`, a family with `c` hidden (`HiddenFamilies.lean`). By (H2),
   local constancy of `Φ` at a generic `(a, d)` (Lemma 8.9) is local constancy of the codes uniformly in `c`;
   with a generic translate of `d` in `d + 𝔐` and (H1), at `(a, d)` for every `d` (`gcodes_near_generic`).
2. `Φ'(a) = {(rv(c), rv(d), u) : u ∈ code(c, a, d)}` (with `(c, d)` hidden) is constant near a generic `a`;
   so the bound of (H3) at `a` holds near `a` (`gsupport_near_generic`).
3. The least radius of uniform code constancy along `d ↦ (a, d)` on `𝔠(0, β)` is bounded by Lemma 7.5
   (`uniform_rel`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues rvValues)
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {S : Setting M} {l m : ℕ}

omit [M ⊨ Axioms.ACVF] in
/-- The point `(c, z)` of `VF^{l+m+2}`. -/
abbrev gpt (c : Fin l → VFType (M := M)) (z : Fin (m+1+1) → VFType (M := M)) : Fin (l+m+1+1) → VFType (M := M) :=
  @Fin.append l (m+1+1) _ c z

omit [M ⊨ Axioms.ACVF] in
/-- The point `(c, a)` of `VF^{l+m+1}`. -/
abbrev gx (c : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) : Fin (l+m+1) → VFType (M := M) :=
  @Fin.append l (m+1) _ c a

variable (S) in
/-- (H1) The codes are constant on the cosets of `𝔐` in `d`. -/
def CodesMM (P : S.FRep (l+m+1)) : Prop :=
  ∀ (c : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (d d' : VFType (M := M)), d - d' ∈ MMset →
    CodesEq S P (gpt c (Fin.snoc a d)) (gpt c (Fin.snoc a d'))

variable (S) in
/-- (H2) The codes depend on the `Γ`-coordinates `c` only through `rv(c)`. -/
def CodesRV (P : S.FRep (l+m+1)) : Prop :=
  ∀ (c c' : Fin l → VFType (M := M)) (z : Fin (m+1+1) → VFType (M := M)),
    (∀ i, CanonicalRV.encodedRv (c i) = CanonicalRV.encodedRv (c' i)) →
      CodesEq S P (gpt c z) (gpt c' z)

variable (S) in
/-- (H3) At every `a`, the codes vanish for `v(d) < β(a)`, uniformly in `c`. -/
def CodesSupp (P : S.FRep (l+m+1)) : Prop :=
  ∀ a : Fin (m+1) → VFType (M := M), ∃ β : Values.Gamma (M := M), ∀ (c : Fin l → VFType (M := M)) (d : VFType (M := M)),
    vval d < β.val → ∀ G ∈ P.pos ++ P.neg, code S G.2 (gpt c (Fin.snoc a d)) = ∅

/-! ### Step 1: codes near `(a, d)`, uniformly in `c` -/

/-- The identity placement `(c, z) ↦ (c, z)`. -/
def idPlace (l m : ℕ) : Fin (l+m+1+1) → Fin (l + (m+1+1)) := fun j => j

omit [M ⊨ Axioms.ACVF] in
theorem hidPt_idPlace (c : Fin l → VFType (M := M)) (z : Fin (m+1+1) → VFType (M := M)) :
    hidPt (idPlace l m) c z = gpt c z := rfl

variable (S) in
/-- **Step 1**: for `a` generic and every `d`, the codes at `(c, z)` and `(c, a, d)` agree for `z` near
`(a, d)`, uniformly in `c`. -/
theorem gcodes_near_generic (P : S.FRep (l+m+1)) (h1 : CodesMM S P) (h2 : CodesRV S P)
    (a : Fin (m+1) → VFType (M := M)) (ha : AlgebraicIndependent (vfParameterField S.base.real) a)
    (d : VFType (M := M)) :
    ∃ γ : Values.Gamma (M := M), ∀ z ∈ vBall (Fin.snoc a d : Fin (m+1+1) → VFType (M := M)) γ,
      ∀ c : Fin l → VFType (M := M), CodesEq S P (gpt c z) (gpt c (Fin.snoc a d)) := by
  obtain ⟨d', hdd', hy⟩ := exists_generic_shift (S := S) a ha d
  let y' : Fin (m+1+1) → VFType (M := M) := Fin.snoc a d'
  obtain ⟨γ, hγ⟩ := exists_radius_list (fun (F : S.AnyRep (l+m+1)) γ =>
      ∀ x' ∈ vBall y' γ, SpecialTransformations.Section8.rvFibre (hidGraph S F.2 (idPlace l m)) x' =
        SpecialTransformations.Section8.rvFibre (hidGraph S F.2 (idPlace l m)) y')
    (fun F γ γ' hle h x' hx' => h x' (vBall_anti hle hx')) (P.pos ++ P.neg)
    (fun F _ => hidFibre_const_near_generic S F.2 (idPlace l m) y' hy)
  refine ⟨γ, fun z hz c F hF => ?_⟩
  let z' : Fin (m+1+1) → VFType (M := M) := Fin.snoc (Fin.init z) (z (Fin.last _) + (d' - d))
  have hz' : z' ∈ vBall y' γ := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have := hz (Fin.last _)
      simp only [z', y', Fin.snoc_last] at this ⊢
      have he : z (Fin.last (m+1)) + (d' - d) - d' = z (Fin.last (m+1)) - d := by ring
      rw [he]; exact this
    · have := hz j.castSucc
      simp only [z', y', Fin.snoc_castSucc, Fin.init] at this ⊢
      exact this
  have e1 : code S F.2 (gpt c z) = code S F.2 (gpt c z') := by
    have hm : z (Fin.last _) - (z (Fin.last _) + (d' - d)) ∈ MMset := by
      have he : z (Fin.last (m+1)) - (z (Fin.last (m+1)) + (d' - d)) = -(d' - d) := by ring
      rw [he]; exact neg_mem_MMset hdd'
    have := h1 c (Fin.init z) _ _ hm F hF
    rwa [Fin.snoc_init_self] at this
  have hfib := hγ F hF z' hz'
  have e2 : code S F.2 (gpt c z') = code S F.2 (gpt c y') := by
    ext u
    constructor
    · intro hu
      obtain ⟨c', hc', hu'⟩ := hid_code_transfer F.2 (idPlace l m) hfib c u hu
      rw [hidPt_idPlace] at hu'
      rwa [h2 c' c y' hc' F hF] at hu'
    · intro hu
      obtain ⟨c', hc', hu'⟩ := hid_code_transfer F.2 (idPlace l m) hfib.symm c u hu
      rw [hidPt_idPlace] at hu'
      rwa [h2 c' c z' hc' F hF] at hu'
  have e3 : code S F.2 (gpt c y') = code S F.2 (gpt c (Fin.snoc a d)) := h1 c a d' d hdd' F hF
  exact e1.trans (e2.trans e3)

/-! ### Step 2: the support bound near `a` -/

/-- The placement `((c, d), a) ↦ (c, a, d)`. -/
def cdPlace (l m : ℕ) : Fin (l+m+1+1) → Fin ((l+1) + (m+1)) :=
  Fin.lastCases (Fin.castAdd (m+1) (Fin.last l))
    (fun j => Fin.addCases (m := l) (n := m+1) (fun i => Fin.castAdd (m+1) i.castSucc) (fun i => Fin.natAdd (l+1) i) j)

omit [M ⊨ Axioms.ACVF] in
theorem hidPt_cdPlace (c : Fin l → VFType (M := M)) (d : VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) :
    hidPt (cdPlace l m) (Fin.snoc c d) a = gpt c (Fin.snoc a d) := by
  unfold gpt
  funext j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp only [hidPt, cdPlace, Fin.lastCases_last, Fin.append_left, Fin.snoc_last]
    rw [show (Fin.last (l+m+1) : Fin (l + (m+1+1))) = Fin.natAdd l (Fin.last (m+1)) from Fin.ext (by simp; omega),
      Fin.append_right, Fin.snoc_last]
  · refine Fin.addCases (m := l) (n := m+1) (fun i => ?_) (fun i => ?_) j'
    · simp only [hidPt, cdPlace, Fin.lastCases_castSucc, Fin.addCases_left, Fin.append_left, Fin.snoc_castSucc]
      rw [show ((Fin.castAdd (m+1) i).castSucc : Fin (l + (m+1+1))) = Fin.castAdd (m+1+1) i from Fin.ext rfl,
        Fin.append_left]
    · simp only [hidPt, cdPlace, Fin.lastCases_castSucc, Fin.addCases_right, Fin.append_right]
      rw [show ((Fin.natAdd l i).castSucc : Fin (l + (m+1+1))) = Fin.natAdd l i.castSucc from Fin.ext rfl,
        Fin.append_right, Fin.snoc_castSucc]

variable (S) in
/-- **Step 2**: for `a` generic, the support bound of (H3) at `a` holds on a polydisc around `a`. -/
theorem gsupport_near_generic (P : S.FRep (l+m+1)) (h3 : CodesSupp S P)
    (a : Fin (m+1) → VFType (M := M)) (ha : AlgebraicIndependent (vfParameterField S.base.real) a) :
    ∃ (β ρ : Values.Gamma (M := M)), ∀ a' ∈ vBall a ρ, ∀ (c : Fin l → VFType (M := M)) (d : VFType (M := M)),
      vval d < β.val → ∀ G ∈ P.pos ++ P.neg, code S G.2 (gpt c (Fin.snoc a' d)) = ∅ := by
  obtain ⟨β, hβ⟩ := h3 a
  obtain ⟨ρ, hρ⟩ := exists_radius_list (fun (F : S.AnyRep (l+m+1)) γ =>
      ∀ x' ∈ vBall a γ, SpecialTransformations.Section8.rvFibre (hidGraph S F.2 (cdPlace l m)) x' =
        SpecialTransformations.Section8.rvFibre (hidGraph S F.2 (cdPlace l m)) a)
    (fun F γ γ' hle h x' hx' => h x' (vBall_anti hle hx')) (P.pos ++ P.neg)
    (fun F _ => hidFibre_const_near_generic S F.2 (cdPlace l m) a ha)
  refine ⟨β, ρ, fun a' ha' c d hd G hG => ?_⟩
  by_contra hne
  obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
  rw [← hidPt_cdPlace] at hu
  obtain ⟨y, hy, hu'⟩ := hid_code_transfer G.2 (cdPlace l m) (hρ G hG a' ha') _ u hu
  rw [← Fin.snoc_init_self y, hidPt_cdPlace] at hu'
  have hv : vval (y (Fin.last l)) = vval d := by
    have := hy (Fin.last l)
    rw [Fin.snoc_last] at this
    show Values.vrv (CanonicalRV.encodedRv _) = Values.vrv (CanonicalRV.encodedRv _)
    rw [this]
  have := hβ (Fin.init y) (y (Fin.last l)) (by rw [hv]; exact hd) G hG
  rw [this] at hu'
  exact hu'

/-! ### Step 3: the relation "equal codes for every `c`" -/

/-- The coordinates of `((c, x), (c, x'))` inside `((x, x', d, e), c)`. -/
def gPairIdx (l m : ℕ) : Fin ((l+m+1+1) + (l+m+1+1)) → Fin ((pairDim (m+1) + 1) + l) :=
  Fin.append (fun j => Fin.addCases (m := l) (n := m+1+1) (fun i => Fin.natAdd _ i) (fun i => Fin.castAdd l (iX i)) j)
    (fun j => Fin.addCases (m := l) (n := m+1+1) (fun i => Fin.natAdd _ i) (fun i => Fin.castAdd l (iX' i)) j)

variable (S) in
/-- The tuples `((x, x', d, e), c)` with equal codes at `(c, x)` and `(c, x')`. -/
def gPhi (P : S.FRep (l+m+1)) : Set (Fin ((pairDim (m+1) + 1) + l) → M) :=
  {w | w ∘ gPairIdx l m ∈ codesEqSet S (P.pos ++ P.neg) ∧
    w ∈ sortedUniverse (Fin.append (fun _ : Fin (pairDim (m+1) + 1) => SortTag.vf) (fun _ : Fin l => SortTag.vf))}

variable (S) in
/-- The pair tuples `(x, x', d, e)` with equal codes at `(c, x)`, `(c, x')` for every `c`. -/
def gPairs (P : S.FRep (l+m+1)) : Set (Fin (pairDim (m+1) + 1) → M) :=
  {z | z ∈ sortedUniverse (fun _ => SortTag.vf) ∧ ∀ y, y ∈ sortedUniverse (fun _ : Fin l => SortTag.vf) →
    Fin.append z y ∈ gPhi S P}

theorem gPairs_definable (P : S.FRep (l+m+1)) : DefinableOverBase S.base (fun _ => .vf) (gPairs S P) :=
  forall_block ((codesEqSet_definable _).preimage_real _ (gPairIdx l m))

omit [M ⊨ Axioms.ACVF] in
theorem comp_gPairIdx (z : Fin (pairDim (m+1) + 1) → VFType (M := M)) (c : Fin l → VFType (M := M)) :
    Fin.append (vfValues z) (vfValues c) ∘ gPairIdx l m =
      Fin.append (vfValues (gpt c (pX z))) (vfValues (gpt c (pX' z))) := by
  funext j
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · simp only [Function.comp_apply, gPairIdx, Fin.append_left]
    refine Fin.addCases (m := l) (n := m+1+1) (fun i => ?_) (fun i => ?_) j₁
    · simp [Fin.addCases_left, Fin.append_right, Fin.append_left, vfValues]
    · simp [Fin.addCases_right, Fin.append_left, Fin.append_right, vfValues, pX]
  · simp only [Function.comp_apply, gPairIdx, Fin.append_right]
    refine Fin.addCases (m := l) (n := m+1+1) (fun i => ?_) (fun i => ?_) j₂
    · simp [Fin.addCases_left, Fin.append_right, Fin.append_left, vfValues]
    · simp [Fin.addCases_right, Fin.append_left, Fin.append_right, vfValues, pX']

theorem mem_gPairs (P : S.FRep (l+m+1)) (z : Fin (pairDim (m+1) + 1) → VFType (M := M)) :
    vfValues z ∈ gPairs S P ↔ ∀ c : Fin l → VFType (M := M),
      CodesEq S P (gpt c (pX z)) (gpt c (pX' z)) := by
  constructor
  · rintro ⟨-, h⟩ c
    have := (h (vfValues c) (fun i => (c i).property)).1
    rw [comp_gPairIdx, mem_codesEqSet] at this
    exact this
  · intro h
    refine ⟨fun k => (z k).property, fun y hy => ?_⟩
    let c : Fin l → VFType (M := M) := fun i => ⟨y i, hy i⟩
    have hyc : y = vfValues c := rfl
    rw [hyc]
    refine ⟨?_, fun k => ?_⟩
    · rw [comp_gPairIdx, mem_codesEqSet]; exact h c
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [Fin.append_left]; exact (z i).property
      · simp only [Fin.append_right]; exact (c i).property

variable (S) in
/-- The relation "equal codes at `(c, x)` and `(c, x')` for every `c`", with definable pair tuples. -/
def gRel (P : S.FRep (l+m+1)) : PairRel S (m+1) where
  rel x x' := ∀ c : Fin l → VFType (M := M), CodesEq S P (gpt c x) (gpt c x')
  E := gPairs S P
  definable := gPairs_definable P
  mem := mem_gPairs P

/-! ### The theorem -/

omit [M ⊨ Axioms.ACVF] in
theorem snoc_append_eq (c : Fin l → VFType (M := M)) (a : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)) :
    (Fin.snoc (gx c a) d : Fin (l+m+1+1) → VFType (M := M)) = gpt c (Fin.snoc a d) := by
  unfold gpt gx
  funext j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [Fin.snoc_last,
      show (Fin.last (l+m+1) : Fin (l + (m+1+1))) = Fin.natAdd l (Fin.last (m+1)) from Fin.ext (by simp; omega),
      Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (m := l) (n := m+1) (fun i => ?_) (fun i => ?_) j'
    · rw [Fin.append_left,
        show ((Fin.castAdd (m+1) i).castSucc : Fin (l + (m+1+1))) = Fin.castAdd (m+1+1) i from Fin.ext rfl,
        Fin.append_left]
    · rw [Fin.append_right,
        show ((Fin.natAdd l i).castSucc : Fin (l + (m+1+1))) = Fin.natAdd l i.castSucc from Fin.ext rfl,
        Fin.append_right, Fin.snoc_castSucc]

/-- **Lemma B with `Γ`-parameters** (for representatives with (H1)–(H3)): at every `a` generic over `S`
there is `ρ` such that, for every `c ∈ VF^l` (every `γ = v(c) ∈ Γ^l`), the function `a' ↦ f(a', c)` is
constant on `𝔬(a, ρ)`: `f(a', c) = f(a'', c)` in `KCC_{a', a'', c}`. -/
theorem lemmaB_gamma (P : S.FRep (l+m+1)) (h1 : CodesMM S P) (h2 : CodesRV S P) (h3 : CodesSupp S P)
    (a : Fin (m+1) → VFType (M := M)) (ha : AlgebraicIndependent (vfParameterField S.base.real) a) :
    ∃ ρ : Values.Gamma (M := M), ∀ c : Fin l → VFType (M := M),
      PairConst S (⟦P⟧ : S.Fn (l+m+1)) {x | ∃ a' ∈ Disc a ρ (vfUniv m), x = gx c a'} := by
  obtain ⟨β, ρ₁, hsupp⟩ := gsupport_near_generic S P h3 a ha
  obtain ⟨s, hs, hsβ⟩ := exists_cval β
  have hne : ∀ d : Fin 1 → VFType (M := M), ∃ γ, ConstRR (gRel S P) (fibrePt a d) γ := by
    intro d
    obtain ⟨γ, hγ⟩ := gcodes_near_generic S P h1 h2 a ha (d 0)
    refine ⟨max γ 1, fun x hx x' hx' c => ?_, le_max_right _ _⟩
    have hb : ∀ y ∈ Disc (fibrePt a d) (max γ 1) (vfUniv (m+1)), y ∈ vBall (fibrePt a d) γ :=
      fun y hy i => lt_of_le_of_lt (show γ.val ≤ (max γ 1).val from le_max_left _ _) (hy.1 i)
    exact (hγ x (hb x hx) c).trans (hγ x' (hb x' hx') c).symm
  obtain ⟨β₂, hβ₂⟩ := uniform_rel (gRel S P) a s hs hne
  refine ⟨max β₂ ρ₁, fun c => pairConst_of_codesEq S P _ ?_⟩
  rintro x ⟨a₁, ha₁, rfl⟩ x' ⟨a₂, ha₂, rfl⟩ d
  rw [snoc_append_eq, snoc_append_eq]
  by_cases hd : (cval s hs).val ≤ vval d
  · exact hβ₂ a₁ (Disc.anti (le_max_left _ _) ha₁) a₂ (Disc.anti (le_max_left _ _) ha₂) d hd c
  · have hd' : vval d < β.val := by rw [← hsβ]; exact lt_of_not_ge hd
    have hb : ∀ y ∈ Disc a (max β₂ ρ₁) (vfUniv m), y ∈ vBall a ρ₁ :=
      fun y hy i => lt_of_le_of_lt (show ρ₁.val ≤ (max β₂ ρ₁).val from le_max_right _ _) (hy.1 i)
    intro G hG
    rw [hsupp a₁ (hb a₁ ha₁) c d hd' G hG, hsupp a₂ (hb a₂ ha₂) c d hd' G hG]

/-- **Lemma B with `Γ`-parameters on an open set**: if `A` is open, at every generic `a ∈ A` there is a
polydisc `𝔬(a, ρ) ⊆ A` on which `f(-, c)` is constant for every `c`. -/
theorem lemmaB_gamma_open (P : S.FRep (l+m+1)) (h1 : CodesMM S P) (h2 : CodesRV S P) (h3 : CodesSupp S P)
    (A : Set (Fin (m+1) → VFType (M := M))) (hA : ∀ a ∈ A, ∃ ρ : Values.Gamma (M := M), Disc a ρ (vfUniv m) ⊆ A)
    (a : Fin (m+1) → VFType (M := M)) (haA : a ∈ A) (ha : AlgebraicIndependent (vfParameterField S.base.real) a) :
    ∃ ρ : Values.Gamma (M := M), Disc a ρ (vfUniv m) ⊆ A ∧ ∀ c : Fin l → VFType (M := M),
      PairConst S (⟦P⟧ : S.Fn (l+m+1)) {x | ∃ a' ∈ Disc a ρ (vfUniv m), x = gx c a'} := by
  obtain ⟨ρ₀, hρ₀⟩ := hA a haA
  obtain ⟨ρ₁, h⟩ := lemmaB_gamma P h1 h2 h3 a ha
  refine ⟨max ρ₀ ρ₁, (Disc.anti (le_max_left _ _)).trans hρ₀, fun c => (h c).mono ?_⟩
  rintro x ⟨a', ha', rfl⟩
  exact ⟨a', Disc.anti (le_max_right _ _) ha', rfl⟩

end FourierSection4
