import FourierSection3.RecenterGen
import FourierSection3.BallProduct

/-!
# Lemma 3.3 for `fn(VF^×)^{1+𝔐}`

The cosets of `1 + 𝔐` in `VF^×` are the classes of `x ~ r ⟺ x r⁻¹ ∈ 1 + 𝔐` (`RVEq`), the fibres
of `rv`; the class of `r ≠ 0` is the open disc `{x : v(x - r) > v(r)}` (`rvEq_iff_val`). The class
relation is definable over `S` (`rvRel_definable`). For a representative `P` of `f`, only finitely
many classes carry two different fibre codes (`badBodies_finite`, by special-transformations
`BallFibreConstancy.finite_exceptions`, the fibres of `x ↦ class of x` being discs and `{0}`); they
form a family of balls definable over `S` (`excBallsRV_definable`, through the class codes of
`BallClassCodes`). Special-transformations Lemma 3.13 gives centres definable over `S`
(`rvCenterRel`), and recentering along them (`RecenterGen`) gives a representative whose fibres
over two points of the same coset of `1 + 𝔐` coincide (**`lemma_3_3_rv`**). Its value at `x` is
`f(c)` with `c ∈ x (1 + 𝔐)` definable over `S⟨x⟩`, which is `f(x)` by the multiplicative
invariance of `f` (`MulInv`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.BallImaginaries SpecialTransformations.Section3.CosetBallFamilies
open SpecialTransformations.Section3.BallClassCodes
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput gammaPointCode gammaPointSort)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "Γ∞" => Values.GammaTop (M := M)

/-! ### The group `1 + 𝔐` -/

/-- `1 + 𝔐`. -/
def U1 : Set (VFType (M := M)) := {e | e - 1 ∈ MMset}

theorem vval_of_mem_U1 {e : VFType (M := M)} (he : e ∈ U1) : vval e = 1 := by
  have hm : (1 : Γ∞) < vval (e - 1) := (mem_MMset_iff _).mp he
  apply le_antisymm
  · by_contra h
    push Not at h
    have h2 := lt_vval_sub h hm
    rw [sub_sub_cancel, vval_one] at h2
    exact lt_irrefl _ h2
  · have h2 := le_vval_add (le_of_lt hm) (le_of_eq (vval_one (M := M)).symm)
    rwa [sub_add_cancel] at h2

theorem ne_zero_of_mem_U1 {e : VFType (M := M)} (he : e ∈ U1) : e ≠ 0 := fun h => by
  have h2 := vval_of_mem_U1 he
  rw [h, vval_zero] at h2
  exact zero_ne_one h2

theorem one_mem_U1 : (1 : VFType (M := M)) ∈ U1 := by
  show (1 : VFType (M := M)) - 1 ∈ MMset
  rw [sub_self, mem_MMset_iff]
  exact one_lt_vval_zero

theorem mul_mem_U1 {e f : VFType (M := M)} (he : e ∈ U1) (hf : f ∈ U1) : e * f ∈ U1 := by
  show e * f - 1 ∈ MMset
  have h : e * f - 1 = (e - 1) * f + (f - 1) := by ring
  rw [h]
  refine MMset_add ?_ hf
  rw [mem_MMset_iff, vval_mul, vval_of_mem_U1 hf, mul_one]
  exact (mem_MMset_iff _).mp he

theorem inv_mem_U1 {e : VFType (M := M)} (he : e ∈ U1) : e⁻¹ ∈ U1 := by
  show e⁻¹ - 1 ∈ MMset
  have h0 := ne_zero_of_mem_U1 he
  have h : e⁻¹ - 1 = -((e - 1) * e⁻¹) := by rw [sub_mul, mul_inv_cancel₀ h0, one_mul, neg_sub]
  rw [h, mem_MMset_iff, vval_neg, vval_mul, vval_inv, vval_of_mem_U1 he, inv_one, mul_one]
  exact (mem_MMset_iff _).mp he

/-! ### The cosets of `1 + 𝔐` -/

/-- **`x` and `r` lie in the same coset of `1 + 𝔐`.** -/
def RVEq (x r : VFType (M := M)) : Prop := x * r⁻¹ ∈ U1

theorem RVEq.ne_zero_right {x r : VFType (M := M)} (h : RVEq x r) : r ≠ 0 := fun hr => by
  rw [RVEq, hr, inv_zero, mul_zero] at h
  exact ne_zero_of_mem_U1 h rfl

theorem RVEq.ne_zero_left {x r : VFType (M := M)} (h : RVEq x r) : x ≠ 0 := fun hx => by
  rw [RVEq, hx, zero_mul] at h
  exact ne_zero_of_mem_U1 h rfl

theorem RVEq.symm {x r : VFType (M := M)} (h : RVEq x r) : RVEq r x := by
  have e : r * x⁻¹ = (x * r⁻¹)⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
  rw [RVEq, e]
  exact inv_mem_U1 h

theorem RVEq.trans {x r s : VFType (M := M)} (h : RVEq x r) (h' : RVEq r s) : RVEq x s := by
  have hr := h.ne_zero_right
  have e : x * s⁻¹ = (x * r⁻¹) * (r * s⁻¹) := by
    rw [mul_assoc, ← mul_assoc r⁻¹, inv_mul_cancel₀ hr, one_mul]
  rw [RVEq, e]
  exact mul_mem_U1 h h'

theorem RVEq.refl {x : VFType (M := M)} (hx : x ≠ 0) : RVEq x x := by
  rw [RVEq, mul_inv_cancel₀ hx]
  exact one_mem_U1

/-- **The class of `r ≠ 0` is the open disc `{x : v(x - r) > v(r)}`.** -/
theorem rvEq_iff_val {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation (VFType (M := M)) Γ)
    (hv : ∀ x y : VFType (M := M), VFValued.predV x y ↔ v x ≤ v y) (x r : VFType (M := M)) (hr : r ≠ 0) :
    RVEq x r ↔ v (x - r) < v r := by
  have h1 : v (x - r) < v r ↔ vval r < vval (x - r) :=
    not_le.symm.trans ((not_congr ((hv r (x - r)).symm.trans (Values.vf_pred_iff_gamma_le r (x - r)))).trans not_le)
  rw [h1]
  have hrv := vval_ne_zero hr
  have e : x * r⁻¹ - 1 = (x - r) * r⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hr]
  show x * r⁻¹ - 1 ∈ MMset ↔ _
  rw [mem_MMset_iff, e, vval_mul, vval_inv]
  constructor
  · intro h
    have h2 := mul_lt_mul_of_ne_zero h hrv
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ hrv, mul_one] at h2
  · intro h
    have h2 := mul_lt_mul_of_ne_zero h (inv_ne_zero hrv)
    rwa [mul_inv_cancel₀ hrv] at h2

/-- The class of `r`, as a set of codes. -/
def rvBody (r : VFType (M := M)) : Set M := Subtype.val '' {x : VFType (M := M) | RVEq x r}

theorem mem_rvBody {r x : VFType (M := M)} : x.val ∈ rvBody r ↔ RVEq x r :=
  ⟨fun ⟨y, hy, he⟩ => (Subtype.ext he : y = x) ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem rvBody_eq {x r : VFType (M := M)} (h : RVEq x r) : rvBody x = rvBody r := by
  ext a
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy.trans h, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy.trans h.symm, rfl⟩

/-- The class relation `{(x, r) : x ~ r}`. -/
def rvRel : Set (Fin 2 → M) := {w | ∃ x r : VFType (M := M), x.val = w 0 ∧ r.val = w 1 ∧ RVEq x r}

theorem classBody_rvRel (r : VFType (M := M)) : classBody rvRel r.val = rvBody r := by
  ext a
  constructor
  · rintro ⟨x, r', hx, hr', h⟩
    have e : r' = r := Subtype.ext hr'
    subst e
    exact ⟨x, h, hx⟩
  · rintro ⟨x, h, rfl⟩
    exact ⟨x, r, rfl, rfl, h⟩

variable (S : Setting M)

/-- `(x, r) ↦ x r⁻¹ - 1`. -/
def quotPM : S.VFPointMap 1 0 :=
  S.ratVFPointMap (fun _ => MvPolynomial.map (Int.castRingHom (VFType (M := M)))
      (MvPolynomial.X (Fin.castAdd _ 0) * MvPolynomial.X (Fin.natAdd _ 1) - 1 : MvPolynomial (Fin ((1+1)+(1+1))) ℤ))
    (fun _ d => by rw [MvPolynomial.coeff_map]; exact S.intCast_mem_base _)

variable {S}

theorem quotPM_apply (z : Fin (1+1) → VFType (M := M)) : (quotPM S).toFun z 0 = z 0 * (z 1)⁻¹ - 1 := by
  simp only [quotPM, ratVFPointMap_apply, MvPolynomial.eval_map, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_one, Fin.append_left, Fin.append_right]

variable (S) in
/-- **The class relation is definable over `S`.** -/
theorem rvRel_definable : DefinableOverBase S.base (fun _ => .vf) (rvRel (M := M)) := by
  have hP : GammaSetDefinable S.base {p : Point (M := M) (1+1) 0 | (quotPM S).toFun p.1 0 ∈ MMset} := by
    have h := (gammaLogicInput S.base).preimage_real ((quotPM S).map 0) (mmVF S).gamma
    convert h using 1
    ext q
    constructor
    · intro hq
      refine ⟨⟨q, Set.mem_univ _⟩, rfl, ?_⟩
      rw [(quotPM S).map_val]
      exact (mem_mmVF S _).mpr hq
    · rintro ⟨p, rfl, hp⟩
      rw [(quotPM S).map_val] at hp
      exact (mem_mmVF S _).mp hp
  have h2 := hP.preimage_real (fun _ : Fin 2 => SortTag.vf) (fun i : Fin ((1+1)+0) => (i : Fin 2))
  convert h2 using 1
  ext w
  constructor
  · rintro ⟨x, r, hx, hr, h⟩
    refine ⟨⟨(![x, r], Fin.elim0), ?_, ?_⟩, ?_⟩
    · show (quotPM S).toFun ![x, r] 0 ∈ MMset
      rw [quotPM_apply]
      exact h
    · funext i
      fin_cases i
      · exact hx
      · exact hr
    · intro i
      fin_cases i
      · change iVF (w 0); rw [← hx]; exact x.property
      · change iVF (w 1); rw [← hr]; exact r.property
  · rintro ⟨⟨p, hp, hpw⟩, -⟩
    refine ⟨p.1 0, p.1 1, congrFun hpw 0, congrFun hpw 1, ?_⟩
    have h3 : (quotPM S).toFun p.1 0 ∈ MMset := hp
    rw [quotPM_apply] at h3
    exact h3

/-! ### Exceptional classes -/

variable (S)
variable {m : ℕ}

/-- The representatives of the classes on which `f` is not constant. -/
def badRV (f : VFType (M := M) → Set (Fin m → M)) : Set (VFType (M := M)) :=
  {r | ∃ x y : VFType (M := M), RVEq x r ∧ RVEq y r ∧ f x ≠ f y}

/-- **The exceptional classes**, as balls. -/
def excBallsRV (f : VFType (M := M) → Set (Fin m → M)) : Set (Ball M) :=
  underlying ⁻¹' (rvBody '' badRV f)

/-- **Only finitely many classes are exceptional.** -/
theorem badBodies_finite (f : VFType (M := M) → Set (Fin m → M)) (hf : ∀ x ys, ys ∈ f x → ∀ i, iRV (ys i))
    (hg : DefinableOverBase S.base MixedPolynomialSyntax.contextSort (BallFibreConstancy.graph f)) :
    (rvBody '' badRV f).Finite := by
  obtain ⟨Γ, hΓ, v, hv⟩ := VFValued.exists_valuation_predV (M := M)
  let _ := hΓ
  obtain ⟨l, u, hGd⟩ := hg.specialize
  let cls : VFType (M := M) → Set M := fun x => if x = 0 then {(0 : VFType (M := M)).val} else rvBody x
  have cls_ne : ∀ x : VFType (M := M), x ≠ 0 → cls x = rvBody x := fun x hx => if_neg hx
  have cls_zero : cls 0 = {(0 : VFType (M := M)).val} := if_pos rfl
  have cls_eq_zero : ∀ x : VFType (M := M), cls x = cls 0 ↔ x = 0 := fun x => by
    constructor
    · intro h
      by_contra hx
      rw [cls_ne x hx, cls_zero] at h
      have hm : x.val ∈ rvBody x := mem_rvBody.mpr (RVEq.refl hx)
      rw [h] at hm
      exact hx (Subtype.ext hm)
    · intro h; rw [h]
  have cls_eq : ∀ x x0 : VFType (M := M), x0 ≠ 0 → (cls x = cls x0 ↔ RVEq x x0) := fun x x0 h0 => by
    constructor
    · intro h
      have hm : x0.val ∈ cls x0 := by rw [cls_ne x0 h0]; exact mem_rvBody.mpr (RVEq.refl h0)
      rw [← h] at hm
      by_cases hx : x = 0
      · rw [hx, cls_zero] at hm
        exact absurd (Subtype.ext hm) h0
      · rw [cls_ne x hx] at hm
        exact (mem_rvBody.mp hm).symm
    · intro h
      rw [cls_ne x h.ne_zero_left, cls_ne x0 h0, rvBody_eq h]
  let Q := {s : Set M // ∃ x, cls x = s}
  let q : VFType (M := M) → Q := fun x => ⟨cls x, x, rfl⟩
  have hfin := BallFibreConstancy.finite_exceptions (S.base.real ∪ Set.range (rawTuple u)) f hf hGd q v hv (by
    rintro ⟨s, x0, rfl⟩
    by_cases h0 : x0 = 0
    · subst h0
      refine ⟨0, Or.inr ⟨((0 : OrderDual Γ) : Balls.Radius Γ), ?_⟩⟩
      rw [Balls.closedDisc_infinity]
      ext x
      show q x = q 0 ↔ x ∈ ({0} : Set (VFType (M := M)))
      rw [Set.mem_singleton_iff, ← cls_eq_zero x]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · refine ⟨x0, Or.inl ⟨Balls.openRadius (v x0) ((map_ne_zero v).mpr h0), ?_⟩⟩
      rw [Balls.openDisc_openRadius]
      ext x
      show q x = q x0 ↔ v (x - x0) < v x0
      rw [← rvEq_iff_val v hv x x0 h0, ← cls_eq x x0 h0]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
  apply (hfin.image Subtype.val).subset
  rintro _ ⟨r, ⟨x, y, hx, hy, hne⟩, rfl⟩
  have hr : r ≠ 0 := hx.ne_zero_right
  refine ⟨q r, ⟨x, y, Subtype.ext ((cls_eq x r hr).mpr hx), Subtype.ext ((cls_eq y r hr).mpr hy), hne⟩, ?_⟩
  exact cls_ne r hr

theorem excBallsRV_finite (f : VFType (M := M) → Set (Fin m → M)) (hf : ∀ x ys, ys ∈ f x → ∀ i, iRV (ys i))
    (hg : DefinableOverBase S.base MixedPolynomialSyntax.contextSort (BallFibreConstancy.graph f)) :
    (excBallsRV f).Finite :=
  (badBodies_finite S f hf hg).preimage underlying_injective.injOn

theorem exceptional_rv_iff (f : VFType (M := M) → Set (Fin m → M)) {n : ℕ} (D : (Fin n → M) → Set M)
    (q : Fin n → M) :
    (∃ r ∈ badRV f, rvBody r = D q) ↔
      (∃ r : VFType (M := M), D q = classBody rvRel r.val) ∧ q ∈ variationCodes D f := by
  constructor
  · rintro ⟨r, ⟨x, y, hx, hy, hne⟩, he⟩
    refine ⟨⟨r, by rw [classBody_rvRel, he]⟩, x, y, ?_, ?_, hne⟩
    · rw [← he]; exact mem_rvBody.mpr hx
    · rw [← he]; exact mem_rvBody.mpr hy
  · rintro ⟨⟨r, hr⟩, x, y, hxD, hyD, hne⟩
    rw [classBody_rvRel] at hr
    rw [hr] at hxD hyD
    exact ⟨r, ⟨x, y, mem_rvBody.mp hxD, mem_rvBody.mp hyD, hne⟩, hr.symm⟩

/-- **The exceptional classes form a family of balls definable over `S`.** -/
theorem excBallsRV_definable (f : VFType (M := M) → Set (Fin m → M)) (hf : ∀ x ys, ys ∈ f x → ∀ i, iRV (ys i))
    (hg : DefinableOverBase S.base MixedPolynomialSyntax.contextSort (BallFibreConstancy.graph f)) :
    FamilyDefinableBase S.base (excBallsRV f) := by
  have hE := rvRel_definable S
  have hC := closed_membership_definable_base S.base
  have hO := real_definableOverBase S.base _ _ (OpenBallCodes.membership_definable S.base.real)
  constructor
  · have h := (classCodes_definable_base S.base ClosedBallCodes.rawBall rvRel hC hE).inter
      (variationCodes_definable_base S.base ClosedBallCodes.rawBall hC f hf hg)
    convert h using 1
    ext q
    constructor
    · rintro ⟨hq, r, hr, he⟩
      have hh : ∃ r ∈ badRV f, rvBody r = ClosedBallCodes.rawBall q := ⟨r, hr, he⟩
      obtain ⟨⟨r', hr'⟩, hv⟩ := (exceptional_rv_iff f ClosedBallCodes.rawBall q).mp hh
      exact ⟨⟨hq, r'.val, r'.property, hr'⟩, hv⟩
    · rintro ⟨⟨hq, r, hr, he⟩, hv⟩
      have hh := (exceptional_rv_iff f ClosedBallCodes.rawBall q).mpr ⟨⟨⟨r, hr⟩, he⟩, hv⟩
      exact ⟨hq, hh⟩
  · have h := (classCodes_definable_base S.base OpenBallCodes.rawBall rvRel hO hE).inter
      (variationCodes_definable_base S.base OpenBallCodes.rawBall hO f hf hg)
    convert h using 1
    ext q
    constructor
    · rintro ⟨hq, r, hr, he⟩
      have hh : ∃ r ∈ badRV f, rvBody r = OpenBallCodes.rawBall q := ⟨r, hr, he⟩
      obtain ⟨⟨r', hr'⟩, hv⟩ := (exceptional_rv_iff f OpenBallCodes.rawBall q).mp hh
      exact ⟨⟨hq.1, r'.val, r'.property, hr'⟩, hv⟩
    · rintro ⟨⟨hq, r, hr, he⟩, hv⟩
      have hh := (exceptional_rv_iff f OpenBallCodes.rawBall q).mpr ⟨⟨⟨r, hr⟩, he⟩, hv⟩
      obtain ⟨x, -, hxD, -, -⟩ := hv
      exact ⟨hxD.1, hh⟩

/-- **The class of `x ≠ 0` is a ball.** -/
theorem rv_class_coded (x : VFType (M := M)) (hx : x ≠ 0) : ∃ D : Ball M, underlying D = rvBody x := by
  obtain ⟨Γ, hΓ, v, hv⟩ := VFValued.exists_valuation_predV (M := M)
  let _ := hΓ
  obtain ⟨D, hD⟩ := open_disc_coded v hv x x hx
  refine ⟨D, ?_⟩
  ext a
  constructor
  · intro ha
    let y : VFType (M := M) := ⟨a, underlying_subset_vf D ha⟩
    have hy : y ∈ {z : VFType (M := M) | z.val ∈ underlying D} := ha
    rw [hD] at hy
    exact ⟨y, (rvEq_iff_val v hv y x hx).mpr hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have h2 : y ∈ ValOneEC.openBall v x (v x) := (rvEq_iff_val v hv y x hx).mp hy
    rw [← hD] at h2
    exact h2

/-! ### The exceptional classes of a list of representatives -/

/-- The classes on which the fibre code of some term of `L` is not constant. -/
def excBallsRVL (L : List (S.AnyRep 0)) : Set (Ball M) :=
  {D | ∃ F ∈ L, D ∈ excBallsRV (fibreCode S F.2)}

theorem excBallsRVL_finite : ∀ L : List (S.AnyRep 0), (excBallsRVL S L).Finite
  | [] => by
    convert Set.finite_empty
    ext D; constructor
    · rintro ⟨F, hF, -⟩; exact absurd hF (List.not_mem_nil)
    · intro h; exact h.elim
  | F :: L => by
    have hF := excBallsRV_finite S (fibreCode S F.2) (fibreCode_rv S F.2) (fibreCode_graph_definable S F.2)
    convert hF.union (excBallsRVL_finite L)
    ext D; constructor
    · rintro ⟨G, hG, hD⟩
      rcases List.mem_cons.mp hG with rfl | hG
      · exact Or.inl hD
      · exact Or.inr ⟨G, hG, hD⟩
    · rintro (hD | ⟨G, hG, hD⟩)
      · exact ⟨F, List.mem_cons.mpr (Or.inl rfl), hD⟩
      · exact ⟨G, List.mem_cons.mpr (Or.inr hG), hD⟩

theorem excBallsRVL_definable : ∀ L : List (S.AnyRep 0), FamilyDefinableBase S.base (excBallsRVL S L)
  | [] => by
    convert familyDefinable_empty S.base
    ext D; constructor
    · rintro ⟨F, hF, -⟩; exact absurd hF (List.not_mem_nil)
    · intro h; exact h.elim
  | F :: L => by
    have hF := excBallsRV_definable S (fibreCode S F.2) (fibreCode_rv S F.2) (fibreCode_graph_definable S F.2)
    convert familyDefinable_union hF (excBallsRVL_definable L)
    ext D; constructor
    · rintro ⟨G, hG, hD⟩
      rcases List.mem_cons.mp hG with rfl | hG
      · exact Or.inl hD
      · exact Or.inr ⟨G, hG, hD⟩
    · rintro (hD | ⟨G, hG, hD⟩)
      · exact ⟨F, List.mem_cons.mpr (Or.inl rfl), hD⟩
      · exact ⟨G, List.mem_cons.mpr (Or.inr hG), hD⟩

theorem excBallsRVL_body (L : List (S.AnyRep 0)) (D : Ball M) (hD : D ∈ excBallsRVL S L) :
    ∃ r : VFType (M := M), underlying D = rvBody r := by
  obtain ⟨F, -, r, -, he⟩ := hD
  exact ⟨r, he.symm⟩

theorem rvCenters_exist (L : List (S.AnyRep 0)) :
    ∃ c : excBallsRVL S L → M, (∀ D, c D ∈ underlying D.val) ∧ CenterDefinableBase S.base (excBallsRVL S L) c :=
  BallImaginaries.lemma_3_13 (le_of_lt S.C.uncountable) S.C.saturated S.C.model00 S.base S.C.small
    S.generated _ (excBallsRVL_finite S L) (excBallsRVL_definable S L)

/-- The chosen centres of the exceptional classes. -/
def rvCenter (L : List (S.AnyRep 0)) : excBallsRVL S L → M := Classical.choose (rvCenters_exist S L)

/-- **The centre relation of the exceptional classes.** -/
def rvCenterRel (L : List (S.AnyRep 0)) : CenterRel S where
  rel := centerRelation (excBallsRVL S L) (rvCenter S L)
  defn := centerRelation_definable_base S.base _ _ (Classical.choose_spec (rvCenters_exist S L)).2
  func x u v := by
    rintro ⟨D, hxD, hDu⟩ ⟨E, hxE, hEv⟩
    obtain ⟨r, hr⟩ := excBallsRVL_body S L D.val D.property
    obtain ⟨r', hr'⟩ := excBallsRVL_body S L E.val E.property
    have hx1 : x.val ∈ rvBody r := hr ▸ hxD
    have hx2 : x.val ∈ rvBody r' := hr' ▸ hxE
    have hDE : D = E := Subtype.ext (underlying_injective (by
      rw [hr, hr', ← rvBody_eq (mem_rvBody.mp hx1), ← rvBody_eq (mem_rvBody.mp hx2)]))
    subst hDE
    exact hDu.symm.trans hEv

variable {S}

theorem rvCenterRel_center (L : List (S.AnyRep 0)) (x : VFType (M := M)) (u : M)
    (hu : ![x.val, u] ∈ (rvCenterRel S L).rel) : ∃ u' : VFType (M := M), u'.val = u ∧ RVEq u' x := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨r, hr⟩ := excBallsRVL_body S L D.val D.property
  have hc := (Classical.choose_spec (rvCenters_exist S L)).1 D
  change rvCenter S L D ∈ underlying D.val at hc
  rw [hDu, hr] at hc
  obtain ⟨u', hu', rfl⟩ := hc
  have hx : x.val ∈ rvBody r := hr ▸ hxD
  exact ⟨u', rfl, hu'.trans (mem_rvBody.mp hx).symm⟩

theorem rvCenterRel_class (L : List (S.AnyRep 0)) (x y : VFType (M := M)) (u : M)
    (hu : ![x.val, u] ∈ (rvCenterRel S L).rel) (hxy : RVEq y x) : ![y.val, u] ∈ (rvCenterRel S L).rel := by
  obtain ⟨D, hxD, hDu⟩ := hu
  obtain ⟨r, hr⟩ := excBallsRVL_body S L D.val D.property
  have hx : x.val ∈ rvBody r := hr ▸ hxD
  refine ⟨D, ?_, hDu⟩
  change y.val ∈ underlying D.val
  rw [hr]
  exact mem_rvBody.mpr (hxy.trans (mem_rvBody.mp hx))

variable (S) in
theorem rvCenterRel_of_bad (L : List (S.AnyRep 0)) (F : S.AnyRep 0) (hF : F ∈ L) (x y : VFType (M := M))
    (hx : x ≠ 0) (hyx : RVEq y x) (hne : fibreCode S F.2 x ≠ fibreCode S F.2 y) :
    ∃ u, ![x.val, u] ∈ (rvCenterRel S L).rel := by
  obtain ⟨D, hD⟩ := rv_class_coded x hx
  have hDexc : D ∈ excBallsRVL S L := ⟨F, hF, ⟨x, ⟨x, y, RVEq.refl hx, hyx, hne⟩, hD.symm⟩⟩
  refine ⟨rvCenter S L ⟨D, hDexc⟩, ⟨D, hDexc⟩, ?_, rfl⟩
  change x.val ∈ underlying D
  rw [hD]
  exact mem_rvBody.mpr (RVEq.refl hx)

/-! ### Lemma 3.3 for `fn(VF^×)^{1+𝔐}` -/

variable (S) in
/-- **`W`-invariance under multiplication** of a function on `VF`: for `e ∈ W`, `f(x) = f(x e)` in
`KRC_{x, e}`. -/
def MulInv (W : Set (VFType (M := M))) (f : S.Fn 0) : Prop :=
  ∀ (x x' : Fin (0+1) → VFType (M := M)) (e : VFType (M := M)), e ∈ W → x' 0 = x 0 * e →
    ∀ (h : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)))
      (h' : (S.extendVF x').Le (S.extendVF (Fin.snoc x e))),
      krcExt h (f.value x) = krcExt h' (f.value x')

variable (S) in
/-- **Lemma 3.3 for `fn(VF^×)^{1+𝔐}`**: every `f` invariant under multiplication by `1 + 𝔐` has a
representative whose fibres over two points of the same coset of `1 + 𝔐` coincide. -/
theorem lemma_3_3_rv (f : S.Fn 0) (hf : MulInv S U1 f) :
    ∃ P : S.FRep 0, (⟦P⟧ : S.Fn 0) = f ∧
      ∀ F ∈ P.pos ++ P.neg, ∀ x y : Fin (0+1) → VFType (M := M), RVEq (x 0) (y 0) →
        FibresCoincide S F.2 x y := by
  obtain ⟨P, hP⟩ := Quotient.exists_rep f
  let L := P.pos ++ P.neg
  let K := rvCenterRel S L
  let θ := recenterGMap K
  refine ⟨frepGPull θ P, ?_, ?_⟩
  · -- the values
    rw [← hP]
    apply Quotient.sound
    intro x
    show (frepGPull θ P).value x = P.value x
    rw [value_frepGPull]
    have hex : ∃ e : VFType (M := M), e ∈ U1 ∧ θ.toFun x 0 = x 0 * e ∧ e.val ∈ (S.extendVF x).base.real := by
      by_cases hrel : ∃ u : VFType (M := M), ![(x 0).val, u.val] ∈ K.rel
      · obtain ⟨u, hu⟩ := hrel
        obtain ⟨u', hu', hux⟩ := rvCenterRel_center L (x 0) u.val hu
        have e1 : u' = u := Subtype.ext hu'
        subst e1
        have hx0 := hux.ne_zero_right
        have hθ : θ.toFun x = fun _ => u' := recenterG_of_mem K x u' hu
        refine ⟨u' * (x 0)⁻¹, hux, ?_, ?_⟩
        · rw [hθ]; field_simp
        · have hu'm : u'.val ∈ (S.extendVF x).base.real := by
            have := θ.mem x 0
            rw [hθ] at this
            exact this
          exact (S.extendVF x).baseSubfield.mul_mem hu'm ((S.extendVF x).vfInv_mem_base (S.extendVF_contains x 0))
      · have hθ : θ.toFun x = x := recenterG_of_not_mem K x hrel
        exact ⟨1, one_mem_U1, by rw [hθ, mul_one], one_mem_base _⟩
    obtain ⟨e, he, hxe, hemem⟩ := hex
    let T := S.extendVF (Fin.snoc x e)
    have h : (S.extendVF x).Le T :=
      S.le_extendVF_of_mem _ _ (fun i => by
        have := S.extendVF_contains (Fin.snoc x e) (Fin.castSucc i)
        rwa [Fin.snoc_castSucc] at this)
    have h3 : T.Le (S.extendVF x) :=
      S.le_extendVF_of_mem _ _ (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact hemem
        · rw [Fin.snoc_castSucc]; exact S.extendVF_contains x j)
    have h' : (S.extendVF (θ.toFun x)).Le T := Le.trans' (θ.le x) h
    have hfv : ∀ z, f.value z = P.value z := fun z => by rw [← hP]; rfl
    have hinv := hf x (θ.toFun x) e he hxe h h'
    rw [hfv, hfv] at hinv
    calc krcExt (θ.le x) (P.value (θ.toFun x))
        = krcExt (Le.trans' h h3) (krcExt (θ.le x) (P.value (θ.toFun x))) :=
          (krcExt_refl _ _ _).symm
      _ = krcExt h3 (krcExt h (krcExt (θ.le x) (P.value (θ.toFun x)))) :=
          (krcExt_comp h h3 _).symm
      _ = krcExt h3 (krcExt h' (P.value (θ.toFun x))) :=
          congrArg (krcExt h3) (krcExt_comp (θ.le x) h _)
      _ = krcExt h3 (krcExt h (P.value x)) := congrArg (krcExt h3) hinv.symm
      _ = krcExt (Le.trans' h h3) (P.value x) := krcExt_comp h h3 _
      _ = P.value x := krcExt_refl _ _ _
  · -- the fibres
    intro F' hF' x y hxy
    have hF'' : F' ∈ (P.pos ++ P.neg).map (fun F => (⟨F.1, gPullRep S θ F.2⟩ : S.AnyRep 0)) := by
      rcases List.mem_append.mp hF' with h | h
      · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨F, List.mem_append.mpr (Or.inl hF), rfl⟩
      · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨F, List.mem_append.mpr (Or.inr hF), rfl⟩
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hF''
    refine ⟨fun r => ?_, fun r _ _ => rfl⟩
    show (θ.toFun x, r) ∈ densSet S F.2 ↔ (θ.toFun y, r) ∈ densSet S F.2
    by_cases hx : ∃ u : VFType (M := M), ![(x 0).val, u.val] ∈ K.rel
    · obtain ⟨u, hu⟩ := hx
      have hu' : ![(y 0).val, u.val] ∈ K.rel := rvCenterRel_class L (x 0) (y 0) _ hu hxy.symm
      have e1 : θ.toFun x = fun _ => u := recenterG_of_mem K x u hu
      have e2 : θ.toFun y = fun _ => u := recenterG_of_mem K y u hu'
      rw [e1, e2]
    · have hy : ¬ ∃ u : VFType (M := M), ![(y 0).val, u.val] ∈ K.rel := by
        rintro ⟨u, hu⟩
        exact hx ⟨u, rvCenterRel_class L (y 0) (x 0) _ hu hxy⟩
      have e1 : θ.toFun x = x := recenterG_of_not_mem K x hx
      have e2 : θ.toFun y = y := recenterG_of_not_mem K y hy
      rw [e1, e2]
      apply dens_iff_of_code
      by_contra hne
      obtain ⟨u, hu⟩ := rvCenterRel_of_bad S L F hF (x 0) (y 0) hxy.ne_zero_left hxy.symm hne
      obtain ⟨u', hu', -⟩ := rvCenterRel_center L (x 0) u hu
      exact hx ⟨u', hu' ▸ hu⟩

end FourierSection3
