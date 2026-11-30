import FourierSection3.FibreRows
import FourierSection3.SphereVolumes
import Section3.GammaBaseFiniteExceptions
import Section3.GammaProjection
import Section3.GammaBaseTools
import Section3.GammaSupport
import Section3.GeneralCosetChoice
import Integration7.GammaMixedCoordinatePredicates
import FourierSection3.TermMaps

/-!
# Exceptional cosets of `𝒪` for a representative

For a representative `F` of degree `k + 1` on `VF` (a definable `U ⊆ VF × RVᵃ` with a volume
form `ω`), the **fibre code** of `F` at `x ∈ VF` is the fibre of the density graph
`{(x, r, ω(x, r))}` over `x`, a subset of `RV^{a+1}` (`fibreCode`). Two points with the same fibre
code have the same fibres, hence the same values after base change (`FibreRows`).

By Lemma 3.18 of *Special transformations* (`lemma_3_18_1_gamma_base`), the fibre code is
constant on all but finitely many cosets of `𝒪` (`exceptional_finite`). The union of the
exceptional cosets is a set definable over `S` (`excVF`). This is the input of Lemma 3.4.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (Point GammaSetDefinable gammaLogicInput gammaPointCode gammaPointSort vfAt)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-! ### `𝒪` -/

/-- `𝒪 = {x : v(x) ≥ 0}` as a set definable over `S`. -/
def ooVF : VFSet S 0 where
  carrier := {x | (1 : Values.Gamma (M := M)).val ≤ vval (x 0)}
  gamma := by
    have h := (gammaLogicInput S.base).union (ballVF S 1 S.gamma_one_mem).gamma
      (sphereVF S 1 S.gamma_one_mem).gamma
    convert h using 1
    ext p
    change (1 : Values.Gamma (M := M)).val ≤ vval (p.1 0) ↔
      (1 : Values.Gamma (M := M)).val < vval (p.1 0) ∨ vval (p.1 0) = (1 : Values.Gamma (M := M)).val
    rw [le_iff_lt_or_eq, eq_comm]

theorem mem_ooVF (x : Fin (0+1) → VFType (M := M)) : x ∈ (ooVF S).carrier ↔ x 0 ∈ OOset :=
  Iff.rfl

variable {S}

/-- `𝒪` as an additive subgroup of `VF`. -/
def ooSub : AddSubgroup (VFType (M := M)) where
  carrier := OOset
  add_mem' := OOset_add
  zero_mem' := (mem_OOset_iff 0).mpr (le_vval_zero 1)
  neg_mem' := fun {x} hx => by
    show -x ∈ OOset
    rw [mem_OOset_iff, vval_neg]; exact (mem_OOset_iff x).mp hx

theorem mk_eq_mk_iff (x y : VFType (M := M)) :
    QuotientAddGroup.mk' ooSub x = QuotientAddGroup.mk' ooSub y ↔ x - y ∈ OOset := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  constructor
  · intro h
    have h' : -(-x + y) ∈ OOset := ooSub.neg_mem h
    have he : -(-x + y) = x - y := by abel
    rwa [he] at h'
  · intro h
    have h' : -(x - y) ∈ OOset := ooSub.neg_mem h
    have he : -(x - y) = -x + y := by abel
    rwa [he] at h'

variable (S)

/-- `𝒪` is definable over `S` in the sense of `special_transformations`. -/
theorem oo_definableAtBase :
    DefinableAtBase S.base .vf (Subtype.val '' ((ooSub : AddSubgroup (VFType (M := M))) : Set (VFType (M := M)))) := by
  have h : DefinableOverBase S.base (gammaPointSort (0+1) 0)
      (gammaPointCode '' {p : Point (M := M) (0+1) 0 | p.1 ∈ (ooVF S).carrier}) := (ooVF S).gamma
  have h2 := h.preimage_real (fun _ : Fin 1 => SortTag.vf) (fun i : Fin ((0+1)+0) => (i : Fin 1))
  unfold DefinableAtBase
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨x, hx, hxz⟩
    refine ⟨⟨((fun _ => x), Fin.elim0), hx, ?_⟩, ?_⟩
    · funext i
      fin_cases i
      exact hxz
    · intro i
      fin_cases i
      change iVF (z 0)
      rw [← hxz]
      exact x.property
  · rintro ⟨⟨p, hp, hpz⟩, -⟩
    refine ⟨p.1 0, hp, ?_⟩
    exact congrFun hpz 0

/-! ### Fibre codes -/

variable {k : ℕ}

/-- The density graph `{(x, r, ω(x, r))}` of a representative on `VF`. -/
abbrev densSet (F : S.Rep 0 k) : Set (Point (M := M) (0+1) (F.arity + 1)) :=
  (volumeDensityGraph F.family.form).carrier

/-- **The fibre code of `F` at a point `x`**: the fibre of the density graph over `x`, as raw
tuples. -/
def fibreCodeP (F : S.Rep 0 k) (x : Fin (0+1) → VFType (M := M)) : Set (Fin (F.arity + 1) → M) :=
  {ys | ∃ r : Fin (F.arity + 1) → CanonicalRV.RVSort M, (∀ i, (r i).val = ys i) ∧ (x, r) ∈ densSet S F}

/-- The fibre code as a function on `VF`. -/
def fibreCode (F : S.Rep 0 k) (x : VFType (M := M)) : Set (Fin (F.arity + 1) → M) :=
  fibreCodeP S F (fun _ => x)

omit [M ⊨ Axioms.ACVF] in
theorem point_eq_const (x : Fin (0+1) → VFType (M := M)) : x = fun _ => x 0 :=
  funext fun i => by fin_cases i; rfl

theorem fibreCodeP_eq (F : S.Rep 0 k) (x : Fin (0+1) → VFType (M := M)) :
    fibreCodeP S F x = fibreCode S F (x 0) :=
  congrArg (fibreCodeP S F) (point_eq_const x)

variable {S}

theorem dens_of_dom (F : S.Rep 0 k) (x : Fin (0+1) → VFType (M := M))
    (r : Fin F.arity → CanonicalRV.RVSort M) (h : (x, r) ∈ F.family.domain.carrier) :
    (x, Fin.append r (fun _ : Fin 1 => F.family.form.value ⟨(x, r), h⟩)) ∈ densSet S F := by
  refine ⟨⟨(x, r), h⟩, ?_⟩
  have hm : (F.family.form.map ⟨(x, r), h⟩).val = fun _ : Fin 1 => F.family.form.value ⟨(x, r), h⟩ :=
    funext fun i => by fin_cases i; rfl
  change (x, Fin.append r (F.family.form.map ⟨(x, r), h⟩).val) = _
  rw [hm]

theorem dom_of_dens (F : S.Rep 0 k) (x : Fin (0+1) → VFType (M := M))
    (r' : Fin (F.arity + 1) → CanonicalRV.RVSort M) (h : (x, r') ∈ densSet S F) :
    ∃ (r : Fin F.arity → CanonicalRV.RVSort M) (hr : (x, r) ∈ F.family.domain.carrier),
      r' = Fin.append r (fun _ : Fin 1 => F.family.form.value ⟨(x, r), hr⟩) := by
  obtain ⟨⟨⟨x', r⟩, hr⟩, he⟩ := h
  have he' : (x', Fin.append r (F.family.form.map ⟨(x', r), hr⟩).val) = (x, r') := he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
  refine ⟨r, hr, congrArg (Fin.append r) (funext fun i => ?_)⟩
  fin_cases i
  rfl

/-- One inclusion of fibre codes transports the fibre. -/
theorem fibre_transfer (F : S.Rep 0 k) (x y : Fin (0+1) → VFType (M := M))
    (hc : fibreCodeP S F x ⊆ fibreCodeP S F y)
    (r : Fin F.arity → CanonicalRV.RVSort M) (h : (x, r) ∈ F.family.domain.carrier) :
    ∃ h' : (y, r) ∈ F.family.domain.carrier,
      F.family.form.value ⟨(y, r), h'⟩ = F.family.form.value ⟨(x, r), h⟩ := by
  let r' := Fin.append r (fun _ : Fin 1 => F.family.form.value ⟨(x, r), h⟩)
  have hmem : (fun i => (r' i).val) ∈ fibreCodeP S F x := ⟨r', fun _ => rfl, dens_of_dom F x r h⟩
  obtain ⟨r'', hvals, hd⟩ := hc hmem
  have hr'' : r'' = r' := funext fun i => Subtype.ext (hvals i)
  obtain ⟨r3, hr3, he3⟩ := dom_of_dens F y r'' hd
  rw [hr''] at he3
  have hl : r3 = r := by
    funext i
    have h1 := congrFun he3 (Fin.castAdd 1 i)
    simp only [r', Fin.append_left] at h1
    exact h1.symm
  subst hl
  refine ⟨hr3, ?_⟩
  have h2 := congrFun he3 (Fin.natAdd F.arity 0)
  simp only [r', Fin.append_right] at h2
  exact h2.symm

/-- **Equal fibre codes give equal fibres.** -/
theorem fibre_of_code_eq (F : S.Rep 0 k) (x y : Fin (0+1) → VFType (M := M))
    (hc : fibreCodeP S F x = fibreCodeP S F y) :
    (∀ r, (x, r) ∈ F.family.domain.carrier ↔ (y, r) ∈ F.family.domain.carrier) ∧
    (∀ r (h : (x, r) ∈ F.family.domain.carrier) (h' : (y, r) ∈ F.family.domain.carrier),
      F.family.form.value ⟨(x, r), h⟩ = F.family.form.value ⟨(y, r), h'⟩) := by
  refine ⟨fun r => ⟨fun h => (fibre_transfer F x y hc.le r h).1,
    fun h => (fibre_transfer F y x hc.ge r h).1⟩, fun r h h' => ?_⟩
  obtain ⟨h'', he⟩ := fibre_transfer F x y hc.le r h
  exact he.symm

variable (S)

/-- **Equal fibre codes give equal values** after base change. -/
theorem krcExt_eq_of_code (F : S.Rep 0 k) (x y : Fin (0+1) → VFType (M := M))
    (hc : fibreCode S F (x 0) = fibreCode S F (y 0)) {T : Setting M}
    (hx : (S.extendVF x).Le T) (hy : (S.extendVF y).Le T) :
    krcExt hx (S.krcValue F x) = krcExt hy (S.krcValue F y) := by
  have hc' : fibreCodeP S F x = fibreCodeP S F y := by
    rw [fibreCodeP_eq, fibreCodeP_eq]; exact hc
  obtain ⟨hdom, hω⟩ := fibre_of_code_eq F x y hc'
  exact krcExt_krcValue_eq_of_fibre S F x y hx hy hdom hω

/-! ### Definability of the fibre code -/

/-- The fibre code has a graph definable over `S`, in the format of `special_transformations`. -/
theorem fibreCode_graph_definable (F : S.Rep 0 k) :
    DefinableOverBase S.base MixedPolynomialSyntax.contextSort
      (BallFibreConstancy.graph (fibreCode S F)) := by
  have h : DefinableOverBase S.base (gammaPointSort (0+1) (F.arity + 1))
      (gammaPointCode '' densSet S F) := F.gamma.densityGraph
  let π : Fin ((0+1) + (F.arity + 1)) → Fin (F.arity + 1 + 1) :=
    Fin.append (fun _ : Fin (0+1) => (0 : Fin (F.arity + 1 + 1))) (fun j => j.succ)
  have h2 := h.preimage_real MixedPolynomialSyntax.contextSort π
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨x, hx0, r, hvals, hd⟩
    refine ⟨⟨((fun _ => x), r), hd, ?_⟩, ?_⟩
    · funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [gammaPointCode, Fin.append_left, Function.comp_apply, π, vfAt]
        exact hx0
      · simp only [gammaPointCode, Fin.append_right, Function.comp_apply, π]
        exact hvals j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change iVF (z 0)
        rw [← hx0]; exact x.property
      · change iRV (Fin.tail z j)
        rw [← hvals j]; exact (r j).property
  · rintro ⟨⟨p, hp, hpz⟩, -⟩
    refine ⟨p.1 0, ?_, p.2, fun j => ?_, ?_⟩
    · have h0 := congrFun hpz (Fin.castAdd (F.arity + 1) 0)
      simp only [gammaPointCode, Fin.append_left, Function.comp_apply, π, vfAt] at h0
      exact h0
    · have h1 := congrFun hpz (Fin.natAdd (0+1) j)
      simp only [gammaPointCode, Fin.append_right, Function.comp_apply, π] at h1
      exact h1
    · have hp1 : (fun _ : Fin (0+1) => p.1 0) = p.1 := (point_eq_const p.1).symm
      rw [hp1]
      exact hp

theorem fibreCode_rv (F : S.Rep 0 k) (x : VFType (M := M)) (ys : Fin (F.arity + 1) → M)
    (h : ys ∈ fibreCode S F x) (i : Fin (F.arity + 1)) : iRV (ys i) := by
  obtain ⟨r, hvals, -⟩ := h
  rw [← hvals i]; exact (r i).property

/-- **Lemma 3.18 of *Special transformations* for a representative**: its fibre code is constant
on all but finitely many cosets of `𝒪`. -/
theorem exceptional_finite (F : S.Rep 0 k) :
    {d : VFType (M := M) ⧸ ooSub | ∃ x y, QuotientAddGroup.mk' ooSub x = d ∧
      QuotientAddGroup.mk' ooSub y = d ∧ fibreCode S F x ≠ fibreCode S F y}.Finite :=
  lemma_3_18_1_gamma_base S.C.model00 S.base ooSub (oo_definableAtBase S) (fibreCode S F)
    (fibreCode_rv S F) (fibreCode_graph_definable S F)

/-! ### The exceptional set -/

/-- The coset relation `x - y ∈ 𝒪` on `VF²`, with `m` further `RV` coordinates. -/
theorem ooDiff_gamma (m : ℕ) :
    GammaSetDefinable S.base {p : Point (M := M) 2 m | p.1 0 - p.1 1 ∈ OOset} := by
  have h1 := gamma_mixed_coordinate_preimage (ooVF S).gamma (fun i => i : Fin (0+1) → Fin 1)
    (Fin.elim0 : Fin 0 → Fin m)
  let tm : Fin 1 → VTm M 2 := fun _ => VTm.sub (VTm.proj 0) (VTm.proj 1)
  have hb : ∀ i, (tm i).Base S.base.real := fun _ => ⟨trivial, trivial⟩
  have h2 := (gammaLogicInput S.base).preimage_real (tmMap (a := m) tm S.base.real hb) h1
  convert h2 using 1
  ext p
  constructor
  · intro hp
    exact ⟨⟨p, Set.mem_univ _⟩, rfl, hp⟩
  · rintro ⟨a, rfl, ha⟩
    exact ha

/-- **The exceptional set of `F`**: the points `x` whose `𝒪`-coset contains a point with a
different fibre code. -/
def excCarrier (F : S.Rep 0 k) : Set (Fin (0+1) → VFType (M := M)) :=
  {x | ∃ y, x 0 - y ∈ OOset ∧ fibreCode S F (x 0) ≠ fibreCode S F y}

theorem excCarrier_gamma (F : S.Rep 0 k) :
    GammaSetDefinable S.base {p : Point (M := M) (0+1) 0 | p.1 ∈ excCarrier S F} := by
  have hD : GammaSetDefinable S.base (densSet S F) := F.gamma.densityGraph
  have hW1 := gamma_mixed_coordinate_preimage hD (fun _ : Fin (0+1) => (0 : Fin 2))
    (fun i => i : Fin (F.arity + 1) → Fin (F.arity + 1))
  have hW2 := gamma_mixed_coordinate_preimage hD (fun _ : Fin (0+1) => (1 : Fin 2))
    (fun i => i : Fin (F.arity + 1) → Fin (F.arity + 1))
  have hO := ooDiff_gamma S (F.arity + 1)
  have hV := (gammaLogicInput S.base).inter ((gammaLogicInput S.base).union
    ((gammaLogicInput S.base).sdiff hW1 hW2) ((gammaLogicInput S.base).sdiff hW2 hW1)) hO
  have hE := (gammaLogicInput S.base).image_real
    (mixedCoordinatePointMap (fun _ : Fin (0+1) => (0 : Fin 2)) (Fin.elim0 : Fin 0 → Fin (F.arity + 1))
      S.base.real) hV
  convert hE using 1
  ext q
  constructor
  · rintro ⟨y, hxy, hne⟩
    have hr : ∃ r, ¬ (((fun _ => q.1 0), r) ∈ densSet S F ↔ ((fun _ => y), r) ∈ densSet S F) := by
      by_contra hall
      push Not at hall
      apply hne
      ext ys
      constructor
      · rintro ⟨r, hv, hd⟩
        exact ⟨r, hv, (hall r).mp hd⟩
      · rintro ⟨r, hv, hd⟩
        exact ⟨r, hv, (hall r).mpr hd⟩
    obtain ⟨r, hr⟩ := hr
    let p : Point (M := M) 2 (F.arity + 1) := (![q.1 0, y], r)
    refine ⟨⟨p, Set.mem_univ _⟩, ⟨?_, hxy⟩, ?_⟩
    · by_cases h1 : ((fun _ => q.1 0), r) ∈ densSet S F
      · have h2 : ((fun _ => y), r) ∉ densSet S F := fun h2 => hr ⟨fun _ => h2, fun _ => h1⟩
        exact Or.inl ⟨h1, h2⟩
      · have h2 : ((fun _ => y), r) ∈ densSet S F := by
          by_contra h2
          exact hr ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        exact Or.inr ⟨h2, h1⟩
    · refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
      fin_cases i
      rfl
  · intro hq
    obtain ⟨w, ha, hpq⟩ := hq
    obtain ⟨hW, hO'⟩ := ha
    have hq0 : q.1 0 = w.val.1 0 := (congrFun (congrArg Prod.fst hpq) 0).symm
    refine ⟨w.val.1 1, ?_, ?_⟩
    · rw [hq0]; exact hO'
    · rw [hq0]
      have key : ∀ a b : VFType (M := M), ((fun _ : Fin (0+1) => a), w.val.2) ∈ densSet S F →
          ((fun _ : Fin (0+1) => b), w.val.2) ∉ densSet S F → fibreCode S F a ≠ fibreCode S F b := by
        intro a b ha hb he
        have hm : (fun i => (w.val.2 i).val) ∈ fibreCode S F a := ⟨w.val.2, fun _ => rfl, ha⟩
        rw [he] at hm
        obtain ⟨r', hv, hd⟩ := hm
        have hr' : r' = w.val.2 := funext fun i => Subtype.ext (hv i)
        rw [hr'] at hd
        exact hb hd
      rcases hW with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact key _ _ h1 h2
      · exact fun he => key _ _ h1 h2 he.symm

/-- The exceptional set of `F` as a set definable over `S`. -/
def excVF (F : S.Rep 0 k) : VFSet S 0 := ⟨excCarrier S F, excCarrier_gamma S F⟩

variable {S}

theorem oo_neg {x : VFType (M := M)} (hx : x ∈ OOset) : -x ∈ OOset := ooSub.neg_mem hx

theorem oo_sub_comm {x y : VFType (M := M)} (h : x - y ∈ OOset) : y - x ∈ OOset := by
  have h' := oo_neg h
  rwa [neg_sub] at h'

/-- The exceptional set is a union of cosets of `𝒪`. -/
theorem excCarrier_closed (F : S.Rep 0 k) {x x' : Fin (0+1) → VFType (M := M)}
    (hx : x ∈ excCarrier S F) (hd : x 0 - x' 0 ∈ OOset) : x' ∈ excCarrier S F := by
  obtain ⟨y, hxy, hne⟩ := hx
  by_cases h : fibreCode S F (x' 0) = fibreCode S F y
  · refine ⟨x 0, oo_sub_comm hd, ?_⟩
    rw [h]; exact fun he => hne he.symm
  · refine ⟨y, ?_, h⟩
    have he : x' 0 - y = (x 0 - y) - (x 0 - x' 0) := by abel
    rw [he]; exact OOset_sub hxy hd

/-- Off the exceptional set, the fibre code is constant on the coset of `𝒪`. -/
theorem code_eq_of_not_exc (F : S.Rep 0 k) {x : Fin (0+1) → VFType (M := M)}
    (hx : x ∉ excCarrier S F) (y : VFType (M := M)) (hxy : x 0 - y ∈ OOset) :
    fibreCode S F (x 0) = fibreCode S F y := by
  by_contra h
  exact hx ⟨y, hxy, h⟩

variable (S)

/-- **The exceptional set is a finite union of cosets of `𝒪`.** -/
theorem excCarrier_finite (F : S.Rep 0 k) :
    ∃ Fs : Finset (VFType (M := M)), ∀ x, x ∈ excCarrier S F ↔ ∃ c ∈ Fs, x 0 - c ∈ OOset := by
  classical
  have hE := exceptional_finite S F
  choose c hc using QuotientAddGroup.mk'_surjective (ooSub (M := M))
  refine ⟨hE.toFinset.image c, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hxy, hne⟩
    let d := QuotientAddGroup.mk' ooSub (x 0)
    have hd : d ∈ hE.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨x 0, y, rfl, ((mk_eq_mk_iff _ _).mpr hxy).symm, hne⟩
    refine ⟨c d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, ?_⟩
    exact (mk_eq_mk_iff (x 0) (c d)).mp (hc d).symm
  · rintro ⟨c0, hc0, hxc⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc0
    rw [Set.Finite.mem_toFinset] at hd
    obtain ⟨a, b, ha, hb, hab⟩ := hd
    have hxd : QuotientAddGroup.mk' ooSub (x 0) = d := ((mk_eq_mk_iff _ _).mpr hxc).trans (hc d)
    have hxa : x 0 - a ∈ OOset := (mk_eq_mk_iff _ _).mp (hxd.trans ha.symm)
    have hxb : x 0 - b ∈ OOset := (mk_eq_mk_iff _ _).mp (hxd.trans hb.symm)
    by_cases h : fibreCode S F (x 0) = fibreCode S F a
    · exact ⟨b, hxb, fun he => hab (h.symm.trans he)⟩
    · exact ⟨a, hxa, h⟩

end FourierSection3
