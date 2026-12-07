import FourierSection5.QuestionCSeparationTransfer
import «section 4».RelativeAnnularGenerators

/-! First-order conditions for an annular inactive projection and its aperture. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Filter Topology FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section8
open SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4 DiamondIntegral.Section4.FiniteTupleBlocks

namespace FourierSection5.Bdd

private def inactiveGraphFormula {I : Type} {m k : ℕ} (j : Fin k)
    (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin k))) :
    LRV.Formula (I ⊕ (Fin m ⊕ Fin k)) :=
  let ι : I ⊕ (Fin m ⊕ Fin k) → (I ⊕ (Fin m ⊕ Fin k)) ⊕ Fin 1
    | .inl i => .inl (.inl i)
    | .inr (.inl i) => .inl (.inr (.inl i))
    | .inr (.inr i) => if i = j then .inr 0 else .inl (.inr (.inr i))
  let one : LRV.Term ((I ⊕ (Fin m ⊕ Fin k)) ⊕ Fin 1) := Term.func Fn.rvOne Fin.elim0
  let atOne := (Term.var (.inl (.inr (.inr j)))).equal one
  (G.relabel ι ⊓ atOne).iExs (Fin 1)

private theorem inactiveGraphFormula_realize {M I : Type} [LRV.Structure M]
    {m k : ℕ} (j : Fin k) (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin k)))
    (p : I → M) (x : Fin m → M) (t : Fin k → M) :
    (inactiveGraphFormula j G).Realize (Sum.elim p (Sum.elim x t)) ↔
      ∃ y : Fin k → M, G.Realize (Sum.elim p (Sum.elim x y)) ∧
        Function.update y j iRVOne = t := by
  have hone (s : Fin 1 → M) :
      (Term.func Fn.rvOne Fin.elim0 : LRV.Term ((I ⊕ (Fin m ⊕ Fin k)) ⊕ Fin 1)).realize
        (Sum.elim (Sum.elim p (Sum.elim x t)) s) = iRVOne := by
    rw [Term.realize_func]
    exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (Subsingleton.elim _ _)
  simp only [inactiveGraphFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, hone]
  have hgraph (s : Fin 1 → M) :
      Sum.elim (Sum.elim p (Sum.elim x t)) s ∘
        (fun a => match a with
          | Sum.inl i => Sum.inl (Sum.inl i)
          | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr (Sum.inl i))
          | Sum.inr (Sum.inr i) => if i = j then Sum.inr 0 else Sum.inl (Sum.inr (Sum.inr i))) =
        Sum.elim p (Sum.elim x (Function.update t j (s 0))) := by
    funext a
    rcases a with i | (i | i)
    · rfl
    · rfl
    · change Sum.elim (Sum.elim p (Sum.elim x t)) s
          (if i = j then .inr 0 else .inl (.inr (.inr i))) = Function.update t j (s 0) i
      by_cases hi : i = j
      · subst i
        rw [ite_eq_left rfl, Function.update_self]
        rfl
      · rw [ite_eq_right hi, Function.update_of_ne hi]
        rfl
  simp only [hgraph]
  constructor
  · rintro ⟨s, hG, ht⟩
    refine ⟨Function.update t j (s 0), hG, ?_⟩
    rw [Function.update_idem, ← ht, Function.update_eq_self]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun _ => y j, ?_, Function.update_self _ _ _⟩
    rw [Function.update_idem, Function.update_eq_self]
    exact hy

/-- A formula for a cardinal bound on the fibres after ignoring one coordinate. -/
def separationInactiveFiniteFormula {I : Type} {m k : ℕ} (N : ℕ) (j : Fin k)
    (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin k))) : LRV.Formula I :=
  separationFiniteFibresFormula N (inactiveGraphFormula j G)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The formula for the inactive projection expresses finiteness and the uniform fibre bound. -/
theorem separationInactiveFiniteFormula_realize {I : Type} {B : Base (M := M)} {k : ℕ}
    (A : RVMeasuredCharts.Chart B k) (j : Fin k) (N : ℕ)
    (G : LRV.Formula (I ⊕ (Fin A.arity ⊕ Fin k))) (p : I → M)
    (hG : ∀ x y, G.Realize (Sum.elim p (Sum.elim x y)) ↔ x ∈ A.domain ∧ A.coordinate x = y) :
    (separationInactiveFiniteFormula N j G).Realize p ↔
      ∀ t, let F := {x | x ∈ A.domain ∧ AnnularBlowup.inactive A j x = t}
           F.Finite ∧ F.ncard ≤ N := by
  rw [separationInactiveFiniteFormula, separationFiniteFibresFormula_realize]
  have he (t : Fin k → M) :
      {x | (inactiveGraphFormula j G).Realize (Sum.elim p (Sum.elim x t))} =
        {x | x ∈ A.domain ∧ AnnularBlowup.inactive A j x = t} := by
    ext x
    change (inactiveGraphFormula j G).Realize (Sum.elim p (Sum.elim x t)) ↔ _
    rw [inactiveGraphFormula_realize]
    simp only [hG, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨hx, rfl⟩, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨_, ⟨hx, rfl⟩, he⟩⟩
  simp only [he]

private theorem inactive_join_comp {X Y : Type} (k m : ℕ) (f : X → Y)
    (x : Fin m → X) (y : Fin k → X) :
    f ∘ join k m x y = join k m (f ∘ x) (f ∘ y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (Fin.tail x)) j

omit [M ⊨ Axioms.ACVF] in
private theorem inactive_join_sorted (k m : ℕ) (s : Fin m → M) (t : Fin k → M)
    (hs : ∀ q, iRV (s q)) (ht : ∀ q, iRV (t q)) : ∀ q, iRV (join k m s t q) := by
  induction m with
  | zero => exact ht
  | succ m ih =>
    intro q
    exact Fin.cases (hs 0) (ih (Fin.tail s) (fun q => hs q.succ)) q

private theorem inactive_nonzero (T : Setting M) {k : ℕ}
    (A : RVMeasuredCharts.Chart ⟨qcBase T, ∅⟩ k) (j : Fin k) {x : Fin A.arity → M}
    (hx : x ∈ A.domain) (i : Fin k) : NonzeroRV (AnnularBlowup.inactive A j x i) := by
  by_cases hi : i = j
  · subst i
    simpa only [AnnularBlowup.inactive, Function.update_self] using
      (show NonzeroRV (iRVOne : M) from ⟨rv_one_mem inferInstance, RVCalc.rv_one_ne_zero inferInstance⟩)
  · rw [AnnularBlowup.inactive, Function.update_of_ne hi]
    exact A.coordinate_proper x hx i

private theorem inactiveGraph_definable (T : Setting M) {k : ℕ}
    (A : RVMeasuredCharts.Chart ⟨qcBase T, ∅⟩ k) (j : Fin k) :
    DefinableOverBase ⟨qcBase T, ∅⟩ (fun _ : Fin (k + A.arity) => .rv)
      (RVMeasuredCharts.graphOn A.domain (AnnularBlowup.inactive A j)) := by
  have hG := ((base_empty_iff _ _ _).mp A.coordinate_definable).raw_definable
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hG
  let G := ψ.relabel (Sum.map id (join k A.arity Sum.inl Sum.inr))
  have hGre (x : Fin A.arity → M) (y : Fin k → M) :
      G.Realize (Sum.elim Subtype.val (Sum.elim x y)) ↔ x ∈ A.domain ∧ A.coordinate x = y := by
    dsimp only [G]
    rw [Formula.realize_relabel]
    have he : Sum.elim (Subtype.val : ↥(qcBase T) → M) (Sum.elim x y) ∘
        Sum.map id (join k A.arity Sum.inl Sum.inr) =
        Sum.elim Subtype.val (join k A.arity x y) := by
      funext a
      rcases a with a | a
      · rfl
      · exact congrFun (inactive_join_comp k A.arity (Sum.elim x y) Sum.inl Sum.inr) a
    rw [he]
    change join k A.arity x y ∈ {z | ψ.Realize (Sum.elim Subtype.val z)} ↔ _
    rw [← hψ]
    change (join k A.arity x y ∘ headIndex k A.arity ∈ A.domain ∧ _ = _) ↔ _
    rw [show join k A.arity x y ∘ headIndex k A.arity = x from funext (join_head _ _ _ _),
        show join k A.arity x y ∘ tailIndex k A.arity = y from funext (join_tail _ _ _ _)]
  apply real_definableOverBase _ _ _
  apply raw_definableOver_sorted T.hc
  · apply Set.definable_iff_exists_formula_sum.mpr
    refine ⟨(inactiveGraphFormula j G).relabel
      (Sum.map id (Sum.elim (headIndex k A.arity) (tailIndex k A.arity))), ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    have hw : Sum.elim (Subtype.val : ↥(qcBase T) → M) w ∘
          Sum.map id (Sum.elim (headIndex k A.arity) (tailIndex k A.arity)) =
        Sum.elim Subtype.val (Sum.elim (w ∘ headIndex k A.arity) (w ∘ tailIndex k A.arity)) := by
      funext i
      rcases i with i | (i | i) <;> rfl
    rw [hw, inactiveGraphFormula_realize]
    simp only [hGre]
    exact ⟨fun ⟨hx, ht⟩ => ⟨_, ⟨hx, rfl⟩, ht⟩, fun ⟨_, ⟨hx, rfl⟩, ht⟩ => ⟨hx, ht⟩⟩
  · intro w hw
    change w ∘ headIndex k A.arity ∈ A.domain ∧
      AnnularBlowup.inactive A j (w ∘ headIndex k A.arity) = w ∘ tailIndex k A.arity at hw
    intro i
    have he : join k A.arity (w ∘ headIndex k A.arity) (w ∘ tailIndex k A.arity) = w :=
      join_reconstruct k A.arity w
    rw [← he, ← hw.2]
    generalize w ∘ headIndex k A.arity = x at hw ⊢
    exact inactive_join_sorted _ _ _ _ (A.domain_definable.proper _ hw.1)
      (fun q => (inactive_nonzero T A j hw.1 q).1) i

/-- Inactive projections with finite fibres over a setting have a uniform fibre bound. -/
theorem separation_inactive_fibre_bound (T : Setting M) {k : ℕ}
    (A : RVBoundedCharts.BoundedChart ⟨qcBase T, ∅⟩ k) (j : Fin k)
    (h : AnnularBlowup.InactiveFinite A.toChart j) :
    ∃ N : ℕ, ∀ t, {x | x ∈ A.domain ∧ AnnularBlowup.inactive A.toChart j x = t}.ncard ≤ N := by
  let C : RVBoundedCharts.BoundedChart ⟨qcBase T, ∅⟩ k :=
    { A with
      coordinate := AnnularBlowup.inactive A.toChart j
      coordinate_definable := inactiveGraph_definable T A.toChart j
      coordinate_proper := fun _ hx i => inactive_nonzero T A.toChart j hx i
      finite_fibres := h }
  exact separation_chart_fibre_bound T C

/-- The inactive-fibre formula holds at parameters presenting a finite-to-one inactive projection. -/
theorem separation_encode_inactive_finite (T : Setting M) {I : Type} {k : ℕ}
    (A : RVBoundedCharts.BoundedChart ⟨qcBase T, ∅⟩ k) (j : Fin k)
    (h : AnnularBlowup.InactiveFinite A.toChart j)
    (G : LRV.Formula (I ⊕ (Fin A.arity ⊕ Fin k))) (p : I → M)
    (hG : ∀ x y, G.Realize (Sum.elim p (Sum.elim x y)) ↔ x ∈ A.domain ∧ A.coordinate x = y) :
    ∃ N : ℕ, (separationInactiveFiniteFormula N j G).Realize p := by
  obtain ⟨N, hN⟩ := separation_inactive_fibre_bound T A j h
  refine ⟨N, (separationInactiveFiniteFormula_realize A.toChart j N G p hG).mpr ?_⟩
  exact fun t => ⟨h t, hN t⟩

/-- A realization of the inactive-fibre formula gives an admissible inactive projection. -/
theorem separation_reconstruct_inactive_finite {I : Type} {B : Base (M := M)} {k : ℕ}
    (A : RVMeasuredCharts.Chart B k) (j : Fin k) (N : ℕ)
    (G : LRV.Formula (I ⊕ (Fin A.arity ⊕ Fin k))) (p : I → M)
    (hG : ∀ x y, G.Realize (Sum.elim p (Sum.elim x y)) ↔ x ∈ A.domain ∧ A.coordinate x = y)
    (h : (separationInactiveFiniteFormula N j G).Realize p) :
    AnnularBlowup.InactiveFinite A j :=
  fun t => ((separationInactiveFiniteFormula_realize A j N G p hG).mp h t).1

private def apertureNonzeroFormula {I : Type} (i : I) : LRV.Formula I :=
  Relations.formula (L := LRV) Rel.memRV ![Term.var i] ⊓
    ((Term.var i).equal (Term.func Fn.rvZero Fin.elim0)).not

omit [M ⊨ Axioms.ACVF] in
private theorem apertureNonzeroFormula_realize {I : Type} (i : I) (a : I → M) :
    (apertureNonzeroFormula i).Realize a ↔ NonzeroRV (a i) := by
  have h₁ : (fun j => (![Term.var i] j : LRV.Term I).realize a) = ![a i] := by
    funext j
    fin_cases j
    rfl
  have h₀ : (Term.func Fn.rvZero Fin.elim0 : LRV.Term I).realize a = iRVZero := by
    rw [Term.realize_func]
    exact congrArg (Structure.funMap (L := LRV) Fn.rvZero) (Subsingleton.elim _ _)
  simp only [apertureNonzeroFormula, Formula.realize_inf, Formula.realize_rel,
    Formula.realize_not, Formula.realize_equal, Term.realize_var, h₁, h₀, NonzeroRV, iRV]

private def apertureOrderFormula {I : Type} (r s : LRV.Term I) : LRV.Formula I :=
  Relations.formula (L := LRV) Rel.rvLe ![r, s]

private theorem apertureOrderFormula_realize {I : Type} (r s : LRV.Term I) (a : I → M)
    (hr : NonzeroRV (r.realize a)) (hs : NonzeroRV (s.realize a)) :
    (apertureOrderFormula r s).Realize a ↔ codeValue (r.realize a) ≤ codeValue (s.realize a) := by
  have ht : (fun k => (![r, s] k : LRV.Term I).realize a) = ![r.realize a, s.realize a] := by
    funext k
    fin_cases k <;> rfl
  rw [apertureOrderFormula, Formula.realize_rel, ht]
  change iLe (r.realize a) (s.realize a) ↔ _
  exact (rv_le_normalize _ _ hr.1 hs.1).symm.trans (EndpointLogic.codeLe_iff _ _ hr hs)

private theorem aperture_codeValue_one : codeValue (iRVOne : M) = 1 := by
  let c : Code (M := M) := ⟨1, by rw [RVOperations.one_val]; exact RVCalc.rv_one_ne_zero inferInstance⟩
  have hc : raw c = (iRVOne : M) := RVOperations.one_val
  rw [← hc, codeValue_raw]
  exact Subtype.ext RVOperations.vrv_one

/-- A formula bounding the nonzero RV outputs of an aperture graph between
the unit value and a common upper value. -/
def separationApertureBoundsFormula {I : Type} {m : ℕ}
    (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin 1))) : LRV.Formula I :=
  let Gtest := G.relabel (Sum.map (Sum.inl : I → I ⊕ Fin 1) id)
  let a : (I ⊕ Fin 1) ⊕ (Fin m ⊕ Fin 1) := Sum.inr (Sum.inr 0)
  let b : (I ⊕ Fin 1) ⊕ (Fin m ⊕ Fin 1) := Sum.inl (Sum.inr 0)
  let one : LRV.Term ((I ⊕ Fin 1) ⊕ (Fin m ⊕ Fin 1)) := Term.func Fn.rvOne Fin.elim0
  let guards := apertureNonzeroFormula a ⊓ apertureOrderFormula one (Term.var a) ⊓
    apertureOrderFormula (Term.var a) (Term.var b)
  (apertureNonzeroFormula (.inr 0) ⊓ (Gtest.imp guards).iAlls (Fin m ⊕ Fin 1)).iExs (Fin 1)

/-- The aperture bound formula holds exactly when all graph outputs are nonzero
and their values lie in one interval starting at the unit value. -/
theorem separationApertureBoundsFormula_realize {I : Type} {m : ℕ}
    (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin 1))) (p : I → M) :
    (separationApertureBoundsFormula G).Realize p ↔
      ∃ β : Values.Gamma (M := M), ∀ (x : Fin m → M) (a : Fin 1 → M),
        G.Realize (Sum.elim p (Sum.elim x a)) →
          NonzeroRV (a 0) ∧ 1 ≤ codeValue (a 0) ∧ codeValue (a 0) ≤ β := by
  have hone (b : Fin 1 → M) (z : Fin m ⊕ Fin 1 → M) :
      (Term.func Fn.rvOne Fin.elim0 : LRV.Term ((I ⊕ Fin 1) ⊕ (Fin m ⊕ Fin 1))).realize
        (Sum.elim (Sum.elim p b) z) = iRVOne := by
    rw [Term.realize_func]
    exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (Subsingleton.elim _ _)
  have hrelab (b : Fin 1 → M) (z : Fin m ⊕ Fin 1 → M) :
      Sum.elim (Sum.elim p b) z ∘ Sum.map (Sum.inl : I → I ⊕ Fin 1) id = Sum.elim p z := by
    funext i
    rcases i with i | i <;> rfl
  simp only [separationApertureBoundsFormula, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_relabel,
    apertureNonzeroFormula_realize, hrelab, Sum.elim_inr]
  have hnonzero : NonzeroRV (iRVOne : M) :=
    ⟨rv_one_mem inferInstance, RVCalc.rv_one_ne_zero inferInstance⟩
  have hlo_iff (b : Fin 1 → M) (z : Fin m ⊕ Fin 1 → M) (ha : NonzeroRV (z (.inr 0))) :
      (apertureOrderFormula (Term.func Fn.rvOne Fin.elim0) (Term.var (.inr (.inr 0)))).Realize
        (Sum.elim (Sum.elim p b) z) ↔ 1 ≤ codeValue (z (.inr 0)) := by
    let j : (I ⊕ Fin 1) ⊕ (Fin m ⊕ Fin 1) := .inr (.inr 0)
    have h := apertureOrderFormula_realize (Term.func Fn.rvOne Fin.elim0) (Term.var j)
      (Sum.elim (Sum.elim p b) z) (by simpa only [hone] using hnonzero) (by exact ha)
    rw [hone, aperture_codeValue_one] at h
    exact h
  have hhi_iff (b : Fin 1 → M) (z : Fin m ⊕ Fin 1 → M)
      (ha : NonzeroRV (z (.inr 0))) (hb : NonzeroRV (b 0)) :
      (apertureOrderFormula (Term.var (.inr (.inr 0))) (Term.var (.inl (.inr 0)))).Realize
        (Sum.elim (Sum.elim p b) z) ↔ codeValue (z (.inr 0)) ≤ codeValue (b 0) :=
    apertureOrderFormula_realize _ _ (Sum.elim (Sum.elim p b) z) ha hb
  constructor
  · rintro ⟨b, hb, h⟩
    refine ⟨codeValue (b 0), fun x a ha => ?_⟩
    obtain ⟨⟨ha₀, hlo⟩, hhi⟩ := h (Sum.elim x a) ha
    exact ⟨ha₀, (hlo_iff b (Sum.elim x a) ha₀).mp hlo, (hhi_iff b (Sum.elim x a) ha₀ hb).mp hhi⟩
  · rintro ⟨β, hβ⟩
    obtain ⟨b, hb, hval⟩ := EndpointLogic.codeValue_surjective β
    refine ⟨fun _ => b, hb, fun z hz => ?_⟩
    obtain ⟨ha₀, hlo, hhi⟩ := hβ (z ∘ Sum.inl) (z ∘ Sum.inr)
      (by simpa only [Sum.elim_comp_inl_inr] using hz)
    exact ⟨⟨ha₀, (hlo_iff (fun _ => b) z ha₀).mpr hlo⟩,
      (hhi_iff (fun _ => b) z ha₀ hb).mpr (hval ▸ hhi)⟩

/-- A formula presenting the graph of an aperture satisfies the aperture bounds. -/
theorem separation_encode_aperture_bounds {I : Type} {B : Base (M := M)} {k : ℕ}
    (A : RVMeasuredCharts.Chart B k) (τ : AnnularBlowup.Aperture A)
    (G : LRV.Formula (I ⊕ (Fin A.arity ⊕ Fin 1))) (p : I → M)
    (hG : ∀ x a, G.Realize (Sum.elim p (Sum.elim x a)) ↔ x ∈ A.domain ∧ τ.aperture x = a 0) :
    (separationApertureBoundsFormula G).Realize p := by
  refine (separationApertureBoundsFormula_realize G p).mpr ⟨τ.bound, ?_⟩
  intro x a ha
  obtain ⟨hx, hv⟩ := (hG x a).mp ha
  rw [← hv]
  exact ⟨τ.nonzero x hx, τ.nonnegative x hx, τ.bounded x hx⟩

/-- A graph over real parameters with the aperture bounds determines an aperture. -/
theorem separation_reconstruct_aperture {I : Type} {S : Set M} {k : ℕ}
    (hc : CanonicalStructure.IsCanonical (M := M)) (A : RVMeasuredCharts.Chart ⟨S, ∅⟩ k)
    (f : (Fin A.arity → M) → M) (G : LRV.Formula (I ⊕ (Fin A.arity ⊕ Fin 1))) (p : I → M)
    (hp : ∀ i, p i ∈ S)
    (hG : ∀ x a, G.Realize (Sum.elim p (Sum.elim x a)) ↔ x ∈ A.domain ∧ f x = a 0)
    (h : (separationApertureBoundsFormula G).Realize p) :
    ∃ τ : AnnularBlowup.Aperture A, τ.aperture = f := by
  obtain ⟨β, hβ⟩ := (separationApertureBoundsFormula_realize G p).mp h
  have hvals (x : Fin A.arity → M) (hx : x ∈ A.domain) :
      NonzeroRV (f x) ∧ 1 ≤ codeValue (f x) ∧ codeValue (f x) ≤ β :=
    hβ x ![f x] ((hG x ![f x]).mpr ⟨hx, rfl⟩)
  refine ⟨{
    aperture := f
    graph_definable := ?_
    nonzero := fun x hx => (hvals x hx).1
    nonnegative := fun x hx => (hvals x hx).2.1
    bound := β
    bounded := fun x hx => (hvals x hx).2.2 }, rfl⟩
  apply real_definableOverBase _ _ _
  apply raw_definableOver_sorted hc
  · let emb (i : I) : S := ⟨p i, hp i⟩
    apply Set.definable_iff_exists_formula_sum.mpr
    refine ⟨G.relabel (Sum.map emb (Sum.elim (headIndex 1 A.arity) (tailIndex 1 A.arity))), ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    have he :
        Sum.elim (Subtype.val : ↥S → M) w ∘
          Sum.map emb (Sum.elim (headIndex 1 A.arity) (tailIndex 1 A.arity)) =
        Sum.elim p (Sum.elim (w ∘ headIndex 1 A.arity) (w ∘ tailIndex 1 A.arity)) := by
      funext i
      rcases i with i | (i | i) <;> rfl
    rw [he, hG]
    change (_ ∧ ![f (w ∘ headIndex 1 A.arity)] = w ∘ tailIndex 1 A.arity) ↔ _
    exact and_congr_right fun _ => ⟨fun h => congrFun h 0, fun h => funext fun i => by
      fin_cases i
      exact h⟩
  · intro w hw i
    change w ∘ headIndex 1 A.arity ∈ A.domain ∧
      ![f (w ∘ headIndex 1 A.arity)] = w ∘ tailIndex 1 A.arity at hw
    rw [← join_reconstruct 1 A.arity w, ← hw.2]
    exact inactive_join_sorted _ _ _ _ (A.domain_definable.proper _ hw.1)
      (fun j => by fin_cases j; exact (hvals _ hw.1).1.1) i

/-- A formula for a total single-valued aperture graph on the indicated domain. -/
def separationApertureGraphFormula {I : Type} {m : ℕ}
    (D : LRV.Formula (I ⊕ Fin m)) (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin 1))) : LRV.Formula I :=
  let Dpair := D.relabel (Sum.map id Sum.inl)
  let proper := (G.imp Dpair).iAlls (Fin m ⊕ Fin 1)
  let total := (D.imp ((G.relabel (Equiv.sumAssoc I (Fin m) (Fin 1)).symm).iExs (Fin 1))).iAlls (Fin m)
  let first := G.relabel (Sum.map id (Sum.map id (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)))
  let second := G.relabel (Sum.map id (Sum.map id (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1)))
  let eq : LRV.Formula (I ⊕ (Fin m ⊕ (Fin 1 ⊕ Fin 1))) :=
    (Term.var (.inr (.inr (.inl 0)))).equal (Term.var (.inr (.inr (.inr 0))))
  let functional := ((first ⊓ second).imp eq).iAlls (Fin m ⊕ (Fin 1 ⊕ Fin 1))
  proper ⊓ total ⊓ functional

omit [M ⊨ Axioms.ACVF] in
/-- The aperture graph formula expresses that the relation is the graph of a function
on the indicated domain. -/
theorem separationApertureGraphFormula_realize {I : Type} {m : ℕ}
    (D : LRV.Formula (I ⊕ Fin m)) (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin 1))) (p : I → M) :
    (separationApertureGraphFormula D G).Realize p ↔
      ∃ f : (Fin m → M) → M, ∀ x a,
        G.Realize (Sum.elim p (Sum.elim x a)) ↔ D.Realize (Sum.elim p x) ∧ f x = a 0 := by
  have hproper (z : Fin m ⊕ Fin 1 → M) :
      Sum.elim p z ∘ Sum.map id Sum.inl = Sum.elim p (z ∘ Sum.inl) := by
    funext i
    rcases i with i | i <;> rfl
  have htotal (x : Fin m → M) (a : Fin 1 → M) :
      Sum.elim (Sum.elim p x) a ∘ (Equiv.sumAssoc I (Fin m) (Fin 1)).symm =
        Sum.elim p (Sum.elim x a) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  have hfirst (z : Fin m ⊕ (Fin 1 ⊕ Fin 1) → M) :
      Sum.elim p z ∘ Sum.map id (Sum.map id (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)) =
        Sum.elim p (Sum.elim (z ∘ Sum.inl) (fun i => z (.inr (.inl i)))) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  have hsecond (z : Fin m ⊕ (Fin 1 ⊕ Fin 1) → M) :
      Sum.elim p z ∘ Sum.map id (Sum.map id (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1)) =
        Sum.elim p (Sum.elim (z ∘ Sum.inl) (fun i => z (.inr (.inr i)))) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  simp only [separationApertureGraphFormula, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_relabel, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, hproper, htotal, hfirst, hsecond]
  constructor
  · rintro ⟨⟨hp, ht⟩, hf⟩
    let f (x : Fin m → M) : M :=
      if hx : D.Realize (Sum.elim p x) then (ht x hx).choose 0 else iRVOne
    refine ⟨f, fun x a => ?_⟩
    have hval (hx : D.Realize (Sum.elim p x)) : f x = (ht x hx).choose 0 := dite_eq_left hx
    constructor
    · intro ha
      have hx := hp (Sum.elim x a) ha
      rw [show Sum.elim x a ∘ Sum.inl = x from rfl] at hx
      rw [hval hx]
      exact ⟨hx, hf (Sum.elim x (Sum.elim (ht x hx).choose a)) ⟨(ht x hx).choose_spec, ha⟩⟩
    · rintro ⟨hx, ha⟩
      have he : (ht x hx).choose = a := by
        funext i
        fin_cases i
        exact (hval hx).symm.trans ha
      exact he ▸ (ht x hx).choose_spec
  · rintro ⟨f, hf⟩
    refine ⟨⟨?_, fun x hx => ⟨![f x], (hf _ _).mpr ⟨hx, rfl⟩⟩⟩, ?_⟩
    · intro z hz
      exact ((hf (z ∘ Sum.inl) (z ∘ Sum.inr)).mp
        (by simpa only [Sum.elim_comp_inl_inr] using hz)).1
    · intro z hz
      exact ((hf _ _).mp hz.1).2.symm.trans ((hf _ _).mp hz.2).2

/-- Realizing a valid bounded aperture graph over the real base yields the aperture datum. -/
theorem separation_reconstruct_aperture_of_formula {I : Type} {S : Set M} {k : ℕ}
    (hc : CanonicalStructure.IsCanonical (M := M)) (A : RVMeasuredCharts.Chart ⟨S, ∅⟩ k)
    (D : LRV.Formula (I ⊕ Fin A.arity)) (G : LRV.Formula (I ⊕ (Fin A.arity ⊕ Fin 1)))
    (p : I → M) (hp : ∀ i, p i ∈ S)
    (hD : ∀ x, D.Realize (Sum.elim p x) ↔ x ∈ A.domain)
    (h : (separationApertureGraphFormula D G ⊓ separationApertureBoundsFormula G).Realize p) :
    ∃ τ : AnnularBlowup.Aperture A, ∀ x a,
      G.Realize (Sum.elim p (Sum.elim x a)) ↔ x ∈ A.domain ∧ τ.aperture x = a 0 := by
  rw [Formula.realize_inf] at h
  obtain ⟨f, hf⟩ := (separationApertureGraphFormula_realize D G p).mp h.1
  simp only [hD] at hf
  obtain ⟨τ, hτ⟩ := separation_reconstruct_aperture hc A f G p hp hf h.2
  exact ⟨τ, hτ ▸ hf⟩

/-- A finite-fibre and aperture certificate for the source chart of an annular relation. -/
def separationAnnularDataFormula {I : Type} {m k : ℕ} (N : ℕ) (j : Fin (1 + k))
    (D : LRV.Formula (I ⊕ Fin m)) (G : LRV.Formula (I ⊕ (Fin m ⊕ Fin (1 + k))))
    (F : LRV.Formula (I ⊕ (Fin m ⊕ Fin 1))) : LRV.Formula I :=
  separationInactiveFiniteFormula N j G ⊓
    (separationApertureGraphFormula D F ⊓ separationApertureBoundsFormula F)

/-- A source annular datum satisfies its first-order certificate with a uniform fibre bound. -/
theorem separation_encode_annular_data (T : Setting M) {I : Type} {k : ℕ}
    (A : RelativeAnnularGenerators.AnnularDatum ⟨qcBase T, ∅⟩ k)
    (D : LRV.Formula (I ⊕ Fin A.chart.arity))
    (G : LRV.Formula (I ⊕ (Fin A.chart.arity ⊕ Fin (1 + k))))
    (F : LRV.Formula (I ⊕ (Fin A.chart.arity ⊕ Fin 1))) (p : I → M)
    (hD : ∀ x, D.Realize (Sum.elim p x) ↔ x ∈ A.chart.domain)
    (hG : ∀ x y, G.Realize (Sum.elim p (Sum.elim x y)) ↔ x ∈ A.chart.domain ∧ A.chart.coordinate x = y)
    (hF : ∀ x a, F.Realize (Sum.elim p (Sum.elim x a)) ↔
      x ∈ A.chart.domain ∧ A.aperture.aperture x = a 0) :
    ∃ N, (separationAnnularDataFormula N A.coordinate D G F).Realize p := by
  obtain ⟨N, hN⟩ := separation_encode_inactive_finite T A.source A.coordinate A.finite G p hG
  refine ⟨N, ?_⟩
  simp only [separationAnnularDataFormula, Formula.realize_inf]
  refine ⟨hN, (separationApertureGraphFormula_realize D F p).mpr ⟨A.aperture.aperture, ?_⟩,
    separation_encode_aperture_bounds A.chart A.aperture F p hF⟩
  simpa only [hD] using hF

/-- Over the real base, the annular certificate and its bounded source chart determine
an admissible annular datum with the specified active coordinate. -/
theorem separation_reconstruct_annular_data {I : Type} {S : Set M} {k : ℕ}
    (hc : CanonicalStructure.IsCanonical (M := M))
    (A : RVBoundedCharts.BoundedChart ⟨S, ∅⟩ (1 + k)) (N : ℕ) (j : Fin (1 + k))
    (D : LRV.Formula (I ⊕ Fin A.arity)) (G : LRV.Formula (I ⊕ (Fin A.arity ⊕ Fin (1 + k))))
    (F : LRV.Formula (I ⊕ (Fin A.arity ⊕ Fin 1))) (p : I → M) (hp : ∀ i, p i ∈ S)
    (hD : ∀ x, D.Realize (Sum.elim p x) ↔ x ∈ A.domain)
    (hG : ∀ x y, G.Realize (Sum.elim p (Sum.elim x y)) ↔ x ∈ A.domain ∧ A.coordinate x = y)
    (h : (separationAnnularDataFormula N j D G F).Realize p) :
    ∃ a : RelativeAnnularGenerators.AnnularDatum ⟨S, ∅⟩ k, a.source = A ∧ a.coordinate = j := by
  rw [separationAnnularDataFormula, Formula.realize_inf] at h
  obtain ⟨τ, _⟩ := separation_reconstruct_aperture_of_formula hc A.toChart D F p hp hD h.2
  exact ⟨⟨A.toChart, j, separation_reconstruct_inactive_finite A.toChart j N G p hG h.1,
    τ, A.domain_bounded⟩, rfl, rfl⟩

/-- The aperture graph uses finitely many parameters from the real base. -/
theorem separation_aperture_formula_of_aperture {S : Set M} {k : ℕ}
    (A : RVMeasuredCharts.Chart ⟨S, ∅⟩ k) (τ : AnnularBlowup.Aperture A) :
    ∃ (n : ℕ) (F : LRV.Formula (Fin n ⊕ (Fin A.arity ⊕ Fin 1))) (p : Fin n → M),
      (∀ i, p i ∈ S) ∧ ∀ x a, F.Realize (Sum.elim p (Sum.elim x a)) ↔
        x ∈ A.domain ∧ τ.aperture x = a 0 := by
  have h := ((base_empty_iff _ _ _).mp τ.graph_definable).raw_definable
  obtain ⟨E, hES, hE⟩ := Set.definable_iff_finitely_definable.mp h
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hE
  let e := Finset.equivFin E
  let p (i : Fin E.card) : M := (e.symm i).val
  let F := ψ.relabel (Sum.map e (join 1 A.arity Sum.inl Sum.inr))
  refine ⟨E.card, F, p, fun i => hES (e.symm i).property, fun x a => ?_⟩
  rw [show F = _ from rfl, Formula.realize_relabel]
  have he :
      Sum.elim p (Sum.elim x a) ∘ Sum.map e (join 1 A.arity Sum.inl Sum.inr) =
        Sum.elim Subtype.val (join 1 A.arity x a) := by
    funext i
    rcases i with i | i
    · exact congrArg Subtype.val (e.symm_apply_apply i)
    · exact congrFun (inactive_join_comp 1 A.arity (Sum.elim x a) Sum.inl Sum.inr) i
  rw [he]
  change join 1 A.arity x a ∈ {w | ψ.Realize (Sum.elim Subtype.val w)} ↔ _
  rw [← hψ]
  change (join 1 A.arity x a ∘ headIndex 1 A.arity ∈ A.domain ∧ _ = _) ↔ _
  rw [show join 1 A.arity x a ∘ headIndex 1 A.arity = x from funext (join_head _ _ _ _),
      show join 1 A.arity x a ∘ tailIndex 1 A.arity = a from funext (join_tail _ _ _ _)]
  exact and_congr_right fun _ => ⟨fun he => congrFun he 0, fun he => funext fun i => by
    fin_cases i
    exact he⟩

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.separationInactiveFiniteFormula_realize
#print axioms FourierSection5.Bdd.separation_inactive_fibre_bound
#print axioms FourierSection5.Bdd.separation_encode_inactive_finite
#print axioms FourierSection5.Bdd.separation_reconstruct_inactive_finite
#print axioms FourierSection5.Bdd.separationApertureBoundsFormula_realize
#print axioms FourierSection5.Bdd.separation_encode_aperture_bounds
#print axioms FourierSection5.Bdd.separation_reconstruct_aperture
#print axioms FourierSection5.Bdd.separationApertureGraphFormula_realize
#print axioms FourierSection5.Bdd.separation_reconstruct_aperture_of_formula
#print axioms FourierSection5.Bdd.separation_encode_annular_data
#print axioms FourierSection5.Bdd.separation_reconstruct_annular_data
#print axioms FourierSection5.Bdd.separation_aperture_formula_of_aperture
