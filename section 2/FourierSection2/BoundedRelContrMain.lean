import FourierSection2.BoundedRelContrStep

/-!
# Contraction relative to the first coordinate, part 4: the theorem

`exists_relContr`: for a head-start family `X ⊆ VF^{p+2} × RVʳ` over a definably closed base `T`
there are a head-start family `Y ⊆ VF × RV^s` over `T` and a nonzero polynomial `Q` in one variable
over the field of `T` such that

* `X` and `Y` have the same head-start class;
* a point `a` is the first coordinate of a point of `X` iff the fibre of `Y` at `a` is nonempty;
* the fibres of `Y` do not change inside a ball of a named radius;
* for every `a` with `Q(a) ≠ 0` and every normalized measured contraction `F` over `T⟨a⟩` of the slice
  of `X` at `a`, the class of the fibre of `Y` at `a` is `μIsp^db`-related to the head-start class of `F`.

`Y` is obtained by contracting the last `p + 1` coordinates of `X`, one at a time (`HS.next`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section7 DiamondIntegral.Section7.BaseExtension DiamondIntegral.Section7.BoundedClasses
open DiamondIntegral.Section7.ChartOfMeasured DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7.FiberwiseInput DiamondIntegral.Section7.Lemma714Reduce
open DiamondIntegral.Section7.FibreObjects DiamondIntegral.Section7.KernelBaseChange
open DiamondIntegral.Section7.FirstStage DiamondIntegral.Section7.Corollary715Fibres
open DiamondIntegral.Section7.FibreComparison DiamondIntegral.Section7.FibreRestriction
open DiamondIntegral.Section7.FibreInvariance

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]

theorem castCls_trans {B : GammaParameters.Base (M := M)} {m m' m'' : ℕ} (h : m = m') (h' : m' = m'')
    (x : Cls B m) : castCls h' (castCls h x) = castCls (h.trans h') x := by
  subst h
  subst h'
  rfl

/-! ### Points -/

theorem consPt_tail {m : ℕ} (x : Fin (m + 1) → VF M) : consPt (x 0) (fun i => x i.succ) = x :=
  Fin.cons_self_tail (α := fun _ => VF M) x

theorem init_consPt {m : ℕ} (a : VF M) (x : Fin (m + 1) → VF M) :
    Fin.init (α := fun _ => VF M) (consPt a x) = consPt a (Fin.init (α := fun _ => VF M) x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem consPt_eq_snoc_one (a' x : Fin 1 → VF M) :
    consPt (a' 0) x = (Fin.snoc (α := fun _ => VF M) a' (x 0) : Fin (0 + 1 + 1) → VF M) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [Subsingleton.elim j 0]
    rfl

variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)
variable {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hs : Saturated M κ)
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable {T : LRV.Substructure M} (sp : Supp (G := G) T κ)

/-- The first coordinates of the points of a family and of its first-stage set are the same. -/
theorem proj_next {p k : ℕ} (X : HS (G := G) T (p + 1) k) (a : VF M) :
    (∃ (b : Fin (p + 1) → VF M) (w : Fin X.D.st.arity → RVInfinity M), b 0 = a ∧ (b, w) ∈ X.D.pullSet'.carrier) ↔
      ∃ (x : Fin (p + 1 + 1) → VF M) (u : Fin X.r → RVInfinity M), x 0 = a ∧ (x, u) ∈ X.A.carrier := by
  constructor
  · rintro ⟨b, w, hb, hbw⟩
    obtain ⟨q, hq, hqb⟩ := (X.D.pull_proj b).mp ⟨w, hbw⟩
    refine ⟨q.1, q.2, ?_, hq⟩
    rw [← hb, ← hqb]
    rfl
  · rintro ⟨x, u, hx, hxu⟩
    obtain ⟨w, hw⟩ := (X.D.pull_proj (Fin.init x)).mpr ⟨(x, u), hxu, rfl⟩
    exact ⟨Fin.init x, w, hx, hw⟩

/-! ### The relative contraction -/

/-- `Y` is a contraction of `X` relative to the first coordinate, generically controlled by `Q`. -/
def RelContr {p k : ℕ} (X : HS (G := G) T (p + 1) k) (k' : ℕ) (hk : p + 1 + k = k') (Y : HS (G := G) T 0 k')
    (Q : MvPolynomial (Fin 1) (vfParameterField (T : Set M))) : Prop :=
  Q ≠ 0 ∧
  X.cls hc h00 hκ hs sp = castCls (by omega) (Y.cls hc h00 hκ hs sp) ∧
  (∀ a' : Fin 1 → VF M, (∃ u, (a', u) ∈ Y.A.carrier) ↔
    ∃ (x : Fin (p + 1 + 1) → VF M) (u : Fin X.r → RVInfinity M), x 0 = a' 0 ∧ (x, u) ∈ X.A.carrier) ∧
  (∃ δ : Gamma M, (T : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {δ}} ∧ 1 ≤ δ ∧
    ∀ (c c₀ : Fin (0 + 1) → VF M), DiamondIntegral.Section6.Congruent (fun _ => δ) c c₀ →
      ∀ ht : Transfer (BT (adjoin T c₀)) (BT (adjoin T c)), Y.fibreCls hc c = clsExt ht (Y.fibreCls hc c₀)) ∧
  ∀ a' : Fin 1 → VF M, MvPolynomial.eval₂ (vfParameterField (T : Set M)).subtype a' Q ≠ 0 →
    ∀ F : NormalizedMeasuredContraction (G := G)
      (sliceFirst X.A (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0))
      (sliceFirstForm X.A X.ω (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0)) 1,
    IspRel (Y.fibreCls hc a')
      (castCls hk (nmcCls hc h00 hκ hs hv (sp.adjoin hc hκ a').hsmall (sp.adjoin hc hκ a').hΓ F X.π
        (fun y t => X.fin (consPt (a' 0) y) t)))

/-- One fibre coordinate. -/
theorem relContr_base {k : ℕ} (X : HS (G := G) T (0 + 1) k) :
    ∃ Q, RelContr hc h00 hκ hs hv sp X (k + 1) (by omega) (X.next hc h00 hκ hs hv sp) Q := by
  obtain ⟨P, hP, hg⟩ := exists_good_polynomial_or_empty hc hs sp.hsmall X.D.badA (Or.inl X.D.badA_dim)
  refine ⟨P, hP, X.cls_next hc h00 hκ hs hv sp, fun a' => ⟨fun ⟨u, hu⟩ => (proj_next X (a' 0)).mp ⟨a', u, rfl, hu⟩,
    fun h => ?_⟩, X.next_fibre_move hc h00 hκ hs hv sp, fun a' hQ F => ?_⟩
  · obtain ⟨b, w, hb, hbw⟩ := (proj_next X (a' 0)).mpr h
    have hba : b = a' := funext fun i => by
      obtain ⟨iv, hiv⟩ := i
      have h0 : iv = 0 := by omega
      subst h0
      exact hb
    exact ⟨w, hba ▸ hbw⟩
  · have hgood := hg a' (hSb' a') (adjoin_small hκ sp.hsmall a') hQ
    have hdom : ∀ q, q ∈ (sliceFirst X.A (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0)).carrier ↔
        q ∈ (sliceSet X.A a' (hSb' a')).carrier := by
      intro q
      rw [mem_sliceFirst, mem_sliceSet, consPt_eq_snoc_one]
    have hform : ∀ q (h₁ : q ∈ (sliceFirst X.A (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0)).carrier)
        (h₂ : q ∈ (sliceSet X.A a' (hSb' a')).carrier),
        (sliceFirstForm X.A X.ω (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0) ⟨q, h₁⟩).val =
          (sliceForm X.A X.ω a' (hSb' a') ⟨q, h₂⟩).val := by
      intro q h₁ h₂
      have e2 := sliceForm_apply X.ω (b := a') (hS := hSb' a') ⟨q, h₂⟩
      show _ = gammaMapValue (sliceForm X.A X.ω a' (hSb' a')) ⟨q, h₂⟩
      rw [e2, sliceFirstForm_val]
      exact form_congr X.ω (congrArg (fun z => (z, q.2)) (consPt_eq_snoc_one a' q.1)) _ _
    have h := fibre_pull_ispRel hc h00 hκ hs hv sp X.D X.proper X.levels X.π X.fin X.nz a' hgood
      (fibre_doublyBounded _ (X.D.pullSet'_proper X.proper.vfBounded) _ _ _ _ _) (sp.adjoin hc hκ a')
      (Set.Subset.refl _) (sliceFirst X.A (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0))
      (sliceFirstForm X.A X.ω (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0))
      (sliceFirst_proper X.proper _ _ _) hdom hform (fun y t => X.fin (consPt (a' 0) y) t) F
    rw [clsExt_self] at h
    exact h

/-- One more fibre coordinate. -/
theorem relContr_step (hdcl : ∀ x : VF M, x ∈ vfDefinableClosureField (T : Set M) → x.val ∈ (T : Set M))
    {p k : ℕ} (X : HS (G := G) T (p + 1 + 1) k) (k' : ℕ) (hk' : p + 1 + (k + 1) = k') (Y : HS (G := G) T 0 k')
    (Q' : MvPolynomial (Fin 1) (vfParameterField (T : Set M)))
    (h : RelContr hc h00 hκ hs hv sp (X.next hc h00 hκ hs hv sp) k' hk' Y Q') :
    ∃ Q, RelContr hc h00 hκ hs hv sp X k' (by omega) Y Q := by
  obtain ⟨hQ', hcls', hproj', hinv', hfib'⟩ := h
  obtain ⟨P_T, hP_T, hg⟩ := exists_good_polynomial_or_empty hc hs sp.hsmall X.D.badA (Or.inl X.D.badA_dim)
  obtain ⟨y, hydcl, -, hyP⟩ := exists_good_point h00 hc hv sp.V (T : Set M) sp.hV sp.hVT sp.hTV sp.hnt
    (1 : Gamma M) (gammaNamed_one hc _) le_rfl P_T hP_T (0 : Fin (p + 1 + 1) → VF M)
  rw [zero_add] at hyP
  let ytail : Fin (p + 1) → vfParameterField (T : Set M) := fun j =>
    ⟨y j.succ, mem_vfParameterField_of_mem _ (hdcl _ (hydcl j.succ))⟩
  have hQs : specTail ytail P_T ≠ 0 := by
    intro h0
    have e := specTail_eval ytail P_T (fun _ => y 0)
    rw [h0, MvPolynomial.eval₂_zero] at e
    have e' : consPt (y 0) (fun j => (ytail j).val) = y := consPt_tail y
    rw [e'] at e
    exact hyP e.symm
  refine ⟨Q' * specTail ytail P_T, mul_ne_zero hQ' hQs, ?_, fun a' => (hproj' a').trans (proj_next X (a' 0)), hinv',
    fun a' hQ F => ?_⟩
  · rw [X.cls_next hc h00 hκ hs hv sp, hcls', castCls_trans]
  · rw [MvPolynomial.eval₂_mul] at hQ
    have hgen : ∃ y : Fin (p + 1) → VF M,
        MvPolynomial.eval₂ (vfParameterField (T : Set M)).subtype (consPt (a' 0) y) P_T ≠ 0 :=
      ⟨_, by rw [← specTail_eval]; exact right_ne_zero_of_mul hQ⟩
    set spB : Supp (G := G) (adjoin T a') κ := sp.adjoin hc hκ a' with hspB
    set X' := X.next hc h00 hκ hs hv sp with hX'
    set XS := X.slice hc h00 hκ hs hv sp a' F with hXS
    obtain ⟨E⟩ := exists_nmc hc h00 hκ hs hv spB
      (sliceFirst X'.A (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0)) (sliceFirst_proper X'.proper _ _ _)
      (sliceFirstForm X'.A X'.ω (a' 0) (subset_adjoin a') (coordinate_mem_adjoin a' 0))
      (sliceFirst_levels X'.ω X'.levels _ _ _)
    set XE := X'.slice hc h00 hκ hs hv sp a' E with hXE
    have hE := hfib' a' (left_ne_zero_of_mul hQ) E
    have hVF : ∀ b : Fin (p + 1) → VF M,
        (∃ u, (b, u) ∈ (XS.next hc h00 hκ hs hv spB).A.carrier) ↔ ∃ v, (b, v) ∈ XE.A.carrier := by
      intro b
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨q, hq, hqb⟩ := (XS.D.pull_proj b).mp ⟨u, hu⟩
        have hq' : (consPt (a' 0) q.1, q.2) ∈ X.A.carrier := (mem_reindexed_one _ q.1 q.2).mp hq
        obtain ⟨v, hv'⟩ := (X.D.pull_proj (consPt (a' 0) b)).mpr ⟨(consPt (a' 0) q.1, q.2), hq', by
          show Fin.init (α := fun _ => VF M) (consPt (a' 0) q.1) = consPt (a' 0) b
          rw [init_consPt, ← hqb]⟩
        exact ⟨v, (mem_reindexed_one _ b v).mpr hv'⟩
      · rintro ⟨v, hv'⟩
        have hv'' : (consPt (a' 0) b, v) ∈ X.D.pullSet'.carrier := (mem_reindexed_one _ b v).mp hv'
        obtain ⟨q, hq, hqb⟩ := (X.D.pull_proj (consPt (a' 0) b)).mp ⟨v, hv''⟩
        have h0 : q.1 0 = a' 0 := by
          have := congrFun hqb 0
          exact this
        have hq1 : consPt (a' 0) (fun i => q.1 i.succ) = q.1 := by
          rw [← h0]
          exact consPt_tail q.1
        have hmem : ((fun i => q.1 i.succ), q.2) ∈ XS.A.carrier := by
          refine (mem_reindexed_one _ _ _).mpr ?_
          show (consPt (a' 0) (fun i => q.1 i.succ), q.2) ∈ X.A.carrier
          rw [hq1]
          exact hq
        have hinit : Fin.init (α := fun _ => VF M) (fun i : Fin (p + 1 + 1) => q.1 i.succ) = b := by
          funext i
          have := congrFun hqb i.succ
          exact this
        exact (XS.D.pull_proj b).mpr ⟨((fun i => q.1 i.succ), q.2), hmem, hinit⟩
    have h714 := lemma714P_all (G := G) p hc h00 hκ hs hv (adjoin T a') spB.V spB.hV spB.hVT spB.hTV spB.hnt spB.hsmall
      spB.hΓ (XS.next hc h00 hκ hs hv spB).A XE.A (XS.next hc h00 hκ hs hv spB).ω XE.ω
      (XS.next hc h00 hκ hs hv spB).proper XE.proper hVF (XS.next hc h00 hκ hs hv spB).π XE.π
      (XS.next hc h00 hκ hs hv spB).fin XE.fin (XS.next hc h00 hκ hs hv spB).nz XE.nz
      (fun b _ => ⟨fibre_doublyBounded _ (XS.next hc h00 hκ hs hv spB).proper _ _ _ _ _,
        fibre_doublyBounded _ XE.proper _ _ _ _ _, by
          have hG := pull_fibres_slice hc h00 hκ hs hv sp X P_T hg a' hgen F b
          have hEq : XE.fibreCls hc b =
              clsExt (Transfer.ofSubset (B := BT (adjoin T (consPt (a' 0) b))) (C := BT (adjoin (adjoin T a') b))
                (adjoin_cons_subset a' b) (fun _ h => h)) (X'.fibreCls hc (consPt (a' 0) b)) :=
            cls_fibre_ext hc XE.A XE.ω b X'.A X'.ω (consPt (a' 0) b) X'.π _ _ _ _ _
              (fun u => mem_reindexed_one _ b u) (fun u h₁ h₂ => ωr_one _ _ b u h₁) _ _
          show IspRel ((XS.next hc h00 hκ hs hv spB).fibreCls hc b) (XE.fibreCls hc b)
          rw [hEq]
          exact hG⟩)
      (XS.next hc h00 hκ hs hv spB).D XE.D
    have e1 := X.cls_slice hc h00 hκ hs hv sp a' F
    have e2 := XS.cls_next hc h00 hκ hs hv spB
    have e3 := X'.cls_slice hc h00 hκ hs hv sp a' E
    rw [← e1, e2, castCls_trans]
    refine Corollary715.ispRel_trans hE ?_
    rw [← e3]
    exact (Lemma714Reduce.ispRel_castCls _ _ _).mpr (Corollary715.ispRel_symm h714)

/-- **Contraction relative to the first coordinate.** -/
theorem exists_relContr (hdcl : ∀ x : VF M, x ∈ vfDefinableClosureField (T : Set M) → x.val ∈ (T : Set M)) :
    ∀ (p k : ℕ) (X : HS (G := G) T (p + 1) k), ∃ (k' : ℕ) (hk : p + 1 + k = k') (Y : HS (G := G) T 0 k')
      (Q : MvPolynomial (Fin 1) (vfParameterField (T : Set M))), RelContr hc h00 hκ hs hv sp X k' hk Y Q := by
  intro p
  induction p with
  | zero =>
    intro k X
    obtain ⟨Q, hQ⟩ := relContr_base hc h00 hκ hs hv sp X
    exact ⟨k + 1, by omega, _, Q, hQ⟩
  | succ p ih =>
    intro k X
    obtain ⟨k', hk', Y, Q', h⟩ := ih (k + 1) (X.next hc h00 hκ hs hv sp)
    obtain ⟨Q, hQ⟩ := relContr_step hc h00 hκ hs hv sp hdcl X k' hk' Y Q' h
    exact ⟨k', by omega, Y, Q, hQ⟩

end FourierSection2.Bounded
