import FourierSection3.Lemma33RV
import FourierSection3.SubgroupConv
import FourierSection3.IfnChangeOfVariables

/-!
# The Jacobian transform on `ifn`

For a `Γ`-definable bijection `φ : X → Y` of subsets of `VF^{m+1}` and an integrable representative
`F` on `VF^{m+1} × VF`, the representative of `φ^jcb(f)` is
`(b, d) ↦ [c(b)⁻¹]₀ F(φ⁻¹(b), d)` (`jacRep`), with `c(b)` the Jacobian density of `φ` at `φ⁻¹(b)`
(Section 2's `Fn.jacobian φ` of `𝟙_X`, `jacFactor`), and `0` for `b ∉ Y`. The point map
`ψ(b, d) = (φ⁻¹(b), d)` (identity off `Y × VF`) has `Γ`-definable preimages (`psiMap`, through the
`Γ`-definable graph of `φ`), so `F ∘ ψ` is a function over `S` (`gpullFn`). The transform preserves
integrable representatives and the `𝒪`-invariant ones (`jacRep_mem`, `LastInv.jacRep`), so it
induces a `KRC`-linear map on `ifn(VF^{m+1})` (`jacIfn`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput PresentedSet pointSpace)
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable {S : Setting M}

/-! ### Pulling functions back along a `GPointMap` -/

/-- **`f ∘ θ`** for a point map with `Γ`-definable preimages. -/
def gpullFn {m n : ℕ} (θ : GPointMap S m n) (f : S.Fn n) : S.Fn m :=
  Quotient.map (frepGPull θ) (fun P Q (h : ∀ z, P.value z = Q.value z) z => by
    rw [value_frepGPull, value_frepGPull, h]) f

theorem value_gpullFn {m n : ℕ} (θ : GPointMap S m n) (f : S.Fn n) (z : Fin (m+1) → VFType (M := M)) :
    (gpullFn θ f).value z = krcExt (θ.le z) (f.value (θ.toFun z)) := by
  induction f using Quotient.inductionOn with
  | h P => exact value_frepGPull θ P z

theorem gpullFn_add {m n : ℕ} (θ : GPointMap S m n) (f g : S.Fn n) :
    gpullFn θ (f + g) = gpullFn θ f + gpullFn θ g :=
  Fn.ext fun z => by rw [value_gpullFn, Fn.value_add, Fn.value_add, map_add, value_gpullFn, value_gpullFn]

theorem gpullFn_smul {m n : ℕ} (θ : GPointMap S m n) (c : S.KRC) (f : S.Fn n) :
    gpullFn θ (c • f) = c • gpullFn θ f :=
  Fn.ext fun z => by
    calc (gpullFn θ (c • f)).value z = krcExt (θ.le z) ((c • f).value (θ.toFun z)) := value_gpullFn _ _ z
      _ = krcExt (θ.le z) (S.toPoint (θ.toFun z) c * f.value (θ.toFun z)) := congrArg _ (Fn.value_smul _ _ _)
      _ = krcExt (θ.le z) (S.toPoint (θ.toFun z) c) * krcExt (θ.le z) (f.value (θ.toFun z)) := map_mul _ _ _
      _ = S.toPoint z c * (gpullFn θ f).value z :=
          congrArg₂ (· * ·) (krcExt_comp _ _ _) (value_gpullFn _ _ z).symm
      _ = (c • gpullFn θ f).value z := (Fn.value_smul _ _ _).symm

/-- `θ` fixes the last coordinate and acts on the others independently of it. -/
structure GInitMap {m : ℕ} (θ : GPointMap S (m+1) (m+1)) : Prop where
  last : ∀ x, θ.toFun x (Fin.last (m+1)) = x (Fin.last (m+1))
  init : ∀ x x' : Fin (m+2) → VFType (M := M), (∀ i : Fin (m+1), x' i.castSucc = x i.castSucc) →
    ∀ i : Fin (m+1), θ.toFun x' i.castSucc = θ.toFun x i.castSucc

theorem LastInv.gpull_init {W : Set (VFType (M := M))} {m : ℕ} {θ : GPointMap S (m+1) (m+1)} (hθ : GInitMap θ)
    {F : S.Fn (m+1)} (hF : LastInv S W F) : LastInv S W (gpullFn θ F) := by
  intro x x' e he hin hlast h h'
  have hxs : (S.extendVF x).Le (S.extendVF (Fin.snoc x e)) := S.le_extendVF_of_mem _ _ (snoc_left_mem x e)
  have hθx : ∀ i, (θ.toFun x i).val ∈ (S.extendVF (Fin.snoc x e)).base.real := fun i => hxs.real (θ.mem x i)
  have B : (S.extendVF (Fin.snoc (θ.toFun x) e)).Le (S.extendVF (Fin.snoc x e)) :=
    S.le_extendVF_of_mem _ _ (snoc_mem _ e hθx (snoc_right_mem x e))
  have h1 : (S.extendVF (θ.toFun x)).Le (S.extendVF (Fin.snoc (θ.toFun x) e)) :=
    S.le_extendVF_of_mem _ _ (snoc_left_mem _ e)
  have hin' := hθ.init x x' hin
  have hlast' : θ.toFun x' (Fin.last (m+1)) = θ.toFun x (Fin.last (m+1)) - e := by
    rw [hθ.last, hθ.last, hlast]
  have h2 : (S.extendVF (θ.toFun x')).Le (S.extendVF (Fin.snoc (θ.toFun x) e)) := by
    apply S.le_extendVF_of_mem
    intro i
    cases i using Fin.lastCases with
    | last => rw [hlast']; exact sub_mem_base _ (snoc_left_mem _ e _) (snoc_right_mem _ e)
    | cast j => rw [hin' j]; exact snoc_left_mem _ e _
  have key := congrArg (krcExt B) (hF (θ.toFun x) (θ.toFun x') e he hin' hlast' h1 h2)
  calc krcExt h ((gpullFn θ F).value x)
      = krcExt h (krcExt (θ.le x) (F.value (θ.toFun x))) := congrArg _ (value_gpullFn _ _ x)
    _ = krcExt B (krcExt h1 (F.value (θ.toFun x))) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = krcExt B (krcExt h2 (F.value (θ.toFun x'))) := key
    _ = krcExt h' (krcExt (θ.le x') (F.value (θ.toFun x'))) := (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
    _ = _ := congrArg _ (value_gpullFn _ _ x').symm

theorem LastBound.gpull_init {γ : Values.Gamma (M := M)} {m : ℕ} {θ : GPointMap S (m+1) (m+1)} (hθ : GInitMap θ)
    {F : S.Fn (m+1)} (hF : LastBound γ F) : LastBound γ (gpullFn θ F) := fun x hx => by
  rw [value_gpullFn, hF (θ.toFun x) (by rw [hθ.last]; exact hx), map_zero]

/-! ### The point map `ψ(b, d) = (φ⁻¹(b), d)` -/

variable {m : ℕ} {X Y : GammaFun.GammaVFSet S.C S.Ξ S.hΞ m} (φ : GammaFun.GammaVFBijection S.C S.Ξ S.hΞ X Y)

/-- The first `m+1` coordinates. -/
def initPt (z : Fin (m+1+1) → VFType (M := M)) : Fin (m+1) → VFType (M := M) := fun i => z i.castSucc

theorem initPt_snoc (v : Fin (m+1) → VFType (M := M)) (d : VFType (M := M)) :
    initPt (Fin.snoc v d : Fin (m+1+1) → VFType (M := M)) = v := by
  funext i; exact Fin.snoc_castSucc (α := fun _ => VFType (M := M)) d v i

open Classical in
/-- `ψ(b, d) = (φ⁻¹(b), d)` for `b ∈ Y`, the identity otherwise. -/
def psiFun (z : Fin (m+1+1) → VFType (M := M)) : Fin (m+1+1) → VFType (M := M) :=
  if h : initPt z ∈ Y.set.carrier then
    Fin.snoc (φ.map.inverse φ.bijective ⟨initPt z, h⟩).val (z (Fin.last (m+1)))
  else z

theorem psiFun_of_mem {z : Fin (m+1+1) → VFType (M := M)} (h : initPt z ∈ Y.set.carrier) :
    psiFun φ z = Fin.snoc (φ.map.inverse φ.bijective ⟨initPt z, h⟩).val (z (Fin.last (m+1))) := by
  rw [psiFun, dif_pos h]

theorem psiFun_of_not_mem {z : Fin (m+1+1) → VFType (M := M)} (h : initPt z ∉ Y.set.carrier) :
    psiFun φ z = z := by
  rw [psiFun, dif_neg h]

theorem psi_pre (a : ℕ) (A' : Set (Point (M := M) (m+1+1) a)) (hA' : GammaSetDefinable S.base A') :
    GammaSetDefinable S.base {q : Point (M := M) (m+1+1) a | (psiFun φ q.1, q.2) ∈ A'} := by
  let L := gammaLogicInput S.base
  let fI := mixedCoordinatePointMap (Fin.castSucc : Fin (m+1) → Fin (m+1+1)) (Fin.elim0 : Fin 0 → Fin a) S.base.real
  let fL := mixedCoordinatePointMap (fun _ : Fin 1 => Fin.last (m+1)) (id : Fin a → Fin a) S.base.real
  have R1 := φ.gamma.preimage_maps fI fI
  have hfL := L.real_map_graph fL
  have R2 := L.comp_graph hfL (L.swap_graph hfL)
  have hG := R1.inter R2
  have P1 := L.image_graph (L.restrict_graph hA' hG)
  have hYpre := gamma_mixed_coordinate_preimage Y.gamma (Fin.castSucc : Fin (m+1) → Fin (m+1+1))
    (Fin.elim0 : Fin 0 → Fin a)
  have P2 := L.sdiff hA' hYpre
  convert L.union P1 P2 using 1
  ext q
  constructor
  · intro hq
    by_cases hY : initPt q.1 ∈ Y.set.carrier
    · have hq' : (psiFun φ q.1, q.2) ∈ A' := hq
      left
      let u := φ.map.inverse φ.bijective ⟨initPt q.1, hY⟩
      have hpsi : psiFun φ q.1 = Fin.snoc u.val (q.1 (Fin.last (m+1))) := psiFun_of_mem φ hY
      refine ⟨(psiFun φ q.1, q.2), hq', ⟨⟨u, ?_, ?_⟩, ?_⟩⟩
      · show u.val = initPt (psiFun φ q.1)
        rw [hpsi, initPt_snoc]
      · show (φ.map u).val = initPt q.1
        rw [Map.apply_inverse]
      · refine ⟨(fL ⟨q, Set.mem_univ _⟩).val, ⟨⟨_, Set.mem_univ _⟩, rfl, ?_⟩, ⟨⟨q, Set.mem_univ _⟩, rfl, rfl⟩⟩
        show ((psiFun φ q.1) ∘ (fun _ : Fin 1 => Fin.last (m+1)), q.2 ∘ id) =
          (q.1 ∘ (fun _ : Fin 1 => Fin.last (m+1)), q.2 ∘ id)
        refine Prod.ext (funext fun _ => ?_) rfl
        show psiFun φ q.1 (Fin.last (m+1)) = q.1 (Fin.last (m+1))
        rw [hpsi, Fin.snoc_last]
    · right
      have hq' : (psiFun φ q.1, q.2) ∈ A' := hq
      rw [psiFun_of_not_mem φ hY] at hq'
      exact ⟨hq', fun h => hY h⟩
  · rintro (⟨w, hw, ⟨⟨u, hu1, hu2⟩, ⟨z, ⟨a1, ha1, hz1⟩, ⟨a2, ha2, hz2⟩⟩⟩⟩ | ⟨hq, hnY⟩)
    · have hu1' : u.val = initPt w.1 := hu1
      have hu2' : (φ.map u).val = initPt q.1 := hu2
      have hz : (w.1 (Fin.last (m+1)), w.2) = (q.1 (Fin.last (m+1)), q.2) := by
        have h1 : (fL a1).val = (fL a2).val := hz1.trans hz2.symm
        change (a1.val.1 ∘ (fun _ : Fin 1 => Fin.last (m+1)), a1.val.2 ∘ id) =
          (a2.val.1 ∘ (fun _ : Fin 1 => Fin.last (m+1)), a2.val.2 ∘ id) at h1
        rw [ha1, ha2] at h1
        have h2 : (w.1 ∘ (fun _ : Fin 1 => Fin.last (m+1)), w.2 ∘ id).2 =
            (q.1 ∘ (fun _ : Fin 1 => Fin.last (m+1)), q.2 ∘ id).2 := congrArg Prod.snd h1
        exact Prod.ext (congrFun (congrArg Prod.fst h1) 0) h2
      have hY : initPt q.1 ∈ Y.set.carrier := by
        have := (φ.map u).property
        rw [hu2'] at this
        exact this
      have hinv : φ.map.inverse φ.bijective ⟨initPt q.1, hY⟩ = u := by
        have e : (⟨initPt q.1, hY⟩ : Y.set) = φ.map u := Subtype.ext hu2'.symm
        rw [e, Map.inverse_apply]
      have e2 : psiFun φ q.1 = w.1 := by
        rw [psiFun_of_mem φ hY, hinv]
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
          exact (congrArg Prod.fst hz).symm
        · rw [Fin.snoc_castSucc, hu1']
          rfl
      have e3 : q.2 = w.2 := (congrArg Prod.snd hz).symm
      show (psiFun φ q.1, q.2) ∈ A'
      rw [e2, e3]
      exact hw
    · show (psiFun φ q.1, q.2) ∈ A'
      rw [psiFun_of_not_mem φ (fun h => hnY h)]
      exact hq

theorem psi_mem (z : Fin (m+1+1) → VFType (M := M)) (i : Fin (m+1+1)) :
    (psiFun φ z i).val ∈ (S.extendVF z).base.real := by
  by_cases h : initPt z ∈ Y.set.carrier
  · rw [psiFun_of_mem φ h]
    have hle : (S.extendVF (initPt z)).Le (S.extendVF z) :=
      S.le_extendVF_of_mem _ _ (fun j => S.extendVF_contains z j.castSucc)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact S.extendVF_contains z _
    · rw [Fin.snoc_castSucc]; exact hle.real (S.preimg_mem φ ⟨initPt z, h⟩ j)
  · rw [psiFun_of_not_mem φ h]; exact S.extendVF_contains z i

/-- **`ψ` as a point map with `Γ`-definable preimages.** -/
def psiMap : GPointMap S (m+1) (m+1) := ⟨psiFun φ, psi_pre φ, psi_mem φ⟩

theorem psi_ginit : GInitMap (psiMap φ) where
  last x := by
    show psiFun φ x (Fin.last (m+1)) = x (Fin.last (m+1))
    by_cases h : initPt x ∈ Y.set.carrier
    · rw [psiFun_of_mem φ h, Fin.snoc_last]
    · rw [psiFun_of_not_mem φ h]
  init x x' hin i := by
    show psiFun φ x' i.castSucc = psiFun φ x i.castSucc
    have he : initPt x' = initPt x := funext hin
    by_cases h : initPt x ∈ Y.set.carrier
    · have h' : initPt x' ∈ Y.set.carrier := he ▸ h
      rw [psiFun_of_mem φ h, psiFun_of_mem φ h', Fin.snoc_castSucc, Fin.snoc_castSucc]
      have e : (⟨initPt x', h'⟩ : Y.set) = ⟨initPt x, h⟩ := Subtype.ext he
      rw [e]
    · have h' : initPt x' ∉ Y.set.carrier := he ▸ h
      rw [psiFun_of_not_mem φ h, psiFun_of_not_mem φ h']
      exact hin i

/-! ### The representative -/

/-- `X` as a set definable over `S`. -/
def xVF : VFSet S m := ⟨X.set.carrier, X.gamma⟩

/-- **The Jacobian factor** `b ↦ [c(b)⁻¹]₀` on `Y`, `0` off `Y`. -/
def jacFactor : S.Fn m := Fn.jacobian φ (indicator S (xVF (X := X)))

theorem jacFactor_value_mem (y : Y.set) :
    (jacFactor φ).value y.val = (S.extendVF y.val).rv0 (S.jacUnit φ y) := by
  refine (Fn.value_jacobian_mem φ _ y).trans ?_
  have h1 : (indicator S (xVF (X := X))).value (φ.map.inverse φ.bijective y).val = 1 :=
    value_indicator_mem S _ _ (φ.map.inverse φ.bijective y).property
  calc (S.extendVF y.val).rv0 (S.jacUnit φ y) *
        krcExt (S.le_preimg φ y) ((indicator S (xVF (X := X))).value (φ.map.inverse φ.bijective y).val)
      = (S.extendVF y.val).rv0 (S.jacUnit φ y) * krcExt (S.le_preimg φ y) 1 :=
        congrArg (fun t => (S.extendVF y.val).rv0 (S.jacUnit φ y) * krcExt (S.le_preimg φ y) t) h1
    _ = (S.extendVF y.val).rv0 (S.jacUnit φ y) := by rw [map_one, mul_one]

theorem jacFactor_value_not_mem (y : Fin (m+1) → VFType (M := M)) (hy : y ∉ Y.set.carrier) :
    (jacFactor φ).value y = 0 :=
  Fn.value_jacobian_not_mem φ _ y hy

/-- **The representative of `φ^jcb(f)`**: `(b, d) ↦ [c(b)⁻¹]₀ F(φ⁻¹(b), d)`. -/
def jacRep (F : S.Fn (m+1)) : S.Fn (m+1) := (jacFactor φ).pull (selInit S m) * gpullFn (psiMap φ) F

theorem jacRep_mem {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m) : jacRep φ F ∈ intRepSubmodule S m := by
  obtain ⟨hinv, γ, hγ⟩ := hF
  exact ⟨LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) (hinv.gpull_init (psi_ginit φ)),
    γ, lastBound_mul_left _ (hγ.gpull_init (psi_ginit φ))⟩

theorem LastInv.jacRep {F : S.Fn (m+1)} (hF : LastInv S OOset F) : LastInv S OOset (jacRep φ F) :=
  LastInv.mul (LastInv.pull_ignoreLast _ selInit_ignoreLast _) (hF.gpull_init (psi_ginit φ))

theorem jacRep_add (F G : S.Fn (m+1)) : jacRep φ (F + G) = jacRep φ F + jacRep φ G := by
  unfold jacRep; rw [gpullFn_add, mul_add]

theorem jacRep_smul (c : S.KRC) (F : S.Fn (m+1)) : jacRep φ (c • F) = c • jacRep φ F := by
  unfold jacRep; rw [gpullFn_smul, mul_smul_comm]

/-- **`φ^jcb` on `ifn(VF^{m+1})`.** -/
def jacIfn : Ifn S m →ₗ[S.KRC] Ifn S m :=
  (oInvSubmodule S m).mapQ (oInvSubmodule S m)
    { toFun := fun F => ⟨jacRep φ (F : S.Fn (m+1)), jacRep_mem φ F.2⟩
      map_add' := fun _ _ => Subtype.ext (jacRep_add φ _ _)
      map_smul' := fun c _ => Subtype.ext (jacRep_smul φ c _) }
    (fun _ hF => LastInv.jacRep φ hF)

theorem jacIfn_mk (F : intRepSubmodule S m) :
    jacIfn φ (Submodule.Quotient.mk F) = Submodule.Quotient.mk ⟨jacRep φ (F : S.Fn (m+1)), jacRep_mem φ F.2⟩ := rfl

end FourierSection3
