import FourierSection5.GammaHeadIntegral
import FourierSection5.RegularCoherence

/-!
# Definition 5.1 with `𝔡 ∈ fn(VFⁿ × Γ, KCC)`; regular predistributions as functions on `VFⁿ × Γ`

* `gamma_not_le_pair`, `gamma_ballCode`, `gamma_ballW`: the set `{(z, γ) : γ < v(θ(z)ᵢ)}` (for a point map
  `θ`, e.g. `θ(y, a, d) = y - a`) is definable with `γ` a coordinate (Section 2's `gammaCode`).
* `gHeadIter`, `fibre_gHeadIter`: iterated head integrals with `Γ`-parameters.
* `kerG f`: `K(y, a, d; γ) = 𝟙_{𝔬(0,γ)}(y - a) f(y, d)` on `VF^{2(m+1)+1} × Γ` (Section 2's `GFun.indicator`,
  `GFun.ofFn`), with fibre the kernel `regK` over `S⟨γ⟩` (`fibre_kerG`).
* `regG f = ∫_y K`: **the regular predistribution as a function on `VF^{m+1} × VF × Γ`**, with fibre `regRep`
  over every `S⟨γ⟩` (`fibre_regG`).
* `GPredist S m`: **Definition 5.1**: a predistribution (`Predist`) together with a function
  `G ∈ fn(VF^{m+1} × VF × Γ, KRC)` (the last `VF`-coordinate the `KCC`-variable) whose fibres are the
  representatives `𝔡_γ`. `regularG f hf`: the regular predistribution `𝔡_f`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier)
open FourierSection2 FourierSection2.Setting
open FourierSection3 FourierSection4

namespace FourierSection5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

theorem fin_append_zero {α : Type} (u : Fin 0 → α) (v : Fin 2 → α) (j : Fin (0+2)) :
    Fin.append u v j = v ⟨j.val, by omega⟩ := by
  have hu : u = Fin.elim0 := funext fun i => i.elim0
  subst hu
  rw [Fin.elim0_append]
  rfl

/-- `{p ∈ RV² : ¬ p₀ ≤ p₁}` is `Γ`-definable. -/
theorem gamma_not_le_pair {B : Base (M := M)} :
    GammaSetDefinable B {p : Point (M := M) 0 2 | ¬ iLe (p.2 0).val (p.2 1).val} := by
  have h := real_definableOverBase B (fun _ : Fin 2 => SortTag.rv) _ (not_le_pair_definable B.real)
  unfold GammaSetDefinable
  have hs : SpecialTransformations.Section5.gammaPointSort 0 2 = fun _ : Fin 2 => SortTag.rv := by
    funext j
    unfold SpecialTransformations.Section5.gammaPointSort
    rw [fin_append_zero]
  rw [hs]
  convert h using 1
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · unfold SpecialTransformations.Section5.gammaPointCode
      rw [fin_append_zero]
      exact (p.2 _).property
    · unfold SpecialTransformations.Section5.gammaPointCode
      rw [fin_append_zero, fin_append_zero]
      exact hp
  · rintro ⟨hz, hle⟩
    refine ⟨(Fin.elim0, fun i => ⟨z i, hz i⟩), hle, ?_⟩
    funext j
    unfold SpecialTransformations.Section5.gammaPointCode
    rw [fin_append_zero]

variable {S : Setting M}

/-- **`{(z, t) : vrv(t) < v(θ(z)ᵢ) for all i}` is `Γ`-definable over `S`** (as `¬ rv(θ(z)ᵢ) ≤ t`). -/
theorem gamma_ballCode {N m' : ℕ} (θ : S.VFPointMap N m') :
    GammaSetDefinable S.base {q : Point (M := M) (N+1) 1 | ∀ i : Fin (m'+1),
      ¬ iLe (CanonicalRV.encodedRv (θ.toFun q.1 i)).val (q.2 0).val} := by
  let L := gammaLogicInput S.base
  refine gamma_forall_fin_point (m'+1) _ (fun i => ?_)
  have hθ : GammaGraphDefinable S.base (fun (q : Point (M := M) (N+1) 1) (w : Point (M := M) (m'+1) 1) =>
      w = (θ.toFun q.1, q.2)) :=
    GammaGraphDefinable.congr (SpecialTransformations.Section9.GammaLift.gamma_global_map_graph (θ.map 1))
      (fun q w => by rw [θ.map_val]; exact eq_comm)
  have hc := SpecialTransformations.Section9.GammaLift.gamma_coordinate_graph (B := S.base) (n := m'+1) (m := 1)
    (fun _ : Fin 1 => i) (Fin.elim0 : Fin 0 → Fin 1)
  have hrv := SpecialTransformations.Section9.GammaLift.gamma_scalar_rv_graph (B := S.base) (M := M)
  have r₁ := L.comp_graph (L.comp_graph hθ hc) hrv
  have r₂ := SpecialTransformations.Section9.GammaLift.gamma_coordinate_graph (B := S.base) (n := N+1) (m := 1)
    (Fin.elim0 : Fin 0 → Fin (N+1)) (id : Fin 1 → Fin 1)
  have R := SpecialTransformations.Section9.GammaLift.gamma_pair_graph r₁ r₂
  have hP : GammaSetDefinable S.base {p : Point (M := M) (0+0) (1+1) | ¬ iLe (p.2 0).val (p.2 1).val} :=
    gamma_not_le_pair
  have h := L.image_graph (L.restrict_graph hP (L.swap_graph R))
  refine Eq.mpr (congrArg (GammaSetDefinable S.base) (Set.ext fun q => ?_)) h
  constructor
  · intro hq
    refine ⟨(Fin.elim0, Fin.append (fun _ : Fin 1 => CanonicalRV.encodedRv (θ.toFun q.1 i)) q.2), ?_, ?_, ?_⟩
    · show ¬ iLe (Fin.append (fun _ : Fin 1 => CanonicalRV.encodedRv (θ.toFun q.1 i)) q.2 (Fin.castAdd 1 0)).val
        (Fin.append (fun _ : Fin 1 => CanonicalRV.encodedRv (θ.toFun q.1 i)) q.2 (Fin.natAdd 1 0)).val
      rw [Fin.append_left, Fin.append_right]
      exact hq
    · exact ⟨_, ⟨_, rfl, rfl⟩, Prod.ext (funext fun j => j.elim0) (funext fun j => by
        show Fin.append (fun _ : Fin 1 => CanonicalRV.encodedRv (θ.toFun q.1 i)) q.2 (Fin.castAdd 1 j) = _
        rw [Fin.append_left]; rfl)⟩
    · exact Prod.ext (funext fun j => j.elim0) (funext fun j => by
        show Fin.append (fun _ : Fin 1 => CanonicalRV.encodedRv (θ.toFun q.1 i)) q.2 (Fin.natAdd 1 j) = _
        rw [Fin.append_right]; rfl)
  · rintro ⟨y, hy, ⟨w', ⟨w, hw, hw'⟩, hz⟩, h2⟩
    subst hw
    subst hw'
    have e1 := congrArg (fun z : Point (M := M) 0 1 => z.2 0) hz
    have e2 := congrArg (fun z : Point (M := M) 0 1 => z.2 0) h2
    simp only [Function.comp_apply] at e1 e2
    show ¬ iLe (CanonicalRV.encodedRv (θ.toFun q.1 i)).val (q.2 0).val
    have hy' : ¬ iLe (y.2 (Fin.castAdd 1 0)).val (y.2 (Fin.natAdd 1 0)).val := hy
    rw [e1, e2] at hy'
    exact hy'

/-- The set `{(z, γ) : γ < v(θ(z)ᵢ) for all i}` (with `θ(z) = y - a` the ball `𝔬(a, γ) ∋ y`). -/
def ballW {N m' : ℕ} (θ : S.VFPointMap N m') :
    Set ((Fin (N+1) → VFType (M := M)) × (Fin 1 → Values.Gamma (M := M))) :=
  {w | ∀ i, (w.2 0).val < vval (θ.toFun w.1 i)}

theorem gammaCode_ballW {N m' : ℕ} (θ : S.VFPointMap N m') :
    gammaCode (ballW θ) = {q : Point (M := M) (N+1) 1 | ∀ i : Fin (m'+1),
      ¬ iLe (CanonicalRV.encodedRv (θ.toFun q.1 i)).val (q.2 0).val} := by
  ext q
  constructor
  · rintro ⟨γ, hγ, hW⟩ i
    rw [← Values.vrv_le_iff, not_le, hγ 0]
    exact hW i
  · intro hq
    have h0 : (q.2 0).val ≠ iRVZero := by
      intro h0
      apply hq 0
      rw [← Values.vrv_le_iff, (Values.vrv_eq_infinity_iff (q.2 0)).mpr h0]
      exact Values.le_infinity _
    refine ⟨fun _ => Values.gammaOf (q.2 0) h0, fun i => ?_, fun i => ?_⟩
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi; rfl
    · have h := hq i
      rw [← Values.vrv_le_iff, not_le] at h
      exact h

theorem gamma_ballW {N m' : ℕ} (θ : S.VFPointMap N m') : GammaSetDefinable S.base (gammaCode (ballW θ)) := by
  rw [gammaCode_ballW]; exact gamma_ballCode θ

/-- Iterated head integrals with `Γ`-parameters. -/
def gHeadIter {p l : ℕ} : (j : ℕ) → S.GFun (p + j) l → S.GFun p l
  | 0, F => F
  | j+1, F => gHeadIter j (gHeadI F)

theorem fibre_gHeadIter {p l : ℕ} : ∀ (j : ℕ) (F : S.GFun (p + j) l) (γ : Fin l → Values.Gamma (M := M)),
    (gHeadIter j F).fibre γ = Fn.headIntegralIter j (F.fibre γ)
  | 0, _, _ => rfl
  | j+1, F, γ => (fibre_gHeadIter j (gHeadI F) γ).trans (congrArg (Fn.headIntegralIter j) (fibre_gHeadI F γ))

variable {m : ℕ}

/-- **The kernel of the regular predistribution with the radius a `Γ`-parameter**:
`K(y, a, d; γ) = 𝟙_{𝔬(0, γ)}(y - a) f(y, d)`. -/
def kerG (f : S.Fn (m+1)) : S.GFun ((m+1)+(m+1)) 1 :=
  GFun.indicator (ballW (diffPM S m)) (gamma_ballW _) * GFun.ofFn (f.pull (selYD S m))

theorem fibre_kerG (f : S.Fn (m+1)) (γ : Values.Gamma (M := M)) :
    (kerG f).fibre ![γ] = regK (extG S γ) γ (extG_contains S γ) (baseChangeFn (le_extG S γ) f) := by
  apply Fn.ext
  intro z
  rw [GFun.value_fibre, kerG, GFun.value_mul, regK_value]
  congr 1
  · by_cases hz : InPoly γ ((diffPM (extG S γ) m).toFun z)
    · rw [if_pos hz]
      exact GFun.value_indicator_mem _ _ (fun i => by have := hz i; rwa [sub_zero] at this)
    · rw [if_neg hz]
      exact GFun.value_indicator_not_mem _ _ (fun h => hz (fun i => by rw [sub_zero]; exact h i))
  · refine ((GFun.value_ofFn _ _ _).trans ?_).trans (congrArg _ (value_baseChangeFn _ _ _)).symm
    refine (congrArg _ (Fn.value_pull _ _ _)).trans ((krcExt_comp _ _ _).trans ?_)
    exact (krcExt_comp _ _ _).symm

/-- **The regular predistribution as a function on `VFⁿ × Γ`**: `(a, γ) ↦ ∫_{𝔬(a, γ)} f`. -/
def regG (f : S.Fn (m+1)) : S.GFun (m+1) 1 := gHeadIter (m+1) (kerG f)

theorem fibre_regG (f : S.Fn (m+1)) (γ : Values.Gamma (M := M)) :
    (regG f).fibre ![γ] = regRep (extG S γ) γ (extG_contains S γ) (baseChangeFn (le_extG S γ) f) :=
  (fibre_gHeadIter (m+1) (kerG f) ![γ]).trans (congrArg (Fn.headIntegralIter (m+1)) (fibre_kerG f γ))

variable (S) (m) in
/-- **Definition 5.1 with `𝔡 ∈ fn(VFⁿ × Γ, KCC)`**: a predistribution together with a function `G` on
`VF^{m+1} × VF × Γ` (the last `VF`-coordinate the variable of `KCC`) whose fibre over every `γ` is the
representative `𝔡_γ`. -/
structure GPredist extends Predist S m where
  G : S.GFun (m+1) 1
  fib : ∀ γ, toPredist.sl γ = G.fibre ![γ]

/-- **The regular predistribution `𝔡_f` as a function on `VFⁿ × Γ`.** -/
def regularG (f : S.Fn (m+1)) (hf : AlmostIntRep S f) : GPredist S m where
  toPredist := regular f hf
  G := regG f
  fib γ := (fibre_regG f γ).symm

theorem regularG_val (f : S.Fn (m+1)) (hf : AlmostIntRep S f) {T : Setting M} (h : S.Le T)
    (γ : Values.Gamma (M := M)) (hγ : γ ∈ T.base.gamma) (a : Fin (m+1) → VFType (M := M))
    (ha : ∀ i, (a i).val ∈ T.base.real) :
    (regularG f hf).val h γ hγ a ha = intBall T (hf.baseChange h) a ha γ hγ :=
  regular_val f hf h γ hγ a ha

end FourierSection5
