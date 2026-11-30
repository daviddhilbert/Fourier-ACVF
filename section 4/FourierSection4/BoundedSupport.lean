import FourierSection4.Schwartz

/-!
# Proposition 4.10: `f̂` has bounded support

At a definable point `b` (over `S⟨b⟩`): if `F` is an integrable representative vanishing outside a
polydisc and uniformly constant with radius `β` (`UnifConst`), and `v(bᵢ₀) < -β` for some `i₀`, then
`f̂(b) = 0` (`fourierAt_eq_zero`), conditional on `𝐨_β 𝐜_{-β} = 1` (`BallProductHyp`). With the
uniform radius of the definition, no averaging lemma is needed: on representatives,
`𝐨_β^{m+1} ∫_x F(x, d - x·b) = ∫_{(c,x)} 𝟙_{𝔬(0,β)}(c) F(x + c, d - (x + c)·b)`
`≡ ∫_{(c,x)} 𝟙_{𝔬(0,β)}(c) F(x, d - (x + c)·b)`, and the inner integral over `c` is `𝒪`-invariant
(translate `cᵢ₀` by `e/bᵢ₀`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "Γ∞" => Values.GammaTop (M := M)

variable {S : Setting M}

/-- The terms of `(u, v, d) ↦ (u, v, d - (u + v) · b)`. -/
def rhoTm {m : ℕ} (b : Fin (m+1) → VFType (M := M)) : Fin ((m+1)+(m+1)+1) → PTm M ((m+1)+(m+1)+1) :=
  Fin.lastCases
    (PTm.sub (PTm.proj (Fin.last _))
      (PTm.dot (m+1) (fun i => PTm.add (PTm.proj (idxX m i)) (PTm.proj (idxB m i))) (fun i => PTm.const (b i))))
    (fun k => PTm.proj k.castSucc)

/-- The terms of `(u, v, d) ↦ (u, d - (u + v) · b)`. -/
def th4Tm {m : ℕ} (b : Fin (m+1) → VFType (M := M)) : Fin (m+1+1) → PTm M ((m+1)+(m+1)+1) :=
  Fin.lastCases
    (PTm.sub (PTm.proj (Fin.last _))
      (PTm.dot (m+1) (fun i => PTm.add (PTm.proj (idxX m i)) (PTm.proj (idxB m i))) (fun i => PTm.const (b i))))
    (fun i => PTm.proj (idxX m i))

/-- The terms of `(u, v, d) ↦ (v, d - (v + u) · b)`. -/
def th5Tm {m : ℕ} (b : Fin (m+1) → VFType (M := M)) : Fin (m+1+1) → PTm M ((m+1)+(m+1)+1) :=
  Fin.lastCases
    (PTm.sub (PTm.proj (Fin.last _))
      (PTm.dot (m+1) (fun i => PTm.add (PTm.proj (idxB m i)) (PTm.proj (idxX m i))) (fun i => PTm.const (b i))))
    (fun i => PTm.proj (idxB m i))

theorem base_dot_add {Sx : Set M} (h0 : (0 : VFType (M := M)).val ∈ Sx) {m : ℕ} (b : Fin (m+1) → VFType (M := M))
    (hb : ∀ i, (b i).val ∈ Sx) (p q : Fin (m+1) → Fin ((m+1)+(m+1)+1)) :
    (PTm.sub (PTm.proj (Fin.last _))
      (PTm.dot (m+1) (fun i => PTm.add (PTm.proj (p i)) (PTm.proj (q i))) (fun i => PTm.const (b i)))).Base Sx :=
  ⟨trivial, PTm.base_dot h0 _ _ _ (fun _ => ⟨trivial, trivial⟩) hb⟩

variable (S) in
def rhoPM {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real) :
    S.VFPointMap ((m+1)+(m+1)) ((m+1)+(m+1)) :=
  ptmPointMap S (rhoTm b) (fun k => by
    cases k using Fin.lastCases with
    | last => rw [rhoTm, Fin.lastCases_last]; exact base_dot_add (zero_mem_base S) b hb _ _
    | cast k => rw [rhoTm, Fin.lastCases_castSucc]; exact trivial)

variable (S) in
def th4PM {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real) :
    S.VFPointMap ((m+1)+(m+1)) (m+1) :=
  ptmPointMap S (th4Tm b) (fun k => by
    cases k using Fin.lastCases with
    | last => rw [th4Tm, Fin.lastCases_last]; exact base_dot_add (zero_mem_base S) b hb _ _
    | cast k => rw [th4Tm, Fin.lastCases_castSucc]; exact trivial)

variable (S) in
def th5PM {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real) :
    S.VFPointMap ((m+1)+(m+1)) (m+1) :=
  ptmPointMap S (th5Tm b) (fun k => by
    cases k using Fin.lastCases with
    | last => rw [th5Tm, Fin.lastCases_last]; exact base_dot_add (zero_mem_base S) b hb _ _
    | cast k => rw [th5Tm, Fin.lastCases_castSucc]; exact trivial)

theorem rhoPM_castSucc {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (k : Fin ((m+1)+(m+1))) :
    (rhoPM S b hb).toFun z k.castSucc = z k.castSucc := by
  show (rhoTm b k.castSucc).eval z = _
  rw [rhoTm, Fin.lastCases_castSucc]; rfl

theorem rhoPM_last {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (rhoPM S b hb).toFun z (Fin.last _) = z (Fin.last _) - ∑ i, (z (idxX m i) + z (idxB m i)) * b i := by
  show (rhoTm b (Fin.last _)).eval z = _
  rw [rhoTm, Fin.lastCases_last]
  show z (Fin.last _) - (PTm.dot (m+1) _ _).eval z = _
  rw [PTm.eval_dot]; rfl

theorem th4PM_castSucc {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (th4PM S b hb).toFun z i.castSucc = z (idxX m i) := by
  show (th4Tm b i.castSucc).eval z = _
  rw [th4Tm, Fin.lastCases_castSucc]; rfl

theorem th4PM_last {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (th4PM S b hb).toFun z (Fin.last _) = z (Fin.last _) - ∑ i, (z (idxX m i) + z (idxB m i)) * b i := by
  show (th4Tm b (Fin.last _)).eval z = _
  rw [th4Tm, Fin.lastCases_last]
  show z (Fin.last _) - (PTm.dot (m+1) _ _).eval z = _
  rw [PTm.eval_dot]; rfl

theorem th5PM_castSucc {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (th5PM S b hb).toFun z i.castSucc = z (idxB m i) := by
  show (th5Tm b i.castSucc).eval z = _
  rw [th5Tm, Fin.lastCases_castSucc]; rfl

theorem th5PM_last {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (th5PM S b hb).toFun z (Fin.last _) = z (Fin.last _) - ∑ i, (z (idxB m i) + z (idxX m i)) * b i := by
  show (th5Tm b (Fin.last _)).eval z = _
  rw [th5Tm, Fin.lastCases_last]
  show z (Fin.last _) - (PTm.dot (m+1) _ _).eval z = _
  rw [PTm.eval_dot]; rfl

theorem addPM_castSucc {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (addPM S m).toFun z i.castSucc = z (idxX m i) + z (idxB m i) := by
  show (addTm m i.castSucc).eval z = _
  rw [addTm, Fin.lastCases_castSucc]; rfl

theorem addPM_last {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (addPM S m).toFun z (Fin.last _) = z (Fin.last _) := by
  show (addTm m (Fin.last _)).eval z = _
  rw [addTm, Fin.lastCases_last]; rfl

theorem projXDPM_castSucc {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (projXDPM S m).toFun z i.castSucc = z (idxX m i) := by
  show (projXDTm m i.castSucc).eval z = _
  rw [projXDTm, Fin.lastCases_castSucc]; rfl

theorem projXDPM_last {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (projXDPM S m).toFun z (Fin.last _) = z (Fin.last _) := by
  show (projXDTm m (Fin.last _)).eval z = _
  rw [projXDTm, Fin.lastCases_last]; rfl

theorem pull_sub' {k n : ℕ} (θ : S.VFPointMap k n) (f g : S.Fn n) : (f - g).pull θ = f.pull θ - g.pull θ := by
  have h := Fn.pull_add θ (f - g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-! ### Generic value lemmas -/

theorem pull_pull_congr {k k' m n : ℕ} (f : S.Fn n) (θ : S.VFPointMap m n) (ψ : S.VFPointMap k m)
    (θ' : S.VFPointMap k' n) (ψ' : S.VFPointMap k k') (h : ∀ z, θ.toFun (ψ.toFun z) = θ'.toFun (ψ'.toFun z)) :
    (f.pull θ).pull ψ = (f.pull θ').pull ψ' :=
  Fn.ext fun z => (Fn.value_pull ψ _ z).trans ((congrArg _ (Fn.value_pull θ f _)).trans
    ((krcExt_comp _ _ _).trans ((krcExt_value_congr S f (h z) _ _).trans
      ((krcExt_comp _ _ _).symm.trans ((congrArg _ (Fn.value_pull θ' f _)).symm.trans (Fn.value_pull ψ' _ z).symm)))))

/-- Values of `𝟙_{𝔬(0,β)}(σ₁ p) G(σ₂ p)` at two points, compared over a common setting. -/
theorem ind_mul_congr {k k' n m : ℕ} (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) (G : S.Fn n)
    (σ₁ : S.VFPointMap k m) (σ₂ : S.VFPointMap k n) (σ₁' : S.VFPointMap k' m) (σ₂' : S.VFPointMap k' n)
    (p : Fin (k+1) → VFType (M := M)) (p' : Fin (k'+1) → VFType (M := M)) {T : Setting M}
    (h : (S.extendVF p).Le T) (h' : (S.extendVF p').Le T)
    (e1 : InPoly β (σ₁.toFun p) ↔ InPoly β (σ₁'.toFun p')) (e2 : σ₂.toFun p = σ₂'.toFun p') :
    krcExt h (((ballPoly S β hβ).pull σ₁ * G.pull σ₂).value p) =
      krcExt h' (((ballPoly S β hβ).pull σ₁' * G.pull σ₂').value p') := by
  have v1 : ((ballPoly S β hβ).pull σ₁ * G.pull σ₂).value p =
      (if InPoly β (σ₁.toFun p) then 1 else 0) * krcExt (σ₂.le p) (G.value (σ₂.toFun p)) :=
    (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (ballPoly_pull_value β hβ _ _) (Fn.value_pull _ _ _))
  have v2 : ((ballPoly S β hβ).pull σ₁' * G.pull σ₂').value p' =
      (if InPoly β (σ₁'.toFun p') then 1 else 0) * krcExt (σ₂'.le p') (G.value (σ₂'.toFun p')) :=
    (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (ballPoly_pull_value β hβ _ _) (Fn.value_pull _ _ _))
  calc krcExt h (((ballPoly S β hβ).pull σ₁ * G.pull σ₂).value p)
      = krcExt h ((if InPoly β (σ₁.toFun p) then 1 else 0) * krcExt (σ₂.le p) (G.value (σ₂.toFun p))) :=
        congrArg _ v1
    _ = krcExt h (if InPoly β (σ₁.toFun p) then 1 else 0) * krcExt h (krcExt (σ₂.le p) (G.value (σ₂.toFun p))) :=
        map_mul _ _ _
    _ = (if InPoly β (σ₁.toFun p) then (1 : T.KRC) else 0) *
          krcExt (FourierSection3.Le.trans' (σ₂.le p) h) (G.value (σ₂.toFun p)) :=
        congrArg₂ (· * ·) (krcExt_ite_one _ _) (krcExt_comp _ _ _)
    _ = (if InPoly β (σ₁'.toFun p') then (1 : T.KRC) else 0) *
          krcExt (FourierSection3.Le.trans' (σ₂'.le p') h') (G.value (σ₂'.toFun p')) :=
        congrArg₂ (· * ·) (if_congr e1 rfl rfl) (krcExt_value_congr S G e2 _ _)
    _ = krcExt h' (if InPoly β (σ₁'.toFun p') then 1 else 0) *
          krcExt h' (krcExt (σ₂'.le p') (G.value (σ₂'.toFun p'))) :=
        congrArg₂ (· * ·) (krcExt_ite_one _ _).symm (krcExt_comp _ _ _).symm
    _ = krcExt h' ((if InPoly β (σ₁'.toFun p') then 1 else 0) * krcExt (σ₂'.le p') (G.value (σ₂'.toFun p'))) :=
        (map_mul _ _ _).symm
    _ = _ := congrArg _ v2.symm

/-! ### The steps -/

theorem selXB_eq {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (selPointMap S (selXB m)).toFun z = fun i => z (idxB m i) := funext fun i => selXB_apply z i

theorem headBlock_eq {m : ℕ} (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (selPointMap S (headBlock (m+1) m)).toFun z = fun i => z (idxX m i) := funext fun i => selHead_apply z i

/-- `∫_c 𝟙_{𝔬(0,β)}(c) G(x, d) = 𝐨_β^{m+1} G(x, d)`. -/
theorem hII_J1 {m : ℕ} (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) (G : S.Fn (m+1)) :
    Fn.headIntegralIter (m+1) ((ballPoly S β hβ).pull (selPointMap S (headBlock (m+1) m)) *
      G.pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1))))) = S.oBall hβ ^ (m+1) • G := by
  rw [headIntegralIter_mul_sel, headIntegralIter_pull_head, pull_selId, integral_ballPoly, smul_mul_assoc, one_mul]

theorem J1_swap {m : ℕ} (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) (G : S.Fn (m+1)) :
    ((ballPoly S β hβ).pull (selPointMap S (headBlock (m+1) m)) *
      G.pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1))))).pull
        (permPointMap S (liftPerm (blockSwap m))) =
      (ballPoly S β hβ).pull (selPointMap S (selXB m)) * G.pull (projXDPM S m) := by
  rw [Fn.pull_mul]
  congr 1
  · refine pull_pull_eq' _ _ _ _ (fun z => ?_)
    rw [headBlock_eq, selXB_eq]
    funext i
    exact blockSwap_X z i
  · refine pull_pull_eq' _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [projXDPM_last]
      show (z ∘ liftPerm (blockSwap m)) (shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1)) (Fin.last _)) = _
      have e : shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1)) (Fin.last _) = Fin.last _ := by
        ext; simp [shiftIdx]
      rw [e]
      exact blockSwap_last z
    | cast i =>
      rw [projXDPM_castSucc]
      show (z ∘ liftPerm (blockSwap m)) (shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1)) i.castSucc) = _
      have e : shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1)) i.castSucc = idxB m i := by
        ext; simp [shiftIdx, idxB]; omega
      rw [e, blockSwap_B]

theorem J4_swap {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) (F : S.Fn (m+1)) :
    ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * F.pull (th4PM S b hb)).pull
        (permPointMap S (liftPerm (blockSwap m))) =
      (ballPoly S β hβ).pull (selPointMap S (headBlock (m+1) m)) * F.pull (th5PM S b hb) := by
  rw [Fn.pull_mul]
  congr 1
  · refine pull_pull_eq' _ _ _ _ (fun z => ?_)
    rw [headBlock_eq, selXB_eq]
    funext i
    exact blockSwap_B z i
  · refine pull_pull_eq' _ _ _ _ (fun z => ?_)
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [th4PM_last, th5PM_last]
      show (z ∘ liftPerm (blockSwap m)) (Fin.last _) -
        ∑ i, ((z ∘ liftPerm (blockSwap m)) (idxX m i) + (z ∘ liftPerm (blockSwap m)) (idxB m i)) * b i = _
      simp only [blockSwap_X, blockSwap_B, blockSwap_last]
    | cast i =>
      rw [th4PM_castSucc, th5PM_castSucc]
      exact blockSwap_X z i

/-- `J₃ - J₄` is the pull-back of the uniform-constancy function along `(x, c, d) ↦ (x, c, d - (x+c)·b)`. -/
theorem J3_sub_J4 {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) (F : S.Fn (m+1)) :
    ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (F.pull (addPM S m) - F.pull (projXDPM S m))).pull
        (rhoPM S b hb) =
      (ballPoly S β hβ).pull (selPointMap S (selXB m)) * (twistRep S b hb F).pull (addPM S m) -
        (ballPoly S β hβ).pull (selPointMap S (selXB m)) * F.pull (th4PM S b hb) := by
  have hρB : ∀ (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)),
      (rhoPM S b hb).toFun z (idxB m i) = z (idxB m i) := fun z i => by rw [idxB_eq, rhoPM_castSucc]
  have hρX : ∀ (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)),
      (rhoPM S b hb).toFun z (idxX m i) = z (idxX m i) := fun z i => by rw [idxX_eq, rhoPM_castSucc]
  rw [Fn.pull_mul, pull_sub', ← mul_sub]
  congr 1
  · refine pull_pull_eq' _ _ _ _ (fun z => ?_)
    rw [selXB_eq, selXB_eq]
    funext i
    exact hρB z i
  · congr 1
    · refine pull_pull_congr F _ _ _ _ (fun z => ?_)
      funext k
      cases k using Fin.lastCases with
      | last =>
        rw [addPM_last, rhoPM_last, twistPM_last, addPM_last]
        simp only [addPM_castSucc]
      | cast i =>
        rw [addPM_castSucc, twistPM_castSucc, addPM_castSucc]
        exact congrArg₂ (· + ·) (hρX z i) (hρB z i)
    · refine pull_pull_eq' _ _ _ _ (fun z => ?_)
      funext k
      cases k using Fin.lastCases with
      | last => rw [projXDPM_last, rhoPM_last, th4PM_last]
      | cast i => rw [projXDPM_castSucc, th4PM_castSucc]; exact hρX z i

theorem rhoPM_shift {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (x x' : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (e : VFType (M := M))
    (hin : ∀ i : Fin ((m+1)+(m+1)), x' i.castSucc = x i.castSucc) (hlast : x' (Fin.last _) = x (Fin.last _) - e) :
    (∀ i : Fin ((m+1)+(m+1)), (rhoPM S b hb).toFun x' i.castSucc = (rhoPM S b hb).toFun x i.castSucc) ∧
      (rhoPM S b hb).toFun x' (Fin.last _) = (rhoPM S b hb).toFun x (Fin.last _) - e := by
  have hX : ∀ i, x' (idxX m i) = x (idxX m i) := fun i => by rw [idxX_eq]; exact hin _
  have hB : ∀ i, x' (idxB m i) = x (idxB m i) := fun i => by rw [idxB_eq]; exact hin _
  refine ⟨fun i => by rw [rhoPM_castSucc, rhoPM_castSucc, hin], ?_⟩
  rw [rhoPM_last, rhoPM_last, hlast]
  simp only [hX, hB]
  ring

/-- The translation `x ↦ x + c` of the integrated block (by the tail coordinates `c`). -/
theorem hII_J2_J3 {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) (F : S.Fn (m+1)) :
    Fn.headIntegralIter (m+1) ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (twistRep S b hb F).pull (projXDPM S m)) =
      Fn.headIntegralIter (m+1) ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (twistRep S b hb F).pull (addPM S m)) := by
  refine headIntegralIter_eq_of_shift (P := m+1) (j := m) _ _ (fun t i => t i.castSucc)
    (fun t i => S.extendVF_contains t _) ?_
  intro t z h h'
  refine ind_mul_congr β hβ _ _ _ _ _ _ _ h h' ?_ ?_
  · rw [selXB_eq, selXB_eq]
    simp only [appendPt_idxB]
  · funext k
    cases k using Fin.lastCases with
    | last => rw [projXDPM_last, addPM_last, appendPt_last, appendPt_last]
    | cast i =>
      rw [projXDPM_castSucc, addPM_castSucc, appendPt_idxX, appendPt_idxX, appendPt_idxB]
      simp [subVec]

/-- **The inner integral over `c` represents `0`** when `v(bᵢ₀) < -β`. -/
theorem J5_ooInv {m : ℕ} (b : Fin (m+1) → VFType (M := M)) (hb : ∀ i, (b i).val ∈ S.base.real)
    (β : Values.Gamma (M := M)) (hβ : β ∈ S.base.gamma) (F : S.Fn (m+1)) (i₀ : Fin (m+1))
    (hi₀ : vval (b i₀) < β⁻¹.val) :
    LastInv S OOset (Fn.headIntegralIter (m+1)
      ((ballPoly S β hβ).pull (selPointMap S (headBlock (m+1) m)) * F.pull (th5PM S b hb))) := by
  have hb0 : b i₀ ≠ 0 := by
    intro h0
    rw [h0, vval_zero] at hi₀
    exact (not_lt.mpr (le_vval_zero _)) (by rw [← vval_zero (M := M)] at hi₀; exact hi₀)
  refine LastInv.headIntegralIter_of_shift (P := m+1) (j := m) _ ?_
  intro t t' e he h1 h2
  let c : Fin (m+1) → VFType (M := M) := fun j => if j = i₀ then e * (b i₀)⁻¹ else 0
  have hc : ∀ j, (c j).val ∈ (S.extendVF (Fin.snoc t e)).base.real := fun j => by
    show (if j = i₀ then e * (b i₀)⁻¹ else 0).val ∈ _
    split_ifs
    · exact mul_mem_base _ (snoc_right_mem' t e) (inv_mem_base _ ((S.le_extendVF _).real (hb i₀)))
    · exact zero_mem_base _
  have hcβ : ∀ j, β.val < vval (c j) := fun j => by
    show β.val < vval (if j = i₀ then e * (b i₀)⁻¹ else 0)
    split_ifs
    · rw [vval_mul, vval_inv]
      refine lt_of_lt_of_le (lt_vval_inv hi₀) ?_
      have := mul_le_mul_left ((mem_OOset_iff e).mp he) (vval (b i₀))⁻¹
      rwa [one_mul] at this
    · rw [vval_zero]; exact SpecialTransformations.Section9.value_lt_infinity (gamma_val_ne_zero β)
  have hce : ∑ j, c j * b j = e := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by simp [c, hj]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [c, if_pos rfl]
    field_simp
  refine ⟨c, hc, fun z h h' => ind_mul_congr β hβ _ _ _ _ _ _ _ h h' ?_ ?_⟩
  · rw [headBlock_eq, headBlock_eq]
    simp only [appendPt_idxX]
    show InPoly β z ↔ InPoly β (subVec z c)
    constructor
    · intro hz j
      have := hz j; rw [sub_zero] at this ⊢
      exact lt_vval_sub this (hcβ j)
    · intro hz j
      have := hz j; rw [sub_zero] at this ⊢
      have e' : z j = subVec z c j + c j := by simp [subVec]
      rw [e']; exact lt_vval_add this (hcβ j)
  · funext k
    cases k using Fin.lastCases with
    | last =>
      rw [th5PM_last, th5PM_last, appendPt_last, appendPt_last, h2]
      simp only [appendPt_idxX, appendPt_idxB, h1, subVec, add_sub, sub_mul, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, hce]
      ring
    | cast i => rw [th5PM_castSucc, th5PM_castSucc, appendPt_idxB, appendPt_idxB, h1]

/-- **Proposition 4.10, first half, at a definable point**: if `f` is uniformly constant with radius
`β` and `v(bᵢ₀) < -β`, then `f̂(b) = 0`. Conditional on `𝐨_γ 𝐜_{-γ} = 1` (`BallProductHyp`). -/
theorem fourierAt_eq_zero (hR : BallProductHyp M) {m : ℕ} (b : Fin (m+1) → VFType (M := M))
    (hb : ∀ i, (b i).val ∈ S.base.real) {F : S.Fn (m+1)} (hF : F ∈ intRepSubmodule S m)
    {α : Values.Gamma (M := M)} (hFX : XBound S α F) {β : Values.Gamma (M := M)} (hβ : β ∈ S.base.gamma)
    (hUC : UnifConst S β hβ F) (i₀ : Fin (m+1)) (hi₀ : vval (b i₀) < β⁻¹.val) :
    fourierAt b hb hF hFX = 0 := by
  have hJ3 : (ballPoly S β hβ).pull (selPointMap S (selXB m)) * (twistRep S b hb F).pull (addPM S m) =
      (ballPoly S β hβ).pull (selPointMap S (selXB m)) * F.pull (th4PM S b hb) +
        ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (F.pull (addPM S m) - F.pull (projXDPM S m))).pull
          (rhoPM S b hb) := by
    rw [J3_sub_J4]; abel
  have hJ4 : lebIter (m+1) (Fn.headIntegralIter (m+1)
      ((ballPoly S β hβ).pull (selPointMap S (selXB m)) * F.pull (th4PM S b hb))) =
      lebIter (m+1) (Fn.headIntegralIter (m+1)
        ((ballPoly S β hβ).pull (selPointMap S (headBlock (m+1) m)) * F.pull (th5PM S b hb))) := by
    rw [← lebIter_headIntegralIter (p := m+1) (m+1), ← lebIter_headIntegralIter (p := m+1) (m+1), ← J4_swap]
    exact (lebIter_pull_perm (m := (m+1)+m) (blockSwap m) _).symm
  have hA : S.oBall hβ ^ (m+1) • lebIter (m+1) (twistRep S b hb F) =
      lebIter (m+1) (Fn.headIntegralIter (m+1)
        ((ballPoly S β hβ).pull (selPointMap S (headBlock (m+1) m)) * F.pull (th5PM S b hb))) +
      lebIter (m+1) (Fn.headIntegralIter (m+1)
        (((ballPoly S β hβ).pull (selPointMap S (selXB m)) * (F.pull (addPM S m) - F.pull (projXDPM S m))).pull
          (rhoPM S b hb))) := by
    calc S.oBall hβ ^ (m+1) • lebIter (m+1) (twistRep S b hb F)
        = lebIter (m+1) (S.oBall hβ ^ (m+1) • twistRep S b hb F) := (lebIter_smul _ _ _).symm
      _ = lebIter (m+1) (Fn.headIntegralIter (m+1) ((ballPoly S β hβ).pull (selPointMap S (headBlock (m+1) m)) * (twistRep S b hb F).pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1)))))) := by rw [hII_J1]
      _ = lebIter ((m+1)+(m+1)) ((ballPoly S β hβ).pull (selPointMap S (headBlock (m+1) m)) * (twistRep S b hb F).pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1))))) := (lebIter_headIntegralIter (p := m+1) (m+1) _).symm
      _ = lebIter ((m+1)+(m+1)) (((ballPoly S β hβ).pull (selPointMap S (headBlock (m+1) m)) * (twistRep S b hb F).pull (selPointMap S (shiftIdx (m+1) (id : Fin (m+1+1) → Fin (m+1+1))))).pull (permPointMap S (liftPerm (blockSwap m)))) :=
          (lebIter_pull_perm (m := (m+1)+m) (blockSwap m) _).symm
      _ = lebIter ((m+1)+(m+1)) ((ballPoly S β hβ).pull (selPointMap S (selXB m)) *
            (twistRep S b hb F).pull (projXDPM S m)) := by rw [J1_swap]
      _ = lebIter (m+1) (Fn.headIntegralIter (m+1) ((ballPoly S β hβ).pull (selPointMap S (selXB m)) *
            (twistRep S b hb F).pull (projXDPM S m))) := lebIter_headIntegralIter (p := m+1) (m+1) _
      _ = _ := by rw [hII_J2_J3, hJ3, Fn.headIntegralIter_add, lebIter_add, hJ4]
  have hinv : LastInv S OOset (S.oBall hβ ^ (m+1) • lebIter (m+1) (twistRep S b hb F)) := by
    rw [hA]
    exact LastInv.add (J5_ooInv b hb β hβ F i₀ hi₀).lebIter
      (LastInv.headIntegralIter (m+1) (LastInv.pull_shift _ (rhoPM_shift b hb) hUC)).lebIter
  have hunit : S.cBall (S.gamma_inv_mem hβ) ^ (m+1) * S.oBall hβ ^ (m+1) = 1 := by
    rw [← mul_pow, mul_comm, hR S β hβ (S.gamma_inv_mem hβ), one_pow]
  have hleb : LastInv S OOset (lebIter (m+1) (twistRep S b hb F)) := by
    have := hinv.smul (S.cBall (S.gamma_inv_mem hβ) ^ (m+1))
    rwa [smul_smul, hunit, one_smul] at this
  unfold fourierAt
  rw [kccMk_eq_zero_iff]
  exact ⟨hleb, (fourierAtRep b hb hF hFX).2.2⟩

/-- **Proposition 4.10, second half, in the form of Definition 4.7**: `f̂` is uniformly constant with
radius `-α` when `F` vanishes outside `𝔬(0, α)`. -/
theorem unifConst_fourierRep {m : ℕ} {F : S.Fn (m+1)} (hF : LastInv S MMset F) {α : Values.Gamma (M := M)}
    (hFX : XBound S α F) (hα' : α⁻¹ ∈ S.base.gamma) : UnifConst S α⁻¹ hα' (fourierRep S F) := by
  have h0 : (ballPoly S α⁻¹ hα').pull (selPointMap S (selXB m)) *
      ((fourierRep S F).pull (addPM S m) - (fourierRep S F).pull (projXDPM S m)) = 0 := by
    apply Fn.ext
    intro z
    have hv : ((ballPoly S α⁻¹ hα').pull (selPointMap S (selXB m)) *
        ((fourierRep S F).pull (addPM S m) - (fourierRep S F).pull (projXDPM S m))).value z =
        (if InPoly α⁻¹ ((selPointMap S (selXB m)).toFun z) then 1 else 0) *
          (krcExt ((addPM S m).le z) ((fourierRep S F).value ((addPM S m).toFun z)) -
            krcExt ((projXDPM S m).le z) ((fourierRep S F).value ((projXDPM S m).toFun z))) :=
      (Fn.value_mul _ _ _).trans (congrArg₂ (· * ·) (ballPoly_pull_value _ _ _ _)
        ((value_sub' S _ _ z).trans (congrArg₂ (· - ·) (Fn.value_pull _ _ _) (Fn.value_pull _ _ _))))
    refine hv.trans (Eq.trans ?_ (Fn.value_zero z).symm)
    by_cases hc : InPoly α⁻¹ ((selPointMap S (selXB m)).toFun z)
    · have hd : (addPM S m).toFun z (Fin.last _) = (projXDPM S m).toFun z (Fin.last _) := by
        rw [addPM_last, projXDPM_last]
      have hb : ∀ i : Fin (m+1), α⁻¹.val ≤ vval ((addPM S m).toFun z i.castSucc - (projXDPM S m).toFun z i.castSucc) :=
        fun i => by
          rw [addPM_castSucc, projXDPM_castSucc, add_sub_cancel_left]
          have := hc i
          rw [selXB_apply, sub_zero] at this
          exact le_of_lt this
      have key := fourierRep_const hF hFX ((projXDPM S m).toFun z) ((addPM S m).toFun z) hd hb
        ((projXDPM S m).le z) ((addPM S m).le z)
      rw [key, sub_self, mul_zero]
    · have e1 : (if InPoly α⁻¹ ((selPointMap S (selXB m)).toFun z) then (1 : (S.extendVF z).KRC) else 0) = 0 :=
        if_neg hc
      exact (congrArg (· * _) e1).trans (zero_mul _)
  exact (congrArg (LastInv S OOset) h0).mpr (lastInv_zero _)

end FourierSection4
