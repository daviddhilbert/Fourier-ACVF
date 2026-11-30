import FourierSection4.ConvolutionFormula

/-!
# Fourier inversion: rearranging the double transform

For `a` definable and `H = 𝟙_{𝔬(0,δ)}(b) F̂(b, d)` (the transform cut to a polydisc), the
representative of `f̂̂(-a)` is `leb_b H(b, d + a · b)`. This module rewrites it as one `leb` over the
two blocks:

* `twistRep_neg_fourierCut`: `H(b, d + a · b) = ∫_x L(x, b, d)` with
  `L(x, b, d) = F(x, d - b · (x - a)) 𝟙_{𝔬(0,δ)}(b)`;
* `lebIter_twist_fourierCut`: `leb_b H(b, d + a · b) = leb_x ∫_b L₂(b, x, d)` with `L₂` the same
  function in the coordinates `(b, x, d)` (a permutation of the integrated blocks).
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

/-! ### Point maps on `VF^{m+1} × VF^{m+1} × VF` -/

/-- The terms of `(x, b, d) ↦ (x, b, d + b · a)`, the lift of `twistPM (-a)`. -/
def liftNegTm {m : ℕ} (a : Fin (m+1) → VFType (M := M)) : Fin ((m+1)+(m+1)+1) → PTm M ((m+1)+(m+1)+1) :=
  Fin.lastCases
    (PTm.sub (PTm.proj (Fin.last _)) (PTm.dot (m+1) (fun i => PTm.proj (idxB m i)) (fun i => PTm.const (-a i))))
    (fun k => PTm.proj k.castSucc)

/-- The terms of `(u, v, d) ↦ (u, d - v · (-a) - u · v)`: with `(u, v) = (x, b)` this is
`(x, d - b · (x - a))`. -/
def psiTm {m : ℕ} (a : Fin (m+1) → VFType (M := M)) : Fin (m+1+1) → PTm M ((m+1)+(m+1)+1) :=
  Fin.lastCases
    (PTm.sub (PTm.sub (PTm.proj (Fin.last _)) (PTm.dot (m+1) (fun i => PTm.proj (idxB m i)) (fun i => PTm.const (-a i))))
      (PTm.dot (m+1) (fun i => PTm.proj (idxX m i)) (fun i => PTm.proj (idxB m i))))
    (fun i => PTm.proj (idxX m i))

/-- The terms of `(u, v, d) ↦ (v, d - u · (-a) - v · u)`: with `(u, v) = (b, x)` this is
`(x, d - b · (x - a))`. -/
def psi2Tm {m : ℕ} (a : Fin (m+1) → VFType (M := M)) : Fin (m+1+1) → PTm M ((m+1)+(m+1)+1) :=
  Fin.lastCases
    (PTm.sub (PTm.sub (PTm.proj (Fin.last _)) (PTm.dot (m+1) (fun i => PTm.proj (idxX m i)) (fun i => PTm.const (-a i))))
      (PTm.dot (m+1) (fun i => PTm.proj (idxB m i)) (fun i => PTm.proj (idxX m i))))
    (fun i => PTm.proj (idxB m i))

theorem neg_mem_base' {T : Setting M} {m : ℕ} {a : Fin (m+1) → VFType (M := M)} (ha : ∀ i, (a i).val ∈ T.base.real) :
    ∀ i, (-a i).val ∈ T.base.real := fun i => neg_mem_base T (ha i)

theorem liftNegTm_base {Sx : Set M} (h0 : (0 : VFType (M := M)).val ∈ Sx) {m : ℕ}
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (-a i).val ∈ Sx) : ∀ k, (liftNegTm a k).Base Sx := by
  intro k
  cases k using Fin.lastCases with
  | last => rw [liftNegTm, Fin.lastCases_last]; exact ⟨trivial, PTm.base_dot h0 _ _ _ (fun _ => trivial) ha⟩
  | cast k => rw [liftNegTm, Fin.lastCases_castSucc]; exact trivial

theorem psiTm_base {Sx : Set M} (h0 : (0 : VFType (M := M)).val ∈ Sx) {m : ℕ}
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (-a i).val ∈ Sx) : ∀ k, (psiTm a k).Base Sx := by
  intro k
  cases k using Fin.lastCases with
  | last =>
    rw [psiTm, Fin.lastCases_last]
    exact ⟨⟨trivial, PTm.base_dot h0 _ _ _ (fun _ => trivial) ha⟩,
      PTm.base_dot h0 _ _ _ (fun _ => trivial) (fun _ => trivial)⟩
  | cast k => rw [psiTm, Fin.lastCases_castSucc]; exact trivial

theorem psi2Tm_base {Sx : Set M} (h0 : (0 : VFType (M := M)).val ∈ Sx) {m : ℕ}
    (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (-a i).val ∈ Sx) : ∀ k, (psi2Tm a k).Base Sx := by
  intro k
  cases k using Fin.lastCases with
  | last =>
    rw [psi2Tm, Fin.lastCases_last]
    exact ⟨⟨trivial, PTm.base_dot h0 _ _ _ (fun _ => trivial) ha⟩,
      PTm.base_dot h0 _ _ _ (fun _ => trivial) (fun _ => trivial)⟩
  | cast k => rw [psi2Tm, Fin.lastCases_castSucc]; exact trivial

variable (S) in
def liftNegPM {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real) :
    S.VFPointMap ((m+1)+(m+1)) ((m+1)+(m+1)) :=
  ptmPointMap S (liftNegTm a) (liftNegTm_base (zero_mem_base S) a (neg_mem_base' ha))

variable (S) in
def psiPM {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real) :
    S.VFPointMap ((m+1)+(m+1)) (m+1) :=
  ptmPointMap S (psiTm a) (psiTm_base (zero_mem_base S) a (neg_mem_base' ha))

variable (S) in
def psi2PM {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real) :
    S.VFPointMap ((m+1)+(m+1)) (m+1) :=
  ptmPointMap S (psi2Tm a) (psi2Tm_base (zero_mem_base S) a (neg_mem_base' ha))

theorem liftNegPM_castSucc {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (k : Fin ((m+1)+(m+1))) :
    (liftNegPM S a ha).toFun z k.castSucc = z k.castSucc := by
  show (liftNegTm a k.castSucc).eval z = _
  rw [liftNegTm, Fin.lastCases_castSucc]; rfl

theorem liftNegPM_last {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (liftNegPM S a ha).toFun z (Fin.last _) = z (Fin.last _) - ∑ i, z (idxB m i) * (-a i) := by
  show (liftNegTm a (Fin.last _)).eval z = _
  rw [liftNegTm, Fin.lastCases_last]
  show z (Fin.last _) - (PTm.dot (m+1) _ _).eval z = _
  rw [PTm.eval_dot]; rfl

theorem psiPM_castSucc {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (psiPM S a ha).toFun z i.castSucc = z (idxX m i) := by
  show (psiTm a i.castSucc).eval z = _
  rw [psiTm, Fin.lastCases_castSucc]; rfl

theorem psiPM_last {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (psiPM S a ha).toFun z (Fin.last _) =
      z (Fin.last _) - ∑ i, z (idxB m i) * (-a i) - ∑ i, z (idxX m i) * z (idxB m i) := by
  show (psiTm a (Fin.last _)).eval z = _
  rw [psiTm, Fin.lastCases_last]
  show z (Fin.last _) - (PTm.dot (m+1) _ _).eval z - (PTm.dot (m+1) _ _).eval z = _
  rw [PTm.eval_dot, PTm.eval_dot]; rfl

theorem psi2PM_castSucc {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) (i : Fin (m+1)) :
    (psi2PM S a ha).toFun z i.castSucc = z (idxB m i) := by
  show (psi2Tm a i.castSucc).eval z = _
  rw [psi2Tm, Fin.lastCases_castSucc]; rfl

theorem psi2PM_last {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (psi2PM S a ha).toFun z (Fin.last _) =
      z (Fin.last _) - ∑ i, z (idxX m i) * (-a i) - ∑ i, z (idxB m i) * z (idxX m i) := by
  show (psi2Tm a (Fin.last _)).eval z = _
  rw [psi2Tm, Fin.lastCases_last]
  show z (Fin.last _) - (PTm.dot (m+1) _ _).eval z - (PTm.dot (m+1) _ _).eval z = _
  rw [PTm.eval_dot, PTm.eval_dot]; rfl

/-- `ψ₂(b, x, d) = (x, d - b · (x - a))`. -/
theorem psi2PM_last' {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (psi2PM S a ha).toFun z (Fin.last _) = z (Fin.last _) - ∑ i, z (idxX m i) * (z (idxB m i) - a i) := by
  rw [psi2PM_last]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  have e : ∑ i, z (idxB m i) * z (idxX m i) = ∑ i, z (idxX m i) * z (idxB m i) :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [e]; ring

/-! ### Step 1: the twisted cut-off transform is a head integral -/

theorem liftNeg_appendPt {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin (m+1) → VFType (M := M)) (t : Fin (m+1+1) → VFType (M := M)) :
    (liftNegPM S a ha).toFun (appendPt (appendArity (m+1) m) z t) =
      appendPt (appendArity (m+1) m) z ((twistPM S (fun i => -a i) (neg_mem_base' ha)).toFun t) := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [liftNegPM_last, appendPt_last, appendPt_last, twistPM_last]
    simp only [appendPt_idxB]
  | cast k =>
    rw [liftNegPM_castSucc]
    by_cases hk : k.val < m+1
    · rw [appendPt_lt _ _ _ _ (show (Fin.castSucc k).val < m+1 from hk),
        appendPt_lt _ _ _ _ (show (Fin.castSucc k).val < m+1 from hk)]
    · rw [appendPt_ge _ _ _ _ (show ¬ (Fin.castSucc k).val < m+1 from hk),
        appendPt_ge _ _ _ _ (show ¬ (Fin.castSucc k).val < m+1 from hk)]
      have hk' : k.val < (m+1)+(m+1) := k.isLt
      have e : (⟨(Fin.castSucc k).val - (m+1), by simp only [Fin.coe_castSucc]; omega⟩ : Fin (m+1+1)) =
          Fin.castSucc ⟨k.val - (m+1), by omega⟩ := Fin.ext (by simp)
      rw [e, twistPM_castSucc]

theorem twistBig_liftNeg {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (z : Fin ((m+1)+(m+1)+1) → VFType (M := M)) :
    (twistBig S m).toFun ((liftNegPM S a ha).toFun z) = (psiPM S a ha).toFun z := by
  have hX : ∀ i, (liftNegPM S a ha).toFun z (idxX m i) = z (idxX m i) := fun i => by
    rw [idxX_eq, liftNegPM_castSucc]
  have hB : ∀ i, (liftNegPM S a ha).toFun z (idxB m i) = z (idxB m i) := fun i => by
    rw [idxB_eq, liftNegPM_castSucc]
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [twistBig_last, psiPM_last, liftNegPM_last]
    simp only [hX, hB]
  | cast i => rw [twistBig_castSucc, psiPM_castSucc, hX]

/-- **`H(b, d + a · b) = ∫_x L(x, b, d)`**, `L(x, b, d) = F(x, d - b · (x - a)) 𝟙_{𝔬(0,δ)}(b)`. -/
theorem twistRep_neg_fourierCut {m : ℕ} (a : Fin (m+1) → VFType (M := M)) (ha : ∀ i, (a i).val ∈ S.base.real)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ S.base.gamma) (F : S.Fn (m+1)) :
    twistRep S (fun i => -a i) (neg_mem_base' ha) (fourierCut S δ hδ F) =
      Fn.headIntegralIter (m+1) (F.pull (psiPM S a ha) *
        (ballPoly S δ hδ).pull (selPointMap S (shiftIdx (m+1) (Fin.castSucc : Fin (m+1) → Fin (m+1+1))))) := by
  have h1 : ((ballPoly S δ hδ).pull (selInit S m)).pull (twistPM S (fun i => -a i) (neg_mem_base' ha)) =
      (ballPoly S δ hδ).pull (selInit S m) :=
    pull_pull_eq' _ _ _ _ (fun z => funext fun i => twistPM_castSucc (S := S) (fun i => -a i) (neg_mem_base' ha) z i)
  have h2 : (fourierRep S F).pull (twistPM S (fun i => -a i) (neg_mem_base' ha)) =
      Fn.headIntegralIter (m+1) (F.pull (psiPM S a ha)) := by
    unfold fourierRep
    rw [headIntegralIter_pull (P := m+1) (Q := m+1) (j := m) _ _ (liftNegPM S a ha) (liftNeg_appendPt a ha)]
    unfold fourierKernel
    rw [pull_pull_eq' F (twistBig S m) (liftNegPM S a ha) (psiPM S a ha) (twistBig_liftNeg a ha)]
  show ((ballPoly S δ hδ).pull (selInit S m) * fourierRep S F).pull (twistPM S (fun i => -a i) (neg_mem_base' ha)) = _
  rw [Fn.pull_mul, h1, h2, mul_comm, headIntegralIter_mul_sel]
  rfl

end FourierSection4
