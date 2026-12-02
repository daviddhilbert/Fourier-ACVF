import FourierSection5.BoundedUniq

/-!
# Section 5 over `KRC^⋄`: Lemma 5.3 and Corollary 5.4 with a variable `𝔬`-partition

Data (`VPart`): a polydisc `B = 𝔬(a, v(c))` and an `𝔬`-partition `p` of `B` whose graph is definable over the base
(diamond's `vfGammaGraph`), with `p ≥ v(c)` and `p ≤ v(c_β)` (the bound of Lemma 6.5, diamond's `lemma_2_53_vf`).
As for radii elsewhere, `p(x)` is the value of a point `ρ(x)` of `T⟨x⟩` and `c_β` is a point of `T`.

From the graph of `p`, the sets `Q_p = {(x, y) : x ∈ B, y ∈ 𝔬(x, p(x))}` and `W_p = {(x, w) : x ∈ B, |w| ≤ |ρ(x)|⁻¹}` are
definable (diamond's `rawGammaBallRelation`), bounded and invariant, hence plain objects (`RelData`, `dataQ`, `dataW`).
**The density** `G = 𝐜_{-v(c_β)}ⁿ (∫_w 𝟙_{W_p}) (∫_y 𝟙_{Q_p} 𝔡_{c_β, E})` (`VPart.dens`) has the values
`G(x) = 𝐨_{p(x)}^{-n} 𝔡(x, p(x))` on `B` and `0` off `B` (`valAt_G`, `dens_supp`).

* **Lemma 5.3** (`lemma_5_3`): for `f` constant on the polydiscs `𝔬(x, p(x))`,
  `∫ f(x) 𝐨_{p(x)}^{-n} 𝔡(x, p(x)) dx = 𝔡'(f 𝟙_B)`, the right side being the integral at the constant radius of
  Definition 5.5. Proof: Fubini in both orders (`innerIFn_mul_tensor`, the block swap `swapPerm` with
  `valAt_permIFn`, `inner_swap`), the symmetry of the partition polydiscs, coherence, and `𝐨_γ 𝐜_{-γ} = 1`.
* **Corollary 5.4** (`cor_5_4`): `𝔡(a, v(c)) = ∫_B 𝐨_{p(x)}^{-n} 𝔡(x, p(x)) dx`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section VPTools

variable {T : Setting M} {n : ℕ}

/-- **The values of `f ∘ σ`**: `(f ∘ σ)(x) = f(x ∘ σ)` over every larger base. -/
theorem valAt_permIFn {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (σ : Equiv.Perm (Fin n)) (f : IFn T n)
    (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc h (permIFn T n σ f)) x hx = valAt (ifnBc h f) (x ∘ σ) (fun i => hx (σ i)) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  have hxs : ∀ i, ((x ∘ σ) i).val ∈ (U.C.base : Set M) := fun i => hx (σ i)
  show valAt (Submodule.Quotient.mk (irepBc h ⟨reindexFun T (liftX σ) F.1, firstInv_perm σ F.2⟩)) x hx =
    valAt (Submodule.Quotient.mk (irepBc h F)) (x ∘ σ) hxs
  rw [valAt, valAt, valueKCC_mk, valueKCC_mk]
  unfold kccAt
  rw [kccBc_mk, kccBc_mk]
  congr 1
  refine Subtype.ext (Setting.Fun.ext fun d => ?_)
  show Setting.Fun.value U (funBc _ U _ (lastSlice U (funBc T U h (reindexFun T (liftX σ) F.1)) x)) d =
    Setting.Fun.value U (funBc _ U _ (lastSlice U (funBc T U h F.1) (x ∘ σ))) d
  rw [funBc_value, funBc_value]
  have e1 := lastSlice_value (funBc T U h (reindexFun T (liftX σ) F.1)) x d
  have e2 := reindexFun_value (liftX σ) F.1 (Fin.append d x)
  rw [append_liftX] at e2
  have e3 := lastSlice_value (funBc T U h F.1) (x ∘ σ) d
  set Y := Bounded.adjoinPt (U.C.base : Set M) d with hY
  have hBY : (U.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt (S := (U.C.base : Set M)) d i)
  have hxY : ∀ i, (x i).val ∈ cl Y := fun i => hBY (hx i)
  have hxsY : ∀ i, ((x ∘ σ) i).val ∈ cl Y := fun i => hBY (hxs i)
  have hP1 : Bounded.adjoinPt ((ext0 U x).C.base : Set M) d ⊆ cl Y :=
    fun c hc => subset_cl Y (adjoinPt_mono (ext0_le_self x hx) d hc)
  have hP2 : Bounded.adjoinPt (U.C.base : Set M) (Fin.append d x) ⊆ cl Y :=
    adjoinPt_sub_cl hBY _ (append_closure hd hxY)
  have hP3 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x) ⊆ cl Y :=
    adjoinPt_sub_cl (h.trans hBY) _ (append_closure hd hxY)
  have hP4 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d (x ∘ σ)) ⊆ cl Y :=
    adjoinPt_sub_cl (h.trans hBY) _ (append_closure hd hxsY)
  have hP5 : Bounded.adjoinPt (U.C.base : Set M) (Fin.append d (x ∘ σ)) ⊆ cl Y :=
    adjoinPt_sub_cl hBY _ (append_closure hd hxsY)
  have hP6 : Bounded.adjoinPt ((ext0 U (x ∘ σ)).C.base : Set M) d ⊆ cl Y :=
    fun c hc => subset_cl Y (adjoinPt_mono (ext0_le_self (x ∘ σ) hxs) d hc)
  have hagr : Agr U.hc (Setting.Fun.value _ (lastSlice U (funBc T U h (reindexFun T (liftX σ) F.1)) x) d)
      (Setting.Fun.value _ (lastSlice U (funBc T U h F.1) (x ∘ σ)) d) := by
    refine agr_via Y hP1 hP6 (fun c hc => Or.inl (adjoinPt_mono (base_subset_ext0 U x) d hc)) ?_
    rw [e1.bc_eq hP1 hP2, funBc_value, baseChangeKRC_baseChangeKRC, e2.bc_eq hP3 hP4, e3.bc_eq hP6 hP5, funBc_value,
      baseChangeKRC_baseChangeKRC]
  exact hagr.bc_eq _ _

/-- **`∫ 𝟙_{|w| ≤ |r|⁻¹} = 𝐜_{-v(r)}ⁿ`.** -/
theorem integral_cBox_inv (r : VF M) (hr : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M)) :
    integralIFn T n (cBox T r⁻¹ (inv_ne_zero hr) (base_inv hrT)) = toKCC T (cPow T n r hr hrT) := by
  rw [cBox, lemma_3_14G_N_inside_KCC _ _ _ (fun i => by
    show (0 : VF M) * r⁻¹ ∈ mmSet
    rw [zero_mul]; exact zero_mem_mmSet)]
  have h0 : (0 : VF M) + ∑ i, (cBoxData (n := n) T r⁻¹ (inv_ne_zero hr) (base_inv hrT)).a i *
      (cBoxData (n := n) T r⁻¹ (inv_ne_zero hr) (base_inv hrT)).b i = 0 := by simp [cBoxData]
  rw [kccExp_congr _ h0, kccExp_zero, mul_one]
  rfl

theorem cPow_congr {r r' : VF M} (hr : r ≠ 0) (hr' : r' ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
    (hr'T : r'.val ∈ (T.C.base : Set M)) (hv : Valued.v r = Valued.v r') : cPow T n r hr hrT = cPow T n r' hr' hr'T := by
  have hv' : finiteValue r⁻¹ (inv_ne_zero hr) = finiteValue r'⁻¹ (inv_ne_zero hr') :=
    (finiteValue_eq_iff _ _ _ _).mpr (by rw [map_inv₀, map_inv₀, hv])
  unfold cPow cProd
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2

/-- **Pulling a function of the first block out of an inner integral**: `∫_y k(x) B(y) H(x, y) = k(x) ∫_y H(x, y)` if
`B = 1` where `H ≠ 0`. -/
theorem innerIFn_mul_tensor {n₁ n₂ : ℕ} (k : IFn T n₁) (B : IFn T n₂) (H : IFn T (n₁ + n₂))
    (hB : ∀ (U : Setting M) (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n₁ → VF M) (y : Fin n₂ → VF M)
      (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)),
      valAt (ifnBc h H) (Fin.append x y) (append_mem_base hx hy) ≠ 0 → valAt (ifnBc h B) y hy = 1) :
    innerIFn T n₁ n₂ (mulIFn T (n₁ + n₂) (tensorIFn T n₁ n₂ k B) H) = mulIFn T n₁ k (innerIFn T n₁ n₂ H) := by
  refine ifn_ext_valAt fun x => ?_
  have h₀ := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  set U := ext0 T x with hU
  obtain ⟨Hr, hHr⟩ := Submodule.Quotient.mk_surjective _ H
  obtain ⟨Pr, hPr⟩ := Submodule.Quotient.mk_surjective _ (mulIFn T (n₁ + n₂) (tensorIFn T n₁ n₂ k B) H)
  rw [← hPr, valAt_innerIFn h₀ Pr x hx, ifnBc_mulIFn, valAt_mulIFn, ← hHr, valAt_innerIFn h₀ Hr x hx]
  have hfib : ifnBc (reduce_extendVF_le T U x h₀ hx) (fibreIFn Pr x) =
      valAt (ifnBc h₀ k) x hx • ifnBc (reduce_extendVF_le T U x h₀ hx) (fibreIFn Hr x) := by
    refine ifn_ext_valAt fun y => ?_
    have h₁ := base_subset_ext0 U y
    have hy := coord_mem_ext0 (S := U) y
    have hxU : ∀ i, (x i).val ∈ ((ext0 U y).C.base : Set M) := fun i => h₁ (hx i)
    rw [ifnBc_ifnBc, valAt_fibreIFn Pr x _ y hy, hPr, ifnBc_kccSmul, valAt_kccSmul, ifnBc_ifnBc,
      valAt_fibreIFn Hr x _ y hy, hHr, ifnBc_mulIFn, valAt_mulIFn, ifnBc_tensorIFn, valAt_tensorIFn _ _ x y hxU hy]
    by_cases hH0 : valAt (ifnBc ((base_subset_ext0 T x).trans ((reduce_extendVF_le T U x h₀ hx).trans h₁)) H)
        (Fin.append x y) (append_mem_base hxU hy) = 0
    · rw [hH0, mul_zero, mul_zero]
    · rw [hB _ _ x y hxU hy hH0, mul_one, ← valAt_ifnBc h₁ (ifnBc h₀ k) x hx, ifnBc_ifnBc]
  rw [hfib, integralIFn_smul]

/-- The swap of the two blocks of `VF^{n+n}`. -/
def swapFun (n : ℕ) : Fin (n + n) → Fin (n + n) := Fin.append (fun i : Fin n => Fin.natAdd n i) (fun i => Fin.castAdd n i)

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem swapFun_invol (k : Fin (n + n)) : swapFun n (swapFun n k) = k := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [swapFun, Fin.append_left, Fin.append_right]
  · simp only [swapFun, Fin.append_left, Fin.append_right]

def swapPerm (n : ℕ) : Equiv.Perm (Fin (n + n)) := ⟨swapFun n, swapFun n, swapFun_invol, swapFun_invol⟩

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_comp_swap {α : Type*} (y x : Fin n → α) : Fin.append y x ∘ swapPerm n = Fin.append x y := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · show Fin.append y x (swapFun n (Fin.castAdd n i)) = _
    simp only [swapFun, Fin.append_left, Fin.append_right]
  · show Fin.append y x (swapFun n (Fin.natAdd n i)) = _
    simp only [swapFun, Fin.append_left, Fin.append_right]

theorem valAt_zero_bc {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) : valAt (ifnBc h (0 : IFn T n)) x hx = 0 := by
  rw [valAt, valueKCC_ifnBc, valueKCC_zero', map_zero, map_zero]

end VPTools

/-! ### The sets of a variable `𝔬`-partition -/

section VPSets

variable {n : ℕ}

abbrev dV (n : ℕ) : Fin (1 + (n + n)) := Fin.castAdd (n + n) 0
abbrev xV (i : Fin n) : Fin (1 + (n + n)) := Fin.natAdd 1 (Fin.castAdd n i)
abbrev yV (i : Fin n) : Fin (1 + (n + n)) := Fin.natAdd 1 (Fin.natAdd n i)

/-- The polydisc `𝔬(a, v(c))` as a set. -/
def ballV (a : Fin n → VF M) (c : VF M) : Set (Fin n → VF M) := {x | ∀ i, Valued.v (x i - a i) < Valued.v c}

/-- **`Q_p = {(d, x, y) : d ∈ 𝔐, x ∈ B, y ∈ 𝔬(x, p(x))}`.** -/
def QV (B : Set (Fin n → VF M)) (p : (Fin n → VF M) → Gamma M) : Set (Fin (1 + (n + n)) → VF M) :=
  {q | Valued.v (q (dV n)) < 1 ∧ (fun i => q (xV i)) ∈ B ∧
    (fun i => q (yV i)) ∈ vfBall (fun i => q (xV i)) (p (fun i => q (xV i)))}

def QRawV (B : Set (Fin n → VF M)) (p : (Fin n → VF M) → Gamma M) : Set (Fin (1 + (n + n)) → M) :=
  {z | (∀ k, iVF (z k)) ∧ ¬ iLe (iRv (z (dV n))) (iRv (1 : VF M).val) ∧
    ∃ t : Fin 1 → M, Sum.elim (fun i => z (xV i)) t ∈ vfGammaGraph B p ∧
      Sum.elim (Sum.elim (fun i => z (xV i)) (fun i => z (yV i))) t ∈ rawGammaBallRelation n}

theorem vfValues_QV (B : Set (Fin n → VF M)) (p : (Fin n → VF M) → Gamma M) :
    vfValues '' QV B p = QRawV B p := by
  ext z
  constructor
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    obtain ⟨t₀, ht₀, hv⟩ := GammaParameters.EndpointLogic.codeValue_surjective (p (fun i => q (xV i)))
    refine ⟨fun k => (q k).property, (v_lt_iff_not_iLe _ _).mp (by rw [map_one]; exact h1), fun _ => t₀, ?_, ?_⟩
    · exact ⟨ht₀, _, h2, rfl, hv⟩
    · have := (rawGammaBallRelation_iff (fun i => q (xV i)) (fun i => q (yV i)) t₀ ht₀).mpr (hv ▸ h3)
      exact this
  · rintro ⟨hvf, h1, t, ⟨ht, x', hx'B, hx'z, hx'p⟩, hball⟩
    let q : Fin (1 + (n + n)) → VF M := fun k => ⟨z k, hvf k⟩
    have hqz : vfValues q = z := rfl
    have hxq : x' = fun i => q (xV i) := vfValues_injective (by rw [hx'z]; rfl)
    have ht' : t = fun _ => t 0 := funext fun j => by rw [Subsingleton.elim j 0]
    refine ⟨q, ⟨?_, hxq ▸ hx'B, ?_⟩, hqz⟩
    · have := (v_lt_iff_not_iLe (q (dV n)) 1).mpr h1
      rwa [map_one] at this
    · rw [ht'] at hball
      have h := (rawGammaBallRelation_iff (fun i => q (xV i)) (fun i => q (yV i)) (t 0) ht).mp hball
      have hx'p' : GammaParameters.codeValue (t 0) = p x' := hx'p
      rw [hx'p', hxq] at h
      exact h

theorem qV_definable {T : Set M} (h1 : (1 : VF M).val ∈ T) (B : Set (Fin n → VF M)) (p : (Fin n → VF M) → Gamma M)
    (hp : T.Definable LRV (vfGammaGraph B p)) : T.Definable LRV (vfValues '' QV B p) := by
  rw [vfValues_QV]
  have hU := SpecialTransformations.Section8.vfRawUniverse_definable T (1 + (n + n))
  have hD := (rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV (A := T) (i := dV n)))
    (rv_scalarCode_definable (LRV.definableFun_const _ h1))).compl
  let ι₁ : Fin n ⊕ Fin 1 → Fin (1 + (n + n)) ⊕ Fin 1 := Sum.elim (fun i => .inl (xV i)) .inr
  let ι₂ : (Fin n ⊕ Fin n) ⊕ Fin 1 → Fin (1 + (n + n)) ⊕ Fin 1 :=
    Sum.elim (Sum.elim (fun i => .inl (xV i)) (fun i => .inl (yV i))) .inr
  have hA := ((hp.preimage_comp ι₁).inter ((rawGammaBallRelation_definable T n).preimage_comp ι₂)).exists_of_finite
  convert hU.inter (hD.inter hA) using 1
  ext z
  simp only [QRawV, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun t => and_congr ?_ ?_))
  · show _ ↔ Sum.elim z t ∘ ι₁ ∈ vfGammaGraph B p
    have : Sum.elim z t ∘ ι₁ = Sum.elim (fun i => z (xV i)) t := funext fun k => by rcases k with k | k <;> rfl
    rw [this]
  · show _ ↔ Sum.elim z t ∘ ι₂ ∈ rawGammaBallRelation n
    have : Sum.elim z t ∘ ι₂ = Sum.elim (Sum.elim (fun i => z (xV i)) (fun i => z (yV i))) t :=
      funext fun k => by rcases k with (k | k) | k <;> rfl
    rw [this]

/-- **`W_p = {(d, x, w) : d ∈ 𝔐, x ∈ B, |wᵢ u| < 1 for all u ∈ 𝔬(0, p(x))}`**: the box `|w| ≤ ρ(x)⁻¹`. -/
def WV (B : Set (Fin n → VF M)) (p : (Fin n → VF M) → Gamma M) : Set (Fin (1 + (n + n)) → VF M) :=
  {q | Valued.v (q (dV n)) < 1 ∧ (fun i => q (xV i)) ∈ B ∧
    ∀ i, ∀ u : VF M, (fun _ : Fin 1 => u) ∈ vfBall (fun _ => (0 : VF M)) (p (fun i => q (xV i))) →
      Valued.v (q (yV i) * u) < 1}

def WRawV (B : Set (Fin n → VF M)) (p : (Fin n → VF M) → Gamma M) : Set (Fin (1 + (n + n)) → M) :=
  {z | (∀ k, iVF (z k)) ∧ ¬ iLe (iRv (z (dV n))) (iRv (1 : VF M).val) ∧
    ∃ t : Fin 1 → M, Sum.elim (fun i => z (xV i)) t ∈ vfGammaGraph B p ∧
      ∀ i, ∀ u : Fin 1 → M, Sum.elim (Sum.elim (fun _ : Fin 1 => (0 : VF M).val) u) t ∈ rawGammaBallRelation 1 →
        ¬ iLe (iRv (iVFMul (z (yV i)) (u 0))) (iRv (1 : VF M).val)}

theorem vfValues_WV (B : Set (Fin n → VF M)) (p : (Fin n → VF M) → Gamma M) :
    vfValues '' WV B p = WRawV B p := by
  ext z
  constructor
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    obtain ⟨t₀, ht₀, hv⟩ := GammaParameters.EndpointLogic.codeValue_surjective (p (fun i => q (xV i)))
    refine ⟨fun k => (q k).property, (v_lt_iff_not_iLe _ _).mp (by rw [map_one]; exact h1), fun _ => t₀,
      ⟨ht₀, _, h2, rfl, hv⟩, fun i u hu => ?_⟩
    let u' : Fin 1 → VF M := fun j => ⟨u j, hu.2.2.1 j⟩
    have hball := (rawGammaBallRelation_iff (fun _ : Fin 1 => (0 : VF M)) u' t₀ ht₀).mp hu
    rw [hv] at hball
    have hlt := h3 i (u' 0) (by
      have : (fun _ : Fin 1 => u' 0) = u' := funext fun j => by rw [Subsingleton.elim j 0]
      rw [this]; exact hball)
    exact (v_lt_iff_not_iLe (q (yV i) * u' 0) 1).mp (by rw [map_one]; exact hlt)
  · rintro ⟨hvf, h1, t, ⟨ht, x', hx'B, hx'z, hx'p⟩, hall⟩
    let q : Fin (1 + (n + n)) → VF M := fun k => ⟨z k, hvf k⟩
    have hqz : vfValues q = z := rfl
    have hxq : x' = fun i => q (xV i) := vfValues_injective (by rw [hx'z]; rfl)
    have ht' : t = fun _ => t 0 := funext fun j => by rw [Subsingleton.elim j 0]
    refine ⟨q, ⟨?_, hxq ▸ hx'B, fun i u hu => ?_⟩, hqz⟩
    · have := (v_lt_iff_not_iLe (q (dV n)) 1).mpr h1
      rwa [map_one] at this
    · have hu' : Sum.elim (Sum.elim (fun _ : Fin 1 => (0 : VF M).val) (vfValues (fun _ : Fin 1 => u))) t ∈
          rawGammaBallRelation 1 := by
        rw [ht']
        refine (rawGammaBallRelation_iff (fun _ : Fin 1 => (0 : VF M)) (fun _ => u) (t 0) ht).mpr ?_
        have hx'p' : GammaParameters.codeValue (t 0) = p x' := hx'p
        rw [hx'p', hxq]; exact hu
      have h := hall i _ hu'
      have := (v_lt_iff_not_iLe (q (yV i) * u) 1).mpr h
      rwa [map_one] at this

theorem wV_definable {T : Set M} (h0 : (0 : VF M).val ∈ T) (h1 : (1 : VF M).val ∈ T) (B : Set (Fin n → VF M))
    (p : (Fin n → VF M) → Gamma M) (hp : T.Definable LRV (vfGammaGraph B p)) :
    T.Definable LRV (vfValues '' WV B p) := by
  rw [vfValues_WV]
  have hU := SpecialTransformations.Section8.vfRawUniverse_definable T (1 + (n + n))
  have hD := (rvCode_compare_definable (rv_scalarCode_definable (Set.DefinableFun.proj LRV (A := T) (i := dV n)))
    (rv_scalarCode_definable (LRV.definableFun_const _ h1))).compl
  let ι₁ : Fin n ⊕ Fin 1 → Fin (1 + (n + n)) ⊕ Fin 1 := Sum.elim (fun i => .inl (xV i)) .inr
  -- the condition at a fixed `i`, with `u` the last coordinate
  have hbad : ∀ i : Fin n, T.Definable LRV {v : (Fin (1 + (n + n)) ⊕ Fin 1) ⊕ Fin 1 → M |
      Sum.elim (Sum.elim (fun _ : Fin 1 => (0 : VF M).val) (fun j => v (.inr j))) (fun j => v (.inl (.inr j))) ∈
        rawGammaBallRelation 1 ∧ iLe (iRv (iVFMul (v (.inl (.inl (yV i)))) (v (.inr 0)))) (iRv (1 : VF M).val)} := by
    intro i
    have hg : T.DefinableMap LRV (fun v : (Fin (1 + (n + n)) ⊕ Fin 1) ⊕ Fin 1 → M =>
        Sum.elim (Sum.elim (fun _ : Fin 1 => (0 : VF M).val) (fun j => v (.inr j))) (fun j => v (.inl (.inr j)))) := by
      rintro ((j | j) | j)
      · exact LRV.definableFun_const _ h0
      · exact Set.DefinableFun.proj LRV
      · exact Set.DefinableFun.proj LRV
    exact ((rawGammaBallRelation_definable T 1).preimage_map hg).inter
      (rvCode_compare_definable (rv_scalarCode_definable (scalarMulCode_definable (Set.DefinableFun.proj LRV)
        (Set.DefinableFun.proj LRV))) (rv_scalarCode_definable (LRV.definableFun_const _ h1)))
  have hall := Set.definable_iInter_of_finite (L := LRV) (A := T) (f := fun i : Fin n =>
      {w : Fin (1 + (n + n)) ⊕ Fin 1 → M | ∃ u : Fin 1 → M, Sum.elim w u ∈ {v : (Fin (1 + (n + n)) ⊕ Fin 1) ⊕ Fin 1 → M |
        Sum.elim (Sum.elim (fun _ : Fin 1 => (0 : VF M).val) (fun j => v (.inr j))) (fun j => v (.inl (.inr j))) ∈
          rawGammaBallRelation 1 ∧ iLe (iRv (iVFMul (v (.inl (.inl (yV i)))) (v (.inr 0)))) (iRv (1 : VF M).val)}}ᶜ)
    (fun i => (hbad i).exists_of_finite.compl)
  have hA := ((hp.preimage_comp ι₁).inter hall).exists_of_finite
  convert hU.inter (hD.inter hA) using 1
  ext z
  simp only [WRawV, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun t => and_congr ?_ ?_))
  · show _ ↔ Sum.elim z t ∘ ι₁ ∈ vfGammaGraph B p
    have : Sum.elim z t ∘ ι₁ = Sum.elim (fun i => z (xV i)) t := funext fun k => by rcases k with k | k <;> rfl
    rw [this]
  · refine forall_congr' fun i => ?_
    constructor
    · rintro h ⟨u, hu1, hu2⟩
      exact h u hu1 hu2
    · intro h u hu1 hu2
      exact h ⟨u, hu1, hu2⟩

end VPSets

/-! ### Indicators of relations on `VFⁿ × VFⁿ` -/

section RelIndicator

variable {n : ℕ} (R : (Fin n → VF M) → (Fin n → VF M) → Prop)

/-- `{(d, x, y) : d ∈ 𝔐, R x y}`. -/
def relSet : Set (Fin (1 + (n + n)) → VF M) :=
  {q | Valued.v (q (dV n)) < 1 ∧ R (fun i => q (xV i)) (fun i => q (yV i))}

theorem relSet_bounded {E : VF M} (hE : E ≠ 0)
    (hR : ∀ x y, R x y → (∀ i, Valued.v (x i) ≤ Valued.v E) ∧ ∀ i, Valued.v (y i) ≤ Valued.v E) :
    VFBounded {q : Mixed M (1 + (n + n)) 0 | q.1 ∈ relSet R} := by
  refine ⟨min (finiteValue (1 : VF M) one_ne_zero) (finiteValue E hE), fun q hq k => ?_⟩
  obtain ⟨h1, h2⟩ := hq
  have hb := hR _ _ h2
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Subsingleton.elim j 0]
    exact (min_le_left _ _).trans (gamma_le_vfValue_of_v_le one_ne_zero (by rw [map_one]; exact h1.le))
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact (min_le_right _ _).trans (gamma_le_vfValue_of_v_le hE (hb.1 i))
    · exact (min_le_right _ _).trans (gamma_le_vfValue_of_v_le hE (hb.2 i))

theorem relSet_invariant {ρ : VF M} (hρ : ρ ≠ 0) (hρ1 : Valued.v ρ ≤ 1)
    (hR : ∀ x y x' y', (∀ i, Valued.v (x' i - x i) < Valued.v ρ) → (∀ i, Valued.v (y' i - y i) < Valued.v ρ) →
      R x y → R x' y') :
    AlphaInvariant (fun _ => finiteValue ρ hρ) (relSet R) := by
  have key : ∀ q q' : Fin (1 + (n + n)) → VF M, (∀ k, Valued.v (q k - q' k) < Valued.v ρ) →
      q ∈ relSet R → q' ∈ relSet R := by
    intro q q' hqq ⟨h1, h2⟩
    refine ⟨?_, hR _ _ _ _ (fun i => ?_) (fun i => ?_) h2⟩
    · have e1 : q' (dV n) = q (dV n) - (q (dV n) - q' (dV n)) := by ring
      rw [e1]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 (lt_of_lt_of_le (hqq _) hρ1))
    · rw [Valuation.map_sub_swap]; exact hqq _
    · rw [Valuation.map_sub_swap]; exact hqq _
  have hcong : ∀ q q' : Fin (1 + (n + n)) → VF M,
      Congruent (fun _ => finiteValue ρ hρ) q q' → ∀ k, Valued.v (q k - q' k) < Valued.v ρ := by
    intro q q' h k
    have := h k
    rw [finiteValue_val, vlt_iff] at this
    exact this
  intro q q' hqq
  refine ⟨key q q' (hcong q q' hqq), key q' q (fun k => ?_)⟩
  rw [show q' k - q k = -(q k - q' k) by ring, Valuation.map_neg]
  exact hcong q q' hqq k

variable (T : Setting M)

def relDefSet (hdef : (T.C.base : Set M).Definable LRV (vfValues '' relSet R)) :
    DefSet (rawMixedSpace (M := M) (1 + (n + n)) 0) (T.C.base : Set M) :=
  ⟨{q | q.1 ∈ relSet R}, Bounded.mixed_vf_definable hdef⟩

theorem relSet_proper (hdef : (T.C.base : Set M).Definable LRV (vfValues '' relSet R)) {E ρ : VF M} (hE : E ≠ 0)
    (hρ : ρ ≠ 0) (hρT : ρ.val ∈ (T.C.base : Set M)) (hρ1 : Valued.v ρ ≤ 1)
    (hb : ∀ x y, R x y → (∀ i, Valued.v (x i) ≤ Valued.v E) ∧ ∀ i, Valued.v (y i) ≤ Valued.v E)
    (hinv : ∀ x y x' y', (∀ i, Valued.v (x' i - x i) < Valued.v ρ) → (∀ i, Valued.v (y' i - y i) < Valued.v ρ) →
      R x y → R x' y') :
    ProperInvariant (T.C.base : Set M) (relDefSet R T hdef).carrier := by
  have hnamed := T.finiteValue_named_of_mem _ hρ hρT
  exact ⟨(relDefSet R T hdef).definable, relSet_bounded R hE hb, ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨_, fun _ => hnamed.mono Set.subset_union_left, relSet_invariant R hρ hρ1 hinv⟩⟩

/-- The data making `relSet R` a plain object. -/
structure RelData where
  hdef : (T.C.base : Set M).Definable LRV (vfValues '' relSet R)
  E : VF M
  ρ : VF M
  hE : E ≠ 0
  hρ : ρ ≠ 0
  hρT : ρ.val ∈ (T.C.base : Set M)
  hρ1 : Valued.v ρ ≤ 1
  hb : ∀ x y, R x y → (∀ i, Valued.v (x i) ≤ Valued.v E) ∧ ∀ i, Valued.v (y i) ≤ Valued.v E
  hinv : ∀ x y x' y', (∀ i, Valued.v (x' i - x i) < Valued.v ρ) → (∀ i, Valued.v (y' i - y i) < Valued.v ρ) →
    R x y → R x' y'

variable {R T}

def RelData.fn (H : RelData R T) : T.Fun (1 + (n + n)) :=
  indFun T (plainObj T.hc (relDefSet R T H.hdef) (relSet_proper R T H.hdef H.hE H.hρ H.hρT H.hρ1 H.hb H.hinv))

theorem mem_relSet_append (d : Fin 1 → VF M) (x y : Fin n → VF M) :
    Fin.append d (Fin.append x y) ∈ relSet R ↔ d 0 ∈ mmSet ∧ R x y := by
  simp only [relSet, Set.mem_setOf_eq, dV, xV, yV, Fin.append_left, Fin.append_right]
  rw [mem_mmSet_iff_v]

theorem RelData.fn_value_mem (H : RelData R T) (q : Fin (1 + (n + n)) → VF M) (hq : q ∈ relSet R) :
    Setting.Fun.value T H.fn q = 1 :=
  indFun_value_mem _ (plainObj_isPlain T.hc _ _) q ⟨Fin.elim0, hq⟩

theorem RelData.fn_value_not_mem (H : RelData R T) (q : Fin (1 + (n + n)) → VF M) (hq : q ∉ relSet R) :
    Setting.Fun.value T H.fn q = 0 :=
  indFun_value_not_mem _ q (fun ⟨_, h⟩ => hq h)

omit [M ⊨ Axioms.ACVF] in
theorem append_split2 (z : Fin (n + n) → VF M) :
    ∃ x y : Fin n → VF M, Fin.append x y = z := ⟨_, _, append_split z⟩

theorem RelData.firstInv (H : RelData R T) : FirstInv T mmSet H.fn := by
  intro d d' z hdd
  obtain ⟨x, y, rfl⟩ := append_split2 z
  have hmm : d 0 ∈ mmSet ↔ d' 0 ∈ mmSet := by
    constructor
    · intro h
      have e1 : d' 0 = d 0 - (d 0 - d' 0) := by ring
      rw [e1]; exact sub_mem_mmSet h hdd
    · intro h
      have e1 : d 0 = d' 0 + (d 0 - d' 0) := by ring
      rw [e1]; exact add_mem_mmSet h hdd
  by_cases h : d 0 ∈ mmSet ∧ R x y
  · rw [H.fn_value_mem _ ((mem_relSet_append d x y).mpr h),
      H.fn_value_mem _ ((mem_relSet_append d' x y).mpr ⟨hmm.mp h.1, h.2⟩)]
    exact Agr.one
  · rw [H.fn_value_not_mem _ (fun h' => h ((mem_relSet_append d x y).mp h')),
      H.fn_value_not_mem _ (fun h' => h ⟨hmm.mpr ((mem_relSet_append d' x y).mp h').1,
        ((mem_relSet_append d' x y).mp h').2⟩)]
    exact Agr.zero

/-- **The indicator of the relation `R`** in `ifn(VF^{n+n})`. -/
def RelData.ifn (H : RelData R T) : IFn T (n + n) := Submodule.Quotient.mk ⟨H.fn, H.firstInv⟩

theorem RelData.valueKCC_mem (H : RelData R T) (x y : Fin n → VF M) (hxy : R x y) :
    valueKCC H.ifn (Fin.append x y) = 1 := by
  rw [RelData.ifn, valueKCC_mk]
  have hsl : lastSlice T H.fn (Fin.append x y) = mmFun (ext0 T (Fin.append x y)) :=
    lastSlice_eq_of_agr _ _ _ (fun d => by
      by_cases hd : d 0 ∈ mmSet
      · rw [H.fn_value_mem _ ((mem_relSet_append d x y).mpr ⟨hd, hxy⟩), mmFun_value_mem _ hd]; exact Agr.one
      · rw [H.fn_value_not_mem _ (fun h => hd ((mem_relSet_append d x y).mp h).1), mmFun_value_not_mem _ hd]
        exact Agr.zero)
  unfold kccAt
  convert map_one (Ideal.Quotient.mk (fnVOIdeal (ext0 T (Fin.append x y)))) using 2
  exact Subtype.ext hsl

theorem RelData.valueKCC_not_mem (H : RelData R T) (x y : Fin n → VF M) (hxy : ¬ R x y) :
    valueKCC H.ifn (Fin.append x y) = 0 := by
  rw [RelData.ifn, valueKCC_mk]
  have hsl : lastSlice T H.fn (Fin.append x y) = 0 :=
    lastSlice_zero_of_value (fun d => H.fn_value_not_mem _ (fun h => hxy ((mem_relSet_append d x y).mp h).2))
  unfold kccAt
  convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 T (Fin.append x y)))) using 2
  exact Subtype.ext hsl

theorem RelData.valAt_mem {U : Setting M} (H : RelData R T) (h : (T.C.base : Set M) ⊆ U.C.base) (x y : Fin n → VF M)
    (hxy : R x y) (hp : ∀ k, (Fin.append x y k).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc h H.ifn) (Fin.append x y) hp = 1 :=
  valAt_ifnBc_of_one h (H.valueKCC_mem x y hxy) hp

theorem RelData.valAt_not_mem {U : Setting M} (H : RelData R T) (h : (T.C.base : Set M) ⊆ U.C.base) (x y : Fin n → VF M)
    (hxy : ¬ R x y) (hp : ∀ k, (Fin.append x y k).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc h H.ifn) (Fin.append x y) hp = 0 :=
  valAt_ifnBc_of_zero h (H.valueKCC_not_mem x y hxy) hp

end RelIndicator

/-! ### A variable `𝔬`-partition of a polydisc -/

theorem mem_vfBall_fv {k : ℕ} (a y : Fin k → VF M) (e : VF M) (he : e ≠ 0) :
    y ∈ vfBall a (finiteValue e he) ↔ ∀ i, Valued.v (y i - a i) < Valued.v e :=
  forall_congr' fun i => vlt_iff e (y i - a i)

/-- **The data of Lemma 5.3**: a definable `𝔬`-partition `p` of `B = 𝔬(a, v(c))` (graph definable over `T`), with
`p ≥ v(c)` and bounded by `v(c_β)`. Radii are values of points: `p(x) = v(ρ(x))` with
`ρ(x)` a point of `T⟨x⟩`, and `c_β` a point of `T`. `E` is a box containing `B`. -/
structure VPart (T : Setting M) (n : ℕ) where
  a : Fin n → VF M
  c : VF M
  hc : c ≠ 0
  ha : ∀ i, (a i).val ∈ (T.C.base : Set M)
  hcT : c.val ∈ (T.C.base : Set M)
  p : (Fin n → VF M) → Gamma M
  hdef : (T.C.base : Set M).Definable LRV (vfGammaGraph (ballV a c) p)
  hpart : IsOpenDiscPartition (ballV a c) p
  rad : (Fin n → VF M) → VF M
  hrad0 : ∀ x, rad x ≠ 0
  hradT : ∀ x, (rad x).val ∈ ((ext0 T x).C.base : Set M)
  hrad : ∀ x ∈ ballV a c, finiteValue (rad x) (hrad0 x) = p x
  hin : ∀ x ∈ ballV a c, Valued.v (rad x) ≤ Valued.v c
  cβ : VF M
  hcβ : cβ ≠ 0
  hcβT : cβ.val ∈ (T.C.base : Set M)
  hβ : ∀ x ∈ ballV a c, Valued.v cβ ≤ Valued.v (rad x)
  E : VF M
  hE : E ≠ 0
  hET : E.val ∈ (T.C.base : Set M)
  haE : InBox E a
  hcE : Valued.v c ≤ Valued.v E

namespace VPart

variable {T : Setting M} {n : ℕ} (V : VPart T n)

theorem mem_pball {x : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (y : Fin n → VF M) :
    y ∈ vfBall x (V.p x) ↔ ∀ i, Valued.v (y i - x i) < Valued.v (V.rad x) := by
  rw [← V.hrad x hx, mem_vfBall_fv]

theorem ball_of_pball {x y : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (hy : y ∈ vfBall x (V.p x)) : y ∈ ballV V.a V.c :=
  fun i => v_sub_lt_trans (lt_of_lt_of_le ((V.mem_pball hx y).mp hy i) (V.hin x hx)) (hx i)

theorem rad_eq {x y : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (hy : y ∈ vfBall x (V.p x)) :
    Valued.v (V.rad y) = Valued.v (V.rad x) := by
  have hyB := V.ball_of_pball hx hy
  have hp := V.hpart x hx y hyB hy
  rw [← V.hrad y hyB, ← V.hrad x hx] at hp
  exact (finiteValue_eq_iff _ _ _ _).mp hp

theorem pball_of_close {x x' : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (h : ∀ i, Valued.v (x' i - x i) < Valued.v V.cβ) :
    x' ∈ vfBall x (V.p x) :=
  (V.mem_pball hx x').mpr fun i => lt_of_lt_of_le (h i) (V.hβ x hx)

theorem pball_symm {x y : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (hy : y ∈ vfBall x (V.p x)) :
    x ∈ vfBall y (V.p y) := by
  have hyB := V.ball_of_pball hx hy
  refine (V.mem_pball hyB x).mpr fun i => ?_
  rw [V.rad_eq hx hy, Valuation.map_sub_swap]
  exact (V.mem_pball hx y).mp hy i

theorem inBox_of_ball {x : Fin n → VF M} (hx : x ∈ ballV V.a V.c) : InBox V.E x := fun i => by
  have e1 : x i = (x i - V.a i) + V.a i := by ring
  rw [e1]; exact Valuation.map_add_le _ ((hx i).le.trans V.hcE) (V.haE i)

/-- The invariance radius `min(1, |c_β|, |c|⁻¹)`. -/
def ρ : VF M := minAbs (minPt V.cβ V.c⁻¹)

theorem ρ_ne : V.ρ ≠ 0 := minAbs_ne_zero (minPt_ne_zero V.hcβ (inv_ne_zero V.hc))
theorem ρ_mem : V.ρ.val ∈ (T.C.base : Set M) := minAbs_mem (minPt_mem V.hcβT (base_inv V.hcT))
theorem ρ_le_one : Valued.v V.ρ ≤ 1 := minAbs_le_one (minPt_ne_zero V.hcβ (inv_ne_zero V.hc))
theorem ρ_le_β : Valued.v V.ρ ≤ Valued.v V.cβ :=
  (minAbs_le (minPt_ne_zero V.hcβ (inv_ne_zero V.hc))).trans (minPt_le_left _ _)
theorem ρ_le_cinv : Valued.v V.ρ ≤ Valued.v V.c⁻¹ :=
  (minAbs_le (minPt_ne_zero V.hcβ (inv_ne_zero V.hc))).trans (minPt_le_right _ _)

/-- The relation of `Q_p`. -/
def RQ : (Fin n → VF M) → (Fin n → VF M) → Prop := fun x y => x ∈ ballV V.a V.c ∧ y ∈ vfBall x (V.p x)

/-- The relation of `W_p`. -/
def RW : (Fin n → VF M) → (Fin n → VF M) → Prop := fun x w => x ∈ ballV V.a V.c ∧
  ∀ i, ∀ u : VF M, (fun _ : Fin 1 => u) ∈ vfBall (fun _ => (0 : VF M)) (V.p x) → Valued.v (w i * u) < 1

theorem RW_iff {x : Fin n → VF M} (hx : x ∈ ballV V.a V.c) (w : Fin n → VF M) :
    V.RW x w ↔ InBox (V.rad x)⁻¹ w := by
  have hball : ∀ u : VF M, (fun _ : Fin 1 => u) ∈ vfBall (fun _ => (0 : VF M)) (V.p x) ↔
      Valued.v u < Valued.v (V.rad x) := fun u => by
    rw [← V.hrad x hx, mem_vfBall_fv]
    exact ⟨fun h => by simpa using h 0, fun h _ => by simpa using h⟩
  have hpos : 0 < Valued.v (V.rad x) := (Valuation.pos_iff _).mpr (V.hrad0 x)
  constructor
  · rintro ⟨-, h⟩ i
    by_contra hw
    push Not at hw
    have hw0 : w i ≠ 0 := fun h0 => by rw [h0, map_zero] at hw; exact absurd hw (not_lt.mpr zero_le)
    have hu : Valued.v (w i)⁻¹ < Valued.v (V.rad x) := by
      rw [map_inv₀] at hw ⊢
      rw [inv_lt_comm₀ ((Valuation.pos_iff _).mpr hw0) hpos]; exact hw
    have := h i (w i)⁻¹ ((hball _).mpr hu)
    rw [mul_inv_cancel₀ hw0, map_one] at this
    exact lt_irrefl _ this
  · intro h
    refine ⟨hx, fun i u hu => ?_⟩
    rw [map_mul]
    have hu' := (hball u).mp hu
    calc Valued.v (w i) * Valued.v u ≤ Valued.v (V.rad x)⁻¹ * Valued.v u := mul_le_mul_of_nonneg_right (h i) zero_le
      _ < Valued.v (V.rad x)⁻¹ * Valued.v (V.rad x) := by
          rw [map_inv₀]; exact mul_lt_mul_of_pos_left hu' (inv_pos.mpr hpos)
      _ = 1 := by rw [map_inv₀, inv_mul_cancel₀ hpos.ne']

theorem close_of_ρ {x x' : Fin n → VF M} (h : ∀ i, Valued.v (x' i - x i) < Valued.v V.ρ) :
    ∀ i, Valued.v (x' i - x i) < Valued.v V.cβ := fun i => lt_of_lt_of_le (h i) V.ρ_le_β

/-- The plain object `Q_p`. -/
def dataQ : RelData V.RQ T where
  hdef := qV_definable T.one_mem_base (ballV V.a V.c) V.p V.hdef
  E := V.E
  ρ := V.ρ
  hE := V.hE
  hρ := V.ρ_ne
  hρT := V.ρ_mem
  hρ1 := V.ρ_le_one
  hb := fun x y ⟨hx, hy⟩ => ⟨V.inBox_of_ball hx, V.inBox_of_ball (V.ball_of_pball hx hy)⟩
  hinv := fun x y x' y' hxx hyy ⟨hx, hy⟩ => by
    have hx'p := V.pball_of_close hx (V.close_of_ρ hxx)
    have hx'B := V.ball_of_pball hx hx'p
    refine ⟨hx'B, (V.mem_pball hx'B y').mpr fun i => ?_⟩
    rw [V.rad_eq hx hx'p]
    have e1 : y' i - x' i = (y' i - y i) + ((y i - x i) - (x' i - x i)) := by ring
    rw [e1]
    have hr := V.hβ x hx
    refine Valuation.map_add_lt _ (lt_of_lt_of_le (hyy i) (V.ρ_le_β.trans hr)) ?_
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ((V.mem_pball hx y).mp hy i)
      (lt_of_lt_of_le (hxx i) (V.ρ_le_β.trans hr)))

/-- The box of `W_p`. -/
def EW : VF M := maxPt V.E V.cβ⁻¹

/-- The plain object `W_p`. -/
def dataW : RelData V.RW T where
  hdef := wV_definable T.zero_mem_base T.one_mem_base (ballV V.a V.c) V.p V.hdef
  E := V.EW
  ρ := V.ρ
  hE := maxPt_ne_zero V.hE (inv_ne_zero V.hcβ)
  hρ := V.ρ_ne
  hρT := V.ρ_mem
  hρ1 := V.ρ_le_one
  hb := fun x w hxw => by
    have hw := (V.RW_iff hxw.1 w).mp hxw
    refine ⟨fun i => (V.inBox_of_ball hxw.1 i).trans (le_maxPt_left _ _), fun i => (hw i).trans ?_⟩
    refine le_trans ?_ (le_maxPt_right _ _)
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ ((Valuation.pos_iff _).mpr V.hcβ) (V.hβ x hxw.1)
  hinv := fun x w x' w' hxx hww hxw => by
    have hx := hxw.1
    have hw := (V.RW_iff hx w).mp hxw
    have hx'p := V.pball_of_close hx (V.close_of_ρ hxx)
    have hx'B := V.ball_of_pball hx hx'p
    refine (V.RW_iff hx'B w').mpr fun i => ?_
    have hrr : Valued.v (V.rad x')⁻¹ = Valued.v (V.rad x)⁻¹ := by rw [map_inv₀, map_inv₀, V.rad_eq hx hx'p]
    rw [hrr]
    have e1 : w' i = w i + (w' i - w i) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (hw i) ((hww i).le.trans (V.ρ_le_cinv.trans ?_))
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ ((Valuation.pos_iff _).mpr (V.hrad0 x)) (V.hin x hx)

variable {S : Setting M} (D : Dist S n) (hST : (S.C.base : Set M) ⊆ T.C.base)

/-- `𝔡_{c_β, E}` over `T`. -/
def Dβ : IFn T n := ifnBc (sce_le hST V.hcβT V.hET) (D.fam V.cβ V.E V.hcβ V.hE)

/-- `H(x, y) = 𝟙_{Q_p}(x, y) 𝟙_{|x| ≤ |E|} 𝔡_{c_β,E}(y)`. -/
def Hf : IFn T (n + n) := mulIFn T (n + n) V.dataQ.ifn (tensorIFn T n n (cBox T V.E V.hE V.hET) (V.Dβ D hST))

/-- `C(x) = ∫ 𝟙_{W_p}(x, w) dw = 𝐜_{-p(x)}ⁿ`. -/
def Cf : IFn T n := innerIFn T n n V.dataW.ifn

/-- **The density** `G(x) = 𝐜_{-v(c_β)}ⁿ C(x) ∫_{𝔬(x, p(x))} 𝔡(y, v(c_β)) dy = 𝐨_{p(x)}^{-n} 𝔡(x, p(x))`. -/
def dens : IFn T n := toKCC T (cPow T n V.cβ V.hcβ V.hcβT) • mulIFn T n V.Cf (innerIFn T n n (V.Hf D hST))

theorem rad_mem {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) : (V.rad x).val ∈ (U.C.base : Set M) :=
  reduce_extendVF_le T U x h hx (V.hradT x)

/-- **`C(x) = 𝐜_{-v(ρ(x))}ⁿ`.** -/
theorem valAt_Cf {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    valAt (ifnBc h V.Cf) x hx = toKCC U (cPow U n (V.rad x) (V.hrad0 x) (V.rad_mem h x hx)) := by
  obtain ⟨Wr, hWr⟩ := Submodule.Quotient.mk_surjective _ V.dataW.ifn
  rw [Cf, ← hWr, valAt_innerIFn h Wr x hx]
  have hfib : ifnBc (reduce_extendVF_le T U x h hx) (fibreIFn Wr x) =
      cBox U (V.rad x)⁻¹ (inv_ne_zero (V.hrad0 x)) (base_inv (V.rad_mem h x hx)) := by
    refine ifn_ext_valAt fun w => ?_
    have h₁ := base_subset_ext0 U w
    have hw := coord_mem_ext0 (S := U) w
    rw [ifnBc_ifnBc, valAt_fibreIFn Wr x _ w hw, hWr, ifnBc_cBox]
    by_cases hb : InBox (V.rad x)⁻¹ w
    · rw [V.dataW.valAt_mem _ x w ((V.RW_iff hxB w).mpr hb), valAt_cBox_mem _ _ _ _ _ hb]
    · rw [V.dataW.valAt_not_mem _ x w (fun h' => hb ((V.RW_iff hxB w).mp h')), valAt, valueKCC_cBox_not_mem _ _ _ _ hb,
        map_zero]
  rw [hfib, integral_cBox_inv]

/-- **`∫_{𝔬(x, p(x))} 𝔡(·, v(c_β))`.** -/
theorem valAt_If {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    valAt (ifnBc h (innerIFn T n n (V.Hf D hST))) x hx =
      integralIFn U n (mulIFn U n (ifnBc h (V.Dβ D hST)) (indBall U x (V.rad x) (V.hrad0 x) hx (V.rad_mem h x hx))) := by
  obtain ⟨Hr, hHr⟩ := Submodule.Quotient.mk_surjective _ (V.Hf D hST)
  rw [← hHr, valAt_innerIFn h Hr x hx]
  congr 1
  refine ifn_ext_valAt fun y => ?_
  have h₁ := base_subset_ext0 U y
  have hy := coord_mem_ext0 (S := U) y
  have hxU : ∀ i, (x i).val ∈ ((ext0 U y).C.base : Set M) := fun i => h₁ (hx i)
  rw [ifnBc_ifnBc, valAt_fibreIFn Hr x _ y hy, hHr, Hf, ifnBc_mulIFn, valAt_mulIFn, ifnBc_tensorIFn,
    valAt_tensorIFn _ _ x y hxU hy, ifnBc_cBox, valAt_cBox_mem _ _ _ _ _ (V.inBox_of_ball hxB), one_mul,
    ifnBc_mulIFn, valAt_mulIFn, ifnBc_ifnBc, ifnBc_indBall]
  by_cases hyx : ∀ i, Valued.v (y i - x i) < Valued.v (V.rad x)
  · rw [V.dataQ.valAt_mem _ x y ⟨hxB, (V.mem_pball hxB y).mpr hyx⟩, valAt_indBall_mem _ _ _ _ _ _ _ hyx, one_mul,
      mul_one]
  · rw [V.dataQ.valAt_not_mem _ x y (fun h' => hyx ((V.mem_pball hxB y).mp h'.2)),
      valAt_indBall_not_mem _ _ _ _ _ _ _ hyx, zero_mul, mul_zero]

/-- **Lemma 5.3, values of the density**: `G(x) = 𝐨_{p(x)}^{-n} 𝔡(x, p(x))` for `x ∈ 𝔬(a, v(c))`. -/
theorem valAt_G {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∈ ballV V.a V.c) :
    valAt (ifnBc h (V.dens D hST)) x hx = toKCC U (cPow U n (V.rad x) (V.hrad0 x) (V.rad_mem h x hx)) *
      D.val U (hST.trans h) x hx (V.rad x) (V.hrad0 x) (V.rad_mem h x hx) V.E V.hE (h V.hET) := by
  rw [dens, ifnBc_kccSmul, valAt_kccSmul, ifnBc_mulIFn, valAt_mulIFn, valAt_Cf V h x hx hxB, valAt_If V D hST h x hx hxB,
    kccBc_cPow, ← integral_distPiece D U (hST.trans h) V.cβ V.E V.hcβ V.hE (h V.hcβT) (h V.hET) x hx (V.rad x)
      (V.hrad0 x) (V.rad_mem h x hx) (V.hβ x hxB) ((V.hin x hxB).trans V.hcE) (V.inBox_of_ball hxB)]
  rw [Dβ, ifnBc_ifnBc]
  ring

theorem valAt_Cf_out {U : Setting M} (h : (T.C.base : Set M) ⊆ U.C.base) (x : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hxB : x ∉ ballV V.a V.c) : valAt (ifnBc h V.Cf) x hx = 0 := by
  obtain ⟨Wr, hWr⟩ := Submodule.Quotient.mk_surjective _ V.dataW.ifn
  rw [Cf, ← hWr, valAt_innerIFn h Wr x hx]
  have hfib : ifnBc (reduce_extendVF_le T U x h hx) (fibreIFn Wr x) = 0 := by
    refine ifn_ext_valAt fun w => ?_
    have hw := coord_mem_ext0 (S := U) w
    rw [ifnBc_ifnBc, valAt_fibreIFn Wr x _ w hw, hWr, V.dataW.valAt_not_mem _ x w (fun h' => hxB h'.1), valAt_zero_bc]
  rw [hfib, map_zero]

/-- The density vanishes off the polydisc. -/
theorem dens_supp : mulIFn T n (indBall T V.a V.c V.hc V.ha V.hcT) (V.dens D hST) = V.dens D hST := by
  refine ifn_ext_valAt fun x => ?_
  have h₀ := base_subset_ext0 T x
  have hx := coord_mem_ext0 (S := T) x
  rw [ifnBc_mulIFn, valAt_mulIFn, ifnBc_indBall]
  by_cases hxB : x ∈ ballV V.a V.c
  · rw [valAt_indBall_mem _ _ _ _ _ _ _ hxB, one_mul]
  · rw [valAt_indBall_not_mem _ _ _ _ _ _ _ hxB, zero_mul, dens, ifnBc_kccSmul, valAt_kccSmul, ifnBc_mulIFn,
      valAt_mulIFn, V.valAt_Cf_out h₀ x hx hxB, zero_mul, mul_zero]

/-- A function constant on the polydiscs of the partition. -/
def FConst (f : IFn T n) : Prop :=
  ∀ (U : Setting M) (h : (T.C.base : Set M) ⊆ U.C.base) (x y : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M))
    (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)), x ∈ ballV V.a V.c → y ∈ vfBall x (V.p x) →
      valAt (ifnBc h f) x hx = valAt (ifnBc h f) y hy

theorem constAt_f_ball {f : IFn T n} (hf : V.FConst f) :
    ConstAt V.cβ (mulIFn T n f (indBall T V.a V.c V.hc V.ha V.hcT)) := by
  intro U h x x' hx hx' hxx
  rw [ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_indBall]
  by_cases hxB : x ∈ ballV V.a V.c
  · have hx'p : x' ∈ vfBall x (V.p x) :=
      V.pball_of_close hxB (fun i => by rw [Valuation.map_sub_swap]; exact hxx i)
    have hx'B := V.ball_of_pball hxB hx'p
    rw [hf U h x x' hx hx' hxB hx'p, valAt_indBall_mem _ _ _ _ _ _ _ hxB, valAt_indBall_mem _ _ _ _ _ _ _ hx'B]
  · have hx'B : x' ∉ ballV V.a V.c := fun h' => hxB (V.ball_of_pball h' (V.pball_of_close h' hxx))
    rw [valAt_indBall_not_mem _ _ _ _ _ _ _ hxB, valAt_indBall_not_mem _ _ _ _ _ _ _ hx'B, mul_zero, mul_zero]

theorem hB_Hf : ∀ (U : Setting M) (h : (T.C.base : Set M) ⊆ U.C.base) (x y : Fin n → VF M)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)),
    valAt (ifnBc h (V.Hf D hST)) (Fin.append x y) (append_mem_base hx hy) ≠ 0 →
      valAt (ifnBc h (cBox T V.E V.hE V.hET)) y hy = 1 := by
  intro U h x y hx hy hne
  by_cases hR : V.RQ x y
  · rw [ifnBc_cBox]
    exact valAt_cBox_mem _ _ _ _ _ (V.inBox_of_ball (V.ball_of_pball hR.1 hR.2))
  · exfalso
    apply hne
    rw [Hf, ifnBc_mulIFn, valAt_mulIFn, V.dataQ.valAt_not_mem _ x y hR, zero_mul]

/-- The two-variable integrand `Φ(x, y) = f(x) C(x) 𝟙_{|y| ≤ |E|} H(x, y)`. -/
def Phi (f : IFn T n) : IFn T (n + n) :=
  mulIFn T (n + n) (tensorIFn T n n (mulIFn T n f V.Cf) (cBox T V.E V.hE V.hET)) (V.Hf D hST)

/-- **The other inner integral**: `∫_x Φ(x, y) dx = f(y) 𝟙_B(y) 𝔡(y, v(c_β))`. -/
theorem inner_swap {f : IFn T n} (hf : V.FConst f) :
    innerIFn T n n (permIFn T (n + n) (swapPerm n) (V.Phi D hST f)) =
      mulIFn T n (mulIFn T n f (indBall T V.a V.c V.hc V.ha V.hcT)) (V.Dβ D hST) := by
  refine ifn_ext_valAt fun y => ?_
  have h₀ := base_subset_ext0 T y
  have hy := coord_mem_ext0 (S := T) y
  set U := ext0 T y with hU
  obtain ⟨Pr, hPr⟩ := Submodule.Quotient.mk_surjective _ (permIFn T (n + n) (swapPerm n) (V.Phi D hST f))
  rw [← hPr, valAt_innerIFn h₀ Pr y hy, ifnBc_mulIFn, ifnBc_mulIFn, valAt_mulIFn, valAt_mulIFn, ifnBc_indBall]
  -- values of the fibre at `x`, over `ext0 U x`
  have hval : ∀ (x : Fin n → VF M) (hxU : ∀ i, (x i).val ∈ ((ext0 U x).C.base : Set M))
      (hyU : ∀ i, (y i).val ∈ ((ext0 U x).C.base : Set M)),
      valAt (ifnBc ((base_subset_ext0 T y).trans ((reduce_extendVF_le T U y h₀ hy).trans (base_subset_ext0 U x)))
          (Submodule.Quotient.mk Pr : IFn T (n + n))) (Fin.append y x) (append_mem_base hyU hxU) =
        valAt (ifnBc (h₀.trans (base_subset_ext0 U x)) (V.Phi D hST f)) (Fin.append x y) (append_mem_base hxU hyU) := by
    intro x hxU hyU
    rw [hPr, valAt_permIFn]
    exact valAt_congr_pt _ (append_comp_swap y x) _ _
  by_cases hyB : y ∈ ballV V.a V.c
  · set sc := valAt (ifnBc h₀ f) y hy * valAt (ifnBc h₀ (V.Dβ D hST)) y hy *
      toKCC U (cPow U n (V.rad y) (V.hrad0 y) (V.rad_mem h₀ y hy)) with hsc
    have hfib : ifnBc (reduce_extendVF_le T U y h₀ hy) (fibreIFn Pr y) =
        sc • indBall U y (V.rad y) (V.hrad0 y) hy (V.rad_mem h₀ y hy) := by
      refine ifn_ext_valAt fun x => ?_
      have h₁ := base_subset_ext0 U x
      have hx := coord_mem_ext0 (S := U) x
      have hyU : ∀ i, (y i).val ∈ ((ext0 U x).C.base : Set M) := fun i => h₁ (hy i)
      rw [ifnBc_ifnBc, valAt_fibreIFn Pr y _ x hx, hval x hx hyU, Phi, ifnBc_mulIFn, valAt_mulIFn, ifnBc_tensorIFn,
        valAt_tensorIFn _ _ x y hx hyU, ifnBc_mulIFn, valAt_mulIFn, Hf, ifnBc_mulIFn, valAt_mulIFn, ifnBc_tensorIFn,
        valAt_tensorIFn _ _ x y hx hyU, ifnBc_cBox, valAt_cBox_mem _ _ _ _ _ (V.inBox_of_ball hyB),
        ifnBc_kccSmul, valAt_kccSmul, ifnBc_indBall]
      by_cases hxp : ∀ i, Valued.v (x i - y i) < Valued.v (V.rad y)
      · have hxp' : x ∈ vfBall y (V.p y) := (V.mem_pball hyB x).mpr hxp
        have hxB := V.ball_of_pball hyB hxp'
        rw [V.dataQ.valAt_mem _ x y ⟨hxB, V.pball_symm hyB hxp'⟩, valAt_cBox_mem _ _ _ _ _ (V.inBox_of_ball hxB),
          valAt_indBall_mem _ _ _ _ _ _ _ hxp, V.valAt_Cf (h₀.trans h₁) x hx hxB,
          ← hf (ext0 U x) (h₀.trans h₁) y x hyU hx hyB hxp', hsc, map_mul, map_mul, ← valAt_ifnBc h₁ (ifnBc h₀ f) y hy,
          ← valAt_ifnBc h₁ (ifnBc h₀ (V.Dβ D hST)) y hy, kccBc_cPow, ifnBc_ifnBc, ifnBc_ifnBc,
          cPow_congr (V.hrad0 x) (V.hrad0 y) (V.rad_mem (h₀.trans h₁) x hx) (V.rad_mem (h₀.trans h₁) y hyU)
            (V.rad_eq hyB hxp')]
        ring
      · have hR : ¬ V.RQ x y := fun h' => hxp ((V.mem_pball hyB x).mp (V.pball_symm h'.1 h'.2))
        rw [V.dataQ.valAt_not_mem _ x y hR, valAt_indBall_not_mem _ _ _ _ _ _ _ hxp, zero_mul, mul_zero, mul_zero]
    rw [hfib, integralIFn_smul, integral_indBall', hsc, valAt_indBall_mem _ _ _ _ _ _ _ hyB, mul_one, mul_assoc,
      ← map_mul, mul_comm (cPow U n _ _ _), oPow'_mul_cPow, map_one, mul_one]
  · have hfib : ifnBc (reduce_extendVF_le T U y h₀ hy) (fibreIFn Pr y) = 0 := by
      refine ifn_ext_valAt fun x => ?_
      have h₁ := base_subset_ext0 U x
      have hx := coord_mem_ext0 (S := U) x
      have hyU : ∀ i, (y i).val ∈ ((ext0 U x).C.base : Set M) := fun i => h₁ (hy i)
      have hR : ¬ V.RQ x y := fun h' => hyB (V.ball_of_pball h'.1 h'.2)
      rw [ifnBc_ifnBc, valAt_fibreIFn Pr y _ x hx, hval x hx hyU, Phi, ifnBc_mulIFn, valAt_mulIFn, Hf, ifnBc_mulIFn,
        valAt_mulIFn, V.dataQ.valAt_not_mem _ x y hR, zero_mul, mul_zero, valAt_zero_bc]
    rw [hfib, map_zero, valAt_indBall_not_mem _ _ _ _ _ _ _ hyB, mul_zero, zero_mul]

/-- **Lemma 5.3** (variable `𝔬`-partition, bounded form): for `f` constant on the polydiscs `𝔬(x, p(x))`,
`∫ f(x) 𝐨_{p(x)}^{-n} 𝔡(x, p(x)) dx = 𝔡'(f 𝟙_{𝔬(a, v(c))})`, the density being `V.dens D hST` (`valAt_G`). -/
theorem lemma_5_3 {f : IFn T n} (hf : V.FConst f) :
    integralIFn T n (mulIFn T n f (V.dens D hST)) =
      D.funct T hST (mulIFn T n f (indBall T V.a V.c V.hc V.ha V.hcT)) := by
  have hS : integralIFn T n (mulIFn T n f (V.dens D hST)) = toKCC T (cPow T n V.cβ V.hcβ V.hcβT) *
      integralIFn T n (mulIFn T n (mulIFn T n f (indBall T V.a V.c V.hc V.ha V.hcT)) (V.Dβ D hST)) := by
    rw [dens, mulIFn_comm f, mulIFn_kccSmul_left, integralIFn_smul, mulIFn_comm (mulIFn T n V.Cf _) f, ← mulIFn_assoc,
      ← innerIFn_mul_tensor (mulIFn T n f V.Cf) (cBox T V.E V.hE V.hET) (V.Hf D hST) (V.hB_Hf D hST),
      integralIFn_inner, ← integralIFn_perm (swapPerm n), ← integralIFn_inner (n₁ := n) (n₂ := n)]
    show _ * integralIFn T n (innerIFn T n n (permIFn T (n + n) (swapPerm n) (V.Phi D hST f))) = _
    rw [V.inner_swap D hST hf]
  rw [hS, D.funct_eq T hST _ V.cβ V.E V.hcβ V.hE V.hcβT V.hET (fun x hx => by
      rw [valueKCC_mulIFn, indBall_supp_box V.a V.c V.hc V.ha V.hcT V.E V.haE V.hcE x hx, mul_zero])
    (V.constAt_f_ball hf)]
  rfl

/-- **Corollary 5.4** (bounded form): `𝔡(a, v(c)) = ∫_{𝔬(a, v(c))} 𝐨_{p(x)}^{-n} 𝔡(x, p(x)) dx`. -/
theorem cor_5_4 : integralIFn T n (V.dens D hST) = D.val T hST V.a V.ha V.c V.hc V.hcT V.E V.hE V.hET := by
  have hf : V.FConst (indBall T V.a V.c V.hc V.ha V.hcT) := by
    intro U h x y hx hy hxB hyp
    rw [ifnBc_indBall, valAt_indBall_mem _ _ _ _ _ _ _ hxB, valAt_indBall_mem _ _ _ _ _ _ _ (V.ball_of_pball hxB hyp)]
  have h := V.lemma_5_3 D hST hf
  rw [V.dens_supp D hST] at h
  rw [h, ← D.funct_indBall T hST V.a V.ha V.c V.hc V.hcT V.E V.hE V.hET V.haE V.hcE]
  congr 1
  refine ifn_ext fun x => ?_
  rw [valueKCC_mulIFn]
  by_cases hx : ∀ i, Valued.v (x i - V.a i) < Valued.v V.c
  · rw [valueKCC_indBall_mem _ _ _ _ _ _ hx, mul_one]
  · rw [valueKCC_indBall_not_mem _ _ _ _ _ _ hx, mul_zero]

end VPart

end FourierSection5.Bdd
