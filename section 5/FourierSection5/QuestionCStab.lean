import FourierSection5.BoundedLibrary

/-! # Stabilization data for sums and tensors, and a one-variable criterion -/

set_option autoImplicit false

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

section Addition

variable {S : Setting M} {n : ℕ}

/-- Add distributions by adding their families of ball-value functions. -/
def Dist.add (D₁ D₂ : Dist S n) : Dist S n where
  fam c e hc he := D₁.fam c e hc he + D₂.fam c e hc he
  vanish c e hc he x hx := by
    rw [valueKCC_add, D₁.vanish c e hc he x hx, D₂.vanish c e hc he x hx, add_zero]
  compat T hST c c' e e' hc hc' he he' hcT hc'T heT he'T hv x hx hxe hxe' := by
    simp only [ifnBc_add, valAt_add]
    rw [D₁.compat T hST c c' e e' hc hc' he he' hcT hc'T heT he'T hv x hx hxe hxe',
      D₂.compat T hST c c' e e' hc hc' he he' hcT hc'T heT he'T hv x hx hxe hxe']
  inv T hST c e hc he hcT heT x x' hx hx' hxe hx'e hxx' := by
    simp only [ifnBc_add, valAt_add]
    rw [D₁.inv T hST c e hc he hcT heT x x' hx hx' hxe hx'e hxx',
      D₂.inv T hST c e hc he hcT heT x x' hx hx' hxe hx'e hxx']
  coh T hST c c' e hc hc' he hcT hc'T heT a ha hcc' hae hce := by
    simp only [ifnBc_add, valAt_add, mul_add, mulIFn_add_right, map_add]
    rw [D₁.coh T hST c c' e hc hc' he hcT hc'T heT a ha hcc' hae hce,
      D₂.coh T hST c c' e hc hc' he hcT hc'T heT a ha hcc' hae hce]
  unif e c₁ c₂ he hc₂ heS hc₁S hc₂S := by
    obtain ⟨F₁, hF₁⟩ := D₁.unif e c₁ c₂ he hc₂ heS hc₁S hc₂S
    obtain ⟨F₂, hF₂⟩ := D₂.unif e c₁ c₂ he hc₂ heS hc₁S hc₂S
    refine ⟨F₁ + F₂, fun T hST c hc hcT x hx h₂ h₁ hxe => ?_⟩
    simp only [ifnBc_add, valAt_add]
    rw [hF₁ T hST c hc hcT x hx h₂ h₁ hxe, hF₂ T hST c hc hcT x hx h₂ h₁ hxe]

instance : Add (Dist S n) := ⟨Dist.add⟩

@[simp] theorem Dist.val_add (D₁ D₂ : Dist S n) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (c : VF M) (hc : c ≠ 0)
    (hcT : c.val ∈ (T.C.base : Set M)) (e : VF M) (he : e ≠ 0)
    (heT : e.val ∈ (T.C.base : Set M)) :
    (D₁ + D₂).val T hST a ha c hc hcT e he heT =
      D₁.val T hST a ha c hc hcT e he heT + D₂.val T hST a ha c hc hcT e he heT := by
  unfold Dist.val
  change valAt (ifnBc (sce_le hST hcT heT) (D₁.fam c e hc he + D₂.fam c e hc he)) a ha = _
  rw [ifnBc_add, valAt_add]

@[simp] theorem Dist.add_funct (D₁ D₂ : Dist S n) (T : Setting M)
    (hST : (S.C.base : Set M) ⊆ T.C.base) (f : IFn T n) :
    (D₁ + D₂).funct T hST f = D₁.funct T hST f + D₂.funct T hST f := by
  obtain ⟨d⟩ := exists_sdata f
  have hs := Dist.suppIn_box d.supp
  rw [(D₁ + D₂).funct_eq T hST f d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁ hs d.const,
    D₁.funct_eq T hST f d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁ hs d.const,
    D₂.funct_eq T hST f d.r d.e₁ d.hr0 d.he₁0 d.hr d.he₁ hs d.const]
  unfold Dist.phi
  change toKCC T (cPow T n d.r d.hr0 d.hr) * integralIFn T n
    (mulIFn T n f (ifnBc (sce_le hST d.hr d.he₁)
      (D₁.fam d.r d.e₁ d.hr0 d.he₁0 + D₂.fam d.r d.e₁ d.hr0 d.he₁0))) = _
  rw [ifnBc_add, mulIFn_add_right, map_add, mul_add]

theorem fourierDist_add (D₁ D₂ : Dist S n) :
    fourierDist (D₁ + D₂) = fourierDist D₁ + fourierDist D₂ := by
  apply Dist.ext_funct
  intro T hST f
  simp only [funct_fourierDist, Dist.add_funct]

end Addition

/-- Compare full RV-code graphs over the same parameter base. -/
private theorem vfGammaGraph_max_definable {B : Set M} {n : ℕ}
    {V₁ V₂ : Set (Fin n → VF M)} {p₁ p₂ : (Fin n → VF M) → Gamma M}
    (h₁ : B.Definable LRV (vfGammaGraph V₁ p₁))
    (h₂ : B.Definable LRV (vfGammaGraph V₂ p₂)) :
    B.Definable LRV (vfGammaGraph (V₁ ∩ V₂) (fun a => max (p₁ a) (p₂ a))) := by
  let below (V : Set (Fin n → VF M)) (p : (Fin n → VF M) → Gamma M) :
      Set (Fin n ⊕ Fin 1 → M) :=
    {z | GammaParameters.NonzeroRV (z (.inr 0)) ∧
      ∃ x ∈ V, vfValues x = z ∘ Sum.inl ∧ p x ≤ GammaParameters.codeValue (z (.inr 0))}
  have below_def {V : Set (Fin n → VF M)} {p : (Fin n → VF M) → Gamma M}
      (hp : B.Definable LRV (vfGammaGraph V p)) : B.Definable LRV (below V p) := by
    let k : Fin n ⊕ Fin 1 → (Fin n ⊕ Fin 1) ⊕ Fin 1 := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    have hNZ := (GammaParameters.nonzero_rv_definable B).preimage_comp
      (fun _ : Fin 1 => (Sum.inr 0 : Fin n ⊕ Fin 1))
    have hle := (GammaParameters.raw_le_definable B).preimage_comp
      (![Sum.inr 0, Sum.inl (Sum.inr 0)] : Fin 2 → (Fin n ⊕ Fin 1) ⊕ Fin 1)
    convert hNZ.inter ((hp.preimage_comp k).inter hle).exists_of_finite using 1
    ext z
    change (GammaParameters.NonzeroRV (z (.inr 0)) ∧
      ∃ x ∈ V, vfValues x = z ∘ Sum.inl ∧ p x ≤ GammaParameters.codeValue (z (.inr 0))) ↔
      GammaParameters.NonzeroRV (z (.inr 0)) ∧ ∃ t : Fin 1 → M,
        (Sum.elim z t ∘ k ∈ vfGammaGraph V p) ∧ iLe (t 0) (z (.inr 0))
    constructor
    · rintro ⟨hz, x, hx, hxz, hle⟩
      obtain ⟨t, ht, htp⟩ := GammaParameters.EndpointLogic.codeValue_surjective (p x)
      refine ⟨hz, fun _ => t, ⟨ht, x, hx, hxz, htp⟩, ?_⟩
      exact (GammaParameters.original_le_codeValue_iff _ _ ht hz).mpr (htp.symm ▸ hle)
    · rintro ⟨hz, t, ⟨ht, x, hx, hxz, htp⟩, hle⟩
      change GammaParameters.codeValue (t 0) = p x at htp
      exact ⟨hz, x, hx, hxz, htp ▸ (GammaParameters.original_le_codeValue_iff _ _ ht hz).mp hle⟩
  convert (h₁.inter (below_def h₂)).union (h₂.inter (below_def h₁)) using 1
  ext z
  change (GammaParameters.NonzeroRV (z (.inr 0)) ∧
    ∃ x ∈ V₁ ∩ V₂, vfValues x = z ∘ Sum.inl ∧
      GammaParameters.codeValue (z (.inr 0)) = max (p₁ x) (p₂ x)) ↔
    (z ∈ vfGammaGraph V₁ p₁ ∧ z ∈ below V₂ p₂) ∨
      (z ∈ vfGammaGraph V₂ p₂ ∧ z ∈ below V₁ p₁)
  constructor
  · rintro ⟨hz, x, ⟨hx₁, hx₂⟩, hxz, hzp⟩
    rcases le_total (p₂ x) (p₁ x) with h | h
    · rw [max_eq_left h] at hzp
      exact Or.inl ⟨⟨hz, x, hx₁, hxz, hzp⟩, hz, x, hx₂, hxz, hzp.symm ▸ h⟩
    · rw [max_eq_right h] at hzp
      exact Or.inr ⟨⟨hz, x, hx₂, hxz, hzp⟩, hz, x, hx₁, hxz, hzp.symm ▸ h⟩
  · rintro (⟨⟨hz, x, hx₁, hxz, hzp⟩, _, y, hy₂, hyz, hle⟩ |
        ⟨⟨hz, x, hx₂, hxz, hzp⟩, _, y, hy₁, hyz, hle⟩)
    · have hyx : y = x := vfValues_injective (hyz.trans hxz.symm)
      subst y
      exact ⟨hz, x, ⟨hx₁, hy₂⟩, hxz, hzp.trans (max_eq_left (hzp ▸ hle)).symm⟩
    · have hyx : y = x := vfValues_injective (hyz.trans hxz.symm)
      subst y
      exact ⟨hz, x, ⟨hy₁, hx₂⟩, hxz, hzp.trans (max_eq_right (hzp ▸ hle)).symm⟩

section SumStabilization

variable {S : Setting M} {n : ℕ} {D₁ D₂ : Dist S n}

/-- The sum is stable on the intersection, with the finer of the two radii at each point. -/
def Dist.Stab.add (K₁ : D₁.Stab) (K₂ : D₂.Stab) : (D₁ + D₂).Stab where
  V := K₁.V ∩ K₂.V
  p := fun a => max (K₁.p a) (K₂.p a)
  V_def := by
    rw [Set.image_inter vfValues_injective]
    exact K₁.V_def.inter K₂.V_def
  V_open := K₁.V_open.inter K₂.V_open
  p_def := vfGammaGraph_max_definable K₁.p_def K₂.p_def
  p_part := fun a ha b hb hab => by
    change max (K₁.p b) (K₂.p b) = max (K₁.p a) (K₂.p a)
    rw [K₁.p_part a ha.1 b hb.1 (vfBall_anti (le_max_left _ _) hab),
      K₂.p_part a ha.2 b hb.2 (vfBall_anti (le_max_right _ _) hab)]
  ball_sub := fun a ha b hab =>
    ⟨K₁.ball_sub a ha.1 (vfBall_anti (le_max_left _ _) hab),
      K₂.ball_sub a ha.2 (vfBall_anti (le_max_right _ _) hab)⟩
  const := fun T hST a b ha hb haV hab c hc hcT e he heT hae hbe hce => by
    rw [Dist.val_add, Dist.val_add,
      K₁.const T hST a b ha hb haV.1 (vfBall_anti (le_max_left _ _) hab)
        c hc hcT e he heT hae hbe hce,
      K₂.const T hST a b ha hb haV.2 (vfBall_anti (le_max_right _ _) hab)
        c hc hcT e he heT hae hbe hce]

end SumStabilization

section TensorStabilization

private theorem vfGammaGraph_comp_definable {B : Set M} {m n : ℕ} (f : Fin m → Fin n)
    {V : Set (Fin m → VF M)} {p : (Fin m → VF M) → Gamma M}
    (hp : B.Definable LRV (vfGammaGraph V p)) :
    B.Definable LRV (vfGammaGraph ((fun a => a ∘ f) ⁻¹' V) (fun a => p (a ∘ f))) := by
  let e : Fin m ⊕ Fin 1 → Fin n ⊕ Fin 1 := Sum.map f id
  have hVF := (SpecialTransformations.Section8.vfRawUniverse_definable B n).preimage_comp
    (Sum.inl : Fin n → Fin n ⊕ Fin 1)
  convert hVF.inter (hp.preimage_comp e) using 1
  ext z
  constructor
  · rintro ⟨hnz, a, ha, heq, hv⟩
    refine ⟨?_, hnz, a ∘ f, ha, ?_, hv⟩
    · intro i
      change iVF (z (.inl i))
      have hi : (a i).val = z (.inl i) := congrFun heq i
      exact hi ▸ (a i).property
    · exact funext fun i => congrFun heq (f i)
  · rintro ⟨hz, hnz, b, hb, heq, hv⟩
    let a : Fin n → VF M := fun i => ⟨z (.inl i), hz i⟩
    have hab : a ∘ f = b := vfValues_injective heq.symm
    exact ⟨hnz, a, by simpa only [Set.mem_preimage, hab] using hb, rfl, hv.trans (congrArg p hab.symm)⟩

private theorem mem_vfBall_split {n₁ n₂ : ℕ} {a b : Fin (n₁ + n₂) → VF M} {γ : Gamma M} :
    b ∈ vfBall a γ ↔
      b ∘ Fin.castAdd n₂ ∈ vfBall (a ∘ Fin.castAdd n₂) γ ∧
      b ∘ Fin.natAdd n₁ ∈ vfBall (a ∘ Fin.natAdd n₁) γ := by
  have h := mem_vfBall_append (a ∘ Fin.castAdd n₂) (b ∘ Fin.castAdd n₂)
    (a ∘ Fin.natAdd n₁) (b ∘ Fin.natAdd n₁) γ
  rw [show Fin.append (a ∘ Fin.castAdd n₂) (a ∘ Fin.natAdd n₁) = a from append_split a,
    show Fin.append (b ∘ Fin.castAdd n₂) (b ∘ Fin.natAdd n₁) = b from append_split b] at h
  exact h

/-- Stabilization for a tensor product, on the product of the two open sets. -/
def tensorDist_stab {S : Setting M} {n₁ n₂ : ℕ} {D₁ : Dist S n₁} {D₂ : Dist S n₂}
    (K₁ : D₁.Stab) (K₂ : D₂.Stab) : (tensorDist D₁ D₂).Stab := by
  let left (a : Fin (n₁ + n₂) → VF M) := a ∘ Fin.castAdd n₂
  let right (a : Fin (n₁ + n₂) → VF M) := a ∘ Fin.natAdd n₁
  have hp := vfGammaGraph_max_definable
    (vfGammaGraph_comp_definable (Fin.castAdd n₂) K₁.p_def)
    (vfGammaGraph_comp_definable (Fin.natAdd n₁) K₂.p_def)
  refine {
    V := (fun a => (left a, right a)) ⁻¹' (K₁.V ×ˢ K₂.V)
    p := fun a => max (K₁.p (left a)) (K₂.p (right a))
    V_def := domain_definable hp
    V_open := ?_
    p_def := hp
    p_part := ?_
    ball_sub := ?_
    const := ?_ }
  · exact (K₁.V_open.prod K₂.V_open).preimage
      ((continuous_pi fun i => continuous_apply (Fin.castAdd n₂ i)).prodMk
        (continuous_pi fun i => continuous_apply (Fin.natAdd n₁ i)))
  · intro a ha b hb hab
    obtain ⟨h₁, h₂⟩ := mem_vfBall_split.mp hab
    change max (K₁.p (left b)) (K₂.p (right b)) = max (K₁.p (left a)) (K₂.p (right a))
    rw [K₁.p_part (left a) ha.1 (left b) hb.1 (vfBall_anti (le_max_left _ _) h₁),
      K₂.p_part (right a) ha.2 (right b) hb.2 (vfBall_anti (le_max_right _ _) h₂)]
  · intro a ha b hab
    obtain ⟨h₁, h₂⟩ := mem_vfBall_split.mp hab
    exact ⟨K₁.ball_sub (left a) ha.1 (vfBall_anti (le_max_left _ _) h₁),
      K₂.ball_sub (right a) ha.2 (vfBall_anti (le_max_right _ _) h₂)⟩
  · intro T hST a b ha hb haV hab c hc hcT e he heT hae hbe hce
    obtain ⟨a₁, a₂, rfl⟩ : ∃ a₁ a₂, Fin.append a₁ a₂ = a := ⟨_, _, append_split a⟩
    obtain ⟨b₁, b₂, rfl⟩ : ∃ b₁ b₂, Fin.append b₁ b₂ = b := ⟨_, _, append_split b⟩
    obtain ⟨ha₁V, ha₂V⟩ : a₁ ∈ K₁.V ∧ a₂ ∈ K₂.V := by
      simpa only [Set.mem_preimage, Set.mem_prod, left, right, Function.comp_def,
        Fin.append_left, Fin.append_right] using haV
    obtain ⟨h₁, h₂⟩ := mem_vfBall_split.mp hab
    simp only [left, right, Function.comp_def, Fin.append_left, Fin.append_right] at h₁ h₂
    obtain ⟨ha₁e, ha₂e⟩ := (inBox_append_iff e a₁ a₂).mp hae
    obtain ⟨hb₁e, hb₂e⟩ := (inBox_append_iff e b₁ b₂).mp hbe
    rw [show hb = append_mem_base (append_mem_left hb) (append_mem_right hb) from rfl,
      show ha = append_mem_base (append_mem_left ha) (append_mem_right ha) from rfl,
      val_tensorDist D₁ D₂ T hST b₁ b₂ (append_mem_left hb) (append_mem_right hb) c hc hcT e he heT hb₁e hb₂e,
      val_tensorDist D₁ D₂ T hST a₁ a₂ (append_mem_left ha) (append_mem_right ha) c hc hcT e he heT ha₁e ha₂e,
      K₁.const T hST a₁ b₁ (append_mem_left ha) (append_mem_left hb) ha₁V
        (vfBall_anti (le_max_left _ _) h₁) c hc hcT e he heT ha₁e hb₁e hce,
      K₂.const T hST a₂ b₂ (append_mem_right ha) (append_mem_right hb) ha₂V
        (vfBall_anti (le_max_right _ _) h₂) c hc hcT e he heT ha₂e hb₂e hce]

end TensorStabilization

section UnaryStab

variable {S : Setting M}

private theorem unary_vminG_eq {a : Fin 1 → VF M} (ha : a ≠ 0) :
    ∃ ha₀ : a 0 ≠ 0, vminG a = finiteValue (a 0) ha₀ := by
  have ha₀ : a 0 ≠ 0 := fun h => ha (funext fun i => by fin_cases i; exact h)
  exact ⟨ha₀, vminG_eq ha₀ (fun i => by fin_cases i; exact le_rfl)⟩

private theorem unary_vminG_on_ball {a b : Fin 1 → VF M} {δ : Gamma M} (ha : a ≠ 0)
    (hab : b ∈ vfBall a (max (vminG a) δ)) : vminG b = vminG a ∧ b ≠ 0 := by
  obtain ⟨ha₀, hpa⟩ := unary_vminG_eq ha
  have hab' := vfBall_anti (le_max_left (vminG a) δ) hab
  obtain ⟨hv, _, hb₀⟩ := ball_vmin ha₀ (fun i => by fin_cases i; exact le_rfl) hab'
  have hb : b ≠ 0 := fun he => hb₀ (congrFun he 0)
  obtain ⟨_, hpb⟩ := unary_vminG_eq hb
  exact ⟨hpb.trans (((finiteValue_eq_iff _ _ _ _).mpr hv).trans hpa.symm), hb⟩

private theorem gammaNamed_inv {η : Gamma M} (hη : Bounded.GammaNamed (S.C.base : Set M) η) :
    Bounded.GammaNamed (S.C.base : Set M) η⁻¹ := by
  have hη' : η ∈ GammaDcl (S.C.base : Set M) :=
    ⟨raw_definableOver_sorted S.hc _ _ _ hη (fun z hz i => by
      fin_cases i
      exact hz.choose), fun _ hz => hz.choose⟩
  exact (gammaDcl_inv hη').1.raw_definable

/-- Stabilization off zero from constancy on discs of radius `max(v(a), -η)`.
The additive value-group notation `-η` is represented by `η⁻¹`. -/
def Dist.Stab.ofUnary (D : Dist S 1) (η : Gamma M)
    (hη : Bounded.GammaNamed (S.C.base : Set M) η)
    (h : ∀ (T : Setting M) (hST : (S.C.base : Set M) ⊆ T.C.base) (a b : Fin 1 → VF M)
      (ha : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hb : ∀ i, (b i).val ∈ (T.C.base : Set M)),
      a 0 ≠ 0 → max (vfValue (a 0)) (η⁻¹).val < vfValue (b 0 - a 0) →
      ∀ (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M)),
        D.ball T hST b hb (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT) =
          D.ball T hST a ha (finiteValue c hc) (T.finiteValue_named_of_mem c hc hcT)) : D.Stab where
  V := {a | a ≠ 0}
  p := fun a => max (vminG a) η⁻¹
  V_def := nonzeroSet_definable _ S.zero_mem_base
  V_open := isOpen_ne
  p_def := by
    have hp : (S.C.base : Set M).Definable LRV (vfGammaGraph {a : Fin 1 → VF M | a ≠ 0} vminG) := by
      rw [vminGraph_eq]
      exact vminRaw_definable _ S.zero_mem_base
    simpa only [Set.inter_univ] using vfGammaGraph_max_definable hp (constGraph_definable (gammaNamed_inv hη))
  p_part := fun _ ha _ _ hab => congrArg (fun δ => max δ η⁻¹) (unary_vminG_on_ball ha hab).1
  ball_sub := fun _ ha _ hab => (unary_vminG_on_ball ha hab).2
  const := by
    intro T hST a b ha hb haV hab c hc hcT e he heT hae hbe hce
    obtain ⟨ha₀, hpa⟩ := unary_vminG_eq haV
    have hval : (max (vminG a) η⁻¹).val = max (vfValue (a 0)) (η⁻¹).val := by
      rw [hpa]
      exact Monotone.map_max (fun _ _ hle => hle)
    have hab₀ := hab 0
    change (max (vminG a) η⁻¹).val < vfValue (b 0 - a 0) at hab₀
    rw [hval] at hab₀
    have hδ := T.finiteValue_named_of_mem c hc hcT
    rw [← D.ball_eq_val T hST b hb c hc hcT e he heT hbe hce hδ,
      ← D.ball_eq_val T hST a ha c hc hcT e he heT hae hce hδ]
    exact h T hST a b ha hb ha₀ hab₀ c hc hcT

end UnaryStab

#print axioms Dist.add
#print axioms Dist.val_add
#print axioms Dist.add_funct
#print axioms fourierDist_add
#print axioms Dist.Stab.add
#print axioms tensorDist_stab
#print axioms Dist.Stab.ofUnary

end FourierSection5.Bdd
