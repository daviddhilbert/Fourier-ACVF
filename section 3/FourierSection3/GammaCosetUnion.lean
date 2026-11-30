import FourierSection3.UniformizeMixed
import FourierSection3.OODecomposition

/-!
# Unions of cosets of `𝒪` over `RV`-parameters

**Theorem** (`finite_cosets_over_rv`; step of the proof of Lemma B with `Γ`-parameters). Let
`Ex ⊆ VF^p × RV^l × VF` be definable over `S`, such that for every `a ∈ VF^p` and every `t ∈ RV^l` the
fibre `Ex_{a,t} ⊆ VF` is invariant under translation by `𝒪` and is a finite union of cosets of `𝒪`.
Then for every `a` the union `⋃_t Ex_{a,t}` is still a finite union of cosets of `𝒪`.

Proof. Fix `a` and `t`. The cosets of `𝒪` in `Ex_{a,t}` form a finite family of closed balls definable
over `S ∪ a ∪ t` (`cosetBalls`, `cosetBalls_definable`); by *Special transformations*, Lemma 3.10
(`lemma_3_10_gamma_base`), each has a centre definable, hence algebraic, over `S ∪ a ∪ t`. By its
Lemma 3.3 for bases with `RV`-names (`lemma_3_3_gamma_base`), `RV` parameters do not enlarge the
algebraic closure in `VF`: the centres are algebraic over `S ∪ a`. So every point of
`U_a = ⋃_t Ex_{a,t}`, a set definable over `S ∪ a`, lies in `F + 𝒪` for a finite set `F` definable over
`S ∪ a`, and by compactness (`gamma_finite_witnesses`) finitely many such `F` suffice.

For `Γ`-parameters coded by `t` (`γ = vrv(t)`), this is the finiteness of `C(a) = ⋃_γ C(a, γ)`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (vfValues)
open SpecialTransformations.Section5 (subCode subCode_eq)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Cosets of `𝒪` as closed balls -/

/-- The code `(c, 1, 1)` of the closed ball `c + 𝒪`. -/
def ooCode (c : VFType (M := M)) : Fin 3 → M := ![c.val, (1 : VFType (M := M)).val, (1 : VFType (M := M)).val]

theorem ooCode_vf (c : VFType (M := M)) : ∀ i, iVF (ooCode c i) := fun i => by
  fin_cases i
  · exact c.property
  · exact (1 : VFType (M := M)).property
  · exact (1 : VFType (M := M)).property

/-- The coset `c + 𝒪`, as raw elements. -/
def ooBody (c : VFType (M := M)) : Set M := Subtype.val '' {x : VFType (M := M) | x - c ∈ OOset}

theorem ooBody_eq_of_sub {c c' : VFType (M := M)} (h : c - c' ∈ OOset) : ooBody c = ooBody c' := by
  ext y
  constructor
  · rintro ⟨(x : VFType (M := M)), hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    show x - c' ∈ OOset
    have hx' : x - c ∈ OOset := hx
    have : x - c' = (x - c) + (c - c') := by abel
    rw [this]; exact OOset_add hx' h
  · rintro ⟨(x : VFType (M := M)), hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    show x - c ∈ OOset
    have hx' : x - c' ∈ OOset := hx
    have : x - c = (x - c') - (c - c') := by abel
    rw [this]; exact OOset_sub hx' h

omit [M ⊨ Axioms.ACVF] in
theorem mem_rawBall_iff (t : Fin 3 → M) (x : M) :
    x ∈ ClosedBallCodes.rawBall t ↔ (∀ i, iVF (t i)) ∧ iVF x ∧
      (t 2 = iVFZero ∨ iLe (iRv (t 1)) (iRv (iVFAdd x (iVFNeg (t 0))))) := by
  show ((∀ i, iVF (t i)) ∧ iVF x ∧ ClosedBallCodes.body.Realize Fin.elim0 (ClosedBallCodes.tuple t x)) ↔ _
  rw [ClosedBallCodes.body_realize]

theorem rawBall_ooCode (c : VFType (M := M)) : ClosedBallCodes.rawBall (ooCode c) = ooBody c := by
  ext y
  rw [mem_rawBall_iff]
  constructor
  · rintro ⟨-, hy, h⟩
    let x : VFType (M := M) := ⟨y, hy⟩
    refine ⟨x, ?_, rfl⟩
    rcases h with h | h
    · exact absurd (show (1 : VFType (M := M)) = 0 from Subtype.ext h) one_ne_zero
    · have hd : (x - c).val = iVFAdd y (iVFNeg c.val) := by rw [sub_eq_add_neg]; rfl
      have h' : iLe (CanonicalRV.encodedRv (1 : VFType (M := M))).val (CanonicalRV.encodedRv (x - c)).val := by
        change iLe (iRv (1 : VFType (M := M)).val) (iRv (x - c).val)
        rw [hd]; exact h
      have := (Values.vrv_le_iff _ _).mpr h'
      show x - c ∈ OOset
      rw [mem_OOset_iff]
      exact (le_of_eq vval_one.symm).trans (show vval (1 : VFType (M := M)) ≤ vval (x - c) from this)
  · rintro ⟨(x : VFType (M := M)), hx, rfl⟩
    refine ⟨ooCode_vf c, x.property, Or.inr ?_⟩
    have hd : (x - c).val = iVFAdd x.val (iVFNeg c.val) := by rw [sub_eq_add_neg]; rfl
    change iLe (iRv (1 : VFType (M := M)).val) (iRv (iVFAdd x.val (iVFNeg c.val)))
    rw [← hd]
    apply (Values.vrv_le_iff (CanonicalRV.encodedRv (1 : VFType (M := M))) (CanonicalRV.encodedRv (x - c))).mp
    show vval (1 : VFType (M := M)) ≤ vval (x - c)
    rw [vval_one]; exact (mem_OOset_iff _).mp hx

/-- The closed ball `c + 𝒪`. -/
def ooBall (c : VFType (M := M)) : ClosedBallCodes.ClosedBall M :=
  Quotient.mk _ (⟨ooCode c, ooCode_vf c⟩ : ClosedBallCodes.Code M)

theorem underlying_ooBall (c : VFType (M := M)) : ClosedBallCodes.underlying (ooBall c) = ooBody c :=
  rawBall_ooCode c

/-- The cosets of `𝒪` contained in a set `U ⊆ VF`. -/
def cosetBalls (U : Set M) : Set (ClosedBallCodes.ClosedBall M) :=
  {D | ∃ c : VFType (M := M), c.val ∈ U ∧ ClosedBallCodes.underlying D = ooBody c}

/-- The ball-membership relation `x ∈ rawBall t`, as a set of tuples `(t, x)`. -/
def ballRel : Set (Fin 4 → M) := {z | (∀ i, iVF (z i)) ∧ ClosedBallCodes.body.Realize Fin.elim0 z}

theorem ballRel_definable (B : Base (M := M)) : DefinableOverBase B (fun _ => .vf) (ballRel (M := M)) := by
  let p : SpecialTransformations.Section3.Parameters B.real :=
    ⟨0, Fin.elim0, fun _ => .vf, (fun i => i.elim0), (fun i => i.elim0)⟩
  exact real_definableOverBase B _ _ ⟨p, ClosedBallCodes.body, ClosedBallCodes.body_sorted, rfl⟩

omit [M ⊨ Axioms.ACVF] in
theorem mem_ballRel_append (t : Fin 3 → M) (x : M) :
    (Fin.append t ![x] : Fin (3+1) → M) ∈ ballRel ↔ x ∈ ClosedBallCodes.rawBall t := by
  have he : (Fin.append t ![x] : Fin (3+1) → M) = ClosedBallCodes.tuple t x := by
    funext i; fin_cases i <;> rfl
  rw [he]
  constructor
  · rintro ⟨hs, hb⟩
    refine ⟨fun i => ?_, hs 3, hb⟩
    fin_cases i
    · exact hs 0
    · exact hs 1
    · exact hs 2
  · rintro ⟨ht, hx, hb⟩
    refine ⟨fun i => ?_, hb⟩
    fin_cases i
    · exact ht 0
    · exact ht 1
    · exact ht 2
    · exact hx

/-- **The cosets of `𝒪` in a definable `𝒪`-invariant set form a definable family of closed balls.** -/
theorem cosetBalls_definable (B : Base (M := M)) (S : Setting M) (hSB : S.base.real ⊆ B.real)
    (hSBg : S.base.gamma ⊆ B.gamma) (U : Set M) (hU : DefinableAtBase B .vf U)
    (hinv : ∀ c c' : VFType (M := M), c - c' ∈ OOset → (c.val ∈ U ↔ c'.val ∈ U)) :
    DefinableOverBase B (fun _ => .vf) (ClosedBallCodes.pullback (cosetBalls U)) := by
  let s4 : Fin (3+1) → SortTag := fun _ => .vf
  have hG := (ballRel_definable B).preimage_real s4 (fun i : Fin 4 => (i : Fin (3+1)))
  have hO := (ooRaw_definable S).mono hSB hSBg
  have hOO : DefinableOverBase B s4 {z | ![subCode (z 3) (z 0)] ∈ {y : Fin 1 → M | y 0 ∈ ooRaw} ∧
      z ∈ sortedUniverse s4} :=
    DefinableOverBase.preimage_real_map hO s4 _
      (fun k => by fin_cases k; exact SpecialTransformations.Section5.subCode_definable B.real _ _)
  have hU4 := real_definableOverBase B s4 _ (sortedUniverse_definable B.real s4)
  let G' : Set (Fin (3+1) → M) := {z | z ∘ (fun i : Fin 4 => (i : Fin (3+1))) ∈ ballRel ∧ z ∈ sortedUniverse s4}
  let OO' : Set (Fin (3+1) → M) := {z | ![subCode (z 3) (z 0)] ∈ {y : Fin 1 → M | y 0 ∈ ooRaw} ∧
    z ∈ sortedUniverse s4}
  let Φ : Set (Fin (3+1) → M) := (G' ∩ OO') ∪ (sortedUniverse s4 \ (G' ∪ OO'))
  have hΦ : DefinableOverBase B (Fin.append (fun _ : Fin 3 => SortTag.vf) (fun _ : Fin 1 => SortTag.vf)) Φ := by
    rw [append_const_vf]
    exact (hG.inter hOO).union (hU4.sdiff (hG.union hOO))
  have hall := forall_block hΦ
  have hU0 := DefinableOverBase.preimage_real hU (fun _ : Fin 3 => SortTag.vf) (fun _ : Fin 1 => (0 : Fin 3))
  convert hall.inter hU0 using 1
  ext t
  have hb : ∀ x : M, (Fin.append t ![x] : Fin (3+1) → M) ∘ (fun i : Fin 4 => (i : Fin (3+1))) =
      Fin.append t ![x] := fun _ => rfl
  have h3 : ∀ x : M, (Fin.append t ![x] : Fin (3+1) → M) 3 = x := fun x => by
    show Fin.append t ![x] (Fin.natAdd 3 0) = x; rw [Fin.append_right]; rfl
  have h0 : ∀ x : M, (Fin.append t ![x] : Fin (3+1) → M) 0 = t 0 := fun x => by
    show Fin.append t ![x] (Fin.castAdd 1 0) = t 0; rw [Fin.append_left]
  constructor
  · rintro ⟨ht, c, hcU, hc⟩
    have hrb : ClosedBallCodes.rawBall t = ooBody c := hc
    have ht0 : t 0 ∈ ooBody c := by
      rw [← hrb, mem_rawBall_iff]
      refine ⟨ht, ht 0, ?_⟩
      by_cases h2 : t 2 = iVFZero
      · exact Or.inl h2
      · right
        let t0 : VFType (M := M) := ⟨t 0, ht 0⟩
        have hd : (t0 - t0).val = iVFAdd (t 0) (iVFNeg (t 0)) := by rw [sub_eq_add_neg]; rfl
        have hz : iVFAdd (t 0) (iVFNeg (t 0)) = (0 : VFType (M := M)).val := by rw [← hd, sub_self]
        rw [hz]
        apply (Values.vrv_le_iff ⟨iRv (t 1), (CanonicalRV.encodedRv ⟨t 1, ht 1⟩).property⟩
          (CanonicalRV.encodedRv (0 : VFType (M := M)))).mp
        rw [Values.vf_value_zero, ← Values.infinity_eq_zero]
        exact Values.le_infinity _
    obtain ⟨(t0 : VFType (M := M)), ht0', ht0e⟩ := ht0
    have hcb : ooBody c = ooBody t0 := ooBody_eq_of_sub (by
      have := ooSub.neg_mem ht0'; rwa [neg_sub] at this)
    refine ⟨⟨ht, fun y hy => ?_⟩, ⟨?_, ht⟩⟩
    · have hy' : ∀ k, iVF (y k) := hy
      have key : (Fin.append t ![y 0] : Fin (3+1) → M) ∈ ballRel ↔
          subCode (y 0) (t 0) ∈ ooRaw := by
        rw [mem_ballRel_append, hrb, hcb]
        constructor
        · rintro ⟨x, hx, hxe⟩
          rw [← hxe, ← ht0e]
          exact (subCode_mem_ooRaw x t0).mpr hx
        · intro h
          let x : VFType (M := M) := ⟨y 0, hy' 0⟩
          refine ⟨x, ?_, rfl⟩
          have := (subCode_mem_ooRaw x t0).mp (by rw [ht0e]; exact h)
          exact this
      have hy1 : (Fin.append t y : Fin (3+1) → M) = Fin.append t ![y 0] := by
        congr 1; funext k; fin_cases k; rfl
      have hs : (Fin.append t y : Fin (3+1) → M) ∈ sortedUniverse s4 := fun k => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · simp only [Fin.append_left]; exact ht i
        · simp only [Fin.append_right]; exact hy' i
      by_cases hin : (Fin.append t y : Fin (3+1) → M) ∈ ballRel
      · left
        refine ⟨⟨hin, hs⟩, ?_, hs⟩
        rw [hy1] at hin ⊢
        show ![subCode ((Fin.append t ![y 0] : Fin (3+1) → M) 3)
          ((Fin.append t ![y 0] : Fin (3+1) → M) 0)] ∈ {y : Fin 1 → M | y 0 ∈ ooRaw}
        rw [h3, h0]
        exact key.mp hin
      · right
        refine ⟨hs, ?_⟩
        rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact hin h1
        · apply hin
          rw [hy1] at h1 ⊢
          apply key.mpr
          have := h1
          simp only [Set.mem_ofPred_eq, h3, h0, Matrix.cons_val_fin_one] at this
          exact this
    · show t 0 ∈ U
      have := (hinv c t0 (by have := ooSub.neg_mem ht0'; rw [neg_sub] at this; exact (by
          have e : c - t0 = -(t0 - c) := by abel
          rw [e]; exact ooSub.neg_mem ht0'))).mp hcU
      rw [← ht0e]; exact this
  · rintro ⟨⟨ht, hall'⟩, ⟨htU, -⟩⟩
    let t0 : VFType (M := M) := ⟨t 0, ht 0⟩
    refine ⟨ht, ⟨t0, htU, ?_⟩⟩
    show ClosedBallCodes.rawBall t = ooBody t0
    ext y
    constructor
    · intro hy
      have hyv : iVF y := ((mem_rawBall_iff t y).mp hy).2.1
      have hmem := hall' ![y] (fun k => by fin_cases k; exact hyv)
      have hin : (Fin.append t ![y] : Fin (3+1) → M) ∈ ballRel := (mem_ballRel_append t y).mpr hy
      rcases hmem with ⟨-, hoo, -⟩ | ⟨-, hn⟩
      · have hoo' : subCode y (t 0) ∈ ooRaw := by
          simpa only [Set.mem_ofPred_eq, h3, h0, Matrix.cons_val_fin_one] using hoo
        let x : VFType (M := M) := ⟨y, hyv⟩
        exact ⟨x, (subCode_mem_ooRaw x t0).mp hoo', rfl⟩
      · exact absurd (Or.inl ⟨hin, fun k => by
          refine Fin.addCases (fun i => ?_) (fun i => ?_) k
          · simp only [Fin.append_left]; exact ht i
          · simp only [Fin.append_right]; fin_cases i; exact hyv⟩) hn
    · rintro ⟨(x : VFType (M := M)), hx, rfl⟩
      have hmem := hall' ![x.val] (fun k => by fin_cases k; exact x.property)
      have hoo : subCode x.val (t 0) ∈ ooRaw := (subCode_mem_ooRaw x t0).mpr hx
      rcases hmem with ⟨⟨hin, -⟩, -, -⟩ | ⟨hs, hn⟩
      · exact (mem_ballRel_append t x.val).mp hin
      · exfalso
        apply hn
        right
        refine ⟨?_, hs⟩
        show _ ∈ {y : Fin 1 → M | y 0 ∈ ooRaw}
        simp only [Set.mem_ofPred_eq, h3, h0, Matrix.cons_val_fin_one]
        exact hoo

/-! ### The theorem -/

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem range_fin_append {α : Type} {p q : ℕ} (u : Fin p → α) (v : Fin q → α) :
    Set.range (Fin.append u v) = Set.range u ∪ Set.range v := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact Or.inl ⟨i, (Fin.append_left u v i).symm⟩
    · exact Or.inr ⟨j, (Fin.append_right u v j).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd q i, Fin.append_left u v i⟩
    · exact ⟨Fin.natAdd p j, Fin.append_right u v j⟩

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem fin1_eta {α : Type} (z : Fin 1 → α) : z = ![z 0] := funext fun i => by fin_cases i; rfl

/-- `(a, t, d) ↦ (a, (d, t))`. -/
def idxATD (p l : ℕ) : Fin ((p + l) + 1) → Fin (p + (1 + l)) :=
  Fin.addCases (Fin.addCases (fun i => Fin.castAdd (1 + l) i) (fun j => Fin.natAdd p (Fin.natAdd 1 j)))
    (fun _ => Fin.natAdd p (Fin.castAdd l 0))

omit [LRV.Structure M] [M ⊨ Axioms.ACVF] in
theorem append_comp_idxATD {α : Type} {p l : ℕ} (a : Fin p → α) (t : Fin l → α) (z : Fin 1 → α) :
    (Fin.append a (Fin.append z t) : Fin (p + (1 + l)) → α) ∘ idxATD p l = Fin.append (Fin.append a t) z := by
  funext k
  refine Fin.addCases (fun k' => ?_) (fun j => ?_) k
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k'
    · simp only [Function.comp_apply, idxATD, Fin.addCases_left, Fin.append_left]
    · simp only [Function.comp_apply, idxATD, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right]
  · simp only [Function.comp_apply, idxATD, Fin.addCases_right, Fin.append_right, Fin.append_left]
    fin_cases j; rfl

variable (S : Setting M)

/-- **Unions of cosets of `𝒪` over `RV`-parameters.** If every fibre `Ex_{a,t}` of a set
`Ex ⊆ VF^p × RV^l × VF` definable over `S` is an `𝒪`-invariant finite union of cosets of `𝒪`, then for
every `a` so is `⋃_t Ex_{a,t}`. -/
theorem finite_cosets_over_rv {p l : ℕ} (Ex : Set (Fin ((p + l) + 1) → M))
    (hEx : DefinableOverBase S.base (Fin.append (Fin.append (fun _ : Fin p => SortTag.vf)
      (fun _ : Fin l => SortTag.rv)) (fun _ : Fin 1 => SortTag.vf)) Ex)
    (hinv : ∀ (a : Fin p → VFType (M := M)) (t : Fin l → M), (∀ j, iRV (t j)) →
      ∀ d d' : VFType (M := M), d - d' ∈ OOset →
        (Fin.append (Fin.append (vfValues a) t) ![d.val] ∈ Ex ↔
          Fin.append (Fin.append (vfValues a) t) ![d'.val] ∈ Ex))
    (hfin : ∀ (a : Fin p → VFType (M := M)) (t : Fin l → M), (∀ j, iRV (t j)) →
      ∃ Fs : Finset (VFType (M := M)), ∀ d : VFType (M := M),
        Fin.append (Fin.append (vfValues a) t) ![d.val] ∈ Ex → ∃ c ∈ Fs, d - c ∈ OOset)
    (a : Fin p → VFType (M := M)) :
    ∃ Fs : Finset (VFType (M := M)), ∀ (t : Fin l → M), (∀ j, iRV (t j)) → ∀ d : VFType (M := M),
      Fin.append (Fin.append (vfValues a) t) ![d.val] ∈ Ex → ∃ c ∈ Fs, d - c ∈ OOset := by
  let Ba : Base (M := M) := ⟨S.base.real ∪ Set.range (vfValues a), S.base.gamma⟩
  have hsmall : Cardinal.mk Ba.real < S.C.κ :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt S.C.uncountable.le S.C.small (S.finite_small _))
  -- Step 1: centres algebraic over `S ∪ a`
  have hcentre : ∀ (t : Fin l → M), (∀ j, iRV (t j)) → ∀ d : VFType (M := M),
      Fin.append (Fin.append (vfValues a) t) ![d.val] ∈ Ex →
      ∃ F : Set M, DefinableAtBase Ba .vf F ∧ F.Finite ∧ ∃ c : VFType (M := M), c.val ∈ F ∧ d - c ∈ OOset := by
    intro t ht d hd
    let Bt : Base (M := M) := ⟨(S.base.real ∪ Set.range (fun i => (a i).val)) ∪ Set.range t, S.base.gamma⟩
    let U : Set M := {y | Fin.append (Fin.append (vfValues a) t) ![y] ∈ Ex}
    have hat : ∀ i, sortEval (Fin.append (fun _ : Fin p => SortTag.vf) (fun _ : Fin l => SortTag.rv) i)
        (Fin.append (vfValues a) t i) := fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]; exact (a j).property
      · simp only [Fin.append_right]; exact ht j
    have hfib := fibreAt_definable hEx (Fin.append (vfValues a) t) hat
    have hBt : (⟨S.base.real ∪ Set.range (Fin.append (vfValues a) t), S.base.gamma⟩ : Base (M := M)) = Bt := by
      rw [range_fin_append, ← Set.union_assoc]; rfl
    rw [hBt] at hfib
    have hU : DefinableAtBase Bt .vf U := by
      change DefinableOverBase Bt (fun _ : Fin 1 => SortTag.vf) {z | z 0 ∈ U}
      convert hfib using 1
      ext z
      show Fin.append (Fin.append (vfValues a) t) ![z 0] ∈ Ex ↔ Fin.append (Fin.append (vfValues a) t) z ∈ Ex
      rw [← fin1_eta z]
    have hUinv : ∀ c c' : VFType (M := M), c - c' ∈ OOset → (c.val ∈ U ↔ c'.val ∈ U) :=
      fun c c' h => hinv a t ht c c' h
    let A := cosetBalls U
    have hAdef := cosetBalls_definable Bt S (fun x hx => Or.inl (Or.inl hx)) (subset_refl _) U hU hUinv
    obtain ⟨Fs, hFs⟩ := hfin a t ht
    have hAfin : A.Finite := by
      apply (Fs.finite_toSet.image ooBall).subset
      rintro D ⟨c, hcU, hc⟩
      obtain ⟨c', hc'F, hcc'⟩ := hFs c hcU
      refine ⟨c', hc'F, ClosedBallCodes.underlying_injective ?_⟩
      rw [underlying_ooBall, hc]
      exact (ooBody_eq_of_sub hcc').symm
    obtain ⟨f, hfmem, hfdef⟩ := lemma_3_10_gamma_base S.C.model00 Bt A hAfin hAdef
    have hdA : ooBall d ∈ A := ⟨d, hd, underlying_ooBall d⟩
    let D : A := ⟨ooBall d, hdA⟩
    have hfD := hfmem D
    rw [show ClosedBallCodes.underlying D.val = ooBody d from underlying_ooBall d] at hfD
    obtain ⟨(c : VFType (M := M)), hcd, hce⟩ := hfD
    haveI : Finite A := hAfin.to_subtype
    have halg : AlgebraicAtBase Bt .vf (f D) := by
      refine ⟨Set.range f, ?_, Set.finite_range f, ⟨D, rfl⟩⟩
      have h := hfdef.image_real (fun _ : Fin 1 => Fin.last 3)
      change DefinableOverBase Bt (fun _ : Fin 1 => SortTag.vf) {z | z 0 ∈ Set.range f}
      convert h using 1
      all_goals try rfl
      apply Set.ext
      intro z
      constructor
      · rintro ⟨B', hB'⟩
        obtain ⟨tc, htc⟩ := Quotient.exists_rep B'.val
        refine ⟨Fin.snoc tc.val (f B'), ⟨tc, ?_, B', htc, ?_⟩, ?_⟩
        · funext i; simp only [Fin.init_snoc]
        · simp only [Fin.snoc_last]
        · funext i; fin_cases i; simp only [Function.comp_apply, Fin.snoc_last]; exact hB'
      · rintro ⟨w, ⟨tc, -, B', -, hfw⟩, rfl⟩
        exact ⟨B', hfw⟩
    have h33 := lemma_3_3_gamma_base S.base a t ht c (by rw [hce]; exact halg)
    have halgA : AlgebraicAtBase Ba .vf c.val := (algebraic_vf_iff_parameterField Ba c).mpr h33
    obtain ⟨F, hF, hFfin, hcF⟩ := halgA
    exact ⟨F, hF, hFfin, c, hcF, by have := ooSub.neg_mem hcd; rwa [neg_sub] at this⟩
  -- Step 2: the union over the parameters is definable over `S ∪ a`
  let s'' : Fin (p + (1 + l)) → SortTag :=
    Fin.append (fun _ : Fin p => SortTag.vf) (Fin.append (fun _ : Fin 1 => SortTag.vf) (fun _ : Fin l => SortTag.rv))
  have hEx'' := hEx.preimage_real s'' (idxATD p l)
  have hfibA := fibreAt_definable hEx'' (vfValues a) (fun i => (a i).property)
  have hUa := hfibA.image_real (Fin.castAdd l : Fin 1 → Fin (1 + l))
  have hs1 : Fin.append (fun _ : Fin 1 => SortTag.vf) (fun _ : Fin l => SortTag.rv) ∘ Fin.castAdd l =
      fun _ => SortTag.vf := by
    funext i; simp only [Function.comp_apply, Fin.append_left]
  rw [hs1] at hUa
  let Ua := (fun x => x ∘ Fin.castAdd l) '' fibreAt {z | z ∘ idxATD p l ∈ Ex ∧ z ∈ sortedUniverse s''} (vfValues a)
  have hmemUa : ∀ (t : Fin l → M), (∀ j, iRV (t j)) → ∀ d : VFType (M := M),
      Fin.append (Fin.append (vfValues a) t) ![d.val] ∈ Ex → ![d.val] ∈ Ua := by
    intro t ht d hd
    refine ⟨Fin.append ![d.val] t, ⟨?_, fun k => ?_⟩, ?_⟩
    · rw [append_comp_idxATD]; exact hd
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [s'', Fin.append_left]; exact (a i).property
      · simp only [s'', Fin.append_right]
        refine Fin.addCases (fun i => ?_) (fun j' => ?_) j
        · simp only [Fin.append_left]; fin_cases i; exact d.property
        · simp only [Fin.append_right]; exact ht j'
    · funext i; simp only [Function.comp_apply, Fin.append_left]
  have hUa_ex : ∀ z ∈ Ua, ∃ (t : Fin l → M) (d : VFType (M := M)), (∀ j, iRV (t j)) ∧ z = ![d.val] ∧
      Fin.append (Fin.append (vfValues a) t) ![d.val] ∈ Ex := by
    rintro z ⟨y, ⟨hy, hys⟩, rfl⟩
    have hz0 : iVF (y (Fin.castAdd l 0)) := by
      have := hys (Fin.natAdd p (Fin.castAdd l 0))
      simp only [s'', Fin.append_right, Fin.append_left] at this; exact this
    let d : VFType (M := M) := ⟨y (Fin.castAdd l 0), hz0⟩
    let t : Fin l → M := fun j => y (Fin.natAdd 1 j)
    have ht : ∀ j, iRV (t j) := fun j => by
      have := hys (Fin.natAdd p (Fin.natAdd 1 j))
      simp only [s'', Fin.append_right] at this; exact this
    have hy' : y = Fin.append ![d.val] t := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.append_left]; fin_cases i; rfl
      · show y (Fin.natAdd 1 j) = Fin.append ![d.val] t (Fin.natAdd 1 j)
        rw [Fin.append_right]
    refine ⟨t, d, ht, ?_, ?_⟩
    · funext i; fin_cases i; rfl
    · have := hy
      rw [show (Fin.append (vfValues a) y : Fin (p + (1 + l)) → M) = Fin.append (vfValues a) (Fin.append ![d.val] t)
        by rw [← hy'], append_comp_idxATD] at this
      exact this
  -- Step 3: compactness
  let I := {F : Set M // DefinableAtBase Ba .vf F ∧ F.Finite}
  let valid : I → Set (Fin 1 → M) := fun F =>
    (fun w => w ∘ fun _ : Fin 1 => (0 : Fin 2)) ''
      ({w : Fin 2 → M | w ∘ (fun _ : Fin 1 => (1 : Fin 2)) ∈ {z | z 0 ∈ F.1} ∧ w ∈ sortedUniverse fun _ => .vf} ∩
        {w | ![subCode (w 0) (w 1)] ∈ {y : Fin 1 → M | y 0 ∈ ooRaw} ∧ w ∈ sortedUniverse fun _ => .vf})
  have hvalid : ∀ F : I, DefinableOverBase Ba (fun _ => .vf) (valid F) := fun F => by
    have h1 := F.2.1.preimage_real (fun _ : Fin 2 => SortTag.vf) (fun _ : Fin 1 => (1 : Fin 2))
    have h2 := DefinableOverBase.preimage_real_map ((ooRaw_definable S).mono (C := Ba) (fun x hx => Or.inl hx)
      (subset_refl _)) (fun _ : Fin 2 => SortTag.vf) (fun w => ![subCode (w 0) (w 1)])
      (fun k => by fin_cases k; exact SpecialTransformations.Section5.subCode_definable _ _ _)
    exact (h1.inter h2).image_real _
  have hcover : ∀ z ∈ Ua, ∃ F : I, z ∈ valid F := by
    intro z hz
    obtain ⟨t, d, ht, rfl, hd⟩ := hUa_ex z hz
    obtain ⟨F, hF, hFfin, c, hcF, hdc⟩ := hcentre t ht d hd
    refine ⟨⟨F, hF, hFfin⟩, ![d.val, c.val], ⟨⟨hcF, fun k => ?_⟩, ⟨?_, fun k => ?_⟩⟩, ?_⟩
    · fin_cases k
      · exact d.property
      · exact c.property
    · exact (subCode_mem_ooRaw d c).mpr hdc
    · fin_cases k
      · exact d.property
      · exact c.property
    · funext i; fin_cases i; rfl
  obtain ⟨J, hJ⟩ := gamma_finite_witnesses S.C.uncountable.le S.C.saturated hsmall S.hΞ
    (fun _ => .vf) Ua hUa valid hvalid hcover
  let Fun : Set M := ⋃ F ∈ J, F.1
  have hFun : Fun.Finite := Set.Finite.biUnion J.finite_toSet (fun F _ => F.2.2)
  have hFvf : (Subtype.val ⁻¹' Fun : Set (VFType (M := M))).Finite :=
    hFun.preimage Subtype.val_injective.injOn
  refine ⟨hFvf.toFinset, fun t ht d hd => ?_⟩
  obtain ⟨F, hFJ, w, ⟨⟨hw1, hws⟩, ⟨hoo, -⟩⟩, hwz⟩ := hJ _ (hmemUa t ht d hd)
  have hw0 : w 0 = d.val := congrFun hwz 0
  let c : VFType (M := M) := ⟨w 1, hws 1⟩
  refine ⟨c, hFvf.mem_toFinset.mpr (Set.mem_biUnion hFJ hw1), ?_⟩
  apply (subCode_mem_ooRaw d c).mp
  have : subCode (w 0) (w 1) ∈ ooRaw := hoo
  rw [hw0] at this
  exact this

end FourierSection3
