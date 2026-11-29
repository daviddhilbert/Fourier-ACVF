import FourierSection2.LemmaA

/-!
# The functions `fn(VFⁿ⁺¹, KRC)` and their integral

A **representative** is a finite formal sum, with signs, of homogeneous representatives
of various degrees; its value at `x` is the corresponding sum in `KRC_x`. Two representatives
are **equivalent** if they have the same value at every point; `fn(VFⁿ⁺¹, KRC)` is the set of
classes (`Fn`). The integral of a representative is the sum of the integrals of its terms.

**Lemma A, general form** (`lemmaA_general`): representatives with the same value at every
point generic over the base have the same integral. Hence the integral is well defined on
`fn(VFⁿ⁺¹, KRC)` (`Fn.integral`), and it is additive.

The reduction to `lemmaA` (one degree): `[1]₁·𝐜₀·F` has the same value and the same integral as
`F` and two more degrees; so all terms are brought to degrees `K` and `K + 1`; the two parities
are separated by the decomposition `KRC = T₀ ⊕ T₀ √u` (`KRCRing.ofDegree_parity`).

Representatives live on `VFⁿ⁺¹` (upstream presentations have at least one VF coordinate) and
have positive degree (degree `0` is reached through `F ↦ 𝐜₀·F` and `𝐪⁻¹`, see
`krcValue_mulC`). A function on a definable `A ⊆ VFⁿ⁺¹` is a function on `VFⁿ⁺¹` whose support
lies in `A` (extension by zero); `Γ`-parameters are handled over `S⟨δ⟩` (`Setting.extendGamma`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

namespace Setting

variable (S : Setting M) {n : ℕ}

/-! ### Values of homogeneous representatives -/

theorem krcValue_add {k : ℕ} (F H : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    S.krcValue (F.add S.C S.Ξ S.hΞ H) x = S.krcValue F x + S.krcValue H x := by
  rw [krcValue, krcValue, krcValue, rowValue_add, krcOf_add]

theorem krcValue_reindex {k k' : ℕ} (h : k = k') (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    S.krcValue (S.reindexRep h F) x = S.krcValue F x := by
  subst h; rfl

theorem krcValue_zero (k : ℕ) (x : Fin (n+1) → VFType (M := M)) :
    S.krcValue (GammaFun.Presentation.zero S.C S.Ξ S.hΞ n k) x = 0 := by
  have h := S.rowVal_zero k x
  simp only [krcValue, krcOf, rowVal] at h ⊢
  rw [h, map_zero, KRCRing.ofDegree_zero]

theorem krcValue_mulP {k : ℕ} (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    S.krcValue (S.mulP F) x = (S.extendVF x).qInv * S.krcValue F x := by
  have h := S.rowValue_mulP x F
  simp only [krcValue, krcOf]
  rw [h, map_mul, ← (S.extendVF x).o0_eq_point, Setting.qInv, KRCRing.qInv, KRCRing.ofDegree_mul]
  congr 1

theorem krcValue_mulC {k : ℕ} (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    S.krcValue (S.mulC F) x = (S.extendVF x).q * S.krcValue F x := by
  have h := S.rowValue_mulC x F
  simp only [krcValue, krcOf]
  rw [h, map_mul, Setting.q, KRCRing.q, KRCRing.ofDegree_mul]
  congr 1

/-- `[1]₁ · 𝐜₀ · F`: two more degrees, the same value and the same integral. -/
def raise2 {k : ℕ} (F : S.Rep n k) : S.Rep n ((0+1)+((0+1)+k)) := S.mulP (S.mulC F)

theorem krcValue_raise2 {k : ℕ} (F : S.Rep n k) (x : Fin (n+1) → VFType (M := M)) :
    S.krcValue (S.raise2 F) x = S.krcValue F x := by
  rw [raise2, krcValue_mulP, krcValue_mulC, ← mul_assoc, mul_comm (S.extendVF x).qInv,
    (S.extendVF x).q_mul_qInv, one_mul]

theorem integralKRC_raise2 {k : ℕ} (F : S.Rep n k) :
    S.integralKRC (S.raise2 F) = S.integralKRC F := by
  rw [raise2, integralKRC_mulP, integralKRC_mulC, ← mul_assoc, mul_comm S.qInv, S.q_mul_qInv, one_mul]

/-- `j` times `raise2`, landing in degree `k + 2j`. -/
def raiseBy : (j : ℕ) → {k : ℕ} → S.Rep n k → S.Rep n (k + 2 * j)
  | 0, _, F => F
  | j+1, k, F => S.reindexRep (by omega) (S.raise2 (raiseBy j F))

theorem krcValue_raiseBy (x : Fin (n+1) → VFType (M := M)) :
    ∀ (j : ℕ) {k : ℕ} (F : S.Rep n k), S.krcValue (S.raiseBy j F) x = S.krcValue F x
  | 0, _, F => rfl
  | j+1, _, F => by rw [raiseBy, krcValue_reindex, krcValue_raise2, krcValue_raiseBy x j F]

theorem integralKRC_raiseBy : ∀ (j : ℕ) {k : ℕ} (F : S.Rep n k),
    S.integralKRC (S.raiseBy j F) = S.integralKRC F
  | 0, _, F => rfl
  | j+1, _, F => by rw [raiseBy, integralKRC_reindex, integralKRC_raise2, integralKRC_raiseBy j F]

/-! ### Homogeneous representatives of any degree -/

/-- A homogeneous representative of some degree. -/
abbrev AnyRep (n : ℕ) := Σ k : ℕ, S.Rep n k

/-- Bring a term to degree `K` or `K + 1` (whichever has the right parity), `K` at least its
degree. -/
def toParity (K : ℕ) (F : S.AnyRep n) (hF : F.1 ≤ K) :
    S.Rep n K ⊕ S.Rep n (K + 1) :=
  if h : (K - F.1) % 2 = 0 then
    .inl (S.reindexRep (by omega) (S.raiseBy ((K - F.1) / 2) F.2))
  else
    .inr (S.reindexRep (by omega) (S.raiseBy ((K + 1 - F.1) / 2) F.2))

/-- The even and odd parts of a list of terms, as two representatives. -/
def evenPart (K : ℕ) : (L : List (S.AnyRep n)) → (∀ F ∈ L, F.1 ≤ K) → S.Rep n K
  | [], _ => GammaFun.Presentation.zero S.C S.Ξ S.hΞ n K
  | F :: L, h =>
    match S.toParity K F (h F (List.mem_cons_self ..)) with
    | .inl E => E.add S.C S.Ξ S.hΞ (evenPart K L (fun G hG => h G (List.mem_cons_of_mem _ hG)))
    | .inr _ => evenPart K L (fun G hG => h G (List.mem_cons_of_mem _ hG))

def oddPart (K : ℕ) : (L : List (S.AnyRep n)) → (∀ F ∈ L, F.1 ≤ K) → S.Rep n (K + 1)
  | [], _ => GammaFun.Presentation.zero S.C S.Ξ S.hΞ n (K + 1)
  | F :: L, h =>
    match S.toParity K F (h F (List.mem_cons_self ..)) with
    | .inl _ => oddPart K L (fun G hG => h G (List.mem_cons_of_mem _ hG))
    | .inr O => O.add S.C S.Ξ S.hΞ (oddPart K L (fun G hG => h G (List.mem_cons_of_mem _ hG)))

/-- The value of a list of terms. -/
def listValue (L : List (S.AnyRep n)) (x : Fin (n+1) → VFType (M := M)) : (S.extendVF x).KRC :=
  (L.map fun F => S.krcValue F.2 x).sum

/-- The integral of a list of terms. -/
def listIntegral (L : List (S.AnyRep n)) : S.KRC :=
  (L.map fun F => S.integralKRC F.2).sum

theorem toParity_value (K : ℕ) (F : S.AnyRep n) (hF : F.1 ≤ K) (x : Fin (n+1) → VFType (M := M)) :
    (match S.toParity K F hF with
      | .inl E => S.krcValue E x
      | .inr O => S.krcValue O x) = S.krcValue F.2 x := by
  unfold toParity
  split_ifs with h
  · simp only [krcValue_reindex, krcValue_raiseBy]
  · simp only [krcValue_reindex, krcValue_raiseBy]

theorem toParity_integral (K : ℕ) (F : S.AnyRep n) (hF : F.1 ≤ K) :
    (match S.toParity K F hF with
      | .inl E => S.integralKRC E
      | .inr O => S.integralKRC O) = S.integralKRC F.2 := by
  unfold toParity
  split_ifs with h
  · simp only [integralKRC_reindex, integralKRC_raiseBy]
  · simp only [integralKRC_reindex, integralKRC_raiseBy]

theorem parts_value (K : ℕ) (x : Fin (n+1) → VFType (M := M)) :
    ∀ (L : List (S.AnyRep n)) (h : ∀ F ∈ L, F.1 ≤ K),
      S.krcValue (S.evenPart K L h) x + S.krcValue (S.oddPart K L h) x = S.listValue L x
  | [], _ => by simp [evenPart, oddPart, listValue, krcValue_zero]
  | F :: L, h => by
    have ih := parts_value K x L (fun G hG => h G (List.mem_cons_of_mem _ hG))
    have hp := S.toParity_value K F (h F (List.mem_cons_self ..)) x
    simp only [listValue, List.map_cons, List.sum_cons] at ih ⊢
    unfold evenPart oddPart
    split <;> rename_i E heq <;> rw [heq] at hp <;> simp only at hp
    all_goals first
      | (rw [krcValue_add, ← hp, ← ih]; ring)

theorem parts_integral (K : ℕ) :
    ∀ (L : List (S.AnyRep n)) (h : ∀ F ∈ L, F.1 ≤ K),
      S.integralKRC (S.evenPart K L h) + S.integralKRC (S.oddPart K L h) = S.listIntegral L
  | [], _ => by simp [evenPart, oddPart, listIntegral, integralKRC_zero]
  | F :: L, h => by
    have ih := parts_integral K L (fun G hG => h G (List.mem_cons_of_mem _ hG))
    have hp := S.toParity_integral K F (h F (List.mem_cons_self ..))
    simp only [listIntegral, List.map_cons, List.sum_cons] at ih ⊢
    unfold evenPart oddPart
    split <;> rename_i E heq <;> rw [heq] at hp <;> simp only at hp
    all_goals first
      | (rw [integralKRC_add, ← hp, ← ih]; ring)

theorem _root_.FourierSection2.le_foldr_max : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | hl
    · exact le_max_left _ _
    · exact (le_foldr_max hl).trans (le_max_right _ _)

/-- **Lemma A for lists of terms of any degrees.** -/
theorem lemmaA_lists (L₁ L₂ : List (S.AnyRep n))
    (h : ∀ x : Fin (n+1) → VFType (M := M), AlgebraicIndependent (vfParameterField S.base.real) x →
      S.listValue L₁ x = S.listValue L₂ x) :
    S.listIntegral L₁ = S.listIntegral L₂ := by
  let K := ((L₁ ++ L₂).map (fun F => F.1)).foldr max 0
  have hK : ∀ F ∈ L₁ ++ L₂, F.1 ≤ K := fun F hF => le_foldr_max (List.mem_map_of_mem hF)
  have h₁ : ∀ F ∈ L₁, F.1 ≤ K := fun F hF => hK F (List.mem_append_left _ hF)
  have h₂ : ∀ F ∈ L₂, F.1 ≤ K := fun F hF => hK F (List.mem_append_right _ hF)
  have hE : ∀ x, AlgebraicIndependent (vfParameterField S.base.real) x →
      S.krcValue (S.evenPart K L₁ h₁) x = S.krcValue (S.evenPart K L₂ h₂) x ∧
        S.krcValue (S.oddPart K L₁ h₁) x = S.krcValue (S.oddPart K L₂ h₂) x := by
    intro x hx
    have hv := (S.parts_value K x L₁ h₁).trans ((h x hx).trans (S.parts_value K x L₂ h₂).symm)
    exact KRCRing.ofDegree_parity (K+1) hv
  rw [← S.parts_integral K L₁ h₁, ← S.parts_integral K L₂ h₂,
    S.lemmaA _ _ (fun x hx => (hE x hx).1), S.lemmaA _ _ (fun x hx => (hE x hx).2)]

/-! ### Representatives and `fn(VFⁿ⁺¹, KRC)` -/

/-- A representative: a formal sum with signs of homogeneous representatives. -/
structure FRep (S : Setting M) (n : ℕ) where
  pos : List (S.AnyRep n)
  neg : List (S.AnyRep n)

namespace FRep

variable {S}

/-- The value at `x`, in `KRC_x`. -/
def value (P : S.FRep n) (x : Fin (n+1) → VFType (M := M)) : (S.extendVF x).KRC :=
  S.listValue P.pos x - S.listValue P.neg x

/-- The integral, in `KRC`. -/
def integral (P : S.FRep n) : S.KRC := S.listIntegral P.pos - S.listIntegral P.neg

instance : Add (S.FRep n) := ⟨fun P Q => ⟨P.pos ++ Q.pos, P.neg ++ Q.neg⟩⟩
instance : Neg (S.FRep n) := ⟨fun P => ⟨P.neg, P.pos⟩⟩
instance : Zero (S.FRep n) := ⟨⟨[], []⟩⟩

theorem value_add (P Q : S.FRep n) (x) : (P + Q).value x = P.value x + Q.value x := by
  show S.listValue (P.pos ++ Q.pos) x - S.listValue (P.neg ++ Q.neg) x = _
  simp only [value, listValue, List.map_append, List.sum_append]; ring

theorem value_neg (P : S.FRep n) (x) : (-P).value x = -P.value x := by
  show S.listValue P.neg x - S.listValue P.pos x = _
  simp only [value]; ring

theorem value_zero (x : Fin (n+1) → VFType (M := M)) : (0 : S.FRep n).value x = 0 := by
  show S.listValue [] x - S.listValue [] x = 0
  exact sub_self _

theorem integral_add (P Q : S.FRep n) : (P + Q).integral = P.integral + Q.integral := by
  show S.listIntegral (P.pos ++ Q.pos) - S.listIntegral (P.neg ++ Q.neg) = _
  simp only [integral, listIntegral, List.map_append, List.sum_append]; ring

theorem integral_neg (P : S.FRep n) : (-P).integral = -P.integral := by
  show S.listIntegral P.neg - S.listIntegral P.pos = _
  simp only [integral]; ring

theorem integral_zero : (0 : S.FRep n).integral = 0 := by
  show S.listIntegral [] - S.listIntegral [] = 0
  exact sub_self _

/-- The representative given by one homogeneous representative. -/
def single {k : ℕ} (F : S.Rep n k) : S.FRep n := ⟨[⟨k, F⟩], []⟩

theorem value_single {k : ℕ} (F : S.Rep n k) (x) : (single F).value x = S.krcValue F x := by
  simp [single, value, listValue]

theorem integral_single {k : ℕ} (F : S.Rep n k) : (single F).integral = S.integralKRC F := by
  simp [single, integral, listIntegral]

end FRep

/-- **Lemma A, general form**. Representatives with the same value at every point
generic over the base have the same integral. -/
theorem lemmaA_general (P Q : S.FRep n)
    (h : ∀ x : Fin (n+1) → VFType (M := M), AlgebraicIndependent (vfParameterField S.base.real) x →
      P.value x = Q.value x) :
    P.integral = Q.integral := by
  have hl := S.lemmaA_lists (P.pos ++ Q.neg) (Q.pos ++ P.neg) (fun x hx => by
    have := h x hx
    simp only [FRep.value] at this
    simp only [listValue, List.map_append, List.sum_append] at this ⊢
    linear_combination this)
  simp only [listIntegral, List.map_append, List.sum_append] at hl
  simp only [FRep.integral, listIntegral]
  linear_combination hl

/-- Equivalence of representatives: the same value at every point. -/
def frepSetoid (S : Setting M) (n : ℕ) : Setoid (S.FRep n) where
  r P Q := ∀ x, P.value x = Q.value x
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h g x => (h x).trans (g x)⟩

/-- **`fn(VFⁿ⁺¹, KRC)`**. -/
abbrev Fn (S : Setting M) (n : ℕ) := Quotient (S.frepSetoid n)

namespace Fn

variable {S}

/-- The value of a function at `x`, in `KRC_x`. -/
def value (f : S.Fn n) (x : Fin (n+1) → VFType (M := M)) : (S.extendVF x).KRC :=
  Quotient.lift (fun P : S.FRep n => P.value x)
    (fun P Q (h : ∀ y, P.value y = Q.value y) => h x) f

/-- **The integral `∫ : fn(VFⁿ⁺¹, KRC) → KRC`**, well defined by Lemma A. -/
def integral (f : S.Fn n) : S.KRC :=
  Quotient.lift FRep.integral
    (fun P Q (h : ∀ y, P.value y = Q.value y) => S.lemmaA_general P Q (fun x _ => h x)) f

/-- The support `{x : f(x) ≠ 0}`. -/
def support (f : S.Fn n) : Set (Fin (n+1) → VFType (M := M)) := {x | f.value x ≠ 0}

theorem ext {f g : S.Fn n} (h : ∀ x, f.value x = g.value x) : f = g := by
  induction f using Quotient.inductionOn with
  | h P =>
    induction g using Quotient.inductionOn with
    | h Q => exact Quotient.sound h

instance : Add (S.Fn n) :=
  ⟨Quotient.map₂ (· + ·) (fun P P' (h : ∀ y, P.value y = P'.value y) Q Q'
    (g : ∀ y, Q.value y = Q'.value y) x => by
      show (P + Q).value x = (P' + Q').value x
      rw [FRep.value_add, FRep.value_add, h x, g x])⟩
instance : Neg (S.Fn n) :=
  ⟨Quotient.map (- ·) (fun P P' (h : ∀ y, P.value y = P'.value y) x => by
    show (-P).value x = (-P').value x
    rw [FRep.value_neg, FRep.value_neg, h x])⟩
instance : Zero (S.Fn n) := ⟨⟦0⟧⟩
instance : Sub (S.Fn n) := ⟨fun f g => f + -g⟩
instance : SMul ℕ (S.Fn n) := ⟨fun k f => Nat.rec 0 (fun _ g => g + f) k⟩
instance : SMul ℤ (S.Fn n) := ⟨fun k f => match k with
  | .ofNat m => (m • f : S.Fn n)
  | .negSucc m => -((m+1) • f : S.Fn n)⟩

theorem value_add (f g : S.Fn n) (x) : (f + g).value x = f.value x + g.value x := by
  induction f using Quotient.inductionOn with
  | h P => induction g using Quotient.inductionOn with
    | h Q => exact FRep.value_add P Q x

theorem value_neg (f : S.Fn n) (x) : (-f).value x = -f.value x := by
  induction f using Quotient.inductionOn with
  | h P => exact FRep.value_neg P x

theorem value_zero (x : Fin (n+1) → VFType (M := M)) : (0 : S.Fn n).value x = 0 := FRep.value_zero x

theorem value_nsmul (k : ℕ) (f : S.Fn n) (x) : (k • f).value x = k • f.value x := by
  induction k with
  | zero => exact (value_zero x).trans (zero_smul ℕ _).symm
  | succ k ih =>
    change ((k • f) + f).value x = _
    rw [value_add, ih, succ_nsmul]

theorem value_zsmul (k : ℤ) (f : S.Fn n) (x) : (k • f).value x = k • f.value x := by
  cases k with
  | ofNat m => exact (value_nsmul m f x).trans (natCast_zsmul _ m).symm
  | negSucc m =>
    change (-((m+1) • f)).value x = _
    rw [value_neg, value_nsmul, negSucc_zsmul]

/-- `fn(VFⁿ⁺¹, KRC)` is an abelian group, a subgroup of `∏ₓ KRC_x`. -/
instance : AddCommGroup (S.Fn n) :=
  Function.Injective.addCommGroup (fun f x => f.value x)
    (fun f g h => Fn.ext (fun x => congrFun h x))
    (funext fun x => value_zero x) (fun f g => funext fun x => value_add f g x)
    (fun f => funext fun x => value_neg f x)
    (fun f g => funext fun x => by
      change (f + -g).value x = f.value x - g.value x
      rw [value_add, value_neg, sub_eq_add_neg])
    (fun f k => funext fun x => value_nsmul k f x) (fun f k => funext fun x => value_zsmul k f x)

theorem integral_add (f g : S.Fn n) : (f + g).integral = f.integral + g.integral := by
  induction f using Quotient.inductionOn with
  | h P => induction g using Quotient.inductionOn with
    | h Q => exact FRep.integral_add P Q

/-- The integral as an additive map. -/
def integralHom : S.Fn n →+ S.KRC where
  toFun := integral
  map_zero' := FRep.integral_zero
  map_add' := integral_add

/-- The function of a homogeneous representative. -/
def ofRep {k : ℕ} (F : S.Rep n k) : S.Fn n := ⟦FRep.single F⟧

theorem value_ofRep {k : ℕ} (F : S.Rep n k) (x) : (ofRep F).value x = S.krcValue F x :=
  FRep.value_single F x

theorem integral_ofRep {k : ℕ} (F : S.Rep n k) : (ofRep F).integral = S.integralKRC F :=
  FRep.integral_single F

/-- Functions on a set `A ⊆ VFⁿ⁺¹`: support in `A` (extension by zero). -/
def onSet (A : Set (Fin (n+1) → VFType (M := M))) : AddSubgroup (S.Fn n) where
  carrier := {f | ∀ x, x ∉ A → f.value x = 0}
  add_mem' := fun hf hg x hx => by rw [value_add, hf x hx, hg x hx, add_zero]
  zero_mem' := fun x _ => value_zero x
  neg_mem' := fun hf x hx => by rw [value_neg, hf x hx, neg_zero]

end Fn

end Setting

end FourierSection2
