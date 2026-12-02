import FourierSection2.BoundedVFInv

/-!
# Rational expressions on `VFⁿ` with valuative case distinctions, and their codes

`VExpr n`: expressions in `n` variables built from `0`, `1`, `+`, `·`, `-`, `⁻¹` (with `0⁻¹ = 0`) and
the case distinction `if v(c) ≤ v(d) then e else f`. They describe the group law of `SL₂` in the
coordinates used for Example 2.18, which is rational on pieces cut out by comparisons of valuations.

* `VExpr.eval e : (Fin n → VF) → VF`;
* `VExpr.code e : (Fin n → M) → M`, with `VExpr.code_vfValues : code e (vfValues x) = (eval e x).val`;
* `VExpr.code_definable : ∅.DefinableFun LRV (code e)`: every expression is `∅`-definable.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section6

namespace FourierSection2.Bounded

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **Rational expressions** with valuative case distinctions. -/
inductive VExpr (n : ℕ) : Type
  | var (i : Fin n)
  | zero
  | one
  | add (e f : VExpr n)
  | mul (e f : VExpr n)
  | neg (e : VExpr n)
  | inv (e : VExpr n)
  /-- `if v(c) ≤ v(d) then e else f`. -/
  | ite (c d e f : VExpr n)

namespace VExpr

variable {n : ℕ}

/-- The value of an expression. -/
def eval : VExpr n → (Fin n → VF M) → VF M
  | var i, x => x i
  | zero, _ => 0
  | one, _ => 1
  | add e f, x => eval e x + eval f x
  | mul e f, x => eval e x * eval f x
  | neg e, x => -eval e x
  | inv e, x => (eval e x)⁻¹
  | ite c d e f, x => if vfValue (eval c x) ≤ vfValue (eval d x) then eval e x else eval f x

/-- The code of an expression, on tuples of `M`. -/
def code : VExpr n → (Fin n → M) → M
  | var i, z => z i
  | zero, _ => iVFZero
  | one, _ => iVFOne
  | add e f, z => iVFAdd (code e z) (code f z)
  | mul e f, z => iVFMul (code e z) (code f z)
  | neg e, z => iVFNeg (code e z)
  | inv e, z => invCode (code e z)
  | ite c d e f, z => if iLe (iRv (code c z)) (iRv (code d z)) then code e z else code f z

theorem le_iff_iLe (a b : VF M) : vfValue a ≤ vfValue b ↔ iLe (iRv a.val) (iRv b.val) :=
  Values.vrv_le_iff (rv M a) (rv M b)

/-- **The code computes the value.** -/
theorem code_vfValues : ∀ (e : VExpr n) (x : Fin n → VF M), code e (vfValues x) = (eval e x).val
  | var i, x => rfl
  | zero, x => rfl
  | one, x => rfl
  | add e f, x => by
    show iVFAdd (code e (vfValues x)) (code f (vfValues x)) = (eval e x + eval f x).val
    rw [code_vfValues e x, code_vfValues f x]
    rfl
  | mul e f, x => by
    show iVFMul (code e (vfValues x)) (code f (vfValues x)) = (eval e x * eval f x).val
    rw [code_vfValues e x, code_vfValues f x]
    rfl
  | neg e, x => by
    show iVFNeg (code e (vfValues x)) = (-eval e x).val
    rw [code_vfValues e x]
    rfl
  | inv e, x => by
    show invCode (code e (vfValues x)) = ((eval e x)⁻¹).val
    rw [code_vfValues e x, invCode_vf]
  | ite c d e f, x => by
    show (if iLe (iRv (code c (vfValues x))) (iRv (code d (vfValues x))) then code e (vfValues x)
      else code f (vfValues x)) =
      (if vfValue (eval c x) ≤ vfValue (eval d x) then eval e x else eval f x).val
    rw [code_vfValues c x, code_vfValues d x, code_vfValues e x, code_vfValues f x, ← le_iff_iLe]
    split_ifs <;> rfl

/-- **Every expression is `∅`-definable.** -/
theorem code_definable (S : Set M) : ∀ e : VExpr n, S.DefinableFun LRV (code e)
  | var i => Set.DefinableFun.proj LRV
  | zero => ((Set.DefinableFun.fun_symbol (L := LRV) (M := M) Fn.vfZero).of_empty (A := S)).comp
      (g := fun _ : Fin n → M => (Fin.elim0 : Fin 0 → M)) (fun i => i.elim0)
  | one => ((Set.DefinableFun.fun_symbol (L := LRV) (M := M) Fn.vfOne).of_empty (A := S)).comp
      (g := fun _ : Fin n → M => (Fin.elim0 : Fin 0 → M)) (fun i => i.elim0)
  | add e f => scalarAddCode_definable (code_definable S e) (code_definable S f)
  | mul e f => scalarMulCode_definable (code_definable S e) (code_definable S f)
  | neg e => scalarNegCode_definable (code_definable S e)
  | inv e => (invCode_definableFun S (0 : Fin 1)).comp (g := fun z : Fin n → M => ![code e z])
      (fun i => by fin_cases i; exact code_definable S e)
  | ite c d e f => Set.DefinableFun.ite
      (rvCode_compare_definable (rv_scalarCode_definable (code_definable S c))
        (rv_scalarCode_definable (code_definable S d)))
      (code_definable S e) (code_definable S f)

/-- Precomposition with a reindexing of the variables. -/
theorem code_comp_definable (S : Set M) {ι : Type} (e : VExpr n) (σ : Fin n → ι) :
    S.DefinableFun LRV (fun z : ι → M => code e (fun j => z (σ j))) :=
  (code_definable S e).comp (fun _ => Set.DefinableFun.proj LRV)

/-- Substitution of expressions for the variables. -/
def subst {m : ℕ} : VExpr n → (Fin n → VExpr m) → VExpr m
  | var i, σ => σ i
  | zero, _ => zero
  | one, _ => one
  | add e f, σ => add (subst e σ) (subst f σ)
  | mul e f, σ => mul (subst e σ) (subst f σ)
  | neg e, σ => neg (subst e σ)
  | inv e, σ => inv (subst e σ)
  | ite c d e f, σ => ite (subst c σ) (subst d σ) (subst e σ) (subst f σ)

theorem eval_subst {m : ℕ} : ∀ (e : VExpr n) (σ : Fin n → VExpr m) (x : Fin m → VF M),
    eval (subst e σ) x = eval e (fun i => eval (σ i) x)
  | var i, σ, x => rfl
  | zero, σ, x => rfl
  | one, σ, x => rfl
  | add e f, σ, x => by simp only [subst, eval, eval_subst e σ x, eval_subst f σ x]
  | mul e f, σ, x => by simp only [subst, eval, eval_subst e σ x, eval_subst f σ x]
  | neg e, σ, x => by simp only [subst, eval, eval_subst e σ x]
  | inv e, σ, x => by simp only [subst, eval, eval_subst e σ x]
  | ite c d e f, σ, x => by simp only [subst, eval, eval_subst c σ x, eval_subst d σ x, eval_subst e σ x,
      eval_subst f σ x]

/-- `e - f`. -/
def sub (e f : VExpr n) : VExpr n := add e (neg f)

theorem eval_sub (e f : VExpr n) (x : Fin n → VF M) : eval (sub e f) x = eval e x - eval f x := by
  simp only [sub, eval, sub_eq_add_neg]

end VExpr

end FourierSection2.Bounded
