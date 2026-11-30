import FourierSection3.Averaging
import FourierSection3.ConvBounded
import FourierSection3.KCCAlgebra
import FourierSection3.PolydiscVolumes
import FourierSection3.KCCLinear

/-!
# Point maps given by polynomial terms

Section 3 builds point maps from terms with projections, constants of the base and subtraction
(`FourierSection3.VTm`). The Fourier transform needs the bilinear expression `d - x · b`, so this
module adds addition and multiplication: `PTm` and `ptmPointMap`, with the same construction
(`Map.ofCodes` from the codes of the field operations).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (PresentedSet pointSpace RawFun rawProj subCode subCode_eq subCode_definable)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting
open FourierSection3

namespace FourierSection4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Polynomial terms in the coordinates `Fin K`: projections, constants, `+`, `-`, `·`. -/
inductive PTm (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] (K : ℕ) : Type
  | proj : Fin K → PTm M K
  | const : VFType (M := M) → PTm M K
  | add : PTm M K → PTm M K → PTm M K
  | sub : PTm M K → PTm M K → PTm M K
  | mul : PTm M K → PTm M K → PTm M K

namespace PTm

variable {K : ℕ}

def eval : PTm M K → (Fin K → VFType (M := M)) → VFType (M := M)
  | proj p, z => z p
  | const c, _ => c
  | add s t, z => s.eval z + t.eval z
  | sub s t, z => s.eval z - t.eval z
  | mul s t, z => s.eval z * t.eval z

/-- All constants lie in `Sx`. -/
def Base (Sx : Set M) : PTm M K → Prop
  | proj _ => True
  | const c => c.val ∈ Sx
  | add s t => s.Base Sx ∧ t.Base Sx
  | sub s t => s.Base Sx ∧ t.Base Sx
  | mul s t => s.Base Sx ∧ t.Base Sx

def code {a : ℕ} : PTm M K → (Fin K ⊕ Fin a → M) → M
  | proj p, z => z (.inl p)
  | const c, _ => c.val
  | add s t, z => addCode (s.code z) (t.code z)
  | sub s t, z => subCode (s.code z) (t.code z)
  | mul s t, z => mulCode (s.code z) (t.code z)

theorem code_definable {a : ℕ} (Sx : Set M) : ∀ (t : PTm M K), t.Base Sx → RawFun Sx (Fin K ⊕ Fin a) t.code
  | proj p, _ => rawProj (α := Fin K ⊕ Fin a) Sx (Sum.inl p)
  | const _, h => RawFun.const' h
  | add s t, h => RawFun.bin Fn.vfAdd (code_definable Sx s h.1) (code_definable Sx t h.2)
  | sub s t, h => RawFun.sub (code_definable Sx s h.1) (code_definable Sx t h.2)
  | mul s t, h => RawFun.bin Fn.vfMul (code_definable Sx s h.1) (code_definable Sx t h.2)

theorem code_eval {a : ℕ} (z : Fin K ⊕ Fin a → M) (x : Fin K → VFType (M := M)) (hx : ∀ j, (x j).val = z (.inl j)) :
    ∀ (t : PTm M K), t.code z = (t.eval x).val
  | proj p => (hx p).symm
  | const _ => rfl
  | add s t => by
    show addCode (s.code z) (t.code z) = (s.eval x + t.eval x).val
    rw [code_eval z x hx s, code_eval z x hx t, addCode_eq]
  | sub s t => by
    show subCode (s.code z) (t.code z) = (s.eval x - t.eval x).val
    rw [code_eval z x hx s, code_eval z x hx t, subCode_eq]
  | mul s t => by
    show mulCode (s.code z) (t.code z) = (s.eval x * t.eval x).val
    rw [code_eval z x hx s, code_eval z x hx t, mulCode_eq]

theorem eval_mem {U : Setting M} (x : Fin K → VFType (M := M)) (hx : ∀ j, (x j).val ∈ U.base.real) :
    ∀ (t : PTm M K), t.Base U.base.real → (t.eval x).val ∈ U.base.real
  | proj p, _ => hx p
  | const _, h => h
  | add s t, h => add_mem_base _ (eval_mem x hx s h.1) (eval_mem x hx t h.2)
  | sub s t, h => sub_mem_base _ (eval_mem x hx s h.1) (eval_mem x hx t h.2)
  | mul s t, h => mul_mem_base _ (eval_mem x hx s h.1) (eval_mem x hx t h.2)

theorem Base.mono {Sx Sy : Set M} (hxy : Sx ⊆ Sy) : ∀ {t : PTm M K}, t.Base Sx → t.Base Sy
  | proj _, _ => trivial
  | const _, h => hxy h
  | add _ _, h => ⟨Base.mono hxy h.1, Base.mono hxy h.2⟩
  | sub _ _, h => ⟨Base.mono hxy h.1, Base.mono hxy h.2⟩
  | mul _ _, h => ⟨Base.mono hxy h.1, Base.mono hxy h.2⟩

/-- `Σᵢ s i · t i`. -/
def dot : (k : ℕ) → (Fin k → PTm M K) → (Fin k → PTm M K) → PTm M K
  | 0, _, _ => const 0
  | k+1, s, t => add (mul (s 0) (t 0)) (dot k (fun i => s i.succ) (fun i => t i.succ))

theorem eval_dot : ∀ (k : ℕ) (s t : Fin k → PTm M K) (z : Fin K → VFType (M := M)),
    (dot k s t).eval z = ∑ i, (s i).eval z * (t i).eval z
  | 0, _, _, _ => by rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | k+1, s, t, z => by
    rw [Fin.sum_univ_succ]
    show (s 0).eval z * (t 0).eval z + (dot k _ _).eval z = _
    rw [eval_dot k]

theorem base_dot {Sx : Set M} (h0 : (0 : VFType (M := M)).val ∈ Sx) :
    ∀ (k : ℕ) (s t : Fin k → PTm M K), (∀ i, (s i).Base Sx) → (∀ i, (t i).Base Sx) → (dot k s t).Base Sx
  | 0, _, _, _, _ => h0
  | k+1, s, t, hs, ht => ⟨⟨hs 0, ht 0⟩, base_dot h0 k _ _ (fun i => hs i.succ) (fun i => ht i.succ)⟩

end PTm

section PointMaps

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

variable {a : ℕ}

def ptmCodes {K Nn : ℕ} (tm : Fin Nn → PTm M K) (z : Fin K ⊕ Fin a → M) : Fin Nn ⊕ Fin a → M :=
  Sum.elim (fun i => (tm i).code z) (fun l => z (.inr l))

def ptmMap {K Nn : ℕ} (tm : Fin Nn → PTm M K) (Sx : Set M) (hb : ∀ i, (tm i).Base Sx) :
    Map (PresentedSet.univ (pointSpace (M := M) K a) Sx) (PresentedSet.univ (pointSpace (M := M) Nn a) Sx) :=
  Map.ofCodes _
    (fun q => (fun i => (tm i).eval (fun j => (show VF (M := M) from q.1 j)), q.2))
    (ptmCodes tm)
    (by
      intro i
      cases i with
      | inl i => exact PTm.code_definable Sx (tm i) (hb i)
      | inr i => exact rawProj (α := Fin K ⊕ Fin a) Sx (Sum.inr i))
    (by
      intro q
      refine ⟨fun i => ?_, fun i => q.property.2 i⟩
      simp only [ptmCodes, Sum.elim_inl, Function.comp_apply]
      rw [PTm.code_eval q.val (fun j => ⟨q.val (.inl j), q.property.1 j⟩) (fun _ => rfl)]
      exact ((tm i).eval _).property)
    (by
      intro q
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      simp only [ptmCodes, Function.comp_apply, Sum.elim_inl]
      exact PTm.code_eval q.val (fun j => ⟨q.val (.inl j), q.property.1 j⟩) (fun _ => rfl) (tm i))

end PointMaps

variable (S : Setting M)

/-- **The point map with coordinates given by polynomial terms** (constants in the base). -/
def ptmPointMap {k n : ℕ} (tm : Fin (n+1) → PTm M (k+1)) (hb : ∀ i, (tm i).Base S.base.real) :
    S.VFPointMap k n where
  toFun z i := (tm i).eval z
  map _ := ptmMap tm S.base.real hb
  map_val _ _ := rfl
  mem z i := PTm.eval_mem z (S.extendVF_contains z) (tm i) ((hb i).mono (S.le_extendVF z).real)

variable {S}

theorem ptmPointMap_apply {k n : ℕ} (tm : Fin (n+1) → PTm M (k+1)) (hb : ∀ i, (tm i).Base S.base.real)
    (z : Fin (k+1) → VFType (M := M)) (i : Fin (n+1)) : (ptmPointMap S tm hb).toFun z i = (tm i).eval z := rfl

end FourierSection4
