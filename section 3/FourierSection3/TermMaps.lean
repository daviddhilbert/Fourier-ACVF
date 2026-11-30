import FourierSection3.ConvAssocIfn

/-!
# Point maps given by terms

A coordinate of a point map built from projections, constants of the base and subtraction
(`VTm`); `tmPointMap` turns a tuple of such terms into a VF point map.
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

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Terms in the coordinates `Fin K`: projections, constants, subtraction. -/
inductive VTm (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] (K : ℕ) : Type
  | proj : Fin K → VTm M K
  | const : VFType (M := M) → VTm M K
  | sub : VTm M K → VTm M K → VTm M K

namespace VTm

variable {K : ℕ}

def eval : VTm M K → (Fin K → VFType (M := M)) → VFType (M := M)
  | proj p, z => z p
  | const c, _ => c
  | sub s t, z => s.eval z - t.eval z

/-- All constants lie in `Sx`. -/
def Base (Sx : Set M) : VTm M K → Prop
  | proj _ => True
  | const c => c.val ∈ Sx
  | sub s t => s.Base Sx ∧ t.Base Sx

def code {a : ℕ} : VTm M K → (Fin K ⊕ Fin a → M) → M
  | proj p, z => z (.inl p)
  | const c, _ => c.val
  | sub s t, z => subCode (s.code z) (t.code z)

theorem code_definable {a : ℕ} (Sx : Set M) : ∀ (t : VTm M K), t.Base Sx → RawFun Sx (Fin K ⊕ Fin a) t.code
  | proj p, _ => rawProj (α := Fin K ⊕ Fin a) Sx (Sum.inl p)
  | const _, h => RawFun.const' h
  | sub s t, h => RawFun.sub (code_definable Sx s h.1) (code_definable Sx t h.2)

theorem code_eval {a : ℕ} (z : Fin K ⊕ Fin a → M) (x : Fin K → VFType (M := M)) (hx : ∀ j, (x j).val = z (.inl j)) :
    ∀ (t : VTm M K), t.code z = (t.eval x).val
  | proj p => (hx p).symm
  | const _ => rfl
  | sub s t => by
    show subCode (s.code z) (t.code z) = (s.eval x - t.eval x).val
    rw [code_eval z x hx s, code_eval z x hx t, subCode_eq]

theorem eval_mem {U : Setting M} (x : Fin K → VFType (M := M)) (hx : ∀ j, (x j).val ∈ U.base.real) :
    ∀ (t : VTm M K), t.Base U.base.real → (t.eval x).val ∈ U.base.real
  | proj p, _ => hx p
  | const _, h => h
  | sub s t, h => sub_mem_base _ (eval_mem x hx s h.1) (eval_mem x hx t h.2)

theorem Base.mono {Sx Sy : Set M} (hxy : Sx ⊆ Sy) : ∀ {t : VTm M K}, t.Base Sx → t.Base Sy
  | proj _, _ => trivial
  | const _, h => hxy h
  | sub _ _, h => ⟨Base.mono hxy h.1, Base.mono hxy h.2⟩

end VTm

section PointMaps

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

variable {a : ℕ}

def tmCodes {K Nn : ℕ} (tm : Fin Nn → VTm M K) (z : Fin K ⊕ Fin a → M) : Fin Nn ⊕ Fin a → M :=
  Sum.elim (fun i => (tm i).code z) (fun l => z (.inr l))

def tmMap {K Nn : ℕ} (tm : Fin Nn → VTm M K) (Sx : Set M) (hb : ∀ i, (tm i).Base Sx) :
    Map (PresentedSet.univ (pointSpace (M := M) K a) Sx) (PresentedSet.univ (pointSpace (M := M) Nn a) Sx) :=
  Map.ofCodes _
    (fun q => (fun i => (tm i).eval (fun j => (show VF (M := M) from q.1 j)), q.2))
    (tmCodes tm)
    (by
      intro i
      cases i with
      | inl i => exact VTm.code_definable Sx (tm i) (hb i)
      | inr i => exact rawProj (α := Fin K ⊕ Fin a) Sx (Sum.inr i))
    (by
      intro q
      refine ⟨fun i => ?_, fun i => q.property.2 i⟩
      simp only [tmCodes, Sum.elim_inl, Function.comp_apply]
      rw [VTm.code_eval q.val (fun j => ⟨q.val (.inl j), q.property.1 j⟩) (fun _ => rfl)]
      exact ((tm i).eval _).property)
    (by
      intro q
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      simp only [tmCodes, Function.comp_apply, Sum.elim_inl]
      exact VTm.code_eval q.val (fun j => ⟨q.val (.inl j), q.property.1 j⟩) (fun _ => rfl) (tm i))

end PointMaps

variable (S : Setting M)

/-- **The point map with coordinates given by terms** (constants in the base). -/
def tmPointMap {k n : ℕ} (tm : Fin (n+1) → VTm M (k+1)) (hb : ∀ i, (tm i).Base S.base.real) : S.VFPointMap k n where
  toFun z i := (tm i).eval z
  map _ := tmMap tm S.base.real hb
  map_val _ _ := rfl
  mem z i := VTm.eval_mem z (S.extendVF_contains z) (tm i) ((hb i).mono (S.le_extendVF z).real)

end FourierSection3
