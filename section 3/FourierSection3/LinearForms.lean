import FourierSection3.AffineMaps

/-!
# Codes of linear forms, the linear point map, and balls

* Codes of `x + y`, `x · y`, `0` in `VF` under the canonical totalization (`addCode`, `mulCode`,
  `zeroCode`), their definability and their values; codes of the dot product `z · b`
  (`dotCode`).
* **The linear point map** `(x, d) ↦ d - x · b - c` from `VF^{k+1} × VF` to `VF`
  (`linVFPointMap`), for `b`, `c` definable over the base. Pulling back `𝟙_𝔐` along it gives the
  representative `(x, d) ↦ 𝟙_{χ_b(x) + t}(d)` of `exp(χ_b + t)` with `t = θ(c)`.
* **Open balls around `0`** `{x ∈ VF : v(x) > γ}` for `γ ∈ Γ(S)` as definable sets
  (`ballVF`), the preimage of the cone `{s : v(s) > γ}` under `rv`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (Point GammaSetDefinable GammaGraphDefinable gammaLogicInput carrier
  PresentedSet pointSpace subCode subCode_eq subCode_definable rawProj RawFun rvCode rvCode_eq rvCode_definable)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

local notation "N" => (CanonicalStructure.normalize (M := M))

/-! ### Codes of the field operations -/

def addCode (x y : M) : M := @Structure.funMap LRV M N 2 Fn.vfAdd ![x, y]
def mulCode (x y : M) : M := @Structure.funMap LRV M N 2 Fn.vfMul ![x, y]
def zeroCode : M := @Structure.funMap LRV M N 0 Fn.vfZero ![]

theorem addCode_eq (x y : VFType (M := M)) : addCode x.val y.val = (x + y).val :=
  CanonicalStructure.normalize_fun Fn.vfAdd ![x.val, y.val]
    (by intro i; fin_cases i; exacts [x.property, y.property])

theorem mulCode_eq (x y : VFType (M := M)) : mulCode x.val y.val = (x * y).val :=
  CanonicalStructure.normalize_fun Fn.vfMul ![x.val, y.val]
    (by intro i; fin_cases i; exacts [x.property, y.property])

theorem zeroCode_eq : zeroCode (M := M) = (0 : VFType (M := M)).val :=
  CanonicalStructure.normalize_fun Fn.vfZero ![] (fun i => i.elim0)

theorem binCode_definable (Sx : Set M) (f : LRV.Functions 2) :
    RawFun Sx (Fin 2) (fun z => @Structure.funMap LRV M N 2 f ![z 0, z 1]) := by
  let N0 : LRV.Structure M := CanonicalStructure.normalize (M := M)
  let t : LRV.Term (Fin 2) := Term.func f ![Term.var 0, Term.var 1]
  letI := N0
  have ht : (∅ : Set M).DefinableFun LRV (fun z : Fin 2 → M => @Term.realize LRV M N0 (Fin 2) z t) :=
    t.definableFun_realize (M := M)
  have he : (fun z : Fin 2 → M => @Term.realize LRV M N0 (Fin 2) z t) =
      (fun z : Fin 2 → M => @Structure.funMap LRV M N0 2 f ![z 0, z 1]) := by
    funext z
    apply congrArg (@Structure.funMap LRV M N0 2 f)
    funext k
    fin_cases k <;> rfl
  have hdef : @Set.DefinableFun M LRV N0 (Fin 2) Sx
      (fun z => @Structure.funMap LRV M N0 2 f ![z 0, z 1]) := by
    rw [← he]
    exact ht.of_empty
  exact hdef

/-- Composition: a binary operation applied to two definable functions. -/
theorem RawFun.bin {Sx : Set M} {α : Type} (f : LRV.Functions 2) {g h : (α → M) → M}
    (hg : RawFun Sx α g) (hh : RawFun Sx α h) :
    RawFun Sx α (fun z => @Structure.funMap LRV M N 2 f ![g z, h z]) := by
  have hb := binCode_definable Sx f
  let N0 : LRV.Structure M := CanonicalStructure.normalize (M := M)
  letI := N0
  have hm : Sx.DefinableMap LRV (fun z : α → M => (![g z, h z] : Fin 2 → M)) := by
    intro j
    fin_cases j
    · exact hg
    · exact hh
  have hc := Set.DefinableFun.comp (f := fun w : Fin 2 → M => @Structure.funMap LRV M N0 2 f ![w 0, w 1]) hm hb
  exact hc

theorem RawFun.const' {Sx : Set M} {α : Type} {c : M} (hc : c ∈ Sx) : RawFun Sx α (fun _ => c) := by
  let N0 : LRV.Structure M := CanonicalStructure.normalize (M := M)
  letI := N0
  exact definableFun_const LRV _ hc

theorem zeroCode_definable (Sx : Set M) {α : Type} : RawFun Sx α (fun _ => zeroCode (M := M)) := by
  let N0 : LRV.Structure M := CanonicalStructure.normalize (M := M)
  let t : LRV.Term α := Term.func Fn.vfZero ![]
  letI := N0
  have ht : (∅ : Set M).DefinableFun LRV (fun z : α → M => @Term.realize LRV M N0 α z t) :=
    t.definableFun_realize (M := M)
  have he : (fun z : α → M => @Term.realize LRV M N0 α z t) =
      (fun _ => @Structure.funMap LRV M N0 0 Fn.vfZero ![]) := by
    funext z
    apply congrArg (@Structure.funMap LRV M N0 0 Fn.vfZero)
    funext k
    exact k.elim0
  have hdef : @Set.DefinableFun M LRV N0 α Sx (fun _ => @Structure.funMap LRV M N0 0 Fn.vfZero ![]) := by
    rw [← he]
    exact ht.of_empty
  exact hdef

/-! ### The dot product -/

/-- The code of `Σ zᵢ bᵢ`. -/
def dotCode : (k : ℕ) → (Fin k → M) → (Fin k → M) → M
  | 0, _, _ => zeroCode
  | k+1, b, z => addCode (mulCode (z 0) (b 0)) (dotCode k (Fin.tail b) (Fin.tail z))

theorem dotCode_eq : ∀ (k : ℕ) (b x : Fin k → VFType (M := M)),
    dotCode k (fun i => (b i).val) (fun i => (x i).val) = (∑ i, x i * b i).val
  | 0, _, _ => by rw [Finset.univ_eq_empty, Finset.sum_empty]; exact zeroCode_eq
  | k+1, b, x => by
    have ih := dotCode_eq k (Fin.tail b) (Fin.tail x)
    calc dotCode (k+1) (fun i => (b i).val) (fun i => (x i).val)
        = addCode (mulCode (x 0).val (b 0).val)
            (dotCode k (fun i => (Fin.tail b i).val) (fun i => (Fin.tail x i).val)) := rfl
      _ = addCode (x 0 * b 0).val (∑ i, Fin.tail x i * Fin.tail b i).val := by
          rw [mulCode_eq, ih]
      _ = (x 0 * b 0 + ∑ i, Fin.tail x i * Fin.tail b i).val := addCode_eq _ _
      _ = (∑ i, x i * b i).val := by rw [Fin.sum_univ_succ]; rfl

theorem dotCode_definable (Sx : Set M) {α : Type} : ∀ (k : ℕ) (b : Fin k → M) (hb : ∀ i, b i ∈ Sx)
    (ι : Fin k → α), RawFun Sx α (fun z => dotCode k b (fun i => z (ι i)))
  | 0, _, _, _ => zeroCode_definable Sx
  | k+1, b, hb, ι => by
    have h0 : RawFun Sx α (fun z => mulCode (z (ι 0)) (b 0)) :=
      RawFun.bin Fn.vfMul (rawProj Sx (ι 0)) (RawFun.const' (hb 0))
    have ht := dotCode_definable Sx k (Fin.tail b) (fun i => hb i.succ) (Fin.tail ι)
    exact RawFun.bin Fn.vfAdd h0 ht

theorem RawFun.sub {Sx : Set M} {α : Type} {g h : (α → M) → M}
    (hg : RawFun Sx α g) (hh : RawFun Sx α h) : RawFun Sx α (fun z => subCode (g z) (h z)) := by
  have hb := subCode_definable (M := M) Sx (0 : Fin 2) (1 : Fin 2)
  let N0 : LRV.Structure M := CanonicalStructure.normalize (M := M)
  letI : LRV.Structure M := N0
  have hm : @Set.DefinableMap M LRV N0 α (Fin 2) Sx (fun z : α → M => (![g z, h z] : Fin 2 → M)) := by
    intro j
    fin_cases j
    · exact hg
    · exact hh
  have hc := Set.DefinableFun.comp (f := fun w : Fin 2 → M => @subCode M sM (w 0) (w 1)) hm hb
  exact hc

/-! ### Closure of the bases under sums -/

theorem zero_mem_base (T : Setting M) : (0 : VFType (M := M)).val ∈ T.base.real := by
  have hcl : (closureBase T.base).real = T.base.real := by rw [T.closureBase_base]
  rw [← hcl]
  exact closureBase_real_fun_mem T.hc T.base Fn.vfZero ![] (fun i => i.elim0)

theorem sum_mem_base (T : Setting M) : ∀ {k : ℕ} (f : Fin k → VFType (M := M)),
    (∀ i, (f i).val ∈ T.base.real) → (∑ i, f i).val ∈ T.base.real
  | 0, _, _ => by rw [Finset.univ_eq_empty, Finset.sum_empty]; exact zero_mem_base T
  | k+1, f, hf => by
    rw [Fin.sum_univ_succ]
    exact add_mem_base T (hf 0) (sum_mem_base T (fun i => f i.succ) (fun i => hf i.succ))

/-! ### The linear point map `(x, d) ↦ d - x · b - c` -/

/-- `d - x · b - c` for `z = (x, d)`. -/
def linForm {k : ℕ} (b : Fin (k+1) → VFType (M := M)) (c : VFType (M := M))
    (z : Fin (k+2) → VFType (M := M)) : VFType (M := M) :=
  z (Fin.last (k+1)) - (∑ i, z i.castSucc * b i) - c

section PointMaps

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

variable {k a : ℕ}

/-- The codes of `(z, ρ) ↦ (linForm b c z, ρ)`. -/
def linCodes (b : Fin (k+1) → VFType (M := M)) (c : VFType (M := M)) (z : Fin (k+2) ⊕ Fin a → M) :
    Fin 1 ⊕ Fin a → M :=
  Sum.elim (fun _ => subCode (subCode (z (.inl (Fin.last (k+1))))
    (dotCode (k+1) (fun i => (b i).val) (fun i => z (.inl i.castSucc)))) c.val) (fun l => z (.inr l))

theorem linCode_eq (b : Fin (k+1) → VFType (M := M)) (c : VFType (M := M))
    (z : Fin (k+2) → VFType (M := M)) :
    subCode (subCode (z (Fin.last (k+1))).val
      (dotCode (k+1) (fun i => (b i).val) (fun i => (z i.castSucc).val))) c.val = (linForm b c z).val := by
  rw [dotCode_eq (k+1) b (fun i => z i.castSucc), subCode_eq, subCode_eq]
  rfl

/-- **`(x, d, ρ) ↦ (d - x · b - c, ρ)`**, definable over any set containing `b` and `c`. -/
def linPointMap (b : Fin (k+1) → VFType (M := M)) (c : VFType (M := M)) (Sx : Set M)
    (hb : ∀ i, (b i).val ∈ Sx) (hc : c.val ∈ Sx) :
    Map (PresentedSet.univ (pointSpace (M := M) (k+2) a) Sx) (PresentedSet.univ (pointSpace (M := M) 1 a) Sx) :=
  Map.ofCodes _
    (fun q => (fun _ => linForm b c (show Fin (k+2) → VF (M := M) from q.1), q.2))
    (linCodes b c)
    (by
      intro i
      cases i with
      | inl i =>
        exact RawFun.sub (RawFun.sub (rawProj Sx _)
          (dotCode_definable Sx (k+1) _ hb (fun i => Sum.inl i.castSucc))) (RawFun.const' hc)
      | inr i => exact rawProj (α := Fin (k+2) ⊕ Fin a) Sx (Sum.inr i))
    (by
      intro q
      refine ⟨fun i => ?_, fun i => q.property.2 i⟩
      simp only [linCodes, Sum.elim_inl, Function.comp_apply]
      let z : Fin (k+2) → VF (M := M) := fun j => ⟨q.val (.inl j), by
        simpa [Function.comp_def, sortEval, iVF] using q.property.1 j⟩
      have hp := (linForm b c z).property
      rw [← linCode_eq b c z] at hp
      exact hp)
    (by
      intro q
      refine Prod.ext ?_ rfl
      funext i
      apply Subtype.ext
      exact linCode_eq b c (fun j => ⟨q.val (.inl j), q.property.1 j⟩))

end PointMaps

variable (S : Setting M)

/-- **The linear point map `(x, d) ↦ d - x · b - c`** on `VF^{k+1} × VF`, `b`, `c` definable. -/
def linVFPointMap {k : ℕ} (b : Fin (k+1) → VFType (M := M)) (c : VFType (M := M))
    (hb : ∀ i, (b i).val ∈ S.base.real) (hc : c.val ∈ S.base.real) : S.VFPointMap (k+1) 0 where
  toFun z _ := linForm b c z
  map _ := linPointMap b c S.base.real hb hc
  map_val _ _ := rfl
  mem z _ := by
    have hT := S.le_extendVF z
    have hz := S.extendVF_contains z
    exact sub_mem_base _ (sub_mem_base _ (hz _)
      (sum_mem_base _ _ (fun i => mul_mem_base _ (hz _) (hT.real (hb i))))) (hT.real hc)

/-! ### Open balls around `0` -/

section RVMap

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.Section4.realSpace SpecialTransformations.Milestone0.sortEval
  SpecialTransformations.Section4.vfSpace SpecialTransformations.Section4.rvSpace

open SpecialTransformations.Section5

/-- **`x ↦ rv(x)`** from `VF` to `RV`, a real-definable map. -/
def rvPointMap (Sx : Set M) :
    Map (PresentedSet.univ (pointSpace (M := M) 1 0) Sx) (PresentedSet.univ (pointSpace (M := M) 0 1) Sx) :=
  Map.ofCodes _
    (fun q => (Fin.elim0, fun _ => CanonicalRV.encodedRv (show VF (M := M) from q.1 0)))
    (fun z => Sum.elim Fin.elim0 (fun _ => rvCode (z (.inl 0))))
    (by
      intro i
      cases i with
      | inl i => exact i.elim0
      | inr i => exact rvCode_definable (α := Fin 1 ⊕ Fin 0) Sx (Sum.inl 0))
    (by
      intro q
      refine ⟨fun i => i.elim0, fun i => ?_⟩
      simp only [Sum.elim_inr, Function.comp_apply]
      rw [rvCode_eq _ (by simpa [Function.comp_def, sortEval, iVF] using q.property.1 0)]
      exact rv_mem hM (by simpa [Function.comp_def, sortEval, iVF] using q.property.1 0))
    (by
      intro q
      refine Prod.ext (funext fun i => i.elim0) ?_
      funext i
      apply Subtype.ext
      exact rvCode_eq _ (q.property.1 0))

theorem rvPointMap_value (Sx : Set M) (q : PresentedSet.univ (pointSpace (M := M) 1 0) Sx) :
    (rvPointMap Sx q).val = (Fin.elim0, fun _ => CanonicalRV.encodedRv (show VF (M := M) from q.val.1 0)) :=
  rfl

end RVMap

variable (S : Setting M)

/-- **The open ball `{x ∈ VF : v(x) > γ}`**, `γ ∈ Γ(S)`, as a definable set. -/
def ballVF (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) : VFSet S 0 where
  carrier := {x | γ.val < vval (x 0)}
  gamma := by
    have hC := gamma_openConeRV (B := S.base) γ hγ (S0 := S.codes) (gammaRep γ) (S.gammaRep_mem hγ)
      (gammaRep_vrv γ)
    have h := (gammaLogicInput S.base).preimage_real (rvPointMap S.base.real) hC
    convert h using 1
    ext p
    constructor
    · intro hp
      refine ⟨⟨p, Set.mem_univ _⟩, rfl, ?_⟩
      rw [rvPointMap_value]
      show ¬ iLe (CanonicalRV.encodedRv (p.1 0)).val (gammaRep γ).val
      rw [← Values.vrv_le_iff, gammaRep_vrv, not_le]
      exact hp
    · rintro ⟨q, rfl, hq⟩
      rw [rvPointMap_value] at hq
      change ¬ iLe (CanonicalRV.encodedRv (q.val.1 0)).val (gammaRep γ).val at hq
      rw [← Values.vrv_le_iff, gammaRep_vrv, not_le] at hq
      exact hq

theorem mem_ballVF (γ : Values.Gamma (M := M)) (hγ : γ ∈ S.base.gamma) (x : Fin 1 → VFType (M := M)) :
    x ∈ (ballVF S γ hγ).carrier ↔ γ.val < vval (x 0) := Iff.rfl

end FourierSection3
