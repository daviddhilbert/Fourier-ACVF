import FourierSection5.QuestionCU1Chart
import FourierSection2.BoundedDescent
import HilbertMathlib.Foundation.Definability.FunctionalRelations

/-! The volume and carrier of the lifted rows of a chart schema form a definable family. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7.DiamondRing
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section7.Lemma714Schema DiamondIntegral.Section7.LiftClasses
open DiamondIntegral.Section7

namespace FourierSection5.Bdd.U1LiftFamily

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {S : Setting M} {l k : ℕ}
variable (C : ChartSchema (BT S.C.base) (vfs l) k)

private abbrev Base (S : Setting M) : Set M := S.C.base
private abbrev LabelArity := C.arity + C.arity
private abbrev RawMixed := Fin (l + k) ⊕ Fin (LabelArity C)
private abbrev RawVolume := RawMixed C ⊕ Fin 1

private theorem realDef {N : ℕ} {s : Fin N → SortTag} {D : Set (Fin N → M)}
    (hD : DefinableOverBase (BT S.C.base) s D) : (Base S).Definable LRV D :=
  ((base_empty_iff _ _ _).mp hD).raw_definable

/-- The VF parameters at which the chart schema has a valid row. -/
def validParameters : Set (Fin l → VF M) :=
  {a | C.Valid (vfValues a)}

theorem validParameters_definable :
    (Base S).Definable LRV (vfValues '' validParameters C) := by
  have he : vfValues '' validParameters C = {z | C.Valid z} := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro h
      exact ⟨fun i => ⟨z i, h.sorted i⟩, h, rfl⟩
  rw [he]
  exact realDef C.valid_definable

private def rawParam (z : RawVolume C → M) : Fin l → M :=
  fun i => z (.inl (.inl (Fin.castAdd k i)))

private def rawPoint (z : RawVolume C → M) : Fin k → M :=
  fun i => z (.inl (.inl (Fin.natAdd l i)))

private def rawLabels (z : RawVolume C → M) : Fin (LabelArity C) → M :=
  fun i => z (.inl (.inr i))

private def rawVolumeGraph : Set (RawVolume C → M) :=
  {z | C.Valid (rawParam C z) ∧
    ∃ u : Fin C.arity → M,
      C.coordRow (rawParam C z) u (fun i => iRv (rawPoint C z i)) ∧
      StrictCharts.encode u = rawLabels C z ∧ C.volRow (rawParam C z) u (z (.inr 0))}

private theorem rawVolumeGraph_definable :
    (Base S).Definable LRV (rawVolumeGraph C) := by
  let I := RawVolume C ⊕ Fin C.arity
  let param : Fin l → I := fun i => .inl (.inl (.inl (Fin.castAdd k i)))
  let point : Fin k → I := fun i => .inl (.inl (.inl (Fin.natAdd l i)))
  let label : Fin (LabelArity C) → I := fun i => .inl (.inl (.inr i))
  let code : Fin 1 → I := fun _ => .inl (.inr 0)
  let uvar : Fin C.arity → I := Sum.inr
  let volIdx := Fin.append (Fin.append param uvar) code
  let encIdx := FiniteTupleBlocks.join (LabelArity C) C.arity uvar label
  let coordTerm : Fin ((l + C.arity) + k) → LRV.Term I :=
    Fin.append (Fin.append (fun i => Term.var (param i)) (fun i => Term.var (uvar i)))
      (fun i => Term.func Fn.rvMap ![Term.var (point i)])
  have hValid := (realDef C.valid_definable).preimage_comp param
  have hCoord := (realDef C.coord_definable).preimage_map
    (fun i => ((coordTerm i).definableFun_realize (M := M)).mono (Set.empty_subset (Base S)))
  have hVol := (realDef C.volume_definable).preimage_comp volIdx
  let Drv : Set (Fin C.arity → M) := sortedUniverse (rvs C.arity)
  have hDrv : DefinableOverBase (BT S.C.base) (rvs C.arity) Drv :=
    real_definableOverBase _ _ _ (sortedUniverse_definable _ _)
  have hEnc := (realDef (StrictCharts.encode_tupleDef hDrv)).preimage_comp encIdx
  let D : Set (I → M) :=
    ((fun z => z ∘ param) ⁻¹' {a | C.Valid a}) ∩
    (((fun z i => (coordTerm i).realize z) ⁻¹' C.coord) ∩
      (((fun z => z ∘ volIdx) ⁻¹' C.volume) ∩
        ((fun z => z ∘ encIdx) ⁻¹' graphOn Drv StrictCharts.encode)))
  have hD : (Base S).Definable LRV D := hValid.inter (hCoord.inter (hVol.inter hEnc))
  have he : (fun z : I → M => z ∘ Sum.inl) '' D = rawVolumeGraph C := by
    have memD (z : RawVolume C → M) (u : Fin C.arity → M) :
        Sum.elim z u ∈ D ↔ C.Valid (rawParam C z) ∧
          C.coordRow (rawParam C z) u (fun i => iRv (rawPoint C z i)) ∧
          StrictCharts.encode u = rawLabels C z ∧ C.volRow (rawParam C z) u (z (.inr 0)) := by
      have hcoord : (fun i => (coordTerm i).realize (Sum.elim z u)) =
          Fin.append (Fin.append (rawParam C z) u) (fun i => iRv (rawPoint C z i)) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
          · simp [coordTerm, rawParam, param]
          · simp [coordTerm, uvar]
        · simp only [coordTerm, Fin.append_right]
          change Structure.funMap (L := LRV) Fn.rvMap
            (fun i => ((![Term.var (point j)] : Fin 1 → LRV.Term I) i).realize (Sum.elim z u)) = _
          have htuple : (fun i => ((![Term.var (point j)] : Fin 1 → LRV.Term I) i).realize (Sum.elim z u)) =
              ![rawPoint C z j] := by
            funext i
            fin_cases i
            rfl
          rw [htuple]
          rfl
      have hvol : Sum.elim z u ∘ volIdx =
          Fin.append (Fin.append (rawParam C z) u) (fun _ : Fin 1 => z (.inr 0)) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
          · simp [volIdx, rawParam, param, Function.comp_apply]
          · simp [volIdx, uvar, Function.comp_apply]
        · simp [volIdx, code, Function.comp_apply]
      have henc : Sum.elim z u ∘ encIdx ∈ graphOn Drv StrictCharts.encode ↔
          u ∈ Drv ∧ StrictCharts.encode u = rawLabels C z := by
        change (_ ∧ _) ↔ _
        simp only [Function.comp_def, encIdx, FiniteTupleBlocks.join_head, FiniteTupleBlocks.join_tail]
        rfl
      change (C.Valid (rawParam C z) ∧
        ((fun i => (coordTerm i).realize (Sum.elim z u)) ∈ C.coord ∧
          (Sum.elim z u ∘ volIdx ∈ C.volume ∧
            Sum.elim z u ∘ encIdx ∈ graphOn Drv StrictCharts.encode))) ↔ _
      rw [hcoord, hvol, henc]
      refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.2, h.2.2.1⟩, ?_⟩
      rintro ⟨hz, hc, ht, hv⟩
      exact ⟨hz, hc, hv, (fun i => C.row_rv (hz.coord_dom hc) i), ht⟩
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hz, hu⟩ := (memD (w ∘ Sum.inl) (w ∘ Sum.inr)).mp
        ((Sum.elim_comp_inl_inr w).symm ▸ hw)
      exact ⟨hz, _, hu⟩
    · rintro ⟨hz, u, hu⟩
      exact ⟨Sum.elim z u, (memD z u).mpr ⟨hz, hu⟩, rfl⟩
  rw [← he]
  exact hD.image_comp Sum.inl

private abbrev tail (p : Mixed M (l + k) (LabelArity C)) : Mixed M k (LabelArity C) :=
  (p.1 ∘ Fin.natAdd l, p.2)

private def formRelation (p : Mixed M (l + k) (LabelArity C)) (γ : Gamma M) : Prop :=
  ∃ ha : C.Valid (vfValues (Bounded.paramPart p.1)),
    ∃ hp : tail C p ∈ (rowLift S C (Bounded.paramPart p.1) ha).carrier.carrier,
      gammaMapValue (rowLift S C (Bounded.paramPart p.1) ha).form ⟨tail C p, hp⟩ = γ

private theorem mem_rawVolumeGraph (p : Mixed M (l + k) (LabelArity C)) (c : Fin 1 → M)
    (hc : NonzeroRV (c 0)) :
    Sum.elim (mixedValues p) c ∈ rawVolumeGraph C ↔ formRelation C p (codeValue (c 0)) := by
  let a := Bounded.paramPart p.1
  let x := (tail C p).1
  let t := p.2
  let z := vfValues a
  let y := rvValues (SpecialTransformations.Section4.tupleRV x)
  change (C.Valid z ∧ ∃ u, C.coordRow z u y ∧ StrictCharts.encode u = rvValues t ∧
    C.volRow z u (c 0)) ↔ _
  let T := ext0 S a
  have hcarrier (ha : C.Valid z) :
      (x, t) ∈ (rowLift S C a ha).carrier.carrier ↔
        ∃ u ∈ C.row z, rvValues t = StrictCharts.encode u ∧ C.coordAt z u = y :=
    LiftProducts.mem_rvLift_strict T.hc T.C.model00
      (extChart (B := BT S.C.base) (C := BT T.C.base) (z := z)
        (adjoinPt_subset_ext0 S a) (Set.Subset.rfl) C ha) x t
  have hform (ha : C.Valid z) (hp : (x, t) ∈ (rowLift S C a ha).carrier.carrier)
      {u : Fin C.arity → M} (hu : rvValues t = StrictCharts.encode u) :
      gammaMapValue (rowLift S C a ha).form ⟨(x, t), hp⟩ = C.volAt z u := by
    change C.volAt z (StrictCharts.decode (rvValues t)) = C.volAt z u
    rw [hu, StrictCharts.decode_encode S.C.model00]
  constructor
  · rintro ⟨ha, u, hcoord, ht, hv⟩
    obtain ⟨hu, he⟩ := (C.coordRow_iff ha u y).mp hcoord
    let hp := (hcarrier ha).mpr ⟨u, hu, ht.symm, he⟩
    exact ⟨ha, hp, (hform ha hp ht.symm).trans ((C.volRow_iff ha u (c 0)).mp hv).2.2.symm⟩
  · rintro ⟨ha, hp, he⟩
    obtain ⟨u, hu, ht, hcoord⟩ := (hcarrier ha).mp hp
    refine ⟨ha, u, (C.coordRow_iff ha u y).mpr ⟨hu, hcoord⟩, ht.symm, ?_⟩
    exact (C.volRow_iff ha u (c 0)).mpr ⟨hu, hc, he.symm.trans (hform ha hp ht)⟩

private theorem formRelation_definable :
    (rawMixedSpace (M := M) (l + k) (LabelArity C)).RelationDefinable rawGammaPresentation (Base S)
      (formRelation C) := by
  let P := rawMixedSpace (M := M) (l + k) (LabelArity C)
  let Q := rawGammaPresentation (M := M)
  have hdom := ((P.definable_domain (Base S)).preimage_comp
    (Sum.inl : P.Index → P.Index ⊕ Q.Index)).inter
    ((Q.definable_domain (Base S)).preimage_comp Sum.inr)
  have h := hdom.inter (rawVolumeGraph_definable C)
  change (Base S).Definable LRV (P.relation Q (formRelation C))
  convert h using 1
  ext z
  change (∃ hp : z ∘ Sum.inl ∈ P.domain, ∃ hq : z ∘ Sum.inr ∈ Q.domain, _) ↔
    ((z ∘ Sum.inl ∈ P.domain ∧ z ∘ Sum.inr ∈ Q.domain) ∧ z ∈ rawVolumeGraph C)
  have hmem (hp : z ∘ Sum.inl ∈ P.domain) (hq : z ∘ Sum.inr ∈ Q.domain) :
      z ∈ rawVolumeGraph C ↔ formRelation C (P.decode ⟨z ∘ Sum.inl, hp⟩)
        (Q.decode ⟨z ∘ Sum.inr, hq⟩) := by
    have hx := mem_rawVolumeGraph C (P.decode ⟨z ∘ Sum.inl, hp⟩) (z ∘ Sum.inr) hq
    rwa [mixedValues_decode, Sum.elim_comp_inl_inr] at hx
  exact ⟨fun ⟨hp, hq, hz⟩ => ⟨⟨hp, hq⟩, (hmem hp hq).mpr hz⟩,
    fun ⟨⟨hp, hq⟩, hz⟩ => ⟨hp, hq, (hmem hp hq).mp hz⟩⟩

private def carrier : DefSet (rawMixedSpace (M := M) (l + k) (LabelArity C)) (Base S) :=
  ⟨{p | ∃ γ, formRelation C p γ}, Space.RelationDefinable.exists_right _ _ (formRelation_definable C)⟩

private def formMap :
    Map (carrier C) (DefSet.univ (rawGammaPresentation (M := M)) (Base S)) :=
  Map.ofFunctionalRelation (formRelation_definable C)
    (fun p γ h => ⟨⟨γ, h⟩, Set.mem_univ _⟩)
    (fun p => p.property)
    (by
      intro p γ δ hγ hδ
      obtain ⟨ha, hp, hγ⟩ := hγ
      obtain ⟨_, _, hδ⟩ := hδ
      exact hγ.symm.trans hδ)

private theorem formMap_rel (p : carrier C) :
    formRelation C p.val (gammaMapValue (formMap C) p) :=
  Map.ofFunctionalRelation_graph _ _ _ _ p

private def totalObject : Bounded.GObj (M := M) (Base S) (l + k) :=
  ⟨LabelArity C, carrier C, formMap C⟩

private theorem formRelation_append (a : Fin l → VF M) (ha : C.Valid (vfValues a))
    (x : Fin k → VF M) (t : Fin (LabelArity C) → RVInfinity M) (γ : Gamma M) :
    formRelation C (Fin.append a x, t) γ ↔
      ∃ hp : (x, t) ∈ (rowLift S C a ha).carrier.carrier,
        gammaMapValue (rowLift S C a ha).form ⟨(x, t), hp⟩ = γ := by
  have ht : tail C (Fin.append a x, t) = (x, t) :=
    Prod.ext (funext (Fin.append_right a x)) rfl
  unfold formRelation
  rw [ht]
  generalize hz : Bounded.paramPart (Fin.append a x) = b
  have hb : b = a := hz.symm.trans (Bounded.paramPart_append a x)
  clear hz
  cases hb
  exact ⟨fun ⟨_, hp, he⟩ => ⟨hp, he⟩, fun ⟨hp, he⟩ => ⟨ha, hp, he⟩⟩

private theorem fibre_mem {a : Fin l → VF M} (ha : C.Valid (vfValues a))
    (p : Mixed M k (LabelArity C)) :
    p ∈ (Bounded.fibreSet (totalObject C).carrier a).carrier ↔
      p ∈ (rowLift S C a ha).carrier.carrier := by
  rcases p with ⟨x, t⟩
  change (∃ γ, formRelation C (Fin.append a x, t) γ) ↔ _
  simp only [formRelation_append C a ha x t]
  exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨_, hp, rfl⟩⟩

private theorem fibre_form {a : Fin l → VF M} (ha : C.Valid (vfValues a))
    (p : Mixed M k (LabelArity C)) (hp : p ∈ (Bounded.fibreSet (totalObject C).carrier a).carrier)
    (hq : p ∈ (rowLift S C a ha).carrier.carrier) :
      gammaMapValue ((totalObject C).fibreForm a) ⟨p, hp⟩ =
        gammaMapValue (rowLift S C a ha).form ⟨p, hq⟩ := by
  rcases p with ⟨x, t⟩
  change gammaMapValue (formMap C) ⟨(Fin.append a x, t), hp⟩ = _
  obtain ⟨_, he⟩ := (formRelation_append C a ha x t _).mp
    (formMap_rel C ⟨(Fin.append a x, t), hp⟩)
  exact he.symm

private theorem properAt {a : Fin l → VF M} (ha : C.Valid (vfValues a)) :
    (totalObject C).ProperAt a := by
  let Z := Bounded.descObj (ext0_definable S a) (rowLift S C a ha)
  have hcar : (Bounded.fibreSet (totalObject C).carrier a).carrier = Z.carrier.carrier :=
    Set.ext (fibre_mem C ha)
  refine ⟨hcar ▸ Z.proper, ?_, ?_⟩
  · intro t
    obtain ⟨α, hα, hcov⟩ := Z.formCovariant t
    refine ⟨α, hα, fun x y hx hy hxy => ?_⟩
    have hx' := (fibre_mem C ha (x, t)).mp hx
    have hy' := (fibre_mem C ha (y, t)).mp hy
    exact (fibre_form C ha (x, t) hx hx').trans
      ((hcov x y hx' hy' hxy).trans (fibre_form C ha (y, t) hy hy').symm)
  · intro x
    change {t : Fin (LabelArity C) → RVInfinity M |
      (x, t) ∈ (Bounded.fibreSet (totalObject C).carrier a).carrier}.Finite
    rw [hcar]
    exact Z.finiteRV x

/-- The lifts of the valid rows of a chart schema define a family of bounded VF objects. -/
def family : ObjFam S (validParameters C) k :=
  ⟨totalObject C, fun a => properAt C a.property⟩

/-- The fibre of the definable family is the lifted chart row over the parameter setting. -/
theorem family_obj (a : validParameters C) : (family C).obj a = rowLift S C a.val a.property :=
  Bounded.obj_ext rfl (fibre_mem C a.property) (fibre_form C a.property)

end FourierSection5.Bdd.U1LiftFamily

namespace FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The chart-lift family exists for every schema and every parameter arity. -/
theorem u1ChartLiftFamilies_holds (S : Setting M) {l k : ℕ} :
    U1ChartLiftFamilies (l := l) (k := k) S := by
  intro C
  exact ⟨⟨U1LiftFamily.validParameters C, U1LiftFamily.validParameters_definable C,
    U1LiftFamily.family C⟩, fun _ h => h, fun a => ⟨a.property, U1LiftFamily.family_obj C a⟩⟩

end FourierSection5.Bdd

#print axioms FourierSection5.Bdd.U1LiftFamily.validParameters_definable
#print axioms FourierSection5.Bdd.U1LiftFamily.family
#print axioms FourierSection5.Bdd.U1LiftFamily.family_obj
#print axioms FourierSection5.Bdd.u1ChartLiftFamilies_holds
