import FourierSection2.FibreProducts

/-!
# Products in `fn(VFⁿ⁺¹, KRC)`

The product of two homogeneous representatives is the fibre product of their families
(`mulRep`); its value at `x` is the product of the values (`krcValue_mulRep`), because its fibre
over `x` is the product of the fibres (`mulRep_row_iso`). Products of signed sums are formed
termwise, and `fn(VFⁿ⁺¹, KRC)` is a commutative ring under pointwise multiplication.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry (Map DefSet)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7

namespace FourierSection2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

omit [M ⊨ Axioms.ACVF] in
/-- Unpacking a concatenated tuple in a product domain. -/
theorem rvUnpack_val {S' : Set M} {p q : ℕ} (A : DefSet (rawRVSpace (M := M) p) S')
    (B : DefSet (rawRVSpace (M := M) q) S') (z : rvProductDomain A B)
    (h1 : z.val ∘ Fin.castAdd q ∈ A.carrier) (h2 : z.val ∘ Fin.natAdd p ∈ B.carrier) :
    rvUnpack A B z = ⟨(z.val ∘ Fin.castAdd q, z.val ∘ Fin.natAdd p), h1, h2⟩ := by
  have hz : z = (rvPack A B).toImage ⟨(z.val ∘ Fin.castAdd q, z.val ∘ Fin.natAdd p), h1, h2⟩ :=
    Subtype.ext (rvAppend_split z.val).symm
  exact (congrArg (rvUnpack A B) hz).trans (rvUnpack_pack A B _)

namespace Setting

variable (S : Setting M) {n : ℕ}

open FibreProducts

/-- **The product of two homogeneous representatives**: the fibre product of their families. -/
def mulRep {k l : ℕ} (F : S.Rep n k) (G : S.Rep n l) : S.Rep n ((k+1)+l) :=
  ⟨F.arity + G.arity, fibreProduct F.family G.family, gamma_fibreProduct S.hc F.gamma G.gamma⟩

variable {k l : ℕ} (F : S.Rep n k) (G : S.Rep n l) (x : Fin (n+1) → VFType (M := M))

theorem mulRep_row_carrier :
    ((S.rowObject (S.mulRep F G) x).val.underlying.obj.domain.carrier) =
      (((S.rowObject F x).product S.hc (S.rowObject G x)).val.underlying.obj.domain.carrier) := by
  ext r
  change (x, r) ∈ (fibreDomain F.family.domain G.family.domain).carrier ↔
    r ∈ (rvProductDomain _ _).carrier
  rw [mem_fibreDomain]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(r ∘ Fin.castAdd G.arity, r ∘ Fin.natAdd F.arity), h1, h2⟩, rvAppend_split r⟩
  · rintro ⟨⟨⟨r1, r2⟩, h1, h2⟩, he⟩
    change rvAppend r1 r2 = r at he
    subst he
    refine ⟨?_, ?_⟩
    · have : rvAppend r1 r2 ∘ Fin.castAdd G.arity = r1 := by funext i; simp [rvAppend, Fin.append_left]
      rw [this]; exact h1
    · have : rvAppend r1 r2 ∘ Fin.natAdd F.arity = r2 := by funext i; simp [rvAppend, Fin.append_right]
      rw [this]; exact h2

theorem mulRep_row_mem (r : (S.rowObject (S.mulRep F G) x).val.underlying.obj.domain) :
    r.val ∘ Fin.castAdd G.arity ∈ ((S.rowObject F x).val.underlying.obj.domain.carrier) ∧
      r.val ∘ Fin.natAdd F.arity ∈ ((S.rowObject G x).val.underlying.obj.domain.carrier) :=
  (mem_fibreDomain F.family.domain G.family.domain x r.val).mp r.property

theorem mulRep_unpack (r : (S.rowObject (S.mulRep F G) x).val.underlying.obj.domain) :
    rvUnpack (S.rowObject F x).val.underlying.obj.domain (S.rowObject G x).val.underlying.obj.domain
        ⟨r.val, (S.mulRep_row_carrier F G x).le r.property⟩ =
      ⟨(r.val ∘ Fin.castAdd G.arity, r.val ∘ Fin.natAdd F.arity), (S.mulRep_row_mem F G x r).1,
        (S.mulRep_row_mem F G x r).2⟩ :=
  rvUnpack_val _ _ _ (S.mulRep_row_mem F G x r).1 (S.mulRep_row_mem F G x r).2

theorem mulRep_row_volume (r : (S.rowObject (S.mulRep F G) x).val.underlying.obj.domain) :
    (((S.rowObject F x).product S.hc (S.rowObject G x)).val.underlying.obj.volume
        ⟨r.val, (S.mulRep_row_carrier F G x).le r.property⟩).val =
      ((S.rowObject (S.mulRep F G) x).val.underlying.obj.volume r).val := by
  change rvAppend ((S.rowObject F x).val.underlying.obj.value
      ⟨(rvUnpack (S.rowObject F x).val.underlying.obj.domain (S.rowObject G x).val.underlying.obj.domain ⟨r.val, (S.mulRep_row_carrier F G x).le r.property⟩).val.1,
        (rvUnpack (S.rowObject F x).val.underlying.obj.domain (S.rowObject G x).val.underlying.obj.domain ⟨r.val, (S.mulRep_row_carrier F G x).le r.property⟩).property.1⟩)
    ((S.rowObject G x).val.underlying.obj.value
      ⟨(rvUnpack (S.rowObject F x).val.underlying.obj.domain (S.rowObject G x).val.underlying.obj.domain ⟨r.val, (S.mulRep_row_carrier F G x).le r.property⟩).val.2,
        (rvUnpack (S.rowObject F x).val.underlying.obj.domain (S.rowObject G x).val.underlying.obj.domain ⟨r.val, (S.mulRep_row_carrier F G x).le r.property⟩).property.2⟩) = _
  rw [S.mulRep_unpack F G x r]
  change rvAppend ((r.val ∘ Fin.castAdd G.arity) ∘ F.family.selected)
    ((r.val ∘ Fin.natAdd F.arity) ∘ G.family.selected) =
      r.val ∘ Fin.append (m := k+1) (n := l+1) (Fin.castAdd G.arity ∘ F.family.selected)
        (Fin.natAdd F.arity ∘ G.family.selected)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [rvAppend, Fin.append_left]
  · simp [rvAppend, Fin.append_right]

theorem mulRep_row_density (r : (S.rowObject (S.mulRep F G) x).val.underlying.obj.domain) :
    ((S.rowObject F x).product S.hc (S.rowObject G x)).val.form.value
        ⟨r.val, (S.mulRep_row_carrier F G x).le r.property⟩ =
      (S.rowObject (S.mulRep F G) x).val.form.value r := by
  change ((S.rowObject F x).val.form.prod (S.rowObject G x).val.form).value
    (rvUnpack (S.rowObject F x).val.underlying.obj.domain (S.rowObject G x).val.underlying.obj.domain ⟨r.val, (S.mulRep_row_carrier F G x).le r.property⟩) = _
  rw [S.mulRep_unpack F G x r]
  rfl

/-- **The fibre of a product is the product of the fibres.** -/
def mulRepRowIso :
    RVVolumeIso (S.rowObject (S.mulRep F G) x).val ((S.rowObject F x).product S.hc (S.rowObject G x)).val :=
  RVVolumeIso.of_preserving_coordinates_full S.hc (S.extCodeContext x)
    (U := (S.rowObject (S.mulRep F G) x).val) (V := ((S.rowObject F x).product S.hc (S.rowObject G x)).val)
    (rvFiniteIsoOfAmbient (rvIsoOfCarrierEq _ _ _ _ (S.mulRep_row_carrier F G x)
      (fun r => S.mulRep_row_volume F G x r)))
    (fun r => S.mulRep_row_volume F G x r) (fun r => S.mulRep_row_density F G x r)

/-- **The value of a product.** -/
theorem rowValue_mulRep :
    DirectSum.of (S.extendVF x).RVClasses (((k+1)+l)+1) (S.rowValue (S.mulRep F G) x) =
      DirectSum.of (S.extendVF x).RVClasses (k+1) (S.rowValue F x) *
        DirectSum.of (S.extendVF x).RVClasses (l+1) (S.rowValue G x) := by
  rw [DirectSum.of_mul_of]
  change _ = DirectSum.of _ ((k+1)+(l+1)) (HK.gammaNamedRVMul (S.extendVF x).hc (S.extendVF x).C
    (S.extendVF x).Ξ (S.extendVF x).hΞ ((S.extendVF x).rvClass (S.rowObject F x))
    ((S.extendVF x).rvClass (S.rowObject G x)))
  rw [HK.gammaNamedRVMul_class]
  congr 1
  have hU : VolumeObjectGamma (S.rowObject (S.mulRep F G) x).val (S.extendVF x).base :=
    (HK.RVVolumeObject.Gamma.positive_iff _).mp (S.rowObject (S.mulRep F G) x).property
  exact gammaVolumeBlowupClass_iso S.hc (S.extCodeContext x) (S.extendVF x).base
    (U := ⟨_, hU⟩)
    (V := ⟨_, (HK.RVVolumeObject.Gamma.positive_iff _).mp
      ((S.rowObject F x).product S.hc (S.rowObject G x)).property⟩)
    (S.mulRepRowIso F G x)
    (gamma_volume_iso_of_label_identity S.hc (S.mulRepRowIso F G x) hU rfl (fun _ => rfl))

theorem krcValue_mulRep : S.krcValue (S.mulRep F G) x = S.krcValue F x * S.krcValue G x := by
  have h := S.rowValue_mulRep F G x
  simp only [krcValue, krcOf]
  rw [h, map_mul, KRCRing.ofDegree_mul]
  rfl

/-- The product of two homogeneous representatives of any degrees. -/
def mulAny (FG : S.AnyRep n × S.AnyRep n) : S.AnyRep n := ⟨(FG.1.1+1)+FG.2.1, S.mulRep FG.1.2 FG.2.2⟩

omit [M ⊨ Axioms.ACVF] in
theorem _root_.FourierSection2.list_sum_map_product {α β R : Type*} [CommRing R] (f : α → R) (g : β → R) :
    ∀ (L1 : List α) (L2 : List β),
      ((L1 ×ˢ L2).map fun p => f p.1 * g p.2).sum = (L1.map f).sum * (L2.map g).sum
  | [], _ => by simp
  | a :: l, L2 => by
    rw [List.product_cons, List.map_append, List.sum_append, list_sum_map_product f g l L2,
      List.map_cons, List.sum_cons, add_mul, List.map_map]
    congr 1
    exact List.sum_map_mul_left (l := L2) (f := g) (r := f a)

theorem listValue_product (L1 L2 : List (S.AnyRep n)) :
    S.listValue ((L1 ×ˢ L2).map S.mulAny) x = S.listValue L1 x * S.listValue L2 x := by
  simp only [listValue, List.map_map, Function.comp_def, mulAny, krcValue_mulRep]
  exact list_sum_map_product (fun F : S.AnyRep n => S.krcValue F.2 x) (fun G : S.AnyRep n => S.krcValue G.2 x) L1 L2

namespace FRep

variable {S}

instance : Mul (S.FRep n) := ⟨fun P Q =>
  ⟨(P.pos ×ˢ Q.pos).map S.mulAny ++ (P.neg ×ˢ Q.neg).map S.mulAny,
    (P.pos ×ˢ Q.neg).map S.mulAny ++ (P.neg ×ˢ Q.pos).map S.mulAny⟩⟩

theorem value_mul (P Q : S.FRep n) (x : Fin (n+1) → VFType (M := M)) :
    (P * Q).value x = P.value x * Q.value x := by
  show S.listValue ((P.pos ×ˢ Q.pos).map S.mulAny ++ (P.neg ×ˢ Q.neg).map S.mulAny) x -
      S.listValue ((P.pos ×ˢ Q.neg).map S.mulAny ++ (P.neg ×ˢ Q.pos).map S.mulAny) x = _
  have happ : ∀ A B : List (S.AnyRep n), S.listValue (A ++ B) x = S.listValue A x + S.listValue B x := by
    intro A B; simp only [listValue, List.map_append, List.sum_append]
  rw [happ, happ, listValue_product, listValue_product, listValue_product, listValue_product]
  simp only [value]
  ring

end FRep

namespace Fn

variable {S}

instance : Mul (S.Fn n) :=
  ⟨Quotient.map₂ (· * ·) (fun P P' (h : ∀ y, P.value y = P'.value y) Q Q'
    (g : ∀ y, Q.value y = Q'.value y) x => by
      show (P * Q).value x = (P' * Q').value x
      rw [FRep.value_mul, FRep.value_mul, h x, g x])⟩

theorem value_mul (f g : S.Fn n) (x : Fin (n+1) → VFType (M := M)) :
    (f * g).value x = f.value x * g.value x := by
  induction f using Quotient.inductionOn with
  | h P => induction g using Quotient.inductionOn with
    | h Q => exact FRep.value_mul P Q x

end Fn

end Setting

end FourierSection2
