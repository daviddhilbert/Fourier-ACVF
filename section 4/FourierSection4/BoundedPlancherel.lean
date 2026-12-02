import FourierSection4.BoundedPlancherelA

/-!
# Section 4 over `KRC^⋄`: the Plancherel formula (Theorem 4.13)

For representatives `P`, `Q` with support radii `e_P`, `e_Q` (points of the base), let
`Φ_{P,Q}(d, x, b) = 𝐪 ∫ K_Q(d - y, b, x) P(y, x) dy`, where `K_Q(d, b, x) = Q(d - Σ bᵢxᵢ, b)` on the boxes
`|b| < |e_Q|`, `|x| < |e_P|` (the bilinear kernel of the global transform).

* `inner_plPhi`: integrating out `b` gives `f · 𝓕g` (fibre by fibre, `f(x) ĝ(x)` in `KCC^⋄(S⁰⟨x⟩)`);
* `perm_plPhi`: exchanging `x` and `b` turns `Φ_{P,Q}` into `Φ_{Q,P}` (at every point `(x, b)` both are
  `e_{x·b} ⋆ f(b) ⋆ g(x)` in `KCC^⋄`);
* **`plancherel_classical`**: `∫ 𝓕f · g = ∫ f · 𝓕g` (Fubini, Lemma 3.2 and invariance under permutations);
* **`plancherel`** (Theorem 4.13): `∫ f g = ∫ 𝓕f · 𝓕(ǧ)`.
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
open FourierSection2 FourierSection3.Bdd

namespace FourierSection4.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

section Swaps

variable {S : Setting M} {n : ℕ}

theorem swapIn_value (K : S.Fun (1 + (n + n))) (d : Fin 1 → VF M) (x b : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (reindexFun S (swapInG 1 n n) K) (Fin.append d (Fin.append x b)))
      (Setting.Fun.value S K (Fin.append d (Fin.append b x))) := by
  have e := reindexFun_value (swapInG 1 n n) K (Fin.append d (Fin.append x b))
  rwa [append_swapInG_gen, append_swapG] at e

theorem swapX_value (K : S.Fun (1 + (n + n))) (d : Fin 1 → VF M) (x b : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (reindexFun S (liftX (swapP n)) K) (Fin.append d (Fin.append x b)))
      (Setting.Fun.value S K (Fin.append d (Fin.append b x))) := by
  have e := reindexFun_value (liftX (swapP n)) K (Fin.append d (Fin.append x b))
  rwa [append_liftX, append_swapG] at e

theorem swap_params (d : Fin 1 → VF M) (x b : Fin n → VF M) :
    ∀ c ∈ Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append b x)),
      (Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x b))).Definable₁ LRV {c} := by
  set Y := Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x b)) with hY
  have hall : ∀ i, ((Fin.append d (Fin.append x b)) i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt _ i)
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hall (Fin.castAdd (n + n) i)
  have hxb : ∀ i, ((Fin.append x b) i).val ∈ cl Y := fun i => by
    simpa only [Fin.append_right] using hall (Fin.natAdd 1 i)
  have hx : ∀ i, (x i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hxb (Fin.castAdd n i)
  have hb : ∀ i, (b i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using hxb (Fin.natAdd n i)
  exact adjoinPt_definable (Bounded.subset_adjoinPt _ _) _ (append_closure hd (append_closure hb hx))

theorem funBc_eq_zero {T : Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base) {k : ℕ} {f : S.Fun k} (h : f = 0) :
    funBc S T hST f = 0 := by
  subst h
  refine Setting.Fun.ext fun a => ?_
  rw [funBc_value, Setting.Fun.value_zero, map_zero, Setting.Fun.value_zero]

/-- **The slice of `A ⊛ B` with exchanged blocks at `(x, b)`** is `B(·, b) ⋆ A(·, b, x)`. -/
theorem lastSlice_reindex_mulX (A : S.Fun (1 + (n + n))) (B : S.Fun (1 + n)) (x b : Fin n → VF M) :
    lastSlice S (reindexFun S (liftX (swapP n)) (mulX S A B)) (Fin.append x b) =
      starFun (ext0 S (Fin.append x b)) (funBc (ext0 S b) (ext0 S (Fin.append x b)) (ext0_le_right x b)
        (lastSlice S B b)) (lastSlice S (reindexFun S (liftX (swapP n)) A) (Fin.append x b)) := by
  set T := ext0 S (Fin.append x b) with hT
  set A' := lastSlice S (reindexFun S (liftX (swapP n)) A) (Fin.append x b) with hA'
  set B' := funBc (ext0 S b) T (ext0_le_right x b) (lastSlice S B b) with hB'
  have hH : lastSlice S (Setting.Fun.pint S (n := 1 + (n + n)) (m := 1)
      (reindexFun S (liftLead (swapP n)) (mulIntX S A B))) (Fin.append x b) = leb (shearFun T (prodFun T A' B')) := by
    refine lastSlice_pint_of_agr _ _ _ (fun d y => ?_)
    have e1 := reindexFun_value (liftLead (swapP n)) (mulIntX S A B) (Fin.append (Fin.append d (Fin.append x b)) y)
    rw [append_liftLead, append_liftX, append_swapG] at e1
    have e2 := mulIntX_value A B d y b x
    have e3 := convIntegrand_value (S := T) B' A' d y
    rw [hB', funBc_value] at e3
    have e4 := lastSlice_value (reindexFun S (liftX (swapP n)) A) (Fin.append x b) (d - y)
    have e5 := swapX_value A (d - y) x b
    have e6 := lastSlice_value B b y
    set Y := Bounded.adjoinPt (T.C.base : Set M) (Fin.append d y) with hY
    have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
    have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
    have hB0 : ((ext0 S b).C.base : Set M) ⊆ cl Y := (ext0_le_right x b).trans hBY
    have hd : ∀ i, (d i).val ∈ cl Y := fun i => by
      have := subset_cl Y (coord_mem_adjoinPt (S := (T.C.base : Set M)) (Fin.append d y) (Fin.castAdd 1 i))
      rwa [Fin.append_left] at this
    have hy : ∀ i, (y i).val ∈ cl Y := fun i => by
      have := subset_cl Y (coord_mem_adjoinPt (S := (T.C.base : Set M)) (Fin.append d y) (Fin.natAdd 1 i))
      rwa [Fin.append_right] at this
    have hz : ∀ i, ((Fin.append x b) i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 (S := S) _ i)
    have hx : ∀ i, (x i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hz (Fin.castAdd n i)
    have hb : ∀ i, (b i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using hz (Fin.natAdd n i)
    have hdy : ∀ i, ((d - y) i).val ∈ cl Y := fun i => vf_sub_mem_closure' (hd i) (hy i)
    have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d (Fin.append x b)) y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd hz) hy)
    have hP1' : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (Fin.append d (Fin.append b x)) y) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hd (append_closure hb hx)) hy)
    have hP2 : Bounded.adjoinPt (S.C.base : Set M)
        (Fin.append (Fin.append (d - y) (Fin.append b x)) (Fin.append y b)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure (append_closure hdy (append_closure hb hx)) (append_closure hy hb))
    have hP3 : Bounded.adjoinPt (T.C.base : Set M) (pt2 d y) ⊆ cl Y := subset_cl Y
    have hP4 : Bounded.adjoinPt (T.C.base : Set M) (pt2 (d - y) y) ⊆ cl Y :=
      adjoinPt_sub_cl hBY _ (append_closure hdy hy)
    have hP5 : Bounded.adjoinPt (T.C.base : Set M) (d - y) ⊆ cl Y := adjoinPt_sub_cl hBY _ hdy
    have hP6 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - y) (Fin.append x b)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdy hz)
    have hP7 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - y) (Fin.append b x)) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hdy (append_closure hb hx))
    have hP8 : Bounded.adjoinPt ((ext0 S b).C.base : Set M) y ⊆ cl Y := adjoinPt_sub_cl hB0 _ hy
    have hP9 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append y b) ⊆ cl Y :=
      adjoinPt_sub_cl hS0 _ (append_closure hy hb)
    refine agr_via Y hP1 hP3 (fun c hc => Or.inr hc) ?_
    rw [e1.bc_eq hP1 hP1', e2.bc_eq hP1' hP2, e3.bc_eq hP3 hP4]
    simp only [map_mul, baseChangeKRC_baseChangeKRC]
    rw [e4.bc_eq hP5 hP6, e5.bc_eq hP6 hP7, e6.bc_eq hP8 hP9]
  rw [reindex_mulX, lastSlice_smul, hH, baseChangeKRC_qD S.hc (base_subset_ext0 S _)]
  rfl

end Swaps

section Phi

variable {S : Setting M} {n : ℕ}

/-- The kernel `K_Q(d, b, x) = Q(d - Σ bᵢxᵢ, b)` on `|b| < |e_Q|`, `|x| < |e_P|`. -/
def plKer (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) : S.Fun (1 + (n + n)) :=
  kerK S Q.1 (kernelFun S DQ.he₁0 DP.he₁0 DQ.he₁ DP.he₁)

/-- `A(d, x, b) = K_Q(d, b, x)`. -/
def plA (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) : S.Fun (1 + (n + n)) :=
  reindexFun S (swapInG 1 n n) (plKer P Q DP DQ)

theorem plA_value (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) (d : Fin 1 → VF M)
    (x b : Fin n → VF M) :
    Agr S.hc (Setting.Fun.value S (plA P Q DP DQ) (Fin.append d (Fin.append x b)))
      (Setting.Fun.value S (plKer P Q DP DQ) (Fin.append d (Fin.append b x))) :=
  swapIn_value _ d x b

/-- **`Φ_{P,Q}(d, x, b) = 𝐪 ∫ K_Q(d - y, b, x) P(y, x) dy`.** -/
def plPhi (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) : IRep S (n + n) :=
  ⟨mulX S (plA P Q DP DQ) P.1, firstInv_mulX_right _ P.2⟩

/-- The fibre of `A` at `x` in the box is the twist of `Q` by `x`. -/
theorem fibre_plA (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) (x : Fin n → VF M)
    (hx : ∀ i, Valued.v (x i) < Valued.v DP.e₁) :
    fibreRep S (n₁ := n) (n₂ := n) (plA P Q DP DQ) x =
      twist (ext0 S x) x (coord_mem_ext0 (S := S) x) (funBc S (ext0 S x) (base_subset_ext0 S x) Q.1) := by
  set T' := ext0 S x with hT'
  have hxT : ∀ i, (x i).val ∈ (T'.C.base : Set M) := coord_mem_ext0 (S := S) x
  refine Setting.Fun.ext fun p => Agr.eq ?_
  obtain ⟨d, b, rfl⟩ := exists_append p
  have e1 := fibreRep_value (plA P Q DP DQ) x d b
  have e2 := plA_value P Q DP DQ d x b
  have e3 := twist_value x hxT (funBc S T' (base_subset_ext0 S x) Q.1) d b
  rw [funBc_value] at e3
  have hsum : ∑ i, b i * x i = ∑ i, x i * b i := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  set Y := Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d b) with hY
  have hBY : (T'.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S x).trans hBY
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => by
    have := subset_cl Y (coord_mem_adjoinPt (S := (T'.C.base : Set M)) (Fin.append d b) (Fin.castAdd n i))
    rwa [Fin.append_left] at this
  have hb : ∀ i, (b i).val ∈ cl Y := fun i => by
    have := subset_cl Y (coord_mem_adjoinPt (S := (T'.C.base : Set M)) (Fin.append d b) (Fin.natAdd 1 i))
    rwa [Fin.append_right] at this
  have hx' : ∀ i, (x i).val ∈ cl Y := fun i => hBY (hxT i)
  have hw : (d 0 - ∑ i, x i * b i).val ∈ cl Y := vf_sub_mem_closure' (hd 0)
    (vf_sum_mem_closure Finset.univ _ (hS0 S.zero_mem_base) (fun i _ => Bounded.vf_mul_mem_closure (hx' i) (hb i)))
  have hP1 : Bounded.adjoinPt (T'.C.base : Set M) (Fin.append d b) ⊆ cl Y := subset_cl Y
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x b)) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure hd (append_closure hx' hb))
  have hP3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append b x)) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure hd (append_closure hb hx'))
  have hP4 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (cst (d 0 - ∑ i, x i * b i)) b) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure (fin1_closure hw) hb)
  have hP5 : Bounded.adjoinPt (T'.C.base : Set M) (Fin.append (cst (d 0 - ∑ i, x i * b i)) b) ⊆ cl Y :=
    adjoinPt_sub_cl hBY _ (append_closure (fin1_closure hw) hb)
  refine agr_via Y hP1 hP1 (fun c hc => Or.inl hc) ?_
  rw [e1.bc_eq hP1 hP2, e2.bc_eq hP2 hP3, e3.bc_eq hP1 hP5, baseChangeKRC_baseChangeKRC]
  by_cases hbin : ∀ i, Valued.v (b i) < Valued.v DQ.e₁
  · have e4 := kerK_value DQ.he₁0 DP.he₁0 DQ.he₁ DP.he₁ Q.1 Q.2 d b x hbin hx
    rw [hsum] at e4
    rw [plKer] at e2 ⊢
    rw [e4.bc_eq hP3 hP4]
  · rw [plKer, kerK_value_out DQ.he₁0 DP.he₁0 DQ.he₁ DP.he₁ Q.1 d b x (fun h => hbin h.1), DQ.supp _ b hbin,
      map_zero, map_zero]

/-- **Integrating out `b`: `∫_b Φ_{P,Q}(·, x, b) = f(x) ĝ(x)`.** -/
theorem inner_plPhi (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) :
    innerIFn S n n (Submodule.Quotient.mk (plPhi P Q DP DQ)) =
      mulIFn S n (Submodule.Quotient.mk P) (fourierIFn S n (Submodule.Quotient.mk Q)) := by
  refine ifn_ext fun x => ?_
  have hL : valueKCC (innerIFn S n n (Submodule.Quotient.mk (plPhi P Q DP DQ))) x =
      kccAt (innerIRep S n n (plPhi P Q DP DQ)) x := rfl
  rw [hL, valueKCC_mulIFn, valueKCC_mk, valueKCC_fourierIFn, ifnBc_mk, fourierAt_mk, kccAt, kccAt,
    ← RingHom.map_mul]
  congr 1
  refine Subtype.ext ?_
  show lastSlice S (innerFun S (n₁ := n) (n₂ := n) (mulX S (plA P Q DP DQ) P.1)) x =
    starFun (ext0 S x) (lastSlice S P.1 x)
      (leb (twist (ext0 S x) x (coord_mem_ext0 (S := S) x) (funBc S (ext0 S x) (base_subset_ext0 S x) Q.1)))
  rw [lastSlice_innerFun, fibreRep_mulX, leb_convFirst]
  by_cases hx : ∀ i, Valued.v (x i) < Valued.v DP.e₁
  · rw [fibre_plA P Q DP DQ x hx]
  · have h0 : lastSlice S P.1 x = 0 := lastSlice_zero_of_value (fun d => DP.supp d x hx)
    rw [h0, starFun_zero_left, starFun_zero_left]

/-- `A(d, x, b) = Q(d - x·b, x)` read through the exchange of blocks: at `(x, b)` in the boxes, the slice of
the exchanged `A` is `e_{x·b} ⋆ Q(·, x)`. -/
theorem slice_swapA (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) (x b : Fin n → VF M)
    (hx : ∀ i, Valued.v (x i) < Valued.v DQ.e₁) (hb : ∀ i, Valued.v (b i) < Valued.v DP.e₁)
    (hc : (∑ i, x i * b i).val ∈ ((ext0 S (Fin.append x b)).C.base : Set M)) :
    lastSlice S (reindexFun S (liftX (swapP n)) (plA P Q DP DQ)) (Fin.append x b) =
      starFun (ext0 S (Fin.append x b)) (ecFun _ (∑ i, x i * b i) hc)
        (funBc (ext0 S x) (ext0 S (Fin.append x b)) (ext0_le_left x b) (lastSlice S Q.1 x)) := by
  set T := ext0 S (Fin.append x b) with hT
  set c := ∑ i, x i * b i with hcdef
  have hQinv : Inv T mmSet (funBc (ext0 S x) T (ext0_le_left x b) (lastSlice S Q.1 x)) :=
    funBc_inv _ ((firstInv_iff_lastSlice mmSet Q.1).mp Q.2 x)
  refine lastSlice_eq_of_agr _ _ _ (fun d => ?_)
  have e1 := swapX_value (plA P Q DP DQ) d x b
  have e2 := plA_value P Q DP DQ d b x
  have e3 := kerK_value DQ.he₁0 DP.he₁0 DQ.he₁ DP.he₁ Q.1 Q.2 d x b hx hb
  have e4 := starFun_ec_left (S := T) c hc _ hQinv d
  rw [funBc_value] at e4
  have e5 := lastSlice_value Q.1 x (d - cst c)
  have hpt : Fin.append (cst (d 0 - ∑ i, x i * b i)) x = Fin.append (d - cst c) x := by
    congr 1; exact fin1_ext (by simp [cst, hcdef])
  rw [hpt] at e3
  set Y := Bounded.adjoinPt (T.C.base : Set M) d with hY
  have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
  have hX0 : ((ext0 S x).C.base : Set M) ⊆ cl Y := (ext0_le_left x b).trans hBY
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt d i)
  have hz : ∀ i, ((Fin.append x b) i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 (S := S) _ i)
  have hx' : ∀ i, (x i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hz (Fin.castAdd n i)
  have hb' : ∀ i, (b i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using hz (Fin.natAdd n i)
  have hdc : ∀ i, ((d - cst c) i).val ∈ cl Y := fin1_closure (vf_sub_mem_closure' (hd 0) (hBY hc))
  have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x b)) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure hd hz)
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append b x)) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure hd (append_closure hb' hx'))
  have hP3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - cst c) x) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure hdc hx')
  have hP4 : Bounded.adjoinPt (T.C.base : Set M) d ⊆ cl Y := subset_cl Y
  have hP5 : Bounded.adjoinPt ((ext0 S x).C.base : Set M) (d - cst c) ⊆ cl Y := adjoinPt_sub_cl hX0 _ hdc
  have hP6 : Bounded.adjoinPt (T.C.base : Set M) (d - cst c) ⊆ cl Y := adjoinPt_sub_cl hBY _ hdc
  refine agr_via Y hP1 hP4 (fun c hc => Or.inr hc) ?_
  rw [e1.bc_eq hP1 hP2, e2.bc_eq hP2 hP1, plKer, e3.bc_eq hP1 hP3, e4.bc_eq hP4 hP6, baseChangeKRC_baseChangeKRC,
    e5.bc_eq hP5 hP3]

theorem slice_A (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) (x b : Fin n → VF M)
    (hx : ∀ i, Valued.v (x i) < Valued.v DP.e₁) (hb : ∀ i, Valued.v (b i) < Valued.v DQ.e₁)
    (hc : (∑ i, x i * b i).val ∈ ((ext0 S (Fin.append x b)).C.base : Set M)) :
    lastSlice S (plA P Q DP DQ) (Fin.append x b) =
      starFun (ext0 S (Fin.append x b)) (ecFun _ (∑ i, x i * b i) hc)
        (funBc (ext0 S b) (ext0 S (Fin.append x b)) (ext0_le_right x b) (lastSlice S Q.1 b)) := by
  set T := ext0 S (Fin.append x b) with hT
  set c := ∑ i, x i * b i with hcdef
  have hQinv : Inv T mmSet (funBc (ext0 S b) T (ext0_le_right x b) (lastSlice S Q.1 b)) :=
    funBc_inv _ ((firstInv_iff_lastSlice mmSet Q.1).mp Q.2 b)
  refine lastSlice_eq_of_agr _ _ _ (fun d => ?_)
  have e2 := plA_value P Q DP DQ d x b
  have e3 := kerK_value DQ.he₁0 DP.he₁0 DQ.he₁ DP.he₁ Q.1 Q.2 d b x hb hx
  have e4 := starFun_ec_left (S := T) c hc _ hQinv d
  rw [funBc_value] at e4
  have e5 := lastSlice_value Q.1 b (d - cst c)
  have hpt : Fin.append (cst (d 0 - ∑ i, b i * x i)) b = Fin.append (d - cst c) b := by
    congr 1
    refine fin1_ext ?_
    simp only [cst, Pi.sub_apply, hcdef]
    rw [Finset.sum_congr rfl (fun i _ => mul_comm (b i) (x i))]
  rw [hpt] at e3
  set Y := Bounded.adjoinPt (T.C.base : Set M) d with hY
  have hBY : (T.C.base : Set M) ⊆ cl Y := fun c hc => subset_cl Y (Or.inl hc)
  have hS0 : (S.C.base : Set M) ⊆ cl Y := (base_subset_ext0 S _).trans hBY
  have hB0 : ((ext0 S b).C.base : Set M) ⊆ cl Y := (ext0_le_right x b).trans hBY
  have hd : ∀ i, (d i).val ∈ cl Y := fun i => subset_cl Y (coord_mem_adjoinPt d i)
  have hz : ∀ i, ((Fin.append x b) i).val ∈ cl Y := fun i => hBY (coord_mem_ext0 (S := S) _ i)
  have hx' : ∀ i, (x i).val ∈ cl Y := fun i => by simpa only [Fin.append_left] using hz (Fin.castAdd n i)
  have hb' : ∀ i, (b i).val ∈ cl Y := fun i => by simpa only [Fin.append_right] using hz (Fin.natAdd n i)
  have hdc : ∀ i, ((d - cst c) i).val ∈ cl Y := fin1_closure (vf_sub_mem_closure' (hd 0) (hBY hc))
  have hP1 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append x b)) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure hd hz)
  have hP2 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append d (Fin.append b x)) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure hd (append_closure hb' hx'))
  have hP3 : Bounded.adjoinPt (S.C.base : Set M) (Fin.append (d - cst c) b) ⊆ cl Y :=
    adjoinPt_sub_cl hS0 _ (append_closure hdc hb')
  have hP4 : Bounded.adjoinPt (T.C.base : Set M) d ⊆ cl Y := subset_cl Y
  have hP5 : Bounded.adjoinPt ((ext0 S b).C.base : Set M) (d - cst c) ⊆ cl Y := adjoinPt_sub_cl hB0 _ hdc
  have hP6 : Bounded.adjoinPt (T.C.base : Set M) (d - cst c) ⊆ cl Y := adjoinPt_sub_cl hBY _ hdc
  have e1 := lastSlice_value (plA P Q DP DQ) (Fin.append x b) d
  refine agr_via Y hP1 hP4 (fun c hc => Or.inr hc) ?_
  rw [e2.bc_eq hP1 hP2, plKer, e3.bc_eq hP2 hP3, e4.bc_eq hP4 hP6, baseChangeKRC_baseChangeKRC, e5.bc_eq hP5 hP3]

/-- Out of the boxes the slices vanish. -/
theorem slice_swapA_zero (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) (x b : Fin n → VF M)
    (hx : ¬ ∀ i, Valued.v (x i) < Valued.v DQ.e₁) :
    lastSlice S (reindexFun S (liftX (swapP n)) (plA P Q DP DQ)) (Fin.append x b) = 0 := by
  refine lastSlice_zero_of_value (fun d => ?_)
  have e := (swapX_value (plA P Q DP DQ) d x b).trans (plA_value P Q DP DQ d b x)
    (fun c hc => (swap_params d x b c hc).mono Set.subset_union_left)
  rw [plKer, kerK_value_out DQ.he₁0 DP.he₁0 DQ.he₁ DP.he₁ Q.1 d x b (fun h => hx h.1)] at e
  exact Agr.eq_of_def e Agr.zero (fun c hc => Bounded.definable₁_of_mem hc)

theorem slice_A_zero (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) (x b : Fin n → VF M)
    (hb : ¬ ∀ i, Valued.v (b i) < Valued.v DQ.e₁) :
    lastSlice S (plA P Q DP DQ) (Fin.append x b) = 0 := by
  refine lastSlice_zero_of_value (fun d => ?_)
  have e := plA_value P Q DP DQ d x b
  rw [plKer, kerK_value_out DQ.he₁0 DP.he₁0 DQ.he₁ DP.he₁ Q.1 d b x (fun h => hb h.1)] at e
  exact Agr.eq_of_def e Agr.zero (swap_params d x b)

theorem slice_zero_of_supp {P : IRep S n} (DP : FourierData P.1) {T : Setting M} (x : Fin n → VF M)
    (h : ((ext0 S x).C.base : Set M) ⊆ T.C.base) (hx : ¬ ∀ i, Valued.v (x i) < Valued.v DP.e₁) :
    funBc (ext0 S x) T h (lastSlice S P.1 x) = 0 :=
  funBc_eq_zero h (lastSlice_zero_of_value (fun d => DP.supp d x hx))

/-- **Exchanging the blocks turns `Φ_{P,Q}` into `Φ_{Q,P}`.** -/
theorem perm_plPhi (P Q : IRep S n) (DP : FourierData P.1) (DQ : FourierData Q.1) :
    permIFn S (n + n) (swapP n) (Submodule.Quotient.mk (plPhi P Q DP DQ)) =
      Submodule.Quotient.mk (plPhi Q P DQ DP) := by
  show Submodule.Quotient.mk (permIRep S (n + n) (swapP n) (plPhi P Q DP DQ)) = _
  refine irep_class_eq _ _ (fun z => ?_)
  obtain ⟨x, b, rfl⟩ := exists_append z
  rw [kccAt, kccAt]
  congr 1
  refine Subtype.ext ?_
  show lastSlice S (reindexFun S (liftX (swapP n)) (mulX S (plA P Q DP DQ) P.1)) (Fin.append x b) =
    lastSlice S (mulX S (plA Q P DQ DP) Q.1) (Fin.append x b)
  rw [lastSlice_reindex_mulX, lastSlice_mulX]
  set T := ext0 S (Fin.append x b) with hT
  by_cases hb : ∀ i, Valued.v (b i) < Valued.v DP.e₁
  · by_cases hx : ∀ i, Valued.v (x i) < Valued.v DQ.e₁
    · have hc : (∑ i, x i * b i).val ∈ (T.C.base : Set M) := by
        refine base_closed (vf_sum_mem_closure Finset.univ _ (mem_closure_of_mem T.zero_mem_base) (fun i _ => ?_))
        have hz := coord_mem_ext0 (S := S) (Fin.append x b)
        exact Bounded.vf_mul_mem_closure (mem_closure_of_mem (by simpa only [Fin.append_left] using hz (Fin.castAdd n i)))
          (mem_closure_of_mem (by simpa only [Fin.append_right] using hz (Fin.natAdd n i)))
      have key : ∀ a e q : T.Fun 1, starFun T a (starFun T e q) = starFun T q (starFun T e a) := by
        intro a e q; rw [← starFun_assoc, starFun_comm a e, starFun_comm]
      rw [slice_swapA P Q DP DQ x b hx hb hc, slice_A Q P DQ DP x b hx hb hc, key]
    · rw [slice_swapA_zero P Q DP DQ x b hx, slice_zero_of_supp DQ x _ hx, starFun_zero_right, starFun_zero_left]
  · rw [slice_A_zero Q P DQ DP x b hb, slice_zero_of_supp DP b _ hb, starFun_zero_left, starFun_zero_right]

end Phi

section Thm413

variable {S : Setting M} {n : ℕ}

/-- **The classical form of the Plancherel formula**: `∫ 𝓕f · g = ∫ f · 𝓕g`. -/
theorem plancherel_classical (f g : IFn S n) :
    integralIFn S n (mulIFn S n (fourierIFn S n f) g) = integralIFn S n (mulIFn S n f (fourierIFn S n g)) := by
  induction f using Submodule.Quotient.induction_on with | _ P => ?_
  induction g using Submodule.Quotient.induction_on with | _ Q => ?_
  obtain ⟨DP⟩ := exists_fourierData P.1
  obtain ⟨DQ⟩ := exists_fourierData Q.1
  rw [mulIFn_comm (fourierIFn S n _), ← inner_plPhi Q P DQ DP, ← inner_plPhi P Q DP DQ, integralIFn_inner,
    integralIFn_inner, ← perm_plPhi P Q DP DQ, integralIFn_perm]

/-- **Theorem 4.13 (Plancherel formula)**: `∫ f g = ∫ 𝓕f · 𝓕(ǧ)`, `ǧ = g(-·)`. -/
theorem plancherel (f g : IFn S n) :
    integralIFn S n (mulIFn S n f g) =
      integralIFn S n (mulIFn S n (fourierIFn S n f) (fourierIFn S n (reflIFn S n g))) := by
  rw [plancherel_classical, fourier_inversion, reflIFn_reflIFn]

end Thm413

end FourierSection4.Bdd
