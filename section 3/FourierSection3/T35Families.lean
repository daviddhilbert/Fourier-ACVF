import FourierSection3.T35SectionMem

/-!
# Theorem 3.5: families of cosets of `𝒪`

* `nat_not_mem_MMset`: `v(n) = 0` for a positive integer `n` (residue characteristic `0`).
* `exists_out_of_finM`: a coset of `𝒪` is not contained in a finite union of cosets of `𝔐`.
* `famOf E`: for `E` a definable finite union of cosets of `𝔐`, the cosets of `𝒪` meeting `E`
  form a finite definable family (they are the exceptional cosets of the indicator of `E`,
  special-transformations Lemma 3.18); every point of `E` lies in one of them (`famOf_dom`).
* `famOfL L`: the exceptional cosets of `𝒪` of the terms of a representative (Lemma 3.4); every
  point of `excListCarrier S L` lies in one of them (`famOfL_dom`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section3.BallImaginaries SpecialTransformations.Section3.CosetBallFamilies
open SpecialTransformations.Section5 (GammaSetDefinable gammaLogicInput gammaPointCode gammaPointSort vfAt)
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section7
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-- **`v(n) = 0` for `n ≠ 0`**: the residue characteristic is `0`. -/
theorem nat_not_mem_MMset (S : Setting M) (k : ℕ) (hk : k ≠ 0) : ((k : ℕ) : VFType (M := M)) ∉ MMset := by
  intro h
  rw [mem_MMset_iff] at h
  have h1 := SpecialTransformations.Section3.Average.nat_unit S.C.model00 k hk
  have h2 : vval ((k : ℕ) : VFType (M := M)) ≤ vval (1 : VFType (M := M)) := by
    rw [Values.vrv_le_iff]
    convert h1 using 1
    · rfl
    · exact RVCalc.rv_one inferInstance
  have h3 := h2.trans_eq Values.vf_value_one
  exact absurd (lt_of_lt_of_le h h3) (lt_irrefl _)

theorem nat_mem_OOset : ∀ k : ℕ, ((k : ℕ) : VFType (M := M)) ∈ OOset
  | 0 => by rw [Nat.cast_zero]; exact (mem_OOset_iff 0).mpr (le_vval_zero 1)
  | k+1 => by
    rw [Nat.cast_succ]
    exact OOset_add (nat_mem_OOset k) ((mem_OOset_iff 1).mpr (by rw [vval_one]))

theorem natDiff_not_mem_MMset (S : Setting M) (n m : ℕ) (hnm : n ≠ m) :
    ((n : ℕ) : VFType (M := M)) - ((m : ℕ) : VFType (M := M)) ∉ MMset := by
  rcases lt_or_gt_of_ne hnm with h | h
  · intro hmem
    have hk : m - n ≠ 0 := by omega
    apply nat_not_mem_MMset S (m - n) hk
    have he : ((m - n : ℕ) : VFType (M := M)) = -(((n : ℕ) : VFType (M := M)) - ((m : ℕ) : VFType (M := M))) := by
      rw [Nat.cast_sub (le_of_lt h)]; abel
    rw [he, neg_mem_MMset_iff]; exact hmem
  · intro hmem
    have hk : n - m ≠ 0 := by omega
    apply nat_not_mem_MMset S (n - m) hk
    rw [Nat.cast_sub (le_of_lt h)]; exact hmem

variable {S}

/-- **A coset of `𝒪` is not contained in a finite union of cosets of `𝔐`.** -/
theorem exists_out_of_finM (E : VFSet S 0) (hE : FinMCosets S E) (y : VFType (M := M)) :
    ∃ z : VFType (M := M), z - y ∈ OOset ∧ (fun _ : Fin (0+1) => z) ∉ E.carrier := by
  obtain ⟨Fs, hFs⟩ := hE
  by_contra hall
  have hall' : ∀ z : VFType (M := M), z - y ∈ OOset → (fun _ : Fin (0+1) => z) ∈ E.carrier :=
    fun z hz => by
      by_contra hzE
      exact hall ⟨z, hz, hzE⟩
  have hz : ∀ n : ℕ, ∃ c ∈ Fs, (y + (n : VFType (M := M))) - c ∈ MMset := by
    intro n
    have h1 : (y + (n : VFType (M := M))) - y ∈ OOset := by
      rw [add_sub_cancel_left]; exact nat_mem_OOset n
    exact (hFs (fun _ => y + (n : VFType (M := M)))).mp (hall' _ h1)
  choose c hcF hc using hz
  have hcard : Fs.card < (Finset.range (Fs.card + 1)).card := by
    rw [Finset.card_range]; exact Nat.lt_succ_self _
  obtain ⟨n, -, m, -, hne, hcnm⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (fun n _ => hcF n)
  apply natDiff_not_mem_MMset S n m hne
  have h := MMset_sub (hc n) (hc m)
  have he : y + (n : VFType (M := M)) - c n - (y + (m : VFType (M := M)) - c m) =
      (n : VFType (M := M)) - (m : VFType (M := M)) := by rw [hcnm]; abel
  rwa [he] at h

/-! ### The cosets of `𝒪` meeting a finite union of cosets of `𝔐` -/

/-- The indicator code of `E`. -/
def indCode (E : VFSet S 0) (x : VFType (M := M)) : Set (Fin 0 → M) :=
  {_z | (fun _ : Fin (0+1) => x) ∈ E.carrier}

theorem indCode_graph_definable (E : VFSet S 0) :
    DefinableOverBase S.base MixedPolynomialSyntax.contextSort (BallFibreConstancy.graph (indCode E)) := by
  have h : DefinableOverBase S.base (gammaPointSort (0+1) 0)
      (gammaPointCode '' {p : SpecialTransformations.Section5.Point (M := M) (0+1) 0 | p.1 ∈ E.carrier}) :=
    E.gamma
  have h2 := h.preimage_real (MixedPolynomialSyntax.contextSort (m := 0)) (fun i : Fin ((0+1)+0) => (i : Fin (0+1)))
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨x, hx0, hx⟩
    refine ⟨⟨((fun _ => x), Fin.elim0), hx, ?_⟩, ?_⟩
    · funext i
      fin_cases i
      exact hx0
    · intro i
      fin_cases i
      change iVF (z 0)
      rw [← hx0]; exact x.property
  · rintro ⟨⟨p, hp, hpz⟩, -⟩
    refine ⟨p.1 0, congrFun hpz 0, ?_⟩
    show (fun _ : Fin (0+1) => p.1 0) ∈ E.carrier
    rw [← point_eq_const p.1]
    exact hp

/-- The cosets of `𝒪` on which the indicator of `E` is not constant. -/
def famOf (E : VFSet S 0) : CosetFamily S ooSub where
  A := exceptionalBalls ooSub (indCode E)
  fin := exceptionalBalls_finite ooSub _ (lemma_3_18_1_gamma_base S.C.model00 S.base ooSub
    (oo_definableAtBase S) (indCode E) (fun _ _ _ i => i.elim0) (indCode_graph_definable E))
  defn := exceptionalBalls_definable_base S.base ooSub (oo_definableAtBase S) (indCode E)
    (fun _ _ _ i => i.elim0) (indCode_graph_definable E)
  coset := fun D hD => by
    obtain ⟨d, -, he⟩ := hD
    exact ⟨d, he.symm⟩

/-- A point of a member of a coset family is related to some centre. -/
theorem gRel_exists_of_mem (Φ : CosetFamily S ooSub) (D : Ball M) (hD : D ∈ Φ.A)
    (y : VFType (M := M)) (hy : y.val ∈ underlying D) :
    ∃ u : VFType (M := M), ![y.val, u.val] ∈ gRel Φ :=
  ⟨⟨Φ.center ⟨D, hD⟩, underlying_subset_vf D (Φ.center_mem ⟨D, hD⟩)⟩, gRel_of_mem Φ D hD y hy⟩

/-- The coset of `𝒪` of a point `y` is coded by a ball. -/
theorem oo_coset_coded (S : Setting M) (y : VFType (M := M)) :
    ∃ D : Ball M, underlying D = cosetBody ooSub (QuotientAddGroup.mk' ooSub y) :=
  additive_coset_coded ooSub (additive_subgroup_isBall_gamma_base S.C.model00 S.base ooSub
    (oo_definableAtBase S)) _

/-- **Every point of `E` lies in a member of `famOf E`.** -/
theorem famOf_dom (E : VFSet S 0) (hE : FinMCosets S E) (y : VFType (M := M))
    (hy : (fun _ : Fin (0+1) => y) ∈ E.carrier) : ∃ u : VFType (M := M), ![y.val, u.val] ∈ gRel (famOf E) := by
  obtain ⟨z, hzy, hzE⟩ := exists_out_of_finM E hE y
  have hbad : QuotientAddGroup.mk' ooSub y ∈ badClasses ooSub (indCode E) := by
    refine ⟨y, z, rfl, (mk_eq_of_sub_mem hzy), fun he => ?_⟩
    have h1 : (Fin.elim0 : Fin 0 → M) ∈ indCode E y := hy
    rw [he] at h1
    exact hzE h1
  obtain ⟨D, hD⟩ := oo_coset_coded S y
  have hDA : D ∈ (famOf E).A := ⟨_, hbad, hD.symm⟩
  refine gRel_exists_of_mem (famOf E) D hDA y ?_
  rw [hD]
  exact ⟨y, rfl, rfl⟩

/-! ### The exceptional cosets of a representative -/

/-- The exceptional cosets of `𝒪` of the terms of a list of representatives. -/
def famOfL (L : List (S.AnyRep 0)) : CosetFamily S ooSub where
  A := excBalls S ooSub L
  fin := excBalls_finite S ooSub (oo_definableAtBase S) L
  defn := excBalls_definable S ooSub (oo_definableAtBase S) L
  coset := fun D hD => excBalls_coset S ooSub L D hD

/-- **Every point of the exceptional set of Lemma 3.4 lies in a member of `famOfL L`.** -/
theorem famOfL_dom (L : List (S.AnyRep 0)) (x : Fin (0+1) → VFType (M := M))
    (hx : x ∈ excListCarrier S L) : x ∈ gDomCarrier (famOfL L) := by
  obtain ⟨F, hF, y, hxy, hne⟩ := hx
  have hbad : QuotientAddGroup.mk' ooSub (x 0) ∈ badClasses ooSub (fibreCode S F.2) :=
    ⟨x 0, y, rfl, (mk_eq_of_sub_mem hxy).symm, hne⟩
  obtain ⟨D, hD⟩ := oo_coset_coded S (x 0)
  have hDA : D ∈ (famOfL L).A := ⟨F, hF, _, hbad, hD.symm⟩
  refine gRel_exists_of_mem (famOfL L) D hDA (x 0) ?_
  rw [hD]
  exact ⟨x 0, rfl, rfl⟩

end FourierSection3
