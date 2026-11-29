import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The coefficient ring `KRC`: the algebra (Notation 2.15)

The paper defines `KRC` as the zeroth graded piece of
`ggk RV[√u][√u⁻¹]`, where `u = c₀ o₀` has degree `2` and `√u` has degree `1`.
That description presupposes that `ggk RV` is a commutative ring.
In the pinned `integration_in_acvf` it is not known to be: two positive-degree
classes commute only up to the class of the sign of the coordinate swap, and
commutativity is proved only after normalization by the class `[1]₁` of the
point (`HK.normalized_volume_ring_mul_comm`). Since `[1]₁ = o₀` is a unit of
`KRC` anyway, we build `KRC` from
the normalized ring.

Let `N` be a commutative ring (the normalized coefficient ring: a class `x` of
degree `k` becomes `x̄ = x [1]₁⁻ᵏ`), and let `o, c ∈ N` be the normalized images
of `o₀` and `c₀`. Put `ū = o c`, the normalized `u`. Then the zeroth graded
piece of `ggk RV[√u][√u⁻¹]` is

  `N[ū⁻¹][s] / (s² - ū)`,

where `s` is the normalized `√u` (`√u [1]₁⁻¹`): an element `x √u⁻ᵏ` with `x` of
degree `k` is `x̄ s⁻ᵏ`. This is `KRCRing N o c` below. The decomposition
`KRC = T₀ ⊕ T₋₁ √u` of Notation 2.15 is the power basis `1, s` over `T₀ = N[ū⁻¹]`
(`KRCRing.powerBasis`), and `q⁻¹ = o₀ √u⁻¹`, `q = c₀ √u⁻¹` are `o s⁻¹`, `c s⁻¹`.

Everything in this file is ring theory; nothing here depends on valued fields.
-/

noncomputable section

open Polynomial

namespace FourierSection2

variable (N : Type*) [CommRing N] (o c : N)

/-- The normalized `u = c₀ o₀`. -/
def KRCRing.u : N := o * c

/-- The ring `T₀ = N[ū⁻¹]`, the zeroth graded piece of `ggk RV[u⁻¹]` after normalization. -/
abbrev KRCRing.T0 := Localization.Away (KRCRing.u N o c)

/-- The defining polynomial `X² - ū` of the square root of `u`. -/
def KRCRing.poly : Polynomial (KRCRing.T0 N o c) :=
  X ^ 2 - C (algebraMap N (KRCRing.T0 N o c) (KRCRing.u N o c))

theorem KRCRing.poly_monic : (KRCRing.poly N o c).Monic :=
  monic_X_pow_sub_C _ (by norm_num)

theorem KRCRing.poly_natDegree [Nontrivial (KRCRing.T0 N o c)] :
    (KRCRing.poly N o c).natDegree = 2 :=
  natDegree_X_pow_sub_C

/-- **The coefficient ring `KRC`** (Notation 2.15, as corrected here), built from the
normalized ring `N` and the normalized images `o`, `c` of `o₀`, `c₀`. -/
abbrev KRCRing := AdjoinRoot (KRCRing.poly N o c)

namespace KRCRing

/-- The inclusion of the normalized coefficient ring: `x [1]₁⁻ᵏ ↦ x √u⁻ᵏ qᵏ`-style
image, i.e. the canonical homomorphism from the normalized ring. -/
def coeff : N →+* KRCRing N o c :=
  (algebraMap (T0 N o c) (KRCRing N o c)).comp (algebraMap N (T0 N o c))

/-- The normalized `√u`. -/
def s : KRCRing N o c := AdjoinRoot.root (poly N o c)

theorem s_sq : s N o c ^ 2 = coeff N o c (u N o c) := by
  have h : (aeval (s N o c)) (poly N o c) = 0 := by
    rw [s, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [poly, map_sub, map_pow, aeval_X, aeval_C] at h
  rw [sub_eq_zero] at h
  exact h

theorem coeff_u_isUnit : IsUnit (coeff N o c (u N o c)) :=
  (IsLocalization.Away.algebraMap_isUnit (u N o c) (S := T0 N o c)).map
    (algebraMap (T0 N o c) (KRCRing N o c))

theorem s_isUnit : IsUnit (s N o c) := by
  have h : IsUnit (s N o c ^ 2) := by rw [s_sq]; exact coeff_u_isUnit N o c
  rw [pow_two] at h
  exact isUnit_of_mul_isUnit_left h

/-- The normalized `√u` as a unit. -/
def sUnit : (KRCRing N o c)ˣ := (s_isUnit N o c).unit

@[simp] theorem sUnit_val : (sUnit N o c : KRCRing N o c) = s N o c :=
  (s_isUnit N o c).unit_spec

/-- `√u⁻¹`, normalized. -/
def sInv : KRCRing N o c := ((sUnit N o c)⁻¹ : (KRCRing N o c)ˣ)

theorem s_mul_sInv : s N o c * sInv N o c = 1 := by
  rw [sInv, ← sUnit_val]; exact (sUnit N o c).mul_inv

theorem sInv_mul_s : sInv N o c * s N o c = 1 := by
  rw [mul_comm]; exact s_mul_sInv N o c

/-- The element of `KRC` given by a class of degree `k`: `x √u⁻ᵏ`, where `x` is given by its
normalized image `x̄ = x [1]₁⁻ᵏ ∈ N`. -/
def ofDegree (k : ℕ) (x : N) : KRCRing N o c := coeff N o c x * sInv N o c ^ k

/-- `q⁻¹ = o₀ √u⁻¹`. -/
def qInv : KRCRing N o c := ofDegree N o c 1 o

/-- `q = c₀ √u⁻¹`. -/
def q : KRCRing N o c := ofDegree N o c 1 c

theorem q_mul_qInv : q N o c * qInv N o c = 1 := by
  have h : coeff N o c (u N o c) * sInv N o c ^ 2 = 1 := by
    rw [← s_sq, ← mul_pow, s_mul_sInv, one_pow]
  simp only [q, qInv, ofDegree, pow_one]
  have hu : coeff N o c (u N o c) = coeff N o c o * coeff N o c c := map_mul (coeff N o c) o c
  calc coeff N o c c * sInv N o c * (coeff N o c o * sInv N o c)
      = coeff N o c (u N o c) * sInv N o c ^ 2 := by
        rw [hu]; ring
    _ = 1 := h

theorem qInv_mul_q : qInv N o c * q N o c = 1 := by rw [mul_comm]; exact q_mul_qInv N o c

/-- `q` as a unit; its inverse is `q⁻¹ = o₀ √u⁻¹`. -/
def qUnit : (KRCRing N o c)ˣ := ⟨q N o c, qInv N o c, q_mul_qInv N o c, qInv_mul_q N o c⟩

@[simp] theorem qUnit_val : (qUnit N o c : KRCRing N o c) = q N o c := rfl
@[simp] theorem qUnit_inv : ((qUnit N o c)⁻¹ : (KRCRing N o c)ˣ) = qInv N o c := rfl

theorem q_isUnit : IsUnit (q N o c) := (qUnit N o c).isUnit

/-- The square-root class: `√u · √u⁻¹`-type multiplicativity of the elements `x √u⁻ᵏ`. -/
theorem ofDegree_mul (k l : ℕ) (x y : N) :
    ofDegree N o c k x * ofDegree N o c l y = ofDegree N o c (k + l) (x * y) := by
  simp only [ofDegree, map_mul, pow_add]; ring

theorem ofDegree_add (k : ℕ) (x y : N) :
    ofDegree N o c k (x + y) = ofDegree N o c k x + ofDegree N o c k y := by
  simp only [ofDegree, map_add, add_mul]

theorem ofDegree_sub (k : ℕ) (x y : N) :
    ofDegree N o c k (x - y) = ofDegree N o c k x - ofDegree N o c k y := by
  simp only [ofDegree, map_sub, sub_mul]

theorem ofDegree_zero (k : ℕ) : ofDegree N o c k 0 = 0 := by simp [ofDegree]

theorem ofDegree_zero_degree (x : N) : ofDegree N o c 0 x = coeff N o c x := by
  simp [ofDegree]

/-- Raising the degree by two with a factor `u` does not change the element:
`x u √u⁻⁽ᵏ⁺²⁾ = x √u⁻ᵏ`. -/
theorem ofDegree_add_two_mul_u (k : ℕ) (x : N) :
    ofDegree N o c (k + 2) (x * u N o c) = ofDegree N o c k x := by
  have h : coeff N o c (u N o c) * sInv N o c ^ 2 = 1 := by
    rw [← s_sq, ← mul_pow, s_mul_sInv, one_pow]
  simp only [ofDegree, map_mul, pow_add]
  calc coeff N o c x * coeff N o c (u N o c) * (sInv N o c ^ k * sInv N o c ^ 2)
      = coeff N o c x * sInv N o c ^ k * (coeff N o c (u N o c) * sInv N o c ^ 2) := by ring
    _ = coeff N o c x * sInv N o c ^ k := by rw [h, mul_one]

/-- Multiplication by the class `[r]₀` of degree `0` is multiplication by its
normalized image. -/
theorem ofDegree_mul_degree_zero (k : ℕ) (r x : N) :
    ofDegree N o c 0 r * ofDegree N o c k x = ofDegree N o c k (r * x) := by
  rw [ofDegree_mul, zero_add]

/-- **The cancellation of the normalization factor.** If two homogeneous elements of the
same degree have the same normalized image, they have the same image in `KRC`. The
two sides of Fubini and of the change of variables are homogeneous of the same degree `n + k`,
so the factor by which the normalization of `integration_in_acvf` (division by `[1]₁ⁿ⁺ᵏ`) and
that of the paper (division by `√uⁿ⁺ᵏ`) differ is the same on both sides. -/
theorem ofDegree_congr (k : ℕ) {x y : N} (h : x = y) :
    ofDegree N o c k x = ofDegree N o c k y := by rw [h]

/-- The two normalizations differ by `qᵏ`-type factors only: `x √u⁻ᵏ = x̄ (o s⁻¹)ᵏ o⁻ᵏ` when
`o` is a unit; in particular, when `o = 1` (that is, `o₀ = [1]₁`), `x √u⁻ᵏ = x̄ q⁻ᵏ`. -/
theorem ofDegree_eq_qInv_pow_of_o_eq_one (ho : o = 1) (k : ℕ) (x : N) :
    ofDegree N o c k x = coeff N o c x * qInv N o c ^ k := by
  simp [ofDegree, qInv, ho]

/-! ### The decomposition `KRC = T₀ ⊕ T₋₁ √u` -/

/-- **The decomposition.** `KRC` is free over `T₀ = N[ū⁻¹]` with basis `1, √u` (normalized: `1, s`). -/
def powerBasis : PowerBasis (T0 N o c) (KRCRing N o c) :=
  AdjoinRoot.powerBasis' (poly_monic N o c)

theorem powerBasis_gen : (powerBasis N o c).gen = s N o c := by
  simp [powerBasis, s, AdjoinRoot.powerBasis']

theorem powerBasis_dim [Nontrivial (T0 N o c)] : (powerBasis N o c).dim = 2 := by
  simp [powerBasis, AdjoinRoot.powerBasis', poly_natDegree]

/-- Every element of `KRC` is `a + b √u` with `a, b ∈ T₀`. -/
theorem exists_decomposition (x : KRCRing N o c) :
    ∃ a b : T0 N o c, x = algebraMap (T0 N o c) _ a + algebraMap (T0 N o c) _ b * s N o c := by
  rcases subsingleton_or_nontrivial (T0 N o c) with hs | hs
  · refine ⟨0, 0, ?_⟩
    have h10 : (1 : T0 N o c) = 0 := Subsingleton.elim _ _
    calc x = x * algebraMap (T0 N o c) (KRCRing N o c) 1 := by rw [map_one, mul_one]
      _ = _ := by rw [h10]; simp
  refine AdjoinRoot.induction_on _ x (fun p => ?_)
  set r := p %ₘ poly N o c with hr_def
  have hdeg : r.degree < 2 := by
    have := degree_modByMonic_lt p (poly_monic N o c)
    rwa [degree_eq_natDegree (poly_monic N o c).ne_zero, poly_natDegree] at this
  have hr : r = C (r.coeff 1) * X + C (r.coeff 0) :=
    eq_X_add_C_of_degree_le_one (Order.le_of_lt_succ hdeg)
  have hp : AdjoinRoot.mk (poly N o c) p = AdjoinRoot.mk (poly N o c) r := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨p /ₘ poly N o c, ?_⟩
    have := modByMonic_add_div p (poly N o c)
    rw [hr_def]
    linear_combination -this
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  rw [hp]
  conv_lhs => rw [hr]
  simp only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq, s]
  ring

/-! ### Base change `KRC → KRC_a` -/

variable {N} {o c}
variable {N' : Type*} [CommRing N'] {o' c' : N'}

/-- A ring homomorphism of normalized rings that sends `o, c` to `o', c'` induces the base-change
homomorphism `KRC → KRC_a`. It is not claimed to be injective. -/
def map (φ : N →+* N') (ho : φ o = o') (hc : φ c = c') :
    KRCRing N o c →+* KRCRing N' o' c' := by
  have hu : IsUnit ((coeff N' o' c').comp φ (u N o c)) := by
    have : (coeff N' o' c').comp φ (u N o c) = coeff N' o' c' (u N' o' c') := by
      simp only [RingHom.comp_apply, u, map_mul, ho, hc]
    rw [this]
    exact coeff_u_isUnit N' o' c'
  let ψ : T0 N o c →+* KRCRing N' o' c' := IsLocalization.Away.lift (u N o c) hu
  refine AdjoinRoot.lift ψ (s N' o' c') ?_
  have hψ : ψ (algebraMap N (T0 N o c) (u N o c)) = coeff N' o' c' (u N' o' c') := by
    change IsLocalization.lift _ (algebraMap N (T0 N o c) (u N o c)) = _
    rw [IsLocalization.lift_eq]
    simp only [RingHom.comp_apply, u, map_mul, ho, hc]
  simp only [poly, eval₂_sub, eval₂_X_pow, eval₂_C, hψ, s_sq, sub_self]

theorem map_coeff (φ : N →+* N') (ho : φ o = o') (hc : φ c = c') (x : N) :
    map φ ho hc (coeff N o c x) = coeff N' o' c' (φ x) := by
  simp only [map, coeff, RingHom.comp_apply, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
    IsLocalization.Away.lift, IsLocalization.lift_eq]

theorem map_s (φ : N →+* N') (ho : φ o = o') (hc : φ c = c') :
    map φ ho hc (s N o c) = s N' o' c' := by
  simp only [map, s, AdjoinRoot.lift_root]

theorem map_sInv (φ : N →+* N') (ho : φ o = o') (hc : φ c = c') :
    map φ ho hc (sInv N o c) = sInv N' o' c' := by
  have h1 : map φ ho hc (sInv N o c) * s N' o' c' = 1 := by
    rw [← map_s φ ho hc, ← map_mul, sInv_mul_s, map_one]
  calc map φ ho hc (sInv N o c) = map φ ho hc (sInv N o c) * (s N' o' c' * sInv N' o' c') := by
        rw [s_mul_sInv, mul_one]
    _ = sInv N' o' c' := by rw [← mul_assoc, h1, one_mul]

theorem map_ofDegree (φ : N →+* N') (ho : φ o = o') (hc : φ c = c') (k : ℕ) (x : N) :
    map φ ho hc (ofDegree N o c k x) = ofDegree N' o' c' k (φ x) := by
  simp only [ofDegree, map_mul, map_pow, map_coeff, map_sInv]

theorem map_q (φ : N →+* N') (ho : φ o = o') (hc : φ c = c') :
    map φ ho hc (q N o c) = q N' o' c' := by
  rw [q, map_ofDegree, hc, q]

theorem map_qInv (φ : N →+* N') (ho : φ o = o') (hc : φ c = c') :
    map φ ho hc (qInv N o c) = qInv N' o' c' := by
  rw [qInv, map_ofDegree, ho, qInv]

/-! ### The arithmetic of Example 2.18

Only the ring identities of the example are stated here; the volumes themselves are computed
as integrals in `Example218Volumes.lean`, `Example218K2.lean` and `Example218Ell.lean`. -/

section Example

variable {R : Type*} [CommRing R] (q qInv l : R)

/-- `vol(𝒰) = 𝐪 - 𝐪⁻¹ = (𝐪² - 1) 𝐪⁻¹` (Convention 2.17). -/
theorem vol_units_eq (h : q * qInv = 1) : q - qInv = (q ^ 2 - 1) * qInv := by
  linear_combination (-q) * h

/-- Example 2.18: `vol(𝔐 × 𝒰 × 𝔒) = 𝐪⁻¹ (𝐪 - 𝐪⁻¹) 𝐪 = 𝐪 - 𝐪⁻¹`, the `τ`-volume of `K̂''`. -/
theorem vol_K''_eq (h : q * qInv = 1) : qInv * (q - qInv) * q = q - qInv := by
  linear_combination (q - qInv) * h

/-- Example 2.18: `vol_τ(Î) = 𝐥 𝐪 𝐪⁻¹ = 𝐥`. -/
theorem vol_I_eq (h : q * qInv = 1) : l * q * qInv = l := by
  linear_combination l * h

/-- Example 2.18: `vol_τ(K) = vol_τ(K̂') + vol_τ(K̂'') = 𝐥 𝐪² + 𝐪 - 𝐪⁻¹`. -/
theorem vol_K_eq (h : q * qInv = 1) :
    l * q ^ 2 + qInv * (q - qInv) * q = l * q ^ 2 + q - qInv := by
  linear_combination (q - qInv) * h

/-- Example 2.18: for a local field, where `𝐥 = 𝐪 - 𝐪⁻¹`, `vol_τ(K) = (𝐪² + 1) vol_τ(I)`, the index
of `I` in `K` times the volume of `I`. -/
theorem vol_K_local (hl : l = q - qInv) :
    l * q ^ 2 + q - qInv = (q ^ 2 + 1) * l := by
  rw [hl]; ring

end Example

end KRCRing

end FourierSection2
