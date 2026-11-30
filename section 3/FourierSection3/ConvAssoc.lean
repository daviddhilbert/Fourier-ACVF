import FourierSection3.KCCUnit

/-!
# Associativity of the convolution

Over `T = S⟨a⟩`, the function `Φ(x, y) = f(x) g(y - x) h(a - y)` on `VF²`. Integrating `x` first
gives `(f * g)(y) h(a - y)`; integrating `y` first (after swapping the coordinates, which preserves
integrals, `integral_pull_perm`) and translating `y = x + z` gives `f(x) (g * h)(a - x)`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section5 (PresentedSet pointSpace)
open IntegrationInACVF.Section6
open FourierSection2 FourierSection2.Setting

namespace FourierSection3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

variable (S : Setting M)

/-- `z ↦ c - z_j` from `VF^{m+1}` to `VF`, `c` definable. -/
def reflCoord {m : ℕ} (j : Fin (m+1)) (c : VFType (M := M)) (hc : c.val ∈ S.base.real) : S.VFPointMap m 0 where
  toFun z _ := c - z j
  map _ := SpecialTransformations.Section5.Map.comp
    (affPointMap true (fun _ : Fin 1 => c) S.base.real (fun _ => hc))
    (mixedCoordinatePointMap (fun _ : Fin 1 => j) id S.base.real)
  map_val _ _ := rfl
  mem z _ := sub_mem_base _ ((S.le_extendVF z).real hc) (S.extendVF_contains z j)

variable {S}

/-- **The fibre of the convolution integrand at `a`** is `u · h(a - ·)` over `S⟨a⟩`. -/
theorem fibre_convIntegrand_eq (u h : S.Fn 0) (a : Fin 1 → VFType (M := M)) :
    (Fn.convIntegrand u h).fibre a =
      baseChangeFn (S.le_extendVF a) u *
        (baseChangeFn (S.le_extendVF a) h).pull (reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0)) := by
  apply Fn.ext
  intro y
  have hSy : S.Le ((S.extendVF a).extendVF y) := Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF y)
  have hay : (a 0).val ∈ ((S.extendVF a).extendVF y).base.real :=
    ((S.extendVF a).le_extendVF y).real (S.extendVF_contains a 0)
  have hyy : (y 0).val ∈ ((S.extendVF a).extendVF y).base.real := (S.extendVF a).extendVF_contains y 0
  have Q1 : (S.extendVF y).Le ((S.extendVF a).extendVF y) :=
    le_extendVF_of_le hSy y ((S.extendVF a).extendVF_contains y)
  have Q2 : (S.extendVF (fun _ : Fin 1 => a 0 - y 0)).Le ((S.extendVF a).extendVF y) :=
    le_extendVF_of_le hSy _ (fun _ => sub_mem_base _ hay hyy)
  let ρ := reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0)
  have hρ : ρ.toFun y = (fun _ : Fin 1 => a 0 - y 0) := rfl
  have hv := Fn.value_mul (baseChangeFn (S.le_extendVF a) u) ((baseChangeFn (S.le_extendVF a) h).pull ρ) y
  calc ((Fn.convIntegrand u h).fibre a).value y
      = krcExt Q1 (u.value y) * krcExt Q2 (h.value (fun _ : Fin 1 => a 0 - y 0)) := conv_fibre_value u h a y Q1 Q2
    _ = krcExt (extendVF_mono (S.le_extendVF a) y) (u.value y) *
          krcExt (ρ.le y) (krcExt (extendVF_mono (S.le_extendVF a) (ρ.toFun y)) (h.value (ρ.toFun y))) :=
        congrArg₂ (· * ·) rfl ((krcExt_value_congr S h hρ.symm _ _).trans (krcExt_comp _ _ _).symm)
    _ = (baseChangeFn (S.le_extendVF a) u).value y *
          krcExt (ρ.le y) ((baseChangeFn (S.le_extendVF a) h).value (ρ.toFun y)) :=
        congrArg₂ (· * ·) (value_baseChangeFn _ u y).symm (congrArg _ (value_baseChangeFn _ h _).symm)
    _ = (baseChangeFn (S.le_extendVF a) u).value y *
          ((baseChangeFn (S.le_extendVF a) h).pull ρ).value y := congrArg (_ * ·) (Fn.value_pull ρ _ y).symm
    _ = _ := hv.symm

/-- The fibre of `F(y, x) k(x)` at `x` is `k(x)` times the fibre of `F`. -/
theorem fibre_mul_last {T : Setting M} (F : T.Fn 1) (k : T.Fn 0) (x : Fin 1 → VFType (M := M)) :
    (F * k.pull (projLast T 0)).fibre x = k.value x • F.fibre x := by
  apply Fn.ext
  intro y
  have E := le_of_eq' (T.extendVF_cons x y).symm
  have hL : (projLast T 0).toFun (Fin.cons (y 0) x) = x := by
    funext i; rw [fin1_eq_zero i]; rfl
  have hv := Fn.value_mul F (k.pull (projLast T 0)) (Fin.cons (y 0) x)
  rw [Fn.value_pull] at hv
  have hs := Fn.value_smul (k.value x) (F.fibre x) y
  calc ((F * k.pull (projLast T 0)).fibre x).value y
      = krcExt E ((F * k.pull (projLast T 0)).value (Fin.cons (y 0) x)) := fibre_value_eq_krcExt _ x y
    _ = krcExt E (F.value (Fin.cons (y 0) x) *
          krcExt ((projLast T 0).le _) (k.value ((projLast T 0).toFun (Fin.cons (y 0) x)))) := congrArg _ hv
    _ = krcExt E (F.value (Fin.cons (y 0) x)) *
          krcExt E (krcExt ((projLast T 0).le _) (k.value ((projLast T 0).toFun (Fin.cons (y 0) x)))) :=
        map_mul _ _ _
    _ = (F.fibre x).value y * (T.extendVF x).toPoint y (k.value x) :=
        congrArg₂ (· * ·) (fibre_value_eq_krcExt F x y).symm
          ((krcExt_comp _ _ _).trans (krcExt_value_congr T k hL _ _))
    _ = _ := (mul_comm _ _).trans hs.symm

/-- **A factor depending only on the tail leaves the head integral.** -/
theorem headIntegral_mul_last {T : Setting M} (F : T.Fn 1) (k : T.Fn 0) :
    Fn.headIntegral (F * k.pull (projLast T 0)) = Fn.headIntegral F * k := by
  apply Fn.ext
  intro x
  calc (Fn.headIntegral (F * k.pull (projLast T 0))).value x
      = ((F * k.pull (projLast T 0)).fibre x).integral := Fn.value_headIntegral _ x
    _ = (k.value x • F.fibre x).integral := congrArg _ (fibre_mul_last F k x)
    _ = k.value x * (F.fibre x).integral := Fn.integral_smul _ _
    _ = (Fn.headIntegral F).value x * k.value x := by
        rw [mul_comm, Fn.value_headIntegral]
    _ = _ := (Fn.value_mul _ _ x).symm

/-- **Base change commutes with convolution.** -/
theorem conv_baseChangeFn {T : Setting M} (h : S.Le T) (f g : S.Fn 0) :
    Fn.conv (baseChangeFn h f) (baseChangeFn h g) = baseChangeFn h (Fn.conv f g) := by
  apply Fn.ext
  intro y
  have hfib : (Fn.convIntegrand (baseChangeFn h f) (baseChangeFn h g)).fibre y =
      baseChangeFn (extendVF_mono h y) ((Fn.convIntegrand f g).fibre y) := by
    apply Fn.ext
    intro x
    have hTx : T.Le ((T.extendVF y).extendVF x) := Le.trans' (T.le_extendVF y) ((T.extendVF y).le_extendVF x)
    have hSx : S.Le ((S.extendVF y).extendVF x) := Le.trans' (S.le_extendVF y) ((S.extendVF y).le_extendVF x)
    have hyT : (y 0).val ∈ ((T.extendVF y).extendVF x).base.real :=
      ((T.extendVF y).le_extendVF x).real (T.extendVF_contains y 0)
    have hxT : (x 0).val ∈ ((T.extendVF y).extendVF x).base.real := (T.extendVF y).extendVF_contains x 0
    have hyS : (y 0).val ∈ ((S.extendVF y).extendVF x).base.real :=
      ((S.extendVF y).le_extendVF x).real (S.extendVF_contains y 0)
    have hxS : (x 0).val ∈ ((S.extendVF y).extendVF x).base.real := (S.extendVF y).extendVF_contains x 0
    have Q1 : (T.extendVF x).Le ((T.extendVF y).extendVF x) :=
      le_extendVF_of_le hTx x ((T.extendVF y).extendVF_contains x)
    have Q2 : (T.extendVF (fun _ : Fin 1 => y 0 - x 0)).Le ((T.extendVF y).extendVF x) :=
      le_extendVF_of_le hTx _ (fun _ => sub_mem_base _ hyT hxT)
    have R1 : (S.extendVF x).Le ((S.extendVF y).extendVF x) :=
      le_extendVF_of_le hSx x ((S.extendVF y).extendVF_contains x)
    have R2 : (S.extendVF (fun _ : Fin 1 => y 0 - x 0)).Le ((S.extendVF y).extendVF x) :=
      le_extendVF_of_le hSx _ (fun _ => sub_mem_base _ hyS hxS)
    calc ((Fn.convIntegrand (baseChangeFn h f) (baseChangeFn h g)).fibre y).value x
        = krcExt Q1 ((baseChangeFn h f).value x) *
            krcExt Q2 ((baseChangeFn h g).value (fun _ : Fin 1 => y 0 - x 0)) := conv_fibre_value _ _ y x Q1 Q2
      _ = krcExt Q1 (krcExt (extendVF_mono h x) (f.value x)) *
            krcExt Q2 (krcExt (extendVF_mono h _) (g.value (fun _ : Fin 1 => y 0 - x 0))) :=
          congrArg₂ (· * ·) (congrArg _ (value_baseChangeFn h f x)) (congrArg _ (value_baseChangeFn h g _))
      _ = krcExt (extendVF_mono (extendVF_mono h y) x) (krcExt R1 (f.value x)) *
            krcExt (extendVF_mono (extendVF_mono h y) x) (krcExt R2 (g.value (fun _ : Fin 1 => y 0 - x 0))) :=
          congrArg₂ (· * ·) ((krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm)
            ((krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm)
      _ = krcExt (extendVF_mono (extendVF_mono h y) x)
            (krcExt R1 (f.value x) * krcExt R2 (g.value (fun _ : Fin 1 => y 0 - x 0))) := (map_mul _ _ _).symm
      _ = krcExt (extendVF_mono (extendVF_mono h y) x) (((Fn.convIntegrand f g).fibre y).value x) :=
          congrArg _ (conv_fibre_value f g y x R1 R2).symm
      _ = _ := (value_baseChangeFn _ _ x).symm
  calc (Fn.conv (baseChangeFn h f) (baseChangeFn h g)).value y
      = ((Fn.convIntegrand (baseChangeFn h f) (baseChangeFn h g)).fibre y).integral := Fn.value_conv _ _ y
    _ = (baseChangeFn (extendVF_mono h y) ((Fn.convIntegrand f g).fibre y)).integral := congrArg _ hfib
    _ = krcExt (extendVF_mono h y) (((Fn.convIntegrand f g).fibre y).integral) := integral_baseChangeFn _ _
    _ = krcExt (extendVF_mono h y) ((Fn.conv f g).value y) := congrArg _ (Fn.value_conv f g y).symm
    _ = _ := (value_baseChangeFn h _ y).symm

/-! ### The integrand `Φ(x, y) = f(x) g(y - x) h(a - y)` over `S⟨a⟩` -/

/-- `Φ(x, y) = f(x) g(y - x) h(a - y)` on `VF²` over `S⟨a⟩`. -/
def phiFn (f g h : S.Fn 0) (a : Fin 1 → VFType (M := M)) : (S.extendVF a).Fn 1 :=
  Fn.convIntegrand (baseChangeFn (S.le_extendVF a) f) (baseChangeFn (S.le_extendVF a) g) *
    ((baseChangeFn (S.le_extendVF a) h).pull
      (reflCoord (S.extendVF a) (m := 0) 0 (a 0) (S.extendVF_contains a 0))).pull (projLast _ 0)

/-- **Integrating `x` first gives `(f * g)(y) h(a - y)`.** -/
theorem headIntegral_phiFn (f g h : S.Fn 0) (a : Fin 1 → VFType (M := M)) :
    Fn.headIntegral (phiFn f g h a) = (Fn.convIntegrand (Fn.conv f g) h).fibre a := by
  rw [phiFn, headIntegral_mul_last, fibre_convIntegrand_eq]
  show Fn.conv _ _ * _ = _
  rw [conv_baseChangeFn]

/-- The value of `Φ`, for any inclusions of the bases. -/
theorem phiFn_value (f g h : S.Fn 0) (a : Fin 1 → VFType (M := M)) (w : Fin 2 → VFType (M := M))
    (P1 : (S.extendVF (fun _ : Fin 1 => w 0)).Le ((S.extendVF a).extendVF w))
    (P2 : (S.extendVF (fun _ : Fin 1 => w 1 - w 0)).Le ((S.extendVF a).extendVF w))
    (P3 : (S.extendVF (fun _ : Fin 1 => a 0 - w 1)).Le ((S.extendVF a).extendVF w)) :
    (phiFn f g h a).value w =
      krcExt P1 (f.value (fun _ => w 0)) * krcExt P2 (g.value (fun _ => w 1 - w 0)) *
        krcExt P3 (h.value (fun _ => a 0 - w 1)) := by
  let T := S.extendVF a
  let ρ := reflCoord T (m := 0) 0 (a 0) (S.extendVF_contains a 0)
  have hv := Fn.value_mul (Fn.convIntegrand (baseChangeFn (S.le_extendVF a) f) (baseChangeFn (S.le_extendVF a) g))
    (((baseChangeFn (S.le_extendVF a) h).pull ρ).pull (projLast T 0)) w
  have hc := Fn.value_convIntegrand (baseChangeFn (S.le_extendVF a) f) (baseChangeFn (S.le_extendVF a) g) w
  have h1 : (T.projFirst 0).toFun w = (fun _ : Fin 1 => w 0) := by
    funext i; rw [fin1_eq_zero i]; rfl
  have h2 : (T.diffMap 0).toFun w = (fun _ : Fin 1 => w 1 - w 0) := by
    funext i; rw [fin1_eq_zero i]; rfl
  have h3 : ρ.toFun ((projLast T 0).toFun w) = (fun _ : Fin 1 => a 0 - w 1) := rfl
  calc (phiFn f g h a).value w
      = (Fn.convIntegrand (baseChangeFn (S.le_extendVF a) f) (baseChangeFn (S.le_extendVF a) g)).value w *
          (((baseChangeFn (S.le_extendVF a) h).pull ρ).pull (projLast T 0)).value w := hv
    _ = (krcExt ((T.projFirst 0).le w) ((baseChangeFn (S.le_extendVF a) f).value ((T.projFirst 0).toFun w)) *
          krcExt ((T.diffMap 0).le w) ((baseChangeFn (S.le_extendVF a) g).value ((T.diffMap 0).toFun w))) *
          krcExt ((projLast T 0).le w) (krcExt (ρ.le _)
            ((baseChangeFn (S.le_extendVF a) h).value (ρ.toFun ((projLast T 0).toFun w)))) :=
        congrArg₂ (· * ·) hc ((Fn.value_pull _ _ w).trans (congrArg _ (Fn.value_pull _ _ _)))
    _ = _ := by
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
        · exact (congrArg _ (value_baseChangeFn _ f _)).trans
            ((krcExt_comp _ _ _).trans (krcExt_value_congr S f h1 _ _))
        · exact (congrArg _ (value_baseChangeFn _ g _)).trans
            ((krcExt_comp _ _ _).trans (krcExt_value_congr S g h2 _ _))
        · exact (congrArg _ ((congrArg _ (value_baseChangeFn _ h _)).trans (krcExt_comp _ _ _))).trans
            ((krcExt_comp _ _ _).trans (krcExt_value_congr S h h3 _ _))

/-- Points of `VF` in a base. -/
theorem pt_le {U : Setting M} (hSU : S.Le U) (t : VFType (M := M)) (ht : t.val ∈ U.base.real) :
    (S.extendVF (fun _ : Fin 1 => t)).Le U :=
  le_extendVF_of_le hSU _ (fun _ => ht)

theorem fin1_fun_eq {α : Type} (p : Fin 1 → α) : p = fun _ => p 0 := by
  funext i; rw [fin1_eq_zero i]

/-- Base change of a product of three base-changed elements. -/
theorem krcExt_mul3 {U V S1 S2 S3 : Setting M} (E : U.Le V) (P1 : S1.Le U) (P2 : S2.Le U) (P3 : S3.Le U)
    (Q1 : S1.Le V) (Q2 : S2.Le V) (Q3 : S3.Le V) (x1 : S1.KRC) (x2 : S2.KRC) (x3 : S3.KRC) :
    krcExt E (krcExt P1 x1 * krcExt P2 x2 * krcExt P3 x3) = krcExt Q1 x1 * krcExt Q2 x2 * krcExt Q3 x3 := by
  rw [map_mul, map_mul, krcExt_comp, krcExt_comp, krcExt_comp]

/-- The value of `Φ` at a point with coordinates `(x, u)`, base-changed anywhere. -/
theorem phiFn_value' (f g h : S.Fn 0) (a : Fin 1 → VFType (M := M)) (w : Fin 2 → VFType (M := M))
    (x u : VFType (M := M)) (h0 : w 0 = x) (h1 : w 1 = u) {U : Setting M} (K : ((S.extendVF a).extendVF w).Le U)
    (A1 : (S.extendVF (fun _ : Fin 1 => x)).Le U) (A2 : (S.extendVF (fun _ : Fin 1 => u - x)).Le U)
    (A3 : (S.extendVF (fun _ : Fin 1 => a 0 - u)).Le U) :
    krcExt K ((phiFn f g h a).value w) =
      krcExt A1 (f.value (fun _ => x)) * krcExt A2 (g.value (fun _ => u - x)) *
        krcExt A3 (h.value (fun _ => a 0 - u)) := by
  have hTw : (S.extendVF a).Le ((S.extendVF a).extendVF w) := (S.extendVF a).le_extendVF w
  have hSw : S.Le ((S.extendVF a).extendVF w) := Le.trans' (S.le_extendVF a) hTw
  have hw0 : (w 0).val ∈ ((S.extendVF a).extendVF w).base.real := (S.extendVF a).extendVF_contains w 0
  have hw1 : (w 1).val ∈ ((S.extendVF a).extendVF w).base.real := (S.extendVF a).extendVF_contains w 1
  have haw : (a 0).val ∈ ((S.extendVF a).extendVF w).base.real := hTw.real (S.extendVF_contains a 0)
  have P1 := pt_le hSw (w 0) hw0
  have P2 := pt_le hSw (w 1 - w 0) (sub_mem_base _ hw1 hw0)
  have P3 := pt_le hSw (a 0 - w 1) (sub_mem_base _ haw hw1)
  rw [phiFn_value f g h a w P1 P2 P3, krcExt_mul3 K P1 P2 P3 (Le.trans' P1 K) (Le.trans' P2 K) (Le.trans' P3 K)]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact krcExt_value_congr S f (by funext _; exact h0) _ _
  · exact krcExt_value_congr S g (by funext _; rw [h0, h1]) _ _
  · exact krcExt_value_congr S h (by funext _; rw [h1]) _ _

theorem swap_cons_zero (u : VFType (M := M)) (x : Fin 1 → VFType (M := M)) :
    ((Fin.cons u x : Fin 2 → VFType (M := M)) ∘ (Equiv.swap (0 : Fin 2) 1)) 0 = x 0 := by
  show (Fin.cons u x : Fin 2 → VFType (M := M)) ((Equiv.swap (0 : Fin 2) 1) 0) = x 0
  rw [Equiv.swap_apply_left]; rfl

theorem swap_cons_one (u : VFType (M := M)) (x : Fin 1 → VFType (M := M)) :
    ((Fin.cons u x : Fin 2 → VFType (M := M)) ∘ (Equiv.swap (0 : Fin 2) 1)) 1 = u := by
  show (Fin.cons u x : Fin 2 → VFType (M := M)) ((Equiv.swap (0 : Fin 2) 1) 1) = u
  rw [Equiv.swap_apply_right]; rfl

/-- The swapped `Φ`, as a function of `u` over `S⟨a⟩⟨x⟩`: `f(x) g(u - x) h(a - u)`. -/
theorem psi_fibre_value (f g h : S.Fn 0) (a x u : Fin 1 → VFType (M := M))
    (A1 : (S.extendVF (fun _ : Fin 1 => x 0)).Le (((S.extendVF a).extendVF x).extendVF u))
    (A2 : (S.extendVF (fun _ : Fin 1 => u 0 - x 0)).Le (((S.extendVF a).extendVF x).extendVF u))
    (A3 : (S.extendVF (fun _ : Fin 1 => a 0 - u 0)).Le (((S.extendVF a).extendVF x).extendVF u)) :
    (((phiFn f g h a).pull (permPointMap (S.extendVF a) (Equiv.swap 0 1))).fibre x).value u =
      krcExt A1 (f.value (fun _ => x 0)) * krcExt A2 (g.value (fun _ => u 0 - x 0)) *
        krcExt A3 (h.value (fun _ => a 0 - u 0)) := by
  calc (((phiFn f g h a).pull (permPointMap (S.extendVF a) (Equiv.swap 0 1))).fibre x).value u
      = krcExt (le_of_eq' ((S.extendVF a).extendVF_cons x u).symm)
          (((phiFn f g h a).pull (permPointMap (S.extendVF a) (Equiv.swap 0 1))).value (Fin.cons (u 0) x)) :=
        fibre_value_eq_krcExt _ x u
    _ = krcExt (le_of_eq' ((S.extendVF a).extendVF_cons x u).symm)
          (krcExt ((permPointMap (S.extendVF a) (Equiv.swap 0 1)).le (Fin.cons (u 0) x))
            ((phiFn f g h a).value ((permPointMap (S.extendVF a) (Equiv.swap 0 1)).toFun (Fin.cons (u 0) x)))) :=
        congrArg _ (Fn.value_pull _ _ _)
    _ = krcExt (Le.trans' ((permPointMap (S.extendVF a) (Equiv.swap 0 1)).le (Fin.cons (u 0) x))
            (le_of_eq' ((S.extendVF a).extendVF_cons x u).symm))
          ((phiFn f g h a).value ((permPointMap (S.extendVF a) (Equiv.swap 0 1)).toFun (Fin.cons (u 0) x))) :=
        krcExt_comp _ _ _
    _ = _ := phiFn_value' f g h a _ (x 0) (u 0) (swap_cons_zero (u 0) x) (swap_cons_one (u 0) x) _ A1 A2 A3

/-- The value of a fibre of the convolution integrand, base-changed anywhere. -/
theorem conv_fibre_value' (g h : S.Fn 0) (p v : Fin 1 → VFType (M := M)) {U : Setting M}
    (K : ((S.extendVF p).extendVF v).Le U) (B2 : (S.extendVF v).Le U)
    (B3 : (S.extendVF (fun _ : Fin 1 => p 0 - v 0)).Le U) :
    krcExt K (((Fn.convIntegrand g h).fibre p).value v) =
      krcExt B2 (g.value v) * krcExt B3 (h.value (fun _ : Fin 1 => p 0 - v 0)) := by
  have hSv : S.Le ((S.extendVF p).extendVF v) := Le.trans' (S.le_extendVF p) ((S.extendVF p).le_extendVF v)
  have hpv : (p 0).val ∈ ((S.extendVF p).extendVF v).base.real :=
    ((S.extendVF p).le_extendVF v).real (S.extendVF_contains p 0)
  have hvv : (v 0).val ∈ ((S.extendVF p).extendVF v).base.real := (S.extendVF p).extendVF_contains v 0
  have Q1 : (S.extendVF v).Le ((S.extendVF p).extendVF v) :=
    le_extendVF_of_le hSv v ((S.extendVF p).extendVF_contains v)
  have Q2 : (S.extendVF (fun _ : Fin 1 => p 0 - v 0)).Le ((S.extendVF p).extendVF v) :=
    le_extendVF_of_le hSv _ (fun _ => sub_mem_base _ hpv hvv)
  exact (congrArg (krcExt K) (conv_fibre_value g h p v Q1 Q2)).trans
    ((map_mul _ _ _).trans (congrArg₂ (· * ·) (krcExt_comp _ _ _) (krcExt_comp _ _ _)))

/-- The right-hand side `f(x) (g ⋆ h)(a - x)`, unfolded at `u`. -/
theorem rhs_fibre_value (f g h : S.Fn 0) (a x u : Fin 1 → VFType (M := M))
    (hle : (S.extendVF (fun _ : Fin 1 => a 0 - x 0)).Le ((S.extendVF a).extendVF x))
    (hx : ∀ i, ((fun _ : Fin 1 => x 0) i).val ∈ ((S.extendVF a).extendVF x).base.real)
    (A1 : (S.extendVF (fun _ : Fin 1 => x 0)).Le (((S.extendVF a).extendVF x).extendVF u))
    (A2 : (S.extendVF (fun _ : Fin 1 => u 0 - x 0)).Le (((S.extendVF a).extendVF x).extendVF u))
    (A3 : (S.extendVF (fun _ : Fin 1 => a 0 - u 0)).Le (((S.extendVF a).extendVF x).extendVF u)) :
    ((baseChangeFn (S.le_extendVF a) f).value x •
      (baseChangeFn hle ((Fn.convIntegrand g h).fibre (fun _ : Fin 1 => a 0 - x 0))).pull
        (affVFPointMap ((S.extendVF a).extendVF x) false (fun _ : Fin 1 => x 0) hx)).value u =
      krcExt A1 (f.value (fun _ => x 0)) * (krcExt A2 (g.value (fun _ => u 0 - x 0)) *
        krcExt A3 (h.value (fun _ => a 0 - u 0))) := by
  let Tx := (S.extendVF a).extendVF x
  let τ := affVFPointMap Tx false (fun _ : Fin 1 => x 0) hx
  let F := (Fn.convIntegrand g h).fibre (fun _ : Fin 1 => a 0 - x 0)
  have e2 : τ.toFun u = (fun _ : Fin 1 => u 0 - x 0) := by
    funext i; rw [fin1_eq_zero i]; rfl
  have e3 : (fun _ : Fin 1 => (fun _ : Fin 1 => a 0 - x 0) 0 - τ.toFun u 0) = (fun _ : Fin 1 => a 0 - u 0) := by
    funext _
    show a 0 - x 0 - (u 0 - x 0) = a 0 - u 0
    ring
  have K : ((S.extendVF (fun _ : Fin 1 => a 0 - x 0)).extendVF (τ.toFun u)).Le (Tx.extendVF u) :=
    Le.trans' (extendVF_mono hle _) (τ.le u)
  have B2 : (S.extendVF (τ.toFun u)).Le (Tx.extendVF u) := by rw [e2]; exact A2
  have B3 : (S.extendVF (fun _ : Fin 1 => (fun _ : Fin 1 => a 0 - x 0) 0 - τ.toFun u 0)).Le (Tx.extendVF u) := by
    rw [e3]; exact A3
  calc ((baseChangeFn (S.le_extendVF a) f).value x • (baseChangeFn hle F).pull τ).value u
      = Tx.toPoint u ((baseChangeFn (S.le_extendVF a) f).value x) * ((baseChangeFn hle F).pull τ).value u :=
        Fn.value_smul _ _ _
    _ = krcExt (Tx.le_extendVF u) (krcExt (extendVF_mono (S.le_extendVF a) x) (f.value x)) *
          krcExt (τ.le u) (krcExt (extendVF_mono hle (τ.toFun u)) (F.value (τ.toFun u))) :=
        congrArg₂ (· * ·) (congrArg _ (value_baseChangeFn _ f x))
          ((Fn.value_pull _ _ u).trans (congrArg _ (value_baseChangeFn _ _ _)))
    _ = krcExt (Le.trans' (extendVF_mono (S.le_extendVF a) x) (Tx.le_extendVF u)) (f.value x) *
          krcExt K (F.value (τ.toFun u)) :=
        congrArg₂ (· * ·) (krcExt_comp _ _ _) (krcExt_comp _ _ _)
    _ = krcExt A1 (f.value (fun _ => x 0)) * (krcExt B2 (g.value (τ.toFun u)) *
          krcExt B3 (h.value (fun _ : Fin 1 => (fun _ : Fin 1 => a 0 - x 0) 0 - τ.toFun u 0))) :=
        congrArg₂ (· * ·) (krcExt_value_congr S f (fin1_fun_eq x) _ _) (conv_fibre_value' g h _ _ K B2 B3)
    _ = _ := congrArg₂ (· * ·) rfl
          (congrArg₂ (· * ·) (krcExt_value_congr S g e2 _ _) (krcExt_value_congr S h e3 _ _))

/-- **Integrating `y` first gives `f(x) (g * h)(a - x)`.** -/
theorem headIntegral_phiFn_swap (f g h : S.Fn 0) (a : Fin 1 → VFType (M := M)) :
    Fn.headIntegral ((phiFn f g h a).pull (permPointMap (S.extendVF a) (Equiv.swap 0 1))) =
      (Fn.convIntegrand f (Fn.conv g h)).fibre a := by
  refine Eq.trans ?_ (fibre_convIntegrand_eq f (Fn.conv g h) a).symm
  let T := S.extendVF a
  let ρ := reflCoord T (m := 0) 0 (a 0) (S.extendVF_contains a 0)
  apply Fn.ext
  intro x
  let Tx := T.extendVF x
  have hSTx : S.Le Tx := Le.trans' (S.le_extendVF a) (T.le_extendVF x)
  have haTx : (a 0).val ∈ Tx.base.real := (T.le_extendVF x).real (S.extendVF_contains a 0)
  have hxTx : (x 0).val ∈ Tx.base.real := T.extendVF_contains x 0
  have hle : (S.extendVF (fun _ : Fin 1 => a 0 - x 0)).Le Tx := pt_le hSTx _ (sub_mem_base _ haTx hxTx)
  have hx : ∀ i, ((fun _ : Fin 1 => x 0) i).val ∈ Tx.base.real := fun _ => hxTx
  have hfib : ((phiFn f g h a).pull (permPointMap T (Equiv.swap 0 1))).fibre x =
      (baseChangeFn (S.le_extendVF a) f).value x •
        (baseChangeFn hle ((Fn.convIntegrand g h).fibre (fun _ : Fin 1 => a 0 - x 0))).pull
          (affVFPointMap Tx false (fun _ : Fin 1 => x 0) hx) := by
    apply Fn.ext
    intro u
    have hSU : S.Le (Tx.extendVF u) := Le.trans' hSTx (Tx.le_extendVF u)
    have haU : (a 0).val ∈ (Tx.extendVF u).base.real := (Tx.le_extendVF u).real haTx
    have hxU : (x 0).val ∈ (Tx.extendVF u).base.real := (Tx.le_extendVF u).real hxTx
    have huU : (u 0).val ∈ (Tx.extendVF u).base.real := Tx.extendVF_contains u 0
    have A1 := pt_le hSU (x 0) hxU
    have A2 := pt_le hSU (u 0 - x 0) (sub_mem_base _ huU hxU)
    have A3 := pt_le hSU (a 0 - u 0) (sub_mem_base _ haU huU)
    exact (psi_fibre_value f g h a x u A1 A2 A3).trans
      ((mul_assoc _ _ _).trans (rhs_fibre_value f g h a x u hle hx A1 A2 A3).symm)
  have hρ : (S.extendVF (fun _ : Fin 1 => a 0 - x 0)).Le Tx :=
    Le.trans' (extendVF_mono (S.le_extendVF a) (ρ.toFun x)) (ρ.le x)
  calc (Fn.headIntegral ((phiFn f g h a).pull (permPointMap T (Equiv.swap 0 1)))).value x
      = (((phiFn f g h a).pull (permPointMap T (Equiv.swap 0 1))).fibre x).integral :=
        Fn.value_headIntegral _ x
    _ = ((baseChangeFn (S.le_extendVF a) f).value x •
          (baseChangeFn hle ((Fn.convIntegrand g h).fibre (fun _ : Fin 1 => a 0 - x 0))).pull
            (affVFPointMap Tx false (fun _ : Fin 1 => x 0) hx)).integral := congrArg _ hfib
    _ = (baseChangeFn (S.le_extendVF a) f).value x *
          ((baseChangeFn hle ((Fn.convIntegrand g h).fibre (fun _ : Fin 1 => a 0 - x 0))).pull
            (affVFPointMap Tx false (fun _ : Fin 1 => x 0) hx)).integral := Fn.integral_smul _ _
    _ = (baseChangeFn (S.le_extendVF a) f).value x *
          krcExt hle (((Fn.convIntegrand g h).fibre (fun _ : Fin 1 => a 0 - x 0)).integral) :=
        congrArg _ ((integral_pull_aff Tx false _ hx _).trans (integral_baseChangeFn _ _))
    _ = (baseChangeFn (S.le_extendVF a) f).value x *
          krcExt hle ((Fn.conv g h).value (fun _ : Fin 1 => a 0 - x 0)) :=
        congrArg _ (congrArg _ (Fn.value_conv g h _).symm)
    _ = (baseChangeFn (S.le_extendVF a) f).value x *
          krcExt (ρ.le x) (krcExt (extendVF_mono (S.le_extendVF a) (ρ.toFun x)) ((Fn.conv g h).value (ρ.toFun x))) :=
        congrArg _ ((krcExt_value_congr S (Fn.conv g h) rfl hle hρ).trans (krcExt_comp _ _ _).symm)
    _ = (baseChangeFn (S.le_extendVF a) f).value x *
          ((baseChangeFn (S.le_extendVF a) (Fn.conv g h)).pull ρ).value x :=
        congrArg _ ((congrArg _ (value_baseChangeFn _ _ _).symm).trans (Fn.value_pull _ _ x).symm)
    _ = _ := (Fn.value_mul _ _ x).symm

/-- **The convolution is associative.** -/
theorem conv_assoc (f g h : S.Fn 0) : Fn.conv (Fn.conv f g) h = Fn.conv f (Fn.conv g h) := by
  apply Fn.ext
  intro a
  calc (Fn.conv (Fn.conv f g) h).value a
      = ((Fn.convIntegrand (Fn.conv f g) h).fibre a).integral := Fn.value_conv _ _ a
    _ = (Fn.headIntegral (phiFn f g h a)).integral := congrArg _ (headIntegral_phiFn f g h a).symm
    _ = (phiFn f g h a).integral := Fn.integral_headIntegral _
    _ = ((phiFn f g h a).pull (permPointMap (S.extendVF a) (Equiv.swap 0 1))).integral :=
        (integral_pull_perm _ _ _).symm
    _ = (Fn.headIntegral ((phiFn f g h a).pull (permPointMap (S.extendVF a) (Equiv.swap 0 1)))).integral :=
        (Fn.integral_headIntegral _).symm
    _ = ((Fn.convIntegrand f (Fn.conv g h)).fibre a).integral := congrArg _ (headIntegral_phiFn_swap f g h a)
    _ = _ := (Fn.value_conv _ _ a).symm

theorem fibre_convIntegrand_smul_left (c : S.KRC) (f g : S.Fn 0) (a : Fin 1 → VFType (M := M)) :
    (Fn.convIntegrand (c • f) g).fibre a = S.toPoint a c • (Fn.convIntegrand f g).fibre a := by
  apply Fn.ext
  intro y
  have hSy : S.Le ((S.extendVF a).extendVF y) := Le.trans' (S.le_extendVF a) ((S.extendVF a).le_extendVF y)
  have hay : (a 0).val ∈ ((S.extendVF a).extendVF y).base.real :=
    ((S.extendVF a).le_extendVF y).real (S.extendVF_contains a 0)
  have hyy : (y 0).val ∈ ((S.extendVF a).extendVF y).base.real := (S.extendVF a).extendVF_contains y 0
  have Q1 : (S.extendVF y).Le ((S.extendVF a).extendVF y) :=
    le_extendVF_of_le hSy y ((S.extendVF a).extendVF_contains y)
  have Q2 : (S.extendVF (fun _ : Fin 1 => a 0 - y 0)).Le ((S.extendVF a).extendVF y) :=
    le_extendVF_of_le hSy _ (fun _ => sub_mem_base _ hay hyy)
  have ec : krcExt Q1 (S.toPoint y c) = (S.extendVF a).toPoint y (S.toPoint a c) :=
    (krcExt_comp _ _ _).trans (krcExt_comp _ _ _).symm
  calc ((Fn.convIntegrand (c • f) g).fibre a).value y
      = krcExt Q1 ((c • f).value y) * krcExt Q2 (g.value (fun _ : Fin 1 => a 0 - y 0)) :=
        conv_fibre_value _ _ a y Q1 Q2
    _ = krcExt Q1 (S.toPoint y c * f.value y) * krcExt Q2 (g.value (fun _ : Fin 1 => a 0 - y 0)) :=
        congrArg (· * _) (congrArg _ (Fn.value_smul _ _ _))
    _ = krcExt Q1 (S.toPoint y c) * krcExt Q1 (f.value y) * krcExt Q2 (g.value (fun _ : Fin 1 => a 0 - y 0)) :=
        congrArg (· * _) (map_mul _ _ _)
    _ = (S.extendVF a).toPoint y (S.toPoint a c) *
          (krcExt Q1 (f.value y) * krcExt Q2 (g.value (fun _ : Fin 1 => a 0 - y 0))) :=
        (mul_assoc _ _ _).trans (congrArg₂ (· * ·) ec rfl)
    _ = _ := (congrArg _ (conv_fibre_value f g a y Q1 Q2).symm).trans (Fn.value_smul _ _ _).symm

theorem conv_smul_left (c : S.KRC) (f g : S.Fn 0) : Fn.conv (c • f) g = c • Fn.conv f g := by
  apply Fn.ext
  intro a
  calc (Fn.conv (c • f) g).value a = ((Fn.convIntegrand (c • f) g).fibre a).integral := Fn.value_conv _ _ a
    _ = (S.toPoint a c • (Fn.convIntegrand f g).fibre a).integral :=
        congrArg _ (fibre_convIntegrand_smul_left c f g a)
    _ = S.toPoint a c * ((Fn.convIntegrand f g).fibre a).integral := Fn.integral_smul _ _
    _ = S.toPoint a c * (Fn.conv f g).value a := congrArg _ (Fn.value_conv f g a).symm
    _ = _ := (Fn.value_smul _ _ a).symm

theorem conv_smul_right (c : S.KRC) (f g : S.Fn 0) : Fn.conv f (c • g) = c • Fn.conv f g := by
  rw [conv_comm, conv_smul_left, conv_comm]

/-- **The normalized convolution is associative.** -/
theorem mulOmegaFn_assoc (f g h : S.Fn 0) :
    mulOmegaFn S (mulOmegaFn S f g) h = mulOmegaFn S f (mulOmegaFn S g h) := by
  simp only [mulOmegaFn]
  rw [conv_smul_left, conv_smul_right, conv_assoc]

end FourierSection3
