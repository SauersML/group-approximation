/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CayleyGraphEigenvalueOneHalf.Element

/-!
# Lamps

Let `x y = 1` and `y x ≠ 1` in `F₂[H]`. The group is `Γ = (X → ℤ/3) ⋊ (H × {1, -1})`, where the
set `X` of places is the disjoint union of `H` and `{1, -1}`. For a place `l` with the lamp `z_l`
put `E l = 1 + z_l + z_l²` and `co l = 3 - E l`. Up to the factor 3 these are complementary
projections, and an element `q` of `H × {1, -1}` moves `E l` to `E (q l)`.

Let `c = 1 - y x`, let `h₀` be in the support of `c`, and `w = h₀⁻¹ c = 1 + ∑ T`. Put

* `eh = E 1 * ∏ t ∈ T, co t` with the lamps of `H`, so that `eh t eh = 0` for all `t` in `T`;
* `f₀ = E 1' * co (-1)'` and `f₁ = E (-1)' * co 1'` with the lamps of `{1, -1}`; the element
  `σ = (1, -1)` exchanges them;
* `P = 3 ^ (|T| + 1) f₀ + eh f₁`.

Modulo 2 the elements `u = x f₀ + eh w σ f₀` and `v = y f₀ + c eh f₀ σ` satisfy `u v = P` and
`f₀ v = v`, and `eh f₁ ≠ 0` makes the trace of `P` large enough for `exists_element`.
-/

@[expose] public section

set_option autoImplicit false

namespace CayleyGraphEigenvalueOneHalf

noncomputable section

/-! ## Maps of group rings -/

section Push

variable {R : Type*} [CommRing R] {M N : Type*} [Group M] [Group N]

/-- The map of group rings that belongs to a homomorphism of groups. -/
def push (R : Type*) [CommRing R] (f : M →* N) : MonoidAlgebra R M →ₐ[R] MonoidAlgebra R N :=
  MonoidAlgebra.lift R (MonoidAlgebra R N) M ((MonoidAlgebra.of R N).comp f)

lemma push_of (f : M →* N) (m : M) :
    push R f (MonoidAlgebra.of R M m) = MonoidAlgebra.of R N (f m) :=
  MonoidAlgebra.lift_of ((MonoidAlgebra.of R N).comp f) m

lemma push_injective {f : M →* N} (hf : Function.Injective f) :
    Function.Injective (push R f) := by
  have h : ∀ a, push R f a = MonoidAlgebra.mapDomain f a := fun a => by
    induction a using group_ring_induction with
    | of g => ?_
    | add x y hx hy => ?_
    | smul r x hx => ?_
    · rw [push_of, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    · rw [map_add, hx, hy, MonoidAlgebra.mapDomain_add]
    · rw [map_smul, hx, MonoidAlgebra.mapDomain_smul]
  intro a b hab
  rw [h, h] at hab
  exact MonoidAlgebra.mapDomain_injective hf hab

lemma adj_of (g : M) : adj (MonoidAlgebra.of R M g) = MonoidAlgebra.of R M g⁻¹ := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, adj_single]

lemma adj_push (f : M →* N) (a : MonoidAlgebra R M) : adj (push R f a) = push R f (adj a) := by
  induction a using group_ring_induction with
  | of g => ?_
  | add x y hx hy => ?_
  | smul r x hx => ?_
  · rw [push_of, adj_of, adj_of, push_of, map_inv f]
  · rw [map_add, map_add, hx, hy, map_add, map_add]
  · rw [map_smul, map_smul, hx, map_smul, map_smul]

lemma red_of (g : M) : red (MonoidAlgebra.of ℤ M g) = MonoidAlgebra.of (ZMod 2) M g :=
  ext_coeff fun h => by
    classical
    rw [red, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs
    · exact map_one _
    · exact map_zero _

end Push

/-! ## The places and the states of the lamps -/

/-- The places of the lamps: one for each element of `H`, and two more. -/
inductive Place (H : Type) : Type
  | base (h : H) : Place H
  | side (ε : ℤˣ) : Place H

open Place

variable {H : Type}

/-- The states of the lamps. -/
abbrev Lamps (H : Type) := Place H → Multiplicative (ZMod 3)

open scoped Classical in
/-- One lamp. -/
def lamp (l : Place H) : Lamps H := fun m => if m = l then Multiplicative.ofAdd 1 else 1

lemma lamp_same (l : Place H) : lamp l l = Multiplicative.ofAdd 1 := if_pos rfl

lemma lamp_ne {l m : Place H} (h : m ≠ l) : lamp l m = 1 := if_neg h

lemma lamp_cube (l : Place H) : lamp l ^ 3 = 1 := funext fun m => by
  rw [Pi.pow_apply, Pi.one_apply]
  by_cases h : m = l
  · rw [h, lamp_same]
    decide
  · rw [lamp_ne h, one_pow]

/-! ## The projections of the lamps -/

section Projections

variable (R : Type*) [CommRing R]

/-- Three times the projection to the constants of one lamp. -/
def E (l : Place H) : MonoidAlgebra R (Lamps H) :=
  1 + MonoidAlgebra.of R _ (lamp l) + MonoidAlgebra.of R _ (lamp l) ^ 2

/-- Three times the complementary projection. -/
def co (l : Place H) : MonoidAlgebra R (Lamps H) := 1 + 1 + 1 - E R l

lemma E_mul_self (l : Place H) : E R l * E R l = 3 * E R l := by
  have h : MonoidAlgebra.of R _ (lamp l) ^ 3 = 1 := by rw [← map_pow, lamp_cube, map_one]
  unfold E
  linear_combination (2 + MonoidAlgebra.of R _ (lamp l)) * h

lemma E_mul_co (l : Place H) : E R l * co R l = 0 := by
  unfold co
  linear_combination -E_mul_self R l

lemma co_mul_self (l : Place H) : co R l * co R l = 3 * co R l := by
  unfold co
  linear_combination E_mul_self R l

lemma adj_mul_of {a b : MonoidAlgebra R (Lamps H)} (ha : adj a = a) (hb : adj b = b) :
    adj (a * b) = a * b := by rw [adj_mul, ha, hb, mul_comm]

lemma adj_E (l : Place H) : adj (E R l) = E R l := by
  have h1 : (lamp l)⁻¹ = lamp l ^ 2 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', lamp_cube])
  have h2 : (lamp l ^ 2)⁻¹ = lamp l := by rw [← h1, inv_inv]
  unfold E
  rw [← map_pow, map_add, map_add, adj_one, adj_of, adj_of, h1, h2, add_right_comm]

lemma adj_co (l : Place H) : adj (co R l) = co R l := by
  unfold co
  rw [map_sub, map_add, map_add, adj_one, adj_E]

/-- The projection `f₀`. -/
def f₀ : MonoidAlgebra R (Lamps H) := E R (side 1) * co R (side (-1))

/-- The projection `f₁`. -/
def f₁ : MonoidAlgebra R (Lamps H) := E R (side (-1)) * co R (side 1)

lemma f₀_mul_self : f₀ R * f₀ R = 9 * (f₀ R : MonoidAlgebra R (Lamps H)) := by
  unfold f₀
  linear_combination co R (side (-1) : Place H) ^ 2 * E_mul_self R (side (1) : Place H) +
    3 * E R (side 1 : Place H) * co_mul_self R (side (-1) : Place H)

lemma f₁_mul_self : f₁ R * f₁ R = 9 * (f₁ R : MonoidAlgebra R (Lamps H)) := by
  unfold f₁
  linear_combination co R (side 1 : Place H) ^ 2 * E_mul_self R (side (-1) : Place H) +
    3 * E R (side (-1) : Place H) * co_mul_self R (side 1 : Place H)

lemma f₀_mul_f₁ : f₀ R * f₁ R = (0 : MonoidAlgebra R (Lamps H)) := by
  unfold f₀ f₁
  linear_combination co R (side (-1) : Place H) * E R (side (-1) : Place H) *
    E_mul_co R (side 1 : Place H)

lemma adj_f₀ : adj (f₀ R : MonoidAlgebra R (Lamps H)) = f₀ R :=
  adj_mul_of R (adj_E R _) (adj_co R _)

lemma adj_f₁ : adj (f₁ R : MonoidAlgebra R (Lamps H)) = f₁ R :=
  adj_mul_of R (adj_E R _) (adj_co R _)

end Projections

lemma three_eq_one : (3 : MonoidAlgebra (ZMod 2) (Lamps H)) = 1 := by
  have h : (3 : MonoidAlgebra (ZMod 2) (Lamps H)) = algebraMap (ZMod 2) _ 3 :=
    (map_ofNat (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (Lamps H))) 3).symm
  rw [h, show (3 : ZMod 2) = 1 from by decide, map_one]

lemma nine_eq_one : (9 : MonoidAlgebra (ZMod 2) (Lamps H)) = 1 := by
  have h : (9 : MonoidAlgebra (ZMod 2) (Lamps H)) = 3 * 3 := by norm_num
  rw [h, three_eq_one, one_mul]

/-! ## A character -/

/-- The character of `ℤ/3` with values in `ℤ/7` that sends the generator to `2`. -/
def omega : Multiplicative (ZMod 3) →* ZMod 7 where
  toFun c := 2 ^ (Multiplicative.toAdd c).val
  map_one' := by decide
  map_mul' := by decide

/-- The product of these characters over a finite set of places. -/
def chi (F : Finset (Place H)) : Lamps H →* ZMod 7 where
  toFun m := ∏ l ∈ F, omega (m l)
  map_one' := Finset.prod_eq_one fun l _ => map_one omega
  map_mul' m n := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => map_mul omega _ _

lemma chi_lamp_of_mem {F : Finset (Place H)} {l : Place H} (h : l ∈ F) : chi F (lamp l) = 2 := by
  change ∏ m ∈ F, omega (lamp l m) = 2
  rw [Finset.prod_eq_single_of_mem l h fun m _ hm => by rw [lamp_ne hm, map_one], lamp_same]
  decide

lemma chi_lamp_of_notMem {F : Finset (Place H)} {l : Place H} (h : l ∉ F) :
    chi F (lamp l) = 1 :=
  Finset.prod_eq_one fun m hm => by
    have h2 : m ≠ l := fun h3 => h (by rwa [← h3])
    rw [lamp_ne h2, map_one]

/-! ## The group -/

variable [Group H]

instance : MulAction (H × ℤˣ) (Place H) where
  smul q l := match l with
    | base h => base (q.1 * h)
    | side ε => side (q.2 * ε)
  one_smul l := by
    cases l with
    | base h => exact congrArg base (one_mul h)
    | side ε => exact congrArg side (one_mul ε)
  mul_smul p q l := by
    cases l with
    | base h => exact congrArg base (mul_assoc p.1 q.1 h)
    | side ε => exact congrArg side (mul_assoc p.2 q.2 ε)

lemma smul_base (q : H × ℤˣ) (h : H) : q • (base h : Place H) = base (q.1 * h) := rfl

lemma smul_side (q : H × ℤˣ) (ε : ℤˣ) : q • (side ε : Place H) = side (q.2 * ε) := rfl

/-- How the group moves the lamps. -/
def move : H × ℤˣ →* MulAut (Lamps H) := mulAutArrow

/-- The group. -/
abbrev LampGroup (H : Type) [Group H] := Lamps H ⋊[move] (H × ℤˣ)

lemma move_lamp (q : H × ℤˣ) (l : Place H) : move q (lamp l) = lamp (q • l) := funext fun m => by
  change lamp l (q⁻¹ • m) = lamp (q • l) m
  by_cases h : m = q • l
  · rw [h, inv_smul_smul, lamp_same, lamp_same]
  · rw [lamp_ne h, lamp_ne fun h2 => h (inv_smul_eq_iff.1 h2)]

section Lamp

variable (R : Type*) [CommRing R]

/-- Conjugation by `q`. -/
def turn (q : H × ℤˣ) : MonoidAlgebra R (Lamps H) →ₐ[R] MonoidAlgebra R (Lamps H) :=
  push R (MulEquiv.toMonoidHom (move q))

lemma turn_E (q : H × ℤˣ) (l : Place H) : turn R q (E R l) = E R (q • l) := by
  have h : turn R q (MonoidAlgebra.of R _ (lamp l)) = MonoidAlgebra.of R _ (lamp (q • l)) := by
    rw [turn, push_of, ← move_lamp]
    rfl
  unfold E
  rw [map_add, map_add, map_one, map_pow, h]

lemma turn_co (q : H × ℤˣ) (l : Place H) : turn R q (co R l) = co R (q • l) := by
  unfold co
  rw [map_sub, map_add, map_add, map_one, turn_E]

/-- The projection `eh` for a finite set `T`. -/
def eh (T : Finset H) : MonoidAlgebra R (Lamps H) := E R (base 1) * ∏ t ∈ T, co R (base t)

lemma eh_mul_self (T : Finset H) : eh R T * eh R T = 3 ^ (T.card + 1) * eh R T := by
  have h : (∏ t ∈ T, co R (base t)) * ∏ t ∈ T, co R (base t) =
      3 ^ T.card * ∏ t ∈ T, co R (base t) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun t _ => co_mul_self R (base t),
      Finset.prod_mul_distrib, Finset.prod_const]
  unfold eh
  linear_combination (∏ t ∈ T, co R (base t)) ^ 2 * E_mul_self R (base (1 : H)) +
    3 * E R (base (1 : H)) * h

lemma eh_mul_turn {T : Finset H} {q : H × ℤˣ} (hq : q.1 ∈ T) :
    eh R T * turn R q (eh R T) = 0 := by
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun t => co R (base t)) hq
  have h : turn R q (E R (base 1)) = E R (base q.1) := by rw [turn_E, smul_base, mul_one]
  unfold eh
  rw [map_mul, h, hr]
  linear_combination E R (base 1) * r * turn R q (co R (base q.1) * r) *
    E_mul_co R (base q.1)

lemma adj_eh (T : Finset H) : adj (eh R T) = eh R T :=
  adj_mul_of R (adj_E R _) (Finset.prod_induction _ (fun a => adj a = a)
    (fun _ _ => adj_mul_of R) (adj_one) fun t _ => adj_co R (base t))

/-! ## The same in the group ring of the whole group -/

/-- The group ring of the lamps inside. -/
def inL : MonoidAlgebra R (Lamps H) →ₐ[R] MonoidAlgebra R (LampGroup H) :=
  push R SemidirectProduct.inl

/-- The group ring of `H` inside. -/
def inH : MonoidAlgebra R H →ₐ[R] MonoidAlgebra R (LampGroup H) :=
  push R (SemidirectProduct.inr.comp (MonoidHom.inl H ℤˣ))

/-- An element of `H × {1, -1}` in the group ring. -/
def gen (q : H × ℤˣ) : MonoidAlgebra R (LampGroup H) :=
  MonoidAlgebra.of R _ (SemidirectProduct.inr q)

lemma inH_of (h : H) : inH R (MonoidAlgebra.of R H h) = gen R (h, 1) := push_of _ _

lemma gen_mul (p q : H × ℤˣ) : gen R p * gen R q = gen R (p * q) := by
  rw [gen, gen, gen, ← map_mul, ← map_mul]

lemma gen_one : gen R (1 : H × ℤˣ) = 1 := by rw [gen, map_one, map_one]

lemma gen_mul_inL (q : H × ℤˣ) (a : MonoidAlgebra R (Lamps H)) :
    gen R q * inL R a = inL R (turn R q a) * gen R q := by
  induction a using group_ring_induction with
  | of n => ?_
  | add x y hx hy => ?_
  | smul r x hx => ?_
  · have h : (SemidirectProduct.inl (move q n) : LampGroup H) * SemidirectProduct.inr q =
        SemidirectProduct.inr q * SemidirectProduct.inl n := by
      rw [SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]
    rw [turn, push_of, inL, push_of, push_of, gen, ← map_mul, ← map_mul]
    exact congrArg _ h.symm
  · rw [map_add, map_add, map_add, mul_add, add_mul, hx, hy]
  · rw [map_smul, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, hx]

lemma inH_mul_comm {b : MonoidAlgebra R (LampGroup H)}
    (hb : ∀ h : H, gen R (h, 1) * b = b * gen R (h, 1)) (a : MonoidAlgebra R H) :
    inH R a * b = b * inH R a := by
  induction a using group_ring_induction with
  | of h => ?_
  | add x y hx hy => ?_
  | smul r x hx => ?_
  · rw [inH_of, hb]
  · rw [map_add, add_mul, mul_add, hx, hy]
  · rw [map_smul, smul_mul_assoc, mul_smul_comm, hx]

lemma inH_eq_sum (w : MonoidAlgebra R H) :
    inH R w = ∑ h ∈ w.coeff.support, w.coeff h • gen R (h, 1) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single w]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h2 : MonoidAlgebra.single h (w.coeff h) = w.coeff h • MonoidAlgebra.of R H h := by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h2, map_smul, inH_of]

/-- The projection `eh` sees only the coefficient at the identity. -/
lemma eh_sandwich {T : Finset H} {w : MonoidAlgebra R H}
    (hT : ∀ h ∈ w.coeff.support, h ≠ 1 → h ∈ T) :
    inL R (eh R T) * inH R w * inL R (eh R T) = w.coeff 1 • inL R (eh R T * eh R T) := by
  have h1 : ∀ h : H, inL R (eh R T) * (w.coeff h • gen R (h, 1)) * inL R (eh R T) =
      w.coeff h • (inL R (eh R T * turn R (h, 1) (eh R T)) * gen R (h, 1)) := fun h => by
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, gen_mul_inL, ← mul_assoc, ← map_mul]
  have h2 : turn R (1 : H × ℤˣ) (eh R T) = eh R T := by
    unfold eh
    rw [map_mul, map_prod, turn_E, one_smul]
    exact congrArg _ (Finset.prod_congr rfl fun t _ => by rw [turn_co, one_smul])
  rw [inH_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single 1]
  · rw [h1, show ((1 : H), (1 : ℤˣ)) = 1 from rfl, h2, gen_one, mul_one]
  · intro h hh hne
    rw [h1, eh_mul_turn R (q := (h, 1)) (hT h hh hne), map_zero, zero_mul, smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_smul, mul_zero, zero_mul]

lemma gen_mul_f₀ (h : H) : gen R (h, 1) * inL R (f₀ R) = inL R (f₀ R) * gen R (h, 1) := by
  rw [gen_mul_inL]
  unfold f₀
  rw [map_mul, turn_E, turn_co, smul_side, smul_side, one_mul, one_mul]

lemma sigma_mul_f₀ : gen R ((1 : H), -1) * inL R (f₀ R) = inL R (f₁ R) * gen R (1, -1) := by
  rw [gen_mul_inL]
  unfold f₀ f₁
  rw [map_mul, turn_E, turn_co, smul_side, smul_side, mul_one, neg_mul_neg, one_mul]

lemma sigma_mul_eh (T : Finset H) :
    gen R ((1 : H), -1) * inL R (eh R T) = inL R (eh R T) * gen R (1, -1) := by
  rw [gen_mul_inL]
  unfold eh
  rw [map_mul, map_prod, turn_E, smul_base, one_mul]
  refine congrArg (fun a => inL R (E R (base 1) * a) * gen R (1, -1)) ?_
  exact Finset.prod_congr rfl fun t _ => by rw [turn_co, smul_base, one_mul]

lemma sigma_mul_sigma : gen R ((1 : H), -1) * gen R (1, -1) = 1 := by
  rw [gen_mul, Prod.mk_mul_mk, one_mul, neg_mul_neg, one_mul]
  exact gen_one R

lemma sigma_mul_inH (a : MonoidAlgebra R H) :
    gen R ((1 : H), -1) * inH R a = inH R a * gen R (1, -1) := by
  refine (inH_mul_comm R (fun h => ?_) a).symm
  rw [gen_mul, gen_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]

end Lamp

lemma eh_mul_f₁_ne_zero {T : Finset H} (hT : 1 ∉ T) : eh ℤ T * f₁ ℤ ≠ 0 := by
  classical
  let F : Finset (Place H) := T.image base ∪ {side 1}
  let Φ : MonoidAlgebra ℤ (Lamps H) →ₐ[ℤ] ZMod 7 := MonoidAlgebra.lift ℤ (ZMod 7) (Lamps H) (chi F)
  have hΦ : ∀ l, Φ (E ℤ l) = 1 + chi F (lamp l) + chi F (lamp l) ^ 2 := fun l => by
    have h : Φ (MonoidAlgebra.of ℤ _ (lamp l)) = chi F (lamp l) := MonoidAlgebra.lift_of _ _
    unfold E
    rw [map_add, map_add, map_one, map_pow, h]
  have hin : ∀ l ∈ F, Φ (E ℤ l) = 0 := fun l hl => by
    rw [hΦ, chi_lamp_of_mem hl]
    decide
  have hout : ∀ l, l ∉ F → Φ (E ℤ l) = 3 := fun l hl => by
    rw [hΦ, chi_lamp_of_notMem hl]
    decide
  have hco : ∀ l ∈ F, Φ (co ℤ l) = 3 := fun l hl => by
    unfold co
    rw [map_sub, map_add, map_add, map_one, hin l hl]
    decide
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have hb : (base 1 : Place H) ∉ F := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨t, ht, h2⟩ := Finset.mem_image.1 h
      cases h2
      exact hT ht
    · cases Finset.mem_singleton.1 h
  have hs : (side (-1) : Place H) ∉ F := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨t, _, h2⟩ := Finset.mem_image.1 h
      cases h2
    · have h2 : (-1 : ℤˣ) = 1 := by
        injection Finset.mem_singleton.1 h
      exact absurd h2 (by decide)
  intro h
  have h4 := congrArg Φ h
  unfold eh f₁ at h4
  rw [map_zero, map_mul, map_mul, map_mul, map_prod, hout _ hb, hout _ hs,
    hco _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)),
    Finset.prod_congr rfl fun t ht =>
      hco (base t) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)),
    Finset.prod_const] at h4
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ h3)) (mul_ne_zero h3 h3) h4

/-! ## Modulo two -/

section ModTwo

lemma red_inL_E (l : Place H) : red (inL ℤ (E ℤ l)) = inL (ZMod 2) (E (ZMod 2) l) := by
  have h1 : red (inL ℤ (MonoidAlgebra.of ℤ (Lamps H) (lamp l))) =
      MonoidAlgebra.of (ZMod 2) (LampGroup H) (SemidirectProduct.inl (lamp l)) := by
    rw [inL, push_of, red_of]
  have h2 : inL (ZMod 2) (MonoidAlgebra.of (ZMod 2) (Lamps H) (lamp l)) =
      MonoidAlgebra.of (ZMod 2) (LampGroup H) (SemidirectProduct.inl (lamp l)) := push_of _ _
  unfold E
  simp only [map_add, map_one, map_pow, h1, h2]

lemma red_inL_co (l : Place H) : red (inL ℤ (co ℤ l)) = inL (ZMod 2) (co (ZMod 2) l) := by
  unfold co
  rw [map_sub, map_add, map_add, map_one, map_sub, map_add, map_add, map_one, red_inL_E,
    map_sub, map_add, map_add, map_one]

lemma red_inL_f₀ : red (inL ℤ (f₀ ℤ : MonoidAlgebra ℤ (Lamps H))) = inL (ZMod 2) (f₀ (ZMod 2)) := by
  unfold f₀
  rw [map_mul, map_mul, map_mul, red_inL_E, red_inL_co]

lemma red_inL_f₁ : red (inL ℤ (f₁ ℤ : MonoidAlgebra ℤ (Lamps H))) = inL (ZMod 2) (f₁ (ZMod 2)) := by
  unfold f₁
  rw [map_mul, map_mul, map_mul, red_inL_E, red_inL_co]

lemma red_inL_eh (T : Finset H) : red (inL ℤ (eh ℤ T)) = inL (ZMod 2) (eh (ZMod 2) T) := by
  classical
  have h : red (inL ℤ (∏ t ∈ T, co ℤ (base t))) = inL (ZMod 2) (∏ t ∈ T, co (ZMod 2) (base t)) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, map_one, map_one, map_one]
    | insert t T ht ih =>
      rw [Finset.prod_insert ht, Finset.prod_insert ht, map_mul, map_mul, map_mul, red_inL_co, ih]
  unfold eh
  rw [map_mul, map_mul, map_mul, red_inL_E, h]

/-- The computation of `u v` and `f₀ v`, in any ring. -/
lemma pair_identities {B : Type*} [Ring B] {x y c w e f g s : B} (hxy : x * y = 1)
    (hxc : x * c = 0) (hwy : w * y = 0) (hwc : w * c = w) (hewe : e * w * e = e)
    (hfy : f * y = y * f) (hfc : f * c = c * f) (hfe : f * e = e * f)
    (hsy : s * y = y * s) (hsc : s * c = c * s) (hse : s * e = e * s) (hsf : s * f = g * s)
    (hss : s * s = 1) (hff : f * f = f) :
    (x * f + e * w * s * f) * (y * f + c * e * f * s) = f + e * g ∧
      f * (y * f + c * e * f * s) = y * f + c * e * f * s := by
  have t1 : x * f * (y * f) = f := by
    calc x * f * (y * f) = x * (f * y) * f := by noncomm_ring
      _ = x * y * (f * f) := by rw [hfy]; noncomm_ring
      _ = f := by rw [hxy, hff, one_mul]
  have t2 : x * f * (c * e * f * s) = 0 := by
    calc x * f * (c * e * f * s) = x * (f * c) * e * f * s := by noncomm_ring
      _ = x * c * (f * e * f * s) := by rw [hfc]; noncomm_ring
      _ = 0 := by rw [hxc, zero_mul]
  have t3 : e * w * s * f * (y * f) = 0 := by
    calc e * w * s * f * (y * f) = e * w * s * (f * y) * f := by noncomm_ring
      _ = e * w * (s * y) * (f * f) := by rw [hfy]; noncomm_ring
      _ = e * (w * y) * (s * (f * f)) := by rw [hsy]; noncomm_ring
      _ = 0 := by rw [hwy, mul_zero, zero_mul]
  have t4 : e * w * s * f * (c * e * f * s) = e * g := by
    calc e * w * s * f * (c * e * f * s) = e * w * s * (f * c) * e * f * s := by noncomm_ring
      _ = e * w * (s * c) * (f * e) * f * s := by rw [hfc]; noncomm_ring
      _ = e * (w * c) * (s * e) * (f * f) * s := by rw [hsc, hfe]; noncomm_ring
      _ = e * w * e * (s * f) * s := by rw [hwc, hse, hff]; noncomm_ring
      _ = e * w * e * g * (s * s) := by rw [hsf]; noncomm_ring
      _ = e * g := by rw [hewe, hss, mul_one]
  constructor
  · rw [add_mul, mul_add, mul_add, t1, t2, t3, t4, add_zero, zero_add]
  · calc f * (y * f + c * e * f * s) = f * y * f + f * c * e * f * s := by noncomm_ring
      _ = y * (f * f) + c * (f * e) * f * s := by rw [hfy, hfc]; noncomm_ring
      _ = y * (f * f) + c * e * (f * f) * s := by rw [hfe]; noncomm_ring
      _ = y * f + c * e * f * s := by rw [hff]

end ModTwo

/-! ## The element of the group ring -/

/-- **An integral element with the eigenvalue one half**, from a pair with `x y = 1 ≠ y x`. -/
theorem exists_half_of_pair (x y : MonoidAlgebra (ZMod 2) H) (hxy : x * y = 1) (hyx : y * x ≠ 1) :
    ∃ (N : MonoidAlgebra ℤ (LampGroup H)) (ξ : L2 (LampGroup H)), adj N = N ∧ ξ ≠ 0 ∧
      rep N ξ = (((1 / 2 : ℝ)) : ℂ) • ξ := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - y * x := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := fun h => hyx (by rw [hc, sub_eq_zero] at h; exact h.symm)
  have hxc : x * c = 0 := by rw [hc, mul_sub, mul_one, ← mul_assoc, hxy, one_mul, sub_self]
  have hcy : c * y = 0 := by rw [hc, sub_mul, one_mul, mul_assoc, hxy, mul_one, sub_self]
  have hcc : c * c = c := by
    have h : c * c = (1 - y * x) * c := by rw [← hc]
    rw [h, sub_mul, one_mul, mul_assoc, hxc, mul_zero, sub_zero]
  obtain ⟨h₀, hh₀⟩ : ∃ h, c.coeff h ≠ 0 := by
    by_contra h
    exact hc0 (ext_coeff fun g => not_not.1 fun hg => h ⟨g, hg⟩)
  have hone : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
  obtain ⟨w, hw⟩ : ∃ w, w = MonoidAlgebra.single h₀⁻¹ (1 : ZMod 2) * c := ⟨_, rfl⟩
  have hw1 : w.coeff 1 = 1 := by
    rw [hw, MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_inv, mul_one]
    exact hone _ hh₀
  have hwy : w * y = 0 := by rw [hw, mul_assoc, hcy, mul_zero]
  have hwc : w * c = w := by rw [hw, mul_assoc, hcc]
  let T : Finset H := w.coeff.support.erase 1
  have hT1 : 1 ∉ T := Finset.notMem_erase _ _
  have hT : ∀ h ∈ w.coeff.support, h ≠ 1 → h ∈ T := fun h hh hne => Finset.mem_erase.2 ⟨hne, hh⟩
  -- the integral elements
  let De : ℤ := 3 ^ (T.card + 1)
  have hDe : 0 < De := by positivity
  let P : MonoidAlgebra ℤ (Lamps H) := (De : MonoidAlgebra ℤ (Lamps H)) * f₀ ℤ + eh ℤ T * f₁ ℤ
  have hehz : eh ℤ T * eh ℤ T = (De : MonoidAlgebra ℤ (Lamps H)) * eh ℤ T := by
    rw [eh_mul_self]
    push_cast [De]
    rfl
  have hPP : P * P = (9 * De : ℤ) • P := by
    rw [zsmul_eq_mul]
    push_cast
    linear_combination (De : MonoidAlgebra ℤ (Lamps H)) ^ 2 * f₀_mul_self ℤ +
      2 * (De : MonoidAlgebra ℤ (Lamps H)) * eh ℤ T * f₀_mul_f₁ ℤ + f₁ ℤ ^ 2 * hehz +
      (De : MonoidAlgebra ℤ (Lamps H)) * eh ℤ T * f₁_mul_self ℤ
  have hadjp : adj (eh ℤ T * f₁ ℤ) = eh ℤ T * f₁ ℤ := adj_mul_of ℤ (adj_eh ℤ T) (adj_f₁ ℤ)
  have hPz : P = De • f₀ ℤ + eh ℤ T * f₁ ℤ := by
    change (De : MonoidAlgebra ℤ (Lamps H)) * f₀ ℤ + eh ℤ T * f₁ ℤ = _
    rw [zsmul_eq_mul]
  have hadjP : adj P = P := by rw [hPz, map_add, map_smul, adj_f₀, hadjp]
  -- the traces
  obtain ⟨p, hp⟩ : ∃ p, p = inL ℤ (eh ℤ T * f₁ ℤ) := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := fun h => eh_mul_f₁_ne_zero hT1
    (push_injective SemidirectProduct.inl_injective (by
      rw [map_zero]
      rw [hp] at h
      exact h))
  have hpp : adj p * p = (9 * De : ℤ) • p := by
    have h1 : (eh ℤ T * f₁ ℤ) * (eh ℤ T * f₁ ℤ) = (9 * De : ℤ) • (eh ℤ T * f₁ ℤ) := by
      rw [zsmul_eq_mul]
      push_cast
      linear_combination f₁ ℤ ^ 2 * hehz +
        (De : MonoidAlgebra ℤ (Lamps H)) * eh ℤ T * f₁_mul_self ℤ
    rw [hp, inL, adj_push, hadjp, ← map_mul, h1, map_smul]
  have hptr : 0 < tau p := by
    have h1 := tau_adj_mul_self_pos hp0
    rw [hpp, map_smul, smul_eq_mul] at h1
    by_contra hn
    have h2 := mul_nonpos_iff.2 (Or.inl ⟨(by linarith : (0 : ℤ) ≤ 9 * De), not_lt.1 hn⟩)
    linarith
  have htr : 0 < 9 * tau (inL ℤ P) -
      (9 * De) * tau (inL ℤ (f₀ ℤ) : MonoidAlgebra ℤ (LampGroup H)) := by
    have h1 : tau (inL ℤ P) = De * tau (inL ℤ (f₀ ℤ) : MonoidAlgebra ℤ (LampGroup H)) + tau p := by
      rw [hPz, map_add, map_smul, map_add, map_smul, smul_eq_mul, hp]
    rw [h1]
    linarith
  -- modulo 2
  have hehe : inL (ZMod 2) (eh (ZMod 2) T) * inH (ZMod 2) w * inL (ZMod 2) (eh (ZMod 2) T) =
      inL (ZMod 2) (eh (ZMod 2) T) := by
    rw [eh_sandwich (ZMod 2) hT, hw1, one_smul, eh_mul_self, three_eq_one, one_pow, one_mul]
  have hff : inL (ZMod 2) (f₀ (ZMod 2)) * inL (ZMod 2) (f₀ (ZMod 2)) =
      (inL (ZMod 2) (f₀ (ZMod 2)) : MonoidAlgebra (ZMod 2) (LampGroup H)) := by
    rw [← map_mul, f₀_mul_self, nine_eq_one, one_mul]
  have hLL : ∀ a b : MonoidAlgebra (ZMod 2) (Lamps H),
      inL (ZMod 2) a * inL (ZMod 2) b = inL (ZMod 2) b * inL (ZMod 2) a := fun a b => by
    rw [← map_mul, mul_comm, map_mul]
  obtain ⟨huv, hfv⟩ := pair_identities (x := inH (ZMod 2) x) (y := inH (ZMod 2) y)
    (c := inH (ZMod 2) c) (w := inH (ZMod 2) w) (e := inL (ZMod 2) (eh (ZMod 2) T))
    (f := inL (ZMod 2) (f₀ (ZMod 2))) (g := inL (ZMod 2) (f₁ (ZMod 2)))
    (s := gen (ZMod 2) (1, -1))
    (by rw [← map_mul, hxy, map_one]) (by rw [← map_mul, hxc, map_zero])
    (by rw [← map_mul, hwy, map_zero]) (by rw [← map_mul, hwc]) hehe
    (inH_mul_comm _ (gen_mul_f₀ _) y).symm (inH_mul_comm _ (gen_mul_f₀ _) c).symm (hLL _ _)
    (sigma_mul_inH _ y) (sigma_mul_inH _ c) (sigma_mul_eh _ T) (sigma_mul_f₀ _)
    (sigma_mul_sigma _) hff
  have hDodd : Odd De := Odd.pow (by decide)
  have hredP : red (inL ℤ P) = inL (ZMod 2) (f₀ (ZMod 2)) +
      inL (ZMod 2) (eh (ZMod 2) T) * inL (ZMod 2) (f₁ (ZMod 2)) := by
    rw [hPz, map_add, map_smul, map_add, red_zsmul hDodd, map_mul, map_mul, red_inL_f₀,
      red_inL_eh, red_inL_f₁]
  exact exists_element (inL ℤ P) (inL ℤ (f₀ ℤ)) (9 * De)
    (by rw [inL, adj_push, hadjP]) (by rw [inL, adj_push, adj_f₀])
    (by rw [← map_mul, hPP, map_smul])
    (by
      have h9 : (f₀ ℤ : MonoidAlgebra ℤ (Lamps H)) * f₀ ℤ = (9 : ℤ) • f₀ ℤ := by
        rw [f₀_mul_self, zsmul_eq_mul]
        norm_num
      rw [← map_mul, h9, map_smul])
    (by positivity) (Odd.mul (by decide) hDodd) htr _ _ (huv.trans hredP.symm)
    (by rw [red_inL_f₀]; exact hfv)

end

end CayleyGraphEigenvalueOneHalf
