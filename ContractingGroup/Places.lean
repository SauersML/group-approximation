/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/Contracting/Places.lean` in the repository
SauersML/group-approximation (commit 223242b42).
-/
module

public import ContractingGroup.Average
public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contracting self-similar groups: the places see perpendicular parts of a vector

Let `Q` be a finite group and `A` a finite set of places. The group of all functions from `A` to `Q` acts on `H` by
isometries. For a place `u` let `part ρ u` be the average over the functions that are `1` at `u`, and let `level ρ` be
the average over the constant functions.

* `bessel`: the vectors `part ρ u v - avg ρ v`, for the different places `u`, are perpendicular to each other, and they
  are parts of the vector `v - level ρ v`. So the sum of the squares of their lengths is at most `‖v - level ρ v‖ ^ 2`.
* `exists_place`: if there are many places, then at one of them this vector is short, for two actions at once.
* `move_le`: at such a place `u`, the elements of the group that are `1` away from `u` move a vector near `v` very
  little.
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace ContractingGroup

section Functions

variable {A Q : Type*} [DecidableEq A] [Group Q]

/-- Replace the value at `u` by `1`. -/
def off (u : A) : (A → Q) →* (A → Q) where
  toFun k t := if t = u then 1 else k t
  map_one' := funext fun t => ite_self (c := t = u) 1
  map_mul' k l := funext fun t => by
    show (if t = u then 1 else k t * l t) = (if t = u then 1 else k t) * (if t = u then 1 else l t)
    by_cases h : t = u
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

theorem off_self (u : A) (k : A → Q) : off u k u = 1 := ite_eq_left rfl

theorem off_ne {u t : A} (h : t ≠ u) (k : A → Q) : off u k t = k t := ite_eq_right h

/-- The function with the value `c` at `u` and `1` elsewhere. -/
def single (u : A) (c : Q) : A → Q := Pi.mulSingle (M := fun _ : A => Q) u c

theorem single_self (u : A) (c : Q) : single u c u = c := Pi.mulSingle_eq_same (M := fun _ : A => Q) u c

theorem single_ne {u t : A} (h : t ≠ u) (c : Q) : single u c t = 1 := Pi.mulSingle_eq_of_ne (M := fun _ : A => Q) h c

theorem off_mul_single (u : A) (k : A → Q) : off u k * single u (k u) = k := funext fun t => by
  rw [Pi.mul_apply]
  by_cases h : t = u
  · rw [h, off_self, single_self, one_mul]
  · rw [off_ne h, single_ne h, mul_one]

theorem single_comm (u : A) (k : A → Q) (c : Q) : single u c * off u k = off u k * single u c := funext fun t => by
  rw [Pi.mul_apply, Pi.mul_apply]
  by_cases h : t = u
  · rw [h, off_self, mul_one, one_mul]
  · rw [single_ne h, mul_one, one_mul]

theorem off_single {u w : A} (h : u ≠ w) (c : Q) : off w (single u c) = single u c := funext fun t => by
  by_cases h1 : t = w
  · rw [h1, off_self, single_ne h.symm]
  · rw [off_ne h1]

/-- The constant functions. -/
def diag (A Q : Type*) [Group Q] : Q →* (A → Q) := Pi.constMonoidHom A Q

end Functions

section Actions

variable {A Q : Type*} [Fintype A] [DecidableEq A] [Group Q] [Fintype Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ρ : (A → Q) →* (H ≃ₗᵢ[ℝ] H))

/-- The average over all functions that are `1` at the place `u`. -/
noncomputable def part (u : A) : H →ₗ[ℝ] H := avg (ρ.comp (off u))

omit [Fintype A] [DecidableEq A] in
/-- The average over the constant functions. -/
noncomputable def level : H →ₗ[ℝ] H := avg (ρ.comp (diag A Q))

theorem isProj_part (u : A) : IsProj (part ρ u) := isProj_avg _

theorem act_part (u : A) (c : Q) (x : H) : ρ (single u c) (part ρ u x) = part ρ u (ρ (single u c) x) :=
  map_avg (ρ.comp (off u)) (ρ (single u c)) (fun k y => by
    show ρ (single u c) (ρ (off u k) y) = ρ (off u k) (ρ (single u c) y)
    rw [← act_mul, ← act_mul, single_comm]) x

/-- If changes at the place `u` do not matter, the average over the other places is the average over all places. -/
theorem part_eq (u : A) {x : H} (h : ∀ c, part ρ u (ρ (single u c) x) = part ρ u x) : part ρ u x = avg ρ x := by
  have h1 : ∀ k, ρ k (part ρ u x) = part ρ u x := fun k =>
    calc ρ k (part ρ u x) = ρ (off u k * single u (k u)) (part ρ u x) := by rw [off_mul_single]
      _ = ρ (off u k) (ρ (single u (k u)) (part ρ u x)) := act_mul ρ _ _ _
      _ = ρ (off u k) (part ρ u x) := by rw [act_part, h]
      _ = part ρ u x := act_avg (ρ.comp (off u)) k x
  exact (avg_of_fixed ρ h1).symm.trans (avg_avg_comp ρ (off u) x)

theorem part_part {u w : A} (huw : u ≠ w) (x : H) : part ρ u (part ρ w x) = avg ρ x := by
  have h : ∀ c, ρ (single u c) (part ρ w x) = part ρ w x := fun c => by
    have h1 : ρ (off w (single u c)) (part ρ w x) = part ρ w x := act_avg (ρ.comp (off w)) (single u c) x
    rwa [off_single huw] at h1
  have h1 : part ρ u (part ρ w x) = avg ρ (part ρ w x) := part_eq ρ u fun c => by rw [h c]
  exact h1.trans (avg_avg_comp ρ (off w) x)

theorem part_level (u : A) (x : H) : part ρ u (level ρ x) = avg ρ x := by
  have h : ∀ c, part ρ u (ρ (single u c) (level ρ x)) = part ρ u (level ρ x) := fun c => by
    have h1 : off u (fun _ => c) * single u c = (fun _ => c : A → Q) := off_mul_single u fun _ => c
    have h2 : ρ (fun _ => c) (level ρ x) = level ρ x := act_avg (ρ.comp (diag A Q)) c x
    calc part ρ u (ρ (single u c) (level ρ x))
        = part ρ u (ρ (off u fun _ => c) (ρ (single u c) (level ρ x))) :=
          (avg_act (ρ.comp (off u)) (fun _ => c) _).symm
      _ = part ρ u (level ρ x) := by rw [← act_mul, h1, h2]
  exact (part_eq ρ u h).trans (avg_avg_comp ρ (diag A Q) x)

/-- **The places see perpendicular parts.** -/
theorem bessel (v : H) : ∑ u, ‖part ρ u v - avg ρ v‖ ^ 2 ≤ ‖v - level ρ v‖ ^ 2 := by
  have hd : ∀ u, part ρ u v - avg ρ v = part ρ u (v - level ρ v) := fun u => by rw [map_sub, part_level]
  have hw : avg ρ (v - level ρ v) = 0 := by
    have h : avg ρ (level ρ v) = avg ρ v := avg_avg_comp ρ (diag A Q) v
    rw [map_sub, h, sub_self]
  have h0 : ∑ u, ‖part ρ u v - avg ρ v‖ ^ 2 = ∑ u, ‖part ρ u (v - level ρ v)‖ ^ 2 :=
    Finset.sum_congr rfl fun u _ => by rw [hd u]
  rw [h0]
  obtain ⟨d, hdv⟩ : ∃ d, d = v - level ρ v := ⟨_, rfl⟩
  rw [← hdv] at hw ⊢
  have h1 : ⟪∑ u, part ρ u d, d⟫_ℝ = ∑ u, ‖part ρ u d‖ ^ 2 := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun u _ => (isProj_part ρ u).inner_self d
  have h2 : ‖∑ u, part ρ u d‖ ^ 2 = ∑ u, ‖part ρ u d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inner_sum, Finset.sum_eq_single u]
    · exact real_inner_self_eq_norm_sq _
    · intro w _ hwu
      rw [(isProj_part ρ u).symm, part_part ρ hwu.symm, hw, inner_zero_right]
    · exact fun h => absurd (Finset.mem_univ u) h
  have h3 := sq_nonneg ‖(∑ u, part ρ u d) - d‖
  rw [norm_sub_sq_real, h1, h2] at h3
  linarith

/-- If there are at least 18432 places, then at one of them the two vectors are short. -/
theorem exists_place (ρ' : (A → Q) →* (H ≃ₗᵢ[ℝ] H)) (hA : (18432 : ℝ) ≤ Fintype.card A) {v : H} {ε : ℝ}
    (h : ‖v - level ρ v‖ ≤ 12 * ε) (h' : ‖v - level ρ' v‖ ≤ 12 * ε) :
    ∃ u, ‖part ρ u v - avg ρ v‖ ≤ ε / 8 ∧ ‖part ρ' u v - avg ρ' v‖ ≤ ε / 8 := by
  have hε : 0 ≤ ε := by linarith [norm_nonneg (v - level ρ v)]
  have h0 : (0 : ℝ) < Fintype.card A := lt_of_lt_of_le (by norm_num) hA
  haveI : Nonempty A := Fintype.card_pos_iff.1 (Nat.cast_pos.1 h0)
  by_contra hcon
  have h1 : ∀ u, (ε / 8) ^ 2 < ‖part ρ u v - avg ρ v‖ ^ 2 + ‖part ρ' u v - avg ρ' v‖ ^ 2 := by
    intro u
    by_contra h2
    refine hcon ⟨u, ?_, ?_⟩
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      linarith [sq_nonneg ‖part ρ' u v - avg ρ' v‖]
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      linarith [sq_nonneg ‖part ρ u v - avg ρ v‖]
  have h2 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := A)) fun u _ => h1 u
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at h2
  have h3 := (bessel ρ v).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have h4 := (bessel ρ' v).trans (pow_le_pow_left₀ (norm_nonneg _) h' 2)
  have h5 := mul_le_mul_of_nonneg_right hA (sq_nonneg (ε / 8))
  have h6 : (18432 : ℝ) * (ε / 8) ^ 2 = (12 * ε) ^ 2 + (12 * ε) ^ 2 := by ring
  linarith

/-- **A vector near `v` that is hardly moved at the place `u`.** -/
theorem move_le (u : A) (c : Q) {T : H →ₗ[ℝ] H} (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hle : ∀ x, ‖T x‖ ≤ ‖x‖)
    (hgap : ∀ x, ‖x - part ρ u x‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 - ‖T x‖ ^ 2))
    (hcomm : ∀ x, ρ (single u c) (T x) = T (ρ (single u c) x)) {v : H} {ε : ℝ}
    (h1 : ‖part ρ u v - avg ρ v‖ ≤ ε / 8) (h2 : ‖ρ (single u c) v - v‖ ≤ 52 * ε) {p : ℕ}
    (hp : (2 * 208 ^ 4 : ℝ) ≤ p) : ‖ρ (single u c) (T^[p] v) - T^[p] v‖ ≤ ε / 2 := by
  have hε : 0 ≤ ε := by linarith [norm_nonneg (ρ (single u c) v - v)]
  have hiter : ∀ n : ℕ, ρ (single u c) (T^[n] v) = T^[n] (ρ (single u c) v) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (⇑T) n v, hcomm, ih, Function.iterate_succ_apply' (⇑T) n (ρ (single u c) v)]
  -- the move of `v`, and its two parts
  obtain ⟨x, hx⟩ : ∃ x, x = ρ (single u c) v - v := ⟨_, rfl⟩
  have h3 : ρ (single u c) (T^[p] v) - T^[p] v = T^[p] (part ρ u x) + T^[p] (x - part ρ u x) := by
    have h4 : part ρ u x + (x - part ρ u x) = x := by abel
    rw [hiter p, ← iterate_map_sub T p, ← iterate_map_add T p, h4, hx]
  -- the first part
  have h4 : ‖part ρ u x‖ ≤ ε / 4 := by
    have h5 : part ρ u x = ρ (single u c) (part ρ u v - avg ρ v) - (part ρ u v - avg ρ v) := by
      rw [hx, map_sub, map_sub, act_part, act_avg]
      abel
    rw [h5]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith
  have h5 := (norm_iterate_le hle p (part ρ u x)).trans h4
  -- the second part
  have h6 : part ρ u (x - part ρ u x) = 0 := by rw [map_sub, (isProj_part ρ u).idem, sub_self]
  have h7 : ‖x - part ρ u x‖ ≤ 52 * ε := ((isProj_part ρ u).norm_sub_le x).trans (by rw [hx]; exact h2)
  have h8 := fade (isProj_part ρ u) hT hle hgap h6 p
  have h9 : ‖T^[p] (x - part ρ u x)‖ ≤ ε / 4 := by
    by_contra h10
    have h11 : (ε / 4) ^ 2 < ‖T^[p] (x - part ρ u x)‖ ^ 2 := pow_lt_pow_left₀ (not_le.1 h10) (by positivity) two_ne_zero
    have h12 : ((ε / 4) ^ 2) ^ 2 < (‖T^[p] (x - part ρ u x)‖ ^ 2) ^ 2 :=
      pow_lt_pow_left₀ h11 (sq_nonneg _) two_ne_zero
    have h13 : (‖x - part ρ u x‖ ^ 2) ^ 2 ≤ ((52 * ε) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h7 2) 2
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp
    have h14 := mul_lt_mul_of_pos_left h12 hp0
    have h15 := mul_le_mul_of_nonneg_right hp (sq_nonneg ((ε / 4) ^ 2))
    have h16 : (2 * 208 ^ 4 : ℝ) * ((ε / 4) ^ 2) ^ 2 = 2 * ((52 * ε) ^ 2) ^ 2 := by ring
    linarith
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  linarith

end Actions

end ContractingGroup
