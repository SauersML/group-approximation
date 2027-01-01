/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.BoxMean
public import FiniteRangeExclusion.Growth.Energy.BoxStatement

/-!
# The flat start: fair and independent steps

For the slopes `a = b = 0` the start of the box is a front with height `0` at the site `0` and fair,
independent steps.  So the mean over the start is the average over all choices of the steps
(`flat_mean_eq`).

* `flat_step_mean`: the mean of `h y - h z` is `0`.
* `flat_step_sq`: the mean of `(h y - h z) ^ 2` is `|y - z|`.
* `steps_spread`: the mean of `|h x - h 0|` is at most `√|x|`.
* `flat_add`, `flat_mul_left`, `flat_sum`, `flat_mono`, `flat_hasSum`: the mean is linear, keeps order,
  and may be exchanged with infinite sums.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth

open Corner

/-! ### Signs -/

section Signs

variable {n : ℕ}

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> rfl

theorem sgn_mul_self (b : Bool) : (sgn b : ℝ) * (sgn b : ℝ) = 1 := by
  have e : sgn b * sgn b = 1 := by cases b <;> rfl
  exact_mod_cast e

/-- Turn the step `i` round. -/
def turn (i : Fin n) (σ : Fin n → Bool) : Fin n → Bool :=
  Function.update σ i (!σ i)

theorem turn_self (i : Fin n) (σ : Fin n → Bool) : turn i σ i = !σ i :=
  Function.update_self _ _ _

theorem turn_of_ne {i j : Fin n} (h : j ≠ i) (σ : Fin n → Bool) : turn i σ j = σ j :=
  Function.update_of_ne h _ _

theorem turn_turn (i : Fin n) (σ : Fin n → Bool) : turn i (turn i σ) = σ := by
  funext j
  by_cases h : j = i
  · subst h
    rw [turn_self, turn_self, Bool.not_not]
  · rw [turn_of_ne h, turn_of_ne h]

/-- A sign is orthogonal to everything that does not depend on it. -/
theorem sum_sgn_mul (i : Fin n) (F : (Fin n → Bool) → ℝ) (hF : ∀ σ, F (turn i σ) = F σ) :
    ∑ σ : Fin n → Bool, (sgn (σ i) : ℝ) * F σ = 0 := by
  have h1 : ∑ σ : Fin n → Bool, (sgn (turn i σ i) : ℝ) * F (turn i σ) =
      ∑ σ : Fin n → Bool, (sgn (σ i) : ℝ) * F σ :=
    Equiv.sum_comp (Function.Involutive.toPerm (turn i) (turn_turn i))
      fun σ : Fin n → Bool ↦ (sgn (σ i) : ℝ) * F σ
  have h2 : ∑ σ : Fin n → Bool, (sgn (turn i σ i) : ℝ) * F (turn i σ) =
      ∑ σ : Fin n → Bool, -((sgn (σ i) : ℝ) * F σ) := by
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [turn_self, sgn_not, hF, Int.cast_neg, neg_mul]
  rw [sum_neg_distrib] at h2
  linarith

theorem sum_signs (c : Fin n → ℝ) :
    ∑ σ : Fin n → Bool, ∑ j, c j * (sgn (σ j) : ℝ) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun j _ ↦ ?_
  have h := sum_sgn_mul j (fun _ ↦ c j) fun _ ↦ rfl
  rw [← h]
  exact sum_congr rfl fun σ _ ↦ mul_comm _ _

theorem card_signs (n : ℕ) : (#(univ : Finset (Fin n → Bool)) : ℝ) = 2 ^ n := by
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]

theorem sum_signs_sq (c : Fin n → ℝ) :
    ∑ σ : Fin n → Bool, (∑ j, c j * (sgn (σ j) : ℝ)) ^ 2 = 2 ^ n * ∑ j, c j ^ 2 := by
  have h1 : ∀ i j : Fin n, ∑ σ : Fin n → Bool, c i * (sgn (σ i) : ℝ) * (c j * (sgn (σ j) : ℝ)) =
      if i = j then 2 ^ n * c i ^ 2 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [if_pos rfl]
      have e : ∀ σ ∈ (univ : Finset (Fin n → Bool)),
          c i * (sgn (σ i) : ℝ) * (c i * (sgn (σ i) : ℝ)) = c i ^ 2 := by
        intro σ _
        have e1 := sgn_mul_self (σ i)
        linear_combination c i ^ 2 * e1
      rw [sum_congr rfl e, sum_const, nsmul_eq_mul, card_signs]
    · rw [if_neg h]
      have e := sum_sgn_mul i (fun σ ↦ c i * (c j * (sgn (σ j) : ℝ))) fun σ ↦ by
        rw [turn_of_ne (Ne.symm h)]
      rw [← e]
      exact sum_congr rfl fun σ _ ↦ by ring
  calc ∑ σ : Fin n → Bool, (∑ j, c j * (sgn (σ j) : ℝ)) ^ 2
      = ∑ σ : Fin n → Bool, ∑ i, ∑ j, c i * (sgn (σ i) : ℝ) * (c j * (sgn (σ j) : ℝ)) :=
        sum_congr rfl fun σ _ ↦ by rw [sq, sum_mul_sum]
    _ = ∑ i, ∑ j, ∑ σ : Fin n → Bool, c i * (sgn (σ i) : ℝ) * (c j * (sgn (σ j) : ℝ)) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_comm
    _ = ∑ i, 2 ^ n * c i ^ 2 := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_congr rfl fun j _ ↦ h1 i j, sum_ite_eq, if_pos (mem_univ i)]
    _ = 2 ^ n * ∑ j, c j ^ 2 := (mul_sum _ _ _).symm

/-- The steps before the site `a`, minus those before the site `b`. -/
noncomputable def between (a b : ℕ) (j : Fin n) : ℝ :=
  (if (j : ℕ) < a then 1 else 0) - if (j : ℕ) < b then 1 else 0

theorem sum_before {a : ℕ} (ha : a ≤ n) : ∑ j : Fin n, (if (j : ℕ) < a then (1 : ℝ) else 0) = a := by
  have e : {i ∈ range n | i < a} = range a := by
    ext i
    rw [mem_filter, mem_range, mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < a then (1 : ℝ) else 0) n, sum_boole, e, card_range]

theorem sum_between_sq {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ∑ j : Fin n, between a b j ^ 2 = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · have e : ∀ j : Fin n, between a b j ^ 2 =
        (if (j : ℕ) < b then (1 : ℝ) else 0) - if (j : ℕ) < a then 1 else 0 := by
      intro j
      unfold between
      by_cases h1 : (j : ℕ) < a
      · rw [if_pos h1, if_pos (h1.trans_le h)]
        norm_num
      · rw [if_neg h1]
        split_ifs <;> norm_num
    rw [sum_congr rfl fun j _ ↦ e j, sum_sub_distrib, sum_before ha, sum_before hb,
      abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 h : (a : ℝ) ≤ b)), neg_sub]
  · have e : ∀ j : Fin n, between a b j ^ 2 =
        (if (j : ℕ) < a then (1 : ℝ) else 0) - if (j : ℕ) < b then 1 else 0 := by
      intro j
      unfold between
      by_cases h1 : (j : ℕ) < b
      · rw [if_pos h1, if_pos (h1.trans_le h)]
        norm_num
      · rw [if_neg h1]
        split_ifs <;> norm_num
    rw [sum_congr rfl fun j _ ↦ e j, sum_sub_distrib, sum_before ha, sum_before hb,
      abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h : (b : ℝ) ≤ a))]

end Signs

/-! ### The mean over the flat start -/

section Flat

variable {L : ℕ} {f g : Front → ℝ}

/-- The flat start is uniform over all choices of the steps. -/
theorem flat_mean_eq (L : ℕ) (f : Front → ℝ) : cornerMean (L + 1) 0 0 f =
    (∑ σ : Fin (2 * L + 1 + 1) → Bool, f (cornerFront L σ)) / 2 ^ (2 * L + 1 + 1) := by
  have h : ∀ (σ : Fin (2 * L + 1 + 1) → Bool) (j : Fin (2 * L + 1 + 1)),
      stepUp (Corner.slope 0 0 (site L 0) j * sgn (σ j)) = 1 / 2 := by
    intro σ j
    have e : Corner.slope 0 0 (site L 0) j = 0 := by
      unfold Corner.slope
      split_ifs <;> rfl
    rw [e, zero_mul, stepUp, Real.exp_zero, Real.cosh_zero, mul_one]
  rw [corner_mean_eq, sum_div]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [prod_congr rfl fun j _ ↦ h σ j, prod_const, card_univ, Fintype.card_fin, div_pow, one_pow,
    div_mul_eq_mul_div, one_mul]

theorem flat_congr (h : ∀ x : Front, x 0 = 0 → f x = g x) :
    cornerMean (L + 1) 0 0 f = cornerMean (L + 1) 0 0 g := by
  rw [flat_mean_eq, flat_mean_eq, sum_congr rfl fun σ _ ↦ h _ (cornerFront_zero L σ)]

theorem flat_mono (h : ∀ x : Front, x 0 = 0 → f x ≤ g x) :
    cornerMean (L + 1) 0 0 f ≤ cornerMean (L + 1) 0 0 g := by
  rw [flat_mean_eq, flat_mean_eq]
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ ↦ h _ (cornerFront_zero L σ)) (by positivity)

theorem flat_const (L : ℕ) (c : ℝ) : cornerMean (L + 1) 0 0 (fun _ ↦ c) = c := by
  have h : (2 : ℝ) ^ (2 * L + 1 + 1) ≠ 0 := by positivity
  rw [flat_mean_eq, sum_const, nsmul_eq_mul, card_signs, mul_div_cancel_left₀ c h]

theorem flat_add (L : ℕ) (f g : Front → ℝ) : cornerMean (L + 1) 0 0 (fun x ↦ f x + g x) =
    cornerMean (L + 1) 0 0 f + cornerMean (L + 1) 0 0 g := by
  rw [flat_mean_eq, flat_mean_eq, flat_mean_eq, sum_add_distrib, add_div]

theorem flat_mul_left (L : ℕ) (c : ℝ) (f : Front → ℝ) : cornerMean (L + 1) 0 0 (fun x ↦ c * f x) =
    c * cornerMean (L + 1) 0 0 f := by
  rw [flat_mean_eq, flat_mean_eq, ← mul_sum, mul_div_assoc]

theorem flat_sum {ι : Type*} (L : ℕ) (s : Finset ι) (f : ι → Front → ℝ) :
    cornerMean (L + 1) 0 0 (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, cornerMean (L + 1) 0 0 (f i) := by
  rw [flat_mean_eq, sum_comm, sum_div]
  exact sum_congr rfl fun i _ ↦ (flat_mean_eq L (f i)).symm

theorem flat_hasSum {ι : Type*} {f : ι → Front → ℝ} {g : Front → ℝ}
    (h : ∀ x : Front, x 0 = 0 → HasSum (fun i ↦ f i x) (g x)) :
    HasSum (fun i ↦ cornerMean (L + 1) 0 0 (f i)) (cornerMean (L + 1) 0 0 g) := by
  have h1 : HasSum (fun i ↦ (∑ σ : Fin (2 * L + 1 + 1) → Bool, f i (cornerFront L σ)) /
      2 ^ (2 * L + 1 + 1))
      ((∑ σ : Fin (2 * L + 1 + 1) → Bool, g (cornerFront L σ)) / 2 ^ (2 * L + 1 + 1)) :=
    (hasSum_sum fun σ _ ↦ h _ (cornerFront_zero L σ)).div_const _
  rw [← flat_mean_eq L g] at h1
  have e : (fun i ↦ cornerMean (L + 1) 0 0 (f i)) = fun i ↦
      (∑ σ : Fin (2 * L + 1 + 1) → Bool, f i (cornerFront L σ)) / 2 ^ (2 * L + 1 + 1) :=
    funext fun i ↦ flat_mean_eq L (f i)
  rw [e]
  exact h1

/-! ### Two moments -/

variable {y z : ℤ}

theorem site_cast (h1 : -((L : ℤ) + 1) ≤ y) (h2 : y ≤ (L : ℤ) + 1) :
    ((site L y : ℕ) : ℝ) = (y : ℝ) + ((L : ℝ) + 1) := by
  have h3 : ((site L y : ℕ) : ℤ) = y + ((L : ℤ) + 1) := by rw [site_val, clamp_inside h1 h2]
  exact_mod_cast h3

theorem cornerFront_sub (hy : |y| ≤ (L : ℤ) + 1) (hz : |z| ≤ (L : ℤ) + 1)
    (σ : Fin (2 * L + 1 + 1) → Bool) :
    ((cornerFront L σ y : ℤ) : ℝ) - ((cornerFront L σ z : ℤ) : ℝ) =
      ∑ j, between (site L y) (site L z) j * (sgn (σ j) : ℝ) := by
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have e : cornerFront L σ y - cornerFront L σ z = walk σ (site L y) - walk σ (site L z) := by
    rw [cornerFront_apply L σ y1 y2, cornerFront_apply L σ z1 z2]
    ring
  rw [← Int.cast_sub, e, walk, walk, ← sum_sub_distrib, Int.cast_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold between
  split_ifs <;> push_cast <;> ring

theorem flat_step_mean (hy : |y| ≤ (L : ℤ) + 1) (hz : |z| ≤ (L : ℤ) + 1) :
    cornerMean (L + 1) 0 0 (fun h ↦ (h y : ℝ) - h z) = 0 := by
  rw [flat_mean_eq, sum_congr rfl fun σ _ ↦ cornerFront_sub hy hz σ, sum_signs, zero_div]

theorem flat_step_sq (hy : |y| ≤ (L : ℤ) + 1) (hz : |z| ≤ (L : ℤ) + 1) :
    cornerMean (L + 1) 0 0 (fun h ↦ ((h y : ℝ) - h z) ^ 2) = |(y : ℝ) - z| := by
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have h0 : (2 : ℝ) ^ (2 * L + 1 + 1) ≠ 0 := by positivity
  have h1 : ∀ σ ∈ (univ : Finset (Fin (2 * L + 1 + 1) → Bool)),
      (((cornerFront L σ y : ℤ) : ℝ) - ((cornerFront L σ z : ℤ) : ℝ)) ^ 2 =
        (∑ j, between (site L y) (site L z) j * (sgn (σ j) : ℝ)) ^ 2 := fun σ _ ↦ by
    rw [cornerFront_sub hy hz σ]
  rw [flat_mean_eq, sum_congr rfl h1, sum_signs_sq, mul_div_cancel_left₀ _ h0,
    sum_between_sq (Nat.le_of_lt_succ (site L y).isLt) (Nat.le_of_lt_succ (site L z).isLt),
    site_cast y1 y2, site_cast z1 z2, add_sub_add_right_eq_sub]

theorem flat_height_mean (hy : |y| ≤ (L : ℤ) + 1) :
    cornerMean (L + 1) 0 0 (fun h ↦ (h y : ℝ)) = 0 := by
  have h1 := flat_step_mean (z := 0) hy (by rw [abs_zero]; omega)
  refine Eq.trans (flat_congr fun h h0 ↦ ?_) h1
  rw [h0, Int.cast_zero, sub_zero]

/-- **The spread of the steps.** -/
theorem steps_spread : StepsSpread := by
  intro N x hN hx
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  push_cast at hx
  have h0 : |(0 : ℤ)| ≤ (L : ℤ) + 1 := by
    rw [abs_zero]
    omega
  have hm := flat_step_sq hx h0
  rw [Int.cast_zero, sub_zero] at hm
  rcases (abs_nonneg (x : ℝ)).eq_or_lt with h1 | h1
  · have hx0 : x = 0 := by exact_mod_cast abs_eq_zero.1 h1.symm
    subst hx0
    refine le_trans (le_of_eq ?_) (Real.sqrt_nonneg _)
    refine Eq.trans (flat_congr fun h _ ↦ ?_) (flat_const L 0)
    rw [sub_self, abs_zero]
  · obtain ⟨r, hr⟩ : ∃ r, r = √|(x : ℝ)| := ⟨_, rfl⟩
    have hr0 : 0 < r := by
      rw [hr]
      exact Real.sqrt_pos.2 h1
    have hr2 : r ^ 2 = |(x : ℝ)| := by
      rw [hr]
      exact Real.sq_sqrt h1.le
    have h5 : 1 / (2 * r) * r ^ 2 = r / 2 := by
      rw [one_div_mul_eq_div, div_eq_div_iff (by positivity) two_ne_zero]
      ring
    rw [← hr]
    calc cornerMean (L + 1) 0 0 (fun h ↦ |(h x : ℝ) - h 0|)
        ≤ cornerMean (L + 1) 0 0 (fun h ↦ 1 / (2 * r) * ((h x : ℝ) - h 0) ^ 2 + r / 2) := by
          refine flat_mono fun h _ ↦ ?_
          have h2 := sq_nonneg (|(h x : ℝ) - h 0| - r)
          rw [sub_sq, sq_abs] at h2
          rw [one_div_mul_eq_div, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
          nlinarith
      _ = 1 / (2 * r) * |(x : ℝ)| + r / 2 := by
          rw [flat_add L (fun h ↦ 1 / (2 * r) * ((h x : ℝ) - h 0) ^ 2) fun _ ↦ r / 2,
            flat_mul_left, hm, flat_const]
      _ = r := by
          rw [← hr2, h5]
          exact add_halves r

end Flat

end FiniteRangeExclusion.Growth
