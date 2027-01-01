/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import FiniteRangeExclusion.Growth.Rings.Order
public import FiniteRangeExclusion.Growth.Variance.Mix

/-!
# From one-sided to two-sided growth, for finitely many shapes with flips

A surface has finitely many shapes `s : S`, all equally likely in equilibrium, and a height `v` at the
origin.  At each place `y` the shape has a sign: `1` for a minimum, `-1` for a maximum, `0` otherwise.
A flip exchanges minima and maxima.  Minima rise at rate `p * coef y`, maxima fall at rate
`q * coef y`, and if `y` is the origin the height changes with them.  In every shape there are as many
minima as maxima, counted with the weights `coef` (`balance`), so the uniform measure on the shapes
does not change in time.

`total_sq_le`: for `c ≥ 0` the mean of `(v - k) ^ 2` at time `T` for the rates `1 + c` and `c` is at
most `1 + 2 * c` times the mean for the rates `1` and `0`.

Proof.  Let `a t s` be the mean height at time `t` from the shape `s` for the rates `1`, `0`, and `b t`
the same for the rates `c`, `1 + c`, whose heights are those for `1 + c`, `c` upside down.  Let
`energy f g` be the sum of the products of the differences that `f` and `g` have across the flips.
The sum of the variances of the height grows at rate `(p + q) / 2 * energy`
(`hasDerivAt_noise`).  The derivative of `∑ (b (T - t) - a t + k) ^ 2` is a combination of the energies
of `a`, of `b` and of the two together, and all terms with a sign cancel (`sum_mul_drift`).  So a
suitable sum of these three functions increases in time, and its two end values are the claim.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

open Rings

/-- Shapes with flips. -/
structure Flips (S Y : Type*) [Fintype S] [Fintype Y] where
  /-- the flip at the place `y` -/
  flip : Y → S → S
  /-- `1` for a minimum, `-1` for a maximum, `0` otherwise -/
  sgn : Y → S → ℤ
  /-- the change of the height at the origin if a minimum at `y` rises -/
  lift : Y → ℤ
  /-- the weight of the place -/
  coef : Y → ℝ
  /-- the shape upside down -/
  opp : S → S
  flip_flip : ∀ y s, flip y (flip y s) = s
  sgn_flip : ∀ y s, sgn y (flip y s) = -sgn y s
  sgn_cases : ∀ y s, sgn y s = 0 ∨ sgn y s = 1 ∨ sgn y s = -1
  flip_of_zero : ∀ y s, sgn y s = 0 → flip y s = s
  lift_le : ∀ y, -2 ≤ lift y ∧ lift y ≤ 2
  coef_nonneg : ∀ y, 0 ≤ coef y
  balance : ∀ s, ∑ y, coef y * (sgn y s : ℝ) = 0
  opp_opp : ∀ s, opp (opp s) = s
  sgn_opp : ∀ y s, sgn y (opp s) = -sgn y s
  flip_opp : ∀ y s, flip y (opp s) = opp (flip y s)

namespace Flips

variable {S Y : Type*} [Fintype S] [Fintype Y] (F : Flips S Y)

/-- The direction of a clock: `1` for `true`, `-1` for `false`. -/
def dir (b : Bool) : ℤ :=
  cond b 1 (-1)

/-- The state after the clock `(y, b)` has rung. -/
def step (i : Y × Bool) (x : S × ℤ) : S × ℤ :=
  if F.sgn i.1 x.1 = dir i.2 then (F.flip i.1 x.1, x.2 + dir i.2 * F.lift i.1) else x

/-- Minima rise at rate `p`, maxima fall at rate `q`. -/
def rule (p q : ℝ) : Rings (S × ℤ) (Y × Bool) where
  rate i := cond i.2 p q * F.coef i.1
  move := F.step

theorem rule_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : (F.rule p q).Nonneg := by
  rintro ⟨y, b⟩
  cases b
  · exact mul_nonneg hq (F.coef_nonneg y)
  · exact mul_nonneg hp (F.coef_nonneg y)

theorem gen_rule (p q : ℝ) (g : S × ℤ → ℝ) (s : S) (v : ℤ) : (F.rule p q).gen g (s, v) =
    ∑ y, F.coef y * ((p + q) / 2 + (p - q) / 2 * (F.sgn y s : ℝ)) *
      (g (F.flip y s, v + F.sgn y s * F.lift y) - g (s, v)) := by
  have e : (F.rule p q).gen g (s, v) =
      ∑ i : Y × Bool, (F.rule p q).rate i * (g ((F.rule p q).move i (s, v)) - g (s, v)) := rfl
  rw [e, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool]
  change p * F.coef y *
        (g (if F.sgn y s = 1 then (F.flip y s, v + 1 * F.lift y) else (s, v)) - g (s, v)) +
      q * F.coef y *
        (g (if F.sgn y s = -1 then (F.flip y s, v + -1 * F.lift y) else (s, v)) - g (s, v)) = _
  rcases F.sgn_cases y s with h | h | h
  · have h1 : ¬ F.sgn y s = 1 := by omega
    have h2 : ¬ F.sgn y s = -1 := by omega
    rw [if_neg h1, if_neg h2, F.flip_of_zero y s h, h, zero_mul, add_zero, sub_self, mul_zero,
      mul_zero, mul_zero, add_zero]
  · have h2 : ¬ F.sgn y s = -1 := by omega
    rw [if_pos h, if_neg h2, h, Int.cast_one]
    ring
  · have h1 : ¬ F.sgn y s = 1 := by omega
    rw [if_neg h1, if_pos h, h, Int.cast_neg, Int.cast_one]
    ring

/-! ### Sums over all shapes -/

theorem sum_flip (y : Y) (g : S → ℝ) : ∑ s, g (F.flip y s) = ∑ s, g s :=
  Equiv.sum_comp (Function.Involutive.toPerm (F.flip y) (F.flip_flip y)) g

theorem sum_opp (g : S → ℝ) : ∑ s, g (F.opp s) = ∑ s, g s :=
  Equiv.sum_comp (Function.Involutive.toPerm F.opp F.opp_opp) g

/-- If `g y` changes its sign under the flip at `y`, up to a multiple of `sgn`, then its sum is zero. -/
theorem sum_eq_zero_of_odd (g : Y → S → ℝ) (w : S → ℝ)
    (h : ∀ y s, g y (F.flip y s) + (F.sgn y s : ℝ) * w (F.flip y s) =
      -(g y s - (F.sgn y s : ℝ) * w s)) :
    ∑ y, F.coef y * ∑ s, g y s = 0 := by
  have h1 : ∀ y, ∑ s, g y s = ∑ s, (F.sgn y s : ℝ) * w s := by
    intro y
    have h2 : ∑ s, (g y (F.flip y s) - (F.sgn y (F.flip y s) : ℝ) * w (F.flip y s)) =
        ∑ s, (g y s - (F.sgn y s : ℝ) * w s) :=
      F.sum_flip y fun s ↦ g y s - (F.sgn y s : ℝ) * w s
    have h3 : ∑ s, (g y (F.flip y s) - (F.sgn y (F.flip y s) : ℝ) * w (F.flip y s)) =
        ∑ s, -(g y s - (F.sgn y s : ℝ) * w s) := by
      refine sum_congr rfl fun s _ ↦ ?_
      rw [← h y s, F.sgn_flip, Int.cast_neg]
      ring
    rw [sum_neg_distrib] at h3
    have h4 : ∑ s, (g y s - (F.sgn y s : ℝ) * w s) = 0 := by linarith
    rw [sum_sub_distrib] at h4
    linarith
  calc ∑ y, F.coef y * ∑ s, g y s = ∑ y, ∑ s, w s * (F.coef y * (F.sgn y s : ℝ)) := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [h1, mul_sum]
        exact sum_congr rfl fun s _ ↦ by ring
    _ = ∑ s, w s * ∑ y, F.coef y * (F.sgn y s : ℝ) := by
        rw [sum_comm]
        exact sum_congr rfl fun s _ ↦ (mul_sum _ _ _).symm
    _ = 0 := sum_eq_zero fun s _ ↦ by rw [F.balance, mul_zero]

/-! ### Differences, drift and energy of the function `v + f s` -/

/-- The change of `v + f s` under the flip at `y`. -/
def diff (f : S → ℝ) (y : Y) (s : S) : ℝ :=
  (F.sgn y s : ℝ) * (F.lift y : ℝ) + f (F.flip y s) - f s

theorem diff_flip (f : S → ℝ) (y : Y) (s : S) : F.diff f y (F.flip y s) = -F.diff f y s := by
  unfold diff
  rw [F.flip_flip, F.sgn_flip, Int.cast_neg]
  ring

/-- The generator on `v + f s`, for the rates `p = m + d` and `q = m - d`. -/
def drift (m d : ℝ) (f : S → ℝ) (s : S) : ℝ :=
  ∑ y, F.coef y * (m + d * (F.sgn y s : ℝ)) * F.diff f y s

/-- The energy of two functions. -/
def energy (f g : S → ℝ) : ℝ :=
  ∑ y, F.coef y * ∑ s, F.diff f y s * F.diff g y s

theorem sum_mul_drift_eq (w : S → ℝ) (m d : ℝ) (f : S → ℝ) : ∑ s, w s * F.drift m d f s =
    ∑ y, F.coef y * ∑ s, w s * ((m + d * (F.sgn y s : ℝ)) * F.diff f y s) := by
  calc ∑ s, w s * F.drift m d f s
      = ∑ s, ∑ y, w s * (F.coef y * (m + d * (F.sgn y s : ℝ)) * F.diff f y s) :=
        sum_congr rfl fun s _ ↦ mul_sum _ _ _
    _ = ∑ y, ∑ s, w s * (F.coef y * (m + d * (F.sgn y s : ℝ)) * F.diff f y s) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun s _ ↦ by ring

/-- **The terms with a sign cancel.** -/
theorem sum_mul_drift (f g : S → ℝ) (k m m' d : ℝ) :
    ∑ s, (f s - g s + k) * (F.drift m (-d) f s + F.drift m' d g s) =
      -(m * F.energy f f + (m' - m) * F.energy f g - m' * F.energy g g) / 2 := by
  have h := F.sum_eq_zero_of_odd
    (fun y s ↦ (f s - g s + k) * ((m + -d * (F.sgn y s : ℝ)) * F.diff f y s) +
      (f s - g s + k) * ((m' + d * (F.sgn y s : ℝ)) * F.diff g y s) +
      (m * (F.diff f y s * F.diff f y s) + (m' - m) * (F.diff f y s * F.diff g y s) -
        m' * (F.diff g y s * F.diff g y s)) / 2)
    (fun s ↦ d * (f s - g s + k) ^ 2) fun y s ↦ by
      simp only [F.diff_flip, F.sgn_flip, Int.cast_neg]
      unfold diff
      ring
  have e : ∑ y, F.coef y * ∑ s, ((f s - g s + k) * ((m + -d * (F.sgn y s : ℝ)) * F.diff f y s) +
      (f s - g s + k) * ((m' + d * (F.sgn y s : ℝ)) * F.diff g y s) +
      (m * (F.diff f y s * F.diff f y s) + (m' - m) * (F.diff f y s * F.diff g y s) -
        m' * (F.diff g y s * F.diff g y s)) / 2) =
      ∑ s, (f s - g s + k) * F.drift m (-d) f s + ∑ s, (f s - g s + k) * F.drift m' d g s +
        (m * F.energy f f + (m' - m) * F.energy f g - m' * F.energy g g) / 2 := by
    rw [F.sum_mul_drift_eq, F.sum_mul_drift_eq, energy, energy, energy, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_div, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum]
    ring
  have h1 := e.symm.trans h
  have e2 : ∑ s, (f s - g s + k) * (F.drift m (-d) f s + F.drift m' d g s) =
      ∑ s, (f s - g s + k) * F.drift m (-d) f s + ∑ s, (f s - g s + k) * F.drift m' d g s := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ ↦ mul_add _ _ _
  rw [e2]
  linarith

/-- The mean of a function of the shape does not change, and the squares give the energy. -/
theorem sum_gain (f w : S → ℝ) (m d : ℝ) :
    ∑ s, ∑ y, F.coef y * (m + d * (F.sgn y s : ℝ)) *
      (w (F.flip y s) - w s + F.diff f y s ^ 2) = m * F.energy f f := by
  have h := F.sum_eq_zero_of_odd
    (fun y s ↦ (m + d * (F.sgn y s : ℝ)) * (w (F.flip y s) - w s + F.diff f y s ^ 2) -
      m * (F.diff f y s * F.diff f y s))
    (fun s ↦ -(2 * d) * w s) fun y s ↦ by
      simp only [F.diff_flip, F.sgn_flip, F.flip_flip, Int.cast_neg]
      ring
  have e : ∑ y, F.coef y * ∑ s, ((m + d * (F.sgn y s : ℝ)) *
      (w (F.flip y s) - w s + F.diff f y s ^ 2) - m * (F.diff f y s * F.diff f y s)) =
      ∑ s, ∑ y, F.coef y * (m + d * (F.sgn y s : ℝ)) *
        (w (F.flip y s) - w s + F.diff f y s ^ 2) - m * F.energy f f := by
    rw [sum_comm (s := (univ : Finset S)), energy, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    have h1 : ∑ s, ((m + d * (F.sgn y s : ℝ)) * (w (F.flip y s) - w s + F.diff f y s ^ 2) -
        m * (F.diff f y s * F.diff f y s)) =
        ∑ s, (m + d * (F.sgn y s : ℝ)) * (w (F.flip y s) - w s + F.diff f y s ^ 2) -
          m * ∑ s, F.diff f y s * F.diff f y s := by
      rw [sum_sub_distrib, mul_sum]
    have h2 : ∑ s, F.coef y * (m + d * (F.sgn y s : ℝ)) *
        (w (F.flip y s) - w s + F.diff f y s ^ 2) =
        F.coef y * ∑ s, (m + d * (F.sgn y s : ℝ)) *
          (w (F.flip y s) - w s + F.diff f y s ^ 2) := by
      rw [mul_sum]
      exact sum_congr rfl fun s _ ↦ mul_assoc _ _ _
    rw [h1, h2]
    ring
  have h1 := e.symm.trans h
  linarith

theorem energy_sub_nonneg (f g : S → ℝ) :
    0 ≤ F.energy f f - 2 * F.energy f g + F.energy g g := by
  have e : F.energy f f - 2 * F.energy f g + F.energy g g =
      ∑ y, F.coef y * ∑ s, (F.diff f y s - F.diff g y s) ^ 2 := by
    rw [energy, energy, energy, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    have h : ∑ s, (F.diff f y s - F.diff g y s) ^ 2 = ∑ s, F.diff f y s * F.diff f y s -
        2 * ∑ s, F.diff f y s * F.diff g y s + ∑ s, F.diff g y s * F.diff g y s := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun s _ ↦ by ring
    rw [h]
    ring
  rw [e]
  exact sum_nonneg fun y _ ↦ mul_nonneg (F.coef_nonneg y) (sum_nonneg fun s _ ↦ sq_nonneg _)

/-! ### The mean and the second moment of the height -/

/-- Functions of the height that grow at most exponentially are tame. -/
theorem tame_rule (p q : ℝ) {f : ℤ → ℝ} (hf : Mild f) :
    (F.rule p q).Tame fun x ↦ f x.2 := by
  obtain ⟨a, b, ha, hf⟩ := hf
  refine tame_of_size (S := fun x K ↦ -K ≤ x.2 ∧ x.2 ≤ K) (fun x ↦ ⟨|x.2|, abs_nonneg _,
    neg_abs_le _, le_abs_self _⟩) (fun i x K hK hx ↦ ?_) ha fun x K hK hx ↦ hf _ K hK hx.1 hx.2
  have h1 := F.lift_le i.1
  have h2 : -K ≤ x.2 ∧ x.2 ≤ K := hx
  change -(K + 2) ≤ (F.step i x).2 ∧ (F.step i x).2 ≤ K + 2
  unfold step
  rcases i with ⟨y, b⟩
  split_ifs
  · cases b
    · change -(K + 2) ≤ x.2 + -1 * F.lift y ∧ x.2 + -1 * F.lift y ≤ K + 2
      change -2 ≤ F.lift y ∧ F.lift y ≤ 2 at h1
      omega
    · change -(K + 2) ≤ x.2 + 1 * F.lift y ∧ x.2 + 1 * F.lift y ≤ K + 2
      change -2 ≤ F.lift y ∧ F.lift y ≤ 2 at h1
      omega
  · omega

/-- The mean height at time `t` from the shape `s` and height `0`. -/
noncomputable def mean (p q t : ℝ) (s : S) : ℝ :=
  (F.rule p q).semi t (fun x ↦ (x.2 : ℝ)) (s, 0)

/-- The mean of `(v - k) ^ 2` at time `t` from the shape `s` and height `0`. -/
noncomputable def square (p q k t : ℝ) (s : S) : ℝ :=
  (F.rule p q).semi t (fun x ↦ ((x.2 : ℝ) - k) ^ 2) (s, 0)

theorem semi_shift (p q t : ℝ) (f : S × ℤ → ℝ) (s : S) (v : ℤ) :
    (F.rule p q).semi t f (s, v) = (F.rule p q).semi t (fun x ↦ f (x.1, x.2 + v)) (s, 0) := by
  have hm : ∀ (i : Y × Bool) (x : S × ℤ), (F.rule p q).move i (x.1, x.2 + v) =
      (((F.rule p q).move i x).1, ((F.rule p q).move i x).2 + v) := by
    intro i x
    change F.step i (x.1, x.2 + v) = ((F.step i x).1, (F.step i x).2 + v)
    unfold step
    by_cases h : F.sgn i.1 x.1 = dir i.2
    · rw [if_pos h, if_pos h]
      change (F.flip i.1 x.1, x.2 + v + dir i.2 * F.lift i.1) =
        (F.flip i.1 x.1, x.2 + dir i.2 * F.lift i.1 + v)
      rw [add_right_comm]
    · rw [if_neg h, if_neg h]
  have h : (F.rule p q).semi t f (s, 0 + v) =
      (F.rule p q).semi t (fun x ↦ f (x.1, x.2 + v)) (s, 0) :=
    semi_comm (R := F.rule p q) (σ := fun x ↦ (x.1, x.2 + v)) hm t f (s, 0)
  rwa [zero_add] at h

theorem semi_height (p q t : ℝ) (s : S) (v : ℤ) :
    (F.rule p q).semi t (fun x ↦ (x.2 : ℝ)) (s, v) = v + F.mean p q t s := by
  have e : (fun x : S × ℤ ↦ ((x.2 + v : ℤ) : ℝ)) = fun x ↦ (v : ℝ) + (x.2 : ℝ) := by
    funext x
    push_cast
    ring
  refine (F.semi_shift p q t (fun x ↦ (x.2 : ℝ)) s v).trans ?_
  change (F.rule p q).semi t (fun x : S × ℤ ↦ ((x.2 + v : ℤ) : ℝ)) (s, 0) = _
  rw [e, semi_add_fun (tame_const _) (F.tame_rule p q mild_id),
    semi_const]
  rfl

theorem semi_square (p q k t : ℝ) (s : S) (v : ℤ) :
    (F.rule p q).semi t (fun x ↦ ((x.2 : ℝ) - k) ^ 2) (s, v) =
      (v : ℝ) ^ 2 - 2 * v * k + 2 * v * F.mean p q t s + F.square p q k t s := by
  have e : (fun x : S × ℤ ↦ (((x.2 + v : ℤ) : ℝ) - k) ^ 2) =
      fun x ↦ ((v : ℝ) ^ 2 - 2 * v * k) + (2 * v * (x.2 : ℝ) + ((x.2 : ℝ) - k) ^ 2) := by
    funext x
    push_cast
    ring
  have h1 := F.tame_rule p q mild_id
  have h2 := F.tame_rule p q (mild_sq k)
  have h3 : (F.rule p q).Tame fun x ↦ 2 * (v : ℝ) * (x.2 : ℝ) := tame_mul_left h1 _
  refine (F.semi_shift p q t (fun x ↦ ((x.2 : ℝ) - k) ^ 2) s v).trans ?_
  change (F.rule p q).semi t (fun x : S × ℤ ↦ (((x.2 + v : ℤ) : ℝ) - k) ^ 2) (s, 0) = _
  rw [e, semi_add_fun (tame_const _) (tame_add h3 h2), semi_const,
    semi_add_fun h3 h2, semi_mul_left, ← add_assoc]
  rfl

theorem mean_zero (p q : ℝ) (s : S) : F.mean p q 0 s = 0 := by
  have h := congrFun (semi_zero (F.tame_rule p q mild_id)) (s, (0 : ℤ))
  exact h.trans Int.cast_zero

theorem square_zero (p q k : ℝ) (s : S) : F.square p q k 0 s = k ^ 2 := by
  have h := congrFun (semi_zero (F.tame_rule p q (mild_sq k))) (s, (0 : ℤ))
  refine h.trans ?_
  change (((0 : ℤ) : ℝ) - k) ^ 2 = k ^ 2
  rw [Int.cast_zero]
  ring

theorem square_nonneg {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) (k : ℝ) (s : S) :
    0 ≤ F.square p q k t s := by
  have h := semi_le_semi (F.rule_nonneg hp hq) ht (tame_const 0) (F.tame_rule p q (mild_sq k))
    (fun x ↦ sq_nonneg _) (s, (0 : ℤ))
  rw [semi_const] at h
  exact h

theorem hasDerivAt_mean (p q t : ℝ) (s : S) :
    HasDerivAt (fun t ↦ F.mean p q t s) (F.drift ((p + q) / 2) ((p - q) / 2) (F.mean p q t) s) t := by
  have hT := F.tame_rule p q mild_id
  refine (hasDerivAt_semi hT t (s, (0 : ℤ))).congr_deriv ?_
  rw [← gen_semi hT, F.gen_rule, drift]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [F.semi_height, F.semi_height, diff, zero_add]
  push_cast
  ring

theorem hasDerivAt_square (p q k t : ℝ) (s : S) :
    HasDerivAt (fun t ↦ F.square p q k t s)
      (2 * (F.mean p q t s - k) * F.drift ((p + q) / 2) ((p - q) / 2) (F.mean p q t) s +
        ∑ y, F.coef y * ((p + q) / 2 + (p - q) / 2 * (F.sgn y s : ℝ)) *
          ((F.square p q k t (F.flip y s) - (F.mean p q t (F.flip y s) - k) ^ 2) -
            (F.square p q k t s - (F.mean p q t s - k) ^ 2) + F.diff (F.mean p q t) y s ^ 2)) t := by
  have hT := F.tame_rule p q (mild_sq k)
  refine (hasDerivAt_semi hT t (s, (0 : ℤ))).congr_deriv ?_
  rw [← gen_semi hT, F.gen_rule, drift, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [F.semi_square, F.semi_square, diff, zero_add]
  push_cast
  ring

/-- The sum of the variances. -/
noncomputable def noise (p q k t : ℝ) : ℝ :=
  ∑ s, (F.square p q k t s - (F.mean p q t s - k) ^ 2)

/-- **The noise grows at the rate of the energy.** -/
theorem hasDerivAt_noise (p q k t : ℝ) : HasDerivAt (fun t ↦ F.noise p q k t)
    ((p + q) / 2 * F.energy (F.mean p q t) (F.mean p q t)) t := by
  have h : ∀ s ∈ (univ : Finset S), HasDerivAt
      (fun t ↦ F.square p q k t s - (F.mean p q t s - k) ^ 2)
      (∑ y, F.coef y * ((p + q) / 2 + (p - q) / 2 * (F.sgn y s : ℝ)) *
          ((F.square p q k t (F.flip y s) - (F.mean p q t (F.flip y s) - k) ^ 2) -
            (F.square p q k t s - (F.mean p q t s - k) ^ 2) + F.diff (F.mean p q t) y s ^ 2)) t := by
    intro s _
    have h1 : HasDerivAt (fun t ↦ (F.mean p q t s - k) ^ 2) (2 * (F.mean p q t s - k) *
        F.drift ((p + q) / 2) ((p - q) / 2) (F.mean p q t) s) t :=
      hasDerivAt_sq ((F.hasDerivAt_mean p q t s).sub_const k)
    refine ((F.hasDerivAt_square p q k t s).sub h1).congr_deriv ?_
    ring
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  exact F.sum_gain (F.mean p q t) (fun s ↦ F.square p q k t s - (F.mean p q t s - k) ^ 2) _ _

theorem noise_zero (p q k : ℝ) : F.noise p q k 0 = 0 :=
  sum_eq_zero fun s _ ↦ by
    rw [F.square_zero, F.mean_zero]
    ring

theorem noise_eq (p q k t : ℝ) :
    F.noise p q k t = ∑ s, F.square p q k t s - ∑ s, (F.mean p q t s - k) ^ 2 :=
  sum_sub_distrib _ _

/-- The comparison for the reversed rates. -/
theorem total_sq_le_reversed {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (k : ℝ) :
    ∑ s, F.square c (1 + c) (-k) T s ≤ (1 + 2 * c) * ∑ s, F.square 1 0 k T s := by
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun t ↦
      (1 + 2 * c) * ∑ s, (F.mean c (1 + c) (T - t) s - F.mean 1 0 t s + k) ^ 2 +
        (1 + c) * F.noise c (1 + c) (-k) (T - t) +
        (1 + c) * (1 + 2 * c) * F.noise 1 0 k t := ⟨_, rfl⟩
  have hd : ∀ t, HasDerivAt J ((1 + 2 * c) * c / 2 *
      (F.energy (F.mean c (1 + c) (T - t)) (F.mean c (1 + c) (T - t)) -
        2 * F.energy (F.mean c (1 + c) (T - t)) (F.mean 1 0 t) +
        F.energy (F.mean 1 0 t) (F.mean 1 0 t))) t := by
    intro t
    have h1 : ∀ s ∈ (univ : Finset S), HasDerivAt
        (fun t ↦ (F.mean c (1 + c) (T - t) s - F.mean 1 0 t s + k) ^ 2)
        (-2 * ((F.mean c (1 + c) (T - t) s - F.mean 1 0 t s + k) *
          (F.drift (1 / 2 + c) (-(1 / 2)) (F.mean c (1 + c) (T - t)) s +
            F.drift (1 / 2) (1 / 2) (F.mean 1 0 t) s))) t := by
      intro s _
      have h2 := (F.hasDerivAt_mean c (1 + c) (T - t) s).comp_const_sub T t
      have e1 : (c + (1 + c)) / 2 = 1 / 2 + c := by ring
      have e2 : (c - (1 + c)) / 2 = -(1 / 2) := by ring
      rw [e1, e2] at h2
      have h3 := F.hasDerivAt_mean 1 0 t s
      rw [add_zero, sub_zero] at h3
      have h4 : HasDerivAt (fun t ↦ (F.mean c (1 + c) (T - t) s - F.mean 1 0 t s + k) ^ 2)
          (2 * (F.mean c (1 + c) (T - t) s - F.mean 1 0 t s + k) *
            (-F.drift (1 / 2 + c) (-(1 / 2)) (F.mean c (1 + c) (T - t)) s -
              F.drift (1 / 2) (1 / 2) (F.mean 1 0 t) s)) t :=
        hasDerivAt_sq ((h2.sub h3).add_const k)
      refine h4.congr_deriv ?_
      ring
    have h5 := HasDerivAt.fun_sum h1
    rw [← mul_sum, F.sum_mul_drift (F.mean c (1 + c) (T - t)) (F.mean 1 0 t) k (1 / 2 + c) (1 / 2)
      (1 / 2)] at h5
    have h6 := (F.hasDerivAt_noise c (1 + c) (-k) (T - t)).comp_const_sub T t
    have h7 := F.hasDerivAt_noise 1 0 k t
    rw [hJ]
    refine (((h5.const_mul (1 + 2 * c)).add (h6.const_mul (1 + c))).add
      (h7.const_mul ((1 + c) * (1 + 2 * c)))).congr_deriv ?_
    ring
  have hm : Monotone J := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ ?_
    rw [(hd t).deriv]
    exact mul_nonneg (by positivity) (F.energy_sub_nonneg _ _)
  have h0 := hm hT
  rw [hJ] at h0
  simp only [sub_zero, sub_self, F.noise_zero, F.mean_zero, mul_zero, add_zero] at h0
  rw [F.noise_eq, F.noise_eq] at h0
  have e1 : ∑ s, (F.mean c (1 + c) T s - -k) ^ 2 = ∑ s, (F.mean c (1 + c) T s + k) ^ 2 :=
    sum_congr rfl fun s _ ↦ by rw [sub_neg_eq_add]
  have e2 : ∑ s, (0 - F.mean 1 0 T s + k) ^ 2 = ∑ s, (F.mean 1 0 T s - k) ^ 2 :=
    sum_congr rfl fun s _ ↦ by ring
  rw [e1, e2] at h0
  have h1 : 0 ≤ ∑ s, (F.mean c (1 + c) T s + k) ^ 2 := sum_nonneg fun s _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ s, (F.mean 1 0 T s - k) ^ 2 := sum_nonneg fun s _ ↦ sq_nonneg _
  have h3 := mul_nonneg hc h1
  have h4 := mul_nonneg (mul_nonneg hc (by linarith : 0 ≤ 1 + 2 * c)) h2
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 + c)
  nlinarith

/-- Upside down the two rates change places. -/
theorem sum_square_opp (p q k T : ℝ) :
    ∑ s, F.square p q k T s = ∑ s, F.square q p (-k) T s := by
  refine Eq.trans ?_ (F.sum_opp fun s ↦ F.square q p (-k) T s)
  refine sum_congr rfl fun s _ ↦ ?_
  have e : (fun x : S × ℤ ↦ (((-x.2 : ℤ) : ℝ) - -k) ^ 2) = fun x ↦ ((x.2 : ℝ) - k) ^ 2 := by
    funext x
    push_cast
    ring
  have hg : ∀ g : S × ℤ → ℝ, True → ∀ x : S × ℤ,
      (F.rule p q).gen (fun y ↦ g (F.opp y.1, -y.2)) x = (F.rule q p).gen g (F.opp x.1, -x.2) := by
    rintro g _ ⟨s, v⟩
    change (F.rule p q).gen (fun y ↦ g (F.opp y.1, -y.2)) (s, v) = (F.rule q p).gen g (F.opp s, -v)
    rw [F.gen_rule, F.gen_rule]
    refine sum_congr rfl fun y _ ↦ ?_
    change F.coef y * ((p + q) / 2 + (p - q) / 2 * (F.sgn y s : ℝ)) *
        (g (F.opp (F.flip y s), -(v + F.sgn y s * F.lift y)) - g (F.opp s, -v)) =
      F.coef y * ((q + p) / 2 + (q - p) / 2 * (F.sgn y (F.opp s) : ℝ)) *
        (g (F.flip y (F.opp s), -v + F.sgn y (F.opp s) * F.lift y) - g (F.opp s, -v))
    have e1 : -v + F.sgn y (F.opp s) * F.lift y = -(v + F.sgn y s * F.lift y) := by
      rw [F.sgn_opp]
      ring
    rw [e1, F.flip_opp, F.sgn_opp, Int.cast_neg]
    ring
  have hT : (F.rule p q).Tame fun x : S × ℤ ↦ (((-x.2 : ℤ) : ℝ) - -k) ^ 2 := by
    rw [e]
    exact F.tame_rule p q (mild_sq k)
  have h : (F.rule p q).semi T (fun x : S × ℤ ↦ (((-x.2 : ℤ) : ℝ) - -k) ^ 2) (s, 0) =
      (F.rule q p).semi T (fun x : S × ℤ ↦ ((x.2 : ℝ) - -k) ^ 2) (F.opp s, 0) :=
    semi_comp (e := fun x : S × ℤ ↦ (F.opp x.1, -x.2)) (P := fun _ ↦ True) (fun _ _ ↦ trivial) hg
      (g := fun x : S × ℤ ↦ ((x.2 : ℝ) - -k) ^ 2) trivial hT (F.tame_rule q p (mild_sq (-k))) T
      (s, 0)
  rw [e] at h
  exact h

/-- **From one-sided to two-sided growth.** -/
theorem total_sq_le {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (k : ℝ) :
    ∑ s, F.square (1 + c) c k T s ≤ (1 + 2 * c) * ∑ s, F.square 1 0 k T s := by
  rw [F.sum_square_opp]
  exact F.total_sq_le_reversed hc hT k

end Flips

end FiniteRangeExclusion.Growth.Variance
