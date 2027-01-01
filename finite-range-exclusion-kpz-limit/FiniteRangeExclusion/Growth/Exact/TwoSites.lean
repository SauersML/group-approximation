/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Variance.Flips

/-!
# The difference of two variances is an energy

`Variance.Flips` is a surface with finitely many shapes, seen from one site, the origin.  Here the
same surface is seen from two sites: `F` and `F'` have the same shapes, the same flips and the same
signs, and `φ s` is the height of the second site above the first one in the shape `s`
(`SeenFrom`).

`hasDerivAt_cross`: let `f r` be the mean height of the first site after the time `r` for the rates
`c` and `1 + c`, and `g r` the mean height of the second site for the rates `1` and `0`.  Then

`∑ (f (T - t) - g t + k) ^ 2 + (sum of the variances behind f (T - t)) + (the same for g t)`

has the derivative `-(c * energy (f (T - t)) (g t))` in `t`.  All other terms cancel.  At `t = 0`
this is the sum of the squares for the rates `c`, `1 + c` (`cross_zero`), at `t = T` that for the
rates `1`, `0` (`cross_end`).

The two derivatives of the variances and the cancellation of the terms with a sign are those of
`Variance.Flips`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Exact

open Rings Variance

variable {S Y : Type*} [Fintype S] [Fintype Y] {F F' : Flips S Y} {φ : S → ℝ}

/-- `F'` is the surface `F` seen from another site, whose height above the old one is `φ`. -/
structure SeenFrom (F F' : Flips S Y) (φ : S → ℝ) : Prop where
  flip : ∀ y s, F'.flip y s = F.flip y s
  sgn : ∀ y s, F'.sgn y s = F.sgn y s
  coef : ∀ y, F'.coef y = F.coef y
  height : ∀ y s, φ (F.flip y s) - φ s = (F.sgn y s : ℝ) * ((F'.lift y : ℝ) - (F.lift y : ℝ))

theorem SeenFrom.diff_eq (h : SeenFrom F F' φ) (a : S → ℝ) (y : Y) (s : S) :
    F'.diff a y s = F.diff (fun s ↦ φ s + a s) y s := by
  have e := h.height y s
  change (F'.sgn y s : ℝ) * (F'.lift y : ℝ) + a (F'.flip y s) - a s =
    (F.sgn y s : ℝ) * (F.lift y : ℝ) + (φ (F.flip y s) + a (F.flip y s)) - (φ s + a s)
  rw [h.flip, h.sgn]
  linarith

theorem SeenFrom.drift_eq (h : SeenFrom F F' φ) (m d : ℝ) (a : S → ℝ) (s : S) :
    F'.drift m d a s = F.drift m d (fun s ↦ φ s + a s) s :=
  sum_congr rfl fun _ _ ↦ by rw [h.coef, h.sgn, h.diff_eq]

theorem SeenFrom.energy_eq (h : SeenFrom F F' φ) (a b : S → ℝ) :
    F'.energy a b = F.energy (fun s ↦ φ s + a s) fun s ↦ φ s + b s :=
  sum_congr rfl fun y _ ↦ by
    rw [h.coef]
    exact congrArg _ (sum_congr rfl fun s _ ↦ by rw [h.diff_eq, h.diff_eq])

/-- The variance does not depend on the number that is subtracted. -/
theorem square_eq (F : Flips S Y) (p q k t : ℝ) (s : S) : F.square p q k t s =
    F.square p q 0 t s - (F.mean p q t s - 0) ^ 2 + (F.mean p q t s - k) ^ 2 := by
  have e : (fun x : S × ℤ ↦ ((x.2 : ℝ) - k) ^ 2) =
      fun x ↦ k ^ 2 + (-2 * k * (x.2 : ℝ) + ((x.2 : ℝ) - 0) ^ 2) := by
    funext x
    ring
  have h1 := F.tame_rule p q mild_id
  have h2 := F.tame_rule p q (mild_sq 0)
  have h3 : (F.rule p q).Tame fun x : S × ℤ ↦ -2 * k * (x.2 : ℝ) := tame_mul_left h1 _
  have h4 : F.square p q k t s = k ^ 2 + (-2 * k * F.mean p q t s + F.square p q 0 t s) := by
    change (F.rule p q).semi t (fun x : S × ℤ ↦ ((x.2 : ℝ) - k) ^ 2) (s, 0) = _
    rw [e, semi_add_fun (tame_const _) (tame_add h3 h2), semi_const, semi_add_fun h3 h2,
      semi_mul_left]
    rfl
  rw [h4]
  ring

/-- The squares of the differences of the two means, and the variances behind them. -/
noncomputable def cross (F F' : Flips S Y) (φ : S → ℝ) (c T k t : ℝ) : ℝ :=
  ∑ s, (F.mean c (1 + c) (T - t) s - (φ s + F'.mean 1 0 t s) + k) ^ 2 +
    F.noise c (1 + c) 0 (T - t) + F'.noise 1 0 0 t

/-- **The derivative is an energy.** -/
theorem hasDerivAt_cross (h : SeenFrom F F' φ) (c T k t : ℝ) : HasDerivAt (cross F F' φ c T k)
    (-(c * F.energy (F.mean c (1 + c) (T - t)) fun s ↦ φ s + F'.mean 1 0 t s)) t := by
  have h1 : ∀ s ∈ (univ : Finset S), HasDerivAt
      (fun t ↦ (F.mean c (1 + c) (T - t) s - (φ s + F'.mean 1 0 t s) + k) ^ 2)
      (-2 * ((F.mean c (1 + c) (T - t) s - (φ s + F'.mean 1 0 t s) + k) *
        (F.drift (1 / 2 + c) (-(1 / 2)) (F.mean c (1 + c) (T - t)) s +
          F.drift (1 / 2) (1 / 2) (fun s ↦ φ s + F'.mean 1 0 t s) s))) t := by
    intro s _
    have h2 := (F.hasDerivAt_mean c (1 + c) (T - t) s).comp_const_sub T t
    have e1 : (c + (1 + c)) / 2 = 1 / 2 + c := by ring
    have e2 : (c - (1 + c)) / 2 = -(1 / 2) := by ring
    rw [e1, e2] at h2
    have h3 := F'.hasDerivAt_mean 1 0 t s
    rw [add_zero, sub_zero, h.drift_eq] at h3
    have h4 : HasDerivAt (fun t ↦ (F.mean c (1 + c) (T - t) s - (φ s + F'.mean 1 0 t s) + k) ^ 2)
        (2 * (F.mean c (1 + c) (T - t) s - (φ s + F'.mean 1 0 t s) + k) *
          (-F.drift (1 / 2 + c) (-(1 / 2)) (F.mean c (1 + c) (T - t)) s -
            F.drift (1 / 2) (1 / 2) (fun s ↦ φ s + F'.mean 1 0 t s) s)) t :=
      hasDerivAt_sq ((h2.sub (h3.const_add (φ s))).add_const k)
    refine h4.congr_deriv ?_
    ring
  have h5 := HasDerivAt.fun_sum h1
  rw [← mul_sum, F.sum_mul_drift (F.mean c (1 + c) (T - t)) (fun s ↦ φ s + F'.mean 1 0 t s) k
    (1 / 2 + c) (1 / 2) (1 / 2)] at h5
  have h6 := (F.hasDerivAt_noise c (1 + c) 0 (T - t)).comp_const_sub T t
  have h7 := F'.hasDerivAt_noise 1 0 0 t
  rw [h.energy_eq] at h7
  refine ((h5.add h6).add h7).congr_deriv ?_
  ring

/-- The value at the start: the squares for the rates `c` and `1 + c`. -/
theorem cross_zero (F F' : Flips S Y) (φ : S → ℝ) (c T k : ℝ) :
    cross F F' φ c T k 0 = ∑ s, F.square c (1 + c) (φ s - k) T s := by
  unfold cross
  rw [sub_zero, F'.noise_zero, add_zero, Flips.noise, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [square_eq F c (1 + c) (φ s - k), F'.mean_zero]
  ring

/-- The value at the end: the squares for the rates `1` and `0`. -/
theorem cross_end (F F' : Flips S Y) (φ : S → ℝ) (c T k : ℝ) :
    cross F F' φ c T k T = ∑ s, F'.square 1 0 (k - φ s) T s := by
  unfold cross
  rw [sub_self, F.noise_zero, add_zero, Flips.noise, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [square_eq F' 1 0 (k - φ s), F.mean_zero]
  ring

end FiniteRangeExclusion.Growth.Exact
