/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Growth from a corner: statements

Heights live on the sites `0, ..., n + 1`, neighbouring heights differ by one.  The measure `ν` gives
the height function `h` the weight `exp (b * h (n + 1) - a * h 0)`.  It depends on the two ends only,
so it is uniform on every inner piece with given surroundings.  If one fixes the height at a site `o`,
it becomes, up to a constant, a walk with independent steps of slope `a` on the left of `o` and slope
`b` on its right: a corner.  The sum over all heights of the corner has the weight
`exp (-(a - b) * height)`.

The growing part of the rule lifts an inner local minimum by two at rate one.  At the two ends it
behaves as if one more step were drawn beyond the end, with slope `a` or `b` (`rate`).

* `BalanceStatement`: in every height function the rate of all falls minus the rate of all rises is
  the same number `(tanh a - tanh b) / 2`.
* `FlowStatement`: under `ν` a rise is as frequent as the fall that undoes it.
* `SliceStatement`: the mass of `ν` on the height functions with a given height at the site `y`.
* `TailStatement`: the mass of `ν` on those that are high at `y`, for `b < a`.
* `MomentStatement`: if a process multiplies `ν` by the number `r` and commutes with even shifts, then
  from the corner the mean of `exp ((a - b) * height at y)` is exactly `r` times its first value.
* `SpeedStatement`: on the scale of growth the rate `(tanh a - tanh b) / 2` is the one that belongs to
  the speed `1/2`, up to an error of the order of one over the time.

The last two together bound exponential moments for all rules of the family at once.  They are proved
in the other files of this folder.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Corner

/-- A height function on the sites `0, ..., n + 1`: neighbouring heights differ by one, and the height
at the site `0` differs from `p` by an even number. -/
@[ext]
structure Height (n : ℕ) (p : ℤ) where
  /-- the heights -/
  val : Fin (n + 2) → ℤ
  /-- neighbouring heights differ by one -/
  step : ∀ i : Fin (n + 1), |val i.succ - val i.castSucc| = 1
  /-- the parity -/
  parity : Even (val 0 - p)

variable {n : ℕ} {p : ℤ}

namespace Height

/-- All heights are raised by `2 * u`. -/
def shift (u : ℤ) (h : Height n p) : Height n p where
  val i := h.val i + 2 * u
  step i := by
    rw [add_sub_add_right_eq_sub]
    exact h.step i
  parity := by
    have e : h.val 0 + 2 * u - p = h.val 0 - p + 2 * u := by ring
    rw [e]
    exact h.parity.add (even_two_mul u)

/-- The sites `i` and `j` are neighbours. -/
def Adj (i j : Fin (n + 2)) : Prop :=
  (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i

/-- The height at `i` may change by `2 * d`, all other heights staying as they are.  For `d = 1` this
says that `i` is a local minimum, for `d = -1` that it is a local maximum. -/
def Fits (h : Height n p) (i : Fin (n + 2)) (d : ℤ) : Prop :=
  ∀ j, Adj i j → |h.val j - (h.val i + 2 * d)| = 1

/-- `g` is `h` with the height at `i` changed by `2 * d`. -/
def IsMove (h g : Height n p) (i : Fin (n + 2)) (d : ℤ) : Prop :=
  g.val = Function.update h.val i (h.val i + 2 * d)

end Height

/-- The probability of a step `s = 1` or `s = -1` for the slope `a`. -/
noncomputable def stepProb (a : ℝ) (s : ℤ) : ℝ :=
  Real.exp (a * s) / (2 * Real.cosh a)

/-- The rate at which the height at `i` changes by `2 * d`, if it can, for `d = 1` in the growing part
of the rule and for `d = -1` in its adjoint. -/
noncomputable def rate (a b : ℝ) (d : ℤ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then stepProb a (-d) else if i = Fin.last (n + 1) then stepProb b d else 1

/-- The weight of a height function under `ν`. -/
noncomputable def weight (a b : ℝ) (h : Height n p) : ℝ :=
  Real.exp (b * h.val (Fin.last (n + 1)) - a * h.val 0)

/-- The mass of `ν` on the height functions with height `0` at the site `y`. -/
noncomputable def slice (n : ℕ) (a b : ℝ) (y : Fin (n + 2)) : ℝ :=
  (2 * Real.cosh a) ^ (y : ℕ) * (2 * Real.cosh b) ^ (n + 1 - (y : ℕ))

/-- What is used of a process at a fixed time: `P h g` is the probability to go from `h` to `g`, the
process commutes with even shifts, and it multiplies `ν` by the number `r`. -/
structure Multiplies (a b : ℝ) (r : ℝ≥0∞) (P : Height n p → Height n p → ℝ≥0∞) : Prop where
  /-- probabilities add up to one -/
  sum_eq_one : ∀ h, ∑' g, P h g = 1
  /-- even shifts of both height functions change nothing -/
  shift : ∀ u h g, P (h.shift u) (g.shift u) = P h g
  /-- the measure `ν` is multiplied by `r` -/
  mul : ∀ g, ∑' h, ENNReal.ofReal (weight a b h) * P h g = r * ENNReal.ofReal (weight a b g)

/-- **Balance.**  Falls minus rises are the same in every height function. -/
def BalanceStatement : Prop :=
  ∀ (n : ℕ) (p : ℤ) (a b : ℝ) (h : Height n p), (open Classical in
    ∑ i, (if h.Fits i (-1) then rate a b (-1) i else 0) -
      ∑ i, (if h.Fits i 1 then rate a b 1 i else 0)) = (Real.tanh a - Real.tanh b) / 2

/-- **Flow.**  A rise and the fall that undoes it are equally frequent under `ν`. -/
def FlowStatement : Prop :=
  ∀ (n : ℕ) (p : ℤ) (a b : ℝ) (h g : Height n p) (i : Fin (n + 2)) (d : ℤ), h.IsMove g i d →
    weight a b h * rate a b d i = weight a b g * rate a b (-d) i

/-- **Slices.**  The mass of the height functions with height `q` at `y`, if `q` has the right
parity. -/
def SliceStatement : Prop :=
  ∀ (n : ℕ) (p q : ℤ) (a b : ℝ) (y : Fin (n + 2)), Even (q - p - (y : ℕ)) →
    ∑' h : {h : Height n p // h.val y = q}, ENNReal.ofReal (weight a b h.1) =
      ENNReal.ofReal (Real.exp (-(a - b) * q) * slice n a b y)

/-- **Tails.**  For `b < a` the mass of the height functions that are at least `M` at `y`. -/
def TailStatement : Prop :=
  ∀ (n : ℕ) (p : ℤ) (a b M : ℝ) (y : Fin (n + 2)), b < a →
    ∑' h : {h : Height n p // M ≤ h.val y}, ENNReal.ofReal (weight a b h.1) ≤
      ENNReal.ofReal ((1 + 1 / (2 * (a - b))) * Real.exp (-(a - b) * M) * slice n a b y)

/-- **Exact exponential moments.**  The start is the corner at the site `o` with height `0` there.
The left side is the mean of `exp ((a - b) * height at y)` times the mass `slice n a b o` of the
corner, and `slice n a b y` is the first value of this mean times the same mass.
Without the process, `P h g = 1` for `h = g` and `0` otherwise, `r = 1`, this gives the first value. -/
def MomentStatement : Prop :=
  ∀ (n : ℕ) (p : ℤ) (a b : ℝ) (r : ℝ≥0∞) (P : Height n p → Height n p → ℝ≥0∞) (o y : Fin (n + 2)),
    Even (p + (o : ℕ)) → Multiplies a b r P →
    ∑' h : {h : Height n p // h.val o = 0}, ENNReal.ofReal (weight a b h.1) *
        ∑' g, P h.1 g * ENNReal.ofReal (Real.exp ((a - b) * g.val y)) =
      r * ENNReal.ofReal (slice n a b y)

/-- **The rate belongs to the speed `1/2`.** -/
def SpeedStatement : Prop :=
  ∀ a b : ℝ, |(Real.tanh a - Real.tanh b) / 2 - (a - b) / 2| ≤ (|a| ^ 3 + |b| ^ 3) / 4

/-- **Exponential moments on the scale of growth.**  Heights are measured in units of `ρ`, distances
in units of `ρ ^ 2`, times in units of `ρ ^ 3`, and the slopes are `a / ρ` and `b / ρ`.  The left side
is the mean of `exp (θ * (height at y at time t - t / 2))` for the corner at `o`, with
`θ = (a - b) / ρ`, times the mass `slice n (a / ρ) (b / ρ) o` of the corner, and the right side
carries the same factor.  The constant `C` depends on `a`, `b` and `D` only. -/
def ScaledMomentStatement : Prop :=
  ∀ (a b D : ℝ), 0 ≤ D → ∃ C : ℝ, ∀ (ρ t : ℝ) (n : ℕ) (p : ℤ)
    (P : Height n p → Height n p → ℝ≥0∞) (o y : Fin (n + 2)), 1 ≤ ρ → 0 ≤ t → t ≤ D * ρ ^ 3 →
    |((y : ℕ) : ℝ) - ((o : ℕ) : ℝ)| ≤ D * ρ ^ 2 → Even (p + (o : ℕ)) →
    Multiplies (a / ρ) (b / ρ)
      (ENNReal.ofReal (Real.exp ((Real.tanh (a / ρ) - Real.tanh (b / ρ)) / 2 * t))) P →
    ∑' h : {h : Height n p // h.val o = 0}, ENNReal.ofReal (weight (a / ρ) (b / ρ) h.1) *
        ∑' g, P h.1 g * ENNReal.ofReal (Real.exp ((a - b) / ρ * (g.val y - t / 2))) ≤
      ENNReal.ofReal (C * slice n (a / ρ) (b / ρ) o)

end FiniteRangeExclusion.Growth.Corner
