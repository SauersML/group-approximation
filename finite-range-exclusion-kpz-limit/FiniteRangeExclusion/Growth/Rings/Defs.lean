/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Random maps driven by finitely many Poisson clocks

There are finitely many clocks `i : I`.  Clock `i` rings at rate `rate i`, independently of the
others, and when it rings the state `x` becomes `move i x`.  Up to time `t` the number of rings has
the Poisson law with mean `t * total`, and given their number the labels of the rings, in the order
of time, are independent, each equal to `i` with probability `rate i / total`.  So the list of the
labels is `l` with probability

`weight t l = exp (-(t * total)) * t ^ n / n ! * (product of the rates over l)`,  `n = l.length`,

and the state at time `t` is `run x l`.  This is all that is needed of the clocks: the mean of `f`
at time `t` from the start `x` is the sum `semi t f x` over all lists.

The set of states is arbitrary, infinite as well, and `f` need not be bounded: `Tame f` says that
along every start `f` grows at most exponentially with the number of rings.  Rates are real numbers;
where their sign matters, `Nonneg` is a hypothesis.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth

/-- Finitely many clocks with their rates, and what happens to the state when a clock rings. -/
structure Rings (Ω I : Type*) where
  /-- the rate at which clock `i` rings -/
  rate : I → ℝ
  /-- the new state when clock `i` rings in the state `x` -/
  move : I → Ω → Ω

namespace Rings

variable {Ω I : Type*} (R : Rings Ω I)

/-- All rates are nonnegative. -/
def Nonneg : Prop :=
  ∀ i, 0 ≤ R.rate i

/-- The state after the rings `l`, the head of the list first, from the start `x`. -/
def run (x : Ω) (l : List I) : Ω :=
  l.foldl (fun y i ↦ R.move i y) x

/-- Along the rings from any start, `f` grows at most exponentially in the number of rings.  This
holds for bounded functions, and for the height at a site. -/
def Tame (f : Ω → ℝ) : Prop :=
  ∀ x, ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ l : List I, |f (R.run x l)| ≤ C * B ^ l.length

variable [Fintype I]

/-- The rate at which any clock rings. -/
def total : ℝ :=
  ∑ i, R.rate i

/-- The probability that up to time `t` exactly the clocks `l` have rung, in this order. -/
noncomputable def weight (t : ℝ) (l : List I) : ℝ :=
  Real.exp (-(t * R.total)) * (t ^ l.length / (l.length ! : ℝ)) * (l.map R.rate).prod

/-- The mean of `f` at time `t` for the start `x`. -/
noncomputable def semi (t : ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑' l : List I, R.weight t l * f (R.run x l)

/-- The generator, a linear map on all real functions. -/
def gen : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun f x := ∑ i, R.rate i * (f (R.move i x) - f x)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring

open Classical in
/-- The rate of the jumps from `x` to `y`. -/
noncomputable def jump (x y : Ω) : ℝ :=
  ∑ i, if R.move i x = y then R.rate i else 0

open Classical in
/-- The rate at which the state `x` is left. -/
noncomputable def leave (x : Ω) : ℝ :=
  ∑ i, if R.move i x = x then 0 else R.rate i

/-- `R'` is the adjoint of `R` for the measure with the weights `μ`, up to the growth constant `c`:
the jumps of `R'` under `μ` are those of `R` with the time reversed, and every state is left by
`R'` at the rate of `R` plus `c`.  Then `R` multiplies the measure `μ` by `exp (c * t)` up to time
`t`.  For `c = 0` it is invariant.  The two rules may have different clocks. -/
structure IsAdjoint {I' : Type*} [Fintype I'] (μ : Ω → ℝ) (R : Rings Ω I) (R' : Rings Ω I')
    (c : ℝ) : Prop where
  /-- a jump of `R` from `x` to `y` is as frequent as a jump of `R'` from `y` to `x` -/
  jump_eq : ∀ x y, x ≠ y → μ x * R.jump x y = μ y * R'.jump y x
  /-- the two rates at which a state is left differ by `c` -/
  leave_eq : ∀ x, μ x * R'.leave x = μ x * (R.leave x + c)

end Rings

end FiniteRangeExclusion.Growth
