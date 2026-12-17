import Mathlib
import GroupApproximation.Growth.Frame.Defs

/-!
# The mean height in a box is supermodular in the start: statements

`boxRule N m a b (1 + c) c 0` is the exclusion process with asymmetry `c` in the box of size `N`:
minima rise by two at rate `1 + c`, maxima fall by two at rate `c`, and the ends move as if the
front went on with the slope `tanh a` on the left and `tanh b` on the right.  With the rates
exchanged it is the same process seen backwards in time.

A site is `Low` if all its neighbours in the box are higher, so that it can rise.  An end of the
box has one neighbour in the box.  Let `h` be a front, `y` and `z` two low sites that are not
neighbours, `f` the front with `y` raised, `g` the front with `z` raised, and `k` the front with
both raised.

* `BoxValley`: `G f + G g ≤ G h + G k`, if `G` is the mean of `φ` of the height at a site after some
  time.  So raising `y` matters more if other sites are raised as well.
* `BoxHill`: for the process seen backwards it is `G h + G k ≤ G f + G g`.

Here `φ` may be the height itself, and for `BoxValley` its increments may shrink a little from one
height to the next (`Swells`), for `BoxHill` they may grow a little (`Sinks`): by at most the factor
`(1 + c) / c`.  An increasing exponential function with a small exponent satisfies both.

So the influence of `y` forwards in time and its influence backwards in time depend on the other
heights in opposite directions.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Exact

/-- `y` is a site of the box, and its neighbours in the box are higher. -/
def Low (N : ℕ) (h : Front) (y : ℤ) : Prop :=
  -(N : ℤ) ≤ y ∧ y ≤ N ∧ (-(N : ℤ) < y → h (y - 1) = h y + 1) ∧ (y < N → h (y + 1) = h y + 1)

/-- In the box, `g` is `h` with the height at `y` raised by two. -/
def Raised (N : ℕ) (y : ℤ) (h g : Front) : Prop :=
  ∀ s : ℤ, -(N : ℤ) ≤ s → s ≤ N → g s = h s + if s = y then 2 else 0

/-- Raising a low site changes `G` more if another low site is raised as well. -/
def Bowed (N : ℕ) (G : Front → ℝ) : Prop :=
  ∀ ⦃h f g k : Front⦄ ⦃y z : ℤ⦄, y + 1 < z → Low N h y → Low N h z → Raised N y h f →
    Raised N z h g → Raised N z f k → G f + G g ≤ G h + G k

/-- Raising a low site changes `G` less if another low site is raised as well. -/
def Arched (N : ℕ) (G : Front → ℝ) : Prop :=
  ∀ ⦃h f g k : Front⦄ ⦃y z : ℤ⦄, y + 1 < z → Low N h y → Low N h z → Raised N y h f →
    Raised N z h g → Raised N z f k → G h + G k ≤ G f + G g

/-- `φ` grows at most linearly, or exponentially with the exponent `θ`. -/
def Gentle (φ : ℤ → ℝ) : Prop :=
  ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ ∀ u : ℤ, |φ u| ≤ C * Real.exp (θ * |(u : ℝ)|)

/-- The increments of `φ` do not shrink too fast. -/
def Swells (c : ℝ) (φ : ℤ → ℝ) : Prop :=
  ∀ b, c * (φ b - φ (b - 2)) ≤ (1 + c) * (φ (b + 2) - φ b)

/-- The increments of `φ` do not grow too fast. -/
def Sinks (c : ℝ) (φ : ℤ → ℝ) : Prop :=
  ∀ b, c * (φ (b + 2) - φ b) ≤ (1 + c) * (φ b - φ (b - 2))

/-- **Forwards in time**, for every asymmetry, time and site, and for all slopes. -/
def BoxValley : Prop :=
  ∀ ⦃N : ℕ⦄ (m : ℕ) (a b : ℝ) ⦃c t : ℝ⦄ ⦃x : ℤ⦄ ⦃φ : ℤ → ℝ⦄, 1 ≤ N → 0 ≤ c → 0 ≤ t →
    -(N : ℤ) ≤ x → x ≤ N → Gentle φ → Swells c φ →
      Bowed N ((boxRule N m a b (1 + c) c 0).semi t fun h ↦ φ (h x))

/-- **Backwards in time.** -/
def BoxHill : Prop :=
  ∀ ⦃N : ℕ⦄ (m : ℕ) (a b : ℝ) ⦃c t : ℝ⦄ ⦃x : ℤ⦄ ⦃φ : ℤ → ℝ⦄, 1 ≤ N → 0 ≤ c → 0 ≤ t →
    -(N : ℤ) ≤ x → x ≤ N → Gentle φ → Sinks c φ →
      Arched N ((boxRule N m a b c (1 + c) 0).semi t fun h ↦ φ (h x))

end GroupApproximation.Growth.Exact
