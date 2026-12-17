import Mathlib
import GroupApproximation.Growth.Frame.Defs

/-!
# The mean height in a box is supermodular in the start: statements

`boxRule N m 0 0 (1 + c) c 0` is the exclusion process with asymmetry `c` in the box of size `N`, in
equilibrium at slope `0`: minima rise by two at rate `1 + c`, maxima fall by two at rate `c`.  With
the rates exchanged it is the same process seen backwards in time.

A site is `Low` if all its neighbours in the box are higher, so that it can rise.  An end of the
box has one neighbour in the box.  Let `h` be a front, `y` and `z` two low sites that are not
neighbours, `f` the front with `y` raised, `g` the front with `z` raised, and `k` the front with
both raised.

* `BoxValley`: `G f + G g ≤ G h + G k`, if `G` is the mean height at a site after some time.  So
  raising `y` matters more if other sites are raised as well.
* `BoxHill`: for the process seen backwards it is `G h + G k ≤ G f + G g`.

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

/-- **Forwards in time**, for every asymmetry, time and site. -/
def BoxValley : Prop :=
  ∀ ⦃N : ℕ⦄ (m : ℕ) ⦃c t : ℝ⦄ ⦃x : ℤ⦄, 1 ≤ N → 0 ≤ c → 0 ≤ t → -(N : ℤ) ≤ x → x ≤ N →
    Bowed N ((boxRule N m 0 0 (1 + c) c 0).semi t fun h ↦ (h x : ℝ))

/-- **Backwards in time.** -/
def BoxHill : Prop :=
  ∀ ⦃N : ℕ⦄ (m : ℕ) ⦃c t : ℝ⦄ ⦃x : ℤ⦄, 1 ≤ N → 0 ≤ c → 0 ≤ t → -(N : ℤ) ≤ x → x ≤ N →
    Arched N ((boxRule N m 0 0 c (1 + c) 0).semi t fun h ↦ (h x : ℝ))

end GroupApproximation.Growth.Exact
