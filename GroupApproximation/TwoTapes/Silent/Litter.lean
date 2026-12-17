import GroupApproximation.TwoTapes.Hotel.Fill
import GroupApproximation.TwoTapes.Labels.BestOfSix
import GroupApproximation.TwoTapes.Labels.Sift
import GroupApproximation.TwoTapes.Labels.View
import GroupApproximation.TwoTapes.Silent.Statement

/-!
# The child of a family: definitions

This file has only definitions.  `A` and `B` are two copies of one list, in two rooms, and `l` gives the generations.

* `litter x A B`: all products of two parents, one in each room, in both orders, and with the lamp `x` between them or not.
  An index is `(lamp, order, a, b)`, where `lamp = true` means that the lamp is on;
* `litterGen l`: a product is one generation later than the later one of its parents, but never later than `M`;
* `brood w x A B`: of a product without the lamp we keep the part that the check `w` leaves alone, and of a product with the
  lamp the part that `w` turns into its negative;
* `child h t w x A B`: the brood is moved by `t`, it gets the share `1 - h`, and one newcomer fills up the rest.  The newcomer has
  the generation `0`, so the generations of the child are `Labels.fillLab (litterGen l)`;
* `R.parent i k X`: the list `X`, made quiet for the room `i` by the average `R.L i`, and then carried to the room `k`.
-/

set_option autoImplicit false

open scoped Matrix

namespace GroupApproximation.TwoTapes.Silent

open Hotel Labels

noncomputable section

variable {d M : ℕ} {ι : Type*} [Fintype ι]

/-- The products of two parents.  The sum of the squares is again `1`, because there are four sorts of them, and each has the
factor `1 / 2`. -/
def litter (x : UMat d) (A B : ι → Mat d) : Bool × Bool × (ι × ι) → Mat d
  | (false, false, q) => (1 / 2 : ℝ) • (A q.1 * B q.2)
  | (false, true, q) => (1 / 2 : ℝ) • (B q.1 * A q.2)
  | (true, false, q) => (1 / 2 : ℝ) • (A q.1 * (x : Mat d) * B q.2)
  | (true, true, q) => (1 / 2 : ℝ) • (B q.1 * (x : Mat d) * A q.2)

/-- One generation later than both parents. -/
def litterGen (l : ι → Fin (M + 1)) (q : Bool × Bool × (ι × ι)) : Fin (M + 1) := up (max (l q.2.2.1) (l q.2.2.2))

/-- What the check leaves alone, if the lamp is off, and what it turns into its negative, if the lamp is on. -/
def brood (w x : UMat d) (A B : ι → Mat d) (q : Bool × Bool × (ι × ι)) : Mat d := half q.1 w (litter x A B q)

/-- The child: the brood and one newcomer. -/
def child (h : ℝ) (t w x : UMat d) (A B : ι → Mat d) : (Bool × Bool × (ι × ι)) ⊕ Unit → Mat d :=
  fill h (lconj t (brood w x A B))

/-- The parents in the room `k`, quiet for the room `i`. -/
def SilentRooms.parent {S : Type} [Fintype S] {n : ℕ} {η C ε : ℝ} (R : SilentRooms S d n η C ε) (i k : Fin n)
    (X : ι → Mat d) : ι → Mat d := lconj (R.r k) fun j => R.L i (X j)

end

end GroupApproximation.TwoTapes.Silent
