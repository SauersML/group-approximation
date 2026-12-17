---
rg: 2
id: non-mf-via-newton-repair-with-l1-bounds
kind: route
title: "Dead. Repair every near-representation by Newton's method, with bounds from the group ring in place of a spectral gap"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - l1-newton-repair-gives-matricial-stability
  - some-l1-newton-group-has-no-fd-reps
---

**This road is closed.** The obstacle is a theorem: `l1-newton-groups-are-virtually-free`.

**The idea.** Linearize the relators of a group at a near-representation. If a formula with coefficients in the group ring solves the linear equations with `l^1` bounds, the bounds hold for matrices of every size in the operator norm. So Newton's method corrects each near-representation to a true one. A group without finite-dimensional representations then has no models.

**How far it got.** The criterion is proved: `l1-newton-repair-gives-matricial-stability`.

**Where it dies.** The groups to which the criterion applies are exactly the virtually free ones, and these are residually finite. The formula makes the cocycles with values in `l^1(G)` a direct summand. A one-ended nonamenable subgroup would then give `Σ c_s (s-1) = 1` in `l^1(G)`, and the augmentation forbids this.

**Earlier steps**, on 17 December 2026.
- *Groups that aren't hyperbolic* are excluded by `l1-newton-groups-are-hyperbolic`. The final theorem uses this.
- *Torsion-free groups* were excluded first, in another way. If `G` is infinite with `H^1(G;R) = 0`, the formula gives an idempotent matrix over `l^1(G)` with augmentation 0 and trace at least 1. Without torsion the Bass conjecture for `l^1(G)` forbids this (`l1-bass-conjecture-holds-for-every-group`). The final theorem contains this case.

**What is not closed.**
- *Norms smaller than the `l^1` norm*, but only if they use the finite size of the matrices. A formula that is bounded in the operator norm for all unitaries on Hilbert spaces is bounded in `l^1` already. Let `a = Σ a_g g` act on the bounded operators on `l^2(G)` through conjugation by the regular representation, and apply it to the diagonal operator with entries `F(g^(-1)) = sign(a_g)`. The entry of the result at 1 is `Σ |a_g|`. So the norm of this action is exactly the `l^1` norm. (This remark has been read by nobody else yet.)
- *Formulas that work only at near-representations*, not over the whole algebra. That is stability itself.
- *Stability with a rate that isn't linear.* The hypothesis always gives a linear rate.
