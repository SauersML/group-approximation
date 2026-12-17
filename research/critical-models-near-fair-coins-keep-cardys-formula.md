---
rg: 2
id: critical-models-near-fair-coins-keep-cardys-formula
kind: claim
root: true
title: "Critical percolation close to fair coins on a symmetric periodic triangulation still has Cardy's formula"
---

**OPEN (17 December 2026).** A road is described below. The proof is not written out.

**In plain words.** Fair coins on a repeating triangle pattern are solved: from far away all such patterns show the same picture. Now make some coins slightly unfair, some towards black and some towards white, so that neither colour wins. No exact identity is left. Is the picture from far away still the same? If yes, the common picture belongs to a whole open region of models and not to a few lucky ones.

**Setting.** `T` is a periodic triangulation with all symmetries of the square lattice, for instance the square lattice with one more vertex in the middle of each square, joined to the four corners. Let `c` be a function on the vertices that has the same symmetries. For small `s` let `h(s)` be the number for which site percolation with

    p_s(v) = 1/2 + s c(v) + h(s)

is critical. For the example there are two classes of vertices, so this is a curve `(p, q)` through `(1/2, 1/2)` in the square of all pairs of probabilities.

**Statement.** There is `s_0 > 0`, depending on `T` and `c`, such that for `|s| < s_0` the crossing probabilities of every Jordan domain with four marked boundary points in `eps T` tend to Cardy's value as `eps -> 0`.

**Why it matters.** The case `s = 0` is `fair-coin-triangulations-have-cardys-formula`. For `s != 0` no exact identity is known, and no proof was found for any model of this kind. It is the nearest case of `critical-planar-percolation-has-one-scaling-limit` that no miracle can explain.

**The road.** By Russo's formula the crossing probability of a domain `Q` changes with `s` at the rate `sum_v p_s'(v) P_s(v is pivotal for Q)`. In a cell at distance `R` from the boundary each term is about `R^(-5/4)`; staying critical makes the leading terms cancel. What is left is governed by the decay of the memory between scale 1 and scale `R`.

1. *The rates in the limit.* The memory in the angles of the four interfaces has the rates of `stretching-is-the-only-marginal-mode-of-the-four-arm-chain`. The smallest is `3/4` and belongs to stretching, which the symmetry forbids; the next allowed ones give a sum per cell of order `R^(-2-e)` with `e > 0`. The memory in the outer shape needs its own bound: outside a set of configurations with six arms, which are rarer than `R^(-2-e)`, the outside feels the inside through one yes-or-no answer.
2. *Transfer to the lattice.* As long as the model at `s` is close to the common limit on all scales between `r_0` and `R`, the same decay holds on the lattice.
3. *Continuation.* Then the crossing probabilities on scale `R` move by at most `C(r_0) s R^(-e')`, summed over scales a small amount, so the model stays close, and the argument can be repeated up to some `s_0 > 0`.

**What is missing.** For step 1: a proof that every slowly decaying mode of the full chain (angles and outer shape together) depends on the angles alone. For step 2: a comparison of the lattice chain with the continuous one that is uniform down to a fixed scale `r_0`, not only in the limit.

**An exact formula that may help.** Write `p(v) = (1 + t(v))/2`. Given a possible wall `L`, only the vertices next to `L` have colours fixed by it. So in the biased model

    P(L is a wall) = prod_(v left of L) (1 + t(v))/2 * prod_(v right of L) (1 - t(v))/2  +  the same with left and right exchanged,

where both products run over the vertices next to `L`. So the bias acts on each single wall only through the vertices beside it: compared with fair coins, a wall is reweighted by local factors along its sides.
