---
rg: 2
id: critical-models-near-fair-coins-keep-cardys-formula
kind: claim
root: true
title: "Critical percolation close to fair coins on a symmetric periodic triangulation still has Cardy's formula"
---

**Status (17 December 2026): proved under a condition.** The condition is an OpenAI preprint that is not independently checked as far as we found; `fair-coin-triangulations-have-cardys-formula` builds on it. That page and `critical-percolation-near-a-solved-lattice-is-universal` together give the statement below, by a short deduction in `critical-models-near-fair-coins-keep-cardys-formula-proof`. All three are AI proofs, and no human expert has read them. The distance `s_0` is not explicit.

**In plain words.** Fair coins on a repeating triangle pattern are solved: from far away all such patterns show the same picture. Now make some coins slightly unfair, some towards black and some towards white, so that neither colour wins. No exact identity is left. The claim says that the picture from far away is still the same. So the common picture belongs to a whole open region of models and not to a few lucky ones.

**Setting.** `T` is a periodic triangulation with all symmetries of the square lattice, for instance the square lattice with one more vertex in the middle of each square, joined to the four corners. Let `c` be a function on the vertices that has the same symmetries. For small `s` let `h(s)` be the number for which site percolation with

    p_s(v) = 1/2 + s c(v) + h(s)

is critical, that is, has box crossings for both colours. For the example there are two classes of vertices, so this is a curve `(p, q)` through `(1/2, 1/2)` in the square of all pairs of probabilities.

**Statement.** There is `s_0 > 0`, depending on `T` and `c`, such that for `|s| < s_0` there is exactly one such `h(s)`, and the crossing probabilities of every Jordan domain with four marked boundary points in `eps T` tend to Cardy's value as `eps -> 0`.

**Why it matters.** The case `s = 0` is `fair-coin-triangulations-have-cardys-formula`. For `s != 0` no exact identity is known to us. It is a case of `critical-planar-percolation-has-one-scaling-limit` that no miracle explains.

**An exact formula, not used in the proof.** Write `p(v) = (1 + t(v))/2`. Given a possible wall `L`, only the vertices next to `L` have colours fixed by it. So in the biased model

    P(L is a wall) = prod_(v left of L) (1 + t(v))/2 * prod_(v right of L) (1 - t(v))/2  +  the same with left and right exchanged,

where both products run over the vertices next to `L`. So the bias acts on each single wall only through the vertices beside it: compared with fair coins, a wall is reweighted by local factors along its sides.
