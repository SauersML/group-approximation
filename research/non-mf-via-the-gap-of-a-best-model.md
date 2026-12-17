---
rg: 2
id: non-mf-via-the-gap-of-a-best-model
kind: route
title: "Dead where it could be used. A best matrix model can't be cut in two at a size where the best error drops, so being the best gives a gap for free"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-group-with-commuting-copies-has-steep-drops
---

**This road is closed** for groups that contain a copy of themselves commuting with a finite perfect subgroup. The obstacle is a theorem: `best-models-lose-at-most-a-factor-when-n-drops-by-one`.

**The idea.** For a perfect group let `f(n)` be the smallest error of an `n × n` near-representation that isn't near the trivial one. `f` never increases. Let `U` be a best one of size `n`, and let `J = f(n-1) - f(n)` be positive. Let `P` be a projection other than 0 and 1 that commutes with all generators up to `D`. Cutting `U` along `P` changes the matrices by at most `2D`, and one of the two pieces isn't near the trivial representation. So `f(n-1) ≤ f(n) + C D`, that is, `D ≥ J/C` (or `D` is larger than some fixed number). This is a gap for projections that comes from being the best and not from a property of the group.

**How far it got.** If `J` were large compared with the error `f(n)`, one could use the gap against projections that come from a finite subgroup `K` and nearly commute with a copy of `G`.

**Where it dies.** Exactly in the groups that have such a `K` and such a copy, `f(n-1)` is at most a constant times `f(n)`. So the gap is at most a constant times the error, and dividing an error by the gap gives nothing.

**What is not closed.** Groups without such subgroups. Nothing bounds the drop there, but we also know no projection against which the gap could be used. The gap is only for projections: in the operator norm even an irreducible model of size `n` has matrices far from the scalars that commute with its generators up to a constant times `1/log n`.
