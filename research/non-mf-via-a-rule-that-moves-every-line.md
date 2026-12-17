---
rg: 2
id: non-mf-via-a-rule-that-moves-every-line
kind: route
title: "Dead. Let a group tell every vector where to go, by a continuous rule that needn't be linear, which the hairy ball theorem forbids for matrices"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-group-has-a-vector-rule-without-rest-states
---

**This road is closed.** The obstacle is a theorem: `vector-rules-in-tracial-algebras-have-rest-states`.

**The idea.** Look for a group `G` with a central `z` of order 2 and a formula `v → sum_g f_g(v) g v`, with coefficients that depend continuously on the matrix coefficients of `v`, that moves every line whenever `z = -1`. On `C^n` no such formula exists, for any `n`, and repeating a model doesn't change that. If the relations of `G` forced one, then `z` would have to go to 1 in every matrix model, and `G` would not be MF. A sister idea was a formula that presses the unit sphere into a smaller subspace, against Borsuk-Ulam.

**Where it dies.** The relations of `G` hold in the regular representation too, and the canonical trace gives every rule a vector that stays on its line. For the sister idea: a rule that presses `qV` into `PV` exists only if a linear one does, so nothing is gained by leaving the linear world.

**What is not closed.** Rules that are only asked for on a part of the vectors; rules that aren't continuous or have many values; marks that aren't central; and arguments that use more about matrices than this one fact.
