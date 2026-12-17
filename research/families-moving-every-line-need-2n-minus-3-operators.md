---
rg: 2
id: families-moving-every-line-need-2n-minus-3-operators
kind: claim
title: "If n = 2^k + 1, a linear space of operators on R^n that moves every line in every direction has dimension at least 2n - 3"
---

**Theorem.** Let `n = 2^k + 1` with `k >= 1`, and let `L` be a linear space of operators on `R^n` such that for every `x != 0` the vectors `ax`, `a` in `L`, together with `x` span `R^n`. Then `dim L >= 2n - 3`.

**In words.** To move every line in all `n - 1` directions one needs almost twice as many operators as there are directions. The operators need not be skew.

**Use.** In `separable-transitive-banach-space-is-hilbert` it excludes finite-dimensional models in which each motion of a point comes from only one operator.

**Status.** Proved by hand by an AI agent and read by another one; a short standard argument with characteristic classes. No human expert has read it. No search for earlier sources was made, and nothing is claimed about novelty.
