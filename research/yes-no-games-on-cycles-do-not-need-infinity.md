---
rg: 2
id: yes-no-games-on-cycles-do-not-need-infinity
kind: claim
title: On a cycle of questions the best strategy uses either the biases or the entanglement, never both, so it needs no infinity
distinct_from:
  yes-no-games-tame-graphs-are-minor-closed: that gives closure under minors and the graphs covered by two vertices; this adds all cycles.
  tree-coupled-yes-no-games-do-not-need-infinity: that restricts the coupling strengths; here all strengths are allowed.
---

Yes/no games, tame graphs, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`.

## Statement

1. Let `n ≥ 3`, let the questions `1, ..., n` form a cycle, and let

       F(X) = Σ_i b_i τ(X_i) + Σ_i r_i τ(X_i X_{i+1})     (indices modulo n).

   Let `v_cl` be the largest value of `Σ b_i x_i + Σ r_i x_i x_{i+1}` over signs `x_i = ±1`, and let `v_0` be the largest value of `Σ r_i <u_i, u_{i+1}>` over unit vectors `u_i` in `R^n`. Then

       v_fin = v_inf = max(v_cl, v_0).

   In particular every cycle is tame.
2. Every graph is tame that has neither `K_4` nor the 5-cycle with a chord as a minor.

`v_cl` is the best value without entanglement. `v_0` is the best value of the same game with all biases removed. So on a cycle the best value is reached either without entanglement or with all biases idle (`τ(X_i) = 0` for all `i`), and no mixture of the two does better.

## Remarks

- For `n = 4` this contains a fact about the "tilted" Bell inequality of Clauser, Horne, Shimony and Holt: with a maximally entangled state the best value of `a<A_0> + <A_0B_0> + <A_0B_1> + <A_1B_0> - <A_1B_1>` is `max(2 + |a|, 2√2)`. So the extra term does not help at all for `|a| ≤ 2√2 - 2`, and beyond that entanglement of this kind does not help. For `0 < |a| < 2` states that are not maximally entangled do better, namely `(8 + 2a^2)^{1/2}`; they are not allowed in this setting.
- The proof uses a conservation law that holds on every graph: for a best strategy the operators `K_ij = r_ij (X_iX_j - X_jX_i)` satisfy `Σ_j K_ij = 0` at every vertex `i`, like currents in an electrical network, and `K_ij` anticommutes with `X_i` and `X_j`. On a cycle there is only one current. The first part of this law is known: it is the relation `[P_i, Σ_j r_ijP_j] = 0` of Dykema, Paulsen and Prakash and of T. B. Russell (arXiv:1910.01696, Proposition 4.4).

**More graphs.** Part 2 is proved here by hand. With one computer-checked lemma the same method also covers the 5-cycle with a chord and more: see `yes-no-games-without-k4-gem-domino-minor-are-tame`, which also lists the first open cases.

**Status of novelty.** Searches on 2026-12-16 (web and arXiv) found no earlier version. MathSciNet and zbMATH were not checked.
