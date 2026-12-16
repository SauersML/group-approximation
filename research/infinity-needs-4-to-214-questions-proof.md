---
rg: 2
id: infinity-needs-4-to-214-questions-proof
kind: route
title: Restrict Wang's quadratic polynomial to symmetries, and force the two players to agree by a large penalty
target: infinity-needs-4-to-214-yes-no-questions
requires: []
---

**Lower bound.** Russell, arXiv:1910.01696, Theorem 4.8: `C^s_q(3,2) = C^s_qc(3,2)`. A yes/no game is a linear functional on these sets, so with at most 3 questions `v_fin = v_inf`. (Part 2 of `yes-no-games-tame-graphs-are-minor-closed` gives a second proof, since two of three questions meet all pairs.)

**Upper bound.** Let `Ψ` be the polynomial of J. Wang, arXiv:2611.02604, Theorem 6.1. It is Hermitian of degree 2 in 214 selfadjoint variables. Its normalized trace is at least 3/4 at all tuples of selfadjoint matrix contractions, and it is -1 at a certain tuple of symmetries in a von Neumann algebra with a faithful tracial state. On symmetries `X_i^2 = 1`, and the trace of `X_iX_j` is real and symmetric in `i, j`. So on symmetries the trace of `-Ψ` is `c + F(X)` with a real constant `c` and a yes/no game `F` with 214 questions. Hence `v_fin ≤ -3/4 - c` and `v_inf ≥ 1 - c`. Adding questions with zero coefficients gives the same for every `n ≥ 214`. This proves `N ≤ 214`.

**Correlations.** By Paulsen, Severini, Stahlke, Todorov and Winter (*Estimating quantum chromatic numbers*, Theorem 5.5 and Corollary 5.6) and Kim, Paulsen and Schafhauser (*A synchronous game for binary constraint systems*, Theorem 3.6), `F` is an affine functional on synchronous correlations, with supremum `v_fin` on `C^s_qa(n,2)` and `v_inf` on `C^s_qc(n,2)`. So these sets differ for `n ≥ 214`. For `n ≤ 3` they are equal, because `C^s_qa(n,2)` lies between `C^s_q(n,2)` and `C^s_qc(n,2)`, which coincide by Russell's theorem.

For the sets without the word synchronous, let `L` be an affine functional on all arrays `p(i,j|x,y)` that extends `F`, and let `P(p)` be the sum over `x` of the probabilities `p(i,j|x,x)` with `i ≠ j`. A synchronous correlation is one with `P(p) = 0`. The set `C_qa(n,2)` is compact and `L ≤ v_fin` on its part with `P = 0`. So for large `m` the functional `L - mP` is at most `(v_fin + v_inf)/2` on `C_qa(n,2)`: otherwise there were `p_m` in `C_qa(n,2)` with a larger value for a sequence of `m` that tends to infinity, then `P(p_m)` tends to 0, and a limit point of the `p_m` is synchronous with `L > v_fin`, a contradiction. But `L - mP` takes values arbitrarily close to `v_inf` on `C_qc(n,2)`. After scaling, `L - mP` is a two-player game with 214 yes/no questions for each player and payoffs in `[0,1]` whose commuting-operator value is larger than its quantum value. ∎
