---
rg: 2
id: infinity-needs-5-to-8-questions-proof
kind: route
title: Translate the theorem of Gao, Yu and Zhi on traces of pairs of projections into yes/no games
target: infinity-needs-5-to-8-yes-no-questions
requires: []
---

Symmetries and projections correspond by `X_i = 2P_i - 1`, and then `τ(X_i) = 2τ(P_i) - 1` and `τ(X_iX_j) = 4τ(P_iP_j) - 2τ(P_i) - 2τ(P_j) + 1`. So a yes/no game with `n` questions is, up to a constant, a real linear functional of the numbers `τ(P_iP_j)`, `1 ≤ i ≤ j ≤ n`, and every such functional occurs.

**At least five.** Theorem 3.1 of Gao, Yu and Zhi, arXiv:2612.09484: for four projections `P_i` in a finite von Neumann algebra with a faithful normal tracial state and every `ε > 0` there are projections `E_i` in some `M_d` with `|τ(P_iP_j) - tr(E_iE_j)| < ε` for all `i, j`. So `v_fin = v_inf` for all games with four questions, and also for fewer, by adding questions with zero coefficients.

**At most eight.** By their Theorem 1.1 and Proposition 2.5 there are eight projections in a finite von Neumann algebra with a faithful normal tracial state for which the matrix `(τ(P_iP_j))` is not a limit of matrices `(tr(E_iE_j))` with projections `E_i` in `M_d`. The set of these limits is compact and convex (their Proposition 2.5). So a real linear functional is larger at `(τ(P_iP_j))` than anywhere on this set. It is a yes/no game with eight questions and `v_fin < v_inf`. ∎
