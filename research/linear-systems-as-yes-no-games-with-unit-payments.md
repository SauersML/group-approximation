---
rg: 2
id: linear-systems-as-yes-no-games-with-unit-payments
kind: claim
title: A linear system with m equations in n variables is a yes/no game with n+4m questions and payments ±1, and Brin's group 2V gives one with 2035 questions that needs infinity
distinct_from:
  linear-system-of-232-equations-separates-quantum-models: that is about the linear system and its usual game, in which one player answers several bits; here all answers are single bits.
  infinity-needs-5-to-8-yes-no-questions: that has far fewer questions, but no list of payments; this game is written down and all its payments are 1 or -1.
  infinity-needs-4-to-214-yes-no-questions: that game is explicit with 214 questions, but its payments are enormous.
---

Yes/no games, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`. A *linear system* is a list of equations `x_i x_j x_k = s` with three different variables and `s = ±1`. A *solution* in an algebra gives each variable a symmetry, such that the three variables of an equation commute and all equations hold.

## Statement

Let `S` be a linear system with `n` variables and `m` equations. Take one question for each variable, with symmetry `X_i`, and four questions for each equation `e`, with symmetries `Y_e0, ..., Y_e3`. For the equation `x_i x_j x_k = s` put

    T_e0 =  s - X_i - X_j - X_k,     T_e1 = -s + X_i - X_j - X_k,
    T_e2 = -s - X_i + X_j - X_k,     T_e3 = -s - X_i - X_j + X_k,

and let `F = Σ_e Σ_a τ(Y_ea T_ea)`. This is a yes/no game with `n + 4m` questions, in which all biases of the `Y_ea` and all couplings are `1` or `-1`, and the `X_i` have no bias.

1. `F ≤ 8m` in every algebra with a faithful tracial state, and `F = 8m` for some `Y_ea` if and only if the `X_i` solve `S`.
2. `v_inf = 8m` if and only if `S` has a solution in a von Neumann algebra with a faithful normal tracial state. `v_fin = 8m` if and only if `S` has a solution in a tracial ultraproduct of matrix algebras.
3. *(With numbers.)* If `F ≥ 8m - η`, then for every equation `|X_jX_k - sX_i|_2^2 ≤ 90η`, where `|A|_2 = τ(A*A)^{1/2}`. The same holds for the other two ways to solve the equation for one variable.
4. The linear system with 414 equations in 379 variables in `linear-system-of-232-equations-separates-quantum-models` gives a yes/no game with `379 + 4·414 = 2035` questions and all nonzero payments `±1` for which `v_fin < v_inf = 3312`.

**A number for the gap in 4** is in `explicit-gap-for-linear-systems-from-2v`: `v_fin ≤ 3312 - 10^-900`. Item 4 as it stands here rests on the theorem of this project that Brin's group `2V` has no matrix models. It has a proof in Lean, but no outside expert has checked it.

So a margin for a linear system becomes a margin for its yes/no game: if symmetries in matrices always leave some equation with `|X_jX_k - sX_i|_2^2 ≥ ε`, then `v_fin ≤ 8m - ε/90`.

**Known before.** The four extra questions are the gadget that Håstad used for classical games; he credits it to Sorkin and others. R. Cleve, E. Culf and A. Taller, *XOR games at full tilt*, arXiv:2607.06876, Lemmas 3.7 and 6.3 and Theorems 4.1 and 6.4, show that it works for quantum strategies, with and without a tensor product. Their Proposition 4.5 is a version with constants for finite-dimensional strategies, and their Section 6.4 treats strategies given by the trace of a matrix algebra. What is added here is the statement for all von Neumann algebras with a faithful normal tracial state and for ultraproducts, a shorter proof, and the example in 4.
