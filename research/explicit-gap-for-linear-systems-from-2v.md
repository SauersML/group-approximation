---
rg: 2
id: explicit-gap-for-linear-systems-from-2v
kind: claim
title: No matrices of any size solve the list of 232 equations up to an error of 10^-440, and a yes/no game with 2035 questions has an explicit gap
distinct_from:
  linear-system-of-232-equations-separates-quantum-models: that has the same lists of equations and no number for the gap; this gives the number.
  linear-systems-as-yes-no-games-with-unit-payments: that turns the list into a game; this bounds the value of the game for matrices.
  brin-2v-tracial-collapse: that is a linear inequality for 2V with a constant that the proof does not give; this is a weaker inequality with a number.
  yes-no-game-with-few-questions-and-visible-gap: that asks for a gap of 1/1000; the gap here is far too small to see.
artifacts:
  - experiments/explicit-gap-2v-2026-12-16/constants.py
  - experiments/explicit-gap-2v-2026-12-16/words.py
  - experiments/explicit-gap-2v-2026-12-16/verify52.py
  - experiments/explicit-gap-2v-2026-12-16/derivation.txt
  - experiments/explicit-gap-2v-2026-12-16/deriv.cpp
---

**In plain words.** There is a list of 232 short equations that infinite matrices can solve and finite matrices cannot, not even nearly. How nearly? Until now the proof gave no number. Here is one: whatever the size of the matrices, some equation, or the rule that its unknowns commute, fails by at least `10^-440`. The same argument gives a game with 2035 yes/no questions and all payments `1` or `-1`, in which infinite entanglement earns exactly 3312 and matrices of any size earn at most `3312 - 10^-900`.

**Words.** `|a|^2 = tr(a*a)/d` for a `d x d` matrix. A *symmetry* is a matrix with `a = a* = a^-1`. *List A* has 232 equations in 191 unknowns and *list B* has 414 equations in 379 unknowns; both are in `linear-system-of-232-equations-separates-quantum-models`. A family of symmetries solves a list *up to `ε`* if for each equation `x_1 ... x_k = ±1` the product differs from `±1` by at most `ε` in `|.|`, and `|xy - yx| ≤ ε` for any two unknowns `x, y` of the same equation. Yes/no games, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`.

## Statement

1. For no `d` are there symmetries in `M_d(C)` that solve list A, or list B, up to `10^-440`. Both lists have an exact solution in a factor of type II_1. (For list B the condition on commutators follows from the products, up to a factor 2.)
2. The yes/no game with 2035 questions and payments `±1` that `linear-systems-as-yes-no-games-with-unit-payments` makes from list B has

       v_inf = 3312     and     v_fin ≤ 3312 - 10^-900.

**Who can use it.** Anyone who wants a separation of finite and infinite quantum systems in which everything is written down: the equations, the game, and the margin. The proof uses no spectral gap, no undecidability and no compactness that hides a constant.

**What it is not.** The margin is much too small for an experiment or a computer. We did not try to make it large. It is not optimal in any sense.

## How it compares

| Source | Size | Gap |
|---|---|---|
| Gao, Yu, Zhi, arXiv:2610.10248 | 1,417,152 equations, 1,889,684 unknowns; checked in Lean | at least `2^(-2^50003)` |
| here | 232 equations, 191 unknowns; one AI referee | some equation fails by `10^-440` |
| here, as a yes/no game | 2035 questions, payments `±1` | at least `10^-900` out of 3312 |
| Ji, Natarajan, Vidick, Wright, Yuen, arXiv:2001.04383 | one game, size not computed (the authors expect at most `10^20` questions) | 1 against 1/2 |

We searched this repository, the web and arXiv on 16 December 2026 and found no other explicit system with an explicit gap.

## Attempts

- The factor 89 for each level of depth (section 1.4 of the proof) causes about `10^-240` of the `10^-440`. If one goes from depth `t` to `3t/2` in one step, only about a dozen steps are needed. We did not work this out. The rest comes mostly from the number `10^8` of rooms and from the averages in section 4.
