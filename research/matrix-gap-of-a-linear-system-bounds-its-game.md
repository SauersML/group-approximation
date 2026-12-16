---
rg: 2
id: matrix-gap-of-a-linear-system-bounds-its-game
kind: claim
title: "If no matrices solve a linear system up to ε, then finite strategies lose its game with probability at least p ε^4 / (288 κ^4 n)"
distinct_from:
  explicit-gap-for-linear-systems-from-2v: "that bounds the error of symmetries in matrices with the normalized trace, and a yes/no game; this passes from there to the usual game of a linear system, with any shared state"
  linear-systems-as-yes-no-games-with-unit-payments: "that is another game with single-bit answers, whose values are defined by traces from the start; here the players may share any finite-dimensional state"
  linear-system-of-232-equations-separates-quantum-models: "that says that the game with 232 and 191 questions has a positive gap; this gives a number for it"
---

**In plain words.** A list of equations between symmetries is also a game for two players. If matrices cannot solve the list better than up to an error `ε`, how often must two players with finite entanglement lose? The known method of rounding a strategy to matrices answers this. We write it with explicit constants. For the list of 232 equations made from Brin's group `2V` it gives a first number for the usual game, in which the referee picks an equation and an unknown in it at random: **every finite-dimensional strategy loses with probability at least `10^-1771`**, while a commuting-operator strategy always wins.

**Words.** A *symmetry* is a matrix `x = x* = x^-1`. For a `d x d` matrix let `|a|^2 = tr(a*a)/d`. A *linear system* is a finite list of equations `x_1 ... x_k = ±1` in `n` variables. The variables of one equation are different, and each variable occurs in some equation. Symmetries in `M_d(C)` solve it *up to `ε`* if in each equation the product differs from its right side by at most `ε` in `|.|`, and `|xy - yx| ≤ ε` for any two variables of one equation.

In the *game* the referee sends an equation `e` to Alice and a variable `v` to Bob, with probability `p(e,v)`. Alice answers with values `±1` for the variables of `e` that satisfy `e`, and Bob with a value of `v`. They lose if `v` occurs in `e` and the two values of `v` differ. A *finite-dimensional strategy* is any state on a tensor product of two finite-dimensional spaces, with measurements for each player.

## Statement

Let each equation have at most `k` variables, `κ = max(k, 4)`, and let `p > 0` be the least `p(e,v)` over the pairs for which `v` occurs in `e`. Let `0 < ε ≤ 1`.

1. If for no `d` there are symmetries in `M_d(C)` that solve the system up to `ε`, then every finite-dimensional strategy, and every limit of such strategies, wins with probability at most

       1 - p ε^4 / (288 κ^4 n).

2. *(The list from `2V`.)* Take the list of 232 equations in 191 variables of `linear-system-of-232-equations-separates-quantum-models`. If the referee chooses one of the 906 pairs "equation, variable in it" at random, then finite-dimensional strategies win with probability at most `1 - 10^-1771`. If all `232 · 191` pairs are equally likely, the bound is `1 - 10^-1772`. There is a commuting-operator strategy that always wins.
3. The list of 414 equations in 379 variables on the same page has the bound `1 - 10^-1771` for its 1242 pairs.

DERIVATION
matrix-gap-of-a-linear-system-bounds-its-game-proof

**What it rests on.** Items 2 and 3 use the number `10^-440` of `explicit-gap-for-linear-systems-from-2v` (a result of this project, read by one AI referee and by no outside expert). Item 1 uses nothing from this project.

**What is not new.** That a nearly perfect strategy for a linear system game gives approximate solutions in matrices with the normalized trace, with an error of order `δ^(1/4)` for a loss `δ` and independent of the dimension and of the state, is known: Slofstra and Vidick, arXiv:1711.10676, and for general constraint systems Paddock, arXiv:2203.02525. The cutting of the state in step 3 of the proof is a method of Connes. We write out a constant and add the example. We have not seen the full text of the two papers, so a constant may be there already.

**Who can use it.** People who want a complete numerical statement for the game with 232 and 191 questions, and anyone who has a number for a linear system in matrices and needs one for its game.

**What it is not.** The numbers are much too small for an experiment. We do not claim that the exponent 4 is needed. The game with three and four questions made from the same list is not covered.

We searched this repository and once the web on 16 December 2026, and read abstracts and search excerpts of the two papers above, not their full text.
