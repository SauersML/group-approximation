---
rg: 2
id: three-by-three-linear-games-need-only-two-qubits
kind: claim
title: "Three questions for each player and linear rules: whatever infinity wins, two qubits for each player win"
distinct_from:
  three-by-four-questions-capture-synchronous-games: "that is about three and four questions, where infinite dimension is needed for some games; this is about three and three, where it is not, if the rules are linear"
  lcs-occurrence-two-qc-equals-q: "that allows each variable in at most two equations and any number of questions; here a variable may occur in many equations, but the equations belong to three rows and three columns"
  lcs-with-at-most-five-equations-has-no-ru-gap: "that bounds the number of equations; here the number of equations and of variables is arbitrary and the number of questions is bounded"
artifacts:
  - experiments/three-by-three-linear-games-2026-12-16/linear_three_by_three.py
---

**In plain words.** The magic square is a game with three questions for each player that nobody can always win with fixed answers, but that two players with two entangled qubits each always win. Allow answers of any length, as long as the rules are linear equations modulo 2. One could hope for games of the same shape that need three, or ten, or infinitely many qubits. **There are none.** Every such game that can be won
at all, even with infinitely much entanglement, is won with fixed answers or with two qubits for each player.

With one question more it is different. For three and four questions and linear rules there are games that need local dimension at least `64^h`, for every `h`.

**Words.** A *table game* with three rows and three columns is given by a finite alphabet `W_ij` for each cell, a set of allowed fillings for each row and one for each column. Alice is asked for a row and Bob for a column; each answers with an allowed filling, and they win if both have the same letter in the common cell. The game is *linear* if `W_ij = F_2^(n_ij)` and the allowed sets are affine subspaces, that is, they are given by linear
equations. So the answers may be long, and a bit may occur in many equations.

A *solution by operators* on a Hilbert space gives each cell a projective measurement with values in `W_ij`, such that the measurements in one row commute, forbidden fillings of a row have product `0`, and the same for columns. A perfect commuting-operator strategy gives a solution by operators (`three-by-four-questions-capture-proof`, Lemma 0).

**Theorem.**

1. If a linear table game with three rows and three columns has a solution by operators on some nonzero Hilbert space, then it has a perfect classical strategy, or a perfect strategy with two maximally entangled pairs of qubits, made from the operators of the magic square. Gaussian elimination decides whether there is a solution, and which case holds.
2. For rules that are linear modulo an odd number `d` the first case always holds.
3. Let the rules be arbitrary, not necessarily linear. If one of the nine cells has only one letter, then a table game with a perfect commuting-operator strategy has a perfect classical strategy.
4. For three rows and four columns item 1 fails: for each `h` there is a linear table game with a perfect finite-dimensional strategy, in which every such strategy has local dimensions at least `64^h`.

So a `3 x 3` table game that separates infinite from finite dimension must have rules that are not linear modulo 2 or modulo an odd number, and all nine cells must matter. (Linear rules modulo 4, 8, 16, ... are not covered.)

Item 1 covers all games with three questions for each player in which the condition for winning is a system of linear equations `A_xy a + B_xy b = c_xy` over `F_2` for the answers `a` and `b`: let Alice write `A_xy a` and Bob `B_xy b + c_xy` in the cell `(x,y)`.

DERIVATION
three-by-three-linear-games-proof

**Who can use it.** People who look for the smallest test of high-dimensional entanglement: with three settings on each side and parity rules, perfect play can never certify more than two pairs of qubits. People who classify perfect games: for linear rules modulo 2 the case of three questions for each player is closed.

## What was known

* Arkhipov, arXiv:1209.3819: if each bit occurs in exactly two contexts and each context has one parity condition, the magic square and the pentagram are the only sources of magic. In item 1 a context has any number of conditions, and a bit can occur in all of them.
* Two questions for one player never suffice (Gisin, Méthot and Scarani, arXiv:quant-ph/0610175). Three questions with at most three answers for one player never suffice (Zambrini Cruzeiro and Cabello, arXiv:2611.36617); they write that they do not claim uniqueness of the magic square among games with three questions for each player.
* Item 4 is Corollary 4 of `three-by-four-questions-capture-synchronous-games`.

We searched this repository and, with two web searches on 16 December 2026, the literature for a statement on linear rules with several conditions in each context. We found none, and read excerpts only.

## Attempts

**All `3 x 3` table games: open.** We would like to know whether item 1 holds without linearity. What we tried:

* *Tables behind the magic square.* Let each cell contain a bit of the magic square and a further letter, with arbitrary rules. In a solution the bits generate a factor `M_4`, the algebra is `M_4 ⊗ N_0`, and the letter in a cell is a family of two measurements in `N_0`, one for each value of the bit. So one gets a new system with 18 variables and 24 contexts, which could be rich. But the two measurements of a cell generate an algebra that commutes with the algebras of the other cells in its row and column. Commuting algebras in a finite factor depend on each other only through their
  centers: which products vanish is decided by the central supports of the projections. These supports form again a `3 x 3` table, now in `N_0`. So hiding tables behind the square leads back to the same kind of problem, in dimension smaller by the factor 4.
* *Where it stops.* We cannot show that a table with no classical solution contains the magic square, not even in finite dimension. For linear rules this is linear algebra: no solution means that there is a certificate, and the certificate is a loop as in the proof. For other rules there is no such duality. Our example of three and four questions uses rules that are not linear, tables whose entries are found with the help of the registers. In three columns the minus sign that keeps the registers from being classical conflicts with the reading of the addresses.
* *What would revive it:* a table with rules that are not linear whose perfect strategies need dimension greater than 4, or a proof that a table without classical solution has two letters in each cell that behave like a magic square.
