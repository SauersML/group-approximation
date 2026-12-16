---
rg: 2
id: three-by-four-questions-capture-synchronous-games
kind: claim
title: "Three questions for Alice and four for Bob capture perfect play in all synchronous games, and separate the two quantum models"
distinct_from:
  binary-lcs-perfect-qc-strict-qa-gap-exists: "that gives some finite game with a perfect commuting strategy and quantum value below one, with no bound on the number of questions; this turns that game, and every constraint system, into a game with three and four questions"
  explicit-commuting-operator-separating-game: "that names one explicit game with very many questions; this has three and four questions and many answers"
  perfect-qc-separation-yields-finite-bcs-with-no-matrix-model: "that passes from games to Boolean constraint systems; this bounds the number of questions"
---

**In plain words.** Two players who cannot talk answer questions of a referee. Physics has two models for what they may share: matrices of finite size and their limits, or commuting operators on one infinite space. Some games are won always in the second model
and never quite in the first. How many different questions does the referee need for that? With two questions for one player it is impossible, by a known argument of three lines. We show that **three questions for Alice and four for Bob are enough**. The fourth question of Bob has only four
possible answers. The other questions have many: in the example that we counted, **about 17 million possible answers each** (at most 17,627,358; `linear-system-of-232-equations-separates-quantum-models`). We made no effort to find a small number.

**Words.** A *constraint system* `𝒮` is a finite set of variables `v`, each with a finite alphabet `A_v`, and a finite list of contexts. A context is a set of variables together with a set of allowed joint values. A *solution* of `𝒮` in a von Neumann algebra `N` with a faithful normal
tracial state is a projective measurement `(v^a)_{a in A_v}` in `N` for each variable, such that measurements in a common context commute and forbidden joint values have product `0`. It is a *matrix solution* if `N = M_n(C)`, a *limit solution* if `N` is a tracial ultraproduct of matrix
algebras, and a *tracial solution* for general `N`. Every synchronous game is a constraint system in this sense (one yes/no variable for each pair of a question and an answer), and so is every system of linear equations over `F_2`.

**Theorem.** From a constraint system `𝒮` one can compute a two-player game `G(𝒮)` with **three questions for Alice and four for Bob** such that

1. `G(𝒮)` has a perfect strategy with finite-dimensional tensor products if and only if `𝒮` has a matrix solution;
2. `G(𝒮)` has a perfect strategy in `C_qa`, the closure of the finite-dimensional correlations, if and only if `𝒮` has a limit solution;
3. `G(𝒮)` has a perfect commuting-operator strategy if and only if `𝒮` has a tracial solution.

If `𝒮` has `m` variables and `n` contexts, all with exactly two variables, let `q = 4^h >= max(m, n)` with `h >= 1`. Then Bob's fourth question has 4 answers, and every other question has at most `q^3 |A|^3` answers, where `A` is the largest alphabet.

**Corollaries.**

1. *(Separation.)* There is a game with three questions for Alice and four for Bob that has a perfect commuting-operator strategy, while all finite-dimensional strategies win with probability at most `1 - epsilon`, for one `epsilon > 0`. For the game made from 232 equations, `epsilon = 10^-1880` will do (`explicit-gap-for-the-three-by-four-game-from-2v`).
2. *(Limits.)* There is a game of this shape with a perfect strategy in `C_qa` and none in finite dimension.
3. *(Undecidability.)* For games of this shape there is no algorithm that decides whether a perfect strategy exists; this holds for each of the three models.
4. *(Size.)* For each `h` there is a game of this shape that has perfect finite-dimensional strategies, and in each of them both local dimensions are at least `64^h`.
5. *(Two questions are not enough.)* If one player has only two questions, a perfect commuting-operator strategy implies a perfect classical strategy.

So for perfect play only **three questions for each player** remain open: `3 x 3` is the shape of the magic square, and we do not know whether it separates the models. If the rules are linear equations modulo 2, it does not: then two pairs of qubits are enough whenever the game can be won at all (`three-by-three-linear-games-need-only-two-qubits`).

DERIVATION
three-by-four-questions-capture-proof

## What was known

* Two questions for one player are never enough in finite dimension: Gisin, Méthot and Scarani, arXiv:quant-ph/0610175. Three questions with at most three answers each for one player are never enough either, also in the commuting model: Zambrini Cruzeiro and Cabello, arXiv:2611.36617. So Alice needs at least four answers to one of her three questions, and by their Appendix C to two of them.
* A constant number of questions with many answers is enough for full hardness: Natarajan and Zhang, *Quantum free games*, arXiv:2302.04322. They repeat the question reduction of `MIP* = RE` until the questions have constant length. They get this also with a gap, and a (non-robust) test for `n` entangled pairs of qubits with constantly many questions. They do not
  compute the constant; their recursion stops only when the length `l` of a question in bits satisfies `l <= 2 log l + c` with a constant `c >= 7`. What we add is the number three and four, and a short proof with exact operators. Our proof gives no uniform gap.
* For questions with two answers the separation is not visible in perfect play, but in the correlations: eight questions are enough for synchronous correlations and four are not (Gao, Yu and Zhi, arXiv:2612.09484). Explicit games known before: a linear system with 1,417,152 equations in 1,889,684 variables (arXiv:2610.10248).
* A game with perfect strategies in the limit only: Slofstra, arXiv:1703.08618, with 184 and 235 questions.

We searched this repository, the web and arXiv on 16 December 2026 for the number of questions in perfect games. We found no earlier statement with three and four questions.

**Who can use it.** People who design tests of quantum devices with few settings and many outcomes; people who prove hardness and want to start from games with seven questions; and people who look for the smallest game that separates the two models.

## Attempts

*Three questions for each player.* The game below consists of a `3 x 3` array, which forces that certain large registers are either classical or fully quantum, and of one more question for Bob, which excludes "classical" by one sign. With the operators of the proof this sign cannot be moved into
Bob's other questions: the operator `A` moves the registers `K` and `L`, so it does not commute with `Z_K` and `Z_L`, which `C3` needs. The other idea was the magic square played `k` times with the same question. There all `k` copies may use the same two pairs of qubits, so nothing forces a large register, and small registers only see a small part of `𝒮`, which can be
solved. What would revive it: a `3 x 3` square with a perfect strategy whose dimension is forced to be large. We know no such square, and no proof that there is none. *Later the same day:* with linear rules there is none, and none with an empty cell (`three-by-three-linear-games-need-only-two-qubits`; what we tried for other rules is written there).
