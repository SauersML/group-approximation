---
rg: 2
id: explicit-gap-for-the-three-by-four-game-from-2v
kind: claim
title: "In the game with three and four questions made from Brin's group 2V, finite-dimensional strategies lose with probability at least 10^-1880"
distinct_from:
  three-by-four-questions-capture-synchronous-games: "that builds the games and proves a positive gap by compactness, with no number; this gives a number for one of them"
  matrix-gap-of-a-linear-system-bounds-its-game: "that is about the usual game of the list, with 232 and 191 questions; this is about the game with three and four questions made from the same list"
  explicit-gap-for-linear-systems-from-2v: "that bounds the error of matrices in the equations themselves; this uses it"
---

**In plain words.** A referee asks Alice one of three questions and Bob one of four. In one game of this shape, made from 232 equations for Brin's group `2V`, a commuting-operator strategy always wins, and no strategy with finite entanglement does. How often must finite entanglement lose? So far we only knew: with some fixed positive probability. Here is a number.

**The game.** `G` is the game of item 5 of `linear-system-of-232-equations-separates-quantum-models`: the game of `three-by-four-questions-capture-proof`, section 3, with registers of size `q = 256`, for the list of 232 equations in 191 variables. Alice has three questions and Bob four. Every question has at most 17,627,358 possible answers, and Bob's fourth has 4.

## Statement

If the twelve pairs of questions are equally likely, every finite-dimensional strategy for `G`, with any shared state, and every limit of such strategies, wins with probability at most

    1 - 10^-1880.

There is a commuting-operator strategy that always wins.

DERIVATION
explicit-gap-for-the-three-by-four-game-from-2v-proof

**What it rests on.** The number `10^-440` of `explicit-gap-for-linear-systems-from-2v`, a result of this project that was read by one AI referee and by no outside expert. The step from there to the game uses the definition of the game and two short lemmas and two steps on cutting a state, from `matrix-gap-of-a-linear-system-bounds-its-game-proof`. That a commuting-operator strategy always wins is proved on the pages of the list and of the game.

**What is new and what is not.** That a nearly perfect strategy can be turned into matrices with the normalized trace is known (Slofstra and Vidick, arXiv:1711.10676; Paddock, arXiv:2203.02525; the cut of the state is a method of Connes). The proof that perfect play in `G` solves the equations is in `three-by-four-questions-capture-proof`. Here we follow that proof and count errors. Two steps are different: the shift that anticommutes with a given sign is written down explicitly and is the same on the whole space, and an entry of the table is spread over all places by a sum over all shifts, so that we need not know which form the signs have.

**Who can use it.** People who want a separation of the two quantum models in which everything is written down: seven questions, the answers, and the margin.

**What it is not.** The margin is much too small for an experiment or for a computer with rounded numbers. We made no effort to make it large. For general linear systems the same steps work with other constants; we did not write them down.

**Searched on 16 December 2026:** this repository, for games with few questions and explicit gaps. For the literature see the two pages on the game and on the list. We found no other explicit number for a game with so few questions that separates the two models; for constantly many questions and a large gap see Natarajan and Zhang, arXiv:2302.04322, who do not compute the number of questions.

## Attempts

*One root less.* A loss `δ` gives matrices with an error of order `δ^(1/4)`. So the constant of the proof, about `10^29`, enters with its fourth power. If one works with the shared state all the time and uses the bound for the usual game at the end, it should enter only with its square. We did not try this.
