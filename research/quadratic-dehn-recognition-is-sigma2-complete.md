---
rg: 2
id: quadratic-dehn-recognition-is-sigma2-complete
kind: claim
title: "Given an effective form of Olshanskii's theorem on Dehn functions: recognizing a quadratic Dehn function is complete for Sigma-0-2, and the hidden constant K outgrows the busy beaver function"
distinct_from:
  no-markov-property-is-decidable-at-quadratic-dehn-function: that says that properties of a group are undecidable although its Dehn function is promised to be quadratic; this asks how hard it is to see whether the Dehn function is quadratic.
  quadratic-dehn-function-collapse-family: that is one family of groups with a common bound K n^2; here the constant K of the family is unbounded, and this is the point.
---

For a finite presentation `P` let `d_P(n)` be its Dehn function. It is *quadratic* if `d_P(n) <= K n^2` for some `K` and all `n >= 1`; let `K_P` be the least such integer `K`. Let `K(N)` be the maximum of `K_P` over the finitely many presentations `P` of length at most `N` with quadratic Dehn function (generators written as words in two
symbols).

**Hypothesis E.** A. Olshanskii, *Polynomially-bounded Dehn functions of groups*, https://arxiv.org/abs/1710.00550, Theorem 1.3: for every suitable function `f` (his Definition 1.2) the function `n^2 f(n)^3` is equivalent to the Dehn function of a finitely presented group. We use an effective form: *there is an algorithm that calculates such a presentation from*

- *a nondeterministic machine `M_0` that recognizes the values of `f`;*
- *a program that gives for each `c` a number `C(c)` with `f(cn) <= C(c) f(n)` for all `n`, and a constant for `f(n)^3 = O(n)`;*
- *a constant `C` such that for every `n` the value `f(n)` is accepted in time at most `C n^(1/3) + C`, and such that `k <= C f(T^3)` whenever `k` is accepted in time `T`.*

The last inequality is not in the printed definition, but the proof of Lemma 4.19 there uses it.

**Statement, given E.**

1. The set of finite presentations with quadratic Dehn function is complete for `Sigma^0_2`.
2. If `g` can be calculated with an oracle for the halting problem, then `K(N) > g(N)` for all large `N`. In particular `K(N) > BB(N)` for all large `N`, where `BB` is the busy beaver function, and the same holds for every function that can be calculated from `BB`. On the other hand `K(N)` can be calculated with an oracle for the second jump `0''`.

Only the lower bounds use E.

**What it means.** One number `K` with `d_P(n) <= K n^2` solves the word problem of `P` by a bounded search. To find it is harder than the halting problem.

**On hypothesis E.** The paper writes the relations down explicitly, from a machine and one more number, the exponent `L` of the hub relation. `L` has to be large compared with constants that depend on the machine. We read the definitions, the list of constants (Section 5.3) and the last section, and saw no choice that could not be calculated, but we
did not go through all the constants. Two of them are taken from earlier papers without values, in Lemma 2.4 and Lemma 6.5. In the printed theorem nothing is said about calculation.

**Origin.** The idea to use Olshanskii's theorem with a very slow `f` came from the agents of the book project (`fb-book`, 2026-12-16), as an answer to a question in `notes/new-branches/the-wall-at-exponent-two.md`. The argument for all large `N` in item 2 was proposed by the referee. We found no earlier statement in our graph and in one web search.
