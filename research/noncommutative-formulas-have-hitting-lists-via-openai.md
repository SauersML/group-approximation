---
rg: 2
id: noncommutative-formulas-have-hitting-lists-via-openai
kind: route
title: "OpenAI: polynomial hitting lists for noncommutative rational formulas over the rationals"
target: noncommutative-rational-formulas-have-hitting-lists
requires: []
---
**By citation.** OpenAI, [*Polynomial Hitting Lists for Noncommutative Rational Formulas*](https://github.com/openai/math/tree/main/preprints/Polynomial-Hitting-Lists-for-Noncommutative-Rational-Formulas-September-24-2026), 24 September 2026.

- Theorem 1.1 is part 1: "For every nonzero admissible rational formula Phi in n variables of size at most s, some tuple in H_(n,s)
  is a defined evaluation of Phi with invertible value." The time and the number of bits are at most `C (n + s + 1)^k` with fixed
  `C`, `k`.
- Corollary 6.1 is part 2, with formula (6.1) for the rank.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/116.md)): part 1; also one explicit tuple for formulas without division. Part 2 is not mentioned. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
