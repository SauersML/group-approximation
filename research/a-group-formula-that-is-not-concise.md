---
rg: 2
id: a-group-formula-that-is-not-concise
kind: claim
title: "There is a first-order formula in the language of groups that holds in the integral Heisenberg group for exactly two elements, a generator of the infinite center and its inverse: Kourovka 21.106 has the answer no (Jayadevan; Zhang, Li; Codex gpt-6-astra, Kinyon, Urban)"
distinct_from:
  nilradical-kourovka-21-106: the same answer to the same problem in the same group, from another source and with another formula; that page has a Lean proof, this one a written proof as a route.
---
**Source.** Codex gpt-6-astra, Michael Kinyon and Josef Urban, [*Results on problems from the Kourovka Notebook*](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), version 4, 19 September 2026, Theorem 3.15.

**Status and credit.** Preprint. Its authors say that the arguments come from an experiment of 48 hours with OpenAI's GPT-6 Astra and that Anthropic's Claude Opus reviewed the work afterwards, and they call them proposed answers. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 21.106 as solved by a preprint of Achyuth Jayadevan of 12 September 2026, an AI solution confirmed by M. Petschick, and names the source above as unverified. By the source Jayadevan uses another formula with the same two elements, and a public repository credits Lily Zhang with a counterexample, Evan Li with a simpler form in the Heisenberg group, and reports a Lean formalization, which the authors of the source have not built. We have read only the source above. The route below writes its proof out in our words.

## Statement

Let `H` be the group of the integral upper triangular 3 × 3 matrices with 1 on the diagonal. Its center is infinite cyclic; let `z` be a generator.

**Theorem.** There is a first-order formula `φ(x)` in the language of groups, with one free variable and without parameters, such that `z` and `z^-1` are the only elements of `H` for which it holds.

## What it answers

A formula `φ(x)` is *concise* in a class of groups if in every group of the class in which only finitely many elements satisfy `φ`, these elements generate a finite subgroup. Problem 21.106 (M. Petschick) asks whether every formula with one free variable is concise in the class of residually finite groups. No: `H` is residually finite, and `z` generates an infinite subgroup.

The formula of the route has quantifiers of both kinds. By the source there is a theorem of M. Conte and J. M. Petschick for existential formulas, which does not apply to it.

The same answer, with another formula and a Lean proof, is on `nilradical-kourovka-21-106`.
