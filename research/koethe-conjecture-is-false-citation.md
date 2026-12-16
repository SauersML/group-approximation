---
rg: 2
id: koethe-conjecture-is-false-citation
kind: route
title: Import the counterexample to Köthe's conjecture found by GPT-6 Astra and its version over every countable field
target: koethe-conjecture-is-false
requires: []
---

**By citation.** The proof is in the sources.

1. Tom Adamczewski, Bernhard Böhmler and Rene Marczinzik, *A counterexample to Köthe's conjecture and a question of
   Rowen*, [arXiv:2609.07996](https://arxiv.org/abs/2609.07996), version 1, September 2026, Theorem 1.1. It states the
   existence of `N`, the matrix, and the two nil left ideals of `M_2(R)` with a sum that is not nil, for every countable
   field. Their contribution statement: the initial construction was found by GPT-6 Astra; the second and third author
   are responsible for the mathematics in the paper; ChatGPT assisted.
2. Lean: [github.com/tadamcz/koethe](https://github.com/tadamcz/koethe), created 3 September 2026. The theorem there is
   the negation of the matrix form (there are a ring and a nil two-sided ideal `I` such that `M_n(I)` is not nil for some
   `n`). The step from the matrix form to left ideals is explained in the README and is not part of the Lean proof. The
   README says that the whole repository was written by AI assistants.
3. B. Greenfeld, B. King and L. Vendramin, *The Köthe conjecture via point modules*,
   [arXiv:2609.15080](https://arxiv.org/abs/2609.15080), version 1, September 2026, main theorem: there is a finitely
   generated, graded, nil algebra that admits a point module, and this refutes the conjecture. The authors say that they
   checked and rewrote all arguments proposed by AI.

**What we checked (2026-12-16).** The statements and the credits, in the TeX sources of both papers and in the README. The
proofs were not read and the Lean files were not run here.
