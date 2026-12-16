---
rg: 2
id: integers-are-diophantine-in-the-rationals
kind: claim
title: "The integers are a Diophantine subset of the rational numbers (Bhargava and Burungale)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Manjul Bhargava and Ashay Burungale, [*A Diophantine definition of Z in Q*](https://arxiv.org/abs/2611.16130), arXiv 2611.16130v2, 19 November 2026, Theorem A and Corollary 1.2; Zhi-Wei Sun, [*Z is Diophantine over Q with 26 unknowns*](https://arxiv.org/abs/2611.14605), arXiv 2611.14605v2, 13 November 2026, Theorems 1.1 and 1.2.

**Statement.** 1. There are a number `n` and a polynomial `P(T, W_1, ..., W_n)` with integer coefficients and total degree at most four such that a rational number `q` is an integer if and only if `P(q, w) = 0` for some `w` in `Q^n`.
2. A subset of `Q^r` is Diophantine, that is, the projection of the set of rational zeros of a polynomial, if and only if it is recursively enumerable.
3. No algorithm decides whether a smooth projective geometrically integral variety over `Q` has a rational point.
4. (Sun) In part 1 one can take `n = 26`, without the bound on the degree. Under the abc conjecture `n = 16` is enough.

**The question it answers.** Whether `Z` is Diophantine in `Q`. The paper of Bhargava and Burungale says that it is inspired by OpenAI's work on Hilbert's tenth problem over `Q`, which does not give this, and that it does not rely on OpenAI's results on the 2-converse and the 2-adic Fontaine-Mazur conjecture. By the paper the theorem refutes Mazur's conjecture that the closure of `V(Q)` in `V(R)` has only finitely many connected components for every variety `V` over `Q`. Sun writes that Conant, Farhangi, Freitag, Glazer, Park and Terry showed that `Z` is Diophantine in `Q`, in a preprint on GitHub (version 15, 10 November 2026; Pasten and Vidaux, arXiv 2611.24748, call the manuscript of Glazer, released on 5 November 2026, the first version and say that it is undergoing additional verifications), and that Burungale then gave an unconditional definition by a different route (the first version of the first paper, 12 November, by Burungale alone). Bhargava and Burungale call that manuscript independent of their work and say that they have not examined its details.

**What it gives us.** It strengthens `hilbert-tenth-problem-over-q-is-undecidable`. For the group `H` of upper unitriangular `3 x 3` matrices over `Q`: the set of central matrices with an integer in the corner is the projection of the set of solutions of a finite system of equations with constants from `H`, because the proof on that page turns `P(q, w) = 0` into such a system.
